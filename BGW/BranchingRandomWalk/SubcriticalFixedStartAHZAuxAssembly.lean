/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLeaves
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLowerExit
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxBadExit
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitTail

/-!
# Assembly of the subcritical fixed-start AHZ tail

Implementation helpers for the subcritical fixed-start AHZ asymptotic: the sandwich at the end of
the proof of Theorem 1(ii) of [AidekonHuZindy2013] in finite-barrier form.
At the barrier `L_{n,A} = log n / ρ₋ - A`, `#𝓛[0] = Z[0, L] + M_L`; the lower exits `Z[0, L]` are
negligible once `A` is large, off the bad set `M_L` lies within `exp (ρ₋ L) θ G_L` of
`exp (ρ₋ L) c* F_L`, Markov's inequality controls `G_L`, and `exp (ρ₋ L) = n exp (-ρ₋ A)` turns the
threshold of `F_L` into the fixed value `exp (ρ₋ A) / c*`. The leaf tail satisfies
`n^{ρ₊/ρ₋} P(#𝓛[0] > n) → c*^{ρ₊/ρ₋} H exp (ρ₊ x) g(x)`, and `L = 1 + (d - 1) Z` transfers it to
the total surviving progeny.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-! ## Barrier algebra -/

private theorem exp_rhoMinus_barrier {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (A : ℝ) :
    Real.exp (r * (Real.log n / r - A)) = n * Real.exp (-(r * A)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show r * (Real.log n / r - A) = Real.log n + -(r * A) by field_simp; ring, Real.exp_add,
    Real.exp_log hn0]

private theorem exp_rhoPlus_barrier {r s : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (A : ℝ) :
    Real.exp (s * (Real.log n / r - A)) = (n : ℝ) ^ (s / r) * Real.exp (-(s * A)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem tendsto_barrier {r : ℝ} (hr : 0 < r) (A : ℝ) :
    Tendsto (fun n : ℕ => Real.log n / r - A) atTop atTop :=
  tendsto_atTop_add_const_right _ (-A)
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hr)

private theorem measureReal_le_add_four {S A B C D : Set ReproductionField}
    (μ : Measure ReproductionField) [IsFiniteMeasure μ] (h : S ⊆ A ∪ B ∪ C ∪ D) :
    (μ S).toReal ≤ (μ A).toReal + (μ B).toReal + (μ C).toReal + (μ D).toReal := by
  have h1 : μ S ≤ μ A + μ B + μ C + μ D :=
    (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
  have hne : μ A + μ B + μ C + μ D ≠ ⊤ := by
    simp only [ne_eq, ENNReal.add_eq_top, measure_ne_top, or_self, not_false_eq_true]
  calc (μ S).toReal ≤ (μ A + μ B + μ C + μ D).toReal := ENNReal.toReal_mono hne h1
    _ = _ := by
      rw [ENNReal.toReal_add (by simp [ENNReal.add_eq_top]) (measure_ne_top _ _),
        ENNReal.toReal_add (by simp [ENNReal.add_eq_top]) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

private theorem measureReal_le_add_three {S A B C : Set ReproductionField}
    (μ : Measure ReproductionField) [IsFiniteMeasure μ] (h : S ⊆ A ∪ B ∪ C) :
    (μ S).toReal ≤ (μ A).toReal + (μ B).toReal + (μ C).toReal := by
  have h' : S ⊆ A ∪ B ∪ C ∪ ∅ := by rwa [Set.union_empty]
  have := measureReal_le_add_four μ h'
  simpa only [measure_empty, ENNReal.toReal_zero, add_zero] using this

/-- Markov's inequality for the exit weight at the scale of the AHZ assembly. -/
private theorem measureReal_exitWeight_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x L a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      {ω | ENNReal.ofReal a ≤ ENNReal.ofReal b *
        subExitWeight (sharedShiftRhoMinus d lam) L x ω}).toReal ≤
      b * Real.exp (sharedShiftRhoPlus d lam * (x - L)) / a := by
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  have hG := measurable_subExitWeight (sharedShiftRhoMinus d lam) L x
  have hf : AEMeasurable (fun ω => ENNReal.ofReal b *
      subExitWeight (sharedShiftRhoMinus d lam) L x ω) P :=
    (hG.const_mul _).aemeasurable
  have hM := meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top
  rw [lintegral_const_mul _ hG] at hM
  have hI := lintegral_subExitWeight_le d hd lam hlam hsub L x
  have hbound : ENNReal.ofReal b * (∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω ∂P) /
      ENNReal.ofReal a ≤
      ENNReal.ofReal (b * Real.exp (sharedShiftRhoPlus d lam * (x - L)) / a) := by
    calc ENNReal.ofReal b * (∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω ∂P) /
          ENNReal.ofReal a ≤ ENNReal.ofReal b *
            ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) /
              ENNReal.ofReal a := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_div_of_pos ha]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hM.trans hbound)

/-! ## The two halves of the leaf-tail limit -/

/-- The limit of the normalized leaf tail: `c*^{ρ₊/ρ₋} H exp (ρ₊ x) g(x)`. -/
private def subcriticalLeafLimit (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (x : ℝ) : ℝ :=
  subcriticalHighStartConstant d lam ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
    (subcriticalLiuConstant d hd lam hlam hsub * Real.exp (sharedShiftRhoPlus d lam * x) *
      subcriticalExitHarmonic d lam x)

private theorem subcriticalExitHarmonic_nonneg (d : ℕ) (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ subcriticalExitHarmonic d lam x := by
  obtain ⟨hr0, hrs, hs1, -, hab⟩ := subcriticalDary_roots d hd hlam hsub
  unfold subcriticalExitHarmonic
  have hb : 0 < lam + sharedShiftRhoPlus d lam := by linarith
  have h1 : (1 - sharedShiftRhoPlus d lam) / (lam + sharedShiftRhoPlus d lam) ≤ 1 :=
    (div_le_one hb).mpr hab.le
  have h0 : 0 ≤ (1 - sharedShiftRhoPlus d lam) / (lam + sharedShiftRhoPlus d lam) :=
    div_nonneg (by linarith) hb.le
  have he : Real.exp (-((2 * sharedShiftRhoPlus d lam + lam - 1) * x)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [Real.exp_pos (-((2 * sharedShiftRhoPlus d lam + lam - 1) * x))]

/-- An `η > 0` small enough that `(1 + σ η)^{-p}` is within `κ` of one, for `σ = ±2`. -/
private theorem exists_eta {p κ σ : ℝ} (hκ : 0 < κ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ |(1 + σ * η) ^ (-p) - 1| < κ := by
  have hcont : ContinuousAt (fun η : ℝ => (1 + σ * η) ^ (-p)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have h0 : (fun η : ℝ => (1 + σ * η) ^ (-p)) 0 = 1 := by simp
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), |(1 + σ * η) ^ (-p) - 1| < κ ∧ η < 1 / 4 := by
    refine Filter.Eventually.and ?_ (eventually_lt_nhds (by norm_num))
    have := hcont.eventually (Metric.ball_mem_nhds _ hκ)
    rw [h0] at this
    filter_upwards [this] with η hη
    rwa [Real.dist_eq] at hη
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0))).exists
  exact ⟨η, h3, h2, h1⟩

/-- The upper half of the leaf-tail limit. -/
private theorem leafTail_eventually_lt (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) {b : ℝ}
    (hb : subcriticalLeafLimit d hd lam hlam hsub x < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal < b := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) with hP
  set r := sharedShiftRhoMinus d lam with hr
  set s := sharedShiftRhoPlus d lam with hs
  set p := s / r with hp
  set c := subcriticalHighStartConstant d lam with hc
  set K := subcriticalLiuConstant d hd lam hlam hsub * Real.exp (s * x) *
    subcriticalExitHarmonic d lam x with hK
  have hc0 : 0 < c := subcriticalHighStartConstant_pos d hd hlam hsub
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (subcriticalLiuConstant_pos d hd lam hlam hsub).le
    (Real.exp_pos _).le) (subcriticalExitHarmonic_nonneg d hd hlam hsub hx)
  have hrp : r * p = s := by rw [hp]; field_simp
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc0 p
  have hlim : subcriticalLeafLimit d hd lam hlam hsub x = c ^ p * K := rfl
  set δ := b - c ^ p * K with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the parameters
  obtain ⟨η, hη0, hη4, hηκ⟩ := exists_eta (p := p) (σ := -2)
    (κ := min 1 (δ / (8 * c ^ p * (K + 1)))) (lt_min one_pos (by positivity))
  have hη1 : (1 + -2 * η) ^ (-p) ≤ 2 := by
    have := (abs_lt.mp hηκ).2
    linarith [min_le_left 1 (δ / (8 * c ^ p * (K + 1)))]
  have hη2 : c ^ p * (1 + -2 * η) ^ (-p) * K ≤ c ^ p * K + δ / 8 := by
    have h1 := (abs_lt.mp hηκ).2
    have h2 : (1 + -2 * η) ^ (-p) ≤ 1 + δ / (8 * c ^ p * (K + 1)) := by
      linarith [min_le_right 1 (δ / (8 * c ^ p * (K + 1)))]
    have h3 : c ^ p * (δ / (8 * c ^ p * (K + 1))) * K ≤ δ / 8 := by
      rw [show c ^ p * (δ / (8 * c ^ p * (K + 1))) * K = δ / 8 * (K / (K + 1)) by
        field_simp]
      have : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    calc c ^ p * (1 + -2 * η) ^ (-p) * K ≤ c ^ p * (1 + δ / (8 * c ^ p * (K + 1))) * K := by
          gcongr
      _ = c ^ p * K + c ^ p * (δ / (8 * c ^ p * (K + 1))) * K := by ring
      _ ≤ _ := by linarith
  set ε := δ / (16 * c ^ p) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨t₀, ht₀⟩ := markedExitTail d hd lam hlam hsub hx hε0
  obtain ⟨A₀, hA₀⟩ := eventually_lowerExitTail_le d hd lam hlam hsub hx hη0
    (ε := δ / 4) (by positivity)
  set A := max A₀ (Real.log (max 1 (t₀ * c / (1 - 2 * η))) / r) with hA
  have h12η : 0 < 1 - 2 * η := by linarith
  set t := (1 - 2 * η) * Real.exp (r * A) / c with ht
  have htt₀ : t₀ ≤ t := by
    have hle : Real.log (max 1 (t₀ * c / (1 - 2 * η))) ≤ r * A := by
      rw [← div_le_iff₀' hr0]
      exact le_max_right _ _
    have hexp : max 1 (t₀ * c / (1 - 2 * η)) ≤ Real.exp (r * A) := by
      calc max 1 (t₀ * c / (1 - 2 * η)) = Real.exp (Real.log (max 1 (t₀ * c / (1 - 2 * η)))) :=
            (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.mpr hle
    have h1 : t₀ * c / (1 - 2 * η) ≤ Real.exp (r * A) := (le_max_right _ _).trans hexp
    rw [ht, le_div_iff₀ hc0]
    rw [div_le_iff₀ h12η] at h1
    linarith
  set θ := δ * η / (8 * Real.exp (s * x) * Real.exp ((s - r) * A)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθval : θ * Real.exp (s * x) * Real.exp (s * A) * Real.exp (-(r * A)) / η = δ / 8 := by
    have he : Real.exp (s * A) * Real.exp (-(r * A)) = Real.exp ((s - r) * A) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hθ, mul_assoc _ (Real.exp (s * A)), he]
    field_simp
  -- the eventual estimates
  have hbar := tendsto_barrier hr0 A
  filter_upwards [hA₀ A (le_max_left _ _),
    (tendsto_rpow_mul_measure_subBadSet d hd lam hlam hsub (x := x) hθ0 A).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / 8 by positivity)),
    hbar.eventually (ht₀ t htt₀), hbar.eventually_ge_atTop x, eventually_ge_atTop 1]
    with n hZ hbad htail hxL hn1
  set L := Real.log n / r - A with hL
  have hL0 : 0 ≤ L := hx.trans hxL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnp : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn0.le p
  have heL : Real.exp (r * L) = n * Real.exp (-(r * A)) := exp_rhoMinus_barrier hr0 hn1 A
  have hsL : Real.exp (s * L) = (n : ℝ) ^ p * Real.exp (-(s * A)) :=
    exp_rhoPlus_barrier hr0 hn1 A
  -- the four sets
  set S₁ := {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω} with hS₁
  set S₂ := subBadSet d lam θ L x with hS₂
  set S₃ := {ω | ENNReal.ofReal t < subMarkedExitSum d lam L x ω} with hS₃
  set S₄ := {ω | ENNReal.ofReal (η * n) ≤ ENNReal.ofReal (Real.exp (r * L) * θ) *
    subExitWeight r L x ω} with hS₄
  have he : Real.exp (-(r * A)) * Real.exp (r * A) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEct : Real.exp (r * L) * c * t = (1 - 2 * η) * n := by
    rw [ht, heL, mul_div_assoc', div_eq_iff hc0.ne']
    linear_combination ((n : ℝ) * c * (1 - 2 * η)) * he
  have hsub4 : {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω} ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hnot
    simp only [hS₁, hS₃, hS₄, Set.mem_ofPred_eq, not_lt, not_le] at h1 h3 h4
    have hM := exitSubtreeProgeny_le_of_not_mem_subBadSet hc0.le h2
    have hsplit := firstNegativeProgeny_eq_lowerExitProgeny_add_exitSubtreeProgeny hL0 x ω
    have hlt : firstNegativeProgeny x ω ≤ (n : ℝ≥0∞) := by
      rw [hsplit]
      calc lowerExitProgeny L x ω + exitSubtreeProgeny L x ω ≤
            ENNReal.ofReal (η * n) + ENNReal.ofReal (Real.exp (r * L)) *
              (ENNReal.ofReal c * subMarkedExitSum d lam L x ω +
                ENNReal.ofReal θ * subExitWeight r L x ω) := add_le_add h1 hM
        _ = ENNReal.ofReal (η * n) + ENNReal.ofReal (Real.exp (r * L) * c) *
              subMarkedExitSum d lam L x ω +
            ENNReal.ofReal (Real.exp (r * L) * θ) * subExitWeight r L x ω := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
            ring
        _ ≤ ENNReal.ofReal (η * n) + ENNReal.ofReal (Real.exp (r * L) * c) *
              ENNReal.ofReal t + ENNReal.ofReal (η * n) := by
            gcongr
        _ = ENNReal.ofReal (η * n + (1 - 2 * η) * n + η * n) := by
            rw [← ENNReal.ofReal_mul (by positivity), hEct, ENNReal.ofReal_add (by positivity)
              (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = (n : ℝ≥0∞) := by
            rw [show η * n + (1 - 2 * η) * n + η * n = (n : ℝ) by ring, ENNReal.ofReal_natCast]
    exact absurd hω (not_lt.mpr hlt)
  have hP4 := measureReal_le_add_four P hsub4
  have hmarkov : (P S₄).toReal ≤ Real.exp (r * L) * θ * Real.exp (s * (x - L)) / (η * n) :=
    measureReal_exitWeight_le d hd lam hlam hsub (by positivity) (by positivity)
  have htail' : (n : ℝ) ^ p * (P S₃).toReal ≤ c ^ p * K + δ / 4 := by
    have h1 := (abs_le.mp htail).2
    have htp : t ^ p * Real.exp (s * L) * (P S₃).toReal ≤ K + ε := by linarith
    have hkey : (n : ℝ) ^ p = c ^ p * (1 + -2 * η) ^ (-p) * (t ^ p * Real.exp (s * L)) := by
      rw [hsL, ht, Real.div_rpow (by positivity) hc0.le, Real.mul_rpow h12η.le (by positivity),
        ← Real.exp_mul, show r * A * p = s * A by rw [← hrp]; ring,
        show (1 : ℝ) + -2 * η = 1 - 2 * η by ring, Real.rpow_neg h12η.le]
      field_simp
      rw [← Real.exp_add]
      simp
    rw [hkey]
    have hpos : 0 ≤ c ^ p * (1 + -2 * η) ^ (-p) :=
      mul_nonneg hcp.le (Real.rpow_nonneg (by linarith) _)
    calc c ^ p * (1 + -2 * η) ^ (-p) * (t ^ p * Real.exp (s * L)) * (P S₃).toReal =
          c ^ p * (1 + -2 * η) ^ (-p) * (t ^ p * Real.exp (s * L) * (P S₃).toReal) := by ring
      _ ≤ c ^ p * (1 + -2 * η) ^ (-p) * (K + ε) := mul_le_mul_of_nonneg_left htp hpos
      _ = c ^ p * (1 + -2 * η) ^ (-p) * K + c ^ p * (1 + -2 * η) ^ (-p) * ε := by ring
      _ ≤ (c ^ p * K + δ / 8) + c ^ p * 2 * ε := by
          gcongr
      _ = c ^ p * K + δ / 4 := by
          rw [hε]
          field_simp
          ring
  have hm4 : (n : ℝ) ^ p * (P S₄).toReal ≤ δ / 8 := by
    calc (n : ℝ) ^ p * (P S₄).toReal ≤
          (n : ℝ) ^ p * (Real.exp (r * L) * θ * Real.exp (s * (x - L)) / (η * n)) :=
          mul_le_mul_of_nonneg_left hmarkov hnp
      _ = θ * Real.exp (s * x) * Real.exp (s * A) * Real.exp (-(r * A)) / η := by
          have hsxL : Real.exp (s * (x - L)) = Real.exp (s * x) / Real.exp (s * L) := by
            rw [← Real.exp_sub]
            congr 1
            ring
          rw [hsxL, hsL, heL]
          have hnp0 : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
          field_simp [hnp0.ne']
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = δ / 8 := hθval
  calc (n : ℝ) ^ p * (P {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal ≤
        (n : ℝ) ^ p * ((P S₁).toReal + (P S₂).toReal + (P S₃).toReal + (P S₄).toReal) :=
        mul_le_mul_of_nonneg_left hP4 hnp
    _ = (n : ℝ) ^ p * (P S₁).toReal + (n : ℝ) ^ p * (P S₂).toReal +
        (n : ℝ) ^ p * (P S₃).toReal + (n : ℝ) ^ p * (P S₄).toReal := by ring
    _ ≤ δ / 4 + δ / 8 + (c ^ p * K + δ / 4) + δ / 8 :=
        add_le_add (add_le_add (add_le_add hZ hbad.le) htail') hm4
    _ < b := by rw [hδ]; linarith

/-- The lower half of the leaf-tail limit. -/
private theorem leafTail_eventually_gt (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) {a : ℝ}
    (ha : a < subcriticalLeafLimit d hd lam hlam hsub x) :
    ∀ᶠ n : ℕ in atTop, a < (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) with hP
  set r := sharedShiftRhoMinus d lam with hr
  set s := sharedShiftRhoPlus d lam with hs
  set p := s / r with hp
  set c := subcriticalHighStartConstant d lam with hc
  set K := subcriticalLiuConstant d hd lam hlam hsub * Real.exp (s * x) *
    subcriticalExitHarmonic d lam x with hK
  have hc0 : 0 < c := subcriticalHighStartConstant_pos d hd hlam hsub
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg (subcriticalLiuConstant_pos d hd lam hlam hsub).le
    (Real.exp_pos _).le) (subcriticalExitHarmonic_nonneg d hd hlam hsub hx)
  have hrp : r * p = s := by rw [hp]; field_simp
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc0 p
  have hlim : subcriticalLeafLimit d hd lam hlam hsub x = c ^ p * K := rfl
  set δ := c ^ p * K - a with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨η, hη0, -, hηκ⟩ := exists_eta (p := p) (σ := 1)
    (κ := min 1 (δ / (8 * c ^ p * (K + 1)))) (lt_min one_pos (by positivity))
  have h1η : 0 < 1 + η := by linarith
  have hη1 : (1 + 1 * η) ^ (-p) ≤ 2 := by
    have := (abs_lt.mp hηκ).2
    linarith [min_le_left 1 (δ / (8 * c ^ p * (K + 1)))]
  have hη2 : c ^ p * K - δ / 8 ≤ c ^ p * (1 + 1 * η) ^ (-p) * K := by
    have h1 := (abs_lt.mp hηκ).1
    have h2 : 1 - δ / (8 * c ^ p * (K + 1)) ≤ (1 + 1 * η) ^ (-p) := by
      linarith [min_le_right 1 (δ / (8 * c ^ p * (K + 1)))]
    have h3 : c ^ p * (δ / (8 * c ^ p * (K + 1))) * K ≤ δ / 8 := by
      rw [show c ^ p * (δ / (8 * c ^ p * (K + 1))) * K = δ / 8 * (K / (K + 1)) by
        field_simp]
      have : K / (K + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    calc c ^ p * K - δ / 8 ≤ c ^ p * K - c ^ p * (δ / (8 * c ^ p * (K + 1))) * K := by
          linarith
      _ = c ^ p * (1 - δ / (8 * c ^ p * (K + 1))) * K := by ring
      _ ≤ _ := by gcongr
  set ε := δ / (16 * c ^ p) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨t₀, ht₀⟩ := markedExitTail d hd lam hlam hsub hx hε0
  set A := Real.log (max 1 (t₀ * c / (1 + η))) / r with hA
  set t := (1 + η) * Real.exp (r * A) / c with ht
  have htt₀ : t₀ ≤ t := by
    have hexp : max 1 (t₀ * c / (1 + η)) = Real.exp (r * A) := by
      rw [hA, mul_div_cancel₀ _ hr0.ne',
        Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    have h1 : t₀ * c / (1 + η) ≤ Real.exp (r * A) := hexp ▸ le_max_right _ _
    rw [ht, le_div_iff₀ hc0]
    rw [div_le_iff₀ h1η] at h1
    linarith
  set θ := δ * η / (8 * Real.exp (s * x) * Real.exp ((s - r) * A)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθval : θ * Real.exp (s * x) * Real.exp (s * A) * Real.exp (-(r * A)) / η = δ / 8 := by
    have he : Real.exp (s * A) * Real.exp (-(r * A)) = Real.exp ((s - r) * A) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hθ, mul_assoc _ (Real.exp (s * A)), he]
    field_simp
  have hbar := tendsto_barrier hr0 A
  filter_upwards [(tendsto_rpow_mul_measure_subBadSet d hd lam hlam hsub (x := x) hθ0 A).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / 8 by positivity)),
    hbar.eventually (ht₀ t htt₀), hbar.eventually_ge_atTop x, eventually_ge_atTop 1]
    with n hbad htail hxL hn1
  set L := Real.log n / r - A with hL
  have hL0 : 0 ≤ L := hx.trans hxL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnp : 0 ≤ (n : ℝ) ^ p := Real.rpow_nonneg hn0.le p
  have heL : Real.exp (r * L) = n * Real.exp (-(r * A)) := exp_rhoMinus_barrier hr0 hn1 A
  have hsL : Real.exp (s * L) = (n : ℝ) ^ p * Real.exp (-(s * A)) :=
    exp_rhoPlus_barrier hr0 hn1 A
  set S₂ := subBadSet d lam θ L x with hS₂
  set S₃ := {ω | ENNReal.ofReal t < subMarkedExitSum d lam L x ω} with hS₃
  set S₄ := {ω | ENNReal.ofReal (η * n) ≤ ENNReal.ofReal (Real.exp (r * L) * θ) *
    subExitWeight r L x ω} with hS₄
  have he : Real.exp (-(r * A)) * Real.exp (r * A) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hEct : Real.exp (r * L) * c * t = (1 + η) * n := by
    rw [ht, heL, mul_div_assoc', div_eq_iff hc0.ne']
    linear_combination ((n : ℝ) * c * (1 + η)) * he
  have hsub3 : S₃ ⊆ {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω} ∪ S₂ ∪ S₄ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h4⟩ := hnot
    simp only [hS₃, hS₄, Set.mem_ofPred_eq, not_lt, not_le] at hω h1 h4
    have hM := le_exitSubtreeProgeny_of_not_mem_subBadSet hθ0.le h2
    have hsplit := firstNegativeProgeny_eq_lowerExitProgeny_add_exitSubtreeProgeny hL0 x ω
    have hMN : exitSubtreeProgeny L x ω ≤ (n : ℝ≥0∞) :=
      (le_add_self.trans_eq hsplit.symm).trans h1
    have hlt : ENNReal.ofReal (Real.exp (r * L) * c) * subMarkedExitSum d lam L x ω <
        ENNReal.ofReal (Real.exp (r * L) * c) * ENNReal.ofReal t := by
      calc ENNReal.ofReal (Real.exp (r * L) * c) * subMarkedExitSum d lam L x ω =
            ENNReal.ofReal (Real.exp (r * L)) *
              (ENNReal.ofReal c * subMarkedExitSum d lam L x ω) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        _ ≤ exitSubtreeProgeny L x ω + ENNReal.ofReal (Real.exp (r * L)) *
              (ENNReal.ofReal θ * subExitWeight r L x ω) := hM
        _ = exitSubtreeProgeny L x ω + ENNReal.ofReal (Real.exp (r * L) * θ) *
              subExitWeight r L x ω := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
        _ < (n : ℝ≥0∞) + ENNReal.ofReal (η * n) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hMN)
              hMN h4
        _ = ENNReal.ofReal (Real.exp (r * L) * c) * ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_mul (by positivity), hEct, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_add (Nat.cast_nonneg n) (by positivity)]
            congr 1
            ring
    have hpos : ENNReal.ofReal (Real.exp (r * L) * c) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) hc0)).ne'
    have := (ENNReal.mul_lt_mul_iff_right hpos ENNReal.ofReal_ne_top).mp hlt
    exact absurd hω (not_lt.mpr this.le)
  have hP3 := measureReal_le_add_three P hsub3
  have hmarkov : (P S₄).toReal ≤ Real.exp (r * L) * θ * Real.exp (s * (x - L)) / (η * n) :=
    measureReal_exitWeight_le d hd lam hlam hsub (by positivity) (by positivity)
  have htail' : c ^ p * K - δ / 4 ≤ (n : ℝ) ^ p * (P S₃).toReal := by
    have h1 := (abs_le.mp htail).1
    have htp : K - ε ≤ t ^ p * Real.exp (s * L) * (P S₃).toReal := by linarith
    have hkey : (n : ℝ) ^ p = c ^ p * (1 + 1 * η) ^ (-p) * (t ^ p * Real.exp (s * L)) := by
      rw [hsL, ht, Real.div_rpow (by positivity) hc0.le, Real.mul_rpow h1η.le (by positivity),
        ← Real.exp_mul, show r * A * p = s * A by rw [← hrp]; ring, one_mul,
        Real.rpow_neg h1η.le]
      field_simp
      rw [← Real.exp_add]
      simp
    rw [hkey]
    have hpos : 0 ≤ c ^ p * (1 + 1 * η) ^ (-p) :=
      mul_nonneg hcp.le (Real.rpow_nonneg (by linarith) _)
    calc c ^ p * K - δ / 4 ≤ (c ^ p * K - δ / 8) - c ^ p * 2 * ε := by
          rw [hε]
          field_simp
          linarith
      _ ≤ c ^ p * (1 + 1 * η) ^ (-p) * K - c ^ p * (1 + 1 * η) ^ (-p) * ε := by
          have : c ^ p * (1 + 1 * η) ^ (-p) * ε ≤ c ^ p * 2 * ε := by gcongr
          linarith
      _ = c ^ p * (1 + 1 * η) ^ (-p) * (K - ε) := by ring
      _ ≤ c ^ p * (1 + 1 * η) ^ (-p) * (t ^ p * Real.exp (s * L) * (P S₃).toReal) :=
          mul_le_mul_of_nonneg_left htp hpos
      _ = _ := by ring
  have hm4 : (n : ℝ) ^ p * (P S₄).toReal ≤ δ / 8 := by
    calc (n : ℝ) ^ p * (P S₄).toReal ≤
          (n : ℝ) ^ p * (Real.exp (r * L) * θ * Real.exp (s * (x - L)) / (η * n)) :=
          mul_le_mul_of_nonneg_left hmarkov hnp
      _ = θ * Real.exp (s * x) * Real.exp (s * A) * Real.exp (-(r * A)) / η := by
          have hsxL : Real.exp (s * (x - L)) = Real.exp (s * x) / Real.exp (s * L) := by
            rw [← Real.exp_sub]
            congr 1
            ring
          rw [hsxL, hsL, heL]
          have hnp0 : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn0 p
          field_simp [hnp0.ne']
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = δ / 8 := hθval
  have hfin : (n : ℝ) ^ p * (P S₃).toReal ≤
      (n : ℝ) ^ p * (P {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal +
        (n : ℝ) ^ p * (P S₂).toReal + (n : ℝ) ^ p * (P S₄).toReal := by
    have := mul_le_mul_of_nonneg_left hP3 hnp
    linarith
  rw [hδ] at htail' hbad hm4
  linarith

/-! ## The leaf and progeny limits -/

/-- The normalized leaf tail converges at every nonnegative start. -/
private theorem tendsto_leafTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | (n : ℝ≥0∞) < firstNegativeProgeny x ω}).toReal)
      atTop (𝓝 (subcriticalLeafLimit d hd lam hlam hsub x)) :=
  tendsto_order.2 ⟨fun _ ha => leafTail_eventually_gt d hd lam hlam hsub hx ha,
    fun _ hb => leafTail_eventually_lt d hd lam hlam hsub hx hb⟩

private theorem tendsto_ratio_rpow (d : ℕ) (hd : 2 ≤ d) (p : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / ((1 + (d - 1) * n : ℕ) : ℝ)) ^ p) atTop
      (𝓝 ((((d : ℝ) - 1)⁻¹) ^ p)) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlin : Tendsto (fun n : ℕ => (n : ℝ) / ((1 + (d - 1) * n : ℕ) : ℝ)) atTop
      (𝓝 (((d : ℝ) - 1)⁻¹)) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹ + ((d : ℝ) - 1)) atTop (𝓝 ((d : ℝ) - 1)) := by
      simpa using h1.add_const ((d : ℝ) - 1)
    have h3 := h2.inv₀ hc.ne'
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    push_cast
    rw [hd1]
    field_simp
  exact hlin.rpow_const (Or.inl (inv_pos.mpr hc).ne')

/-- The normalized progeny tail converges at every nonnegative start, with a positive constant
times Feller's renewal function and the exponential start tilt. -/
theorem exists_tendsto_progenyTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalDaryProgenyTailStart d hd lam hlam hsub x n)
        atTop (𝓝 (K * subcriticalDaryRenewalFunction d lam x *
          Real.exp (sharedShiftRhoPlus d lam * x))) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨(((d : ℝ) - 1)⁻¹) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
    (subcriticalHighStartConstant d lam ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      subcriticalLiuConstant d hd lam hlam hsub *
      ((2 * sharedShiftRhoPlus d lam + lam - 1) / (lam + sharedShiftRhoPlus d lam))), ?_,
    fun x hx => ?_⟩
  · have hc0 := subcriticalHighStartConstant_pos d hd hlam hsub
    have hH := subcriticalLiuConstant_pos d hd lam hlam hsub
    have hκ := subcriticalExitFactor_pos d hd hlam hsub
    exact mul_pos (Real.rpow_pos_of_pos (inv_pos.mpr hc) _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hc0 _) hH) hκ)
  have hm : Tendsto (fun n : ℕ => 1 + (d - 1) * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 1 + (d - 1) * n from
      le_add_left (Nat.le_mul_of_pos_left n (by omega))) tendsto_id
  have hleaf := (tendsto_leafTail d hd lam hlam hsub hx).comp hm
  have hprod := (tendsto_ratio_rpow d hd
    (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam)).mul hleaf
  have hval : (((d : ℝ) - 1)⁻¹) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      subcriticalLeafLimit d hd lam hlam hsub x =
      (((d : ℝ) - 1)⁻¹) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
        (subcriticalHighStartConstant d lam ^
          (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalLiuConstant d hd lam hlam hsub *
          ((2 * sharedShiftRhoPlus d lam + lam - 1) / (lam + sharedShiftRhoPlus d lam))) *
        subcriticalDaryRenewalFunction d lam x * Real.exp (sharedShiftRhoPlus d lam * x) := by
    unfold subcriticalLeafLimit
    rw [subcriticalExitHarmonic_eq d hd hlam hsub hx]
    ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hM : (0 : ℝ) < ((1 + (d - 1) * n : ℕ) : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hMp : ((1 + (d - 1) * n : ℕ) : ℝ) ^
      (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) ≠ 0 :=
    (Real.rpow_pos_of_pos hM _).ne'
  simp only [Function.comp_apply]
  rw [progenyTail_eq_leafTail d hd lam hlam hsub x n, Real.div_rpow hn0 hM.le,
    div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hMp]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
