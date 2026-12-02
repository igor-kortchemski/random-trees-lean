/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxBoxMoment
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLeaves
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw

/-!
# Lower exits before the subcritical AHZ barrier

Implementation helpers for the subcritical fixed-start AHZ asymptotic. Every first strict lower
exit with all strict ancestors in `[0, L]` is a child of a particle whose whole ancestral path stays
in `[0, L + 1)`, so with litters of size `d` the lower exits number at most `d` times the box count.
The top moment of the box count, `k > ρ₊ / ρ₋`, and Markov's inequality show that at the barrier
`L_{n,A} = log n / ρ₋ - A` the lower exits are negligible at the scale `n^{-ρ₊/ρ₋}` once `A` is
large ([AidekonHuZindy2013], proof of Theorem 1(ii), upper bound, via Lemma 19(i) without the
good/bad split).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Inputs on the law -/

-- Adapted from the private `subcriticalDaryLaw_intensity_Ici_ne_zero` of
-- `SubcriticalProgenyEstimates`.
private theorem intensity_Ici_two_ne_zero (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) (Set.Ici 2) ≠ 0 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by simp [offspringMean]
  change intensity (sharedShiftLaw (Measure.dirac d) (expMeasure 1) (expMeasure lam))
    (Set.Ici 2) ≠ 0
  rw [intensity_sharedShiftLaw, hmean, Measure.smul_apply, smul_eq_mul]
  refine mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) ?_
  have hmeas : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
  rw [Measure.map_apply hmeas measurableSet_Ici]
  have hsub3 : Set.Ici (3 : ℝ) ×ˢ Set.Iic (1 : ℝ) ⊆
      (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' Set.Ici 2 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha' : (3 : ℝ) ≤ a := ha
    have hb' : b ≤ 1 := hb
    show (2 : ℝ) ≤ a - b
    linarith
  have hA : expMeasure (1 : ℝ) (Set.Ici 3) ≠ 0 := by
    have hc : expMeasure (1 : ℝ) (Set.Iic 3) < 1 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp only [show (0 : ℝ) ≤ 3 by norm_num, ↓reduceIte]
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (by linarith [Real.exp_pos (-(1 * 3))])
    have hcompl : expMeasure (1 : ℝ) (Set.Iic 3)ᶜ = 1 - expMeasure (1 : ℝ) (Set.Iic 3) :=
      prob_compl_eq_one_sub measurableSet_Iic
    have hsubset : (Set.Iic (3 : ℝ))ᶜ ⊆ Set.Ici 3 := by
      intro y hy
      have hy' : ¬y ≤ 3 := hy
      exact (le_of_not_ge hy')
    have hpos : 0 < expMeasure (1 : ℝ) (Set.Iic 3)ᶜ := by
      rw [hcompl]
      exact tsub_pos_of_lt hc
    exact (lt_of_lt_of_le hpos (measure_mono hsubset)).ne'
  have hB : expMeasure lam (Set.Iic 1) ≠ 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hlam]
    simp only [zero_le_one, ↓reduceIte]
    have h := Real.exp_lt_one_iff.mpr (show -(lam * 1) < 0 by linarith)
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hprod : 0 < ((expMeasure (1 : ℝ)).prod (expMeasure lam))
      (Set.Ici (3 : ℝ) ×ˢ Set.Iic (1 : ℝ)) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos hA hB
  exact (lt_of_lt_of_le hprod (measure_mono hsub3)).ne'

private theorem box_top_moment (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∃ m : ℕ, sharedShiftRhoPlus d lam < ((m : ℝ) + 1) * sharedShiftRhoMinus d lam ∧
      ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ L : ℝ, 0 ≤ L → ∀ z : ℝ,
        (∫⁻ ω, (∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ico 0 L) z ω) k).card :
          ℝ≥0∞)) ^ (m + 1) ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) ≤
        ENNReal.ofReal (Ck * Real.exp ((((m : ℝ) + 1) * sharedShiftRhoMinus d lam -
          sharedShiftRhoPlus d lam) * L) * Real.exp (sharedShiftRhoPlus d lam * z)) := by
  obtain ⟨hr0, hrs, hs1, hsum, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hEm := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inl rfl)
  have hEp := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inr rfl)
  obtain ⟨m, hm, Ck, hCk, hmom⟩ := exists_box_top_moment
    (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub) hr0 hrs (by linarith) hEm.le hEp.le
    (fun θ h1 h2 => expIntensity_lt_one d hd lam hlam hsub h1 h2)
    (fun θ h0 h1 => by
      rw [law_expIntensity d hd lam hlam hsub ⟨by linarith, h1⟩]
      exact ENNReal.ofReal_ne_top)
    (intensity_Ici_two_ne_zero d hd lam hlam hsub)
  refine ⟨m, hm, Ck, hCk, fun L hL z => ?_⟩
  have hmeas : ∀ n, Measurable (exitCount (Ico 0 L) (Ico 0 L) n z) := by
    intro n
    have hmx : Measurable (fun ω : ReproductionField => (z, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_exitCount measurableSet_Ico measurableSet_Ico n).comp hmx
  exact lintegral_tsum_exit_pow_le (Ico 0 L) (Ico 0 L) z (m + 1) hmeas (fun n => hmom L hL n z)

/-! ## Lower exits are children of box particles -/

-- Adapted from the private `fixedStart_present_append` of `CriticalFixedStartAHZAuxDecomposition`.
private theorem present_append_desc (ω : ReproductionField) (w v : Address) :
    Present (tree ω) (w ++ v) ↔
      Present (tree ω) w ∧ Present (tree (criticalDescendantField ω w)) v := by
  induction w generalizing ω with
  | nil => simp
  | cons j w ih =>
    simp only [List.cons_append, present_cons, degree_tree, criticalDescendantField_cons]
    constructor
    · rintro ⟨hj1, hj2, h⟩
      rw [child_tree_eq ω ⟨hj1, hj2⟩, ih] at h
      exact ⟨⟨hj1, hj2, by rw [child_tree_eq ω ⟨hj1, hj2⟩]; exact h.1⟩, h.2⟩
    · rintro ⟨⟨hj1, hj2, h⟩, h'⟩
      refine ⟨hj1, hj2, ?_⟩
      rw [child_tree_eq ω ⟨hj1, hj2⟩] at h ⊢
      exact (ih _).2 ⟨h, h'⟩

private theorem card_lowerExit_succ_le {d : ℕ} {L x : ℝ} {ω : ReproductionField}
    (hdeg : ∀ u, (ω u).1 = d) (n : ℕ) :
    ((generation (tree ω) (n + 1)).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Icc 0 L) ∧ position x ω u < 0)).card ≤
      d * (testedGeneration ω (ExitAt (Ico 0 (L + 1)) (Ico 0 (L + 1)) x ω) n).card := by
  set B := testedGeneration ω (ExitAt (Ico 0 (L + 1)) (Ico 0 (L + 1)) x ω) n
  have hsub : (generation (tree ω) (n + 1)).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Icc 0 L) ∧ position x ω u < 0) ⊆
      (B ×ˢ Finset.Icc 1 d).image (fun p => p.1 ++ [p.2]) := by
    intro u hu
    rw [Finset.mem_filter, mem_generation] at hu
    obtain ⟨⟨hpres, hlen⟩, hanc, -⟩ := hu
    have hne : u ≠ [] := by
      intro h
      rw [h] at hlen
      simp at hlen
    set v := u.dropLast with hv
    set j := u.getLast hne with hj
    have hu_eq : v ++ [j] = u := List.dropLast_append_getLast hne
    have hvlen : v.length = n := by
      rw [hv, List.length_dropLast, hlen]
      rfl
    have htake (k : ℕ) (hk : k ≤ n) : v.take k = u.take k := by
      rw [← hu_eq, List.take_append_of_le_length (by omega)]
    refine Finset.mem_image.mpr ⟨(v, j), Finset.mem_product.mpr ⟨?_, ?_⟩, hu_eq⟩
    · -- the parent stays in the box
      have hpv : Present (tree ω) v := by
        rw [← hu_eq] at hpres
        exact ((present_append_desc ω v [j]).mp hpres).1
      simp only [B, testedGeneration, Finset.mem_filter, mem_generation]
      refine ⟨⟨hpv, hvlen⟩, ?_, ?_⟩
      · intro k hk
        rw [htake k (by omega)]
        have h := hanc k (by omega)
        exact ⟨h.1, by linarith [h.2]⟩
      · have h := hanc n (by omega)
        have hvn : u.take n = v := by
          rw [← htake n le_rfl, List.take_of_length_le (by omega)]
        rw [hvn] at h
        exact ⟨h.1, by linarith [h.2]⟩
    · -- the last letter is a child index
      rw [← hu_eq] at hpres
      have h := ((present_append_desc ω v [j]).mp hpres).2
      rw [present_cons, degree_tree, criticalDescendantField_apply, List.append_nil,
        hdeg v] at h
      exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩
  calc _ ≤ ((B ×ˢ Finset.Icc 1 d).image (fun p => p.1 ++ [p.2])).card := Finset.card_le_card hsub
    _ ≤ (B ×ˢ Finset.Icc 1 d).card := Finset.card_image_le
    _ = d * B.card := by
        rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- From a nonnegative start, the lower exits before `L` number at most `d` times the box count
of `[0, L + 1)`. -/
private theorem lowerExitProgeny_le_mul {d : ℕ} {L x : ℝ} (hx : 0 ≤ x) {ω : ReproductionField}
    (hdeg : ∀ u, (ω u).1 = d) :
    lowerExitProgeny L x ω ≤ d * ∑' k,
      ((testedGeneration ω (ExitAt (Ico 0 (L + 1)) (Ico 0 (L + 1)) x ω) k).card : ℝ≥0∞) := by
  unfold lowerExitProgeny
  set f : ℕ → ℝ≥0∞ := fun n => (((generation (tree ω) n).filter fun u =>
    (∀ k < u.length, position x ω (u.take k) ∈ Icc 0 L) ∧ position x ω u < 0).card : ℝ≥0∞)
  have hsplit : ∑' n, f n = f 0 + ∑' n, f (n + 1) := by
    have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
    simpa only [Finset.sum_range_one] using h
  have h0 : f 0 = 0 := by
    simp only [f, Nat.cast_eq_zero, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    rw [Finset.mem_filter, mem_generation] at hu
    have hu0 : u = [] := List.length_eq_zero_iff.mp hu.1.2
    subst hu0
    exact absurd hu.2.2 (not_lt.mpr (by simpa using hx))
  rw [hsplit, h0, zero_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  simp only [f]
  exact_mod_cast card_lowerExit_succ_le hdeg n

/-! ## Negligibility at the AHZ barrier -/

private theorem rpow_mul_exp_barrier {r s : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (A : ℝ)
    (m : ℕ) :
    (n : ℝ) ^ (s / r) * Real.exp ((((m : ℝ) + 1) * r - s) * (Real.log n / r - A)) =
      (n : ℝ) ^ (m + 1) * Real.exp (-((((m : ℝ) + 1) * r - s) * A)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0, ← Real.exp_add]
  have h : Real.log n * (s / r) + (((m : ℝ) + 1) * r - s) * (Real.log n / r - A) =
      ((m + 1 : ℕ) : ℝ) * Real.log n + -((((m : ℝ) + 1) * r - s) * A) := by
    push_cast
    field_simp
    ring
  rw [h, Real.exp_add, Real.exp_nat_mul, Real.exp_log hn0]

/-- The lower exits before the barrier `L_{n,A}` are negligible: for every `η, ε > 0` there is
`A₀` such that for every `A ≥ A₀`, eventually `n^{ρ₊/ρ₋} P(Z[0, L_{n,A}] > η n) ≤ ε`. -/
theorem eventually_lowerExitTail_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) {η : ℝ} (hη : 0 < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
        (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
          {ω | ENNReal.ofReal (η * n) <
            lowerExitProgeny (Real.log n / sharedShiftRhoMinus d lam - A) x ω}).toReal ≤ ε := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  obtain ⟨m, hm, Ck, hCk, hmom⟩ := box_top_moment d hd lam hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  set γ := ((m : ℝ) + 1) * r - s with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  set D := (d : ℝ) ^ (m + 1) * Ck * Real.exp γ * Real.exp (s * x) / η ^ (m + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  -- choice of A₀
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, D * Real.exp (-(γ * A₀)) ≤ ε := by
    refine ⟨Real.log (max 1 (D / ε)) / γ, ?_⟩
    have hmax : 0 < max 1 (D / ε) := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [show γ * (Real.log (max 1 (D / ε)) / γ) = Real.log (max 1 (D / ε)) by field_simp,
      Real.exp_neg, Real.exp_log hmax, ← div_eq_mul_inv, div_le_iff₀ hmax]
    calc D = D / ε * ε := by field_simp
      _ ≤ max 1 (D / ε) * ε := by gcongr; exact le_max_right _ _
      _ = ε * max 1 (D / ε) := mul_comm _ _
  refine ⟨A₀, fun A hA => ?_⟩
  have hbar : Tendsto (fun n : ℕ => Real.log n / r - A) atTop atTop :=
    tendsto_atTop_add_const_right _ (-A)
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hr0)
  filter_upwards [hbar.eventually_ge_atTop 0, eventually_ge_atTop 1] with n hL hn1
  set L := Real.log n / r - A with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hηn : 0 < η * n := mul_pos hη hn0
  -- the box count and its moment
  set N : ReproductionField → ℝ≥0∞ := fun ω =>
    ∑' k, ((testedGeneration ω (ExitAt (Ico 0 (L + 1)) (Ico 0 (L + 1)) x ω) k).card : ℝ≥0∞)
  have hNm : Measurable N := by
    have h := fun k => (measurable_exitCount (box := Ico 0 (L + 1)) (exit := Ico 0 (L + 1))
      measurableSet_Ico measurableSet_Ico k).comp
        (measurable_const.prodMk measurable_id : Measurable fun ω : ReproductionField => (x, ω))
    have heq : N = fun ω => ⨆ k, exitCount (Ico 0 (L + 1)) (Ico 0 (L + 1)) k x ω := by
      funext ω
      exact (iSup_exitCount _ _ x ω).symm
    rw [heq]
    exact Measurable.iSup fun k => h k
  have hmomL := hmom (L + 1) (by linarith) x
  -- the set inclusion
  have hset : {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal (η * n) ^ (m + 1) ≤ ((d : ℝ≥0∞) * N ω) ^ (m + 1)} := by
    filter_upwards [ae_subcriticalDary_count d hd lam hlam hsub] with ω hdeg hω
    exact pow_le_pow_left' ((le_of_lt hω).trans (lowerExitProgeny_le_mul hx hdeg)) _
  have hpow0 : ENNReal.ofReal (η * n) ^ (m + 1) ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hηn).ne'
  have hpowt : ENNReal.ofReal (η * n) ^ (m + 1) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hfm : Measurable (fun ω => ((d : ℝ≥0∞) * N ω) ^ (m + 1)) :=
    (measurable_const.mul hNm).pow_const _
  have hM := meas_ge_le_lintegral_div hfm.aemeasurable (μ := P) hpow0 hpowt
  have hint : (∫⁻ ω, ((d : ℝ≥0∞) * N ω) ^ (m + 1) ∂P) ≤ ENNReal.ofReal
      ((d : ℝ) ^ (m + 1) * (Ck * Real.exp (γ * (L + 1)) * Real.exp (s * x))) := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ (hNm.pow_const _), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    exact mul_le_mul_right hmomL _
  have hbound : P {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω} ≤
      ENNReal.ofReal ((d : ℝ) ^ (m + 1) * (Ck * Real.exp (γ * (L + 1)) * Real.exp (s * x)) /
        (η * n) ^ (m + 1)) := by
    calc _ ≤ P {ω | ENNReal.ofReal (η * n) ^ (m + 1) ≤ ((d : ℝ≥0∞) * N ω) ^ (m + 1)} :=
          measure_mono_ae hset
      _ ≤ (∫⁻ ω, ((d : ℝ≥0∞) * N ω) ^ (m + 1) ∂P) / ENNReal.ofReal (η * n) ^ (m + 1) := hM
      _ ≤ ENNReal.ofReal ((d : ℝ) ^ (m + 1) * (Ck * Real.exp (γ * (L + 1)) *
          Real.exp (s * x))) / ENNReal.ofReal (η * n) ^ (m + 1) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_pow hηn.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
  have hreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  have hnp : 0 ≤ (n : ℝ) ^ (s / r) := Real.rpow_nonneg hn0.le _
  calc (n : ℝ) ^ (s / r) * (P {ω | ENNReal.ofReal (η * n) < lowerExitProgeny L x ω}).toReal ≤
        (n : ℝ) ^ (s / r) * ((d : ℝ) ^ (m + 1) * (Ck * Real.exp (γ * (L + 1)) *
          Real.exp (s * x)) / (η * n) ^ (m + 1)) := mul_le_mul_of_nonneg_left hreal hnp
    _ = D * Real.exp (-(γ * A)) := by
        have hkey := rpow_mul_exp_barrier (s := s) hr0 hn1 A m
        rw [← hγ, ← hLdef] at hkey
        have hsplit : Real.exp (γ * (L + 1)) = Real.exp γ * Real.exp (γ * L) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsplit, hD]
        have hnk : (0 : ℝ) < (n : ℝ) ^ (m + 1) := by positivity
        calc (n : ℝ) ^ (s / r) * ((d : ℝ) ^ (m + 1) * (Ck * (Real.exp γ * Real.exp (γ * L)) *
              Real.exp (s * x)) / (η * n) ^ (m + 1)) =
            (d : ℝ) ^ (m + 1) * Ck * Real.exp γ * Real.exp (s * x) / η ^ (m + 1) *
              ((n : ℝ) ^ (s / r) * Real.exp (γ * L)) / (n : ℝ) ^ (m + 1) := by
              ring
          _ = _ := by
              rw [hkey, mul_div_assoc, mul_div_cancel_left₀ _ hnk.ne']
    _ ≤ D * Real.exp (-(γ * A₀)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD0
    _ ≤ ε := hA₀

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
