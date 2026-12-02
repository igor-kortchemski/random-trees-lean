/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SurvivedGenerationTail
public import BGW.Spine.GenerationSizeBias
public import BGW.Tree.BranchingOff
public import BGW.Spine.HeightTail
public import BGW.LocallyFinite.SizeConditioning
import BGW.StableTrees.Scalar.HeightTailCutting
import all BGW.Spine.GenerationTailAux
import all BGW.Spine.GenerationTailAuxUpper
import all BGW.Spine.GenerationTailAuxLower

/-!
# Exact-size generation tails

The rounded generation interface, its cutting transfer, and tail estimates for size-conditioned
Bienaymé trees in a stable domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal BigOperators Topology

namespace BGW.Spine

/-- Ceiling implementation of the source's real generation `u n / B_n`. Its intended domain is
`1 ≤ n`, `0 < a n`, and the displayed nonnegative or positive range of `u`. Its value is zero if
`n = 0`, `u = 0`, or `a n = 0`; when `0 < a n` and `u ≤ 0`, it is also zero. No sign rule
is claimed
for arbitrary simultaneous signs. -/
noncomputable def generationLevel (a : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℕ :=
  ⌈u * (n : ℝ) / a n⌉₊

/-- Positive generation at the ceiling level implies height at least the unrounded real level,
without sign premises. Both exact-size upper-tail arguments use this inclusion. -/
theorem le_treeHeight_of_pos_generationSize (a : ℕ → ℝ) (n : ℕ) {u : ℝ} (t : PlaneTree)
    (h : 0 < t.generationSize (generationLevel a n u)) :
    u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ) := by
  have hg : generationLevel a n u ≤ t.treeHeight :=
    (PlaneTree.generationSize_pos_iff t _).mp h
  have hc : u * (n : ℝ) / a n ≤ (generationLevel a n u : ℝ) := Nat.le_ceil _
  exact hc.trans (by exact_mod_cast hg)

/-- Generation cutting: the exact target level is `g₁+g₂`, the capped reciprocal
uses the upper Kesten fragment of length `g₂`, and the lower off-spine integral uses length
`g₁`. Unequal summands cover odd targets without generation monotonicity.
Positive mass makes the conditional measure a probability law, and nonnegative `v` fixes the
threshold domain; the proof itself does not use either binder. -/
@[nolint unusedArguments]
theorem exactSizeGeneration_le_cutting {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (f : ℕ → ℝ≥0∞) (hf : ∀ ℓ q : ℕ, forestWeight μ ℓ q ≤ f ℓ)
    (n g₁ g₂ : ℕ) (_hnμ : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0)
    {v : ℝ} (_hv : 0 ≤ v) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n])
        (PlaneTree.toLocallyFinite ''
          {t | 0 < t.generationSize (g₁ + g₂) ∧
            (t.generationSize (g₁ + g₂) : ℝ) < v * a n}) ≤
      (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        ENNReal.ofReal
          (∫ T, Set.indicator {T | (generationSize T g₂ : ℝ) < v * a n}
            (fun U => (generationSize U g₂ : ℝ)⁻¹) T
            ∂treeLaw μ.toMeasure hm0 hmfin) *
        ∫⁻ k : ℕ, f k ∂spineBranchingLaw μ h.critical g₁ := by
  let hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hne : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ 1 (measurableSet_singleton 1)] using
      h.nondegenerate
  have haux := GenerationTailCutAux.exactSizeGeneration_le_cutting_aux
    h f hf n g₁ g₂ (v * a n)
  rw [cond_apply (measurableSet_sizeEvent n)]
  have hsets : sizeEvent n ∩ PlaneTree.toLocallyFinite ''
      {t | 0 < t.generationSize (g₁ + g₂) ∧
        (t.generationSize (g₁ + g₂) : ℝ) < v * a n} =
      PlaneTree.toLocallyFinite '' {t : PlaneTree | t.size = n ∧
        (0 < t.generationSize (g₁ + g₂) ∧
          (t.generationSize (g₁ + g₂) : ℝ) < v * a n)} := by
    ext T
    constructor
    · rintro ⟨hT, t, ht, rfl⟩
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hT, ht⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hA⟩, rfl⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr ht, t, hA, rfl⟩
  rw [hsets, ← GenerationTailCutAux.tsum_weight_event_aux]
  have hcap := GenerationTailCutAux.pointed_cap_eq_lintegral
    (μ := μ) hm0 hmfin hm hne g₂ (v * a n)
  calc
    _ = (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧
          (0 < t.generationSize (g₁ + g₂) ∧
            (t.generationSize (g₁ + g₂) : ℝ) < v * a n)}.indicator
            (PlaneTree.weight μ) t) := rfl
    _ ≤ (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
        ((∫⁻ T, if (BGW.LocallyFinite.generationSize T g₂ : ℝ) < v * a n then
          (BGW.LocallyFinite.generationSize T g₂ : ℝ≥0∞)⁻¹ else 0
          ∂treeLaw μ.toMeasure hm0 hmfin) *
          ∫⁻ k : ℕ, f k ∂spineBranchingLaw μ h.critical g₁) := by
      refine (mul_le_mul_of_nonneg_left haux bot_le).trans_eq ?_
      rw [hcap]
    _ = _ := by
      rw [mul_assoc]
      congr 1
      congr 1
      symm
      let A : Set Tree := {T | (BGW.LocallyFinite.generationSize T g₂ : ℝ) < v * a n}
      have hA : MeasurableSet A := by
        exact (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (measurable_generationSize g₂)) measurableSet_Iio)
      have hFm : Measurable (Set.indicator A
          (fun U : Tree => (BGW.LocallyFinite.generationSize U g₂ : ℝ)⁻¹)) :=
        (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
          (measurable_generationSize g₂)).inv.indicator hA)
      have hbound : ∀ T : Tree, ‖Set.indicator A
          (fun U : Tree => (BGW.LocallyFinite.generationSize U g₂ : ℝ)⁻¹) T‖ ≤ 1 := by
        intro T
        by_cases hT : T ∈ A
        · rw [Set.indicator_of_mem hT, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          by_cases hz : BGW.LocallyFinite.generationSize T g₂ = 0
          · simp [hz]
          · apply inv_le_one_of_one_le₀
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        · simp [Set.indicator_of_notMem hT]
      have hF : Integrable (Set.indicator A
          (fun U : Tree => (BGW.LocallyFinite.generationSize U g₂ : ℝ)⁻¹))
          (treeLaw μ.toMeasure hm0 hmfin) :=
        Integrable.mono (integrable_const (μ := treeLaw μ.toMeasure hm0 hmfin) (1 : ℝ))
          hFm.aestronglyMeasurable (by
            filter_upwards [] with T
            simpa using hbound T)
      have hfun : (fun T : Tree => ENNReal.ofReal (Set.indicator A
          (fun U : Tree => (BGW.LocallyFinite.generationSize U g₂ : ℝ)⁻¹) T)) =ᵐ[
            treeLaw μ.toMeasure hm0 hmfin]
          (fun T : Tree => if (BGW.LocallyFinite.generationSize T g₂ : ℝ) < v * a n then
            (BGW.LocallyFinite.generationSize T g₂ : ℝ≥0∞)⁻¹ else 0) := by
        filter_upwards [GenerationTailCutAux.treeLaw_generation_size_ne_zero_ae
          (μ := μ) hm0 hmfin g₂] with T hz
        have hpos : 0 < BGW.LocallyFinite.generationSize T g₂ := Nat.pos_of_ne_zero hz
        by_cases hx : (BGW.LocallyFinite.generationSize T g₂ : ℝ) < v * a n
        · simp [A, Set.indicator, hx, ENNReal.ofReal_inv_of_pos
            (show (0 : ℝ) < (BGW.LocallyFinite.generationSize T g₂ : ℝ) from by
              exact_mod_cast hpos)]
        · simp [A, Set.indicator, hx]
      calc
        _ = ∫⁻ T, ENNReal.ofReal (Set.indicator A
            (fun U : Tree => (BGW.LocallyFinite.generationSize U g₂ : ℝ)⁻¹) T)
            ∂treeLaw μ.toMeasure hm0 hmfin := by
          apply ofReal_integral_eq_lintegral_ofReal hF
          filter_upwards [] with T
          by_cases hT : T ∈ A
          · rw [Set.indicator_of_mem hT]
            exact inv_nonneg.mpr (Nat.cast_nonneg _)
          · simp [Set.indicator_of_notMem hT]
        _ = _ := lintegral_congr_ae hfun


/-- [Kortchemski2017], `thm:gen`: the uniform lower generation tail on admissible exact sizes,
with the source's positive-generation event and full range `u ≥ η`. Its proof includes the
uncapped
off-spine inverse estimate throughout that range. -/
theorem exists_exactSizeGeneration_lowerTail {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {γ η : ℝ}
    (hγ0 : 0 < γ) (hγα : γ < α - 1) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, η ≤ u → ∀ v : ℝ, 0 ≤ v →
      ∀ n : ℕ, bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | 0 < t.generationSize (generationLevel a n u) ∧
              (t.generationSize (generationLevel a n u) : ℝ) < v * a n}) ≤
          C * v ^ γ := by
  have hm := (isCritical_iff_offspringMean_eq_one μ).mp h.critical
  have hm0 : offspringMean μ.toMeasure ≠ 0 := by rw [hm]; exact one_ne_zero
  have hmfin : offspringMean μ.toMeasure ≠ ⊤ := by rw [hm]; exact ENNReal.one_ne_top
  obtain ⟨K, hK, hF⟩ := BGW.StableTrees.Scalar.exists_forestWeight_le_inverseNorming h
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨b, _, hb, _, hmass⟩ := BGW.StableTrees.Scalar.tree_size_asymp h
  obtain ⟨D, hD, hcap⟩ := exists_survivedGeneration_inverse_smallBall h hm0 hmfin
    (β := 1 + γ) (by linarith) (by linarith)
  obtain ⟨B, hB, N₁, hBnd⟩ :=
    GenerationTailAuxLower.exists_offSpine_inverseNorming_at_height h hη
  obtain ⟨S, hS, hsurv⟩ := survival_bound h (δ := η / 4) (by positivity)
  have ht := tendsto_floor_scale h (δ := η / 4) (by positivity)
  have hfloor := tendsto_generation_atTop h (δ := η / 4) (by positivity) ht
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ N₁ ≤ n ∧
      1 ≤ ⌊(η / 4) * (n : ℝ) / a n⌋₊ ∧
      1 ≤ (η / 4) * (n : ℝ) / a n ∧
      a n * survivalProb μ ⌊(η / 4) * (n : ℝ) / a n⌋₊ ≤ S := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N₁,
      hfloor.eventually_ge_atTop 1, hsurv] with n hn hN hfl hs
    have hfl' : (1 : ℝ) ≤ (⌊(η / 4) * (n : ℝ) / a n⌋₊ : ℝ) := by exact_mod_cast hfl
    have hpos := h.pos n hn
    exact ⟨hn, hN, hfl, hfl'.trans (Nat.floor_le (by positivity)), hs⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C := K * B * D * S ^ (1 + γ) / b
  let A := max 1 (a N)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C + A ^ γ, by positivity, ?_⟩
  intro u hu v hv n hnμ
  let g := generationLevel a n u
  let g₁ := g / 2
  let g₂ := g - g₁
  let ν := bienaymeLaw μ.toMeasure
  let E := PlaneTree.toLocallyFinite '' {t : PlaneTree |
    0 < t.generationSize g ∧ (t.generationSize g : ℝ) < v * a n}
  change (ν[|sizeEvent n]).real E ≤ _
  let _ := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hnμ
  by_cases hnN : N ≤ n
  · obtain ⟨hn, hn₁, hfloor1, hscl, hs⟩ := hN n hnN
    have ha := h.pos n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hsplit : g₁ + g₂ = g := by dsimp [g₁, g₂]; omega
    have hg₂ : g₁ ≤ g₂ := by dsimp [g₁, g₂]; omega
    have hg : u * (n : ℝ) / a n ≤ (g : ℝ) := Nat.le_ceil _
    have hηg : η * (n : ℝ) / a n ≤ (g : ℝ) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu hn0.le) ha.le).trans hg
    have hg₁ : (g : ℝ) ≤ 2 * (g₁ : ℝ) + 1 := by
      exact_mod_cast (show g ≤ 2 * g₁ + 1 from by dsimp [g₁]; omega)
    have hgg : η / 4 * (n : ℝ) / a n ≤ (g₁ : ℝ) := by
      have he : η * (n : ℝ) / a n = 4 * (η / 4 * (n : ℝ) / a n) := by ring
      rw [he] at hηg
      linarith only [hg₁, hηg, hscl]
    have hg₂' : ⌊(η / 4) * (n : ℝ) / a n⌋₊ ≤ g₂ :=
      (Nat.floor_le_of_le hgg).trans hg₂
    have h₂pos : 1 ≤ g₂ := hfloor1.trans hg₂'
    let p := survivalProb μ g₂
    have hp : 0 < p := survivalProb_pos h.critical h.nondegenerate _
    have hpS : p * a n ≤ S := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (antitone_survivalProb μ hg₂') ha.le).trans hs
    let F : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal
      (1 / (BGW.StableTrees.Scalar.inverseNorming a (k : ℝ) : ℝ))
    let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal K * F k
    have hforest (k q : ℕ) : forestWeight μ k q ≤ f k := by
      dsimp [f, F]
      rw [← ENNReal.ofReal_mul (zero_le_one.trans hK)]
      simpa only [mul_one_div] using hF k q
    have hoff := hBnd n g₁ hn₁ hgg
    have hoff' : (∫⁻ k, f k ∂spineBranchingLaw μ h.critical g₁) ≤
        ENNReal.ofReal (K * (B / n)) := by
      rw [show (∫⁻ k, f k ∂spineBranchingLaw μ h.critical g₁) =
        ENNReal.ofReal K * ∫⁻ k, F k ∂spineBranchingLaw μ h.critical g₁ by
        exact lintegral_const_mul _ (measurable_of_countable _),
        ENNReal.ofReal_mul (zero_le_one.trans hK)]
      apply mul_le_mul_of_nonneg_left _ bot_le
      have hnat0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      apply (ENNReal.mul_le_mul_iff_right hnat0 (ENNReal.natCast_ne_top n)).mp
      convert hoff using 1
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have hcut := exactSizeGeneration_le_cutting h hm0 hmfin f hforest n g₁ g₂ hnμ hv
    rw [hsplit] at hcut
    let W := fun T : Tree => (BGW.LocallyFinite.generationSize T g₂ : ℝ)
    let M := treeLaw μ.toMeasure hm0 hmfin
    let R := Set.indicator {T | W T < v * a n} (fun T => (W T)⁻¹)
    let Q := Set.indicator {T | p * W T ≤ v * (p * a n)} (fun T => (p * W T)⁻¹)
    have hQ := hcap g₂ h₂pos (v * (p * a n)) (by positivity)
    change (∫ T, Q T ∂M) ≤ D * (v * (p * a n)) ^ (1 + γ - 1) at hQ
    have hpow : (1 + γ - 1 : ℝ) = γ := by ring
    rw [hpow, Real.mul_rpow hv (mul_nonneg hp.le ha.le)] at hQ
    have hQR (T : Tree) : R T ≤ p * Q T := by
      by_cases hT : T ∈ {T : Tree | W T < v * a n}
      · have hT' : T ∈ {T : Tree | p * W T ≤ v * (p * a n)} := by
          change W T < v * a n at hT
          change p * W T ≤ v * (p * a n)
          simpa only [mul_left_comm p v (a n)] using
            mul_le_mul_of_nonneg_left hT.le hp.le
        dsimp only [R, Q]
        rw [Set.indicator_of_mem hT, Set.indicator_of_mem hT', mul_inv_rev, ← mul_assoc,
          mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]
      · rw [show R T = 0 from Set.indicator_of_notMem hT _]
        exact mul_nonneg hp.le (Set.indicator_nonneg (fun U _ => by
          exact inv_nonneg.mpr (mul_nonneg hp.le (Nat.cast_nonneg _))) _)
    have hW : Measurable W := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_generationSize g₂)
    have hI (c : ℝ) (hc : 0 < c) (s : Set Tree) (hsm : MeasurableSet s) :
        Integrable (Set.indicator s (fun T => (c * W T)⁻¹)) M := by
      apply (integrable_const (c⁻¹ : ℝ)).mono'
        ((measurable_const.mul hW).inv.indicator hsm).aestronglyMeasurable
      filter_upwards [] with T
      by_cases hT : T ∈ s
      · rw [Set.indicator_of_mem hT, Real.norm_of_nonneg (by
          exact inv_nonneg.mpr (mul_nonneg hc.le (Nat.cast_nonneg _))),
          mul_inv_rev]
        have hW1 : (W T)⁻¹ ≤ 1 := by
          by_cases hz : BGW.LocallyFinite.generationSize T g₂ = 0
          · simp [W, hz]
          · apply inv_le_one_of_one_le₀
            change 1 ≤ (BGW.LocallyFinite.generationSize T g₂ : ℝ)
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        simpa using mul_le_mul_of_nonneg_right hW1 (inv_nonneg.mpr hc.le)
      · simp [Set.indicator_of_notMem hT, inv_nonneg.mpr hc.le]
    have hIR : Integrable R M := by
      have hsm : MeasurableSet {T : Tree | W T < v * a n} := hW measurableSet_Iio
      simpa only [one_mul, R] using hI 1 one_pos _ hsm
    have hIQ : Integrable Q M :=
      hI p hp _ ((measurable_const.mul hW) measurableSet_Iic)
    have hcap' : (∫ T, R T ∂M) ≤ D * v ^ γ * S ^ (1 + γ) / a n := by
      calc
        _ ≤ p * (∫ T, Q T ∂M) := by
          rw [← integral_const_mul]
          exact integral_mono hIR (hIQ.const_mul p) hQR
        _ ≤ p * (D * (v ^ γ * (p * a n) ^ γ)) :=
          mul_le_mul_of_nonneg_left hQ hp.le
        _ = D * v ^ γ * (p * a n) ^ (1 + γ) / a n := by
          rw [Real.rpow_one_add' (mul_nonneg hp.le ha.le) (by positivity)]
          field_simp
        _ ≤ _ := by
          gcongr
    have htop : ENNReal.ofReal (D * v ^ γ * S ^ (1 + γ) / a n) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hbound : ν[|sizeEvent n] E ≤ (ν (sizeEvent n))⁻¹ *
        ENNReal.ofReal (D * v ^ γ * S ^ (1 + γ) / a n) *
        ENNReal.ofReal (K * (B / n)) := hcut.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hcap') bot_le)
        hoff' bot_le bot_le)
    have hfin : (ν (sizeEvent n))⁻¹ * ENNReal.ofReal (D * v ^ γ * S ^ (1 + γ) / a n) *
        ENNReal.ofReal (K * (B / n)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simpa) htop) ENNReal.ofReal_ne_top
    have hsize := (hmass n hn hnμ).1
    have hreal := ENNReal.toReal_mono hfin hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    change (ν[|sizeEvent n]).real E ≤ _ at hreal
    calc
      _ ≤ _ := hreal
      _ ≤ (b / (n * a n))⁻¹ * (D * v ^ γ * S ^ (1 + γ) / a n) * (K * (B / n)) := by
        gcongr
        exact hsize
      _ = C * v ^ γ := by dsimp [C]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (Real.rpow_nonneg hA.le γ)) (Real.rpow_nonneg hv γ)
  · have haA : a n ≤ A := (h.monotone (le_of_not_ge hnN)).trans (le_max_right _ _)
    by_cases hsmall : v * A ≤ 1
    · have hE : E = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro T ⟨t, ht, rfl⟩
        have hZ : (1 : ℝ) ≤ (t.generationSize g : ℝ) := by
          exact_mod_cast ht.1
        exact (not_lt_of_ge hZ) (ht.2.trans_le
          ((mul_le_mul_of_nonneg_left haA hv).trans hsmall))
      rw [hE, measureReal_empty]
      positivity
    · have hvA : 1 ≤ v * A := (lt_of_not_ge hsmall).le
      calc
        _ ≤ 1 := measureReal_le_one
        _ = (1 : ℝ) ^ γ := (Real.one_rpow _).symm
        _ ≤ (v * A) ^ γ := Real.rpow_le_rpow zero_le_one hvA hγ0.le
        _ ≤ _ := by
          rw [Real.mul_rpow hv hA.le, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left hC.le) (Real.rpow_nonneg hv γ)

/-- [Kortchemski2017], `cor:gen`(i): joint upper generation tail, using the ceiling level and
the smaller of the height and width tail events. Its proof uses
`le_treeHeight_of_pos_generationSize` to pass to the height-tail event. -/
theorem exists_exactSizeGeneration_upperTail {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {γ δ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ < α / (α - 1))
    (hδ0 : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → ∀ v : ℝ, 0 ≤ v →
      ∀ n : ℕ, bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | v * a n < (t.generationSize (generationLevel a n u) : ℝ)}) ≤
          C₁ * Real.exp (-C₂ * (u ^ δ + v ^ γ)) := by
  obtain ⟨A, c, hA, hc, hw⟩ :=
    BGW.StableTrees.Scalar.exists_exactSizeWidth_tail_bounds h hγ0 hγα
  obtain ⟨B, d, hB, hd, hh⟩ := exists_exactSizeHeight_tail_bounds h hδ0 hδα
  let C₁ := Real.sqrt (max 1 A * max 1 B)
  let C₂ := min c d / 2
  have hM : 0 < max 1 A * max 1 B := mul_pos
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) B))
  refine ⟨C₁, C₂, Real.sqrt_pos.mpr hM, half_pos (lt_min hc hd), ?_⟩
  intro u hu v hv n hnμ
  have hn : 1 ≤ n := by
    by_contra hnn
    have hn0 : n = 0 := by omega
    subst n
    simp [sizeEvent_zero] at hnμ
  let _ := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hnμ
  have hsubH : {t : PlaneTree |
      v * a n < (t.generationSize (generationLevel a n u) : ℝ)} ⊆
      {t | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)} := by
    intro t ht
    have hpos : 0 < t.generationSize (generationLevel a n u) := by
      have hR : 0 < (t.generationSize (generationLevel a n u) : ℝ) := by
        exact (mul_nonneg hv (h.pos n hn).le).trans_lt ht
      exact_mod_cast hR
    exact le_treeHeight_of_pos_generationSize a n t hpos
  have hsubW : {t : PlaneTree |
      v * a n < (t.generationSize (generationLevel a n u) : ℝ)} ⊆
      {t | v * a n ≤ (t.treeWidth : ℝ)} := by
    intro t ht
    have hle := PlaneTree.generationSize_le_treeWidth t (generationLevel a n u)
    have hleR : (t.generationSize (generationLevel a n u) : ℝ) ≤
        (t.treeWidth : ℝ) := by exact_mod_cast hle
    exact ht.le.trans hleR
  have hPH := hh n u hnμ hu
  have hPW := hw n v hnμ hv
  have hPH' : ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | v * a n < (t.generationSize (generationLevel a n u) : ℝ)}) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)}) :=
    measureReal_mono (Set.image_mono hsubH)
  have hPW' : ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | v * a n < (t.generationSize (generationLevel a n u) : ℝ)}) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | v * a n ≤ (t.treeWidth : ℝ)}) :=
    measureReal_mono (Set.image_mono hsubW)
  exact GenerationTailAuxUpper.two_tail_geometric_mean hA hB hc hd
    (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _) measureReal_nonneg
    (hPW'.trans hPW) (hPH'.trans hPH)


/-- [Kortchemski2017], `cor:gen`(ii): the sharper joint lower tail, retaining the strict
exponent `γ < (α-1)/2`, positive `η`, and the positive-generation event. Its upper-generation
argument uses `le_treeHeight_of_pos_generationSize`. -/
theorem exists_exactSizeGeneration_jointTail {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {γ δ η : ℝ}
    (hγ0 : 0 < γ) (hγα : γ < (α - 1) / 2)
    (hδ0 : 0 < δ) (hδα : δ < α) (hη : 0 < η) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ u : ℝ, η ≤ u →
      ∀ v : ℝ, 0 ≤ v →
      ∀ n : ℕ, bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | 0 < t.generationSize (generationLevel a n u) ∧
              (t.generationSize (generationLevel a n u) : ℝ) < v * a n}) ≤
          C₁ * v ^ γ * Real.exp (-C₂ * u ^ δ) := by
  have hγ2 : 2 * γ < α - 1 := by linarith
  obtain ⟨C, hC, hlow⟩ := exists_exactSizeGeneration_lowerTail h
    (by linarith : 0 < 2 * γ) hγ2 hη
  obtain ⟨B, d, hB, hd, hh⟩ := exists_exactSizeHeight_tail_bounds h hδ0 hδα
  let M := max 1 C * max 1 B
  let C₁ := Real.sqrt M
  let C₂ := d / 2
  have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) B))
  refine ⟨C₁, C₂, Real.sqrt_pos.mpr hM, half_pos hd, ?_⟩
  intro u hu v hv n hnμ
  have hn : 1 ≤ n := by
    by_contra hnn
    have hn0 : n = 0 := by omega
    subst n
    simp [sizeEvent_zero] at hnμ
  let _ := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hnμ
  have hP := hlow u hu v hv n hnμ
  have hH := hh n u hnμ (le_trans hη.le hu)
  have hsub : {t : PlaneTree | 0 < t.generationSize (generationLevel a n u) ∧
      (t.generationSize (generationLevel a n u) : ℝ) < v * a n} ⊆
      {t | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)} := by
    intro t ht
    exact le_treeHeight_of_pos_generationSize a n t ht.1
  have hPH := hH -- preserve the supplier's exact event and constant
  have hPH' : ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | 0 < t.generationSize (generationLevel a n u) ∧
          (t.generationSize (generationLevel a n u) : ℝ) < v * a n}) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)}) :=
    measureReal_mono (Set.image_mono hsub)
  have hMge : C * B ≤ M :=
    mul_le_mul (le_max_right (1 : ℝ) C) (le_max_right (1 : ℝ) B)
      hB.le (le_trans zero_le_one (le_max_left (1 : ℝ) C))
  have hR : 0 ≤ Real.sqrt M * v ^ γ * Real.exp (-(d / 2) * u ^ δ) := by positivity
  have hsq : (((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | 0 < t.generationSize (generationLevel a n u) ∧
          (t.generationSize (generationLevel a n u) : ℝ) < v * a n})) ^ 2 ≤
      (Real.sqrt M * v ^ γ * Real.exp (-(d / 2) * u ^ δ)) ^ 2 := by
    have hpows : (v ^ (2 * γ) : ℝ) = (v ^ γ) ^ 2 := by
      rw [show 2 * γ = γ * 2 by ring, ← Real.rpow_natCast, ← Real.rpow_mul hv]
      simp
    calc
      _ = _ * _ := by ring
      _ ≤ (C * v ^ (2 * γ)) * (B * Real.exp (-d * u ^ δ)) :=
        mul_le_mul hP (hPH'.trans hPH) measureReal_nonneg
          (mul_nonneg hC.le (Real.rpow_nonneg hv _))
      _ ≤ M * (v ^ (2 * γ) * Real.exp (-d * u ^ δ)) := by
        calc
          _ = (C * B) * (v ^ (2 * γ) * Real.exp (-d * u ^ δ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hMge
            (mul_nonneg (Real.rpow_nonneg hv _) (Real.exp_nonneg _))
      _ = _ := by
        have hexp : Real.exp (-d * u ^ δ) = Real.exp (-(d / 2) * u ^ δ) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
        calc
          _ = M * (v ^ γ) ^ 2 * (Real.exp (-(d / 2) * u ^ δ) ^ 2) := by
            rw [hpows, hexp]
            ring
          _ = _ := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]
  have hnonneg : 0 ≤ ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
      (PlaneTree.toLocallyFinite ''
        {t | 0 < t.generationSize (generationLevel a n u) ∧
          (t.generationSize (generationLevel a n u) : ℝ) < v * a n}) := measureReal_nonneg
  by_contra hlt
  dsimp [C₁, C₂] at hlt ⊢
  have hltr : Real.sqrt M * v ^ γ * Real.exp (-(d / 2) * u ^ δ) < _ := lt_of_not_ge hlt
  exact (not_lt_of_ge hsq) (show
    (Real.sqrt M * v ^ γ * Real.exp (-(d / 2) * u ^ δ)) ^ 2 < _ ^ 2 by
      nlinarith [mul_self_lt_mul_self hR hltr])


end BGW.Spine
