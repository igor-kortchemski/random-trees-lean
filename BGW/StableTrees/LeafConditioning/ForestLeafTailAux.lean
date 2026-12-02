/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.LocalLattice
import BGW.StableTrees.OffspringMean
import all BGW.StableTrees.Scalar.HeightTailCuttingAux
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.Attraction.StableDomainTail
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Auxiliary estimates for forest leaf tails

Support and stable-domain transport for the block walk, followed by the normalization and
scalar comparison estimates used by `ForestLeafTail`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal Topology BigOperators
open BGW BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees
open BGW.StableTrees.LeafConditioning BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction

namespace BGW.StableTrees.LeafConditioning.ForestLeafTailAux

open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
open BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable

open Classical in
private theorem markedStep_atom (μ : PMF ℕ) (A : Set ℕ) (k : ℕ) :
    markedStep (fun d => μ d) A {(k : ℤ) - 1} = if k ∈ A then μ k else 0 := by
  classical
  unfold markedStep weightedStep
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single k]
  · by_cases hk : k ∈ A <;> simp [hk]
  · intro k' hk'
    have hne : (k' : ℤ) - 1 ≠ (k : ℤ) - 1 := by
      intro h
      apply hk'
      have heq : (k' : ℤ) = (k : ℤ) := by omega
      exact_mod_cast heq
    by_cases hk : k' ∈ A <;> simp [hk, hne]

private theorem unmarkedStep_Iio_zero (μ : PMF ℕ) (hμ1 : μ 1 = 0) :
    unmarkedStep (fun k => μ k) {0} (Set.Iio 0) = 0 := by
  classical
  unfold unmarkedStep markedStep weightedStep
  rw [Measure.sum_apply _ measurableSet_Iio]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  by_cases hk : k ∈ ({0}ᶜ : Set ℕ)
  · by_cases hk1 : k = 1
    · subst k
      simp [hμ1]
    · have hk0 : k ≠ 0 := hk
      have hnot : (k : ℤ) - 1 ∉ Set.Iio 0 := by
        simp only [Set.mem_Iio, not_lt]
        omega
      simp [hk, hnot]
  · simp [hk]

private theorem markedStep_Iio_neg_one (μ : PMF ℕ) :
    markedStep (fun k => μ k) {0} (Set.Iio (-1)) = 0 := by
  classical
  unfold markedStep weightedStep
  rw [Measure.sum_apply _ measurableSet_Iio]
  apply ENNReal.tsum_eq_zero.mpr
  intro k
  by_cases hk : k ∈ ({0} : Set ℕ)
  · have hk0 : k = 0 := hk
    subst k
    simp
  · simp [hk]

private theorem conv_Iio_add_zero (ρ σ : Measure ℤ) [SFinite σ] {a b : ℤ}
    (hρ : ρ (Set.Iio a) = 0) (hσ : σ (Set.Iio b) = 0) :
    (ρ.conv σ) (Set.Iio (a + b)) = 0 := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
  apply measure_mono_null
    (t := (Set.Iio a ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iio b)) _
    (measure_union_null ?_ ?_)
  · intro p hp
    change p.1 + p.2 < a + b at hp
    change (p.1 < a ∧ p.2 ∈ Set.univ) ∨ (p.1 ∈ Set.univ ∧ p.2 < b)
    by_cases h : p.1 < a
    · exact Or.inl ⟨h, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, by omega⟩
  · simp [Measure.prod_prod, hρ]
  · simp [Measure.prod_prod, hσ]

private theorem intWalk_sfinite (ρ : Measure ℤ) [SFinite ρ] (k : ℕ) :
    SFinite (intWalk ρ k) := by
  induction k with
  | zero => simp only [intWalk]; infer_instance
  | succ k ih =>
      rw [intWalk]
      let _ := ih
      infer_instance

private theorem intWalk_unmarked_Iio_zero (μ : PMF ℕ) (hμ1 : μ 1 = 0) (k : ℕ) :
    intWalk (unmarkedStep (fun d => μ d) {0}) k (Set.Iio 0) = 0 := by
  induction k with
  | zero => simp [intWalk]
  | succ k ih =>
      rw [intWalk]
      let _ := intWalk_sfinite (unmarkedStep (fun d => μ d) {0}) k
      simpa using conv_Iio_add_zero _ _ ih (unmarkedStep_Iio_zero μ hμ1)

private theorem blockStep_ae_neg_one_le (μ : PMF ℕ) (hμ1 : μ 1 = 0) :
    ∀ᵐ z : ℤ ∂blockStep μ {0}, -1 ≤ z := by
  rw [blockStep, blockLaw, conv_sum_right, Measure.ae_sum_iff]
  intro k
  rw [ae_iff]
  simp only [not_le]
  let _ := intWalk_sfinite (unmarkedStep (fun d => μ d) {0}) k
  change (markedStep (fun d => μ d) {0}).conv
    (intWalk (unmarkedStep (fun d => μ d) {0}) k) (Set.Iio (-1)) = 0
  simpa using conv_Iio_add_zero _ _ (markedStep_Iio_neg_one μ)
    (intWalk_unmarked_Iio_zero μ hμ1 k)

private theorem blockStep_zero_le_atom (μ : PMF ℕ) :
    μ 0 ≤ blockStep μ {0} {-1} := by
  classical
  rw [blockStep, blockLaw, conv_sum_right, Measure.sum_apply _ (measurableSet_singleton _)]
  calc
    μ 0 = markedStep (fun d => μ d) {0} {-1} := by simpa using (markedStep_atom μ {0} 0).symm
    _ = ((markedStep (fun d => μ d) {0}).conv
        (intWalk (unmarkedStep (fun d => μ d) {0}) 0)) {-1} := by simp [intWalk]
    _ ≤ ∑' k : ℕ, ((markedStep (fun d => μ d) {0}).conv
        (intWalk (unmarkedStep (fun d => μ d) {0}) k)) {-1} :=
      ENNReal.le_tsum (f := fun k : ℕ => ((markedStep (fun d => μ d) {0}).conv
        (intWalk (unmarkedStep (fun d => μ d) {0}) k)) {-1}) 0

private noncomputable def blockOffspring (μ : PMF ℕ)
    [IsProbabilityMeasure (blockStep μ {0})] : PMF ℕ :=
  (blockStep μ {0}).toPMF.map (fun z : ℤ => (z + 1).toNat)

private theorem blockOffspring_stepLaw (μ : PMF ℕ) (hμ1 : μ 1 = 0)
    [IsProbabilityMeasure (blockStep μ {0})] :
    stepLaw (blockOffspring μ) = blockStep μ {0} := by
  let g : ℤ → ℕ := fun z => (z + 1).toNat
  let e : ℕ → ℤ := fun k => (k : ℤ) - 1
  rw [blockOffspring, stepLaw,
    ← PMF.toMeasure_map (fun z : ℤ => (z + 1).toNat) (blockStep μ {0}).toPMF
      (measurable_of_countable _),
    Measure.toPMF_toMeasure, Measure.map_map (measurable_of_countable _)
      (measurable_of_countable _)]
  conv_rhs => rw [← Measure.map_id (μ := blockStep μ {0})]
  apply Measure.map_congr
  filter_upwards [blockStep_ae_neg_one_le μ hμ1] with z hz
  dsimp only [Function.comp_def, g, e]
  change (((z + 1).toNat : ℤ) - 1) = z
  have hnonneg : 0 ≤ z + 1 := by omega
  rw [Int.toNat_of_nonneg hnonneg]
  omega

private theorem blockOffspring_zero_ne_zero (μ : PMF ℕ) (hμ0 : μ 0 ≠ 0)
    [IsProbabilityMeasure (blockStep μ {0})] : blockOffspring μ 0 ≠ 0 := by
  intro hz
  have hz' : (blockOffspring μ).toMeasure {0} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz]
  have hmap : blockStep μ {0} {-1} ≤ (blockOffspring μ).toMeasure {0} := by
    rw [blockOffspring, PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
      (measurableSet_singleton _), Measure.toPMF_toMeasure]
    exact measure_mono (by intro z hz; simp only [Set.mem_singleton_iff] at hz; subst z; simp)
  exact hμ0 (le_zero_iff.mp ((blockStep_zero_le_atom μ).trans (hmap.trans hz'.le)))

private theorem blockOffspring_critical (μ : PMF ℕ) (hμ1 : μ 1 = 0)
    [IsProbabilityMeasure (blockStep μ {0})]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (blockStep μ {0}))
    (hmean : mean (blockStep μ {0}) = 0) : IsCritical (blockOffspring μ) := by
  let ν := blockOffspring μ
  have hstep : stepLaw ν = blockStep μ {0} := blockOffspring_stepLaw μ hμ1
  have hsub : Integrable (fun k : ℕ => ((k : ℝ) - 1)) ν.toMeasure := by
    rw [← hstep, stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable] at hint
    simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hint
  have hnat : Integrable (fun k : ℕ => (k : ℝ)) ν.toMeasure := by
    apply (hsub.add (integrable_const (1 : ℝ))).congr
    exact ae_of_all _ fun k => by simp
  have hreal : ∫ k : ℕ, (k : ℝ) ∂ν.toMeasure = 1 := by
    have hm := hmean
    rw [← hstep, mean, stepLaw, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable] at hm
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one] at hm
    rw [integral_sub hnat (integrable_const _), integral_const] at hm
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      sub_eq_zero] using hm
  have heq : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ν.toMeasure) =
      ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂ν.toMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hnat (ae_of_all _ fun k => by positivity)]
    apply lintegral_congr
    intro k
    simp
  apply (isCritical_iff_offspringMean_eq_one ν).mpr
  rw [offspringMean, heq, hreal, ENNReal.ofReal_one]

private theorem integrable_step_sq_of_exp (μ : PMF ℕ)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ) := by
  obtain ⟨t, ht, hexp⟩ := hexp
  have hX : Integrable (fun k : ℕ => ((k : ℝ) - 1) ^ 2) μ.toMeasure := by
    apply integrable_pow_of_integrable_exp_mul (X := fun k : ℕ => (k : ℝ) - 1) ht.ne' _ _ 2
    · convert hexp.const_mul (Real.exp (-t)) using 1
      funext k
      rw [← Real.exp_add]
      congr 1
      ring
    · apply (integrable_const (Real.exp t)).mono'
        (measurable_of_countable _).aestronglyMeasurable
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht.le (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [stepLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hX


open BGW.StableTrees.LeafConditioning.GeneralAInf in
private theorem exists_block_stableDomain (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hμ1 : μ 1 = 0) (hvar : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    ∃ (ν : PMF ℕ) (a : ℕ → ℝ) (K : ℝ), stepLaw ν = blockStep μ {0} ∧
      StableDomain ν 2 a ∧ 0 < K ∧
        (a ~[atTop] fun r : ℕ => K * Real.sqrt r) := by
  have hfin := memLp_offspring_of_integrable_sq hvar
  have hdom0 := stableDomain_norming_finiteVariance hc hne hfin
  have hDA : ∃ a, StableDomain μ 2 a := ⟨_, hdom0⟩
  have hA : μ.toMeasure ({0} : Set ℕ) ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      hc.apply_zero_ne_zero hne
  obtain ⟨hprob, hint, hm⟩ :=
    BlockStable.blockStep_firstMoment hc hA
  let := hprob
  let ν := blockOffspring μ
  have hstep : stepLaw ν = blockStep μ {0} := blockOffspring_stepLaw μ hμ1
  have hcν : IsCritical ν := blockOffspring_critical μ hμ1 hint hm
  have hνne : ν 1 ≠ 1 := by
    intro hone
    have hmem : 0 ∈ ν.support :=
      (ν.mem_support_iff 0).2 (blockOffspring_zero_ne_zero μ (hc.apply_zero_ne_zero hne))
    have hs := (ν.apply_eq_one_iff 1).mp hone
    rw [hs] at hmem
    simp at hmem
  have hmono := BlockStable.monotone_norming_floor hc hne hDA hA
  have hattr := BlockStable.blockStep_isStableAttracted hc hne hDA hA
  rw [← hstep] at hattr
  obtain ⟨a, ha, hdom⟩ := hattr.exists_stableDomain hcν hνne hmono
  obtain ⟨q, hq, heq⟩ := Scalar.exists_norming_isEquivalent_sqrt hdom0 hfin
  have hm0 : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)
  have htop : Tendsto (fun r : ℕ => ⌊(r : ℝ) / (μ 0).toReal⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hm0)
  have hsample : (fun r : ℕ => norming (stepLaw μ) 2
      ⌊(r : ℝ) / (μ 0).toReal⌋₊) ~[atTop]
      (fun r : ℕ => q * Real.sqrt ⌊(r : ℝ) / (μ 0).toReal⌋₊) := by
    simpa only [Function.comp_def] using heq.comp_tendsto htop
  have hfloor : (fun r : ℕ => (⌊(r : ℝ) / (μ 0).toReal⌋₊ : ℝ)) ~[atTop]
      (fun r : ℕ => (r : ℝ) / (μ 0).toReal) := by
    simpa only [Function.comp_def] using
      Asymptotics.isEquivalent_nat_floor.comp_tendsto
        (tendsto_natCast_atTop_atTop.atTop_div_const hm0)
  have hroot : (fun r : ℕ => Real.sqrt ⌊(r : ℝ) / (μ 0).toReal⌋₊) ~[atTop]
      (fun r : ℕ => Real.sqrt ((r : ℝ) / (μ 0).toReal)) := by
    have hpow := IsEquivalent.rpow (fun r : ℕ =>
      show (0 : ℝ) ≤ (r : ℝ) / (μ 0).toReal by positivity) hfloor (r := (1 : ℝ) / 2)
    apply hpow.congr'
    · filter_upwards with r
      change (⌊(r : ℝ) / (μ 0).toReal⌋₊ : ℝ) ^ (1 / 2 : ℝ) -
        ((r : ℝ) / (μ 0).toReal) ^ (1 / 2 : ℝ) =
        Real.sqrt (⌊(r : ℝ) / (μ 0).toReal⌋₊ : ℝ) -
          Real.sqrt ((r : ℝ) / (μ 0).toReal)
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    · filter_upwards with r
      change ((r : ℝ) / (μ 0).toReal) ^ (1 / 2 : ℝ) =
        Real.sqrt ((r : ℝ) / (μ 0).toReal)
      rw [← Real.sqrt_eq_rpow]
  have hscale : (fun r : ℕ => Real.sqrt ((r : ℝ) / (μ 0).toReal)) =
      (fun r : ℕ => Real.sqrt ((μ 0).toReal⁻¹) * Real.sqrt r) := by
    funext r
    rw [Real.sqrt_div (Nat.cast_nonneg r), Real.sqrt_inv]
    simp only [div_eq_mul_inv, mul_comm]
  have hroot' : (fun r : ℕ => Real.sqrt ⌊(r : ℝ) / (μ 0).toReal⌋₊) ~[atTop]
      (fun r : ℕ => Real.sqrt ((μ 0).toReal⁻¹) * Real.sqrt r) :=
    hroot.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall (congrFun hscale)))
  have hmul : (fun r : ℕ => q * Real.sqrt ⌊(r : ℝ) / (μ 0).toReal⌋₊) ~[atTop]
      (fun r : ℕ => q * (Real.sqrt ((μ 0).toReal⁻¹) * Real.sqrt r)) :=
    (IsEquivalent.refl (u := fun _ : ℕ => q)).mul hroot'
  refine ⟨ν, a, q * Real.sqrt ((μ 0).toReal⁻¹), hstep, hdom, by positivity, ?_⟩
  have ha0 : ∀ᶠ r : ℕ in atTop, a r = norming (stepLaw μ) 2
      ⌊(r : ℝ) / (μ 0).toReal⌋₊ := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using ha
  have hblock : a ~[atTop] fun r : ℕ => q * Real.sqrt
      ⌊(r : ℝ) / (μ 0).toReal⌋₊ := (Filter.EventuallyEq.isEquivalent ha0).trans hsample
  simpa only [mul_assoc] using hblock.trans hmul

private theorem global_sqrt_bounds {a : ℕ → ℝ} {K : ℝ}
    (hpos : ∀ r : ℕ, 1 ≤ r → 0 < a r) (hK : 0 < K)
    (heq : a ~[atTop] fun r : ℕ => K * Real.sqrt r) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ r : ℕ, 1 ≤ r →
      l * Real.sqrt r ≤ a r ∧ a r ≤ L * Real.sqrt r := by
  obtain ⟨φ, hφ, ha⟩ := heq.exists_eq_mul
  have hlo : ∀ᶠ r : ℕ in atTop, (1 / 2 : ℝ) < φ r :=
    hφ.eventually (Ioi_mem_nhds (by norm_num))
  have hhi : ∀ᶠ r : ℕ in atTop, φ r < 2 :=
    hφ.eventually (Iio_mem_nhds (by norm_num))
  have hev : ∀ᶠ r : ℕ in atTop,
      (K / 2) * Real.sqrt r ≤ a r ∧ a r ≤ (2 * K) * Real.sqrt r := by
    filter_upwards [ha, hlo, hhi] with r hr hrl hrh
    have hs : 0 ≤ K * Real.sqrt r := mul_nonneg hK.le (Real.sqrt_nonneg _)
    simp only [Pi.mul_apply] at hr
    rw [hr]
    exact ⟨by
      calc
        (K / 2) * Real.sqrt r = (1 / 2) * (K * Real.sqrt r) := by ring
        _ ≤ φ r * (K * Real.sqrt r) := mul_le_mul_of_nonneg_right hrl.le hs, by
      calc
        φ r * (K * Real.sqrt r) ≤ 2 * (K * Real.sqrt r) :=
          mul_le_mul_of_nonneg_right hrh.le hs
        _ = (2 * K) * Real.sqrt r := by ring⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let M := max N 1
  let v : Fin M → ℝ := fun i => a (i.1 + 1) / Real.sqrt (i.1 + 1)
  let _ : Nonempty (Fin M) := ⟨⟨0, by dsimp [M]; omega⟩⟩
  obtain ⟨iMin, hMin⟩ := Finite.exists_min v
  obtain ⟨iMax, hMax⟩ := Finite.exists_max v
  let l := min (K / 2) (v iMin)
  let L := max (2 * K) (v iMax)
  have hvpos (i : Fin M) : 0 < v i := div_pos (hpos _ (by omega)) (Real.sqrt_pos.2 (by positivity))
  have hl : 0 < l := lt_min (by positivity) (hvpos iMin)
  have hL : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨l, L, hl, hL, fun r hr => ?_⟩
  have hsqrt : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  by_cases hrN : M ≤ r
  · obtain ⟨hlow, hupper⟩ := hN r (le_trans (le_max_left _ _) hrN)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hsqrt.le).trans hlow,
      hupper.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsqrt.le)⟩
  · have hrM : r < M := lt_of_not_ge hrN
    let i : Fin M := ⟨r - 1, by omega⟩
    have hi : i.1 + 1 = r := by dsimp [i]; omega
    have hlow : l * Real.sqrt r ≤ a r := by
      calc
        l * Real.sqrt r ≤ v i * Real.sqrt r := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          change min (K / 2) (v iMin) ≤ v i
          exact (min_le_right (K / 2 : ℝ) (v iMin)).trans (hMin i)
        _ = a (i.1 + 1) := by
          dsimp [v]
          have hs : Real.sqrt (i.1 + 1) = Real.sqrt (r : ℝ) :=
            congrArg Real.sqrt (by exact_mod_cast hi)
          rw [hs, div_mul_cancel₀]
          exact hsqrt.ne'
        _ = a r := by rw [hi]
    have hupper : a r ≤ L * Real.sqrt r := by
      calc
        a r = a (i.1 + 1) := by rw [hi]
        _ = v i * Real.sqrt r := by
          dsimp [v]
          have hs : Real.sqrt (i.1 + 1) = Real.sqrt (r : ℝ) :=
            congrArg Real.sqrt (by exact_mod_cast hi)
          rw [hs, div_mul_cancel₀]
          exact hsqrt.ne'
        _ ≤ L * Real.sqrt r := by
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          change v i ≤ max (2 * K) (v iMax)
          exact (hMax i).trans (le_max_right (2 * K : ℝ) (v iMax))
    exact ⟨hlow, hupper⟩


private theorem psi_exp_neg_div_sqrt (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r j : ℕ, 1 ≤ r → 1 ≤ j →
      (psi μ r j).toReal ≤ C * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-c * j / Real.sqrt r) := by
  have hvar := integrable_step_sq_of_exp μ hexp
  obtain ⟨ν, a, K, hstep, hdom, hK, ha⟩ := exists_block_stableDomain μ hc hne hμ1 hvar
  obtain ⟨l, L, hl, hL, hbound⟩ := global_sqrt_bounds hdom.pos hK ha
  obtain ⟨D, d, hD, hd, hwalk⟩ := Scalar.HeightTailAux.exists_walkProb_neg_le_exp_aux hdom
  let C := D / l
  let c := d / L
  refine ⟨C, c, div_pos hD hl, div_pos hd hL, fun r j hr hj => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqrt : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.2 hr0
  have hnonneg : 0 ≤ (j : ℝ) / (r : ℝ) := by positivity
  have hw : intWalkProb (blockStep μ {0}) r (-(j : ℤ)) ≤
      D / a r * Real.exp (-d * j / a r) := by
    rw [← hstep, intWalkProb_stepLaw]
    exact hwalk r j hr
  have hcoef : D / a r ≤ D / (l * Real.sqrt r) := by
    have hh := (one_div_le_one_div_of_le (mul_pos hl hsqrt) (hbound r hr).1)
    simpa only [one_mul, div_eq_mul_inv] using mul_le_mul_of_nonneg_left hh hD.le
  have hden : d * j / (L * Real.sqrt r) ≤ d * j / a r := by
    apply (div_le_div_iff₀ (mul_pos hL hsqrt) (hdom.pos r hr)).2
    exact mul_le_mul_of_nonneg_left (hbound r hr).2
      (mul_nonneg hd.le (Nat.cast_nonneg j))
  have hexponent : Real.exp (-d * j / a r) ≤ Real.exp (-c * j / Real.sqrt r) := by
    apply Real.exp_le_exp.mpr
    calc
      -d * (j : ℝ) / a r = -(d * j / a r) := by ring
      _ ≤ -(d * j / (L * Real.sqrt r)) := neg_le_neg hden
      _ = -c * j / Real.sqrt r := by dsimp [c]; ring
  have hpsi : (psi μ r j).toReal = (j : ℝ) / (r : ℝ) *
      intWalkProb (blockStep μ {0}) r (-(j : ℤ)) := by
    rw [LeafLimitsGeneral.LocalLattice.psi_eq_blockWalk hc hne hr hj]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
      intWalkProb, measureReal_def]
    rw [div_eq_mul_inv]
  have hrpow : (r : ℝ) ^ (-(3 : ℝ) / 2) = ((r : ℝ) * Real.sqrt r)⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -(1 + 1 / 2) by ring, Real.rpow_neg hr0.le,
      Real.rpow_add hr0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpsi]
  calc
    (j : ℝ) / r * intWalkProb (blockStep μ {0}) r (-(j : ℤ)) ≤
        (j : ℝ) / r * (D / a r * Real.exp (-d * j / a r)) :=
      mul_le_mul_of_nonneg_left hw hnonneg
    _ ≤ (j : ℝ) / r * (D / (l * Real.sqrt r) *
        Real.exp (-d * j / a r)) := by
      apply mul_le_mul_of_nonneg_left _ hnonneg
      exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    _ ≤ (j : ℝ) / r * (D / (l * Real.sqrt r) *
        Real.exp (-c * j / Real.sqrt r)) := by gcongr
    _ = C * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-c * j / Real.sqrt r) := by
      rw [hrpow]
      simp only [C, div_eq_mul_inv, mul_inv_rev]
      ring

end BGW.StableTrees.LeafConditioning.ForestLeafTailAux
