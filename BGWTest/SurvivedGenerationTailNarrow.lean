/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SurvivedGenerationTail
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.OffspringMean
import BGW.LocallyFinite.SurvivalBridges

/-!
# Narrow checks for normalized survived generations

The numerical checks use explicit fair-binary offspring and the exact generation-two law.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Survival
open BGW.StableTrees.Scalar
open scoped ENNReal BigOperators Topology

namespace BGW.Spine

private noncomputable def criticalBinaryPMF : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two) (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem criticalBinary_apply_zero : criticalBinaryPMF 0 = 2⁻¹ := by
  norm_num [criticalBinaryPMF]

private theorem criticalBinary_apply_one : criticalBinaryPMF 1 = 0 := by
  norm_num [criticalBinaryPMF]

private theorem criticalBinary_apply_two : criticalBinaryPMF 2 = 2⁻¹ := by
  norm_num [criticalBinaryPMF]

private theorem criticalBinary_eq_zero {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) :
    criticalBinaryPMF n = 0 := by
  simp [criticalBinaryPMF, hn0, hn2]

private theorem criticalBinary_mem_support {n : ℕ} (hn : criticalBinaryPMF n ≠ 0) :
    n = 0 ∨ n = 2 := by
  by_contra h
  push Not at h
  exact hn (criticalBinary_eq_zero h.1 h.2)

private theorem criticalBinary_critical : IsCritical criticalBinaryPMF := by
  rw [IsCritical, tsum_eq_sum (s := {0, 2})]
  · norm_num [criticalBinary_apply_zero, criticalBinary_apply_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [criticalBinary_eq_zero hb.1 hb.2, mul_zero]

private theorem criticalBinary_nondegenerate : criticalBinaryPMF 1 ≠ 1 := by
  rw [criticalBinary_apply_one]
  exact zero_ne_one

private theorem criticalBinary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [ae_toMeasure_ne_zero] with n hn
  rcases criticalBinary_mem_support hn with rfl | rfl <;> norm_num

private theorem criticalBinary_toMeasure : criticalBinaryPMF.toMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
  apply Measure.ext_of_singleton
  intro j
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [criticalBinary_apply_zero]
  rcases eq_or_ne j 2 with rfl | h2
  · simp [criticalBinary_apply_two]
  simp [criticalBinary_eq_zero h0 h2, Ne.symm h0, Ne.symm h2]

private theorem criticalBinary_stepLaw : stepLaw criticalBinaryPMF =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
  let f := fun j : ℕ => (j : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  rw [stepLaw, criticalBinary_toMeasure, Measure.map_add _ _ hf]
  simp only [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  rfl

private theorem integral_criticalBinary_stepLaw (f : ℤ → ℝ) :
    (∫ z, f z ∂stepLaw criticalBinaryPMF) = f (-1) / 2 + f 1 / 2 := by
  rw [criticalBinary_stepLaw, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  all_goals
    apply (integrable_dirac (by finiteness)).smul_measure
    finiteness

private theorem criticalBinary_secondMoment :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw criticalBinaryPMF) = 1 := by
  rw [integral_criticalBinary_stepLaw]
  norm_num

private theorem criticalBinary_stableDomain :
    StableDomain criticalBinaryPMF 2 (fun n : ℕ => Real.sqrt ((n : ℝ) / 2)) := by
  have h := stableDomain_of_finiteVariance criticalBinary_critical criticalBinary_nondegenerate
    criticalBinary_finiteVariance
  rw [criticalBinary_secondMoment, Real.sqrt_one] at h
  convert h using 1
  funext n
  rw [Real.sqrt_div (by positivity : 0 ≤ (n : ℝ))]
  ring

private theorem criticalBinary_mean : offspringMean criticalBinaryPMF.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one criticalBinaryPMF).mp criticalBinary_critical

private theorem criticalBinary_hm0 : offspringMean criticalBinaryPMF.toMeasure ≠ 0 := by
  rw [criticalBinary_mean]
  exact one_ne_zero

private theorem criticalBinary_hmfin : offspringMean criticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [criticalBinary_mean]
  exact ENNReal.one_ne_top

private theorem criticalBinary_realGF (s : ℝ) :
    realGF criticalBinaryPMF s = (1 + s ^ 2) / 2 := by
  rw [realGF, tsum_eq_sum (s := {0, 2})]
  · norm_num [criticalBinary_apply_zero, criticalBinary_apply_two]
    ring
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [criticalBinary_eq_zero hb.1 hb.2]
    simp

private theorem criticalBinary_q1 : survivalProb criticalBinaryPMF 1 = 1 / 2 := by
  have h := survivalProb_succ criticalBinaryPMF 0
  norm_num [survivalProb_zero, criticalBinary_realGF] at h
  exact h

private theorem criticalBinary_q2 : survivalProb criticalBinaryPMF 2 = 3 / 8 := by
  have h := survivalProb_succ criticalBinaryPMF 1
  norm_num [criticalBinary_q1, criticalBinary_realGF] at h
  exact h


private theorem criticalBinary_sizeBiased :
    sizeBiased criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
      PMF.pure 2 := by
  apply PMF.ext
  intro k
  by_cases hk : k = 2
  · subst k
    rw [sizeBiased_apply, criticalBinary_mean]
    change (2 : ℝ≥0∞) * criticalBinaryPMF.toMeasure {2} / 1 = PMF.pure 2 2
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), criticalBinary_apply_two]
    simpa using ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
  · rw [PMF.pure_apply_of_ne _ _ hk]
    by_cases hk0 : k = 0
    · subst k
      exact sizeBiased_zero _ _ _
    · rw [sizeBiased_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        criticalBinary_eq_zero hk0 hk]
      simp

private noncomputable def binaryKesten : Measure Tree :=
  treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin

private local instance : IsProbabilityMeasure binaryKesten := by
  unfold binaryKesten
  infer_instance

private theorem binaryKesten_degree :
    binaryKesten.map degree = Measure.dirac 2 := by
  rw [binaryKesten, treeLaw_map_degree, criticalBinary_sizeBiased, PMF.toMeasure_pure]

private theorem binaryKesten_generation_two :
    binaryKesten.map (fun T => BGW.LocallyFinite.generationSize T 2) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 4 := by
  let J := jointLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
  let Z := fun T : Tree => BGW.LocallyFinite.generationSize T 2
  let ν := binaryKesten.map Z
  have hZ : Measurable Z := measurable_generationSize 2
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  let E (k : ℕ) (j i : Fin 2) : Set Tree := {T | degree T = if i = j then 2 else k}
  have hE (k : ℕ) (j i : Fin 2) : MeasurableSet (E k j i) :=
    continuous_degree.measurable (measurableSet_singleton _)
  let A (k : ℕ) (j : Fin 2) : Set (Tree × (ℕ → ℕ)) :=
    {z | degree z.1 = 2 ∧ z.2 0 = j.val + 1 ∧
      (∀ i, child z.1 (i.val + 1) ∈ E k j i) ∧ (fun m => z.2 (m + 1)) ∈ Set.univ}
  have hA (k : ℕ) (j : Fin 2) : MeasurableSet (A k j) := by
    have h₁ : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = 2} :=
      (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton _)
    have h₂ : MeasurableSet {z : Tree × (ℕ → ℕ) | z.2 0 = j.val + 1} :=
      ((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton _)
    have h₃ (i : Fin 2) : MeasurableSet {z : Tree × (ℕ → ℕ) |
        child z.1 (i.val + 1) ∈ E k j i} :=
      ((continuous_child (i.val + 1)).measurable.comp measurable_fst) (hE k j i)
    have heq : A k j =
        {z | degree z.1 = 2} ∩ ({z | z.2 0 = j.val + 1} ∩
          ⋂ i, {z | child z.1 (i.val + 1) ∈ E k j i}) := by
      ext z
      simp [A]
    rw [heq]
    exact h₁.inter (h₂.inter (MeasurableSet.iInter h₃))
  have hJ (F : Set Tree) (hF : MeasurableSet F) :
      J (F ×ˢ Set.univ) = binaryKesten F := by
    rw [binaryKesten, treeLaw, Measure.map_apply measurable_fst hF]
    congr 1
    ext z
    simp
  have hK : binaryKesten {T | degree T = 2} = 1 := by
    have h := congrArg (fun m : Measure ℕ => m {2}) binaryKesten_degree
    rwa [Measure.map_apply continuous_degree.measurable (measurableSet_singleton _),
      Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h
  have hordinary (k : ℕ) : bienaymeLaw criticalBinaryPMF.toMeasure {T | degree T = k} =
      criticalBinaryPMF k := by
    have h := congrArg (fun m : Measure ℕ => m {k})
      (bienaymeLaw_map_degree criticalBinaryPMF.toMeasure)
    rwa [Measure.map_apply continuous_degree.measurable (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h
  have htwo : criticalBinaryPMF.toMeasure {2} = 2⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), criticalBinary_apply_two]
  have hcell (k : ℕ) (hk : k = 0 ∨ k = 2) (j : Fin 2) :
      J (A k j) = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
    have hk' : criticalBinaryPMF k = 2⁻¹ := by
      rcases hk with rfl | rfl
      · exact criticalBinary_apply_zero
      · exact criticalBinary_apply_two
    rw [show J (A k j) = _ from jointLaw_root criticalBinaryPMF.toMeasure
        criticalBinary_hm0 criticalBinary_hmfin j (E k j) (hE k j) _ MeasurableSet.univ,
      htwo, criticalBinary_mean, div_one, hJ _ (hE k j j)]
    have he : E k j j = {T | degree T = 2} := by simp [E]
    rw [he, hK, mul_one]
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; omega
    have hj' : j = 0 ∨ j = 1 := hj.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
    rcases hj' with hj | hj
    · rw [hj, show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.prod_singleton]
      simp [E, hordinary, hk', pow_two]
    · rw [hj, show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.prod_singleton]
      simp [E, hordinary, hk', pow_two]
  have hZA (k : ℕ) {j : Fin 2} {z : Tree × (ℕ → ℕ)} (hz : z ∈ A k j) :
      Z z.1 = 2 + k := by
    have hk : degree z.1 = 2 := hz.1
    have hchild := hz.2.2.1
    have h₀ := hchild (0 : Fin 2)
    have h₁ := hchild (1 : Fin 2)
    change degree (child z.1 1) = (if (0 : Fin 2) = j then 2 else k) at h₀
    change degree (child z.1 2) = (if (1 : Fin 2) = j then 2 else k) at h₁
    dsimp [Z]
    rw [generationSize_succ, hk, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, Nat.reduceAdd, generationSize_one]
    rw [h₀, h₁]
    fin_cases j <;> simp [Nat.add_comm]
  have hlo (k : ℕ) (hk : k = 0 ∨ k = 2) : (2 : ℝ≥0∞)⁻¹ ≤ ν {2 + k} := by
    have hd : Disjoint (A k 0) (A k 1) := by
      refine Set.disjoint_left.mpr fun z h0 h1 => ?_
      have h0' : z.2 0 = 1 := h0.2.1
      have h1' : z.2 0 = 2 := h1.2.1
      omega
    have hset : A k 0 ∪ A k 1 ⊆ (Z ⁻¹' {2 + k}) ×ˢ Set.univ := by
      intro z hz
      rcases hz with h0 | h1
      · exact ⟨hZA k h0, trivial⟩
      · exact ⟨hZA k h1, trivial⟩
    rw [show ν {2 + k} = _ from Measure.map_apply hZ (measurableSet_singleton _),
      ← hJ _ (hZ (measurableSet_singleton _))]
    refine le_of_eq_of_le ?_ (measure_mono hset)
    rw [measure_union hd (hA k _), hcell k hk 0, hcell k hk 1, pow_two, ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  have h₂ : (2 : ℝ≥0∞)⁻¹ ≤ ν {2} := hlo 0 (Or.inl rfl)
  have h₄ : (2 : ℝ≥0∞)⁻¹ ≤ ν {4} := hlo 2 (Or.inr rfl)
  have hsum : ν {2} + ν {4} = 1 := by
    have hd : Disjoint ({2} : Set ℕ) {4} := by simp
    rw [← measure_union hd (measurableSet_singleton _)]
    apply le_antisymm (prob_le_one)
    rw [measure_union hd (measurableSet_singleton _), ← ENNReal.inv_two_add_inv_two]
    exact add_le_add h₂ h₄
  have h₂' : ν {2} = 2⁻¹ := by
    apply le_antisymm _ h₂
    apply (ENNReal.add_le_add_iff_right (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp
    calc
      _ ≤ ν {2} + ν {4} := add_le_add le_rfl h₄
      _ = _ := hsum.trans ENNReal.inv_two_add_inv_two.symm
  have h₄' : ν {4} = 2⁻¹ := by
    have ht : (2 : ℝ≥0∞)⁻¹ + ν {4} = 2⁻¹ + 2⁻¹ := by
      rw [ENNReal.inv_two_add_inv_two]
      simpa only [h₂'] using hsum
    exact (ENNReal.add_right_inj (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp ht
  change ν = _
  apply Measure.ext_of_singleton
  intro k
  rcases eq_or_ne k 2 with rfl | hk2
  · simpa using h₂'
  rcases eq_or_ne k 4 with rfl | hk4
  · simpa using h₄'
  have hnull : ν ({2, 4} : Set ℕ)ᶜ = 0 := by
    rw [measure_compl (by measurability) (measure_ne_top _ _), measure_univ]
    rw [show ({2, 4} : Set ℕ) = {2} ∪ {4} by ext x; simp [or_comm],
      measure_union (by simp) (measurableSet_singleton _), hsum, tsub_self]
  have hzero : ν {k} = 0 :=
    measure_mono_null (by intro x hx; simp [Set.mem_singleton_iff.mp hx, hk2, hk4]) hnull
  simpa [Measure.dirac_apply', Ne.symm hk2, Ne.symm hk4] using hzero

private theorem binaryKesten_integral_two (f : ℕ → ℝ) :
    (∫ T, f (BGW.LocallyFinite.generationSize T 2) ∂binaryKesten) =
      f 2 / 2 + f 4 / 2 := by
  rw [← integral_map (measurable_generationSize 2).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, binaryKesten_generation_two,
    integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  all_goals
    apply (integrable_dirac (by finiteness)).smul_measure
    finiteness

private theorem ordinary_generation_pgf (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw criticalBinaryPMF.toMeasure) =
      ((BGW.offspringGF criticalBinaryPMF.toMeasure)^[n] (ENNReal.ofReal s)).toReal := by
  have hm : Measurable (fun T : Tree => s ^ BGW.LocallyFinite.generationSize T n) :=
    (measurable_of_countable _).comp (measurable_generationSize n)
  have hb : ∀ T : Tree, ‖s ^ BGW.LocallyFinite.generationSize T n‖ ≤ (1 : ℝ) := by
    intro T
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 _)]
    exact pow_le_one₀ hs0 hs1
  have hi : Integrable (fun T : Tree => s ^ BGW.LocallyFinite.generationSize T n)
      (bienaymeLaw criticalBinaryPMF.toMeasure) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have hreal := ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => pow_nonneg hs0 _)
  simp_rw [ENNReal.ofReal_pow hs0] at hreal
  rw [lintegral_pow_generationSize] at hreal
  calc
    _ = (ENNReal.ofReal (∫ T, s ^ BGW.LocallyFinite.generationSize T n
        ∂bienaymeLaw criticalBinaryPMF.toMeasure)).toReal :=
      (ENNReal.toReal_ofReal (integral_nonneg fun _ => pow_nonneg hs0 _)).symm
    _ = _ := by rw [hreal]

private theorem ordinary_generation_zero (s : ℝ) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T 0
      ∂bienaymeLaw criticalBinaryPMF.toMeasure) = s := by
  simp

private theorem ordinary_generation_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T 1 ∂bienaymeLaw criticalBinaryPMF.toMeasure) =
      realGF criticalBinaryPMF s := by
  rw [ordinary_generation_pgf 1 hs0 hs1]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  exact (BGW.StableTrees.Survival.realGF_eq_pgfReal criticalBinaryPMF hs0).symm

example (T : Tree) : survivedGeneration criticalBinaryPMF 0 T = 1 := by
  simp [survivedGeneration, survivalProb_zero]


private theorem kesten_pgf_zero (s : ℝ) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T 0
      ∂treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin) = s := by
  simp

private theorem kesten_pgf_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T 1
      ∂treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin) = s ^ 2 := by
  have H := survivedGeneration_pgf_product criticalBinaryPMF criticalBinary_hm0
    criticalBinary_hmfin 1 hs0 hs1
  simpa [criticalBinary_sizeBiased, ordinary_generation_zero s, PMF.toMeasure_pure,
    integral_dirac, pow_two] using H

private theorem kesten_pgf_two {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ T, s ^ BGW.LocallyFinite.generationSize T 2
      ∂treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin) =
        (s ^ 2 + s ^ 4) / 2 := by
  have H := survivedGeneration_pgf_product criticalBinaryPMF criticalBinary_hm0
    criticalBinary_hmfin 2 hs0 hs1
  simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
    criticalBinary_sizeBiased, ordinary_generation_zero s,
    ordinary_generation_one hs0 hs1, criticalBinary_realGF] at H
  rw [H]
  simp only [PMF.toMeasure_pure, integral_dirac]
  ring

example : Tendsto (fun n : ℕ =>
    ∫ T, Real.exp (-1 * survivedGeneration criticalBinaryPMF n T)
      ∂((bienaymeLaw criticalBinaryPMF.toMeasure)[|BGW.LocallyFinite.survivalEvent n])) atTop
    (𝓝 (1 / 2 : ℝ)) := by
  convert tendsto_condGeneration_laplace criticalBinary_stableDomain (lam := 1) (by norm_num)
  norm_num

example : Tendsto (fun n : ℕ =>
    ∫ T, Real.exp (-0 * survivedGeneration criticalBinaryPMF n T)
      ∂((bienaymeLaw criticalBinaryPMF.toMeasure)[|BGW.LocallyFinite.survivalEvent n])) atTop
    (𝓝 1) := by
  simpa using tendsto_condGeneration_laplace criticalBinary_stableDomain (lam := 0) (by norm_num)

example : binaryKesten {T | BGW.LocallyFinite.generationSize T 2 = 2} = 2⁻¹ := by
  change binaryKesten ((fun T => BGW.LocallyFinite.generationSize T 2) ⁻¹' {2}) = _
  rw [← Measure.map_apply (measurable_generationSize 2) (measurableSet_singleton 2),
    binaryKesten_generation_two]
  simp

example : binaryKesten {T | BGW.LocallyFinite.generationSize T 2 = 4} = 2⁻¹ := by
  change binaryKesten ((fun T => BGW.LocallyFinite.generationSize T 2) ⁻¹' {4}) = _
  rw [← Measure.map_apply (measurable_generationSize 2) (measurableSet_singleton 4),
    binaryKesten_generation_two]
  simp

example (T : Tree) (hT : BGW.LocallyFinite.generationSize T 2 = 2) :
    survivedGeneration criticalBinaryPMF 2 T = 3 / 4 := by
  norm_num [survivedGeneration, criticalBinary_q2, hT]

example (T : Tree) (hT : BGW.LocallyFinite.generationSize T 2 = 4) :
    survivedGeneration criticalBinaryPMF 2 T = 3 / 2 := by
  norm_num [survivedGeneration, criticalBinary_q2, hT]

private theorem binaryKesten_smallBall_one :
    binaryKesten.real {T | survivedGeneration criticalBinaryPMF 2 T ≤ 1} = 1 / 2 := by
  let A : Set ℕ := {k | (3 / 8 : ℝ) * k ≤ 1}
  rw [measureReal_def]
  simp only [survivedGeneration, criticalBinary_q2]
  change (binaryKesten ((fun T => BGW.LocallyFinite.generationSize T 2) ⁻¹' A)).toReal = _
  have hA : MeasurableSet A :=
    measurable_of_countable (fun k : ℕ => (3 / 8 : ℝ) * k) measurableSet_Iic
  rw [← Measure.map_apply (measurable_generationSize 2) hA, binaryKesten_generation_two]
  norm_num [Measure.dirac_apply' _ hA, A, ENNReal.toReal_inv]

private theorem binaryKesten_inverse_one :
    (∫ T, Set.indicator {T | survivedGeneration criticalBinaryPMF 2 T ≤ 1}
      (fun U => (survivedGeneration criticalBinaryPMF 2 U)⁻¹) T ∂binaryKesten) = 2 / 3 := by
  let f : ℕ → ℝ := fun k => if (3 / 8 : ℝ) * k ≤ 1 then ((3 / 8 : ℝ) * k)⁻¹ else 0
  calc
    _ = ∫ T, f (BGW.LocallyFinite.generationSize T 2) ∂binaryKesten := by
      apply integral_congr_ae
      filter_upwards [] with T
      by_cases hT : T ∈ {U : Tree | survivedGeneration criticalBinaryPMF 2 U ≤ 1}
      · rw [Set.indicator_of_mem hT]
        have hx : (3 / 8 : ℝ) * (BGW.LocallyFinite.generationSize T 2 : ℝ) ≤ 1 := by
          simpa only [Set.mem_ofPred_eq, survivedGeneration, criticalBinary_q2] using hT
        simp [f, hx, survivedGeneration, criticalBinary_q2]
      · rw [Set.indicator_of_notMem hT]
        have hx : ¬ (3 / 8 : ℝ) * (BGW.LocallyFinite.generationSize T 2 : ℝ) ≤ 1 := by
          simpa only [Set.mem_ofPred_eq, survivedGeneration, criticalBinary_q2] using hT
        simp [f, hx]
    _ = _ := (binaryKesten_integral_two f).trans (by norm_num [f])

example : ∃ C : ℝ, 0 < C ∧ (1 / 2 : ℝ) ≤ C * (1 : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hsmall⟩ := exists_survivedGeneration_smallBall criticalBinary_stableDomain
    criticalBinary_hm0 criticalBinary_hmfin (β := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  have hn := hsmall 2 (by norm_num) 1 (by norm_num)
  rw [show treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
    binaryKesten from rfl, binaryKesten_smallBall_one] at hn
  exact hn

example : ∃ C : ℝ, 0 < C ∧ (2 / 3 : ℝ) ≤ C * (1 : ℝ) ^ (3 / 2 - 1 : ℝ) := by
  obtain ⟨C, hC, hinverse⟩ := exists_survivedGeneration_inverse_smallBall
    criticalBinary_stableDomain criticalBinary_hm0 criticalBinary_hmfin
    (β := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  have hn := hinverse 2 (by norm_num) 1 (by norm_num)
  rw [show treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
    binaryKesten from rfl, binaryKesten_inverse_one] at hn
  exact hn

end BGW.Spine
