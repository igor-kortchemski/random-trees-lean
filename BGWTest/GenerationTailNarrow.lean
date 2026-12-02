/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.GenerationTail
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.OffspringMean
import BGW.StableTrees.Scalar.ForestBounds

/-!
# Narrow checks for exact-size generation interfaces

The fair-binary fixture checks even and odd cutting splits and both generation tail corollaries.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite BGW.PlaneTree BGW.StableTrees BGW.StableTrees.Survival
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

private theorem acceptance_eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm; exact PlaneTree.size_pos s)
    have hz : ts.length = 0 := by
      have := congrArg (fun n => n - 1) ht
      omega
    exact congrArg node (List.length_eq_zero_iff.mp hz)


private theorem acceptance_root_pair {t : PlaneTree} (ht : t.size ≠ 1)
    (hw : weight criticalBinaryPMF t ≠ 0) : ∃ a b : PlaneTree, t = node [a, b] ∧
      weight criticalBinaryPMF a ≠ 0 ∧ weight criticalBinaryPMF b ≠ 0 := by
  cases t with
  | node ts =>
    rw [weight_node] at hw
    have hlen : ts.length = 2 := by
      have hμ : criticalBinaryPMF ts.length ≠ 0 := by
        intro h; exact hw (by rw [h, zero_mul])
      have hn0 : ts.length ≠ 0 := by
        intro h; apply ht; simp [PlaneTree.size_node, List.length_eq_zero_iff.mp h]
      by_contra hn2; exact hμ (criticalBinary_eq_zero hn0 hn2)
    obtain ⟨a, b, hts⟩ := List.length_eq_two.mp hlen; refine ⟨a, b, by rw [hts], ?_, ?_⟩ <;>
      · intro hz
        apply hw; rw [hts]; simp [hz]
private theorem acceptance_size_mod_two (t : PlaneTree) :
    weight criticalBinaryPMF t ≠ 0 → t.size % 2 = 1 := by
  induction t with
  | node ts ih =>
    intro hw
    by_cases ht : (node ts).size = 1
    · rw [ht]
    · obtain ⟨a, b, htree, hwa, hwb⟩ := acceptance_root_pair ht hw
      have hts : ts = [a, b] := PlaneTree.node_inj.mp htree
      subst ts
      have ha := ih a (by simp) hwa
      have hb := ih b (by simp) hwb
      simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega

private theorem acceptance_tsum_weight_event (A : Set PlaneTree) :
    (∑' t : PlaneTree, A.indicator (weight criticalBinaryPMF) t) =
      bienaymeLaw criticalBinaryPMF.toMeasure (PlaneTree.toLocallyFinite '' A) := by classical
  have hcount : (PlaneTree.toLocallyFinite '' A).Countable := (Set.to_countable A).image _
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) := hcount.measurableSet
  have hmem (t : PlaneTree) : t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' A ↔ t ∈ A := by
    constructor
    · rintro ⟨u, hu, hut⟩
      simpa only [PlaneTree.toLocallyFinite_injective hut] using hu
    · exact fun ht => ⟨t, ht, rfl⟩
  have hrestrict : bienaymeLaw criticalBinaryPMF.toMeasure (PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw criticalBinaryPMF.toMeasure).restrict {T | FiniteVertices T}
        (PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hA]; exact congrArg (bienaymeLaw criticalBinaryPMF.toMeasure)
      (Set.inter_eq_left.mpr (by
        rintro T ⟨t, ht, rfl⟩
        exact t.finiteVertices_toLocallyFinite)).symm
  rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]; apply tsum_congr
  intro t; rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t ∈ A <;>
    simp [Set.indicator, hmem t, ht, PMF.toMeasure_apply_singleton]
private theorem acceptance_cond_apply (n : ℕ) (A : Set PlaneTree) :
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent n])
      (PlaneTree.toLocallyFinite '' A) =
      (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧ t ∈ A}.indicator
        (weight criticalBinaryPMF) t) /
        bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent n) := by classical
  rw [cond_apply (measurableSet_sizeEvent n)]
  have hsets : sizeEvent n ∩ PlaneTree.toLocallyFinite '' A =
      PlaneTree.toLocallyFinite '' {t : PlaneTree | t.size = n ∧ t ∈ A} := by
    ext T
    constructor
    · rintro ⟨hT, t, ht, rfl⟩
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hT, ht⟩, rfl⟩
    · rintro ⟨t, ⟨hs, ht⟩, rfl⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr hs, t, ht, rfl⟩
  rw [hsets, ← acceptance_tsum_weight_event]; rw [ENNReal.div_eq_inv_mul]


local instance : DecidableEq PlaneTree := fun t u =>
  decidable_of_iff (t.degrees = u.degrees)
    ⟨fun h => PlaneTree.degrees_injective h, congrArg PlaneTree.degrees⟩

private def binaryJoin (s t : Finset PlaneTree) : Finset PlaneTree :=
  (s ×ˢ t).image (fun p => node [p.1, p.2])

private def binaryTrees : ℕ → Finset PlaneTree
  | 0 => {PlaneTree.leaf}
  | k + 1 => (Finset.range (k + 1)).biUnion fun i =>
      if _hi : i < k + 1 then binaryJoin (binaryTrees i) (binaryTrees (k - i)) else ∅
termination_by k => k
decreasing_by all_goals omega

private theorem binaryTrees_succ (k : ℕ) :
    binaryTrees (k + 1) = (Finset.range (k + 1)).biUnion fun i =>
      binaryJoin (binaryTrees i) (binaryTrees (k - i)) := by
  rw [binaryTrees]
  apply Finset.biUnion_congr rfl
  intro i hi
  rw [dite_eq_left (Finset.mem_range.mp hi)]

private theorem binaryTrees_mem {t : PlaneTree} {k : ℕ}
    (ht : t.size = 2 * k + 1) (hw : weight criticalBinaryPMF t ≠ 0) :
    t ∈ binaryTrees k := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    cases k with
    | zero =>
      have ht' : t = PlaneTree.leaf := acceptance_eq_leaf_of_size_eq_one (by simpa using ht)
      simp [binaryTrees, ht']
    | succ k =>
      obtain ⟨a, b, rfl, ha, hb⟩ := acceptance_root_pair (by omega) hw
      have hoa := acceptance_size_mod_two a ha
      have hob := acceptance_size_mod_two b hb
      have hsize := ht
      simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hsize
      let i := a.size / 2
      have hi : i < k + 1 := by dsimp [i]; omega
      have hiA : a.size = 2 * i + 1 := by dsimp [i]; omega
      have hiB : b.size = 2 * (k - i) + 1 := by dsimp [i]; omega
      rw [binaryTrees_succ]
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      unfold binaryJoin
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
        ⟨ih i hi hiA ha, ih (k - i) (by omega) hiB hb⟩, rfl⟩

private theorem binaryTrees_size_weight {t : PlaneTree} {k : ℕ} (ht : t ∈ binaryTrees k) :
    t.size = 2 * k + 1 ∧ weight criticalBinaryPMF t = (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    cases k with
    | zero =>
      have ht' : t = PlaneTree.leaf := by simpa [binaryTrees] using ht
      subst t
      simp [PlaneTree.leaf, weight_node, criticalBinary_apply_zero]
    | succ k =>
      rw [binaryTrees_succ] at ht
      obtain ⟨i, hi, hmem⟩ := Finset.mem_biUnion.mp ht
      have hi' := Finset.mem_range.mp hi
      unfold binaryJoin at hmem
      obtain ⟨⟨a, b⟩, hprod, htree⟩ := Finset.mem_image.mp hmem
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      subst t
      obtain ⟨haS, haW⟩ := ih i hi' ha
      obtain ⟨hbS, hbW⟩ := ih (k - i) (by omega) hb
      constructor
      · calc
          (node [a, b]).size = 1 + a.size + b.size := by simp [Nat.add_assoc]
          _ = _ := by rw [haS, hbS]; omega
      · simp only [weight_node, List.length_cons, List.length_nil, Nat.reduceAdd,
          criticalBinary_apply_two, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, haW, hbW, ← pow_add, ← pow_succ']
        congr 1
        omega

private theorem binary_weight_sum (k : ℕ) (A : Set PlaneTree) [DecidablePred (· ∈ A)] :
    (∑' t : PlaneTree, {t : PlaneTree | t.size = 2 * k + 1 ∧ t ∈ A}.indicator
      (weight criticalBinaryPMF) t) =
        ((binaryTrees k).filter (· ∈ A)).card * (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) := by
  let S : Set PlaneTree := {t | t.size = 2 * k + 1 ∧ t ∈ A}
  change (∑' t, S.indicator (weight criticalBinaryPMF) t) = _
  rw [tsum_eq_sum (s := (binaryTrees k).filter (· ∈ A))]
  · calc
      _ = ∑ _t ∈ (binaryTrees k).filter (· ∈ A), (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) := by
        apply Finset.sum_congr rfl
        intro t ht
        have h := binaryTrees_size_weight (Finset.mem_filter.mp ht).1
        rw [Set.indicator_of_mem (show t ∈ S from
          ⟨h.1, (Finset.mem_filter.mp ht).2⟩), h.2]
      _ = _ := by simp [nsmul_eq_mul]
  · intro t ht
    by_cases hs : t ∈ S
    · rw [Set.indicator_of_mem hs]
      by_contra h
      exact ht (Finset.mem_filter.mpr ⟨binaryTrees_mem hs.1 h, hs.2⟩)
    · exact Set.indicator_of_notMem hs _

private def smallGeneration (g : ℕ) : Set PlaneTree :=
  {t | 0 < t.generationSize g ∧ t.generationSize g < 4}

private def largeGeneration (g : ℕ) : Set PlaneTree := {t | 2 < t.generationSize g}

private local instance (g : ℕ) : DecidablePred (· ∈ smallGeneration g) :=
  fun t => inferInstanceAs (Decidable (0 < t.generationSize g ∧ t.generationSize g < 4))

private local instance (g : ℕ) : DecidablePred (· ∈ largeGeneration g) :=
  fun t => inferInstanceAs (Decidable (2 < t.generationSize g))

private theorem binary_counts :
    (binaryTrees 3).card = 5 ∧ (binaryTrees 4).card = 14 ∧
    ((binaryTrees 3).filter (· ∈ smallGeneration 2)).card = 4 ∧
    ((binaryTrees 3).filter (· ∈ largeGeneration 2)).card = 1 ∧
    ((binaryTrees 3).filter (· ∈ smallGeneration 3)).card = 4 ∧
    ((binaryTrees 4).filter (· ∈ smallGeneration 3)).card = 12 := by
  have e₀ : binaryTrees 0 = {PlaneTree.leaf} := by rw [binaryTrees]
  have e₁ : binaryTrees 1 = binaryJoin (binaryTrees 0) (binaryTrees 0) := by
    rw [binaryTrees_succ 0, show Finset.range 1 = {0} by decide]
    simp
  have e₂ : binaryTrees 2 =
      binaryJoin (binaryTrees 0) (binaryTrees 1) ∪ binaryJoin (binaryTrees 1) (binaryTrees 0) := by
    rw [binaryTrees_succ 1, show Finset.range 2 = {0, 1} by decide]
    simp
  have e₃ : binaryTrees 3 =
      binaryJoin (binaryTrees 0) (binaryTrees 2) ∪ (binaryJoin (binaryTrees 1) (binaryTrees 1) ∪
        binaryJoin (binaryTrees 2) (binaryTrees 0)) := by
    rw [binaryTrees_succ 2, show Finset.range 3 = {0, 1, 2} by decide]
    simp
  have e₄ : binaryTrees 4 =
      binaryJoin (binaryTrees 0) (binaryTrees 3) ∪ (binaryJoin (binaryTrees 1) (binaryTrees 2) ∪
        (binaryJoin (binaryTrees 2) (binaryTrees 1) ∪
          binaryJoin (binaryTrees 3) (binaryTrees 0))) := by
    rw [binaryTrees_succ 3, show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp
  rw [e₄, e₃, e₂, e₁, e₀]
  decide

private theorem binary_size_mass (k : ℕ) :
    bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (2 * k + 1)) =
        (binaryTrees k).card * (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1) := by
  rw [bienaymeLaw_sizeEvent]
  have he : (fun d : ℕ => criticalBinaryPMF.toMeasure {d}) = criticalBinaryPMF :=
    funext fun d => PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
  rw [he]
  have h := binary_weight_sum k Set.univ
  simpa [Set.indicator, Set.mem_univ] using h

private theorem binary_size_seven :
    bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent 7) = 5 / 128 := by
  have h := binary_size_mass 3
  rw [binary_counts.1] at h
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [show bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent 7) = _ from h]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem binary_size_nine :
    bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent 9) = 7 / 256 := by
  have h := binary_size_mass 4
  rw [binary_counts.2.1] at h
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  rw [show bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent 9) = _ from h]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]

private theorem binary_cond_mass (k : ℕ) (A : Set PlaneTree) [DecidablePred (· ∈ A)] :
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent (2 * k + 1)])
      (PlaneTree.toLocallyFinite '' A) =
        (((binaryTrees k).filter (· ∈ A)).card * (2 : ℝ≥0∞)⁻¹ ^ (2 * k + 1)) /
          bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (2 * k + 1)) := by
  rw [acceptance_cond_apply, binary_weight_sum]

private theorem binary_cond_masses :
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent 7])
      (PlaneTree.toLocallyFinite '' smallGeneration 2) = 4 / 5 ∧
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent 7])
      (PlaneTree.toLocallyFinite '' largeGeneration 2) = 1 / 5 ∧
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent 7])
      (PlaneTree.toLocallyFinite '' smallGeneration 3) = 4 / 5 ∧
    ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent 9])
      (PlaneTree.toLocallyFinite '' smallGeneration 3) = 6 / 7 := by
  obtain ⟨_, _, h₁, h₂, h₃, h₄⟩ := binary_counts
  have h₁' := binary_cond_mass 3 (smallGeneration 2)
  have h₂' := binary_cond_mass 3 (largeGeneration 2)
  have h₃' := binary_cond_mass 3 (smallGeneration 3)
  have h₄' := binary_cond_mass 4 (smallGeneration 3)
  rw [h₁, binary_size_seven] at h₁'
  rw [h₂, binary_size_seven] at h₂'
  rw [h₃, binary_size_seven] at h₃'
  rw [h₄, binary_size_nine] at h₄'
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  · convert congrArg ENNReal.toReal h₁' using 1
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  · convert congrArg ENNReal.toReal h₂' using 1
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  · convert congrArg ENNReal.toReal h₃' using 1
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
  · convert congrArg ENNReal.toReal h₄' using 1
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]

private noncomputable def binaryNorming (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / 2)

private theorem binary_cut_level :
    generationLevel binaryNorming 7 (2 * binaryNorming 7 / 7) = 2 := by
  have hpos : 0 < binaryNorming 7 := criticalBinary_stableDomain.pos 7 (by norm_num)
  have he : (2 * binaryNorming 7 / 7) * (7 : ℝ) / binaryNorming 7 = 2 := by
    field_simp
  exact (congrArg Nat.ceil he).trans (by norm_num)

private theorem binary_threshold (n : ℕ) (hn : 1 ≤ n) :
    (4 / binaryNorming n) * binaryNorming n = 4 := by
  exact div_mul_cancel₀ 4 (criticalBinary_stableDomain.pos n hn).ne'

private theorem binary_cap_integral (g : ℕ) :
    (∫ T, Set.indicator {T | (BGW.LocallyFinite.generationSize T g : ℝ) < 4}
      (fun U => (BGW.LocallyFinite.generationSize U g : ℝ)⁻¹) T ∂binaryKesten) =
      ∫ T, (if (BGW.LocallyFinite.generationSize T g : ℝ) < 4 then
        (BGW.LocallyFinite.generationSize T g : ℝ)⁻¹ else 0) ∂binaryKesten := by
  apply integral_congr_ae
  filter_upwards [] with T
  by_cases hT : T ∈ {U : Tree | (BGW.LocallyFinite.generationSize U g : ℝ) < 4}
  · rw [Set.indicator_of_mem hT, ite_eq_left (show _ < (4 : ℝ) from hT)]
  · rw [Set.indicator_of_notMem hT, ite_eq_right (show ¬ _ < (4 : ℝ) from hT)]

private theorem binary_cap_one :
    (∫ T, Set.indicator {T | (BGW.LocallyFinite.generationSize T 1 : ℝ) < 4}
      (fun U => (BGW.LocallyFinite.generationSize U 1 : ℝ)⁻¹) T ∂binaryKesten) = 1 / 2 := by
  let f : ℕ → ℝ := fun k => if (k : ℝ) < 4 then (k : ℝ)⁻¹ else 0
  rw [binary_cap_integral]
  simp only [generationSize_one]
  change (∫ T, f (degree T) ∂binaryKesten) = _
  rw [← integral_map continuous_degree.measurable.aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, binaryKesten_degree, integral_dirac]
  norm_num [f]

private theorem binary_cap_two :
    (∫ T, Set.indicator {T | (BGW.LocallyFinite.generationSize T 2 : ℝ) < 4}
      (fun U => (BGW.LocallyFinite.generationSize U 2 : ℝ)⁻¹) T ∂binaryKesten) = 1 / 4 := by
  let f : ℕ → ℝ := fun k => if (k : ℝ) < 4 then (k : ℝ)⁻¹ else 0
  rw [binary_cap_integral]
  exact (binaryKesten_integral_two f).trans (by norm_num [f])

private theorem binary_smallGeneration_eq (g : ℕ) :
    {t : PlaneTree | 0 < t.generationSize g ∧ (t.generationSize g : ℝ) < 4} =
      smallGeneration g := by
  ext t
  simp only [smallGeneration, Set.mem_ofPred_eq]
  norm_cast

example : (4 / 5 : ℝ) ≤ 64 / 5 := by
  have hc := exactSizeGeneration_le_cutting (a := binaryNorming) criticalBinary_stableDomain
    criticalBinary_hm0 criticalBinary_hmfin (fun _ => 1) (forestWeight_le_one _) 7 1 1
    (by rw [binary_size_seven]; norm_num)
    (v := 4 / binaryNorming 7) (div_nonneg (by norm_num)
      (criticalBinary_stableDomain.pos 7 (by norm_num)).le)
  rw [show treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
    binaryKesten from rfl] at hc
  rw [binary_threshold 7 (by norm_num), binary_smallGeneration_eq, binary_cond_masses.1,
    binary_size_seven, binary_cap_one] at hc
  simp only [lintegral_const, measure_univ, mul_one] at hc
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (show (5 / 128 : ℝ≥0∞) ≠ 0 by norm_num)) ENNReal.ofReal_ne_top) hc
  convert hr using 1 <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

example : (4 / 5 : ℝ) ≤ 32 / 5 := by
  have hc := exactSizeGeneration_le_cutting (a := binaryNorming) criticalBinary_stableDomain
    criticalBinary_hm0 criticalBinary_hmfin (fun _ => 1) (forestWeight_le_one _) 7 1 2
    (by rw [binary_size_seven]; norm_num)
    (v := 4 / binaryNorming 7) (div_nonneg (by norm_num)
      (criticalBinary_stableDomain.pos 7 (by norm_num)).le)
  rw [show treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
    binaryKesten from rfl] at hc
  rw [binary_threshold 7 (by norm_num), binary_smallGeneration_eq, binary_cond_masses.2.2.1,
    binary_size_seven, binary_cap_two] at hc
  simp only [lintegral_const, measure_univ, mul_one] at hc
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (show (5 / 128 : ℝ≥0∞) ≠ 0 by norm_num)) ENNReal.ofReal_ne_top) hc
  convert hr using 1 <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

example : (6 / 7 : ℝ) ≤ 64 / 7 := by
  have hc := exactSizeGeneration_le_cutting (a := binaryNorming) criticalBinary_stableDomain
    criticalBinary_hm0 criticalBinary_hmfin (fun _ => 1) (forestWeight_le_one _) 9 1 2
    (by rw [binary_size_nine]; norm_num)
    (v := 4 / binaryNorming 9) (div_nonneg (by norm_num)
      (criticalBinary_stableDomain.pos 9 (by norm_num)).le)
  rw [show treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
    binaryKesten from rfl] at hc
  rw [binary_threshold 9 (by norm_num), binary_smallGeneration_eq, binary_cond_masses.2.2.2,
    binary_size_nine, binary_cap_two] at hc
  simp only [lintegral_const, measure_univ, mul_one] at hc
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (show (7 / 256 : ℝ≥0∞) ≠ 0 by norm_num)) ENNReal.ofReal_ne_top) hc
  convert hr using 1 <;>
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (1 / 5 : ℝ) ≤ C * Real.exp (-c *
      ((2 * binaryNorming 7 / 7) ^ (1 : ℝ) + (2 / binaryNorming 7) ^ (1 / 4 : ℝ))) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeGeneration_upperTail
    (a := binaryNorming) criticalBinary_stableDomain
    (γ := 1 / 4) (δ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 < binaryNorming 7 := criticalBinary_stableDomain.pos 7 (by norm_num)
  have hcut := htail (2 * binaryNorming 7 / 7) (by positivity)
    (2 / binaryNorming 7) (by positivity) 7 (by rw [binary_size_seven]; norm_num)
  have he : {t : PlaneTree | (2 : ℝ) < (t.generationSize 2 : ℝ)} = largeGeneration 2 := by
    ext t
    simp only [largeGeneration, Set.mem_ofPred_eq]
    norm_cast
  rw [binary_cut_level, div_mul_cancel₀ _ ha.ne', he] at hcut
  have h : (1 / 5 : ℝ) ≤ C * Real.exp (-c *
      ((2 * binaryNorming 7 / 7) ^ (1 : ℝ) + (2 / binaryNorming 7) ^ (1 / 4 : ℝ))) := by
    change ((bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' largeGeneration 2) ≤ _ at hcut
    simpa [measureReal_def, binary_cond_masses.2.1, ENNReal.toReal_div] using hcut
  exact ⟨C, c, hC, hc, h⟩

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (4 / 5 : ℝ) ≤ C * (4 / binaryNorming 7) ^ (1 / 4 : ℝ) *
      Real.exp (-c * (2 * binaryNorming 7 / 7) ^ (1 : ℝ)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeGeneration_jointTail
    (a := binaryNorming) criticalBinary_stableDomain
    (γ := 1 / 4) (δ := 1) (η := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : 0 < binaryNorming 7 := criticalBinary_stableDomain.pos 7 (by norm_num)
  have hu : (1 / 2 : ℝ) ≤ 2 * binaryNorming 7 / 7 := by
    have hs : (binaryNorming 7) ^ 2 = 7 / 2 := by
      apply Real.sq_sqrt
      norm_num
    nlinarith
  have hcut := htail (2 * binaryNorming 7 / 7) hu (4 / binaryNorming 7) (by positivity)
    7 (by rw [binary_size_seven]; norm_num)
  rw [binary_cut_level, binary_threshold 7 (by norm_num), binary_smallGeneration_eq] at hcut
  have h : (4 / 5 : ℝ) ≤ C * (4 / binaryNorming 7) ^ (1 / 4 : ℝ) *
      Real.exp (-c * (2 * binaryNorming 7 / 7) ^ (1 : ℝ)) := by
    simpa [measureReal_def, binary_cond_masses.1, ENNReal.toReal_div] using hcut
  exact ⟨C, c, hC, hc, h⟩

end BGW.Spine
