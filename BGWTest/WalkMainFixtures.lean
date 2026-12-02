/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMain

import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal
import BGW.LocallyFinite.SizeConditioning

/-!
# Shared fair-binary witnesses for walk tests

The fair offspring law on zero and two, with its admissibility and attraction witnesses.
-/

public section

namespace BGWTest.WalkMainFixtures

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.DiscreteForest
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal
open scoped ENNReal NNReal Topology

noncomputable section

/-- The fair offspring law on `0` and `2`, encoded directly as a finite PMF. -/
noncomputable def acceptanceBinaryPMF : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

theorem acceptanceBinaryPMF_apply (j : ℕ) :
    acceptanceBinaryPMF j = if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  cases j with
  | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
  | succ j =>
    cases j with
    | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
      | succ j => simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

theorem acceptanceBinaryMeasure_apply (j : ℕ) :
    acceptanceBinaryPMF.toMeasure {j} =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact acceptanceBinaryPMF_apply j

theorem acceptance_inv_two_mul (a b : ℝ≥0∞) (ha : a ≠ 0) (ha' : a ≠ ⊤) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := ENNReal.mul_inv (Or.inl ha) (Or.inl ha')

theorem acceptance_inv_four_prod : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
  calc
    (4 : ℝ≥0∞)⁻¹ = (2 * 2)⁻¹ := by norm_num
    _ = _ := acceptance_inv_two_mul 2 2 (by norm_num) (by norm_num)

theorem acceptance_inv_eight_prod :
    (8 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * 2⁻¹) := by
  calc
    (8 : ℝ≥0∞)⁻¹ = (2 * (2 * 2))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * 2)⁻¹ := acceptance_inv_two_mul 2 (2 * 2) (by norm_num) (by norm_num)
    _ = 2⁻¹ * (4 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_four_prod]

theorem acceptance_inv_sixteen_prod :
    (16 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹)) := by
  calc
    (16 : ℝ≥0∞)⁻¹ = (2 * (2 * (2 * 2)))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * (2 * 2))⁻¹ := acceptance_inv_two_mul 2 (2 * (2 * 2))
      (by norm_num) (by norm_num)
    _ = 2⁻¹ * (8 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_eight_prod]

theorem acceptance_inv_thirtytwo_prod :
    (32 : ℝ≥0∞)⁻¹ = 2⁻¹ * (2⁻¹ * (2⁻¹ * (2⁻¹ * 2⁻¹))) := by
  calc
    (32 : ℝ≥0∞)⁻¹ = (2 * (2 * (2 * (2 * 2))))⁻¹ := by norm_num
    _ = 2⁻¹ * (2 * (2 * (2 * 2)))⁻¹ := acceptance_inv_two_mul 2 (2 * (2 * (2 * 2)))
      (by norm_num) (by norm_num)
    _ = 2⁻¹ * (16 : ℝ≥0∞)⁻¹ := by norm_num
    _ = _ := by rw [acceptance_inv_sixteen_prod]

theorem acceptance_eight_mul_inv_thirtytwo :
    (8 : ℝ≥0∞) * (32 : ℝ≥0∞)⁻¹ = 4⁻¹ := by
  rw [show (32 : ℝ≥0∞) = 4 * 8 by norm_num,
    acceptance_inv_two_mul 4 8 (by norm_num) (by norm_num)]
  have h8 : (8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (8 : ℝ≥0∞) * ((4 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹) =
      (4 : ℝ≥0∞)⁻¹ * (8 * 8⁻¹) := by ring
    _ = 4⁻¹ * 1 := by rw [h8]
    _ = 4⁻¹ := mul_one _

theorem acceptance_full_three_cancel :
    (8 / (3 : ℝ≥0∞)) * (2⁻¹ * (2⁻¹ * 2⁻¹)) = 3⁻¹ := by
  rw [← acceptance_inv_eight_prod, div_eq_mul_inv]
  have h8 : (8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (8 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ =
      (3 : ℝ≥0∞)⁻¹ * (8 * 8⁻¹) := by ring
    _ = (3 : ℝ≥0∞)⁻¹ * 1 := by rw [h8]
    _ = 3⁻¹ := mul_one _

theorem acceptanceBinary_critical : IsCritical acceptanceBinaryPMF := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryPMF k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [acceptanceBinaryPMF_apply]
    simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [acceptanceBinaryPMF_apply, hk0, hk2]
theorem acceptanceBinary_nondegenerate : acceptanceBinaryPMF 1 ≠ 1 := by
  simp [acceptanceBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]
theorem acceptanceBinary_full_mass : acceptanceBinaryPMF.toMeasure {0, 2} = 1 := by
  rw [show ({0, 2} : Set ℕ) = {0} ∪ {2} by rfl,
    measure_union (by simp : Disjoint ({0} : Set ℕ) {2}) MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
  norm_num [acceptanceBinaryPMF_apply]
  simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))
theorem acceptanceBinary_zero_or_two {k : ℕ} (hk : acceptanceBinaryPMF k ≠ 0) :
    k = 0 ∨ k = 2 := by
  by_cases hk0 : k = 0
  · exact Or.inl hk0
  · by_cases hk2 : k = 2
    · exact Or.inr hk2
    · simp [acceptanceBinaryPMF_apply, hk0, hk2] at hk
theorem acceptance_arithFactor : arithFactor acceptanceBinaryPMF {0, 2} = 2 := by
  apply Nat.dvd_antisymm
  · exact_mod_cast GeneralA.Arithmetic.arithFactor_dvd acceptanceBinary_critical
      acceptanceBinary_nondegenerate (s := (2 : ℤ))
      ⟨2, by simp [acceptanceBinaryPMF_apply], Or.inl ⟨by simp, rfl⟩⟩
  · apply GeneralA.Arithmetic.dvd_arithFactor acceptanceBinary_critical
      acceptanceBinary_nondegenerate
    intro s hs
    rcases hs with ⟨k, hk, hm | hu⟩
    · rcases hm with ⟨hkA, rfl⟩
      rcases acceptanceBinary_zero_or_two hk with rfl | rfl <;> simp
    · exfalso
      apply hu.1
      rcases acceptanceBinary_zero_or_two hk with rfl | rfl <;> simp
def acceptanceOddTree : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [PlaneTree.leaf, acceptanceOddTree k]
theorem acceptanceOddTree_size (k : ℕ) : (acceptanceOddTree k).size = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [acceptanceOddTree, PlaneTree.size_node, ih]; omega
theorem acceptanceOddTree_weight (k : ℕ) :
    PlaneTree.weight (fun d => acceptanceBinaryPMF.toMeasure {d}) (acceptanceOddTree k) ≠ 0 := by
  induction k with
  | zero => norm_num [acceptanceOddTree, PlaneTree.weight, PlaneTree.degrees,
      PlaneTree.leaf, acceptanceBinaryMeasure_apply]
  | succ k ih =>
    rw [acceptanceOddTree, PlaneTree.weight_node]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    apply mul_ne_zero
    · norm_num [acceptanceBinaryMeasure_apply]
    · apply mul_ne_zero
      · norm_num [PlaneTree.weight_node, PlaneTree.leaf, acceptanceBinaryMeasure_apply]
      · exact ih
theorem acceptance_admissible_odd (k : ℕ) :
    Admissible acceptanceBinaryPMF (2 * k + 1) := by
  rw [Admissible, bienaymeLaw_sizeEvent_ne_zero_iff]
  exact ⟨acceptanceOddTree k, acceptanceOddTree_size k, acceptanceOddTree_weight k⟩
theorem acceptance_full_admissible_odd (k : ℕ) :
    ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 1) :=
  (zetaAAdmissible_iff_admissible acceptanceBinary_critical acceptanceBinary_nondegenerate
    acceptanceBinary_full_mass (2 * k + 1)).mpr (acceptance_admissible_odd k)
theorem acceptance_full_even_not_admissible (k : ℕ) :
    ¬ ZetaAAdmissible acceptanceBinaryPMF {0, 2} (2 * k + 2) := by
  intro ha
  have hd := admissible_dvd acceptanceBinary_critical acceptanceBinary_nondegenerate ha
  rw [acceptance_arithFactor] at hd
  norm_num at hd
  omega
theorem acceptance_partial_admissible {n : ℕ} (hn : 1 ≤ n) :
    ZetaAAdmissible acceptanceBinaryPMF {2} n := by
  let w : List ℤ := List.replicate (n + 1) (-1) ++ List.replicate n 1
  have hlen : w.length = 2 * n + 1 := by simp [w]; omega
  have hpos : iidWalk acceptanceBinaryPMF {ω | walkWord ω w.length = w} ≠ 0 := by
    rw [walkWord_atom]
    have hp : ∀ a ∈ w, -1 ≤ a := by simp [w]
    rw [ite_eq_left hp]
    simp only [w, List.map_append, List.map_replicate, List.prod_append,
      List.prod_replicate]
    norm_num only [Int.reduceNeg, Int.toNat_zero, Int.toNat_one]
    apply mul_ne_zero
    · exact pow_ne_zero _ (by simp [acceptanceBinaryMeasure_apply])
    · exact pow_ne_zero _ (by simp [acceptanceBinaryMeasure_apply])
  apply (bridgeAtAMark_ne_zero_iff acceptanceBinaryPMF {2} hn).1
  apply ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hpos) (measure_mono ?_))
  intro ω hω
  change walkWord ω w.length = w at hω
  have hω' : walkWord ω (2 * n + 1) = w := by rwa [← hlen]
  have hcount : walkACount {2} ω (2 * n + 1) = n := by
    rw [← wordACount_walkWord, hω']
    norm_num [w, BGW.wordACount, List.countP_replicate]
  refine ⟨2 * n + 1, ⟨hcount, ?_⟩, ?_⟩
  · intro q hq
    by_cases hq0 : q < n + 1
    · have hzero : walkACount {2} ω q = 0 := by
        rw [← wordACount_walkWord, ← take_walkWord ω hq.le, hω']
        have ht : q ≤ (List.replicate (n + 1) (-1) : List ℤ).length := by
          simp only [List.length_replicate]
          omega
        simp only [w]
        rw [List.take_append_of_le_length ht]
        simp [BGW.wordACount, Nat.min_eq_left hq0.le]
      omega
    · have hqle : n + 1 ≤ q := by omega
      have htwo : ω q = 2 := by
        have he := congrArg (fun x : List ℤ => x.getD q 0) hω'
        have hqnot : ¬ q ≤ n := by omega
        have hqsub : q - (n + 1) < n := by omega
        have he' : (ω q : ℤ) - 1 = 1 := by
          simpa [walkWord, w, List.getD_eq_getElem?_getD, List.getElem?_range,
            List.getElem?_append, List.getElem?_replicate, hq, hqle, hqnot, hqsub] using he
        omega
      by_contra hlt
      have hqe : walkACount {2} ω q = n := by
        have hle := walkACount_mono {2} ω hq.le
        omega
      have hs := walkACount_succ {2} ω q
      simp only [htwo, Set.mem_singleton_iff, ↓reduceIte, hqe] at hs
      have hm := walkACount_mono {2} ω (show q + 1 ≤ 2 * n + 1 by omega)
      omega
  · rw [← sum_walkWord, hω']
    simp [w]
theorem acceptancePartial_tendsto : Tendsto (fun k : ℕ => k + 1) atTop atTop := by
  exact tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
theorem acceptanceOdd_tendsto : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  omega
theorem acceptanceBinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := acceptanceBinaryPMF)] with k hk
  have hk2 : k ≤ 2 := by
    by_contra h
    apply hk
    simp [acceptanceBinaryPMF_apply, show k ≠ 0 by omega, show k ≠ 2 by omega]
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  exact_mod_cast hk2
theorem acceptance_real_attraction :
    IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryPMF) 2
      (norming (stepLaw acceptanceBinaryPMF) 2) := by
  exact (Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_memLp).isRealStableAttracted

end
end BGWTest.WalkMainFixtures
