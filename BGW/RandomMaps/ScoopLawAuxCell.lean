/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomMaps.ScoopLawAuxFreeBase
import Mathlib.Probability.ConditionalProbability
import all BGW.RandomMaps.ScoopLawAuxSums
import all BGW.RandomMaps.ScoopLawAuxPartition

/-! Atomic comparison on one exact perimeter cell. -/

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapCellMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤
/-- Discrete measurable structure on plane trees. -/
local instance treeCellMeasurableSpace : MeasurableSpace PlaneTree := ⊤
/-- Borel measurable structure on Gromov–Hausdorff space. -/
local instance ghCellMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace

private theorem planeTree_size_eq_one_iff (t : PlaneTree) : t.size = 1 ↔ t = PlaneTree.leaf := by
  constructor
  · intro ht
    cases t with
    | node ts =>
      cases ts with
      | nil => rfl
      | cons s ts =>
        have hs := PlaneTree.size_pos s
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega
  · intro ht
    subst t
    exact PlaneTree.size_leaf

private theorem contractedGH_leaf_eq : contractedGH PlaneTree.leaf = toGHSpace PUnit.{1} := by
  let _ : Subsingleton (LoopPrimePoint PlaneTree.leaf) := by
    have hcard := card_loopPrimePoint PlaneTree.leaf
    rw [PlaneTree.size_leaf] at hcard
    exact Fintype.card_le_one_iff_subsingleton.mp hcard.le
  let _ : Subsingleton (ContractedLoopPoint PlaneTree.leaf) :=
    (toContracted_surjective PlaneTree.leaf).subsingleton
  rw [contractedGH_eq_toGHSpace, toGHSpace_eq_toGHSpace_iff_isometryEquiv]
  let x : ContractedLoopPoint PlaneTree.leaf := Classical.choice inferInstance
  exact ⟨{ toEquiv := ⟨fun _ => PUnit.unit, fun _ => x,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
           isometry_toFun := Isometry.of_dist_eq fun a b => by
             rw [Subsingleton.elim a b, dist_self, dist_self] }⟩

/-- The single JS collapse of the component tree, with the vertex map sent to the leaf. -/
private def scoopPlaneTree : OptionalBoundaryMap → PlaneTree
  | none => PlaneTree.leaf
  | some M => jsCollapseEven M.2.scoopTree

private theorem scoopGH_eq_comp_scoopPlaneTree : scoopGH = contractedGH ∘ scoopPlaneTree := by
  funext M
  cases M with
  | none => exact scoopGH_none.trans contractedGH_leaf_eq.symm
  | some M => exact boundaryScoopGH_jsCollapse M.2

private theorem scoopPlaneTree_glue (D : ScoopData) :
    scoopPlaneTree (some (scoopEquiv.symm D)) = jsCollapseEven D.1.1 := by
  change jsCollapseEven (scoopEquiv.symm D).2.scoopTree = _
  congr 1
  have h := (scoopEquiv.symm D).2.scoopSplit_fst_fst
  rw [← scoopEquiv_apply, scoopEquiv.apply_symm_apply] at h
  exact h.symm

private theorem scoopPlaneTree_size_iff (M : OptionalBoundaryMap) (k : ℕ) :
    (scoopPlaneTree M).size = 2 * k + 1 ↔ M ∈ perimeterEvent k := by
  cases M with
  | none =>
    change PlaneTree.leaf.size = 2 * k + 1 ↔ _
    rw [PlaneTree.size_leaf, none_mem_perimeterEvent]
    omega
  | some M =>
    change (jsCollapseEven M.2.scoopTree).size = 2 * k + 1 ↔ _
    rw [size_jsCollapseEven, ← M.2.perimeter_add_one, some_mem_perimeterEvent]
    omega

private theorem decoded_bienayme_exact_atom (ν : PMF ℕ) (n : ℕ) (t : PlaneTree) :
    Measure.map finiteTreeOrLeaf
        ((BGW.LocallyFinite.bienaymeLaw ν.toMeasure).restrict
          (BGW.LocallyFinite.sizeEvent n)) {t} =
      if t.size = n then PlaneTree.weight (fun d => ν d) t else 0 := by
  rw [Measure.map_apply measurable_finiteTreeOrLeaf (measurableSet_singleton t),
    Measure.restrict_apply (measurable_finiteTreeOrLeaf (measurableSet_singleton t))]
  have hmem (T : BGW.LocallyFinite.Tree) :
      T ∈ finiteTreeOrLeaf ⁻¹' {t} ∩ BGW.LocallyFinite.sizeEvent n ↔
        T = t.toLocallyFinite ∧ t.size = n := by
    constructor
    · rintro ⟨hDecode, hSize⟩
      obtain ⟨u, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hSize.1
      change finiteTreeOrLeaf u.toLocallyFinite ∈ ({t} : Set PlaneTree) at hDecode
      rw [finiteTreeOrLeaf_toLocallyFinite, Set.mem_singleton_iff] at hDecode
      subst u
      exact ⟨rfl, (BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mp hSize⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨by simp [finiteTreeOrLeaf_toLocallyFinite],
        (BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t n).mpr ht⟩
  by_cases ht : t.size = n
  · have hSet : finiteTreeOrLeaf ⁻¹' {t} ∩ BGW.LocallyFinite.sizeEvent n =
        {t.toLocallyFinite} := by
      ext T
      simp [hmem, ht]
    rw [hSet, BGW.LocallyFinite.bienaymeLaw_toLocallyFinite, ite_eq_left ht]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · have hSet : finiteTreeOrLeaf ⁻¹' {t} ∩ BGW.LocallyFinite.sizeEvent n = ∅ := by
      ext T
      simp [hmem, ht]
    rw [hSet, measure_empty, ite_eq_right ht]

private theorem map_exact_fibre_atom (μ : Measure OptionalBoundaryMap)
    (w : OptionalBoundaryMap → ℝ≥0∞)
    (hμ : ∀ S : Set OptionalBoundaryMap, μ S = ∑' M, if M ∈ S then w M else 0)
    (q : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k) (c : ℝ≥0∞)
    (hw : ∀ M : Σ m, BoundaryMap m, some M ∈ perimeterEvent k →
      w (some M) = c * (scoopWeight q (scoopEquiv M) : ℝ≥0∞))
    (t : PlaneTree) (ht : t.size = 2 * k + 1) :
    Measure.map scoopPlaneTree (μ.restrict (perimeterEvent k)) {t} =
      c * scoopedTreeWeight q ⟨jsExpandEven t, by rw [size_jsExpandEven, ht]; omega⟩ := by
  let u : ScoopTree := ⟨jsExpandEven t, by rw [size_jsExpandEven, ht]; omega⟩
  have hCell (M : OptionalBoundaryMap) (h : scoopPlaneTree M = t) : M ∈ perimeterEvent k :=
    (scoopPlaneTree_size_iff M k).mp ((congrArg PlaneTree.size h).trans ht)
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton t),
    Measure.restrict_apply (by trivial), hμ, tsum_optionScoopLaw]
  have hNone : none ∉ scoopPlaneTree ⁻¹' {t} ∩ perimeterEvent k :=
    fun h => hk.ne' ((none_mem_perimeterEvent k).mp h.2)
  rw [ite_eq_right hNone, zero_add]
  let f : ScoopData → ℝ≥0∞ := fun D =>
    if D.1 = u then c * (scoopWeight q D : ℝ≥0∞) else 0
  calc
    _ = ∑' M : Σ m, BoundaryMap m, f (scoopEquiv M) := by
      apply tsum_congr
      intro M
      have hTree : scoopPlaneTree (some M) = t ↔ (scoopEquiv M).1 = u := by
        rw [← scoopEquiv.symm_apply_apply M]
        rw [scoopPlaneTree_glue, scoopEquiv.apply_symm_apply,
          ← jsCollapseEven_jsExpandEven t]
        refine ⟨fun h => Subtype.ext ?_,
          fun h => congrArg (fun v : ScoopTree => jsCollapseEven v.1) h⟩
        simpa only [jsExpandEven_jsCollapseEven] using congrArg jsExpandEven h
      have hMem : some M ∈ scoopPlaneTree ⁻¹' {t} ∩ perimeterEvent k ↔
          (scoopEquiv M).1 = u := by
        exact ⟨fun h => hTree.mp h.1, fun h => ⟨hTree.mpr h, hCell _ (hTree.mpr h)⟩⟩
      by_cases h : (scoopEquiv M).1 = u
      · rw [ite_eq_left (hMem.mpr h), hw M (hMem.mpr h).2,
          show f (scoopEquiv M) = _ from ite_eq_left h]
      · rw [ite_eq_right (hMem.not.mpr h), show f (scoopEquiv M) = _ from ite_eq_right h]
    _ = ∑' D : ScoopData, f D := scoopEquiv.tsum_eq f
    _ = ∑' D : ScoopFibre u, c * (scoopWeight q D.1 : ℝ≥0∞) := by
      let e : {D : ScoopData | D.1 = u} ≃ ScoopFibre u :=
        ⟨fun D => ⟨D.1, D.2⟩, fun D => ⟨D.1, D.2⟩, fun _ => rfl, fun _ => rfl⟩
      calc
        _ = ∑' D : {D : ScoopData | D.1 = u}, c * (scoopWeight q D.1 : ℝ≥0∞) := by
          simpa only [f, Set.indicator, Set.mem_ofPred_eq] using
            (tsum_subtype {D : ScoopData | D.1 = u}
              (fun D => c * (scoopWeight q D : ℝ≥0∞))).symm
        _ = _ := e.tsum_eq (fun D => c * (scoopWeight q D.1 : ℝ≥0∞))
    _ = _ := ENNReal.tsum_mul_left

private theorem map_exact_restrict_eq_pos (μ : Measure OptionalBoundaryMap)
    (w : OptionalBoundaryMap → ℝ≥0∞)
    (hμ : ∀ S : Set OptionalBoundaryMap, μ S = ∑' M, if M ∈ S then w M else 0)
    (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) {k : ℕ} (hk : 0 < k) (c : ℝ≥0∞)
    (hw : ∀ M : Σ m, BoundaryMap m, some M ∈ perimeterEvent k →
      w (some M) = c * (scoopWeight q (scoopEquiv M) : ℝ≥0∞)) :
    Measure.map scoopGH (μ.restrict (perimeterEvent k)) =
      (c * ((R.a : ℝ≥0∞)⁻¹ * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * k))) •
        Measure.map (contractedGH ∘ finiteTreeOrLeaf)
          ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
            (BGW.LocallyFinite.sizeEvent (2 * k + 1))) := by
  have hmeas : Measurable contractedGH := measurable_from_top
  rw [scoopGH_eq_comp_scoopPlaneTree, ← Measure.map_map hmeas measurable_from_top,
    ← Measure.map_map hmeas measurable_finiteTreeOrLeaf, ← Measure.map_smul _ hmeas.aemeasurable]
  congr 1
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.smul_apply, smul_eq_mul, decoded_bienayme_exact_atom]
  by_cases ht : t.size = 2 * k + 1
  · rw [ite_eq_left ht, map_exact_fibre_atom μ w hμ q hk c hw t ht, scoopedTreeWeight_eq q R]
    simp only [size_jsExpandEven, ht, Nat.add_sub_cancel, jsCollapseEven_jsExpandEven, mul_assoc]
  · rw [ite_eq_right ht, mul_zero,
      Measure.map_apply measurable_from_top (measurableSet_singleton t),
      Measure.restrict_apply (by trivial)]
    have hEmpty : scoopPlaneTree ⁻¹' {t} ∩ perimeterEvent k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro M ⟨hM, hkM⟩
      change scoopPlaneTree M = t at hM
      exact ht (hM ▸ (scoopPlaneTree_size_iff M k).mpr hkM)
    rw [hEmpty, measure_empty]

private theorem map_exact_restrict_eq_zero (μ : Measure OptionalBoundaryMap)
    (hμ : μ {none} = 1) (q : ℕ → ℝ≥0) (R : Ric17ScoopIdentification q) :
    Measure.map scoopGH (μ.restrict (perimeterEvent 0)) =
      (R.a : ℝ≥0∞)⁻¹ • Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
          (BGW.LocallyFinite.sizeEvent (2 * 0 + 1))) := by
  have hmeas : Measurable contractedGH := measurable_from_top
  rw [scoopGH_eq_comp_scoopPlaneTree, ← Measure.map_map hmeas measurable_from_top,
    ← Measure.map_map hmeas measurable_finiteTreeOrLeaf, ← Measure.map_smul _ hmeas.aemeasurable]
  congr 1
  rw [perimeterEvent_zero, Measure.restrict_singleton, hμ, one_smul,
    Measure.map_dirac' (measurable_from_top : Measurable scoopPlaneTree)]
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.smul_apply, smul_eq_mul, decoded_bienayme_exact_atom]
  change Measure.dirac PlaneTree.leaf {t} = _
  simp only [Nat.mul_zero, zero_add, planeTree_size_eq_one_iff]
  by_cases ht : t = PlaneTree.leaf
  · subst t
    rw [ite_eq_left rfl]
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
      Set.mem_singleton, Pi.one_apply]
    rw [PlaneTree.weight_leaf, R.ν_zero,
      ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr R.a_pos.ne') ENNReal.coe_ne_top]
  · rw [ite_eq_right ht, mul_zero, Measure.dirac_apply' _ (measurableSet_singleton _)]
    exact Set.indicator_of_notMem (fun h => ht (Set.mem_singleton_iff.mp h).symm) _

private theorem free_measure_none (q : ℕ → ℝ≥0) (r : ℝ≥0) :
    ric17FreePerimeterMeasure q r {none} = 1 := by
  rw [ric17FreePerimeterMeasure, Measure.sum_smul_dirac_singleton]
  rfl

private theorem free_raw_exact_restrict_eq (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (R : Ric17ScoopIdentification q) (hr : r = R.ρ ^ 2) (k : ℕ) :
    Measure.map scoopGH ((ric17FreePerimeterMeasure q r).restrict (perimeterEvent k)) =
      (R.a : ℝ≥0∞)⁻¹ • Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
          (BGW.LocallyFinite.sizeEvent (2 * k + 1))) := by
  cases k with
  | zero => exact map_exact_restrict_eq_zero _ (free_measure_none q r) q R
  | succ k =>
    let j := k + 1
    have h := map_exact_restrict_eq_pos (ric17FreePerimeterMeasure q r)
      (ric17FreePerimeterWeight q r)
      (fun S => ScoopLaw.ric17FreePerimeterMeasure_apply_tsum q r S (by trivial))
      q R (k := j) (by omega) ((r : ℝ≥0∞) ^ j) (fun M hM => by
        have hp := (some_mem_perimeterEvent j M).mp hM
        simp [ric17FreePerimeterWeight, hp, ScoopLaw.fillingWeight_eq_scoopEquiv_weight])
    have hp0 : (R.ρ : ℝ≥0∞) ^ (2 * j) ≠ 0 :=
      pow_ne_zero _ (ENNReal.coe_ne_zero.mpr R.ρ_pos.ne')
    have hpT : (R.ρ : ℝ≥0∞) ^ (2 * j) ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
    have hc : (r : ℝ≥0∞) ^ j * ((R.a : ℝ≥0∞)⁻¹ * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * j)) =
        (R.a : ℝ≥0∞)⁻¹ := by
      rw [mul_left_comm, hr, ENNReal.coe_pow, ← pow_mul, ← ENNReal.inv_pow,
        ENNReal.mul_inv_cancel hp0 hpT, mul_one]
    rwa [hc] at h

private theorem free_raw_tail_restrict_eq (q : ℕ → ℝ≥0) (r : ℝ≥0)
    (R : Ric17ScoopIdentification q) (hr : r = R.ρ ^ 2) (k : ℕ) :
    Measure.map scoopGH ((ric17FreePerimeterMeasure q r).restrict (atLeastPerimeterEvent k)) =
      (R.a : ℝ≥0∞)⁻¹ • Measure.map (contractedGH ∘ finiteTreeOrLeaf)
        ((BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure).restrict
          (BGW.StableTrees.Attraction.sizeGeEvent (2 * k + 1))) :=
  map_tail_restrict_eq (free_measure_ae_even q r) R k _ measurable_scoopGH
    measurable_contractedGH_finiteTreeOrLeaf (fun j _ => free_raw_exact_restrict_eq q r R hr j)

private theorem boltzmann_weight_on_cell (q : ℕ → ℝ≥0) (j : ℕ)
    (M : Σ m, BoundaryMap m) (hM : some M ∈ perimeterEvent j) :
    (mapWeight q (some M) : ℝ≥0∞) = (q j : ℝ≥0∞) *
      (scoopWeight q (scoopEquiv M) : ℝ≥0∞) := by
  have hp := (some_mem_perimeterEvent j M).mp hM
  rw [map_scoopEquiv_weight, ENNReal.coe_mul]
  simp [rootFaceWeight, hp]

end BGW.RandomMaps
