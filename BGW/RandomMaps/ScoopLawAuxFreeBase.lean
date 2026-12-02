/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopLawAuxCore
import all BGW.RandomMaps.ScoopLawAuxSums

/-! Richier's root-face-free perimeter measure and its admissibility structure. -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory GromovHausdorff
open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped ENNReal NNReal BigOperators Classical

namespace BGW.RandomMaps

/-- Discrete measurable structure on maps of [KortchemskiRichier2020]. -/
local instance optionalBoundaryMapFreeBaseMeasurableSpace : MeasurableSpace OptionalBoundaryMap := ⊤

/-! ## §E. Richier's free-perimeter law and its unconditional tail transport -/

/-- The root-face-free, perimeter-tilted weight in [Richier2017]. The vertex map has weight one,
and every odd-perimeter map has weight zero. -/
@[expose] def ric17FreePerimeterWeight (q : ℕ → ℝ≥0) (r : ℝ≥0) : OptionalBoundaryMap → ℝ≥0∞
  | none => 1
  | some M =>
      (r : ℝ≥0∞) ^ (M.2.perimeter / 2) * (fillingWeight q M : ℝ≥0∞)

/-- Richier's unnormalized counting measure on boundary maps. -/
@[expose] def ric17FreePerimeterMeasure (q : ℕ → ℝ≥0) (r : ℝ≥0) : Measure OptionalBoundaryMap :=
  Measure.sum fun M : OptionalBoundaryMap => ric17FreePerimeterWeight q r M • Measure.dirac M

/-- The free-perimeter partition function `F(r)` in [Richier2017]. -/
@[expose] def ric17FreePerimeterPartition (q : ℕ → ℝ≥0) (r : ℝ≥0) : ℝ≥0∞ :=
  ∑' M : OptionalBoundaryMap, ric17FreePerimeterWeight q r M

/-- Normalizability of the free-perimeter law, the measure-theoretic admissibility requirement. -/
structure Ric17FreePerimeterAdmissibility (q : ℕ → ℝ≥0) (r : ℝ≥0) : Prop where
  /-- The partition function is nonzero. -/
  partition_pos : 0 < ric17FreePerimeterPartition q r
  /-- The partition function is finite. -/
  partition_ne_top : ric17FreePerimeterPartition q r ≠ ∞

theorem ScoopLaw.ric17FreePerimeterMeasure_apply_tsum
    (q : ℕ → ℝ≥0) (r : ℝ≥0) (S : Set OptionalBoundaryMap) (hS : MeasurableSet S) :
    ric17FreePerimeterMeasure q r S = ∑' M : OptionalBoundaryMap,
      if M ∈ S then ric17FreePerimeterWeight q r M else 0 := by
  rw [ric17FreePerimeterMeasure, Measure.sum_apply _ hS]
  apply tsum_congr
  intro M
  by_cases hM : M ∈ S <;>
    simp [Measure.smul_apply, Measure.dirac_apply' _ hS, hM]

theorem ScoopLaw.ric17FreePerimeterMeasure_perimeterEvent_eq_pos
    (q : ℕ → ℝ≥0) (r : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (R : Ric17ScoopIdentification q) (hr : r = R.ρ ^ 2) :
    ric17FreePerimeterMeasure q r (perimeterEvent k) =
      (R.a : ℝ≥0∞)⁻¹ * BGW.LocallyFinite.bienaymeLaw R.ν.toMeasure
        (BGW.LocallyFinite.sizeEvent (2 * k + 1)) := by
  classical
  let n := 2 * k + 1
  have hn : 2 ≤ n := by omega
  let E : {t : ScoopTree | t.1.size = n} ≃ SizeCell .even n :=
    { toFun := fun t => ⟨⟨t.1.1, .even⟩, rfl, t.2⟩
      invFun := fun t => ⟨⟨t.1.tree, by
        have ht : t.1.tree.size = n := t.2.2
        omega⟩, t.2.2⟩
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro t
        apply Subtype.ext
        apply TwoTypeTree.ext
        · rfl
        · exact t.2.1.symm }
  let K := E.trans (jsCollapseSizeEquiv n)
  calc
    ric17FreePerimeterMeasure q r (perimeterEvent k) = ∑' M : Σ m, BoundaryMap m,
        if M.2.perimeter = 2 * k then
          (r : ℝ≥0∞) ^ k * (scoopWeight q (scoopEquiv M) : ℝ≥0∞) else 0 := by
      rw [ScoopLaw.ric17FreePerimeterMeasure_apply_tsum _ _ _ (by trivial),
        tsum_optionScoopLaw]
      simp only [none_mem_perimeterEvent, hk.ne', ↓reduceIte, zero_add]
      apply tsum_congr
      intro M
      by_cases hM : M.2.perimeter = 2 * k
      · simp [ric17FreePerimeterWeight, hM,
          ScoopLaw.fillingWeight_eq_scoopEquiv_weight]
      · simp [hM]
    _ = ∑' D : ScoopData, if (scoopEquiv.symm D).2.perimeter = 2 * k then
        (r : ℝ≥0∞) ^ k * (scoopWeight q D : ℝ≥0∞) else 0 := by
      let v : ScoopData → ℝ≥0∞ := fun D =>
        if (scoopEquiv.symm D).2.perimeter = 2 * k then
          (r : ℝ≥0∞) ^ k * (scoopWeight q D : ℝ≥0∞) else 0
      calc
        _ = ∑' M : Σ m, BoundaryMap m, v (scoopEquiv M) := by
          apply tsum_congr
          intro M
          simp only [v]
          rw [show scoopEquiv.symm (scoopEquiv M) = M from scoopEquiv.symm_apply_apply M]
        _ = _ := scoopEquiv.tsum_eq v
    _ = ∑' D : ScoopData, if D.1.1.size = n then
        (r : ℝ≥0∞) ^ k * (scoopWeight q D : ℝ≥0∞) else 0 := by
      apply tsum_congr
      intro D
      have hp' : (scoopEquiv.symm D).2.perimeter = 2 * k ↔ D.1.1.size = n := by
        rw [scoopEquiv_symm_apply]
        have h := D.perimeter_glue
        dsimp [n]
        omega
      exact if_congr hp' rfl rfl
    _ = ∑' t : ScoopTree, ∑' D : ScoopFibre t, if D.1.1.1.size = n then
        (r : ℝ≥0∞) ^ k * (scoopWeight q D.1 : ℝ≥0∞) else 0 :=
      (ENNReal.tsum_fiberwise _ (fun D : ScoopData => D.1)).symm
    _ = ∑' t : {t : ScoopTree | t.1.size = n},
        (r : ℝ≥0∞) ^ k * scoopedTreeWeight q t := by
      calc
        _ = ∑' t : ScoopTree, if t.1.size = n then
            (r : ℝ≥0∞) ^ k * scoopedTreeWeight q t else 0 := by
          apply tsum_congr
          intro t
          by_cases ht : t.1.size = n
          · rw [ite_eq_left ht]
            calc
              _ = ∑' D : ScoopFibre t,
                  (r : ℝ≥0∞) ^ k * (scoopWeight q D.1 : ℝ≥0∞) := by
                apply tsum_congr
                intro D
                rw [ite_eq_left]
                simpa [D.2] using ht
              _ = _ := by
                rw [ENNReal.tsum_mul_left, scoopedTreeWeight]

          · rw [ite_eq_right ht]
            apply ENNReal.tsum_eq_zero.mpr
            intro D
            rw [ite_eq_right]
            intro hD
            apply ht
            simpa [D.2] using hD
        _ = _ := by
          simpa [Set.indicator] using
            (tsum_subtype {t : ScoopTree | t.1.size = n}
              (fun t => (r : ℝ≥0∞) ^ k * scoopedTreeWeight q t)).symm
    _ = ∑' t : {t : ScoopTree | t.1.size = n},
        (R.a : ℝ≥0∞)⁻¹ * BGW.PlaneTree.weight (fun n => R.ν n)
          (jsCollapseEven t.1.1) := by
      apply tsum_congr
      intro t
      rw [scoopedTreeWeight_eq q R t]
      have hs : t.1.1.size = n := t.2
      have ht : t.1.1.size - 1 = 2 * k := by omega
      rw [ht]
      have hp0 : (R.ρ : ℝ≥0∞) ^ (2 * k) ≠ 0 :=
        pow_ne_zero _ (ENNReal.coe_ne_zero.mpr R.ρ_pos.ne')
      have hpT : (R.ρ : ℝ≥0∞) ^ (2 * k) ≠ ∞ :=
        ENNReal.pow_ne_top ENNReal.coe_ne_top
      have hp : (r : ℝ≥0∞) ^ k * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * k) = 1 := by
        rw [hr, ENNReal.coe_pow, ← pow_mul, ← ENNReal.inv_pow,
          ENNReal.mul_inv_cancel hp0 hpT]
      calc
        _ = (R.a : ℝ≥0∞)⁻¹ *
            ((r : ℝ≥0∞) ^ k * (R.ρ : ℝ≥0∞)⁻¹ ^ (2 * k)) *
              BGW.PlaneTree.weight (fun n => R.ν n) (jsCollapseEven t.1.1) := by
          ac_rfl
        _ = _ := by rw [hp, mul_one]
    _ = (R.a : ℝ≥0∞)⁻¹ * ∑' t : {t : PlaneTree // t.size = n},
        BGW.PlaneTree.weight (fun n => R.ν n) t.1 := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      simpa [K, E] using K.tsum_eq (fun t => BGW.PlaneTree.weight (fun n => R.ν n) t.1)
    _ = _ := by
      rw [BGW.LocallyFinite.bienaymeLaw_sizeEvent]
      dsimp [n]
      congr 1
      let E0 : {t : PlaneTree // t.size = n} ≃ {t : PlaneTree | t.size = n} :=
        { toFun := fun t => t
          invFun := fun t => t
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      calc
        (∑' t : {t : PlaneTree // t.size = n},
            BGW.PlaneTree.weight (fun n => R.ν n) t.1) =
            ∑' t : {t : PlaneTree | t.size = n},
              BGW.PlaneTree.weight (fun n => R.ν n) t.1 :=
          E0.tsum_eq (fun t => BGW.PlaneTree.weight (fun n => R.ν n) t.1)
        _ = ∑' t : PlaneTree, if t.size = n then
            BGW.PlaneTree.weight (fun n => R.ν n) t else 0 := by
          simpa [Set.indicator] using
            (tsum_subtype {t : PlaneTree | t.size = n}
              (fun t => BGW.PlaneTree.weight (fun n => R.ν n) t))
      all_goals
        apply tsum_congr
        intro t
        by_cases ht : t.size = n <;>
          simp [n, ht, PMF.toMeasure_apply_singleton]


end BGW.RandomMaps

end
