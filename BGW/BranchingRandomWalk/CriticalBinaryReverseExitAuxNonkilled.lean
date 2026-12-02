/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReverse
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReverse
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Critical binary nonkilled exits

Distant-sibling vanishing and global-good killed/nonkilled exit-address comparisons.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## `lemnonkilled`: global-good equality of exit addresses -/

/-- The retained active sibling indices in the last `K` generations. -/
private abbrev criticalWindowSibling (L x : ℝ) (K : ℕ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Prop :=
  criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
    criticalUpperSpineTime L x m - K < kj.1 + 1 ∧
      kj.1 + 1 ≤ criticalUpperSpineTime L x m

open scoped Classical in
/-- A retained sibling subtree has a nonkilled upper exit after a strictly negative prefix. -/
private abbrev criticalSiblingHasReturningExit (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Prop :=
  ∃ n : ℕ, ∃ u : Address, u ∈ generation (tree (criticalOffSpineFields L x m kj)) n ∧
    (∀ k < u.length, position (criticalOffSpineStart x m kj)
      (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
    L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u ∧
    ∃ k < u.length, position (criticalOffSpineStart x m kj)
      (criticalOffSpineFields L x m kj) (u.take k) < 0

/-- On this event no retained active sibling has a returning upper exit. -/
private abbrev criticalNoReturningExitEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
    criticalWindowSibling L x K m kj → ¬criticalSiblingHasReturningExit L x m kj}

open scoped Classical in
/-- Global-good killed exit addresses, including the incoming sibling edge and spine prefix. -/
private abbrev criticalGlobalGoodKilledExitAddressMeasure (κ L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree field) n).filter (fun u =>
      ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
        L < position y field u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
        x m.1 (v ++ u)), Measure.dirac (v ++ u)

open scoped Classical in
/-- Global-good nonkilled exit addresses, including the incoming edge and spine prefix. -/
private abbrev criticalGlobalGoodNonkilledExitAddressMeasure
    (κ L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree field) n).filter (fun u =>
      ((∀ k < u.length, position y field (u.take k) ≤ L) ∧ L < position y field u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
        x m.1 (v ++ u)), Measure.dirac (v ++ u)

open scoped Classical in
/-- An appended good path factors through its incoming prefix and descendant suffix. -/
private theorem binaryReverseExit_goodSiblingPath_append (ρ B x : ℝ) (ω : ReproductionField)
    (v u : Address) :
    GoodSiblingPath ρ B x ω (v ++ u) ↔ GoodSiblingPath ρ B x ω v ∧
      GoodSiblingPath ρ B (position x ω v) (criticalDescendantField ω v) u := by
  unfold GoodSiblingPath
  constructor
  · intro h
    constructor
    · intro k
      let k' : Fin (v ++ u).length := ⟨k.val, by simp only [List.length_append]; omega⟩
      have hk := h k'
      have hget : (v ++ u).get k' = v.get k := by
        simp [k', List.get_eq_getElem, List.getElem_append_left k.isLt]
      have htake : (v ++ u).take k'.val = v.take k.val :=
        List.take_append_of_le_length k.isLt.le
      rw [hget, htake] at hk
      exact hk
    · intro k
      let k' : Fin (v ++ u).length :=
        ⟨v.length + k.val, by simp only [List.length_append]; omega⟩
      have hk := h k'
      have hget : (v ++ u).get k' = u.get k := by
        simp [k', List.get_eq_getElem, List.getElem_append_right]
      have htake : (v ++ u).take k'.val = v ++ u.take k.val := by
        simp [k', List.take_append]
      rw [hget, htake, binaryReverseExit_position_append] at hk
      rw [← criticalDescendantField_apply ω v (u.take k.val)] at hk
      exact hk
  · rintro ⟨hv, hu⟩ k
    by_cases hk : k.val < v.length
    · let kv : Fin v.length := ⟨k.val, hk⟩
      have hget : (v ++ u).get k = v.get kv := by
        simp [kv, List.get_eq_getElem, List.getElem_append_left hk]
      have htake : (v ++ u).take k.val = v.take kv.val :=
        List.take_append_of_le_length hk.le
      rw [hget, htake]
      exact hv kv
    · have hvk : v.length ≤ k.val := by omega
      let ku : Fin u.length := ⟨k.val - v.length, by
        have hlen := k.isLt
        simp only [List.length_append] at hlen
        omega⟩
      have hget : (v ++ u).get k = u.get ku := by
        simp [ku, List.get_eq_getElem, List.getElem_append_right hvk]
      have htake : (v ++ u).take k.val = v ++ u.take ku.val := by
        simp [ku, List.take_append, List.take_of_length_le hvk]
      rw [hget, htake, binaryReverseExit_position_append]
      rw [← criticalDescendantField_apply ω v (u.take ku.val)]
      exact hu ku

open scoped Classical in
/-- The global good killed filter is the incoming-prefix indicator times the local suffix. `_hκ`
preserves the `1 ≤ κ` goodness-parameter domain; the pointwise factorization is formal. -/
private theorem binaryReverseExit_globalGoodKilledExitAddressMeasure_eq_prefix (κ L x : ℝ)
    (_hκ : 1 ≤ κ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalGlobalGoodKilledExitAddressMeasure κ L x m kj =
      if GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (highBarrierGoodExitAddressMeasure κ L (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  classical
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  by_cases hp : GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
      x m.1 v
  · rw [ite_eq_left hp]
    unfold criticalGlobalGoodKilledExitAddressMeasure highBarrierGoodExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            x m.1 (v ++ u)), Measure.dirac (v ++ u)) = _
    rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
    apply congrArg Measure.sum
    funext n
    rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
    by_cases ha : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · have hfield : field = criticalDescendantField m.1 v := by
        simp only [field, criticalOffSpineFields, ha, ↓reduceIte, v]
      have hy : position x m.1 v = y := rfl
      have hgood (u : Address) :
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
              x m.1 (v ++ u) ↔
            GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
              y field u := by
        have h := binaryReverseExit_goodSiblingPath_append criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 v u
        rw [hy] at h
        rw [hfield]
        exact ⟨fun hg => (h.mp hg).2, fun hg => h.mpr ⟨hp, hg⟩⟩
      rw [show (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            x m.1 (v ++ u)) =
        (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            y field u) by
        ext u
        simp only [Finset.mem_filter, hgood]]
      apply Finset.sum_congr rfl
      intro u _
      exact (Measure.map_dirac' (measurable_of_countable _) u).symm
    · have hfield : field = criticalEmptyField := by
        simp only [field, criticalOffSpineFields, ha, ↓reduceIte]
      have hfield' : criticalOffSpineFields L x m kj = criticalEmptyField := hfield
      have hempty : criticalEmptyField [] = (0, fun _ => 0) := rfl
      have hy : position x m.1 v = y := rfl
      have hp' : GoodSiblingPath criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) x m.1
            (criticalSpineAddress m.2 kj.1 ++ [kj.2]) := hp
      have hnil : GoodSiblingPath criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) y criticalEmptyField [] := by
        simp [GoodSiblingPath]
      cases n with
      | zero =>
          simp [Finset.sum_filter, hfield, hfield', generation,
            criticalOffSpineStart, hy, hp', hnil, v]
      | succ n =>
          simp [hempty, hfield, hfield', generation, criticalOffSpineStart,
            degree_tree]
  · rw [ite_eq_right hp]
    unfold criticalGlobalGoodKilledExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree field) n).filter (fun u =>
        ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
          L < position y field u) ∧
        GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (v ++ u)), Measure.dirac (v ++ u)) = 0
    apply Measure.sum_eq_zero.mpr
    intro n
    have hnot (u : Address) : ¬GoodSiblingPath criticalBinaryTilt
        (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 (v ++ u) := by
      intro hg
      exact hp (binaryReverseExit_goodSiblingPath_append criticalBinaryTilt
        (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 v u |>.mp hg).1
    simp only [hnot, and_false, Finset.filter_false, Finset.sum_empty]

open scoped Classical in
/-- The global good nonkilled filter factors through the same incoming prefix and suffix. -/
private theorem binaryReverseExit_globalGoodNonkilledExitAddressMeasure_eq_prefix (κ L x : ℝ)
    (_hκ : 1 ≤ κ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj =
      if GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (nonkilledHighBarrierGoodExitAddressMeasure κ L (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  classical
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  let y := criticalOffSpineStart x m kj
  let field := criticalOffSpineFields L x m kj
  by_cases hp : GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
      x m.1 v
  · rw [ite_eq_left hp]
    unfold criticalGlobalGoodNonkilledExitAddressMeasure nonkilledHighBarrierGoodExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            x m.1 (v ++ u)), Measure.dirac (v ++ u)) = _
    rw [Measure.map_sum (measurable_of_countable _).aemeasurable]
    apply congrArg Measure.sum
    funext n
    rw [Measure.map_finset_sum (measurable_of_countable _).aemeasurable]
    by_cases ha : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · have hfield : field = criticalDescendantField m.1 v := by
        simp only [field, criticalOffSpineFields, ha, ↓reduceIte, v]
      have hy : position x m.1 v = y := rfl
      have hgood (u : Address) :
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
              x m.1 (v ++ u) ↔
            GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
              y field u := by
        have h := binaryReverseExit_goodSiblingPath_append criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 v u
        rw [hy] at h
        rw [hfield]
        exact ⟨fun hg => (h.mp hg).2, fun hg => h.mpr ⟨hp, hg⟩⟩
      rw [show (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            x m.1 (v ++ u)) =
        (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
            y field u) by
        ext u
        simp only [Finset.mem_filter, hgood]]
      apply Finset.sum_congr rfl
      intro u _
      exact (Measure.map_dirac' (measurable_of_countable _) u).symm
    · have hfield : field = criticalEmptyField := by
        simp only [field, criticalOffSpineFields, ha, ↓reduceIte]
      have hfield' : criticalOffSpineFields L x m kj = criticalEmptyField := hfield
      have hempty : criticalEmptyField [] = (0, fun _ => 0) := rfl
      have hy : position x m.1 v = y := rfl
      have hp' : GoodSiblingPath criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) x m.1
            (criticalSpineAddress m.2 kj.1 ++ [kj.2]) := hp
      have hnil : GoodSiblingPath criticalBinaryTilt
          (L + 2 * Real.log κ / criticalBinaryTilt) y criticalEmptyField [] := by
        simp [GoodSiblingPath]
      cases n with
      | zero =>
          simp [Finset.sum_filter, hfield, hfield', generation,
            criticalOffSpineStart, hy, hp', hnil, v]
      | succ n =>
          simp [hempty, hfield, hfield', generation, criticalOffSpineStart,
            degree_tree]
  · rw [ite_eq_right hp]
    unfold criticalGlobalGoodNonkilledExitAddressMeasure
    change Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree field) n).filter (fun u =>
        ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
          L < position y field u) ∧
        GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (v ++ u)), Measure.dirac (v ++ u)) = 0
    apply Measure.sum_eq_zero.mpr
    intro n
    have hnot (u : Address) : ¬GoodSiblingPath criticalBinaryTilt
        (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 (v ++ u) := by
      intro hg
      exact hp (binaryReverseExit_goodSiblingPath_append criticalBinaryTilt
        (L + 2 * Real.log κ / criticalBinaryTilt) x m.1 v u |>.mp hg).1
    simp only [hnot, and_false, Finset.filter_false, Finset.sum_empty]

/-- Full and global-good nonkilled sibling exit addresses, before the height map. -/
private abbrev criticalSiblingNonkilledPair (κ L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address × Measure Address :=
  ((nonkilledHighBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u),
    criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj)

/-- Full killed sibling exit addresses in the original global address space. -/
private abbrev criticalGlobalKilledExitAddressMeasure (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  (highBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)

/-- Full nonkilled sibling exit addresses in the original global address space. -/
private abbrev criticalGlobalNonkilledExitAddressMeasure (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  (nonkilledHighBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)

open scoped Classical in
private theorem binaryReverseExit_localExitMeasure_eq_of_noReturning {L x : ℝ} {K : ℕ}
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) (P : Address → Prop) :
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ∈ Set.Icc 0 L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧
        P u), Measure.dirac u) =
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧
        P u), Measure.dirac u) := by
  classical
  apply congrArg Measure.sum
  funext n
  have hfilter :
      (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ∈ Set.Icc 0 L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧
        P u) =
      (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧
        P u) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, ⟨⟨hpre, hexit⟩, hP⟩⟩
      exact ⟨hu, ⟨fun k hk => (hpre k hk).2, hexit⟩, hP⟩
    · rintro ⟨hu, ⟨⟨hpre, hexit⟩, hP⟩⟩
      have hnonneg : ∀ k < u.length, 0 ≤ position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) := by
        intro k hk
        by_contra hneg
        apply hm.2 kj hkj
        exact ⟨n, u, hu, hpre, hexit, k, hk, lt_of_not_ge hneg⟩
      exact ⟨hu, ⟨fun k hk => ⟨hnonneg k hk, hpre k hk⟩, hexit⟩, hP⟩
  rw [hfilter]

/-- No returning exits identifies the full killed and nonkilled exit addresses. -/
private theorem criticalSiblingExitAddressMeasure_eq_of_noReturning {L x : ℝ} {K : ℕ}
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) :
    criticalGlobalKilledExitAddressMeasure L x m kj =
      criticalGlobalNonkilledExitAddressMeasure L x m kj := by
  have h := binaryReverseExit_localExitMeasure_eq_of_noReturning hm hkj (fun _ => True)
  simp only [and_true] at h
  unfold criticalGlobalKilledExitAddressMeasure criticalGlobalNonkilledExitAddressMeasure
  rw [highBarrierExitAddressMeasure, nonkilledHighBarrierExitAddressMeasure, h]

/-- On the no-returning event, global-good killed and nonkilled addresses agree for every `κ`. -/
private theorem criticalGlobalGoodExitAddressMeasure_eq_of_noReturning {κ L x : ℝ} {K : ℕ}
    (hκ : 1 ≤ κ) {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) :
    criticalGlobalGoodKilledExitAddressMeasure κ L x m kj =
      criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj := by
  classical
  have h := binaryReverseExit_localExitMeasure_eq_of_noReturning hm hkj
    (GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
      (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) ·)
  rw [binaryReverseExit_globalGoodKilledExitAddressMeasure_eq_prefix κ L x hκ m kj,
    binaryReverseExit_globalGoodNonkilledExitAddressMeasure_eq_prefix κ L x hκ m kj]
  split_ifs with hp
  · rw [highBarrierGoodExitAddressMeasure, nonkilledHighBarrierGoodExitAddressMeasure, h]
  · rfl

open scoped Classical in
/-- AHZ's `Γ(L,K)` event: full and unit-good global exit addresses agree in the window. -/
private abbrev criticalNonkilledWindowEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
    criticalWindowSibling L x K m kj →
      (criticalGlobalKilledExitAddressMeasure L x m kj,
        criticalGlobalGoodKilledExitAddressMeasure 1 L x m kj) =
      (criticalGlobalNonkilledExitAddressMeasure L x m kj,
        criticalGlobalGoodNonkilledExitAddressMeasure 1 L x m kj)}

/-- No returning exits implies the full and unit-good window equality event. -/
private theorem criticalNoReturningExitEvent_subset_nonkilledWindowEvent (L x : ℝ) (K : ℕ) :
    criticalNoReturningExitEvent L x K ⊆ criticalNonkilledWindowEvent L x K := by
  intro m hm
  refine ⟨hm.1, fun kj hkj => ?_⟩
  apply Prod.ext
  · exact criticalSiblingExitAddressMeasure_eq_of_noReturning hm hkj
  · exact criticalGlobalGoodExitAddressMeasure_eq_of_noReturning (le_refl 1) hm hkj

private theorem binaryReverseExit_measurableSet_windowSibling (L x : ℝ) (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {m : CriticalMarkedField | criticalWindowSibling L x K m kj} := by
  have hs := (binarySpinal_measurableSet_offSpineSibling kj).preimage
    (measurable_criticalStoppedSpineData L x)
  have ht := measurable_criticalUpperSpineTime L x
  exact hs.inter ((measurableSet_lt (ht.sub measurable_const) measurable_const).inter
    (measurableSet_le measurable_const ht))

private theorem binaryReverseExit_measurableSet_returningExit (L x : ℝ) (kj : ℕ × ℕ) :
    MeasurableSet {m : CriticalMarkedField | criticalSiblingHasReturningExit L x m kj} := by
  have hw : Measurable (fun m : CriticalMarkedField => criticalOffSpineFields L x m kj) :=
    (measurable_pi_apply kj).comp (measurable_criticalOffSpineFields L x)
  have hy : Measurable (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) := by
    have hstart : (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) =
        fun m => criticalMarkedPosition x m kj.1 +
          (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1) := by
      funext m
      exact binaryReverseExit_position_append_singleton x m.1 (criticalSpineAddress m.2 kj.1) kj.2
    rw [hstart]
    exact (binaryReverseExit_measurable_markedPosition x kj.1).add
      ((measurable_pi_apply (kj.2 - 1)).comp (measurable_snd.comp (by
        simpa using binaryReverseExit_measurable_spineField ([] : Address) kj.1)))
  let hpos (u : Address) := (CriticalProgenyMoments.measurable_position_joint u).comp
    (hy.prodMk hw)
  rw [show {m : CriticalMarkedField | criticalSiblingHasReturningExit L x m kj} =
      ⋃ n : ℕ, ⋃ u : Address, {m | u ∈ generation
        (tree (criticalOffSpineFields L x m kj)) n} ∩
        (⋂ k : Fin u.length, {m | position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k.val) ≤ L}) ∩
        {m | L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u} ∩
        (⋃ k : Fin u.length, {m | position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k.val) < 0}) by
    ext m
    simp only [criticalSiblingHasReturningExit, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Fin.forall_iff, Fin.exists_iff, exists_prop, and_assoc]]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
    ((((MeasurableSet.of_discrete (s := {s : Finset Address | u ∈ s})).preimage
      ((measurable_generation n).comp (measurable_tree.comp hw))).inter
      (MeasurableSet.iInter fun k : Fin u.length =>
        measurableSet_le (hpos (u.take k.val)) measurable_const)).inter
      (measurableSet_lt measurable_const (hpos u))).inter
      (MeasurableSet.iUnion fun k : Fin u.length =>
        measurableSet_lt (hpos (u.take k.val)) measurable_const)

private theorem binaryReverseExit_noReturning_of_exitEquality {L x : ℝ} {m : CriticalMarkedField}
    (kj : ℕ × ℕ) (heq : criticalGlobalKilledExitAddressMeasure L x m kj =
      criticalGlobalNonkilledExitAddressMeasure L x m kj) :
    ¬criticalSiblingHasReturningExit L x m kj := by
  classical
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  rintro ⟨n, u, hgen, hpre, hupper, k, hk, hneg⟩
  let f := criticalOffSpineFields L x m kj
  let y := criticalOffSpineStart x m kj
  let v := criticalSpineAddress m.2 kj.1 ++ [kj.2]
  have hset : MeasurableSet ({v ++ u} : Set Address) := measurableSet_singleton _
  have hpreim : (fun w : Address => v ++ w) ⁻¹' {v ++ u} = {u} := by
    ext w
    simp
  have heval := congrArg (fun μ : Measure Address => μ {v ++ u}) heq
  change ((highBarrierExitAddressMeasure L y f).map (fun w => v ++ w)) {v ++ u} =
      ((nonkilledHighBarrierExitAddressMeasure L y f).map (fun w => v ++ w)) {v ++ u} at heval
  rw [Measure.map_apply (measurable_of_countable _) hset, hpreim,
    Measure.map_apply (measurable_of_countable _) hset, hpreim] at heval
  have hzero : highBarrierExitAddressMeasure L y f {u} = 0 := by
    unfold highBarrierExitAddressMeasure
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    apply ENNReal.tsum_eq_zero.mpr
    intro j
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro w hw
    have hne : w ≠ u := by
      rintro rfl
      exact (not_le_of_gt hneg) ((Finset.mem_filter.mp hw).2.1 k hk).1
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne]
  have hpositive : 1 ≤ nonkilledHighBarrierExitAddressMeasure L y f {u} := by
    unfold nonkilledHighBarrierExitAddressMeasure
    rw [Measure.sum_apply _ (measurableSet_singleton _)]
    refine le_trans ?_ (ENNReal.le_tsum n)
    rw [Measure.finsetSum_apply]
    have hmem : u ∈ (generation (tree f) n).filter (fun w =>
        (∀ k < w.length, position y f (w.take k) ≤ L) ∧ L < position y f w) :=
      Finset.mem_filter.mpr ⟨hgen, hpre, hupper⟩
    simpa using Finset.single_le_sum (f := fun w : Address => Measure.dirac w {u})
      (fun _ _ => zero_le) hmem
  rw [← heval, hzero] at hpositive
  exact one_ne_zero (le_antisymm hpositive zero_le)

private theorem binaryReverseExit_nonkilledWindowEvent_eq_noReturning (L x : ℝ) (K : ℕ) :
    criticalNonkilledWindowEvent L x K = criticalNoReturningExitEvent L x K := by
  apply Set.Subset.antisymm _ (criticalNoReturningExitEvent_subset_nonkilledWindowEvent L x K)
  intro m hm
  exact ⟨hm.1, fun kj hkj =>
    binaryReverseExit_noReturning_of_exitEquality kj (congrArg Prod.fst (hm.2 kj hkj))⟩

private theorem binaryReverseExit_measurableSet_noReturning (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalNoReturningExitEvent L x K) := by
  rw [show criticalNoReturningExitEvent L x K =
      {m : CriticalMarkedField | K < criticalUpperSpineTime L x m} ∩ ⋂ kj : ℕ × ℕ,
        {m | criticalWindowSibling L x K m kj}ᶜ ∪
        {m | criticalSiblingHasReturningExit L x m kj}ᶜ by
    ext m
    simp only [criticalNoReturningExitEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]]
  exact (measurableSet_lt measurable_const (measurable_criticalUpperSpineTime L x)).inter
    (MeasurableSet.iInter fun kj => (binaryReverseExit_measurableSet_windowSibling L x K kj).compl.union
      (binaryReverseExit_measurableSet_returningExit L x kj).compl)

/-- The retained-window comparison event is measurable. -/
private theorem measurableSet_criticalNonkilledWindowEvent (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalNonkilledWindowEvent L x K) := by
  rw [binaryReverseExit_nonkilledWindowEvent_eq_noReturning]
  exact binaryReverseExit_measurableSet_noReturning L x K

end BGW.BranchingRandomWalk
