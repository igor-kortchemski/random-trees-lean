/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferSelectionAux

/-!
# Dominant-graft residual counts

The selected graft and its ordered complement decompose both colour totals. Positivity of the
graft count therefore identifies the selected cell with valid, untruncated subtractions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- The ordered forest remaining after deleting the selected graft. -/
noncomputable def nonDominantGrafts (d : RootGraftData) : List TwoTypeTree :=
  match dominantGraft d with
  | none => []
  | some i => d.eraseGraft i

/-- The white-first remainder `(U,V)` in the non-dominant forest. This coordinate convention
matches the selected cell `(N-1-V,A-a-U)`. -/
noncomputable def nonDominantCounts (d : RootGraftData) : ℕ × ℕ :=
  ((nonDominantGrafts d |>.map fun t => count t .odd).sum,
    (nonDominantGrafts d |>.map fun t => count t .even).sum)

/-- The selected graft itself, or `none` for an empty forest. -/
noncomputable def dominantGraftTree (d : RootGraftData) : Option TwoTypeTree :=
  (dominantGraft d).map fun i => d.grafts.get i

/-- Black and white counts of the selected graft, with `(0,0)` when no graft exists. -/
noncomputable def dominantGraftCounts (d : RootGraftData) : ℕ × ℕ :=
  match dominantGraftTree d with
  | none => (0, 0)
  | some t => (count t .even, count t .odd)

/-- Conditioning signature `((a,b),(U,V))`, with the white-first remainder directly exposed. -/
noncomputable def rootConditioningSummary (d : RootGraftData) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((d.whiteDegree, d.graftCount), nonDominantCounts d)

/-- Summary law used as the output of moving-row forest LLT/normalizer asymptotics. -/
noncomputable def rootConditioningSummaryLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (shiftedRootDataLaw w N A h).map rootConditioningSummary

/-- Positive graft count gives the exact selected cell and valid subtractions. -/
theorem dominantGraftCounts_eq {N A : ℕ} (t : CountCell .even N A)
    (hb : 0 < (rootGraftData t.1.tree).graftCount) :
    let d := rootGraftData t.1.tree
    let (U, V) := nonDominantCounts d
    V < N ∧ d.whiteDegree + U ≤ A ∧
      dominantGraftCounts d = (N - 1 - V, A - d.whiteDegree - U) := by
  classical
  dsimp only
  let d := rootGraftData t.1.tree
  have hb' : 0 < d.graftCount := hb
  obtain ⟨j, hj⟩ : ∃ j, dominantGraft d = some j := by
    by_cases hd : dominantGraft d = none
    · exfalso
      have hg := (dominantGraft_eq_none_iff d).mp hd
      have hz : d.graftCount = 0 := by
        simp only [RootGraftData.graftCount, hg, List.length_nil]
      omega
    · cases hdom : dominantGraft d with
      | none => exact (hd hdom).elim
      | some j => exact ⟨j, rfl⟩
  have hdecomp : d.grafts.take j.1 ++ d.grafts.get j :: d.grafts.drop (j.1 + 1) =
      d.grafts := by
    change d.grafts.take j.1 ++ d.grafts[j.1] :: d.grafts.drop (j.1 + 1) = d.grafts
    rw [List.getElem_cons_drop j.isLt, List.take_append_drop]
  have hsum (f : TwoTypeTree → ℕ) :
      (d.grafts.map f).sum =
        ((d.eraseGraft j).map f).sum + f (d.grafts.get j) := by
    have hs := congrArg (fun l => (l.map f).sum) hdecomp
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hs
    simp only [RootGraftData.eraseGraft, List.map_append, List.sum_append]
    omega
  have hgrafts : nonDominantGrafts d = d.eraseGraft j := by
    simp [nonDominantGrafts, hj]
  have hV : (nonDominantCounts d).2 =
      ((d.eraseGraft j).map fun u => count u .even).sum := by
    simp [nonDominantCounts, hgrafts]
  have hU : (nonDominantCounts d).1 =
      ((d.eraseGraft j).map fun u => count u .odd).sum := by
    simp [nonDominantCounts, hgrafts]
  have ht : dominantGraftTree d = some (d.grafts.get j) := by
    simp [dominantGraftTree, hj]
  have hc : dominantGraftCounts d =
      (count (d.grafts.get j) .even, count (d.grafts.get j) .odd) := by
    simp [dominantGraftCounts, ht]
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have hN : N = 1 + (((d.eraseGraft j).map fun u => count u .even).sum +
      count (d.grafts.get j) .even) := by
    calc
      N = 1 + d.blackCount := by
        rw [← t.2.2.1, ← htroot, count_even_rootGraftData]
      _ = 1 + (((d.eraseGraft j).map fun u => count u .even).sum +
          count (d.grafts.get j) .even) := congrArg (Nat.add 1) (hsum fun u => count u .even)
  have hA : A = d.whiteDegree + (((d.eraseGraft j).map fun u => count u .odd).sum +
      count (d.grafts.get j) .odd) := by
    calc
      A = d.whiteDegree + d.whiteCount := by
        rw [← t.2.2.2, ← htroot, count_odd_rootGraftData]
      _ = d.whiteDegree + (((d.eraseGraft j).map fun u => count u .odd).sum +
          count (d.grafts.get j) .odd) :=
        congrArg (Nat.add d.whiteDegree) (hsum fun u => count u .odd)
  refine ⟨?_, ?_, ?_⟩
  · change (nonDominantCounts d).2 < N
    omega
  · change d.whiteDegree + (nonDominantCounts d).1 ≤ A
    omega
  rw [hc]
  apply Prod.ext
  · change count (d.grafts.get j) .even = N - 1 - (nonDominantCounts d).2
    omega
  · change count (d.grafts.get j) .odd = A - d.whiteDegree - (nonDominantCounts d).1
    omega

private theorem nonDominantCounts_eq_zero_of_graftCount_zero (d : RootGraftData)
    (hb : d.graftCount = 0) : nonDominantCounts d = (0, 0) := by
  have hg : d.grafts.length = 0 := hb
  simp [nonDominantCounts, nonDominantGrafts, dominantGraft, hg]

private theorem emptySummary_condition {N A a U V : ℕ} (t : CountCell .even N A)
    (heq : rootConditioningSummary (rootGraftData t.1.tree) = ((a, 0), (U, V))) :
    N = 1 ∧ a = A ∧ U = 0 ∧ V = 0 := by
  let d := rootGraftData t.1.tree
  have ha : d.whiteDegree = a := congrArg (fun s => s.1.1) heq
  have hb : d.graftCount = 0 := congrArg (fun s => s.1.2) heq
  have hU : (nonDominantCounts d).1 = U := congrArg (fun s => s.2.1) heq
  have hV : (nonDominantCounts d).2 = V := congrArg (fun s => s.2.2) heq
  have hg : d.grafts = [] := by
    simpa only [RootGraftData.graftCount, List.length_eq_zero_iff] using hb
  have hz := nonDominantCounts_eq_zero_of_graftCount_zero d hb
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have hN : N = 1 + d.blackCount := by
    rw [← t.2.2.1, ← htroot, count_even_rootGraftData]
  have hA : A = d.whiteDegree + d.whiteCount := by
    rw [← t.2.2.2, ← htroot, count_odd_rootGraftData]
  have hbz : d.blackCount = 0 := by
    simp only [RootGraftData.blackCount, hg, List.map_nil, List.sum_nil]
  have hw : d.whiteCount = 0 := by
    simp only [RootGraftData.whiteCount, hg, List.map_nil, List.sum_nil]
  rw [hbz, Nat.add_zero] at hN
  rw [hw, Nat.add_zero] at hA
  have hN0 : N = 1 := by omega
  have hA0 : d.whiteDegree = A := by omega
  refine ⟨hN0, ha.symm.trans hA0, ?_, ?_⟩
  · exact hU ▸ congrArg Prod.fst hz
  · exact hV ▸ congrArg Prod.snd hz

open scoped Classical in
/-- With no black grafts the tree is a star. On a positive shifted cell that star is forced
when there is only one black vertex. -/
theorem rootConditioningSummaryLaw_apply_empty (w : VertexType → ℕ → ℝ≥0)
    (N A a U V : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) :
    rootConditioningSummaryLaw w N A h ((a, 0), (U, V)) =
      if N = 1 ∧ a = A ∧ U = 0 ∧ V = 0 then 1 else 0 := by
  classical
  by_cases hc : N = 1 ∧ a = A ∧ U = 0 ∧ V = 0
  · rw [ite_eq_left hc]
    obtain ⟨hN, hA, hU, hV⟩ := hc
    subst N
    subst a
    subst U
    subst V
    unfold rootConditioningSummaryLaw shiftedRootDataLaw
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp_rw [rootCountPMF_apply]
    have hall (t : CountCell .even 1 A) :
        rootConditioningSummary (rootGraftData t.1.tree) = ((A, 0), (0, 0)) := by
      let d := rootGraftData t.1.tree
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      have hcount : count ⟨t.1.tree, .even⟩ .even = 1 := by
        rw [htroot]
        exact t.2.2.1
      have hN : 1 = 1 + d.blackCount := hcount.symm.trans (count_even_rootGraftData t.1.tree)
      have hA : A = d.whiteDegree + d.whiteCount := by
        rw [← t.2.2.2, ← htroot, count_odd_rootGraftData]
      have hb : d.blackCount = 0 := by omega
      have hg : d.grafts = [] := by
        simp only [RootGraftData.blackCount, List.sum_eq_zero_iff_forall_eq_nat] at hb
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro u hu
        have hu0 := hb (count u .even) (List.mem_map_of_mem hu)
        have hroot : u.rootType = .even := by
          change u ∈ rootGrafts t.1.tree at hu
          obtain ⟨white, hw, hu⟩ := List.mem_flatMap.mp hu
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
          rfl
        have hp := one_le_count_rootType u
        rw [hroot] at hp
        omega
      have hb0 : d.graftCount = 0 := by
        simp only [RootGraftData.graftCount, hg, List.length_nil]
      have hw : d.whiteCount = 0 := by
        simp only [RootGraftData.whiteCount, hg, List.map_nil, List.sum_nil]
      rw [hb, Nat.add_zero] at hN
      rw [hw, Nat.add_zero] at hA
      have ha : d.whiteDegree = A := by omega
      have hz := nonDominantCounts_eq_zero_of_graftCount_zero d hb0
      change ((d.whiteDegree, d.graftCount), nonDominantCounts d) = ((A, 0), (0, 0))
      rw [hb0, hz, ha]
    simp only [Function.comp_def, hall, ite_true]
    rw [← ENNReal.sum_div]
    change (∑ t : CountCell .even 1 A,
      ((rootTwoTypeWeight (Function.update w .even (degreeShift (w .even))) w t.1 : ℝ≥0) :
        ℝ≥0∞)) /
      (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even 1 A :
        ℝ≥0∞) = 1
    rw [← ENNReal.ofNNReal_finsetSum]
    exact ENNReal.div_self (ENNReal.coe_ne_zero.mpr h.ne') ENNReal.coe_ne_top
  · rw [ite_eq_right hc]
    unfold rootConditioningSummaryLaw shiftedRootDataLaw
    rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases heq : rootConditioningSummary (rootGraftData t.1.tree) = ((a, 0), (U, V))
    · exact (hc (emptySummary_condition t heq)).elim
    · rw [Function.comp_def, ite_eq_right (Ne.symm heq)]

open scoped Classical in
/-- An impossible subtraction gives zero summary mass on a nonempty-graft summary. -/
theorem rootConditioningSummaryLaw_apply_invalid (w : VertexType → ℕ → ℝ≥0)
    (N A a b U V : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (hinvalid : N ≤ V ∨ A < a + U) :
    rootConditioningSummaryLaw w N A h ((a, b), (U, V)) = 0 := by
  classical
  unfold rootConditioningSummaryLaw shiftedRootDataLaw
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
  apply Finset.sum_eq_zero
  intro t ht
  by_cases heq : rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V))
  · exfalso
    let d := rootGraftData t.1.tree
    have ha : d.whiteDegree = a := congrArg (fun s => s.1.1) heq
    have hb : d.graftCount = b := congrArg (fun s => s.1.2) heq
    have hUV : nonDominantCounts d = (U, V) := congrArg Prod.snd heq
    by_cases hb0 : b = 0
    · have hbz := hb.trans hb0
      have hg : d.grafts = [] := by
        simpa only [RootGraftData.graftCount, List.length_eq_zero_iff] using hbz
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      have hN : N = 1 + d.blackCount := by
        rw [← t.2.2.1, ← htroot, count_even_rootGraftData]
      have hA : A = d.whiteDegree + d.whiteCount := by
        rw [← t.2.2.2, ← htroot, count_odd_rootGraftData]
      have hb0 : d.blackCount = 0 := by
        simp only [RootGraftData.blackCount, hg, List.map_nil, List.sum_nil]
      have hw : d.whiteCount = 0 := by
        simp only [RootGraftData.whiteCount, hg, List.map_nil, List.sum_nil]
      rw [hb0, Nat.add_zero] at hN
      rw [hw, Nat.add_zero] at hA
      have hN0 : N = 1 := by omega
      have hA0 : d.whiteDegree = A := by omega
      have hz := nonDominantCounts_eq_zero_of_graftCount_zero d hbz
      rw [hz] at hUV
      simp only [Prod.mk.injEq] at hUV
      have hAA : a = A := ha.symm.trans hA0
      omega
    · have hbpos : 0 < d.graftCount := by omega
      have hvalid := dominantGraftCounts_eq t hbpos
      dsimp only at hvalid
      rw [hUV] at hvalid
      rw [ha] at hvalid
      omega
  · rw [Function.comp_def, ite_eq_right (Ne.symm heq)]

end BGW.Multitype.TwoType
