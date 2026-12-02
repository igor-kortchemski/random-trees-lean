/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCoding
public import BGW.Skorokhod.JumpMatching
public import BGW.Looptrees.CodedDist
public import BGW.Looptrees.DiscreteCoding
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Module.Cardinality
public import BGW.Looptrees.AncestorMatchingAux

/-!
# Discrete coordinates and coordinate thresholds

The exact discrete ancestor-coordinate identities and the generic threshold selection used
for matching finite sets of ancestral jumps.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees
open BGW.PlaneTree
open BGW.Looptrees.AncestorMatchingAux

/-- Time i/|τ| of a vertex (not the jump time); [CurienKortchemski2014] l. 1046–1052,1070–1075. -/
def vertexTime (τ : PlaneTree) (i : Fin τ.size) : unitInterval :=
  ⟨(i : ℝ) / τ.size, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr τ.size_pos)).2
      (Nat.cast_le.mpr (Nat.le_of_lt i.isLt))⟩

/-- Jump producing the children of vertex i is at (i+1)/|τ|;
[CurienKortchemski2014] l. 980,1046–1052; blueprint offset correction §5(3). -/
def vertexJumpTime (τ : PlaneTree) (i : Fin τ.size) : unitInterval :=
  ⟨((i : ℝ) + 1) / τ.size, div_nonneg (by positivity) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr τ.size_pos)).2 (by exact_mod_cast i.isLt)⟩

/-- Scaled strict-ancestor coordinate, zero off strict ancestry;
[CurienKortchemski2014] l. 1052,1108. Uses proved slice A rather than totalizing the raw walk
minimum. -/
def discreteTotalCoord (τ : PlaneTree) (B : ℝ) (k j : Fin τ.size) : ℝ :=
  (ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1 : ℝ) / B

/-- true denotes the left-value branch; false the right-value branch;
[CurienKortchemski2014] l. 1110–1119. Explicit branch avoids an ambiguous moving endpoint interface.
-/
def endpointValue (f : D 1 ℝ) (left : Bool) (t : unitInterval) : ℝ :=
  if left then Function.leftLim f t else f t

/-- Left-side coordinates omit exactly the terminal atom; earlier coordinates
are unchanged. [CurienKortchemski2014] l. 582,1113–1119, blueprint B-8 and C remainder. -/
def endpointCoord (f : D 1 ℝ) (left : Bool) (r t : unitInterval) : ℝ :=
  if left = true ∧ r = t then 0 else excursionTotalCoord f r t

/-- Moving endpoint data in aligned time, including convergence of its walk
value to the specified side. [CurienKortchemski2014] l. 1070–1075,1110–1119. -/
def EndpointApproaches (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (f : D 1 ℝ) (σ : ℕ → TimeChange 1)
    (j : (n : ℕ) → Fin (τ n).size) (t : unitInterval) (left : Bool) : Prop :=
  Tendsto (fun n => (σ n).symm (vertexTime (τ n) (j n))) atTop (𝓝 t) ∧
  Tendsto (fun n => ((τ n).lukasiewicz (j n) : ℝ) / B n) atTop
    (𝓝 (endpointValue f left t))

/-- Coordinate-threshold selection, never circle-distance selection;
[CurienKortchemski2014] l. 1077–1080,1102–1117. -/
def selectedCoordinates (f : D 1 ℝ) (left : Bool) (t : unitInterval) (η : ℝ) :
    Set unitInterval := {r | η < endpointCoord f left r t}

/-- Discrete coordinate-threshold selection; [CurienKortchemski2014] l. 1102–1117.
Its cardinal is controlled by coordinate conservation, without a jump cutoff. -/
def discreteSelected (τ : PlaneTree) (B : ℝ) (j : Fin τ.size) (η : ℝ) :
    Finset (Fin τ.size) := Finset.univ.filter (fun k => η < discreteTotalCoord τ B k j)

private theorem stepPath_vertexJumpTime (τ : PlaneTree) (B : ℝ) (i : Fin τ.size) :
    stepPath τ.increments B (vertexJumpTime τ i) =
      ((τ.lukasiewicz (i.val + 1) : ℤ) : ℝ) / B := by
  change ((τ.increments.take
    ⌊(τ.increments.length : ℝ) * (((i : ℝ) + 1) / τ.size)⌋₊).sum : ℝ) / B = _
  rw [length_increments]
  have hN : (τ.size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr τ.size_pos.ne'
  rw [mul_div_cancel₀ _ hN]
  rw [show (i : ℝ) + 1 = ((i.val + 1 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  rfl

theorem leftLim_stepPath_vertexJumpTime (τ : PlaneTree) (B : ℝ)
    (i : Fin τ.size) :
    Function.leftLim (stepPath τ.increments B) (vertexJumpTime τ i) =
      ((τ.lukasiewicz i : ℤ) : ℝ) / B := by
  have hN : 0 < τ.size := τ.size_pos
  have ht : (τ.size : ℝ) * (vertexJumpTime τ i : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by
    change (τ.size : ℝ) * (((i : ℝ) + 1) / τ.size) = _
    field_simp
    norm_num
  rw [leftLim_stepPath_of_mul_eq_nat τ.increments B (N := τ.size)
    (q := i.val + 1) hN (Nat.succ_pos _) (by simp) _ ht]
  simp only [Nat.add_sub_cancel]
  rfl

private theorem lukasiewicz_succ (τ : PlaneTree) (i : Fin τ.size) :
    τ.lukasiewicz (i.val + 1) = τ.lukasiewicz i +
      (childCount τ (τ.dfsEquiv i).1 : ℤ) - 1 := by
  have hi : i.val < τ.increments.length := by simp
  simp only [PlaneTree.lukasiewicz, List.take_add_one, List.sum_append, List.sum_cons,
    List.sum_nil, add_zero, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [show τ.increments[i.val] = (childCount τ (τ.dfsEquiv i).1 : ℤ) - 1 by
    simp [PlaneTree.increments, childCount_dfsEquiv]]
  ring

/-- Circumference differs from the signed path jump by precisely 2/B;
[CurienKortchemski2014] l. 1046–1058. Includes a leaf's negative path jump. -/
theorem discrete_circumference_offset (τ : PlaneTree) (B : ℝ) (i : Fin τ.size) :
    ((childCount τ (τ.dfsEquiv i).1 : ℝ) + 1) / B =
      pathJump (stepPath τ.increments B) (vertexJumpTime τ i) + 2 / B := by
  rw [pathJump, stepPath_vertexJumpTime, leftLim_stepPath_vertexJumpTime,
    lukasiewicz_succ]
  push_cast
  ring

/-- The raw coordinate has offset 1/B on strict ancestors;
[CurienKortchemski2014] l. 1052. The infimum starts at i+1, never at i. -/
theorem discrete_coordinate_offset (τ : PlaneTree) (B : ℝ) (i j : Fin τ.size)
    (hij : i < j) (ha : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    discreteTotalCoord τ B i j =
      (((Finset.Ioc i.val j.val).inf' (Finset.nonempty_Ioc.2 hij) τ.lukasiewicz : ℤ) -
        τ.lukasiewicz i : ℝ) / B + 1 / B := by
  have hc := lukasiewiczCoord_eq_ancestorCoord τ i j ha hij.ne
  have hc' : (ancestorCoord τ (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 : ℝ) =
      (lukasiewiczCoord τ i j : ℝ) := by exact_mod_cast hc.symm
  rw [discreteTotalCoord, hc']
  have hij' : i.val < j.val := hij
  unfold lukasiewiczCoord
  split
  · push_cast
    ring
  · next hlt => exact (hlt hij').elim

private theorem pos_self (w : List ℕ) : cyclePosition w w = 0 := by
  simp [cyclePosition]

private theorem pos_of_not_prefix {w u : List ℕ} (h : ¬ w <+: u) : cyclePosition w u = 0 := by
  simp [cyclePosition, h]

private theorem pos_append_cons (w s : List ℕ) (a : ℕ) :
    cyclePosition w (w ++ a :: s) = a + 1 := by
  rw [cyclePosition]
  simp only [List.prefix_append, ↓reduceIte]
  rw [List.getElem?_append_right (l₁ := w) (l₂ := a :: s) (i := w.length) le_rfl]
  simp

private theorem cyclePosition_lt (τ : PlaneTree) (k i : Fin τ.size) :
    cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv i).1 <
      childCount τ (τ.dfsEquiv k).1 + 1 := by
  by_cases h : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv i).1
  · obtain ⟨s, hs⟩ := h
    rw [← hs]
    cases s with
    | nil => simp [pos_self]
    | cons a s =>
      rw [pos_append_cons]
      have hv : τ.IsVertex ((τ.dfsEquiv k).1 ++ a :: s) := by
        rw [hs]
        exact (τ.dfsEquiv i).2
      obtain ⟨ha, _⟩ := ancestorCoord_append_cons τ _ s a hv
      omega
  · simp [pos_of_not_prefix h]

private theorem reflect_cyclePosition (τ : PlaneTree) (k i : Fin τ.size) :
    (childCount τ (τ.dfsEquiv k).1 + 1 -
        cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv i).1) %
        (childCount τ (τ.dfsEquiv k).1 + 1) =
      ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv i).1 := by
  by_cases h : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv i).1 ∧ k ≠ i
  · have haddr : (τ.dfsEquiv k).1 ≠ (τ.dfsEquiv i).1 := by
      intro heq
      exact h.2 (τ.dfsEquiv.injective (Subtype.ext heq))
    have hb := ancestorCoord_mem_Icc τ (τ.dfsEquiv i).2 h.1 haddr
    rw [ancestorCoord] at hb ⊢
    simp [h.1, haddr] at hb ⊢
    omega
  · have hcoord : ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv i).1 = 0 := by
      rw [ancestorCoord]
      split
      · next hh =>
        apply (h ⟨hh.1, fun hki => hh.2 ?_⟩).elim
        exact congrArg (fun z => (τ.dfsEquiv z).1) hki
      · rfl
    rw [hcoord]
    by_cases hp : (τ.dfsEquiv k).1 <+: (τ.dfsEquiv i).1
    · have hki : k = i := by
        by_contra hne
        exact h ⟨hp, hne⟩
      subst i
      simp [cyclePosition]
    · simp [cyclePosition, hp]

private theorem discrete_cycle_term (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (k i j : Fin τ.size) :
    (cycleDist (childCount τ (τ.dfsEquiv k).1 + 1)
        (cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv i).1)
        (cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv j).1) : ℝ) / B =
      loopCircleDist (((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B)
        (discreteTotalCoord τ B k i) (discreteTotalCoord τ B k j) := by
  let m := childCount τ (τ.dfsEquiv k).1 + 1
  let a : Fin m := ⟨cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv i).1,
    cyclePosition_lt τ k i⟩
  let b : Fin m := ⟨cyclePosition (τ.dfsEquiv k).1 (τ.dfsEquiv j).1,
    cyclePosition_lt τ k j⟩
  have h := congrArg (fun z : ℕ => (z : ℝ) / B) (cycleDist_reflect a b)
  calc
    (cycleDist m a b : ℝ) / B =
        (cycleDist m ((m - a) % m) ((m - b) % m) : ℝ) / B := h.symm
    _ = (cycleDist m
        (ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv i).1)
        (ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1) : ℝ) / B := by
      dsimp only [a, b, m]
      rw [reflect_cyclePosition, reflect_cyclePosition]
    _ = _ := by
      simpa only [m, Nat.cast_add, Nat.cast_one, discreteTotalCoord] using
        cycleDist_cast m _ _ B hB (ancestorCoord_lt τ k i) (ancestorCoord_lt τ k j)

/-- All-pairs discrete (*) in reflected coordinates, including equality
and non-ancestral endpoints; [CurienKortchemski2014] l. 1056–1065, blueprint §5(2). -/
theorem dist_loopPrime_eq_coordinate_sum (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (i j : Fin τ.size) :
    dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ / B =
      ∑ k : Fin τ.size, loopCircleDist
        (((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B)
        (discreteTotalCoord τ B k i) (discreteTotalCoord τ B k j) := by
  rw [dist_loopPrime_eq, dist_loopPrime_eq_sum, ← τ.dfsEquiv.sum_comp]
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simpa only [div_eq_mul_inv] using discrete_cycle_term τ B hB k i j

/-- Ingredient (a), exact conservation after zero extension;
[CurienKortchemski2014] l. 1108. Supplies a cardinal bound, not merely finiteness of a finite type.
-/
theorem sum_discreteTotalCoord (τ : PlaneTree) (B : ℝ) (j : Fin τ.size) :
    (∑ k : Fin τ.size, discreteTotalCoord τ B k j) =
      (τ.height j : ℝ) / B + (τ.lukasiewicz j : ℝ) / B := by
  let S := Finset.univ.filter (fun k : Fin τ.size =>
    (τ.dfsEquiv k).1 <+: (τ.dfsEquiv j).1 ∧ k ≠ j)
  have hzero : (∑ k : Fin τ.size, discreteTotalCoord τ B k j) =
      ∑ k ∈ S, discreteTotalCoord τ B k j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    have hnot : ¬ ((τ.dfsEquiv k).1 <+: (τ.dfsEquiv j).1 ∧ k ≠ j) := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hk
    have hc : ancestorCoord τ (τ.dfsEquiv k).1 (τ.dfsEquiv j).1 = 0 := by
      rw [ancestorCoord]
      split
      · next h =>
        apply (hnot ⟨h.1, fun hkj => h.2 ?_⟩).elim
        exact congrArg (fun z => (τ.dfsEquiv z).1) hkj
      · rfl
    simp [discreteTotalCoord, hc]
  rw [hzero]
  have hterm (k : Fin τ.size) (hk : k ∈ S) :
      discreteTotalCoord τ B k j = (lukasiewiczCoord τ k j : ℝ) / B := by
    have hk' := (Finset.mem_filter.mp hk).2
    rw [discreteTotalCoord, lukasiewiczCoord_eq_ancestorCoord τ k j hk'.1 hk'.2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hs := sum_lukasiewiczCoord τ j
  have hs' : (∑ k ∈ S, lukasiewiczCoord τ k j : ℤ) =
      (τ.height j : ℤ) + τ.lukasiewicz j := by
    simpa only [S] using hs
  rw [← Int.cast_sum, hs']
  push_cast
  ring

/-- Ingredient (a), uniform cardinal control by residual mass;
[CurienKortchemski2014] l. 1102–1108, blueprint §5(3a). -/
theorem discreteSelected_card_bound (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (j : Fin τ.size) (η : ℝ) (hη : 0 < η) :
    η * (discreteSelected τ B j η).card ≤
      (τ.height j : ℝ) / B + (τ.lukasiewicz j : ℝ) / B := by
  have _hη := hη
  calc
    η * (discreteSelected τ B j η).card =
        ∑ _k ∈ discreteSelected τ B j η, η := by simp [mul_comm]
    _ ≤ ∑ k ∈ discreteSelected τ B j η, discreteTotalCoord τ B k j := by
      apply Finset.sum_le_sum
      intro k hk
      exact ((Finset.mem_filter.mp hk).2).le
    _ ≤ ∑ k : Fin τ.size, discreteTotalCoord τ B k j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro k _ _
      exact div_nonneg (Nat.cast_nonneg _) hB.le
    _ = (τ.height j : ℝ) / B + (τ.lukasiewicz j : ℝ) / B :=
      sum_discreteTotalCoord τ B j

theorem endpointCoord_nonneg (e : LoopExcursion) (a : Bool)
    (r t : unitInterval) : 0 ≤ endpointCoord e.1 a r t := by
  by_cases h : a = true ∧ r = t
  · simp [endpointCoord, h]
  · simpa [endpointCoord, h] using (excursionTotalCoord_spec e.1 e.2 r t).1.1

theorem endpointCoord_le_raw (e : LoopExcursion) (a : Bool)
    (r t : unitInterval) : endpointCoord e.1 a r t ≤ excursionTotalCoord e.1 r t := by
  by_cases h : a = true ∧ r = t
  · simpa [endpointCoord, h] using (excursionTotalCoord_spec e.1 e.2 t t).1.1
  · simp [endpointCoord, h]

/-- Positive threshold avoids both endpoints' coordinate spectra and
leaves small residual mass on both sides. [CurienKortchemski2014] l. 1077–1080,1113–1119;
blueprint §5(3), audit §3. No new genericity hypothesis. -/
theorem exists_coordinate_threshold (e : LoopExcursion)
    (hex : ExcursionExhaustion e.1) (s t : unitInterval) (a b : Bool)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧
      (∀ r, endpointCoord e.1 a r s ≠ η ∧ endpointCoord e.1 b r t ≠ η) ∧
      (selectedCoordinates e.1 a s η).Finite ∧
      (selectedCoordinates e.1 b t η).Finite ∧
      (∑' r : unitInterval, if endpointCoord e.1 a r s ≤ η then
        endpointCoord e.1 a r s else 0) < ε ∧
      (∑' r : unitInterval, if endpointCoord e.1 b r t ≤ η then
        endpointCoord e.1 b r t else 0) < ε := by
  have _hex := hex
  have hsum_s := summable_excursionTotalCoord e.1 e.2 s
  have hsum_t := summable_excursionTotalCoord e.1 e.2 t
  obtain ⟨δs, hδs, htail_s⟩ := exists_coordinate_tail_bound _ hsum_s
    (fun r => (excursionTotalCoord_spec e.1 e.2 r s).1.1) hε
  obtain ⟨δt, hδt, htail_t⟩ := exists_coordinate_tail_bound _ hsum_t
    (fun r => (excursionTotalCoord_spec e.1 e.2 r t).1.1) hε
  let C := (fun r => excursionTotalCoord e.1 r s) ''
      (Function.support fun r => excursionTotalCoord e.1 r s) ∪
    (fun r => excursionTotalCoord e.1 r t) ''
      (Function.support fun r => excursionTotalCoord e.1 r t)
  have hC : C.Countable := (hsum_s.countable_support.image _).union
    (hsum_t.countable_support.image _)
  have hδ : 0 < min (min δs δt) ε := lt_min (lt_min hδs hδt) hε
  obtain ⟨η, ⟨hη0, hηδ⟩, hηC⟩ := (hC.dense_compl ℝ).inter_open_nonempty
    (Ioo 0 (min (min δs δt) ε)) isOpen_Ioo (Set.nonempty_Ioo.mpr hδ)
  have hηs : η < δs := hηδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hηt : η < δt := hηδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hηε : η < ε := hηδ.trans_le (min_le_right _ _)
  have hraw_s : ∀ r, excursionTotalCoord e.1 r s ≠ η := by
    intro r hr
    apply hηC
    apply Set.mem_union_left
    refine ⟨r, ?_, hr⟩
    intro hz
    change excursionTotalCoord e.1 r s = 0 at hz
    rw [hz] at hr
    exact hη0.ne hr
  have hraw_t : ∀ r, excursionTotalCoord e.1 r t ≠ η := by
    intro r hr
    apply hηC
    apply Set.mem_union_right
    refine ⟨r, ?_, hr⟩
    intro hz
    change excursionTotalCoord e.1 r t = 0 at hz
    rw [hz] at hr
    exact hη0.ne hr
  refine ⟨η, hη0, hηε, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    constructor
    · by_cases h : a = true ∧ r = s
      · simp [endpointCoord, h, hη0.ne]
      · simpa [endpointCoord, h] using hraw_s r
    · by_cases h : b = true ∧ r = t
      · simp [endpointCoord, h, hη0.ne]
      · simpa [endpointCoord, h] using hraw_t r
  · apply (finite_gt_of_summable _ hsum_s hη0).subset
    intro r hr
    change η < endpointCoord e.1 a r s at hr
    by_cases h : a = true ∧ r = s
    · exact ((not_lt_of_ge hη0.le) (by simpa [endpointCoord, h] using hr)).elim
    · simpa [endpointCoord, h] using hr
  · apply (finite_gt_of_summable _ hsum_t hη0).subset
    intro r hr
    change η < endpointCoord e.1 b r t at hr
    by_cases h : b = true ∧ r = t
    · exact ((not_lt_of_ge hη0.le) (by simpa [endpointCoord, h] using hr)).elim
    · simpa [endpointCoord, h] using hr
  · have hsmall : Summable (fun r : unitInterval =>
        if endpointCoord e.1 a r s ≤ η then endpointCoord e.1 a r s else 0) :=
      Summable.of_nonneg_of_le
        (fun r => by split <;> simp [endpointCoord_nonneg e a r s])
        (fun r => by
          split
          · exact endpointCoord_le_raw e a r s
          · exact (excursionTotalCoord_spec e.1 e.2 r s).1.1) hsum_s
    have hsmall_raw : Summable (fun r : unitInterval =>
        if excursionTotalCoord e.1 r s ≤ η then excursionTotalCoord e.1 r s else 0) :=
      Summable.of_nonneg_of_le
        (fun r => by split <;> simp [(excursionTotalCoord_spec e.1 e.2 r s).1.1])
        (fun r => by
          split
          · exact le_rfl
          · exact (excursionTotalCoord_spec e.1 e.2 r s).1.1) hsum_s
    apply (hsmall.tsum_le_tsum (fun r => ?_) hsmall_raw).trans_lt (htail_s η hη0 hηs)
    by_cases he : endpointCoord e.1 a r s ≤ η
    · simp only [he, ↓reduceIte]
      by_cases hr : excursionTotalCoord e.1 r s ≤ η
      · simp only [hr, ↓reduceIte]
        exact endpointCoord_le_raw e a r s
      · have hdel : a = true ∧ r = s := by
          by_contra hnot
          have heq : endpointCoord e.1 a r s = excursionTotalCoord e.1 r s := by
            simp [endpointCoord, hnot]
          exact hr (heq ▸ he)
        have hez : endpointCoord e.1 a r s = 0 := by simp [endpointCoord, hdel]
        rw [hez]
        split <;> simp [(excursionTotalCoord_spec e.1 e.2 r s).1.1]
    · simp only [he, ↓reduceIte]
      split <;> simp [(excursionTotalCoord_spec e.1 e.2 r s).1.1]
  · have hsmall : Summable (fun r : unitInterval =>
        if endpointCoord e.1 b r t ≤ η then endpointCoord e.1 b r t else 0) :=
      Summable.of_nonneg_of_le
        (fun r => by split <;> simp [endpointCoord_nonneg e b r t])
        (fun r => by
          split
          · exact endpointCoord_le_raw e b r t
          · exact (excursionTotalCoord_spec e.1 e.2 r t).1.1) hsum_t
    have hsmall_raw : Summable (fun r : unitInterval =>
        if excursionTotalCoord e.1 r t ≤ η then excursionTotalCoord e.1 r t else 0) :=
      Summable.of_nonneg_of_le
        (fun r => by split <;> simp [(excursionTotalCoord_spec e.1 e.2 r t).1.1])
        (fun r => by
          split
          · exact le_rfl
          · exact (excursionTotalCoord_spec e.1 e.2 r t).1.1) hsum_t
    apply (hsmall.tsum_le_tsum (fun r => ?_) hsmall_raw).trans_lt (htail_t η hη0 hηt)
    by_cases he : endpointCoord e.1 b r t ≤ η
    · simp only [he, ↓reduceIte]
      by_cases hr : excursionTotalCoord e.1 r t ≤ η
      · simp only [hr, ↓reduceIte]
        exact endpointCoord_le_raw e b r t
      · have hdel : b = true ∧ r = t := by
          by_contra hnot
          have heq : endpointCoord e.1 b r t = excursionTotalCoord e.1 r t := by
            simp [endpointCoord, hnot]
          exact hr (heq ▸ he)
        have hez : endpointCoord e.1 b r t = 0 := by simp [endpointCoord, hdel]
        rw [hez]
        split <;> simp [(excursionTotalCoord_spec e.1 e.2 r t).1.1]
    · simp only [he, ↓reduceIte]
      split <;> simp [(excursionTotalCoord_spec e.1 e.2 r t).1.1]


end BGW.Looptrees
