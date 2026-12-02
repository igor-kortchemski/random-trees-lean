/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkPrefix
public import BGW.StableTrees.LeafConditioning.LeafLimits.BridgeTerminal

import BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal
import BGW.Skorokhod.Prefix
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxExchange
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkMainAuxLastMark

/-!
# Marked reversal and terminal control

Reversal and final-mark estimates control the terminal oscillation of arbitrary marked bridges.
-/

/- Adapted from the formalization accompanying [Kortchemski2012]. -/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open BGW.StableTrees.LeafConditioning.GeneralA
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.StableTrees.LeafConditioning.LeafLimits
open BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
open BGW.StableTrees.LeafConditioning.LeafLimits.BridgeTerminal
open BGW.StableTrees.LeafConditioning.Vervaat
open BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal Topology

noncomputable section

/-- The marked time-reversal event at signed endpoint `z`. Reversal permutes increments in
`A - 1`, hence preserves the number of marks exactly. -/
def aTimeReversalEvent (A : Set ℕ) (m n : ℕ) (z : ℤ) : Set (ℕ → ℕ) :=
  {ω | walkSum ω m = z ∧ walkACount A ω m = n}

private theorem measurableSet_aTimeReversalEvent (A : Set ℕ) (m n : ℕ) (z : ℤ) :
    MeasurableSet (aTimeReversalEvent A m n z) :=
  (measurable_walkSum m (measurableSet_singleton _)).inter
    (measurable_walkACount A m (measurableSet_singleton _))

private def walkReversalOriginal (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (p : Fin (m + 1) → ℤ) (y : List ℤ) : Prop :=
  y.length = m ∧ (∀ i : Fin (m + 1), (y.take i).sum = p i) ∧ y.sum = z ∧
    BGW.wordACount A y = n

private def walkReversalReversed (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (p : Fin (m + 1) → ℤ) (y : List ℤ) : Prop :=
  y.length = m ∧ (∀ i : Fin (m + 1), (y.reverse.take i).sum = p i) ∧ y.sum = z ∧
    BGW.wordACount A y = n

private theorem walkReversalReversed_iff (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (p : Fin (m + 1) → ℤ) (y : List ℤ) :
    walkReversalReversed A m n z p y ↔ walkReversalOriginal A m n z p y.reverse := by
  unfold walkReversalOriginal walkReversalReversed
  simp [List.sum_reverse, List.length_reverse, BGW.wordACount, List.countP_reverse]

private theorem walkPath_inter_aTimeReversalEvent_eq (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (p : Fin (m + 1) → ℤ) :
    {ω : ℕ → ℕ | walkPath m ω = p} ∩ aTimeReversalEvent A m n z =
      {ω | walkReversalOriginal A m n z p (walkWord ω m)} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, aTimeReversalEvent,
    walkReversalOriginal]
  rw [length_walkWord, sum_walkWord, wordACount_walkWord, funext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨rfl, fun i => ?_, h2, h3⟩
    rw [BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.sum_take_walkWord ω
      (by omega)]
    exact h1 i
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨fun i => ?_, h2, h3⟩
    have hi := h1 i
    rw [BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.sum_take_walkWord ω
      (by omega)] at hi
    exact hi

private theorem reversedPath_inter_aTimeReversalEvent_eq (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (p : Fin (m + 1) → ℤ) :
    {ω : ℕ → ℕ | reversedPath m ω = p} ∩ aTimeReversalEvent A m n z =
      {ω | walkReversalReversed A m n z p (walkWord ω m)} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, aTimeReversalEvent,
    walkReversalReversed]
  rw [length_walkWord, sum_walkWord, wordACount_walkWord, funext_iff]
  have key : ∀ i : Fin (m + 1), ((walkWord ω m).reverse.take i).sum =
      reversedPath m ω i := by
    intro i
    rw [BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.sum_reverse_take
      (length_walkWord ω m) (by omega), sum_walkWord,
      BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.sum_take_walkWord ω (by omega)]
    rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨rfl, fun i => by rw [key]; exact h1 i, h2, h3⟩
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨fun i => by rw [← key]; exact h1 i, h2, h3⟩

private theorem aTimeReversal_atom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (m n : ℕ) (z : ℤ) (p : Fin (m + 1) → ℤ) :
    Measure.infinitePi (fun _ : ℕ => μ) ({ω | walkPath m ω = p} ∩
      aTimeReversalEvent A m n z) =
    Measure.infinitePi (fun _ : ℕ => μ) ({ω | reversedPath m ω = p} ∩
      aTimeReversalEvent A m n z) := by
  rw [walkPath_inter_aTimeReversalEvent_eq, reversedPath_inter_aTimeReversalEvent_eq,
    BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.walkLaw_walkWord_pred_eq_tsum,
    BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.walkLaw_walkWord_pred_eq_tsum]
  let e : List ℤ ≃ List ℤ :=
    ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  rw [← e.tsum_eq]
  refine tsum_congr (fun y => ?_)
  change Measure.infinitePi (fun _ : ℕ => μ)
      {ω | walkWord ω m = y.reverse ∧ walkReversalOriginal A m n z p y.reverse} =
    Measure.infinitePi (fun _ : ℕ => μ)
      {ω | walkWord ω m = y ∧ walkReversalReversed A m n z p y}
  by_cases hq : walkReversalOriginal A m n z p y.reverse
  · have hq' : walkReversalReversed A m n z p y :=
      (walkReversalReversed_iff A m n z p y).2 hq
    simp only [hq, hq', and_true]
    exact BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal.walkLaw_walkWord_eq_of_perm
      μ m (List.reverse_perm y)
  · have hq' : ¬ walkReversalReversed A m n z p y :=
      fun h => hq ((walkReversalReversed_iff A m n z p y).1 h)
    simp [hq, hq']

private theorem aTimeReversal_map (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (A : Set ℕ) (m n : ℕ) (z : ℤ) :
    Measure.map (walkPath m) ((Measure.infinitePi (fun _ : ℕ => μ))[|
      aTimeReversalEvent A m n z]) =
    Measure.map (reversedPath m) ((Measure.infinitePi (fun _ : ℕ => μ))[|
      aTimeReversalEvent A m n z]) := by
  refine Measure.ext_of_singleton (fun p => ?_)
  rw [Measure.map_apply (Vervaat.TimeReversal.measurable_walkPath m) (measurableSet_singleton p),
    Measure.map_apply (Vervaat.TimeReversal.measurable_reversedPath m) (measurableSet_singleton p),
    cond_apply (measurableSet_aTimeReversalEvent A m n z),
    cond_apply (measurableSet_aTimeReversalEvent A m n z)]
  have h := aTimeReversal_atom μ A m n z p
  show _ * Measure.infinitePi (fun _ : ℕ => μ)
      (aTimeReversalEvent A m n z ∩ {ω | walkPath m ω = p}) =
    _ * Measure.infinitePi (fun _ : ℕ => μ)
      (aTimeReversalEvent A m n z ∩ {ω | reversedPath m ω = p})
  rw [Set.inter_comm (aTimeReversalEvent A m n z),
    Set.inter_comm (aTimeReversalEvent A m n z), h]

/-- Original and reversed finite paths have equal masses on every signed marked-reversal path set.
-/
theorem iidWalk_aTimeReversal (μ : PMF ℕ) (A : Set ℕ) (m n : ℕ) (z : ℤ)
    (S : Set (Fin (m + 1) → ℤ)) :
    iidWalk μ (aTimeReversalEvent A m n z ∩ walkPath m ⁻¹' S) =
      iidWalk μ (aTimeReversalEvent A m n z ∩
        BGW.StableTrees.LeafConditioning.reversedPath m ⁻¹' S) := by
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have hT := measurableSet_aTimeReversalEvent A m n z
  have hmap := aTimeReversal_map μ.toMeasure A m n z
  have h1 := congrArg (fun ν : Measure (Fin (m + 1) → ℤ) => ν S) hmap
  simp only [Measure.map_apply (Vervaat.TimeReversal.measurable_walkPath m) hS,
    Measure.map_apply (Vervaat.TimeReversal.measurable_reversedPath m) hS] at h1
  rw [cond_apply hT, cond_apply hT] at h1
  by_cases h0 : iidWalk μ (aTimeReversalEvent A m n z) = 0
  · rw [measure_mono_null Set.inter_subset_left h0, measure_mono_null Set.inter_subset_left h0]
  · exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      (ENNReal.inv_ne_top.2 h0)).1 h1

/-- Marking exactly leaves and choosing endpoint zero recovers the leaf time-reversal event.
-/
theorem aTimeReversalEvent_singleton_zero (m n : ℕ) :
    aTimeReversalEvent {0} m n 0 = timeReversalEvent m n := by
  ext ω
  simp only [aTimeReversalEvent, timeReversalEvent, Set.mem_ofPred_eq, walkACount,
    walkLeafCount, Set.mem_singleton_iff]
  have he (i : ℕ) : ω i = 0 ↔ (ω i : ℤ) - 1 = -1 := by omega
  simp only [he]

private theorem aBridge_succ_iff {A : Set ℕ} {n m : ℕ} {ω : ℕ → ℕ} (hn : 1 ≤ n) :
    (IsAMarkTime A n ω (m + 1) ∧ walkSum ω (m + 1) = -1) ↔
      (ω m ∈ A ∧ ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ))) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum : walkSum ω (m + 1) = walkSum ω m + ((ω m : ℤ) - 1) := by
    unfold walkSum
    rw [Finset.sum_range_succ]
  rw [last_mark_iff A n' ω m, Nat.add_sub_cancel, hsum]
  constructor
  · rintro ⟨⟨hc, hA⟩, hs⟩
    exact ⟨hA, by omega, hc⟩
  · rintro ⟨hA, hs, hc⟩
    exact ⟨⟨hc, hA⟩, by omega⟩

private theorem exists_succ_of_mem_bridgeAtAMark {A : Set ℕ} {n : ℕ} (hn : 1 ≤ n)
    {ω : ℕ → ℕ} (hω : ω ∈ bridgeAtAMark A n) :
    ∃ m, ω m ∈ A ∧ ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ)) := by
  obtain ⟨k, hk, hs⟩ := hω
  rcases k with _ | m
  · exfalso
    have h := hk.1
    simp [walkACount] at h
    omega
  · exact ⟨m, (aBridge_succ_iff hn).1 ⟨hk, hs⟩⟩

private theorem walkACount_congr {A : Set ℕ} {ω ω' : ℕ → ℕ} {q : ℕ}
    (h : ∀ i < q, ω i = ω' i) : walkACount A ω q = walkACount A ω' q := by
  classical
  unfold walkACount
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i (Finset.mem_range.1 hi)]

private theorem walkACount_le (A : Set ℕ) (ω : ℕ → ℕ) (m : ℕ) :
    walkACount A ω m ≤ m := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

private theorem aTimeReversalEvent_congr {A : Set ℕ} {m n : ℕ} {z : ℤ} {ω ω' : ℕ → ℕ}
    (h : ∀ i < m, ω i = ω' i) :
    ω ∈ aTimeReversalEvent A m n z ↔ ω' ∈ aTimeReversalEvent A m n z := by
  simp only [aTimeReversalEvent, Set.mem_ofPred_eq,
    LeafLimits.BridgeTerminal.walkSum_congr h, walkACount_congr h]

private theorem iidWalk_aCoord_inter (μ : PMF ℕ) (m v : ℕ) {G : Set (ℕ → ℕ)}
    (hG : ∀ ω ω' : ℕ → ℕ, (∀ i < m, ω i = ω' i) → (ω ∈ G ↔ ω' ∈ G)) :
    iidWalk μ ({ω | ω m = v} ∩ G) = iidWalk μ G * iidWalk μ {ω | ω m = v} := by
  have hGe : G = LeafLimits.BridgeTerminal.pref m ⁻¹'
      {y | LeafLimits.BridgeTerminal.extendZ m y ∈ G} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact hG _ _ (LeafLimits.BridgeTerminal.extendZ_pref_agree m ω)
  have hind := (LeafLimits.BridgeTerminal.indepFun_pref_coord μ m).measure_inter_preimage_eq_mul
    {y | LeafLimits.BridgeTerminal.extendZ m y ∈ G} {v} (Set.to_countable _).measurableSet
    (measurableSet_singleton v)
  calc iidWalk μ ({ω | ω m = v} ∩ G)
      = iidWalk μ (LeafLimits.BridgeTerminal.pref m ⁻¹'
          {y | LeafLimits.BridgeTerminal.extendZ m y ∈ G} ∩
            (fun ω : ℕ → ℕ => ω m) ⁻¹' {v}) := by
        rw [Set.inter_comm, ← hGe]
        rfl
    _ = iidWalk μ (LeafLimits.BridgeTerminal.pref m ⁻¹'
          {y | LeafLimits.BridgeTerminal.extendZ m y ∈ G}) *
        iidWalk μ ((fun ω : ℕ → ℕ => ω m) ⁻¹' {v}) := hind
    _ = iidWalk μ G * iidWalk μ {ω | ω m = v} := by
        rw [← hGe]
        rfl

private theorem iidWalk_aBridge_inter_le (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (S : (m : ℕ) → Set (Fin (m + 1) → ℤ)) {X X' : Set (ℕ → ℕ)}
    (h1 : ∀ m ω, ω m ∈ A →
      ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ)) →
      ω ∈ X → reversedPath m ω ∈ S m)
    (h2 : ∀ m ω, ω m ∈ A →
      ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ)) →
      walkPath m ω ∈ S m → ω ∈ X') :
    iidWalk μ (bridgeAtAMark A n ∩ X) ≤ iidWalk μ (bridgeAtAMark A n ∩ X') := by
  let R : ℕ × ℕ → Set (ℕ → ℕ) := fun p =>
    {ω | ω p.1 = p.2} ∩ ({_ω | p.2 ∈ A} ∩
      (aTimeReversalEvent A p.1 (n - 1) (-(p.2 : ℤ)) ∩ reversedPath p.1 ⁻¹' S p.1))
  let W : ℕ × ℕ → Set (ℕ → ℕ) := fun p =>
    {ω | ω p.1 = p.2} ∩ ({_ω | p.2 ∈ A} ∩
      (aTimeReversalEvent A p.1 (n - 1) (-(p.2 : ℤ)) ∩ walkPath p.1 ⁻¹' S p.1))
  have hRW : ∀ p, iidWalk μ (R p) = iidWalk μ (W p) := by
    rintro ⟨m, v⟩
    have hrev : ∀ ω ω' : ℕ → ℕ, (∀ i < m, ω i = ω' i) →
        (ω ∈ {_ω : ℕ → ℕ | v ∈ A} ∩
          (aTimeReversalEvent A m (n - 1) (-(v : ℤ)) ∩ reversedPath m ⁻¹' S m) ↔
        ω' ∈ {_ω : ℕ → ℕ | v ∈ A} ∩
          (aTimeReversalEvent A m (n - 1) (-(v : ℤ)) ∩ reversedPath m ⁻¹' S m)) := by
      intro ω ω' h
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        aTimeReversalEvent_congr h, LeafLimits.BridgeTerminal.reversedPath_congr h]
    have hwalk : ∀ ω ω' : ℕ → ℕ, (∀ i < m, ω i = ω' i) →
        (ω ∈ {_ω : ℕ → ℕ | v ∈ A} ∩
          (aTimeReversalEvent A m (n - 1) (-(v : ℤ)) ∩ walkPath m ⁻¹' S m) ↔
        ω' ∈ {_ω : ℕ → ℕ | v ∈ A} ∩
          (aTimeReversalEvent A m (n - 1) (-(v : ℤ)) ∩ walkPath m ⁻¹' S m)) := by
      intro ω ω' h
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        aTimeReversalEvent_congr h, LeafLimits.BridgeTerminal.walkPath_congr h]
    dsimp only [R, W]
    rw [iidWalk_aCoord_inter μ m v hrev, iidWalk_aCoord_inter μ m v hwalk]
    congr 1
    by_cases hv : v ∈ A
    · simp only [hv, Set.ofPred_true, Set.univ_inter]
      exact (iidWalk_aTimeReversal μ A m (n - 1) (-(v : ℤ)) (S m)).symm
    · simp only [hv, Set.ofPred_false, Set.empty_inter]
  have hsubR : bridgeAtAMark A n ∩ X ⊆ ⋃ p, R p := by
    rintro ω ⟨hb, hX⟩
    obtain ⟨m, hA, hT⟩ := exists_succ_of_mem_bridgeAtAMark hn hb
    exact Set.mem_iUnion.2 ⟨(m, ω m), rfl, hA, hT, h1 m ω hA hT hX⟩
  have hsubW : (⋃ p, W p) ⊆ bridgeAtAMark A n ∩ X' := by
    intro ω hω
    obtain ⟨⟨m, v⟩, hv, hA, hT, hW⟩ := Set.mem_iUnion.1 hω
    change ω m = v at hv
    subst hv
    exact ⟨⟨m + 1, (aBridge_succ_iff hn).2 ⟨hA, hT⟩⟩, h2 m ω hA hT hW⟩
  have hWmeas : ∀ p, MeasurableSet (W p) := fun p => by
    dsimp only [W]
    exact ((measurable_pi_apply p.1) (measurableSet_singleton p.2)).inter
      ((MeasurableSet.const _).inter
        ((measurableSet_aTimeReversalEvent A p.1 (n - 1) _).inter
          ((Vervaat.TimeReversal.measurable_walkPath p.1) (Set.to_countable _).measurableSet)))
  have hWdisj : Pairwise (Function.onFun Disjoint W) := by
    rintro ⟨m, v⟩ ⟨m', v'⟩ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hv, hA, hT, -⟩ ⟨hv', hA', hT', -⟩
    change ω m = v at hv
    change ω m' = v' at hv'
    subst hv hv'
    have he := IsAMarkTime.unique ((aBridge_succ_iff hn).2 ⟨hA, hT⟩).1
      ((aBridge_succ_iff hn).2 ⟨hA', hT'⟩).1
    have hmm : m = m' := by omega
    subst hmm
    exact hne rfl
  calc iidWalk μ (bridgeAtAMark A n ∩ X) ≤ iidWalk μ (⋃ p, R p) := measure_mono hsubR
    _ ≤ ∑' p, iidWalk μ (R p) := measure_iUnion_le _
    _ = ∑' p, iidWalk μ (W p) := tsum_congr hRW
    _ = iidWalk μ (⋃ p, W p) := (measure_iUnion hWdisj hWmeas).symm
    _ ≤ iidWalk μ (bridgeAtAMark A n ∩ X') := measure_mono hsubW

private theorem aExists_rev_of_osc {A : Set ℕ} {B : ℕ → ℝ} {n m : ℕ} {ω : ℕ → ℕ}
    (hn : 1 ≤ n) {a η : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hBpos : 0 < B (m + 1))
    (hA : ω m ∈ A) (hT : ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ)))
    (hosc : η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a ≤ (s : ℝ)},
      dist (aBridgeWalkPath A B n ω s)
        (aBridgeWalkPath A B n ω ⟨a, ha0, ha1.le⟩)) :
    ∃ i : ℕ, i + ⌊((m + 1 : ℕ) : ℝ) * a⌋₊ ≤ m ∧
      η < (2 * |(walkSum ω (m - i) : ℝ)| + 1) / B (m + 1) := by
  have hmark := (aBridge_succ_iff hn).2 ⟨hA, hT⟩
  have : Nonempty {s : Set.Icc (0 : ℝ) 1 // a ≤ (s : ℝ)} :=
    ⟨⟨⟨a, ha0, ha1.le⟩, le_rfl⟩⟩
  obtain ⟨⟨s, hs⟩, hηs⟩ := exists_lt_of_lt_ciSup hosc
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hxa : ⌊((m + 1 : ℕ) : ℝ) * a⌋₊ ≤ m := by
    have hlt : ⌊((m + 1 : ℕ) : ℝ) * a⌋₊ < m + 1 := by
      rw [Nat.floor_lt (by positivity)]
      calc ((m + 1 : ℕ) : ℝ) * a < ((m + 1 : ℕ) : ℝ) * 1 := by gcongr
        _ = ((m + 1 : ℕ) : ℝ) := mul_one _
    omega
  have hxs : ⌊((m + 1 : ℕ) : ℝ) * a⌋₊ ≤ ⌊((m + 1 : ℕ) : ℝ) * s⌋₊ :=
    Nat.floor_le_floor (by gcongr)
  have hxs1 : ⌊((m + 1 : ℕ) : ℝ) * s⌋₊ ≤ m + 1 := by
    apply Nat.floor_le_of_le
    nlinarith [s.2.2]
  obtain ⟨i, hi, hle⟩ := LeafLimits.BridgeTerminal.exists_abs_sub_le
    (W := walkSum ω) hmark.2 hxa hxs hxs1
  refine ⟨i, hi, ?_⟩
  calc
    η < dist
        ((walkSum ω ⌊((m + 1 : ℕ) : ℝ) * s⌋₊ : ℝ) / B (m + 1))
        ((walkSum ω ⌊((m + 1 : ℕ) : ℝ) * a⌋₊ : ℝ) / B (m + 1)) := by
      rw [aBridgeWalkPath_apply, aBridgeWalkPath_apply, aMarkTime_eq hmark.1] at hηs
      exact hηs
    _ = |(walkSum ω ⌊((m + 1 : ℕ) : ℝ) * s⌋₊ : ℝ) -
        walkSum ω ⌊((m + 1 : ℕ) : ℝ) * a⌋₊| / B (m + 1) := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hBpos]
    _ ≤ (2 * |(walkSum ω (m - i) : ℝ)| + 1) / B (m + 1) := by gcongr

/-- Exchanging the first and last marked offspring values preserves the joint law of the final
mark time and that value. On a positive-mass stopped bridge this is the marked-entry swap. At zero
or inadmissible count the all-zero Dirac fallback gives equality because both sampled offspring
values are zero. -/
theorem aBridge_mark_exchange {μ : PMF ℕ} {A : Set ℕ} {n : ℕ} (S : Set (ℕ × ℕ)) :
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | (aMarkTime A n ω, ω (aMarkTime A n ω - 1)) ∈ S} =
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | (aMarkTime A n ω, ω (aMarkTime A 1 ω - 1)) ∈ S} := by
  exact WalkMainAuxExchange.bridge_mark_exchange S

/-- The final marked offspring value, normalized by the random clock norming, becomes negligible
under admissible marked bridges. -/
theorem tendsto_aBridge_lastMark_small {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
      {ω | ε * B (aMarkTime A (q k) ω) < (ω (aMarkTime A (q k) ω - 1) : ℝ)})
      atTop (𝓝 0) := by
  exact WalkMainAuxLastMark.last_mark_small hc hne hB hqtop hq aBridge_mark_exchange hε

/-- The terminal-oscillation comparison adds final-mark control to the leaf start-escape event.
The norming bound absorbs the additive `1` in the deterministic estimate. -/
theorem aBridgeLaw_osc_le {μ : PMF ℕ} {A : Set ℕ} {B : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hadm : ZetaAAdmissible μ A n) {η : ℝ} (hη : 0 < η)
    (hBn : ∀ T, n ≤ T → 8 / η ≤ B T) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    {δ : ℝ} (hδ : δ < 1 / 2) (hbδ : 1 - b ≤ δ) (hr : (1 / 2 : ℝ) ≤ 1) :
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // b ≤ (s : ℝ)},
        dist (aBridgeWalkPath A B n ω s)
          (aBridgeWalkPath A B n ω ⟨b, hb0, hb1.le⟩)} ≤
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      ((Skorokhod.restrict hr ∘ aBridgeWalkPath A B n) ⁻¹'
        startEscape (1 / 2) δ (η / 4)) +
    (aBridgeLaw μ A n : Measure (ℕ → ℕ))
      {ω | η / 8 * B (aMarkTime A n ω) < (ω (aMarkTime A n ω - 1) : ℝ)} := by
  set O : Set (ℕ → ℕ) := {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // b ≤ (s : ℝ)},
    dist (aBridgeWalkPath A B n ω s)
      (aBridgeWalkPath A B n ω ⟨b, hb0, hb1.le⟩)} with hO
  set E : Set (ℕ → ℕ) :=
    {ω | η / 8 * B (aMarkTime A n ω) < (ω (aMarkTime A n ω - 1) : ℝ)} with hE
  have hsplit : O ⊆ (O ∩ Eᶜ) ∪ E := fun ω hω => by
    by_cases h : ω ∈ E
    · exact Or.inr h
    · exact Or.inl ⟨hω, h⟩
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add_left ?_ _))
  rw [coe_aBridgeLaw hn hadm, cond_apply (measurableSet_bridgeAtAMark A n),
    cond_apply (measurableSet_bridgeAtAMark A n)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h8η : 0 < 8 / η := by positivity
  have hBclock : ∀ (m : ℕ) (ω : ℕ → ℕ),
      ω ∈ aTimeReversalEvent A m (n - 1) (-(ω m : ℤ)) → 8 / η ≤ B (m + 1) := by
    intro m ω hT
    apply hBn
    have h := hT.2
    have hle := walkACount_le A ω m
    omega
  apply iidWalk_aBridge_inter_le μ A hn (fun m => {p : Fin (m + 1) → ℤ |
    ∃ i : Fin (m + 1), (i : ℕ) + ⌊((m + 1 : ℕ) : ℝ) * b⌋₊ ≤ m ∧
      η * B (m + 1) / 4 < |((p i : ℤ) : ℝ)|})
  · rintro m ω hA hT ⟨hosc, hsmall⟩
    have hmark := (aBridge_succ_iff hn).2 ⟨hA, hT⟩
    have hB2 := hBclock m ω hT
    have hBpos : 0 < B (m + 1) := h8η.trans_le hB2
    obtain ⟨i, hi, hηi⟩ := aExists_rev_of_osc hn hb0 hb1 hBpos hA hT hosc
    refine ⟨⟨i, by omega⟩, hi, ?_⟩
    have hv' : (ω m : ℝ) ≤ η / 8 * B (m + 1) := by
      apply le_of_not_gt
      simpa only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, aMarkTime_eq hmark.1,
        Nat.add_sub_cancel, not_lt] using hsmall
    have hv : (ω m : ℝ) ≤ η * B (m + 1) / 8 := by
      convert hv' using 1; ring
    have htri : |(walkSum ω (m - i) : ℝ)| ≤
        |(walkSum ω (m - i) : ℝ) - walkSum ω m| + (ω m : ℝ) := by
      calc |(walkSum ω (m - i) : ℝ)| =
          |((walkSum ω (m - i) : ℝ) - walkSum ω m) + walkSum ω m| := by ring_nf
        _ ≤ |(walkSum ω (m - i) : ℝ) - walkSum ω m| + |(walkSum ω m : ℝ)| :=
          abs_add_le _ _
        _ = _ := by simp [hT.1, abs_of_nonneg]
    have hηB : 8 ≤ η * B (m + 1) := by
      rw [div_le_iff₀ hη] at hB2
      nlinarith
    have h3 : η * B (m + 1) < 2 * |(walkSum ω (m - i) : ℝ)| + 1 := by
      rwa [lt_div_iff₀ hBpos] at hηi
    have htri' := htri
    rw [abs_sub_comm] at htri'
    simp only [reversedPath, Int.cast_sub]
    nlinarith
  · rintro m ω hA hT ⟨i, hi, hηi⟩
    have hmark := (aBridge_succ_iff hn).2 ⟨hA, hT⟩
    have hBpos : 0 < B (m + 1) := h8η.trans_le (hBclock m ω hT)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hxa := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * b)
    have hi' : ((i : ℕ) : ℝ) + (⌊((m + 1 : ℕ) : ℝ) * b⌋₊ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hi
    have ht1 : ((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) < 1 - b := by
      rw [div_lt_iff₀ hm1]
      push_cast at hxa hi' ⊢
      linarith
    have ht0 : 0 ≤ ((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
    have htδ : ((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ δ := by linarith
    rintro ⟨c', hc', hall⟩
    have h := hall ⟨((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ), ht0, by linarith⟩ htδ
    change |aBridgeWalkPath A B n ω
      ⟨((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ), ht0, by linarith⟩| ≤ c' at h
    rw [aBridgeWalkPath_apply, aMarkTime_eq hmark.1] at h
    have hfl : ⌊((m + 1 : ℕ) : ℝ) *
        (((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))⌋₊ = (i : ℕ) := by
      rw [mul_div_cancel₀ _ hm1.ne', Nat.floor_natCast]
    simp only [hfl] at h
    have hwp : (walkPath m ω i : ℤ) = walkSum ω (i : ℕ) := rfl
    rw [hwp] at hηi
    rw [abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos] at h
    have h3 : η * B (m + 1) / 4 < |(walkSum ω (i : ℕ) : ℝ)| := hηi
    nlinarith

/-- The marked bridge satisfies the terminal oscillation condition required by the Skorokhod
prefix criterion, with prefix convergence needed only at horizon `1 / 2`. -/
theorem aBridge_terminal_oscillation {μ : PMF ℕ} {θ : ℝ} {A : Set ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    (hr : (1 / 2 : ℝ) ≤ 1)
    (hpre : Tendsto (fun k => (aBridgeLaw μ A (q k)).map
      (Skorokhod.restrict hr ∘ aBridgeWalkPath A B (q k))) atTop
      (𝓝 ((stableBridgeLaw θ).map (Skorokhod.restrict hr))))
    {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j < 1)
    (hlim : Tendsto a atTop (𝓝 1)) :
    ∀ η > 0, Tendsto (fun j => limsup (fun k =>
      (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
        {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (aBridgeWalkPath A B (q k) ω s)
            (aBridgeWalkPath A B (q k) ω ⟨a j, ha0 j, (ha1 j).le⟩)}) atTop)
      atTop (𝓝 0) := by
  intro η hη
  have hc4 : 0 < η / 4 := by positivity
  obtain ⟨NB, hNB⟩ := eventually_atTop.1
    (hB.tendsto_norming_atTop.eventually_ge_atTop (8 / η))
  have hK : ∀ᶠ k in atTop, max NB 1 ≤ q k := hqtop.eventually_ge_atTop (max NB 1)
  have hL0 : ∀ j, 0 ≤ limsup (fun k =>
      (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ)).real
        {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (aBridgeWalkPath A B (q k) ω s)
            (aBridgeWalkPath A B (q k) ω ⟨a j, ha0 j, (ha1 j).le⟩)}) atTop := fun j =>
    le_limsup_of_frequently_le (Filter.Frequently.of_forall fun k => measureReal_nonneg)
      (isBoundedUnder_of ⟨1, fun k => measureReal_le_one⟩)
  have hlast := tendsto_aBridge_lastMark_small hc hne hB hqtop hq
    (show 0 < η / 8 by positivity)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδ12, hνδ⟩ := exists_small_startEscape hB.index_mem hr hc4
    (show 0 < ε / 4 by positivity)
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpre
    (isClosed_startEscape (c := η / 4) hδ0.le hδ12)
  have hev := eventually_lt_of_limsup_lt (hport.trans_lt hνδ)
  have hevLast := hlast.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    (hlim.eventually (Ioi_mem_nhds (show 1 - δ < 1 by linarith)))
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL0 j)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop fun k => measureReal_nonneg)
  filter_upwards [hev, hevLast, hK] with k hk1 hklast hk2
  have hn : 1 ≤ q k := le_of_max_le_right hk2
  have hBn : ∀ T, q k ≤ T → 8 / η ≤ B T := fun T hT =>
    hNB T ((le_of_max_le_left hk2).trans hT)
  have haj : 1 - a j ≤ δ := by
    have : 1 - δ < a j := hJ j hj
    linarith
  apply ENNReal.toReal_le_of_le_ofReal (half_pos hε).le
  calc (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ))
        {ω | η < ⨆ s : {s : Set.Icc (0 : ℝ) 1 // a j ≤ (s : ℝ)},
          dist (aBridgeWalkPath A B (q k) ω s)
            (aBridgeWalkPath A B (q k) ω ⟨a j, ha0 j, (ha1 j).le⟩)}
      ≤ (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ))
          ((Skorokhod.restrict hr ∘ aBridgeWalkPath A B (q k)) ⁻¹'
            startEscape (1 / 2) δ (η / 4)) +
        (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ))
          {ω | η / 8 * B (aMarkTime A (q k) ω) <
            (ω (aMarkTime A (q k) ω - 1) : ℝ)} :=
        aBridgeLaw_osc_le hn (hq k) hη hBn (ha0 j) (ha1 j) hδ12 haj hr
    _ ≤ (((aBridgeLaw μ A (q k)).map
          (Skorokhod.restrict hr ∘ aBridgeWalkPath A B (q k)) :
          ProbabilityMeasure _) : Measure (Skorokhod.D (1 / 2) ℝ))
          (startEscape (1 / 2) δ (η / 4)) +
        (aBridgeLaw μ A (q k) : Measure (ℕ → ℕ))
          {ω | η / 8 * B (aMarkTime A (q k) ω) <
            (ω (aMarkTime A (q k) ω - 1) : ℝ)} :=
        add_le_add
          (Measure.le_map_apply ((Skorokhod.measurable_restrict_of_nonneg (by norm_num)
            hr).comp (measurable_aBridgeWalkPath A B (q k))).aemeasurable _) (le_refl _)
    _ ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
        add_le_add hk1.le
          ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
            (show 0 ≤ ε / 4 by positivity)).2 hklast.le)
    _ = ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_add (show 0 ≤ ε / 4 by positivity)
        (show 0 ≤ ε / 4 by positivity)]
      congr 1
      ring

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
