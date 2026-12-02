/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitFiniteExits
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Error probabilities in the finite-barrier comparison

This module privately imports `CriticalBinaryReverseExitFiniteExits` for proof use only. The
module's public
event names come from its ordinary import; its event bodies and private lemmas are unfolded in
proofs only, and the expanded `Lhut0` estimate is implemented by a private proof. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

/-- Sum of the two early-event probabilities and the no-return probability deficit. -/
public def windowErrorProbability (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (K : ℕ) (L : ℝ) : ℝ :=
  (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x (criticalDistantSiblingExitEvent L x K)).toReal +
    (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x (criticalDaryEarlySpineFatalityEvent _d₀ _hd₀ L x
      K)).toReal +
    (1 - (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x (criticalNoReturningExitEvent
      L x
      K)).toReal)

/-- For large retained windows the total comparison error is eventually small in the barrier.
    The uniform parameters are explicit. -/
public theorem small_window_errors (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 <
  ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ L : ℝ in atTop, windowErrorProbability _d₀ _hd₀ x K L < ε := by
  let μ := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  have hsmall (s : ℝ → Set CriticalMarkedField) (h : limsup (fun L => (μ (s L)).toReal)
      atTop < ε / 3) : ∀ᶠ L in atTop, (μ (s L)).toReal < ε / 3 := by
    refine eventually_lt_of_limsup_lt h ⟨1, ?_⟩
    change ∀ᶠ L : ℝ in atTop, (μ (s L)).toReal ≤ 1
    exact Eventually.of_forall fun _ => measureReal_le_one
  have ht : 0 < ε / 3 := by positivity
  filter_upwards [(criticalDaryLhut0_distant _d₀ _hd₀ hx).eventually (Iio_mem_nhds ht),
    (criticalDaryLhut0_spine _d₀ _hd₀ hx).eventually (Iio_mem_nhds ht)] with K hd hs
  filter_upwards [hsmall _ hd, hsmall _ hs,
    (tendsto_criticalDaryNoReturningExitEvent_probability _d₀ _hd₀ hx K).eventually
      (Ioi_mem_nhds (show 1 - ε / 3 < 1 by linarith))] with L h₁ h₂ h₃
  change 1 - ε / 3 < (μ (criticalNoReturningExitEvent L x K)).toReal at h₃
  change (μ _).toReal + (μ _).toReal + (1 - (μ _).toReal) < ε
  linarith

/-- Implementation of the expanded `Lhut0`(ii) estimate: the supplier's early-fatality event is
unfolded in this private proof only. -/
private theorem expanded_lhut0_spine_impl (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L x m ∧ ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x
          m.1
          (criticalSpineAddress m.2 (k + 1))}).toReal) atTop) atTop (𝓝 0) :=
  expanded_criticalDaryLhut0_spine _d₀ _hd₀ hx

/-- The expanded AHZ `Lhut0`(ii) estimate: early failure of the global spine sibling test
disappears in the double limit. This is `criticalDaryLhut0_spine` with its event unfolded. -/
public theorem expanded_lhut0_spine (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun r : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x {m | ∃ k : ℕ,
        k + r < criticalUpperSpineTime L x m ∧ ¬GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x
          m.1
          (criticalSpineAddress m.2 (k + 1))}).toReal) atTop) atTop (𝓝 0) :=
  expanded_criticalDaryLhut0_spine _d₀ _hd₀ hx

/-! ## Measurability of the no-return event -/

private theorem measurableSet_offSpineSibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (kj : ℕ × ℕ) :
    MeasurableSet {m : CriticalMarkedField |
      criticalOffSpineSibling (criticalStoppedSpineData L x m) kj} := by
  have ht := measurable_criticalUpperSpineTime L x
  have hd : Measurable (fun m : CriticalMarkedField => m.2 kj.1) :=
    (measurable_pi_apply kj.1).comp measurable_snd
  have hc : Measurable (fun m : CriticalMarkedField =>
      (m.1 (criticalSpineAddress m.2 kj.1 ++ [])).1) :=
    measurable_fst.comp (finiteReverseExit_measurable_spineField [] kj.1)
  have heq : {m : CriticalMarkedField |
      criticalOffSpineSibling (criticalStoppedSpineData L x m) kj} =
      {m | kj.1 < criticalUpperSpineTime L x m} ∩ ({_m | 1 ≤ kj.2} ∩
        ({m | kj.2 = m.2 kj.1}ᶜ ∩
          {m | kj.2 ≤ (m.1 (criticalSpineAddress m.2 kj.1 ++ [])).1})) := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, List.append_nil]
    by_cases h1 : kj.1 < criticalUpperSpineTime L x m
    · simp [criticalOffSpineSibling, criticalStoppedSpineData, h1, restrictActive, ofActive]
    · simp [criticalOffSpineSibling, criticalStoppedSpineData, h1]
  rw [heq]
  exact (measurableSet_lt measurable_const ht).inter (MeasurableSet.const _ |>.inter
    ((measurableSet_eq_fun measurable_const hd).compl.inter
      (measurableSet_le measurable_const hc)))

private theorem measurable_offSpineStart (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (kj : ℕ × ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) := by
  rw [show (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) =
      (fun m => criticalMarkedPosition x m kj.1 +
        (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1)) by
    funext m
    exact finiteReverseExit_position_append_singleton x m.1 (criticalSpineAddress m.2 kj.1) kj.2]
  exact (finiteReverseExit_measurable_markedPosition x kj.1).add
    ((measurable_pi_apply (kj.2 - 1)).comp (measurable_snd.comp (by
      simpa using finiteReverseExit_measurable_spineField ([] : Address) kj.1)))

private theorem measurable_offSpinePosition (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (kj : ℕ × ℕ) (u :
  Address) :
    Measurable (fun m : CriticalMarkedField =>
      position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) := by
  have hw : Measurable (fun m : CriticalMarkedField => criticalOffSpineFields L x m kj) :=
    (measurable_pi_apply kj).comp (measurable_criticalOffSpineFields L x)
  have hshift (y : ℝ) (ω : ReproductionField) : position y ω u = y + position 0 ω u := by
    rw [position_eq_add_sum_increments, position_eq_add_sum_increments, zero_add]
  rw [show (fun m : CriticalMarkedField =>
      position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) =
      fun m => criticalOffSpineStart x m kj + position 0 (criticalOffSpineFields L x m kj) u by
    funext m
    exact hshift _ _]
  exact (measurable_offSpineStart _d₀ _hd₀ x kj).add ((measurable_position 0 u).comp hw)

private theorem measurableSet_noReturning (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalNoReturningExitEvent L x K) := by
  have ht := measurable_criticalUpperSpineTime L x
  have hwin (kj : ℕ × ℕ) :
      MeasurableSet {m : CriticalMarkedField | criticalWindowSibling L x K m kj} :=
    (measurableSet_offSpineSibling _d₀ _hd₀ L x kj).inter
      ((measurableSet_lt (ht.sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_const ht))
  have hret (kj : ℕ × ℕ) :
      MeasurableSet {m : CriticalMarkedField | criticalSiblingHasReturningExit L x m kj} := by
    have hw : Measurable (fun m : CriticalMarkedField => criticalOffSpineFields L x m kj) :=
      (measurable_pi_apply kj).comp (measurable_criticalOffSpineFields L x)
    let hpos (u : Address) := measurable_offSpinePosition _d₀ _hd₀ L x kj u
    rw [show {m : CriticalMarkedField | criticalSiblingHasReturningExit L x m kj} =
        ⋃ n : ℕ, ⋃ u : Address, {m | u ∈ generation
          (tree (criticalOffSpineFields L x m kj)) n} ∩
          (⋂ k : Fin u.length, {m | position (criticalOffSpineStart x m kj)
            (criticalOffSpineFields L x m kj) (u.take k.val) ≤ L}) ∩
          {m | L < position (criticalOffSpineStart x m kj)
            (criticalOffSpineFields L x m kj) u} ∩
          (⋃ k : Fin u.length, {m | position (criticalOffSpineStart x m kj)
            (criticalOffSpineFields L x m kj) (u.take k.val) < 0}) by
      ext m
      simp only [criticalSiblingHasReturningExit, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_inter_iff, Set.mem_iInter, Fin.forall_iff, Fin.exists_iff, exists_prop,
        and_assoc]]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
      ((((MeasurableSet.of_discrete (s := {s : Finset Address | u ∈ s})).preimage
        ((measurable_generation n).comp (measurable_tree.comp hw))).inter
        (MeasurableSet.iInter fun k : Fin u.length =>
          measurableSet_le (hpos (u.take k.val)) measurable_const)).inter
        (measurableSet_lt measurable_const (hpos u))).inter
        (MeasurableSet.iUnion fun k : Fin u.length =>
          measurableSet_lt (hpos (u.take k.val)) measurable_const)
  rw [show criticalNoReturningExitEvent L x K =
      {m : CriticalMarkedField | K < criticalUpperSpineTime L x m} ∩ ⋂ kj : ℕ × ℕ,
        {m | criticalWindowSibling L x K m kj}ᶜ ∪
        {m | criticalSiblingHasReturningExit L x m kj}ᶜ by
    ext m
    simp only [criticalNoReturningExitEvent, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]]
  exact (measurableSet_lt measurable_const ht).inter
    (MeasurableSet.iInter fun kj => (hwin kj).compl.union (hret kj).compl)

/-! ## The bad window event -/

/-- Outside an event of probability at most `windowErrorProbability _d₀ _hd₀`, the window is
nonempty, distant active siblings have no killed upper exit, the spine test holds before it, and
no retained sibling has a nonkilled upper exit after a negative prefix. -/
public theorem exists_windowBadSet (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {x : ℝ} (hx : 0 ≤ x) (L : ℝ) (K : ℕ) :
    ∃ S : Set CriticalMarkedField,
      (criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x S).toReal ≤ windowErrorProbability _d₀ _hd₀ x
        K L ∧
      ∀ m ∉ S, K < criticalUpperSpineTime L x m ∧
        (∀ kj : ℕ × ℕ, kj.1 + K < criticalUpperSpineTime L x m →
          criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
          absorbedAtLevel L (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
            (criticalOffSpineFields L x m kj) = 0) ∧
        (∀ k : ℕ, k + K < criticalUpperSpineTime L x m →
          GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x m.1 (criticalSpineAddress m.2 (k + 1)))
            ∧
        (∀ kj : ℕ × ℕ, criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
          criticalUpperSpineTime L x m - K < kj.1 + 1 →
          ∀ (n : ℕ), ∀ u ∈ generation (tree (criticalOffSpineFields L x m kj)) n,
            (∀ i < u.length, position (position x m.1
              (criticalSpineAddress m.2 kj.1 ++ [kj.2])) (criticalOffSpineFields L x m kj)
                (u.take i) ≤ L) →
            L < position (position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]))
              (criticalOffSpineFields L x m kj) u →
            ∀ i < u.length, 0 ≤ position (position x m.1
              (criticalSpineAddress m.2 kj.1 ++ [kj.2])) (criticalOffSpineFields L x m kj)
                (u.take i)) := by
  let μ := criticalDaryPositiveMarkedFieldLaw _d₀ _hd₀ x
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability _d₀ _hd₀ hx
  let D := criticalDistantSiblingExitEvent L x K
  let E := criticalDaryEarlySpineFatalityEvent _d₀ _hd₀ L x K
  let N := criticalNoReturningExitEvent L x K
  refine ⟨D ∪ E ∪ Nᶜ, ?_, ?_⟩
  · have hS : μ (D ∪ E ∪ Nᶜ) ≤ μ D + μ E + (1 - μ N) := by
      calc
        μ (D ∪ E ∪ Nᶜ) ≤ μ (D ∪ E) + μ Nᶜ := measure_union_le _ _
        _ ≤ μ D + μ E + μ Nᶜ := add_le_add_left (measure_union_le _ _) _
        _ = μ D + μ E + (1 - μ N) := by rw [prob_compl_eq_one_sub (measurableSet_noReturning _d₀
          _hd₀
          L x K)]
    have hfin : μ D + μ E + (1 - μ N) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top μ D, measure_ne_top μ E⟩,
        ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self⟩
    calc
      (μ (D ∪ E ∪ Nᶜ)).toReal ≤ (μ D + μ E + (1 - μ N)).toReal := ENNReal.toReal_mono hfin hS
      _ = windowErrorProbability _d₀ _hd₀ x K L := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ D, measure_ne_top μ E⟩)
            (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
          ENNReal.toReal_add (measure_ne_top μ D) (measure_ne_top μ E),
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        rfl
  · intro m hm
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hm
    obtain ⟨⟨hd, he⟩, hr⟩ := hm
    refine ⟨hr.1, ?_, ?_, ?_⟩
    · intro kj hk hs
      by_contra h
      exact hd ⟨kj, hk, hs, h⟩
    · intro k hk
      by_contra h
      exact he ⟨k, hk, h⟩
    · intro kj hs hw n u hu hpre hup i hi
      by_contra hneg
      exact hr.2 kj ⟨hs, hw, hs.1⟩ ⟨n, u, hu, hpre, hup, i, hi, not_le.mp hneg⟩

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
