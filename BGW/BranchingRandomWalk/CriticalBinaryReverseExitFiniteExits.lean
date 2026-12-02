/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryHighBarrierBasic
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLhut0Spine
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLhut0Distant
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxNonkilled
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReturnAttachment
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Critical binary finite exits

Exit-address and overshoot measures, stopped sibling data, and killed-to-nonkilled
exit comparisons.

For each fixed retained-window length and nonnegative start, the positive marked probability of
having no returning sibling exit tends to one as the finite barrier grows.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## Finite exit measures

The seven address and overshoot measures are defined in `CriticalBinaryHighBarrierBasic`. -/

/-- The overshoot process is the pushforward of the exit-address process. -/
theorem highBarrierOvershootMeasure_eq_map (L x : ℝ) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω =
      (highBarrierExitAddressMeasure L x ω).map (fun u => position x ω u - L) := by
  classical
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  have hf : Measurable (fun u : Address => position x ω u - L) := measurable_of_countable _
  unfold highBarrierOvershootMeasure highBarrierExitAddressMeasure
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro u _
  exact (Measure.map_dirac' hf u).symm

/-- The good killed overshoot process is the pushforward of the good killed exit-address
process, for every sibling parameter, barrier, start and field.

The definition is the pushforward of the good exit-address measure;
`CriticalBinaryHighBarrierBasic` defines it as the equivalent direct atom sum. -/
theorem highBarrierGoodOvershootMeasure_eq_map (κ L x : ℝ) (ω : ReproductionField) :
    highBarrierGoodOvershootMeasure κ L x ω =
      (highBarrierGoodExitAddressMeasure κ L x ω).map (fun u => position x ω u - L) := by
  classical
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  have hf : Measurable (fun u : Address => position x ω u - L) := measurable_of_countable _
  unfold highBarrierGoodOvershootMeasure highBarrierGoodExitAddressMeasure
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_finset_sum hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro u _
  exact (Measure.map_dirac' hf u).symm

/-- The absolute starting position of an off-spine sibling subfield. -/
def criticalOffSpineStart (x : ℝ) (m : CriticalMarkedField) (kj : ℕ × ℕ) : ℝ :=
  position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2])

/-! ## Stopped sibling data -/

/-- The depth-zero marked address is empty. -/
@[simp]
theorem criticalSpineAddress_zero (spine : ℕ → ℕ) : criticalSpineAddress spine 0 = [] := by
  rfl

private theorem finiteReverseExit_spineAddress_eq_ofFn (spine : ℕ → ℕ) (n : ℕ)
    (d : Fin n → ℕ) (h : ∀ k : Fin n, spine k.val = d k) :
    criticalSpineAddress spine n = List.ofFn d := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn : spine n = d (Fin.last n) := h (Fin.last n)
      rw [criticalSpineAddress_succ, List.ofFn_succ', ih (fun k : Fin n => d k.castSucc)
        (fun k => h k.castSucc), List.concat_eq_append, hn]


private theorem finiteReverseExit_measurable_markedPosition (x : ℝ) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedPosition x m n) := by
  intro s hs
  have heq (d : Fin n → ℕ) (m : CriticalMarkedField)
      (hd : ∀ k : Fin n, m.2 k.val = d k) :
      criticalMarkedPosition x m n = position x m.1 (List.ofFn d) := by
    unfold criticalMarkedPosition
    rw [finiteReverseExit_spineAddress_eq_ofFn m.2 n d hd]
  rw [show (fun m : CriticalMarkedField => criticalMarkedPosition x m n) ⁻¹' s =
      ⋃ d : Fin n → ℕ, {m : CriticalMarkedField | ∀ k : Fin n, m.2 k.val = d k} ∩
        (fun m : CriticalMarkedField => position x m.1 (List.ofFn d)) ⁻¹' s by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hm
      refine ⟨fun k => m.2 k.val, ⟨fun k => rfl, ?_⟩⟩
      rw [← heq (fun k => m.2 k.val) m (fun k => rfl)]
      exact hm
    · rintro ⟨d, hd, hm⟩
      rw [heq d m hd]
      exact hm]
  apply MeasurableSet.iUnion
  intro d
  apply MeasurableSet.inter
  · rw [show {m : CriticalMarkedField | ∀ k : Fin n, m.2 k.val = d k} =
        ⋂ k : Fin n, {m : CriticalMarkedField | m.2 k.val = d k} by
      ext m
      simp]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_eq_fun ((measurable_pi_apply k.val).comp measurable_snd) measurable_const
  · exact (measurable_position x (List.ofFn d)).comp measurable_fst hs


private theorem finiteReverseExit_measurable_spineField (v : Address) (n : ℕ) :
    Measurable (fun m : CriticalMarkedField =>
      m.1 (criticalSpineAddress m.2 n ++ v)) := by
  intro s hs
  have heq (d : Fin n → ℕ) (m : CriticalMarkedField)
      (hd : ∀ k : Fin n, m.2 k.val = d k) :
      m.1 (criticalSpineAddress m.2 n ++ v) = m.1 (List.ofFn d ++ v) := by
    rw [finiteReverseExit_spineAddress_eq_ofFn m.2 n d hd]
  rw [show (fun m : CriticalMarkedField =>
      m.1 (criticalSpineAddress m.2 n ++ v)) ⁻¹' s =
      ⋃ d : Fin n → ℕ, {m : CriticalMarkedField | ∀ k : Fin n, m.2 k.val = d k} ∩
        (fun m : CriticalMarkedField => m.1 (List.ofFn d ++ v)) ⁻¹' s by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hm
      refine ⟨fun k => m.2 k.val, ⟨fun k => rfl, ?_⟩⟩
      rw [← heq (fun k => m.2 k.val) m (fun k => rfl)]
      exact hm
    · rintro ⟨d, hd, hm⟩
      rw [heq d m hd]
      exact hm]
  apply MeasurableSet.iUnion
  intro d
  apply MeasurableSet.inter
  · rw [show {m : CriticalMarkedField | ∀ k : Fin n, m.2 k.val = d k} =
        ⋂ k : Fin n, {m : CriticalMarkedField | m.2 k.val = d k} by
      ext m
      simp]
    apply MeasurableSet.iInter
    intro k
    exact measurableSet_eq_fun
      ((measurable_pi_apply k.val).comp measurable_snd) measurable_const
  · exact (measurable_pi_apply (List.ofFn d ++ v)).comp measurable_fst hs



private theorem finiteReverseExit_measurable_upperSpineTime (L x : ℝ) :
    Measurable (criticalUpperSpineTime L x) := by
  have heq : criticalUpperSpineTime L x = fun m =>
      ENat.toNat (MeasureTheory.hittingAfter
        (fun n (_ : Unit) => criticalMarkedPosition x m n) (Set.Ioi L) 0 ()) := by
    funext m
    classical
    by_cases h : ∃ n, L < criticalMarkedPosition x m n
    · simp [criticalUpperSpineTime, MeasureTheory.hittingAfter_def, h]
      rfl
    · have he : {n : ℕ | L < criticalMarkedPosition x m n} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro n hn
        exact h ⟨n, hn⟩
      simp [criticalUpperSpineTime, MeasureTheory.hittingAfter_def, h, he]
      rfl
  rw [heq]
  apply (measurable_of_countable ENat.toNat).comp
  let f : Filtration ℕ (inferInstance : MeasurableSpace CriticalMarkedField) :=
    Filtration.const ℕ inferInstance le_rfl
  have hτ : IsStoppingTime f (fun m : CriticalMarkedField =>
      MeasureTheory.hittingAfter (fun n (_ : Unit) => criticalMarkedPosition x m n)
        (Set.Ioi L) 0 ()) := by
    apply MeasureTheory.Adapted.isStoppingTime_hittingAfter
      (s := Set.Ioi L) (hu := fun n => finiteReverseExit_measurable_markedPosition x n)
    exact measurableSet_Ioi
  apply ENat.measurable_iff.mpr
  intro n
  exact hτ.measurableSet_eq n



private theorem finiteReverseExit_position_append (x : ℝ) (ω : ReproductionField) (v u : Address) :
    position x ω (v ++ u) =
      position (position x ω v) (criticalDescendantField ω v) u := by
  induction v generalizing x ω with
  | nil => rfl
  | cons j v ih =>
      simp only [List.cons_append, position_cons, criticalDescendantField_cons]
      exact ih (x + (ω []).2 (j - 1)) (subfield ω j)

private theorem finiteReverseExit_position_append_singleton (x : ℝ) (ω : ReproductionField)
    (v : Address) (j : ℕ) :
    position x ω (v ++ [j]) = position x ω v + (ω v).2 (j - 1) := by
  rw [finiteReverseExit_position_append]
  rw [position_cons, position_nil, criticalDescendantField_apply]
  simp

private theorem finiteReverseExit_child_bounds_of_present_append {ω : ReproductionField}
    {v : Address} {j : ℕ} (h : Present (tree ω) (v ++ [j])) :
    1 ≤ j ∧ j - 1 < (ω v).1 := by
  induction v generalizing ω with
  | nil =>
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 := by
        simpa [Present, degree_tree] using h
      exact ⟨hj.1, by omega⟩
  | cons i v ih =>
      have hchild : Present (child (tree ω) i) (v ++ [j]) := h.2.2
      rw [child_tree_eq ω ⟨h.1, h.2.1⟩] at hchild
      exact ih hchild

/-- Positions reconstructed from stopped active reproduction and truncated directions. -/
def criticalStoppedMarkedPosition (x : ℝ) (d : CriticalStoppedSpineData) : ℕ → ℝ
  | 0 => x
  | n + 1 => criticalStoppedMarkedPosition x d n +
      match d.2.2 n with
      | Sum.inl r => r.2 (d.2.1 n - 1)
      | Sum.inr () => 0

/-- The stopped reconstruction agrees with the marked path through the exit. -/
theorem criticalStoppedMarkedPosition_eq {L x : ℝ} (m : CriticalMarkedField)
    {n : ℕ} (hn : n ≤ criticalUpperSpineTime L x m)
    (hpresent : ∀ k ≤ n,
      Present (tree m.1) (criticalSpineAddress m.2 k)) :
    criticalStoppedMarkedPosition x (criticalStoppedSpineData L x m) n =
      criticalMarkedPosition x m n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn' : n ≤ criticalUpperSpineTime L x m := by omega
      have hp : ∀ k ≤ n, Present (tree m.1) (criticalSpineAddress m.2 k) :=
        fun k hk => hpresent k (by omega)
      rw [criticalStoppedMarkedPosition, ih hn' hp]
      have hpres : Present (tree m.1) (criticalSpineAddress m.2 (n + 1)) :=
        hpresent (n + 1) le_rfl
      rw [criticalSpineAddress_succ] at hpres
      have hb := finiteReverseExit_child_bounds_of_present_append hpres
      unfold criticalMarkedPosition
      rw [criticalSpineAddress_succ, finiteReverseExit_position_append_singleton]
      simp [criticalStoppedSpineData, restrictActive_displacement,
        hb.2, show n < criticalUpperSpineTime L x m by omega]

/-- An active sibling's absolute start is determined by the stopped projection. -/
theorem criticalStoppedOffSpineStart_eq {L x : ℝ} (m : CriticalMarkedField)
    {kj : ℕ × ℕ} (hkj : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj)
    (hpresent : ∀ k ≤ kj.1,
      Present (tree m.1) (criticalSpineAddress m.2 k)) :
    criticalStoppedMarkedPosition x (criticalStoppedSpineData L x m) kj.1 +
        (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1) =
      criticalOffSpineStart x m kj := by
  rw [criticalStoppedMarkedPosition_eq m hkj.1.le hpresent]
  unfold criticalMarkedPosition criticalOffSpineStart
  exact (finiteReverseExit_position_append_singleton x m.1
    (criticalSpineAddress m.2 kj.1) kj.2).symm

/-- The reproduction stored at a stopped generation and its observation bit. -/
abbrev CriticalReverseWindowObservedReproduction := Reproduction × Bool

/-- Product-coded stopped spine data used by the fixed-window kernels. -/
abbrev CriticalReverseWindowStoppedData :=
  ℕ × (ℕ → ℕ) × (ℕ → CriticalReverseWindowObservedReproduction)

/-- Encode a stopped reproduction observation without losing its activity bit. -/
def criticalEncodeObservedReproduction (r : CriticalObservedReproduction) :
    CriticalReverseWindowObservedReproduction :=
  match r with
  | Sum.inl value => (value, true)
  | Sum.inr () => ((0, fun _ => 0), false)

/-- Encode the stopped data while preserving time, directions and observed litters. -/
def criticalEncodeStoppedSpineData (d : CriticalStoppedSpineData) :
    CriticalReverseWindowStoppedData :=
  (d.1, d.2.1, fun k => criticalEncodeObservedReproduction (d.2.2 k))

/-- Stopped marks, original descendant fields and absolute sibling starts. -/
abbrev CriticalReverseWindowData :=
  CriticalReverseWindowStoppedData ×
    (((ℕ × ℕ) → ReproductionField) × ((ℕ × ℕ) → ℝ))

/-- Extract stopped marks, original fields and absolute starts for every sibling index. -/
def criticalReverseWindowData (L x : ℝ) (m : CriticalMarkedField) :
    CriticalReverseWindowData :=
  (criticalEncodeStoppedSpineData (criticalStoppedSpineData L x m),
    (criticalOffSpineFields L x m, fun kj => criticalOffSpineStart x m kj))

/-- The encoded stopped data keep the stopped time and directions and encode each litter. -/
theorem criticalEncodeStoppedSpineData_def (d : CriticalStoppedSpineData) :
    criticalEncodeStoppedSpineData d =
      (d.1, d.2.1, fun k => criticalEncodeObservedReproduction (d.2.2 k)) := by
  rfl

/-- An observed litter is encoded with activity bit `true`. -/
theorem criticalEncodeObservedReproduction_inl (r : Reproduction) :
    criticalEncodeObservedReproduction (Sum.inl r) = (r, true) := by
  rfl

/-- The retained data are the encoded stopped data, the original sibling fields and the
absolute sibling starts. -/
theorem criticalReverseWindowData_def (L x : ℝ) (m : CriticalMarkedField) :
    criticalReverseWindowData L x m =
      (criticalEncodeStoppedSpineData (criticalStoppedSpineData L x m),
        (criticalOffSpineFields L x m, fun kj => criticalOffSpineStart x m kj)) := by
  rfl

/-- The retained data extraction is measurable. -/
theorem measurable_criticalReverseWindowData (L x : ℝ) :
    Measurable (criticalReverseWindowData L x) := by
  have henc : Measurable criticalEncodeObservedReproduction := by
    apply measurable_fun_sum
    · exact measurable_id.prodMk measurable_const
    · exact measurable_const.prodMk measurable_const
  have hencdata : Measurable criticalEncodeStoppedSpineData := by
    apply Measurable.prodMk measurable_fst
    apply Measurable.prodMk (measurable_fst.comp measurable_snd)
    apply Measurable.of_eval
    intro k
    exact henc.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hstarts : Measurable (fun m : CriticalMarkedField =>
      fun kj => criticalOffSpineStart x m kj) := by
    apply Measurable.of_eval
    intro kj
    rw [show (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) =
        (fun m => criticalMarkedPosition x m kj.1 +
          (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1)) by
      funext m
      exact finiteReverseExit_position_append_singleton x m.1
        (criticalSpineAddress m.2 kj.1) kj.2]
    exact (finiteReverseExit_measurable_markedPosition x kj.1).add
      ((measurable_pi_apply (kj.2 - 1)).comp (measurable_snd.comp (by
        simpa using finiteReverseExit_measurable_spineField ([] : Address) kj.1)))
  exact (hencdata.comp (measurable_criticalStoppedSpineData L x)).prodMk
    ((measurable_criticalOffSpineFields L x).prodMk hstarts)

/-! ## `Lhut0`: removing distant siblings -/

/-- An active sibling at depth at most `τ-K` has a descendant upper exit before a lower exit. -/
def criticalDistantSiblingExitEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ kj : ℕ × ℕ, kj.1 + K < criticalUpperSpineTime L x m ∧
    criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
    absorbedAtLevel L (criticalOffSpineStart x m kj)
      (criticalOffSpineFields L x m kj) ≠ 0}

/-- The global spine sibling test fails at or before depth `τ-K`. -/
def criticalEarlySpineFatalityEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ k : ℕ, k + K < criticalUpperSpineTime L x m ∧
    ¬GoodSiblingPath criticalBinaryTilt L x m.1
      (criticalSpineAddress m.2 (k + 1))}

/-- AHZ `Lhut0`(i): distant-sibling exits disappear as the retained window grows. -/
theorem criticalBinaryLhut0_distant {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalPositiveMarkedFieldLaw x
        (criticalDistantSiblingExitEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  simpa only [criticalDistantSiblingExitEvent, criticalOffSpineStart, lhutDistantEvent] using
    lhut0_distant_tendsto hx

/-- AHZ `Lhut0`(ii): early spine fatality has the same double-limit vanishing property. -/
theorem criticalBinaryLhut0_spine {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalPositiveMarkedFieldLaw x
        (criticalEarlySpineFatalityEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  simpa only [criticalEarlySpineFatalityEvent, lhutSpineEvent] using lhut0_spine_tendsto hx

/-! ## `lemnonkilled`: global-good equality of exit addresses -/

/-- The retained active sibling indices in the last `K` generations. -/
def criticalWindowSibling (L x : ℝ) (K : ℕ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Prop :=
  criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
    criticalUpperSpineTime L x m - K < kj.1 + 1 ∧
      kj.1 + 1 ≤ criticalUpperSpineTime L x m

open scoped Classical in
/-- A retained sibling subtree has a nonkilled upper exit after a strictly negative prefix. -/
def criticalSiblingHasReturningExit (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Prop :=
  ∃ n : ℕ, ∃ u : Address, u ∈ generation (tree (criticalOffSpineFields L x m kj)) n ∧
    (∀ k < u.length, position (criticalOffSpineStart x m kj)
      (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
    L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u ∧
    ∃ k < u.length, position (criticalOffSpineStart x m kj)
      (criticalOffSpineFields L x m kj) (u.take k) < 0

/-- On this event no retained active sibling has a returning upper exit. -/
def criticalNoReturningExitEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
    criticalWindowSibling L x K m kj → ¬criticalSiblingHasReturningExit L x m kj}

private def binaryReverseExit_returningFixture : CriticalMarkedField :=
  (fun u => (if u = [] ∨ u = [1] then 2 else if u = [1, 2] ∨ u = [1, 2, 1] then 1 else 0,
      fun i => if u = [1] ∧ i = 0 then 2 else if u = [1, 2] then -1
        else if u = [1, 2, 1] then 3 else 0),
    fun _ => 1)

private theorem binaryReverseExit_returningFixture_time :
    criticalUpperSpineTime 1 0 binaryReverseExit_returningFixture = 2 := by
  have h2 : (1 : ℝ) < criticalMarkedPosition 0 binaryReverseExit_returningFixture 2 := by
    norm_num [criticalMarkedPosition, criticalSpineAddress_succ, criticalSpineAddress_zero,
      binaryReverseExit_returningFixture, subfield]
  let S := {n : ℕ | (1 : ℝ) < criticalMarkedPosition 0 binaryReverseExit_returningFixture n}
  change sInf S = 2
  have hn : sInf S ∈ S := Nat.sInf_mem ⟨2, h2⟩
  refine le_antisymm (Nat.sInf_le h2) ?_
  by_contra! h
  have ht : sInf S = 0 ∨ sInf S = 1 := by omega
  change (1 : ℝ) < criticalMarkedPosition 0 binaryReverseExit_returningFixture (sInf S) at hn
  rcases ht with ht | ht <;> rw [ht] at hn <;>
    norm_num [criticalMarkedPosition, criticalSpineAddress_succ, criticalSpineAddress_zero,
      binaryReverseExit_returningFixture, subfield] at hn

private theorem binaryReverseExit_returningFixture_failure :
    criticalWindowSibling 1 0 1 binaryReverseExit_returningFixture (1, 2) ∧
      criticalSiblingHasReturningExit 1 0 binaryReverseExit_returningFixture (1, 2) ∧
      binaryReverseExit_returningFixture ∉ criticalNoReturningExitEvent 1 0 1 := by
  let m := binaryReverseExit_returningFixture
  have ht : criticalUpperSpineTime 1 0 m = 2 := binaryReverseExit_returningFixture_time
  have ha : criticalOffSpineSibling (criticalStoppedSpineData 1 0 m) (1, 2) := by
    unfold criticalOffSpineSibling criticalStoppedSpineData
    simp only [ht]
    norm_num [m, criticalSpineAddress_succ, criticalSpineAddress_zero, binaryReverseExit_returningFixture,
      restrictActive_count]
  have hw : criticalWindowSibling 1 0 1 m (1, 2) := by
    refine ⟨ha, ?_, ?_⟩ <;> norm_num [ht]
  let F := criticalOffSpineFields 1 0 m (1, 2)
  have hfields (u : Address) : F u = m.1 ([1, 2] ++ u) := by
    change criticalOffSpineFields 1 0 m (1, 2) u = _
    simp only [criticalOffSpineFields, ite_eq_left ha, criticalDescendantField_apply]
    rfl
  have hy : criticalOffSpineStart 0 m (1, 2) = 0 := by
    norm_num [criticalOffSpineStart, m, binaryReverseExit_returningFixture, criticalSpineAddress_succ,
      criticalSpineAddress_zero, subfield]
  have hp1 : position 0 F [1] = -1 := by
    rw [position_cons, position_nil, hfields]
    norm_num [m, binaryReverseExit_returningFixture]
  have hp2 : position 0 F [1, 1] = 2 := by
    rw [position_cons, position_cons, position_nil]
    change 0 + (F []).2 (1 - 1) + (F [1]).2 (1 - 1) = 2
    rw [hfields, hfields]
    norm_num [m, binaryReverseExit_returningFixture]
  have hreturn : criticalSiblingHasReturningExit 1 0 m (1, 2) := by
    refine ⟨2, [1, 1], ?_, ?_, ?_, 1, by decide, ?_⟩
    · have hroot : (F []).1 = 1 := by
        rw [hfields]
        decide
      have hchild : ((subfield F 1) []).1 = 1 := by
        change (F [1]).1 = 1
        rw [hfields]
        decide
      have hdegr : 1 ≤ degree (tree F) := by rw [degree_tree, hroot]
      have hdegc : 1 ≤ degree (tree (subfield F 1)) := by rw [degree_tree, hchild]
      change [1, 1] ∈ generation (tree F) 2
      rw [mem_generation]
      refine ⟨(present_cons _ _ _).mpr ⟨le_rfl, hdegr, ?_⟩, rfl⟩
      rw [child_tree_eq F ⟨le_rfl, by rw [hroot]⟩]
      exact (present_cons _ _ _).mpr ⟨le_rfl, hdegc, by simp⟩
    · intro k hk
      change position (criticalOffSpineStart 0 m (1, 2)) F ([1, 1].take k) ≤ 1
      rw [hy]
      have hk' : k < 2 := hk
      interval_cases k
      · change position 0 F [] ≤ 1
        rw [position_nil]
        norm_num
      · change position 0 F [1] ≤ 1
        rw [hp1]
        norm_num
    · change 1 < position (criticalOffSpineStart 0 m (1, 2)) F [1, 1]
      rw [hy, hp2]
      norm_num
    · change position (criticalOffSpineStart 0 m (1, 2)) F [1] < 0
      rw [hy, hp1]
      norm_num
  exact ⟨hw, hreturn, fun h => h.2 (1, 2) hw hreturn⟩

open scoped Classical in
/-- Global-good killed exit addresses, including the incoming sibling edge and spine prefix. -/
def criticalGlobalGoodKilledExitAddressMeasure (κ L x : ℝ) (m : CriticalMarkedField)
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
def criticalGlobalGoodNonkilledExitAddressMeasure (κ L x : ℝ) (m : CriticalMarkedField)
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
/-- The global good killed filter is the incoming-prefix indicator times the local suffix. -/
theorem criticalGlobalGoodKilledExitAddressMeasure_eq_prefix (κ L x : ℝ)
    (hκ : 1 ≤ κ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalGlobalGoodKilledExitAddressMeasure κ L x m kj =
      if GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (highBarrierGoodExitAddressMeasure κ L (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  exact binaryReverseExit_globalGoodKilledExitAddressMeasure_eq_prefix κ L x hκ m kj

open scoped Classical in
/-- The global good nonkilled filter factors through the same incoming prefix and suffix. -/
theorem criticalGlobalGoodNonkilledExitAddressMeasure_eq_prefix (κ L x : ℝ)
    (hκ : 1 ≤ κ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj =
      if GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
          x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) then
        (nonkilledHighBarrierGoodExitAddressMeasure κ L (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj)).map
            (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)
      else 0 := by
  exact binaryReverseExit_globalGoodNonkilledExitAddressMeasure_eq_prefix κ L x hκ m kj

/-- Full and global-good killed sibling exit addresses, before the height map. -/
private def criticalSiblingKilledPair (κ L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address × Measure Address :=
  ((highBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u),
    criticalGlobalGoodKilledExitAddressMeasure κ L x m kj)

/-- Full and global-good nonkilled sibling exit addresses, before the height map. -/
private def criticalSiblingNonkilledPair (κ L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address × Measure Address :=
  ((nonkilledHighBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u),
    criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj)

/-- Full killed sibling exit addresses in the original global address space. -/
def criticalGlobalKilledExitAddressMeasure (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  (highBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)

/-- Full nonkilled sibling exit addresses in the original global address space. -/
def criticalGlobalNonkilledExitAddressMeasure (L x : ℝ) (m : CriticalMarkedField)
    (kj : ℕ × ℕ) : Measure Address :=
  (nonkilledHighBarrierExitAddressMeasure L (criticalOffSpineStart x m kj)
    (criticalOffSpineFields L x m kj)).map
      (fun u => (criticalSpineAddress m.2 kj.1 ++ [kj.2]) ++ u)

open scoped Classical in
private theorem finiteReverseExit_localExitMeasure_eq_of_noReturning {L x : ℝ} {K : ℕ}
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) (P : Address → Prop) :
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ∈ Set.Icc 0 L) ∧
        L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) ∧
        P u), Measure.dirac u) =
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
        L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) ∧
        P u), Measure.dirac u) := by
  classical
  apply congrArg Measure.sum
  funext n
  have hfilter :
      (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ∈ Set.Icc 0 L) ∧
        L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) ∧
        P u) =
      (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
        L < position (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) u) ∧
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
theorem criticalSiblingExitAddressMeasure_eq_of_noReturning {L x : ℝ} {K : ℕ}
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) :
    criticalGlobalKilledExitAddressMeasure L x m kj =
      criticalGlobalNonkilledExitAddressMeasure L x m kj := by
  have h := finiteReverseExit_localExitMeasure_eq_of_noReturning hm hkj (fun _ => True)
  simp only [and_true] at h
  unfold criticalGlobalKilledExitAddressMeasure criticalGlobalNonkilledExitAddressMeasure
  rw [highBarrierExitAddressMeasure, nonkilledHighBarrierExitAddressMeasure, h]

/-- On the no-returning event, global-good killed and nonkilled addresses agree for every `κ`. -/
theorem criticalGlobalGoodExitAddressMeasure_eq_of_noReturning {κ L x : ℝ} {K : ℕ}
    (hκ : 1 ≤ κ) {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) :
    criticalGlobalGoodKilledExitAddressMeasure κ L x m kj =
      criticalGlobalGoodNonkilledExitAddressMeasure κ L x m kj := by
  classical
  have h := finiteReverseExit_localExitMeasure_eq_of_noReturning hm hkj
    (GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt)
      (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj) ·)
  rw [criticalGlobalGoodKilledExitAddressMeasure_eq_prefix κ L x hκ m kj,
    criticalGlobalGoodNonkilledExitAddressMeasure_eq_prefix κ L x hκ m kj]
  split_ifs with hp
  · rw [highBarrierGoodExitAddressMeasure, nonkilledHighBarrierGoodExitAddressMeasure, h]
  · rfl

open scoped Classical in
/-- AHZ's `Γ(L,K)` event: full and unit-good global exit addresses agree in the window. -/
def criticalNonkilledWindowEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
    criticalWindowSibling L x K m kj →
      (criticalGlobalKilledExitAddressMeasure L x m kj,
        criticalGlobalGoodKilledExitAddressMeasure 1 L x m kj) =
      (criticalGlobalNonkilledExitAddressMeasure L x m kj,
        criticalGlobalGoodNonkilledExitAddressMeasure 1 L x m kj)}

/-- No returning exits implies the full and unit-good window equality event. -/
theorem criticalNoReturningExitEvent_subset_nonkilledWindowEvent (L x : ℝ) (K : ℕ) :
    criticalNoReturningExitEvent L x K ⊆ criticalNonkilledWindowEvent L x K := by
  intro m hm
  refine ⟨hm.1, fun kj hkj => ?_⟩
  apply Prod.ext
  · exact criticalSiblingExitAddressMeasure_eq_of_noReturning hm hkj
  · exact criticalGlobalGoodExitAddressMeasure_eq_of_noReturning (le_refl 1) hm hkj

/-- Fixed-window finite-barrier comparison: for fixed `x ≥ 0` and `K : ℕ`, the positive
marked law of the no-returning-exit event tends to `1` as `L → ∞`. For `x < 0`, the law is
totalized to `0`, so `hx` is necessary. Together with
`criticalNoReturningExitEvent_subset_nonkilledWindowEvent`,
`measurableSet_criticalNonkilledWindowEvent`, and `criticalPositiveMarkedFieldLaw_probability`,
this gives `tendsto_criticalNonkilledWindow_compl`.

Source: [AidekonHuZindy2013], `lemnonkilled`, statement at lines 3510–3531; proof at lines
7922–8061, with the inclusion at lines 7926–7929. -/
theorem tendsto_criticalNoReturningExitEvent_probability {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw x
      (criticalNoReturningExitEvent L x K)).toReal) atTop (𝓝 1) := by
  classical
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  let H (L : ℝ) : Set CriticalMarkedField := {m | K < criticalUpperSpineTime L x m}
  let B (L : ℝ) : Set CriticalMarkedField :=
    {m | ∃ kj, criticalWindowSibling L x K m kj ∧ criticalSiblingHasReturningExit L x m kj}
  let b := CriticalProgenyMoments.returningExitBound
  have hb : Tendsto (fun L : ℝ => ((K * 2 : ℕ) : ℝ) * b L) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (CriticalProgenyMoments.tendsto_returningExitBound.const_mul ((K * 2 : ℕ) : ℝ))
  have hlower : Tendsto (fun L : ℝ => (μ (H L)).toReal - ((K * 2 : ℕ) : ℝ) * b L)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_stoppedHistory_probability hx K).sub hb
  apply hlower.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop x] with L hxL
    have hL := hx.trans hxL.le
    let A := criticalNoReturningExitEvent L x K
    have hcover : H L ⊆ A ∪ B L := by
      intro m hm
      by_cases h : m ∈ B L
      · exact Or.inr h
      · exact Or.inl ⟨hm, fun kj hkj hr => h ⟨kj, hkj, hr⟩⟩
    have hsum : μ (H L) ≤ μ A + μ (B L) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ A, measure_ne_top μ (B L)⟩) hsum
    rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ (B L))] at hreal
    have hbad := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (measure_retainedReturning_le hL hx hxL K)
    have hb₀ : 0 ≤ b L := by
      unfold b CriticalProgenyMoments.returningExitBound
      have ha := CriticalProgenyMoments.a_pos
      have hr := CriticalProgenyMoments.rho_pos
      have ho := CriticalProgenyMoments.overshootFactor_pos
      positivity
    change (μ (B L)).toReal ≤ _ at hbad
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hb₀] at hbad
    change (μ (H L)).toReal - ((K * 2 : ℕ) : ℝ) * b L ≤ (μ A).toReal
    linarith
  · exact Eventually.of_forall fun _ => measureReal_le_one

/-- The retained-window comparison event is measurable. -/
theorem measurableSet_criticalNonkilledWindowEvent (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalNonkilledWindowEvent L x K) := by
  have h := binaryReverseExit_measurableSet_noReturning L x K
  rw [← binaryReverseExit_nonkilledWindowEvent_eq_noReturning L x K] at h
  exact h

/-- AHZ `lemnonkilled`, for every fixed window length and nonnegative start. -/
theorem tendsto_criticalNonkilledWindow_compl {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalPositiveMarkedFieldLaw x
      (criticalNonkilledWindowEvent L x K)ᶜ).toReal) atTop (𝓝 0) := by
  let μ := criticalPositiveMarkedFieldLaw x
  let _ : IsProbabilityMeasure μ := criticalPositiveMarkedFieldLaw_probability hx
  have hg : Tendsto (fun L : ℝ => (μ (criticalNonkilledWindowEvent L x K)).toReal)
      atTop (𝓝 1) :=
    (tendsto_criticalNoReturningExitEvent_probability hx K).squeeze tendsto_const_nhds
      (fun L => ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono (criticalNoReturningExitEvent_subset_nonkilledWindowEvent L x K)))
      (fun _ => measureReal_le_one)
  have hc : Tendsto (fun L : ℝ => 1 - (μ (criticalNonkilledWindowEvent L x K)).toReal)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (show Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hg
  exact hc.congr fun L =>
    (probReal_compl_eq_one_sub (measurableSet_criticalNonkilledWindowEvent L x K)).symm

end BGW.BranchingRandomWalk
