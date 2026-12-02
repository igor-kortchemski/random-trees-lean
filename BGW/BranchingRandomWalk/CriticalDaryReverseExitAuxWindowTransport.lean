/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowProduct
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowTransport
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform
import Mathlib.Probability.Independence.InfinitePi

/-! Positive-law transport for the fixed retained-window cells. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitRecovery

open BGW.LocallyFinite CriticalDaryMarkedField CriticalDaryReverseExitWindow


private abbrev Marks (n : ℕ) := Fin n → Reproduction × ℕ
private abbrev Fields := (ℕ × ℕ) → ReproductionField

private abbrev prefixIncrements (x : ℝ) (n : ℕ) (m : CriticalMarkedField) :
    Fin n → ℝ := fun i => criticalMarkedIncrements x m i

private abbrev prefixMarks (n : ℕ) (m : CriticalMarkedField) : Marks n :=
  fun i => (restrictActive (m.1 (criticalSpineAddress m.2 i.val)), m.2 i.val)

private theorem measurable_prefixIncrements (x : ℝ) (n : ℕ) :
    Measurable (prefixIncrements x n) :=
  Measurable.of_eval fun i =>
    (LhutTransform.measurable_markedPosition x (i.val + 1)).sub
      (LhutTransform.measurable_markedPosition x i.val)

section

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem measurable_prefixMarks (n : ℕ) : Measurable (prefixMarks n) := by
  have ha (k : ℕ) : Measurable (fun m : CriticalMarkedField => criticalSpineAddress m.2 k) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      exact happ.comp (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hEval : Measurable (fun p : Address × CriticalMarkedField => p.2.1 p.1) :=
    measurable_from_prod_countable_right fun u => (measurable_pi_apply u).comp measurable_fst
  apply Measurable.of_eval
  intro i
  exact (measurable_restrictActive.comp (hEval.comp ((ha i.val).prodMk measurable_id))).prodMk
    ((measurable_pi_apply i.val).comp measurable_snd)

end

private def prefixPosition (x : ℝ) {n : ℕ} (d : Fin n → ℝ) (k : ℕ) : ℝ :=
  walkPositions x (fun j => if h : j < n then d ⟨j, h⟩ else 0) k

private theorem measurable_prefixPosition (x : ℝ) (n k : ℕ) :
    Measurable (fun d : Fin n → ℝ => prefixPosition x d k) := by
  apply (measurable_walkPositions x k).comp
  apply Measurable.of_eval
  intro j
  by_cases h : j < n
  · simpa only [dite_eq_left h] using (measurable_pi_apply (⟨j, h⟩ : Fin n))
  · simp only [dite_eq_right h, measurable_const]

private theorem prefixPosition_eq (x : ℝ) (m : CriticalMarkedField) {n k : ℕ} (hk : k ≤ n) :
    prefixPosition x (prefixIncrements x n m) k = criticalMarkedPosition x m k := by
  rw [← show walkPositions x (criticalMarkedIncrements x m) k =
      criticalMarkedPosition x m k from by
        simpa only [markedPath_apply] using
          congrFun (walkPositions_criticalMarkedIncrements x m) k]
  unfold prefixPosition
  induction k with
  | zero => simp only [walkPositions_zero]
  | succ k ih =>
    have hkn : k < n := hk
    rw [walkPositions_succ, walkPositions_succ, ih hkn.le, dite_eq_left hkn]

private abbrev depthCell (L B : ℝ) (n : ℕ) (U : Set ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ k < n, p k ≤ L) ∧ B < p n ∧ p n ∈ U

private theorem measurableSet_depthCell (L B : ℝ) (n : ℕ) {U : Set ℝ}
    (hU : MeasurableSet U) {M : Type*} [MeasurableSpace M]
    (p : M → ℕ → ℝ) (hp : ∀ k, Measurable (fun m => p m k)) :
    MeasurableSet {m | depthCell L B n U (p m)} := by
  refine MeasurableSet.inter ?_
    ((measurableSet_lt measurable_const (hp n)).inter (hU.preimage (hp n)))
  change MeasurableSet {m | ∀ k < n, p m k ≤ L}
  rw [show {m | ∀ k < n, p m k ≤ L} =
    ⋂ k : Fin n, {m | p m k.val ≤ L} by
      ext m
      exact ⟨fun h => Set.mem_iInter.mpr fun k => h k k.isLt,
        fun h k hk => Set.mem_iInter.mp h ⟨k, hk⟩⟩]
  exact MeasurableSet.iInter fun k => measurableSet_le (hp k.val) measurable_const

private theorem time_eq_of_depthCell {L B x : ℝ} (hLB : L ≤ B)
    {n : ℕ} {U : Set ℝ} {m : CriticalMarkedField}
    (hm : depthCell L B n U (criticalMarkedPosition x m)) :
    criticalUpperSpineTime B x m = n := by
  apply le_antisymm (Nat.sInf_le hm.2.1)
  apply le_of_not_gt
  intro ht
  have hB : B < criticalMarkedPosition x m (criticalUpperSpineTime B x m) :=
    Nat.sInf_mem (s := {k : ℕ | B < criticalMarkedPosition x m k}) ⟨n, hm.2.1⟩
  exact hB.not_ge ((hm.1 _ ht).trans hLB)

private def reverseIndex {n K : ℕ} (hK : K ≤ n) (i : Fin K) : Fin n :=
  ⟨n - (i.val + 1), by have := i.isLt; omega⟩

private theorem reverseIndex_injective {n K : ℕ} (hK : K ≤ n) :
    Function.Injective (reverseIndex hK) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hv := congrArg Fin.val h
  dsimp [reverseIndex] at hv
  omega

private def observeDepth (L : ℝ) (n K : ℕ) (p : ℕ → ℝ) :
    ℝ × (Fin K → ℝ) :=
  (p n - L, fun i => p n - p (n - (i.val + 1)))

private theorem measurable_observeDepth (L : ℝ) (n K : ℕ)
    {M : Type*} [MeasurableSpace M] (p : M → ℕ → ℝ)
    (hp : ∀ k, Measurable (fun m => p m k)) :
    Measurable (fun m => observeDepth L n K (p m)) :=
  ((hp n).sub_const L).prodMk <| Measurable.of_eval fun i =>
    (hp n).sub (hp (n - (i.val + 1)))

private theorem observation_eq_on_depthCell {L B x : ℝ} (hLB : L ≤ B)
    {n K : ℕ} (hKn : K ≤ n) {U : Set ℝ} {m : CriticalMarkedField}
    (hm : depthCell L B n U (criticalMarkedPosition x m)) :
    markedStrictAboveReverseExit L x K m = observeDepth L n K (criticalMarkedPosition x m) := by
  have hn : L < criticalMarkedPosition x m n := hLB.trans_lt hm.2.1
  have ht := time_eq_of_depthCell (B := L) le_rfl (U := U) (m := m)
    (n := n) ⟨hm.1, hn, hm.2.2⟩
  have hh := (firstStrictAbove_eq_time m ⟨n, hn⟩).trans
    (congrArg (fun k : ℕ => (k : ℕ∞)) ht)
  rw [markedStrictAboveReverseExit_def]
  apply Prod.ext
  · change pathStrictAboveOvershoot L (criticalMarkedPath x m) = _
    simp only [pathStrictAboveOvershoot_def, hh, ENat.natCast_ne_top, ↓reduceIte,
      ENat.toNat_natCast, observeDepth, markedPath_apply]
  · funext i
    have hi : i.val + 1 ≤ n := i.isLt.trans_le hKn
    change pathReversedStrictAboveIncrements L K (criticalMarkedPath x m) i = _
    simp only [pathReversedStrictAboveIncrements_def, hh, ENat.natCast_ne_top,
      ENat.toNat_natCast, hi, ↓reduceIte, observeDepth, markedPath_apply]

private theorem increment_observeDepth (L x : ℝ) {n K : ℕ} (hKn : K ≤ n)
    (d : Fin n → ℝ) (i : Fin K) :
    criticalReverseWindowIncrement K (observeDepth L n K (prefixPosition x d)) i =
      d (reverseIndex hKn i) := by
  have hi := i.isLt
  let j := n - (i.val + 1)
  have hj : j < n := by dsimp [j]; omega
  have hstep : prefixPosition x d (j + 1) = prefixPosition x d j + d ⟨j, hj⟩ := by
    simp only [prefixPosition, walkPositions_succ, dite_eq_left hj]
  have hidx : (⟨j, hj⟩ : Fin n) = reverseIndex hKn i := rfl
  classical
  rw [criticalReverseWindowIncrement_def]
  split_ifs with hz
  · have he : j + 1 = n := by dsimp [j]; omega
    change prefixPosition x d n - prefixPosition x d j = _
    rw [he, hidx] at hstep
    linarith
  · have he : n - (i.val - 1 + 1) = j + 1 := by dsimp [j]; omega
    change (prefixPosition x d n - prefixPosition x d j) -
      (prefixPosition x d n - prefixPosition x d (n - (i.val - 1 + 1))) = _
    rw [he]
    rw [hidx] at hstep
    linarith

private abbrev originalFields (d₀ : ℕ) (hd₀ : 2 ≤ d₀) : Measure Fields :=
  Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d₀ hd₀)

private def shiftFields (r : ℕ) (f : Fields) : Fields :=
  fun kj => f (kj.1 + r, kj.2)

private theorem measurable_shiftFields (r : ℕ) : Measurable (shiftFields r) :=
  Measurable.of_eval fun kj => measurable_pi_apply (kj.1 + r, kj.2)

private theorem map_shiftFields (d₀ : ℕ) (hd₀ : 2 ≤ d₀) (r : ℕ) :
    (originalFields d₀ hd₀).map (shiftFields r) = originalFields d₀ hd₀ := by
  apply Measure.map_infinitePi_infinitePi_of_inj
  intro i j h
  change (i.1 + r, i.2) = (j.1 + r, j.2) at h
  rw [Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_right_cancel h.1) h.2

private def maskFields (d : CriticalStoppedSpineData) (f : Fields) : Fields :=
  fun kj => if criticalOffSpineSibling d kj then f kj else criticalEmptyField

private theorem measurable_maskFields (d : CriticalStoppedSpineData) :
    Measurable (maskFields d) := by
  apply Measurable.of_eval
  intro kj
  by_cases h : criticalOffSpineSibling d kj
  · simpa only [maskFields, ite_eq_left h] using
      (measurable_pi_apply kj : Measurable (fun f : Fields => f kj))
  · simp only [maskFields, ite_eq_right h, measurable_const]

private theorem map_maskFields (d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    (d : CriticalStoppedSpineData) :
    (originalFields d₀ hd₀).map (maskFields d) =
      offSpineProductLaw (sharedShiftCriticalDaryLaw d₀ hd₀) d := by
  unfold originalFields offSpineProductLaw
  change (Measure.infinitePi
    fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw d₀ hd₀)).map
    (fun f kj => (fun g : ReproductionField =>
      if criticalOffSpineSibling d kj then g else criticalEmptyField) (f kj)) = _
  have hmeas (kj : ℕ × ℕ) : Measurable (fun g : ReproductionField =>
      if criticalOffSpineSibling d kj then g else criticalEmptyField) := by
    by_cases h : criticalOffSpineSibling d kj
    · simpa only [ite_eq_left h] using
        (measurable_id' : Measurable (fun g : ReproductionField => g))
    · simp only [ite_eq_right h, measurable_const]
  rw [Measure.infinitePi_map_pi _ hmeas]
  congr 1
  funext kj
  by_cases h : criticalOffSpineSibling d kj
  · simp [h]
  · simp [h, Measure.map_const]

private abbrev retainedMarks {n K : ℕ} (hKn : K ≤ n) (a : Marks n) : Marks K :=
  fun i => a (reverseIndex hKn i)

private def stoppedLitter (r : CriticalObservedReproduction) : Reproduction :=
  match r with
  | Sum.inl value => value
  | Sum.inr () => (0, fun _ => 0)

private theorem measurable_stoppedLitter : Measurable stoppedLitter :=
  measurable_fun_sum measurable_id measurable_const

private def stoppedMarks (n K : ℕ) (d : CriticalStoppedSpineData) : Marks K :=
  fun i => (stoppedLitter (d.2.2 (n - (i.val + 1))), d.2.1 (n - (i.val + 1)))

private theorem measurable_stoppedMarks (n K : ℕ) : Measurable (stoppedMarks n K) := by
  apply Measurable.of_eval
  intro i
  let j := n - (i.val + 1)
  exact (measurable_stoppedLitter.comp ((measurable_pi_apply j).comp
    (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))

private theorem stoppedMarks_eq {B x : ℝ} {n K : ℕ} (hKn : K ≤ n)
    {m : CriticalMarkedField} (ht : criticalUpperSpineTime B x m = n) :
    stoppedMarks n K (criticalStoppedSpineData B x m) = retainedMarks hKn (prefixMarks n m) := by
  funext i
  have hi : n - (i.val + 1) < n := (reverseIndex hKn i).isLt
  simp only [stoppedMarks, criticalStoppedSpineData, ht, hi, ↓reduceIte, stoppedLitter,
    retainedMarks, prefixMarks, reverseIndex]

private theorem assemble_shift_mask (L : ℝ) {B x : ℝ} {n K : ℕ}
    (hKn : K ≤ n) (z : ℝ × (Fin K → ℝ)) {m : CriticalMarkedField}
    (ht : criticalUpperSpineTime B x m = n) (f : Fields) :
    criticalReverseWindowAssemble L K z (stoppedMarks n K (criticalStoppedSpineData B x m))
        (shiftFields (n - K) (maskFields (criticalStoppedSpineData B x m) f)) =
      criticalReverseWindowAssemble L K z (stoppedMarks n K (criticalStoppedSpineData B x m))
        (shiftFields (n - K) f) := by
  classical
  rw [criticalReverseWindowAssemble_def, criticalReverseWindowAssemble_def]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext kj
  let a := stoppedMarks n K (criticalStoppedSpineData B x m)
  let d : CriticalReverseWindowStoppedData :=
    (K, fun k => if hk : k < K then (a ⟨K - (k + 1), by omega⟩).2 else 0,
      fun k => if hk : k < K then ((a ⟨K - (k + 1), by omega⟩).1, true)
        else ((0, fun _ => 0), false))
  change (if criticalReverseWindowDataSibling K d kj then
    shiftFields (n - K) (maskFields (criticalStoppedSpineData B x m) f) kj else _) =
    (if criticalReverseWindowDataSibling K d kj then shiftFields (n - K) f kj else _)
  split_ifs with hk
  · have ha := (criticalReverseWindowOffSpineSibling_iff d kj).mp
      ((criticalReverseWindowDataSibling_iff K d kj).mp hk).1
    have hgen : kj.1 < K := ha.1
    have hgen' : kj.1 + (n - K) < n := by omega
    have heq : n - (K - (kj.1 + 1) + 1) = kj.1 + (n - K) := by omega
    have hne := ha.2.2.1
    have hj := ha.2.2.2.2
    change kj.2 ≠ (if h : kj.1 < K then (a ⟨K - (kj.1 + 1), by omega⟩).2
      else 0) at hne
    change kj.2 ≤ ((if h : kj.1 < K then
      ((a ⟨K - (kj.1 + 1), by omega⟩).1, true) else ((0, fun _ => 0), false)).1).1 at hj
    simp only [hgen, ↓reduceDIte, a, stoppedMarks, heq, criticalStoppedSpineData, ht,
      hgen', ↓reduceIte, stoppedLitter] at hne hj
    have hs : criticalOffSpineSibling (criticalStoppedSpineData B x m)
        (kj.1 + (n - K), kj.2) := by
      simp only [criticalOffSpineSibling, criticalStoppedSpineData, ht, hgen', ↓reduceIte]
      exact ⟨True.intro, ha.2.1, hne, hj⟩
    simp only [shiftFields, maskFields, ite_eq_left hs]
  · rfl

private theorem retain_eq_on_depthCell {L B x : ℝ} (hLB : L ≤ B)
    {n K : ℕ} (z : ℝ × (Fin K → ℝ)) {U : Set ℝ} {m : CriticalMarkedField}
    (hm : depthCell L B n U (criticalMarkedPosition x m)) :
    criticalReverseWindowRetain L K z (criticalReverseWindowData L x m) =
      criticalReverseWindowAssemble L K z (stoppedMarks n K (criticalStoppedSpineData B x m))
        (shiftFields (n - K) (criticalOffSpineFields B x m)) := by
  have hn : L < criticalMarkedPosition x m n := hLB.trans_lt hm.2.1
  have htL := time_eq_of_depthCell (B := L) le_rfl (U := U) (m := m)
    (n := n) ⟨hm.1, hn, hm.2.2⟩
  have htB := time_eq_of_depthCell hLB hm
  have hstop : criticalStoppedSpineData L x m = criticalStoppedSpineData B x m := by
    simp only [criticalStoppedSpineData, htL, htB]
  have hfields : criticalOffSpineFields L x m = criticalOffSpineFields B x m := by
    funext kj
    by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · have hs' : criticalOffSpineSibling (criticalStoppedSpineData B x m) kj := hstop ▸ hs
      simp only [criticalOffSpineFields, hs, hs', ↓reduceIte]
    · have hs' : ¬ criticalOffSpineSibling (criticalStoppedSpineData B x m) kj := hstop ▸ hs
      simp only [criticalOffSpineFields, hs, hs', ↓reduceIte]
  have hobs (k : ℕ) :
      (criticalEncodeObservedReproduction ((criticalStoppedSpineData B x m).2.2 k)).1 =
        stoppedLitter ((criticalStoppedSpineData B x m).2.2 k) := by
    cases (criticalStoppedSpineData B x m).2.2 k <;>
      simp [stoppedLitter, criticalEncodeObservedReproduction]
  rw [criticalReverseWindowRetain_def, criticalReverseWindowData_def,
    criticalEncodeStoppedSpineData_def]
  change criticalReverseWindowAssemble L K z
    (fun i => ((criticalEncodeObservedReproduction ((criticalStoppedSpineData L x m).2.2
      (criticalUpperSpineTime L x m - (i.val + 1)))).1,
      (criticalStoppedSpineData L x m).2.1 (criticalUpperSpineTime L x m - (i.val + 1))))
    (shiftFields (criticalUpperSpineTime L x m - K) (criticalOffSpineFields L x m)) = _
  simp only [hstop, hfields, htL, hobs]
  rfl

private theorem measurable_daryWindowProduct (d : ℕ) (hd : 2 ≤ d) (L : ℝ) (K : ℕ) :
    Measurable (daryWindowProduct d hd L K) := by
  let _ := daryWindowMarkKernel_markov d hd
  apply measurable_windowProduct (sharedShiftCriticalDaryLaw d hd)
  intro i
  exact (daryWindowMarkKernel d hd).measurable.comp (by
    simp only [criticalReverseWindowIncrement_def]
    fun_prop)

set_option maxHeartbeats 1000000 in
-- The transport compares the stopped and prefix joint laws through several product maps.
private theorem lintegral_window_depthCell (d₀ : ℕ) (hd₀ : 2 ≤ d₀)
    {L B x : ℝ} (hx : 0 ≤ x) (hxB : x < B) (hLB : L ≤ B) {n K : ℕ} (hKn : K ≤ n)
    {U : Set ℝ} (hU : MeasurableSet U)
    {F : (ℝ × (Fin K → ℝ)) × CriticalReverseWindowData → ℝ≥0∞} (hF : Measurable F) :
    let S := {m : CriticalMarkedField | depthCell L B n U (criticalMarkedPosition x m)}
    let X := markedStrictAboveReverseExit L x K
    let Y := criticalReverseWindowData L x
    ∫⁻ m in S, F (X m, criticalReverseWindowRetain L K (X m) (Y m))
        ∂criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x =
      ∫⁻ m in S, ∫⁻ w, F (X m, w) ∂daryWindowProduct d₀ hd₀ L K (X m)
        ∂criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x := by
  classical
  let μ := criticalDaryPositiveMarkedFieldLaw d₀ hd₀ x
  let X := markedStrictAboveReverseExit L x K
  let Y := criticalReverseWindowData L x
  let T := {d : Fin n → ℝ | depthCell L B n U (prefixPosition x d)}
  let S := {m : CriticalMarkedField | depthCell L B n U (criticalMarkedPosition x m)}
  let D := criticalStoppedSpineData B x
  let G := criticalOffSpineFields B x
  let Q := {d : CriticalStoppedSpineData | d.1 = n ∧
    depthCell L B n U (criticalStoppedSpinePosition x d)}
  let Z := ℝ × (Fin K → ℝ)
  let W := CriticalReverseWindowData
  let Ψ (z : Z) (a : Marks K) (g : Fields) := F (z, criticalReverseWindowAssemble L K z a g)
  let zD (d : CriticalStoppedSpineData) :=
    observeDepth L n K (criticalStoppedSpinePosition x d)
  let zP (d : Fin n → ℝ) := observeDepth L n K (prefixPosition x d)
  have hSD : MeasurableSet S :=
    measurableSet_depthCell L B n hU (criticalMarkedPosition x)
      (LhutTransform.measurable_markedPosition x)
  have hT : MeasurableSet T :=
    measurableSet_depthCell L B n hU (prefixPosition x) (measurable_prefixPosition x n)
  have hQ : MeasurableSet Q :=
    (measurable_fst (measurableSet_singleton n)).inter
      (measurableSet_depthCell L B n hU (criticalStoppedSpinePosition x)
        (measurable_stoppedSpinePosition x))
  have hST : S =ᵐ[μ] prefixIncrements x n ⁻¹' T := by
    apply Filter.Eventually.of_forall
    intro m
    apply propext
    change depthCell L B n U (criticalMarkedPosition x m) ↔
      depthCell L B n U (prefixPosition x (prefixIncrements x n m))
    simp only [depthCell, prefixPosition_eq x m (le_refl n)]
    have hp (k : ℕ) (hk : k < n) :=
      prefixPosition_eq x m hk.le
    exact and_congr_left' ⟨fun h k hk => (hp k hk).trans_le (h k hk),
      fun h k hk => (hp k hk).symm.trans_le (h k hk)⟩
  -- On the cell, the stopped data at B contain the entire path through depth n.
  have hSQ : S =ᵐ[μ] D ⁻¹' Q := by
    filter_upwards [ae_criticalDaryPositiveMarkedRay d₀ hd₀ hx] with m hm
    apply propext
    change depthCell L B n U (criticalMarkedPosition x m) ↔
      criticalUpperSpineTime B x m = n ∧ depthCell L B n U
        (criticalStoppedSpinePosition x (D m))
    have hp (ht : criticalUpperSpineTime B x m = n) (j : ℕ) (hj : j ≤ n) :
        criticalStoppedSpinePosition x (D m) j = criticalMarkedPosition x m j :=
      stopped_spine_position B x m hm.1 j (ht ▸ hj)
    have he (ht : criticalUpperSpineTime B x m = n) :
        depthCell L B n U (criticalStoppedSpinePosition x (D m)) ↔
          depthCell L B n U (criticalMarkedPosition x m) := by
      simp only [depthCell, hp ht n le_rfl]
      exact and_congr_left' ⟨fun h k hk => (hp ht k hk.le).symm.trans_le (h k hk),
        fun h k hk => (hp ht k hk.le).trans_le (h k hk)⟩
    exact ⟨fun h => ⟨time_eq_of_depthCell hLB h,
      (he (time_eq_of_depthCell hLB h)).mpr h⟩, fun h => (he h.1).mp h.2⟩
  have hΨ : Measurable (fun p : Z × Marks K × Fields => Ψ p.1 p.2.1 p.2.2) :=
    hF.comp (measurable_fst.prodMk (measurable_assemble_uncurry L K))
  have hzD : Measurable zD := measurable_observeDepth L n K _ (measurable_stoppedSpinePosition x)
  have hzP : Measurable zP := measurable_observeDepth L n K _ (measurable_prefixPosition x n)
  have hzPm {m : CriticalMarkedField} (hm : m ∈ S) :
      zP (prefixIncrements x n m) = X m := by
    rw [show X m = _ from observation_eq_on_depthCell hLB hKn hm]
    apply Prod.ext
    · simp only [zP, observeDepth, prefixPosition_eq x m le_rfl]
    · funext i
      simp only [zP, observeDepth, prefixPosition_eq x m le_rfl,
        prefixPosition_eq x m (Nat.sub_le _ _)]
  have hzDm {m : CriticalMarkedField} (hm : m ∈ S) (hr : criticalIsMarkedRay m) :
      zD (D m) = X m := by
    rw [show X m = _ from observation_eq_on_depthCell hLB hKn hm]
    have ht := time_eq_of_depthCell hLB hm
    have hp (j : ℕ) (hj : j ≤ n) :
        criticalStoppedSpinePosition x (D m) j = criticalMarkedPosition x m j :=
      stopped_spine_position B x m hr j (ht ▸ hj)
    apply Prod.ext
    · simp only [zD, observeDepth, hp n le_rfl]
    · funext i
      simp only [zD, observeDepth, hp n le_rfl, hp _ (Nat.sub_le _ _)]
  let FD (p : CriticalStoppedSpineData × Fields) :=
    Ψ (zD p.1) (stoppedMarks n K p.1) (shiftFields (n - K) p.2)
  have hFD : Measurable FD := hΨ.comp ((hzD.comp measurable_fst).prodMk
    (((measurable_stoppedMarks n K).comp measurable_fst).prodMk
      ((measurable_shiftFields _).comp measurable_snd)))
  let _ := daryWindowMarkKernel_markov d₀ hd₀
  let marks (d : Fin n → ℝ) := Measure.infinitePi fun i => daryWindowMarkKernel d₀ hd₀ (d i)
  have hmarks : Measurable marks := by
    exact measurable_infinitePi_param _ fun i =>
      (daryWindowMarkKernel d₀ hd₀).measurable.comp (measurable_pi_apply i)
  let FA (p : (Fin n → ℝ) × Marks n) :=
    ∫⁻ g, Ψ (zP p.1) (retainedMarks hKn p.2) g ∂(originalFields d₀ hd₀)
  have hret : Measurable (retainedMarks hKn) :=
    Measurable.of_eval fun i => measurable_pi_apply (reverseIndex hKn i)
  have hFA : Measurable FA := by
    have h : Measurable (fun p : ((Fin n → ℝ) × Marks n) × Fields =>
        Ψ (zP p.1.1) (retainedMarks hKn p.1.2) p.2) :=
      hΨ.comp (((hzP.comp measurable_fst).comp measurable_fst).prodMk
        ((hret.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    exact h.lintegral_prod_right'
  let off : Kernel CriticalStoppedSpineData Fields :=
    ⟨offSpineProductLaw (sharedShiftCriticalDaryLaw d₀ hd₀), by
      apply measurable_infinitePi_param
      intro kj
      exact measurable_const.ite (binaryReverseExit_measurableSet_offSpineSibling kj) measurable_const⟩
  let _ : IsMarkovKernel off := ⟨fun a => by
    change IsProbabilityMeasure (offSpineProductLaw (sharedShiftCriticalDaryLaw d₀ hd₀) a)
    exact offSpineProductLaw_probability _ a⟩
  have hOff : Measurable (fun d => ∫⁻ g, FD (d, g) ∂off d) :=
    hFD.lintegral_kernel_prod_right'
  let κ : Kernel Z W := ⟨daryWindowProduct d₀ hd₀ L K,
    measurable_daryWindowProduct d₀ hd₀ L K⟩
  let _ : IsMarkovKernel κ := ⟨daryWindowProduct_probability d₀ hd₀ L K⟩
  let markKernel : Kernel (Fin n → ℝ) (Marks n) := ⟨marks, hmarks⟩
  let _ : IsMarkovKernel markKernel := ⟨fun d => by
    change IsProbabilityMeasure (marks d)
    dsimp [marks]
    infer_instance⟩
  change (∫⁻ m in S, F (X m, criticalReverseWindowRetain L K (X m) (Y m)) ∂μ) =
    ∫⁻ m in S, ∫⁻ w, F (X m, w) ∂κ (X m) ∂μ
  calc
    _ = ∫⁻ m in S, FD (D m, G m) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hSD,
        ae_restrict_of_ae (ae_criticalDaryPositiveMarkedRay d₀ hd₀ hx)] with m hm hr
      rw [retain_eq_on_depthCell hLB (X m) hm]
      simp only [FD, Ψ, hzDm hm hr.1, D, G]
    _ = ∫⁻ d, ∫⁻ g, FD (d, g) ∂off d ∂(μ.restrict S).map D :=
      CriticalBinaryReverseExitWindow.lintegral_restrict_pair (measurable_criticalStoppedSpineData B x)
        (measurable_criticalOffSpineFields B x) off.measurable hQ hSQ
        (criticalDaryPositiveMarkedFieldLaw_offSpine_independence d₀ hd₀ hx hxB) hFD
    _ = ∫⁻ m in S, FA (prefixIncrements x n m, prefixMarks n m) ∂μ := by
      rw [lintegral_map hOff (measurable_criticalStoppedSpineData B x)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hSD,
        ae_restrict_of_ae (ae_criticalDaryPositiveMarkedRay d₀ hd₀ hx)] with m hm hr
      have ht := time_eq_of_depthCell hLB hm
      change (∫⁻ g, FD (D m, g)
        ∂offSpineProductLaw (sharedShiftCriticalDaryLaw d₀ hd₀) (D m)) = _
      have hFDm : Measurable (fun g => FD (D m, g)) := hFD.comp measurable_prodMk_left
      -- Assembly reads only the active fields, so it can use the unmasked product.
      rw [← map_maskFields, lintegral_map hFDm (measurable_maskFields _)]
      calc
        _ = ∫⁻ g, Ψ (zD (D m)) (stoppedMarks n K (D m)) (shiftFields (n - K) g)
              ∂(originalFields d₀ hd₀) := by
          apply lintegral_congr
          intro g
          exact congrArg (fun w => F (zD (D m), w))
            (assemble_shift_mask L hKn (zD (D m)) ht g)
        _ = _ := by
          have hΨm : Measurable (fun g => Ψ (zD (D m)) (stoppedMarks n K (D m)) g) :=
            hΨ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
          rw [← lintegral_map hΨm (measurable_shiftFields (n - K)), map_shiftFields]
          simp only [FA, hzDm hm hr.1, hzPm hm, D, stoppedMarks_eq hKn ht]
    _ = ∫⁻ d, ∫⁻ a, FA (d, a) ∂marks d ∂(μ.restrict S).map (prefixIncrements x n) :=
      CriticalBinaryReverseExitWindow.lintegral_restrict_pair (measurable_prefixIncrements x n) (measurable_prefixMarks n)
        markKernel.measurable hT hST
        (criticalDaryPositiveMarkedFieldLaw_prefix_jointLaw d₀ hd₀ hx n) hFA
    _ = ∫⁻ d, ∫⁻ w, F (zP d, w) ∂κ (zP d)
          ∂(μ.restrict S).map (prefixIncrements x n) := by
      apply lintegral_congr
      intro d
      have hass : Measurable (fun p : Marks K × Fields => Ψ (zP d) p.1 p.2) :=
        hΨ.comp measurable_prodMk_left
      have hpush : ((marks d).map (retainedMarks hKn)).prod (originalFields d₀ hd₀) =
          ((marks d).prod (originalFields d₀ hd₀)).map (Prod.map (retainedMarks hKn) id) := by
        simpa only [Measure.map_id] using
          Measure.map_prod_map (marks d) (originalFields d₀ hd₀) hret measurable_id
      -- The reversed slots carry the kernels at the corresponding forward increments.
      have hrow : ((marks d).map (retainedMarks hKn)).prod (originalFields d₀ hd₀) =
          (Measure.infinitePi fun i =>
            daryWindowMarkKernel d₀ hd₀ (criticalReverseWindowIncrement K (zP d) i)).prod
              (originalFields d₀ hd₀) := by
        rw [Measure.map_infinitePi_infinitePi_of_inj (reverseIndex_injective hKn)]
        simp only [increment_observeDepth L x hKn, zP]
      have hg : Measurable (fun p : Marks n × Fields =>
          Ψ (zP d) (retainedMarks hKn p.1) p.2) := hass.comp (hret.prodMap measurable_id)
      change (∫⁻ a, ∫⁻ g, Ψ (zP d) (retainedMarks hKn a) g
        ∂(originalFields d₀ hd₀) ∂marks d) = _
      rw [← lintegral_prod _ hg.aemeasurable]
      calc
        _ = ∫⁻ p, Ψ (zP d) p.1 p.2 ∂((marks d).prod (originalFields d₀ hd₀)).map
            (Prod.map (retainedMarks hKn) id) :=
          (lintegral_map hass (hret.prodMap measurable_id)).symm
        _ = _ := by
          rw [← hpush, hrow]
          have hFw : Measurable (fun w => F (zP d, w)) := hF.comp measurable_prodMk_left
          change _ = ∫⁻ w, F (zP d, w) ∂daryWindowProduct d₀ hd₀ L K (zP d)
          have hassemble : Measurable (fun p : Marks K × Fields =>
              criticalReverseWindowAssemble L K (zP d) p.1 p.2) :=
            (measurable_assemble_uncurry L K).comp measurable_prodMk_left
          rw [daryWindowProduct, lintegral_map hFw hassemble]
    _ = _ := by
      have hh : Measurable (fun d => ∫⁻ w, F (zP d, w) ∂κ (zP d)) :=
        (hF.lintegral_kernel_prod_right' (κ := κ)).comp hzP
      rw [lintegral_map hh (measurable_prefixIncrements x n)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hSD (μ := μ)] with m hm
      rw [hzPm hm]

end BGW.BranchingRandomWalk.CriticalDaryReverseExitRecovery
