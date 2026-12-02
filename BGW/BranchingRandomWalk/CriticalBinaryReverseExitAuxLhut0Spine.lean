/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLhut0Analysis
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLhut0Analysis
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxTransform
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxPointwise

/-!
# Spine estimate for `Lhut0`

The early-fatality event is covered by a restart-gap event and two countable edge events.
Small sibling weights give an occupation charge, while large weights are charged to the common
conditional moment. This module proves the resulting eventual bound and its double limit.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private def lhutEarly (L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  {m | k + K < criticalUpperSpineTime L x m}

private def lhutNear (r L x : ℝ) (k : ℕ) : Set CriticalMarkedField :=
  {m | r ≤ L - criticalMarkedPosition x m k}

private def lhutFrozenSum (m : CriticalMarkedField) (k : ℕ) : ℝ :=
  let u := criticalSpineAddress m.2 k
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k),
    (1 + Real.exp (criticalBinaryTilt * active (m.1 u) i))

private def lhutBadEdge (L x : ℝ) (m : CriticalMarkedField) (k : ℕ) : Prop :=
  lhutFrozenSum m k > Real.exp (criticalBinaryTilt *
    (L - criticalMarkedPosition x m k) / 2)

private def lhutWeightThreshold (L x : ℝ) (m : CriticalMarkedField) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
    (L - criticalMarkedPosition x m k) / 2))

private def lhutSmallEvent (r L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  lhutEarly L x K k ∩ lhutNear r L x k ∩ {m | lhutBadEdge L x m k} ∩
    {m | criticalMarkedSiblingWeight m k ≤ lhutWeightThreshold L x m k}

private def lhutLargeEvent (r L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  lhutEarly L x K k ∩ lhutNear r L x k ∩
    {m | lhutWeightThreshold L x m k < criticalMarkedSiblingWeight m k}

private theorem measurableSet_lhutEarly (L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutEarly L x K k) :=
  measurableSet_lt measurable_const (measurable_criticalUpperSpineTime L x)

private theorem measurableSet_lhutNear (r L x : ℝ) (k : ℕ) :
    MeasurableSet (lhutNear r L x k) :=
  measurableSet_le measurable_const (measurable_const.sub
    (LhutTransform.measurable_markedPosition x k))

private theorem measurable_lhutSpineReproduction (k : ℕ) :
    Measurable (fun z : CriticalMarkedField =>
      z.1 (criticalSpineAddress z.2 k)) := by
  simpa using binaryReverseExit_measurable_spineField ([] : Address) k

private theorem measurableSet_lhutBadEdge (L x : ℝ) (k : ℕ) :
    MeasurableSet {m | lhutBadEdge L x m k} := by
  let R := fun m : CriticalMarkedField => m.1 (criticalSpineAddress m.2 k)
  have hR : Measurable R := measurable_lhutSpineReproduction k
  have hcount : Measurable (fun m => (R m).1) := measurable_fst.comp hR
  have hdisp : Measurable (fun m => (R m).2) := measurable_snd.comp hR
  let B : ℕ → Set CriticalMarkedField := fun n => {m | (R m).1 = n} ∩
    {m | (∑ i : Fin n, if (i : ℕ) + 1 = m.2 k then 0 else
        (1 + Real.exp (criticalBinaryTilt * (R m).2 i))) >
      Real.exp (criticalBinaryTilt * (L - criticalMarkedPosition x m k) / 2)}
  have hB (n : ℕ) : MeasurableSet (B n) := by
    apply MeasurableSet.inter (measurableSet_eq_fun hcount measurable_const)
    apply measurableSet_lt
    · have hpos := LhutTransform.measurable_markedPosition x k
      exact Real.measurable_exp.comp ((measurable_const.mul
        (measurable_const.sub hpos)).div_const 2)
    · apply Finset.measurable_fun_sum
      intro i _
      apply Measurable.ite
      · exact measurableSet_eq_fun measurable_const ((measurable_pi_apply k).comp measurable_snd)
      · exact measurable_const
      · have hcoord : Measurable (fun m => (R m).2 (i : ℕ)) :=
          (measurable_pi_apply (i : ℕ)).comp hdisp
        exact measurable_const.add (Real.measurable_exp.comp
          (measurable_const.mul hcoord))
  rw [show {m | lhutBadEdge L x m k} = ⋃ n, B n by
    ext m
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hm
      refine ⟨(R m).1, rfl, ?_⟩
      simpa [lhutBadEdge, lhutFrozenSum, R, B, active, Finset.sum_filter] using hm
    · rintro ⟨n, hn, hm⟩
      subst n
      simpa [lhutBadEdge, lhutFrozenSum, R, B, active, Finset.sum_filter] using hm]
  exact MeasurableSet.iUnion hB

private theorem measurable_weightThreshold (L x : ℝ) (k : ℕ) :
    Measurable (fun m => lhutWeightThreshold L x m k) := by
  have hpos := LhutTransform.measurable_markedPosition x k
  exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_const.sub hpos)).div_const 2))

private theorem measurable_siblingWeight (k : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalMarkedSiblingWeight m k) := by
  let R := fun m : CriticalMarkedField => m.1 (criticalSpineAddress m.2 k)
  have hR : Measurable R := measurable_lhutSpineReproduction k
  have hdir : Measurable (fun m : CriticalMarkedField => m.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  change Measurable (fun m => LhutSibling.siblingWeight (R m, m.2 k))
  exact LhutSibling.measurable_siblingWeight.comp (hR.prodMk hdir)

private theorem measurableSet_lhutSmallEvent (r L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutSmallEvent r L x K k) :=
  (((measurableSet_lhutEarly L x K k).inter (measurableSet_lhutNear r L x k)).inter
    (measurableSet_lhutBadEdge L x k)).inter
    (measurableSet_le (measurable_siblingWeight k) (measurable_weightThreshold L x k))

private theorem measurableSet_lhutLargeEvent (r L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutLargeEvent r L x K k) :=
  ((measurableSet_lhutEarly L x K k).inter (measurableSet_lhutNear r L x k)).inter
    (measurableSet_lt (measurable_weightThreshold L x k) (measurable_siblingWeight k))

private theorem spineAddress_eq_ofFn (spine : ℕ → ℕ) (n : ℕ) :
    criticalSpineAddress spine n = List.ofFn (fun k : Fin n => spine k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [criticalSpineAddress_succ, List.ofFn_succ', ih, List.concat_eq_append]
      simp

private theorem get_spineAddress (spine : ℕ → ℕ) (n : ℕ)
    (j : Fin (criticalSpineAddress spine n).length) :
    (criticalSpineAddress spine n).get j = spine j.val := by
  simp [spineAddress_eq_ofFn]

private theorem badEdge_of_not_good {L x : ℝ} {m : CriticalMarkedField} {k : ℕ}
    (hbad : ¬GoodSiblingPath criticalBinaryTilt L x m.1
      (criticalSpineAddress m.2 (k + 1))) : ∃ j ≤ k, lhutBadEdge L x m j := by
  unfold GoodSiblingPath at hbad
  push Not at hbad
  obtain ⟨j, hj⟩ := hbad
  have hlen : (criticalSpineAddress m.2 (k + 1)).length = k + 1 :=
    length_criticalSpineAddress _ _
  let j' : Fin (k + 1) := ⟨j.val, by simpa [hlen] using j.isLt⟩
  refine ⟨j', Nat.lt_succ_iff.mp j'.isLt, ?_⟩
  have htake : (criticalSpineAddress m.2 (k + 1)).take j.val =
      criticalSpineAddress m.2 j'.val := by
    exact take_criticalSpineAddress m.2 j'.isLt.le
  have hget : (criticalSpineAddress m.2 (k + 1)).get j = m.2 j'.val :=
    get_spineAddress m.2 (k + 1) j
  rw [htake, hget] at hj
  simpa only [lhutBadEdge, lhutFrozenSum, criticalMarkedPosition] using hj

private theorem position_eq_sum (x : ℝ) (m : CriticalMarkedField) (n : ℕ) :
    criticalMarkedPosition x m n =
      x + ∑ i ∈ Finset.range n, criticalMarkedIncrements x m i := by
  rw [← LhutWalk.walkPositions_criticalMarkedIncrements, walkPositions_eq]
  rfl

private def lhutHistoryPosition (x : ℝ) {k : ℕ}
    (h : (Fin k → ℝ) × (Fin k → Reproduction × ℕ)) (n : ℕ) : ℝ :=
  x + ∑ i ∈ Finset.range n, if hi : i < k then h.1 ⟨i, hi⟩ else 0

private def lhutHistoryBefore (L x : ℝ) (k : ℕ) :
    Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)) :=
  {h | ∀ n ≤ k, lhutHistoryPosition x h n ≤ L}

private theorem measurableSet_lhutHistoryBefore (L x : ℝ) (k : ℕ) :
    MeasurableSet (lhutHistoryBefore L x k) := by
  simp only [lhutHistoryBefore, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro _
  exact measurableSet_le (by
    unfold lhutHistoryPosition
    fun_prop) measurable_const

private theorem history_before_preimage (L x : ℝ) (k : ℕ) :
    criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k =
      {m | ∀ n ≤ k, criticalMarkedPosition x m n ≤ L} := by
  ext m
  simp only [Set.mem_preimage, lhutHistoryBefore, Set.mem_ofPred_eq]
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro hn
  have hpos : lhutHistoryPosition x (criticalMarkedHistory x k m) n =
      criticalMarkedPosition x m n := by
    rw [position_eq_sum]
    unfold lhutHistoryPosition
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [criticalMarkedHistory, hi.trans_le hn]
  rw [hpos]

private theorem ae_early_iff_history {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (k : ℕ) :
    {m | k < criticalUpperSpineTime L x m} =ᵐ[criticalPositiveMarkedFieldLaw x]
      criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k := by
  filter_upwards [ae_criticalPositiveMarkedFieldLaw_crossing hx hxL] with m hcross
  rw [history_before_preimage]
  apply propext
  constructor
  · intro hk n hn
    by_contra! hlt
    exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hn hk) hlt
  · intro hpre
    by_contra! hk
    have hmem := Nat.sInf_mem hcross
    exact (not_lt_of_ge (hpre _ hk)) hmem

private theorem setLIntegral_early_eq_history {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (k : ℕ) (f : CriticalMarkedField → ℝ≥0∞) :
    (∫⁻ m in {m | k < criticalUpperSpineTime L x m}, f m
      ∂criticalPositiveMarkedFieldLaw x) =
    ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k, f m
      ∂criticalPositiveMarkedFieldLaw x := by
  rw [Measure.restrict_congr_set (ae_early_iff_history hx hxL k)]

private theorem tsum_setLIntegral_early (L x : ℝ)
    (f : ℕ → CriticalMarkedField → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    (∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m}, f k m
      ∂criticalPositiveMarkedFieldLaw x) =
    ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then f k m else 0
      ∂criticalPositiveMarkedFieldLaw x := by
  symm
  rw [lintegral_tsum fun k => (Measurable.ite
    (measurableSet_lt measurable_const (measurable_criticalUpperSpineTime L x))
    (hf k) measurable_const).aemeasurable]
  apply tsum_congr
  intro k
  rw [← lintegral_indicator (measurableSet_lt measurable_const
    (measurable_criticalUpperSpineTime L x))]
  apply lintegral_congr
  intro m
  by_cases hk : k < criticalUpperSpineTime L x m <;> simp [hk]

private theorem one_le_largeWeight {L x : ℝ} (m : CriticalMarkedField) (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hlarge : lhutWeightThreshold L x m k <
      criticalMarkedSiblingWeight m k) :
    (1 : ℝ≥0∞) ≤ criticalMarkedSiblingWeight m k ^ δ *
      ENNReal.ofReal (Real.exp (-δ * (criticalBinaryTilt ^ 2 *
        (L - criticalMarkedPosition x m k) / 2))) := by
  have hp := ENNReal.rpow_le_rpow hlarge.le hδ.le
  rw [lhutWeightThreshold, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hδ.le,
    ← Real.exp_mul] at hp
  have hp' : ENNReal.ofReal (Real.exp (δ * (criticalBinaryTilt ^ 2 *
      (L - criticalMarkedPosition x m k) / 2))) ≤ criticalMarkedSiblingWeight m k ^ δ := by
    convert hp using 1; ring
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (δ * (criticalBinaryTilt ^ 2 *
        (L - criticalMarkedPosition x m k) / 2)) * Real.exp (-δ *
          (criticalBinaryTilt ^ 2 * (L - criticalMarkedPosition x m k) / 2))) := by
      rw [← Real.exp_add]
      simp
    _ = ENNReal.ofReal (Real.exp (δ * (criticalBinaryTilt ^ 2 *
        (L - criticalMarkedPosition x m k) / 2))) * _ := by
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp' bot_le

private def lhutCharge (κ L x : ℝ) (m : CriticalMarkedField) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (κ * (criticalMarkedPosition x m k - L)))

private theorem measurable_lhutCharge (κ L x : ℝ) (k : ℕ) :
    Measurable (fun m => lhutCharge κ L x m k) := by
  exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
    (measurable_const.mul ((LhutTransform.measurable_markedPosition x k).sub measurable_const)))

private theorem small_measure_le {r L x : ℝ} (K k : ℕ)
    (hdom : ∀ m : CriticalMarkedField,
      (if lhutFrozenSum m k > Real.exp (criticalBinaryTilt *
          (L - criticalMarkedPosition x m k) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L))) * criticalMarkedSiblingWeight m k) :
    criticalPositiveMarkedFieldLaw x (lhutSmallEvent r L x K k) ≤
      ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4)) *
        ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k
          ∂criticalPositiveMarkedFieldLaw x := by
  rw [← lintegral_indicator_one (measurableSet_lhutSmallEvent r L x K k),
    ← lintegral_const_mul _ (measurable_lhutCharge _ _ _ k),
    ← lintegral_indicator (measurableSet_lt measurable_const
      (measurable_criticalUpperSpineTime L x))]
  apply lintegral_mono
  intro m
  by_cases hm : m ∈ lhutSmallEvent r L x K k
  · rw [Set.indicator_of_mem hm]
    obtain ⟨⟨⟨hearly, hnear⟩, hbad⟩, hsmall⟩ := hm
    change k + K < criticalUpperSpineTime L x m at hearly
    have hmem : m ∈ {m | k < criticalUpperSpineTime L x m} :=
      Nat.lt_of_le_of_lt (Nat.le_add_right k K) hearly
    rw [Set.indicator_of_mem hmem]
    have hd := hdom m
    simp only [show lhutFrozenSum m k > Real.exp (criticalBinaryTilt *
      (L - criticalMarkedPosition x m k) / 2) from hbad, ite_true] at hd
    calc
      (1 : ℝ≥0∞) ≤ _ := hd
      _ ≤ ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L))) * lhutWeightThreshold L x m k :=
        mul_le_mul_of_nonneg_left hsmall bot_le
      _ = ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L)) * Real.exp (criticalBinaryTilt ^ 2 *
            (L - criticalMarkedPosition x m k) / 2)) := by
        rw [lhutWeightThreshold, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4) *
          Real.exp (criticalBinaryTilt ^ 2 / 4 *
            (criticalMarkedPosition x m k - L))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        change r ≤ L - criticalMarkedPosition x m k at hnear
        nlinarith [sq_nonneg criticalBinaryTilt]
      _ = _ := by rw [lhutCharge, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [Set.indicator_of_notMem hm]
    exact bot_le

private theorem large_measure_le {r L x : ℝ} (K k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    criticalPositiveMarkedFieldLaw x (lhutLargeEvent r L x K k) ≤
      ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
        ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          criticalMarkedSiblingWeight m k ^ δ * lhutCharge (δ * criticalBinaryTilt ^ 2 / 4)
            L x m k ∂criticalPositiveMarkedFieldLaw x := by
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  have hmeas : Measurable (fun m : CriticalMarkedField =>
      criticalMarkedSiblingWeight m k ^ δ) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_siblingWeight k)
  have hprod : Measurable (fun m : CriticalMarkedField =>
      criticalMarkedSiblingWeight m k ^ δ * lhutCharge (δ * criticalBinaryTilt ^ 2 / 4)
        L x m k) := hmeas.mul (measurable_lhutCharge _ _ _ k)
  rw [← lintegral_indicator_one (measurableSet_lhutLargeEvent r L x K k),
    ← lintegral_const_mul _ hprod,
    ← lintegral_indicator (measurableSet_lt measurable_const
      (measurable_criticalUpperSpineTime L x))]
  apply lintegral_mono
  intro m
  by_cases hm : m ∈ lhutLargeEvent r L x K k
  · rw [Set.indicator_of_mem hm]
    obtain ⟨⟨hearly, hnear⟩, hlarge⟩ := hm
    change k + K < criticalUpperSpineTime L x m at hearly
    have hmem : m ∈ {m | k < criticalUpperSpineTime L x m} :=
      Nat.lt_of_le_of_lt (Nat.le_add_right k K) hearly
    rw [Set.indicator_of_mem hmem]
    have hone := one_le_largeWeight m k hδ hlarge
    calc
      (1 : ℝ≥0∞) ≤ _ := hone
      _ ≤ criticalMarkedSiblingWeight m k ^ δ * ENNReal.ofReal
          (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4) *
            Real.exp (δ * criticalBinaryTilt ^ 2 / 4 *
              (criticalMarkedPosition x m k - L))) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, Real.exp_le_exp]
        change r ≤ L - criticalMarkedPosition x m k at hnear
        nlinarith [sq_nonneg criticalBinaryTilt, hρ,
          mul_nonneg hδ.le (sq_nonneg criticalBinaryTilt)]
      _ = _ := by
        rw [lhutCharge, ENNReal.ofReal_mul (Real.exp_nonneg _)]
        ac_rfl
  · rw [Set.indicator_of_notMem hm]
    exact bot_le

private def lhutHistoryCharge (κ L x : ℝ) {k : ℕ}
    (h : (Fin k → ℝ) × (Fin k → Reproduction × ℕ)) : ℝ :=
  if h ∈ lhutHistoryBefore L x k then Real.exp (κ * (lhutHistoryPosition x h k - L)) else 0

private theorem historyCharge_apply (κ L x : ℝ) (k : ℕ) (m : CriticalMarkedField)
    (hm : criticalMarkedHistory x k m ∈ lhutHistoryBefore L x k) :
    lhutHistoryCharge κ L x (criticalMarkedHistory x k m) =
      Real.exp (κ * (criticalMarkedPosition x m k - L)) := by
  unfold lhutHistoryCharge
  rw [ite_eq_left hm]
  have hpos : lhutHistoryPosition x (criticalMarkedHistory x k m) k =
      criticalMarkedPosition x m k := by
    rw [position_eq_sum]
    unfold lhutHistoryPosition
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp [criticalMarkedHistory, hi]
  rw [hpos]

private theorem measurable_lhutHistoryCharge (κ L x : ℝ) (k : ℕ) :
    Measurable (lhutHistoryCharge κ L x (k := k)) := by
  apply Measurable.ite ((measurableSet_lhutHistoryBefore L x k))
  · exact Real.measurable_exp.comp (by
      unfold lhutHistoryPosition
      fun_prop)
  · exact measurable_const

private theorem measurable_criticalHistory (x : ℝ) (k : ℕ) :
    Measurable (criticalMarkedHistory x k) := by
  rw [← LhutSibling.history_eq_raw x k (criticalMarkedHistory x k) rfl]
  exact measurable_markedPrefix x k

private theorem weighted_moment_early {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (k : ℕ) {δ : ℝ} {C : ℝ≥0∞}
    (hmoment : ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)), MeasurableSet A →
      (∫⁻ m in criticalMarkedHistory x k ⁻¹' A, criticalMarkedSiblingWeight m k ^ δ
        ∂criticalPositiveMarkedFieldLaw x) ≤
        C * criticalPositiveMarkedFieldLaw x (criticalMarkedHistory x k ⁻¹' A)) :
    (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
      criticalMarkedSiblingWeight m k ^ δ * lhutCharge (δ * criticalBinaryTilt ^ 2 / 4)
        L x m k ∂criticalPositiveMarkedFieldLaw x) ≤
      C * ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
        lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k
        ∂criticalPositiveMarkedFieldLaw x := by
  have hT := measurable_criticalHistory x k
  let f := lhutHistoryCharge (δ * criticalBinaryTilt ^ 2 / 4) L x (k := k)
  have hf : Measurable f := measurable_lhutHistoryCharge _ _ _ k
  have hf0 : ∀ h, 0 ≤ f h := by
    intro h
    dsimp [f, lhutHistoryCharge]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hg : Measurable (fun m : CriticalMarkedField => criticalMarkedSiblingWeight m k ^ δ) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_siblingWeight k)
  have hA : MeasurableSet (criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k) :=
    (measurableSet_lhutHistoryBefore L x k).preimage hT
  calc
    (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
        criticalMarkedSiblingWeight m k ^ δ * lhutCharge (δ * criticalBinaryTilt ^ 2 / 4)
          L x m k ∂criticalPositiveMarkedFieldLaw x) =
        ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k,
          criticalMarkedSiblingWeight m k ^ δ * lhutCharge (δ * criticalBinaryTilt ^ 2 / 4)
            L x m k ∂criticalPositiveMarkedFieldLaw x :=
      setLIntegral_early_eq_history hx hxL k _
    _ = ∫⁻ m, criticalMarkedSiblingWeight m k ^ δ *
        ENNReal.ofReal (f (criticalMarkedHistory x k m))
        ∂criticalPositiveMarkedFieldLaw x := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro m
      by_cases hm : criticalMarkedHistory x k m ∈ lhutHistoryBefore L x k
      · rw [Set.indicator_of_mem (show m ∈ criticalMarkedHistory x k ⁻¹'
        lhutHistoryBefore L x k from hm)]
        simp only [f, historyCharge_apply _ _ _ _ _ hm, lhutCharge]
      · rw [Set.indicator_of_notMem (show m ∉ criticalMarkedHistory x k ⁻¹'
        lhutHistoryBefore L x k from hm)]
        simp [f, lhutHistoryCharge, hm]
    _ ≤ C * ∫⁻ m, ENNReal.ofReal (f (criticalMarkedHistory x k m))
        ∂criticalPositiveMarkedFieldLaw x :=
      lintegral_mul_history_le_of_setwise (criticalMarkedHistory x k) f _ C hT hf hf0 hg hmoment
    _ = C * ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k,
        lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k
        ∂criticalPositiveMarkedFieldLaw x := by
      congr 1
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro m
      by_cases hm : criticalMarkedHistory x k m ∈ lhutHistoryBefore L x k
      · rw [Set.indicator_of_mem (show m ∈ criticalMarkedHistory x k ⁻¹'
        lhutHistoryBefore L x k from hm)]
        simp only [f, historyCharge_apply _ _ _ _ _ hm, lhutCharge]
      · rw [Set.indicator_of_notMem (show m ∉ criticalMarkedHistory x k ⁻¹'
        lhutHistoryBefore L x k from hm)]
        simp [f, lhutHistoryCharge, hm]
    _ = _ := by rw [← setLIntegral_early_eq_history hx hxL k]

private def lhutSpineEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ k : ℕ, k + K < criticalUpperSpineTime L x m ∧
    ¬GoodSiblingPath criticalBinaryTilt L x m.1 (criticalSpineAddress m.2 (k + 1))}

private def lhutGap (r L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m}

private theorem spine_cover {r L x : ℝ} (K : ℕ) :
    lhutSpineEvent L x K ⊆ lhutGap r L x K ∪
      ((⋃ k, lhutSmallEvent r L x K k) ∪ ⋃ k, lhutLargeEvent r L x K k) := by
  rintro m ⟨k, hk, hbad⟩
  by_cases hgap : m ∈ lhutGap r L x K
  · exact Or.inl hgap
  · obtain ⟨j, hjk, hbadedge⟩ := badEdge_of_not_good hbad
    have hjtime : j + K < criticalUpperSpineTime L x m :=
      lt_of_le_of_lt (Nat.add_le_add_right hjk K) hk
    have hnear : r ≤ L - criticalMarkedPosition x m j := by
      by_contra! hnear
      have hhit : L - r < criticalMarkedPosition x m j := by linarith
      have hle : criticalUpperSpineTime (L - r) x m ≤ j := Nat.sInf_le hhit
      exact hgap (lt_of_le_of_lt (Nat.add_le_add_right hle K) hjtime)
    apply Or.inr
    by_cases hsmall : criticalMarkedSiblingWeight m j ≤ lhutWeightThreshold L x m j
    · apply Or.inl
      exact Set.mem_iUnion.mpr ⟨j, ⟨⟨hjtime, hnear⟩, hbadedge⟩, hsmall⟩
    · apply Or.inr
      exact Set.mem_iUnion.mpr ⟨j, ⟨hjtime, hnear⟩, lt_of_not_ge hsmall⟩

private theorem spine_measure_le {r L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (K : ℕ) {δ : ℝ} {C : ℝ≥0∞} (hδ : 0 < δ)
    (hmoment : ∀ k : ℕ, ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)),
      MeasurableSet A → (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
        criticalMarkedSiblingWeight m k ^ δ ∂criticalPositiveMarkedFieldLaw x) ≤
        C * criticalPositiveMarkedFieldLaw x (criticalMarkedHistory x k ⁻¹' A))
    (hdom : ∀ m : CriticalMarkedField, ∀ k : ℕ,
      (if lhutFrozenSum m k > Real.exp (criticalBinaryTilt *
          (L - criticalMarkedPosition x m k) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (criticalBinaryTilt ^ 2 *
          (criticalMarkedPosition x m k - L))) * criticalMarkedSiblingWeight m k) :
    criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K) ≤
      criticalPositiveMarkedFieldLaw x (lhutGap r L x K) +
        (ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4)) *
          (∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
            lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k else 0
            ∂criticalPositiveMarkedFieldLaw x) +
        ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
          (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
            lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k else 0
            ∂criticalPositiveMarkedFieldLaw x)) := by
  let μ := criticalPositiveMarkedFieldLaw x
  have hsmall (k : ℕ) := small_measure_le (r := r) K k (hdom · k)
  have hlarge (k : ℕ) := large_measure_le (r := r) (L := L) (x := x) K k hδ
  have hmoment' (k : ℕ) := weighted_moment_early hx hxL k (hmoment k)
  have hsumSmall : (∑' k, μ (lhutSmallEvent r L x K k)) ≤
      ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4)) *
        ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
          lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k else 0 ∂μ := by
    calc
      _ ≤ ∑' k, ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4)) *
          ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k ∂μ :=
        ENNReal.tsum_le_tsum hsmall
      _ = ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * r / 4)) *
          ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k ∂μ := ENNReal.tsum_mul_left
      _ = _ := by rw [tsum_setLIntegral_early L x _ (measurable_lhutCharge _ _ _)]
  have hsumLarge : (∑' k, μ (lhutLargeEvent r L x K k)) ≤
      ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
        (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
          lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k else 0 ∂μ) := by
    calc
      _ ≤ ∑' k, ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
          ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            criticalMarkedSiblingWeight m k ^ δ *
              lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k ∂μ :=
        ENNReal.tsum_le_tsum hlarge
      _ = ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
          ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            criticalMarkedSiblingWeight m k ^ δ *
              lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k ∂μ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
          ∑' k, C * ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k ∂μ :=
        mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hmoment') bot_le
      _ = ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * r / 4)) *
          (C * ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k ∂μ) := by
        rw [ENNReal.tsum_mul_left, mul_assoc]
      _ = _ := by rw [tsum_setLIntegral_early L x _ (measurable_lhutCharge _ _ _)]
  calc
    μ (lhutSpineEvent L x K) ≤ μ (lhutGap r L x K ∪
        ((⋃ k, lhutSmallEvent r L x K k) ∪ ⋃ k, lhutLargeEvent r L x K k)) :=
      measure_mono (spine_cover K)
    _ ≤ μ (lhutGap r L x K) + μ ((⋃ k, lhutSmallEvent r L x K k) ∪
        ⋃ k, lhutLargeEvent r L x K k) := measure_union_le _ _
    _ ≤ μ (lhutGap r L x K) + (μ (⋃ k, lhutSmallEvent r L x K k) +
        μ (⋃ k, lhutLargeEvent r L x K k)) :=
      add_le_add (le_refl _) (measure_union_le _ _)
    _ ≤ μ (lhutGap r L x K) + ((∑' k, μ (lhutSmallEvent r L x K k)) +
        ∑' k, μ (lhutLargeEvent r L x K k)) := by
      exact add_le_add (le_refl _) (add_le_add
        (measure_iUnion_le (fun k : ℕ => lhutSmallEvent r L x K k))
        (measure_iUnion_le (fun k : ℕ => lhutLargeEvent r L x K k)))
    _ ≤ _ := add_le_add (le_refl _) (add_le_add hsumSmall hsumLarge)

/-- AHZ `Lhut0`(ii), assembled from the three estimates. -/
private theorem lhut0_spine_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K)).toReal) atTop) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, hC, hmoment, hpoint⟩ :=
    exists_criticalMarkedSiblingWeight_conditional_moment
  have hρ : 0 < criticalBinaryTilt := sharedShiftCriticalTilt_pos (by norm_num)
  let a : ℝ := criticalBinaryTilt ^ 2 / 4
  let b : ℝ := δ * criticalBinaryTilt ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨Ca, hCa, hCaBound⟩ := exists_criticalMarkedOccupation_bound hx ha
  obtain ⟨Cb, hCb, hCbBound⟩ := exists_criticalMarkedOccupation_bound hx hb
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure (criticalPositiveMarkedFieldLaw x) :=
    criticalPositiveMarkedFieldLaw_probability hx
  let E : ℕ → ℝ := fun r =>
    Ca.toReal * Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4) +
    (C * Cb).toReal * Real.exp (-δ * criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hEa := (tendsto_exp_neg_mul_nat_add_one ha).const_mul Ca.toReal
    have hEb := (tendsto_exp_neg_mul_nat_add_one hb).const_mul (C * Cb).toReal
    simp only [mul_zero] at hEa hEb
    have hEa' : Tendsto (fun r : ℕ => Ca.toReal *
        Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) atTop (𝓝 0) := by
      convert hEa using 1
      ext r
      congr 2
      dsimp [a]
      ring
    have hEb' : Tendsto (fun r : ℕ => (C * Cb).toReal *
        Real.exp (-δ * criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) atTop (𝓝 0) := by
      convert hEb using 1
      ext r
      congr 2
      dsimp [b]
      ring
    simpa [E, add_zero] using hEa'.add hEb'
  have hevent (r K : ℕ) : ∀ᶠ L : ℝ in atTop,
      (criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K)).toReal ≤
        2 * ((Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
          (lhutSurvival ((r : ℝ) + 1) K)).toReal + E r := by
    have hr : 0 < (r : ℝ) + 1 := by positivity
    filter_upwards [eventually_gt_atTop x,
      eventually_measure_criticalUpperSpineTime_gap_le hx hr K, hCaBound, hCbBound]
      with L hxL hgap hLa hLb
    have hraw := spine_measure_le (r := (r : ℝ) + 1) hx hxL K hδ
      (fun k A hA => hmoment hx k A hA)
      (fun m k => (hpoint L x m k).2)
    have hbound : criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K) ≤
        2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
          (lhutSurvival ((r : ℝ) + 1) K) +
        (ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) * Ca +
          ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 *
            ((r : ℝ) + 1) / 4)) * (C * Cb)) := by
      calc
        _ ≤ criticalPositiveMarkedFieldLaw x (lhutGap ((r : ℝ) + 1) L x K) +
            (ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) *
              (∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k else 0
                ∂criticalPositiveMarkedFieldLaw x) +
            ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) *
              (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k else 0
                ∂criticalPositiveMarkedFieldLaw x)) := hraw
        _ ≤ _ := by
          apply add_le_add
          · simpa [lhutGap, lhutSurvival] using hgap
          apply add_le_add
          · have he : ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (criticalBinaryTilt ^ 2 / 4) L x m k else 0
                ∂criticalPositiveMarkedFieldLaw x ≤ Ca := by
              simpa only [lhutCharge, a] using hLa
            have hm := mul_le_mul_of_nonneg_left he
              (show 0 ≤ ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4))
                from bot_le)
            exact hm
          · have he : ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (δ * criticalBinaryTilt ^ 2 / 4) L x m k else 0
                ∂criticalPositiveMarkedFieldLaw x ≤ Cb := by
              simpa only [lhutCharge, b] using hLb
            have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ C from bot_le)
            have hm := mul_le_mul_of_nonneg_left he'
              (show 0 ≤ ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 *
                ((r : ℝ) + 1) / 4)) from bot_le)
            exact hm
    have hfin : (2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
          (lhutSurvival ((r : ℝ) + 1) K) +
        (ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 * ((r : ℝ) + 1) / 4)) * Ca +
          ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 *
            ((r : ℝ) + 1) / 4)) * (C * Cb))) ≠ ∞ := by
      finiteness
    have htr := ENNReal.toReal_mono hfin hbound
    have hS : 2 * (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw)
        (lhutSurvival ((r : ℝ) + 1) K) ≠ ∞ := by finiteness
    have hA : ENNReal.ofReal (Real.exp (-criticalBinaryTilt ^ 2 *
        ((r : ℝ) + 1) / 4)) * Ca ≠ ∞ := by
      finiteness
    have hB : ENNReal.ofReal (Real.exp (-δ * criticalBinaryTilt ^ 2 *
        ((r : ℝ) + 1) / 4)) * (C * Cb) ≠ ∞ := by
      finiteness
    rw [ENNReal.toReal_add hS (ENNReal.add_ne_top.mpr ⟨hA, hB⟩),
      ENNReal.toReal_add hA hB] at htr
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofNat] at htr
    simpa [E, add_assoc, mul_comm] using htr
  have hF0 (K : ℕ) : 0 ≤ limsup (fun L : ℝ =>
      (criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K)).toReal) atTop := by
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℝ =>
        (criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K)).toReal) := by
      refine ⟨1, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun L => by
        change (criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K)).toReal ≤ 1
        have hm : criticalPositiveMarkedFieldLaw x (lhutSpineEvent L x K) ≤
            criticalPositiveMarkedFieldLaw x Set.univ := measure_mono (Set.subset_univ _)
        have ht := ENNReal.toReal_mono (measure_ne_top _ _) hm
        simpa using ht
    exact le_limsup_of_frequently_le (hu_le := hb)
      ((Eventually.of_forall fun L => ENNReal.toReal_nonneg).frequently)
  apply tendsto_of_uniform_limsup_error hF0
    (fun r => tendsto_lhutSurvival_toReal ((r : ℝ) + 1)) hE
  intro r K
  refine Filter.limsup_le_of_le (hf := ?_) (hevent r K)
  refine ⟨0, ?_⟩
  intro a y
  rw [Filter.eventually_map] at y
  obtain ⟨L, hL⟩ := y.exists
  exact ENNReal.toReal_nonneg.trans hL

end BGW.BranchingRandomWalk
