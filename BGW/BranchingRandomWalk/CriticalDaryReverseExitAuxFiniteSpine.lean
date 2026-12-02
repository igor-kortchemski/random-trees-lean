/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimates
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxLhut0Analysis
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMarkedPrefix

/-! # The d-ary spine estimate of AHZ `Lhut0` -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite

open BGW.LocallyFinite
open CriticalDaryProgenyEstimatesAux

variable (d : ℕ) (hd : 2 ≤ d)


theorem ae_positiveMarkedRay {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      criticalIsMarkedRay m ∧ ∀ n, 0 ≤ criticalMarkedPosition x m n := by
  rw [criticalDaryPositiveMarkedFieldLaw_eq]
  exact BGW.BranchingRandomWalk.ae_positiveMarkedRay _ _ _ _ _ hx

private theorem ae_positiveMarkedCrossing {x L : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  rw [criticalDaryPositiveMarkedFieldLaw_eq]
  exact ae_positiveMarkedFieldLaw_crossing _ _ _ _ _
    (criticalDary_tiltedWalkCrossing d hd) hx hxL

theorem positiveLaw_generation_withDensity {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    criticalMarkedGenerationMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) n =
      (originalGenerationMeasure (sharedShiftCriticalDaryLaw d hd) n).withDensity
        (positiveGenerationDensity (sharedShiftCriticalTilt d)
          (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) x n) := by
  rw [criticalDaryPositiveMarkedFieldLaw_eq]
  exact positiveMarkedFieldLaw_generation_withDensity _ _ _ _ _ hx n

theorem positiveLaw_offSpine_independence {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (criticalDaryPositiveMarkedFieldLaw d hd x).map (fun m =>
      (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      ((criticalDaryPositiveMarkedFieldLaw d hd x).map (criticalStoppedSpineData L x)).bind
        (offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd)) := by
  rw [criticalDaryPositiveMarkedFieldLaw_eq]
  exact positiveMarkedFieldLaw_offSpine_independence _ _ _ _ _
    (criticalDary_tiltedWalkCrossing d hd) hx hxL

private def lhutEarly (L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  {m | k + K < criticalUpperSpineTime L x m}

private def lhutNear (r L x : ℝ) (k : ℕ) : Set CriticalMarkedField :=
  {m | r ≤ L - criticalMarkedPosition x m k}

private def lhutFrozenSum (m : CriticalMarkedField) (k : ℕ) : ℝ :=
  let u := criticalSpineAddress m.2 k
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m.1 u).1 => (i : ℕ) + 1 ≠ m.2 k),
    (1 + Real.exp (sharedShiftCriticalTilt d * active (m.1 u) i))

private def lhutBadEdge (L x : ℝ) (m : CriticalMarkedField) (k : ℕ) : Prop :=
  lhutFrozenSum d m k > Real.exp (sharedShiftCriticalTilt d *
    (L - criticalMarkedPosition x m k) / 2)

private def lhutWeightThreshold (L x : ℝ) (m : CriticalMarkedField) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
    (L - criticalMarkedPosition x m k) / 2))

private def lhutSmallEvent (r L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  lhutEarly L x K k ∩ lhutNear r L x k ∩ {m | lhutBadEdge d L x m k} ∩
    {m | criticalDaryMarkedSiblingWeight d hd m k ≤ lhutWeightThreshold d L x m k}

private def lhutLargeEvent (r L x : ℝ) (K k : ℕ) : Set CriticalMarkedField :=
  lhutEarly L x K k ∩ lhutNear r L x k ∩
    {m | lhutWeightThreshold d L x m k < criticalDaryMarkedSiblingWeight d hd m k}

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
    MeasurableSet {m | lhutBadEdge d L x m k} := by
  let R := fun m : CriticalMarkedField => m.1 (criticalSpineAddress m.2 k)
  have hR : Measurable R := measurable_lhutSpineReproduction k
  have hcount : Measurable (fun m => (R m).1) := measurable_fst.comp hR
  have hdisp : Measurable (fun m => (R m).2) := measurable_snd.comp hR
  let B : ℕ → Set CriticalMarkedField := fun n => {m | (R m).1 = n} ∩
    {m | (∑ i : Fin n, if (i : ℕ) + 1 = m.2 k then 0 else
        (1 + Real.exp (sharedShiftCriticalTilt d * (R m).2 i))) >
      Real.exp (sharedShiftCriticalTilt d * (L - criticalMarkedPosition x m k) / 2)}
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
  rw [show {m | lhutBadEdge d L x m k} = ⋃ n, B n by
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
    Measurable (fun m => lhutWeightThreshold d L x m k) := by
  have hpos := LhutTransform.measurable_markedPosition x k
  exact Measurable.ennreal_ofReal (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_const.sub hpos)).div_const 2))

private def rawSiblingWeight (ρ : ℝ) (p : Reproduction × ℕ) : ℝ≥0∞ :=
  let s := Finset.univ.filter (fun i : Fin p.1.1 => (i : ℕ) + 1 ≠ p.2)
  (∑ i ∈ s, ENNReal.ofReal (Real.exp (ρ * active p.1 i))) +
    ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (ρ * active p.1 i))) ^ (2 : ℕ)) ^ ρ

private theorem measurable_rawSiblingWeight (ρ : ℝ) : Measurable (rawSiblingWeight ρ) := by
  apply measurable_from_prod_countable_left
  intro j
  apply measurable_from_prod_countable_right
  intro n
  unfold rawSiblingWeight
  dsimp only [Prod.fst, Prod.snd, active]
  let s := Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 ≠ j)
  have heval (i : Fin n) : Measurable (fun a : ℕ → ℝ => Real.exp (ρ * a i)) := by
    have hi : Measurable (fun a : ℕ → ℝ => a i) := measurable_pi_apply (i : ℕ)
    exact (measurable_const.mul hi).exp
  have h₁ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (Real.exp (ρ * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ => ENNReal.measurable_ofReal.comp (heval i)
  have h₂ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (ρ * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ => ENNReal.measurable_ofReal.comp
      (measurable_const.add (heval i))
  exact h₁.add (ENNReal.continuous_rpow_const.measurable.comp (h₂.pow_const 2))

private theorem measurable_siblingWeight (k : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalDaryMarkedSiblingWeight d hd m k) := by
  let R := fun m : CriticalMarkedField => m.1 (criticalSpineAddress m.2 k)
  have hR : Measurable R := measurable_lhutSpineReproduction k
  have hdir : Measurable (fun m : CriticalMarkedField => m.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  change Measurable (fun m => rawSiblingWeight (sharedShiftCriticalTilt d) (R m, m.2 k))
  exact (measurable_rawSiblingWeight (sharedShiftCriticalTilt d)).comp (hR.prodMk hdir)

private theorem measurableSet_lhutSmallEvent (r L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutSmallEvent d hd r L x K k) :=
  (((measurableSet_lhutEarly L x K k).inter (measurableSet_lhutNear r L x k)).inter
    (measurableSet_lhutBadEdge d L x k)).inter
    (measurableSet_le (measurable_siblingWeight d hd k) (measurable_weightThreshold d L x k))

private theorem measurableSet_lhutLargeEvent (r L x : ℝ) (K k : ℕ) :
    MeasurableSet (lhutLargeEvent d hd r L x K k) :=
  ((measurableSet_lhutEarly L x K k).inter (measurableSet_lhutNear r L x k)).inter
    (measurableSet_lt (measurable_weightThreshold d L x k) (measurable_siblingWeight d hd k))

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
    (hbad : ¬GoodSiblingPath (sharedShiftCriticalTilt d) L x m.1
      (criticalSpineAddress m.2 (k + 1))) : ∃ j ≤ k, lhutBadEdge d L x m j := by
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
    {m | k < criticalUpperSpineTime L x m} =ᵐ[criticalDaryPositiveMarkedFieldLaw d hd x]
      criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k := by
  filter_upwards [CriticalDaryReverseExitFinite.ae_positiveMarkedCrossing d hd hx hxL] with m hcross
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
      ∂criticalDaryPositiveMarkedFieldLaw d hd x) =
    ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k, f m
      ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
  rw [Measure.restrict_congr_set (ae_early_iff_history d hd hx hxL k)]

private theorem tsum_setLIntegral_early (L x : ℝ)
    (f : ℕ → CriticalMarkedField → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    (∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m}, f k m
      ∂criticalDaryPositiveMarkedFieldLaw d hd x) =
    ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then f k m else 0
      ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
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
    {δ : ℝ} (hδ : 0 < δ) (hlarge : lhutWeightThreshold d L x m k <
      criticalDaryMarkedSiblingWeight d hd m k) :
    (1 : ℝ≥0∞) ≤ criticalDaryMarkedSiblingWeight d hd m k ^ δ *
      ENNReal.ofReal (Real.exp (-δ * (sharedShiftCriticalTilt d ^ 2 *
        (L - criticalMarkedPosition x m k) / 2))) := by
  have hp := ENNReal.rpow_le_rpow hlarge.le hδ.le
  rw [lhutWeightThreshold, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hδ.le,
    ← Real.exp_mul] at hp
  have hp' : ENNReal.ofReal (Real.exp (δ * (sharedShiftCriticalTilt d ^ 2 *
      (L - criticalMarkedPosition x m k) / 2))) ≤
      criticalDaryMarkedSiblingWeight d hd m k ^ δ := by
    convert hp using 1; ring
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal (Real.exp (δ * (sharedShiftCriticalTilt d ^ 2 *
        (L - criticalMarkedPosition x m k) / 2)) * Real.exp (-δ *
          (sharedShiftCriticalTilt d ^ 2 * (L - criticalMarkedPosition x m k) / 2))) := by
      rw [← Real.exp_add]
      simp
    _ = ENNReal.ofReal (Real.exp (δ * (sharedShiftCriticalTilt d ^ 2 *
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
      (if lhutFrozenSum d m k > Real.exp (sharedShiftCriticalTilt d *
          (L - criticalMarkedPosition x m k) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
          (criticalMarkedPosition x m k - L))) * criticalDaryMarkedSiblingWeight d hd m k) :
    criticalDaryPositiveMarkedFieldLaw d hd x (lhutSmallEvent d hd r L x K k) ≤
      ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4)) *
        ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k
          ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
  rw [← lintegral_indicator_one (measurableSet_lhutSmallEvent d hd r L x K k),
    ← lintegral_const_mul _ (measurable_lhutCharge _ _ _ k),
    ← lintegral_indicator (measurableSet_lt measurable_const
      (measurable_criticalUpperSpineTime L x))]
  apply lintegral_mono
  intro m
  by_cases hm : m ∈ lhutSmallEvent d hd r L x K k
  · rw [Set.indicator_of_mem hm]
    obtain ⟨⟨⟨hearly, hnear⟩, hbad⟩, hsmall⟩ := hm
    change k + K < criticalUpperSpineTime L x m at hearly
    have hmem : m ∈ {m | k < criticalUpperSpineTime L x m} :=
      Nat.lt_of_le_of_lt (Nat.le_add_right k K) hearly
    rw [Set.indicator_of_mem hmem]
    have hd := hdom m
    simp only [show lhutFrozenSum d m k > Real.exp (sharedShiftCriticalTilt d *
      (L - criticalMarkedPosition x m k) / 2) from hbad, ite_true] at hd
    calc
      (1 : ℝ≥0∞) ≤ _ := hd
      _ ≤ ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
          (criticalMarkedPosition x m k - L))) * lhutWeightThreshold d L x m k :=
        mul_le_mul_of_nonneg_left hsmall bot_le
      _ = ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
          (criticalMarkedPosition x m k - L)) * Real.exp (sharedShiftCriticalTilt d ^ 2 *
            (L - criticalMarkedPosition x m k) / 2)) := by
        rw [lhutWeightThreshold, ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4) *
          Real.exp (sharedShiftCriticalTilt d ^ 2 / 4 *
            (criticalMarkedPosition x m k - L))) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        change r ≤ L - criticalMarkedPosition x m k at hnear
        nlinarith [sq_nonneg (sharedShiftCriticalTilt d)]
      _ = _ := by rw [lhutCharge, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [Set.indicator_of_notMem hm]
    exact bot_le

private theorem large_measure_le {r L x : ℝ} (K k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    criticalDaryPositiveMarkedFieldLaw d hd x (lhutLargeEvent d hd r L x K k) ≤
      ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
        ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
          criticalDaryMarkedSiblingWeight d hd m k ^ δ *
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4)
            L x m k ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hmeas : Measurable (fun m : CriticalMarkedField =>
      criticalDaryMarkedSiblingWeight d hd m k ^ δ) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_siblingWeight d hd k)
  have hprod : Measurable (fun m : CriticalMarkedField =>
      criticalDaryMarkedSiblingWeight d hd m k ^ δ *
        lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4)
        L x m k) := hmeas.mul (measurable_lhutCharge _ _ _ k)
  rw [← lintegral_indicator_one (measurableSet_lhutLargeEvent d hd r L x K k),
    ← lintegral_const_mul _ hprod,
    ← lintegral_indicator (measurableSet_lt measurable_const
      (measurable_criticalUpperSpineTime L x))]
  apply lintegral_mono
  intro m
  by_cases hm : m ∈ lhutLargeEvent d hd r L x K k
  · rw [Set.indicator_of_mem hm]
    obtain ⟨⟨hearly, hnear⟩, hlarge⟩ := hm
    change k + K < criticalUpperSpineTime L x m at hearly
    have hmem : m ∈ {m | k < criticalUpperSpineTime L x m} :=
      Nat.lt_of_le_of_lt (Nat.le_add_right k K) hearly
    rw [Set.indicator_of_mem hmem]
    have hone := one_le_largeWeight d hd m k hδ hlarge
    calc
      (1 : ℝ≥0∞) ≤ _ := hone
      _ ≤ criticalDaryMarkedSiblingWeight d hd m k ^ δ * ENNReal.ofReal
          (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4) *
            Real.exp (δ * sharedShiftCriticalTilt d ^ 2 / 4 *
              (criticalMarkedPosition x m k - L))) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, Real.exp_le_exp]
        change r ≤ L - criticalMarkedPosition x m k at hnear
        nlinarith [sq_nonneg (sharedShiftCriticalTilt d), hρ,
          mul_nonneg hδ.le (sq_nonneg (sharedShiftCriticalTilt d))]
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
      (∫⁻ m in criticalMarkedHistory x k ⁻¹' A, criticalDaryMarkedSiblingWeight d hd m k ^ δ
        ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤
        C * criticalDaryPositiveMarkedFieldLaw d hd x (criticalMarkedHistory x k ⁻¹' A)) :
    (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
      criticalDaryMarkedSiblingWeight d hd m k ^ δ *
        lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4)
        L x m k ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤
      C * ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
        lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k
        ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
  have hT := measurable_criticalHistory x k
  let f := lhutHistoryCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x (k := k)
  have hf : Measurable f := measurable_lhutHistoryCharge _ _ _ k
  have hf0 : ∀ h, 0 ≤ f h := by
    intro h
    dsimp [f, lhutHistoryCharge]
    split_ifs
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hg : Measurable (fun m : CriticalMarkedField =>
      criticalDaryMarkedSiblingWeight d hd m k ^ δ) :=
    ENNReal.continuous_rpow_const.measurable.comp (measurable_siblingWeight d hd k)
  have hA : MeasurableSet (criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k) :=
    (measurableSet_lhutHistoryBefore L x k).preimage hT
  calc
    (∫⁻ m in {m | k < criticalUpperSpineTime L x m},
        criticalDaryMarkedSiblingWeight d hd m k ^ δ *
          lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4)
          L x m k ∂criticalDaryPositiveMarkedFieldLaw d hd x) =
        ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k,
          criticalDaryMarkedSiblingWeight d hd m k ^ δ *
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4)
            L x m k ∂criticalDaryPositiveMarkedFieldLaw d hd x :=
      setLIntegral_early_eq_history d hd hx hxL k _
    _ = ∫⁻ m, criticalDaryMarkedSiblingWeight d hd m k ^ δ *
        ENNReal.ofReal (f (criticalMarkedHistory x k m))
        ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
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
        ∂criticalDaryPositiveMarkedFieldLaw d hd x :=
      lintegral_mul_history_le_of_setwise (criticalMarkedHistory x k) f _ C hT hf hf0 hg hmoment
    _ = C * ∫⁻ m in criticalMarkedHistory x k ⁻¹' lhutHistoryBefore L x k,
        lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k
        ∂criticalDaryPositiveMarkedFieldLaw d hd x := by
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
    _ = _ := by rw [← setLIntegral_early_eq_history d hd hx hxL k]

/-- Some retained spine edge has a sibling path failing the global goodness test. -/
def lhutSpineEvent (L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | ∃ k : ℕ, k + K < criticalUpperSpineTime L x m ∧
    ¬GoodSiblingPath (sharedShiftCriticalTilt d) L x m.1 (criticalSpineAddress m.2 (k + 1))}

private def lhutGap (r L x : ℝ) (K : ℕ) : Set CriticalMarkedField :=
  {m | criticalUpperSpineTime (L - r) x m + K < criticalUpperSpineTime L x m}

private theorem spine_cover {r L x : ℝ} (K : ℕ) :
    lhutSpineEvent d L x K ⊆ lhutGap r L x K ∪
      ((⋃ k, lhutSmallEvent d hd r L x K k) ∪ ⋃ k, lhutLargeEvent d hd r L x K k) := by
  rintro m ⟨k, hk, hbad⟩
  by_cases hgap : m ∈ lhutGap r L x K
  · exact Or.inl hgap
  · obtain ⟨j, hjk, hbadedge⟩ := badEdge_of_not_good d hbad
    have hjtime : j + K < criticalUpperSpineTime L x m :=
      lt_of_le_of_lt (Nat.add_le_add_right hjk K) hk
    have hnear : r ≤ L - criticalMarkedPosition x m j := by
      by_contra! hnear
      have hhit : L - r < criticalMarkedPosition x m j := by linarith
      have hle : criticalUpperSpineTime (L - r) x m ≤ j := Nat.sInf_le hhit
      exact hgap (lt_of_le_of_lt (Nat.add_le_add_right hle K) hjtime)
    apply Or.inr
    by_cases hsmall : criticalDaryMarkedSiblingWeight d hd m j ≤ lhutWeightThreshold d L x m j
    · apply Or.inl
      exact Set.mem_iUnion.mpr ⟨j, ⟨⟨hjtime, hnear⟩, hbadedge⟩, hsmall⟩
    · apply Or.inr
      exact Set.mem_iUnion.mpr ⟨j, ⟨hjtime, hnear⟩, lt_of_not_ge hsmall⟩

private theorem spine_measure_le {r L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (K : ℕ) {δ : ℝ} {C : ℝ≥0∞} (hδ : 0 < δ)
    (hmoment : ∀ k : ℕ, ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)),
      MeasurableSet A → (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
        criticalDaryMarkedSiblingWeight d hd m k ^ δ
          ∂criticalDaryPositiveMarkedFieldLaw d hd x) ≤
        C * criticalDaryPositiveMarkedFieldLaw d hd x (criticalMarkedHistory x k ⁻¹' A))
    (hdom : ∀ m : CriticalMarkedField, ∀ k : ℕ,
      (if lhutFrozenSum d m k > Real.exp (sharedShiftCriticalTilt d *
          (L - criticalMarkedPosition x m k) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 *
          (criticalMarkedPosition x m k - L))) * criticalDaryMarkedSiblingWeight d hd m k) :
    criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K) ≤
      criticalDaryPositiveMarkedFieldLaw d hd x (lhutGap r L x K) +
        (ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          (∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
            lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
            ∂criticalDaryPositiveMarkedFieldLaw d hd x) +
        ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
            ∂criticalDaryPositiveMarkedFieldLaw d hd x)) := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  have hsmall (k : ℕ) := small_measure_le d hd (r := r) K k (hdom · k)
  have hlarge (k : ℕ) := large_measure_le d hd (r := r) (L := L) (x := x) K k hδ
  have hmoment' (k : ℕ) := weighted_moment_early d hd hx hxL k (hmoment k)
  have hsumSmall : (∑' k, μ (lhutSmallEvent d hd r L x K k)) ≤
      ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4)) *
        ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
          lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0 ∂μ := by
    calc
      _ ≤ ∑' k, ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k ∂μ :=
        ENNReal.tsum_le_tsum hsmall
      _ = ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k ∂μ := ENNReal.tsum_mul_left
      _ = _ := by rw [tsum_setLIntegral_early d hd L x _ (measurable_lhutCharge _ _ _)]
  have hsumLarge : (∑' k, μ (lhutLargeEvent d hd r L x K k)) ≤
      ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
        (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
          lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0 ∂μ) := by
    calc
      _ ≤ ∑' k, ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            criticalDaryMarkedSiblingWeight d hd m k ^ δ *
              lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k ∂μ :=
        ENNReal.tsum_le_tsum hlarge
      _ = ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            criticalDaryMarkedSiblingWeight d hd m k ^ δ *
              lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k
                ∂μ := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          ∑' k, C * ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k ∂μ :=
        mul_le_mul_of_nonneg_left (ENNReal.tsum_le_tsum hmoment') bot_le
      _ = ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * r / 4)) *
          (C * ∑' k, ∫⁻ m in {m | k < criticalUpperSpineTime L x m},
            lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k ∂μ) := by
        rw [ENNReal.tsum_mul_left, mul_assoc]
      _ = _ := by rw [tsum_setLIntegral_early d hd L x _ (measurable_lhutCharge _ _ _)]
  calc
    μ (lhutSpineEvent d L x K) ≤ μ (lhutGap r L x K ∪
        ((⋃ k, lhutSmallEvent d hd r L x K k) ∪ ⋃ k, lhutLargeEvent d hd r L x K k)) :=
      measure_mono (spine_cover d hd K)
    _ ≤ μ (lhutGap r L x K) + μ ((⋃ k, lhutSmallEvent d hd r L x K k) ∪
        ⋃ k, lhutLargeEvent d hd r L x K k) := measure_union_le _ _
    _ ≤ μ (lhutGap r L x K) + (μ (⋃ k, lhutSmallEvent d hd r L x K k) +
        μ (⋃ k, lhutLargeEvent d hd r L x K k)) :=
      add_le_add (le_refl _) (measure_union_le _ _)
    _ ≤ μ (lhutGap r L x K) + ((∑' k, μ (lhutSmallEvent d hd r L x K k)) +
        ∑' k, μ (lhutLargeEvent d hd r L x K k)) := by
      exact add_le_add (le_refl _) (add_le_add
        (measure_iUnion_le (fun k : ℕ => lhutSmallEvent d hd r L x K k))
        (measure_iUnion_le (fun k : ℕ => lhutLargeEvent d hd r L x K k)))
    _ ≤ _ := add_le_add (le_refl _) (add_le_add hsumSmall hsumLarge)


private theorem tendsto_darySurvival_toReal (r : ℝ) :
    Tendsto (fun K : ℕ => ((Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
      (lhutSurvival r K)).toReal) atTop (𝓝 0) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by
    have h := (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half
    linarith
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
    criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt d)) :=
    laplaceLaw_probability ha
  let μ := Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd
  have hwalk : ∀ᵐ ξ ∂μ, ∃ n : ℕ, r < walkPositions 0 ξ n := by
    change ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd), _
    rw [criticalDaryStepLaw_eq_laplaceLaw d hd]
    filter_upwards [LaplaceReverseExit.ae_unbounded ha] with ξ hξ
    exact hξ.2 r
  have hz : μ (⋂ K, lhutSurvival r K) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hwalk] with ξ hξ hmem
    obtain ⟨n, hn⟩ := hξ
    have hle : walkPositions 0 ξ n ≤ r := by
      apply Set.mem_iInter.mp hmem n
      exact le_rfl
    exact (not_lt_of_ge hle) hn
  have hlim : Tendsto (fun K : ℕ => μ (lhutSurvival r K)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := lhutSurvival r)
      (fun K => (measurableSet_lhutSurvival r K).nullMeasurableSet)
      (lhutSurvival_antitone r) ⟨0, measure_ne_top _ _⟩
    exact hz ▸ h
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hlim

/-- AHZ `Lhut0`(ii), assembled from three estimates. -/
theorem lhut0Spine {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun K : ℕ => limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x
        (lhutSpineEvent d L x K)).toReal) atTop) atTop (𝓝 0) := by
  obtain ⟨δ, C, hδ, hC, hmoment, hpoint⟩ :=
    exists_criticalDaryMarkedSiblingWeight_conditional_moment d hd
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  let a : ℝ := sharedShiftCriticalTilt d ^ 2 / 4
  let b : ℝ := δ * sharedShiftCriticalTilt d ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨Ca, hCa, hCaBound⟩ := exists_criticalDaryMarkedOccupation_bound d hd hx ha
  obtain ⟨Cb, hCb, hCbBound⟩ := exists_criticalDaryMarkedOccupation_bound d hd hx hb
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  let _ : IsProbabilityMeasure (criticalDaryPositiveMarkedFieldLaw d hd x) :=
    criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  let E : ℕ → ℝ := fun r =>
    Ca.toReal * Real.exp (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4) +
    (C * Cb).toReal * Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hEa := (tendsto_exp_neg_mul_nat_add_one ha).const_mul Ca.toReal
    have hEb := (tendsto_exp_neg_mul_nat_add_one hb).const_mul (C * Cb).toReal
    simp only [mul_zero] at hEa hEb
    have hEa' : Tendsto (fun r : ℕ => Ca.toReal *
        Real.exp (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) atTop (𝓝 0) := by
      convert hEa using 1
      ext r
      congr 2
      dsimp [a]
      ring
    have hEb' : Tendsto (fun r : ℕ => (C * Cb).toReal *
        Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) atTop (𝓝 0) := by
      convert hEb using 1
      ext r
      congr 2
      dsimp [b]
      ring
    simpa [E, add_zero] using hEa'.add hEb'
  have hevent (r K : ℕ) : ∀ᶠ L : ℝ in atTop,
      (criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K)).toReal ≤
        2 * ((Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
          (lhutSurvival ((r : ℝ) + 1) K)).toReal + E r := by
    have hr : 0 < (r : ℝ) + 1 := by positivity
    filter_upwards [eventually_gt_atTop x,
      eventually_measure_criticalDaryUpperSpineTime_gap_le d hd hx hr K, hCaBound, hCbBound]
      with L hxL hgap hLa hLb
    have hraw := spine_measure_le d hd (r := (r : ℝ) + 1) hx hxL K hδ
      (fun k A hA => hmoment hx k A hA)
      (fun m k => (hpoint L x m k).2)
    have hbound : criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K) ≤
        2 * (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
          (lhutSurvival ((r : ℝ) + 1) K) +
        (ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) * Ca +
          ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 *
            ((r : ℝ) + 1) / 4)) * (C * Cb)) := by
      calc
        _ ≤ criticalDaryPositiveMarkedFieldLaw d hd x (lhutGap ((r : ℝ) + 1) L x K) +
            (ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) *
              (∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
                ∂criticalDaryPositiveMarkedFieldLaw d hd x) +
            ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) *
              (C * ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
                ∂criticalDaryPositiveMarkedFieldLaw d hd x)) := hraw
        _ ≤ _ := by
          apply add_le_add
          · simpa [lhutGap, lhutSurvival] using hgap
          apply add_le_add
          · have he : ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
                ∂criticalDaryPositiveMarkedFieldLaw d hd x ≤ Ca := by
              simpa only [lhutCharge, a] using hLa
            have hm := mul_le_mul_of_nonneg_left he
              (show 0 ≤ ENNReal.ofReal (Real.exp
                (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4))
                from bot_le)
            exact hm
          · have he : ∫⁻ m, ∑' k, if k < criticalUpperSpineTime L x m then
                lhutCharge (δ * sharedShiftCriticalTilt d ^ 2 / 4) L x m k else 0
                ∂criticalDaryPositiveMarkedFieldLaw d hd x ≤ Cb := by
              simpa only [lhutCharge, b] using hLb
            have he' := mul_le_mul_of_nonneg_left he (show 0 ≤ C from bot_le)
            have hm := mul_le_mul_of_nonneg_left he'
              (show 0 ≤ ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 *
                ((r : ℝ) + 1) / 4)) from bot_le)
            exact hm
    have hfin : (2 * (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
          (lhutSurvival ((r : ℝ) + 1) K) +
        (ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 * ((r : ℝ) + 1) / 4)) * Ca +
          ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 *
            ((r : ℝ) + 1) / 4)) * (C * Cb))) ≠ ∞ := by
      finiteness
    have htr := ENNReal.toReal_mono hfin hbound
    have hS : 2 * (Measure.infinitePi fun _ : ℕ => criticalDaryStepLaw d hd)
        (lhutSurvival ((r : ℝ) + 1) K) ≠ ∞ := by finiteness
    have hA : ENNReal.ofReal (Real.exp (-sharedShiftCriticalTilt d ^ 2 *
        ((r : ℝ) + 1) / 4)) * Ca ≠ ∞ := by
      finiteness
    have hB : ENNReal.ofReal (Real.exp (-δ * sharedShiftCriticalTilt d ^ 2 *
        ((r : ℝ) + 1) / 4)) * (C * Cb) ≠ ∞ := by
      finiteness
    rw [ENNReal.toReal_add hS (ENNReal.add_ne_top.mpr ⟨hA, hB⟩),
      ENNReal.toReal_add hA hB] at htr
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofNat] at htr
    simpa [E, add_assoc, mul_comm] using htr
  have hF0 (K : ℕ) : 0 ≤ limsup (fun L : ℝ =>
      (criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K)).toReal) atTop := by
    have hb : IsBoundedUnder (· ≤ ·) atTop (fun L : ℝ =>
        (criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K)).toReal) := by
      refine ⟨1, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun L => by
        change (criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K)).toReal ≤ 1
        have hm : criticalDaryPositiveMarkedFieldLaw d hd x (lhutSpineEvent d L x K) ≤
            criticalDaryPositiveMarkedFieldLaw d hd x Set.univ := measure_mono (Set.subset_univ _)
        have ht := ENNReal.toReal_mono (measure_ne_top _ _) hm
        simpa using ht
    exact le_limsup_of_frequently_le (hu_le := hb)
      ((Eventually.of_forall fun L => ENNReal.toReal_nonneg).frequently)
  apply tendsto_of_uniform_limsup_error hF0
    (fun r => tendsto_darySurvival_toReal d hd ((r : ℝ) + 1)) hE
  intro r K
  refine Filter.limsup_le_of_le (hf := ?_) (hevent r K)
  refine ⟨0, ?_⟩
  intro a y
  rw [Filter.eventually_map] at y
  obtain ⟨L, hL⟩ := y.exists
  exact ENNReal.toReal_nonneg.trans hL

end BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite
