/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxExitFiniteness

/-!
# Finiteness of critical reverse-window data

Almost-sure finiteness under the stopped marked law and the assembled product law.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem binaryReverseExit_measurableSet_offSpineSibling (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalStoppedSpineData | criticalOffSpineSibling d kj} :=
  binarySpinal_measurableSet_offSpineSibling kj

private theorem present_take {T : Tree} {u : Address}
    (hu : Present T u) (k : ℕ) : Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      change Present T (j :: u.take k)
      rw [present_cons]
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem present_last {T : Tree} {u : Address} {j : ℕ}
    (hu : Present T (u ++ [j])) : 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil =>
    change Present T [j] at hu
    exact ⟨hu.1, hu.2.1⟩
  | cons i u ih => exact ih hu.2.2

private theorem spine_step {m : CriticalMarkedField}
    (hray : criticalIsMarkedRay m) (k : ℕ) :
    1 ≤ m.2 k ∧ m.2 k ≤ (m.1 (criticalSpineAddress m.2 k)).1 := by
  have hp := hray (k + 1)
  rw [criticalSpineAddress] at hp
  have hj := present_last hp
  have hprefix : Present (tree m.1) (criticalSpineAddress m.2 k) := by
    rw [← take_criticalSpineAddress m.2 (Nat.le_succ k)]
    exact present_take (hray (k + 1)) k
  have hv : (tree m.1).val (criticalSpineAddress m.2 k) =
      (m.1 (criticalSpineAddress m.2 k)).1 := prune_val_of_present hprefix
  rw [hv] at hj
  exact hj

private theorem stopped_spine_position (L x : ℝ) (m : CriticalMarkedField)
    (hray : criticalIsMarkedRay m) (k : ℕ)
    (hk : k ≤ criticalUpperSpineTime L x m) :
    criticalStoppedSpinePosition x (criticalStoppedSpineData L x m) k =
      criticalMarkedPosition x m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkk : k ≤ criticalUpperSpineTime L x m := by omega
    have hkt : k < criticalUpperSpineTime L x m := by omega
    have hj := spine_step hray k
    rw [criticalStoppedSpinePosition, ih hkk]
    simp only [criticalStoppedSpineData, hkt, ↓reduceIte]
    unfold criticalMarkedPosition
    rw [criticalSpineAddress_succ, binaryReverseExit_position_append_singleton]
    congr 1
    rw [restrictActive_displacement, ite_eq_left (by omega)]

private theorem stopped_sibling_position (L x : ℝ) (m : CriticalMarkedField)
    (hray : criticalIsMarkedRay m) (kj : ℕ × ℕ)
    (hkj : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    criticalStoppedSiblingPosition x (criticalStoppedSpineData L x m) kj =
      criticalOffSpineStart x m kj := by
  have hk : kj.1 < criticalUpperSpineTime L x m := hkj.1
  have hactive : 1 ≤ kj.2 ∧
      kj.2 ≤ (m.1 (criticalSpineAddress m.2 kj.1)).1 := by
    have hj := hkj.2.2.2
    simp only [criticalStoppedSpineData, hk, ↓reduceIte, restrictActive_count] at hj
    exact ⟨hkj.2.1, hj⟩
  unfold criticalStoppedSiblingPosition criticalOffSpineStart
  rw [stopped_spine_position L x m hray kj.1 hk.le,
    binaryReverseExit_position_append_singleton]
  simp only [criticalStoppedSpineData, hk, ↓reduceIte]
  rw [restrictActive_displacement, ite_eq_left (by omega)]
  rfl

private theorem offSpineSibling_encode (d : CriticalStoppedSpineData)
    (kj : ℕ × ℕ) :
    criticalReverseWindowOffSpineSibling (criticalEncodeStoppedSpineData d) kj ↔
      criticalOffSpineSibling d kj := by
  unfold criticalReverseWindowOffSpineSibling criticalOffSpineSibling
    criticalEncodeStoppedSpineData
  cases h : d.2.2 kj.1 <;>
    simp [h, criticalEncodeObservedReproduction]

private def expFiniteAt (L x : ℝ) (d : CriticalStoppedSpineData)
    (fields : (ℕ × ℕ) → ReproductionField) : Prop :=
  ∀ kj : ℕ × ℕ,
    criticalOffSpineSibling d kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          (criticalStoppedSiblingPosition x d kj) (fields kj)) ≠ ⊤

private theorem measurableSet_expFiniteAt (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    MeasurableSet {fields | expFiniteAt L x d fields} := by
  have hm (kj : ℕ × ℕ) : Measurable (fun fields : (ℕ × ℕ) → ReproductionField =>
      ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          (criticalStoppedSiblingPosition x d kj) (fields kj)) :=
    (measurable_nonkilled_integral L _ (by fun_prop)).comp
      (measurable_const.prodMk (measurable_pi_apply kj))
  have hset : {fields | expFiniteAt L x d fields} =
      ⋂ kj : ℕ × ℕ, {fields : (ℕ × ℕ) → ReproductionField |
    criticalOffSpineSibling d kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          (criticalStoppedSiblingPosition x d kj) (fields kj)) ≠ ⊤} := by
    ext fields
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, expFiniteAt]
  rw [hset]
  apply MeasurableSet.iInter
  intro kj
  by_cases hkj : criticalOffSpineSibling d kj
  · convert ((measurableSet_singleton (⊤ : ℝ≥0∞)).preimage (hm kj)).compl using 1
    ext fields
    simp [hkj]
  · convert MeasurableSet.univ
    ext fields
    simp [hkj]

private theorem ae_expFiniteAt_product (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    ∀ᵐ fields ∂criticalOffSpineProductLaw d, expFiniteAt L x d fields := by
  change ∀ᵐ fields ∂criticalOffSpineProductLaw d, ∀ kj : ℕ × ℕ,
    criticalOffSpineSibling d kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          (criticalStoppedSiblingPosition x d kj) (fields kj)) ≠ ⊤
  rw [ae_all_iff]
  intro kj
  by_cases hkj : criticalOffSpineSibling d kj
  · have hactive : criticalOffSpineSibling d kj :=
      hkj
    have hcoord : (criticalOffSpineProductLaw d).map (fun fields => fields kj) =
        fieldLaw sharedShiftCriticalBinaryLaw := by
      rw [criticalOffSpineProductLaw, Measure.infinitePi_map_eval, ite_eq_left hactive]
    have hbase := ae_nonkilledHighBarrier_exp_ne_top L
      (criticalStoppedSiblingPosition x d kj)
    have htarget : MeasurableSet {ω : ReproductionField |
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            (criticalStoppedSiblingPosition x d kj) ω) ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage
        ((measurable_nonkilled_integral L (fun y => Real.exp (criticalBinaryTilt * y))
          (by fun_prop)).comp (measurable_const.prodMk measurable_id))
    have hm : ∀ᵐ ω ∂(criticalOffSpineProductLaw d).map (fun fields => fields kj),
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            (criticalStoppedSiblingPosition x d kj) ω) ≠ ⊤ := by
      rw [hcoord]
      exact hbase
    filter_upwards [(ae_map_iff (measurable_pi_apply kj).aemeasurable htarget).mp hm]
      with fields hfields
    exact fun _ => hfields
  · filter_upwards with fields
    intro h
    exact (hkj h).elim

private def observationValue (r : CriticalObservedReproduction) : Reproduction :=
  match r with
  | Sum.inl value => value
  | Sum.inr () => (0, fun _ => 0)

private theorem measurable_observationValue : Measurable observationValue := by
  apply measurable_fun_sum
  · exact measurable_id
  · exact measurable_const

private theorem measurable_stoppedSpinePosition (x : ℝ) (k : ℕ) :
    Measurable (fun d : CriticalStoppedSpineData => criticalStoppedSpinePosition x d k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hobs : Measurable (fun d : CriticalStoppedSpineData => d.2.2 k) :=
      (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
    have hdir : Measurable (fun d : CriticalStoppedSpineData => d.2.1 k) :=
      (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    have hseq : Measurable (fun d : CriticalStoppedSpineData =>
        (observationValue (d.2.2 k)).2) :=
      measurable_snd.comp (measurable_observationValue.comp hobs)
    have heval : Measurable (fun d : CriticalStoppedSpineData =>
        (observationValue (d.2.2 k)).2 (d.2.1 k - 1)) := by
      have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
        measurable_from_prod_countable_left fun j => measurable_pi_apply j
      exact hdyn.comp (hseq.prodMk (hdir.sub measurable_const))
    have hmatch : (fun d : CriticalStoppedSpineData =>
        match d.2.2 k with
        | Sum.inl r => r.2 (d.2.1 k - 1)
        | Sum.inr () => 0) = fun d =>
          (observationValue (d.2.2 k)).2 (d.2.1 k - 1) := by
      funext d
      cases d.2.2 k <;> rfl
    rw [show (fun d : CriticalStoppedSpineData => criticalStoppedSpinePosition x d (k + 1)) =
      fun d => criticalStoppedSpinePosition x d k +
        (observationValue (d.2.2 k)).2 (d.2.1 k - 1) from by
      funext d
      rw [criticalStoppedSpinePosition]
      exact congrArg _ (congrFun hmatch d)]
    exact ih.add heval

private theorem measurable_stoppedSiblingPosition (x : ℝ) (kj : ℕ × ℕ) :
    Measurable (fun d : CriticalStoppedSpineData => criticalStoppedSiblingPosition x d kj) := by
  have hobs : Measurable (fun d : CriticalStoppedSpineData => d.2.2 kj.1) :=
    (measurable_pi_apply kj.1).comp (measurable_snd.comp measurable_snd)
  have hseq : Measurable (fun d : CriticalStoppedSpineData =>
      (observationValue (d.2.2 kj.1)).2) :=
    measurable_snd.comp (measurable_observationValue.comp hobs)
  have heval : Measurable (fun d : CriticalStoppedSpineData =>
      (observationValue (d.2.2 kj.1)).2 (kj.2 - 1)) := by
    have hdyn : Measurable (fun p : (ℕ → ℝ) × ℕ => p.1 p.2) :=
      measurable_from_prod_countable_left fun j => measurable_pi_apply j
    exact hdyn.comp (hseq.prodMk measurable_const)
  have hmatch : (fun d : CriticalStoppedSpineData =>
      match d.2.2 kj.1 with
      | Sum.inl r => r.2 (kj.2 - 1)
      | Sum.inr () => 0) = fun d =>
        (observationValue (d.2.2 kj.1)).2 (kj.2 - 1) := by
    funext d
    cases d.2.2 kj.1 <;> rfl
  rw [show (fun d : CriticalStoppedSpineData => criticalStoppedSiblingPosition x d kj) =
    fun d => criticalStoppedSpinePosition x d kj.1 +
      (observationValue (d.2.2 kj.1)).2 (kj.2 - 1) from by
    funext d
    rw [criticalStoppedSiblingPosition]
    exact congrArg _ (congrFun hmatch d)]
  exact (measurable_stoppedSpinePosition x kj.1).add heval

private theorem measurableSet_expFiniteAt_joint (L x : ℝ) :
    MeasurableSet {p : CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField) |
      expFiniteAt L x p.1 p.2} := by
  unfold expFiniteAt
  rw [show {p : CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField) |
      ∀ kj, criticalOffSpineSibling p.1 kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L (criticalStoppedSiblingPosition x p.1 kj)
            (p.2 kj)) ≠ ⊤} =
      ⋂ kj : ℕ × ℕ, {p | criticalOffSpineSibling p.1 kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L (criticalStoppedSiblingPosition x p.1 kj)
            (p.2 kj)) ≠ ⊤} by
    ext p
    simp]
  apply MeasurableSet.iInter
  intro kj
  have hsibling : MeasurableSet {p : CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField) |
      criticalOffSpineSibling p.1 kj} :=
    (binaryReverseExit_measurableSet_offSpineSibling kj).preimage measurable_fst
  have hfin : MeasurableSet {p : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) |
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj)) ≠ ⊤} :=
    (measurableSet_singleton ⊤).compl.preimage
      ((measurable_nonkilled_integral L _ (by fun_prop)).comp
        (((measurable_stoppedSiblingPosition x kj).comp measurable_fst).prodMk
          ((measurable_pi_apply kj).comp measurable_snd)))
  have himplication : {p : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) |
      criticalOffSpineSibling p.1 kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj)) ≠ ⊤} =
      {p | criticalOffSpineSibling p.1 kj}ᶜ ∪
        {p | (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj)) ≠ ⊤} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    tauto
  rw [himplication]
  exact hsibling.compl.union hfin

private theorem ae_expFiniteAt_attach (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    ∀ᵐ p ∂criticalOffSpineAttachLaw d, expFiniteAt L x p.1 p.2 := by
  rw [criticalOffSpineAttachLaw]
  exact (ae_map_iff (measurable_const.prodMk measurable_id).aemeasurable
    (measurableSet_expFiniteAt_joint L x)).mpr
      (ae_expFiniteAt_product L x d)

private theorem ae_expFiniteAt_bind (L x : ℝ) (m : Measure CriticalStoppedSpineData) :
    ∀ᵐ p ∂m.bind criticalOffSpineAttachLaw,
      expFiniteAt L x p.1 p.2 := by
  rw [ae_iff]
  change m.bind criticalOffSpineAttachLaw
    {p | expFiniteAt L x p.1 p.2}ᶜ = 0
  rw [Measure.bind_apply (measurableSet_expFiniteAt_joint L x).compl
    measurable_criticalOffSpineAttachLaw.aemeasurable]
  have hzero (d : CriticalStoppedSpineData) :
      criticalOffSpineAttachLaw d {p | expFiniteAt L x p.1 p.2}ᶜ = 0 :=
    (ae_iff).mp (ae_expFiniteAt_attach L x d)
  simp_rw [hzero]
  exact lintegral_zero
private theorem ae_expFiniteAt_marked {L B x : ℝ} (hx : 0 ≤ x) (hxL : x < B) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, ∀ kj : ℕ × ℕ,
      criticalOffSpineSibling (criticalStoppedSpineData B x m) kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            ((criticalReverseWindowData B x m).2.2 kj)
            ((criticalReverseWindowData B x m).2.1 kj)) ≠ ⊤ := by
  let Q := criticalPositiveMarkedFieldLaw x
  have hbind : ∀ᵐ p ∂(Q.map (criticalStoppedSpineData B x)).bind
      criticalOffSpineAttachLaw, expFiniteAt L x p.1 p.2 :=
    ae_expFiniteAt_bind L x (Q.map (criticalStoppedSpineData B x))
  rw [← criticalPositiveMarkedFieldLaw_offSpine_independence hx hxL] at hbind
  have hraw := ae_of_ae_map
    ((measurable_criticalStoppedSpineData B x).prodMk
      (measurable_criticalOffSpineFields B x)).aemeasurable hbind
  filter_upwards [hraw, ae_criticalPositiveMarkedRay hx] with m hm hray
  intro kj hkj
  have hstart := stopped_sibling_position B x m hray.1 kj hkj
  have hfin := hm kj hkj
  rw [hstart] at hfin
  exact hfin

private theorem ae_expFiniteAt_marked_any_start {L x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x, ∀ kj : ℕ × ℕ,
      criticalOffSpineSibling (criticalStoppedSpineData L x m) kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            (criticalOffSpineStart x m kj) (criticalOffSpineFields L x m kj)) ≠ ⊤ := by
  have hxL : x < max L x + 1 :=
    (le_max_right L x).trans_lt (lt_add_one _)
  filter_upwards [ae_expFiniteAt_marked (L := L) (B := max L x + 1)
    (x := x) hx hxL,
    ae_criticalPositiveMarkedFieldLaw_crossing hx hxL,
    ae_criticalPositiveMarkedRay hx] with m hm hcross hray
  intro kj hkj
  have hk : kj.1 < criticalUpperSpineTime L x m := hkj.1
  have hnonempty : {n : ℕ | max L x + 1 < criticalMarkedPosition x m n}.Nonempty := by
    obtain ⟨n, hn⟩ := hcross
    exact ⟨n, hn⟩
  have hmem := Nat.sInf_mem hnonempty
  have htime : criticalUpperSpineTime L x m ≤ criticalUpperSpineTime (max L x + 1) x m := by
    apply Nat.sInf_le
    exact (le_max_left L x).trans_lt ((lt_add_one _).trans hmem)
  have hk' : kj.1 < criticalUpperSpineTime (max L x + 1) x m := hk.trans_le htime
  have hactive : criticalOffSpineSibling (criticalStoppedSpineData (max L x + 1) x m) kj := by
    refine ⟨hk', ?_⟩
    have hrest := hkj.2
    simp only [criticalStoppedSpineData, hk, hk', ↓reduceIte] at hrest ⊢
    exact hrest
  have hfin := hm kj hactive
  have hfields : criticalOffSpineFields (max L x + 1) x m kj =
      criticalOffSpineFields L x m kj := by
    simp only [criticalOffSpineFields, hkj, hactive, ↓reduceIte]
  change (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
    ∂nonkilledHighBarrierOvershootMeasure L (criticalOffSpineStart x m kj)
      (criticalOffSpineFields (max L x + 1) x m kj)) ≠ ⊤ at hfin
  rw [hfields] at hfin
  exact hfin

private theorem finite_reverseWindowDataSibling_general (K : ℕ)
    (d : CriticalReverseWindowStoppedData) :
    {kj : ℕ × ℕ | criticalReverseWindowDataSibling K d kj}.Finite := by
  let N := ∑ k ∈ Finset.range d.1, (d.2.2 k).1.1
  have hfin : (Set.Iio d.1 ×ˢ Set.Iic N).Finite :=
    (Set.finite_Iio d.1).prod (Set.finite_Iic N)
  apply hfin.subset
  rintro ⟨k, j⟩ hkj
  have hk : k < d.1 := hkj.1.1
  have hj : j ≤ (d.2.2 k).1.1 := hkj.1.2.2.2.2
  have hkN : (d.2.2 k).1.1 ≤ N := by
    dsimp only [N]
    exact Finset.single_le_sum (f := fun k => (d.2.2 k).1.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  exact ⟨hk, hj.trans hkN⟩

private theorem tsum_reverseWindowDataSibling_ne_top_general (K : ℕ)
    (d : CriticalReverseWindowStoppedData) (a : ℕ × ℕ → ℝ≥0∞)
    (ha : ∀ kj, criticalReverseWindowDataSibling K d kj → a kj ≠ ⊤) :
    (∑' kj : ℕ × ℕ,
      if criticalReverseWindowDataSibling K d kj then a kj else 0) ≠ ⊤ := by
  let s := (finite_reverseWindowDataSibling_general K d).toFinset
  rw [tsum_eq_sum (s := s)]
  · apply ENNReal.sum_ne_top.mpr
    intro kj hkj
    have hd : criticalReverseWindowDataSibling K d kj := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hkj
    rw [ite_eq_left hd]
    exact ha kj hd
  · intro kj hkj
    have hnot : ¬criticalReverseWindowDataSibling K d kj := by
      simpa only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hkj
    exact ite_eq_right hnot

private theorem firstStrictAbove_eq_upperSpineTime_of_cross {L x : ℝ}
    (m : CriticalMarkedField) (hcross : ∃ n, L < criticalMarkedPosition x m n) :
    firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
  have hex : ∃ j, 0 ≤ j ∧ criticalMarkedPath x m j ∈ Set.Ioi L :=
    ⟨hcross.choose, Nat.zero_le _, hcross.choose_spec⟩
  change MeasureTheory.hittingAfter (fun j (_ : Unit) => criticalMarkedPath x m j)
    (Set.Ioi L) 0 () = ((criticalUpperSpineTime L x m : ℕ) : WithTop ℕ)
  rw [MeasureTheory.hittingAfter]
  split_ifs with h
  · congr 1
    unfold criticalUpperSpineTime
    congr 1
    ext j
    simp only [Nat.zero_le, true_and, criticalMarkedPath, Set.mem_Ioi]
  · exact (h hex).elim

private theorem reverseObservation_nonneg_of_cross {L x : ℝ}
    (m : CriticalMarkedField) (hcross : ∃ n, L < criticalMarkedPosition x m n) :
    0 < (markedStrictAboveReverseExit L x 0 m).1 ∧
      ∀ K : ℕ, ∀ j, 0 ≤ (markedStrictAboveReverseExit L x K m).2 j := by
  have hhit := firstStrictAbove_eq_upperSpineTime_of_cross m hcross
  have hmem : L < criticalMarkedPosition x m (criticalUpperSpineTime L x m) := by
    exact Nat.sInf_mem (Set.nonempty_def.mpr hcross)
  constructor
  · change 0 < pathStrictAboveOvershoot L (criticalMarkedPath x m)
    unfold pathStrictAboveOvershoot
    rw [hhit]
    simpa only [ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast, sub_pos,
      criticalMarkedPath] using hmem
  · intro K j
    change 0 ≤ pathReversedStrictAboveIncrements L K (criticalMarkedPath x m) j
    unfold pathReversedStrictAboveIncrements
    by_cases hj : j.val + 1 ≤ criticalUpperSpineTime L x m
    · simp only [hhit, ENat.natCast_ne_top, ENat.toNat_natCast, hj, ↓reduceIte]
      apply sub_nonneg.mpr
      have he : criticalMarkedPath x m
          (criticalUpperSpineTime L x m - (j.val + 1)) ≤ L := by
        apply not_lt.mp
        exact Nat.notMem_of_lt_sInf
          (s := {n : ℕ | L < criticalMarkedPosition x m n}) (by
            change criticalUpperSpineTime L x m - (j.val + 1) <
              criticalUpperSpineTime L x m
            omega)
      exact he.trans hmem.le
    · simp [hhit, hj]

private theorem ae_reverseWindowAssemble_exp (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (marks : Measure (Fin K → Reproduction × ℕ)) :
    ∀ᵐ p ∂marks.prod
      (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw),
      ∀ kj : ℕ × ℕ,
        criticalReverseWindowDataSibling K
          (criticalReverseWindowAssemble L K z p.1 p.2).1 kj →
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            ((criticalReverseWindowAssemble L K z p.1 p.2).2.2 kj)
            ((criticalReverseWindowAssemble L K z p.1 p.2).2.1 kj)) ≠ ⊤ := by
  classical
  let meas := marks
  let field := Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw
  have hm (kj : ℕ × ℕ) : Measurable (fun p : (Fin K → Reproduction × ℕ) ×
      ((ℕ × ℕ) → ReproductionField) =>
      ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.2 kj)
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.1 kj)) := by
    exact (measurable_nonkilled_integral_window L
      (fun y => Real.exp (criticalBinaryTilt * y)) (by fun_prop) kj).comp
        (measurable_criticalReverseWindowAssemble L K z)
  have hset (kj : ℕ × ℕ) : MeasurableSet {p : (Fin K → Reproduction × ℕ) ×
      ((ℕ × ℕ) → ReproductionField) |
      criticalReverseWindowDataSibling K
        (criticalReverseWindowAssemble L K z p.1 p.2).1 kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.2 kj)
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.1 kj)) ≠ ⊤} := by
    have ha := (binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage
      (measurable_fst.comp (measurable_criticalReverseWindowAssemble L K z))
    have ht := (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage (hm kj)
    have hu := ha.compl.union ht.compl
    convert hu using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    tauto
  let good : ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) → Prop :=
    fun p => ∀kj : ℕ × ℕ,
      criticalReverseWindowDataSibling K
        (criticalReverseWindowAssemble L K z p.1 p.2).1 kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.2 kj)
          ((criticalReverseWindowAssemble L K z p.1 p.2).2.1 kj)) ≠ ⊤
  have hAll : MeasurableSet {p | good p} := by
    convert MeasurableSet.iInter hset using 1
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, good]
  change ∀ᵐ p ∂meas.prod field, good p
  simpa only [good] using
    (MeasureTheory.Measure.ae_prod_iff_ae_ae (μ := meas) (ν := field)
      (p := good) hAll).2 (by
  refine Eventually.of_forall fun litters => ?_
  dsimp only [good]
  apply ae_all_iff.2
  intro kj
  by_cases ha : criticalReverseWindowDataSibling K
      (criticalReverseWindowAssemble L K z litters
        (fun _ => criticalEmptyField)).1 kj
  · have hmeasure := ae_nonkilledHighBarrier_exp_ne_top L
      ((criticalReverseWindowAssemble L K z litters
        (fun _ => criticalEmptyField)).2.2 kj)
    have hmap : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => fields kj) :=
      measurable_pi_apply kj
    have htarget : MeasurableSet {ω : ReproductionField |
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            ((criticalReverseWindowAssemble L K z litters
              (fun _ => criticalEmptyField)).2.2 kj) ω) ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage
        ((measurable_nonkilled_integral L (fun y => Real.exp (criticalBinaryTilt * y))
          (by fun_prop)).comp (measurable_const.prodMk measurable_id))
    have hm : ∀ᵐ ω ∂(Measure.infinitePi
        (fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)).map
        (fun fields => fields kj),
        (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
          ∂nonkilledHighBarrierOvershootMeasure L
            ((criticalReverseWindowAssemble L K z litters
              (fun _ => criticalEmptyField)).2.2 kj) ω) ≠ ⊤ := by
      rw [Measure.infinitePi_map_eval
        (fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw) kj]
      exact hmeasure
    filter_upwards [(ae_map_iff hmap.aemeasurable htarget).mp hm] with fields hfields
    intro hactive
    have hfield :
        (criticalReverseWindowAssemble L K z litters fields).2.1 kj = fields kj :=
      ite_eq_left hactive
    change (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
      ∂nonkilledHighBarrierOvershootMeasure L
        ((criticalReverseWindowAssemble L K z litters
          (fun _ => criticalEmptyField)).2.2 kj)
        ((criticalReverseWindowAssemble L K z litters fields).2.1 kj)) ≠ ⊤
    rw [hfield]
    exact hfields
  · filter_upwards with fields
    exact fun hactive => (ha hactive).elim)


private theorem binaryReverseExit_dataOK_of_sibling_finite (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ y, |f y| ≤ C)
    (z : ℝ × (Fin K → ℝ)) (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) (w : CriticalReverseWindowData)
    (hp : ∀ kj, criticalReverseWindowDataSibling K w.1 kj →
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)) ≠ ⊤) :
    criticalReverseWindowDataOK κ L K f z w ∧
        criticalReverseWindowCorrectionMass L K z w ≠ ⊤ := by
  classical
  have hden : criticalReverseWindowDenominatorMass L K z w ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      tsum_reverseWindowDataSibling_ne_top_general K w.1 _ hp⟩
  have hnum : criticalReverseWindowNumeratorMass κ L K f z w ≠ ⊤ := by
    cases κ with
    | none =>
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          tsum_reverseWindowDataSibling_ne_top_general K w.1 _ fun kj hkj =>
            ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp kj hkj))
              (lintegral_nonkilled_le_exp_mul L _ _ f hf C hC)⟩
    | some c =>
        apply ENNReal.add_ne_top.mpr
        constructor
        · change (if criticalReverseWindowRootGood c K z w.1
            then ENNReal.ofReal (f z.1) else 0) ≠ ⊤
          by_cases hg : criticalReverseWindowRootGood c K z w.1
          · rw [ite_eq_left hg]
            exact ENNReal.ofReal_ne_top
          · rw [ite_eq_right hg]
            exact ENNReal.zero_ne_top
        · apply tsum_reverseWindowDataSibling_ne_top_general K w.1
          intro kj hkj
          change (if criticalReverseWindowSiblingGood c K z w.1 kj then
            ∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierGoodOvershootMeasure
              c L (w.2.2 kj) (w.2.1 kj)
          else 0) ≠ ⊤
          by_cases hg : criticalReverseWindowSiblingGood c K z w.1 kj
          · rw [ite_eq_left hg]
            exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp kj hkj))
              (lintegral_nonkilledGood_le_exp_mul c L _ _ f hf C hC)
          · rw [ite_eq_right hg]
            exact ENNReal.zero_ne_top
  have hcorr : criticalReverseWindowCorrectionMass L K z w ≠ ⊤ := by
    apply ENNReal.add_ne_top.mpr
    refine ⟨ENNReal.ofReal_ne_top, ?_⟩
    apply tsum_reverseWindowDataSibling_ne_top_general K w.1
    intro kj hkj
    exact (binaryReverseExit_nonkilled_correction_le criticalBinaryTilt L _ _
      (sharedShiftCriticalTilt_pos (by norm_num)) (hp kj hkj)).1
  exact ⟨⟨hL, hz.1, hz.2, hnum, hden⟩, hcorr⟩

private theorem ae_criticalReverseWindowDataOK_direct {x : ℝ} (hx : 0 ≤ x)
    {L : ℝ} (hL : 0 < L) (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ m ∂criticalPositiveMarkedFieldLaw x,
      criticalReverseWindowDataOK (some 1) L K f
        (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ∧
      criticalReverseWindowCorrectionMass L K
        (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ≠ ⊤ := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_one _)
  filter_upwards [ae_expFiniteAt_marked_any_start hx,
    ae_criticalPositiveMarkedFieldLaw_crossing hx hxB] with m hfinite hcrossB
  let z := markedStrictAboveReverseExit L x K m
  let w := criticalReverseWindowData L x m
  have hcross : ∃ n, L < criticalMarkedPosition x m n := by
    obtain ⟨n, hn⟩ := hcrossB
    exact ⟨n, (le_max_left L x).trans_lt ((lt_add_one _).trans hn)⟩
  have hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j := by
    have hz0 := reverseObservation_nonneg_of_cross m hcross
    exact ⟨by simpa only [markedStrictAboveReverseExit, pathStrictAboveReverseExit,
      z] using hz0.1, fun j => by simpa only [z, markedStrictAboveReverseExit,
        pathStrictAboveReverseExit] using hz0.2 K j⟩
  have hp (kj : ℕ × ℕ) (hkj : criticalReverseWindowDataSibling K w.1 kj) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L (w.2.2 kj) (w.2.1 kj)) ≠ ⊤ := by
    apply hfinite kj
    exact (offSpineSibling_encode (criticalStoppedSpineData L x m) kj).mp hkj.1
  obtain ⟨C, hC⟩ := hfb
  exact binaryReverseExit_dataOK_of_sibling_finite (some 1) L hL K f hf C hC z hz w hp

private theorem binaryReverseExit_ae_dataOK_product (κ : Option ℝ) (L : ℝ) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f)
    (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) (z : ℝ × (Fin K → ℝ))
    (hz : 0 < z.1 ∧ ∀ j, 0 ≤ z.2 j) :
    ∀ᵐ w ∂criticalReverseWindowSiblingMarkMeasure L K z,
      criticalReverseWindowDataOK κ L K f z w ∧
        criticalReverseWindowCorrectionMass L K z w ≠ ⊤ := by
  let marks := Measure.infinitePi fun i : Fin K =>
    criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)
  have hp := ae_reverseWindowAssemble_exp L K z marks
  have hsection : Measurable (fun w : CriticalReverseWindowData => (z, w)) :=
    measurable_const.prodMk measurable_id
  have htarget : MeasurableSet {w : CriticalReverseWindowData |
      criticalReverseWindowDataOK κ L K f z w ∧
        criticalReverseWindowCorrectionMass L K z w ≠ ⊤} :=
    ((binaryReverseExit_measurableSet_dataOK κ L K f hf).preimage hsection).inter
      ((measurableSet_singleton ⊤).compl.preimage
        ((binaryReverseExit_measurable_correctionMass L K).comp hsection))
  rw [criticalReverseWindowSiblingMarkMeasure, ae_map_iff
    (measurable_criticalReverseWindowAssemble L K z).aemeasurable htarget]
  obtain ⟨C, hC⟩ := hfb
  filter_upwards [hp] with p hp
  exact binaryReverseExit_dataOK_of_sibling_finite κ L hL K f hf C hC z hz _ hp

end BGW.BranchingRandomWalk
