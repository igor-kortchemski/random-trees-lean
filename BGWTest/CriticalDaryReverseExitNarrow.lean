/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Notation
import BGW.BranchingRandomWalk.CriticalDaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals
import Mathlib.Probability.Kernel.CompProdEqIff

/-!
# Narrow consumer for critical d-ary reverse exits

Checks arbitrary-start observation-level binary recoveries, including selected increments and
retained conditional kernels through ordinary public defining equations.
-/

noncomputable section

local instance : MeasurableSpace (List ℕ) := ⊤

open BGW.BranchingRandomWalk BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow

private theorem hd2 : 2 ≤ 2 := le_refl 2

example (hd : 2 ≤ 2) (x : ℝ) :
    (criticalDaryPositiveMarkedFieldLaw 2 hd x).map criticalMarkedObservation =
      (criticalPositiveMarkedFieldLaw x).map criticalMarkedObservation :=
  criticalDaryPositiveMarkedFieldLaw_two_map_observation hd x

example (hd : 2 ≤ 2) (x : ℝ) :
    (criticalDaryMarkedTiltedFieldLaw 2 hd x).map criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw x).map criticalMarkedObservation :=
  criticalDaryMarkedTiltedFieldLaw_two_map_observation hd x


/-- The root displacement and active marked litter read from the marked observation. -/
private def observedRoot
    (o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)) :
    ℝ × (Reproduction × ℕ) :=
  let r : Reproduction := Sum.elim id (fun _ => (0, fun _ => 0)) (o.1 1 [])
  (r.2 (o.2 0 - 1), (r, o.2 0))

private theorem measurable_observedRoot : Measurable observedRoot := by
  have hr : Measurable
      (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) =>
      (Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction)) (o.1 1 []) : Reproduction)) :=
    (Measurable.sumElim measurable_id measurable_const).comp
      ((measurable_pi_apply []).comp ((measurable_pi_apply 1).comp measurable_fst))
  have hj : Measurable
      (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) =>
      o.2 0) := (measurable_pi_apply 0).comp measurable_snd
  have heval : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
    measurable_from_prod_countable_left fun j : ℕ =>
      ((measurable_pi_apply (j - 1)).comp measurable_snd :
        Measurable (fun r : Reproduction => r.2 (j - 1)))
  exact (heval.comp (hr.prodMk hj)).prodMk (hr.prodMk hj)

private theorem observedRoot_eq (m : CriticalMarkedField) (hm : criticalIsMarkedRay m) :
    observedRoot (criticalMarkedObservation m) =
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m) := by
  have hroot : criticalGenerationRestriction 1 m.1 [] = Sum.inl (restrictActive (m.1 [])) := by
    unfold criticalGenerationRestriction
    rw [ite_eq_left ⟨present_nil _, by simp⟩]
  have h1 : Present (tree m.1) [m.2 0] := by simpa [criticalSpineAddress] using hm 1
  have hj : 1 ≤ m.2 0 ∧ m.2 0 ≤ (m.1 []).1 := by simpa [Present, degree_tree] using h1
  apply Prod.ext
  · change (Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction))
      (criticalGenerationRestriction 1 m.1 [])).2 (m.2 0 - 1) = criticalMarkedPosition 0 m 1
    rw [hroot]
    change (restrictActive (m.1 [])).2 (m.2 0 - 1) = position 0 m.1 (criticalSpineAddress m.2 1)
    rw [restrictActive_displacement, ite_eq_left (by omega)]
    simp [criticalSpineAddress, position_cons, position_nil]
  · change ((Sum.elim id (fun _ => ((0, fun _ => 0) : Reproduction))
      (criticalGenerationRestriction 1 m.1 [])), m.2 0) = (restrictActive (m.1 []), m.2 0)
    rw [hroot]
    rfl

private theorem rootJoint_of_observation {Q P : Measure CriticalMarkedField}
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation)
    (hQ : ∀ᵐ m ∂Q, criticalIsMarkedRay m) (hP : ∀ᵐ m ∂P, criticalIsMarkedRay m) :
    Q.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      P.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) := by
  have hfac (M : Measure CriticalMarkedField) (hM : ∀ᵐ m ∂M, criticalIsMarkedRay m) :
      M.map (fun m => (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
        (M.map criticalMarkedObservation).map observedRoot := by
    rw [Measure.map_map measurable_observedRoot measurable_criticalMarkedObservation]
    exact Measure.map_congr (hM.mono fun m hm => (observedRoot_eq m hm).symm)
  rw [hfac Q hQ, hfac P hP, hobs]

private theorem stepLaw_two (hd : 2 ≤ 2) : criticalDaryStepLaw 2 hd = criticalBinaryStepLaw := by
  norm_num [criticalDaryStepLaw, criticalBinaryStepLaw, sharedShiftCriticalDaryLaw_two]

/-- The two selected-increment representatives agree almost everywhere under their common step
law, by their one-step joint-law characterizations. -/
private theorem ae_selectedIncrementSiblingKernel_two (hd : 2 ≤ 2) :
    selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
        (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
      =ᵐ[criticalDaryStepLaw 2 hd] criticalSelectedIncrementSiblingKernel := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 2 hd) := criticalDaryStepLaw_probability 2 hd
  let _ := selectedIncrementSiblingKernel_isMarkov (sharedShiftCriticalDaryLaw 2 hd)
    (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let _ := criticalDaryMarkedTiltedFieldLaw_probability 2 hd 0
  let _ := criticalMarkedTiltedFieldLaw_probability 0
  have hobs : (tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq 0).map
        criticalMarkedObservation =
      (criticalMarkedTiltedFieldLaw 0).map criticalMarkedObservation := by
    rw [← criticalDaryMarkedTiltedFieldLaw_two_map_observation hd 0,
      criticalDaryMarkedTiltedFieldLaw_eq]
    norm_num
  have hjoint := rootJoint_of_observation hobs
    (ae_tiltedMarkedRay _ _ (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq 0)
    (ae_criticalIsMarkedRay_tilted 0)
  rw [selectedIncrementSiblingKernel_jointLaw, criticalSelectedIncrementSiblingKernel_jointLaw,
    ← stepLaw_two hd] at hjoint
  have hpair (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ] :
      (criticalDaryStepLaw 2 hd).bind (fun z => (κ z).map (fun mark => (z, mark))) =
        criticalDaryStepLaw 2 hd ⊗ₘ κ := by
    ext E hE
    have hrow : AEMeasurable (fun z => (κ z).map (fun mark => (z, mark)))
        (criticalDaryStepLaw 2 hd) := by
      apply Measurable.aemeasurable
      apply Measure.measurable_of_measurable_coe _ fun F hF => ?_
      simp_rw [Measure.map_apply measurable_prodMk_left hF]
      exact Kernel.measurable_kernel_prodMk_left hF
    rw [Measure.bind_apply hE hrow, Measure.compProd_apply hE]
    exact lintegral_congr fun z => Measure.map_apply measurable_prodMk_left hE
  change (criticalDaryStepLaw 2 hd).bind _ = (criticalDaryStepLaw 2 hd).bind _ at hjoint
  rw [hpair, hpair] at hjoint
  exact Kernel.ae_eq_of_compProd_eq hjoint

example (hd : 2 ≤ 2) :
    selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
        (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
      =ᵐ[criticalDaryStepLaw 2 hd] criticalSelectedIncrementSiblingKernel :=
  ae_selectedIncrementSiblingKernel_two hd


/-! ### Common restricted observation law and transport of the selected representatives -/

private def observedValue (r : CriticalObservedReproduction) : Reproduction :=
  Sum.elim id (fun _ => (0, fun _ => 0)) r

private theorem measurable_observedValue : Measurable observedValue :=
  Measurable.sumElim measurable_id measurable_const

private def observedSpinePosition (x : ℝ)
    (o : ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)) : ℕ → ℝ
  | 0 => x
  | n + 1 => observedSpinePosition x o n +
      (observedValue (o.1 (n + 1) (criticalSpineAddress o.2 n))).2 (o.2 n - 1)

private theorem measurable_spineAddress (n : ℕ) :
    Measurable (fun s : ℕ → ℕ => criticalSpineAddress s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      exact happ.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_id))

private theorem measurable_observedSpinePosition (x : ℝ) :
    Measurable (observedSpinePosition x) := by
  apply Measurable.of_eval
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have haddr : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) ×
          (ℕ → ℕ) => (o.1 (n + 1), criticalSpineAddress o.2 n)) :=
        ((measurable_pi_apply (n + 1)).comp measurable_fst).prodMk
          ((measurable_spineAddress n).comp measurable_snd)
      have hobs : Measurable (fun p : (Address → CriticalObservedReproduction) × Address =>
          observedValue (p.1 p.2)) :=
        measurable_from_prod_countable_left fun u =>
          measurable_observedValue.comp (measurable_pi_apply u)
      have hr : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) ×
          (ℕ → ℕ) => observedValue (o.1 (n + 1)
            (criticalSpineAddress o.2 n))) := hobs.comp haddr
      have hj : Measurable (fun o : ((n : ℕ) → Address → CriticalObservedReproduction) ×
          (ℕ → ℕ) => o.2 n) := (measurable_pi_apply n).comp measurable_snd
      have heval : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
        measurable_from_prod_countable_left fun j : ℕ =>
          ((measurable_pi_apply (j - 1)).comp measurable_snd :
            Measurable (fun r : Reproduction => r.2 (j - 1)))
      exact ih.add (heval.comp (hr.prodMk hj))

private theorem position_append (x : ℝ) (ω : ReproductionField) (v u : Address) :
    position x ω (v ++ u) = position (position x ω v) (criticalDescendantField ω v) u := by
  induction v generalizing x ω with
  | nil => rfl
  | cons j v ih =>
      simp only [List.cons_append, position_cons, criticalDescendantField_cons]
      exact ih _ _

private theorem position_append_singleton (x : ℝ) (ω : ReproductionField) (v : Address)
    (j : ℕ) :
    position x ω (v ++ [j]) = position x ω v + (ω v).2 (j - 1) := by
  rw [position_append]
  simp [position_cons, position_nil, criticalDescendantField_apply]

private theorem child_bounds_of_present_append {ω : ReproductionField}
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

private theorem observedSpinePosition_eq (x : ℝ) (m : CriticalMarkedField)
    (hm : criticalIsMarkedRay m) :
    observedSpinePosition x (criticalMarkedObservation m) =
      fun n => criticalMarkedPosition x m n := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hp : Present (tree m.1) (criticalSpineAddress m.2 n) := hm n
      have hobs : criticalGenerationRestriction (n + 1) m.1 (criticalSpineAddress m.2 n) =
          Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 n))) := by
        unfold criticalGenerationRestriction
        rw [ite_eq_left ⟨hp, by simp⟩]
      have hb : 1 ≤ m.2 n ∧ m.2 n - 1 < (m.1 (criticalSpineAddress m.2 n)).1 :=
        child_bounds_of_present_append (by simpa using hm (n + 1))
      rw [observedSpinePosition, ih, show criticalMarkedPosition x m (n + 1) =
          criticalMarkedPosition x m n + (m.1 (criticalSpineAddress m.2 n)).2 (m.2 n - 1) by
        unfold criticalMarkedPosition
        rw [criticalSpineAddress_succ, position_append_singleton]]
      change _ + (observedValue (criticalGenerationRestriction (n + 1) m.1
        (criticalSpineAddress m.2 n))).2 (m.2 n - 1) = _
      rw [hobs]
      simp only [observedValue, Sum.elim_inl, id_eq]
      rw [restrictActive_displacement, ite_eq_left hb.2]

private theorem map_positions_of_observation (x : ℝ) (Q P : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, criticalIsMarkedRay m) (hP : ∀ᵐ m ∂P, criticalIsMarkedRay m)
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation) :
    Q.map (fun m n => criticalMarkedPosition x m n) =
      P.map (fun m n => criticalMarkedPosition x m n) := by
  have hfac (M : Measure CriticalMarkedField) (hM : ∀ᵐ m ∂M, criticalIsMarkedRay m) :
      M.map (fun m n => criticalMarkedPosition x m n) =
        (M.map criticalMarkedObservation).map (observedSpinePosition x) := by
    rw [Measure.map_map (measurable_observedSpinePosition x) measurable_criticalMarkedObservation]
    exact Measure.map_congr (hM.mono fun m hm => (observedSpinePosition_eq x m hm).symm)
  rw [hfac Q hQ, hfac P hP, hobs]

private theorem map_increments_two (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x) :
    (criticalDaryPositiveMarkedFieldLaw 2 hd x).map (criticalMarkedIncrements x) =
      (criticalPositiveMarkedFieldLaw x).map (criticalMarkedIncrements x) := by
  have hpos := map_positions_of_observation x (criticalDaryPositiveMarkedFieldLaw 2 hd x)
    (criticalPositiveMarkedFieldLaw x)
    ((by
      rw [criticalDaryPositiveMarkedFieldLaw_eq]
      exact (ae_positiveMarkedRay (sharedShiftCriticalDaryLaw 2 hd)
        (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
        (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0)
        (criticalDary_laplaceLaw_killedHarmonic 2 hd) hx).mono fun _ hm => hm.1))
    ((ae_criticalPositiveMarkedRay hx).mono fun _ hm => hm.1)
    (criticalDaryPositiveMarkedFieldLaw_two_map_observation hd x)
  let d : (ℕ → ℝ) → (ℕ → ℝ) := fun s n => s (n + 1) - s n
  have hdmeas : Measurable d := Measurable.of_eval fun n =>
    (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  have hpmeas : Measurable (fun (m : CriticalMarkedField) (n : ℕ) =>
      criticalMarkedPosition x m n) :=
    Measurable.of_eval fun n => LhutTransform.measurable_markedPosition x n
  have hcomp : d ∘ (fun (m : CriticalMarkedField) (n : ℕ) => criticalMarkedPosition x m n) =
      criticalMarkedIncrements x := rfl
  calc
    _ = ((criticalDaryPositiveMarkedFieldLaw 2 hd x).map
        (fun m n => criticalMarkedPosition x m n)).map d := by
      rw [Measure.map_map hdmeas hpmeas, hcomp]
    _ = ((criticalPositiveMarkedFieldLaw x).map
        (fun m n => criticalMarkedPosition x m n)).map d := by rw [hpos]
    _ = _ := by rw [Measure.map_map hdmeas hpmeas, hcomp]

private theorem restrictedObservationLaw_two (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x)
    (L : ℝ) (K : ℕ) :
    ((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
        (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K) =
      ((criticalPositiveMarkedFieldLaw x).restrict
        (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K) := by
  let inc := criticalMarkedIncrements x
  have hinc : Measurable inc := Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition x (n + 1)).sub
      (LhutTransform.measurable_markedPosition x n)
  have hpre : markedStrictAboveHistoryEvent L x K =
      inc ⁻¹' strictAboveHistoryEvent L x K := by
    ext m
    rw [mem_markedStrictAboveHistoryEvent, strictAboveHistoryEvent_eq, Set.mem_preimage]
    dsimp only [inc]
    simp only [Set.mem_ofPred_eq]
    rw [walkPositions_criticalMarkedIncrements]
  have hfac (μ : Measure CriticalMarkedField) :
      (μ.restrict (markedStrictAboveHistoryEvent L x K)).map
          (markedStrictAboveReverseExit L x K) =
        ((μ.map inc).restrict (strictAboveHistoryEvent L x K)).map
          (strictAboveReverseExit L x K) := by
    rw [Measure.restrict_map hinc (measurableSet_strictAboveHistoryEvent L x K),
      ← hpre, Measure.map_map (measurable_strictAboveReverseExit L x K) hinc]
    congr 1
    funext m
    exact markedStrictAboveReverseExit_eq_strictAboveReverseExit L x K m
  rw [hfac, hfac, map_increments_two hd hx]

private theorem ae_walkTransform_notMem {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} {Q : Measure (ℕ → ℝ)} {x : ℝ}
    (hQ : IsPositiveWalkTransform μ h Q x) {A : Set ℝ} (hA : MeasurableSet A)
    (hμA : μ A = 0) : ∀ᵐ ξ ∂Q, ∀ j : ℕ, ξ j ∉ A := by
  classical
  let _ : IsProbabilityMeasure Q := hQ.1
  rw [ae_all_iff]
  intro j
  let jj : Fin (j + 1) := ⟨j, Nat.lt_succ_self j⟩
  let g : (Fin (j + 1 + 1) → ℝ) → ℝ := fun p =>
    if p jj.succ - p jj.castSucc ∈ A then 1 else 0
  have hg : Measurable g := measurable_const.ite
    (hA.preimage ((measurable_pi_apply _).sub (measurable_pi_apply _))) measurable_const
  have hgb : ∃ C : ℝ, ∀ p, |g p| ≤ C :=
    ⟨1, fun p => by dsimp [g]; split_ifs <;> simp⟩
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hPmap : ∀ᵐ z ∂P.map (fun ξ : ℕ → ℝ => ξ j), z ∉ A := by
    rw [Measure.infinitePi_map_eval]
    exact measure_eq_zero_iff_ae_notMem.mp hμA
  have hP : ∀ᵐ ξ ∂P, ξ j ∉ A :=
    (ae_map_iff (μ := P) (measurable_pi_apply j).aemeasurable hA.compl).mp hPmap
  have hzero :
      (∫ ξ, (if ∀ k ≤ j + 1, 0 ≤ walkPositions x ξ k then
          h (walkPositions x ξ (j + 1)) else 0) *
        g (fun i => walkPositions x ξ i.val) ∂P) = 0 := by
    calc
      _ = ∫ _ξ, (0 : ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [hP] with ξ hξ
        have hg0 : g (fun i => walkPositions x ξ i.val) = 0 := by
          simp [g, jj, walkPositions_succ, hξ]
        rw [hg0, mul_zero]
      _ = 0 := integral_zero _ _
  have hint := hQ.2 (j + 1) g hg hgb
  rw [hzero, zero_div] at hint
  let Aj := {ξ : ℕ → ℝ | ξ j ∈ A}
  have hAj : MeasurableSet Aj := hA.preimage (measurable_pi_apply j)
  have hI : (fun ξ => g (fun i => walkPositions x ξ i.val)) =
      Aj.indicator (1 : (ℕ → ℝ) → ℝ) := by
    funext ξ
    by_cases hξ : ξ j ∈ A <;>
      simp [g, hξ, Aj, jj, walkPositions_succ]
  rw [hI, integral_indicator_one hAj, measureReal_def] at hint
  have hQA : Q Aj = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hint).resolve_right (measure_ne_top _ _)
  exact measure_eq_zero_iff_ae_notMem.mp hQA


private def selectedBadSet (hd : 2 ≤ 2) : Set ℝ :=
  toMeasurable (criticalDaryStepLaw 2 hd) {z |
    ¬selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq z =
        criticalSelectedIncrementSiblingKernel z}

private theorem measurableSet_selectedBadSet (hd : 2 ≤ 2) : MeasurableSet (selectedBadSet hd) :=
  measurableSet_toMeasurable _ _

private theorem measure_selectedBadSet (hd : 2 ≤ 2) :
    criticalDaryStepLaw 2 hd (selectedBadSet hd) = 0 := by
  rw [selectedBadSet, measure_toMeasurable, ← ae_iff]
  exact ae_selectedIncrementSiblingKernel_two hd

private theorem selectedKernel_eq_of_notMem_badSet (hd : 2 ≤ 2) {z : ℝ}
    (hz : z ∉ selectedBadSet hd) :
    selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq z =
        criticalSelectedIncrementSiblingKernel z := by
  by_contra hne
  exact hz (subset_toMeasurable _ _ hne)

private theorem ae_all_selectedCoordinates_avoidBadSet (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 2 hd x, ∀ j : ℕ,
      criticalMarkedIncrements x m j ∉ selectedBadSet hd := by
  let _ : IsProbabilityMeasure (criticalDaryStepLaw 2 hd) := criticalDaryStepLaw_probability 2 hd
  let Q := (criticalDaryPositiveMarkedFieldLaw 2 hd x).map (criticalMarkedIncrements x)
  have hwalk : IsPositiveWalkTransform (criticalDaryStepLaw 2 hd)
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0) Q x := by
    dsimp [Q]
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    have ht := positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic 2 hd) hx
    convert ht using 1
    norm_num [criticalDaryStepLaw]
  have hQ := ae_walkTransform_notMem hwalk (measurableSet_selectedBadSet hd)
    (measure_selectedBadSet hd)
  have hinc : Measurable (criticalMarkedIncrements x) := Measurable.of_eval fun n =>
    (LhutTransform.measurable_markedPosition x (n + 1)).sub
      (LhutTransform.measurable_markedPosition x n)
  filter_upwards [ae_of_ae_map hinc.aemeasurable hQ] with m hm
  exact hm

private theorem reverseWindowIncrement_eq_step (L x : ℝ) {K n : ℕ} (ξ : ℕ → ℝ)
    (hτ : firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞)) (hK : K ≤ n)
    (i : Fin K) :
    criticalReverseWindowIncrement K (strictAboveReverseExit L x K ξ) i =
      ξ (n - (i.val + 1)) := by
  rw [strictAboveReverseExit_eq_of_hit L x K n ξ hτ hK]
  have hiK : i.val < K := i.isLt
  have hn : 0 < n := by omega
  by_cases hi : i.val = 0
  · rw [criticalReverseWindowIncrement_def, dite_eq_left hi]
    simp only [hi]
    change walkPositions x ξ n - walkPositions x ξ (n - 1) = ξ (n - 1)
    have hw : walkPositions x ξ (n - 1 + 1) - walkPositions x ξ (n - 1) = ξ (n - 1) := by
      rw [walkPositions_succ]
      ring
    have hnpred : n - 1 + 1 = n := by omega
    calc
      walkPositions x ξ n - walkPositions x ξ (n - 1) =
          walkPositions x ξ (n - 1 + 1) - walkPositions x ξ (n - 1) := by rw [hnpred]
      _ = _ := hw
  · rw [criticalReverseWindowIncrement_def, dite_eq_right hi]
    have hia : 0 < i.val := Nat.pos_of_ne_zero hi
    have heq : n - (i.val - 1 + 1) = n - (i.val + 1) + 1 := by omega
    change (walkPositions x ξ n - walkPositions x ξ (n - (i.val + 1))) -
      (walkPositions x ξ n - walkPositions x ξ (n - (i.val - 1 + 1))) = _
    rw [heq, walkPositions_succ]
    ring

private theorem ae_firstStrictAbove_ne_top_dary (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x)
    (L : ℝ) : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 2 hd x,
      firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m)) ≠ ⊤ := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hLB : L ≤ B := by dsimp [B]; linarith [le_max_left L x]
  have hc : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 2 hd x,
      ∃ n, B < criticalMarkedPosition x m n := by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact ae_positiveMarkedFieldLaw_crossing (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic 2 hd) (criticalDary_tiltedWalkCrossing 2 hd) hx hxB
  filter_upwards [hc] with m hm
  obtain ⟨n, hn⟩ := hm
  have hLn : L < criticalMarkedPosition x m n := hLB.trans_lt hn
  have hpath (j : ℕ) : criticalMarkedPath x m j = criticalMarkedPosition x m j := by
    rw [← walkPositions_criticalMarkedIncrements x m]
    induction j with
    | zero => simp [walkPositions_zero, criticalMarkedPosition]
    | succ j ih =>
        rw [walkPositions_succ, ih]
        unfold criticalMarkedIncrements
        abel
  have hex : ∃ j, 0 ≤ j ∧ walkPositions x (criticalMarkedIncrements x m) j ∈ Set.Ioi L := by
    refine ⟨n, Nat.zero_le _, ?_⟩
    rw [walkPositions_criticalMarkedIncrements, hpath]
    exact hLn
  rw [firstStrictAbove_eq_hittingAfter, MeasureTheory.hittingAfter_def]
  simp only [hex, ↓reduceIte]
  exact WithTop.coe_ne_top

private theorem ae_selectedIncrement_reverseObservation_source_two (hd : 2 ≤ 2) {x : ℝ}
    (hx : 0 ≤ x) (L : ℝ) (K : ℕ) :
    ∀ᵐ m ∂(criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K), ∀ i : Fin K,
        criticalReverseWindowIncrement K (markedStrictAboveReverseExit L x K m) i ∉
          selectedBadSet hd := by
  have hsteps := ae_all_selectedCoordinates_avoidBadSet hd hx
  have hfin := ae_firstStrictAbove_ne_top_dary hd hx L
  have hP : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 2 hd x,
      m ∈ markedStrictAboveHistoryEvent L x K → ∀ i : Fin K,
        criticalReverseWindowIncrement K (markedStrictAboveReverseExit L x K m) i ∉
          selectedBadSet hd := by
    filter_upwards [hsteps, hfin] with m hs hf hmH
    let n := (firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m))).toNat
    have hτ : firstStrictAbove L (walkPositions x (criticalMarkedIncrements x m)) =
        (n : ℕ∞) := ENat.natCast_toNat_eq_self.mpr hf |>.symm
    have hKn : K < n := by
      rw [mem_markedStrictAboveHistoryEvent, ← walkPositions_criticalMarkedIncrements, hτ,
        ENat.natCast_lt_natCast] at hmH
      exact hmH
    intro i
    rw [markedStrictAboveReverseExit_eq_strictAboveReverseExit,
      reverseWindowIncrement_eq_step L x (criticalMarkedIncrements x m) hτ hKn.le i]
    exact hs _
  filter_upwards [ae_restrict_of_ae hP,
    ae_restrict_mem (measurableSet_markedStrictAboveHistoryEvent L x K)] with m hm hmH
  exact hm hmH

private theorem ae_selectedCoordinates_reverseObservation_two (hd : 2 ≤ 2) {x : ℝ}
    (hx : 0 ≤ x) (L : ℝ) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      ∀ i : Fin K, criticalReverseWindowIncrement K z i ∉ selectedBadSet hd := by
  have hmeas (i : Fin K) : Measurable (fun z : ℝ × (Fin K → ℝ) =>
      criticalReverseWindowIncrement K z i) := by
    classical
    simp only [criticalReverseWindowIncrement_def]
    fun_prop
  have hgood : MeasurableSet {z : ℝ × (Fin K → ℝ) | ∀ i : Fin K,
      criticalReverseWindowIncrement K z i ∉ selectedBadSet hd} := by
    rw [show {z : ℝ × (Fin K → ℝ) | ∀ i : Fin K,
      criticalReverseWindowIncrement K z i ∉ selectedBadSet hd} =
      ⋂ i : Fin K, {z | criticalReverseWindowIncrement K z i ∉ selectedBadSet hd} by
        ext z; simp]
    exact MeasurableSet.iInter fun i => (measurableSet_selectedBadSet hd).compl.preimage (hmeas i)
  exact (ae_map_iff (measurable_markedStrictAboveReverseExit L x K).aemeasurable hgood).mpr
    (ae_selectedIncrement_reverseObservation_source_two hd hx L K)

/-- On the common restricted observation law, the two selected-increment representatives agree
on every retained coordinate. -/
example (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x) (L : ℝ) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      ∀ i : Fin K,
        selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
          (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
            (criticalReverseWindowIncrement K z i) =
          criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i) := by
  filter_upwards [ae_selectedCoordinates_reverseObservation_two hd hx L K] with z hz
  exact fun i => selectedKernel_eq_of_notMem_badSet hd (hz i)

private theorem ae_siblingMarkMeasure_two (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x)
    (L : ℝ) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      criticalDaryReverseWindowSiblingMarkMeasure 2 hd L K z =
        criticalReverseWindowSiblingMarkMeasure L K z := by
  filter_upwards [ae_selectedCoordinates_reverseObservation_two hd hx L K] with z hz
  rw [criticalDaryReverseWindowSiblingMarkMeasure_def, criticalReverseWindowSiblingMarkMeasure_def]
  have hfun : (fun i : Fin K => selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw 2 hd)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd).intensity_eq
        (criticalReverseWindowIncrement K z i)) =
      (fun i : Fin K => criticalSelectedIncrementSiblingKernel
        (criticalReverseWindowIncrement K z i)) :=
    funext fun i => selectedKernel_eq_of_notMem_badSet hd (hz i)
  norm_num [sharedShiftCriticalDaryLaw_two] at hfun ⊢
  rw [hfun]

/-- At `d = 2`, the retained conditional kernels agree almost everywhere under their common
restricted observation law. No equality of raw `condDistrib` representatives is used. -/
private theorem ae_retainedConditionalKernel_two (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x)
    (L : ℝ) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (criticalDaryReverseWindowConditionalKernel 2 hd L x hx K z).map
          (criticalReverseWindowRetain L K z) =
        (criticalReverseWindowConditionalKernel L x hx K z).map
          (criticalReverseWindowRetain L K z) := by
  have hlaw := restrictedObservationLaw_two hd hx L K
  have hdary := ae_criticalDaryReverseWindowConditionalKernel_eq_product 2 hd L x hx K
  have hbinary := ae_criticalReverseWindowConditionalKernel_eq_product L x hx K
  rw [← hlaw] at hbinary
  filter_upwards [hdary, ae_siblingMarkMeasure_two hd hx L K, hbinary] with z hdary hprod hbinary
  exact hdary.trans (hprod.trans hbinary.symm)

example (hd : 2 ≤ 2) {x : ℝ} (hx : 0 ≤ x) (L : ℝ) (K : ℕ) :
    ∀ᵐ z ∂((criticalDaryPositiveMarkedFieldLaw 2 hd x).restrict
      (markedStrictAboveHistoryEvent L x K)).map (markedStrictAboveReverseExit L x K),
      (criticalDaryReverseWindowConditionalKernel 2 hd L x hx K z).map
          (criticalReverseWindowRetain L K z) =
        (criticalReverseWindowConditionalKernel L x hx K z).map
          (criticalReverseWindowRetain L K z) :=
  ae_retainedConditionalKernel_two hd hx L K

example : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw 2 hd2 0,
    criticalUpperExit 1 0 m.1
      (criticalSpineAddress m.2 (criticalUpperSpineTime 1 0 m)) :=
  by
    rw [criticalDaryPositiveMarkedFieldLaw_eq]
    exact ae_positiveMarkedFieldLaw_upperExit (sharedShiftCriticalDaryLaw 2 hd2)
      (sharedShiftCriticalTilt 2) (criticalDaryLaw_isCriticalLaw 2 hd2).intensity_eq
      (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt 2) * y else 0)
      (criticalDary_laplaceLaw_killedHarmonic 2 hd2) (criticalDary_tiltedWalkCrossing 2 hd2)
      (le_refl 0) zero_lt_one

example := ae_criticalDaryReverseWindowConditionalKernel_eq_product
  2 hd2 1 0 (le_refl 0) 1

end BGW.BranchingRandomWalk.CriticalDaryReverseExitNarrow
