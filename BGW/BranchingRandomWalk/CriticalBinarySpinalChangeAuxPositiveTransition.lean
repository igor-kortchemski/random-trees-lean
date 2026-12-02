/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExistence
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositivePrefix
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveKernel
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxObservation
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExitSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped

/-!
# Finite-history transitions of the positive marked walk

Project the joint marked-litter history and next step to positions using the selected increment.
-/

noncomputable section

open scoped Classical

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalPositiveTransitionAddressMeasurableSpace :
    MeasurableSpace Address := ⊤
private local instance binarySpinalPositiveTransitionAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def binarySpinalPositionRow (n : ℕ) (V : Fin (n + 1) → ℝ) :
    Measure ((Fin (n + 1) → ℝ) × ℝ) :=
  (binarySpinal_criticalPositiveWalkKernel (V (Fin.last n))).map
    (fun z => (V, V (Fin.last n) + z))

private theorem binarySpinalPositionRow_measurable (n : ℕ) : Measurable (binarySpinalPositionRow n) := by
  let y (V : Fin (n + 1) → ℝ) := V (Fin.last n)
  let κ : Kernel (Fin (n + 1) → ℝ) BinarySpinalMarkedStep :=
    ⟨fun V => binarySpinalPositiveMarkedStepLaw (y V),
      measurable_binarySpinalPositiveMarkedStepLaw.comp (measurable_pi_apply _)⟩
  let _ : IsMarkovKernel κ := ⟨fun V => binarySpinalPositiveMarkedStepLaw_probability (y V)⟩
  let f (p : (Fin (n + 1) → ℝ) × BinarySpinalMarkedStep) :=
    (p.1, y p.1 + binarySpinalMarkedIncrement p.2)
  have hf : Measurable f := measurable_fst.prodMk
    (((measurable_pi_apply _).comp measurable_fst).add
      (measurable_binarySpinalMarkedIncrement.comp measurable_snd))
  have he : binarySpinalPositionRow n = fun V =>
      if 0 ≤ y V then ((Kernel.id ×ₖ κ).map f) V else 0 := by
    funext V
    by_cases hV : 0 ≤ y V
    · have hg : Measurable (fun z : ℝ => (V, V (Fin.last n) + z)) :=
        measurable_const.prodMk (measurable_const.add measurable_id)
      rw [ite_eq_left hV, Kernel.map_apply _ hf, binarySpinalPositionRow,
        ← binarySpinalPositiveMarkedStepLaw_map_increment hV,
        Measure.map_map hg measurable_binarySpinalMarkedIncrement]
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply hf hA, Kernel.id_prod_apply' κ V (hf hA), Measure.map_apply
        (hg.comp measurable_binarySpinalMarkedIncrement) hA]
      rfl
    · simp [binarySpinalPositionRow, binarySpinal_criticalPositiveWalkKernel, y, hV]
  rw [he]
  exact Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply _))
    (Kernel.measurable _) measurable_const

private theorem binarySpinal_positive_walk_transition {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (binarySpinalPositiveIncrements x).map
        (fun ξ => (fun i : Fin (n + 1) => walkPositions x ξ i.val, walkPositions x ξ (n + 1))) =
      ((binarySpinalPositiveIncrements x).map (fun ξ (i : Fin (n + 1)) => walkPositions x ξ i.val)).bind
        (binarySpinalPositionRow n) := by
  let R := binarySpinalPositiveSequenceLaw x
  let _ := binarySpinalPositiveSequenceLaw_probability x
  let _ (n : ℕ) : IsMarkovKernel (binarySpinalPositiveHistoryKernel x n) :=
    ⟨fun h => binarySpinalPositiveMarkedStepLaw_probability (binarySpinalMarkedHistoryPosition x h)⟩
  let _ := binarySpinalPositiveMarkedStepLaw_probability x
  let H (n : ℕ) (ξ : ℕ → ℝ) (i : Fin (n + 1)) := walkPositions x ξ i.val
  have hH (n : ℕ) : Measurable (H n) :=
    Measurable.of_eval fun i => measurable_walkPositions x i.val
  change ((R.map binarySpinalMarkSequenceIncrements).map
      (fun ξ => (H n ξ, walkPositions x ξ (n + 1)))) =
    ((R.map binarySpinalMarkSequenceIncrements).map (H n)).bind (binarySpinalPositionRow n)
  rw [Measure.map_map ((hH n).prodMk (measurable_walkPositions x (n + 1)))
    measurable_binarySpinalMarkSequenceIncrements,
    Measure.map_map (hH n) measurable_binarySpinalMarkSequenceIncrements]
  cases n with
  | zero =>
    let V : Fin 1 → ℝ := fun _ => x
    have hV : H 0 ∘ binarySpinalMarkSequenceIncrements = fun _ => V := by
      funext ξ i
      simp [H, V]
    rw [hV, Measure.map_const, measure_univ, one_smul,
      Measure.dirac_bind (binarySpinalPositionRow_measurable 0)]
    have h0 : R.map (fun ξ => ξ 0) = binarySpinalPositiveMarkedStepLaw x := by
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => BinarySpinalMarkedStep)
      change R.map (e ∘ frestrictLe 0) = _
      rw [← Measure.map_map e.measurable (measurable_frestrictLe 0)]
      change ((Kernel.trajMeasure (X := fun _ => BinarySpinalMarkedStep)
        (binarySpinalPositiveMarkedStepLaw x) (binarySpinalPositiveHistoryKernel x)).map
        (frestrictLe 0)).map e = _
      rw [binarySpinal_traj_prefix_zero, Measure.map_map e.measurable e.symm.measurable,
        show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
    let g (z : ℝ) := (V, x + z)
    have hg : Measurable g := measurable_const.prodMk (measurable_const.add measurable_id)
    have hfun : (fun ξ => (H 0 ξ, walkPositions x ξ 1)) ∘ binarySpinalMarkSequenceIncrements =
        (g ∘ binarySpinalMarkedIncrement) ∘ (fun ξ => ξ 0) := by
      funext ξ
      exact Prod.ext (congrFun hV ξ) (by simp [g, binarySpinalMarkSequenceIncrements])
    rw [hfun, ← Measure.map_map (hg.comp measurable_binarySpinalMarkedIncrement) (measurable_pi_apply 0),
      h0, ← Measure.map_map hg measurable_binarySpinalMarkedIncrement,
      binarySpinalPositiveMarkedStepLaw_map_increment hx]
    rfl
  | succ a =>
    let V (h : BinarySpinalHistory a) := H (a + 1) (binarySpinalHistoryIncrements a h)
    have hV : Measurable V := (hH _).comp (measurable_binarySpinalHistoryIncrements a)
    have hVeq (ξ : ℕ → BinarySpinalMarkedStep) : V (frestrictLe a ξ) =
        H (a + 1) (binarySpinalMarkSequenceIncrements ξ) :=
      funext fun i => binarySpinalHistory_walkPositions x a i.val (Nat.le_of_lt_succ i.isLt) ξ
    have hyeq (h : BinarySpinalHistory a) : V h (Fin.last (a + 1)) = binarySpinalMarkedHistoryPosition x h := by
      let ξ := binarySpinalFillHistory a h
      have he : frestrictLe a ξ = h := by
        funext i
        simp [ξ, binarySpinalFillHistory, frestrictLe_apply, i.property]
      rw [← he]
      exact (congrFun (hVeq ξ) (Fin.last (a + 1))).trans
        (binarySpinalMarkedHistoryPosition_prefix x a ξ).symm
    let f (p : BinarySpinalHistory a × BinarySpinalMarkedStep) :=
      (V p.1, V p.1 (Fin.last (a + 1)) + binarySpinalMarkedIncrement p.2)
    have hf : Measurable f := (hV.comp measurable_fst).prodMk
      (((measurable_pi_apply _).comp (hV.comp measurable_fst)).add
        (measurable_binarySpinalMarkedIncrement.comp measurable_snd))
    let J (ξ : ℕ → BinarySpinalMarkedStep) := (frestrictLe a ξ, ξ (a + 1))
    have hJ : Measurable J := (measurable_frestrictLe a).prodMk (measurable_pi_apply _)
    have hcomp :
        (fun ξ => (H (a + 1) ξ, walkPositions x ξ (a + 2))) ∘ binarySpinalMarkSequenceIncrements =
          f ∘ J := by
      funext ξ
      simp only [Function.comp_apply, f, J, hVeq, H, Fin.val_last, walkPositions_succ]
      rfl
    have htraj : R.map (frestrictLe a) ⊗ₘ binarySpinalPositiveHistoryKernel x a = R.map J :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hpos : ∀ᵐ h ∂R.map (frestrictLe a), 0 ≤ V h (Fin.last (a + 1)) := by
      have hy : Measurable (fun h : BinarySpinalHistory a => V h (Fin.last (a + 1))) :=
        (measurable_pi_apply (Fin.last (a + 1))).comp hV
      have hs : MeasurableSet {h : BinarySpinalHistory a | 0 ≤ V h (Fin.last (a + 1))} :=
        measurableSet_le measurable_const hy
      refine (ae_map_iff (measurable_frestrictLe a).aemeasurable hs).mpr ?_
      filter_upwards [ae_binarySpinalPositiveSequenceLaw_nonnegative hx] with ξ hξ
      change 0 ≤ V (frestrictLe a ξ) (Fin.last (a + 1))
      rw [hVeq]
      change 0 ≤ walkPositions x (fun j => binarySpinalMarkedIncrement (ξ j)) (a + 1)
      exact hξ (a + 1)
    rw [hcomp, ← Measure.map_map hf hJ, ← htraj,
      show H (a + 1) ∘ binarySpinalMarkSequenceIncrements = V ∘ frestrictLe a
        from funext fun ξ => (hVeq ξ).symm,
      ← Measure.map_map hV (measurable_frestrictLe a),
      Measure.bind_map hV.aemeasurable (binarySpinalPositionRow_measurable _).aemeasurable]
    refine Measure.ext fun A hA => ?_
    have hrow : Measurable (fun h => binarySpinalPositionRow (a + 1) (V h)) :=
      (binarySpinalPositionRow_measurable _).comp hV
    rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA),
      Measure.bind_apply hA hrow.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hpos] with h hh
    change (binarySpinalPositiveMarkedStepLaw (binarySpinalMarkedHistoryPosition x h))
        (Prod.mk h ⁻¹' (f ⁻¹' A)) = binarySpinalPositionRow (a + 1) (V h) A
    have hg : Measurable (fun z : ℝ => (V h, binarySpinalMarkedHistoryPosition x h + z)) :=
      measurable_const.prodMk (measurable_const.add measurable_id)
    rw [binarySpinalPositionRow, hyeq h, ← binarySpinalPositiveMarkedStepLaw_map_increment (hyeq h ▸ hh),
      Measure.map_map hg measurable_binarySpinalMarkedIncrement,
      Measure.map_apply (hg.comp measurable_binarySpinalMarkedIncrement) hA]
    simp only [f, Set.preimage_preimage, hyeq]
    rfl

private theorem binarySpinal_positive_map_increments {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure binarySpinal_CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (binarySpinalSpineAddress m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = (binarySpinalPositiveAssembledLaw x).map binarySpinalObservationWithSpine) :
    Q.map (fun m n => position x m.1 (binarySpinalSpineAddress m.2 (n + 1)) -
      position x m.1 (binarySpinalSpineAddress m.2 n)) = binarySpinalPositiveIncrements x := by
  let f (m : binarySpinal_CriticalMarkedField) (n : ℕ) :=
    position x m.1 (binarySpinalSpineAddress m.2 n)
  let d (s : ℕ → ℝ) (n : ℕ) := s (n + 1) - s n
  have hf : Measurable f := Measurable.of_eval fun n =>
    (measurable_binarySpinal_position_address x).comp
      (measurable_fst.prodMk ((measurable_binarySpinalSpineAddress n).comp measurable_snd))
  have hd : Measurable d := Measurable.of_eval fun n =>
    (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  change Q.map (d ∘ f) = _
  rw [← Measure.map_map hd hf,
    binarySpinal_map_positions_of_observation x Q _ hQ
      ((ae_binarySpinalPositiveAssembledLaw_ray hx).mono fun _ hm => hm.1) hobs,
    Measure.map_map hd hf, binarySpinalPositiveAssembledLaw,
    Measure.map_map (hd.comp hf) measurable_binarySpinalAssemble]
  have hcomp : (d ∘ f) ∘ binarySpinalAssemble = binarySpinalMarkSequenceIncrements ∘ Prod.fst := by
    funext z n
    change position x (binarySpinalField z.1 z.2)
        (binarySpinalSpineAddress (fun k => (z.1 k).2) (n + 1)) -
        position x (binarySpinalField z.1 z.2)
          (binarySpinalSpineAddress (fun k => (z.1 k).2) n) = binarySpinalMarkedIncrement (z.1 n)
    rw [binarySpinal_position_spine, binarySpinal_position_spine, walkPositions_succ, add_sub_cancel_left]
  rw [hcomp, ← Measure.map_map measurable_binarySpinalMarkSequenceIncrements measurable_fst,
    (measurePreserving_fst (ν := fieldLaw sharedShiftCriticalBinaryLaw)).map_eq]
  rfl

private theorem binarySpinal_positive_observation_of_selection {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure binarySpinal_CriticalMarkedField) [IsProbabilityMeasure Q]
    (a : (ℕ → ℕ) → ℕ → Address) (ha : ∀ d n, a d n = binarySpinalSpineAddress d n)
    {S : ℝ → ℝ} {W : ℝ → ReproductionField → Address → ℝ}
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ a m.2 n = u} =
        ∫⁻ ω in A, (ENNReal.ofReal (S x))⁻¹ *
          (if u.length = n then ENNReal.ofReal (W x ω u) else 0)
            ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (hS : S = binarySpinal_criticalHighBarrierStartWeight)
    (hW : W = binarySpinal_criticalPositiveVertexWeight) :
    Q.map binarySpinalObservationWithSpine = (binarySpinalPositiveAssembledLaw x).map binarySpinalObservationWithSpine := by
  subst S W
  let _ := binarySpinalPositiveAssembledLaw_probability x
  exact binarySpinalObservationWithSpine_law_eq_of_spineAddress binarySpinalSpineAddress binarySpinalSpineAddress_eq_criticalSpineAddress
    (fun n ω u => (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
      (if u.length = n then ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0))
    (fun n u A hA => by simpa only [ha] using hsel n u A hA)
    (binarySpinal_positive_generation_selection hx)

private theorem binarySpinal_positive_increments_of_observation {x : ℝ} (hx : 0 ≤ x)
    (Q : Measure binarySpinal_CriticalMarkedField) (a : (ℕ → ℕ) → ℕ → Address)
    (ha : ∀ d n, a d n = binarySpinalSpineAddress d n)
    (hray : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (a m.2 n))
    (hobs : Q.map binarySpinalObservationWithSpine = (binarySpinalPositiveAssembledLaw x).map binarySpinalObservationWithSpine)
    (increments : binarySpinal_CriticalMarkedField → ℕ → ℝ)
    (hinc : increments = fun m n => position x m.1 (a m.2 (n + 1)) - position x m.1 (a m.2 n)) :
    Q.map increments = binarySpinalPositiveIncrements x := by
  have haddr : a = binarySpinalSpineAddress := funext fun d => funext (ha d)
  rw [hinc, haddr]
  exact binarySpinal_positive_map_increments hx Q (by simpa only [ha] using hray) hobs

end BGW.BranchingRandomWalk
