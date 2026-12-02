/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowFiniteness
public import BGW.BranchingRandomWalk.PositiveSpinalChange
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxLaw
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCarriers

/-! Finiteness on marked histories by attachment at a higher barrier. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow

open BGW.LocallyFinite CriticalDaryMarkedField

private abbrev expFiniteAt (ρ L x : ℝ) (kj : ℕ × ℕ)
    (p : CriticalStoppedSpineData × Fields) : Prop :=
  criticalOffSpineSibling p.1 kj →
    exitExpMass ρ L (criticalStoppedSiblingPosition x p.1 kj) (p.2 kj) ≠ ⊤

private theorem measurableSet_expFiniteAt (ρ L x : ℝ) (kj : ℕ × ℕ) :
    MeasurableSet {p | expFiniteAt ρ L x kj p} := by
  have ha : MeasurableSet {p : CriticalStoppedSpineData × Fields |
      criticalOffSpineSibling p.1 kj} :=
    (binaryReverseExit_measurableSet_offSpineSibling kj).preimage measurable_fst
  have hx : Measurable (fun p : CriticalStoppedSpineData × Fields =>
      criticalStoppedSiblingPosition x p.1 kj) :=
    (measurable_stoppedSiblingPosition x kj).comp measurable_fst
  have hm := (measurable_exitExpMass ρ L).comp
    (hx.prodMk ((measurable_pi_apply kj).comp measurable_snd))
  convert ha.compl.union ((measurableSet_singleton ⊤).compl.preimage hm) using 1
  ext p
  simp only [expFiniteAt, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, mem_singleton_iff,
    Function.comp_apply, Function.uncurry_apply_pair]
  tauto

private theorem ae_expFiniteAt_attach (d : ℕ) (hd : 2 ≤ d) (L x : ℝ)
    (kj : ℕ × ℕ) (a : CriticalStoppedSpineData) :
    ∀ᵐ p ∂offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) a,
      expFiniteAt (sharedShiftCriticalTilt d) L x kj p := by
  let R := sharedShiftCriticalDaryLaw d hd
  have hm : Measurable (fun g : Fields => (a, g)) := measurable_const.prodMk measurable_id
  rw [offSpineAttachLaw, ae_map_iff (μ := offSpineProductLaw R a) hm.aemeasurable
    (measurableSet_expFiniteAt (sharedShiftCriticalTilt d) L x kj)]
  by_cases ha : criticalOffSpineSibling a kj
  · have hs : MeasurableSet {ω | exitExpMass (sharedShiftCriticalTilt d) L
        (criticalStoppedSiblingPosition x a kj) ω ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage
        ((measurable_exitExpMass _ L).comp (measurable_const.prodMk measurable_id))
    have he : ∀ᵐ g ∂offSpineProductLaw R a,
        exitExpMass (sharedShiftCriticalTilt d) L (criticalStoppedSiblingPosition x a kj)
          (g kj) ≠ ⊤ := by
      have heval : Measurable (fun g : Fields => g kj) := measurable_pi_apply kj
      apply (ae_map_iff heval.aemeasurable hs).1
      rw [offSpineProductLaw, Measure.infinitePi_map_eval, ite_eq_left ha]
      exact ae_exitExpMass_ne_top d hd _ _
    exact he.mono fun _ h _ => h
  · exact ae_of_all _ fun _ h => (ha h).elim

private theorem ae_expFiniteAt_marked (d : ℕ) (hd : 2 ≤ d) {L B x : ℝ}
    (hx : 0 ≤ x) (hxB : x < B) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x, ∀ kj : ℕ × ℕ,
      criticalOffSpineSibling (criticalStoppedSpineData B x m) kj →
        exitExpMass (sharedShiftCriticalTilt d) L (criticalOffSpineStart x m kj)
          (criticalOffSpineFields B x m kj) ≠ ⊤ := by
  apply ae_all_iff.2
  intro kj
  let Q := criticalDaryPositiveMarkedFieldLaw d hd x
  let R := sharedShiftCriticalDaryLaw d hd
  have hbind : ∀ᵐ p ∂(Q.map (criticalStoppedSpineData B x)).bind (offSpineAttachLaw R),
      expFiniteAt (sharedShiftCriticalTilt d) L x kj p := by
    rw [ae_iff]
    change (Q.map (criticalStoppedSpineData B x)).bind (offSpineAttachLaw R)
      {p | expFiniteAt (sharedShiftCriticalTilt d) L x kj p}ᶜ = 0
    rw [Measure.bind_apply (measurableSet_expFiniteAt (sharedShiftCriticalTilt d) L x kj).compl
      (measurable_offSpineAttachLaw R).aemeasurable]
    have hzero (a : CriticalStoppedSpineData) :
        offSpineAttachLaw R a {p | expFiniteAt (sharedShiftCriticalTilt d) L x kj p}ᶜ = 0 :=
      ae_iff.mp (ae_expFiniteAt_attach d hd L x kj a)
    simp_rw [hzero]
    exact lintegral_zero
  rw [← criticalDaryPositiveMarkedFieldLaw_offSpine_independence d hd hx hxB] at hbind
  have hraw := ae_of_ae_map ((measurable_criticalStoppedSpineData B x).prodMk
    (measurable_criticalOffSpineFields B x)).aemeasurable hbind
  filter_upwards [hraw, ae_criticalDaryPositiveMarkedRay d hd hx] with m hm hr
  intro hk
  have he : criticalStoppedSiblingPosition x (criticalStoppedSpineData B x m) kj =
      criticalOffSpineStart x m kj := by
    have h := stopped_sibling_position B x m hr.1 kj hk
    exact h
  have hfin := hm hk
  change exitExpMass _ _ (criticalStoppedSiblingPosition x (criticalStoppedSpineData B x m) kj)
    (criticalOffSpineFields B x m kj) ≠ ⊤ at hfin
  rwa [he] at hfin

private theorem ae_siblingMassFinite_marked (d : ℕ) (hd : 2 ≤ d) {L x : ℝ}
    (hx : 0 ≤ x) (K : ℕ) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      siblingMassFinite (sharedShiftCriticalTilt d) L K (criticalReverseWindowData L x m) := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_one _)
  have hLB : L < B := (le_max_left L x).trans_lt (lt_add_one _)
  filter_upwards [ae_expFiniteAt_marked d hd (L := L) hx hxB,
    ae_criticalDaryPositiveMarkedCrossing d hd hx hxB] with m hm hcross
  intro kj hkj
  have hst : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj := by
    rw [criticalReverseWindowData_def] at hkj
    let a := criticalEncodeStoppedSpineData (criticalStoppedSpineData L x m)
    have ha := (criticalReverseWindowOffSpineSibling_iff a kj).mp
      ((criticalReverseWindowDataSibling_iff K a kj).mp hkj).1
    dsimp only [a] at ha
    rw [criticalEncodeStoppedSpineData_def] at ha
    have hk : kj.1 < criticalUpperSpineTime L x m := ha.1
    refine ⟨hk, ha.2.1, ha.2.2.1, ?_⟩
    have hc := ha.2.2.2.2
    simpa only [criticalStoppedSpineData_reproduction, hk, ↓reduceIte,
      criticalEncodeObservedReproduction_inl] using hc
  have ht : criticalUpperSpineTime L x m ≤ criticalUpperSpineTime B x m :=
    Nat.sInf_le (hLB.trans (Nat.sInf_mem (Set.nonempty_def.mpr hcross)))
  have hk : kj.1 < criticalUpperSpineTime L x m := hst.1
  have hk' : kj.1 < criticalUpperSpineTime B x m := hk.trans_le ht
  have hs : criticalOffSpineSibling (criticalStoppedSpineData B x m) kj := by
    refine ⟨hk', ?_⟩
    have hrest := hst.2
    simpa only [criticalStoppedSpineData, hk, hk', ↓reduceIte] using hrest
  have hf : criticalOffSpineFields B x m kj = criticalOffSpineFields L x m kj := by
    simp only [criticalOffSpineFields, hst, hs, ↓reduceIte]
  have hfin := hm kj hs
  rw [hf] at hfin
  simpa only [criticalReverseWindowData_def] using hfin

public section

/-- Public interface copy of the specialized positive law. Its defining body is exactly the
proof-only `CriticalDaryMarkedField` law, so downstream users retain the same elaborated theorem type. -/
abbrev criticalDaryPositiveMarkedFieldLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) :
    Measure CriticalMarkedField :=
  if 0 ≤ x then positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) x else 0

theorem ae_windowDataOK_marked (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0 ≤ x) (hL : 0 < L)
    (K : ℕ) (f : ℝ → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      windowDataOK (sharedShiftCriticalTilt d) (some 1) L K f
          (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ∧
        windowCorrectionMass (sharedShiftCriticalTilt d) L K
          (markedStrictAboveReverseExit L x K m) (criticalReverseWindowData L x m) ≠ ⊤ := by
  let B := max L x + 1
  have hxB : x < B := (le_max_right L x).trans_lt (lt_add_one _)
  have hLB : L < B := (le_max_left L x).trans_lt (lt_add_one _)
  obtain ⟨C, hC⟩ := hfb
  filter_upwards [ae_siblingMassFinite_marked d hd hx K,
    ae_criticalDaryPositiveMarkedCrossing d hd hx hxB] with m hm hB
  have hhit : ∃ n, L < criticalMarkedPosition x m n :=
    ⟨hB.choose, hLB.trans hB.choose_spec⟩
  have htime : firstStrictAbove L (criticalMarkedPath x m) ≠ ⊤ := by
    have he : firstStrictAbove L (criticalMarkedPath x m) =
        (criticalUpperSpineTime L x m : ℕ∞) :=
      firstStrictAbove_eq_time m hhit
    rw [he]
    exact ENat.natCast_ne_top _
  exact windowDataOK_of_sibling_finite _ (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
    (some 1) L hL K f hf C hC _ (markedStrictAboveReverseExit_domain L x K m htime) _ hm

end

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
