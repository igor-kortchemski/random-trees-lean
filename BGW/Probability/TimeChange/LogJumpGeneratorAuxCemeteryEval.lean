/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxDynkin
import BGW.Skorokhod.MeasurableCylinders
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Joint evaluation for the [BertoinKortchemski2016] cemetery carrier

Upper clipping gives real càdlàg paths. Their joint evaluation maps detect each strict
upper ray of the cemetery state space.
-/

open Filter MeasureTheory Set Topology

namespace BGW.Probability.TimeChange

open BGW.Skorokhod

private noncomputable def cemeteryClip (b : ℝ) (z : WithTop ℝ) : ℝ :=
  (min z (b : WithTop ℝ)).untopD 0

private theorem continuous_cemeteryClip (b : ℝ) : Continuous (cemeteryClip b) := by
  apply (WithTop.continuousOn_untopD 0).comp_continuous
    (continuous_id.min continuous_const)
  intro z
  exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right z _)

private noncomputable def cemeteryClippedPath {T : ℝ} (b : ℝ)
    (p : CemeteryPath T) : D T ℝ :=
  ⟨fun t => cemeteryClip b (p.1 t), p.2.1.continuous_comp (continuous_cemeteryClip b)⟩

private theorem measurable_cemeteryClippedPath {T : ℝ} (hT : 0 ≤ T) (b : ℝ) :
    Measurable (cemeteryClippedPath (T := T) b) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (cemeteryClippedPath b)
      (inferInstance : MeasurableSpace (D T ℝ)) ≤
    (inferInstance : MeasurableSpace (CemeteryPath T))
  rw [measurableSpace_eq_iSup_comap_eval (S := univ) dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact ((continuous_cemeteryClip b).measurable.comp
    ((measurable_pi_apply t).comp measurable_subtype_coe)).comap_le

private theorem cemeteryClip_lt_iff {r b : ℝ} (hrb : r < b) (z : WithTop ℝ) :
    r < cemeteryClip b z ↔ (r : WithTop ℝ) < z := by
  induction z with
  | top => simpa [cemeteryClip] using hrb
  | coe z =>
      rw [cemeteryClip, ← WithTop.coe_min, WithTop.untopD_coe, lt_min_iff,
        WithTop.coe_lt_coe]
      exact and_iff_left hrb

private theorem measurable_cemeteryEval₂ (T : ℝ) (hT : 0 ≤ T) :
    Measurable (fun p : CemeteryPath T × Icc (0 : ℝ) T => p.1.1 p.2) := by
  apply measurable_of_Ioi
  intro r
  induction r with
  | top =>
      simp
  | coe r =>
      have hclip : Measurable
          (fun p : CemeteryPath T × Icc (0 : ℝ) T => cemeteryClip (r + 1) (p.1.1 p.2)) :=
        measurable_eval₂.comp
          (((measurable_cemeteryClippedPath hT (r + 1)).comp measurable_fst).prodMk
            measurable_snd)
      have heq : (fun p : CemeteryPath T × Icc (0 : ℝ) T => p.1.1 p.2) ⁻¹'
          Ioi (r : WithTop ℝ) =
            (fun p : CemeteryPath T × Icc (0 : ℝ) T =>
              cemeteryClip (r + 1) (p.1.1 p.2)) ⁻¹' Ioi r := by
        ext p
        exact (cemeteryClip_lt_iff (by linarith : r < r + 1) (p.1.1 p.2)).symm
      rw [heq]
      exact hclip measurableSet_Ioi

private def cemeteryExtension (f : ℝ → ℝ) (z : WithTop ℝ) : ℝ := z.recTopCoe 0 f

private theorem measurable_cemeteryExtension {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (cemeteryExtension f) := by
  have heq : cemeteryExtension f =
      ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => 0) (fun z => f (z.untopD 0)) := by
    funext z
    induction z <;> simp [cemeteryExtension]
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton ⊤)
    (hf.comp (WithTop.measurable_untopD 0))

end BGW.Probability.TimeChange
