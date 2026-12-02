/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.StandardBrownianExcursion

/-!
# Narrow checks for the standard Brownian excursion
-/

@[expose] public section

namespace BGWTest.StandardBrownianExcursion

open BGW.ContinuumTrees BGW.ContinuumTrees.StandardBrownianExcursion
open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

-- The new `fun_prop` registrations.
example : Continuous radialPath := by fun_prop

example : Measurable radialPath := by fun_prop

-- The law is literally the radial image of three independent bridges.
example : (law : Measure C(unitInterval, ℝ)) =
    (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))).map
      radialPath :=
  coe_law

example : ∀ᵐ e ∂(law : Measure C(unitInterval, ℝ)),
    e 0 = 0 ∧ e 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ e t :=
  ae_endpoints_nonneg

-- The normalization check separating the standard excursion from rescaled laws.
example : (∫ e, e (⟨1 / 2, by norm_num⟩ : unitInterval) ^ 2
    ∂(law : Measure C(unitInterval, ℝ))) = 3 / 4 :=
  integral_eval_half_sq

example : Integrable (fun e : C(unitInterval, ℝ) => e (⟨1 / 2, by norm_num⟩ : unitInterval) ^ 2)
    (law : Measure C(unitInterval, ℝ)) :=
  integrable_eval_half_sq

-- Radius arithmetic: `(3, 4, 0)` has radius `5`.
example (t : unitInterval) :
    radialPath (fun i => ContinuousMap.const unitInterval (![3, 4, 0] i)) t = 5 := by
  rw [radialPath_apply]
  simp only [ContinuousMap.const_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

-- Stage A at the one-point grid `{1/2}`.
example :
    (BrownianBridge.law : Measure C(unitInterval, ℝ)).map
        (fun b (i : Fin 1) => b ((fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval)) i)) =
      (volume : Measure (Fin 1 → ℝ)).withDensity (Identification.bridgeGridDensity
        (fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval))) := by
  refine Identification.map_eval_brownianBridge_eq_withDensity _
    (fun a b hab => (hab.ne (Subsingleton.elim a b)).elim) fun _ => ⟨?_, ?_⟩
  · rw [← Subtype.coe_lt_coe]
    norm_num
  · rw [← Subtype.coe_lt_coe]
    norm_num

-- Stage B at the one-point grid `{1/2}`: the Maxwell-type radial marginal density.
example :
    (law : Measure C(unitInterval, ℝ)).map
        (fun e (i : Fin 1) => e ((fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval)) i)) =
      (volume : Measure (Fin 1 → ℝ)).withDensity (Identification.radialGridDensity
        (fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval))) := by
  refine Identification.map_eval_law_eq_withDensity (n := 0) _
    (fun a b hab => (hab.ne (Subsingleton.elim (α := Fin 1) a b)).elim) fun _ => ⟨?_, ?_⟩
  · rw [← Subtype.coe_lt_coe]
    norm_num
  · rw [← Subtype.coe_lt_coe]
    norm_num

-- The centered rotation is jointly measurable, so its pushforwards are genuine images.
example : Measurable Identification.centeredRotate := Identification.measurable_centeredRotate

-- Stage C at the one-point grid `{1/2}`: the rotated excursion has the bridge marginal.
example :
    ((law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval)).map
        (fun z (i : Fin 1) => Identification.centeredRotate z
          ((fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval)) i)) =
      (volume : Measure (Fin 1 → ℝ)).withDensity (Identification.bridgeGridDensity
        (fun _ : Fin 1 => (⟨1 / 2, by norm_num⟩ : unitInterval))) := by
  refine Identification.map_eval_centeredRotate_eq_withDensity (n := 0) _
    (fun a b hab => (hab.ne (Subsingleton.elim (α := Fin 1) a b)).elim) fun _ => ⟨?_, ?_⟩
  · rw [← Subtype.coe_lt_coe]
    norm_num
  · rw [← Subtype.coe_lt_coe]
    norm_num

-- The path law of the centered rotation, and the identifications.
example : ((law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval)).map
    Identification.centeredRotate = (BrownianBridge.law : Measure C(unitInterval, ℝ)) :=
  Identification.map_centeredRotate_eq_brownianBridge

example : law = VervaatBridge.law := law_eq_vervaatBridge

example : treeLaw = VervaatBridge.treeLaw := treeLaw_eq_vervaatBridge

-- The normalization check transported to the Vervaat law.
example : (∫ e, e (⟨1 / 2, by norm_num⟩ : unitInterval) ^ 2
    ∂(VervaatBridge.law : Measure C(unitInterval, ℝ))) = 3 / 4 := by
  rw [← law_eq_vervaatBridge]
  exact integral_eval_half_sq

-- The tree law is literally the pushforward of the excursion law by the coding of `2 • e`.
example : treeLaw = law.map (fun e => Coding.rootedMeasuredGHSpace ((2 : ℝ) • e)) := rfl

/-- The height-one tent `t ↦ 2 min(t, 1 - t)`. -/
private noncomputable def tent : C(unitInterval, ℝ) where
  toFun t := 2 * min (t : ℝ) (1 - (t : ℝ))
  continuous_toFun := by fun_prop

-- The `2 • e` coding of the height-one tent: the peak is at distance `2` from the root, the
-- endpoint classes coincide, and the mass is `1`.
example : let g := (2 : ℝ) • tent
    dist (Coding.root g) (Coding.projection g ⟨1 / 2, by norm_num⟩) = 2 ∧
      Coding.projection g 0 = Coding.projection g 1 ∧
      (Coding.mass g : Measure (Coding.Space g)) Set.univ = 1 := by
  dsimp only
  have hn (t : unitInterval) : 0 ≤ ((2 : ℝ) • tent) t := by
    change 0 ≤ 2 * (2 * min (t : ℝ) (1 - (t : ℝ)))
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (le_min t.property.1 (sub_nonneg.mpr t.property.2)))
  have h0 : ((2 : ℝ) • tent) 0 = 0 := by
    change 2 * (2 * min (0 : ℝ) (1 - 0)) = 0
    norm_num
  have h1 : ((2 : ℝ) • tent) 1 = 0 := by
    change 2 * (2 * min (1 : ℝ) (1 - 1)) = 0
    norm_num
  refine ⟨?_, Coding.projection_zero_eq_one _ hn h0 h1, measure_univ⟩
  rw [Coding.dist_root_projection _ hn h0]
  change 2 * (2 * min (1 / 2 : ℝ) (1 - 1 / 2)) = 2
  norm_num

end

end BGWTest.StandardBrownianExcursion
