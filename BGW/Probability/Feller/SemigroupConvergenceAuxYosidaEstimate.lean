/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxYosida

/-!
# Private Yosida approximation estimates for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem yosida_op (T : ContractionSemigroup X) {lam : ℝ} (hL : 0 < lam)
    {f g : X} (h : HasGenerator T f g) (t : ℝ≥0) :
    yosida T hL (T.op t f) = T.op t (yosida T hL f) := by
  rw [yosida_apply_generator T hL (hasGenerator_op T h t),
    yosida_apply_generator T hL h, resolvent_commutes_op, map_smul]

private theorem norm_orbit_sub_yosidaExp_le (T : ContractionSemigroup X) {lam : ℝ}
    (hL : 0 < lam) {f g : X} (h : HasGenerator T f g) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbitReal T f t - yosidaExp T hL t f‖ ≤ t * ‖g - yosida T hL f‖ := by
  let F : ℝ → X := fun s => yosidaExp T hL (t - s) (orbitReal T f s)
  let F' : ℝ → X := fun s => yosidaExp T hL (t - s)
    (T.op s.toNNReal g - yosida T hL (orbitReal T f s))
  have hderiv : ∀ s ∈ Ico 0 t, HasDerivWithinAt F (F' s) (Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have he : HasDerivAt (fun r => yosidaExp T hL (t - r))
        (-(yosida T hL * yosidaExp T hL (t - s))) s := by
      have hinner := (hasDerivAt_id s).const_sub t
      convert (hasDerivAt_boundedExp (yosida T hL) (t - s)).scomp s hinner using 1 <;>
        simp [yosidaExp, Function.comp_def]
    have hd := he.hasDerivWithinAt.clm_apply (hasDerivWithinAt_orbitReal h hs0)
    apply HasDerivWithinAt.Ici_of_Ioi
    refine hd.congr_deriv ?_
    have hcomm : yosida T hL * yosidaExp T hL (t - s) =
        yosidaExp T hL (t - s) * yosida T hL := (commute_boundedExp _ _).eq
    rw [hcomm]
    simp only [F', orbitReal, map_sub, neg_apply, mul_apply_eq_comp]
    abel
  have hcont : ContinuousOn F (Icc 0 t) := by
    apply ContinuousOn.clm_apply
    · exact (continuous_boundedExp _).comp_continuousOn
        (continuousOn_const.sub continuousOn_id)
    · exact (continuous_orbitReal T f).continuousOn
  have hbound : ∀ s ∈ Ico 0 t, ‖F' s‖ ≤ ‖g - yosida T hL f‖ := by
    intro s hs
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
    calc
      ‖F' s‖ ≤ ‖yosidaExp T hL (t - s)‖ *
          ‖T.op s.toNNReal g - yosida T hL (orbitReal T f s)‖ :=
        (yosidaExp T hL (t - s)).le_opNorm _
      _ ≤ 1 * ‖T.op s.toNNReal g - yosida T hL (orbitReal T f s)‖ := by
        gcongr
        exact yosidaExp_norm_le T hL hts
      _ = ‖T.op s.toNNReal g - yosida T hL (orbitReal T f s)‖ := one_mul _
      _ = ‖T.op s.toNNReal (g - yosida T hL f)‖ := by
        rw [map_sub, orbitReal, yosida_op T hL h]
      _ ≤ ‖g - yosida T hL f‖ := apply_norm_le T _ _
  have hmain := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound t
    (right_mem_Icc.mpr ht)
  simpa only [F, sub_self, yosidaExp_zero, ContinuousLinearMap.id_apply, sub_zero,
    zero_sub, neg_zero, zero_add, orbitReal, Real.toNNReal_zero, op_zero_apply,
    mul_comm] using hmain

private theorem yosida_tendsto_generator (T : ContractionSemigroup X) {f g : X}
    (h : HasGenerator T f g) :
    Tendsto (fun n : ℕ => yosida T (show 0 < (n : ℝ) + 1 by positivity) f)
      atTop (𝓝 g) := by
  simp_rw [yosida_apply_generator T _ h]
  exact resolvent_tendsto_smul T g

private theorem norm_orbit_sub_yosidaExp_le_of_resolvent (T : ContractionSemigroup X)
    {lam μ : ℝ} (hL : 0 < lam) (hμ : 0 < μ) (f : X) {t : ℝ} (ht : 0 ≤ t) :
    ‖orbitReal T f t - yosidaExp T hL t f‖ ≤
      2 * ‖f - μ • resolvent T hμ f‖ + t *
        ‖μ • (μ • resolvent T hμ f - f) -
          yosida T hL (μ • resolvent T hμ f)‖ := by
  let y := μ • resolvent T hμ f
  let g := μ • (μ • resolvent T hμ f - f)
  have hg : HasGenerator T y g :=
    hasGenerator_smul T (hasGenerator_resolvent T hμ f) μ
  calc
    ‖orbitReal T f t - yosidaExp T hL t f‖ =
        ‖(orbitReal T f t - orbitReal T y t) +
          (orbitReal T y t - yosidaExp T hL t y) +
          (yosidaExp T hL t y - yosidaExp T hL t f)‖ := by
      congr 1
      abel
    _ ≤ ‖orbitReal T f t - orbitReal T y t‖ +
          ‖orbitReal T y t - yosidaExp T hL t y‖ +
          ‖yosidaExp T hL t y - yosidaExp T hL t f‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖f - y‖ + t * ‖g - yosida T hL y‖ + ‖f - y‖ := by
      gcongr
      · rw [orbitReal, orbitReal, ← map_sub]
        exact apply_norm_le T _ _
      · exact norm_orbit_sub_yosidaExp_le T hL hg ht
      · rw [← map_sub, norm_sub_rev]
        exact yosidaExp_apply_norm_le T hL ht _
    _ = 2 * ‖f - y‖ + t * ‖g - yosida T hL y‖ := by ring

end BGW.Probability.Feller.TrotterKatoConvergence
