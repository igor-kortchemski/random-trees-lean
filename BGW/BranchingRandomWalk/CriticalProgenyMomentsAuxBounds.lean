/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxTree
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLaplace

/-!
# Comparison bounds for the critical binary exit counts
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

local notation "R" => sharedShiftCriticalBinaryLawAux

private theorem lintegral_root_two {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, ∑ i : Fin 2, g (r.2 i.val) ∂R) = ∫⁻ u, g u ∂intensity R := by
  rw [lintegral_intensity R hg]
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  have hR : ∀ᵐ r ∂R, r.1 = 2 := by
    rw [← ae_map_iff measurable_fst.aemeasurable hs, criticalBinary_count_map_aux,
      ae_dirac_iff hs]
  apply lintegral_congr_ae
  filter_upwards [hR] with r hr
  rcases r with ⟨k, d⟩
  change k = 2 at hr
  subst k
  rfl

private theorem lintegral_tilted_step (b : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (b + u))) * g u ∂intensity R) =
      ENNReal.ofReal (Real.exp (ρ * b)) * ∫⁻ u, g u ∂Q := by
  change _ = ENNReal.ofReal (Real.exp (ρ * b)) * ∫⁻ u, g u ∂tiltedStepLaw R ρ
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one R exponentialIntensity_binary,
    weightedIntensity, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro u
  rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 3
  ring

private theorem exitCount_mono (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) : Monotone fun n => exitCount box exit edge n x ω := by
  intro n m hnm
  unfold exitCount
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

private theorem lintegral_tsum_exit_le (box exit : Set ℝ)
    (edge : ℝ → Reproduction → ℕ → Prop) (x : ℝ) {b : ℝ≥0∞}
    (hm : ∀ n, Measurable (exitCount box exit edge n x))
    (hb : ∀ n, (∫⁻ ω, exitCount box exit edge n x ω ∂P) ≤ b) :
    (∫⁻ ω, ∑' n, ((testedGeneration ω (ExitAt box exit edge x ω) n).card : ℝ≥0∞) ∂P) ≤ b := by
  simp_rw [← iSup_exitCount]
  rw [lintegral_iSup hm (fun _ _ hnm ω => exitCount_mono box exit edge x ω hnm)]
  exact iSup_le hb

private theorem lintegral_children_sum
    {C : ℝ → ReproductionField → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × ReproductionField => C p.1 p.2)) (x : ℝ) :
    (∫⁻ ω, ∑ i : Fin 2, C (x + (ω []).2 i.val) (subfield ω (i.val + 1)) ∂P) =
      ∫⁻ r, ∑ i : Fin 2, (∫⁻ ω, C (x + r.2 i.val) ω ∂P) ∂R := by
  let F (p : Reproduction × (Fin 2 → ReproductionField)) :=
    ∑ i : Fin 2, C (x + p.1.2 i.val) (p.2 i)
  have hF : Measurable F := by
    apply Finset.measurable_fun_sum
    intro i _
    have hi : Measurable (fun p : Reproduction × (Fin 2 → ReproductionField) =>
        (x + p.1.2 i.val, p.2 i)) := by fun_prop
    exact hm.comp hi
  calc
    _ = ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin 2 => P) ∂R :=
      lintegral_splitField hF
    _ = _ := by
      apply lintegral_congr
      intro r
      let g := fun i : Fin 2 => C (x + r.2 i.val)
      have hg (i : Fin 2) : Measurable (g i) := hm.comp
        (measurable_const.prodMk measurable_id)
      change (∫⁻ f, ∑ i : Fin 2, g i (f i) ∂(Measure.pi fun _ : Fin 2 => P)) = _
      have hg' (i : Fin 2) : Measurable (fun f : Fin 2 → ReproductionField => g i (f i)) :=
        (hg i).comp (measurable_pi_apply i)
      rw [lintegral_finsetSum _ (fun i _ => hg' i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← lintegral_map (hg i) (measurable_pi_apply i),
        (measurePreserving_eval (fun _ : Fin 2 => P) i).map_eq]

private theorem lintegral_exitCount_unmarked_le
    {box exit : Set ℝ} (hdisj : Disjoint box exit)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount box exit (fun _ _ _ => True) n p.1 p.2))
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hterm : ∀ x ∈ exit, 1 ≤ F x)
    (hstep : ∀ x ∈ box, (∫⁻ u, F (x + u) ∂intensity R) ≤ F x) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount box exit (fun _ _ _ => True) n x ω ∂P) ≤ F x := by
  let C := exitCount box exit (fun _ _ _ => True)
  have hbase (x : ℝ) : (if x ∈ exit then 1 else 0) ≤ F x := by
    by_cases hx : x ∈ exit
    · simpa [hx] using hterm x hx
    · simp [hx]
  induction n generalizing x with
  | zero => simpa only [exitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ box
    · have hnx : x ∉ exit := disjoint_left.mp hdisj hx
      have hC : (fun ω => C (n + 1) x ω) =ᵐ[P] fun ω =>
          ∑ i : Fin 2, C n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitCount_succ n x ω (hω []), hx, hnx]
      rw [lintegral_congr_ae hC]
      change (∫⁻ ω, ∑ i : Fin 2, C n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) ∂P) ≤ _
      have he := lintegral_children_sum (C := C n) (hm n) x
      rw [he]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ => ih (x + r.2 i.val)).trans ?_
      have hFx : Measurable (fun u => F (x + u)) := hF.comp
        (measurable_const.add measurable_id)
      rw [lintegral_root_two hFx]
      exact hstep x hx
    · have hC : (fun ω => C (n + 1) x ω) =ᵐ[P]
          fun _ => if x ∈ exit then 1 else 0 := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitCount_succ n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

end BGW.BranchingRandomWalk.CriticalProgenyMoments
