/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LadderJumpEstimate
import BGW.Probability.PoissonCharacterizationLaw
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Private Lévy-count input for record-prefix scores

The Brownian centering constant tends to zero at parameter two, and disjoint stable record windows
have independent Poisson counts with a finite weighted-count law.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

private theorem tendsto_levyConst_at_two :
    Tendsto BGW.Probability.Stable.levyConst (𝓝[<] 2) (𝓝 0) := by
  let F (θ : ℝ) := θ * (θ - 1) * (2 - θ) / Real.Gamma (2 - θ + 1)
  have hG : ContinuousAt (fun θ : ℝ => Real.Gamma (2 - θ + 1)) 2 := by
    have harg : ContinuousAt (fun θ : ℝ => 2 - θ + 1) 2 := by fun_prop
    have hΓ : ContinuousAt Real.Gamma ((fun θ : ℝ => 2 - θ + 1) 2) := by
      simpa using (Real.hasDerivAt_Gamma_of_pos one_pos).continuousAt
    exact hΓ.comp (f := fun θ : ℝ => 2 - θ + 1) (g := Real.Gamma) harg
  have hF : ContinuousAt F 2 := by
    have hn : ContinuousAt (fun θ : ℝ => θ * (θ - 1) * (2 - θ)) 2 := by fun_prop
    exact hn.div hG (by simp [Real.Gamma_one])
  have hl : Tendsto F (𝓝[<] 2) (𝓝 (F 2)) :=
    hF.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : F 2 = 0 := by simp [F]
  rw [h0] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds]
    with θ hθ hθ₁
  have hθ₂ : θ < 2 := hθ
  dsimp [F]
  rw [BGW.Probability.Stable.levyConst_eq hθ₁ hθ₂,
    Real.Gamma_add_one (sub_ne_zero.mpr hθ₂.ne')]
  have hΓ := (Real.Gamma_pos_of_pos (sub_pos.mpr hθ₂)).ne'
  field_simp [hΓ, sub_ne_zero.mpr hθ₂.ne']


private theorem map_weightedCount_ladder {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) {k : ℕ}
    (A : Fin k → Set (ℝ × ℝ)) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, ladderMarkMeasure θ (A i) < ⊤)
    (s t : Fin k → ℝ≥0) (hst : ∀ i, s i ≤ t i)
    (hdisj : Pairwise (Function.onFun Disjoint fun i => Ioc (s i) (t i) ×ˢ A i))
    (w : Fin k → ℝ) :
    (stableLocalLaw θ : Measure DLoc).map (fun f => ∑ i, w i *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f) (Ioc (s i) (t i) ×ˢ A i)
          : ℝ)) =
      (Measure.pi (fun i => poissonMeasure
        ((t i - s i) * (ladderMarkMeasure θ (A i)).toNNReal))).map
        (fun n => ∑ i, w i * (n i : ℝ)) := by
  let P : Measure DLoc := stableLocalLaw θ
  let ξ := supremumJumpPointMeasure θ
  let N (f : DLoc) (i : Fin k) := BGW.Probability.natCount (ξ f) (Ioc (s i) (t i) ×ˢ A i)
  let F (n : Fin k → ℕ) : ℝ := ∑ i, w i * (n i : ℝ)
  have hξ := isTimeSimpleLevy_supremumJumpPointMeasure hθ
  have hN : Measurable N := Measurable.of_eval (fun i =>
    BGW.Probability.measurable_natCount hξ.measurable (BGW.Probability.measurable_box (hA i)))
  have hF : Measurable F := by
    refine Finset.measurable_sum _ fun i _ => ?_
    have hcast : Measurable (fun n : ℕ => (n : ℝ)) := Measurable.of_discrete
    exact measurable_const.mul (hcast.comp (measurable_pi_apply i))
  change P.map (F ∘ N) = _
  have hcount := BGW.Probability.counts_poisson_independent hξ A
    (fun i => isFiniteRate_supremumJumpPointMeasure hθ (hA i) (hfin i)) s t hst hdisj
  have hrate (i : Fin k) := markRate_supremumJumpPointMeasure hθ (hA i) (hfin i)
  rw [← Measure.map_map hF hN, hcount]
  simp only [F, hrate]

end BGW.Looptrees.LooptreeBrownianLimit
