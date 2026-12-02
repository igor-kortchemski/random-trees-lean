/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeLocal
public import BGW.StableTrees.LeafConditioning.LocalEstimates.SizeTailKernel
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.Attraction.TransformConvergence

/-!
# Moving forest counts

The moving-count form of the finite marked-forest local estimate. The mathematical source is
[Kortchemski2012], §8. Proof adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralAFunctional/TreeMoving.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk
open scoped ENNReal Topology

noncomputable section

/-- Marked exploration scales along `u` and `q` have the stable regular-variation ratio.
The scale at `q` is the `⌊q / μ(A)⌋₊` norming, and `s` is positive. -/
theorem markScale_ratio {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {u q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {s : ℝ} (hs : 0 < s)
    (hu : Tendsto (fun k => (u k : ℝ) / q k) atTop (𝓝 s)) :
    Tendsto (fun k => markScale μ A θ (u k) / markScale μ A θ (q k)) atTop
      (𝓝 (s ^ (1 / θ))) := by
  have hne := hDA.choose_spec.nondegenerate
  have hcan := Coding.Norming.isRealStableAttracted_norming hc hne hDA
  have ht := hu.pos_mul_atTop hs (tendsto_natCast_atTop_atTop.comp hq)
  have he : ∀ᶠ k in atTop, ((u k : ℝ) / q k) * q k = u k := by
    filter_upwards [hq.eventually_ne_atTop 0] with k hk
    have hn : (q k : ℝ) ≠ 0 := by exact_mod_cast hk
    field_simp
  have hutop : Tendsto u atTop atTop := tendsto_natCast_atTop_iff.mp (ht.congr' he)
  have hr := GeneralAInf.BlockStable.norming_floor_ratio hc hne hDA hA
  have hm : 0 < (μ.toMeasure A).toReal ^ (1 / θ) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hA (measure_ne_top _ _)) _
  have ht := ((hcan.tendsto_norming_ratio hs hq hu).mul (hr.comp hq)).div
    (hr.comp hutop) hm.ne'
  rw [mul_div_cancel_right₀ _ hm.ne'] at ht
  apply ht.congr'
  filter_upwards [hutop.eventually hcan.pos, hq.eventually hcan.pos,
    ((markScale_atTop hc hne hDA hA).comp hq).eventually (eventually_gt_atTop 0),
    ((markScale_atTop hc hne hDA hA).comp hutop).eventually (eventually_gt_atTop 0)]
    with k hBu hBq hbq hbu
  dsimp only [Pi.div_apply, Function.comp_def, markScale] at *
  field_simp [hBu.ne', hBq.ne', hbu.ne', hbq.ne']

/-- Moving finite-forest local limit with reference count `q`, remaining-mark count `u`, and
pending endpoint `j`. The integer residue and eventual positive range are retained exactly.
The limit has the lattice factor and the scaled Kendall kernel
`LeafConditioning.qKernel θ s x = (x / s) * p_s(-x)`, which equals the canonical
`BGW.StableTrees.qKernel θ s x` by `LeafConditioning.qKernel_eq_stableTrees_qKernel`. -/
theorem moving_forest_limit {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {u q j : ℕ → ℕ} (hq : Tendsto q atTop atTop) {s x : ℝ} (hs : 0 < s)
    (hu : Tendsto (fun k => (u k : ℝ) / q k) atTop (𝓝 s))
    (hx : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (q k)) atTop (𝓝 x))
    (hj : ∀ᶠ k in atTop, 1 ≤ j k)
    (hres : ∀ᶠ k in atTop, (arithFactor μ A : ℤ) ∣ (u k : ℤ) - j k) :
    Tendsto (fun k => (q k : ℝ) *
      (forestLaw μ (j k)).real (markedForestEvent A (j k) (u k))) atTop
      (𝓝 ((arithFactor μ A : ℝ) * LeafConditioning.qKernel θ s x)) := by
  have hut : Tendsto u atTop atTop := tendsto_natCast_atTop_iff.mp
    ((tendsto_natCast_atTop_atTop.comp hq).num hs hu)
  have hscale := markScale_ratio hc hDA hA hq hs hu
  have hsp : 0 < s ^ (1 / θ) := Real.rpow_pos_of_pos hs _
  have hy : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (u k)) atTop
      (𝓝 (x / s ^ (1 / θ))) := by
    have ht := hx.div hscale hsp.ne'
    apply ht.congr'
    filter_upwards [((markScale_atTop hc hne hDA hA).comp hq).eventually
      (eventually_gt_atTop 0)] with k hk
    change 0 < markScale μ A θ (q k) at hk
    dsimp only [Pi.div_apply]
    field_simp [hk.ne']
  have ht := moving_forest_reference hc hne hDA hA hut hs hj hres hy hu
  convert ht using 1
  congr 1
  rw [LocalEstimates.SizeTailKernel.qKernel_scaling hs,
    LeafConditioning.qKernel_one, Real.rpow_neg hs.le]
  simp only [q₁, div_eq_mul_inv, one_mul]
  ring

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
