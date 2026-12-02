/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockLocal
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSeries
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
import BGW.StableTrees.LeafConditioning.LeafMass.YLaw
import BGW.StableTrees.Attraction.TransformConvergence

/-!
# Marked-tree and finite-forest local asymptotics

Local estimates on finite marked events, moving-forest forms used by prefix arguments, and
normalized asymptotics of the finite-tree marked-count denominator. The mathematical source is
[Kortchemski2012], §8.

Proof adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralAFunctional/TreeLocal.lean`. The moving range reduction uses
the norming ratio, and positive mark mass for the normalized tree limit is derived from the
unbounded admissible sequence.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk
open scoped ENNReal Topology

noncomputable section

/-- Canonical exploration scale at marked count `n`, using `⌊n / μ(A)⌋₊`.
Here `μ(A)` is converted with `ENNReal.toReal`; at null mark mass or `n = 0`, the value is
`norming (stepLaw μ) θ 0`. Stable attraction and positive mark mass are hypotheses of
`markScale_atTop`; stable attraction at the supplied index is sufficient for divergence.
For fair-binary full marks, the scale grows like `√(n / 2)` at every supplied `θ`, because
the finite-variance branch ignores `θ`. -/
noncomputable def markScale (μ : PMF ℕ) (A : Set ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  norming (stepLaw μ) θ ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊

/-- At positive mark mass, the canonical exploration scale tends to infinity. -/
theorem markScale_atTop {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    Tendsto (markScale μ A θ) atTop atTop := by
  obtain ⟨hp, _, _⟩ := GeneralAInf.BlockStable.blockStep_firstMoment hc hA
  let := hp
  exact TransformConvergence.tendsto_atTop (blockStep μ A)
    (GeneralAInf.BlockStable.blockStep_isStableAttracted hc hne hDA hA)

/-- Finite-event form of the uniform estimate in [Kortchemski2012], §8.
One `N` serves every `1 ≤ j ≤ α * norming (stepLaw μ) θ n`. The approximation uses
the scale at `⌊n / μ(A)⌋₊`, the arithmetic factor, and integer divisibility of `n - j`.
-/
theorem forest_local {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ j : ℕ, 1 ≤ j →
      (j : ℝ) ≤ α * norming (stepLaw μ) θ n →
      |(n : ℝ) * (forestLaw μ j).real (markedForestEvent A j n) -
        (if (arithFactor μ A : ℤ) ∣ (n : ℤ) - j then
          (arithFactor μ A : ℝ) * q₁ θ (j / markScale μ A θ n) else 0)| ≤ ε := by
  obtain ⟨N, hN⟩ := GeneralAInf.BlockLocal.forest_zetaA_local_limit_uniform
    hc hne hDA hA hα hε
  refine ⟨N, fun n hn j hj hjb => ?_⟩
  change |(n : ℝ) * ((Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
      (markedForestEvent A j n)).toReal -
    (if (arithFactor μ A : ℤ) ∣ (n : ℤ) - j then
      (arithFactor μ A : ℝ) * q₁ θ (j / markScale μ A θ n) else 0)| ≤ ε
  rw [measure_congr (markedForestEvent_ae μ hc hne A j n)]
  exact hN n hn j hj hjb

/-- Moving finite-forest local asymptotics with eventual positivity and residue hypotheses. -/
theorem moving_forest_local {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {u j : ℕ → ℕ} (hu : Tendsto u atTop atTop) {y : ℝ}
    (hj : ∀ᶠ k in atTop, 1 ≤ j k)
    (hres : ∀ᶠ k in atTop, (arithFactor μ A : ℤ) ∣ (u k : ℤ) - j k)
    (hy : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (u k)) atTop (𝓝 y)) :
    Tendsto (fun k => (u k : ℝ) *
      (forestLaw μ (j k)).real (markedForestEvent A (j k) (u k))) atTop
      (𝓝 ((arithFactor μ A : ℝ) * q₁ θ y)) := by
  have hmass : 0 < (μ.toMeasure A).toReal :=
    ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hcRatio : 0 < (μ.toMeasure A).toReal ^ (1 / θ) :=
    Real.rpow_pos_of_pos hmass _
  have hratio : Tendsto (fun k => norming (stepLaw μ) θ (u k) /
      markScale μ A θ (u k)) atTop
      (𝓝 ((μ.toMeasure A).toReal ^ (1 / θ))) := by
    exact (GeneralAInf.BlockStable.norming_floor_ratio hc hne hDA hA).comp hu
  have hms := (markScale_atTop hc hne hDA hA).comp hu
  have hmspos : ∀ᶠ k in atTop, 0 < markScale μ A θ (u k) :=
    hms.eventually_gt_atTop 0
  have hnpos : ∀ᶠ k in atTop, 0 < norming (stepLaw μ) θ (u k) := by
    filter_upwards [hratio.eventually (eventually_gt_nhds hcRatio), hmspos] with k hk hmk
    rw [← div_mul_cancel₀ (norming (stepLaw μ) θ (u k)) hmk.ne']
    exact mul_pos hk hmk
  have hfrac : Tendsto (fun k => (j k : ℝ) / norming (stepLaw μ) θ (u k)) atTop
      (𝓝 (y / ((μ.toMeasure A).toReal ^ (1 / θ)))) := by
    have ht := hy.div hratio hcRatio.ne'
    apply ht.congr'
    filter_upwards [hmspos] with k hk
    dsimp only [Pi.div_apply]
    field_simp
  let α := |y / ((μ.toMeasure A).toReal ^ (1 / θ))| + 1
  have hα : 0 < α := by dsimp [α]; positivity
  have hjbound : ∀ᶠ k in atTop, 1 ≤ j k ∧
      (j k : ℝ) ≤ α * norming (stepLaw μ) θ (u k) := by
    have hlt := hfrac.eventually (eventually_lt_nhds
      (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
    filter_upwards [hj, hnpos, hlt] with k hjk hnk hfrack
    refine ⟨hjk, ?_⟩
    exact ((div_lt_iff₀ hnk).mp hfrack).le
  obtain ⟨a, ha⟩ := hDA
  have herr : Tendsto (fun k => (u k : ℝ) *
      (forestLaw μ (j k)).real (markedForestEvent A (j k) (u k)) -
        (arithFactor μ A : ℝ) * q₁ θ ((j k : ℝ) / markScale μ A θ (u k)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := forest_local hc hne ⟨a, ha⟩ hA hα (half_pos hε)
    filter_upwards [hu.eventually_ge_atTop N, hjbound, hres] with k hk hjk hrk
    rw [Real.dist_eq, sub_zero]
    have hh := hN (u k) hk (j k) hjk.1 hjk.2
    rw [ite_eq_left hrk] at hh
    exact hh.trans_lt (half_lt_self hε)
  have hcont : Continuous (q₁ θ) := by
    unfold q₁
    exact continuous_id.mul ((Scalar.continuous_stableDensity ha.alpha_mem).comp continuous_neg)
  have ht := herr.add ((hcont.tendsto y).comp hy |>.const_mul (arithFactor μ A : ℝ))
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht

/-- Moving finite-forest local asymptotics normalized by a different reference count.
The event still uses `u k`. Since `u k / v k → s > 0`, `v k` is eventually positive and the limit
is divided by `s`; the totalized quotient at `v k = 0` is therefore harmless. -/
theorem moving_forest_reference {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0)
    {u j v : ℕ → ℕ} (hu : Tendsto u atTop atTop) {y s : ℝ} (hs : 0 < s)
    (hj : ∀ᶠ k in atTop, 1 ≤ j k)
    (hres : ∀ᶠ k in atTop, (arithFactor μ A : ℤ) ∣ (u k : ℤ) - j k)
    (hy : Tendsto (fun k => (j k : ℝ) / markScale μ A θ (u k)) atTop (𝓝 y))
    (hsu : Tendsto (fun k => (u k : ℝ) / v k) atTop (𝓝 s)) :
    Tendsto (fun k => (v k : ℝ) *
      (forestLaw μ (j k)).real (markedForestEvent A (j k) (u k))) atTop
      (𝓝 ((arithFactor μ A : ℝ) * q₁ θ y / s)) := by
  have ht := (moving_forest_local hc hne hDA hA hu hj hres hy).div hsu hs.ne'
  apply ht.congr'
  filter_upwards [hu.eventually_ne_atTop 0, hsu.eventually (eventually_gt_nhds hs)] with k huk hvk
  have hu0 : (u k : ℝ) ≠ 0 := by exact_mod_cast huk
  have hv0 : (v k : ℝ) ≠ 0 := by
    intro hv
    rw [hv, div_zero] at hvk
    exact (lt_irrefl _ hvk)
  dsimp only [Pi.div_apply]
  field_simp

/-- Exact identity between finite marked-tree mass and the block-walk atom for `n ≥ 1`.
At null mark mass, both sides vanish for every `n ≥ 1`. -/
theorem n_mul_markedMass {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * markedMass μ A n = intWalkProb (blockStep μ A) n (-1) := by
  rw [markedMass_eq_zetaAProb μ hc hne]
  change (n : ℝ) * (bienaymeLaw μ.toMeasure {T | zetaA A T = (n : ℕ∞)}).toReal = _
  have he : n = (n - 1) + 1 := by omega
  rw [he, GeneralA.MarkedSeries.zetaA_blockLaw hc hne A (n - 1),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change ((n - 1 + 1 : ℕ) : ℝ) * (((n - 1 + 1 : ℕ) : ℝ)⁻¹ *
    intWalkProb (blockStep μ A) (n - 1 + 1) (-1)) = _
  have hn0 : ((n - 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Normalized finite marked-tree mass along an arbitrary unbounded admissible sequence. -/
theorem normalized_markedMass_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k)) :
    Tendsto (fun k => (q k : ℝ) * markScale μ A θ (q k) * markedMass μ A (q k)) atTop
      (𝓝 ((arithFactor μ A : ℝ) * Scalar.stableDensity θ 0)) := by
  have hA : μ.toMeasure A ≠ 0 := measure_ne_zero_of_sequence hc hne hqtop hq
  let ν := blockStep μ A
  obtain ⟨hp, hi, hm⟩ := GeneralAInf.BlockStable.blockStep_firstMoment hc hA
  let := hp
  change mean ν = 0 at hm
  have hattr : IsStableAttracted ν θ (mean ν) (markScale μ A θ) := by
    rw [hm]
    exact GeneralAInf.BlockStable.blockStep_isStableAttracted hc hne hDA hA
  have hmono := GeneralAInf.BlockStable.monotone_norming_floor hc hne hDA hA
  obtain ⟨hspan, hsupp⟩ := GeneralA.MarkedSpan.blockLaw_span hc hne hA
  have herr : Tendsto (fun k => markScale μ A θ (q k) * intWalkProb ν (q k) (-1) -
      (arithFactor μ A : ℝ) * Scalar.stableDensity θ (-1 / markScale μ A θ (q k)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract ν hi hspan (-1) hsupp hmono
      hattr (half_pos hε)
    filter_upwards [hqtop.eventually_ge_atTop N] with k hk
    have hd : (arithFactor μ A : ℤ) ∣ (-1 : ℤ) - (q k : ℤ) * (-1) := by
      convert admissible_dvd hc hne (hq k) using 1
      ring
    have hh := hN (q k) hk (-1)
    simp only [hm, mul_zero, sub_zero, ite_eq_left hd, Int.cast_neg, Int.cast_one] at hh
    rw [Real.dist_eq, sub_zero]
    exact hh.trans_lt (half_lt_self hε)
  have harg : Tendsto (fun k => (-1 : ℝ) / markScale μ A θ (q k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((markScale_atTop hc hne hDA hA).comp hqtop)
  have ht := herr.add (((Scalar.continuous_stableDensity hattr.alpha_mem).tendsto 0).comp harg
    |>.const_mul (arithFactor μ A : ℝ))
  simp only [Function.comp_def, sub_add_cancel, zero_add] at ht
  apply ht.congr'
  filter_upwards [hqtop.eventually_ge_atTop 1] with k hk
  rw [← n_mul_markedMass hc hne A hk]
  ring

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
