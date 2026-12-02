/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.NonmonotoneNorming
public import BGW.StableTrees.Attraction.Defs

import BGW.StableTrees.Attraction.Norming

/-!
# Aperiodic exact-contour limits at all large sizes

Aperiodicity turns the exact-contour limit theorems along admissible subsequences into
limits at every sufficiently large size. The wrappers retain the arbitrary-norming joint
companions and make the eventual-admissibility witnesses explicit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
open BGW.StableTrees

namespace BGW.StableTrees.ExactContour

open BGW.StableTrees.DiscreteForest
open BGW.Probability.RandomWalk BGW.Probability.RealWalk

private theorem isStableAttracted_ofReal {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    Attraction.IsStableAttracted (stepLaw μ) θ 0 B := by
  refine ⟨hB.index_mem, ?_, (stableLaw θ : Measure ℝ), inferInstance, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
    exact ⟨N, hN⟩
  · intro lam hlam
    exact integral_exp_neg_mul_stableLaw hB.index_mem hlam.le
  · intro f
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hB.converges) f
    refine h.congr' ?_
    filter_upwards [] with n
    have hmap : (scaledSumLaw (realOffspringStepLaw μ) B n : Measure ℝ) =
        (intWalk (stepLaw μ) n).map (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n)
        (sumLaw (castLaw (stepLaw μ)) n : Measure ℝ) = _
      rw [sumLaw_castLaw, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    simp

private theorem exists_stableDomain_ofReal {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) :
    ∃ a : ℕ → ℝ, StableDomain μ θ a := by
  have hatt := isStableAttracted_ofReal hB
  have hmean : mean (stepLaw μ) = 0 := Attraction.mean_stepLaw hc
  have hattm : Attraction.IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) B := by
    rwa [hmean]
  have hcanm := Attraction.Norming.locallimit_i (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩
  have hmono := (Attraction.Norming.locallimit_ii (stepLaw μ)
    (Attraction.stepLaw_lt_neg_one μ) (Attraction.integrable_stepLaw hc) ⟨B, hattm⟩).1
  have hcan : Attraction.IsStableAttracted (stepLaw μ) θ 0
      (Attraction.norming (stepLaw μ) θ) := by
    rwa [hmean] at hcanm
  obtain ⟨a, _, ha⟩ := hcan.exists_stableDomain hc hne hmono
  exact ⟨a, ha⟩

/-- Aperiodic exact-size contour convergence in the paper clock: after some threshold every size
is admissible, and the contour laws at all successive sizes `N+k` tend to the excursion height.
The existing arbitrary admissible-subsequence theorem remains the primary interface. -/
theorem tendsto_exactContourLaw_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hap : Attraction.Aperiodic μ) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → Admissible μ n) ∧
      Tendsto (fun k => (exactTreeLaw μ (N + k)).map (treeContourPath B (N + k) 1)) atTop
        (𝓝 ((excLaw θ).map Prod.snd)) := by
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h hap
  have hn : ∀ n : ℕ, N ≤ n → Admissible μ n := hN
  have hqtop : Tendsto (fun k : ℕ => N + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  exact ⟨N, hn, tendsto_exactContourLaw h hqtop
    (fun k => hn (N + k) (Nat.le_add_right N k))⟩

/-- Aperiodic exact-size joint height/contour convergence in the paper clock, with height at time
`nt` and contour at time `2nt`. In the four joint wrappers, `∃ hn` appears because each wrapped
law takes an `Admissible` proof argument at every evaluated size. -/
theorem tendsto_exactHeightContourLaw_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hap : Attraction.Aperiodic μ) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible μ n,
      Tendsto (fun k => exactHeightContourLaw μ B (N + k) (hn (N + k) (Nat.le_add_right N k)))
        atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h hap
  have hn : ∀ n : ℕ, N ≤ n → Admissible μ n := hN
  have hqtop : Tendsto (fun k : ℕ => N + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  exact ⟨N, hn, tendsto_exactHeightContourLaw h hqtop
    (fun k => hn (N + k) (Nat.le_add_right N k))⟩

/-- Aperiodic exact-size joint convergence using the library contour clock `2(n-1)t`, with the
same height normalization and diagonal excursion-height limit as in the paper clock. -/
theorem tendsto_exactHeightLibContourLaw_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hap : Attraction.Aperiodic μ) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible μ n,
      Tendsto (fun k => exactHeightLibContourLaw μ B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h hap
  have hn : ∀ n : ℕ, N ≤ n → Admissible μ n := hN
  have hqtop : Tendsto (fun k : ℕ => N + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  exact ⟨N, hn, tendsto_exactHeightLibContourLaw h hqtop
    (fun k => hn (N + k) (Nat.le_add_right N k))⟩

/-- The arbitrary attracted-norming companion of aperiodic exact-size joint paper-clock
convergence. It retains criticality, nondegeneracy and real stable attraction, adding only
aperiodicity to replace the admissible subsequence by all sufficiently large sizes. -/
theorem tendsto_exactHeightContourLaw_of_attracted_of_aperiodic
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hap : Attraction.Aperiodic μ) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible μ n,
      Tendsto (fun k => exactHeightContourLaw μ B (N + k) (hn (N + k) (Nat.le_add_right N k)))
        atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨a, ha⟩ := exists_stableDomain_ofReal hc hne hB
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually ha hap
  have hn : ∀ n : ℕ, N ≤ n → Admissible μ n := hN
  have hqtop : Tendsto (fun k : ℕ => N + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  exact ⟨N, hn, tendsto_exactHeightContourLaw_of_attracted hc hne hB hqtop
    (fun k => hn (N + k) (Nat.le_add_right N k))⟩

/-- The arbitrary attracted-norming companion of aperiodic exact-size joint convergence in the
library contour clock. Every hypothesis of the wrapped theorem is retained; only the admissible
subsequence is replaced by eventual admissibility from aperiodicity. -/
theorem tendsto_exactHeightLibContourLaw_of_attracted_of_aperiodic
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hap : Attraction.Aperiodic μ) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible μ n,
      Tendsto (fun k => exactHeightLibContourLaw μ B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨a, ha⟩ := exists_stableDomain_ofReal hc hne hB
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually ha hap
  have hn : ∀ n : ℕ, N ≤ n → Admissible μ n := hN
  have hqtop : Tendsto (fun k : ℕ => N + k) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  exact ⟨N, hn, tendsto_exactHeightLibContourLaw_of_attracted hc hne hB hqtop
    (fun k => hn (N + k) (Nat.le_add_right N k))⟩

end BGW.StableTrees.ExactContour
