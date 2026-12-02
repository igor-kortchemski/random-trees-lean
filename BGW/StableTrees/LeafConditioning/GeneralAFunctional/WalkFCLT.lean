/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkClockAll
import BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The arbitrary-mark clocked-walk FCLT

The first-hit clock specializes the shared clocked-walk supplier. Borel--Cantelli and the
all-positive-mass deviation estimate give its strong ratio law. Marking exactly the leaves recovers
the original leaf clock and path.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees
open scoped ENNReal Topology

noncomputable section

/-- The arbitrary-mark natural-valued clock at real parameter `u`. At `⌊u⌋₊ = 0` the result is
the genuine zero hit. If `A` is empty and `⌊u⌋₊ > 0`, the missing hit gives `aMarkTime`'s junk
value zero. -/
def aClock (A : Set ℕ) (ω : ℕ → ℕ) (u : ℝ) : ℕ :=
  aMarkTime A ⌊u⌋₊ ω

/-- The arbitrary-mark clock is measurable at each real parameter. -/
theorem measurable_aClock (A : Set ℕ) (u : ℝ) :
    Measurable (fun ω : ℕ → ℕ => aClock A ω u) := by
  exact measurable_aMarkTime A ⌊u⌋₊

/-- The arbitrary-mark clocked path reuses the shared clocked path with the first-hit clock.
Missing hits retain the clock's junk zero. If `p ≤ 0`, natural floor selects `B 0`. A zero clock
or zero normalizer gives the zero path; this definition assigns no probabilistic meaning to
these boundary values. -/
def aClockPath (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : ℕ → ℕ) : Skorokhod.D a ℝ :=
  _root_.BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk.clockedPath
    (aMarkTime A) p B n ha ω

/-- The marked clocked path is definitionally the shared path at the first-hit clock. -/
theorem aClockPath_eq_clockedPath (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    aClockPath A p B n ha =
      _root_.BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk.clockedPath
        (aMarkTime A) p B n ha := by
  rfl

/-- The arbitrary-mark clocked path is measurable for every fixed `n`. -/
theorem measurable_aClockPath (A : Set ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) : Measurable (aClockPath A p B n ha) := by
  exact ClassicalLimits.ClockedWalk.measurable_clockedPath
    (fun m => measurable_aMarkTime A m) p B n ha

private theorem ae_tendsto_aClock_ratio (μ : PMF ℕ) (A : Set ℕ) (hA : μ.toMeasure A ≠ 0) :
    ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun m : ℕ => (aMarkTime A m ω : ℝ) / m) atTop
        (𝓝 (1 / (μ.toMeasure A).toReal)) := by
  let bad : ℕ → Set (ℕ → ℕ) := fun m =>
    {ω | (¬ ∃ k, IsAMarkTime A m ω k) ∨ ∃ k, IsAMarkTime A m ω k ∧
      1 / (m : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / m - 1 / (μ.toMeasure A).toReal|}
  have hs : Summable (fun m => (walkLawPM μ).toMeasure.real (bad m)) :=
    (LeafConcentration.OeLemmas.IsOe.tail (by norm_num) (fun _ => measureReal_nonneg)
      (isOe_aMarkTime_ratio_deviation_all μ A hA)).1
  have hsum : (∑' m, (walkLawPM μ).toMeasure (bad m)) ≠ ⊤ := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      hs.tsum_ofReal_ne_top
  have hbc := ae_eventually_notMem hsum
  have hsmall : Tendsto (fun m : ℕ => 1 / (m : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop)
  filter_upwards [hbc] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hω, hsmall.eventually (gt_mem_nhds hε)] with m hm hεm
  have hm' : (∃ k, IsAMarkTime A m ω k) ∧
      ∀ k, IsAMarkTime A m ω k → |(k : ℝ) / m - 1 / (μ.toMeasure A).toReal| ≤
        1 / (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hh : (¬ ¬ ∃ k, IsAMarkTime A m ω k) ∧
        ¬ (∃ k, IsAMarkTime A m ω k ∧ 1 / (m : ℝ) ^ (1 / 4 : ℝ) <
          |(k : ℝ) / m - 1 / (μ.toMeasure A).toReal|) := not_or.mp hm
    exact ⟨not_not.mp hh.1, fun k hk => le_of_not_gt (fun h => hh.2 ⟨k, hk, h⟩)⟩
  obtain ⟨k, hk⟩ := hm'.1
  rw [aMarkTime_eq hk, Real.dist_eq]
  exact (hm'.2 k hk).trans_lt hεm

/-- With positive mark mass `q = (μ.toMeasure A).toReal`, the arbitrary-mark clocked path with
parameter `p = q` (so the clock ratio tends to `1/q`) converges to the stable process. This is an
application of the shared supplier. -/
theorem clocked_walk_tendsto (μ : PMF ℕ) (A : Set ℕ) (hA : μ.toMeasure A ≠ 0)
    {θ : ℝ} {B : ℕ → ℝ} (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM μ).map
      (aClockPath A (μ.toMeasure A).toReal B n ha)) atTop (𝓝 (stableProcessLaw θ a)) := by
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  exact ClassicalLimits.ClockedWalk.tendsto_walkLawPM_map_clockedPath
    (fun m => measurable_aMarkTime A m) hp (ae_tendsto_aClock_ratio μ A hA) hB ha

private theorem aMarkTime_singleton_zero' (n : ℕ) (ω : ℕ → ℕ) :
    aMarkTime {0} n ω = markTime n ω := by
  have h (k : ℕ) : walkLeafCount (markIndicator {0} ω) k = walkLeafCount ω k := by
    rw [walkLeafCount_markIndicator]
    simp [walkACount, walkLeafCount]
  unfold aMarkTime markTime walkLeafTime
  simp only [h]

/-- Marking exactly the leaves recovers the existing natural-valued leaf clock, including junk zero
when the first hit is absent. -/
theorem aClock_singleton_zero (ω : ℕ → ℕ) (u : ℝ) :
    aClock {0} ω u = leafClock ω u := by
  exact aMarkTime_singleton_zero' ⌊u⌋₊ ω

/-- At arbitrary deterministic `p`, marking exactly the leaves recovers the existing leaf clocked
path definition. -/
theorem aClockPath_singleton_zero (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    aClockPath {0} p B n ha = leafClockPath p B n ha := by
  funext ω
  simp only [aClockPath, ClassicalLimits.ClockedWalk.clockedPath, leafClockPath, leafClock,
    aMarkTime_singleton_zero']
  rfl

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
