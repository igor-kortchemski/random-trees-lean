/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
import BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk
import BGW.StableTrees.LeafConditioning.Vervaat.MarkTime
import BGW.StableTrees.LeafConditioning.LeafConcentration.OeLemmas
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import BGW.StableTrees.RealAttractionInteger

/-!
# Lemma 6.2(ii): the walk at the leaf clock

The strong leaf-clock ratio law from Lemma 6.2(i) and Borel--Cantelli specializes the shared
clocked-walk supplier. The leaf specialization identifies the first-leaf clock with the shared
natural-valued clock.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.ClassicalLimits.WalkClock

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees
open scoped Topology ENNReal

/-- A finite first mark agrees with the natural-number reading of the leaf clock. -/
private theorem clock_eq_of_mark {ω : ℕ → ℕ} {m k : ℕ} (hk : IsMarkTime m ω k) :
    (walkLeafTime ω m).toNat = k := by
  have heq : walkLeafTime ω m = (k : ℕ∞) := by
    unfold walkLeafTime
    apply le_antisymm
    · exact iInf₂_le k hk.1
    · refine le_iInf₂ fun j hj => ?_
      have hkj : k ≤ j := by
        by_contra h
        exact (ne_of_lt (hk.2 j (Nat.lt_of_not_ge h))) hj
      exact_mod_cast hkj
  rw [heq, ENat.toNat_natCast]

/-- The concentration estimate of Lemma 6.2(i) implies the strong clock law. -/
private theorem ae_tendsto_clock_ratio (μ : PMF ℕ) (h0 : μ 0 ≠ 0) (h1 : μ 0 ≠ 1) :
    ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun m : ℕ => ((walkLeafTime ω m).toNat : ℝ) / m) atTop
        (𝓝 (1 / (μ 0).toReal)) := by
  let bad : ℕ → Set (ℕ → ℕ) := fun m =>
    {ω | (¬ ∃ k, IsMarkTime m ω k) ∨ ∃ k, IsMarkTime m ω k ∧
      1 / (m : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / m - 1 / (μ 0).toReal|}
  have hs : Summable (fun m => (walkLawPM μ).toMeasure.real (bad m)) :=
    (LeafConcentration.OeLemmas.IsOe.tail (by norm_num) (fun _ => measureReal_nonneg)
      (Vervaat.MarkTime.isOe_markTime_ratio_deviation μ h0 h1)).1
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
  have hm' : (∃ k, IsMarkTime m ω k) ∧
      ∀ k, IsMarkTime m ω k → |(k : ℝ) / m - 1 / (μ 0).toReal| ≤
        1 / (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hh : (¬ ¬ ∃ k, IsMarkTime m ω k) ∧
        ¬ (∃ k, IsMarkTime m ω k ∧ 1 / (m : ℝ) ^ (1 / 4 : ℝ) <
          |(k : ℝ) / m - 1 / (μ 0).toReal|) := not_or.mp hm
    exact ⟨not_not.mp hh.1, fun k hk => le_of_not_gt (fun h => hh.2 ⟨k, hk, h⟩)⟩
  obtain ⟨k, hk⟩ := hm'.1
  rw [clock_eq_of_mark hk, Real.dist_eq]
  exact (hm'.2 k hk).trans_lt hεm

/-- The normalized leaf-clock paths under the iid walk law converge to the stable process on
`[0,a]`, proving [Kortchemski2012], Lemma 6.2(ii). The rate `(μ 0).toReal` is positive here:
criticality together with `μ 1 ≠ 1` forces `μ 0 > 0` (mean one with no mass at `0` would need
all mass at `1`), so no junk `x/0` occurs. -/
theorem tendsto_walkLawPM_map_leafClockPath {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM μ).map (leafClockPath (μ 0).toReal B n ha))
      atTop (𝓝 (stableProcessLaw θ a)) := by
  have h0 : μ 0 ≠ 0 := hc.apply_zero_ne_zero hne
  have h1 : μ 0 ≠ 1 := by
    intro heq
    have hs := (PMF.apply_eq_one_iff μ 0).mp heq
    have hz : ∀ j : ℕ, (j : ℝ≥0∞) * μ j = 0 := by
      intro j
      by_cases hj : j = 0
      · simp [hj]
      · have hj' : μ j = 0 := by
          by_contra h
          have : j ∈ μ.support := h
          rw [hs] at this
          exact hj (Set.mem_singleton_iff.mp this)
        simp [hj']
    have hc' := hc
    simp only [IsCritical, hz, tsum_zero] at hc'
    exact zero_ne_one hc'
  have hp : 0 < (μ 0).toReal := ENNReal.toReal_pos h0 (μ.apply_ne_top 0)
  convert ClockedWalk.tendsto_walkLawPM_map_clockedPath
    (T := fun m ω => (walkLeafTime ω m).toNat)
    (fun m => measurable_walkLeafTime_toNat m) hp (ae_tendsto_clock_ratio μ h0 h1) hB ha using 1
  funext n
  congr 1

end BGW.StableTrees.LeafConditioning.ClassicalLimits.WalkClock
