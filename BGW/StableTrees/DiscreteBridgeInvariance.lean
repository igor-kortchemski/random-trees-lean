/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.DiscreteBridgeConvergence
public import BGW.StableTrees.DiscreteBridgeTerminal
import BGW.Skorokhod.Prefix
import BGW.StableTrees.StableBridgeClosed

/-!
# The walk bridge invariance principle

Strict-prefix convergence and terminal-window smallness give full weak convergence
on `D[0,1]` by the prefix-extension criterion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical

namespace BGW.StableTrees.DiscreteBridge

open BGW BGW.Skorokhod

/-- The stable bridge has negligible terminal windows: it is almost surely continuous at time `1`,
where it vanishes. -/
private theorem stableBridgeLaw_terminalWindow {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (stableBridgeLaw θ : Measure (D 1 ℝ))
      (BGW.Probability.BridgeConvergence.windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hδ (m : ℕ) : δ m ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let A : ℕ → Set (D 1 ℝ) := fun m =>
    BGW.Probability.BridgeConvergence.windowExceed (1 - δ m) ε
  have hA (m : ℕ) : MeasurableSet (A m) :=
    BGW.Probability.BridgeConvergence.measurableSet_windowExceed
      (by linarith [(hδ m).2]) (by linarith [(hδ m).1])
  have hanti : Antitone A := by
    intro m m' hmm' x hx
    obtain ⟨t, ht, hxt⟩ := hx
    have hm : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    have hle : δ m' ≤ δ m := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨t, by linarith, hxt⟩
  have hnull : (stableBridgeLaw θ : Measure (D 1 ℝ)) (⋂ m, A m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [stableBridgeLaw_endpoints hθ,
      stableBridgeLaw_ae_continuousAt hθ ⟨1, zero_le_one, le_rfl⟩] with x hx hc hmem
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨r, hr, hball⟩ := hc ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
    obtain ⟨t, ht, hxt⟩ := mem_iInter.mp hmem m
    have hδr : δ m < r := by
      have hle : δ m ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hdist : dist t ⟨1, zero_le_one, le_rfl⟩ < r := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [t.2.2]
    have hlt := hball hdist
    rw [Real.dist_eq, hx.2.1, sub_zero] at hlt
    linarith
  have hlim := tendsto_measure_iInter_atTop (fun m => (hA m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (stableBridgeLaw θ : Measure (D 1 ℝ)) _⟩
  rw [hnull] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨δ m, hδ m, hm⟩

/-- **Walk bridge invariance principle (K06 main theorem).**  Along an unbounded sequence of
admissible sizes, the walk conditioned to end at `-1` at time `q k`, scaled by `B (q k)`,
converges weakly in `D[0,1]` to the stable bridge `stableBridgeLaw θ`. -/
theorem tendsto_walkBridgeLaw {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (h : StableDomain μ θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => walkBridgeLaw μ B (q k) (hq k)) atTop (𝓝 (stableBridgeLaw θ)) := by
  refine BGW.Probability.BridgeConvergence.tendsto_of_prefixLaw_tendsto
    (fun k => walkBridgeLaw μ B (q k) (hq k)) (stableBridgeLaw θ)
    (fun a ha => tendsto_restrictLaw_walkBridgeLaw h hqtop hq a ha) ?_
    (stableBridgeLaw_terminalWindow h.alpha_mem)
  intro ε η hε hη
  obtain ⟨δ, hδ, hδ1, hterminal⟩ := walkBridgeLaw_terminal_small h hqtop hq hε (half_pos hη)
  refine ⟨δ, ⟨hδ, hδ1⟩, ?_⟩
  filter_upwards [hterminal] with k hk
  calc
    _ ≤ ((walkBridgeLaw μ B (q k) (hq k) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ))
        {x | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε ≤ |x t|} := by
      apply measure_mono
      rintro x ⟨t, ht, hx⟩
      exact ⟨t, ht, hx.le⟩
    _ ≤ ENNReal.ofReal (η / 2) := hk
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)

end BGW.StableTrees.DiscreteBridge
