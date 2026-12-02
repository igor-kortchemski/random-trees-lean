/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxTerminal
public import BGW.StableTrees.StableProcessLaw

/-!
# Private assembly of the critical-drift bridge limit

The generic prefix/terminal convergence criterion is instantiated with stable moving walks and
with a supplied exact centered limiting bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees (stableProcessLaw)
open BGW.StableTrees.Attraction

private theorem driftStable_ae_continuousAt {α lam : ℝ} (hα : 1 < α ∧ α ≤ 2)
    (a : ℝ≥0) (ha : a ≤ 1) :
    ∀ᵐ x : D 1 ℝ ∂(((stableProcessLaw α 1).map (driftPath lam) :
      ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)),
      ContinuousAt x ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩ := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha⟩
  have hbase : ∀ᵐ x : D 1 ℝ ∂(stableProcessLaw α 1 : Measure (D 1 ℝ)),
      ContinuousAt (driftPath lam x) t := by
    filter_upwards [BGW.StableTrees.ae_continuousAt_stableProcessLaw hα one_pos t] with x hx
    exact continuousAt_driftPath_apply hx
  have htmeas : MeasurableSet {x : D 1 ℝ | ContinuousAt x t} := by
    rw [show {x : D 1 ℝ | ContinuousAt x t} =
      {x : D 1 ℝ | Function.leftLim x t = x t} by
        ext x
        exact continuousAt_iff_leftLim_eq x t]
    exact measurableSet_eq_fun (measurable_leftLim_eval t) (measurable_eval t)
  exact (ae_map_iff (measurable_driftPath lam).aemeasurable htmeas).2 hbase

private theorem movingBridge_tendsto_attracted {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    (m : ℕ → ℕ)
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights ν) n (m n))
    (Q Qbr : ProbabilityMeasure (D 1 ℝ))
    (rhoLimit : (a : ℝ≥0) → D (a : ℝ) ℝ → ℝ)
    (hU : Tendsto (fun n => movingWalkLaw (fun _ => ν) m r n) atTop (𝓝 Q))
    (hQa : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        ContinuousAt x ⟨(a : ℝ), a.coe_nonneg, by exact_mod_cast ha.2.le⟩)
    (hQden : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      ((prefixLaw Qbr a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)) =
        ((prefixLaw Q a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
          Measure (D (a : ℝ) ℝ)).withDensity (fun x => ENNReal.ofReal (rhoLimit a x)))
    (hQterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η → ∃ δ ∈ Ioo (0 : ℝ) 1,
      (Qbr : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hRhoMeasurable : ∀ (a : ℝ≥0), Measurable (rhoLimit a))
    (hRhoLimit : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      ∀ {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ}, Tendsto x atTop (𝓝 y) →
        Tendsto (fun n => movingPrefixDensity (fun _ => ν) m r n a (x n)) atTop
          (𝓝 (rhoLimit a y))) :
    Tendsto (fun n => movingBridgeLaw ν m r n (hpos n)) atTop (𝓝 Qbr) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  let θ : ℕ → ℝ := fun _ => 0
  let hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (ν k).toReal) :=
    fun _ => zeroTiltSummable ν
  have hzero : movingStepLaw ν θ hθsum = fun _ => ν := by
    funext n
    exact tiltedStepLaw_zero ν (hθsum n)
  apply tendsto_of_prefixLaw_tendsto (B := fun n => movingBridgeLaw ν m r n (hpos n))
  · intro a ha
    exact tendsto_prefixLaw_of_withDensity
      (fun n => movingWalkLaw (fun _ => ν) m r n)
      (fun n => movingBridgeLaw ν m r n (hpos n)) Q Qbr ha
      (fun n => movingPrefixDensity (fun _ => ν) m r n a) (rhoLimit a)
      hU (hQa a ha)
      (by
        filter_upwards [eventually_pos_attracted hatt] with n hn
        have h := movingBridgeLaw_prefix_withDensity_of_ne_zero ν θ m hθsum r ha n (hpos n)
          hn.ne'
        simpa only [hzero] using h)
      (hQden a ha) (fun n => measurable_movingPrefixDensity _ _ _ _ _)
      (hRhoMeasurable a) (hRhoLimit a ha)
      (movingPrefixDensity_bounded_stable hint hspan hmono hatt hend ha)
  · intro ε η hε hη
    exact terminalWindow_stable hint hspan hmono hatt hend hpos hε hη
  · exact hQterminal

end BGW.Probability.BridgeConvergence
