/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.MeasurableLaws
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.Restrict

/-!
# Evaluation continuity for fixed-horizon path laws

Almost-everywhere continuity of interior evaluation away from fixed jumps and unconditional
continuity of terminal evaluation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ae_continuousAt_eval_of_no_jump {T : ℝ} (Q : ProbabilityMeasure (D T E))
    (t : Set.Icc (0 : ℝ) T)
    (ht : (Q : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0) :
    ∀ᵐ p ∂(Q : Measure (D T E)), ContinuousAt (fun q : D T E => q t) p := by
  have hj : ∀ᵐ p : D T E ∂(Q : Measure (D T E)), Function.leftLim p t = p t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with p hp
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ae_continuousAt_eval_top {T : ℝ} (hT : 0 ≤ T)
    (Q : ProbabilityMeasure (D T E)) :
    ∀ᵐ p ∂(Q : Measure (D T E)),
      ContinuousAt (fun q : D T E => q ⟨T, hT, le_rfl⟩) p := by
  have hLip : LipschitzWith 1 (fun q : D T E => q ⟨T, hT, le_rfl⟩) :=
    LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le hT f g
  exact Eventually.of_forall fun _ => hLip.continuous.continuousAt

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ae_continuousAt_finite_eval {T : ℝ} (hT : 0 ≤ T)
    (Q : ProbabilityMeasure (D T E)) (continuityTimes : Set (Set.Icc (0 : ℝ) T))
    (hcontinuity : ∀ t ∈ continuityTimes, t.1 < T →
      (Q : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0)
    (s : Finset (Set.Icc (0 : ℝ) T))
    (hs : (↑s : Set (Set.Icc (0 : ℝ) T)) ⊆ continuityTimes) :
    ∀ᵐ p ∂(Q : Measure (D T E)),
      ContinuousAt (fun q : D T E => fun t : s => q t) p := by
  have hinterior (t : s) (ht : t.1.1 < T) :
      ∀ᵐ p ∂(Q : Measure (D T E)), ContinuousAt (fun q : D T E => q t.1) p :=
    ae_continuousAt_eval_of_no_jump Q t.1 (hcontinuity t.1 (hs t.2) ht)
  have htop (t : s) (ht : t.1.1 = T) :
      ∀ᵐ p ∂(Q : Measure (D T E)), ContinuousAt (fun q : D T E => q t.1) p := by
    have heq : t.1 = ⟨T, t.1.2.1.trans t.1.2.2, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    exact ae_continuousAt_eval_top hT Q
  have heach (t : s) : ∀ᵐ p ∂(Q : Measure (D T E)),
      ContinuousAt (fun q : D T E => q t.1) p := by
    by_cases ht : t.1.1 < T
    · exact hinterior t ht
    · exact htop t (le_antisymm t.1.2.2 (not_lt.mp ht))
  filter_upwards [ae_all_iff.mpr heach] with p hp
  exact continuousAt_pi.mpr hp

private theorem tendsto_finite_eval_of_tendsto [TopologicalSpace.SeparableSpace E] {T : ℝ}
    (hT : 0 ≤ T)
    (ν : ℕ → ProbabilityMeasure (D T E)) (Q : ProbabilityMeasure (D T E))
    (hQ : Tendsto ν atTop (𝓝 Q)) (continuityTimes : Set (Set.Icc (0 : ℝ) T))
    (hcontinuity : ∀ t ∈ continuityTimes, t.1 < T →
      (Q : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0)
    (s : Finset (Set.Icc (0 : ℝ) T))
    (hs : (↑s : Set (Set.Icc (0 : ℝ) T)) ⊆ continuityTimes) :
    Tendsto (fun k => (ν k).map (fun p : D T E => fun t : s => p t)) atTop
      (𝓝 (Q.map (fun p : D T E => fun t : s => p t))) := by
  apply BGW.Probability.tendsto_map_of_ae_continuousAt hQ
  · intro k
    exact (Measurable.of_eval fun t : s => measurable_eval t.1).aemeasurable
  · exact ae_continuousAt_finite_eval hT Q continuityTimes hcontinuity s hs

end BGW.Probability.Feller.PathLawConvergence
