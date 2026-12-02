/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.TreeDissection
public import BGW.Laminations.CadlagApproximation
public import BGW.Laminations.Brownian
public import BGW.Skorokhod.Continuous
import BGW.Laminations.BrownianWalkApproximationAux

/-!
# Continuous walk approximation of compact laminations

Forward approximation of continuous minimality chords and the resulting Hausdorff convergence
of successor-coded compact laminations.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

/-- Forward approximation of every continuous minimality chord by discrete level-successor
chords. Distinct interior minima exclude plateau counterexamples and permit a strict lowering of the
chord level at an interior contact, with descent on both sides; this supplies the lower-level
returns used in the approximation argument. Each step path starts at zero, is nonnegative before
time one and is negative at time one. Uniform convergence to the continuous path therefore forces
both endpoint values to zero and gives the global endpoint-minimum condition. These derived
excursion facts, the positive normings and the uniform leaf clock handle the boundary cases. -/
theorem approximatesRelation_walkChordRelation_continuous
    (f : C(unitInterval, ℝ)) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (hclock : UniformLeafClock x) (hf : DistinctLocalMinima f) :
    ApproximatesRelation (continuousChordRelation f) (fun n => walkChordRelation (x n)) := by
  have ⟨hf0, hf1, hfpos⟩ :=
    ConditionedDissection.continuous_excursion_endpoints hx hB hwalk
  have hordered {s t : unitInterval} (hst : s < t) (hp : (s, t) ∈ continuousChordRelation f)
      {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∃ q ∈ walkChordRelation (x n), dist (s, t) q < ε := by
    by_cases hroot : (s, t) = (0, 1)
    · rw [hroot]
      exact ConditionedDissection.approximates_root hx hclock hε
    · obtain ⟨a, b, c, d, hab, hbc, hcd, hs, ht, L, ha, hd, hmid⟩ :=
        ConditionedDissection.chord_windows f hf (by simpa only [hf0] using hfpos)
          (by simpa only [hf1] using hfpos) hst hroot hp (half_pos hε)
      exact ConditionedDissection.approximates_windows hx hB hwalk hclock hε
        hab.le hbc hcd.le hs ht ha hd hmid
  rintro ⟨s, t⟩ hp ε hε
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hordered hst hp hε
  · exact ConditionedDissection.approximates_diagonal hclock s hε
  · filter_upwards [hordered hts ((continuousChordRelation_symm f).mp hp) hε] with n hn
    obtain ⟨⟨v, u⟩, hq, hd⟩ := hn
    have hdist := max_lt_iff.mp hd
    exact ⟨(u, v), (walkChordRelation_symm _).mp hq, max_lt hdist.2 hdist.1⟩

/-- Continuous deterministic approximation. Forward successor-chord approximation, noncrossing
of every tree word, and chord-adjoining maximality of continuous coding give Hausdorff
convergence. Unlike `tendsto_walkCompacts`, this uses no jump regularity. -/
theorem tendsto_walkCompacts_continuous
    (f : C(unitInterval, ℝ)) (x : ℕ → List ℤ) (B : ℕ → ℝ)
    (hx : ∀ n, IsTreeExcursion (x n)) (hB : ∀ n, 0 < B n)
    (hwalk : Tendsto (fun n => stepPath (x n) (B n)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (hclock : UniformLeafClock x) (hf : DistinctLocalMinima f)
    (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) :
    Tendsto (fun n => walkCompacts (x n)) atTop (𝓝 (continuousCompacts f)) := by
  apply tendsto_codedCompactsOfRelation_of_maximal _ _
    (approximatesRelation_walkChordRelation_continuous f x B hx hB hwalk hclock hf)
    (fun n => nonCrossingFamily_walkChordRelation (hx n))
  exact continuousCompacts_maximal f hloop hmin

end

end BGW.Laminations
