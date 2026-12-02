/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WeightedBridge.Positions

/-!
# Narrow consumer for finite weighted bridges

These examples exercise empty and impossible endpoints, zero weights, singleton-support weights,
and invariance under the concrete positive exponential tilt with parameters `2` and `3`.

Provenance: consumer for the port of Lévy-maps `LevyMaps/Discrete/WeightedBridge.lean`, SHA-256
`f422836ea7285c0ee07d7cfbc0165806fb4291a6a7c3e9fb6f624df305dac3b3`.
-/

@[expose] public section

namespace BGWTest.WeightedBridgeNarrow

open BGW.Probability.WeightedBridge
open scoped BigOperators NNReal ENNReal

example (w : ℕ → ℝ≥0) : normalizer w 0 0 = 1 := normalizer_empty w

example (w : ℕ → ℝ≥0) : law w 0 0 (by simp) = PMF.pure emptyBridge := law_empty w

example (w : ℕ → ℝ≥0) {m : ℕ} (hm : m ≠ 0) : normalizer w 0 m = 0 :=
  normalizer_empty_of_ne_zero w hm

example (n m : ℕ) (hn : 1 ≤ n) : normalizer (fun _ => 0) n m = 0 := by
  rw [normalizer_eq_zero_iff]
  intro p
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin n)) rfl

example {n : ℕ} :
    weight (Set.indicator {1} (1 : ℕ → ℝ≥0))
      (⟨fun _ => 1, by simp⟩ : Bridge n n) = 1 := by
  simp [weight]

example {n : ℕ} (p : Bridge n n)
    (hp : weight (Set.indicator {1} (1 : ℕ → ℝ≥0)) p ≠ 0) :
    p = ⟨fun _ => 1, by simp⟩ := by
  apply Subtype.ext
  funext i
  change p.val i = 1
  have hi : Set.indicator {1} (1 : ℕ → ℝ≥0) (p.val i) ≠ 0 := by
    intro hi
    apply hp
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  by_contra hne
  simp [hne] at hi

/-- With only the step `1` weighted, every length-`n` bridge to `n` has total weight one. -/
example (n : ℕ) : normalizer (Set.indicator {1} 1) n n = 1 := by
  classical
  let p1 : Bridge n n := ⟨fun _ => 1, by simp⟩
  unfold normalizer
  calc
    (∑ p : Bridge n n, weight (Set.indicator {1} 1) p) =
        weight (Set.indicator {1} 1) p1 := by
      apply Finset.sum_eq_single_of_mem p1 (Finset.mem_univ _)
      intro p _ hp
      by_contra hweight
      apply hp
      apply Subtype.ext
      funext i
      change p.val i = 1
      have hi : Set.indicator {1} (1 : ℕ → ℝ≥0) (p.val i) ≠ 0 := by
        intro hi
        apply hweight
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      by_contra hne
      simp [hne] at hi
    _ = 1 := by simp [weight, p1]

example (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    law w n m h = BGW.Probability.weightedFinitePMFNNReal (weight w)
      (by simpa [normalizer] using h) :=
  law_eq_weightedFinitePMFNNReal w n m h

example (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    law (tilt w 2 3) n m
        ((normalizer_tilt_pos_iff w (by norm_num) (by norm_num) n m).2 h) =
      law w n m h :=
  law_tilt w (by norm_num) (by norm_num) n m h

example (w : ℕ → ℝ≥0) (n m : ℕ) (h : 0 < normalizer w n m) :
    (law (tilt w 2 3) n m
        ((normalizer_tilt_pos_iff w (by norm_num) (by norm_num) n m).2 h)).map
        (positionEquiv n m) =
      (law w n m h).map (positionEquiv n m) :=
  positionBridgeLaw_tilt w (by norm_num) (by norm_num) n m h

end BGWTest.WeightedBridgeNarrow
