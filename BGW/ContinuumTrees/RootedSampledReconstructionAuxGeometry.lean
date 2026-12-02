/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.RealTree

/-!
# Geometry for rooted sampled reconstruction

The cycle inequality for the heights of intersections of rooted arcs.
-/

public section

namespace BGW.MetricMeasure.RootedSampledReconstruction

private theorem overlap_pair_ordered {T : Type*} (b : T → T → ℝ)
    (hs : ∀ x y, b x y = b y x) (ht : ∀ x y z, min (b x y) (b y z) ≤ b x z)
    (x y z w : T) (h : b x y ≤ b z w) :
    min (b x z + b y w) (b x w + b y z) ≤ b x y + b z w := by
  by_contra! hbad
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hbad
  have opposite (a c d : T) (hac : b x y < b a c) (had : b x y < b a d) :
      b x y < b c d :=
    (lt_min (by rwa [hs c a]) had).trans_le (ht c a d)
  have impossible (a c : T) (hac : b x y = b a c)
      (haz : b x y < b a z) (haw : b x y < b a w)
      (hs₁ : b x y + b z w < b a z + b c w)
      (hs₂ : b x y + b z w < b a w + b c z) : False := by
    have hcz : b c z ≤ b x y := by
      by_contra! hcz
      exact (not_lt_of_ge hac.ge)
        (opposite z a c (by rwa [hs z a]) (by rwa [hs z c]))
    have hcw : b c w ≤ b x y := by
      by_contra! hcw
      exact (not_lt_of_ge hac.ge)
        (opposite w a c (by rwa [hs w a]) (by rwa [hs w c]))
    have hzw := ht z a w
    rw [hs z a] at hzw
    exact (not_lt_of_ge hzw) (lt_min (by linarith only [hs₁, hcw])
      (by linarith only [hs₂, hcz]))
  have hleft : b x y < b x z ∨ b x y < b y w := by
    by_contra! hleft
    exact (not_lt_of_ge (add_le_add hleft.1 (hleft.2.trans h))) h₁
  have hright : b x y < b x w ∨ b x y < b y z := by
    by_contra! hright
    exact (not_lt_of_ge (add_le_add hright.1 (hright.2.trans h))) h₂
  rcases hleft with hz | hw <;> rcases hright with hw' | hz'
  · exact impossible x y rfl hz hw' h₁ h₂
  · exact (lt_irrefl _) (opposite z x y (by rwa [hs z x]) (by rwa [hs z y]))
  · exact (lt_irrefl _) (opposite w x y (by rwa [hs w x]) (by rwa [hs w y]))
  · exact impossible y x (hs _ _) hz' hw
      (by rwa [add_comm (b y z)]) (by rwa [add_comm (b y w)])

/-- Symmetric overlaps with the rooted three-point inequalities satisfy the cycle bound. -/
theorem overlap_pair {T : Type*} (b : T → T → ℝ)
    (hs : ∀ x y, b x y = b y x) (ht : ∀ x y z, min (b x y) (b y z) ≤ b x z)
    (x y z w : T) :
    min (b x z + b y w) (b x w + b y z) ≤ b x y + b z w := by
  rcases le_total (b x y) (b z w) with h | h
  · exact overlap_pair_ordered b hs ht x y z w h
  · simpa only [hs z x, hs w y, hs z y, hs w x, add_comm (b y z) (b x w),
      add_comm (b z w) (b x y)] using overlap_pair_ordered b hs ht z w x y h

end BGW.MetricMeasure.RootedSampledReconstruction
