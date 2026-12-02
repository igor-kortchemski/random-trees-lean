/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.PathWindowInf

/-!
# Real-window infima and first returns on the unit interval

`unitWindowInf` uses real window endpoints. Reversed windows and windows disjoint from the unit
interval are empty and have the totalized value `sInf ∅ = 0`. On ordered in-domain windows it
agrees with `windowInf`.

`IsUnitFirstReturn` has no sentinel return: an empty hitting set cannot satisfy the strict order
and infimum equation. With nonnegative jumps, first return also forces equality of the terminal
value with the initial left limit; that consequence is not part of the bare predicate.
-/

@[expose] public section

open Set

namespace BGW.Skorokhod

/-- Infimum of a unit càdlàg path over the times in the real window `[a,b]`. Empty windows
have the totalized value `0`. This is the single shared definition behind the lamination
running infimum. -/
noncomputable def unitWindowInf (Z : D 1 ℝ) (a b : ℝ) : ℝ :=
  sInf (Z '' {t : unitInterval | (t : ℝ) ∈ Set.Icc a b})

/-- On an ordered window contained in the unit interval, the totalized set infimum agrees with
the existing subtype-indexed `windowInf`. -/
theorem unitWindowInf_eq_windowInf (Z : D 1 ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitWindowInf Z a b = windowInf Z ha hab hb := by
  unfold unitWindowInf windowInf
  rw [← sInf_range]
  congr 1
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t, ha.trans t.2.1, t.2.2.trans hb⟩, t.2, rfl⟩

/-- Ordered first return after `s` to at most the left limit at `s`. The strict inequality
excludes an empty hitting set and a conventional return at `s` itself. For paths with nonnegative
jumps, first return implies that the terminal value equals the initial left limit. This is the
single shared predicate behind the lamination first-return relation. -/
def IsUnitFirstReturn (Z : D 1 ℝ) (s t : unitInterval) : Prop :=
  s < t ∧ (t : ℝ) = sInf (Subtype.val ''
    {u : unitInterval | s < u ∧ Z u ≤ Function.leftLim Z s})

end BGW.Skorokhod
