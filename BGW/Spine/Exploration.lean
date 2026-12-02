/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.ExplorationCore
public import BGW.Spine.ExplorationCycleAux
import all BGW.Spine.ExplorationSpineAux

/-!
# Exclusive infinite Find and OFind labels

On a one-ended tree with terminating greedy chains and distinct genuine labels, the two
exploration orbits partition the vertices.
-/

public section

open BGW BGW.LocallyFinite

namespace BGW.Spine

/-- `UniqueLabel` ([FerayKortchemski2019], Lemma 2.10): under one end, (I), (D) and
globally distinct genuine labels, exactly one of infinite Find and infinite OFind labels each
present vertex, with exclusive provenance. -/
theorem findOFindInfty_label_exists_unique (x : EdgeMarkedTree ℝ)
    (hone : OneEnded x.1) (hI : NoInfiniteIncreasingPath x)
    (hD : NoInfiniteDecreasingPath x) (hdistinct : GenuineLabelsDistinct x)
    {u : Address} (hu : Present x.1 u) :
    ∃! z : ℤ,
      (findLabelInfty x u = some z ∧ ofindLabelInfty x u = none) ∨
        (findLabelInfty x u = none ∧ ofindLabelInfty x u = some z) := by
  classical
  obtain ⟨r, hr⟩ := ExistsUnique.exists hone
  rcases findOrbit_covers hone hI hD hdistinct hu with hf | ho
  · have hn : ¬∃ j, (ofindStep x)^[j + 1] [] = u := by
      rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hf
      exact findOrbit_disjoint hr hI hD hdistinct i j (hi.trans hj.symm)
    have hfind : findLabelInfty x u = some ((Nat.find hf : ℤ) + 1) := by
      rw [findLabelInfty, dite_eq_left hf]
    have hofind : ofindLabelInfty x u = none := by rw [ofindLabelInfty, dite_eq_right hn]
    refine ⟨_, Or.inl ⟨hfind, hofind⟩, fun z hz => ?_⟩
    symm
    simpa [hfind, hofind] using hz
  · have hn : ¬∃ i, (findStep x)^[i] [] = u := by
      rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := ho
      exact findOrbit_disjoint hr hI hD hdistinct i j (hi.trans hj.symm)
    have hfind : findLabelInfty x u = none := by rw [findLabelInfty, dite_eq_right hn]
    have hofind : ofindLabelInfty x u = some (-(Nat.find ho : ℤ)) := by
      rw [ofindLabelInfty, dite_eq_left ho]
    refine ⟨_, Or.inr ⟨hfind, hofind⟩, fun z hz => ?_⟩
    symm
    simpa [hfind, hofind] using hz

end BGW.Spine

end
