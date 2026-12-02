/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.DiscreteGluing
public import BGW.Looptrees.RemyGlu

/-!
# Discrete gluing of Rémy trees

The generic attachment of a Rémy leaf agrees with its projection onto the preceding leaf span.
The resulting quotient isometry sends each projected tree vertex to the corresponding Rémy
glued point.
-/

@[expose] public section

open scoped ENNReal

namespace BGW.Looptrees

open BGW.ContinuumTrees.RealTree
open StableTrees.Marchal

variable {n : ℕ}

/-- Generic discrete attachment agrees with the Rémy projection under any extension of
the leaf labels. -/
theorem discreteAttachment_remyProjection (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) (i : Fin n) :
    discreteAttachment T.G x i = remyProjection T i := by
  have hspan : discreteSpan T.G x i = remySpan T i := by
    ext v
    constructor
    · rintro ⟨j, k, h⟩
      let j' : Fin (n + 1) := ⟨j, j.isLt.trans_le (Nat.succ_le_succ i.isLt.le)⟩
      let k' : Fin (n + 1) := ⟨k, k.isLt.trans_le (Nat.succ_le_succ i.isLt.le)⟩
      refine ⟨j', k', ?_, ?_, ?_⟩
      · exact Nat.le_of_lt_succ j.isLt
      · exact Nat.le_of_lt_succ k.isLt
      · rw [← hx j', ← hx k']
        exact h
    · rintro ⟨j, k, hj, hk, h⟩
      refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ⟨k, Nat.lt_succ_of_le hk⟩, ?_⟩
      change T.G.dist (x j) v + T.G.dist v (x k) = T.G.dist (x j) (x k)
      simpa only [hx] using h
  apply eq_remyProjection_of_forall_le
  · rw [← hspan]
    exact discreteSpanProjection_mem T.G x i _
  · intro w hw
    rw [← hspan] at hw
    rw [← hx i.succ]
    exact dist_discreteSpanProjection_le T.G x i hw

private theorem remyGluSetoid_eq (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) :
    discreteGluSetoid T.G x (n + 1 : ℕ∞) = remyGluSetoid T := by
  have hrel : discreteGluRel T.G x (n + 1 : ℕ∞) = remyGluRel T := by
    funext u v
    apply propext
    constructor
    · rintro ⟨i, hu, hv⟩
      let j := gluIndexEquivFin n i
      change u = x j.succ at hu
      change v = discreteAttachment T.G x j at hv
      exact ⟨j, hu.trans (hx j.succ), hv.trans (discreteAttachment_remyProjection T x hx j)⟩
    · rintro ⟨j, hu, hv⟩
      exact ⟨(gluIndexEquivFin n).symm j, hu.trans (hx j.succ).symm,
        hv.trans (discreteAttachment_remyProjection T x hx j).symm⟩
  exact congrArg Relation.EqvGen.setoid hrel

private def remyGluEquiv (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) :
    DiscreteGlu T.tree x (n + 1 : ℕ∞) ≃ RemyGluPoint T :=
  Quotient.congrRight (fun u v => by rw [remyGluSetoid_eq T x hx])

private def remyGluGraphIso (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) :
    discreteGluGraph T.tree x (n + 1 : ℕ∞) ≃g remyGluGraph T where
  toEquiv := remyGluEquiv T x hx
  map_rel_iff' := by
    intro a b
    let e := remyGluEquiv T x hx
    change (remyGluGraph T).Adj (e a) (e b) ↔ (discreteGluGraph T.tree x _).Adj a b
    rw [remyGluGraph_adj_iff, discreteGluGraph_adj_iff]
    have he (u) : e (discreteGluProj T.tree x (n + 1 : ℕ∞) u) = toRemyGlu T u := rfl
    simp only [← he, e.injective.eq_iff, ne_eq]

private theorem graphDist_iso (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j)
    (u v : DiscreteGlu T.tree x (n + 1 : ℕ∞)) :
    (remyGluGraph T).dist (remyGluGraphIso T x hx u) (remyGluGraphIso T x hx v) =
      (discreteGluGraph T.tree x (n + 1 : ℕ∞)).dist u v := by
  let e := remyGluGraphIso T x hx
  change (remyGluGraph T).dist (e u) (e v) = _
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (discreteGluGraph_connected T.tree x _).exists_walk_length_eq_dist u v
    rw [← hp, ← SimpleGraph.Walk.length_map e.toHom p]
    exact SimpleGraph.dist_le _
  · obtain ⟨p, hp⟩ := (remyGluGraph_connected T).exists_walk_length_eq_dist (e u) (e v)
    have h := SimpleGraph.dist_le (p.map e.symm.toHom)
    change (discreteGluGraph T.tree x _).dist (e.symm (e u)) (e.symm (e v)) ≤ _ at h
    simpa only [SimpleGraph.Walk.length_map, RelIso.symm_apply_apply, hp] using h

/-- The canonical isometry between the generic and Rémy simplified glued metric spaces. -/
noncomputable def remyGluIsometry (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) :
    DiscreteGlu T.tree x (n + 1 : ℕ∞) ≃ᵢ RemyGluPoint T :=
  { toEquiv := Quotient.congrRight (fun u v => by rw [remyGluSetoid_eq T x hx])
    isometry_toFun := Isometry.of_dist_eq fun u v => by
      rw [dist_remyGlu_eq, dist_discreteGlu_eq]
      exact congrArg (fun d : ℕ => (d : ℝ)) (graphDist_iso T x hx u v) }

/-- The Rémy isometry respects the two projections on tree-vertex representatives. -/
theorem remyGluIsometry_proj (T : LTree n) (x : ℕ → Fin T.m)
    (hx : ∀ j : Fin (n + 1), x j = T.labels j) (u : Fin T.m) :
    remyGluIsometry T x hx (discreteGluProj T.tree x (n + 1 : ℕ∞) u) = toRemyGlu T u := by
  rfl

end BGW.Looptrees
