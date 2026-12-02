/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.Geometry

/-!
# Address calculations for leaf grafting

These lemmas describe retained vertices, inserted descendants, and graph distance in a leaf
graft. They support the decoration adapter without adding tree dependencies to the generic layer.
The three lemmas `graphDist_append_prefix`, `isVertex_graft_append`, and
`isVertex_of_isVertex_graft_append` are generic tree lemmas kept here for now.
-/

@[expose] public section

namespace BGW.PlaneTree

/-- A leaf has no present vertex strictly below it. -/
theorem eq_of_isLeaf_of_prefix {t : PlaneTree} {u v : List ℕ}
    (hu : t.IsLeaf u) (hv : t.IsVertex v) (huv : u <+: v) : v = u := by
  obtain ⟨w, rfl⟩ := huv
  have hw : leaf.IsVertex w := by
    obtain ⟨r, hr, hwr⟩ := (isVertex_append_iff t u w).mp hv
    rw [hu, Option.some_inj] at hr
    subst r
    exact hwr
  cases w with
  | nil => simp
  | cons i w => simp [IsVertex] at hw

/-- A retained vertex of a cut tree remains present after grafting at the cut address. -/
theorem isVertex_graft_of_isVertex_cut_aux {t s : PlaneTree} {u v : List ℕ}
    (hv : (t.cut u).IsVertex v) : (t.graft u s).IsVertex v := by
  induction u generalizing t v with
  | nil =>
      have huv : v = [] :=
        eq_of_isLeaf_of_prefix (isLeaf_cut (isVertex_nil t)) hv List.nil_prefix
      subst v
      exact isVertex_nil _
  | cons i u ih =>
      cases v with
      | nil => exact isVertex_nil _
      | cons j v =>
          by_cases hji : j = i
          · subst j
            obtain ⟨r, hr⟩ := hv
            cases hc : t.children[i]? with
            | none => simp [cut, hc] at hr
            | some a =>
                have ha : (a.cut u).IsVertex v := ⟨r, by simpa [cut, hc] using hr⟩
                obtain ⟨r', hr'⟩ := ih ha
                exact ⟨r', by simpa [hc] using hr'⟩
          · obtain ⟨r, hr⟩ := hv
            exact ⟨r, by simpa [cut, List.getElem?_modify_ne _ _ (Ne.symm hji)] using hr⟩

/-- A vertex outside the graft address remains present after removing the inserted fringe. -/
theorem isVertex_cut_of_isVertex_graft_not_prefix {t s : PlaneTree} {u v : List ℕ}
    (hv : (t.graft u s).IsVertex v) (huv : ¬ u <+: v) : (t.cut u).IsVertex v := by
  induction u generalizing t v with
  | nil => exact (huv List.nil_prefix).elim
  | cons i u ih =>
      cases v with
      | nil => exact isVertex_nil _
      | cons j v =>
          by_cases hji : j = i
          · subst j
            obtain ⟨r, hr⟩ := hv
            cases hc : t.children[i]? with
            | none => simp [hc] at hr
            | some a =>
                have ha : (a.graft u s).IsVertex v := ⟨r, by simpa [hc] using hr⟩
                have ha' := ih ha (fun h => huv (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
                obtain ⟨r', hr'⟩ := ha'
                exact ⟨r', by simpa [cut, hc] using hr'⟩
          · obtain ⟨r, hr⟩ := hv
            exact ⟨r, by simpa [cut, List.getElem?_modify_ne _ _ (Ne.symm hji)] using hr⟩

/-- A present address of the inserted tree gives a descendant vertex of the graft. -/
theorem isVertex_graft_append {t s : PlaneTree} {u w : List ℕ}
    (hu : t.IsVertex u) (hw : s.IsVertex w) : (t.graft u s).IsVertex (u ++ w) := by
  apply (isVertex_append_iff _ _ _).mpr
  exact ⟨s, fringe?_graft hu s, hw⟩

/-- The tail below a graft address is a vertex of the inserted tree. -/
theorem isVertex_of_isVertex_graft_append {t s : PlaneTree} {u w : List ℕ}
    (hu : t.IsVertex u) (hv : (t.graft u s).IsVertex (u ++ w)) : s.IsVertex w := by
  obtain ⟨r, hr, hwr⟩ := (isVertex_append_iff _ _ _).mp hv
  rw [fringe?_graft hu s, Option.some_inj] at hr
  subst r
  exact hwr

/-- Graph distance to an ancestor is the length of the remaining address. -/
theorem graphDist_append_prefix (u w : List ℕ) : graphDist (u ++ w) u = w.length := by
  rw [graphDist_comm, graphDist, (lca_eq_left_iff _ _).mpr (List.prefix_append u w)]
  simp only [List.length_append]
  omega

end BGW.PlaneTree
