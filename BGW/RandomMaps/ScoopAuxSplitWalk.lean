/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Tree.ContourVertices
import BGW.Tree.Decode
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Closed contour walks on trees

A closed walk on an acyclic graph with no repeated dart yields an ordered tree by splitting
at successive returns to the start. Its full contour reads each outdegree as the number of
visits minus one.
-/

namespace BGW.RandomMaps.RawBoundaryMap

open BGW.PlaneTree

noncomputable section

private theorem split_closed_tree_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {r a : V} (h : G.Adj r a)
    (p : G.Walk a r) (hn : (SimpleGraph.Walk.cons h p).darts.Nodup) :
    ∃ (q : G.Walk a a) (s : G.Walk r r),
      p = (q.concat h.symm).append s ∧ List.Disjoint q.support s.support := by
  let pre := p.takeUntil r p.end_mem_support
  let s := p.dropUntil r p.end_mem_support
  have hpre : ¬pre.Nil := by
    intro hz
    exact h.ne (SimpleGraph.Walk.Nil.eq hz).symm
  let d : G.Dart := ⟨(a, r), h.symm⟩
  have hd : d ∈ pre.darts := by
    have hh := (hG.subsingleton_path a r).elim pre.toPath
      (⟨h.symm.toWalk, SimpleGraph.Walk.IsPath.of_adj h.symm⟩ : G.Path a r)
    exact pre.darts_toPath_subset_darts (by rw [hh]; simp [d])
  have havoid : r ∉ pre.dropLast.support := by
    have hc : pre.support.count r = 1 := p.count_support_takeUntil_eq_one _
    rw [← pre.support_dropLast_concat hpre, List.count_append] at hc
    apply List.count_eq_zero.mp
    simpa using hc
  have hlast : ∀ e : G.Dart, e ∈ pre.dropLast.darts → e ≠ d := by
    intro e he heq
    subst e
    exact havoid (pre.dropLast.dart_snd_mem_support_of_mem_darts he)
  have hpen := pre.adj_penultimate hpre
  have hd' := hd
  rw [← pre.concat_dropLast hpen, SimpleGraph.Walk.darts_concat,
    List.concat_eq_append, List.mem_append, List.mem_singleton] at hd'
  have he : pre.penultimate = a :=
    congrArg (fun e : G.Dart => e.fst) (hd'.resolve_left fun hm => hlast d hm rfl).symm
  let q := pre.dropLast.copy rfl he
  have hq : q.concat h.symm = pre := by
    exact SimpleGraph.Walk.ext_support (by
      rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_copy,
        pre.support_dropLast_concat hpre])
  have hps : p = (q.concat h.symm).append s := by
    rw [hq]
    exact (p.take_spec p.end_mem_support).symm
  refine ⟨q, s, hps, ?_⟩
  intro x hx hxs
  have hxpre : r ∉ q.support := by simpa [q] using havoid
  let u := q.takeUntil x hx
  let w := s.takeUntil x hxs
  have hnu : r ∉ u.bypass.support := fun hr =>
    hxpre (q.support_takeUntil_subset_support hx (u.support_bypass_subset_support hr))
  let path := SimpleGraph.Walk.cons h u.bypass
  have hpath : path.IsPath := u.bypass_isPath.cons hnu
  have hsame := (hG.subsingleton_path r x).elim
    (⟨path, hpath⟩ : G.Path r x) w.toPath
  let d' : G.Dart := ⟨(r, a), h⟩
  have hm : d' ∈ (w.toPath : G.Walk r x).darts := by
    rw [← hsame]
    simp [path, d']
  have hms := s.darts_takeUntil_subset_darts hxs (w.darts_toPath_subset_darts hm)
  rw [SimpleGraph.Walk.darts_cons, List.nodup_cons] at hn
  exact hn.1 (by rw [hps, SimpleGraph.Walk.darts_append]; exact List.mem_append_right _ hms)

private def visitDegrees {V : Type*} [DecidableEq V] (weight : V → ℕ) :
    List V → List V → List ℕ
  | _, [] => []
  | seen, a :: xs =>
      if a ∈ seen then visitDegrees weight (a :: seen) xs
      else weight a :: visitDegrees weight (a :: seen) xs

private theorem visitDegrees_congr {V : Type*} [DecidableEq V] {f g : V → ℕ}
    {seen seen' xs : List V}
    (hseen : ∀ a ∈ xs, a ∈ seen ↔ a ∈ seen')
    (hw : ∀ a ∈ xs, a ∉ seen → f a = g a) :
    visitDegrees f seen xs = visitDegrees g seen' xs := by
  induction xs generalizing seen seen' with
  | nil => rfl
  | cons a xs ih =>
    have htail := ih (seen := a :: seen) (seen' := a :: seen')
      (fun b hb => by simp only [List.mem_cons]; rw [hseen b (List.mem_cons_of_mem _ hb)])
      (fun b hb hn => hw b (List.mem_cons_of_mem _ hb)
        fun hm => hn (List.mem_cons_of_mem _ hm))
    have ha := hseen a (List.mem_cons_self ..)
    by_cases hm : a ∈ seen
    · simp only [visitDegrees, ite_eq_left hm, ite_eq_left (ha.mp hm), htail]
    · simp only [visitDegrees, ite_eq_right hm, ite_eq_right (mt ha.mpr hm), htail,
        hw a (List.mem_cons_self ..) hm]

private theorem visitDegrees_append {V : Type*} [DecidableEq V] (f : V → ℕ)
    (seen xs ys : List V) :
    visitDegrees f seen (xs ++ ys) =
      visitDegrees f seen xs ++ visitDegrees f (xs ++ seen) ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons a xs ih =>
    have hs : visitDegrees f (xs ++ a :: seen) ys = visitDegrees f ((a :: xs) ++ seen) ys :=
      visitDegrees_congr (by simp only [List.mem_cons, List.mem_append]; tauto) (by simp)
    by_cases ha : a ∈ seen <;> simp only [List.cons_append, visitDegrees, ha,
      ite_true, ite_false, ih, hs]

open scoped Classical in
private def closedVisitDegrees {V : Type*} (l : List V) : List ℕ :=
  visitDegrees (fun a => l.count a - 1) [] l

open scoped Classical in
private theorem closedVisitDegrees_prepend_excursion {V : Type*}
    {r : V} {q xs : List V} (hdis : List.Disjoint q (r :: xs)) :
    closedVisitDegrees (r :: (q ++ r :: xs)) =
      ((r :: xs).count r) ::
        (closedVisitDegrees q ++ (closedVisitDegrees (r :: xs)).tail) := by
  have hrq : r ∉ q := fun hm => hdis hm (List.mem_cons_self ..)
  simp only [closedVisitDegrees, visitDegrees, List.not_mem_nil,
    ite_false, List.tail_cons]
  congr 1
  · have hq := List.count_eq_zero_of_not_mem hrq
    simp [List.count_append, hq]
  · rw [visitDegrees_append]
    congr 1
    · apply visitDegrees_congr
      · intro a ha
        have hne : a ≠ r := fun h => hrq (h ▸ ha)
        simp [hne]
      · intro a ha _
        have has : a ∉ r :: xs := fun hm => hdis ha hm
        have hne : a ≠ r := fun h => has (by simp [h])
        simp [List.count_append, List.count_eq_zero_of_not_mem has,
          Ne.symm hne]
    · rw [visitDegrees]
      have hr : r ∈ q ++ [r] := by simp
      rw [ite_eq_left hr]
      apply visitDegrees_congr
      · intro a ha
        have han : a ∉ q := fun hm => hdis hm (List.mem_cons_of_mem _ ha)
        simp [han]
      · intro a ha hnot
        have han : a ∉ q := fun hm => hdis hm (List.mem_cons_of_mem _ ha)
        have hne : a ≠ r := fun h => hnot (by simp [h])
        simp [List.count_append, List.count_eq_zero_of_not_mem han,
          Ne.symm hne]

private def shiftChild : List ℕ → List ℕ
  | [] => []
  | i :: u => (i + 1) :: u

private def prependChildLabel {V : Type*} (f g : List ℕ → V) : List ℕ → V
  | [] => g []
  | 0 :: u => f u
  | (i + 1) :: u => g (i :: u)

private theorem prependChild_contour (t : PlaneTree) (ts : List PlaneTree) :
    (node (t :: ts)).vertexContour =
      [] :: (t.vertexContour.map (List.cons 0) ++ (node ts).vertexContour.map shiftChild) := by
  have hm : (ts.mapIdx fun i t => t.vertexContour.map (List.cons (i + 1)) ++ [[]]) =
      (ts.mapIdx fun i t => t.vertexContour.map (List.cons i) ++ [[]]).map
        (List.map shiftChild) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_mapIdx, List.getElem_map, List.map_append, List.map_map]
    rfl
  rw [vertexContour_node, vertexContour_node, List.mapIdx_cons, List.flatten_cons,
    List.map_cons, List.map_flatten, hm]
  simp only [shiftChild, List.singleton_append, List.append_assoc]

private theorem prependChild_vertex {t : PlaneTree} {ts : List PlaneTree} {u : List ℕ}
    (hu : (node (t :: ts)).IsVertex u) :
    (∃ w, t.IsVertex w ∧ u = 0 :: w) ∨
      (∃ w, (node ts).IsVertex w ∧ u = shiftChild w) := by
  cases u with
  | nil => exact Or.inr ⟨[], isVertex_nil _, rfl⟩
  | cons i u =>
    cases i with
    | zero =>
      exact Or.inl ⟨u, by simpa [IsVertex, fringe?_node_cons] using hu, rfl⟩
    | succ i =>
      exact Or.inr ⟨i :: u, by simpa [IsVertex, fringe?_node_cons] using hu, rfl⟩

private theorem realize_closed_tree_walk {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) {r : V} (p : G.Walk r r)
    (hn : p.darts.Nodup) :
    ∃ (t : PlaneTree) (label : List ℕ → V),
      (∀ ⦃u v : List ℕ⦄, t.IsVertex u → t.IsVertex v → label u = label v → u = v) ∧
      t.vertexContour.map label = p.support ∧ t.degrees = closedVisitDegrees p.support := by
  generalize hp : p.length = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases p with
    | nil =>
      refine ⟨leaf, fun _ => r, ?_, by simp, by simp [leaf, closedVisitDegrees, visitDegrees]⟩
      intro u v hu hv _
      have hu' : u = [] := by simpa using (mem_vertexContour_iff _ _).mpr hu
      have hv' : v = [] := by simpa using (mem_vertexContour_iff _ _).mpr hv
      exact hu'.trans hv'.symm
    | @cons _ a _ h p =>
      obtain ⟨q, s, rfl, hd⟩ := split_closed_tree_walk hG h p hn
      simp only [SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_append,
        SimpleGraph.Walk.darts_concat, List.nodup_cons, List.concat_eq_append,
        List.append_assoc, List.nodup_append] at hn
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_concat] at hp
      obtain ⟨t, f, hf, hfc, hfd⟩ := ih q.length (by omega) q hn.2.1 rfl
      obtain ⟨u, g, hg, hgc, hgd⟩ := ih s.length (by omega) s hn.2.2.1.2.1 rfl
      cases u with
      | node ts =>
        let label := prependChildLabel f g
        have glift (w : List ℕ) : label (shiftChild w) = g w := by
          cases w <;> rfl
        have gr : g [] = r := by
          have hh : s.support.head? = some r :=
            (List.head_eq_iff_head?_eq_some s.support_ne_nil).mp s.head_support
          have he := congrArg List.head? hgc
          simpa [hh] using he
        have hsupport : (SimpleGraph.Walk.cons h ((q.concat h.symm).append s)).support =
            r :: (q.support ++ s.support) := by
          rw [SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_append_eq_support_dropLast_append,
            SimpleGraph.Walk.support_concat]
          simp
        refine ⟨node (t :: ts), label, ?_, ?_, ?_⟩
        · intro u v hu hv huv
          have noCross : ∀ x y, t.IsVertex x → (node ts).IsVertex y → f x ≠ g y := by
            intro x y hx hy hxy
            have hfx : f x ∈ q.support := hfc ▸ List.mem_map_of_mem
              ((mem_vertexContour_iff t x).mpr hx)
            have hgy : g y ∈ s.support := hgc ▸ List.mem_map_of_mem
              ((mem_vertexContour_iff (node ts) y).mpr hy)
            exact hd hfx (hxy.symm ▸ hgy)
          rcases prependChild_vertex hu with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
            rcases prependChild_vertex hv with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
          · exact congrArg (List.cons 0) (hf hx hy huv)
          · rw [glift] at huv
            exact (noCross x y hx hy huv).elim
          · rw [glift] at huv
            exact (noCross y x hy hx huv.symm).elim
          · rw [glift, glift] at huv
            exact congrArg shiftChild (hg hx hy huv)
        · rw [hsupport, prependChild_contour, List.map_cons, List.map_append, List.map_map,
            List.map_map]
          change g [] :: (t.vertexContour.map f ++ (node ts).vertexContour.map
            (label ∘ shiftChild)) = _
          rw [show label ∘ shiftChild = g from funext glift, hfc, hgc, gr]
        · cases hxs : s.support with
          | nil => exact (s.support_ne_nil hxs).elim
          | cons z xs =>
            have hz : z = r := by
              have hh : s.support.head? = some r :=
                (List.head_eq_iff_head?_eq_some s.support_ne_nil).mp s.head_support
              simpa [hxs] using hh
            subst z
            rw [hsupport, hxs, closedVisitDegrees_prepend_excursion (hxs ▸ hd)]
            have hr := congrArg List.head? (hgd.trans (congrArg closedVisitDegrees hxs))
            simp [closedVisitDegrees, visitDegrees] at hr
            have htail := congrArg List.tail (hgd.trans (congrArg closedVisitDegrees hxs))
            simp only [degrees_node, List.tail_cons] at htail
            simp [← htail, ← hfd, ← hr]

end

end BGW.RandomMaps.RawBoundaryMap
