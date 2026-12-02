/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.Basic
import all BGW.Tree.GraphRecoveryAux
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import BGW.Tree.VertexFinite
import BGW.Tree.Fringe
import BGW.Tree.DFS
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Sort

/-!
# Fringe intervals in embedded trees

The component on the far side of a deleted edge from boundary vertex zero is an interval.
-/

namespace BGW.Combinatorics.NonCrossingTree

open BGW.Combinatorics.Dissection

private theorem walk_crosses_cut {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (P : V → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ x y, G.Adj x y ∧ x ∈ w.support ∧ y ∈ w.support ∧ P x ∧ ¬ P y := by
  classical
  induction w with
  | nil => exact (hb ha).elim
  | @cons u v _ huv w ih =>
    by_cases hv : P v
    · obtain ⟨x, y, hxy, hx, hy, hPx, hPy⟩ := ih hv hb
      exact ⟨x, y, hxy, w.support_subset_support_cons huv hx,
        w.support_subset_support_cons huv hy, hPx, hPy⟩
    · exact ⟨u, v, huv, (SimpleGraph.Walk.cons huv w).start_mem_support,
        w.support_subset_support_cons huv w.start_mem_support, ha, hv⟩

private theorem cross_of_inside_outside {n : ℕ} {a b x y : Fin (n + 1)}
    (hx₁ : a < x) (hx₂ : x < b) (hy : y < a ∨ b < y) :
    Dissection.Cross s(a, b) s(x, y) := by
  apply Dissection.cross_iff_strictlyAlternating.mpr
  rcases hy with hy | hy
  · exact ⟨y, a, x, b, ⟨hy, hx₁, hx₂⟩, Or.inr ⟨rfl, Sym2.eq_swap⟩⟩
  · exact ⟨a, x, b, y, ⟨hx₁, hx₂, hy⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem crossing_of_alternating_walks {n : ℕ} {G H : SimpleGraph (Fin (n + 1))}
    {a b c d : Fin (n + 1)} (hda : d < a) (hab : a < b) (hbc : b < c)
    (p : G.Walk a c) (q : H.Walk b d)
    (hd : ∀ v ∈ p.support, v ∉ q.support) :
    ∃ x y u v, G.Adj x y ∧ H.Adj u v ∧ Dissection.Cross s(u, v) s(x, y) := by
  have hb : a < b ∧ b < c := ⟨hab, hbc⟩
  have hn : ¬ (a < d ∧ d < c) := fun h => (not_lt_of_gt hda) h.1
  obtain ⟨u, v, huv, hu, hv, ⟨hau, huc⟩, hvout⟩ :=
    walk_crosses_cut q (fun z => a < z ∧ z < c) hb hn
  have hva : v ≠ a := fun h => hd a p.start_mem_support (h ▸ hv)
  have hvc : v ≠ c := fun h => hd c p.end_mem_support (h ▸ hv)
  have hne {z : Fin (n + 1)} (hz : z ∈ p.support) : z ≠ u ∧ z ≠ v :=
    ⟨fun he => hd z hz (he.symm ▸ hu), fun he => hd z hz (he.symm ▸ hv)⟩
  rcases lt_or_gt_of_ne (show v ≠ a from hva) with hva' | hav
  · have hcout : ¬ (v < c ∧ c < u) := fun h => (not_lt_of_gt huc) h.2
    obtain ⟨x, y, hxy, _, hy, ⟨hvx, hxu⟩, hyout⟩ :=
      walk_crosses_cut p (fun z => v < z ∧ z < u) ⟨hva', hau⟩ hcout
    have hy' : y < v ∨ u < y := by
      obtain ⟨hyu, hyv⟩ := hne hy
      fin_omega
    have hcross := cross_of_inside_outside hvx hxu hy'
    rw [@Sym2.eq_swap _ v u] at hcross
    exact ⟨x, y, u, v, hxy, huv, hcross⟩
  · have hcv : c < v := by fin_omega
    have haout : ¬ (u < a ∧ a < v) := fun h => (not_lt_of_gt hau) h.1
    obtain ⟨x, y, hxy, _, hy, ⟨hux, hxv⟩, hyout⟩ :=
      walk_crosses_cut p.reverse (fun z => u < z ∧ z < v) ⟨huc, hcv⟩ haout
    have hy' : y < u ∨ v < y := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
      obtain ⟨hyu, hyv⟩ := hne hy
      fin_omega
    exact ⟨x, y, u, v, hxy, huv, cross_of_inside_outside hux hxv hy'⟩

private theorem fringe_interval_of_delete_edge {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsTree) (hnc : ∀ x y u v, G.Adj x y → G.Adj u v →
      ¬ Dissection.Cross s(x, y) s(u, v))
    {u v a b c : Fin (n + 1)} (huv : G.Adj u v)
    (hroot : (G.deleteEdges {s(u, v)}).Reachable u 0)
    (ha : (G.deleteEdges {s(u, v)}).Reachable v a)
    (hc : (G.deleteEdges {s(u, v)}).Reachable v c) (hab : a < b) (hbc : b < c) :
    (G.deleteEdges {s(u, v)}).Reachable v b := by
  let H := G.deleteEdges {s(u, v)}
  have hbridge : ¬ H.Reachable u v :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_isBridge.mp hG.isAcyclic
      (e := s(u, v)) (show s(u, v) ∈ G.edgeSet from huv))
  have h0a : (0 : Fin (n + 1)) < a :=
    bot_lt_iff_ne_bot.mpr (fun h => hbridge (hroot.trans (h ▸ ha).symm))
  by_contra hb
  have hb' := (reachable_delete_edge_or hG.connected u v b).resolve_right hb
  obtain ⟨p⟩ := ha.symm.trans hc
  obtain ⟨q⟩ := hb'.symm.trans hroot
  have hd : ∀ x ∈ p.support, x ∉ q.support := by
    intro x hp hq
    exact hbridge (hroot.trans ((q.dropUntil x hq).reachable.symm.trans
      ((p.takeUntil x hp).reachable.symm.trans ha.symm)))
  obtain ⟨x, y, z, w, hxy, hzw, hcross⟩ :=
    crossing_of_alternating_walks h0a hab hbc p q hd
  exact hnc z w x y (SimpleGraph.deleteEdges_le _ hzw) (SimpleGraph.deleteEdges_le _ hxy) hcross

open SimpleGraph SimpleGraph.Walk BGW

noncomputable section

private def rootWalk {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) :
    G.Walk r v := by
  classical
  exact (hG.connected r v).some.toPath.val

private theorem rootWalk_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r v : V) :
    (rootWalk hG r v).IsPath := by
  classical
  exact (hG.connected r v).some.toPath.isPath

private theorem rootWalk_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r v : V} {p : G.Walk r v} (hp : p.IsPath) : rootWalk hG r v = p :=
  congrArg Subtype.val ((hG.isAcyclic.subsingleton_path r v).elim
    ⟨rootWalk hG r v, rootWalk_isPath hG r v⟩ ⟨p, hp⟩)

private theorem rootWalk_nil {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (v : V) :
    rootWalk hG v v = Walk.nil :=
  rootWalk_eq hG (by simp)

private def Down {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r u v : V) : Prop :=
  ∃ h : G.Adj u v, rootWalk hG r v = (rootWalk hG r u).concat h

private def Below {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (r u x : V) : Prop :=
  u ∈ (rootWalk hG r x).support

variable {V : Type*} {G : SimpleGraph V} {hG : G.IsTree} {r u v x : V}

private theorem down_adj (h : Down hG r u v) : G.Adj u v := h.choose

private theorem down_length (h : Down hG r u v) :
    (rootWalk hG r v).length = (rootWalk hG r u).length + 1 := by
  rw [h.choose_spec, Walk.length_concat]

private theorem down_ne_root (h : Down hG r u v) : v ≠ r := by
  rintro rfl
  have hl := down_length h
  rw [rootWalk_nil] at hl
  simp at hl

private theorem down_unique {w : V} (h : Down hG r u v) (hw : Down hG r w v) : u = w := by
  have he := congrArg Walk.penultimate (h.choose_spec.symm.trans hw.choose_spec)
  simpa only [Walk.penultimate_concat] using he

private theorem exists_down_of_ne (hv : v ≠ r) : ∃ u, Down hG r u v := by
  let p := rootWalk hG r v
  have hp : ¬p.Nil := fun h => hv h.eq.symm
  have he : (p.dropLast).concat (p.adj_penultimate hp) = p := p.concat_dropLast _
  refine ⟨p.penultimate, p.adj_penultimate hp, ?_⟩
  rw [rootWalk_eq hG (p := p.dropLast) (rootWalk_isPath hG r v).dropLast]
  exact he.symm

private theorem down_or_down_of_adj (h : G.Adj u v) : Down hG r u v ∨ Down hG r v u := by
  by_cases hu : Below hG r u v
  · exact Or.inl ⟨h, hG.isAcyclic.path_concat (rootWalk_isPath hG r u)
      (rootWalk_isPath hG r v) h hu⟩
  · have hv := hG.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (rootWalk_isPath hG r u) (rootWalk_isPath hG r v) h hu
    exact Or.inr ⟨h.symm, hG.isAcyclic.path_concat (rootWalk_isPath hG r v)
      (rootWalk_isPath hG r u) h.symm hv⟩

private theorem down_iff_cut : Down hG r u v ↔ G.Adj u v ∧
    (G.deleteEdges {s(u, v)}).Reachable u r := by
  constructor
  · intro h
    obtain ⟨ha, he⟩ := h
    refine ⟨ha, ((rootWalk hG r u).toDeleteEdge s(u, v) ?_).reachable.symm⟩
    intro hm
    have hv := (rootWalk hG r u).snd_mem_support_of_mem_edges hm
    have hp := rootWalk_isPath hG r v
    rw [he, isPath_concat] at hp
    exact hp.2 hv
  · rintro ⟨ha, hreach⟩
    rcases down_or_down_of_adj ha with h | h
    · exact h
    · have hp := rootWalk_isPath hG r u
      rw [h.choose_spec, isPath_concat] at hp
      have neigh : s(u, v) ∉ (rootWalk hG r v).edges :=
        fun hm => hp.2 ((rootWalk hG r v).fst_mem_support_of_mem_edges hm)
      have hr := ((rootWalk hG r v).toDeleteEdge s(u, v) neigh).reachable
      exact ((isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hG.isAcyclic ha))
        (hreach.trans hr)).elim

private theorem below_prefix [DecidableEq V] (h : Below hG r u x) :
    (rootWalk hG r u).support <+: (rootWalk hG r x).support := by
  rw [rootWalk_eq hG ((rootWalk_isPath hG r x).takeUntil h)]
  exact (rootWalk hG r x).support_takeUntil_prefix_support h

private theorem below_refl : Below hG r u u := (rootWalk hG r u).end_mem_support

private theorem below_root : Below hG r r x := (rootWalk hG r x).start_mem_support

private theorem below_trans [DecidableEq V] (hu : Below hG r u v) (hv : Below hG r v x) :
    Below hG r u x :=
  (below_prefix hv).subset hu

private theorem down_below (h : Down hG r u v) : Below hG r u v := by
  unfold Below
  rw [h.choose_spec, Walk.support_concat]
  exact List.mem_append_left _ (rootWalk hG r u).end_mem_support

private theorem below_of_down_iff_cut (h : Down hG r u v) :
    Below hG r v x ↔ (G.deleteEdges {s(u, v)}).Reachable v x := by
  classical
  have hb : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hG.isAcyclic (down_adj h))
  have hr := (down_iff_cut.mp h).2
  have hnot (hx : (G.deleteEdges {s(u, v)}).Reachable u x) : ¬ Below hG r v x := by
    intro hv
    obtain ⟨p⟩ := hr.symm.trans hx
    let q := p.toPath
    have hq := q.isPath.mapLe (G.deleteEdges_le {s(u, v)})
    unfold Below at hv
    rw [rootWalk_eq hG hq, Walk.support_mapLe_eq_support] at hv
    exact hb (hr.trans ((q.val.takeUntil v hv).reachable))
  constructor
  · intro hx
    exact (reachable_delete_edge_or hG.connected u v x).resolve_left (fun hu => hnot hu hx)
  · intro hx
    by_contra hn
    have he : s(u, v) ∉ (rootWalk hG r x).edges :=
      fun he => hn ((rootWalk hG r x).snd_mem_support_of_mem_edges he)
    have hp := ((rootWalk hG r x).toDeleteEdge s(u, v) he).reachable
    exact hb (hr.trans (hp.trans hx.symm))

private theorem below_child_exists (h : Below hG r u x) (hne : u ≠ x) :
    ∃ v, Down hG r u v ∧ Below hG r v x := by
  induction hl : (rootWalk hG r x).length using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have hxr : x ≠ r := by
      rintro rfl
      unfold Below at h
      rw [rootWalk_nil] at h
      exact hne (by simpa using h)
    obtain ⟨p, hp⟩ := exists_down_of_ne (hG := hG) hxr
    by_cases he : u = p
    · exact ⟨x, he ▸ hp, below_refl⟩
    · have hx : Below hG r u p := by
        unfold Below at h ⊢
        rw [hp.choose_spec, Walk.support_concat, List.mem_append, List.mem_singleton] at h
        exact h.resolve_right hne
      obtain ⟨v, huv, hv⟩ := ih _ (by have := down_length hp; omega) hx he rfl
      classical
      exact ⟨v, huv, below_trans hv (down_below hp)⟩

private theorem below_child_unique {w : V}
    (hv : Down hG r u v) (hw : Down hG r u w)
    (hvx : Below hG r v x) (hwx : Below hG r w x) : v = w := by
  classical
  have he : (rootWalk hG r v).support = (rootWalk hG r w).support := by
    have hlen : (rootWalk hG r v).support.length = (rootWalk hG r w).support.length := by
      simp only [Walk.length_support, down_length hv, down_length hw]
    exact (List.prefix_iff_eq_take.mp (below_prefix hvx)).trans
      (hlen ▸ (List.prefix_iff_eq_take.mp (below_prefix hwx)).symm)
  calc
    v = (rootWalk hG r v).support.getLast (by simp) := (Walk.getLast_support _).symm
    _ = (rootWalk hG r w).support.getLast (by simp) := List.getLast_congr (by simp) (by simp) he
    _ = w := Walk.getLast_support _

private def orderedKids {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsTree) (r u : V) : List V := by
  classical
  exact (Finset.univ.filter (Down hG r u)).sort

private theorem mem_orderedKids {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {hG : G.IsTree} {r u v : V} : v ∈ orderedKids hG r u ↔ Down hG r u v := by
  classical
  simp [orderedKids]

private theorem orderedKids_sorted {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsTree) (r u : V) : (orderedKids hG r u).SortedLT := by
  classical
  exact Finset.sortedLT_sort _

private def follow {V : Type*} (kids : V → List V) (u : V) : List ℕ → Option V
  | [] => some u
  | a :: w => (kids u)[a]?.bind (fun v => follow kids v w)

private theorem follow_append {kids : V → List V} (u : V) (a b : List ℕ) :
    follow kids u (a ++ b) = (follow kids u a).bind (fun v => follow kids v b) := by
  induction a generalizing u with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, follow, Option.bind_assoc]
    congr 1
    funext v
    exact ih v

section
variable [Fintype V] (kids : V → List V)
variable (hmem : ∀ u v, v ∈ kids u ↔ Down hG r u v)

private def recoverTree (u : V) : PlaneTree :=
  PlaneTree.node ((kids u).attach.map fun v =>
    have _hd := down_length ((hmem u v.1).mp v.2)
    have _hl := (rootWalk_isPath hG r v.1).length_lt
    recoverTree v.1)
termination_by Fintype.card V - (rootWalk hG r u).length
decreasing_by omega

private theorem recoverTree_children (u : V) :
    (recoverTree kids hmem u).children = (kids u).map (recoverTree kids hmem) := by
  conv_lhs => rw [recoverTree]
  simp [List.map_subtype]

private theorem recoverTree_fringe (u : V) (a : List ℕ) :
    (recoverTree kids hmem u).fringe? a = (follow kids u a).map (recoverTree kids hmem) := by
  induction a generalizing u with
  | nil => rfl
  | cons i a ih =>
    simp only [PlaneTree.fringe?_cons, recoverTree_children, List.getElem?_map, follow]
    cases h : (kids u)[i]? <;> simp [ih]

omit [Fintype V] in
include hmem in
private theorem below_of_follow {a : List ℕ} (ha : follow kids u a = some x) :
    Below hG r u x := by
  classical
  induction a generalizing u with
  | nil =>
    have he : u = x := Option.some.inj ha
    subst x
    exact below_refl
  | cons i a ih =>
    obtain ⟨v, hv, ha⟩ := Option.bind_eq_some_iff.mp ha
    exact below_trans (down_below ((hmem u v).mp (List.mem_of_getElem? hv))) (ih ha)

include hmem in
private theorem existsUnique_follow (hnodup : ∀ u, (kids u).Nodup) (hux : Below hG r u x) :
    ∃! a, follow kids u a = some x := by
  classical
  induction h : Fintype.card V - (rootWalk hG r u).length using Nat.strong_induction_on
      generalizing u with
  | h k ih =>
    by_cases he : u = x
    · subst x
      refine ⟨[], rfl, ?_⟩
      intro a ha
      cases a with
      | nil => rfl
      | cons i a =>
        obtain ⟨v, hv, ha⟩ := Option.bind_eq_some_iff.mp ha
        have hd := down_length ((hmem u v).mp (List.mem_of_getElem? hv))
        have hb := (below_prefix (below_of_follow kids hmem ha)).length_le
        simp only [Walk.length_support] at hb
        omega
    · obtain ⟨v, huv, hvx⟩ := below_child_exists hux he
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ((hmem u v).mpr huv)
      have hd := down_length huv
      have hvlt := (rootWalk_isPath hG r v).length_lt
      obtain ⟨a, ha, hau⟩ := ih _ (by omega) hvx rfl
      refine ⟨i :: a, by simp [follow, hi, ha], ?_⟩
      intro b hb
      cases b with
      | nil => exact (he (Option.some.inj hb)).elim
      | cons j b =>
        obtain ⟨w, hw, hb⟩ := Option.bind_eq_some_iff.mp hb
        obtain rfl : v = w := below_child_unique huv
          ((hmem u w).mp (List.mem_of_getElem? hw)) hvx (below_of_follow kids hmem hb)
        have hil := (List.getElem?_eq_some_iff.mp hi).1
        have hij := (List.Nodup.getElem?_inj hil (hnodup u)).mp (hi.trans hw.symm)
        rw [hij, hau b hb]

private theorem orderedShape_ext {t s : PlaneTree} (h : ∀ a, t.IsVertex a ↔ s.IsVertex a) :
    t = s := by
  induction t generalizing s with
  | node ts ih =>
    have hlen : ts.length = s.children.length := by
      have hdeg (i : ℕ) : i < ts.length ↔ i < s.children.length := by
        simpa [PlaneTree.rootDegree] using h [i]
      have h₁ := (hdeg ts.length).not.mp (Nat.lt_irrefl _)
      have h₂ := (hdeg s.children.length).not.mpr (Nat.lt_irrefl _)
      omega
    apply PlaneTree.ext
    rw [PlaneTree.children_node]
    apply List.ext_getElem hlen
    intro i hi hj
    apply ih _ (List.getElem_mem hi)
    intro a
    simpa [PlaneTree.IsVertex, List.getElem?_eq_getElem, hi, hj] using h (i :: a)

end

private def recoveryLabel (kids : V → List V) (u : V) (a : List ℕ) : V :=
  (follow kids u a).getD u

private theorem recoveryLabel_spec [Fintype V] {kids : V → List V}
    {hmem : ∀ u v, v ∈ kids u ↔ Down hG r u v} {a : List ℕ}
    (ha : (recoverTree kids hmem u).IsVertex a) :
    follow kids u a = some (recoveryLabel kids u a) := by
  obtain ⟨s, hs⟩ := ha
  rw [recoverTree_fringe] at hs
  unfold recoveryLabel
  cases h : follow kids u a with
  | none => simp [h] at hs
  | some v => rfl

private def recoveryEquiv [Fintype V] (kids : V → List V)
    (hmem : ∀ u v, v ∈ kids u ↔ Down hG r u v) (hnodup : ∀ u, (kids u).Nodup) :
    (recoverTree kids hmem r).Vertex ≃ V :=
  Equiv.ofBijective (fun a => recoveryLabel kids r a.1) (by
    constructor
    · intro a b hab
      apply Subtype.ext
      obtain ⟨c, _, hc⟩ := existsUnique_follow kids hmem hnodup
        (below_root (hG := hG) (r := r) (x := recoveryLabel kids r a.1))
      have hb := recoveryLabel_spec b.2
      change recoveryLabel kids r a.1 = recoveryLabel kids r b.1 at hab
      rw [← hab] at hb
      exact (hc _ (recoveryLabel_spec a.2)).trans (hc _ hb).symm
    · intro v
      obtain ⟨a, ha, _⟩ := existsUnique_follow kids hmem hnodup
        (below_root (hG := hG) (r := r) (x := v))
      exact ⟨⟨a, recoverTree kids hmem v, by rw [recoverTree_fringe, ha]; rfl⟩,
        by simp [recoveryLabel, ha]⟩)


section
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {hG : G.IsTree}
variable (hnc : ∀ x y u v, G.Adj x y → G.Adj u v → ¬ Dissection.Cross s(x, y) s(u, v))
variable {u v w x y : Fin (n + 1)}

include hnc in
private theorem below_interval (h : Down hG 0 u v)
    (hx : Below hG 0 v x) (hy : Below hG 0 v y) {z : Fin (n + 1)}
    (hxz : x < z) (hzy : z < y) : Below hG 0 v z := by
  rw [below_of_down_iff_cut h] at hx hy ⊢
  exact fringe_interval_of_delete_edge hG hnc (down_adj h) (down_iff_cut.mp h).2 hx hy hxz hzy

private theorem not_below_parent (h : Down hG 0 u v) : ¬ Below hG 0 v u := by
  intro hv
  have hl := (below_prefix hv).length_le
  simp only [Walk.length_support, down_length h] at hl
  omega

include hnc in
private theorem below_parent_lt (h : Down hG 0 u v) (hx : Below hG 0 v x) :
    (x < u ↔ v < u) ∧ x ≠ u := by
  have hn := not_below_parent h
  have hxu : x ≠ u := fun he => hn (he ▸ hx)
  refine ⟨⟨?_, ?_⟩, hxu⟩
  · intro hlt
    by_contra hnot
    have huv : u < v := lt_of_le_of_ne (le_of_not_gt hnot) (down_adj h).ne
    exact hn (below_interval hnc h hx below_refl hlt huv)
  · intro hlt
    by_contra hnot
    have hux : u < x := lt_of_le_of_ne (le_of_not_gt hnot) hxu.symm
    exact hn (below_interval hnc h below_refl hx hlt hux)

include hnc in
private theorem below_sibling_lt (hv : Down hG 0 u v) (hw : Down hG 0 u w)
    (hx : Below hG 0 v x) (hy : Below hG 0 w y) (hlt : v < w) : x < y := by
  have hd {z} (h₁ : Below hG 0 v z) (h₂ : Below hG 0 w z) : False :=
    (ne_of_lt hlt) (below_child_unique hv hw h₁ h₂)
  have hxw : x < w := by
    rcases lt_trichotomy x w with h | rfl | h
    · exact h
    · exact (hd hx below_refl).elim
    · exact (hd (below_interval hnc hv below_refl hx hlt h) below_refl).elim
  have hvy : v < y := by
    rcases lt_trichotomy v y with h | rfl | h
    · exact h
    · exact (hd below_refl hy).elim
    · exact (hd below_refl (below_interval hnc hw hy below_refl h hlt)).elim
  rcases lt_trichotomy x y with h | rfl | h
  · exact h
  · exact (hd hx hy).elim
  · exact (hd (below_interval hnc hv below_refl hx hvy h) hy).elim

end

section
variable {n : ℕ} {G : SimpleGraph (Fin (n + 1))} {hG : G.IsTree}
variable (hnc : ∀ x y u v, G.Adj x y → G.Adj u v → ¬ Dissection.Cross s(x, y) s(u, v))

private theorem graphLabel_side
    (hnc : ∀ x y u v, G.Adj x y → G.Adj u v → ¬ Dissection.Cross s(x, y) s(u, v))
    {u : List ℕ} {a : ℕ} {v : List ℕ}
    (hv : (graphShape hG 0).IsVertex (u ++ a :: v)) :
    (graphLabel hG 0 (u ++ a :: v) < graphLabel hG 0 u ↔
      a < graphCorner hG 0 (graphLabel hG 0 u)) ∧
      graphLabel hG 0 (u ++ a :: v) ≠ graphLabel hG 0 u := by
  obtain ⟨x, hx, hb⟩ := graphLabel_child_fringe hv
  obtain ⟨hs, hn⟩ := below_parent_lt (hG := hG) hnc
    (mem_orderedKids.mp (List.mem_of_getElem? hx)) hb
  exact ⟨hs.trans
    (lt_iff_lt_filter_length _ (orderedKids_sorted (hG := hG) _ _) hx), hn⟩

include hnc in
private theorem graphLabel_siblings {u v w : List ℕ} {a b : ℕ}
    (hv : (graphShape hG 0).IsVertex (u ++ a :: v))
    (hw : (graphShape hG 0).IsVertex (u ++ b :: w)) (hab : a < b) :
    graphLabel hG 0 (u ++ a :: v) < graphLabel hG 0 (u ++ b :: w) := by
  obtain ⟨x, hx, hbx⟩ := graphLabel_child_fringe hv
  obtain ⟨y, hy, hby⟩ := graphLabel_child_fringe hw
  have hxy : x < y := by
    obtain ⟨ha, hax⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hb, hby⟩ := List.getElem?_eq_some_iff.mp hy
    rw [← hax, ← hby]
    exact (List.pairwise_iff_getElem.mp
      (orderedKids_sorted (hG := hG) _ _).pairwise) a b ha hb hab
  exact below_sibling_lt (hG := hG) hnc (mem_orderedKids.mp (List.mem_of_getElem? hx))
    (mem_orderedKids.mp (List.mem_of_getElem? hy)) hbx hby hxy

end




end

end BGW.Combinatorics.NonCrossingTree
