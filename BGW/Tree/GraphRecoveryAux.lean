/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import BGW.Tree.VertexFinite
import BGW.Tree.Fringe
import BGW.Tree.DFS
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Sort

/-!
# Recovery of plane trees from rooted graphs

This is the generic rooted-tree and graph-to-plane-tree recovery layer extracted from
`BGW.Combinatorics.NonCrossingTree.RecoveryAux`. It is independent of dissections;
crossing and interval arguments remain in that module.
-/

namespace BGW.Combinatorics.NonCrossingTree

private theorem reachable_delete_edge_or {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v x : V) :
    (G.deleteEdges {s(u, v)}).Reachable u x ∨ (G.deleteEdges {s(u, v)}).Reachable v x := by
  let H := G.deleteEdges {s(u, v)}
  obtain ⟨w⟩ := hG.preconnected u x
  have step {a b : V} (p : G.Walk a b)
      (ha : H.Reachable u a ∨ H.Reachable v a) :
      H.Reachable u b ∨ H.Reachable v b := by
    induction p with
    | nil => exact ha
    | @cons c d _ hcd p ih =>
      apply ih
      by_cases he : s(c, d) = s(u, v)
      · rcases Sym2.eq_iff.mp he with he | he
        · exact Or.inr (he.2.symm ▸ SimpleGraph.Reachable.rfl (G := H))
        · exact Or.inl (he.2.symm ▸ SimpleGraph.Reachable.rfl (G := H))
      · have h : H.Adj c d := SimpleGraph.deleteEdges_adj.mpr ⟨hcd, by simpa using he⟩
        exact ha.imp (fun hr => hr.trans h.reachable) (fun hr => hr.trans h.reachable)
  exact step w (Or.inl SimpleGraph.Reachable.rfl)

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


private theorem lt_iff_lt_filter_length {α : Type*} [LinearOrder α] (q : α)
    {xs : List α} (hs : xs.SortedLT) {i : ℕ} {x : α} (hi : xs[i]? = some x) :
    x < q ↔ i < (xs.filter fun v => decide (v < q)).length := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have hp := List.pairwise_cons.mp hs.pairwise
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst x
      by_cases h : a < q
      · simp [h]
      · have he : xs.filter (fun v => decide (v < q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro v hv
          simp [show ¬ v < q from not_lt_of_ge ((le_of_not_gt h).trans (hp.1 v hv).le)]
        simp [h, he]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      by_cases h : a < q
      · simpa [h] using ih hp.2.sortedLT hi
      · have he : xs.filter (fun v => decide (v < q)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro v hv
          simp [show ¬ v < q from not_lt_of_ge ((le_of_not_gt h).trans (hp.1 v hv).le)]
        have hx := hp.1 x (List.mem_of_getElem? hi)
        simp [h, he, show ¬ x < q by exact not_lt_of_ge ((le_of_not_gt h).trans hx.le)]


section
variable [Fintype V] [LinearOrder V]

private def graphShape (hG : G.IsTree) (r : V) : PlaneTree :=
  recoverTree (orderedKids hG r) (fun _ _ => mem_orderedKids) r

private def graphLabel (hG : G.IsTree) (r : V) (a : List ℕ) : V :=
  recoveryLabel (orderedKids hG r) r a

private def graphCorner (hG : G.IsTree) (r v : V) : ℕ :=
  ((orderedKids hG r v).filter fun x => decide (x < v)).length

private theorem graphCorner_root (hG : G.IsTree) (r : V) (hr : ∀ v, r ≤ v) :
    graphCorner hG r r = 0 := by
  simp [graphCorner, fun v => not_lt_of_ge (hr v)]

private theorem graphLabel_spec {a : List ℕ} (ha : (graphShape hG r).IsVertex a) :
    follow (orderedKids hG r) r a = some (graphLabel hG r a) :=
  recoveryLabel_spec ha

private theorem graphLabel_fringe {a : List ℕ} {t : PlaneTree}
    (ha : (graphShape hG r).fringe? a = some t) :
    t = recoverTree (orderedKids hG r) (fun _ _ => mem_orderedKids) (graphLabel hG r a) := by
  have hf := graphLabel_spec ⟨t, ha⟩
  unfold graphShape at ha
  rw [recoverTree_fringe, hf, Option.map_some] at ha
  exact (Option.some.inj ha).symm

private def graphLabelEquiv (hG : G.IsTree) (r : V) : (graphShape hG r).Vertex ≃ V :=
  recoveryEquiv (orderedKids hG r) (fun _ _ => mem_orderedKids)
    (fun u => (orderedKids_sorted hG r u).nodup)

private theorem graphShape_size (hG : G.IsTree) (r : V) :
    (graphShape hG r).size = Fintype.card V := by
  classical
  rw [← BGW.ContinuumTrees.FiniteTree.card_vertex]
  exact Fintype.card_congr (graphLabelEquiv hG r)

private theorem graphLabel_child_fringe {a : List ℕ} {i : ℕ} {b : List ℕ}
    (h : (graphShape hG r).IsVertex (a ++ i :: b)) :
    ∃ v, (orderedKids hG r (graphLabel hG r a))[i]? = some v ∧
      Below hG r v (graphLabel hG r (a ++ i :: b)) := by
  have ha := graphLabel_spec (h.prefix)
  have hab := graphLabel_spec h
  rw [follow_append, ha, Option.bind_some, follow] at hab
  obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp hab
  exact ⟨v, hv, below_of_follow _ (fun _ _ => mem_orderedKids) hb⟩

private theorem graphLabel_child {a : List ℕ} {i : ℕ}
    (h : (graphShape hG r).IsVertex (a ++ [i])) :
    Down hG r (graphLabel hG r a) (graphLabel hG r (a ++ [i])) := by
  have ha := graphLabel_spec (h.prefix)
  have hab := graphLabel_spec h
  rw [follow_append, ha, Option.bind_some, follow] at hab
  obtain ⟨v, hv, hb⟩ := Option.bind_eq_some_iff.mp hab
  have he : v = graphLabel hG r (a ++ [i]) := Option.some.inj hb
  rw [← he]
  exact mem_orderedKids.mp (List.mem_of_getElem? hv)

private theorem orderedKids_eq_ofFn {k : ℕ} (f : Fin k → V) (hf : StrictMono f)
    (h : ∀ v, Down hG r u v ↔ ∃ i, f i = v) :
    orderedKids hG r u = List.ofFn f := by
  classical
  have hn : (List.ofFn f).Nodup := List.nodup_ofFn.mpr hf.injective
  have he : (Finset.univ.filter (Down hG r u)) = (List.ofFn f).toFinset := by
    ext v
    simp [h v, eq_comm]
  rw [orderedKids, he]
  apply (List.toFinset_sort (· ≤ ·) hn).mpr
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.getElem_ofFn]
  exact (hf hab).le

private theorem follow_agrees {t : PlaneTree} {lab : List ℕ → V} (hr : lab [] = r)
    (hstep : ∀ a ts i, t.fringe? a = some (PlaneTree.node ts) → i < ts.length →
       (orderedKids hG r (lab a))[i]? = some (lab (a ++ [i])))
    {a : List ℕ} (ha : t.IsVertex a) :
    follow (orderedKids hG r) r a = some (lab a) := by
  induction a using List.reverseRecOn with
  | nil => simpa [follow] using hr.symm
  | append_singleton a i ih =>
    have ha' := ha.prefix
    have ⟨s, hs⟩ := ha'
    have hi : i < s.children.length := (PlaneTree.isVertex_append_singleton_iff hs i).mp ha
    rw [follow_append, ih ha', Option.bind_some, follow]
    rw [hstep a s.children i (by simpa only [PlaneTree.node_children] using hs) hi]
    rfl

private theorem shape_eq_of_follow {t : PlaneTree} {lab : List ℕ → V}
    (hfollow : ∀ a, t.IsVertex a → follow (orderedKids hG r) r a = some (lab a))
    (hcover : ∀ v, ∃ a, t.IsVertex a ∧ lab a = v) : t = graphShape hG r := by
  apply orderedShape_ext
  intro a
  constructor
  · intro ha
    exact ⟨_, by unfold graphShape; rw [recoverTree_fringe, hfollow a ha]; rfl⟩
  · intro ha
    have hh := graphLabel_spec ha
    obtain ⟨b, hb, he⟩ := hcover (graphLabel hG r a)
    have hfb := hfollow b hb
    rw [he] at hfb
    obtain ⟨c, _, hc⟩ := existsUnique_follow (orderedKids hG r)
      (fun _ _ => mem_orderedKids) (fun u => (orderedKids_sorted hG r u).nodup)
      (below_root (hG := hG) (r := r) (x := graphLabel hG r a))
    exact ((hc _ hfb).trans (hc _ hh).symm) ▸ hb

end

private theorem eq_filter_length_of_tests {α : Type*} [LinearOrder α] {xs : List α} {q : α}
    (hs : xs.SortedLT) {k : ℕ} (hk : k ≤ xs.length)
    (htest : ∀ i x, xs[i]? = some x → (i < k ↔ x < q)) :
    k = (xs.filter fun v => decide (v < q)).length := by
  have hl := List.length_filter_le (fun v => decide (v < q)) xs
  by_contra he
  have hlt : min k (xs.filter fun v => decide (v < q)).length < xs.length := by omega
  have hg := List.getElem?_eq_getElem hlt
  have ht := (htest _ _ hg).trans (lt_iff_lt_filter_length q hs hg)
  omega

private theorem degree_at_fringe {t s : PlaneTree} {i : ℕ} {u : List ℕ}
    (hi : t.vertices[i]? = some u) (hs : t.fringe? u = some s) :
    t.degrees.getD i 0 = s.rootDegree := by
  have he := congrArg (fun l : List (Option ℕ) => l[i]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map, hi, Option.map_some, hs] at he
  have hl : i < t.degrees.length := by
    simpa using (List.getElem?_eq_some_iff.mp hi).1
  rw [List.getD_eq_getElem _ _ hl]
  rw [List.getElem?_eq_getElem hl, Option.map_some] at he
  exact (Option.some.inj (Option.some.inj he)).symm

private theorem graphCorner_le_degree [Fintype V] [LinearOrder V] (hG : G.IsTree)
    (r : V) {i : ℕ} {u : List ℕ} (hi : (graphShape hG r).vertices[i]? = some u) :
    graphCorner hG r (graphLabel hG r u) ≤ (graphShape hG r).degrees.getD i 0 := by
  obtain ⟨t, ht⟩ := (PlaneTree.mem_vertices_iff _ _).mp (List.mem_of_getElem? hi)
  rw [degree_at_fringe hi ht, graphLabel_fringe ht, PlaneTree.rootDegree, recoverTree_children,
    List.length_map]
  exact List.length_filter_le _ _

private theorem getElem?_vertices_dfsEquiv_cast {n : ℕ} {t : PlaneTree} (ht : t.size = n)
    (i : Fin n) : t.vertices[i.1]? = some ((finCongr ht.symm).trans t.dfsEquiv i).1 :=
  PlaneTree.getElem?_vertices_dfsEquiv t (finCongr ht.symm i)

private def addressLabel {X Y : Type*} {t : PlaneTree}
    (idx : t.Vertex → X) (val : X → Y) (fallback : Y) (a : List ℕ) : Y := by
  classical
  exact if h : t.IsVertex a then val (idx ⟨a, h⟩) else fallback

private theorem loopFree_edges_ext {V : Type*} {s t : Finset (Sym2 V)}
    (hs : ∀ e ∈ s, ¬e.IsDiag) (ht : ∀ e ∈ t, ¬e.IsDiag)
    (hadj : ∀ x y, (fromEdgeSet (s : Set (Sym2 V))).Adj x y ↔
      (fromEdgeSet (t : Set (Sym2 V))).Adj x y) : s = t := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h (a : Finset (Sym2 V)) (ha : ∀ e ∈ a, ¬e.IsDiag) :
        (fromEdgeSet (a : Set (Sym2 V))).Adj x y ↔ s(x, y) ∈ a := by
      rw [fromEdgeSet_adj]
      refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
      simpa only [Sym2.mk_isDiag_iff] using ha _ he
    exact (h s hs).symm.trans ((hadj x y).trans (h t ht))

private theorem down_adj_iff_indices {n : ℕ} {p : 0 < n} {root : V}
    {c : Fin n → V} {parent : {j : Fin n // j.1 ≠ 0} → Fin n}
    (hc : Function.Injective c) (hr : c ⟨0, p⟩ = root)
    (hd : ∀ j, Down hG root (c (parent j)) (c j.1)) {i j : Fin n} :
    ((∃ hi : i.1 ≠ 0, parent ⟨i, hi⟩ = j) ∨
      (∃ hj : j.1 ≠ 0, parent ⟨j, hj⟩ = i)) ↔
      G.Adj (c i) (c j) := by
  have route {i j : Fin n} (h : Down hG root (c i) (c j)) :
      ∃ hj : j.1 ≠ 0, parent ⟨j, hj⟩ = i := by
    have hj : j.1 ≠ 0 := fun he =>
      down_ne_root h ((congrArg c (Fin.ext he : j = ⟨0, p⟩)).trans hr)
    exact ⟨hj, hc (down_unique (hd ⟨j, hj⟩) h)⟩
  constructor
  · rintro (⟨hi, rfl⟩ | ⟨hj, rfl⟩)
    · exact (down_adj (hd ⟨i, hi⟩)).symm
    · exact down_adj (hd ⟨j, hj⟩)
  · intro h
    exact (down_or_down_of_adj h).elim (fun h => Or.inr (route h)) (fun h => Or.inl (route h))


private theorem indexed_down {n : ℕ} {hn : 0 < n} {c : Fin n → V}
    {parent : {i : Fin n // i.1 ≠ 0} → Fin n}
    (hc : Function.Injective c) (hparent : ∀ i, (parent i).1 < i.1.1)
    (ha : ∀ i, G.Adj (c i.1) (c (parent i))) (i : {i : Fin n // i.1 ≠ 0}) :
    Down hG (c ⟨0, hn⟩) (c (parent i)) (c i.1) := by
  let H := G.deleteEdges {s(c (parent i), c i.1)}
  have hreach (k : ℕ) : ∀ j : Fin n, j.1 = k → k < i.1.1 →
      H.Reachable (c j) (c ⟨0, hn⟩) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj hk
      by_cases h : j.1 = 0
      · have hj0 : j = ⟨0, hn⟩ := Fin.ext h
        rw [hj0]
      · let j' : {i : Fin n // i.1 ≠ 0} := ⟨j, h⟩
        have hlt := hparent j'
        change (parent j').1 < j.1 at hlt
        have hadj : H.Adj (c j) (c (parent j')) := by
          apply deleteEdges_adj.mpr
          refine ⟨ha j', ?_⟩
          rw [Set.mem_singleton_iff]
          intro he
          rcases Sym2.eq_iff.mp he with he | he
          · rw [hc he.2] at hlt
            omega
          · rw [hc he.1] at hj
            omega
        exact hadj.reachable.trans (ih _ (by omega) _ rfl (by omega))
  exact down_iff_cut.mpr ⟨(ha i).symm, hreach _ _ rfl (hparent i)⟩


private theorem connected_of_indexed_parent {n : ℕ} (hn : 0 < n) {c : Fin n → V}
    {parent : {i : Fin n // i.1 ≠ 0} → Fin n}
    (hc : Function.Surjective c) (hparent : ∀ i, (parent i).1 < i.1.1)
    (ha : ∀ i, G.Adj (c i.1) (c (parent i))) : G.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨c ⟨0, hn⟩, ?_⟩
  intro v
  obtain ⟨i, rfl⟩ := hc v
  induction k : i.1 using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases hi : i.1 = 0
    · rw [show i = ⟨0, hn⟩ from Fin.ext hi]
    · exact (ih _ (k ▸ hparent ⟨i, hi⟩) (parent ⟨i, hi⟩) rfl).trans
        (ha ⟨i, hi⟩).symm.reachable

private theorem edgeSet_fromLoopFree {V : Type*} {s : Finset (Sym2 V)}
    (hs : ∀ e ∈ s, ¬e.IsDiag) : (fromEdgeSet (s : Set (Sym2 V))).edgeSet = s := by
  rw [edgeSet_fromEdgeSet]
  exact Set.ext fun e => ⟨And.left, fun he => ⟨he, hs _ he⟩⟩


end

end BGW.Combinatorics.NonCrossingTree
