/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Spine.ExplorationCyclePermAux
import all BGW.Spine.PointedShapeAux

/-!
# Products of the edge transpositions of a rooted tree

Private specialization of the transposition-cycle argument to present vertices of a rooted
locally finite tree. The parent-side and child-side endpoints and the connectedness and forest
arguments are kept here.
-/

@[expose] public section

noncomputable section

open Filter Set
open BGW BGW.LocallyFinite
open scoped Topology

namespace BGW.Spine

private def treeParent {x : EdgeMarkedTree ℝ} (u : {u : Address // Present x.1 u}) :
    {u : Address // Present x.1 u} :=
  ⟨u.1.dropLast, pointed_present_dropLast u.2⟩

private def treeRoot (x : EdgeMarkedTree ℝ) : {u : Address // Present x.1 u} :=
  ⟨[], present_nil x.1⟩

private def treeEdge {x : EdgeMarkedTree ℝ} (u : {u : Address // Present x.1 u}) :
    {u : Address // Present x.1 u} × {u : Address // Present x.1 u} :=
  (u, treeParent u)

private def treePerm {x : EdgeMarkedTree ℝ} (l : List {u : Address // Present x.1 u}) :
    Equiv.Perm {u : Address // Present x.1 u} :=
  ((l.map treeEdge).map (fun e => Equiv.swap e.1 e.2)).prod

private theorem prefix_dropLast_iff {e f : List ℕ} (hf : f ≠ []) (hfe : f ≠ e) :
    e <+: f ↔ e <+: f.dropLast := by
  constructor
  · intro hef
    obtain ⟨t, rfl⟩ := List.prefix_iff_exists_eq_append.mp hef
    have ht : t ≠ [] := by
      intro ht
      subst t
      exact hfe (List.append_nil e)
    induction t using List.reverseRecOn with
    | nil => exact (ht rfl).elim
    | append_singleton t i ih =>
      rw [← List.append_assoc, List.dropLast_concat]
      exact List.prefix_append e t
  · exact fun h => h.trans f.dropLast_prefix

private theorem not_prefix_dropLast {e : List ℕ} (he : e ≠ []) : ¬e <+: e.dropLast := by
  intro h
  have hlen := h.length_le
  simp only [List.length_dropLast] at hlen
  have hpos := List.length_pos_iff.mpr he
  omega

private theorem treeProduct_forest {x : EdgeMarkedTree ℝ}
    {l : List {u : Address // Present x.1 u}}
    (hne : ∀ u ∈ l, u.1 ≠ []) : Forest (l.map treeEdge) := by
  intro e he l' hsub hel hpath
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  have hside : ∀ u v : {u : Address // Present x.1 u}, Linked l' u v →
      (a.1 <+: u.1 ↔ a.1 <+: v.1) := by
    intro u v h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | ⟨f, hf, huv⟩
      · rfl
      · obtain ⟨b, hb, hfb⟩ := List.mem_map.mp (hsub f hf)
        subst f
        have hba : b ≠ a := by
          intro hba
          subst b
          exact hel hf
        have hiff : a.1 <+: b.1 ↔ a.1 <+: b.1.dropLast :=
          prefix_dropLast_iff (hne b hb) (fun h => hba (Subtype.ext h))
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hiff
        · exact hiff.symm
    | refl => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ huv hvw => exact huv.trans hvw
  exact not_prefix_dropLast (hne a ha) ((hside _ _ hpath).mp (List.prefix_refl a.1))

private theorem treeProduct_linked {x : EdgeMarkedTree ℝ}
    {l : List {u : Address // Present x.1 u}}
    (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l)
    (u : {u : Address // Present x.1 u}) :
    Linked (l.map treeEdge) (treeRoot x) u := by
  have aux : ∀ (a : Address) (ha : Present x.1 a),
      Linked (l.map treeEdge) (treeRoot x) ⟨a, ha⟩ := by
    intro a ha
    induction a using List.reverseRecOn with
    | nil => exact linked_refl _ _
    | append_singleton v i ih =>
      let u : {u : Address // Present x.1 u} := ⟨v ++ [i], ha⟩
      let p : {u : Address // Present x.1 u} := ⟨v, by simpa using pointed_present_dropLast ha⟩
      have huv : u.1 ≠ [] := by simp [u]
      have hp : Linked (l.map treeEdge) (treeRoot x) p := ih p.2
      have hedge : Linked (l.map treeEdge) p u := by
        apply linked_single
        refine Or.inr ⟨treeEdge u, ?_, Or.inr ⟨?_, ?_⟩⟩
        · exact List.mem_map.mpr ⟨u, hcomplete u huv, rfl⟩
        · apply Subtype.ext
          change v = (v ++ [i]).dropLast
          exact List.dropLast_concat.symm
        · apply Subtype.ext
          rfl
      exact Relation.EqvGen.trans _ _ _ hp hedge
  exact aux u.1 u.2

private theorem treeProduct_sameCycle {x : EdgeMarkedTree ℝ}
    {l : List {u : Address // Present x.1 u}} (hl : l.Nodup)
    (hne : ∀ u ∈ l, u.1 ≠ []) (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l)
    [Finite {u : Address // Present x.1 u}]
    (u v : {u : Address // Present x.1 u}) :
    (treePerm l).SameCycle u v := by
  have hlnodup : (l.map treeEdge).Nodup := by
    apply hl.map
    intro a b hab
    exact congrArg Prod.fst hab
  apply (sameCycle_swap_prod (l.map treeEdge) hlnodup
    (treeProduct_forest hne) u v).mpr
  exact Relation.EqvGen.trans _ _ _ (treeProduct_linked hcomplete u).symm
    (treeProduct_linked hcomplete v)

private theorem treeProduct_isCycle {x : EdgeMarkedTree ℝ}
    {l : List {u : Address // Present x.1 u}} (hl : l.Nodup)
    (hne : ∀ u ∈ l, u.1 ≠ []) (hcomplete : ∀ u, u.1 ≠ [] → u ∈ l)
    (a : {u : Address // Present x.1 u}) (ha : a ≠ treeRoot x)
    [Finite {u : Address // Present x.1 u}] :
    (treePerm l).IsCycle ∧ orderOf (treePerm l) =
      Nat.card {u : Address // Present x.1 u} := by
  let _ := Fintype.ofFinite {u : Address // Present x.1 u}
  let P := treePerm l
  have hmove : P (treeRoot x) ≠ treeRoot x := by
    intro hroot
    have hc := treeProduct_sameCycle hl hne hcomplete (treeRoot x) a
    change P.SameCycle (treeRoot x) a at hc
    obtain ⟨i, hi⟩ := hc
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hroot i] at hi
    exact ha hi.symm
  have hnonfixed (u : {u : Address // Present x.1 u}) : P u ≠ u := by
    intro hu
    apply hmove
    have hc := treeProduct_sameCycle hl hne hcomplete (treeRoot x) u
    change P.SameCycle (treeRoot x) u at hc
    obtain ⟨i, hi⟩ := hc
    have hi' : (P ^ i) (treeRoot x) = (P ^ i) u := by
      rw [hi, Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hu i]
    have hru : treeRoot x = u := (P ^ i).injective hi'
    rw [hru]
    exact hu
  have hcyc : P.IsCycle := by
    apply (Equiv.Perm.isCycle_iff_sameCycle hmove).mpr
    intro u
    constructor
    · intro h
      exact hnonfixed u
    · intro hu
      exact treeProduct_sameCycle hl hne hcomplete (treeRoot x) u
  have hsupport : P.support = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro u
    exact Equiv.Perm.mem_support.mpr (hnonfixed u)
  refine ⟨hcyc, ?_⟩
  rw [hcyc.orderOf, hsupport, Finset.card_univ, Nat.card_eq_fintype_card]

end BGW.Spine

end
