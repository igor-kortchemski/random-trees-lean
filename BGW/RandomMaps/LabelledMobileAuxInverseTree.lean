/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxIncidence
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxInverseIncidence

/-!
# The inverse incidence tree of a planar rotation system

Descending darts supply the edges between non-point vertices and faces. Connectivity
and the Euler equality give a tree, with one distinct incidence edge for each descent.
-/

noncomputable section
namespace BGW.RandomMaps

private abbrev DescendingDart {m : ℕ} (R : RawOrientedPointedMap m) :=
  {d : Fin (2 * m) // isDescent R d = true}

private abbrev NonpointVertex {m : ℕ} (R : RawOrientedPointedMap m) :=
  {v : OrbitClass R.rotation.vertex // v ≠ R.point}

private def inverseIncidenceWhite {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) : NonpointVertex R :=
  ⟨orbit R.rotation.vertex d.1, by
    intro h
    have hz := (of_decide_eq_true d.2 : rawDistance R d.1 =
      rawDistance R (R.rotation.edge d.1) + 1)
    have hzero : rawDistance R d.1 = 0 := by simp [rawDistance, h]
    have hpos : 0 ≤ rawDistance R (R.rotation.edge d.1) := by unfold rawDistance; positivity
    omega⟩

private def inverseIncidenceBlack {m : ℕ} (R : RawOrientedPointedMap m)
    (d : DescendingDart R) : OrbitClass (facePerm R.rotation) :=
  orbit (facePerm R.rotation) (R.rotation.edge d.1)

private theorem inverseIncidenceWhite_surjective {m : ℕ} (R : RawOrientedPointedMap m) :
    Function.Surjective (inverseIncidenceWhite R) := by
  rintro ⟨v, hv⟩
  let G := mapSimpleGraph R.rotation
  have hC : G.Connected := mapSimpleGraph_connected R.rotation
  obtain ⟨p, hp⟩ := hC.exists_walk_length_eq_dist v R.point
  cases p with
  | nil => exact (hv rfl).elim
  | @cons _ u _ h p =>
    have h₁ := G.dist_le p
    have h₂ : G.dist v R.point ≤ G.dist v u + G.dist u R.point := hC.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h₂
    rw [SimpleGraph.Walk.length_cons] at hp
    have hdist : G.dist v R.point = G.dist u R.point + 1 := by omega
    obtain ⟨d, hd, he⟩ := h
    refine ⟨⟨d, ?_⟩, Subtype.ext hd⟩
    apply decide_eq_true
    change (G.dist (orbit R.rotation.vertex d) R.point : ℤ) =
      (G.dist (orbit R.rotation.vertex (R.rotation.edge d)) R.point : ℤ) + 1
    rw [hd, he]
    exact_mod_cast hdist

private theorem rawDistance_vertex {m : ℕ} (R : RawOrientedPointedMap m)
    (d : Fin (2 * m)) : rawDistance R (R.rotation.vertex d) = rawDistance R d := by
  have h := rawDistance_symm_vertex R (R.rotation.vertex d)
  rwa [Equiv.symm_apply_apply, eq_comm] at h

private theorem inverseIncidenceBlack_surjective {m : ℕ} (R : RawOrientedPointedMap m) :
    Function.Surjective (inverseIncidenceBlack R) := by
  intro f
  obtain ⟨d, hd⟩ := Quotient.exists_rep f
  let q := facePerm R.rotation
  have hface (k : ℕ) : orbit q ((q ^ k) d) = f :=
    (Quotient.sound ((Equiv.Perm.SameCycle.refl q d).pow_left (n := k))).trans hd
  by_contra h
  have hd' (k : ℕ) : isDescent R ((q ^ k) d) = true := by
    let e := (q ^ k) d
    cases hf : isDescent R e with
    | true => rfl
    | false =>
      exfalso
      have he : isDescent R (R.rotation.edge e) = true := by
        rw [isDescent_edge, hf]
        rfl
      apply h
      refine ⟨⟨R.rotation.edge e, he⟩, ?_⟩
      change orbit q (R.rotation.edge (R.rotation.edge e)) = f
      rw [R.rotation.edge_involutive]
      exact hface k
  have hwalk (k : ℕ) : rawDistance R ((q ^ k) d) = rawDistance R d - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdec : rawDistance R ((q ^ k) d) = rawDistance R (R.rotation.edge ((q ^ k) d)) + 1 :=
        of_decide_eq_true (hd' k)
      rw [pow_succ', Equiv.Perm.mul_apply]
      change rawDistance R (R.rotation.vertex (R.rotation.edge ((q ^ k) d))) = _
      rw [rawDistance_vertex]
      omega
  have hfin := hwalk (orderOf q)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply] at hfin
  have hpos := orderOf_pos q
  omega

private def descentOf {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) : DescendingDart R :=
  if hd : isDescent R d = true then ⟨d, hd⟩ else
    ⟨R.rotation.edge d, by
      rw [isDescent_edge, Bool.eq_false_iff.mpr hd]
      rfl⟩

private theorem descentOf_edge {m : ℕ} (R : RawOrientedPointedMap m) (d : Fin (2 * m)) :
    descentOf R (R.rotation.edge d) = descentOf R d := by
  apply Subtype.ext
  cases hd : isDescent R d <;> simp [descentOf, isDescent_edge, hd, R.rotation.edge_involutive]

private theorem inverseIncidenceGraph_connected {m : ℕ} (R : RawOrientedPointedMap m) :
    (indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)).Connected := by
  let w := inverseIncidenceWhite R
  let b := inverseIncidenceBlack R
  let G := indexedIncidenceGraph w b
  let L (d : DescendingDart R) := G.connectedComponentMk (Sum.inl (w d))
  let B (d : DescendingDart R) := G.connectedComponentMk (Sum.inr (b d))
  have hLB (d : DescendingDart R) : L d = B d :=
    SimpleGraph.ConnectedComponent.sound (indexedIncidenceGraph_adj w b d).reachable
  let c (d : Fin (2 * m)) := L (descentOf R d)
  have hα (d : Fin (2 * m)) : c (R.rotation.edge d) = c d := congrArg L (descentOf_edge R d)
  have hσinv := inverseIncidence_rotational_invariant R c hα (by
    intro a d ha hd h
    unfold c descentOf
    rw [dite_eq_left ha, dite_eq_left hd]
    exact congrArg (fun v => G.connectedComponentMk (Sum.inl v))
      (Subtype.ext (Quotient.sound h))) (by
    intro a d ha hd h
    change L (descentOf R a) = L (descentOf R d)
    rw [hLB, hLB]
    apply congrArg (fun f => G.connectedComponentMk (Sum.inr f))
    change orbit (facePerm R.rotation) (R.rotation.edge (descentOf R a).1) =
      orbit (facePerm R.rotation) (R.rotation.edge (descentOf R d).1)
    rw [descentOf, descentOf, dite_eq_right (by simp [ha]), dite_eq_right (by simp [hd]),
      R.rotation.edge_involutive, R.rotation.edge_involutive]
    exact Quotient.sound h)
  have hσ (d : Fin (2 * m)) : c (R.rotation.vertex d) = c d := by
    have h := hσinv (R.rotation.vertex d)
    rwa [Equiv.symm_apply_apply, eq_comm] at h
  have hαinv (d : Fin (2 * m)) : c (R.rotation.edge.symm d) = c d := by
    have h := hα (R.rotation.edge.symm d)
    rwa [Equiv.apply_symm_apply, eq_comm] at h
  have hconst (a d : Fin (2 * m)) : c a = c d := by
    obtain ⟨l, hl, he⟩ := R.rotation.connected a d
    rw [← he]
    clear he
    induction l generalizing a with
    | nil => rfl
    | cons g l ih =>
      have hs : c (g a) = c a := by
        rcases hl g List.mem_cons_self with rfl | rfl | rfl | rfl
        · exact hα a
        · exact hαinv a
        · exact hσ a
        · exact hσinv a
      exact hs.symm.trans (ih (g a) (fun h hm => hl h (List.mem_cons_of_mem _ hm)))
  have hc (a d : DescendingDart R) : L a = L d := by
    have h := hconst a.1 d.1
    change L (descentOf R a.1) = L (descentOf R d.1) at h
    rwa [descentOf, descentOf, dite_eq_left a.2, dite_eq_left d.2] at h
  let a : DescendingDart R := ⟨rawRootSource R, rawRootSource_isDescent R⟩
  apply G.connected_iff_exists_forall_reachable.mpr
  refine ⟨Sum.inl (w a), ?_⟩
  rintro (v | f)
  · obtain ⟨d, rfl⟩ := inverseIncidenceWhite_surjective R v
    exact SimpleGraph.ConnectedComponent.exact (hc a d)
  · obtain ⟨d, rfl⟩ := inverseIncidenceBlack_surjective R f
    exact SimpleGraph.ConnectedComponent.exact ((hc a d).trans (hLB d))

private theorem card_descendingDart {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (DescendingDart R) = m := by
  let f : DescendingDart R ⊕ DescendingDart R → Fin (2 * m) :=
    Sum.elim Subtype.val (fun d => R.rotation.edge d.1)
  have h : Function.Bijective f := by
    constructor
    · rintro (a | a) (d | d) he
      · exact congrArg Sum.inl (Subtype.ext he)
      · have h := congrArg (isDescent R) he
        change isDescent R a.1 = isDescent R (R.rotation.edge d.1) at h
        rw [a.2, isDescent_edge, d.2] at h
        contradiction
      · have h := congrArg (isDescent R) he
        change isDescent R (R.rotation.edge a.1) = isDescent R d.1 at h
        rw [isDescent_edge, a.2, d.2] at h
        contradiction
      · exact congrArg Sum.inr (Subtype.ext (R.rotation.edge.injective he))
    · intro d
      cases hd : isDescent R d with
      | true => exact ⟨Sum.inl ⟨d, hd⟩, rfl⟩
      | false =>
        have hp : isDescent R (R.rotation.edge d) = true := by
          rw [isDescent_edge, hd]
          rfl
        exact ⟨Sum.inr ⟨R.rotation.edge d, hp⟩, R.rotation.edge_involutive d⟩
  have hc := Nat.card_congr (Equiv.ofBijective f h)
  rw [Nat.card_sum, Nat.card_fin] at hc
  omega

private theorem card_inverseVertex {m : ℕ} (R : RawOrientedPointedMap m) :
    Nat.card (NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)) = m + 1 := by
  classical
  have hv : Nat.card (NonpointVertex R) + 1 = Nat.card (OrbitClass R.rotation.vertex) := by
    rw [← Finite.card_option]
    exact Nat.card_congr (Equiv.optionSubtypeNe R.point)
  rw [Nat.card_sum]
  have he := R.rotation.genus_zero
  change Nat.card (OrbitClass R.rotation.vertex) + Nat.card (OrbitClass (facePerm R.rotation)) =
    m + 2 at he
  omega

private theorem inverseIncidenceGraph_isTree {m : ℕ} (R : RawOrientedPointedMap m) :
    (indexedIncidenceGraph (inverseIncidenceWhite R) (inverseIncidenceBlack R)).IsTree := by
  classical
  let w := inverseIncidenceWhite R
  let b := inverseIncidenceBlack R
  let G := indexedIncidenceGraph w b
  have hconn : G.Connected := inverseIncidenceGraph_connected R
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hE : Nat.card G.edgeSet ≤ m := by
    exact (Nat.card_le_card_of_surjective _ (indexedIncidenceEdge_surjective w b)).trans
      (card_descendingDart R).le
  have hV := card_inverseVertex R
  have hEq : Nat.card G.edgeSet + 1 =
      Nat.card (NonpointVertex R ⊕ OrbitClass (facePerm R.rotation)) := by omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hEq⟩

end BGW.RandomMaps
