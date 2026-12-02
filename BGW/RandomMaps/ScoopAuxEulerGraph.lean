/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.ScoopAuxEulerOrbits
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Contracted graphs for a list of transpositions

The vertices are the orbits of a fixed permutation. Every listed transposition contributes an
edge, with loops discarded. The component count changes by at most one when an edge is added.
-/

noncomputable section

namespace BGW.RandomMaps.ScoopEuler

open Equiv Equiv.Perm

variable {D : Type*} [Finite D] [DecidableEq D]

private def swapGraph (σ : Perm D) (l : List (D × D)) : SimpleGraph (OrbitClass σ) where
  Adj u v := u ≠ v ∧ ∃ p ∈ l,
    (u = orbit σ p.1 ∧ v = orbit σ p.2) ∨ (u = orbit σ p.2 ∧ v = orbit σ p.1)
  symm := by
    constructor
    rintro u v ⟨hne, p, hp, h | h⟩
    · exact ⟨hne.symm, p, hp, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, p, hp, Or.inl ⟨h.2, h.1⟩⟩
  loopless := by
    constructor
    intro u
    simp

omit [Finite D] [DecidableEq D] in
private theorem swapGraph_cons (σ : Perm D) (p : D × D) (l : List (D × D)) :
    swapGraph σ (p :: l) = swapGraph σ l ⊔ SimpleGraph.edge (orbit σ p.1) (orbit σ p.2) := by
  ext u v
  simp only [swapGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj, List.mem_cons]
  aesop

omit [Finite D] [DecidableEq D] in
private theorem swapGraph_le_cons (σ : Perm D) (p : D × D) (l : List (D × D)) :
    swapGraph σ l ≤ swapGraph σ (p :: l) := by
  rw [swapGraph_cons]
  exact le_sup_left

omit [Finite D] in
private theorem swapGraph_prod_reachable (σ : Perm D) (l : List (D × D)) (x : D) :
    (swapGraph σ l).Reachable (orbit σ x)
      (orbit σ ((l.map fun p => Equiv.swap p.1 p.2).prod x)) := by
  induction l with
  | nil => exact .rfl
  | cons p l ih =>
    have hfirst := ih.mono (swapGraph_le_cons σ p l)
    have hstep : (swapGraph σ (p :: l)).Reachable
        (orbit σ ((l.map fun p => Equiv.swap p.1 p.2).prod x))
        (orbit σ ((Equiv.swap p.1 p.2) ((l.map fun p => Equiv.swap p.1 p.2).prod x))) := by
      by_cases hz₁ : (l.map fun p => Equiv.swap p.1 p.2).prod x = p.1
      · rw [hz₁, Equiv.swap_apply_left]
        by_cases hp : orbit σ p.1 = orbit σ p.2
        · rw [← hp]
        · exact (show (swapGraph σ (p :: l)).Adj _ _ from
            ⟨hp, p, List.mem_cons_self, Or.inl ⟨rfl, rfl⟩⟩).reachable
      · by_cases hz₂ : (l.map fun p => Equiv.swap p.1 p.2).prod x = p.2
        · rw [hz₂, Equiv.swap_apply_right]
          by_cases hp : orbit σ p.1 = orbit σ p.2
          · rw [hp]
          · exact (show (swapGraph σ (p :: l)).Adj _ _ from
              ⟨Ne.symm hp, p, List.mem_cons_self, Or.inr ⟨rfl, rfl⟩⟩).reachable
        · rw [Equiv.swap_apply_of_ne_of_ne hz₁ hz₂]
    simpa only [List.map_cons, List.prod_cons, mul_apply] using hfirst.trans hstep

private theorem swapGraph_sameCycle_prod_reachable (σ : Perm D) (l : List (D × D)) {x y : D}
    (h : ((l.map fun p => Equiv.swap p.1 p.2).prod * σ).SameCycle x y) :
    (swapGraph σ l).Reachable (orbit σ x) (orbit σ y) := by
  let τ := (l.map fun p => Equiv.swap p.1 p.2).prod
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n generalizing x with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ', mul_apply]
    have hz : (swapGraph σ l).Reachable (orbit σ x)
        (((orbit σ (((τ * σ) ^ n) x)))) := ih
    have hs : orbit σ (((τ * σ) ^ n) x) = orbit σ (σ (((τ * σ) ^ n) x)) :=
      orbit_eq (sameCycle_apply_right.mpr (SameCycle.refl σ _))
    have ht := swapGraph_prod_reachable σ l (σ (((τ * σ) ^ n) x))
    rw [← hs] at ht
    exact hz.trans ht

omit [Finite D] in
private theorem swapGraph_connected (σ : Perm D) (l : List (D × D))
    (hconn : RotationConnected (l.map fun p => Equiv.swap p.1 p.2).prod σ) (d₀ : D) :
    (swapGraph σ l).Connected := by
  let τ := (l.map fun p => Equiv.swap p.1 p.2).prod
  refine { nonempty := ⟨orbit σ d₀⟩, preconnected := ?_ }
  intro v w
  induction v using Quotient.inductionOn with
  | _ d =>
    induction w using Quotient.inductionOn with
    | _ e =>
      obtain ⟨gs, hgs, hde⟩ := hconn d e
      have hstep (g : Perm D) (hg : g ∈ gs) (x : D) :
          (swapGraph σ l).Reachable (orbit σ x) (orbit σ (g x)) := by
        rcases hgs g hg with hg | hg | hg | hg
        · rw [hg]
          exact swapGraph_prod_reachable σ l x
        · rw [hg]
          have h := swapGraph_prod_reachable σ l (τ.symm x)
          rw [τ.apply_symm_apply] at h
          exact h.symm
        · rw [hg]
          have he : orbit σ (σ x) = orbit σ x :=
            orbit_eq (sameCycle_apply_left.mpr (SameCycle.refl σ x))
          rw [he]
        · rw [hg]
          have he : orbit σ (σ.symm x) = orbit σ x :=
            orbit_eq (sameCycle_symm_apply_left.mpr (SameCycle.refl σ x))
          rw [he]
      have hreach : ∀ (words : List (Perm D)), words ⊆ gs → ∀ x : D,
          (swapGraph σ l).Reachable (orbit σ x)
            (orbit σ (words.foldl (fun z g => g z) x)) := by
        intro words
        induction words with
        | nil => intro _ _; exact .rfl
        | cons g words ih =>
          intro hw x
          exact (hstep g (hw List.mem_cons_self) x).trans
            (ih (fun a ha => hw (List.mem_cons_of_mem g ha)) (g x))
      rw [← hde]
      exact hreach gs (fun _ h => h) d

private def connectedComponentEquivOfReachable {V : Type*} {G K : SimpleGraph V}
    (h : ∀ u v, G.Reachable u v ↔ K.Reachable u v) :
    G.ConnectedComponent ≃ K.ConnectedComponent where
  toFun := Quot.lift K.connectedComponentMk fun a b hab => Quot.sound ((h a b).mp hab)
  invFun := Quot.lift G.connectedComponentMk fun a b hab => Quot.sound ((h a b).mpr hab)
  left_inv := Quot.ind fun _ => _root_.rfl
  right_inv := Quot.ind fun _ => _root_.rfl

private def bottomConnectedComponentEquiv (V : Type*) :
    (⊥ : SimpleGraph V).ConnectedComponent ≃ V where
  toFun := Quot.lift id fun _ _ hab => SimpleGraph.reachable_bot.mp hab
  invFun := (⊥ : SimpleGraph V).connectedComponentMk
  left_inv := Quot.ind fun _ => _root_.rfl
  right_inv := fun _ => _root_.rfl

private theorem reachable_sup_edge_iff {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (huv : G.Reachable u v) : (G ⊔ SimpleGraph.edge u v).Reachable x y ↔ G.Reachable x y := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact .rfl
    | cons h w ih =>
      apply SimpleGraph.Reachable.trans ?_ ih
      rcases h with h | h
      · exact h.reachable
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [huv, huv.symm]
  · exact fun h => h.mono le_sup_left

private theorem reachable_sup_edge_iff' {V : Type*} {G : SimpleGraph V} (u v x y : V) :
    (G ⊔ SimpleGraph.edge u v).Reachable x y ↔
      G.Reachable x y ∨ (G.Reachable x u ∧ G.Reachable v y) ∨
        (G.Reachable x v ∧ G.Reachable u y) := by
  let R : V → V → Prop := fun x y => G.Reachable x y ∨
    (G.Reachable x u ∧ G.Reachable v y) ∨ (G.Reachable x v ∧ G.Reachable u y)
  have hrfl (x : V) : R x x := Or.inl .rfl
  have hsymm {x y : V} (h : R x y) : R y x := by
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h.2.symm, h.1.symm⟩)
    · exact Or.inr (Or.inl ⟨h.2.symm, h.1.symm⟩)
  have htrans {x y z : V} (hxy : R x y) (hyz : R y z) : R x z := by
    rcases hxy with hxy | hxy | hxy <;> rcases hyz with hyz | hyz | hyz
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr (Or.inl ⟨hxy.trans hyz.1, hyz.2⟩)
    · exact Or.inr (Or.inr ⟨hxy.trans hyz.1, hyz.2⟩)
    · exact Or.inr (Or.inl ⟨hxy.1, hxy.2.trans hyz⟩)
    · exact Or.inl ((hxy.1.trans hyz.1.symm).trans (hxy.2.symm.trans hyz.2))
    · exact Or.inl (hxy.1.trans hyz.2)
    · exact Or.inr (Or.inr ⟨hxy.1, hxy.2.trans hyz⟩)
    · exact Or.inl (hxy.1.trans hyz.2)
    · exact Or.inr (Or.inr ⟨hxy.1, hyz.2⟩)
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact hrfl _
    | cons h w ih =>
      apply htrans ?_ ih
      rcases h with h | h
      · exact Or.inl h.reachable
      · rw [SimpleGraph.edge_adj] at h
        rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨.rfl, .rfl⟩)
        · exact Or.inr (Or.inr ⟨.rfl, .rfl⟩)
  · intro h
    have huv' : (G ⊔ SimpleGraph.edge u v).Reachable u v := by
      by_cases he : u = v
      · subst v
        exact .rfl
      · exact (show (SimpleGraph.edge u v).Adj u v from by
          simp [SimpleGraph.edge_adj, he]).reachable.mono le_sup_right
    rcases h with h | h | h
    · exact h.mono le_sup_left
    · exact (h.1.mono le_sup_left).trans (huv'.trans (h.2.mono le_sup_left))
    · exact (h.1.mono le_sup_left).trans (huv'.symm.trans (h.2.mono le_sup_left))

private theorem card_components_sup_edge_le_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (u v : V) :
    Nat.card G.ConnectedComponent ≤
      Nat.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent + 1 := by
  classical
  by_cases huv : G.Reachable u v
  · have hc := Nat.card_congr (connectedComponentEquivOfReachable fun x y =>
      reachable_sup_edge_iff huv)
    omega
  · let K := G ⊔ SimpleGraph.edge u v
    let F : G.ConnectedComponent → Option K.ConnectedComponent := Quot.lift
      (fun x => if G.Reachable u x then some (K.connectedComponentMk u) else
        if G.Reachable v x then none else some (K.connectedComponentMk x)) (by
        intro x y hxy
        have hk : K.Reachable x y := hxy.mono le_sup_left
        have hu : G.Reachable u x ↔ G.Reachable u y :=
          ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
        have hv : G.Reachable v x ↔ G.Reachable v y :=
          ⟨fun h => h.trans hxy, fun h => h.trans hxy.symm⟩
        simp only [hu, hv, show K.connectedComponentMk x = K.connectedComponentMk y from
          Quot.sound hk])
    have hF : Function.Injective F := by
      intro x y
      induction x using Quot.ind with
      | _ x =>
        induction y using Quot.ind with
        | _ y =>
          intro heq
          by_cases hux : G.Reachable u x
          · by_cases huy : G.Reachable u y
            · exact Quot.sound (hux.symm.trans huy)
            · by_cases hvy : G.Reachable v y
              · simp [F, hux, huy, hvy] at heq
              · have hk : K.Reachable u y := by
                  have hs : some (K.connectedComponentMk u) = some (K.connectedComponentMk y) := by
                    simpa [F, hux, huy, hvy] using heq
                  exact SimpleGraph.ConnectedComponent.exact (Option.some.inj hs)
                rcases (reachable_sup_edge_iff' u v u y).mp hk with h | h | h
                · exact (huy h).elim
                · exact (hvy h.2).elim
                · exact (huy h.2).elim
          · by_cases hvx : G.Reachable v x
            · by_cases huy : G.Reachable u y
              · simp [F, hux, hvx, huy] at heq
              · by_cases hvy : G.Reachable v y
                · exact Quot.sound (hvx.symm.trans hvy)
                · simp [F, hux, hvx, huy, hvy] at heq
            · by_cases huy : G.Reachable u y
              · have hk : K.Reachable x u := by
                  have hs : some (K.connectedComponentMk x) = some (K.connectedComponentMk u) := by
                    simpa [F, hux, hvx, huy] using heq
                  exact SimpleGraph.ConnectedComponent.exact (Option.some.inj hs)
                rcases (reachable_sup_edge_iff' u v x u).mp hk with h | h | h
                · exact (hux h.symm).elim
                · exact (hux h.1.symm).elim
                · exact (hvx h.1.symm).elim
              · by_cases hvy : G.Reachable v y
                · simp [F, hux, hvx, huy, hvy] at heq
                · have hs : some (K.connectedComponentMk x) = some (K.connectedComponentMk y) := by
                    simpa [F, hux, hvx, huy, hvy] using heq
                  have hk : K.Reachable x y :=
                    SimpleGraph.ConnectedComponent.exact (Option.some.inj hs)
                  rcases (reachable_sup_edge_iff' u v x y).mp hk with h | h | h
                  · exact Quot.sound h
                  · exact (hux h.1.symm).elim
                  · exact (hvx h.1.symm).elim
    calc
      Nat.card G.ConnectedComponent ≤ Nat.card (Option K.ConnectedComponent) :=
        Nat.card_le_card_of_injective F hF
      _ = Nat.card K.ConnectedComponent + 1 := by simp

private theorem card_components_sup_edge_eq {V : Type*}
    (G : SimpleGraph V) {u v : V} (huv : G.Reachable u v) :
    Nat.card (G ⊔ SimpleGraph.edge u v).ConnectedComponent = Nat.card G.ConnectedComponent := by
  classical
  symm
  exact Nat.card_congr (connectedComponentEquivOfReachable fun x y =>
    (reachable_sup_edge_iff huv).symm)

private theorem card_orbitClass_add_le_swap_list {D : Type*} [Fintype D] [DecidableEq D]
    (σ : Perm D) (l : List (D × D)) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    Nat.card (OrbitClass ((l.map fun p => Equiv.swap p.1 p.2).prod * σ)) +
        Nat.card (OrbitClass σ) ≤
      l.length + 2 * Nat.card (swapGraph σ l).ConnectedComponent := by
  induction l with
  | nil =>
    have hbot : swapGraph σ [] = ⊥ := by ext u v; simp [swapGraph]
    have hc := Nat.card_congr (bottomConnectedComponentEquiv (OrbitClass σ))
    rw [hbot]
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.zero_add]
    rw [hc]
    omega
  | cons p l ih =>
    have hp : p.1 ≠ p.2 := hl p List.mem_cons_self
    have hne := card_orbitClass_swapMul_ne (f :=
      (l.map fun p => Equiv.swap p.1 p.2).prod * σ) hp
    have hle := card_orbitClass_swapMul_le
      ((l.map fun p => Equiv.swap p.1 p.2).prod * σ) p.1 p.2
    have hback : Nat.card (OrbitClass ((l.map fun p => Equiv.swap p.1 p.2).prod * σ)) ≤
        Nat.card (OrbitClass (Equiv.swap p.1 p.2 *
          ((l.map fun p => Equiv.swap p.1 p.2).prod * σ))) + 1 := by
      have h := card_orbitClass_swapMul_le (Equiv.swap p.1 p.2 *
        ((l.map fun p => Equiv.swap p.1 p.2).prod * σ)) p.1 p.2
      simpa [mul_assoc] using h
    have hc := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    by_cases hr : (swapGraph σ l).Reachable (orbit σ p.1) (orbit σ p.2)
    · rw [swapGraph_cons, card_components_sup_edge_eq _ hr]
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
      omega
    · have hfsame : ¬((l.map fun p => Equiv.swap p.1 p.2).prod * σ).SameCycle p.1 p.2 := by
        intro h
        exact hr (swapGraph_sameCycle_prod_reachable σ l h)
      have hmerge := card_orbitClass_swapMul_eq_add_one_rev hp hfsame
      have hcomponents := card_components_sup_edge_le_add_one (swapGraph σ l)
        (orbit σ p.1) (orbit σ p.2)
      rw [swapGraph_cons]
      simp only [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
      omega

private theorem card_orbitClass_add_le_of_swap_list {D : Type*} [Fintype D] [DecidableEq D]
    (σ : Perm D) (l : List (D × D)) (hl : ∀ p ∈ l, p.1 ≠ p.2)
    (hconn : RotationConnected (l.map fun p => Equiv.swap p.1 p.2).prod σ) (d₀ : D) :
    Nat.card (OrbitClass ((l.map fun p => Equiv.swap p.1 p.2).prod * σ)) +
      Nat.card (OrbitClass σ) ≤ l.length + 2 := by
  have hgraph := swapGraph_connected σ l hconn d₀
  let _ : Unique (swapGraph σ l).ConnectedComponent :=
    { default := (swapGraph σ l).connectedComponentMk (orbit σ d₀)
      uniq := by
        intro c
        induction c using Quot.ind with
        | _ v => exact Quot.sound (hgraph.preconnected _ _) }
  have hcard : Nat.card (swapGraph σ l).ConnectedComponent = 1 :=
    Nat.card_unique
  have h := card_orbitClass_add_le_swap_list σ l hl
  omega

end BGW.RandomMaps.ScoopEuler
