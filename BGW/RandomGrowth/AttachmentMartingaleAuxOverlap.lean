/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
public import BGW.RandomGrowth.AttachmentMartingaleAuxFinite
public import BGW.RandomGrowth.AttachmentMartingaleAuxRecurrence
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.BigOperators

/-!
# A finite bound for overlapping attachment embeddings

Group the powers of the target degrees along the fibers of the map into a connected image.
The combined weight controls both the relabeled image and the number of maps it can encode.
-/

public section

namespace BGW.RandomGrowth.AttachmentMartingale

open scoped Classical BigOperators BGW.RandomGrowth
open AttachmentMartingaleAux

private theorem degree_pow_le (d k : ℕ) (hk : 0 < k) :
    d ^ k ≤ k ^ k * d.descFactorial (min d k) := by
  by_cases h : k ≤ d
  · rw [min_eq_right h]
    have hd : d ≤ k * (d + 1 - k) := by
      have he : d = k + (d - k) := by omega
      have hf := Nat.le_mul_of_pos_left (d - k) hk
      rw [show d + 1 - k = (d - k) + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega
    calc
      _ ≤ (k * (d + 1 - k)) ^ k := Nat.pow_le_pow_left hd _
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial d k)
  · have h' : d ≤ k := by omega
    rw [min_eq_left h']
    exact (Nat.pow_le_pow_left h' _).trans
      (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr le_rfl))

/-- A target map with connected image and positive total label above each image vertex. -/
abbrev ConnectedAllocation {ι V : Type*} (G : SimpleGraph V) (k : ι → ℕ) :=
  {f : ι → V // (G.induce (Set.range f)).Connected ∧
    ∀ v ∈ Set.range f, ∃ i, f i = v ∧ 0 < k i}

private theorem sum_le_of_injective {A B : Type*} [Fintype A] [Fintype B] (e : A ↪ B)
    (u : A → ℕ) (v : B → ℕ) (h : ∀ a, u a ≤ v (e a)) :
    (∑ a, u a) ≤ ∑ b, v b := by
  calc
    _ ≤ ∑ a, v (e a) := Finset.sum_le_sum (fun a _ => h a)
    _ = ∑ b ∈ Finset.univ.map e, v b := (Finset.sum_map _ _ _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by omega)

private theorem allocation_pack {ι V : Type*} [Fintype ι] [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hdeg : ∀ v, 0 < G.degree v) (k : ι → ℕ) (W : ℕ)
    (hW : (∑ i, k i) ≤ W) (f : ConnectedAllocation G k) :
    ∃ (σ : DecoratedTree) (g : ι → Fin σ.vertexCount) (e : DecoratedEmbedding σ G),
      σ.weight ≤ W ∧ (∀ i, e.val (g i) = f.val i) ∧
      (∏ i, G.degree (f.val i) ^ k i) ≤
        W ^ W * (∏ j, (G.degree (e.val j)).descFactorial (σ.label j : ℕ)) := by
  let A := Set.range f.val
  let p (i : ι) : A := ⟨f.val i, ⟨i, rfl⟩⟩
  let l (v : A) := ∑ i ∈ Finset.univ.filter (fun i => p i = v), k i
  have hl (v : A) : 0 < l v := by
    obtain ⟨i, hi, hk⟩ := f.property.2 v.val v.property
    exact hk.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hi⟩))
  have hsum : (∑ v : A, l v) = ∑ i, k i :=
    Finset.sum_fiberwise Finset.univ p k
  have hlabel (v : A) : l v ≤ W :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
      (hsum.trans_le hW)
  let E := Fintype.equivFin A
  let H := G.induce A
  let iso := SimpleGraph.Iso.comap E.symm H
  have ht : H.IsTree := ⟨f.property.1, hG.induce A⟩
  let σ : DecoratedTree :=
    ⟨Fintype.card A, _, iso.isTree_iff.mpr ht,
      fun j => ⟨min (G.degree (E.symm j).val) (l (E.symm j)),
        lt_min (hdeg _) (hl _)⟩⟩
  let e : DecoratedEmbedding σ G :=
    ⟨(SimpleGraph.Embedding.induce A).toHom.comp iso.toHom,
      Subtype.val_injective.comp E.symm.injective⟩
  have he (j : Fin σ.vertexCount) : e.val j = (E.symm j).val := rfl
  have hσ : σ.weight ≤ W := by
    change (∑ j : Fin (Fintype.card A), min (G.degree (E.symm j).val) (l (E.symm j))) ≤ W
    let q (v : A) := min (G.degree v.val) (l v)
    change (∑ j, q (E.symm j)) ≤ W
    rw [E.symm.sum_comp q]
    exact (Finset.sum_le_sum (fun _ _ => min_le_right _ _)).trans (hsum.trans_le hW)
  refine ⟨σ, E ∘ p, e, hσ, fun i => ?_, ?_⟩
  · rw [he, Function.comp_apply, E.symm_apply_apply]
  have hprod : (∏ i, G.degree (f.val i) ^ k i) = ∏ v : A, G.degree v.val ^ l v := by
    rw [← Finset.prod_fiberwise Finset.univ p (fun i => G.degree (f.val i) ^ k i)]
    apply Finset.prod_congr rfl
    intro v _
    rw [show l v = ∑ i ∈ Finset.univ.filter (fun i => p i = v), k i from rfl,
      ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [show f.val i = v.val from congrArg Subtype.val (Finset.mem_filter.mp hi).2]
  have hfactor : (∏ v : A, W ^ l v) ≤ W ^ W := by
    rw [Finset.prod_pow_eq_pow_sum, hsum]
    by_cases hw : W = 0
    · have hz : (∑ i, k i) = 0 := by omega
      simp [hw, hz]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hw) hW
  rw [hprod]
  calc
    _ ≤ ∏ v : A, W ^ l v * (G.degree v.val).descFactorial (min (G.degree v.val) (l v)) := by
      apply Finset.prod_le_prod
      intro v _
      exact (degree_pow_le _ _ (hl v)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hlabel v) _))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib]
      apply Nat.mul_le_mul hfactor
      apply le_of_eq
      let q (v : A) := (G.degree v.val).descFactorial (min (G.degree v.val) (l v))
      change (∏ v : A, q v) = ∏ j : Fin (Fintype.card A), q (E.symm j)
      exact (E.symm.prod_comp q).symm

/-- A finite sum over connected allocations is bounded by a finite sum of decorated observables
whose weights are at most the sum of the allocated labels. -/
theorem sum_connectedAllocation_le {ι V : Type*} [Fintype ι] [Fintype V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hdeg : ∀ v, 0 < G.degree v)
    (k : ι → ℕ) (W : ℕ) (hW : (∑ i, k i) ≤ W) :
    let _ : Fintype (ConnectedAllocation G k) := Fintype.ofFinite _
    (∑ f : ConnectedAllocation G k, ∏ i, G.degree (f.val i) ^ k i) ≤
      W ^ W * W ^ Fintype.card ι *
        ∑ σ ∈ (finite_weight_le W).toFinset, decoratedObservable σ G := by
  classical
  dsimp only
  have hU : @Finset.univ _ (Fintype.ofFinite (ConnectedAllocation G k)) =
      (Finset.univ : Finset (ConnectedAllocation G k)) :=
    congrArg (fun F : Fintype (ConnectedAllocation G k) => @Finset.univ _ F)
      (Subsingleton.elim _ _)
  rw [hU]
  let B := {σ : DecoratedTree | σ.weight ≤ W}
  let _ : Fintype B := (finite_weight_le W).fintype
  let T := Σ σ : B, (ι → Fin σ.val.vertexCount) × DecoratedEmbedding σ.val G
  choose σ g e hσ he hprod using allocation_pack G hG hdeg k W hW
  let encode (f : ConnectedAllocation G k) : T := ⟨⟨σ f, hσ f⟩, g f, e f⟩
  have hinj : Function.Injective encode := by
    intro f f' h
    apply Subtype.ext
    funext i
    have hh := congrArg (fun t : T => t.2.2.val (t.2.1 i)) h
    exact (he f i).symm.trans (hh.trans (he f' i))
  let u (t : T) : ℕ :=
    ∏ j, (G.degree (t.2.2.val j)).descFactorial (t.1.val.label j : ℕ)
  calc
    _ ≤ ∑ t : T, W ^ W * u t :=
      sum_le_of_injective ⟨encode, hinj⟩ _ _ hprod
    _ = W ^ W * ∑ σ : B, σ.val.vertexCount ^ Fintype.card ι * decoratedObservable σ.val G := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr (congrArg (fun F : Fintype B => @Finset.univ B F)
        (Subsingleton.elim _ _))
      intro σ _
      change (∑ p : (ι → Fin σ.val.vertexCount) × DecoratedEmbedding σ.val G,
        ∏ j, (G.degree (p.2.val j)).descFactorial (σ.val.label j : ℕ)) = _
      rw [Fintype.sum_prod_type]
      change (∑ _ : ι → Fin σ.val.vertexCount, decoratedObservable σ.val G) = _
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_id]
    _ ≤ W ^ W * W ^ Fintype.card ι *
        ∑ σ ∈ (finite_weight_le W).toFinset, decoratedObservable σ G := by
      have hs : (∑ σ ∈ (finite_weight_le W).toFinset, decoratedObservable σ G) =
          ∑ σ : B, decoratedObservable σ.val G :=
        Finset.sum_subtype (finite_weight_le W).toFinset
          (fun _ => (finite_weight_le W).mem_toFinset) _
      rw [mul_assoc, hs]
      apply Nat.mul_le_mul_left
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro σ _
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      exact (vertexCount_le_weight σ.val).trans σ.property

private theorem induce_range_preconnected {A V : Type*} {H : SimpleGraph A}
    (hH : H.Preconnected) {G : SimpleGraph V} (f : H →g G) :
    (G.induce (Set.range f)).Preconnected := by
  let g : H →g (G.induce (Set.range f)) :=
    ⟨fun x => ⟨f x, ⟨x, rfl⟩⟩, fun {_ _} h => f.map_adj h⟩
  apply hH.map g
  rintro ⟨x, ⟨i, rfl⟩⟩
  exact ⟨i, rfl⟩

/-- A pair of embeddings with intersecting ranges contributes one term to the overlap sum. -/
noncomputable def overlapObservable (τ σ : DecoratedTree)
    {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ p : {p : DecoratedEmbedding τ G × DecoratedEmbedding σ G //
      ¬ Disjoint (Set.range p.1.val) (Set.range p.2.val)},
    (∏ i, (G.degree (p.val.1.val i)).descFactorial (τ.label i : ℕ)) *
      ∏ i, (G.degree (p.val.2.val i)).descFactorial (σ.label i : ℕ)

/-- The overlap contribution is bounded by a host-independent finite sum of observables. -/
theorem overlapObservable_le (τ σ : DecoratedTree)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hdeg : ∀ v, 0 < G.degree v) :
    let W := τ.weight + σ.weight
    overlapObservable τ σ G ≤ W ^ W * W ^ (τ.vertexCount + σ.vertexCount) *
      ∑ ρ ∈ (finite_weight_le W).toFinset, decoratedObservable ρ G := by
  classical
  intro W
  let A := Fin τ.vertexCount ⊕ Fin σ.vertexCount
  let k : A → ℕ := Sum.elim (fun i => (τ.label i : ℕ)) (fun i => (σ.label i : ℕ))
  let P := {p : DecoratedEmbedding τ G × DecoratedEmbedding σ G //
    ¬ Disjoint (Set.range p.1.val) (Set.range p.2.val)}
  let f (p : P) : A → V := Sum.elim p.val.1.val p.val.2.val
  have hr (p : P) : Set.range (f p) = Set.range p.val.1.val ∪ Set.range p.val.2.val := by
    ext v
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  let e (p : P) : ConnectedAllocation G k := ⟨f p, by
    constructor
    · rw [hr p]
      exact SimpleGraph.induce_union_connected
        (induce_range_preconnected τ.isTree.connected.preconnected p.val.1.val)
        (induce_range_preconnected σ.isTree.connected.preconnected p.val.2.val)
        (Set.not_disjoint_iff_nonempty_inter.mp p.property)
    · rintro v ⟨i, rfl⟩
      refine ⟨i, rfl, ?_⟩
      cases i with
      | inl i => exact (τ.label i).property
      | inr i => exact (σ.label i).property⟩
  have he : Function.Injective e := by
    intro p q h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply RelHom.ext
      intro i
      exact congrFun (congrArg Subtype.val h) (Sum.inl i)
    · apply Subtype.ext
      apply RelHom.ext
      intro i
      exact congrFun (congrArg Subtype.val h) (Sum.inr i)
  have hw : (∑ i : A, k i) ≤ W := by
    rw [Fintype.sum_sum_type]
    rfl
  have hcard : Fintype.card A = τ.vertexCount + σ.vertexCount := by simp [A]
  have hu : @Finset.univ _ (Fintype.ofFinite (ConnectedAllocation G k)) =
      (Finset.univ : Finset (ConnectedAllocation G k)) :=
    congrArg (fun F : Fintype (ConnectedAllocation G k) => @Finset.univ _ F)
      (Subsingleton.elim _ _)
  have hbound := sum_connectedAllocation_le G hG hdeg k W hw
  dsimp only at hbound
  rw [hu, hcard] at hbound
  refine le_trans ?_ hbound
  unfold overlapObservable
  refine sum_le_of_injective ⟨e, he⟩ _ _ (fun p => ?_)
  rw [Fintype.prod_sum_type]
  exact Nat.mul_le_mul
    (Finset.prod_le_prod (fun i _ => Nat.descFactorial_le_pow _ _))
    (Finset.prod_le_prod (fun i _ => Nat.descFactorial_le_pow _ _))

/-- A connected pattern with natural exponents, positive away from its distinguished vertex. -/
private structure RootedPowerPattern where
  /-- Vertices of the rooted pattern. -/
  Vertex : Type
  /-- The finite enumeration used to sum the vertex labels. -/
  fintype : Fintype Vertex
  /-- The graph of the pattern. -/
  graph : SimpleGraph Vertex
  connected : graph.Connected
  /-- The vertex constrained to map to the attachment center. -/
  root : Vertex
  /-- The power of the host degree contributed by each vertex. -/
  label : Vertex → ℕ
  label_pos : ∀ x, x ≠ root → 0 < label x

attribute [local instance] RootedPowerPattern.fintype

/-- The total exponent of the pattern. -/
private def RootedPowerPattern.weight (P : RootedPowerPattern) : ℕ :=
  ∑ x, P.label x

private abbrev RootedHom (P : RootedPowerPattern) {V : Type*} (G : SimpleGraph V) (v : V) :=
  {f : P.graph →g G // Function.Injective f ∧ f P.root = v}

/-- Sum of degree powers on embeddings with prescribed root image. -/
private noncomputable def rootedPowerObservable (P : RootedPowerPattern)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  let _ : Fintype (RootedHom P G v) := Fintype.ofFinite _
  ∑ f : RootedHom P G v, ∏ x, G.degree (f.val x) ^ P.label x

/-- Rooted pairs meet at the attachment center. Counting the center degree as one further
label yields a finite bound at the combined weight plus one. -/
private theorem degree_mul_rootedPowerObservable_le (P Q : RootedPowerPattern)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hdeg : ∀ v, 0 < G.degree v) (W : ℕ) (hW : 1 + (P.weight + Q.weight) ≤ W) :
    (∑ v, G.degree v * (rootedPowerObservable P G v * rootedPowerObservable Q G v)) ≤
      W ^ W * W ^ (1 + (Fintype.card P.Vertex + Fintype.card Q.Vertex)) *
        ∑ σ ∈ (finite_weight_le W).toFinset, decoratedObservable σ G := by
  classical
  let A := Unit ⊕ (P.Vertex ⊕ Q.Vertex)
  let k : A → ℕ := Sum.elim (fun _ => 1) (Sum.elim P.label Q.label)
  let E := Σ v : V, RootedHom P G v × RootedHom Q G v
  let _ (v : V) : Fintype (RootedHom P G v) := Fintype.ofFinite _
  let _ (v : V) : Fintype (RootedHom Q G v) := Fintype.ofFinite _
  let f (p : E) : A → V := Sum.elim (fun _ => p.1) (Sum.elim p.2.1.val p.2.2.val)
  have hr (p : E) :
      Set.range (f p) = Set.range p.2.1.val ∪ Set.range p.2.2.val := by
    ext v
    constructor
    · rintro ⟨i | (i | i), rfl⟩
      · exact Or.inl ⟨P.root, p.2.1.property.2⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inr (Sum.inl i), rfl⟩
      · exact ⟨Sum.inr (Sum.inr i), rfl⟩
  let e (p : E) : ConnectedAllocation G k := ⟨f p, by
    constructor
    · rw [hr p]
      exact SimpleGraph.induce_union_connected (induce_range_preconnected
        P.connected.preconnected p.2.1.val) (induce_range_preconnected
        Q.connected.preconnected p.2.2.val)
        ⟨p.1, ⟨P.root, p.2.1.property.2⟩, ⟨Q.root, p.2.2.property.2⟩⟩
    · intro v hv
      by_cases he : v = p.1
      · exact ⟨Sum.inl (), he.symm, Nat.one_pos⟩
      · rw [hr p] at hv
        rcases hv with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨Sum.inr (Sum.inl i), hi,
            P.label_pos _ (fun h => he (hi.symm.trans (h ▸ p.2.1.property.2)))⟩
        · exact ⟨Sum.inr (Sum.inr i), hi,
            Q.label_pos _ (fun h => he (hi.symm.trans (h ▸ p.2.2.property.2)))⟩⟩
  have he : Function.Injective e := by
    intro ⟨v, p, q⟩ ⟨w, p', q'⟩ h
    have hh := congrFun (congrArg Subtype.val h)
    have hcenter : v = w := hh (Sum.inl ())
    subst w
    congr 1
    apply Prod.ext <;> apply Subtype.ext <;> apply RelHom.ext
    · intro i
      exact hh (Sum.inr (Sum.inl i))
    · intro i
      exact hh (Sum.inr (Sum.inr i))
  have hw : (∑ i : A, k i) ≤ W := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : Unit, (1 : ℕ)) + (∑ i : P.Vertex ⊕ Q.Vertex, Sum.elim P.label Q.label i) ≤ W
    rw [Fintype.sum_sum_type]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_nsmul,
      Sum.elim_inl, Sum.elim_inr, RootedPowerPattern.weight] using hW
  have hcard : Fintype.card A = 1 + (Fintype.card P.Vertex + Fintype.card Q.Vertex) := by
    simp [A]
  have hu : @Finset.univ _ (Fintype.ofFinite (ConnectedAllocation G k)) =
      (Finset.univ : Finset (ConnectedAllocation G k)) :=
    congrArg (fun F : Fintype (ConnectedAllocation G k) => @Finset.univ _ F)
      (Subsingleton.elim _ _)
  have hbound := sum_connectedAllocation_le G hG hdeg k W hw
  dsimp only at hbound
  rw [hu, hcard] at hbound
  let b (p : E) :=
    G.degree p.1 * ((∏ x, G.degree (p.2.1.val x) ^ P.label x) *
      ∏ x, G.degree (p.2.2.val x) ^ Q.label x)
  calc
    _ = ∑ p : E, b p := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr (congrArg (fun F : Fintype V => @Finset.univ _ F)
        (Subsingleton.elim _ _))
      intro v _
      unfold rootedPowerObservable
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      simp only [b, Finset.mul_sum]
    _ ≤ ∑ g : ConnectedAllocation G k, ∏ i, G.degree (g.val i) ^ k i := by
      refine sum_le_of_injective ⟨e, he⟩ _ _ (fun p => le_of_eq ?_)
      change b p = ∏ i : Unit ⊕ (P.Vertex ⊕ Q.Vertex), G.degree (f p i) ^ k i
      rw [Fintype.prod_sum_type]
      change b p = (∏ _ : Unit, G.degree p.1 ^ (1 : ℕ)) *
        ∏ i : P.Vertex ⊕ Q.Vertex,
          G.degree (Sum.elim p.2.1.val p.2.2.val i) ^ Sum.elim P.label Q.label i
      rw [Fintype.prod_sum_type]
      simp only [b, Sum.elim_inl, Sum.elim_inr, pow_one, Finset.prod_const,
        Finset.card_univ, Fintype.card_unit]
      apply congrArg (G.degree p.1 * ·)
      apply congrArg₂ (· * ·)
      · exact Finset.prod_congr (congrArg (fun F : Fintype P.Vertex => @Finset.univ _ F)
          (Subsingleton.elim _ _)) (fun _ _ => rfl)
      · exact Finset.prod_congr (congrArg (fun F : Fintype Q.Vertex => @Finset.univ _ F)
          (Subsingleton.elim _ _)) (fun _ _ => rfl)
    _ ≤ _ := hbound

private def oldPowerPattern (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    RootedPowerPattern :=
  ⟨Fin τ.vertexCount, inferInstance, τ.graph, τ.isTree.connected, w,
    fun x => if x = w then (τ.label x : ℕ) - 1 else τ.label x,
    fun x hx => by rw [ite_eq_right hx]; exact (τ.label x).property⟩

private noncomputable def newPowerPattern (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (hw : IsLabelOneLeaf τ w) : RootedPowerPattern :=
  let a := hw.2.exists.choose
  let ha := hw.2.exists.choose_spec
  ⟨({w}ᶜ : Set (Fin τ.vertexCount)), inferInstance, τ.graph.induce _,
    τ.isTree.connected.induce_compl_singleton_of_degree_eq_one
      (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr hw.2),
    ⟨a, ha.ne.symm⟩, fun x => τ.label x, fun x _ => (τ.label x).property⟩

private theorem oldPowerPattern_weight (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    (oldPowerPattern τ w).weight = τ.weight - 1 := by
  let k (x : Fin τ.vertexCount) := (τ.label x : ℕ)
  let l (x : Fin τ.vertexCount) := if x = w then k x - 1 else k x
  change (∑ x, l x) = (∑ x, k x) - 1
  rw [← Finset.sum_erase_add _ l (Finset.mem_univ w),
    ← Finset.sum_erase_add _ k (Finset.mem_univ w)]
  have he : (∑ x ∈ Finset.univ.erase w, l x) = ∑ x ∈ Finset.univ.erase w, k x :=
    Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)
  rw [he, show l w = k w - 1 from ite_eq_left rfl]
  have hp : 0 < k w := (τ.label w).property
  omega

private theorem newPowerPattern_weight (τ : DecoratedTree) (w : Fin τ.vertexCount)
    (hw : IsLabelOneLeaf τ w) :
    (newPowerPattern τ w hw).weight = τ.weight - 1 := by
  let k (x : Fin τ.vertexCount) := (τ.label x : ℕ)
  change (∑ x : ({w}ᶜ : Set (Fin τ.vertexCount)), k x) = (∑ x, k x) - 1
  rw [← Finset.sum_subtype (p := (· ∈ ({w}ᶜ : Set (Fin τ.vertexCount))))
    (Finset.univ.erase w) (by simp) k,
    ← Finset.sum_erase_add _ k (Finset.mem_univ w), show k w = 1 by simp [k, hw.1]]
  simp

private theorem bump_descFactorial (d k : ℕ) (hk : 0 < k) :
    ((d + 1).descFactorial k : ℝ) =
      (d.descFactorial k : ℝ) + k * (d.descFactorial (k - 1) : ℝ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_mul_self d j)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at he
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.succ_sub_one, Nat.cast_succ]
  linarith

private theorem oldBump_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (τ : DecoratedTree) (f : DecoratedEmbedding τ G) :
    (∏ x, ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial
      (τ.label x : ℕ) : ℝ)) =
    (∏ x, ((G.degree (f.val x)).descFactorial (τ.label x : ℕ) : ℝ)) +
      ∑ w, if f.val w = v then
        (τ.label w : ℝ) * ∏ x, ((G.degree (f.val x)).descFactorial
          ((oldPowerPattern τ w).label x) : ℝ)
      else 0 := by
  by_cases h : ∃ w, f.val w = v
  · obtain ⟨w, hw⟩ := h
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w), ite_eq_left hw]
    swap
    · intro x _ hx
      exact ite_eq_right (fun he => hx (f.property (he.trans hw.symm)))
    let k (x : Fin τ.vertexCount) := (τ.label x : ℕ)
    let p (x : Fin τ.vertexCount) : ℝ :=
      ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial (k x) : ℝ)
    let q (x : Fin τ.vertexCount) : ℝ := ((G.degree (f.val x)).descFactorial (k x) : ℝ)
    let r (x : Fin τ.vertexCount) : ℝ :=
      ((G.degree (f.val x)).descFactorial ((oldPowerPattern τ w).label x) : ℝ)
    change (∏ x, p x) = (∏ x, q x) + (k w : ℝ) * ∏ x, r x
    have hp : (∏ x ∈ Finset.univ.erase w, p x) = ∏ x ∈ Finset.univ.erase w, q x := by
      apply Finset.prod_congr rfl
      intro x hx
      have hne : f.val x ≠ v := fun he => (Finset.mem_erase.mp hx).1
        (f.property (he.trans hw.symm))
      simp only [p, q, ite_eq_right hne, add_zero]
    have hr : (∏ x ∈ Finset.univ.erase w, r x) = ∏ x ∈ Finset.univ.erase w, q x := by
      apply Finset.prod_congr rfl
      intro x hx
      simp only [r, q, k, oldPowerPattern, ite_eq_right (Finset.mem_erase.mp hx).1]
    rw [← Finset.mul_prod_erase _ p (Finset.mem_univ w),
      ← Finset.mul_prod_erase _ q (Finset.mem_univ w),
      ← Finset.mul_prod_erase _ r (Finset.mem_univ w), hp, hr]
    have he : p w = q w + (k w : ℝ) * r w := by
      simp only [p, q, r, oldPowerPattern, ite_eq_left hw, ite_true]
      exact bump_descFactorial _ _ (τ.label w).property
    rw [he]
    ring
  · have hne (w : Fin τ.vertexCount) : f.val w ≠ v := fun hw => h ⟨w, hw⟩
    simp only [ite_eq_right (hne _), add_zero, Finset.sum_const_zero]

private theorem oldPart_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (τ : DecoratedTree) (w : Fin τ.vertexCount) :
    (∑ f : DecoratedEmbedding τ G, if f.val w = v then
        (τ.label w : ℝ) * ∏ x, ((G.degree (f.val x)).descFactorial
          ((oldPowerPattern τ w).label x) : ℝ) else 0) ≤
      (τ.label w : ℝ) * rootedPowerObservable (oldPowerPattern τ w) G v := by
  classical
  let P := oldPowerPattern τ w
  let A := {f : DecoratedEmbedding τ G // f.val w = v}
  let B := {f : P.graph →g G // Function.Injective f ∧ f P.root = v}
  let e : A ≃ B :=
    ⟨fun f => ⟨f.val.val, f.val.property, f.property⟩,
      fun f => ⟨⟨f.val, f.property.1⟩, f.property.2⟩, fun _ => rfl, fun _ => rfl⟩
  let f (g : A) : ℝ :=
    (τ.label w : ℝ) * ∏ x, ((G.degree (g.val.val x)).descFactorial (P.label x) : ℝ)
  rw [← Finset.sum_filter,
    Finset.sum_subtype (p := fun f : DecoratedEmbedding τ G => f.val w = v) _ (by simp)]
  calc
    (∑ g : A, f g) = ∑ g : B,
        (τ.label w : ℝ) * ∏ x, ((G.degree (g.val x)).descFactorial (P.label x) : ℝ) := by
      refine Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ ≤ _ := by
      unfold rootedPowerObservable
      dsimp only
      push_cast
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hu : @Finset.univ B (Fintype.ofFinite B) = (Finset.univ : Finset B) :=
        congrArg (fun F : Fintype B => @Finset.univ B F) (Subsingleton.elim _ _)
      rw [hu]
      apply Finset.sum_le_sum
      intro g _
      apply Finset.prod_le_prod₀
      · intro _ _
        positivity
      · intro x _
        exact_mod_cast Nat.descFactorial_le_pow (G.degree (g.val x)) (P.label x)

private theorem bumped_rooted_power_le {U V : Type*} [Fintype U] [Fintype V]
    (H : SimpleGraph U) (G : SimpleGraph V) (a : U) (v : V) (k : U → ℕ)
    (hdeg : ∀ x, 0 < G.degree x)
    (i : Fintype {f : H →g G // Function.Injective f ∧ f a = v}) :
    (∑ f ∈ @Finset.univ _ i,
      ∏ x, ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial (k x) : ℝ)) ≤
      2 ^ (∑ x, k x) * ∑ f ∈ @Finset.univ {f : H →g G // Function.Injective f ∧ f a = v}
        (Fintype.ofFinite _), ∏ x, ((G.degree (f.val x) ^ k x : ℕ) : ℝ) := by
  classical
  let T := {f : H →g G // Function.Injective f ∧ f a = v}
  have hu : @Finset.univ T (Fintype.ofFinite _) = @Finset.univ T i :=
    congrArg (fun F : Fintype T => @Finset.univ T F) (Subsingleton.elim _ _)
  rw [hu, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  have hlocal (x : U) :
      G.degree (f.val x) + (if f.val x = v then 1 else 0) ≤ 2 * G.degree (f.val x) := by
    have hh := hdeg (f.val x)
    split_ifs <;> omega
  calc
    _ ≤ ∏ x, (((2 * G.degree (f.val x)) ^ k x : ℕ) : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro _ _
        exact Nat.cast_nonneg _
      · intro x _
        exact_mod_cast (Nat.descFactorial_le_pow _ (k x)).trans
          (Nat.pow_le_pow_left (hlocal x) _)
    _ = _ := by
      push_cast
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem newPart_le {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (hdeg : ∀ x, 0 < G.degree x) (τ : DecoratedTree) (hτ : 1 < τ.weight)
    (w : Fin τ.vertexCount) (hw : IsLabelOneLeaf τ w) :
    (∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // φ.val w = none},
      ∏ x, (((adjoinLeafGraph G v).degree (φ.val.val x)).descFactorial (τ.label x : ℕ) : ℝ)) ≤
      (2 ^ (τ.weight - 1) : ℝ) * rootedPowerObservable (newPowerPattern τ w hw) G v := by
  classical
  let P := newPowerPattern τ w hw
  let A : Set (Fin τ.vertexCount) := {w}ᶜ
  let a : A := ⟨hw.2.exists.choose, hw.2.exists.choose_spec.ne.symm⟩
  rw [graft_fiber_eq G v τ hτ, dite_eq_left hw]
  have h := bumped_rooted_power_le (τ.graph.induce A) G a v
    (fun x => (τ.label x : ℕ)) hdeg inferInstance
  change (∑ f : {f : τ.graph.induce A →g G // Function.Injective f ∧ f a = v},
      ∏ x : A, ((G.degree (f.val x) + if f.val x = v then 1 else 0).descFactorial
        (τ.label x : ℕ) : ℝ)) ≤ _
  have he : (∑ x : A, (τ.label x : ℕ)) = τ.weight - 1 := newPowerPattern_weight τ w hw
  rw [he] at h
  unfold rootedPowerObservable
  push_cast at h ⊢
  exact h

private theorem graft_delta_decomp {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (hdeg : ∀ x, 0 < G.degree x) (τ : DecoratedTree) (hτ : 1 < τ.weight) :
    let J := Fin τ.vertexCount ⊕ {w : Fin τ.vertexCount // IsLabelOneLeaf τ w}
    let P : J → RootedPowerPattern := Sum.elim (oldPowerPattern τ)
      (fun w => newPowerPattern τ w.val w.property)
    let K : J → ℝ := Sum.elim (fun w => (τ.label w : ℝ)) (fun _ => 2 ^ (τ.weight - 1))
    let Δ := (decoratedObservable τ (adjoinLeafGraph G v) : ℝ) - decoratedObservable τ G
    0 ≤ Δ ∧ Δ ≤ ∑ i : J, K i * rootedPowerObservable (P i) G v := by
  classical
  intro J P K Δ
  let old (w : Fin τ.vertexCount) : ℝ :=
    ∑ f : DecoratedEmbedding τ G, if f.val w = v then
      (τ.label w : ℝ) * ∏ x, ((G.degree (f.val x)).descFactorial
        ((oldPowerPattern τ w).label x) : ℝ) else 0
  let new (w : Fin τ.vertexCount) : ℝ :=
    ∑ φ : {φ : DecoratedEmbedding τ (adjoinLeafGraph G v) // φ.val w = none},
      ∏ x, (((adjoinLeafGraph G v).degree (φ.val.val x)).descFactorial (τ.label x : ℕ) : ℝ)
  have he : Δ = (∑ w, old w) + ∑ w, new w := by
    dsimp only [Δ]
    rw [decorated_adjoinLeaf_eq_old_add_fibers]
    simp_rw [oldBump_eq, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (DecoratedEmbedding τ G)))]
    have hbase : (∑ f : DecoratedEmbedding τ G,
        ∏ x, ((G.degree (f.val x)).descFactorial (τ.label x : ℕ) : ℝ)) =
        (decoratedObservable τ G : ℝ) := by simp only [decoratedObservable, Nat.cast_sum,
      Nat.cast_prod]
    rw [hbase]
    change _ + (∑ w, old w) + (∑ w, new w) - _ = _
    ring
  rw [he]
  constructor
  · refine add_nonneg (Finset.sum_nonneg (fun w _ => ?_)) (Finset.sum_nonneg (fun w _ => ?_))
    · dsimp only [old]
      apply Finset.sum_nonneg
      intro f _
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
      · exact le_rfl
    · exact Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))
  · have hnew : (∑ w, new w) =
        ∑ w : {w : Fin τ.vertexCount // IsLabelOneLeaf τ w}, new w.val := by
      rw [← Finset.sum_subtype (Finset.univ.filter (IsLabelOneLeaf τ)) (by simp)]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w _ hw
      change new w = 0
      have hn : ¬ IsLabelOneLeaf τ w := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      dsimp only [new]
      rw [graft_fiber_eq G v τ hτ, dite_eq_right hn]
    rw [Fintype.sum_sum_type, hnew]
    exact add_le_add (Finset.sum_le_sum (fun w _ => oldPart_le G v τ w))
      (Finset.sum_le_sum (fun w _ => newPart_le G v hdeg τ hτ w.val w.property))

/-- Squared increments, weighted by the attachment degree, satisfy the finite overlap estimate
at weight at most twice the original weight minus one. -/
theorem sum_degree_graft_increment_sq_le (τ : DecoratedTree) (hτ : 1 < τ.weight) :
    ∃ c : DecoratedTree →₀ ℝ,
      (∀ σ, 0 ≤ c σ) ∧
      (∀ σ ∈ c.support, σ.weight ≤ 2 * τ.weight - 1) ∧
      ∀ t : PlaneTree, 2 ≤ t.size →
        (∑ v : t.Vertex, (t.vertexGraph.degree v : ℝ) *
          ((decoratedObservable τ (adjoinLeafGraph t.vertexGraph v) : ℝ) -
            (decoratedObservable τ t.vertexGraph : ℝ)) ^ 2) ≤
          ∑ σ ∈ c.support, c σ * (decoratedObservable σ t.vertexGraph : ℝ) := by
  classical
  let W := 2 * τ.weight - 1
  let J := Fin τ.vertexCount ⊕ {w : Fin τ.vertexCount // IsLabelOneLeaf τ w}
  let P : J → RootedPowerPattern := Sum.elim (oldPowerPattern τ)
    (fun w => newPowerPattern τ w.val w.property)
  let K : J → ℝ := Sum.elim (fun w => (τ.label w : ℝ)) (fun _ => 2 ^ (τ.weight - 1))
  have hK (i : J) : 0 ≤ K i := by
    cases i with
    | inl i => exact Nat.cast_nonneg _
    | inr i => change (0 : ℝ) ≤ 2 ^ (τ.weight - 1); positivity
  have hweight (i : J) : (P i).weight = τ.weight - 1 := by
    cases i with
    | inl i => exact oldPowerPattern_weight τ i
    | inr i => exact newPowerPattern_weight τ i.val i.property
  let factor (i j : J) : ℝ := (W ^ W * W ^ (1 + (Fintype.card (P i).Vertex +
      Fintype.card (P j).Vertex)) : ℕ)
  let C : ℝ := ∑ i : J, ∑ j : J, K i * K j * factor i j
  have hc : 0 ≤ C := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (hK i) (hK j)) (Nat.cast_nonneg _)))
  let F := (finite_weight_le W).toFinset
  let c : DecoratedTree →₀ ℝ :=
    Finsupp.onFinset F (fun σ => if σ ∈ F then C else 0) (fun σ h => by
      by_contra he
      exact h (ite_eq_right he))
  refine ⟨c, fun σ => ?_, fun σ hσ => ?_, fun t ht => ?_⟩
  · change 0 ≤ if σ ∈ F then C else 0
    split_ifs
    · exact hc
    · exact le_rfl
  · exact (finite_weight_le W).mem_toFinset.mp (Finsupp.support_onFinset_subset hσ)
  let G := t.vertexGraph
  have hnt : Nontrivial t.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by
    simpa only [BGW.ContinuumTrees.FiniteTree.card_vertex] using (show 1 < t.size by omega))
  have hgt : G.IsTree := PlaneTree.vertexGraph_isTree t
  have hd (v : t.Vertex) : 0 < G.degree v :=
    hgt.connected.preconnected.degree_pos_of_nontrivial v
  let d (v : t.Vertex) : ℝ := G.degree v
  let x (i : J) (v : t.Vertex) : ℝ := rootedPowerObservable (P i) G v
  let Δ (v : t.Vertex) : ℝ := decoratedObservable τ (adjoinLeafGraph G v) -
    (decoratedObservable τ G : ℝ)
  let D : ℝ := ∑ σ ∈ F, (decoratedObservable σ G : ℝ)
  have hb (i j : J) : (∑ v, d v * (x i v * x j v)) ≤ factor i j * D := by
    have hw : 1 + ((P i).weight + (P j).weight) ≤ W := by
      rw [hweight i, hweight j]
      dsimp [W]
      omega
    dsimp only [d, x, factor, D, F]
    exact_mod_cast degree_mul_rootedPowerObservable_le (P i) (P j) G hgt.isAcyclic hd W hw
  calc
    _ = ∑ v, d v * (Δ v) ^ 2 := rfl
    _ ≤ ∑ v, d v * (∑ i : J, K i * x i v) ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      obtain ⟨h₀, h₁⟩ := graft_delta_decomp G v hd τ hτ
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ _) (Nat.cast_nonneg _)
    _ = ∑ i : J, ∑ j : J, K i * K j * (∑ v, d v * (x i v * x j v)) := by
      simp_rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset t.Vertex))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm (s := (Finset.univ : Finset t.Vertex))]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ C * D := by
      simp only [C, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        (mul_le_mul_of_nonneg_left (hb i j) (mul_nonneg (hK i) (hK j))).trans_eq
          (mul_assoc _ _ _).symm))
    _ = _ := by
      symm
      change (∑ σ ∈ c.support, c σ * (decoratedObservable σ G : ℝ)) = C * D
      rw [show D = ∑ σ ∈ F, (decoratedObservable σ G : ℝ) from rfl, Finset.mul_sum]
      calc
        _ = ∑ σ ∈ F, c σ * (decoratedObservable σ G : ℝ) := by
          apply Finset.sum_subset Finsupp.support_onFinset_subset
          intro σ _ hσ
          rw [Finsupp.notMem_support_iff.mp hσ, zero_mul]
        _ = _ := Finset.sum_congr rfl (fun σ hσ => by
          rw [show c σ = if σ ∈ F then C else 0 from Finsupp.onFinset_apply, ite_eq_left hσ])

/-- The part of the embedding product for which the two vertex images are disjoint. -/
noncomputable def disjointEmbeddingObservable (τ σ : DecoratedTree)
    {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  ∑ p : {p : DecoratedEmbedding τ G × DecoratedEmbedding σ G //
      Disjoint (Set.range p.1.val) (Set.range p.2.val)},
    (∏ i, (G.degree (p.val.1.val i)).descFactorial (τ.label i : ℕ)) *
      ∏ i, (G.degree (p.val.2.val i)).descFactorial (σ.label i : ℕ)

/-- Including all pairs bounds the disjoint contribution by the product of observables. -/
theorem disjointEmbeddingObservable_le (τ σ : DecoratedTree)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    disjointEmbeddingObservable τ σ G ≤ decoratedObservable τ G * decoratedObservable σ G := by
  classical
  let T := DecoratedEmbedding τ G × DecoratedEmbedding σ G
  let f (p : T) : ℕ :=
    (∏ i, (G.degree (p.1.val i)).descFactorial (τ.label i : ℕ)) *
      ∏ i, (G.degree (p.2.val i)).descFactorial (σ.label i : ℕ)
  calc
    _ ≤ ∑ p : T, f p :=
      sum_le_of_injective ⟨Subtype.val, Subtype.val_injective⟩ _ _ (fun _ => le_rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, decoratedObservable, decoratedObservable, Finset.sum_mul_sum]

end BGW.RandomGrowth.AttachmentMartingale
