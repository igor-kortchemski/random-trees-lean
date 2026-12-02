/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxClock
import BGW.Fragmentation.CayleyCutComparisonAuxGraph

/-! Construction and reconstruction of the recursive clocked history. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Probability

noncomputable section

open scoped ENNReal
open Set

private def CutSide {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (x : Fin n) (e : Sym2 (Fin n)) : Finset (Fin n) :=
  open Classical in
  V.filter fun v => ((G.induce (V : Set (Fin n))).spanningCoe.deleteEdges {e}).Reachable x v

private theorem cutSide_spec {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {V : Finset (Fin n)} {x u v : Fin n} (hx : x ∈ V) (hu : u ∈ V) (hv : v ∈ V)
    (hc : (G.induce (V : Set (Fin n))).Preconnected) (he : G.Adj u v) :
    let S := CutSide G V x s(u, v)
    let D := V \ S
    (u ∈ S ∧ v ∈ D ∨ v ∈ S ∧ u ∈ D) ∧
      (G.induce (S : Set (Fin n))).Preconnected ∧
      (G.induce (D : Set (Fin n))).Preconnected := by
  classical
  let H := (G.induce (V : Set (Fin n))).spanningCoe.deleteEdges {s(u, v)}
  let S := CutSide G V x s(u, v)
  have hS : (S : Set (Fin n)) = {a ∈ (V : Set (Fin n)) | H.Reachable x a} := by
    ext y
    simp [S, CutSide, H]
  have hD : ((V \ S : Finset (Fin n)) : Set (Fin n)) =
      (V : Set (Fin n)) \ (S : Set (Fin n)) := Finset.coe_sdiff _ _
  have hs := CayleyCutComparisonAux.cut_side_properties hx hu hv hc
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG he)
  change (_ ∨ _) ∧ (G.induce (S : Set (Fin n))).Preconnected ∧
    (G.induce ((V \ S : Finset (Fin n)) : Set (Fin n))).Preconnected
  rw [hD, hS]
  refine ⟨?_, hs.2⟩
  have hh := hs.1
  change (u ∈ _ ∧ v ∈ _ ∨ v ∈ _ ∧ u ∈ _) at hh
  rw [← hS, ← hD] at hh
  exact hh

private theorem cutSide_edge {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x u v : Fin n} {e : Sym2 (Fin n)}
    (hu : u ∈ CutSide G V x e) (hv : v ∈ V \ CutSide G V x e) (he : G.Adj u v) :
    s(u, v) = e := by
  classical
  have ⟨huV, huR⟩ := Finset.mem_filter.mp hu
  have ⟨hvV, hvN⟩ := Finset.mem_sdiff.mp hv
  by_contra hne
  apply hvN
  refine Finset.mem_filter.mpr ⟨hvV, huR.trans (SimpleGraph.Adj.reachable ?_)⟩
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨?_, by simpa using hne⟩
  exact (SimpleGraph.map_adj _ _ _ _).mpr ⟨⟨u, huV⟩, ⟨v, hvV⟩, he, rfl, rfl⟩

private abbrev restrictedTree {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    (V : Finset (Fin n)) (hV : V.Nonempty)
    (hc : (G.induce (V : Set (Fin n))).Preconnected) : CayleyTreeOn V :=
  ⟨G.comap Subtype.val, ⟨@SimpleGraph.Connected.mk _ _ hc hV.to_subtype, hG.induce _⟩⟩

private abbrev stopShape {n : ℕ} {V : Finset (Fin n)} (x : V) : OrderedBlockShape V x where
  q := 0
  blocks := fun _ => ⟨V, ⟨x.val, x.property⟩⟩
  disjoint := fun _ _ h => (h (Fin.ext (by omega))).elim
  cover := fun _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  terminal_mem := x.property

private abbrev stopFirstCall {n : ℕ} {V : Finset (Fin n)} (x : V)
    (T : CayleyTreeOn V) : FirstCallHistory (stopShape x) :=
  ⟨T, ⟨fun _ => T, fun j => Fin.elim0 j⟩, Fin.elim0⟩

private theorem stopFirstCall_valid {n : ℕ} {V : Finset (Fin n)} (x : V)
    (T : CayleyTreeOn V) : (stopFirstCall x T).Valid := by
  refine ⟨fun _ _ _ _ _ => Iff.rfl, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
  exact fun u v h => Or.inl ⟨0, u.property, v.property, h⟩

private theorem stopFirstCall_clocked {n : ℕ} {V : Finset (Fin n)} (x : V)
    (T : CayleyTreeOn V) (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a : ℝ)
    (h : ∀ u v : V, T.val.Adj u v → a + stop x.val < edge s(u.val, v.val)) :
    (stopFirstCall x T).ClockedBy edge stop a := by
  apply (FirstCallHistory.clockedBy_iff _ _ _ _).mpr
  refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
  intro u v hadj _ _
  exact h u v hadj

private structure CallSplit {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n))
    (x : V) where
  stay : Finset (Fin n)
  detached : Finset (Fin n)
  cover : stay ∪ detached = V
  disjoint : Disjoint stay detached
  pivot_mem : x.val ∈ stay
  root : detached
  attach : stay
  edge : G.Adj root.val attach.val
  only_edge : ∀ u ∈ detached, ∀ v ∈ stay, G.Adj u v → u = root.val ∧ v = attach.val
  stay_connected : (G.induce (stay : Set (Fin n))).Preconnected
  detached_connected : (G.induce (detached : Set (Fin n))).Preconnected

private theorem CallSplit.stay_subset {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    {x : V} (C : CallSplit G V x) : C.stay ⊆ V :=
  fun _ hv => C.cover ▸ Finset.mem_union_left C.detached hv

private theorem CallSplit.detached_subset {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} (C : CallSplit G V x) : C.detached ⊆ V :=
  fun _ hv => C.cover ▸ Finset.mem_union_right C.stay hv

private theorem CallSplit.card_stay_lt {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} (C : CallSplit G V x) : C.stay.card < V.card := by
  apply Finset.card_lt_card
  refine lt_of_le_of_ne C.stay_subset (fun h => ?_)
  exact Finset.disjoint_left.mp C.disjoint
    (h.symm ▸ C.detached_subset C.root.property) C.root.property

private def splitCallAt {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {V : Finset (Fin n)} (x : V) (u v : V)
    (hc : (G.induce (V : Set (Fin n))).Preconnected) (he : G.Adj u.val v.val) :
    {C : CallSplit G V x // s(C.root.val, C.attach.val) = s(u.val, v.val)} := by
  classical
  let e := s(u.val, v.val)
  let S := CutSide G V x.val e
  let D := V \ S
  have hs : S ⊆ V := Finset.filter_subset _ _
  have hx : x.val ∈ S := Finset.mem_filter.mpr ⟨x.property, .rfl⟩
  have hcov : S ∪ D = V := Finset.union_sdiff_of_subset hs
  have hdis : Disjoint S D := Finset.disjoint_sdiff
  obtain ⟨huv, hS, hD⟩ := cutSide_spec hG x.property u.property v.property hc he
  have hone (r : D) (a : S) (hra : s(r.val, a.val) = e) :
      ∀ p ∈ D, ∀ q ∈ S, G.Adj p q → p = r.val ∧ q = a.val := by
    intro p hp q hq hpq
    have hh := cutSide_edge hq hp hpq.symm
    rw [Sym2.eq_swap, ← hra] at hh
    rcases Sym2.eq_iff.mp hh with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hdis (h.1.symm ▸ a.property) hp).elim
  by_cases hu : u.val ∈ S
  · have hv : v.val ∈ D := by
      rcases huv with h | h
      · exact h.2
      · exact (Finset.disjoint_left.mp hdis hu h.2).elim
    have hh : s(v.val, u.val) = e := Sym2.eq_swap
    exact ⟨⟨S, D, hcov, hdis, hx, ⟨v.val, hv⟩, ⟨u.val, hu⟩, he.symm,
      hone ⟨v.val, hv⟩ ⟨u.val, hu⟩ hh, hS, hD⟩, hh⟩
  · have hv : v.val ∈ S ∧ u.val ∈ D := huv.resolve_left (fun h => hu h.1)
    exact ⟨⟨S, D, hcov, hdis, hx, ⟨u.val, hv.2⟩, ⟨v.val, hv.1⟩, he,
      hone ⟨u.val, hv.2⟩ ⟨v.val, hv.1⟩ rfl, hS, hD⟩, rfl⟩

private abbrev consShape {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)} {x : V}
    (C : CallSplit G V x) (s : OrderedBlockShape C.stay ⟨x.val, C.pivot_mem⟩) :
    OrderedBlockShape V x where
  q := s.q + 1
  blocks := Fin.cases ⟨C.detached, ⟨C.root.val, C.root.property⟩⟩ s.blocks
  disjoint := by
    intro i j h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun h => (h rfl).elim) (fun j _ => ?_) j
      exact C.disjoint.symm.mono_right (fun v hv => (s.cover v).mpr ⟨j, hv⟩)
    · refine Fin.cases (fun _ => ?_) (fun j h => ?_) j
      · exact C.disjoint.mono_left (fun v hv => (s.cover v).mpr ⟨i, hv⟩)
      · exact s.disjoint (fun he => h (congrArg Fin.succ he))
  cover := by
    intro v
    have hh : v ∈ V ↔ (∃ j, v ∈ (s.blocks j).vertices) ∨ v ∈ C.detached := by
      conv_lhs => rw [← C.cover, Finset.mem_union]
      exact or_congr (s.cover v) Iff.rfl
    rw [hh]
    constructor
    · rintro (⟨j, hj⟩ | hd)
      · exact ⟨j.succ, hj⟩
      · exact ⟨0, hd⟩
    · rintro ⟨j, hj⟩
      exact Fin.cases Or.inr (fun j h => Or.inl ⟨j, h⟩) j hj
  terminal_mem := by
    rw [← Fin.succ_last]
    exact s.terminal_mem

private abbrev consFirstCall {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {V : Finset (Fin n)} {x : V} (C : CallSplit G V x)
    (hc : (G.induce (V : Set (Fin n))).Preconnected)
    {s : OrderedBlockShape C.stay ⟨x.val, C.pivot_mem⟩} (f : FirstCallHistory s) :
    FirstCallHistory (consShape C s) where
  input := restrictedTree hG V ⟨x.val, x.property⟩ hc
  blocks :=
    ⟨Fin.cases (motive := fun j => CayleyTreeOn ((consShape C s).blocks j).vertices)
      (restrictedTree hG C.detached ⟨C.root.val, C.root.property⟩ C.detached_connected)
      f.blocks.trees,
     Fin.cases (motive := fun j => ((consShape C s).blocks j.castSucc).vertices)
      C.root f.blocks.detachedRoot⟩
  attachment := Fin.cases ⟨C.attach.val, C.stay_subset C.attach.property⟩
    (fun j => ⟨(f.attachment j).val, C.stay_subset (f.attachment j).property⟩)

private theorem consFirstCall_valid {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.IsAcyclic)
    {V : Finset (Fin n)} {x : V} (C : CallSplit G V x)
    (hc : (G.induce (V : Set (Fin n))).Preconnected)
    {s : OrderedBlockShape C.stay ⟨x.val, C.pivot_mem⟩} {f : FirstCallHistory s}
    (hf : f.Valid) (hinput : f.input.val = G.comap Subtype.val) :
    (consFirstCall hG C hc f).Valid := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.cases (fun _ _ _ _ => Iff.rfl) (fun j u v hu hv => ?_) j
    let u' : C.stay := ⟨u.val, (s.cover _).mpr ⟨j, hu⟩⟩
    let v' : C.stay := ⟨v.val, (s.cover _).mpr ⟨j, hv⟩⟩
    have h := hf.1 j u' v' hu hv
    rw [hinput] at h
    exact h
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · obtain ⟨l, hl⟩ := (s.cover _).mp C.attach.property
      exact ⟨l.succ, Nat.succ_le_succ (Nat.zero_le _), hl⟩
    · obtain ⟨l, hl, hm⟩ := hf.2.1 j
      exact ⟨l.succ, Nat.succ_le_succ hl, hm⟩
  · intro j
    refine Fin.cases C.edge (fun j => ?_) j
    have h := hf.2.2.1 j
    rw [hinput] at h
    exact h
  · intro u v hadj
    have cross (u v : V) (hu : u.val ∈ C.detached) (hv : v.val ∈ C.stay)
        (he : G.Adj u.val v.val) :
        u = ⟨C.root.val, C.detached_subset C.root.property⟩ ∧
          v = ⟨C.attach.val, C.stay_subset C.attach.property⟩ :=
      (C.only_edge _ hu _ hv he).imp Subtype.ext Subtype.ext
    have sides (p : V) : p.val ∈ C.stay ∨ p.val ∈ C.detached :=
      Finset.mem_union.mp (C.cover.symm ▸ p.property)
    rcases sides u with hu | hu <;> rcases sides v with hv | hv
    · have h' : f.input.val.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by rw [hinput]; exact hadj
      rcases hf.2.2.2 ⟨u.val, hu⟩ ⟨v.val, hv⟩ h' with
        ⟨l, hu', hv', hl⟩ | ⟨l, he | he⟩
      · exact Or.inl ⟨l.succ, hu', hv', hl⟩
      · exact Or.inr ⟨l.succ, Or.inl
          ⟨Subtype.ext (congrArg (fun z : C.stay => z.val) he.1),
            Subtype.ext (congrArg (fun z : C.stay => z.val) he.2)⟩⟩
      · exact Or.inr ⟨l.succ, Or.inr
          ⟨Subtype.ext (congrArg (fun z : C.stay => z.val) he.1),
            Subtype.ext (congrArg (fun z : C.stay => z.val) he.2)⟩⟩
    · exact Or.inr ⟨0, Or.inr (cross v u hv hu hadj.symm)⟩
    · exact Or.inr ⟨0, Or.inl (cross u v hu hv hadj)⟩
    · exact Or.inl ⟨0, hu, hv, hadj⟩

private abbrev historyCutEdge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (f : FirstCallHistory s) (j : Fin s.q) : Sym2 (Fin n) :=
  s((f.blocks.detachedRoot j).val, (f.attachment j).val)

private abbrev historySuffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) (v : Fin n) : Prop :=
  ∃ l : Fin (s.q + 1), j ≤ l ∧ v ∈ (s.blocks l).vertices

private theorem consShape_suffix {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} (C : CallSplit G V x)
    (s : OrderedBlockShape C.stay ⟨x.val, C.pivot_mem⟩) (j : Fin (s.q + 1)) (v : Fin n) :
    historySuffix (consShape C s) j.succ v ↔ historySuffix s j v := by
  constructor
  · rintro ⟨l, hl, hv⟩
    revert hl hv
    refine Fin.cases ?_ (fun l hl hv => ⟨l, Nat.le_of_succ_le_succ hl, hv⟩) l
    exact fun hl _ => (Nat.not_succ_le_zero _ hl).elim
  · rintro ⟨l, hl, hv⟩
    exact ⟨l.succ, Nat.succ_le_succ hl, hv⟩

private theorem consFirstCall_clocked {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsAcyclic) {V : Finset (Fin n)} {x : V} (C : CallSplit G V x)
    (hc : (G.induce (V : Set (Fin n))).Preconnected)
    {s : OrderedBlockShape C.stay ⟨x.val, C.pivot_mem⟩} {f : FirstCallHistory s}
    (hinput : f.input.val = G.comap Subtype.val)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a : ℝ)
    (ha : a < edge s(C.root.val, C.attach.val))
    (hs : edge s(C.root.val, C.attach.val) < a + stop x.val)
    (hm : ∀ u v : V, G.Adj u.val v.val → s(C.root.val, C.attach.val) ≠ s(u.val, v.val) →
      edge s(C.root.val, C.attach.val) < edge s(u.val, v.val))
    (hf : f.ClockedBy edge stop a) :
    (consFirstCall hG C hc f).ClockedBy edge stop a := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := (FirstCallHistory.clockedBy_iff _ _ _ _).mp hf
  apply (FirstCallHistory.clockedBy_iff _ _ _ _).mpr
  change (∀ j, a < edge (historyCutEdge (consFirstCall hG C hc f) j)) ∧
    (∀ j, edge (historyCutEdge (consFirstCall hG C hc f) j) < a + stop x.val) ∧
    (∀ (j : Fin (s.q + 1)) (u v : V), G.Adj u.val v.val →
      historySuffix (consShape C s) j.castSucc u.val →
      historySuffix (consShape C s) j.castSucc v.val →
      historyCutEdge (consFirstCall hG C hc f) j ≠ s(u.val, v.val) →
      edge (historyCutEdge (consFirstCall hG C hc f) j) < edge s(u.val, v.val)) ∧ _
  refine ⟨fun j => Fin.cases ha hf₁ j, fun j => Fin.cases hs hf₂ j, ?_, ?_⟩
  · intro j
    refine Fin.cases (fun u v he _ _ hne => hm u v he hne) (fun j u v he hu hv hne => ?_) j
    have hu' := (consShape_suffix C s j.castSucc u.val).mp hu
    have hv' := (consShape_suffix C s j.castSucc v.val).mp hv
    let u' : C.stay := ⟨u.val, (s.cover _).mpr (hu'.imp fun _ h => h.2)⟩
    let v' : C.stay := ⟨v.val, (s.cover _).mpr (hv'.imp fun _ h => h.2)⟩
    have he' : f.input.val.Adj u' v' := by rw [hinput]; exact he
    exact hf₃ j u' v' he' hu' hv' hne
  · rw [← Fin.succ_last]
    intro u v he hu hvm
    let u' : C.stay := ⟨u.val, (s.cover _).mpr ⟨Fin.last s.q, hu⟩⟩
    let v' : C.stay := ⟨v.val, (s.cover _).mpr ⟨Fin.last s.q, hvm⟩⟩
    have he' : f.input.val.Adj u' v' := by rw [hinput]; exact he
    exact hf₄ u' v' he' hu hvm

/-- At activation, all current edges must still have positive residual time. -/
private theorem exists_clocked_firstCall {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (a : ℝ)
    (hinj : Function.Injective edge)
    (htie : ∀ x e, a + stop x ≠ edge e)
    (V : Finset (Fin n)) (x : V)
    (hc : (G.induce (V : Set (Fin n))).Preconnected)
    (ha : ∀ u v : V, G.Adj u.val v.val → a < edge s(u.val, v.val)) :
    ∃ (s : OrderedBlockShape V x) (f : FirstCallHistory s),
      f.input.val = G.comap Subtype.val ∧ f.Valid ∧ f.ClockedBy edge stop a := by
  classical
  induction hcard : V.card using Nat.strongRecOn generalizing V with
  | ind m ih =>
    let E := Finset.univ.filter fun e : Sym2 (Fin n) =>
      ∃ u v : V, G.Adj u.val v.val ∧ e = s(u.val, v.val) ∧ edge e < a + stop x.val
    by_cases hE : E.Nonempty
    · obtain ⟨e, he, hmin⟩ := Finset.exists_min_image E edge hE
      obtain ⟨u, v, huv, rfl, hs⟩ := (Finset.mem_filter.mp he).2
      let S := splitCallAt hG x u v hc huv
      let C := S.val
      have hce := S.property
      have hm (p q : V) (hpq : G.Adj p.val q.val)
          (hne : s(C.root.val, C.attach.val) ≠ s(p.val, q.val)) :
          edge s(C.root.val, C.attach.val) < edge s(p.val, q.val) := by
        by_cases hlt : edge s(p.val, q.val) < a + stop x.val
        · have hle := hmin s(p.val, q.val)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, q, hpq, rfl, hlt⟩)
          rw [hce]
          exact lt_of_le_of_ne hle (fun heq => hne (hce.trans (hinj heq)))
        · rw [hce]
          exact hs.trans_le (le_of_not_gt hlt)
      obtain ⟨s, f, hinput, hv, hf⟩ := ih C.stay.card (hcard ▸ C.card_stay_lt)
        C.stay ⟨x.val, C.pivot_mem⟩ C.stay_connected
        (fun p q hpq => ha ⟨p.val, C.stay_subset p.property⟩
          ⟨q.val, C.stay_subset q.property⟩ hpq) rfl
      refine ⟨consShape C s, consFirstCall hG C hc f, rfl,
        consFirstCall_valid hG C hc hv hinput, ?_⟩
      exact consFirstCall_clocked hG C hc hinput edge stop a (by rw [hce]; exact ha u v huv)
        (by rw [hce]; exact hs)
        hm hf
    · let T := restrictedTree hG V ⟨x.val, x.property⟩ hc
      refine ⟨stopShape x, stopFirstCall x T, rfl, stopFirstCall_valid x T,
        stopFirstCall_clocked x T edge stop a ?_⟩
      intro u v hu
      refine lt_of_le_of_ne (le_of_not_gt fun hlt => hE ?_) (htie _ _)
      exact ⟨s(u.val, v.val), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hu, rfl, hlt⟩⟩

private theorem detached_card_lt {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin s.q) :
    (s.blocks j.castSucc).vertices.card < V.card := by
  refine Finset.card_lt_card (lt_of_le_of_ne (fun v hv => (s.cover v).mpr ⟨_, hv⟩) ?_)
  intro h
  have hj : j.castSucc ≠ Fin.last s.q := fun h =>
    (Nat.ne_of_lt j.isLt) (congrArg Fin.val h)
  exact Finset.disjoint_left.mp (s.disjoint hj) (h.symm ▸ x.property) s.terminal_mem

private theorem detached_edges_pending {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = G.comap Subtype.val) (hv : f.Valid)
    {edge : Sym2 (Fin n) → ℝ} {stop : Fin n → ℝ} {a : ℝ} (hf : f.ClockedBy edge stop a)
    (j : Fin s.q) (u v : (s.blocks j.castSucc).vertices) (he : G.Adj u.val v.val) :
    edge (historyCutEdge f j) < edge s(u.val, v.val) := by
  let p : V := ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
  let q : V := ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩
  have hadj : f.input.val.Adj p q := by rw [hg]; exact he
  refine ((FirstCallHistory.clockedBy_iff _ _ _ _).mp hf).2.2.1 j p q hadj
    ⟨_, le_rfl, u.property⟩ ⟨_, le_rfl, v.property⟩ ?_
  obtain ⟨l, hl, hmem⟩ := hv.2.1 j
  have hne : l ≠ j.castSucc := by
    intro h
    rw [h] at hl
    exact Nat.not_succ_le_self _ hl
  have hn : (f.attachment j).val ∉ (s.blocks j.castSucc).vertices :=
    fun h => Finset.disjoint_left.mp (s.disjoint hne) hmem h
  intro heq
  rcases Sym2.eq_iff.mp heq with heq | heq
  · exact hn (heq.2.symm ▸ v.property)
  · exact hn (heq.2.symm ▸ u.property)

/-- Existence of recursive clocked histories, used by the source-law module. -/
theorem CayleyCutComparisonAux.exists_clocked_rawHistory {n : ℕ}
    (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ)
    (hinj : Function.Injective edge)
    (htie : ∀ x (start : Option (Sym2 (Fin n))) e, start.elim 0 edge + stop x ≠ edge e)
    (V : Finset (Fin n)) (marks : List (Fin n)) (hm : ∀ t ∈ marks, t ∈ V)
    (hne : marks ≠ []) (start : Option (Sym2 (Fin n)))
    (hc : (G.induce (V : Set (Fin n))).Preconnected)
    (ha : ∀ u v : V, G.Adj u.val v.val → start.elim 0 edge < edge s(u.val, v.val)) :
    ∃ h : RawCallHistory n, h.vertices = V ∧
      h.targets = marks ∧ h.inputTree.val = G.comap Subtype.val ∧
        h.Valid ∧ h.ClockedBy edge stop (start.elim 0 edge) := by
  classical
  induction hcard : V.card using Nat.strongRecOn generalizing V marks start with
  | ind m ih =>
    let marks' : List V := marks.pmap (fun a ha => (⟨a, ha⟩ : V)) hm
    have hmarks : marks'.map Subtype.val = marks := by simp [marks', List.map_pmap]
    have hn' : marks' ≠ [] := fun h => hne (by simpa [h] using hmarks.symm)
    obtain ⟨x, hx⟩ : ∃ x, marks'.head? = some x := by
      cases h : marks' with
      | nil => exact (hn' h).elim
      | cons x xs => exact ⟨x, rfl⟩
    obtain ⟨s, f, hg, hv, hf⟩ := exists_clocked_firstCall G hG edge stop _ hinj
      (fun x e => htie x start e) V x hc ha
    let B (j : Fin s.q) := (s.blocks j.castSucc).vertices
    let ms (j : Fin s.q) := marks.filter (fun t => t ∈ B j)
    have hsub (j : Fin s.q) : (f.blocks.trees j.castSucc).val = G.comap Subtype.val := by
      ext u v
      let p : V := ⟨u.val, (s.cover _).mpr ⟨j.castSucc, u.property⟩⟩
      let q : V := ⟨v.val, (s.cover _).mpr ⟨j.castSucc, v.property⟩⟩
      have hh := hv.1 j.castSucc p q u.property v.property
      rw [hg] at hh
      exact hh
    have hex (j : Fin s.q) (hj : ms j ≠ []) :
        ∃ h : RawCallHistory n, h.vertices = B j ∧ h.targets = ms j ∧
          HEq h.inputTree (f.blocks.trees j.castSucc) ∧ h.Valid ∧
          h.ClockedBy edge stop (edge (historyCutEdge f j)) := by
      have hconn := (f.blocks.trees j.castSucc).property.connected.preconnected
      rw [hsub j] at hconn
      obtain ⟨h, hV, ht, hgraph, hvalid, hclock⟩ := ih (B j).card
        (hcard ▸ detached_card_lt s j) (B j) (ms j)
        (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2) hj (some (historyCutEdge f j))
        hconn (detached_edges_pending hg hv hf j) rfl
      refine ⟨h, hV, ht, ?_, hvalid, hclock⟩
      have htree (U W : Finset (Fin n)) (he : U = W) (u : CayleyTreeOn U) (v : CayleyTreeOn W)
          (hu : u.val = G.comap Subtype.val) (hv : v.val = G.comap Subtype.val) : HEq u v := by
        subst W
        exact heq_of_eq (Subtype.ext (hu.trans hv.symm))
      exact htree _ _ hV _ _ hgraph (hsub j)
    let children (j : Fin s.q) : Option (RawCallHistory n) :=
      if hj : ms j ≠ [] then some (Classical.choose (hex j hj)) else none
    refine ⟨.mk V marks' x s f children, rfl, hmarks, hg, ?_, ?_⟩
    · rw [RawCallHistory.valid_mk]
      refine ⟨hx, hv, fun j => ?_⟩
      by_cases hj : ms j ≠ []
      · simp only [children, dite_eq_left hj]
        have hchild := Classical.choose_spec (hex j hj)
        exact ⟨hchild.1, by rw [hmarks]; exact hchild.2.1, hchild.2.2.1, hchild.2.2.2.1⟩
      · simp only [children, dite_eq_right hj]
        intro t ht hb
        have ht' : t.val ∈ ms j := List.mem_filter.mpr
          ⟨hmarks ▸ List.mem_map.mpr ⟨t, ht, rfl⟩, decide_eq_true hb⟩
        have he : ms j = [] := not_ne_iff.mp hj
        rw [he] at ht'
        exact List.not_mem_nil ht'
    · rw [RawCallHistory.clockedBy_mk]
      refine ⟨hf, fun j => ?_⟩
      by_cases hj : ms j ≠ []
      · simp only [children, dite_eq_left hj]
        exact (Classical.choose_spec (hex j hj)).2.2.2.2
      · simp only [children, dite_eq_right hj]

private theorem firstCall_suffix_preconnected {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {h : FirstCallHistory s} (hh : h.Valid) (j : Fin (s.q + 1)) :
    (h.input.val.induce {v : V | historySuffix s j v.val}).Preconnected := by
  let S : Set V := {v | historySuffix s j v.val}
  let H := h.input.val.induce S
  let pivot : S := ⟨x, ⟨Fin.last s.q, Fin.le_last _, s.terminal_mem⟩⟩
  let incl (l : Fin (s.q + 1)) (hjl : j ≤ l) : (s.blocks l).vertices → S :=
    fun v => ⟨⟨v.val, (s.cover _).mpr ⟨l, v.property⟩⟩, ⟨l, hjl, v.property⟩⟩
  let hom (l : Fin (s.q + 1)) (hjl : j ≤ l) : (h.blocks.trees l).val →g H :=
    ⟨incl l hjl, fun {a b} hab => (hh.1 l (incl l hjl a).val (incl l hjl b).val
      a.property b.property).mp hab⟩
  have reach (m : ℕ) (l : Fin (s.q + 1)) (hm : s.q - l.val = m)
      (hjl : j ≤ l) (v : (s.blocks l).vertices) :
      H.Reachable (incl l hjl v) pivot := by
    induction m using Nat.strongRecOn generalizing l with
    | ind m ih =>
      refine Fin.lastCases (motive := fun l => s.q - l.val = m → ∀ hjl : j ≤ l,
        ∀ v : (s.blocks l).vertices, H.Reachable (incl l hjl v) pivot) ?_ ?_ l hm hjl v
      · intro _ hjl v
        let target : (s.blocks (Fin.last s.q)).vertices := ⟨x.val, s.terminal_mem⟩
        exact ((h.blocks.trees _).property.connected v target).map (hom _ hjl)
      · intro i hm hjl v
        let d := h.blocks.detachedRoot i
        obtain ⟨r, hir, hr⟩ := hh.2.1 i
        have hir' : i.castSucc < r := by
          change i.val + 1 ≤ r.val at hir
          exact hir
        have hjr : j ≤ r := hjl.trans hir'.le
        let y : (s.blocks r).vertices := ⟨(h.attachment i).val, hr⟩
        have hcut : H.Adj (incl i.castSucc hjl d) (incl r hjr y) := hh.2.2.1 i
        have hd := ((h.blocks.trees _).property.connected v d).map (hom _ hjl)
        have hsm : s.q - r.val < m := by
          change i.val < r.val at hir'
          change s.q - i.val = m at hm
          omega
        exact hd.trans (hcut.reachable.trans (ih _ hsm _ rfl hjr y))
  have toPivot (u : S) : H.Reachable u pivot := by
    obtain ⟨l, hjl, hu⟩ := u.property
    exact reach _ l rfl hjl ⟨u.val.val, hu⟩
  exact fun u v => (toPivot u).trans (toPivot v).symm

private def suffixVertices {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) : Finset (Fin n) :=
  open Classical in
  V.filter (historySuffix s j)

private theorem mem_suffixVertices {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {j : Fin (s.q + 1)} {v : Fin n} :
    v ∈ suffixVertices s j ↔ historySuffix s j v := by
  classical
  unfold suffixVertices
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨(s.cover _).mpr
    (h.imp fun _ hl => hl.2), h⟩⟩

private theorem eq_index_of_mem {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {i j : Fin (s.q + 1)} {v : Fin n}
    (hi : v ∈ (s.blocks i).vertices) (hj : v ∈ (s.blocks j).vertices) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (s.disjoint h) hi hj

private theorem mem_detached_iff {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {j : Fin s.q} {v : Fin n} :
    v ∈ suffixVertices s j.castSucc \ suffixVertices s j.succ ↔
      v ∈ (s.blocks j.castSucc).vertices := by
  rw [Finset.mem_sdiff, mem_suffixVertices, mem_suffixVertices]
  constructor
  · rintro ⟨⟨l, hle, hv⟩, hn⟩
    have hlt : ¬ j.succ ≤ l := fun h => hn ⟨l, h, hv⟩
    have he : l = j.castSucc := Fin.ext (by
      change j.val ≤ l.val at hle
      change ¬ j.val + 1 ≤ l.val at hlt
      change l.val = j.val
      omega)
    exact he ▸ hv
  · intro hm
    refine ⟨⟨_, le_rfl, hm⟩, ?_⟩
    rintro ⟨l, hl, hv⟩
    have h := eq_index_of_mem hm hv
    rw [← h] at hl
    exact (Nat.not_succ_le_self _) hl

private theorem suffix_cross_edge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} {f : FirstCallHistory s} (hf : f.Valid) {j : Fin s.q}
    (u v : V) (hu : historySuffix s j.succ u.val)
    (hv : v.val ∈ (s.blocks j.castSucc).vertices) (he : f.input.val.Adj u v) :
    s(u.val, v.val) = historyCutEdge f j := by
  obtain ⟨i, hi, hui⟩ := hu
  rcases hf.2.2.2 u v he with ⟨l, hul, hvl, _⟩ | ⟨l, hl | hl⟩
  · have hh : i = j.castSucc :=
      (eq_index_of_mem hui hul).trans (eq_index_of_mem hvl hv)
    rw [hh] at hi
    exact (Nat.not_succ_le_self _ hi).elim
  · obtain ⟨r, hr, hvr⟩ := hf.2.1 l
    have hl' : l.castSucc = i := eq_index_of_mem
      (v := u.val) (by rw [hl.1]; exact (f.blocks.detachedRoot l).property) hui
    have hr' : r = j.castSucc := eq_index_of_mem
      (v := v.val) (by rwa [hl.2]) hv
    have hli := congrArg Fin.val hl'
    have hrj := congrArg Fin.val hr'
    change j.val + 1 ≤ i.val at hi
    change l.val + 1 ≤ r.val at hr
    simp only [Fin.val_castSucc] at hli hrj
    omega
  · have hl' : l.castSucc = j.castSucc := eq_index_of_mem
      (v := v.val) (by rw [hl.1]; exact (f.blocks.detachedRoot l).property) hv
    have h : l = j := Fin.ext (congrArg (fun z : Fin (s.q + 1) => z.val) hl')
    subst l
    rw [hl.1, hl.2, Sym2.eq_swap]

private theorem suffix_after_cut {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = G.comap Subtype.val) (hv : f.Valid) (j : Fin s.q) :
    CutSide G (suffixVertices s j.castSucc) x.val (historyCutEdge f j) =
      suffixVertices s j.succ := by
  classical
  let e := historyCutEdge f j
  let A := suffixVertices s j.castSucc
  let B := suffixVertices s j.succ
  let H := (G.induce (A : Set (Fin n))).spanningCoe.deleteEdges {e}
  have hsub : B ⊆ A := by
    intro w hw
    obtain ⟨l, hl, hm⟩ := mem_suffixVertices.mp hw
    exact mem_suffixVertices.mpr ⟨l, (Nat.le_succ j.val).trans hl, hm⟩
  have hx : x.val ∈ B := mem_suffixVertices.mpr ⟨_, Fin.le_last _, s.terminal_mem⟩
  have hBV (w : Fin n) (hw : historySuffix s j.succ w) : w ∈ V :=
    (s.cover _).mpr (hw.imp fun _ h => h.2)
  have hroot : (f.blocks.detachedRoot j).val ∉ B := by
    intro h
    obtain ⟨l, hl, hm⟩ := mem_suffixVertices.mp h
    have h' := eq_index_of_mem hm (f.blocks.detachedRoot j).property
    rw [h'] at hl
    exact Nat.not_succ_le_self _ hl
  have hclosed (u v : Fin n) (hu : u ∈ B) (hadj : H.Adj u v) : v ∈ B := by
    have ha := SimpleGraph.deleteEdges_adj.mp hadj
    obtain ⟨p, q, he, hp, hq⟩ := (SimpleGraph.map_adj _ _ _ _).mp ha.1
    have hqA : v ∈ A := hq ▸ q.property
    by_contra hn
    have hdet := mem_detached_iff.mp (Finset.mem_sdiff.mpr ⟨hqA, hn⟩)
    let u' : V := ⟨u, hBV u (mem_suffixVertices.mp hu)⟩
    let v' : V := ⟨v, (s.cover _).mpr ⟨_, hdet⟩⟩
    have he' : f.input.val.Adj u' v' := by
      rw [hg]
      change G.Adj u v
      change G.Adj p.val q.val at he
      change p.val = u at hp
      change q.val = v at hq
      rwa [hp, hq] at he
    exact ha.2 (by simpa only [Set.mem_singleton_iff] using
      suffix_cross_edge hv u' v' (mem_suffixVertices.mp hu) hdet he')
  have reach_mem {u v : Fin n} (w : H.Walk u v) (hu : u ∈ B) : v ∈ B := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (hclosed _ _ hu h)
  let W : Set V := {u | historySuffix s j.succ u.val}
  let phi : f.input.val.induce W →g H :=
    ⟨fun z => z.val.val, fun {u v} he => by
      have hu := mem_suffixVertices.mpr u.property
      have hvm := mem_suffixVertices.mpr v.property
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨(SimpleGraph.map_adj _ _ _ _).mpr
        ⟨⟨u.val.val, hsub hu⟩, ⟨v.val.val, hsub hvm⟩, ?_, rfl, rfl⟩, ?_⟩
      · change f.input.val.Adj u.val v.val at he
        rw [hg] at he
        exact he
      · intro hh
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hh) with h | h
        · exact hroot (h.1 ▸ hu)
        · exact hroot (h.2 ▸ hvm)⟩
  ext u
  change u ∈ A.filter (fun v => H.Reachable x.val v) ↔ u ∈ B
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, ⟨w⟩⟩
    exact reach_mem w hx
  · intro hu
    let y : V := ⟨u, hBV u (mem_suffixVertices.mp hu)⟩
    exact ⟨hsub hu, ((firstCall_suffix_preconnected hv j.succ)
      ⟨x, mem_suffixVertices.mp hx⟩ ⟨y, mem_suffixVertices.mp hu⟩).map phi⟩

private theorem suffixVertices_zero {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) : suffixVertices s 0 = V := by
  ext u
  rw [mem_suffixVertices, s.cover u]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, Fin.zero_le _, h⟩⟩

private theorem suffixVertices_last {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) :
    suffixVertices s (Fin.last s.q) = (s.blocks (Fin.last s.q)).vertices := by
  ext u
  rw [mem_suffixVertices]
  exact ⟨fun ⟨j, hj, h⟩ => (le_antisymm (Fin.le_last j) hj) ▸ h, fun h => ⟨_, le_rfl, h⟩⟩

private theorem cut_on_suffix {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = G.comap Subtype.val) (hv : f.Valid) (j : Fin s.q) :
    ∃ u v : V, G.Adj u.val v.val ∧ u.val ∈ suffixVertices s j.castSucc ∧
      v.val ∈ suffixVertices s j.castSucc ∧ historyCutEdge f j = s(u.val, v.val) := by
  let d := f.blocks.detachedRoot j
  let u : V := ⟨d.val, (s.cover _).mpr ⟨_, d.property⟩⟩
  have he := hv.2.2.1 j
  rw [hg] at he
  obtain ⟨l, hl, hmem⟩ := hv.2.1 j
  exact ⟨u, f.attachment j, he, mem_suffixVertices.mpr ⟨_, le_rfl, d.property⟩,
    mem_suffixVertices.mpr ⟨l, (Nat.le_succ j.val).trans hl, hmem⟩, rfl⟩

private theorem cut_eq_of_suffix_eq {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s t : OrderedBlockShape V x}
    {f : FirstCallHistory s} {g : FirstCallHistory t}
    (hfg : f.input.val = G.comap Subtype.val) (hgg : g.input.val = G.comap Subtype.val)
    (hf : f.Valid) (hg : g.Valid)
    {edge : Sym2 (Fin n) → ℝ} {stop : Fin n → ℝ} {a : ℝ}
    (hfc : f.ClockedBy edge stop a) (hgc : g.ClockedBy edge stop a)
    (j : Fin s.q) (l : Fin t.q) (hS : suffixVertices s j.castSucc = suffixVertices t l.castSucc) :
    historyCutEdge f j = historyCutEdge g l := by
  obtain ⟨u, v, huv, hu, hv, he⟩ := cut_on_suffix hfg hf j
  obtain ⟨p, q, hpq, hp, hq, he'⟩ := cut_on_suffix hgg hg l
  have huv' : g.input.val.Adj u v := by rw [hgg]; exact huv
  have hpq' : f.input.val.Adj p q := by rw [hfg]; exact hpq
  by_contra hne
  have fStrict := ((FirstCallHistory.clockedBy_iff _ _ _ _).mp hfc).2.2.1 j p q hpq'
    (mem_suffixVertices.mp (hS.symm ▸ hp)) (mem_suffixVertices.mp (hS.symm ▸ hq))
    (fun h => hne (h.trans he'.symm))
  have gStrict := ((FirstCallHistory.clockedBy_iff _ _ _ _).mp hgc).2.2.1 l u v huv'
    (mem_suffixVertices.mp (hS ▸ hu)) (mem_suffixVertices.mp (hS ▸ hv))
    (fun h => hne (h.trans he.symm).symm)
  rw [← he'] at fStrict
  rw [← he] at gStrict
  exact (not_lt_of_gt fStrict) gStrict

private theorem q_le_of_shared_suffixes {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s t : OrderedBlockShape V x}
    {f : FirstCallHistory s} {g : FirstCallHistory t}
    (hfg : f.input.val = G.comap Subtype.val) (hgg : g.input.val = G.comap Subtype.val)
    (hf : f.Valid)
    {edge : Sym2 (Fin n) → ℝ} {stop : Fin n → ℝ} {a : ℝ}
    (hfc : f.ClockedBy edge stop a) (hgc : g.ClockedBy edge stop a)
    (hS : ∀ (m : ℕ) (hs : m ≤ s.q) (ht : m ≤ t.q),
      suffixVertices s ⟨m, Nat.lt_succ_of_le hs⟩ =
        suffixVertices t ⟨m, Nat.lt_succ_of_le ht⟩) :
    s.q ≤ t.q := by
  by_contra! h
  let j : Fin s.q := ⟨t.q, h⟩
  have he : suffixVertices s j.castSucc = (t.blocks (Fin.last t.q)).vertices :=
    (hS t.q h.le le_rfl).trans (suffixVertices_last t)
  obtain ⟨u, v, huv, hu, hv, hje⟩ := cut_on_suffix hfg hf j
  have huv' : g.input.val.Adj u v := by rw [hgg]; exact huv
  have hlt := ((FirstCallHistory.clockedBy_iff _ _ _ _).mp hfc).2.1 j
  have hgt := ((FirstCallHistory.clockedBy_iff _ _ _ _).mp hgc).2.2.2 u v huv'
    (he ▸ hu) (he ▸ hv)
  change edge (historyCutEdge f j) < _ at hlt
  rw [hje] at hlt
  exact (not_lt_of_gt hlt) hgt

private theorem shape_eq_of_suffixes {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s t : OrderedBlockShape V x}
    (hq : s.q = t.q)
    (hS : ∀ (m : ℕ) (hs : m ≤ s.q) (ht : m ≤ t.q),
      suffixVertices s ⟨m, Nat.lt_succ_of_le hs⟩ =
        suffixVertices t ⟨m, Nat.lt_succ_of_le ht⟩) : s = t := by
  have hB (j : Fin (s.q + 1)) (l : Fin (t.q + 1)) (he : j.val = l.val) :
      s.blocks j = t.blocks l := by
    have h₁ := hS j.val (Nat.le_of_lt_succ j.isLt)
      (by rw [he]; exact Nat.le_of_lt_succ l.isLt)
    have h₁' : suffixVertices s j = suffixVertices t l := by
      rwa [show (⟨j.val, _⟩ : Fin (t.q + 1)) = l from Fin.ext he] at h₁
    suffices h : (s.blocks j).vertices = (t.blocks l).vertices by
      have extBlock (b c : CayleyBlock n) (e : b.vertices = c.vertices) : b = c := by
        cases b
        cases c
        cases e
        rfl
      exact extBlock _ _ h
    by_cases hj : j.val = s.q
    · have hlast : j = Fin.last s.q := Fin.ext hj
      have hlast' : l = Fin.last t.q := Fin.ext (he.symm.trans (hj.trans hq))
      rw [hlast, hlast', suffixVertices_last, suffixVertices_last] at h₁'
      simpa only [hlast, hlast'] using h₁'
    · have hlt : j.val < s.q := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hj
      have hlt' : l.val < t.q := by omega
      let i : Fin s.q := ⟨j.val, hlt⟩
      let i' : Fin t.q := ⟨l.val, hlt'⟩
      have h₂ : suffixVertices s i.succ = suffixVertices t i'.succ := by
        have h := hS (j.val + 1) hlt (by omega)
        rwa [show (⟨j.val + 1, _⟩ : Fin (t.q + 1)) = i'.succ from Fin.ext
          (congrArg (· + 1) he)] at h
      ext u
      change u ∈ (s.blocks i.castSucc).vertices ↔ u ∈ (t.blocks i'.castSucc).vertices
      rw [← mem_detached_iff, ← mem_detached_iff]
      change u ∈ suffixVertices s j \ suffixVertices s i.succ ↔
        u ∈ suffixVertices t l \ suffixVertices t i'.succ
      rw [h₁', h₂]
  cases s with
  | mk q B hd hc hp =>
    cases t with
    | mk q' B' hd' hc' hp' =>
      dsimp only at hq
      subst q'
      have h : B = B' := funext fun j => hB j j rfl
      subst B'
      rfl

private theorem clocked_firstCall_unique {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s t : OrderedBlockShape V x}
    {f : FirstCallHistory s} {g : FirstCallHistory t}
    (hfg : f.input.val = G.comap Subtype.val) (hgg : g.input.val = G.comap Subtype.val)
    (hf : f.Valid) (hg : g.Valid)
    {edge : Sym2 (Fin n) → ℝ} {stop : Fin n → ℝ} {a : ℝ}
    (hfc : f.ClockedBy edge stop a) (hgc : g.ClockedBy edge stop a) :
    ∃ h : s = t, h ▸ f = g := by
  classical
  have common (m : ℕ) (hs : m ≤ s.q) (ht : m ≤ t.q) :
      suffixVertices s ⟨m, Nat.lt_succ_of_le hs⟩ =
        suffixVertices t ⟨m, Nat.lt_succ_of_le ht⟩ := by
    induction m with
    | zero => exact (suffixVertices_zero s).trans (suffixVertices_zero t).symm
    | succ m ih =>
      let j : Fin s.q := ⟨m, hs⟩
      let l : Fin t.q := ⟨m, ht⟩
      have hS : suffixVertices s j.castSucc = suffixVertices t l.castSucc :=
        ih (Nat.le_of_lt hs) (Nat.le_of_lt ht)
      have he := cut_eq_of_suffix_eq hfg hgg hf hg hfc hgc j l hS
      change suffixVertices s j.succ = suffixVertices t l.succ
      rw [← suffix_after_cut hfg hf j, ← suffix_after_cut hgg hg l, hS, he]
  have hq : s.q = t.q := le_antisymm
    (q_le_of_shared_suffixes hfg hgg hf hfc hgc common)
    (q_le_of_shared_suffixes hgg hfg hg hgc hfc fun m hs ht => (common m ht hs).symm)
  have he := shape_eq_of_suffixes hq common
  subst t
  refine ⟨rfl, ?_⟩
  have hinput : f.input = g.input := Subtype.ext (hfg.trans hgg.symm)
  have htrees : f.blocks.trees = g.blocks.trees := by
    funext j
    apply Subtype.ext
    ext u v
    let p : V := ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
    let q : V := ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩
    have hh := hf.1 j p q u.property v.property
    rw [hinput] at hh
    exact hh.trans (hg.1 j p q u.property v.property).symm
  have endpoints (j : Fin s.q) : f.blocks.detachedRoot j = g.blocks.detachedRoot j ∧
      f.attachment j = g.attachment j := by
    have he := cut_eq_of_suffix_eq hfg hgg hf hg hfc hgc j j rfl
    rcases Sym2.eq_iff.mp he with h | h
    · exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩
    · obtain ⟨l, hl, hm⟩ := hg.2.1 j
      have heq : l = j.castSucc := eq_index_of_mem hm
        (h.1 ▸ (f.blocks.detachedRoot j).property)
      rw [heq] at hl
      exact (Nat.not_succ_le_self _ hl).elim
  have hr : f.blocks.detachedRoot = g.blocks.detachedRoot := funext fun j => (endpoints j).1
  have ha : f.attachment = g.attachment := funext fun j => (endpoints j).2
  obtain ⟨fG, ⟨fT, fR⟩, fA⟩ := f
  obtain ⟨gG, ⟨gT, gR⟩, gA⟩ := g
  cases hinput
  cases htrees
  cases hr
  cases ha
  rfl

private theorem valid_history_targets_ne_nil {n : ℕ} {h : RawCallHistory n}
    (hv : h.Valid) : h.targets ≠ [] := by
  cases h with
  | mk V marks x s f c =>
    have hh := (RawCallHistory.valid_mk marks s f c).mp hv
    cases marks with
    | nil => cases hh.1
    | cons y ys => simp [RawCallHistory.targets]

private theorem transported_input_graph {n : ℕ} {G : SimpleGraph (Fin n)}
    {U W : Finset (Fin n)} (h : U = W)
    {u : CayleyTreeOn U} {v : CayleyTreeOn W} (he : HEq u v)
    (hv : v.val = G.comap Subtype.val) : u.val = G.comap Subtype.val := by
  subst W
  rw [eq_of_heq he]
  exact hv

/-- Valid clocked histories with the same block, induced input and targets coincide. -/
theorem CayleyCutComparisonAux.clocked_rawHistory_unique {n : ℕ} (G : SimpleGraph (Fin n))
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (h g : RawCallHistory n) (a : ℝ)
    (hV : h.vertices = g.vertices) (hmarks : h.targets = g.targets)
    (hfg : h.inputTree.val = G.comap Subtype.val) (hgg : g.inputTree.val = G.comap Subtype.val)
    (hv : h.Valid) (gv : g.Valid) (hc : h.ClockedBy edge stop a)
    (gc : g.ClockedBy edge stop a) : h = g := by
  classical
  induction hcard : h.vertices.card using Nat.strongRecOn generalizing h g a with
  | ind m ih =>
    cases h with
    | mk V ts x s f children =>
      cases g with
      | mk W us y t g other =>
        change V = W at hV
        subst W
        change ts.map Subtype.val = us.map Subtype.val at hmarks
        have hts : ts = us := List.map_injective_iff.mpr Subtype.val_injective hmarks
        subst us
        rw [RawCallHistory.valid_mk] at hv gv
        have hxy : x = y := Option.some.inj (hv.1.symm.trans gv.1)
        subst y
        rw [RawCallHistory.clockedBy_mk] at hc gc
        change f.input.val = G.comap Subtype.val at hfg
        change g.input.val = G.comap Subtype.val at hgg
        obtain ⟨he, he'⟩ := clocked_firstCall_unique hfg hgg hv.2.1 gv.2.1 hc.1 gc.1
        subst t
        change f = g at he'
        subst g
        have hchildren : children = other := by
          funext j
          have hch := hv.2.2 j
          have hoth := gv.2.2 j
          have hcc := hc.2 j
          have hoc := gc.2 j
          let B := (s.blocks j.castSucc).vertices
          have hblock : (f.blocks.trees j.castSucc).val = G.comap Subtype.val := by
            ext u v
            let p : V := ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
            let q : V := ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩
            have hh := hv.2.1.1 j.castSucc p q u.property v.property
            rw [hfg] at hh
            exact hh
          let M := (ts.map Subtype.val).filter fun z => z ∈ B
          have hempty (hn : ∀ t ∈ ts, t.val ∉ B) : M = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro z hz
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hz).1
            exact hn w hw (of_decide_eq_true (List.mem_filter.mp hz).2)
          cases hchild : children j <;> cases hother : other j
          · rfl
          · rename_i d
            simp only [hchild, hother] at hch hoth
            exact (valid_history_targets_ne_nil hoth.2.2.2
              (hoth.2.1.trans (hempty hch))).elim
          · rename_i c
            simp only [hchild, hother] at hch hoth
            exact (valid_history_targets_ne_nil hch.2.2.2
              (hch.2.1.trans (hempty hoth))).elim
          · rename_i c d
            simp only [hchild, hother] at hch hoth hcc hoc
            have hlt : c.vertices.card < m := by
              rw [hch.1]
              exact hcard ▸ detached_card_lt s j
            exact congrArg some (ih _ hlt c d _ (hch.1.trans hoth.1.symm)
              (hch.2.1.trans hoth.2.1.symm)
              (transported_input_graph hch.1 hch.2.2.1 hblock)
              (transported_input_graph hoth.1 hoth.2.2.1 hblock)
              hch.2.2.2 hoth.2.2.2 hcc hoc rfl)
        rw [hchildren]

open scoped Classical in
/-- Each ordered suffix is an induced tree with the number of vertices used in its race weight. -/
theorem CayleyCutComparisonAux.historySuffixTree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.IsAcyclic) {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
    {f : FirstCallHistory s} (hg : f.input.val = G.comap Subtype.val) (hv : f.Valid)
    (j : Fin (s.q + 1)) :
    let S := V.filter (fun v => ∃ l : Fin (s.q + 1), j ≤ l ∧ v ∈ (s.blocks l).vertices)
    (G.induce (S : Set (Fin n))).IsTree ∧ S.card = suffixSize s j := by
  classical
  let S := suffixVertices s j
  let U : Set V := {v | historySuffix s j v.val}
  let H := G.induce (S : Set (Fin n))
  have hx : x.val ∈ S := mem_suffixVertices.mpr ⟨_, Fin.le_last _, s.terminal_mem⟩
  let e : f.input.val.induce U →g H :=
    ⟨fun u => ⟨u.val.val, mem_suffixVertices.mpr u.property⟩, fun {u v} he => by
      change f.input.val.Adj u.val v.val at he
      rw [hg] at he
      exact he⟩
  have move (u : S) : ∃ v : U, e v = u := by
    have hu := mem_suffixVertices.mp u.property
    exact ⟨⟨⟨u.val, (s.cover _).mpr (hu.imp fun _ h => h.2)⟩, hu⟩, rfl⟩
  have hconn : H.Preconnected := by
    intro u v
    obtain ⟨u', rfl⟩ := move u
    obtain ⟨v', rfl⟩ := move v
    exact (firstCall_suffix_preconnected hv j u' v').map e
  refine ⟨⟨@SimpleGraph.Connected.mk _ _ hconn ⟨⟨x.val, hx⟩⟩, hG.induce _⟩, ?_⟩
  let B : Finset (Fin (s.q + 1)) := Finset.univ.filter fun l => j ≤ l
  have hS : S = B.biUnion (fun l => (s.blocks l).vertices) := by
    ext v
    simp [S, B, mem_suffixVertices]
  change S.card = _
  rw [hS, Finset.card_biUnion (fun u _ v _ h => s.disjoint h)]
  simp [B, Finset.sum_filter, suffixSize]

open scoped Classical in
/-- Removing the displayed suffix cut leaves the next suffix on the pivot side and the recorded
detached block on the other side. This identifies a history cut with the live-state split. -/
theorem CayleyCutComparisonAux.historySuffix_split {n : ℕ} {G : SimpleGraph (Fin n)}
    {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x} {f : FirstCallHistory s}
    (hg : f.input.val = G.comap Subtype.val) (hv : f.Valid) (j : Fin s.q) :
    let S (i : Fin (s.q + 1)) :=
      V.filter (fun v => ∃ l : Fin (s.q + 1), i ≤ l ∧ v ∈ (s.blocks l).vertices)
    let e := s((f.blocks.detachedRoot j).val, (f.attachment j).val)
    let H := (G.induce (S j.castSucc : Set (Fin n))).spanningCoe.deleteEdges {e}
    (S j.castSucc).filter (fun v => H.Reachable x.val v) = S j.succ ∧
      S j.castSucc \ S j.succ = (s.blocks j.castSucc).vertices := by
  change CutSide G (suffixVertices s j.castSucc) x.val (historyCutEdge f j) =
    suffixVertices s j.succ ∧
      suffixVertices s j.castSucc \ suffixVertices s j.succ = (s.blocks j.castSucc).vertices
  exact ⟨suffix_after_cut hg hv j, Finset.ext fun _ => mem_detached_iff⟩

end

end BGW.Fragmentation
