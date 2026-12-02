/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxClock

/-!
# Components at the times recorded by a Cayley call
-/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux.Error
open SimpleGraph

noncomputable section

/-- The subgraph with the edges that are still present immediately before a clock time. -/
def before {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Sym2 (Fin n) → ℝ) (t : ℝ) :
    SimpleGraph (Fin n) := G.deleteEdges {e | τ e < t}

/-- A call occupies an induced subtree whose external edges fired by activation. -/
structure Region {n : ℕ} (G : SimpleGraph (Fin n)) (τ : Sym2 (Fin n) → ℝ)
    (V : Finset (Fin n)) (H : SimpleGraph V) (a : ℝ) : Prop where
  induced : H = G.comap Subtype.val
  boundary : ∀ {u v}, G.Adj u v → u ∈ V → v ∉ V → τ s(u, v) ≤ a
  internal : ∀ {u v}, G.Adj u v → u ∈ V → v ∈ V → a < τ s(u, v)

variable {n : ℕ} {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
  (h : FirstCallHistory s)

/-- The original edge recorded as the cut of a detached block. -/
def cut (j : Fin s.q) : Sym2 (Fin n) := s((h.blocks.detachedRoot j).val, (h.attachment j).val)

/-- The spanning copy of one input block tree. -/
def blockGraph (j : Fin (s.q + 1)) : SimpleGraph (Fin n) :=
  (h.blocks.trees j).val.spanningCoe

/-- The index of the block of a vertex in the call, or `0` for a vertex outside `V`. -/
def blockIndex (u : Fin n) : Fin (s.q + 1) :=
  open Classical in
  if hu : u ∈ V then ((s.cover u).mp hu).choose else 0

private theorem mem_block (u : Fin n) (hu : u ∈ V) :
    u ∈ (s.blocks (blockIndex (s := s) u)).vertices := by
  classical
  simpa only [blockIndex, dite_eq_left hu] using ((s.cover u).mp hu).choose_spec

/-- Membership in a block determines the index uniquely. -/
theorem index_eq {u : Fin n} {j : Fin (s.q + 1)} (hu : u ∈ (s.blocks j).vertices) :
    blockIndex (s := s) u = j := by
  have hm := mem_block (s := s) u ((s.cover u).mpr ⟨j, hu⟩)
  by_contra hn
  exact Finset.disjoint_left.mp (s.disjoint hn) hm hu

/-- A detached root belongs to the block removed at its cut. -/
theorem root_index (j : Fin s.q) : blockIndex (s := s) (h.blocks.detachedRoot j).val =
    j.castSucc := index_eq (h.blocks.detachedRoot j).property

/-- The retained endpoint belongs to a strictly later block. -/
theorem attachment_index_gt (hv : h.Valid) (j : Fin s.q) :
    j.castSucc < blockIndex (s := s) (h.attachment j).val := by
  obtain ⟨l, hl, hm⟩ := hv.2.1 j
  rw [index_eq hm]
  exact hl

/-- Distinct detachments use distinct original edges. -/
theorem cut_injective (hv : h.Valid) : Function.Injective (cut h) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with hh | hh
  · have he := congrArg (blockIndex (s := s)) hh.1
    rw [root_index, root_index] at he
    exact Fin.ext (congrArg (fun l : Fin (s.q + 1) => l.val) he)
  · have hi := congrArg (blockIndex (s := s)) hh.1
    have hj := congrArg (blockIndex (s := s)) hh.2
    rw [root_index] at hi hj
    exact ((attachment_index_gt h hv i).trans_eq hj).not_ge
      ((attachment_index_gt h hv j).trans_eq hi.symm).le |>.elim

/-- Block edges are exactly the ambient edges with both endpoints in the block. -/
theorem blockGraph_adj_iff {G : SimpleGraph (Fin n)} (hv : h.Valid)
    (hG : h.input.val = G.comap Subtype.val) (j : Fin (s.q + 1)) {u v : Fin n} :
    (blockGraph h j).Adj u v ↔
      G.Adj u v ∧ u ∈ (s.blocks j).vertices ∧ v ∈ (s.blocks j).vertices := by
  change ((h.blocks.trees j).val.map (Function.Embedding.subtype _)).Adj u v ↔ _
  rw [map_adj]
  constructor
  · rintro ⟨u', v', he, rfl, rfl⟩
    refine ⟨?_, u'.property, v'.property⟩
    apply (hG ▸ hv.1 j ⟨u'.val, (s.cover _).mpr ⟨j, u'.property⟩⟩
      ⟨v'.val, (s.cover _).mpr ⟨j, v'.property⟩⟩ u'.property v'.property).mp
    exact he
  · rintro ⟨he, hu, hv'⟩
    refine ⟨⟨u, hu⟩, ⟨v, hv'⟩, ?_, rfl, rfl⟩
    apply (hv.1 j ⟨u, (s.cover _).mpr ⟨j, hu⟩⟩
      ⟨v, (s.cover _).mpr ⟨j, hv'⟩⟩ hu hv').mpr
    exact hG.symm ▸ he

/-- Every recorded cut is an ambient input edge. -/
theorem cut_adj {G : SimpleGraph (Fin n)} (hv : h.Valid)
    (hG : h.input.val = G.comap Subtype.val) (j : Fin s.q) :
    G.Adj (h.blocks.detachedRoot j).val (h.attachment j).val := by
  have he := hv.2.2.1 j
  rw [hG] at he
  exact he

/-- An internal edge of the call lies in one block or is a recorded cut. -/
theorem classify_adj {G : SimpleGraph (Fin n)} (hv : h.Valid)
    (hG : h.input.val = G.comap Subtype.val) {u v : Fin n}
    (hu : u ∈ V) (hw : v ∈ V) (he : G.Adj u v) :
    (∃ j, (blockGraph h j).Adj u v) ∨ ∃ j, s(u, v) = cut h j := by
  have he' : h.input.val.Adj ⟨u, hu⟩ ⟨v, hw⟩ := hG.symm ▸ he
  rcases hv.2.2.2 _ _ he' with ⟨j, hj, hj', _⟩ | ⟨j, hj | hj⟩
  · exact Or.inl ⟨j, (blockGraph_adj_iff h hv hG j).mpr ⟨he, hj, hj'⟩⟩
  · exact Or.inr ⟨j, Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val hj.1,
      congrArg Subtype.val hj.2⟩)⟩
  · exact Or.inr ⟨j, Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val hj.2,
      congrArg Subtype.val hj.1⟩)⟩

private theorem cut_order {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid)
    (hG : h.input.val = G.comap Subtype.val) (hc : h.ClockedBy τ σ a)
    {i j : Fin s.q} (hij : i < j) : τ (cut h i) < τ (cut h j) := by
  have hh := (h.clockedBy_iff τ σ a).mp hc
  have hu := (s.cover _).mpr ⟨j.castSucc, (h.blocks.detachedRoot j).property⟩
  have hadj := cut_adj h hv hG j
  apply hh.2.2.1 i ⟨(h.blocks.detachedRoot j).val, hu⟩ (h.attachment j)
    (hG.symm ▸ hadj) ⟨j.castSucc, hij.le, (h.blocks.detachedRoot j).property⟩
  · obtain ⟨l, hl, hm⟩ := hv.2.1 j
    exact ⟨l, (show i.castSucc ≤ j.castSucc from hij.le).trans (show j.castSucc ≤ l from
      le_of_lt hl), hm⟩
  · exact fun he => hij.ne (cut_injective h hv he)

private theorem before_closed {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (j : Fin s.q) :
    ∀ {u v}, u ∈ V → j.castSucc ≤ blockIndex (s := s) u →
      (before G τ (τ (cut h j))).Adj u v →
      v ∈ V ∧ j.castSucc ≤ blockIndex (s := s) v := by
  intro u v hu hj he
  obtain ⟨heG, ht⟩ := deleteEdges_adj.mp he
  have hact : a < τ (cut h j) := ((h.clockedBy_iff τ σ a).mp hc).1 j
  have hvi : v ∈ V := by
    by_contra hn
    exact ht ((hr.boundary heG hu hn).trans_lt hact)
  refine ⟨hvi, ?_⟩
  rcases classify_adj h hv hr.induced hu hvi heG with ⟨l, hl⟩ | ⟨i, hi⟩
  · obtain ⟨_, h₁, h₂⟩ := (blockGraph_adj_iff h hv hr.induced l).mp hl
    rwa [index_eq h₁, ← index_eq h₂] at hj
  · have hji : j ≤ i := by
      by_contra! hlt
      exact ht (hi ▸ cut_order h hv hr.induced hc hlt)
    have hji' : j.castSucc ≤ i.castSucc := hji
    rcases Sym2.eq_iff.mp hi with ⟨_, h₂⟩ | ⟨_, h₂⟩
    · rw [h₂]
      exact hji'.trans (attachment_index_gt h hv i).le
    · rw [h₂, root_index]
      exact hji'

private theorem suffix_reach {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (j : Fin s.q) :
    ∀ u ∈ V, j.castSucc ≤ blockIndex (s := s) u →
      (before G τ (τ (cut h j))).Reachable u x.val := by
  let I := blockIndex (s := s)
  let H := before G τ (τ (cut h j))
  have hh := (h.clockedBy_iff τ σ a).mp hc
  have hstay {u v : Fin n} (hu : u ∈ V) (hw : v ∈ V)
      (hu' : j.castSucc ≤ I u) (hv' : j.castSucc ≤ I v) (he : G.Adj u v) :
      H.Adj u v := by
    refine deleteEdges_adj.mpr ⟨he, ?_⟩
    by_cases hEq : cut h j = s(u, v)
    · change ¬τ s(u, v) < τ (cut h j)
      rw [← hEq]
      exact lt_irrefl _
    · exact not_lt_of_ge ((hh.2.2.1 j ⟨u, hu⟩ ⟨v, hw⟩ (hr.induced.symm ▸ he)
        ⟨I u, hu', mem_block u hu⟩ ⟨I v, hv', mem_block v hw⟩ hEq).le)
  have hblock (l : Fin (s.q + 1)) (hjl : j.castSucc ≤ l) :
      ∀ {u v : Fin n}, u ∈ (s.blocks l).vertices → v ∈ (s.blocks l).vertices →
        H.Reachable u v := by
    intro u v hu hvm
    exact ((h.blocks.trees l).2.connected ⟨u, hu⟩ ⟨v, hvm⟩).map
      ⟨Subtype.val, fun {b c} he => by
        apply hstay ((s.cover _).mpr ⟨l, b.property⟩) ((s.cover _).mpr ⟨l, c.property⟩)
          (by simpa only [I, index_eq b.property] using hjl)
          (by simpa only [I, index_eq c.property] using hjl)
        exact (blockGraph_adj_iff h hv hr.induced l).mp
          ((map_adj (Function.Embedding.subtype _) _ _ _).mpr ⟨b, c, he, rfl, rfl⟩) |>.1⟩
  have go (m : ℕ) (l : Fin (s.q + 1)) (hm : s.q - l.val = m)
      (hjl : j.castSucc ≤ l) (u : Fin n) (hu : u ∈ (s.blocks l).vertices) :
      H.Reachable u x.val := by
    induction m using Nat.strongRecOn generalizing l u with
    | ind m ih =>
      refine Fin.lastCases (motive := fun l => s.q - l.val = m → j.castSucc ≤ l →
        u ∈ (s.blocks l).vertices → H.Reachable u x.val) ?_ ?_ l hm hjl hu
      · exact fun _ hl hu => hblock _ hl hu s.terminal_mem
      · intro i hm hl hu
        let l' := I (h.attachment i).val
        have hlt : i.castSucc < l' := attachment_index_gt h hv i
        have har := hl.trans hlt.le
        have he : H.Adj (h.blocks.detachedRoot i).val (h.attachment i).val :=
          hstay ((s.cover _).mpr ⟨i.castSucc, (h.blocks.detachedRoot i).property⟩)
            (h.attachment i).property (by simpa only [I, root_index] using hl) har
            (cut_adj h hv hr.induced i)
        exact (hblock _ hl hu (h.blocks.detachedRoot i).property).trans
          (he.reachable.trans (ih (s.q - l'.val) (by omega) l' rfl har _
            (mem_block _ (h.attachment i).property)))
  exact fun u hu hj => go _ (I u) rfl hj u (mem_block u hu)

/-- At a recorded cut, the surviving component is the suffix of unprocessed blocks. -/
theorem reachable_cut_iff {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (j : Fin s.q) (u : Fin n) :
    (before G τ (τ (cut h j))).Reachable (h.blocks.detachedRoot j).val u ↔
      u ∈ V ∧ j.castSucc ≤ blockIndex (s := s) u := by
  constructor
  · intro hn
    obtain ⟨w⟩ := hn
    have closed {a b : Fin n} (p : (before G τ (τ (cut h j))).Walk a b)
        (hp : a ∈ V ∧ j.castSucc ≤ blockIndex (s := s) a) :
        b ∈ V ∧ j.castSucc ≤ blockIndex (s := s) b := by
      induction p with
      | nil => exact hp
      | cons he _ ih => exact ih (before_closed h hv hr hc j hp.1 hp.2 he)
    exact closed w ⟨(s.cover _).mpr ⟨j.castSucc, (h.blocks.detachedRoot j).property⟩,
      (root_index h j).symm.le⟩
  · rintro ⟨hu, hj⟩
    exact (suffix_reach h hv hr hc j _ ((s.cover _).mpr
      ⟨j.castSucc, (h.blocks.detachedRoot j).property⟩) (root_index h j).symm.le).trans
      (suffix_reach h hv hr hc j u hu hj).symm

/-- A detached block has the same region invariant at its detachment time. -/
theorem child_region {G : SimpleGraph (Fin n)} {τ : Sym2 (Fin n) → ℝ}
    {σ : Fin n → ℝ} {a : ℝ} (hv : h.Valid) (hr : Region G τ V h.input.val a)
    (hc : h.ClockedBy τ σ a) (j : Fin s.q) :
    Region G τ (s.blocks j.castSucc).vertices (h.blocks.trees j.castSucc).val
      (τ (cut h j)) where
  induced := by
    ext u v
    exact (hv.1 j.castSucc ⟨u.val, (s.cover _).mpr ⟨_, u.property⟩⟩
      ⟨v.val, (s.cover _).mpr ⟨_, v.property⟩⟩ u.property v.property).trans
      (by rw [hr.induced]; rfl)
  boundary := by
    intro u v he hu hnv
    have hact : a < τ (cut h j) := ((h.clockedBy_iff τ σ a).mp hc).1 j
    have huu := (s.cover _).mpr ⟨j.castSucc, hu⟩
    by_cases hvi : v ∈ V
    · rcases classify_adj h hv hr.induced huu hvi he with ⟨l, hl⟩ | ⟨i, hi⟩
      · obtain ⟨_, h₁, h₂⟩ := (blockGraph_adj_iff h hv hr.induced l).mp hl
        have hEq := (index_eq h₁).symm.trans (index_eq hu)
        exact (hnv (hEq ▸ h₂)).elim
      · rw [hi]
        apply le_of_not_gt
        intro hlt
        have hji : j < i := by
          rcases lt_trichotomy j i with hj | rfl | hj
          · exact hj
          · exact (lt_irrefl _ hlt).elim
          · exact ((cut_order h hv hr.induced hc hj).asymm hlt).elim
        rcases Sym2.eq_iff.mp hi with ⟨h₁, _⟩ | ⟨h₁, _⟩
        · have e := (index_eq hu).symm.trans (congrArg (blockIndex (s := s)) h₁)
          exact hji.ne (Fin.castSucc_injective _ (e.trans (root_index h i)))
        · have e := (index_eq hu).symm.trans (congrArg (blockIndex (s := s)) h₁)
          exact ((attachment_index_gt h hv i).trans_eq e.symm).not_ge hji.le
    · exact (hr.boundary he huu hvi).trans hact.le
  internal := by
    intro u v he hu hvm
    have h₁ := (s.cover _).mpr ⟨j.castSucc, hu⟩
    have h₂ := (s.cover _).mpr ⟨j.castSucc, hvm⟩
    apply ((h.clockedBy_iff τ σ a).mp hc).2.2.1 j ⟨u, h₁⟩ ⟨v, h₂⟩
      (hr.induced.symm ▸ he) ⟨j.castSucc, le_rfl, hu⟩ ⟨j.castSucc, le_rfl, hvm⟩
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h₂⟩ | ⟨_, h₂⟩
    · exact (attachment_index_gt h hv j).ne (index_eq (h₂.symm ▸ hvm)).symm
    · exact (attachment_index_gt h hv j).ne (index_eq (h₂.symm ▸ hu)).symm

end

end BGW.Fragmentation.CayleyCutComparisonAux.Error
