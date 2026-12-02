/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxErrorCode
public import BGW.Fragmentation.CayleyCutComparisonAuxErrorClock

/-!
# Edge codes for a chain of transformed blocks
-/

@[expose] public section

namespace BGW.Fragmentation.CayleyCutComparisonAux.Error
open SimpleGraph
open scoped symmDiff

noncomputable section

variable {n : ℕ} {V : Finset (Fin n)} {x : V} {s : OrderedBlockShape V x}
  (h : FirstCallHistory s)

/-- Original input edges on the specified vertex block. -/
abbrev onBlock {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) :
    SimpleGraph (Fin n) := (G.comap (fun b : B => b.val)).spanningCoe

/-- Restricting to a block preserves exactly the edges between its vertices. -/
theorem onBlock_adj {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) {u v : Fin n} :
    (onBlock G B).Adj u v ↔ G.Adj u v ∧ u ∈ B ∧ v ∈ B := by
  change ((G.comap _).map (Function.Embedding.subtype (· ∈ B))).Adj u v ↔ _
  rw [map_adj]
  exact ⟨fun ⟨a, b, he, ha, hb⟩ => ⟨ha ▸ hb ▸ he, ha ▸ a.property, hb ▸ b.property⟩,
    fun ⟨he, hu, hv⟩ => ⟨⟨u, hu⟩, ⟨v, hv⟩, he, rfl, rfl⟩⟩

/-- A recorded block tree contains all the ambient edges on its vertices. -/
theorem blockGraph_eq_onBlock {G : SimpleGraph (Fin n)} (hv : h.Valid)
    (hi : h.input.val = G.comap Subtype.val) (j : Fin (s.q + 1)) :
    blockGraph h j = onBlock G (s.blocks j).vertices := by
  ext u v
  exact (blockGraph_adj_iff h hv hi j).trans (onBlock_adj G _).symm

/-- Labels of the links from block zero to block `l`. -/
def earlierLinks (l : Fin (s.q + 1)) : Finset (Sym2 (Fin n)) :=
  open Classical in
  (Finset.univ.filter fun j : Fin s.q => j.castSucc < l).image (cut h)

/-- A link belongs to the root-to-block chain exactly when it precedes the block. -/
theorem mem_prefix (hv : h.Valid) (j : Fin s.q) (l : Fin (s.q + 1)) :
    cut h j ∈ earlierLinks h l ↔ j.castSucc < l := by
  classical
  simp only [earlierLinks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi, he⟩ => cut_injective h hv he ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩

private theorem prefix_step (hv : h.Valid) (j : Fin s.q) :
    earlierLinks h j.castSucc ∆ earlierLinks h j.succ = {cut h j} := by
  classical
  ext e
  have hcase : e ∈ Set.range (cut h) ∨ e ∉ Set.range (cut h) := em _
  rcases hcase with ⟨i, rfl⟩ | he
  · simp only [Finset.mem_symmDiff, mem_prefix h hv, Finset.mem_singleton,
      (cut_injective h hv).eq_iff]
    change (i.val < j.val ∧ ¬i.val < j.val + 1 ∨
      i.val < j.val + 1 ∧ ¬i.val < j.val) ↔ i = j
    rw [← Fin.val_inj]
    omega
  · have hn (l : Fin (s.q + 1)) : e ∉ earlierLinks h l := by
      exact fun he' => let ⟨i, _, hi⟩ := Finset.mem_image.mp he'; he ⟨i, hi⟩
    simp only [Finset.mem_symmDiff, hn, not_false_eq_true, false_and, or_self,
      Finset.mem_singleton, false_iff]
    exact fun he' => he ⟨j, he'.symm⟩

/-- The endpoints of a recorded cut lie in different blocks. -/
theorem cut_not_internal {G : SimpleGraph (Fin n)} (hv : h.Valid) (j : Fin s.q)
    (l : Fin (s.q + 1)) : cut h j ∉ (onBlock G (s.blocks l).vertices).edgeSet := by
  intro he
  obtain ⟨_, hu, hw⟩ := (onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp he)
  have heq := (root_index h j).symm.trans (index_eq hu)
  exact (attachment_index_gt h hv j).ne ((index_eq hw).trans heq.symm).symm

/-- The preceding chain links use labels outside every block tree. -/
theorem prefix_not_internal {G : SimpleGraph (Fin n)} (hv : h.Valid)
    {e : Sym2 (Fin n)} {l m : Fin (s.q + 1)}
    (he : e ∈ (onBlock G (s.blocks m).vertices).edgeSet) : e ∉ earlierLinks h l := by
  classical
  intro hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact cut_not_internal h hv j m he

private theorem internal_unique {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    {j l : Fin (s.q + 1)} (hj : e ∈ (onBlock G (s.blocks j).vertices).edgeSet)
    (hl : e ∈ (onBlock G (s.blocks l).vertices).edgeSet) : j = l := by
  induction e using Sym2.ind with
  | h u v =>
    exact (index_eq ((onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp hj)).2.1).symm.trans
      (index_eq ((onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp hl)).2.1)

/-- Join the transformed block roots along the chain of recorded cuts. -/
def chain (output : Fin (s.q + 1) → RawRootedOutput n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b =>
    (∃ j, (output j).graph.Adj a b) ∨
    ∃ j : Fin s.q, a = (output j.castSucc).root ∧ b = (output j.succ).root

section Assembly

variable {G : SimpleGraph (Fin n)} (output : Fin (s.q + 1) → RawRootedOutput n)
  (C : ∀ l, RootCode (output l).graph (onBlock G (s.blocks l).vertices) (output l).root)
  (hr : ∀ l, (output l).root ∈ (s.blocks l).vertices)
  (hs : ∀ l a b, (output l).graph.Adj a b →
    a ∈ (s.blocks l).vertices ∧ b ∈ (s.blocks l).vertices)

private def chainCode (u : Fin n) : Finset (Sym2 (Fin n)) :=
  if u ∈ V then earlierLinks h (blockIndex (s := s) u) ∆ (C (blockIndex (s := s) u)).code u else ∅

private theorem chainCode_at {u : Fin n} {l : Fin (s.q + 1)}
    (hu : u ∈ (s.blocks l).vertices) :
    chainCode h output C u = earlierLinks h l ∆ (C l).code u := by
  rw [chainCode, ite_eq_left ((s.cover _).mpr ⟨l, hu⟩), index_eq hu]

include hs in
private theorem chainCode_internal {a b : Fin n} {l : Fin (s.q + 1)}
    (he : (output l).graph.Adj a b) :
    chainCode h output C a ∆ chainCode h output C b = (C l).code a ∆ (C l).code b := by
  obtain ⟨ha, hb⟩ := hs l a b he
  rw [chainCode_at h output C ha, chainCode_at h output C hb,
    symmDiff_symmDiff_symmDiff_comm, symmDiff_self]
  exact bot_symmDiff _

include hr in
private theorem chainCode_cut (hv : h.Valid) (j : Fin s.q) :
    chainCode h output C (output j.castSucc).root ∆
      chainCode h output C (output j.succ).root = {cut h j} := by
  rw [chainCode_at h output C (hr _), chainCode_at h output C (hr _),
    (C j.castSucc).root, (C j.succ).root]
  change earlierLinks h j.castSucc ∆ ⊥ ∆ (earlierLinks h j.succ ∆ ⊥) = _
  rw [symmDiff_bot, symmDiff_bot, prefix_step h hv]

include hr hs in
private theorem chain_flip (hv : h.Valid) {a b : Fin n} {e : Sym2 (Fin n)}
    (he : (chain output).Adj a b) (hm : e ∈ chainCode h output C a ∆ chainCode h output C b) :
    (∃ l, (output l).graph.Adj a b ∧ e ∈ (C l).code a ∆ (C l).code b) ∨
      ∃ j : Fin s.q, e = cut h j ∧ s(a, b) = s((output j.castSucc).root, (output j.succ).root) := by
  rcases (fromRel_adj _ _ _).mp he with
    ⟨_, (⟨l, hl⟩ | ⟨j, rfl, rfl⟩) | (⟨l, hl⟩ | ⟨j, rfl, rfl⟩)⟩
  · exact Or.inl ⟨l, hl, chainCode_internal h output C hs hl ▸ hm⟩
  · exact Or.inr ⟨j, Finset.mem_singleton.mp (chainCode_cut h output C hr hv j ▸ hm), rfl⟩
  · exact Or.inl ⟨l, hl.symm, chainCode_internal h output C hs hl.symm ▸ hm⟩
  · rw [symmDiff_comm, chainCode_cut h output C hr hv] at hm
    exact Or.inr ⟨j, Finset.mem_singleton.mp hm, Sym2.eq_swap⟩

private theorem support_of_flip {l : Fin (s.q + 1)} {a b : Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ (C l).code a ∆ (C l).code b) : e ∈ (onBlock G (s.blocks l).vertices).edgeSet := by
  rcases Finset.mem_symmDiff.mp he with he | he
  · exact (C l).support a e he.1
  · exact (C l).support b e he.1

include C hr hs in
/-- The code of a vertex is its block's code plus the preceding chain links. -/
@[no_expose] def assembleCode (hv : h.Valid) (hi : h.input.val = G.comap Subtype.val) :
    RootCode (chain output) (onBlock G V) (output 0).root where
  code := chainCode h output C
  root := by
    rw [chainCode_at h output C (hr 0), (C 0).root]
    have he : earlierLinks h 0 = ∅ := by
      classical
      simp [earlierLinks]
    rw [he]
    exact symmDiff_self _
  support a e he := by
    classical
    unfold chainCode at he
    split at he
    · rcases Finset.mem_symmDiff.mp he with hp | hb
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp.1
        exact (mem_edgeSet (G := _)).mpr ((onBlock_adj G V).mpr ⟨cut_adj h hv hi j,
          (s.cover _).mpr ⟨j.castSucc, (h.blocks.detachedRoot j).property⟩,
          (h.attachment j).property⟩)
      · have hb' := (C _).support a e hb.1
        induction e using Sym2.ind with
        | h u v =>
          obtain ⟨he, hu, hw⟩ := (onBlock_adj G _).mp ((mem_edgeSet (G := _)).mp hb')
          exact (mem_edgeSet (G := _)).mpr ((onBlock_adj G _).mpr ⟨he, (s.cover _).mpr ⟨_, hu⟩,
            (s.cover _).mpr ⟨_, hw⟩⟩)
    · simp at he
  step {a b} he := by
    rcases (fromRel_adj _ _ _).mp he with
      ⟨_, (⟨l, hl⟩ | ⟨j, rfl, rfl⟩) | (⟨l, hl⟩ | ⟨j, rfl, rfl⟩)⟩
    · rw [chainCode_internal h output C hs hl]
      exact (C l).step hl
    · exact ⟨_, chainCode_cut h output C hr hv j⟩
    · rw [chainCode_internal h output C hs hl.symm]
      exact (C l).step hl.symm
    · rw [symmDiff_comm]
      exact ⟨_, chainCode_cut h output C hr hv j⟩
  unique hab hcd he hf := by
    rcases chain_flip h output C hr hs hv hab he with ⟨j, hj, hje⟩ | ⟨j, hje, hjEdge⟩
    · rcases chain_flip h output C hr hs hv hcd hf with ⟨l, hl, hle⟩ | ⟨l, hle, _⟩
      · have hh := internal_unique (s := s) (support_of_flip output C hje)
          (support_of_flip output C hle)
        subst l
        exact (C j).unique hj hl hje hle
      · rw [hle] at hje
        exact (cut_not_internal h hv l j (support_of_flip output C hje)).elim
    · rcases chain_flip h output C hr hs hv hcd hf with ⟨l, _, hle⟩ | ⟨l, hle, hlEdge⟩
      · rw [hje] at hle
        exact (cut_not_internal h hv j l (support_of_flip output C hle)).elim
      · have heq : j = l := cut_injective h hv (hje.symm.trans hle)
        subst l
        exact hjEdge.trans hlEdge.symm

/-- On a block, the assembled code combines the chain links and the block code. -/
theorem assembleCode_at (hv : h.Valid) (hi : h.input.val = G.comap Subtype.val)
    {u : Fin n} {l : Fin (s.q + 1)} (hu : u ∈ (s.blocks l).vertices) :
    (assembleCode h output C hr hs hv hi).code u = earlierLinks h l ∆ (C l).code u :=
  chainCode_at h output C hu

end Assembly

end

end BGW.Fragmentation.CayleyCutComparisonAux.Error
