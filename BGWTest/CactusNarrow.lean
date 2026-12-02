/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.Cactus

/-! Concrete checks of the simplified cactus and its contracted JS images. -/

open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType

private theorem emptyCactus (t : BGW.PlaneTree) (root : WhiteVertex t)
    (hroot : ∀ w : WhiteVertex t, w = root) :
    (∀ x y, ¬ (cactusGraph t).Adj x y) ∧
      (∀ x y, ¬ (contractedGraph (jsCollapseEven t)).Adj x y) := by
  have hc (x y : WhiteVertex t) : ¬ (cactusGraph t).Adj x y := by
    rw [hroot x, hroot y]
    exact (cactusGraph t).irrefl
  refine ⟨hc, ?_⟩
  intro x y
  obtain ⟨v, rfl⟩ := (cactusContractedEquiv t).surjective x
  obtain ⟨w, rfl⟩ := (cactusContractedEquiv t).surjective y
  exact fun h => hc v w ((cactusContractedIso t).map_adj_iff.1 h)

example :
    (∀ x y, ¬ (cactusGraph leaf).Adj x y) ∧ (∀ x y, ¬ (contractedGraph leaf).Adj x y) := by
  apply emptyCactus leaf ⟨⟨[], isVertex_nil _⟩, by decide⟩
  intro w
  have hw := (mem_vertices_iff leaf w.1.1).2 w.1.2
  change w.1.1 ∈ [[]] at hw
  exact Subtype.ext (Subtype.ext (List.mem_singleton.mp hw))

example : jsCollapseEven leaf = leaf := jsCollapseEven_leaf

example : jsVertexAddress leaf ⟨[], isVertex_nil _⟩ = [] := rfl

private def unary : BGW.PlaneTree := node [leaf]

private def unaryRoot : WhiteVertex unary := ⟨⟨[], isVertex_nil _⟩, by decide⟩

private def unaryBlack : BlackVertex unary := ⟨⟨[0], ⟨leaf, rfl⟩⟩, by decide⟩

example : blackCycle unary unaryBlack = [unaryRoot] := rfl

example :
    (unaryRoot, unaryRoot) ∈
      (blackCycle unary unaryBlack).zip ((blackCycle unary unaryBlack).rotate 1) := by
  change (unaryRoot, unaryRoot) ∈ [(unaryRoot, unaryRoot)]
  exact List.mem_singleton_self _

example :
    (∀ x y, ¬ (cactusGraph unary).Adj x y) ∧
      (∀ x y, ¬ (contractedGraph (jsCollapseEven unary)).Adj x y) := by
  apply emptyCactus unary unaryRoot
  intro w
  have hw := (mem_vertices_iff unary w.1.1).2 w.1.2
  change w.1.1 ∈ [[], [0]] at hw
  rcases List.mem_cons.mp hw with h | h
  · exact Subtype.ext (Subtype.ext h)
  · have he := w.2
    rw [List.mem_singleton.mp h] at he
    exact ((by decide : ¬ Even ([0] : List ℕ).length) he).elim

private def double : BGW.PlaneTree := node [node [leaf], leaf]

private def doubleRoot : WhiteVertex double := ⟨⟨[], isVertex_nil _⟩, by decide⟩

private def doubleChild : WhiteVertex double := ⟨⟨[0, 0], ⟨leaf, rfl⟩⟩, by decide⟩

private def doubleBlack : BlackVertex double := ⟨⟨[0], ⟨node [leaf], rfl⟩⟩, by decide⟩

private def doubleTerminal : BlackVertex double := ⟨⟨[1], ⟨leaf, rfl⟩⟩, by decide⟩

example : blackCycle double doubleTerminal = [doubleRoot] := rfl

example :
    (blackCycle double doubleBlack).zip ((blackCycle double doubleBlack).rotate 1) =
      [(doubleRoot, doubleChild), (doubleChild, doubleRoot)] := rfl

example : (cactusGraph double).Adj doubleRoot doubleChild ∧
    (contractedGraph (jsCollapseEven double)).Adj
      (cactusContractedEquiv double doubleRoot) (cactusContractedEquiv double doubleChild) ∧
    ¬ (cactusGraph double).Adj doubleRoot doubleRoot ∧
    ¬ (cactusGraph double).Adj doubleChild doubleChild := by
  have hne : doubleRoot.1.1 ≠ doubleChild.1.1 := by decide
  have h : (cactusGraph double).Adj doubleRoot doubleChild :=
    (cactusGraph_adj_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex double => w.1.1) he),
        Or.inl ⟨doubleBlack, by
          change (doubleRoot, doubleChild) ∈
            [(doubleRoot, doubleChild), (doubleChild, doubleRoot)]
          exact List.mem_cons_self⟩⟩
  exact ⟨h, (cactusContractedIso double).map_adj_iff.2 h,
    (cactusGraph double).irrefl, (cactusGraph double).irrefl⟩

example (v : WhiteVertex double) : v = doubleRoot ∨ v = doubleChild := by
  have hv := (mem_vertices_iff double v.1.1).2 v.1.2
  change v.1.1 ∈ [[], [0], [0, 0], [1]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h | h | h | h
  · exact Or.inl (Subtype.ext (Subtype.ext h))
  · have he := v.2
    rw [h] at he
    exact ((by decide : ¬ Even ([0] : List ℕ).length) he).elim
  · exact Or.inr (Subtype.ext (Subtype.ext h))
  · have he := v.2
    rw [h] at he
    exact ((by decide : ¬ Even ([1] : List ℕ).length) he).elim

private def branch : BGW.PlaneTree := node [node [leaf, leaf, leaf], leaf]

private def bp : WhiteVertex branch := ⟨⟨[], isVertex_nil _⟩, by decide⟩

private def ba : WhiteVertex branch := ⟨⟨[0, 0], ⟨leaf, rfl⟩⟩, by decide⟩

private def bb : WhiteVertex branch := ⟨⟨[0, 1], ⟨leaf, rfl⟩⟩, by decide⟩

private def bc : WhiteVertex branch := ⟨⟨[0, 2], ⟨leaf, rfl⟩⟩, by decide⟩

private def branchBlack : BlackVertex branch :=
  ⟨⟨[0], ⟨node [leaf, leaf, leaf], rfl⟩⟩, by decide⟩

private def branchTerminal : BlackVertex branch := ⟨⟨[1], ⟨leaf, rfl⟩⟩, by decide⟩

example : jsCollapseEven branch = node [leaf, leaf, leaf, node [leaf]] := rfl

example : (blackCycle branch branchBlack).length = 4 ∧
    blackCycle branch branchBlack = [bp, ba, bb, bc] ∧
    (blackCycle branch branchTerminal).length = 1 ∧
    blackCycle branch branchTerminal = [bp] :=
  ⟨length_blackCycle _ _, rfl, length_blackCycle _ _, rfl⟩

example : (blackCycle branch branchBlack)[0]'(by decide) = bp ∧
    (blackCycle branch branchBlack)[2]'(by decide) = bb :=
  ⟨blackCycle_get_zero branch branchBlack, blackCycle_get_succ branch branchBlack ⟨1, by decide⟩⟩

example : (jsWhiteChainPoint branch bp ⟨0, by decide⟩).val.1 = [] ∧
    (jsWhiteChainPoint branch bp ⟨1, by decide⟩).val.1 = [3] ∧
    (jsWhiteChainPoint branch bp ⟨2, by decide⟩).val.1 = [3, 0] ∧
    lastChildRel (jsCollapseEven branch) (jsWhiteChainPoint branch bp ⟨0, by decide⟩)
      (jsWhiteChainPoint branch bp ⟨1, by decide⟩) ∧
    lastChildRel (jsCollapseEven branch) (jsWhiteChainPoint branch bp ⟨1, by decide⟩)
      (jsWhiteChainPoint branch bp ⟨2, by decide⟩) :=
  ⟨congrArg (fun p => p.val.1) (jsWhiteChainPoint_castSucc branch bp ⟨0, by decide⟩), rfl,
    congrArg (fun p => p.val.1) (jsWhiteChainPoint_last branch bp),
    jsVertexEquiv_lastChildChain branch bp ⟨0, by decide⟩,
    jsVertexEquiv_lastChildChain branch bp ⟨1, by decide⟩⟩

example :
    cactusContractedEquiv branch bp =
        toContracted _ ⟨⟨[3, 0], ⟨leaf, rfl⟩⟩⟩ ∧
    cactusContractedEquiv branch ba =
        toContracted _ ⟨⟨[0], ⟨leaf, rfl⟩⟩⟩ ∧
    cactusContractedEquiv branch bb =
        toContracted _ ⟨⟨[1], ⟨leaf, rfl⟩⟩⟩ ∧
    cactusContractedEquiv branch bc =
        toContracted _ ⟨⟨[2], ⟨leaf, rfl⟩⟩⟩ :=
  ⟨(toContracted_jsVertexEquiv_white _ _).symm, (toContracted_jsVertexEquiv_white _ _).symm,
    (toContracted_jsVertexEquiv_white _ _).symm, (toContracted_jsVertexEquiv_white _ _).symm⟩

private def deep : BGW.PlaneTree := node [node [node [node [leaf, leaf], leaf]]]

private def dp : WhiteVertex deep := ⟨⟨[], isVertex_nil _⟩, by decide⟩

private def da : WhiteVertex deep :=
  ⟨⟨[0, 0], ⟨node [node [leaf, leaf], leaf], rfl⟩⟩, by decide⟩

private def dx : WhiteVertex deep := ⟨⟨[0, 0, 0, 0], ⟨leaf, rfl⟩⟩, by decide⟩

private def dy : WhiteVertex deep := ⟨⟨[0, 0, 0, 1], ⟨leaf, rfl⟩⟩, by decide⟩

private def deepTop : BlackVertex deep :=
  ⟨⟨[0], ⟨node [node [node [leaf, leaf], leaf]], rfl⟩⟩, by decide⟩

private def deepBranch : BlackVertex deep := ⟨⟨[0, 0, 0], ⟨node [leaf, leaf], rfl⟩⟩, by decide⟩

private def deepTerminal : BlackVertex deep := ⟨⟨[0, 0, 1], ⟨leaf, rfl⟩⟩, by decide⟩

example : deep.size = 7 ∧ blackCycle deep deepTop = [dp, da] ∧
    blackCycle deep deepBranch = [da, dx, dy] ∧ blackCycle deep deepTerminal = [da] ∧
    ¬ (cactusGraph deep).Adj da da :=
  ⟨rfl, rfl, rfl, rfl, (cactusGraph deep).irrefl⟩

example :
    (jsWhiteChainPoint deep da ⟨0, by decide⟩).val.1 = [0] ∧
    (jsWhiteChainPoint deep da ⟨1, by decide⟩).val.1 = [0] ++ [2] ∧
    (jsWhiteChainPoint deep da ⟨2, by decide⟩).val.1 = [0, 2, 0] ∧
    lastChildRel (jsCollapseEven deep) (jsWhiteChainPoint deep da ⟨0, by decide⟩)
      (jsWhiteChainPoint deep da ⟨1, by decide⟩) ∧
    lastChildRel (jsCollapseEven deep) (jsWhiteChainPoint deep da ⟨1, by decide⟩)
      (jsWhiteChainPoint deep da ⟨2, by decide⟩) :=
  ⟨rfl, rfl, rfl, jsVertexEquiv_lastChildChain deep da ⟨0, by decide⟩,
    jsVertexEquiv_lastChildChain deep da ⟨1, by decide⟩⟩

example :
    (contractedLoopPointEquivLeaf (jsCollapseEven deep)
      (toContracted _ (jsWhiteChainPoint deep da ⟨0, by decide⟩))).1.1 = [0, 2, 0] := by
  rw [toContracted_jsWhiteChainPoint]
  change (contractedLoopPointEquivLeaf _ ((contractedLoopPointEquivLeaf _).symm
    (jsWhiteLeafEquiv deep da))).1.1 = _
  rw [Equiv.apply_symm_apply]
  rfl

example :
    leafToContracted _ (contractedLoopPointEquivLeaf _
      (cactusContractedEquiv deep da)) = cactusContractedEquiv deep da :=
  leafToContracted_contractedLoopPointEquivLeaf _ _

example (t : BGW.PlaneTree) (x y : WhiteVertex t) :
    (contractedGraph (jsCollapseEven t)).Adj (cactusContractedIso t x)
      (cactusContractedIso t y) ↔ x ≠ y ∧
      ((∃ b : BlackVertex t, (x, y) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)) ∨
        ∃ b : BlackVertex t, (y, x) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)) :=
  (cactusContractedIso t).map_adj_iff.trans (cactusGraph_adj_iff t x y)

private theorem exists_bounded_successor (n : ℕ) (P : ℕ → Prop) :
    (∃ i, i + 1 < n ∧ P i) ↔ ∃ i : Fin n, i.val + 1 < n ∧ P i.val := by
  constructor
  · rintro ⟨i, hi, hP⟩
    exact ⟨⟨i, Nat.lt_trans (Nat.lt_succ_self i) hi⟩, hi, hP⟩
  · rintro ⟨i, hi, hP⟩
    exact ⟨i.val, hi, hP⟩

private theorem contractedAdj_iff_addresses (t : BGW.PlaneTree) (x y : WhiteVertex t) :
    (contractedGraph (jsCollapseEven t)).Adj (cactusContractedIso t x)
      (cactusContractedIso t y) ↔ x ≠ y ∧
      (cactusAddressRel t x y ∨ cactusAddressRel t y x) :=
  (cactusContractedIso t).map_adj_iff.trans (cactusGraph_adj_address_iff t x y)

private theorem branchBlacks (v : BlackVertex branch) :
    v = branchBlack ∨ v = branchTerminal := by
  have hv := (mem_vertices_iff branch v.1.1).2 v.1.2
  change v.1.1 ∈ [[], [0], [0, 0], [0, 1], [0, 2], [1]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5
  · have hp := v.2
    rw [h0] at hp
    exact ((by decide : ¬ Odd ([] : List ℕ).length) hp).elim
  · exact Or.inl (Subtype.ext (Subtype.ext h1))
  · have hp := v.2
    rw [h2] at hp
    exact ((by decide : ¬ Odd ([0, 0] : List ℕ).length) hp).elim
  · have hp := v.2
    rw [h3] at hp
    exact ((by decide : ¬ Odd ([0, 1] : List ℕ).length) hp).elim
  · have hp := v.2
    rw [h4] at hp
    exact ((by decide : ¬ Odd ([0, 2] : List ℕ).length) hp).elim
  · exact Or.inr (Subtype.ext (Subtype.ext h5))

example (v : WhiteVertex branch) :
    v = bp ∨ v = ba ∨ v = bb ∨ v = bc := by
  have hv := (mem_vertices_iff branch v.1.1).2 v.1.2
  change v.1.1 ∈ [[], [0], [0, 0], [0, 1], [0, 2], [1]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5
  · exact Or.inl (Subtype.ext (Subtype.ext h0))
  · have hp := v.2
    rw [h1] at hp
    exact ((by decide : ¬ Even ([0] : List ℕ).length) hp).elim
  · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext h2)))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (Subtype.ext h3))))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Subtype.ext h4))))
  · have hp := v.2
    rw [h5] at hp
    exact ((by decide : ¬ Even ([1] : List ℕ).length) hp).elim

private theorem branchExistsBlack (P : BlackVertex branch → Prop) :
    (∃ b, P b) ↔ P branchBlack ∨ P branchTerminal := by
  constructor
  · rintro ⟨b, hb⟩
    rcases branchBlacks b with rfl | rfl
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (h | h)
    · exact ⟨branchBlack, h⟩
    · exact ⟨branchTerminal, h⟩

example : (cactusGraph branch).Adj bp ba ∧
    (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch bp) (cactusContractedEquiv branch ba) := by
  have hne : bp.1.1 ≠ ba.1.1 := by decide
  have h : (cactusGraph branch).Adj bp ba :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex branch => w.1.1) he),
        Or.inl (Or.inl ⟨branchBlack, rfl, rfl, by decide⟩)⟩
  exact ⟨h, (cactusContractedIso branch).map_adj_iff.2 h⟩

example : (cactusGraph branch).Adj ba bb ∧
    (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch ba) (cactusContractedEquiv branch bb) := by
  have hne : ba.1.1 ≠ bb.1.1 := by decide
  have h : (cactusGraph branch).Adj ba bb :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex branch => w.1.1) he),
        Or.inl (Or.inr (Or.inl ⟨branchBlack, 0, by decide, rfl, rfl⟩))⟩
  exact ⟨h, (cactusContractedIso branch).map_adj_iff.2 h⟩

example : (cactusGraph branch).Adj bb bc ∧
    (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch bb) (cactusContractedEquiv branch bc) := by
  have hne : bb.1.1 ≠ bc.1.1 := by decide
  have h : (cactusGraph branch).Adj bb bc :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex branch => w.1.1) he),
        Or.inl (Or.inr (Or.inl ⟨branchBlack, 1, by decide, rfl, rfl⟩))⟩
  exact ⟨h, (cactusContractedIso branch).map_adj_iff.2 h⟩

example : (cactusGraph branch).Adj bc bp ∧
    (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch bc) (cactusContractedEquiv branch bp) := by
  have hne : bc.1.1 ≠ bp.1.1 := by decide
  have h : (cactusGraph branch).Adj bc bp :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex branch => w.1.1) he),
        Or.inl (Or.inr (Or.inr ⟨branchBlack, by decide, rfl, rfl⟩))⟩
  exact ⟨h, (cactusContractedIso branch).map_adj_iff.2 h⟩

example : ¬ (cactusGraph branch).Adj ba bc ∧
    ¬ (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch ba) (cactusContractedEquiv branch bc) := by
  have h : ¬ (cactusAddressRel branch ba bc ∨ cactusAddressRel branch bc ba) := by
    simp only [cactusAddressRel, branchExistsBlack, exists_bounded_successor]
    decide
  exact ⟨fun ha => h ((cactusGraph_adj_address_iff _ _ _).1 ha).2,
    fun ha => h ((contractedAdj_iff_addresses branch ba bc).1 ha).2⟩

example : ¬ (cactusGraph branch).Adj bb bp ∧
    ¬ (contractedGraph (jsCollapseEven branch)).Adj
      (cactusContractedEquiv branch bb) (cactusContractedEquiv branch bp) := by
  have h : ¬ (cactusAddressRel branch bb bp ∨ cactusAddressRel branch bp bb) := by
    simp only [cactusAddressRel, branchExistsBlack, exists_bounded_successor]
    decide
  exact ⟨fun ha => h ((cactusGraph_adj_address_iff _ _ _).1 ha).2,
    fun ha => h ((contractedAdj_iff_addresses branch bb bp).1 ha).2⟩

private theorem deepBlacks (v : BlackVertex deep) :
    v = deepTop ∨ v = deepBranch ∨ v = deepTerminal := by
  have hv := (mem_vertices_iff deep v.1.1).2 v.1.2
  change v.1.1 ∈ [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · have hp := v.2
    rw [h0] at hp
    exact ((by decide : ¬ Odd ([] : List ℕ).length) hp).elim
  · exact Or.inl (Subtype.ext (Subtype.ext h1))
  · have hp := v.2
    rw [h2] at hp
    exact ((by decide : ¬ Odd ([0, 0] : List ℕ).length) hp).elim
  · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext h3)))
  · have hp := v.2
    rw [h4] at hp
    exact ((by decide : ¬ Odd ([0, 0, 0, 0] : List ℕ).length) hp).elim
  · have hp := v.2
    rw [h5] at hp
    exact ((by decide : ¬ Odd ([0, 0, 0, 1] : List ℕ).length) hp).elim
  · exact Or.inr (Or.inr (Subtype.ext (Subtype.ext h6)))

example (v : WhiteVertex deep) :
    v = dp ∨ v = da ∨ v = dx ∨ v = dy := by
  have hv := (mem_vertices_iff deep v.1.1).2 v.1.2
  change v.1.1 ∈ [[], [0], [0, 0], [0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1]] at hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h0 | h1 | h2 | h3 | h4 | h5 | h6
  · exact Or.inl (Subtype.ext (Subtype.ext h0))
  · have hp := v.2
    rw [h1] at hp
    exact ((by decide : ¬ Even ([0] : List ℕ).length) hp).elim
  · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext h2)))
  · have hp := v.2
    rw [h3] at hp
    exact ((by decide : ¬ Even ([0, 0, 0] : List ℕ).length) hp).elim
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (Subtype.ext h4))))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (Subtype.ext h5))))
  · have hp := v.2
    rw [h6] at hp
    exact ((by decide : ¬ Even ([0, 0, 1] : List ℕ).length) hp).elim

private theorem deepExistsBlack (P : BlackVertex deep → Prop) :
    (∃ b, P b) ↔ P deepTop ∨ P deepBranch ∨ P deepTerminal := by
  constructor
  · rintro ⟨b, hb⟩
    rcases deepBlacks b with rfl | rfl | rfl
    · exact Or.inl hb
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hb)
  · rintro (h | h | h)
    · exact ⟨deepTop, h⟩
    · exact ⟨deepBranch, h⟩
    · exact ⟨deepTerminal, h⟩

example : (cactusGraph deep).Adj dp da ∧
    (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep dp) (cactusContractedEquiv deep da) := by
  have hne : dp.1.1 ≠ da.1.1 := by decide
  have h : (cactusGraph deep).Adj dp da :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex deep => w.1.1) he),
        Or.inl (Or.inl ⟨deepTop, rfl, rfl, by decide⟩)⟩
  exact ⟨h, (cactusContractedIso deep).map_adj_iff.2 h⟩

example : (cactusGraph deep).Adj da dx ∧
    (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep da) (cactusContractedEquiv deep dx) := by
  have hne : da.1.1 ≠ dx.1.1 := by decide
  have h : (cactusGraph deep).Adj da dx :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex deep => w.1.1) he),
        Or.inl (Or.inl ⟨deepBranch, rfl, rfl, by decide⟩)⟩
  exact ⟨h, (cactusContractedIso deep).map_adj_iff.2 h⟩

example : (cactusGraph deep).Adj dx dy ∧
    (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep dx) (cactusContractedEquiv deep dy) := by
  have hne : dx.1.1 ≠ dy.1.1 := by decide
  have h : (cactusGraph deep).Adj dx dy :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex deep => w.1.1) he),
        Or.inl (Or.inr (Or.inl ⟨deepBranch, 0, by decide, rfl, rfl⟩))⟩
  exact ⟨h, (cactusContractedIso deep).map_adj_iff.2 h⟩

example : (cactusGraph deep).Adj dy da ∧
    (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep dy) (cactusContractedEquiv deep da) := by
  have hne : dy.1.1 ≠ da.1.1 := by decide
  have h : (cactusGraph deep).Adj dy da :=
    (cactusGraph_adj_address_iff _ _ _).2
      ⟨fun he => hne (congrArg (fun w : WhiteVertex deep => w.1.1) he),
        Or.inl (Or.inr (Or.inr ⟨deepBranch, by decide, rfl, rfl⟩))⟩
  exact ⟨h, (cactusContractedIso deep).map_adj_iff.2 h⟩

example : ¬ (cactusGraph deep).Adj dp dx ∧
    ¬ (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep dp) (cactusContractedEquiv deep dx) := by
  have h : ¬ (cactusAddressRel deep dp dx ∨ cactusAddressRel deep dx dp) := by
    simp only [cactusAddressRel, deepExistsBlack, exists_bounded_successor]
    repeat' apply not_or_intro
    all_goals decide
  exact ⟨fun ha => h ((cactusGraph_adj_address_iff _ _ _).1 ha).2,
    fun ha => h ((contractedAdj_iff_addresses deep dp dx).1 ha).2⟩

example : ¬ (cactusGraph deep).Adj dp dy ∧
    ¬ (contractedGraph (jsCollapseEven deep)).Adj
      (cactusContractedEquiv deep dp) (cactusContractedEquiv deep dy) := by
  have h : ¬ (cactusAddressRel deep dp dy ∨ cactusAddressRel deep dy dp) := by
    simp only [cactusAddressRel, deepExistsBlack, exists_bounded_successor]
    repeat' apply not_or_intro
    all_goals decide
  exact ⟨fun ha => h ((cactusGraph_adj_address_iff _ _ _).1 ha).2,
    fun ha => h ((contractedAdj_iff_addresses deep dp dy).1 ha).2⟩
