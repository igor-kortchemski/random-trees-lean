/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.RemyLoopGlu
import BGW.StableTrees.MarchalLaw
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Finite Rémy–Glu coupling checks through the first three sizes. -/

namespace BGWTest.RemyGluNarrow

open BGW BGW.Looptrees BGW.RandomGrowth BGW.StableTrees.Marchal
open scoped Classical ENNReal

private abbrev seed : LTree 1 where
  m := 2
  G := ⊤
  tree := by
    rw [← SimpleGraph.pathGraph_two_eq_top]
    exact SimpleGraph.isTree_pathGraph_add_one 1
  labels := Function.Embedding.refl _
  leaf v := by
    fin_cases v <;>
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl]
  branch v hv := by
    fin_cases v <;>
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] at hv ⊢

private theorem start_eq : startState = ⟦seed⟧ := rfl

private def seedEdge : seed.G.edgeSet :=
  ⟨s(0, 1), by change (0 : Fin 2) ≠ 1; decide⟩

private noncomputable def sizeTwo : LTree 2 := graft seed (.inl seedEdge)

private abbrev leaf := PlaneTree.leaf
private abbrev two := PlaneTree.node [leaf]
private abbrev triangle := PlaneTree.node [leaf, leaf]
private abbrev chain := PlaneTree.node [two]

private def seedCorner : PlaneCorner leaf := ⟨⟨[], PlaneTree.isVertex_nil _⟩, 0⟩

private def rootFirst : PlaneCorner two := ⟨⟨[], PlaneTree.isVertex_nil _⟩, 0⟩
private def rootLast : PlaneCorner two := ⟨⟨[], PlaneTree.isVertex_nil _⟩, 1⟩
private def childCorner : PlaneCorner two := ⟨⟨[0], ⟨leaf, rfl⟩⟩, 0⟩

private theorem growSeed : planeGraft leaf seedCorner = two := rfl
private theorem growFirst : planeGraft two rootFirst = triangle := rfl
private theorem growLast : planeGraft two rootLast = triangle := rfl
private theorem growChild : planeGraft two childCorner = chain := rfl

example : remyProjection seed 0 = seed.labels 0 :=
  remyProjection_eq_labels_zero seed 0 rfl

example : Nat.card (RemyGluPoint seed) = 1 := card_remyGluPoint seed

private theorem seedGraph : remyGluGraph seed = ⊥ := by
  have hc : Nat.card (RemyGluPoint seed) = 1 := card_remyGluPoint seed
  let : Fintype (RemyGluPoint seed) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hc
  have : Subsingleton (RemyGluPoint seed) := Fintype.card_le_one_iff_subsingleton.mp hc.le
  ext a b
  rw [Subsingleton.elim a b]
  simp

example : Fintype.card (PlaneCorner leaf) = 1 := by rw [card_planeCorner]; rfl
example : planeCornerEnds leaf seedCorner = s([], []) := rfl
example : ∃ φ ψ, IsRemyLoopIso seed leaf φ ψ := isRemyLoopIso_one seed

private noncomputable def pointClass : GraphIsoClass :=
  graphIsoClass (⊥ : SimpleGraph (Fin 1))

private noncomputable def edgeClass : GraphIsoClass :=
  graphIsoClass (⊤ : SimpleGraph (Fin 2))

private noncomputable def triangleClass : GraphIsoClass :=
  graphIsoClass (⊤ : SimpleGraph (Fin 3))

private noncomputable def pathClass : GraphIsoClass :=
  graphIsoClass (SimpleGraph.pathGraph 3)

private theorem seedClass : remyGluClass startState = pointClass := by
  rw [start_eq, remyGluClass_mk, seedGraph, pointClass, graphIsoClass_eq_iff]
  let : Fintype (RemyGluPoint seed) := Fintype.ofFinite _
  have hc : Nat.card (RemyGluPoint seed) = 1 := card_remyGluPoint seed
  rw [Nat.card_eq_fintype_card] at hc
  have he : Fintype.card (RemyGluPoint seed) = Fintype.card (Fin 1) := by
    rw [hc, Fintype.card_fin]
  exact ⟨⟨Fintype.equivOfCardEq he, by simp⟩⟩

private theorem plantedSeed : plantedLoopClass leaf = pointClass := by
  obtain ⟨φ, ψ, h⟩ := isRemyLoopIso_one seed
  rw [h.plantedLoopClass_eq, ← start_eq, seedClass]

private theorem seedCorner_unique (c : PlaneCorner leaf) : c = seedCorner := by
  have hc : Fintype.card (PlaneCorner leaf) = 1 := by rw [card_planeCorner]; rfl
  exact (Fintype.card_le_one_iff_subsingleton.mp hc.le).allEq _ _

private theorem seedMatchTwo : ∃ φ ψ, IsRemyLoopIso sizeTwo two φ ψ := by
  obtain ⟨φ, ψ, h⟩ := isRemyLoopIso_one seed
  have hg := h.graft seedEdge
  rw [seedCorner_unique (ψ seedEdge), growSeed] at hg
  obtain ⟨φ', ψ', h', _⟩ := hg
  exact ⟨φ', ψ', h'⟩

private theorem earlierProjection :
    remyProjection sizeTwo 0 = edgeOld (seed.labels 0) := by
  have h := remyProjection_graft_castSucc seed seedEdge (0 : Fin 1)
  rw [remyProjection_eq_labels_zero seed 0 rfl] at h
  have hi : (0 : Fin 2) = (0 : Fin 1).castSucc := by decide
  exact (congrArg (remyProjection sizeTwo) hi).trans h

private theorem lastProjection : remyProjection sizeTwo 1 = edgeMidpoint seed.m :=
  remyProjection_graft_last seed seedEdge

private noncomputable def leftEdge : sizeTwo.G.edgeSet :=
  ⟨s(edgeOld 0, edgeMidpoint 2), (graftGraph_inl_adj_old_mid seed.G seedEdge 0).mpr
    (Sym2.mem_mk_left (0 : Fin 2) 1)⟩

private noncomputable def rightEdge : sizeTwo.G.edgeSet :=
  ⟨s(edgeMidpoint 2, edgeOld 1), (graftGraph_inl_adj_mid_old seed.G seedEdge 1).mpr
    (Sym2.mem_mk_right (0 : Fin 2) 1)⟩

private noncomputable def loopEdge : sizeTwo.G.edgeSet :=
  ⟨s(edgeMidpoint 2, edgeNewLeaf 2), graftGraph_inl_adj_mid_new seed.G seedEdge⟩

private noncomputable def oldPoint : RemyGluPoint sizeTwo := toRemyGlu sizeTwo (edgeOld 0)
private noncomputable def midPoint : RemyGluPoint sizeTwo := toRemyGlu sizeTwo (edgeMidpoint 2)

private theorem old_ne_mid : oldPoint ≠ midPoint := by
  intro h
  rcases (toRemyGlu_eq_iff_star sizeTwo (edgeOld 0) (edgeMidpoint 2)).mp h with
    he | ⟨i, hi, _⟩ | ⟨i, hi, _⟩ | ⟨i, _, hi, _⟩
  · exact (by decide : edgeOld (0 : Fin 2) ≠ edgeMidpoint 2) he
  all_goals
    fin_cases i <;> first
    | exact (by decide : edgeOld (0 : Fin 2) ≠ edgeOld 1) hi
    | exact (by decide : edgeOld (0 : Fin 2) ≠ edgeNewLeaf 2) hi
    | exact (by decide : edgeMidpoint 2 ≠ edgeOld (1 : Fin 2)) hi
    | exact (by decide : edgeMidpoint 2 ≠ edgeNewLeaf 2) hi

private theorem leftEnds : remyGluEnds sizeTwo leftEdge = s(oldPoint, midPoint) := rfl
private theorem rightEnds : remyGluEnds sizeTwo rightEdge = s(midPoint, oldPoint) := by
  have hi := toRemyGlu_labels_succ sizeTwo 0
  rw [earlierProjection] at hi
  change s(midPoint, toRemyGlu sizeTwo (sizeTwo.labels (0 : Fin 2).succ)) = _
  rw [hi]
  rfl

private theorem loopEnds : remyGluEnds sizeTwo loopEdge = s(midPoint, midPoint) := by
  have hi := toRemyGlu_labels_succ sizeTwo 1
  rw [lastProjection] at hi
  change s(midPoint, toRemyGlu sizeTwo (sizeTwo.labels (1 : Fin 2).succ)) = _
  rw [hi]
  rfl

private theorem rootFirst_ends : planeCornerEnds two rootFirst = s([], [0]) := rfl
private theorem rootLast_ends : planeCornerEnds two rootLast = s([0], []) := rfl
private theorem childCorner_ends : planeCornerEnds two childCorner = s([0], [0]) := rfl

private theorem twoCard : Fintype.card (PlaneCorner two) = 3 := by
  rw [card_planeCorner]
  rfl

private noncomputable def twoCornerEquiv : Fin 3 ≃ PlaneCorner two := by
  let f : Fin 3 → PlaneCorner two := ![rootFirst, rootLast, childCorner]
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro i j h
    have hv := congrArg (fun c : PlaneCorner two => (c.1.1, c.2.val)) h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hv; decide)
  · rw [Fintype.card_fin, twoCard]

private theorem twoCorner_cases (c : PlaneCorner two) :
    c = rootFirst ∨ c = rootLast ∨ c = childCorner := by
  obtain ⟨i, rfl⟩ := twoCornerEquiv.surjective c
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem triangle_ne_chain : triangle ≠ chain := by
  intro h
  have hlen := congrArg PlaneTree.rootDegree h
  have hf : (2 : ℕ) = 1 := hlen
  omega

private theorem stepTriangle : planeStep two triangle = (2 : ℝ≥0∞) / 3 := by
  rw [planeStep_apply]
  have hs : {c : PlaneCorner two | planeGraft two c = triangle} = {rootFirst, rootLast} := by
    ext c
    rcases twoCorner_cases c with rfl | rfl | rfl
    · exact iff_of_true growFirst (by simp)
    · exact iff_of_true growLast (by simp)
    · rw [Set.mem_ofPred_eq, growChild]
      exact iff_of_false triangle_ne_chain.symm (by
        intro h
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h <;>
          exact (by decide : ([0] : List ℕ) ≠ []) (congrArg (fun d => d.1.1) h))
  rw [hs, Set.ncard_pair]
  · rfl
  · intro h
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg (fun d => d.2.val) h)

private theorem stepChain : planeStep two chain = (1 : ℝ≥0∞) / 3 := by
  rw [planeStep_apply]
  have hs : {c : PlaneCorner two | planeGraft two c = chain} = {childCorner} := by
    ext c
    rcases twoCorner_cases c with rfl | rfl | rfl
    · rw [Set.mem_ofPred_eq, growFirst]
      exact iff_of_false triangle_ne_chain (by
        intro h
        exact (by decide : ([] : List ℕ) ≠ [0])
          (congrArg (fun d => d.1.1) (Set.mem_singleton_iff.mp h)))
    · rw [Set.mem_ofPred_eq, growLast]
      exact iff_of_false triangle_ne_chain (by
        intro h
        exact (by decide : ([] : List ℕ) ≠ [0])
          (congrArg (fun d => d.1.1) (Set.mem_singleton_iff.mp h)))
    · exact iff_of_true growChild (by simp)
  rw [hs, Set.ncard_singleton]
  norm_num

private def rootPoint (t : PlaneTree) : LoopPrimePoint t :=
  ⟨⟨[], PlaneTree.isVertex_nil _⟩⟩

private def firstTwo : LoopPrimePoint two := ⟨⟨[0], ⟨leaf, rfl⟩⟩⟩
private def firstTriangle : LoopPrimePoint triangle := ⟨⟨[0], ⟨leaf, rfl⟩⟩⟩
private def lastTriangle : LoopPrimePoint triangle := ⟨⟨[1], ⟨leaf, rfl⟩⟩⟩
private def firstChain : LoopPrimePoint chain := ⟨⟨[0], ⟨two, rfl⟩⟩⟩
private def lastChain : LoopPrimePoint chain := ⟨⟨[0, 0], ⟨leaf, rfl⟩⟩⟩

private theorem plantedTwo : plantedLoopClass two = edgeClass := by
  rw [plantedLoopClass, edgeClass, graphIsoClass_eq_iff]
  let f : Fin 2 → LoopPrimePoint two := ![rootPoint two, firstTwo]
  have hcard : Fintype.card (Fin 2) = Fintype.card (LoopPrimePoint two) := by
    rw [Fintype.card_fin, card_loopPrimePoint]
    rfl
  have hi : Function.Injective f := by
    intro i j h
    have hv := congrArg (fun p : LoopPrimePoint two => p.val.1) h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hv; decide)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hcard⟩)
  have h : (loopPrimeGraph two).Adj (rootPoint two) firstTwo :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([] : List ℕ) ≠ [0]) (congrArg (fun z => z.val.1) he),
      rootFirst, rootFirst_ends⟩
  refine ⟨(show (⊤ : SimpleGraph (Fin 2)) ≃g loopPrimeGraph two from
    ⟨e, ?_⟩).symm⟩
  intro i j
  change (loopPrimeGraph two).Adj (f i) (f j) ↔ i ≠ j
  fin_cases i <;> fin_cases j <;> simp [f, h, h.symm]

private theorem twoClass : remyGluClass (⟦sizeTwo⟧ : State 2) = edgeClass := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  rw [← h.plantedLoopClass_eq, plantedTwo]

private theorem obsTriangle : plantedLoopClass triangle = triangleClass := by
  rw [plantedLoopClass, triangleClass, graphIsoClass_eq_iff]
  let f : Fin 3 → LoopPrimePoint triangle := ![rootPoint triangle, firstTriangle, lastTriangle]
  have hcard : Fintype.card (Fin 3) = Fintype.card (LoopPrimePoint triangle) := by
    rw [Fintype.card_fin, card_loopPrimePoint]
    rfl
  have hi : Function.Injective f := by
    intro i j h
    have hv := congrArg (fun p : LoopPrimePoint triangle => p.val.1) h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hv; decide)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hcard⟩)
  have h01 : (loopPrimeGraph triangle).Adj (rootPoint triangle) firstTriangle :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([] : List ℕ) ≠ [0]) (congrArg (fun z => z.val.1) he),
      ⟨⟨[], PlaneTree.isVertex_nil _⟩, 0⟩, rfl⟩
  have h02 : (loopPrimeGraph triangle).Adj (rootPoint triangle) lastTriangle :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([] : List ℕ) ≠ [1]) (congrArg (fun z => z.val.1) he),
      ⟨⟨[], PlaneTree.isVertex_nil _⟩, 2⟩, Sym2.eq_swap⟩
  have h12 : (loopPrimeGraph triangle).Adj firstTriangle lastTriangle :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([0] : List ℕ) ≠ [1]) (congrArg (fun z => z.val.1) he),
      ⟨⟨[], PlaneTree.isVertex_nil _⟩, 1⟩, rfl⟩
  refine ⟨(show (⊤ : SimpleGraph (Fin 3)) ≃g loopPrimeGraph triangle from
    ⟨e, ?_⟩).symm⟩
  intro i j
  change (loopPrimeGraph triangle).Adj (f i) (f j) ↔ i ≠ j
  fin_cases i <;> fin_cases j <;> simp [f, h01, h02, h12, h01.symm, h02.symm, h12.symm]

private theorem obsChain : plantedLoopClass chain = pathClass := by
  rw [plantedLoopClass, pathClass, graphIsoClass_eq_iff]
  let f : Fin 3 → LoopPrimePoint chain := ![rootPoint chain, firstChain, lastChain]
  have hcard : Fintype.card (Fin 3) = Fintype.card (LoopPrimePoint chain) := by
    rw [Fintype.card_fin, card_loopPrimePoint]
    rfl
  have hi : Function.Injective f := by
    intro i j h
    have hv := congrArg (fun p : LoopPrimePoint chain => p.val.1) h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; revert hv; decide)
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hcard⟩)
  have h01 : (loopPrimeGraph chain).Adj (rootPoint chain) firstChain :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([] : List ℕ) ≠ [0]) (congrArg (fun z => z.val.1) he),
      ⟨⟨[], PlaneTree.isVertex_nil _⟩, 0⟩, rfl⟩
  have h12 : (loopPrimeGraph chain).Adj firstChain lastChain :=
    (loopPrimeGraph_adj_iff_planeCorner _ _ _).mpr ⟨by
      intro he
      exact (by decide : ([0] : List ℕ) ≠ [0, 0]) (congrArg (fun z => z.val.1) he),
      ⟨firstChain.val, 0⟩, rfl⟩
  have h02 : ¬(loopPrimeGraph chain).Adj (rootPoint chain) lastChain := by
    simp only [loopPrimeGraph, SimpleGraph.fromRel_adj]
    rintro ⟨_, (⟨p, a, hp, _⟩ | h | ⟨_, h⟩) | (⟨p, a, _, hp⟩ | h | ⟨_, h⟩)⟩
    · change [] = p ++ [a] at hp
      simp at hp
    · exact (by decide : ([0, 0] : List ℕ) ≠ [0]) h
    · exact (by decide : ([0, 0] : List ℕ) ≠ [0]) h
    · change [] = p ++ [a + 1] at hp
      simp at hp
    · exact (by decide : ([] : List ℕ) ≠ [0, 0, 0]) h
    · cases h
  have h20 : ¬(loopPrimeGraph chain).Adj lastChain (rootPoint chain) := fun h => h02 h.symm
  refine ⟨(show SimpleGraph.pathGraph 3 ≃g loopPrimeGraph chain from ⟨e, ?_⟩).symm⟩
  intro i j
  change (loopPrimeGraph chain).Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 3).Adj i j
  fin_cases i <;> fin_cases j <;>
    simp [f, SimpleGraph.pathGraph_adj, h01, h12, h01.symm, h12.symm, h02, h20]

private theorem triangleClass_ne_path : triangleClass ≠ pathClass := by
  intro h
  obtain ⟨e⟩ := (graphIsoClass_eq_iff _ _).mp h
  have hne : e.symm (0 : Fin 3) ≠ e.symm (2 : Fin 3) :=
    e.symm.injective.ne (by decide)
  have ha := e.map_rel_iff.mpr (show (⊤ : SimpleGraph (Fin 3)).Adj
    (e.symm 0) (e.symm 2) from hne)
  rw [e.apply_symm_apply, e.apply_symm_apply] at ha
  exact (by decide : ¬(SimpleGraph.pathGraph 3).Adj 0 2) ha

private theorem loopCornerMatched {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ) :
    ψ loopEdge = childCorner := by
  have hs := h loopEdge
  rw [loopEnds, Sym2.map_mk] at hs
  rcases twoCorner_cases (ψ loopEdge) with h0 | h1 | h2
  · rw [h0, rootFirst_ends, Sym2.eq_iff] at hs
    exact (by decide : ([] : List ℕ) ≠ [0])
      ((hs.elim id id).1.trans (hs.elim id id).2.symm) |>.elim
  · rw [h1, rootLast_ends, Sym2.eq_iff] at hs
    exact (by decide : ([0] : List ℕ) ≠ [])
      ((hs.elim id id).1.trans (hs.elim id id).2.symm) |>.elim
  · exact h2

private theorem parallelCornerMatched {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ)
    (d : sizeTwo.G.edgeSet) (hd : d ≠ loopEdge) :
    ψ d = rootFirst ∨ ψ d = rootLast := by
  rcases twoCorner_cases (ψ d) with h0 | h1 | h2
  · exact Or.inl h0
  · exact Or.inr h1
  · exact (hd (ψ.injective (h2.trans (loopCornerMatched h).symm))).elim

private def threeCode (e : sizeTwo.G.edgeSet) (x : Fin (graft sizeTwo (.inl e)).m) :
    Fin 3 := if x.val < 2 then 0 else if x.val < 4 then 1 else 2

private noncomputable def threeRep (e : sizeTwo.G.edgeSet) (i : Fin 3) :
    Fin (graft sizeTwo (.inl e)).m :=
  ![edgeOld 0, edgeOld (edgeMidpoint 2), edgeMidpoint sizeTwo.m] i

private theorem sizeTwo_edgeNew_not_label_range :
    edgeNewLeaf sizeTwo.m ∉ Set.range (sizeTwo.labels.trans (Fin.castAddEmb 2)) := by
  rintro ⟨i, hi⟩
  have hv : (sizeTwo.labels i).val = sizeTwo.m + 1 := congrArg Fin.val hi
  have hi' := (sizeTwo.labels i).isLt
  omega

private theorem seed_edgeNew_not_label_range :
    edgeNewLeaf seed.m ∉ Set.range (seed.labels.trans (Fin.castAddEmb 2)) := by
  rintro ⟨i, hi⟩
  have hv : (seed.labels i).val = seed.m + 1 := congrArg Fin.val hi
  have hi' := (seed.labels i).isLt
  omega

private theorem sizeTwo_labels_one : sizeTwo.labels 1 = (1 : Fin 4) := by
  change extendLast _ _ seed_edgeNew_not_label_range (1 : Fin 3) = (1 : Fin 4)
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl]
  exact extendLast_apply_old _ _ seed_edgeNew_not_label_range (1 : Fin 2)

private theorem sizeTwo_labels_two : sizeTwo.labels 2 = (3 : Fin 4) := by
  change extendLast _ _ seed_edgeNew_not_label_range (Fin.last 2) = (3 : Fin 4)
  exact extendLast_apply_last _ _ seed_edgeNew_not_label_range

private theorem threeLabels (e : sizeTwo.G.edgeSet) (i : Fin 3) :
    (graft sizeTwo (.inl e)).labels i.succ =
      ![edgeOld (sizeTwo.labels 1), edgeOld (sizeTwo.labels 2), edgeNewLeaf sizeTwo.m] i := by
  fin_cases i
  · exact extendLast_apply_old _ _ sizeTwo_edgeNew_not_label_range (0 : Fin 2).succ
  · exact extendLast_apply_old _ _ sizeTwo_edgeNew_not_label_range (1 : Fin 2).succ
  · exact extendLast_apply_last _ _ sizeTwo_edgeNew_not_label_range

private theorem threeProjection (e : sizeTwo.G.edgeSet) (i : Fin 3) :
    remyProjection (graft sizeTwo (.inl e)) i =
      ![edgeOld 0, edgeOld (edgeMidpoint 2), edgeMidpoint sizeTwo.m] i := by
  fin_cases i
  · exact (remyProjection_graft_castSucc sizeTwo e 0).trans
      (congrArg edgeOld earlierProjection)
  · exact (remyProjection_graft_castSucc sizeTwo e 1).trans
      (congrArg edgeOld lastProjection)
  · exact remyProjection_graft_last sizeTwo e

private theorem threeGlu_eq_iff (e : sizeTwo.G.edgeSet)
    (x y : Fin (graft sizeTwo (.inl e)).m) :
    toRemyGlu (graft sizeTwo (.inl e)) x = toRemyGlu (graft sizeTwo (.inl e)) y ↔
      threeCode e x = threeCode e y := by
  rw [toRemyGlu_eq_iff_star]
  simp only [threeProjection, threeLabels, sizeTwo_labels_one, sizeTwo_labels_two]
  fin_cases x <;> fin_cases y <;>
    simp [Fin.exists_fin_succ, threeCode, graft, sizeTwo, seed, edgeOld, edgeMidpoint,
      edgeNewLeaf]

private theorem threeGraph_adj_iff (e : sizeTwo.G.edgeSet)
    (x y : Fin (graft sizeTwo (.inl e)).m) :
    (remyGluGraph (graft sizeTwo (.inl e))).Adj
      (toRemyGlu (graft sizeTwo (.inl e)) x) (toRemyGlu (graft sizeTwo (.inl e)) y) ↔
    ∃ v w : Fin (graft sizeTwo (.inl e)).m, (graft sizeTwo (.inl e)).G.Adj v w ∧
      threeCode e v = threeCode e x ∧ threeCode e w = threeCode e y ∧
        threeCode e x ≠ threeCode e y := by
  rw [remyGluGraph_adj_iff_ends]
  constructor
  · rintro ⟨hne, edge, hends⟩
    obtain ⟨d, hd⟩ := edge
    induction d using Sym2.ind with
    | _ v w =>
      change Sym2.map (toRemyGlu (graft sizeTwo (.inl e))) s(v, w) = _ at hends
      rw [Sym2.map_mk, Sym2.eq_iff] at hends
      have hvw : (graft sizeTwo (.inl e)).G.Adj v w := hd
      rcases hends with hends | hends
      · exact ⟨v, w, hvw, (threeGlu_eq_iff e v x).mp hends.1,
          (threeGlu_eq_iff e w y).mp hends.2,
          fun h => hne ((threeGlu_eq_iff e x y).mpr h)⟩
      · exact ⟨w, v, hvw.symm, (threeGlu_eq_iff e w x).mp hends.2,
          (threeGlu_eq_iff e v y).mp hends.1,
          fun h => hne ((threeGlu_eq_iff e x y).mpr h)⟩
  · rintro ⟨v, w, hvw, hv, hw, hne⟩
    refine ⟨fun h => hne ((threeGlu_eq_iff e x y).mp h), ⟨⟨s(v, w), hvw⟩, ?_⟩⟩
    change Sym2.map (toRemyGlu (graft sizeTwo (.inl e))) s(v, w) = _
    rw [Sym2.map_mk, Sym2.eq_iff]
    exact Or.inl ⟨(threeGlu_eq_iff e v x).mpr hv, (threeGlu_eq_iff e w y).mpr hw⟩

private noncomputable def threePointEquiv (e : sizeTwo.G.edgeSet) :
    Fin 3 ≃ RemyGluPoint (graft sizeTwo (.inl e)) := by
  let f : Fin 3 → RemyGluPoint (graft sizeTwo (.inl e)) :=
    fun i => toRemyGlu (graft sizeTwo (.inl e)) (threeRep e i)
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have hc := (threeGlu_eq_iff e (threeRep e i) (threeRep e j)).mp h
    fin_cases i <;> fin_cases j <;> first | rfl |
      (simp [threeCode, threeRep, graft, sizeTwo, seed, edgeOld, edgeMidpoint] at hc)
  · intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      refine ⟨threeCode e x, (threeGlu_eq_iff e (threeRep e (threeCode e x)) x).mpr ?_⟩
      fin_cases x <;> rfl

private theorem sizeTwoEdge_cases (d : sizeTwo.G.edgeSet) :
    d = leftEdge ∨ d = rightEdge ∨ d = loopEdge := by
  obtain ⟨d, hd⟩ := d
  induction d using Sym2.ind with
  | _ x y =>
    change (graftGraph seed.G (.inl seedEdge)).Adj x y at hd
    rw [graftGraph] at hd
    fin_cases x <;> fin_cases y <;>
      change _ ≠ _ ∧ (_ ∨ _) at hd <;>
      simp [Fin.exists_fin_succ, seed, seedEdge] at hd
    all_goals first
      | exact Or.inl (Subtype.ext (by
          change s(_, _) = leftEdge.val
          decide))
      | exact Or.inr (Or.inl (Subtype.ext (by
          change s(_, _) = rightEdge.val
          decide)))
      | exact Or.inr (Or.inr (Subtype.ext (by
          change s(_, _) = loopEdge.val
          decide)))

private theorem threeClass_loop :
    remyGluClass (⟦graft sizeTwo (.inl loopEdge)⟧ : State 3) = pathClass := by
  rw [remyGluClass_mk, pathClass, graphIsoClass_eq_iff]
  refine ⟨(show SimpleGraph.pathGraph 3 ≃g remyGluGraph (graft sizeTwo (.inl loopEdge)) from
    ⟨threePointEquiv loopEdge, ?_⟩).symm⟩
  intro i j
  change (remyGluGraph (graft sizeTwo (.inl loopEdge))).Adj
    (toRemyGlu (graft sizeTwo (.inl loopEdge)) (threeRep loopEdge i))
    (toRemyGlu (graft sizeTwo (.inl loopEdge)) (threeRep loopEdge j)) ↔
      (SimpleGraph.pathGraph 3).Adj i j
  rw [threeGraph_adj_iff]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.exists_fin_succ, threeCode, threeRep, graft, graftGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj, loopEdge, sizeTwo, seed, seedEdge, edgeOld, edgeMidpoint,
      edgeNewLeaf]

private theorem threeClass_parallel (d : sizeTwo.G.edgeSet) (hd : d ≠ loopEdge) :
    remyGluClass (⟦graft sizeTwo (.inl d)⟧ : State 3) = triangleClass := by
  rcases sizeTwoEdge_cases d with rfl | rfl | rfl
  · rw [remyGluClass_mk, triangleClass, graphIsoClass_eq_iff]
    refine ⟨(show (⊤ : SimpleGraph (Fin 3)) ≃g
      remyGluGraph (graft sizeTwo (.inl leftEdge)) from ⟨threePointEquiv leftEdge, ?_⟩).symm⟩
    intro i j
    change (remyGluGraph (graft sizeTwo (.inl leftEdge))).Adj
      (toRemyGlu (graft sizeTwo (.inl leftEdge)) (threeRep leftEdge i))
      (toRemyGlu (graft sizeTwo (.inl leftEdge)) (threeRep leftEdge j)) ↔ i ≠ j
    rw [threeGraph_adj_iff]
    fin_cases i <;> fin_cases j <;>
    simp [Fin.exists_fin_succ, threeCode, threeRep, graft, graftGraph, SimpleGraph.fromRel_adj,
      leftEdge, sizeTwo, seed, seedEdge, edgeOld, edgeMidpoint, edgeNewLeaf]
  · rw [remyGluClass_mk, triangleClass, graphIsoClass_eq_iff]
    refine ⟨(show (⊤ : SimpleGraph (Fin 3)) ≃g
      remyGluGraph (graft sizeTwo (.inl rightEdge)) from
      ⟨threePointEquiv rightEdge, ?_⟩).symm⟩
    intro i j
    change (remyGluGraph (graft sizeTwo (.inl rightEdge))).Adj
      (toRemyGlu (graft sizeTwo (.inl rightEdge)) (threeRep rightEdge i))
      (toRemyGlu (graft sizeTwo (.inl rightEdge)) (threeRep rightEdge j)) ↔ i ≠ j
    rw [threeGraph_adj_iff]
    fin_cases i <;> fin_cases j <;>
    simp [Fin.exists_fin_succ, threeCode, threeRep, graft, graftGraph, SimpleGraph.fromRel_adj,
      rightEdge, sizeTwo, seed, seedEdge, edgeOld, edgeMidpoint, edgeNewLeaf]
  · exact (hd rfl).elim

example : remyGluClass (⟦graft sizeTwo (.inl leftEdge)⟧ : State 3) = triangleClass :=
  threeClass_parallel leftEdge (fun h => old_ne_mid
    (by simpa [leftEnds, loopEnds, Sym2.eq_iff] using congrArg (remyGluEnds sizeTwo) h))

example : remyGluClass (⟦graft sizeTwo (.inl rightEdge)⟧ : State 3) = triangleClass :=
  threeClass_parallel rightEdge (fun h => old_ne_mid
    (by simpa [rightEnds, loopEnds, Sym2.eq_iff] using congrArg (remyGluEnds sizeTwo) h))

example : remyGluClass (⟦graft sizeTwo (.inl loopEdge)⟧ : State 3) = pathClass :=
  threeClass_loop

private theorem left_ne_loop : leftEdge ≠ loopEdge := by
  intro h
  have he := congrArg (remyGluEnds sizeTwo) h
  rw [leftEnds, loopEnds, Sym2.eq_iff] at he
  exact old_ne_mid ((he.elim id id).1)

private theorem right_ne_loop : rightEdge ≠ loopEdge := by
  intro h
  have he := congrArg (remyGluEnds sizeTwo) h
  rw [rightEnds, loopEnds, Sym2.eq_iff] at he
  exact old_ne_mid ((he.elim id id).2)

private def surviving {n : ℕ} (T : LTree n) (e d : T.G.edgeSet) (h : d ≠ e) :
    (graft T (.inl e)).G.edgeSet :=
  ⟨d.val.map edgeOld, by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.ind with
    | _ x y =>
      exact (graftGraph_inl_adj_old_old T.G e x y).mpr ⟨hd, fun he => h (Subtype.ext he)⟩⟩

private theorem loopEdge_coherence {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ) :
    ∃ φ' ψ', IsRemyLoopIso (graft sizeTwo (.inl loopEdge)) chain φ' ψ' ∧
      (φ' (toRemyGlu (graft sizeTwo (.inl loopEdge)) (edgeMidpoint sizeTwo.m))).val.1 = [0, 0] ∧
      ∀ (d : sizeTwo.G.edgeSet) (hd : d ≠ loopEdge),
        ((ψ' (surviving sizeTwo loopEdge d hd)).1.1,
          (ψ' (surviving sizeTwo loopEdge d hd)).2.val) = ((ψ d).1.1, (ψ d).2.val) := by
  have hg := h.graft loopEdge
  rw [loopCornerMatched h, growChild] at hg
  obtain ⟨φ', ψ', h', hmid, _, hold⟩ := hg
  refine ⟨φ', ψ', h', hmid, fun d hd => ?_⟩
  have he := hold d (surviving sizeTwo loopEdge d hd) rfl
  rcases parallelCornerMatched h d hd with h0 | h1
  · rw [h0] at he ⊢
    exact congrArg₂ Prod.mk he.1 he.2
  · rw [h1] at he ⊢
    exact congrArg₂ Prod.mk he.1 he.2

private theorem firstCorner_coherence {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ) :
    ∃ φ' ψ', IsRemyLoopIso (graft sizeTwo (.inl (ψ.symm rootFirst))) triangle φ' ψ' ∧
      (φ' (toRemyGlu (graft sizeTwo (.inl (ψ.symm rootFirst)))
        (edgeMidpoint sizeTwo.m))).val.1 = [0] ∧
      ∀ (d : sizeTwo.G.edgeSet) (hd : d ≠ ψ.symm rootFirst),
        ((ψ' (surviving sizeTwo (ψ.symm rootFirst) d hd)).1.1,
          (ψ' (surviving sizeTwo (ψ.symm rootFirst) d hd)).2.val) =
            if ψ d = rootLast then ([], 2) else ([1], 0) := by
  have hg := h.graft (ψ.symm rootFirst)
  rw [ψ.apply_symm_apply, growFirst] at hg
  obtain ⟨φ', ψ', h', hmid, _, hold⟩ := hg
  refine ⟨φ', ψ', h', hmid, fun d hd => ?_⟩
  have he := hold d (surviving sizeTwo (ψ.symm rootFirst) d hd) rfl
  rcases twoCorner_cases (ψ d) with h0 | h1 | h2
  · exact (hd (ψ.eq_symm_apply.mpr h0)).elim
  · exact (ite_eq_left h1).symm ▸ (by
      rw [h1] at he
      exact congrArg₂ Prod.mk he.1 he.2)
  · have hcl : ψ d ≠ rootLast := fun h => (by decide : ([0] : List ℕ) ≠ [])
      (congrArg (fun d => d.1.1) (h2.symm.trans h))
    rw [ite_eq_right hcl]
    rw [h2] at he
    exact congrArg₂ Prod.mk he.1 he.2

private theorem lastCorner_coherence {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ) :
    ∃ φ' ψ', IsRemyLoopIso (graft sizeTwo (.inl (ψ.symm rootLast))) triangle φ' ψ' ∧
      (φ' (toRemyGlu (graft sizeTwo (.inl (ψ.symm rootLast)))
        (edgeMidpoint sizeTwo.m))).val.1 = [1] ∧
      (∀ x : Fin sizeTwo.m,
        (φ' (toRemyGlu (graft sizeTwo (.inl (ψ.symm rootLast))) (edgeOld x))).val.1 =
          (φ (toRemyGlu sizeTwo x)).val.1) ∧
      ∀ (d : sizeTwo.G.edgeSet) (hd : d ≠ ψ.symm rootLast),
        ((ψ' (surviving sizeTwo (ψ.symm rootLast) d hd)).1.1,
          (ψ' (surviving sizeTwo (ψ.symm rootLast) d hd)).2.val) =
            ((ψ d).1.1, (ψ d).2.val) := by
  have hg := h.graft (ψ.symm rootLast)
  rw [ψ.apply_symm_apply, growLast] at hg
  obtain ⟨φ', ψ', h', hmid, hold, holdEdge⟩ := hg
  refine ⟨φ', ψ', h', hmid, ?_, ?_⟩
  · intro x
    let a := φ (toRemyGlu sizeTwo x)
    have hall : ∀ q : LoopPrimePoint two, q = rootPoint two ∨ q = firstTwo := by
      let f : Fin 2 → LoopPrimePoint two := ![rootPoint two, firstTwo]
      have hinj : Function.Injective f := by
        intro i j h
        have hv := congrArg (fun q : LoopPrimePoint two => q.val.1) h
        fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert hv; decide)
      have hs := (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, by rw [Fintype.card_fin, card_loopPrimePoint]; rfl⟩
      intro q
      obtain ⟨i, rfl⟩ := hs.surjective q
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hs : shiftAddress [] 1 a.val.1 = a.val.1 := by
      rcases hall a with he | he <;> rw [he] <;> rfl
    exact (hold x).trans hs
  · intro d hd
    have he := holdEdge d (surviving sizeTwo (ψ.symm rootLast) d hd) rfl
    rcases twoCorner_cases (ψ d) with h0 | h1 | h2
    · rw [h0] at he ⊢
      exact congrArg₂ Prod.mk he.1 he.2
    · exact (hd (ψ.eq_symm_apply.mpr h1)).elim
    · rw [h2] at he ⊢
      exact congrArg₂ Prod.mk he.1 he.2

private theorem oldAddresses_after_all_choices {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ)
    (e : sizeTwo.G.edgeSet) :
    ∃ φ' ψ',
      IsRemyLoopIso (graft sizeTwo (.inl e)) (planeGraft two (ψ e)) φ' ψ' ∧
      (∀ x : Fin sizeTwo.m, (φ (toRemyGlu sizeTwo x)).val.1 = [] →
        (φ' (toRemyGlu (graft sizeTwo (.inl e)) (edgeOld x))).val.1 = []) ∧
      ∀ x : Fin sizeTwo.m, (φ (toRemyGlu sizeTwo x)).val.1 = [0] →
        (φ' (toRemyGlu (graft sizeTwo (.inl e)) (edgeOld x))).val.1 =
          if ψ e = rootFirst then [1] else [0] := by
  obtain ⟨φ', ψ', h', _, hold, _⟩ := h.graft e
  refine ⟨φ', ψ', h', ?_, ?_⟩
  · intro x hx
    rw [hold, hx]
    rcases twoCorner_cases (ψ e) with h0 | h1 | h2 <;> first
    | exact h0.symm ▸ rfl
    | exact h1.symm ▸ rfl
    | exact h2.symm ▸ rfl
  · intro x hx
    rw [hold, hx]
    rcases twoCorner_cases (ψ e) with h0 | h1 | h2
    · rw [h0, ite_eq_left rfl]
      rfl
    · rw [h1, ite_eq_right (fun he => (by decide : (1 : ℕ) ≠ 0)
        (congrArg (fun d => d.2.val) he))]
      rfl
    · rw [h2, ite_eq_right (fun he => (by decide : ([0] : List ℕ) ≠ [])
        (congrArg (fun d => d.1.1) he))]
      rfl

private def middleCorner : PlaneCorner triangle :=
  ⟨⟨[], PlaneTree.isVertex_nil _⟩, 1⟩

private theorem middleCorner_coherence (T : LTree 3) {φ ψ}
    (h : IsRemyLoopIso T triangle φ ψ) :
    ∃ φ' ψ',
      IsRemyLoopIso (graft T (.inl (ψ.symm middleCorner)))
        (planeGraft triangle middleCorner) φ' ψ' ∧
      (φ' (toRemyGlu (graft T (.inl (ψ.symm middleCorner))) (edgeMidpoint T.m))).val.1 = [1] ∧
      (∀ x : Fin T.m, (φ (toRemyGlu T x)).val.1 = [0] →
        (φ' (toRemyGlu (graft T (.inl (ψ.symm middleCorner))) (edgeOld x))).val.1 = [0]) ∧
      ∀ x : Fin T.m, (φ (toRemyGlu T x)).val.1 = [1] →
        (φ' (toRemyGlu (graft T (.inl (ψ.symm middleCorner))) (edgeOld x))).val.1 = [2] := by
  have hg := h.graft (ψ.symm middleCorner)
  rw [ψ.apply_symm_apply] at hg
  obtain ⟨φ', ψ', h', hmid, hold, _⟩ := hg
  refine ⟨φ', ψ', h', hmid, ?_, ?_⟩
  · intro x hx
    exact (hold x).trans ((congrArg (shiftAddress [] 1) hx).trans rfl)
  · intro x hx
    exact (hold x).trans ((congrArg (shiftAddress [] 1) hx).trans rfl)

example : ∃ (T : LTree 3) (e : T.G.edgeSet)
    (φ : RemyGluPoint (graft T (.inl e)) ≃ LoopPrimePoint (planeGraft triangle middleCorner))
    (ψ : (graft T (.inl e)).G.edgeSet ≃ PlaneCorner (planeGraft triangle middleCorner)),
    IsRemyLoopIso (graft T (.inl e)) (planeGraft triangle middleCorner) φ ψ ∧
      ∃ x y : Fin T.m,
        (φ (toRemyGlu (graft T (.inl e)) (edgeOld x))).val.1 = [0] ∧
        (φ (toRemyGlu (graft T (.inl e)) (edgeOld y))).val.1 = [2] := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  have hmid : (φ midPoint).val.1 = [0] := by
    have he := h loopEdge
    rw [loopCornerMatched h, childCorner_ends, loopEnds, Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with he | he <;> exact he.1.symm
  obtain ⟨φ', ψ', h', hnew, hold, _⟩ := lastCorner_coherence h
  have hparentOld : (φ' (toRemyGlu (graft sizeTwo (.inl (ψ.symm rootLast)))
      (edgeOld (edgeMidpoint 2)))).val.1 = [0] := by
    exact (hold (edgeMidpoint 2)).trans hmid
  obtain ⟨φ'', ψ'', h'', _, holdZero, holdOne⟩ := middleCorner_coherence _ h'
  have hleafZero := holdZero (edgeOld (edgeMidpoint 2)) hparentOld
  have hleafTwo := holdOne (edgeMidpoint sizeTwo.m) hnew
  exact ⟨_, _, _, _, h'', _, _, hleafZero, hleafTwo⟩

private theorem planeStep_seed : planeStep leaf = PMF.pure two := by
  ext s : 1
  rw [planeStep_apply]
  by_cases hs : s = two
  · subst s
    have h : {c : PlaneCorner leaf | planeGraft leaf c = two} = Set.univ := by
      ext c
      rw [seedCorner_unique c]
      exact iff_of_true growSeed trivial
    rw [h, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [card_planeCorner]
    norm_num
  · have h : {c : PlaneCorner leaf | planeGraft leaf c = s} = ∅ := by
      ext c
      simp [seedCorner_unique c, growSeed, Ne.symm hs]
    rw [h, Set.ncard_empty, PMF.pure_apply_of_ne _ _ hs]
    simp

private theorem planeLaw_two : planeLaw 2 = planeStep two := by
  rw [planeLaw, planeLaw, planeLaw, PMF.pure_bind, planeStep_seed, PMF.pure_bind]

private theorem stepTwo_map_apply {X : Type} (f : PlaneTree → X) (x : X) :
    ((planeStep two).map f) x =
      (if x = f triangle then (2 : ℝ≥0∞) / 3 else 0) +
        if x = f chain then (1 : ℝ≥0∞) / 3 else 0 := by
  rw [PMF.map_apply, tsum_eq_sum (s := {triangle, chain})]
  · rw [Finset.sum_pair triangle_ne_chain, stepTriangle, stepChain]
  · intro t ht
    have hz : planeStep two t = 0 := by
      by_contra h0
      have h := ((planeStep two).mem_support_iff t).mpr h0
      unfold planeStep at h
      rw [PMF.mem_support_map_iff] at h
      obtain ⟨c, _, rfl⟩ := h
      rcases twoCorner_cases c with rfl | rfl | rfl <;>
        simp_all [growFirst, growLast, growChild]
    simp [hz]

private theorem observed_step_triangle :
    ((planeStep two).map plantedLoopClass) triangleClass = 2 / 3 := by
  rw [stepTwo_map_apply, obsTriangle, obsChain]
  simp [triangleClass_ne_path]

private theorem observed_step_chain :
    ((planeStep two).map plantedLoopClass) pathClass = 1 / 3 := by
  rw [stepTwo_map_apply, obsTriangle, obsChain]
  simp [Ne.symm triangleClass_ne_path]

example : ((BGW.StableTrees.Marchal.step (α := 2) one_lt_two le_rfl 1
    (⟦sizeTwo⟧ : State 2)).map remyGluClass) triangleClass = 2 / 3 := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  rw [← loopGlu_step_eq h, observed_step_triangle]

example : ((BGW.StableTrees.Marchal.step (α := 2) one_lt_two le_rfl 1
    (⟦sizeTwo⟧ : State 2)).map remyGluClass) pathClass = 1 / 3 := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  rw [← loopGlu_step_eq h, observed_step_chain]

example : ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) triangleClass = 2 / 3 := by
  rw [← loopGlu_law_eq 2, planeLaw_two, observed_step_triangle]

example : ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) pathClass = 1 / 3 := by
  rw [← loopGlu_law_eq 2, planeLaw_two, observed_step_chain]

private theorem planeAtoms (v : PlaneTree) :
    planeHistoryLaw 2 ![leaf, two, v] = planeStep two v := by
  rw [planeHistoryLaw_succ_apply, planeHistoryLaw_succ_apply]
  have hi : Fin.init (Fin.init ![leaf, two, v]) = (fun _ : Fin 1 => leaf) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  rw [hi]
  change (planeHistoryLaw 0 (fun _ => leaf)) * planeStep leaf two * planeStep two v = _
  rw [planeHistoryLaw, PMF.pure_apply_self, planeStep_seed, PMF.pure_apply_self, one_mul, one_mul]

example : planeHistoryLaw 2 ![leaf, two, triangle] = 2 / 3 := (planeAtoms _).trans stepTriangle

example : planeHistoryLaw 2 ![leaf, two, chain] = 1 / 3 := (planeAtoms _).trans stepChain

private theorem planeHistory_two :
    planeHistoryLaw 2 = (planeStep two).map (fun v => ![leaf, two, v]) := by
  rw [planeHistoryLaw, planeHistoryLaw, planeHistoryLaw, PMF.pure_bind, planeStep_seed,
    PMF.pure_map, PMF.pure_bind]
  congr 1
  funext v i
  fin_cases i <;> rfl

private theorem history_observed_triangle :
    ((planeHistoryLaw 2).map (fun h i => plantedLoopClass (h i)))
      ![pointClass, edgeClass, triangleClass] = 2 / 3 := by
  rw [planeHistory_two, PMF.map_comp, stepTwo_map_apply]
  have ht : (fun i : Fin 3 => plantedLoopClass (![leaf, two, triangle] i)) =
      ![pointClass, edgeClass, triangleClass] := by
    funext i
    fin_cases i
    · exact plantedSeed
    · exact plantedTwo
    · exact obsTriangle
  have hc : ![pointClass, edgeClass, triangleClass] ≠
      (fun i : Fin 3 => plantedLoopClass (![leaf, two, chain] i)) := by
    intro h
    exact triangleClass_ne_path ((congrFun h (2 : Fin 3)).trans obsChain)
  simp [ht, hc]

private theorem history_observed_chain :
    ((planeHistoryLaw 2).map (fun h i => plantedLoopClass (h i)))
      ![pointClass, edgeClass, pathClass] = 1 / 3 := by
  rw [planeHistory_two, PMF.map_comp, stepTwo_map_apply]
  have hc : (fun i : Fin 3 => plantedLoopClass (![leaf, two, chain] i)) =
      ![pointClass, edgeClass, pathClass] := by
    funext i
    fin_cases i
    · exact plantedSeed
    · exact plantedTwo
    · exact obsChain
  have ht : ![pointClass, edgeClass, pathClass] ≠
      (fun i : Fin 3 => plantedLoopClass (![leaf, two, triangle] i)) := by
    intro h
    exact (Ne.symm triangleClass_ne_path) ((congrFun h (2 : Fin 3)).trans obsTriangle)
  simp [ht, hc]

example : ((remyHistoryLaw 2).map (fun h i => remyGluClass (h i)))
    ![pointClass, edgeClass, triangleClass] = 2 / 3 := by
  rw [← loopGlu_historyLaw_eq 2, history_observed_triangle]

example : ((remyHistoryLaw 2).map (fun h i => remyGluClass (h i)))
    ![pointClass, edgeClass, pathClass] = 1 / 3 := by
  rw [← loopGlu_historyLaw_eq 2, history_observed_chain]

example {φ ψ} (h : IsRemyLoopIso sizeTwo two φ ψ) :
    dist (φ oldPoint) (φ midPoint) = 1 ∧ dist oldPoint midPoint = 1 := by
  have hd : dist oldPoint midPoint = 1 := by
    rw [dist_remyGlu_eq, SimpleGraph.dist_eq_one_iff_adj.mpr
      ((remyGluGraph_adj_iff_ends _ _ _).mpr ⟨old_ne_mid, leftEdge, leftEnds⟩)]
    norm_num
  exact ⟨(h.isometry.dist_eq _ _).trans hd, hd⟩

private theorem sizeTwoBinary : State.IsBinary (⟦sizeTwo⟧ : State 2) :=
  graft_inl_binary seed seedEdge startState_binary

private theorem lawThreeUniform (s : State 3) (hs : s.IsBinary) :
    law (α := 2) one_lt_two le_rfl 2 s = 1 / 3 := by
  rw [law_two_binary_apply 2 s hs, show (2 * (2 + 1) - 3 : ℕ).doubleFactorial = 3 by decide,
    one_div]
  norm_num

private theorem left_ne_right : leftEdge ≠ rightEdge := by
  intro h
  have he : s(edgeOld (0 : Fin 2), edgeMidpoint 2) = s(edgeMidpoint 2, edgeOld (1 : Fin 2)) :=
    congrArg Subtype.val h
  rcases Sym2.eq_iff.mp he with he | he
  · exact (by decide : edgeOld (0 : Fin 2) ≠ edgeMidpoint 2) he.1
  · exact (by decide : edgeOld (0 : Fin 2) ≠ edgeOld 1) he.1

private noncomputable def threeStates (i : Fin 3) : State 3 :=
  ⟦graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i))⟧

private theorem threeStates_injective : Function.Injective threeStates := by
  intro i j h
  have he := Sum.inl.inj (graft_state_injective sizeTwo h)
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | exact (left_ne_right he).elim
  | exact (left_ne_right he.symm).elim
  | exact (left_ne_loop he).elim
  | exact (left_ne_loop he.symm).elim
  | exact (right_ne_loop he).elim
  | exact (right_ne_loop he.symm).elim

private theorem threeStates_binary (i : Fin 3) : (threeStates i).IsBinary :=
  graft_inl_binary sizeTwo _ sizeTwoBinary

private theorem range_threeStates : Set.range threeStates = {s : State 3 | s.IsBinary} := by
  have : Finite (State 3) := finite_state 3
  apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
  · rintro _ ⟨i, rfl⟩
    exact threeStates_binary i
  · rw [Set.ncard_range_of_injective threeStates_injective, Nat.card_fin, ncard_binary_states 2]
    decide

private theorem remyObservation_apply (x : GraphIsoClass) :
    ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) x =
      ∑ i : Fin 3, if x = remyGluClass (threeStates i) then (1 : ℝ≥0∞) / 3 else 0 := by
  rw [PMF.map_apply, tsum_eq_sum (s := Finset.univ.image threeStates),
    Finset.sum_image (fun _ _ _ _ h => threeStates_injective h)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [lawThreeUniform _ (threeStates_binary i)]
  · intro s hs
    have he : law (α := 2) one_lt_two le_rfl 2 s = 0 := by
      by_contra h
      have hi := law_two_support_binary 2 (((law (α := 2) one_lt_two le_rfl 2).mem_support_iff
        s).mpr h)
      have hh : s ∈ Set.range threeStates := range_threeStates.symm ▸ hi
      obtain ⟨i, rfl⟩ := hh
      exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp [he]

private theorem obsThreeStates_left : remyGluClass (threeStates 0) = triangleClass :=
  threeClass_parallel leftEdge left_ne_loop

private theorem obsThreeStates_right : remyGluClass (threeStates 1) = triangleClass :=
  threeClass_parallel rightEdge right_ne_loop

private theorem obsThreeStates_loop : remyGluClass (threeStates 2) = pathClass := threeClass_loop

example : ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) triangleClass = 2 / 3 := by
  rw [remyObservation_apply, Fin.sum_univ_three]
  simp only [obsThreeStates_left, obsThreeStates_right, obsThreeStates_loop,
    triangleClass_ne_path, ite_true, ite_false, add_zero]
  simp only [div_eq_mul_inv, ← add_mul, one_add_one_eq_two]

example : ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) pathClass = 1 / 3 := by
  rw [remyObservation_apply, Fin.sum_univ_three]
  simp [obsThreeStates_left, obsThreeStates_right, obsThreeStates_loop,
    Ne.symm triangleClass_ne_path]

private theorem remyStep_seed :
    step (α := 2) one_lt_two le_rfl 0 startState ⟦sizeTwo⟧ = 1 := by
  rw [start_eq, step_two_binary 0 seed startState_binary]
  have he : {e : seed.G.edgeSet | ⟦graft seed (.inl e)⟧ = (⟦sizeTwo⟧ : State 2)} =
      {seedEdge} := by
    ext e
    constructor
    · intro he
      exact Set.mem_singleton_iff.mpr (Sum.inl.inj
        (graft_state_injective seed (show (⟦graft seed (.inl e)⟧ : State 2) =
          ⟦graft seed (.inl seedEdge)⟧ from he)))
    · intro he
      rw [Set.mem_singleton_iff.mp he]
      rfl
  rw [he, Set.ncard_singleton]
  simp

private theorem remyStep_left :
    step (α := 2) one_lt_two le_rfl 1 ⟦sizeTwo⟧
      ⟦graft sizeTwo (.inl leftEdge)⟧ = 1 / 3 := by
  rw [step_two_binary 1 sizeTwo sizeTwoBinary]
  have he : {e : sizeTwo.G.edgeSet | ⟦graft sizeTwo (.inl e)⟧ =
      (⟦graft sizeTwo (.inl leftEdge)⟧ : State 3)} = {leftEdge} := by
    ext e
    exact ⟨fun h => Set.mem_singleton_iff.mpr (Sum.inl.inj (graft_state_injective sizeTwo h)),
      fun h => by rw [Set.mem_singleton_iff.mp h]; rfl⟩
  rw [he, Set.ncard_singleton]
  norm_num

private noncomputable def triangleRemyHistory : (i : Fin 3) → State ((i : ℕ) + 1) :=
  Fin.snoc (Fin.snoc (Fin.cons startState (fun i : Fin 0 => i.elim0)) ⟦sizeTwo⟧)
    ⟦graft sizeTwo (.inl leftEdge)⟧

example : remyHistoryLaw 2 triangleRemyHistory = 1 / 3 := by
  rw [remyHistoryLaw_succ_apply, remyHistoryLaw_succ_apply]
  simp only [triangleRemyHistory, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  change remyHistoryLaw 0 _ * step (α := 2) one_lt_two le_rfl 0 startState ⟦sizeTwo⟧ *
    step (α := 2) one_lt_two le_rfl 1 ⟦sizeTwo⟧ ⟦graft sizeTwo (.inl leftEdge)⟧ = _
  rw [remyStep_seed, remyStep_left, remyHistoryLaw, PMF.pure_apply_self, one_mul, one_mul]

example : (planeHistoryLaw 2).map Fin.init = planeHistoryLaw 1 := planeHistoryLaw_map_init 1

example : (remyHistoryLaw 2).map Fin.init = remyHistoryLaw 1 := remyHistoryLaw_map_init 1

example : (remyHistoryLaw 2).map (fun h => h (Fin.last 2)) = law (α := 2) one_lt_two le_rfl 2 :=
  remyHistoryLaw_map_last 2

example : {s : State 3 | s.IsBinary}.ncard = 3 := by
  rw [show 3 = 2 + 1 from rfl, ncard_binary_states]
  decide

end BGWTest.RemyGluNarrow
