/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.DiscreteGluing
import BGW.Looptrees.RemyGluQuotient
import BGW.RandomGrowth.RemyLoopGlu
import BGW.StableTrees.MarchalLaw
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Representative distances and finite Rémy gluing checks. -/

namespace BGWTest.DiscreteGluingNarrow

open BGW BGW.Looptrees BGW.RandomGrowth BGW.StableTrees.Marchal
open BGW.ContinuumTrees.RealTree BGW.MetricMeasure
open scoped Classical ENNReal NNReal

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

private def seedEdge : seed.G.edgeSet :=
  ⟨s(0, 1), by change (0 : Fin 2) ≠ 1; decide⟩

private noncomputable abbrev sizeTwo : LTree 2 :=
  let T := graft seed (.inl seedEdge)
  { m := 4
    G := graftGraph seed.G (.inl seedEdge)
    tree := T.tree
    labels := T.labels
    leaf := T.leaf
    branch := T.branch }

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

private noncomputable def edgeClass : GraphIsoClass :=
  graphIsoClass (⊤ : SimpleGraph (Fin 2))

private noncomputable def triangleClass : GraphIsoClass :=
  graphIsoClass (⊤ : SimpleGraph (Fin 3))

private noncomputable def pathClass : GraphIsoClass :=
  graphIsoClass (SimpleGraph.pathGraph 3)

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

private theorem threeClass_loop :
    remyGluClass (⟦graft sizeTwo (.inl loopEdge)⟧ : State 3) = pathClass := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  have hg := h.graft loopEdge
  rw [loopCornerMatched h, growChild] at hg
  obtain ⟨φ', ψ', h', _⟩ := hg
  rw [← h'.plantedLoopClass_eq, obsChain]

private theorem threeClass_parallel (d : sizeTwo.G.edgeSet) (hd : d ≠ loopEdge) :
    remyGluClass (⟦graft sizeTwo (.inl d)⟧ : State 3) = triangleClass := by
  obtain ⟨φ, ψ, h⟩ := seedMatchTwo
  have hg := h.graft d
  rcases parallelCornerMatched h d hd with h0 | h1
  · rw [h0, growFirst] at hg
    obtain ⟨φ', ψ', h', _⟩ := hg
    rw [← h'.plantedLoopClass_eq, obsTriangle]
  · rw [h1, growLast] at hg
    obtain ⟨φ', ψ', h', _⟩ := hg
    rw [← h'.plantedLoopClass_eq, obsTriangle]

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

private def extend {n : ℕ} (T : LTree n) (j : ℕ) : Fin T.m :=
  if h : j < n + 1 then T.labels ⟨j, h⟩ else T.labels 0

private theorem extend_labels {n : ℕ} (T : LTree n) (j : Fin (n + 1)) :
    extend T j = T.labels j := dite_eq_left j.isLt

private noncomputable abbrev glueIso {n : ℕ} (T : LTree n) :=
  remyGluIsometry T (extend T) (extend_labels T)

private abbrev glued {n : ℕ} (T : LTree n) :=
  discreteGluGraph T.tree (extend T) (n + 1 : ℕ∞)

private abbrev gluedProj {n : ℕ} (T : LTree n) :=
  discreteGluProj T.tree (extend T) (n + 1 : ℕ∞)

private noncomputable def gluedGraphIso {n : ℕ} (T : LTree n) :
    glued T ≃g remyGluGraph T where
  toEquiv := (glueIso T).toEquiv
  map_rel_iff' := by
    intro u v
    change (remyGluGraph T).Adj ((glueIso T) u) ((glueIso T) v) ↔ (glued T).Adj u v
    rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj]
    have h := (glueIso T).dist_eq u v
    rw [dist_remyGlu_eq, dist_discreteGlu_eq] at h
    exact_mod_cast (show ((remyGluGraph T).dist ((glueIso T) u) ((glueIso T) v) : ℝ) = 1 ↔
      ((glued T).dist u v : ℝ) = 1 from by rw [h])

private theorem genericClass {n : ℕ} (T : LTree n) :
    graphIsoClass (glued T) = remyGluClass (⟦T⟧ : State n) := by
  rw [remyGluClass_mk, graphIsoClass_eq_iff]
  exact ⟨gluedGraphIso T⟩

example : discreteAttachment seed.G (extend seed) 0 = remyProjection seed 0 :=
  discreteAttachment_remyProjection seed (extend seed) (extend_labels seed) 0

example (u : Fin seed.m) : glueIso seed (gluedProj seed u) = toRemyGlu seed u :=
  remyGluIsometry_proj seed (extend seed) (extend_labels seed) u

private theorem seedCard : Nat.card (DiscreteGlu seed.tree (extend seed) 2) = 1 :=
  (Nat.card_congr (glueIso seed).toEquiv).trans (card_remyGluPoint seed)

private theorem seed_subsingleton :
    Subsingleton (DiscreteGlu seed.tree (extend seed) (↑(1 : ℕ) + 1 : ℕ∞)) := by
  let : Fintype (DiscreteGlu seed.tree (extend seed) (↑(1 : ℕ) + 1 : ℕ∞)) := Fintype.ofFinite _
  have h : Nat.card (DiscreteGlu seed.tree (extend seed) (↑(1 : ℕ) + 1 : ℕ∞)) ≤ 1 :=
    seedCard.le
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

example : glued seed = ⊥ := by
  let _ := seed_subsingleton
  ext a b
  rw [Subsingleton.elim b a]
  simp

example (u v : Fin seed.m) : dist (gluedProj seed u) (gluedProj seed v) = 0 := by
  let _ := seed_subsingleton
  rw [Subsingleton.elim (gluedProj seed v) (gluedProj seed u), dist_self]

example : remyGluEnds seed seedEdge = s(toRemyGlu seed 0, toRemyGlu seed 0) := by
  have h := toRemyGlu_labels_succ seed (0 : Fin 1)
  rw [remyProjection_eq_labels_zero seed 0 rfl] at h
  change toRemyGlu seed 1 = toRemyGlu seed 0 at h
  change s(toRemyGlu seed 0, toRemyGlu seed 1) = _
  rw [h]

example : graphIsoClass (glued sizeTwo) = edgeClass := (genericClass sizeTwo).trans twoClass

private theorem sizeTwo_unit :
    dist (gluedProj sizeTwo 0) (gluedProj sizeTwo (edgeMidpoint 2)) = 1 := by
  rw [← (glueIso sizeTwo).dist_eq, remyGluIsometry_proj, remyGluIsometry_proj]
  change dist oldPoint midPoint = 1
  rw [dist_remyGlu_eq, SimpleGraph.dist_eq_one_iff_adj.mpr
    ((remyGluGraph_adj_iff_ends _ _ _).mpr ⟨old_ne_mid, leftEdge, leftEnds⟩)]
  norm_num

example :
    let _ := sizeTwo.tree.connected.metricSpace
    (IdentificationQuotient.chainNNDist (gluLeft (extend sizeTwo) 3)
      (fun i : GluIndex 3 => discreteAttachment sizeTwo.G (extend sizeTwo) i.1)
      0 (edgeMidpoint 2) : ℝ) = 1 := by
  exact (dist_discreteGlu_eq_chain sizeTwo.tree (extend sizeTwo) 3
    (edgeOld 0) (edgeMidpoint 2)).symm.trans sizeTwo_unit

private theorem dist_two_of_common_neighbor {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {u v w : V} (hne : u ≠ w) (hn : ¬G.Adj u w) (hu : G.Adj u v) (hw : G.Adj v w) :
    G.dist u w = 2 := by
  have hle := SimpleGraph.dist_le (.cons hu (.cons hw .nil))
  change G.dist u w ≤ 2 at hle
  have h0 := hG.dist_eq_zero_iff.not.mpr hne
  have h1 := SimpleGraph.dist_eq_one_iff_adj.not.mpr hn
  omega

private theorem star_old_mid (u : Fin 2) : sizeTwo.G.Adj (edgeOld u) (edgeMidpoint 2) :=
  (graftGraph_inl_adj_old_mid seed.G seedEdge u).mpr (by fin_cases u <;> decide)

private theorem star_old_new (u : Fin 2) :
    sizeTwo.G.dist (edgeOld u) (edgeNewLeaf 2) = 2 :=
  dist_two_of_common_neighbor sizeTwo.tree.connected (by
      intro h
      have hv := congrArg Fin.val h
      change u.val = 3 at hv
      have := u.isLt
      omega)
    (graftGraph_inl_adj_old_new seed.G seedEdge u)
    (star_old_mid u) (graftGraph_inl_adj_mid_new seed.G seedEdge)

private theorem star_radius :
    let _ := sizeTwo.tree.connected.metricSpace
    netRadius (fun j : Fin 2 => extend sizeTwo j) = 2 := by
  let _ := sizeTwo.tree.connected.metricSpace
  have hset : {ε : ℝ | 0 < ε ∧ IsNet (fun j : Fin 2 => extend sizeTwo j) ε} = Set.Ioi 2 := by
    ext ε
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨j, hj⟩ := h (edgeNewLeaf 2)
      have hj' : extend sizeTwo j = edgeOld j := by fin_cases j <;> rfl
      change (sizeTwo.G.dist (edgeNewLeaf 2) (extend sizeTwo j) : ℝ) < ε at hj
      rw [hj', sizeTwo.G.dist_comm (u := edgeNewLeaf 2), star_old_new] at hj
      exact hj
    · intro h
      change 2 < ε at h
      refine ⟨by linarith, ?_⟩
      intro u
      fin_cases u
      · refine ⟨0, ?_⟩
        change (sizeTwo.G.dist (edgeOld 0) (edgeOld 0) : ℝ) < ε
        rw [SimpleGraph.dist_self, Nat.cast_zero]
        linarith
      · refine ⟨1, ?_⟩
        change (sizeTwo.G.dist (edgeOld 1) (edgeOld 1) : ℝ) < ε
        rw [SimpleGraph.dist_self, Nat.cast_zero]
        linarith
      · use 0
        change (sizeTwo.G.dist (edgeMidpoint 2) (edgeOld 0) : ℝ) < ε
        have hd := SimpleGraph.dist_eq_one_iff_adj.mpr (star_old_mid 0).symm
        rw [hd]
        norm_num
        linarith
      · exact ⟨0, by
          change (sizeTwo.G.dist (edgeNewLeaf 2) (edgeOld 0) : ℝ) < ε
          rw [sizeTwo.G.dist_comm (u := edgeNewLeaf 2), star_old_new]
          exact h⟩
  change sInf {ε : ℝ | 0 < ε ∧ IsNet (fun j : Fin 2 => extend sizeTwo j) ε} = 2
  rw [hset, csInf_Ioi]

example : GromovHausdorff.ghDist (DiscreteGlu sizeTwo.tree (extend sizeTwo) 2)
    (DiscreteGlu sizeTwo.tree (extend sizeTwo) 3) ≤ 4 := by
  have h := ghDist_discreteGlu_prefix_le sizeTwo.tree (extend sizeTwo) (k := 1) (N := 3)
    (by norm_num)
  rw [star_radius] at h
  norm_num at h ⊢
  exact h

example :
    let _ := sizeTwo.tree.connected.metricSpace
    GromovHausdorff.ghDist (DiscreteGlu sizeTwo.tree (extend sizeTwo) 3)
      (DiscreteGlu sizeTwo.tree (extend sizeTwo) 3) = 0 ∧
    GromovHausdorff.ghDist (DiscreteGlu sizeTwo.tree (extend sizeTwo) 3)
      (DiscreteGlu sizeTwo.tree (extend sizeTwo) 3) ≤
      2 * netRadius (fun j : Fin 3 => extend sizeTwo j) := by
  refine ⟨by simp [GromovHausdorff.ghDist], ?_⟩
  exact ghDist_discreteGlu_prefix_le sizeTwo.tree (extend sizeTwo) (k := 2) (N := 3)
    (by norm_num)

private noncomputable def genericObs (i : Fin 3) : GraphIsoClass :=
  graphIsoClass (glued (graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i))))

private theorem genericObs_eq (i : Fin 3) : genericObs i = remyGluClass (threeStates i) :=
  genericClass _

example (i : Fin 3) :
    genericObs i = ![triangleClass, triangleClass, pathClass] i ∧
    law (α := 2) one_lt_two le_rfl 2 (threeStates i) = 1 / 3 := by
  refine ⟨?_, lawThreeUniform _ (threeStates_binary i)⟩
  rw [genericObs_eq]
  fin_cases i
  · exact obsThreeStates_left
  · exact obsThreeStates_right
  · exact obsThreeStates_loop

example (e : sizeTwo.G.edgeSet) :
    step (α := 2) one_lt_two le_rfl 1 ⟦sizeTwo⟧ ⟦graft sizeTwo (.inl e)⟧ = 1 / 3 := by
  rw [step_two_binary 1 sizeTwo sizeTwoBinary]
  have h : {d : sizeTwo.G.edgeSet | ⟦graft sizeTwo (.inl d)⟧ =
      (⟦graft sizeTwo (.inl e)⟧ : State 3)} = {e} := by
    ext d
    exact ⟨fun hd => Set.mem_singleton_iff.mpr (Sum.inl.inj (graft_state_injective sizeTwo hd)),
      fun hd => by rw [Set.mem_singleton_iff.mp hd]; rfl⟩
  rw [h, Set.ncard_singleton]
  norm_num

example : Metric.diam (Set.univ :
    Set (DiscreteGlu (graft sizeTwo (.inl loopEdge)).tree
      (extend (graft sizeTwo (.inl loopEdge))) 4)) = 2 := by
  let T := graft sizeTwo (.inl loopEdge)
  let G := glued T
  change Metric.diam (Set.univ :
    Set (DiscreteGlu T.tree (extend T) (↑(2 + 1 : ℕ) + 1 : ℕ∞))) = 2
  have hc : graphIsoClass G = pathClass := (genericClass T).trans threeClass_loop
  obtain ⟨e⟩ := (graphIsoClass_eq_iff G (SimpleGraph.pathGraph 3)).mp hc
  let a := e.symm (0 : Fin 3)
  let b := e.symm (1 : Fin 3)
  let c := e.symm (2 : Fin 3)
  have h01 : G.Adj a b := e.symm.map_rel_iff.mpr (SimpleGraph.pathGraph_adj.mpr (by decide))
  have h12 : G.Adj b c := e.symm.map_rel_iff.mpr (SimpleGraph.pathGraph_adj.mpr (by decide))
  have h02 : ¬G.Adj a c := fun h =>
    (by rw [SimpleGraph.pathGraph_adj]; decide : ¬(SimpleGraph.pathGraph 3).Adj 0 2)
      (e.symm.map_rel_iff.mp h)
  have hne : a ≠ c := e.symm.injective.ne (by decide)
  have d01 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
  have d12 := SimpleGraph.dist_eq_one_iff_adj.mpr h12
  have d02 : G.dist a c = 2 :=
    dist_two_of_common_neighbor (discreteGluGraph_connected T.tree _ _) hne h02 h01 h12
  have d10 := (G.dist_comm (u := b) (v := a)).trans d01
  have d21 := (G.dist_comm (u := c) (v := b)).trans d12
  have d20 := (G.dist_comm (u := c) (v := a)).trans d02
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro u _ v _
    obtain ⟨i, rfl⟩ := e.symm.surjective u
    obtain ⟨j, rfl⟩ := e.symm.surjective v
    rw [dist_discreteGlu_eq]
    change (G.dist (e.symm i) (e.symm j) : ℝ) ≤ 2
    fin_cases i <;> fin_cases j <;> norm_num [show e.symm (0 : Fin 3) = a from rfl,
      show e.symm (1 : Fin 3) = b from rfl, show e.symm (2 : Fin 3) = c from rfl,
      d01, d12, d02, d10, d21, d20]
  · have h := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (Set.mem_univ a) (Set.mem_univ c)
    rw [dist_discreteGlu_eq] at h
    change (G.dist a c : ℝ) ≤ _ at h
    simpa [d02] using h

private theorem generic_mass (x : GraphIsoClass) :
    ((law (α := 2) one_lt_two le_rfl 2).map remyGluClass) x =
      ∑ i : Fin 3, if x = genericObs i then (1 : ℝ≥0∞) / 3 else 0 := by
  simpa only [genericObs_eq] using remyObservation_apply x

example :
    (∑ i : Fin 3, if triangleClass = genericObs i then (1 : ℝ≥0∞) / 3 else 0) = 2 / 3 := by
  rw [← generic_mass, remyObservation_apply, Fin.sum_univ_three]
  simp only [obsThreeStates_left, obsThreeStates_right, obsThreeStates_loop,
    triangleClass_ne_path, ite_true, ite_false, add_zero]
  simp only [div_eq_mul_inv, ← add_mul, one_add_one_eq_two]

example :
    (∑ i : Fin 3, if pathClass = genericObs i then (1 : ℝ≥0∞) / 3 else 0) = 1 / 3 := by
  rw [← generic_mass, remyObservation_apply, Fin.sum_univ_three]
  simp [obsThreeStates_left, obsThreeStates_right, obsThreeStates_loop,
    Ne.symm triangleClass_ne_path]

example (i : Fin 3) (u v : Fin (graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i))).m)
    (h : (glued (graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i)))).Adj
      (gluedProj _ u) (gluedProj _ v)) :
    let T := graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i))
    let _ := T.tree.connected.metricSpace
    (IdentificationQuotient.chainNNDist (gluLeft (extend T) 4)
      (fun j : GluIndex 4 => discreteAttachment T.G (extend T) j.1) u v : ℝ) = 1 ∧
      (glued T).dist (gluedProj T u) (gluedProj T v) = 1 := by
  let T := graft sizeTwo (.inl (![leftEdge, rightEdge, loopEdge] i))
  let _ := T.tree.connected.metricSpace
  have hd := SimpleGraph.dist_eq_one_iff_adj.mpr h
  refine ⟨?_, hd⟩
  rw [← dist_discreteGlu_eq_chain T.tree, dist_discreteGlu_eq]
  exact_mod_cast hd

private theorem eqvGen_respects {V W : Type*} {r : V → V → Prop} (f : V → W)
    (hf : ∀ a b, r a b → f a = f b) {a b : V} (h : Relation.EqvGen r a b) : f a = f b := by
  induction h with
  | rel a b hab => exact hf a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def prefixCode : Fin 4 → Fin 3 := ![0, 0, 1, 2]

private noncomputable abbrev prefixProj := discreteGluProj sizeTwo.tree (extend sizeTwo) 2

private theorem prefix_pair : prefixProj (edgeOld 1) = prefixProj (edgeOld 0) := by
  have h := discreteGluProj_label_eq sizeTwo.tree (extend sizeTwo)
    ((gluIndexEquivFin 1).symm 0)
  change prefixProj (edgeOld 1) =
    prefixProj (discreteAttachment sizeTwo.G (extend sizeTwo) 0) at h
  rw [discreteAttachment_zero sizeTwo.G sizeTwo.tree] at h
  exact h

private theorem prefixCode_respects {u v : Fin 4} (h : prefixProj u = prefixProj v) :
    prefixCode u = prefixCode v := by
  apply eqvGen_respects prefixCode ?_ ((discreteGluProj_eq_iff _ _ _ _ _).mp h)
  rintro a b ⟨i, rfl, rfl⟩
  have hi : i.1 = 0 := by
    let j := gluIndexEquivFin 1 i
    change j.val = 0
    have := j.isLt
    omega
  rw [hi, discreteAttachment_zero sizeTwo.G sizeTwo.tree]
  rfl

private theorem prefixCode_exact {u v : Fin 4} (h : prefixCode u = prefixCode v) :
    prefixProj u = prefixProj v := by
  fin_cases u <;> fin_cases v <;>
    first | rfl | exact prefix_pair | exact prefix_pair.symm | (exfalso; revert h; decide)

private noncomputable def prefixEquiv : DiscreteGlu sizeTwo.tree (extend sizeTwo) 2 ≃ Fin 3 :=
  Equiv.ofBijective (Quotient.lift prefixCode (fun _ _ h =>
    prefixCode_respects (Quotient.sound h))) ⟨by
    intro u v
    obtain ⟨a, rfl⟩ := discreteGluProj_surjective _ _ _ u
    obtain ⟨b, rfl⟩ := discreteGluProj_surjective _ _ _ v
    intro h
    exact prefixCode_exact (show prefixCode a = prefixCode b from h), by
    intro j
    fin_cases j
    · exact ⟨prefixProj 0, rfl⟩
    · exact ⟨prefixProj 2, rfl⟩
    · exact ⟨prefixProj 3, rfl⟩⟩

private theorem star_adj (u v : Fin 4) :
    (graftGraph (⊤ : SimpleGraph (Fin 2)) (.inl seedEdge)).Adj u v ↔
      (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2) := by
  have h02 := star_old_mid 0
  have h12 := star_old_mid 1
  have h23 := graftGraph_inl_adj_mid_new seed.G seedEdge
  have h01 : ¬sizeTwo.G.Adj (edgeOld 0) (edgeOld 1) := by
    intro h
    exact ((graftGraph_inl_adj_old_old seed.G seedEdge 0 1).mp h).2 rfl
  have h03 : ¬sizeTwo.G.Adj (edgeOld 0) (edgeNewLeaf 2) :=
    graftGraph_inl_adj_old_new seed.G seedEdge 0
  have h13 : ¬sizeTwo.G.Adj (edgeOld 1) (edgeNewLeaf 2) :=
    graftGraph_inl_adj_old_new seed.G seedEdge 1
  have h10 := fun h : sizeTwo.G.Adj 1 0 => h01 h.symm
  have h30 := fun h : sizeTwo.G.Adj 3 0 => h03 h.symm
  have h31 := fun h : sizeTwo.G.Adj 3 1 => h13 h.symm
  change sizeTwo.G.Adj 0 2 at h02
  change sizeTwo.G.Adj 1 2 at h12
  change sizeTwo.G.Adj 2 3 at h23
  change ¬sizeTwo.G.Adj 0 1 at h01
  change ¬sizeTwo.G.Adj 0 3 at h03
  change ¬sizeTwo.G.Adj 1 3 at h13
  fin_cases u <;> fin_cases v <;> simp
  all_goals first
    | exact h02
    | exact h02.symm
    | exact h12
    | exact h12.symm
    | exact h23
    | exact h23.symm
    | exact h01
    | exact h10
    | exact h03
    | exact h30
    | exact h13
    | exact h31

example :
    Nonempty (discreteGluGraph sizeTwo.tree (extend sizeTwo) 2 ≃g SimpleGraph.pathGraph 3) := by
  have he (u : Fin 4) : prefixEquiv (prefixProj u) = prefixCode u := rfl
  have hmap : sizeTwo.G.map prefixCode = SimpleGraph.pathGraph 3 := by
    ext a b
    change (a ≠ b ∧ ∃ u v : Fin 4,
      (graftGraph (⊤ : SimpleGraph (Fin 2)) (.inl seedEdge)).Adj u v ∧
        prefixCode u = a ∧ prefixCode v = b) ↔ _
    simp only [star_adj, SimpleGraph.pathGraph_adj]
    fin_cases a <;> fin_cases b <;> decide
  have h : (discreteGluGraph sizeTwo.tree (extend sizeTwo) 2).map prefixEquiv =
      SimpleGraph.pathGraph 3 := by
    unfold discreteGluGraph
    rw [SimpleGraph.map_map, show prefixEquiv ∘ prefixProj = prefixCode from funext he, hmap]
  rw [← h]
  exact ⟨SimpleGraph.Iso.map prefixEquiv _⟩

private abbrev five := SimpleGraph.pathGraph 5
private theorem fiveTree : five.IsTree := SimpleGraph.isTree_pathGraph_add_one 4
private def fiveLabels (j : ℕ) : Fin 5 := if j = 0 then 0 else if j = 1 then 4 else 1
private abbrev fiveProj := discreteGluProj fiveTree fiveLabels 3
private abbrev fiveGlu := discreteGluGraph fiveTree fiveLabels 3

private theorem five_edge (a b : Fin 5) (h : a.val + 1 = b.val) : five.Adj a b :=
  SimpleGraph.pathGraph_adj.mpr (Or.inl h)

private theorem dist_path_lower {n : ℕ} (h : (SimpleGraph.pathGraph n).Connected)
    (u v : Fin n) : |(u.val : ℝ) - (v.val : ℝ)| ≤ (SimpleGraph.pathGraph n).dist u v := by
  apply (h u v).abs_sub_le_dist
  intro a b hab
  rw [abs_le]
  rcases SimpleGraph.pathGraph_adj.mp hab with h | h <;> exact_mod_cast
    (show (-1 : ℤ) ≤ (a.val : ℤ) - b.val ∧ (a.val : ℤ) - b.val ≤ 1 by omega)

private theorem five_attach_one : discreteAttachment five fiveLabels 1 = 1 := by
  change discreteSpanProjection five fiveLabels 1 1 = 1
  apply discreteSpanProjection_of_mem fiveTree
  refine ⟨0, 1, ?_⟩
  change five.dist 0 1 + five.dist 1 4 = five.dist 0 4
  have h01 := SimpleGraph.dist_eq_one_iff_adj.mpr (five_edge 0 1 rfl)
  have h14 := SimpleGraph.dist_le (.cons (five_edge 1 2 rfl)
    (.cons (five_edge 2 3 rfl) (.cons (five_edge 3 4 rfl) .nil)))
  change five.dist 1 4 ≤ 3 at h14
  have h04 := dist_path_lower fiveTree.connected 0 4
  rw [show (0 : Fin 5).val = 0 from rfl, show (4 : Fin 5).val = 4 from rfl] at h04
  norm_num at h04
  have h04' : 4 ≤ five.dist 0 4 := by exact_mod_cast h04
  have ht := fiveTree.connected.dist_triangle (u := 0) (v := 1) (w := 4)
  omega

private def fiveCode (u : Fin 5) : ℕ := if u = 4 then 0 else u.val

private theorem fiveCode_respects {u v : Fin 5} (h : fiveProj u = fiveProj v) :
    fiveCode u = fiveCode v := by
  apply eqvGen_respects fiveCode ?_ ((discreteGluProj_eq_iff _ _ _ _ _).mp h)
  rintro a b ⟨i, rfl, rfl⟩
  generalize hj : gluIndexEquivFin 2 i = j
  have hi : j.val = i.val := (congrArg Fin.val hj).symm
  fin_cases j
  · have h : i.val = 0 := hi.symm
    rw [h, discreteAttachment_zero five fiveTree]
    rfl
  · have h : i.val = 1 := hi.symm
    rw [h, five_attach_one]
    rfl

private theorem five_close : fiveProj 4 = fiveProj 0 := by
  have h := discreteGluProj_label_eq fiveTree fiveLabels ((gluIndexEquivFin 2).symm 0)
  change fiveProj 4 = fiveProj (discreteAttachment five fiveLabels 0) at h
  simpa [discreteAttachment_zero five fiveTree, fiveLabels] using h

private theorem five_adj {u v : Fin 5} (h : five.Adj u v) (hne : fiveCode u ≠ fiveCode v) :
    fiveGlu.Adj (fiveProj u) (fiveProj v) :=
  SimpleGraph.map_adj_apply' h (fun he => hne (fiveCode_respects he))

example : dist (fiveProj 0) (fiveProj 4) = 0 := by rw [five_close, dist_self]

example : dist (fiveProj 0) (fiveProj 2) = 2 := by
  have hn : ¬fiveGlu.Adj (fiveProj 0) (fiveProj 2) := by
    rintro ⟨_, u, v, huv, hu, hv⟩
    have hcu := fiveCode_respects hu
    have hcv := fiveCode_respects hv
    rw [SimpleGraph.pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> revert hcu hcv huv <;> decide
  rw [dist_discreteGlu_eq, dist_two_of_common_neighbor (discreteGluGraph_connected _ _ _)
    (fun h => (by decide : fiveCode 0 ≠ fiveCode 2) (fiveCode_respects h)) hn
    (five_adj (five_edge 0 1 rfl) (by decide)) (five_adj (five_edge 1 2 rfl) (by decide))]
  norm_num

example : dist (fiveProj 0) (fiveProj 1) = 1 ∧ dist (fiveProj 0) (fiveProj 3) = 1 := by
  have h01 := SimpleGraph.dist_eq_one_iff_adj.mpr (five_adj (five_edge 0 1 rfl) (by decide))
  have h43 := SimpleGraph.dist_eq_one_iff_adj.mpr
    (five_adj (five_edge 3 4 rfl).symm (by decide))
  rw [five_close] at h43
  exact ⟨by rw [dist_discreteGlu_eq, h01]; norm_num,
    by rw [dist_discreteGlu_eq, h43]; norm_num⟩

private theorem zero_injective : Function.Injective (discreteGluProj fiveTree fiveLabels 0) := by
  intro u v h
  apply eqvGen_respects id ?_ ((discreteGluProj_eq_iff _ _ _ _ _).mp h)
  rintro a b ⟨i, _, _⟩
  exact (not_lt_zero i.2).elim

example : Nonempty (five ≃g discreteGluGraph fiveTree fiveLabels 0) := by
  let e := Equiv.ofBijective (discreteGluProj fiveTree fiveLabels 0)
    ⟨zero_injective, discreteGluProj_surjective fiveTree fiveLabels 0⟩
  exact ⟨SimpleGraph.Iso.map e five⟩

example (u v : Fin 5) :
    fiveProj u = fiveProj v ↔ Relation.EqvGen (discreteGluRel five fiveLabels 3) u v :=
  discreteGluProj_eq_iff _ _ _ _ _

example :
    letI := fiveTree.connected.metricSpace
    IdentificationQuotient.chainNNDist (gluLeft fiveLabels 3)
      (fun i : GluIndex 3 => discreteAttachment five fiveLabels i.1) 4 0 = 0 := by
  rw [dist_discreteGluProj_eq_zero_iff fiveTree]
  exact (discreteGluProj_eq_iff _ _ _ _ _).mp five_close

example : discreteSpan five fiveLabels 0 = {fiveLabels 0} := by
  ext u
  constructor
  · rintro ⟨j, k, h⟩
    have hj : j.val = 0 := by have := j.isLt; omega
    have hk : k.val = 0 := by have := k.isLt; omega
    rw [hj, hk, SimpleGraph.dist_self] at h
    exact fiveTree.connected.dist_eq_zero_iff.mp (by omega)
  · rintro (rfl : u = fiveLabels 0)
    exact label_zero_mem_discreteSpan _ _ _

example : discreteAttachment five (fun _ => (2 : Fin 5)) 3 = 2 :=
  discreteSpanProjection_of_mem fiveTree _ _ (label_zero_mem_discreteSpan _ _ _)

example : Subsingleton (DiscreteGlu (SimpleGraph.isTree_pathGraph_add_one 0)
    (fun _ => (0 : Fin 1)) ⊤) := by
  constructor
  intro u v
  obtain ⟨a, rfl⟩ := discreteGluProj_surjective _ _ _ u
  obtain ⟨b, rfl⟩ := discreteGluProj_surjective _ _ _ v
  rw [(Fin.eq_zero a).trans (Fin.eq_zero b).symm]

private abbrev disconnected := SimpleGraph.edge (0 : Fin 3) 1
private def disconnectedLabels (j : ℕ) : Fin 3 := if j = 0 then 0 else 1

private theorem isolated : disconnected.neighborSet 2 = ∅ := by
  ext v
  simp [SimpleGraph.edge_adj]

example : discreteAttachment disconnected disconnectedLabels 0 = 2 := by
  have h01 : disconnected.dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [SimpleGraph.edge_adj])
  have h21 : disconnected.dist 2 1 = 0 := SimpleGraph.dist_eq_zero_of_not_reachable
    (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (by decide) isolated)
  have h2 : (2 : Fin 3) ∈ discreteSpan disconnected disconnectedLabels 0 := by
    have h20 : disconnected.dist 2 0 = 0 := SimpleGraph.dist_eq_zero_of_not_reachable
      (SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (by decide) isolated)
    refine ⟨0, 0, ?_⟩
    change disconnected.dist 0 2 + disconnected.dist 2 0 = disconnected.dist 0 0
    rw [disconnected.dist_comm (u := (0 : Fin 3)) (v := 2), h20]
    simp
  have hmin := dist_discreteSpanProjection_le disconnected disconnectedLabels 0
    (u := (1 : Fin 3)) h2
  have hmem := discreteSpanProjection_mem disconnected disconnectedLabels 0 (1 : Fin 3)
  let a := discreteAttachment disconnected disconnectedLabels 0
  change disconnected.dist a 1 ≤ disconnected.dist 2 1 at hmin
  change a ∈ discreteSpan disconnected disconnectedLabels 0 at hmem
  obtain ⟨j, k, hspan⟩ := hmem
  have hj : j.val = 0 := by have := j.isLt; omega
  have hk : k.val = 0 := by have := k.isLt; omega
  rw [hj, hk] at hspan
  change disconnected.dist 0 a + disconnected.dist a 0 = disconnected.dist 0 0 at hspan
  rw [SimpleGraph.dist_self] at hspan
  rw [h21] at hmin
  change a = 2
  generalize a = b at hspan hmin ⊢
  fin_cases b
  · change disconnected.dist 0 1 ≤ 0 at hmin
    omega
  · change disconnected.dist 0 1 + disconnected.dist 1 0 = 0 at hspan
    omega
  · rfl

end BGWTest.DiscreteGluingNarrow
