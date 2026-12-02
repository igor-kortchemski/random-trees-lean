/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.RemyProcess
import BGW.StableTrees.MarchalLawRigidity

/-!
# Narrow consumer of the infinite Rémy and plane processes

The examples check the size-two corner transition, the first three finite-history laws, the
nonzero cycle/path prefix masses, the probability and measurability instances, and the final
whole-sequence equality.
-/

@[expose] public section

namespace BGW.RandomGrowth

open BGW.Looptrees BGW.StableTrees
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open scoped BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.planeTreeMeasurableSingletonClass
  BGW.RandomGrowth.remyStateMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSingletonClass
  BGW.RandomGrowth.remyStateFinite
  BGW.RandomGrowth.graphIsoClassMeasurableSpace

private abbrev two : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private abbrev fork : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private abbrev chain : PlaneTree := PlaneTree.node [two]

private def rootCorner (j : Fin 2) : PlaneCorner two :=
  ⟨⟨[], PlaneTree.isVertex_nil _⟩, j⟩

private def rootFirst : PlaneCorner two := rootCorner 0

private def rootLast : PlaneCorner two := rootCorner 1

private def childCorner : PlaneCorner two :=
  ⟨⟨[0], by simp [two, PlaneTree.IsVertex, PlaneTree.leaf]⟩, 0⟩

private theorem rootFirst_ne_rootLast : rootFirst ≠ rootLast := by
  intro h
  have hc := congrArg (fun c : PlaneCorner two => (c.2 : ℕ)) h
  change (0 : ℕ) = 1 at hc
  norm_num at hc

private theorem rootFirst_ne_childCorner : rootFirst ≠ childCorner := by
  intro h
  have hc := congrArg (fun c : PlaneCorner two => c.1.1) h
  norm_num [rootFirst, childCorner, rootCorner] at hc

private theorem rootLast_ne_childCorner : rootLast ≠ childCorner := by
  intro h
  have hc := congrArg (fun c : PlaneCorner two => c.1.1) h
  norm_num [rootLast, childCorner, rootCorner] at hc

private theorem graft_rootFirst : planeGraft two rootFirst = fork := by
  rfl

private theorem graft_rootLast : planeGraft two rootLast = fork := by
  rfl

private theorem graft_childCorner : planeGraft two childCorner = chain := by
  rfl

private theorem corner_two_cases (c : PlaneCorner two) :
    c = rootFirst ∨ c = rootLast ∨ c = childCorner := by
  obtain ⟨⟨u, hu⟩, j⟩ := c
  have hmem : u ∈ two.vertices := (PlaneTree.mem_vertices_iff two u).mpr hu
  change u ∈ ([[], [0]] : List (List ℕ)) at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · have hjlt := j.isLt
    change (j : ℕ) < 2 at hjlt
    have hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    rcases hj with hj | hj
    · have hj' : j = 0 := Fin.ext hj
      subst j
      exact Or.inl rfl
    · have hj' : j = 1 := Fin.ext hj
      subst j
      exact Or.inr (Or.inl rfl)
  · have hjlt := j.isLt
    change (j : ℕ) < 1 at hjlt
    have hj : (j : ℕ) = 0 := by omega
    have hj' : j = 0 := Fin.ext hj
    subst j
    exact Or.inr (Or.inr rfl)

private theorem chain_ne_fork : chain ≠ fork := by
  intro h
  have hc := congrArg PlaneTree.rootDegree h
  norm_num [chain, fork, two, PlaneTree.rootDegree] at hc

private theorem forkCorners : {c : PlaneCorner two | planeGraft two c = fork} =
    {rootFirst, rootLast} := by
  ext c
  rcases corner_two_cases c with rfl | rfl | rfl
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _
      exact graft_rootFirst
  · constructor
    · intro _
      exact Or.inr rfl
    · intro _
      exact graft_rootLast
  · constructor
    · intro h
      change planeGraft two childCorner = fork at h
      rw [graft_childCorner] at h
      exact (chain_ne_fork h).elim
    · intro h
      rcases h with h | h
      · exact (rootFirst_ne_childCorner h.symm).elim
      · exact (rootLast_ne_childCorner h.symm).elim

private theorem chainCorners : {c : PlaneCorner two | planeGraft two c = chain} =
    {childCorner} := by
  ext c
  rcases corner_two_cases c with rfl | rfl | rfl
  · constructor
    · intro h
      change planeGraft two rootFirst = chain at h
      rw [graft_rootFirst] at h
      exact (chain_ne_fork h.symm).elim
    · intro h
      exact (rootFirst_ne_childCorner h).elim
  · constructor
    · intro h
      change planeGraft two rootLast = chain at h
      rw [graft_rootLast] at h
      exact (chain_ne_fork h.symm).elim
    · intro h
      exact (rootLast_ne_childCorner h).elim
  · constructor
    · intro _
      rfl
    · intro _
      exact graft_childCorner

private def rawTwoHistory : Π _i : Finset.Iic 1, PlaneTree :=
  fun i => if (i : ℕ) = 0 then PlaneTree.leaf else two

example : planeStepKernel 1 rawTwoHistory {fork} = 2 / 3 := by
  rw [planeStepKernel_apply]
  have hlast : rawTwoHistory ⟨1, by simp⟩ = two := by simp [rawTwoHistory]
  rw [hlast, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), planeStep_apply,
    forkCorners, Set.ncard_pair rootFirst_ne_rootLast]
  norm_num [two, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]

example : planeStepKernel 1 rawTwoHistory {chain} = 1 / 3 := by
  rw [planeStepKernel_apply]
  have hlast : rawTwoHistory ⟨1, by simp⟩ = two := by simp [rawTwoHistory]
  rw [hlast, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), planeStep_apply,
    chainCorners]
  norm_num [two, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]

example : planeProcessLaw.map (planeHistory 0) = (planeHistoryLaw 0).toMeasure :=
  planeProcessLaw_map_history 0

example : planeProcessLaw.map (planeHistory 1) = (planeHistoryLaw 1).toMeasure :=
  planeProcessLaw_map_history 1

example : planeProcessLaw.map (planeHistory 2) = (planeHistoryLaw 2).toMeasure :=
  planeProcessLaw_map_history 2

example : remyProcessLaw.map (remyHistory 0) = (remyHistoryLaw 0).toMeasure :=
  remyProcessLaw_map_history 0

example : remyProcessLaw.map (remyHistory 1) = (remyHistoryLaw 1).toMeasure :=
  remyProcessLaw_map_history 1

example : remyProcessLaw.map (remyHistory 2) = (remyHistoryLaw 2).toMeasure :=
  remyProcessLaw_map_history 2

example : planeProcessLaw.map (planeHistory 0) =
    (PMF.pure (fun _ : Fin 1 => PlaneTree.leaf)).toMeasure := by
  simpa [planeHistoryLaw] using planeProcessLaw_map_history 0

example : remyProcessLaw.map (remyHistory 0) =
    (PMF.pure (Fin.cons (α := fun i : Fin 1 => Marchal.State ((i : ℕ) + 1))
      Marchal.startState (fun i => i.elim0))).toMeasure := by
  simpa [remyHistoryLaw] using remyProcessLaw_map_history 0

example :
    (planeProcessLaw.map (planeHistory 1)).map (Fin.init (α := fun _ => PlaneTree)) =
      planeProcessLaw.map (planeHistory 0) := by
  rw [planeProcessLaw_map_history, planeProcessLaw_map_history,
    PMF.toMeasure_map _ _ (measurable_of_countable _), planeHistoryLaw_map_init]

example :
    (planeProcessLaw.map (planeHistory 2)).map (Fin.init (α := fun _ => PlaneTree)) =
      planeProcessLaw.map (planeHistory 1) := by
  rw [planeProcessLaw_map_history, planeProcessLaw_map_history,
    PMF.toMeasure_map _ _ (measurable_of_countable _), planeHistoryLaw_map_init]


example :
    (remyProcessLaw.map (remyHistory 1)).map
      (Fin.init (α := fun i : Fin 2 => Marchal.State ((i : ℕ) + 1))) =
        remyProcessLaw.map (remyHistory 0) := by
  rw [remyProcessLaw_map_history, remyProcessLaw_map_history,
    PMF.toMeasure_map _ _ (measurable_of_countable _), remyHistoryLaw_map_init]

example :
    (remyProcessLaw.map (remyHistory 2)).map
      (Fin.init (α := fun i : Fin 3 => Marchal.State ((i : ℕ) + 1))) =
        remyProcessLaw.map (remyHistory 1) := by
  rw [remyProcessLaw_map_history, remyProcessLaw_map_history,
    PMF.toMeasure_map _ _ (measurable_of_countable _), remyHistoryLaw_map_init]

example : IsMarkovKernel (planeStepKernel 1) := by
  infer_instance

example : IsMarkovKernel (remyStepKernel 1) := by
  infer_instance

example : IsProbabilityMeasure planeProcessLaw := by
  infer_instance

example : IsProbabilityMeasure remyProcessLaw := by
  infer_instance

example (k : ℕ) : Measurable (planeHistory k) := measurable_planeHistory k

example (k : ℕ) : Measurable (remyHistory k) := measurable_remyHistory k

example : Measurable plantedLoopSequence := measurable_plantedLoopSequence

example : Measurable remyGluSequence := measurable_remyGluSequence

example (k : ℕ) : Measurable (graphClassHistory k) := measurable_graphClassHistory k

example : planeProcessLaw.map plantedLoopSequence = remyProcessLaw.map remyGluSequence :=
  loopGlu_processLaw_eq

private noncomputable def K₁ : GraphIsoClass :=
  graphIsoClass (SimpleGraph.completeGraph (Fin 1))

private noncomputable def K₂ : GraphIsoClass :=
  graphIsoClass (SimpleGraph.completeGraph (Fin 2))

private noncomputable def K₃ : GraphIsoClass :=
  graphIsoClass (SimpleGraph.completeGraph (Fin 3))

private noncomputable def P₃ : GraphIsoClass := graphIsoClass (SimpleGraph.pathGraph 3)

private def twoRoot : LoopPrimePoint two :=
  ⟨⟨[], by simp [PlaneTree.IsVertex]⟩⟩

private def twoChild : LoopPrimePoint two :=
  ⟨⟨[0], by simp [two, PlaneTree.IsVertex, PlaneTree.leaf]⟩⟩

private theorem twoRoot_ne_twoChild : twoRoot ≠ twoChild := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint two => x.val.1) h
  simp [twoRoot, twoChild] at ha

private theorem two_root_child_adj : (loopPrimeGraph two).Adj twoRoot twoChild := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint two => x.val.1) h
  simp [twoRoot, twoChild] at ha

private theorem two_point_cases (x : LoopPrimePoint two) : x = twoRoot ∨ x = twoChild := by
  obtain ⟨⟨u, hu⟩⟩ := x
  have hmem : u ∈ two.vertices := (PlaneTree.mem_vertices_iff two u).mpr hu
  change u ∈ ([[], [0]] : List (List ℕ)) at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem loopPrimeGraph_two_complete : loopPrimeGraph two = ⊤ := by
  ext x y
  rcases two_point_cases x with rfl | rfl <;> rcases two_point_cases y with rfl | rfl
  · simp
  · simp [two_root_child_adj, twoRoot_ne_twoChild]
  · simp [two_root_child_adj.symm, twoRoot_ne_twoChild.symm]
  · simp

private def forkRoot : LoopPrimePoint fork :=
  ⟨⟨[], by simp [PlaneTree.IsVertex]⟩⟩

private def forkLeft : LoopPrimePoint fork :=
  ⟨⟨[0], by simp [fork, PlaneTree.IsVertex, PlaneTree.leaf]⟩⟩

private def forkRight : LoopPrimePoint fork :=
  ⟨⟨[1], by simp [fork, PlaneTree.IsVertex, PlaneTree.leaf]⟩⟩

private def chainRoot : LoopPrimePoint chain :=
  ⟨⟨[], by simp [PlaneTree.IsVertex]⟩⟩

private def chainRight : LoopPrimePoint chain :=
  ⟨⟨[0, 0], by simp [chain, two, PlaneTree.IsVertex, PlaneTree.leaf]⟩⟩

private theorem chainRoot_ne_chainRight : chainRoot ≠ chainRight := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint chain => x.val.1) h
  simp [chainRoot, chainRight] at ha

private theorem forkRoot_ne_forkLeft : forkRoot ≠ forkLeft := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkRoot, forkLeft] at ha

private theorem forkRoot_ne_forkRight : forkRoot ≠ forkRight := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkRoot, forkRight] at ha

private theorem forkLeft_ne_forkRight : forkLeft ≠ forkRight := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkLeft, forkRight] at ha

private theorem fork_root_left_adj : (loopPrimeGraph fork).Adj forkRoot forkLeft := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkRoot, forkLeft] at ha

private theorem fork_root_right_adj : (loopPrimeGraph fork).Adj forkRoot forkRight := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨by decide, rfl⟩))⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkRoot, forkRight] at ha

private theorem fork_left_right_adj : (loopPrimeGraph fork).Adj forkLeft forkRight := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint fork => x.val.1) h
  simp [forkLeft, forkRight] at ha

private theorem fork_point_cases (x : LoopPrimePoint fork) :
    x = forkRoot ∨ x = forkLeft ∨ x = forkRight := by
  obtain ⟨⟨u, hu⟩⟩ := x
  have hmem : u ∈ fork.vertices := (PlaneTree.mem_vertices_iff fork u).mpr hu
  change u ∈ ([[], [0], [1]] : List (List ℕ)) at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem loopPrimeGraph_fork_complete : loopPrimeGraph fork = ⊤ := by
  ext x y
  rcases fork_point_cases x with rfl | rfl | rfl <;>
    rcases fork_point_cases y with rfl | rfl | rfl
  · simp
  · simp [fork_root_left_adj, forkRoot_ne_forkLeft]
  · simp [fork_root_right_adj, forkRoot_ne_forkRight]
  · simp [fork_root_left_adj.symm, forkRoot_ne_forkLeft.symm]
  · simp
  · simp [fork_left_right_adj, forkLeft_ne_forkRight]
  · simp [fork_root_right_adj.symm, forkRoot_ne_forkRight.symm]
  · simp [fork_left_right_adj.symm, forkLeft_ne_forkRight.symm]
  · simp

private def chainMid : LoopPrimePoint chain :=
  ⟨⟨[0], by simp [chain, two, PlaneTree.IsVertex, PlaneTree.leaf]⟩⟩

private theorem chainRoot_ne_chainMid : chainRoot ≠ chainMid := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint chain => x.val.1) h
  simp [chainRoot, chainMid] at ha

private theorem chainMid_ne_chainRight : chainMid ≠ chainRight := by
  intro h
  have ha := congrArg (fun x : LoopPrimePoint chain => x.val.1) h
  simp [chainMid, chainRight] at ha

private theorem chain_root_mid_adj : (loopPrimeGraph chain).Adj chainRoot chainMid := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint chain => x.val.1) h
  simp [chainRoot, chainMid] at ha

private theorem chain_mid_right_adj : (loopPrimeGraph chain).Adj chainMid chainRight := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun x : LoopPrimePoint chain => x.val.1) h
  simp [chainMid, chainRight] at ha

private theorem chain_point_cases (x : LoopPrimePoint chain) :
    x = chainRoot ∨ x = chainMid ∨ x = chainRight := by
  obtain ⟨⟨u, hu⟩⟩ := x
  have hmem : u ∈ chain.vertices := (PlaneTree.mem_vertices_iff chain u).mpr hu
  change u ∈ ([[], [0], [0, 0]] : List (List ℕ)) at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private noncomputable def chainPointEquiv : LoopPrimePoint chain ≃ Fin 3 := by
  classical
  exact
    { toFun := fun x => if x = chainRoot then 0 else if x = chainMid then 1 else 2
      invFun := ![chainRoot, chainMid, chainRight]
      left_inv := by
        intro x
        rcases chain_point_cases x with rfl | rfl | rfl
        · simp
        · simp [chainRoot_ne_chainMid.symm]
        · simp [chainRoot_ne_chainRight.symm, chainMid_ne_chainRight.symm]
      right_inv := by
        intro i
        fin_cases i <;>
          simp [chainRoot_ne_chainMid.symm, chainRoot_ne_chainRight.symm,
            chainMid_ne_chainRight.symm] }

private theorem chain_root_right_not_adj :
    ¬(loopPrimeGraph chain).Adj chainRoot chainRight := by
  dsimp [chainRoot, chainRight]
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨_, h | h⟩ <;>
    rcases h with ⟨p, a, hx, hy⟩ | hf | ⟨hk, hl⟩
  · cases p <;> simp_all
  · simp at hf
  · simp [childCount] at hl
  · cases p <;> simp_all
  · simp at hf
  · simp [childCount] at hl

private theorem chain_right_root_not_adj :
    ¬(loopPrimeGraph chain).Adj chainRight chainRoot := by
  intro h
  exact chain_root_right_not_adj h.symm

private theorem plantedLoopClass_leaf_eq : plantedLoopClass PlaneTree.leaf = K₁ := by
  rw [plantedLoopClass, K₁, graphIsoClass_eq_iff]
  have hc : Fintype.card (LoopPrimePoint PlaneTree.leaf) = 1 := by
    simp [card_loopPrimePoint]
  let e : LoopPrimePoint PlaneTree.leaf ≃ Fin 1 := Fintype.equivFinOfCardEq hc
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  let _ : Subsingleton (LoopPrimePoint PlaneTree.leaf) :=
    Fintype.card_le_one_iff_subsingleton.mp hc.le
  have hab : a = b := Subsingleton.elim a b
  subst b
  simp

private theorem plantedLoopClass_two_eq : plantedLoopClass two = K₂ := by
  rw [plantedLoopClass, K₂, graphIsoClass_eq_iff]
  let e : LoopPrimePoint two ≃ Fin 2 := Fintype.equivFinOfCardEq (by
    norm_num [card_loopPrimePoint, two, PlaneTree.size, PlaneForest.size, PlaneTree.leaf])
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  rw [loopPrimeGraph_two_complete]
  simp [SimpleGraph.top_adj, e.apply_eq_iff_eq]

private theorem plantedLoopClass_fork_eq : plantedLoopClass fork = K₃ := by
  rw [plantedLoopClass, K₃, graphIsoClass_eq_iff]
  let e : LoopPrimePoint fork ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    norm_num [card_loopPrimePoint, fork, PlaneTree.size, PlaneForest.size, PlaneTree.leaf])
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro a b
  rw [loopPrimeGraph_fork_complete]
  simp [SimpleGraph.top_adj, e.apply_eq_iff_eq]

private theorem plantedLoopClass_chain_eq : plantedLoopClass chain = P₃ := by
  rw [plantedLoopClass, P₃, graphIsoClass_eq_iff]
  refine ⟨{ toEquiv := chainPointEquiv, map_rel_iff' := ?_ }⟩
  intro a b
  rcases chain_point_cases a with rfl | rfl | rfl <;>
    rcases chain_point_cases b with rfl | rfl | rfl <;>
    simp [chainPointEquiv, SimpleGraph.pathGraph_adj, chain_root_mid_adj,
      chain_mid_right_adj, chain_root_mid_adj.symm, chain_mid_right_adj.symm,
      chain_root_right_not_adj, chain_right_root_not_adj, chainRoot_ne_chainMid.symm,
      chainRoot_ne_chainRight.symm, chainMid_ne_chainRight.symm]

private theorem K₃_ne_P₃ : K₃ ≠ P₃ := by
  intro h
  have h' : plantedLoopClass fork = plantedLoopClass chain := by
    rw [plantedLoopClass_fork_eq, plantedLoopClass_chain_eq]
    exact h
  rw [plantedLoopClass, plantedLoopClass, graphIsoClass_eq_iff] at h'
  obtain ⟨e⟩ := h'
  have hne : e.symm chainRoot ≠ e.symm chainRight := by
    intro heq
    exact chainRoot_ne_chainRight (e.symm.injective heq)
  have hadj : (loopPrimeGraph fork).Adj (e.symm chainRoot) (e.symm chainRight) := by
    rcases fork_point_cases (e.symm chainRoot) with h0 | h0 | h0 <;>
      rcases fork_point_cases (e.symm chainRight) with h1 | h1 | h1 <;>
      rw [h0, h1] at hne ⊢
    · exact (hne rfl).elim
    · exact fork_root_left_adj
    · exact fork_root_right_adj
    · exact fork_root_left_adj.symm
    · exact (hne rfl).elim
    · exact fork_left_right_adj
    · exact fork_root_right_adj.symm
    · exact fork_left_right_adj.symm
    · exact (hne rfl).elim
  exact chain_root_right_not_adj (e.symm.map_adj_iff.mp hadj)

private theorem eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      have hs := PlaneTree.size_pos s
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem eq_two_of_size_two {t : PlaneTree} (ht : t.size = 2) : t = two := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 1 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        rw [eq_leaf_of_size_one hs]
      | cons u us =>
        have hs := PlaneTree.size_pos s
        have hu := PlaneTree.size_pos u
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega

private theorem size_three_cases {t : PlaneTree} (ht : t.size = 3) : t = chain ∨ t = fork := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 2 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        exact Or.inl (by rw [eq_two_of_size_two hs])
      | cons u us =>
        cases us with
        | nil =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hs1 : s.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          have hu1 : u.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          exact Or.inr (by rw [eq_leaf_of_size_one hs1, eq_leaf_of_size_one hu1])
        | cons v vs =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private theorem size_of_mem_support_planeHistory {k : ℕ} {h : Fin (k + 1) → PlaneTree}
    (hh : h ∈ (planeHistoryLaw k).support) : (h (Fin.last k)).size = k + 1 := by
  have hl : h (Fin.last k) ∈ ((planeHistoryLaw k).map (fun z => z (Fin.last k))).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨h, hh, rfl⟩
  rw [planeHistoryLaw_map_last] at hl
  exact size_of_mem_support_planeLaw hl

private theorem init_mem_support_planeHistory {k : ℕ} {h : Fin (k + 2) → PlaneTree}
    (hh : h ∈ (planeHistoryLaw (k + 1)).support) :
    Fin.init h ∈ (planeHistoryLaw k).support := by
  rw [PMF.mem_support_iff] at hh ⊢
  intro hz
  rw [planeHistoryLaw_succ_apply, hz, zero_mul] at hh
  exact hh rfl

private def rawFinTwoHistory : Fin 2 → PlaneTree :=
  Fin.snoc (α := fun _ : Fin 2 => PlaneTree)
    (fun _ : Fin 1 => PlaneTree.leaf) two

private def rawForkHistory : Fin 3 → PlaneTree :=
  Fin.snoc (α := fun _ : Fin 3 => PlaneTree) rawFinTwoHistory fork

private def rawChainHistory : Fin 3 → PlaneTree :=
  Fin.snoc (α := fun _ : Fin 3 => PlaneTree) rawFinTwoHistory chain

private noncomputable def observedForkHistory : Fin 3 → GraphIsoClass := ![K₁, K₂, K₃]

private noncomputable def observedChainHistory : Fin 3 → GraphIsoClass := ![K₁, K₂, P₃]

private noncomputable def planeObservation (h : Fin 3 → PlaneTree) : Fin 3 → GraphIsoClass :=
  fun i => plantedLoopClass (h i)

private noncomputable def remyObservation
    (h : (i : Fin 3) → Marchal.State ((i : ℕ) + 1)) : Fin 3 → GraphIsoClass :=
  fun i => remyGluClass (h i)

private theorem eq_rawForkHistory {h : Fin 3 → PlaneTree}
    (hs : h ∈ (planeHistoryLaw 2).support)
    (heq : observedForkHistory = planeObservation h) : h = rawForkHistory := by
  have hs1 := init_mem_support_planeHistory hs
  have hs0 := init_mem_support_planeHistory hs1
  have hsize0 := size_of_mem_support_planeHistory hs0
  have hsize1 := size_of_mem_support_planeHistory hs1
  have hsize2 := size_of_mem_support_planeHistory hs
  change (h 0).size = 1 at hsize0
  change (h 1).size = 2 at hsize1
  change (h 2).size = 3 at hsize2
  have h0 := eq_leaf_of_size_one hsize0
  have h1 := eq_two_of_size_two hsize1
  have hclass : K₃ = plantedLoopClass (h 2) := by
    have hc := congrFun heq (2 : Fin 3)
    simpa [observedForkHistory, planeObservation, plantedLoopClass_fork_eq] using hc
  have h2 : h 2 = fork := by
    rcases size_three_cases hsize2 with hc | hf
    · rw [hc] at hclass
      exact (K₃_ne_P₃ (hclass.trans plantedLoopClass_chain_eq)).elim
    · exact hf
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem eq_rawChainHistory {h : Fin 3 → PlaneTree}
    (hs : h ∈ (planeHistoryLaw 2).support)
    (heq : observedChainHistory = planeObservation h) : h = rawChainHistory := by
  have hs1 := init_mem_support_planeHistory hs
  have hs0 := init_mem_support_planeHistory hs1
  have hsize0 := size_of_mem_support_planeHistory hs0
  have hsize1 := size_of_mem_support_planeHistory hs1
  have hsize2 := size_of_mem_support_planeHistory hs
  change (h 0).size = 1 at hsize0
  change (h 1).size = 2 at hsize1
  change (h 2).size = 3 at hsize2
  have h0 := eq_leaf_of_size_one hsize0
  have h1 := eq_two_of_size_two hsize1
  have hclass : P₃ = plantedLoopClass (h 2) := by
    have hc := congrFun heq (2 : Fin 3)
    simpa [observedChainHistory, planeObservation, plantedLoopClass_chain_eq] using hc
  have h2 : h 2 = chain := by
    rcases size_three_cases hsize2 with hc | hf
    · exact hc
    · rw [hf] at hclass
      exact (K₃_ne_P₃ (plantedLoopClass_fork_eq.symm.trans hclass.symm)).elim
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def leafCorner : PlaneCorner PlaneTree.leaf := ⟨⟨[], PlaneTree.isVertex_nil _⟩, 0⟩

private theorem corner_leaf_cases (c : PlaneCorner PlaneTree.leaf) : c = leafCorner := by
  obtain ⟨⟨u, hu⟩, j⟩ := c
  have hmem : u ∈ PlaneTree.leaf.vertices :=
    (PlaneTree.mem_vertices_iff PlaneTree.leaf u).mpr hu
  change u ∈ ([[]] : List (List ℕ)) at hmem
  simp only [List.mem_singleton] at hmem
  subst u
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rfl

private theorem leaf_step_two : planeStep PlaneTree.leaf two = 1 := by
  rw [planeStep_apply]
  have hc : {c : PlaneCorner PlaneTree.leaf | planeGraft PlaneTree.leaf c = two} =
      Set.univ := by
    ext c
    rw [corner_leaf_cases c]
    constructor
    · intro _
      trivial
    · intro _
      rfl
  rw [hc]
  norm_num [Set.ncard_univ, card_planeCorner, PlaneTree.size, PlaneForest.size,
    PlaneTree.leaf]

private theorem rawFinTwoHistory_mass : planeHistoryLaw 1 rawFinTwoHistory = 1 := by
  have hi : Fin.init rawFinTwoHistory = (fun _ : Fin 1 => PlaneTree.leaf) :=
    Fin.init_snoc _ _
  have hprev : rawFinTwoHistory (Fin.last 0).castSucc = PlaneTree.leaf := by
    dsimp only [rawFinTwoHistory]
    rw [Fin.snoc_castSucc]
  have hlast : rawFinTwoHistory (Fin.last 1) = two := Fin.snoc_last _ _
  rw [planeHistoryLaw_succ_apply, hi, hprev, hlast, planeHistoryLaw, leaf_step_two]
  norm_num

private theorem rawForkHistory_mass : planeHistoryLaw 2 rawForkHistory = 2 / 3 := by
  have hi : Fin.init rawForkHistory = rawFinTwoHistory := Fin.init_snoc _ _
  have hprev : rawForkHistory (Fin.last 1).castSucc = two := by
    dsimp only [rawForkHistory]
    rw [Fin.snoc_castSucc]
    exact Fin.snoc_last _ _
  have hlast : rawForkHistory (Fin.last 2) = fork := Fin.snoc_last _ _
  rw [planeHistoryLaw_succ_apply, hi, hprev, hlast, rawFinTwoHistory_mass, one_mul,
    planeStep_apply, forkCorners, Set.ncard_pair rootFirst_ne_rootLast]
  norm_num [two, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]

private theorem rawChainHistory_mass : planeHistoryLaw 2 rawChainHistory = 1 / 3 := by
  have hi : Fin.init rawChainHistory = rawFinTwoHistory := Fin.init_snoc _ _
  have hprev : rawChainHistory (Fin.last 1).castSucc = two := by
    dsimp only [rawChainHistory]
    rw [Fin.snoc_castSucc]
    exact Fin.snoc_last _ _
  have hlast : rawChainHistory (Fin.last 2) = chain := Fin.snoc_last _ _
  rw [planeHistoryLaw_succ_apply, hi, hprev, hlast, rawFinTwoHistory_mass, one_mul,
    planeStep_apply, chainCorners]
  norm_num [two, PlaneTree.size, PlaneForest.size, PlaneTree.leaf]

private theorem observedPlaneHistLaw_mass_fork :
    (planeHistoryLaw 2).map planeObservation observedForkHistory = 2 / 3 := by
  classical
  rw [PMF.map_apply, tsum_eq_single rawForkHistory]
  · have heq : observedForkHistory = planeObservation rawForkHistory := by
      funext i
      fin_cases i
      · change K₁ = plantedLoopClass (rawForkHistory 0)
        rw [show rawForkHistory 0 = PlaneTree.leaf from rfl, plantedLoopClass_leaf_eq]
      · change K₂ = plantedLoopClass (rawForkHistory (Fin.last 1).castSucc)
        have h1 : rawForkHistory (Fin.last 1).castSucc = two := by
          dsimp only [rawForkHistory]
          rw [Fin.snoc_castSucc]
          exact Fin.snoc_last _ _
        rw [h1, plantedLoopClass_two_eq]
      · change K₃ = plantedLoopClass (rawForkHistory (Fin.last 2))
        rw [show rawForkHistory (Fin.last 2) = fork from Fin.snoc_last _ _,
          plantedLoopClass_fork_eq]
    rw [ite_eq_left heq, rawForkHistory_mass]
  · intro h hne
    by_cases hh : planeHistoryLaw 2 h = 0
    · simp [hh]
    have hs : h ∈ (planeHistoryLaw 2).support := hh
    split_ifs with heq
    · exact (hne (eq_rawForkHistory hs heq)).elim
    · rfl

private theorem observedPlaneHistLaw_mass_chain :
    (planeHistoryLaw 2).map planeObservation observedChainHistory = 1 / 3 := by
  classical
  rw [PMF.map_apply, tsum_eq_single rawChainHistory]
  · have heq : observedChainHistory = planeObservation rawChainHistory := by
      funext i
      fin_cases i
      · change K₁ = plantedLoopClass (rawChainHistory 0)
        rw [show rawChainHistory 0 = PlaneTree.leaf from rfl, plantedLoopClass_leaf_eq]
      · change K₂ = plantedLoopClass (rawChainHistory (Fin.last 1).castSucc)
        have h1 : rawChainHistory (Fin.last 1).castSucc = two := by
          dsimp only [rawChainHistory]
          rw [Fin.snoc_castSucc]
          exact Fin.snoc_last _ _
        rw [h1, plantedLoopClass_two_eq]
      · change P₃ = plantedLoopClass (rawChainHistory (Fin.last 2))
        rw [show rawChainHistory (Fin.last 2) = chain from Fin.snoc_last _ _,
          plantedLoopClass_chain_eq]
    rw [ite_eq_left heq, rawChainHistory_mass]
  · intro h hne
    by_cases hh : planeHistoryLaw 2 h = 0
    · simp [hh]
    have hs : h ∈ (planeHistoryLaw 2).support := hh
    split_ifs with heq
    · exact (hne (eq_rawChainHistory hs heq)).elim
    · rfl

example : ((planeProcessLaw.map plantedLoopSequence).map (graphClassHistory 2))
    {observedForkHistory} = 2 / 3 := by
  rw [planeProcessLaw_map_observedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact observedPlaneHistLaw_mass_fork

example : ((planeProcessLaw.map plantedLoopSequence).map (graphClassHistory 2))
    {observedChainHistory} = 1 / 3 := by
  rw [planeProcessLaw_map_observedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact observedPlaneHistLaw_mass_chain

open scoped Classical in
private noncomputable def seedTree : Marchal.LTree 1 := Quotient.out Marchal.startState

private theorem seedTree_state : (⟦seedTree⟧ : Marchal.State 1) = Marchal.startState :=
  Quotient.out_eq _

open scoped Classical in
private theorem seedTree_binary : ∀ v, seedTree.G.degree v = 1 ∨ seedTree.G.degree v = 3 := by
  have h := Marchal.startState_binary
  rw [← seedTree_state] at h
  exact h

open scoped Classical in
private noncomputable def seedEdge : seedTree.G.edgeSet :=
  Classical.choice (Fintype.card_pos_iff.mp (by
    have h := seedTree.tree.card_edgeFinset
    have hm := Fintype.card_le_of_injective seedTree.labels seedTree.labels.injective
    simp only [SimpleGraph.edgeFinset_card, Fintype.card_fin] at h hm
    omega))

private noncomputable def secondTree : Marchal.LTree 2 := Marchal.graft seedTree (.inl seedEdge)

open scoped Classical in
private theorem secondTree_binary : ∀ v, secondTree.G.degree v = 1 ∨ secondTree.G.degree v = 3 :=
  Marchal.graft_inl_binary seedTree seedEdge seedTree_binary

private theorem secondTree_match : ∃ φ ψ, IsRemyLoopIso secondTree two φ ψ := by
  obtain ⟨φ, ψ, h⟩ := isRemyLoopIso_one seedTree
  obtain ⟨φ', ψ', h', _⟩ := h.graft seedEdge
  have ht : planeGraft PlaneTree.leaf (ψ seedEdge) = two := eq_two_of_size_two (by simp)
  rw [← ht]
  exact ⟨φ', ψ', h'⟩

private noncomputable def secondCornerEquiv : secondTree.G.edgeSet ≃ PlaneCorner two :=
  secondTree_match.choose_spec.choose

private theorem secondTree_iso :
    IsRemyLoopIso secondTree two secondTree_match.choose secondCornerEquiv :=
  secondTree_match.choose_spec.choose_spec

private noncomputable def thirdTree (c : PlaneCorner two) : Marchal.LTree 3 :=
  Marchal.graft secondTree (.inl (secondCornerEquiv.symm c))

private noncomputable def thirdState (c : PlaneCorner two) : Marchal.State 3 := ⟦thirdTree c⟧

private def remySeedHistory : (i : Fin 1) → Marchal.State ((i : ℕ) + 1) :=
  Fin.cons Marchal.startState (fun i => i.elim0)

private noncomputable def remySecondHistory : (i : Fin 2) → Marchal.State ((i : ℕ) + 1) :=
  Fin.snoc remySeedHistory ⟦secondTree⟧

private noncomputable def remyThirdHistory (c : PlaneCorner two) :
    (i : Fin 3) → Marchal.State ((i : ℕ) + 1) :=
  Fin.snoc remySecondHistory (thirdState c)

private theorem graft_edge_singleton {n : ℕ} (T : Marchal.LTree n) (e : T.G.edgeSet) :
    {e' : T.G.edgeSet | (⟦Marchal.graft T (.inl e')⟧ : Marchal.State (n + 1)) =
      ⟦Marchal.graft T (.inl e)⟧} = {e} := by
  ext e'
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have hp := Marchal.graft_state_injective T h
    simpa using hp
  · rintro rfl
    rfl

private theorem one_third_add_one_third : (1 / 3 : ℝ≥0∞) + 1 / 3 = 2 / 3 := by
  rw [← ENNReal.add_div]
  norm_num

private theorem two_thirds_add_one_third : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
  rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
  exact ENNReal.div_self (by norm_num) (by finiteness)

private theorem first_remy_step :
    Marchal.step (α := 2) one_lt_two le_rfl 0 Marchal.startState (⟦secondTree⟧) = 1 := by
  rw [← seedTree_state, secondTree, Marchal.step_two_binary 0 seedTree seedTree_binary,
    graft_edge_singleton]
  norm_num

private theorem second_remy_step (c : PlaneCorner two) :
    Marchal.step (α := 2) one_lt_two le_rfl 1 ⟦secondTree⟧ (thirdState c) = 1 / 3 := by
  rw [thirdState, thirdTree, Marchal.step_two_binary 1 secondTree secondTree_binary,
    graft_edge_singleton]
  norm_num

private theorem remySeedHistory_mass : remyHistoryLaw 0 remySeedHistory = 1 := by
  simp [remyHistoryLaw, remySeedHistory]

private theorem remySecondHistory_mass : remyHistoryLaw 1 remySecondHistory = 1 := by
  have hi : Fin.init remySecondHistory = remySeedHistory := Fin.init_snoc _ _
  have hprev : remySecondHistory (Fin.last 0).castSucc = Marchal.startState := by
    dsimp only [remySecondHistory]
    rw [Fin.snoc_castSucc]
    rfl
  have hlast : remySecondHistory (Fin.last 1) = ⟦secondTree⟧ := Fin.snoc_last _ _
  rw [remyHistoryLaw_succ_apply, hi, hprev, hlast, remySeedHistory_mass, one_mul]
  exact first_remy_step

private theorem remyThirdHistory_mass (c : PlaneCorner two) :
    remyHistoryLaw 2 (remyThirdHistory c) = 1 / 3 := by
  have hi : Fin.init (remyThirdHistory c) = remySecondHistory := Fin.init_snoc _ _
  have hprev : remyThirdHistory c (Fin.last 1).castSucc = ⟦secondTree⟧ := by
    dsimp only [remyThirdHistory]
    rw [Fin.snoc_castSucc]
    exact Fin.snoc_last _ _
  have hlast : remyThirdHistory c (Fin.last 2) = thirdState c := Fin.snoc_last _ _
  rw [remyHistoryLaw_succ_apply, hi, hprev, hlast, remySecondHistory_mass, one_mul]
  exact second_remy_step c

private theorem thirdState_injective : Function.Injective thirdState := by
  intro c d hcd
  apply secondCornerEquiv.symm.injective
  have hp := Marchal.graft_state_injective secondTree hcd
  simpa [thirdState, thirdTree] using hp

private theorem remyThirdHistory_injective : Function.Injective remyThirdHistory := by
  intro c d hcd
  apply thirdState_injective
  have h := congrFun hcd (Fin.last 2)
  simpa only [remyThirdHistory, Fin.snoc_last] using h

private theorem remySeed_observation : K₁ = remyGluClass Marchal.startState := by
  obtain ⟨φ, ψ, h⟩ := isRemyLoopIso_one seedTree
  calc
    K₁ = plantedLoopClass PlaneTree.leaf := plantedLoopClass_leaf_eq.symm
    _ = remyGluClass (⟦seedTree⟧ : Marchal.State 1) := h.plantedLoopClass_eq
    _ = remyGluClass Marchal.startState := by rw [seedTree_state]

private theorem remySecond_observation : K₂ = remyGluClass (⟦secondTree⟧ : Marchal.State 2) := by
  calc
    K₂ = plantedLoopClass two := plantedLoopClass_two_eq.symm
    _ = remyGluClass (⟦secondTree⟧ : Marchal.State 2) := secondTree_iso.plantedLoopClass_eq

private theorem remyThird_observation (c : PlaneCorner two) :
    remyGluClass (thirdState c) = plantedLoopClass (planeGraft two c) := by
  obtain ⟨φ, ψ, h, _⟩ := secondTree_iso.graft (secondCornerEquiv.symm c)
  simpa only [thirdState, thirdTree, secondCornerEquiv.apply_symm_apply] using
    h.plantedLoopClass_eq.symm

private theorem observedRemyFork_rootFirst :
    observedForkHistory = remyObservation (remyThirdHistory rootFirst) := by
  funext i
  fin_cases i
  · change K₁ = remyGluClass (remyThirdHistory rootFirst 0)
    rw [show remyThirdHistory rootFirst 0 = Marchal.startState from rfl]
    exact remySeed_observation
  · change K₂ = remyGluClass (remyThirdHistory rootFirst (Fin.last 1).castSucc)
    have h1 : remyThirdHistory rootFirst (Fin.last 1).castSucc = ⟦secondTree⟧ := by
      dsimp only [remyThirdHistory]
      rw [Fin.snoc_castSucc]
      exact Fin.snoc_last _ _
    rw [h1]
    exact remySecond_observation
  · change K₃ = remyGluClass (remyThirdHistory rootFirst (Fin.last 2))
    rw [show remyThirdHistory rootFirst (Fin.last 2) = thirdState rootFirst from
      Fin.snoc_last _ _, remyThird_observation, graft_rootFirst, plantedLoopClass_fork_eq]

private theorem observedRemyFork_rootLast :
    observedForkHistory = remyObservation (remyThirdHistory rootLast) := by
  funext i
  fin_cases i
  · change K₁ = remyGluClass (remyThirdHistory rootLast 0)
    rw [show remyThirdHistory rootLast 0 = Marchal.startState from rfl]
    exact remySeed_observation
  · change K₂ = remyGluClass (remyThirdHistory rootLast (Fin.last 1).castSucc)
    have h1 : remyThirdHistory rootLast (Fin.last 1).castSucc = ⟦secondTree⟧ := by
      dsimp only [remyThirdHistory]
      rw [Fin.snoc_castSucc]
      exact Fin.snoc_last _ _
    rw [h1]
    exact remySecond_observation
  · change K₃ = remyGluClass (remyThirdHistory rootLast (Fin.last 2))
    rw [show remyThirdHistory rootLast (Fin.last 2) = thirdState rootLast from
      Fin.snoc_last _ _, remyThird_observation, graft_rootLast, plantedLoopClass_fork_eq]

private theorem observedRemyChain_childCorner :
    observedChainHistory = remyObservation (remyThirdHistory childCorner) := by
  funext i
  fin_cases i
  · change K₁ = remyGluClass (remyThirdHistory childCorner 0)
    rw [show remyThirdHistory childCorner 0 = Marchal.startState from rfl]
    exact remySeed_observation
  · change K₂ = remyGluClass (remyThirdHistory childCorner (Fin.last 1).castSucc)
    have h1 : remyThirdHistory childCorner (Fin.last 1).castSucc = ⟦secondTree⟧ := by
      dsimp only [remyThirdHistory]
      rw [Fin.snoc_castSucc]
      exact Fin.snoc_last _ _
    rw [h1]
    exact remySecond_observation
  · change P₃ = remyGluClass (remyThirdHistory childCorner (Fin.last 2))
    rw [show remyThirdHistory childCorner (Fin.last 2) = thirdState childCorner from
      Fin.snoc_last _ _, remyThird_observation, graft_childCorner, plantedLoopClass_chain_eq]

private theorem observedRemyHistLaw_mass_fork_lower :
    2 / 3 ≤ (remyHistoryLaw 2).map remyObservation observedForkHistory := by
  classical
  let _ : DecidableEq ((i : Fin 3) → GraphIsoClass) := Classical.decEq _
  rw [PMF.map_apply]
  let h₀ := remyThirdHistory rootFirst
  let h₁ := remyThirdHistory rootLast
  have hne : h₀ ≠ h₁ := fun h => rootFirst_ne_rootLast (remyThirdHistory_injective h)
  have ho₀ : observedForkHistory = remyObservation h₀ := observedRemyFork_rootFirst
  have ho₁ : observedForkHistory = remyObservation h₁ := observedRemyFork_rootLast
  have hm₀ : remyHistoryLaw 2 h₀ = 1 / 3 := remyThirdHistory_mass rootFirst
  have hm₁ : remyHistoryLaw 2 h₁ = 1 / 3 := remyThirdHistory_mass rootLast
  have hs := ENNReal.sum_le_tsum {h₀, h₁}
    (f := fun h : (i : Fin 3) → Marchal.State ((i : ℕ) + 1) =>
      if observedForkHistory = remyObservation h then remyHistoryLaw 2 h else 0)
  rw [Finset.sum_pair hne, ite_eq_left ho₀, ite_eq_left ho₁, hm₀, hm₁,
    one_third_add_one_third] at hs
  exact hs

private theorem observedRemyHistLaw_mass_chain_lower :
    1 / 3 ≤ (remyHistoryLaw 2).map remyObservation observedChainHistory := by
  classical
  let _ : DecidableEq ((i : Fin 3) → GraphIsoClass) := Classical.decEq _
  rw [PMF.map_apply]
  have hs := ENNReal.le_tsum
    (f := fun h : (i : Fin 3) → Marchal.State ((i : ℕ) + 1) =>
      if observedChainHistory = remyObservation h then remyHistoryLaw 2 h else 0)
    (remyThirdHistory childCorner)
  rw [ite_eq_left observedRemyChain_childCorner, remyThirdHistory_mass] at hs
  exact hs

private theorem observedRemyHistLaw_two_masses_upper :
    (remyHistoryLaw 2).map remyObservation observedForkHistory +
      (remyHistoryLaw 2).map remyObservation observedChainHistory ≤ 1 := by
  classical
  let q := (remyHistoryLaw 2).map remyObservation
  have hne : observedForkHistory ≠ observedChainHistory := by
    intro h
    have hc := congrFun h (2 : Fin 3)
    have hk : K₃ = P₃ := by simpa [observedForkHistory, observedChainHistory] using hc
    exact K₃_ne_P₃ hk
  calc
    q observedForkHistory + q observedChainHistory =
        ∑ x ∈ {observedForkHistory, observedChainHistory}, q x := by rw [Finset.sum_pair hne]
    _ ≤ ∑' x, q x := ENNReal.sum_le_tsum _
    _ = 1 := q.tsum_coe

private theorem observedRemyHistLaw_mass_chain :
    (remyHistoryLaw 2).map remyObservation observedChainHistory = 1 / 3 := by
  apply le_antisymm ?_ observedRemyHistLaw_mass_chain_lower
  apply (ENNReal.add_le_add_iff_left (by finiteness : (2 / 3 : ℝ≥0∞) ≠ ∞)).mp
  calc
    2 / 3 + (remyHistoryLaw 2).map remyObservation observedChainHistory ≤
        (remyHistoryLaw 2).map remyObservation observedForkHistory +
          (remyHistoryLaw 2).map remyObservation observedChainHistory :=
      add_le_add_left observedRemyHistLaw_mass_fork_lower _
    _ ≤ 1 := observedRemyHistLaw_two_masses_upper
    _ = 2 / 3 + 1 / 3 := two_thirds_add_one_third.symm

private theorem observedRemyHistLaw_mass_fork :
    (remyHistoryLaw 2).map remyObservation observedForkHistory = 2 / 3 := by
  apply le_antisymm ?_ observedRemyHistLaw_mass_fork_lower
  apply (ENNReal.add_le_add_iff_right (by finiteness : (1 / 3 : ℝ≥0∞) ≠ ∞)).mp
  calc
    (remyHistoryLaw 2).map remyObservation observedForkHistory + 1 / 3 ≤
        (remyHistoryLaw 2).map remyObservation observedForkHistory +
          (remyHistoryLaw 2).map remyObservation observedChainHistory :=
      add_le_add_right observedRemyHistLaw_mass_chain_lower _
    _ ≤ 1 := observedRemyHistLaw_two_masses_upper
    _ = 2 / 3 + 1 / 3 := two_thirds_add_one_third.symm

example : ((remyProcessLaw.map remyGluSequence).map (graphClassHistory 2))
    {observedForkHistory} = 2 / 3 := by
  rw [remyProcessLaw_map_observedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact observedRemyHistLaw_mass_fork

example : ((remyProcessLaw.map remyGluSequence).map (graphClassHistory 2))
    {observedChainHistory} = 1 / 3 := by
  rw [remyProcessLaw_map_observedHistory,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact observedRemyHistLaw_mass_chain

example : (planeHistoryLaw 2).map planeObservation = (remyHistoryLaw 2).map remyObservation := by
  exact loopGlu_historyLaw_eq 2

example :
    (planeProcessLaw.map plantedLoopSequence).map (graphClassHistory 2) =
      ((planeHistoryLaw 2).map planeObservation).toMeasure := by
  exact planeProcessLaw_map_observedHistory 2

example :
    (remyProcessLaw.map remyGluSequence).map (graphClassHistory 2) =
      ((remyHistoryLaw 2).map remyObservation).toMeasure := by
  exact remyProcessLaw_map_observedHistory 2

example :
    (planeProcessLaw.map plantedLoopSequence).map (graphClassHistory 2) =
      (remyProcessLaw.map remyGluSequence).map (graphClassHistory 2) :=
  loopGlu_observedHistoryLaw_eq 2

end BGW.RandomGrowth
