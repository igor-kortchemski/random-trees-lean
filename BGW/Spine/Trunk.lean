/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeConditioning
public import BGW.StableTrees.OffspringMean
public import BGW.Spine.SizeBias
public import BGW.Tree.ForestCycle
public import BGW.Tree.VertexFinite

/-!
# Exact finite trunks

The ancestral sequence of offspring degrees and one-based spine-child positions encodes a
finite trunk. This module records its weighted spinal decomposition and the independent
size-biased product law of the trunk steps.

Source: [KortchemskiRichier2020], `prop:bias`, `thm:trunk2`, and `lem:SpinalDecomposition`.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGW.Spine

/-- Ancestral trunk steps at a zero-based address. At a valid child `i`, the degree is the
number of children and the one-based spine position is `i+1`; an invalid address truncates.
This is `Trunk(τ,u)` in [KortchemskiRichier2020], retained as steps rather than made into a
new tree. -/
def trunkSteps : PlaneTree → List ℕ → List SpineStep
  | _, [] => []
  | τ, i :: v =>
      if hi : i < τ.children.length then
        (⟨(τ.children.length, i + 1), by omega⟩ : SpineStep) ::
          trunkSteps τ.children[i] v
      else []
termination_by τ => τ.size
decreasing_by
  have hmem : τ.children[i] ∈ τ.children := List.getElem_mem _
  obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hmem
  have hle : τ.children[i].size ≤ (τ.children.map PlaneTree.size).sum := by
    calc
      τ.children[i].size ≤ ((a ++ τ.children[i] :: b).map PlaneTree.size).sum := by
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      _ = (τ.children.map PlaneTree.size).sum := by rw [← hab]
  have hsize := congrArg PlaneTree.size (PlaneTree.node_children τ)
  rw [← hsize, PlaneTree.size_node]
  omega

/-- The number of components in the forest detached from a trunk, including its terminal
component. This is `Λ(Trunk)` in [KortchemskiRichier2020]. -/
def trunkLeaves (s : List SpineStep) : ℕ :=
  1 + (s.map (fun st => st.1.1 - 1)).sum

/-- A trunk has at least its terminal forest component. -/
theorem one_le_trunkLeaves (s : List SpineStep) : 1 ≤ trunkLeaves s := by
  simp [trunkLeaves]

/-- At an actual DFS vertex, trunk length is tree height. -/
theorem height_eq_length_trunkSteps (τ : PlaneTree) (i : Fin τ.size) :
    τ.height i = (trunkSteps τ (τ.dfsEquiv i).1).length := by
  have aux : ∀ (σ : PlaneTree) (u : List ℕ), σ.IsVertex u →
      (trunkSteps σ u).length = u.length := by
    intro σ
    induction σ with
    | node ts ih =>
      intro u hu
      cases u with
      | nil => simp [trunkSteps]
      | cons j v =>
        by_cases hj : j < ts.length
        · have hv : ts[j].IsVertex v := by
            simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
          simp only [trunkSteps, PlaneTree.children_node, hj,
            ↓reduceDIte, List.length_cons]
          rw [ih _ (List.getElem_mem hj) v hv]
        · simp [PlaneTree.IsVertex, hj] at hu
  exact (aux τ (τ.dfsEquiv i).1 (τ.dfsEquiv i).2).symm

/-- Unnormalized offspring weight of a trunk step sequence. -/
noncomputable def trunkWeight (p : ℕ → ℝ≥0∞) (s : List SpineStep) : ℝ≥0∞ :=
  (s.map (fun st => p st.1.1)).prod

/-- The forest obtained by removing the strict ancestors of an address and retaining their
ordered side branches. Invalid addresses produce the empty forest. -/
private def detachForest : PlaneTree → List ℕ → PlaneForest
  | τ, [] => [τ]
  | τ, i :: v =>
      if hi : i < τ.children.length then
        τ.children.take i ++ detachForest τ.children[i] v ++ τ.children.drop (i + 1)
      else []
termination_by τ => τ.size
decreasing_by
  have hmem : τ.children[i] ∈ τ.children := List.getElem_mem _
  obtain ⟨a, b, hab⟩ := List.mem_iff_append.mp hmem
  have hle : τ.children[i].size ≤ (τ.children.map PlaneTree.size).sum := by
    calc
      τ.children[i].size ≤ ((a ++ τ.children[i] :: b).map PlaneTree.size).sum := by
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        omega
      _ = (τ.children.map PlaneTree.size).sum := by rw [← hab]
  have hsize := congrArg PlaneTree.size (PlaneTree.node_children τ)
  rw [← hsize, PlaneTree.size_node]
  omega

/-- Reassemble a tree from a trunk and an ordered forest with the prescribed component count. -/
private def attachForest : List SpineStep → PlaneForest → PlaneTree
  | [], ts => ts.headD PlaneTree.leaf
  | st :: s, ts =>
      let a := st.1.2 - 1
      let r := st.1.1 - st.1.2
      let us := ts.drop a
      PlaneTree.node (ts.take a ++ attachForest s (us.take (trunkLeaves s)) ::
        (us.drop (trunkLeaves s)).take r)

private theorem split_getElem (ts : PlaneForest) (j : ℕ) (hj : j < ts.length) :
    ts = ts.take j ++ ts[j] :: ts.drop (j + 1) := by
  calc
    ts = ts.take (j + 1) ++ ts.drop (j + 1) := (List.take_append_drop (j + 1) ts).symm
    _ = (ts.take j ++ [ts[j]]) ++ ts.drop (j + 1) := by
      rw [List.take_append_getElem hj]
    _ = ts.take j ++ ts[j] :: ts.drop (j + 1) := by simp

private def trunkAddress (s : List SpineStep) : List ℕ := s.map (fun st => st.1.2 - 1)

private theorem isVertex_trunkAddress (s : List SpineStep) (ts : PlaneForest)
    (hts : ts.length = trunkLeaves s) : (attachForest s ts).IsVertex (trunkAddress s) := by
  induction s generalizing ts with
  | nil =>
      simp [trunkAddress, PlaneTree.IsVertex, attachForest]
  | cons st s ih =>
      let a := st.1.2 - 1
      let r := st.1.1 - st.1.2
      let us := ts.drop a
      let cs := ts.take a ++ attachForest s (us.take (trunkLeaves s)) ::
        (us.drop (trunkLeaves s)).take r
      have ha : a ≤ ts.length := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        dsimp [a]
        omega
      have hus : us.length = trunkLeaves s + r := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        simp only [us, List.length_drop]
        have hst := st.2
        have hs : trunkLeaves s = 1 + (s.map (fun st => st.1.1 - 1)).sum := rfl
        dsimp [a, r]
        omega
      have hmiddle : (us.take (trunkLeaves s)).length = trunkLeaves s := by
        simp [hus]
      have hlen : (ts.take a).length = a := by simp [ha]
      have hget : cs[a]? = some (attachForest s (us.take (trunkLeaves s))) := by
        dsimp [cs]
        rw [List.getElem?_append_right (by simp [hlen])]
        simp [hlen]
      have haddr : trunkAddress (st :: s) = a :: trunkAddress s := rfl
      obtain ⟨w, hw⟩ := ih _ hmiddle
      refine ⟨w, ?_⟩
      rw [haddr, show attachForest (st :: s) ts = PlaneTree.node cs from rfl,
        PlaneTree.fringe?_node_cons, hget]
      exact hw

private theorem trunkSteps_attachForest (s : List SpineStep) (ts : PlaneForest)
    (hts : ts.length = trunkLeaves s) : trunkSteps (attachForest s ts) (trunkAddress s) = s := by
  induction s generalizing ts with
  | nil => simp [trunkAddress, trunkSteps]
  | cons st s ih =>
      let a := st.1.2 - 1
      let r := st.1.1 - st.1.2
      let us := ts.drop a
      let cs := ts.take a ++ attachForest s (us.take (trunkLeaves s)) ::
        (us.drop (trunkLeaves s)).take r
      have ha : a ≤ ts.length := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        dsimp [a]
        omega
      have hus : us.length = trunkLeaves s + r := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        simp only [us, List.length_drop]
        have hst := st.2
        have hs : trunkLeaves s = 1 + (s.map (fun st => st.1.1 - 1)).sum := rfl
        dsimp [a, r]
        omega
      have hmiddle : (us.take (trunkLeaves s)).length = trunkLeaves s := by
        simp [hus]
      have hright : ((us.drop (trunkLeaves s)).take r).length = r := by
        have : (us.drop (trunkLeaves s)).length = r := by simp [hus]
        simp [this]
      have hlen : (ts.take a).length = a := by simp [ha]
      have hindex : a < cs.length := by simp [cs, hlen]
      have hdegree : cs.length = st.1.1 := by
        simp [cs, hlen, hright]
        dsimp [a, r]
        omega
      have hget : cs[a]'hindex = attachForest s (us.take (trunkLeaves s)) := by
        dsimp [cs]
        rw [List.getElem_append_right (by simp [hlen])]
        simp [hlen]
      change trunkSteps (PlaneTree.node cs) (a :: trunkAddress s) = st :: s
      rw [trunkSteps]
      simp only [PlaneTree.children_node, hindex, ↓reduceDIte, List.cons.injEq]
      rw [hget]
      constructor
      · apply Subtype.ext
        apply Prod.ext
        · exact hdegree
        · dsimp [a]
          omega
      · exact ih _ hmiddle

private theorem length_detachForest (τ : PlaneTree) (u : List ℕ) (hu : τ.IsVertex u) :
    (detachForest τ u).length = trunkLeaves (trunkSteps τ u) := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [detachForest, trunkSteps, trunkLeaves]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
            simp only [detachForest, PlaneTree.children_node, hj, ↓reduceDIte,
              List.length_append, List.length_take, List.length_drop, trunkSteps,
              PlaneTree.children_node, trunkLeaves, List.map_cons, List.sum_cons,
              ih _ (List.getElem_mem hj) v hv]
            omega
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem attach_detachForest (τ : PlaneTree) (u : List ℕ) (hu : τ.IsVertex u) :
    attachForest (trunkSteps τ u) (detachForest τ u) = τ := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [attachForest, detachForest, trunkSteps]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
            have hlen := length_detachForest ts[j] v hv
            have hrec := ih _ (List.getElem_mem hj) v hv
            simp only [attachForest, detachForest, trunkSteps, PlaneTree.children_node, hj,
              ↓reduceDIte, Nat.add_sub_cancel]
            simp only [List.append_assoc]
            rw [List.take_left' (List.length_take_of_le hj.le),
              List.drop_left' (List.length_take_of_le hj.le)]
            rw [← hlen, List.take_left, List.drop_left, hrec]
            have hrt : (ts.drop (j + 1)).length ≤ ts.length - (j + 1) := by simp
            rw [List.take_of_length_le (l := ts.drop (j + 1)) hrt]
            change PlaneTree.node (ts.take j ++ ts[j] :: ts.drop (j + 1)) = PlaneTree.node ts
            congr 1
            exact (split_getElem ts j hj).symm
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem detach_attachForest (s : List SpineStep) (ts : PlaneForest)
    (hts : ts.length = trunkLeaves s) :
    detachForest (attachForest s ts) (trunkAddress s) = ts := by
  induction s generalizing ts with
  | nil =>
      simp only [trunkLeaves, List.map_nil, List.sum_nil] at hts
      obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hts
      simp [attachForest, trunkAddress, detachForest]
  | cons st s ih =>
      let a := st.1.2 - 1
      let r := st.1.1 - st.1.2
      let us := ts.drop a
      let cs := ts.take a ++ attachForest s (us.take (trunkLeaves s)) ::
        (us.drop (trunkLeaves s)).take r
      have ha : a ≤ ts.length := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        dsimp [a]
        omega
      have hus : us.length = trunkLeaves s + r := by
        simp only [trunkLeaves, List.map_cons, List.sum_cons] at hts
        simp only [us, List.length_drop]
        have hst := st.2
        have hs : trunkLeaves s = 1 + (s.map (fun st => st.1.1 - 1)).sum := rfl
        dsimp [a, r]
        omega
      have hmiddle : (us.take (trunkLeaves s)).length = trunkLeaves s := by
        simp [hus]
      have hright : ((us.drop (trunkLeaves s)).take r).length = r := by
        have : (us.drop (trunkLeaves s)).length = r := by simp [hus]
        simp [this]
      have hlen : (ts.take a).length = a := by simp [ha]
      have hindex : a < cs.length := by simp [cs, hlen]
      have hget : cs[a]'hindex = attachForest s (us.take (trunkLeaves s)) := by
        dsimp [cs]
        rw [List.getElem_append_right (by simp [hlen])]
        simp [hlen]
      change detachForest (PlaneTree.node cs) (a :: trunkAddress s) = ts
      rw [detachForest]
      simp only [PlaneTree.children_node, hindex, ↓reduceDIte]
      rw [hget, ih _ hmiddle]
      have hcs_take : cs.take a = ts.take a := by exact List.take_left' hlen
      have hcs_drop : cs.drop (a + 1) = (us.drop (trunkLeaves s)).take r := by
        have hsplit : cs = (ts.take a ++ [attachForest s (us.take (trunkLeaves s))]) ++
            (us.drop (trunkLeaves s)).take r := by simp [cs, List.append_assoc]
        rw [hsplit]
        exact List.drop_left' (by simp [hlen])
      have hright_full : (us.drop (trunkLeaves s)).take r = us.drop (trunkLeaves s) := by
        apply List.take_of_length_le
        simp [hus]
      rw [hcs_take, hcs_drop, hright_full]
      calc
        ts.take a ++ us.take (trunkLeaves s) ++ us.drop (trunkLeaves s) =
            ts.take a ++ (us.take (trunkLeaves s) ++ us.drop (trunkLeaves s)) :=
          List.append_assoc _ _ _
        _ = ts.take a ++ us := by rw [List.take_append_drop]
        _ = ts := by exact List.take_append_drop a ts

private theorem size_detachForest (τ : PlaneTree) (u : List ℕ) (hu : τ.IsVertex u) :
    τ.size = u.length + PlaneForest.size (detachForest τ u) := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [detachForest, PlaneForest.size]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
            have hrec := ih _ (List.getElem_mem hj) v hv
            have hsplit : ts = ts.take j ++ ts[j] :: ts.drop (j + 1) := split_getElem ts j hj
            have hsizes : (ts.map PlaneTree.size).sum =
                ((ts.take j).map PlaneTree.size).sum + ts[j].size +
                  ((ts.drop (j + 1)).map PlaneTree.size).sum := by
              calc
                _ = (((ts.take j ++ ts[j] :: ts.drop (j + 1)).map PlaneTree.size).sum) := by
                  rw [← hsplit]
                _ = _ := by simp only [List.map_append, List.map_cons,
                  List.sum_append, List.sum_cons, Nat.add_assoc]
            simp only [detachForest, PlaneTree.children_node, hj, ↓reduceDIte,
              PlaneForest.size, List.map_append, List.sum_append, List.length_cons,
              PlaneTree.size_node]
            rw [hsizes, hrec]
            simp only [PlaneForest.size, Nat.add_assoc]
            omega
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem weight_detachForest (p : ℕ → ℝ≥0∞) (τ : PlaneTree) (u : List ℕ)
    (hu : τ.IsVertex u) :
    PlaneTree.weight p τ = trunkWeight p (trunkSteps τ u) *
      (detachForest τ u |>.map (PlaneTree.weight p)).prod := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [detachForest, trunkSteps, trunkWeight]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
            have hrec := ih _ (List.getElem_mem hj) v hv
            have hsplit : ts = ts.take j ++ ts[j] :: ts.drop (j + 1) := split_getElem ts j hj
            have hprod : (ts.map (PlaneTree.weight p)).prod =
                (ts.take j |>.map (PlaneTree.weight p)).prod * PlaneTree.weight p ts[j] *
                  (ts.drop (j + 1) |>.map (PlaneTree.weight p)).prod := by
              calc
                _ = (((ts.take j ++ ts[j] :: ts.drop (j + 1)).map
                  (PlaneTree.weight p)).prod) := by rw [← hsplit]
                _ = _ := by simp only [List.map_append, List.map_cons,
                  List.prod_append, List.prod_cons, mul_assoc]
            simp only [detachForest, trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              trunkWeight, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
              PlaneTree.weight_node]
            rw [hprod, hrec]
            simp only [trunkWeight]
            ac_rfl
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem trunkAddress_trunkSteps (τ : PlaneTree) (u : List ℕ) (hu : τ.IsVertex u) :
    trunkAddress (trunkSteps τ u) = u := by
  induction τ generalizing u with
  | node ts ih =>
      cases u with
      | nil => simp [trunkAddress, trunkSteps]
      | cons j v =>
          by_cases hj : j < ts.length
          · have hv : ts[j].IsVertex v := by
              simpa [PlaneTree.IsVertex, PlaneTree.fringe?_node_cons, hj] using hu
            simp only [trunkAddress, trunkSteps, PlaneTree.children_node, hj, ↓reduceDIte,
              List.map_cons, List.cons.injEq]
            exact ⟨by omega, ih _ (List.getElem_mem hj) v hv⟩
          · simp [PlaneTree.IsVertex, hj] at hu

private theorem size_attachForest (s : List SpineStep) (ts : PlaneForest)
    (hts : ts.length = trunkLeaves s) :
    (attachForest s ts).size = s.length + PlaneForest.size ts := by
  have h := size_detachForest (attachForest s ts) (trunkAddress s)
    (isVertex_trunkAddress s ts hts)
  rwa [detach_attachForest s ts hts, show (trunkAddress s).length = s.length by
    simp [trunkAddress]] at h

private theorem weight_attachForest (p : ℕ → ℝ≥0∞) (s : List SpineStep) (ts : PlaneForest)
    (hts : ts.length = trunkLeaves s) :
    PlaneTree.weight p (attachForest s ts) = trunkWeight p s *
      (ts.map (PlaneTree.weight p)).prod := by
  have h := weight_detachForest p (attachForest s ts) (trunkAddress s)
    (isVertex_trunkAddress s ts hts)
  rwa [trunkSteps_attachForest s ts hts, detach_attachForest s ts hts] at h

private def markedTrunk (s : List SpineStep) := Σ τ : PlaneTree,
  {v : τ.Vertex // trunkSteps τ v.1 = s}

private theorem heq_markedFiber {τ₁ τ₂ : PlaneTree} (hτ : τ₁ = τ₂) (s : List SpineStep)
    (v₁ v₂ : List ℕ) (hv₁ : τ₁.IsVertex v₁) (hv₂ : τ₂.IsVertex v₂)
    (hs₁ : trunkSteps τ₁ v₁ = s) (hs₂ : trunkSteps τ₂ v₂ = s) (hv : v₁ = v₂) :
    (⟨⟨v₁, hv₁⟩, hs₁⟩ : {w : τ₁.Vertex // trunkSteps τ₁ w.1 = s}) ≍
      (⟨⟨v₂, hv₂⟩, hs₂⟩ : {w : τ₂.Vertex // trunkSteps τ₂ w.1 = s}) := by
  subst τ₂
  subst v₂
  rfl

private noncomputable def detachMarked (s : List SpineStep) :
    markedTrunk s ≃ {ts : PlaneForest // ts.length = trunkLeaves s} where
  toFun q := ⟨detachForest q.1 q.2.1.1,
    (length_detachForest q.1 q.2.1.1 q.2.1.2).trans (congrArg trunkLeaves q.2.2)⟩
  invFun ts := ⟨attachForest s ts.1,
    ⟨⟨trunkAddress s, isVertex_trunkAddress s ts.1 ts.2⟩,
      trunkSteps_attachForest s ts.1 ts.2⟩⟩
  left_inv q := by
    rcases q with ⟨τ, ⟨v, hv⟩, hs⟩
    subst s
    have hrec := attach_detachForest τ v hv
    apply Sigma.ext hrec
    change (⟨⟨trunkAddress (trunkSteps τ v), _⟩, _⟩ :
      {w : (attachForest (trunkSteps τ v) (detachForest τ v)).Vertex //
        trunkSteps (attachForest (trunkSteps τ v) (detachForest τ v)) w.1 =
          trunkSteps τ v}) ≍ (⟨⟨v, hv⟩, rfl⟩ :
      {w : τ.Vertex // trunkSteps τ w.1 = trunkSteps τ v})
    exact heq_markedFiber hrec (trunkSteps τ v) (trunkAddress (trunkSteps τ v)) v
      _ hv _ rfl (trunkAddress_trunkSteps τ v hv)
  right_inv ts := by
    apply Subtype.ext
    exact detach_attachForest s ts.1 ts.2

private theorem tsum_weight_card_eq_marked (p : ℕ → ℝ≥0∞) (n : ℕ) (s : List SpineStep) :
    (∑' τ : {τ : PlaneTree // τ.size = n},
      PlaneTree.weight p τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = s)).card) =
      ∑' q : markedTrunk s, if q.1.size = n then PlaneTree.weight p q.1 else 0 := by
  classical
  calc
    _ = ∑' τ : PlaneTree, if τ.size = n then PlaneTree.weight p τ *
        (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card else 0 := by
      calc
        _ = ∑' τ : PlaneTree, Set.indicator {τ : PlaneTree | τ.size = n} (fun τ =>
            PlaneTree.weight p τ *
              (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card) τ :=
          @tsum_subtype ℝ≥0∞ PlaneTree _ _ {τ : PlaneTree | τ.size = n} (fun τ =>
            PlaneTree.weight p τ *
              (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card)
        _ = _ := by
          apply tsum_congr
          intro τ
          simp [Set.indicator]
    _ = ∑' τ : PlaneTree, ∑' v : {v : τ.Vertex // trunkSteps τ v.1 = s},
        if τ.size = n then PlaneTree.weight p τ else 0 := by
      apply tsum_congr
      intro τ
      by_cases hτ : τ.size = n
      · simp only [hτ, ite_eq_left]
        simp [tsum_fintype, Fintype.card_subtype, nsmul_eq_mul, mul_comm]
      · simp [hτ]
    _ = _ := (ENNReal.tsum_sigma' (fun q : markedTrunk s =>
      if q.1.size = n then PlaneTree.weight p q.1 else 0)).symm

/-- Exact weighted count of trees and vertices with a prescribed trunk. There is deliberately
no size guard: truncated subtraction makes both sides vanish when the proposed residual size is
too small. The sum is the spinal decomposition of [KortchemskiRichier2020], without a TV
assertion. -/
theorem tsum_weight_card_trunkSteps (p : ℕ → ℝ≥0∞) (n : ℕ) (s : List SpineStep) :
    (∑' τ : {τ : PlaneTree // τ.size = n},
      PlaneTree.weight p τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = s)).card) =
      trunkWeight p s * forestWeight p (trunkLeaves s) (n - s.length) := by
  rw [tsum_weight_card_eq_marked]
  by_cases hsn : s.length ≤ n
  · let F : {ts : PlaneForest // ts.length = trunkLeaves s} → ℝ≥0∞ := fun ts =>
      if s.length + PlaneForest.size ts.1 = n then
        trunkWeight p s * (ts.1.map (PlaneTree.weight p)).prod else 0
    calc
      (∑' q : markedTrunk s, if q.1.size = n then PlaneTree.weight p q.1 else 0) =
          ∑' ts : {ts : PlaneForest // ts.length = trunkLeaves s}, F ts := by
        rw [← (detachMarked s).tsum_eq F]
        apply tsum_congr
        rintro ⟨τ, ⟨v, hv⟩, hs⟩
        subst s
        have hlen : v.length = (trunkSteps τ v).length := by
          calc
            v.length = (trunkAddress (trunkSteps τ v)).length := by
              rw [trunkAddress_trunkSteps τ v hv]
            _ = (trunkSteps τ v).length := by simp [trunkAddress]
        change (if τ.size = n then PlaneTree.weight p τ else 0) =
          F (detachMarked (trunkSteps τ v) ⟨τ, ⟨⟨v, hv⟩, rfl⟩⟩)
        rw [show detachMarked (trunkSteps τ v) ⟨τ, ⟨⟨v, hv⟩, rfl⟩⟩ =
          ⟨detachForest τ v, length_detachForest τ v hv⟩ from rfl]
        dsimp only [F]
        rw [← hlen, weight_detachForest p τ v hv, size_detachForest τ v hv]
      _ = trunkWeight p s * ∑' ts : {ts : PlaneForest // ts.length = trunkLeaves s},
          if PlaneForest.size ts.1 = n - s.length then
            (ts.1.map (PlaneTree.weight p)).prod else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro ts
        dsimp [F]
        by_cases hsz : PlaneForest.size ts.1 = n - s.length
        · have heq : s.length + PlaneForest.size ts.1 = n := by omega
          simp only [ite_eq_left heq, ite_eq_left hsz]
        · have hne : s.length + PlaneForest.size ts.1 ≠ n := by omega
          simp [hsz, hne]
      _ = trunkWeight p s * forestWeight p (trunkLeaves s) (n - s.length) := by
        rw [forestWeight]
        congr 1
        calc
          _ = ∑' ts : PlaneForest, Set.indicator {ts : PlaneForest |
                ts.length = trunkLeaves s}
              (fun ts => if PlaneForest.size ts = n - s.length then
                (ts.map (PlaneTree.weight p)).prod else 0) ts :=
            @tsum_subtype ℝ≥0∞ PlaneForest _ _ {ts : PlaneForest |
              ts.length = trunkLeaves s}
              (fun ts => if PlaneForest.size ts = n - s.length then
                (ts.map (PlaneTree.weight p)).prod else 0)
          _ = _ := by
            apply tsum_congr
            intro ts
            by_cases hlen : ts.length = trunkLeaves s <;>
              simp [Set.indicator, hlen]
  · have hzero : (∑' q : markedTrunk s,
        if q.1.size = n then PlaneTree.weight p q.1 else 0) = 0 := by
      apply ENNReal.tsum_eq_zero.mpr
      rintro ⟨τ, ⟨v, hv⟩, hs⟩
      have hsize := size_detachForest τ v hv
      have hlen : v.length = s.length := by
        calc
          v.length = (trunkAddress (trunkSteps τ v)).length := by
            rw [trunkAddress_trunkSteps τ v hv]
          _ = (trunkSteps τ v).length := by simp [trunkAddress]
          _ = s.length := congrArg List.length hs
      have hle : s.length ≤ τ.size := by omega
      simp only [ite_eq_right_iff]
      intro hτ
      omega
    rw [hzero, forestWeight_eq_zero_of_lt p (by
      have := one_le_trunkLeaves s
      omega)]
    simp

/-- Product law of `h` independent size-biased degrees with uniform one-based spine children.
The probability-measure instance fixes the offspring-law domain inherited from `spineStepLaw`;
the two mean premises make size-biasing finite and nonzero. At height zero this is the unit atom
on the empty tuple. This is `Trunk*_h` in [KortchemskiRichier2020]. -/
@[no_expose]
noncomputable def trunkStarLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (h : ℕ) :
    Measure (Fin h → SpineStep) :=
  Measure.pi (fun _ : Fin h => (spineStepLaw μ hm0 hmfin).toMeasure)

/-- Atom of the independent size-biased trunk law. -/
theorem trunkStarLaw_apply_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (h : ℕ)
    (s : Fin h → SpineStep) :
    trunkStarLaw μ hm0 hmfin h {s} =
      ∏ i : Fin h, μ {(s i).1.1} / offspringMean μ := by
  rw [trunkStarLaw, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), spineStepLaw_apply]

/-- Critical-law adapter for the size-biased trunk, avoiding duplicate mean-side hypotheses in
Gaussian clients. -/
noncomputable def criticalTrunkStarLaw (μ : PMF ℕ) (hμ : IsCritical μ) (h : ℕ) :
    Measure (Fin h → SpineStep) :=
  trunkStarLaw μ.toMeasure
    (by
      have hm : offspringMean μ.toMeasure = 1 :=
        (isCritical_iff_offspringMean_eq_one μ).mp hμ
      rw [hm]
      exact one_ne_zero)
    (by
      have hm : offspringMean μ.toMeasure = 1 :=
        (isCritical_iff_offspringMean_eq_one μ).mp hμ
      rw [hm]
      exact ENNReal.one_ne_top) h

/-- Singleton atom of the critical independent trunk law, expressed as its unnormalized trunk
weight. -/
theorem criticalTrunkStarLaw_apply_singleton {μ : PMF ℕ} (hμ : IsCritical μ)
    {h : ℕ} (s : Fin h → SpineStep) :
    criticalTrunkStarLaw μ hμ h {s} =
      trunkWeight (fun k => μ k) (List.ofFn s) := by
  have hm : offspringMean μ.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one μ).mp hμ
  rw [criticalTrunkStarLaw, trunkStarLaw_apply_singleton, trunkWeight,
    List.map_ofFn, List.prod_ofFn, hm]
  simp [PMF.toMeasure_apply_singleton]

/-- Exact size-conditioned uniform-vertex trunk atom. At admissible size the left side is the
conditional atom averaged over vertices. On the right, the detached-forest quotient is multiplied
by the independent size-biased trunk atom; under criticality this atom equals `trunkWeight`.
This is the exact transfer of [KortchemskiRichier2020], `prop:bias`; no TV theorem is used. -/
theorem exactUniformVertex_trunkSteps_eq {μ : PMF ℕ} (hμ : IsCritical μ)
    {n : ℕ} (hn : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0)
    {h : ℕ} (s : Fin h → SpineStep) :
    (n : ℝ≥0∞)⁻¹ * ∑' τ : {τ : PlaneTree // τ.size = n},
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] {τ.1.toLocallyFinite} *
        (Finset.univ.filter
          (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = List.ofFn s)).card =
      criticalTrunkStarLaw μ hμ h {s} *
        forestWeight μ (trunkLeaves (List.ofFn s)) (n - h) /
          ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n)) := by
  have hterm (t : {t : PlaneTree // t.size = n}) :
      (bienaymeLaw μ.toMeasure)[|sizeEvent n] {t.1.toLocallyFinite} *
          (Finset.univ.filter
            (fun v : t.1.Vertex => trunkSteps t.1 v.1 = List.ofFn s)).card =
        (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ *
          (PlaneTree.weight (fun k => μ k) t.1 *
            (Finset.univ.filter
              (fun v : t.1.Vertex => trunkSteps t.1 v.1 = List.ofFn s)).card) := by
    rw [cond_sizeEvent_singleton, ite_eq_left t.2]
    have hw : PlaneTree.weight (fun d => μ.toMeasure {d}) t.1 =
        PlaneTree.weight (fun k => μ k) t.1 := by
      congr 2
      funext k
      exact PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k)
    rw [hw, ENNReal.div_eq_inv_mul]
    ac_rfl
  simp_rw [hterm]
  have hcount := tsum_weight_card_trunkSteps (fun k => μ k) n (List.ofFn s)
  have hmul : ((n : ℝ≥0∞) * bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ =
      (n : ℝ≥0∞)⁻¹ * (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ :=
    ENNReal.mul_inv (Or.inr (measure_ne_top _ _)) (Or.inr hn)
  rw [ENNReal.tsum_mul_left, criticalTrunkStarLaw_apply_singleton, hcount]
  simp only [ENNReal.div_eq_inv_mul, List.length_ofFn]
  rw [hmul]
  ac_rfl

end BGW.Spine
