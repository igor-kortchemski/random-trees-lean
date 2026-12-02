/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Contracted

/-!
# Narrow consumer for the contracted discrete looptree

This consumer checks the quotient and graph APIs on explicit binary, nested, ternary, and unary
plane trees, including the [CurienKortchemski2015] metric bounds.
-/

@[expose] public section

namespace BGW.Looptrees

private theorem invariant_of_eqvGen {α : Type} {r : α → α → Prop} {P : α → Prop}
    (hr : ∀ x y, r x y → (P x ↔ P y)) {x y : α}
    (h : Relation.EqvGen r x y) : P x ↔ P y := by
  induction h with
  | rel x y h => exact hr x y h
  | refl x => exact Iff.rfl
  | symm x y h ih => exact ih.symm
  | trans x y z hxy hyz ihx ihy => exact ihx.trans ihy

private theorem dist_eq_two_of_two_steps {V : Type} {G : SimpleGraph V}
    (hconn : G.Connected) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hnadj : ¬G.Adj x z) (hne : x ≠ z) : G.dist x z = 2 := by
  have hxy' : G.dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxy
  have hyz' : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hyz
  have htri := hconn.dist_triangle (u := x) (v := y) (w := z)
  apply Nat.le_antisymm (by omega)
  have hpos := hconn.pos_dist_of_ne hne
  by_contra hn
  have hle : G.dist x z ≤ 1 := by omega
  have hone : G.dist x z = 1 := by omega
  exact hnadj (SimpleGraph.dist_eq_one_iff_adj.mp hone)

private def binaryTree : BGW.PlaneTree := BGW.PlaneTree.node [BGW.PlaneTree.leaf,
  BGW.PlaneTree.leaf]

private def binaryRoot : LoopPrimePoint binaryTree :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil _⟩⟩
private def binaryZero : LoopPrimePoint binaryTree :=
  ⟨⟨[0], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩
private def binaryOne : LoopPrimePoint binaryTree :=
  ⟨⟨[1], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩

private def binaryRootClass (x : LoopPrimePoint binaryTree) : Prop :=
  x = binaryRoot ∨ x = binaryOne

private theorem binaryRootClass_rel {x y : LoopPrimePoint binaryTree}
    (h : lastChildRel binaryTree x y) : binaryRootClass x ↔ binaryRootClass y := by
  have hc : childCount binaryTree [] = 2 := by decide
  constructor
  · intro hx
    rcases hx with rfl | rfl
    · right
      apply LoopPrimePoint.ext
      apply Subtype.ext
      simpa [binaryRoot, binaryOne, hc] using h.2
    · exfalso
      have hpos := h.1
      change 0 < childCount binaryTree [1] at hpos
      have hz : childCount binaryTree [1] = 0 := by decide
      omega
  · intro hy
    rcases hy with rfl | rfl
    · exfalso
      have hlen := congrArg List.length h.2
      simp [binaryRoot] at hlen
    · left
      apply LoopPrimePoint.ext
      apply Subtype.ext
      have hadd : [1] = x.val.1 ++ [childCount binaryTree x.val.1 - 1] := by
        simpa [binaryOne] using h.2
      rcases List.singleton_eq_append_iff.1 hadd with ⟨hx, _⟩ | ⟨_, hk⟩
      · exact hx
      · simp at hk

private theorem binaryRoot_ne_zero : toContracted binaryTree binaryRoot ≠
    toContracted binaryTree binaryZero := by
  intro h
  have hc := invariant_of_eqvGen (P := binaryRootClass)
    (fun _ _ => binaryRootClass_rel) ((toContracted_eq_iff binaryTree _ _).1 h)
  simp only [binaryRootClass] at hc
  simp only [binaryRoot, binaryZero, binaryOne] at hc
  rcases hc.mp (Or.inl trivial) with h0 | h1
  · have ha := congrArg (fun z : LoopPrimePoint binaryTree => z.val.1) h0
    simp at ha
  · have ha := congrArg (fun z : LoopPrimePoint binaryTree => z.val.1) h1
    simp at ha

private theorem binaryRoot_one_lastChild : lastChildRel binaryTree binaryRoot binaryOne := by
  refine ⟨by decide, ?_⟩
  rfl

private theorem binaryRoot_one_adj : (loopPrimeGraph binaryTree).Adj binaryRoot binaryOne :=
  loopPrimeGraph_adj_of_lastChildRel binaryRoot_one_lastChild

private theorem binaryRoot_zero_adj : (loopPrimeGraph binaryTree).Adj binaryRoot binaryZero := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint binaryTree => z.val.1) h
  simp [binaryRoot, binaryZero] at ha

private theorem binaryRoot_contracted_one : toContracted binaryTree binaryRoot =
    toContracted binaryTree binaryOne :=
  (toContracted_eq_iff binaryTree _ _).2 (.rel _ _ binaryRoot_one_lastChild)

private theorem binaryRoot_zero_contracted_adj :
    (contractedGraph binaryTree).Adj (toContracted binaryTree binaryRoot)
      (toContracted binaryTree binaryZero) :=
  (contractedGraph_adj_iff binaryTree _ _).2
    ⟨binaryRoot_ne_zero, binaryRoot, binaryZero, binaryRoot_zero_adj, rfl, rfl⟩

example : dist (toContracted binaryTree binaryRoot) (toContracted binaryTree binaryZero) = 1 := by
  rw [dist_contracted_eq, SimpleGraph.dist_eq_one_iff_adj.mpr binaryRoot_zero_contracted_adj,
    Nat.cast_one]

example : dist binaryRoot binaryOne = 1 := by
  rw [dist_loopPrime_eq, SimpleGraph.dist_eq_one_iff_adj.mpr binaryRoot_one_adj, Nat.cast_one]

example : dist (toContracted binaryTree binaryRoot) (toContracted binaryTree binaryOne) = 0 := by
  rw [binaryRoot_contracted_one, dist_self]

example : dist binaryRoot binaryZero = 1 := by
  rw [dist_loopPrime_eq, SimpleGraph.dist_eq_one_iff_adj.mpr binaryRoot_zero_adj, Nat.cast_one]

private theorem binary_height : binaryTree.treeHeight = 1 := by decide

example : |dist binaryRoot binaryZero -
    dist (toContracted binaryTree binaryRoot) (toContracted binaryTree binaryZero)| ≤
      2 * (1 : ℝ) := by
  simpa only [binary_height, Nat.cast_one] using
    toContracted_distortion_le_two_mul_treeHeight binaryTree binaryRoot binaryZero

example : GromovHausdorff.ghDist (LoopPrimePoint binaryTree)
    (ContractedLoopPoint binaryTree) ≤ 2 * (1 : ℝ) := by
  simpa only [binary_height, Nat.cast_one] using ghDist_loopPrime_contracted_le binaryTree

example : toContracted binaryTree binaryRoot ≠ toContracted binaryTree binaryZero :=
  binaryRoot_ne_zero

example (x : ContractedLoopPoint binaryTree) : ∃ y : LoopPrimePoint binaryTree,
    toContracted binaryTree y = x := toContracted_surjective binaryTree x

example : (contractedGraph binaryTree).Connected := contractedGraph_connected binaryTree

example : dist (toContracted binaryTree binaryRoot) (toContracted binaryTree binaryZero) =
    ((contractedGraph binaryTree).dist (toContracted binaryTree binaryRoot)
      (toContracted binaryTree binaryZero) : ℝ) :=
  dist_contracted_eq binaryTree _ _

example : dist (toContracted binaryTree binaryRoot) (toContracted binaryTree binaryZero) ≤
    dist binaryRoot binaryZero := dist_toContracted_le binaryTree binaryRoot binaryZero

example : dist binaryRoot binaryOne ≤ (binaryTree.treeHeight : ℝ) :=
  dist_le_treeHeight_of_toContracted_eq binaryTree binaryRoot_contracted_one

private def nestedTree : BGW.PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.node [BGW.PlaneTree.leaf], BGW.PlaneTree.leaf]

private def nestedRoot : LoopPrimePoint nestedTree :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil _⟩⟩
private def nestedZero : LoopPrimePoint nestedTree :=
  ⟨⟨[0], ⟨BGW.PlaneTree.node [BGW.PlaneTree.leaf], rfl⟩⟩⟩
private def nestedZeroZero : LoopPrimePoint nestedTree :=
  ⟨⟨[0, 0], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩
private def nestedOne : LoopPrimePoint nestedTree :=
  ⟨⟨[1], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩

private def nestedRootClass (x : LoopPrimePoint nestedTree) : Prop :=
  x = nestedRoot ∨ x = nestedOne

private theorem nestedRootClass_rel {x y : LoopPrimePoint nestedTree}
    (h : lastChildRel nestedTree x y) : nestedRootClass x ↔ nestedRootClass y := by
  have hc : childCount nestedTree [] = 2 := by decide
  constructor
  · intro hx
    rcases hx with rfl | rfl
    · right
      apply LoopPrimePoint.ext
      apply Subtype.ext
      simpa [nestedRoot, nestedOne, hc] using h.2
    · exfalso
      have hpos := h.1
      change 0 < childCount nestedTree [1] at hpos
      have hz : childCount nestedTree [1] = 0 := by decide
      omega
  · intro hy
    rcases hy with rfl | rfl
    · exfalso
      have hlen := congrArg List.length h.2
      simp [nestedRoot] at hlen
    · left
      apply LoopPrimePoint.ext
      apply Subtype.ext
      have hadd : [1] = x.val.1 ++ [childCount nestedTree x.val.1 - 1] := by
        simpa [nestedOne] using h.2
      rcases List.singleton_eq_append_iff.1 hadd with ⟨hx, _⟩ | ⟨_, hk⟩
      · exact hx
      · simp at hk

private theorem nestedRoot_ne_zeroZero : toContracted nestedTree nestedRoot ≠
    toContracted nestedTree nestedZeroZero := by
  intro h
  have hc := invariant_of_eqvGen (P := nestedRootClass)
    (fun _ _ => nestedRootClass_rel) ((toContracted_eq_iff nestedTree _ _).1 h)
  simp only [nestedRootClass] at hc
  simp only [nestedRoot, nestedZeroZero, nestedOne] at hc
  rcases hc.mp (Or.inl trivial) with h0 | h1
  · have ha := congrArg (fun z : LoopPrimePoint nestedTree => z.val.1) h0
    simp at ha
  · have ha := congrArg (fun z : LoopPrimePoint nestedTree => z.val.1) h1
    simp at ha

private theorem nestedZero_zeroZero_lastChild : lastChildRel nestedTree nestedZero nestedZeroZero :=
  ⟨by decide, rfl⟩

private theorem nestedZero_zeroZero_eq : toContracted nestedTree nestedZero =
    toContracted nestedTree nestedZeroZero :=
  (toContracted_eq_iff nestedTree _ _).2 (.rel _ _ nestedZero_zeroZero_lastChild)

private theorem nestedRoot_zeroZero_adj :
    (contractedGraph nestedTree).Adj (toContracted nestedTree nestedRoot)
      (toContracted nestedTree nestedZeroZero) := by
  apply (contractedGraph_adj_iff nestedTree _ _).2
  refine ⟨nestedRoot_ne_zeroZero, nestedRoot, nestedZero, ?_, rfl, nestedZero_zeroZero_eq⟩
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint nestedTree => z.val.1) h
  simp [nestedRoot, nestedZero] at ha

private theorem nestedRoot_zero_adj : (loopPrimeGraph nestedTree).Adj nestedRoot nestedZero := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint nestedTree => z.val.1) h
  simp [nestedRoot, nestedZero] at ha

private theorem nestedZero_zeroZero_adj :
    (loopPrimeGraph nestedTree).Adj nestedZero nestedZeroZero :=
  loopPrimeGraph_adj_of_lastChildRel nestedZero_zeroZero_lastChild

private theorem nestedRoot_zeroZero_not_adj : ¬(loopPrimeGraph nestedTree).Adj nestedRoot
    nestedZeroZero := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨hne, h | h⟩
  · rcases h with ⟨p, a, hr, hz⟩ | hz | hz
    · have hlen := congrArg List.length hr
      simp [nestedRoot] at hlen
    · simp [nestedRoot, nestedZeroZero] at hz
    · simp [nestedRoot, nestedZeroZero] at hz
  · rcases h with ⟨p, a, hz, hr⟩ | hr | hr
    · have hlen := congrArg List.length hr
      simp [nestedRoot] at hlen
    · simp [nestedRoot, nestedZeroZero] at hr
    · simp [nestedRoot, nestedZeroZero] at hr

example : dist nestedRoot nestedZeroZero = 2 := by
  rw [dist_loopPrime_eq]
  exact_mod_cast dist_eq_two_of_two_steps (loopPrimeGraph_connected nestedTree)
    nestedRoot_zero_adj nestedZero_zeroZero_adj nestedRoot_zeroZero_not_adj (by
      intro h
      have ha := congrArg (fun z : LoopPrimePoint nestedTree => z.val.1) h
      simp [nestedRoot, nestedZeroZero] at ha)

example : dist (toContracted nestedTree nestedRoot)
    (toContracted nestedTree nestedZeroZero) = 1 := by
  rw [dist_contracted_eq, SimpleGraph.dist_eq_one_iff_adj.mpr nestedRoot_zeroZero_adj, Nat.cast_one]

example : toContracted nestedTree nestedRoot ≠ toContracted nestedTree nestedZeroZero :=
  nestedRoot_ne_zeroZero

example : toContracted nestedTree nestedZero = toContracted nestedTree nestedZeroZero :=
  nestedZero_zeroZero_eq

private def ternaryTree : BGW.PlaneTree := BGW.PlaneTree.node [BGW.PlaneTree.leaf,
  BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]

private def ternaryRoot : LoopPrimePoint ternaryTree :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil _⟩⟩
private def ternaryZero : LoopPrimePoint ternaryTree :=
  ⟨⟨[0], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩
private def ternaryOne : LoopPrimePoint ternaryTree :=
  ⟨⟨[1], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩
private def ternaryTwo : LoopPrimePoint ternaryTree :=
  ⟨⟨[2], ⟨BGW.PlaneTree.leaf, rfl⟩⟩⟩

private def ternaryRootClass (x : LoopPrimePoint ternaryTree) : Prop :=
  x = ternaryRoot ∨ x = ternaryTwo

private theorem ternaryRootClass_rel {x y : LoopPrimePoint ternaryTree}
    (h : lastChildRel ternaryTree x y) : ternaryRootClass x ↔ ternaryRootClass y := by
  have hc : childCount ternaryTree [] = 3 := by decide
  constructor
  · intro hx
    rcases hx with rfl | rfl
    · right
      apply LoopPrimePoint.ext
      apply Subtype.ext
      simpa [ternaryRoot, ternaryTwo, hc] using h.2
    · exfalso
      have hpos := h.1
      change 0 < childCount ternaryTree [2] at hpos
      have hz : childCount ternaryTree [2] = 0 := by decide
      omega
  · intro hy
    rcases hy with rfl | rfl
    · exfalso
      have hlen := congrArg List.length h.2
      simp [ternaryRoot] at hlen
    · left
      apply LoopPrimePoint.ext
      apply Subtype.ext
      have hadd : [2] = x.val.1 ++ [childCount ternaryTree x.val.1 - 1] := by
        simpa [ternaryTwo] using h.2
      rcases List.singleton_eq_append_iff.1 hadd with ⟨hx, _⟩ | ⟨_, hk⟩
      · exact hx
      · simp at hk

private def ternaryZeroClass (x : LoopPrimePoint ternaryTree) : Prop := x = ternaryZero

private theorem ternaryZeroClass_rel {x y : LoopPrimePoint ternaryTree}
    (h : lastChildRel ternaryTree x y) : ternaryZeroClass x ↔ ternaryZeroClass y := by
  have hc : childCount ternaryTree [] = 3 := by decide
  constructor
  · intro hx
    exfalso
    change x = ternaryZero at hx
    subst x
    have hpos := h.1
    change 0 < childCount ternaryTree [0] at hpos
    have hz : childCount ternaryTree [0] = 0 := by decide
    omega
  · intro hy
    change y = ternaryZero at hy
    subst y
    apply LoopPrimePoint.ext
    apply Subtype.ext
    have hadd : [0] = x.val.1 ++ [childCount ternaryTree x.val.1 - 1] := by
      simpa [ternaryZero] using h.2
    rcases List.singleton_eq_append_iff.1 hadd with ⟨hx, hk⟩ | ⟨hx, hk⟩
    · rw [hx, hc] at hk
      simp at hk
    · exact hx

private theorem ternaryRoot_two_eq : toContracted ternaryTree ternaryRoot =
    toContracted ternaryTree ternaryTwo := by
  apply (toContracted_eq_iff ternaryTree _ _).2
  exact .rel _ _ ⟨by decide, rfl⟩

private theorem ternaryRoot_ne_zero : toContracted ternaryTree ternaryRoot ≠
    toContracted ternaryTree ternaryZero := by
  intro h
  have hc := invariant_of_eqvGen (P := ternaryRootClass)
    (fun _ _ => ternaryRootClass_rel) ((toContracted_eq_iff ternaryTree _ _).1 h)
  simp only [ternaryRootClass] at hc
  simp only [ternaryRoot, ternaryTwo, ternaryZero] at hc
  rcases hc.mp (Or.inl trivial) with h0 | h2
  · have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h0
    simp at ha
  · have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h2
    simp at ha

private theorem ternaryZero_ne_one : toContracted ternaryTree ternaryZero ≠
    toContracted ternaryTree ternaryOne := by
  intro h
  have hc := invariant_of_eqvGen (P := ternaryZeroClass)
    (fun _ _ => ternaryZeroClass_rel) ((toContracted_eq_iff ternaryTree _ _).1 h)
  have hz : ternaryZeroClass ternaryZero := rfl
  have ho : ternaryZeroClass ternaryOne := hc.mp hz
  have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) ho
  simp [ternaryZero, ternaryOne] at ha

private theorem ternaryRoot_zero_adj :
    (loopPrimeGraph ternaryTree).Adj ternaryRoot ternaryZero := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inl rfl))⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h
  simp [ternaryRoot, ternaryZero] at ha

private theorem ternaryZero_one_adj :
    (loopPrimeGraph ternaryTree).Adj ternaryZero ternaryOne := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨[], 0, rfl, rfl⟩)⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h
  simp [ternaryZero, ternaryOne] at ha

private theorem ternaryOne_two_adj :
    (loopPrimeGraph ternaryTree).Adj ternaryOne ternaryTwo := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨[], 1, rfl, rfl⟩)⟩
  intro h
  have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h
  simp [ternaryOne, ternaryTwo] at ha

private theorem ternaryZero_two_not_adj :
    ¬(loopPrimeGraph ternaryTree).Adj ternaryZero ternaryTwo := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  rintro ⟨hne, h | h⟩
  · rcases h with ⟨p, a, hz, ht⟩ | ht | ht
    · have hp : p = [] := by
        rcases List.singleton_eq_append_iff.1 hz with hp | hp
        · exact hp.1
        · have hk := hp.2
          simp at hk
      subst p
      injection hz with ha
      injection ht with ha'
      omega
    · simp [ternaryZero, ternaryTwo] at ht
    · simp [ternaryZero, ternaryTwo] at ht
  · rcases h with ⟨p, a, ht, hz⟩ | hz | hz
    · have hp : p = [] := by
        rcases List.singleton_eq_append_iff.1 ht with hp | hp
        · exact hp.1
        · have hk := hp.2
          simp at hk
      subst p
      injection hz with ha
      injection ht with ha'
      omega
    · simp [ternaryZero, ternaryTwo] at hz
    · simp [ternaryZero, ternaryTwo] at hz

private theorem ternaryZero_two_source_dist : dist ternaryZero ternaryTwo = 2 := by
  rw [dist_loopPrime_eq]
  exact_mod_cast dist_eq_two_of_two_steps (loopPrimeGraph_connected ternaryTree)
    ternaryZero_one_adj ternaryOne_two_adj ternaryZero_two_not_adj (by
      intro h
      have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h
      simp [ternaryZero, ternaryTwo] at ha)

private theorem ternaryZero_root_contracted_adj :
    (contractedGraph ternaryTree).Adj (toContracted ternaryTree ternaryZero)
      (toContracted ternaryTree ternaryRoot) :=
  (contractedGraph_adj_iff ternaryTree _ _).2
    ⟨ternaryRoot_ne_zero.symm, ternaryZero, ternaryRoot, ternaryRoot_zero_adj.symm, rfl, rfl⟩

example : dist (toContracted ternaryTree ternaryZero)
    (toContracted ternaryTree ternaryTwo) = 1 := by
  rw [← ternaryRoot_two_eq, dist_contracted_eq,
    SimpleGraph.dist_eq_one_iff_adj.mpr ternaryZero_root_contracted_adj, Nat.cast_one]

example : dist ternaryZero ternaryTwo = 2 := ternaryZero_two_source_dist

private theorem ternary_class (a : ContractedLoopPoint ternaryTree) :
    a = toContracted ternaryTree ternaryRoot ∨ a = toContracted ternaryTree ternaryZero ∨
      a = toContracted ternaryTree ternaryOne := by
  obtain ⟨x, rfl⟩ := toContracted_surjective ternaryTree a
  have hmem := (BGW.PlaneTree.mem_vertices_iff ternaryTree x.val.1).2 x.val.property
  change x.val.1 ∈ [[], [0], [1], [2]] at hmem
  simp at hmem
  rcases hmem with h | h | h | h
  · have hx : x = ternaryRoot := LoopPrimePoint.ext (Subtype.ext h)
    exact Or.inl (congrArg (toContracted ternaryTree) hx)
  · have hx : x = ternaryZero := LoopPrimePoint.ext (Subtype.ext h)
    exact Or.inr (Or.inl (congrArg (toContracted ternaryTree) hx))
  · have hx : x = ternaryOne := LoopPrimePoint.ext (Subtype.ext h)
    exact Or.inr (Or.inr (congrArg (toContracted ternaryTree) hx))
  · have hx : x = ternaryTwo := LoopPrimePoint.ext (Subtype.ext h)
    exact Or.inl ((congrArg (toContracted ternaryTree) hx).trans ternaryRoot_two_eq.symm)

private theorem ternary_univ : (Set.univ : Set (ContractedLoopPoint ternaryTree)) =
    {toContracted ternaryTree ternaryRoot, toContracted ternaryTree ternaryZero,
      toContracted ternaryTree ternaryOne} := by
  ext a
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  exact ternary_class a

private theorem ternaryOne_ne_root : toContracted ternaryTree ternaryOne ≠
    toContracted ternaryTree ternaryRoot := by
  intro h
  have hc := invariant_of_eqvGen (P := ternaryRootClass)
    (fun _ _ => ternaryRootClass_rel) ((toContracted_eq_iff ternaryTree _ _).1 h)
  rcases hc.mpr (Or.inl rfl) with h0 | h2
  · have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h0
    simp [ternaryOne, ternaryRoot] at ha
  · have ha := congrArg (fun z : LoopPrimePoint ternaryTree => z.val.1) h2
    simp [ternaryOne, ternaryTwo] at ha

example : (Set.univ : Set (ContractedLoopPoint ternaryTree)).ncard = 3 := by
  apply Set.ncard_eq_three.2
  refine ⟨toContracted ternaryTree ternaryRoot, toContracted ternaryTree ternaryZero,
    toContracted ternaryTree ternaryOne, ternaryRoot_ne_zero, ?_, ternaryZero_ne_one,
    ternary_univ⟩
  exact ternaryOne_ne_root.symm



private def unaryTree : ℕ → BGW.PlaneTree
  | 0 => BGW.PlaneTree.leaf
  | n + 1 => BGW.PlaneTree.node [unaryTree n]

private def unaryAddress (n : ℕ) : List ℕ := List.replicate n 0

private theorem unary_address_spec {n : ℕ} {u : List ℕ} (h : (unaryTree n).IsVertex u) :
    u = unaryAddress u.length ∧ u.length ≤ n := by
  induction n generalizing u with
  | zero =>
    have hu : u = [] := by
      have hm := (BGW.PlaneTree.mem_vertices_iff (unaryTree 0) u).2 h
      simpa [unaryTree] using hm
    subst u
    exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih =>
    cases u with
    | nil => exact ⟨rfl, Nat.zero_le _⟩
    | cons a v =>
      obtain ⟨s, hs⟩ := h
      by_cases ha : a = 0
      · subst a
        have hv : (unaryTree n).IsVertex v := ⟨s, by simpa [unaryTree] using hs⟩
        have hv' := ih hv
        constructor
        · change 0 :: v = unaryAddress (v.length + 1)
          rw [show unaryAddress (v.length + 1) = 0 :: unaryAddress v.length by
            simp [unaryAddress, List.replicate_succ]]
          exact congrArg (List.cons 0) hv'.1
        · simp only [List.length_cons]
          omega
      · simp [unaryTree, ha] at hs

private theorem unaryAddress_isVertex_of_le {n k : ℕ} (h : k ≤ n) :
    (unaryTree n).IsVertex (unaryAddress k) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    exact BGW.PlaneTree.isVertex_nil _
  | succ n ih =>
    cases k with
    | zero => exact BGW.PlaneTree.isVertex_nil _
    | succ k =>
      obtain ⟨s, hs⟩ := ih (Nat.succ_le_succ_iff.mp h)
      refine ⟨s, ?_⟩
      change (unaryTree n).fringe? (unaryAddress k) = some s
      exact hs

private theorem unary_childCount {n : ℕ} {u : List ℕ} (hu : (unaryTree n).IsVertex u)
    (hlen : u.length < n) : childCount (unaryTree n) u = 1 := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    cases u with
    | nil => rfl
    | cons a v =>
      obtain ⟨s, hs⟩ := hu
      by_cases ha : a = 0
      · subst a
        have hv : (unaryTree n).IsVertex v := ⟨s, by simpa [unaryTree] using hs⟩
        change childCount (unaryTree n) v = 1
        apply ih hv
        change v.length + 1 < n + 1 at hlen
        omega
      · simp [unaryTree, ha] at hs

private theorem unaryAddress_isVertex (n : ℕ) : (unaryTree n).IsVertex (unaryAddress n) :=
  unaryAddress_isVertex_of_le (Nat.le_refl n)

private theorem unary_size (n : ℕ) : (unaryTree n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unaryTree, BGW.PlaneTree.size_node, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ih]
    omega

private theorem unary_height (n : ℕ) : (unaryTree n).treeHeight = n := by
  apply le_antisymm
  · rw [BGW.PlaneTree.treeHeight_eq_vertices_sup]
    apply Finset.sup_le
    intro u hu
    have hv : (unaryTree n).IsVertex u :=
      (BGW.PlaneTree.mem_vertices_iff (unaryTree n) u).1 (List.mem_toFinset.mp hu)
    exact (unary_address_spec hv).2
  · rw [BGW.PlaneTree.treeHeight_eq_vertices_sup]
    have hmem : unaryAddress n ∈ (unaryTree n).vertices.toFinset :=
      List.mem_toFinset.mpr ((BGW.PlaneTree.mem_vertices_iff (unaryTree n)
        (unaryAddress n)).2 (unaryAddress_isVertex n))
    have hle := Finset.le_sup (f := List.length) hmem
    simpa [unaryAddress] using hle

private def unaryRoot (n : ℕ) : LoopPrimePoint (unaryTree n) :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil _⟩⟩

private def unaryTip (n : ℕ) : LoopPrimePoint (unaryTree n) :=
  ⟨⟨unaryAddress n, unaryAddress_isVertex n⟩⟩

private theorem unary_eq_root (n : ℕ) (x : LoopPrimePoint (unaryTree n)) :
    toContracted (unaryTree n) x = toContracted (unaryTree n) (unaryRoot n) := by
  induction hk : x.val.1.length using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have hxspec := unary_address_spec x.val.property
    by_cases hk0 : k = 0
    · have hx : x = unaryRoot n := by
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [hxspec.1, hk, hk0]
        rfl
      subst x
      rfl
    · have hxle : x.val.1.length ≤ n := hxspec.2
      have hklen : x.val.1.length = k := hk
      let p : LoopPrimePoint (unaryTree n) :=
        ⟨⟨unaryAddress (k - 1), unaryAddress_isVertex_of_le (by omega)⟩⟩
      have hplen : p.val.1.length = k - 1 := by simp [p, unaryAddress]
      have hpc : childCount (unaryTree n) p.val.1 = 1 := by
        apply unary_childCount p.val.property
        rw [hplen]
        omega
      have hlast : lastChildRel (unaryTree n) p x := by
        constructor
        · rw [hpc]
          omega
        · change x.val.1 = unaryAddress (k - 1) ++
            [childCount (unaryTree n) (unaryAddress (k - 1)) - 1]
          rw [hpc]
          simp only [Nat.reduceSubDiff]
          rw [hxspec.1, hklen]
          calc
            unaryAddress k = List.replicate (k - 1 + 1) 0 := by congr 1; omega
            _ = List.replicate (k - 1) 0 ++ [0] := List.replicate_succ'

      have hxp : toContracted (unaryTree n) x = toContracted (unaryTree n) p :=
        ((toContracted_eq_iff (unaryTree n) _ _).2 (.rel _ _ hlast)).symm
      have hpr : toContracted (unaryTree n) p =
          toContracted (unaryTree n) (unaryRoot n) := by
        apply ih (k - 1) (by omega) p
        exact hplen
      exact hxp.trans hpr

private theorem unaryRoot_tip_eq (n : ℕ) : toContracted (unaryTree n) (unaryRoot n) =
    toContracted (unaryTree n) (unaryTip n) := (unary_eq_root n (unaryTip n)).symm

private theorem unary_contracted_subsingleton (n : ℕ) :
    Subsingleton (ContractedLoopPoint (unaryTree n)) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := toContracted_surjective (unaryTree n) a
  obtain ⟨y, rfl⟩ := toContracted_surjective (unaryTree n) b
  rw [unary_eq_root n x, unary_eq_root n y]

private theorem unary_contractedGraph_eq_bot (n : ℕ) : contractedGraph (unaryTree n) = ⊥ := by
  ext a b
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hab
  exact hab.ne (@Subsingleton.elim _ (unary_contracted_subsingleton n) a b)

example (a b : ContractedLoopPoint (unaryTree 0)) : dist a b = 0 := by
  have hab : a = b := @Subsingleton.elim _ (unary_contracted_subsingleton 0) a b
  rw [hab, dist_self]

example : (unaryTree 0).treeHeight = 0 := unary_height 0

example : toContracted (unaryTree 1) (unaryRoot 1) =
    toContracted (unaryTree 1) (unaryTip 1) := unaryRoot_tip_eq 1

example : unaryRoot 1 ≠ unaryTip 1 := by
  intro h
  have h' := congrArg (fun x : LoopPrimePoint (unaryTree 1) => x.val.1) h
  simp [unaryRoot, unaryTip, unaryAddress] at h'

end BGW.Looptrees
