/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Contracted
public import BGW.Multitype.TwoType.JansonStefansson
import all BGW.Looptrees.CactusAux
import all BGW.Looptrees.Contracted

/-!
# The cactus and the contracted Janson–Stefánsson looptree

White vertices of an even-rooted alternating tree carry the simplified cactus graph. Explicit
last-child chains of the Janson–Stefánsson collapse identify this graph with the contracted
looptree. Address formulas expose the constructions for concrete calculations.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

open BGW.Multitype.TwoType

/-- A white vertex is a valid vertex at even depth. The root is white and colours alternate by
depth, so no additional two-type structure is required. -/
def WhiteVertex (t : PlaneTree) := {v : t.Vertex // Even v.1.length}

/-- A black vertex is a valid vertex at odd depth in the same parity colouring. -/
def BlackVertex (t : PlaneTree) := {v : t.Vertex // Odd v.1.length}

/-- The white parent of a black vertex, supplying the parent entry of `blackCycle`. The validity
and parity obligations are proved inline from the black vertex. -/
def blackParent (t : PlaneTree) (b : BlackVertex t) : WhiteVertex t :=
  ⟨⟨b.1.1.dropLast, isVertex_dropLast b.1.2⟩,
    by
      obtain ⟨k, hk⟩ := b.2
      refine ⟨k, ?_⟩
      simp only [List.length_dropLast]
      omega⟩

/-- The `i`-th white child of a black vertex. Its validity follows from the valid fringe at `b`
and `i.isLt`; its address is one longer than an odd-length address. -/
def blackWhiteChild (t : PlaneTree) (b : BlackVertex t)
    (i : Fin (childCount t b.1.1)) : WhiteVertex t :=
  ⟨⟨b.1.1 ++ [(i : ℕ)],
      by
        obtain ⟨s, hs⟩ := b.1.2
        apply (isVertex_append_singleton_iff hs (i : ℕ)).2
        simpa [childCount, hs] using i.isLt⟩,
    by
      simpa only [List.length_append, List.length_singleton] using b.2.add_one⟩

/-- The white parent followed by the ordered white children of `b`. Its cyclic successor relation
uses the closing successor from the last child back to the parent. A childless black vertex gives
a singleton list, whose cyclic-successor relation gives one reflexive pair; a one-child black
vertex gives two directed occurrences. Simplification in `cactusGraph` removes the resulting loop
or multiplicity. -/
def blackCycle (t : PlaneTree) (b : BlackVertex t) : List (WhiteVertex t) :=
  blackParent t b :: List.ofFn (blackWhiteChild t b)

/-- A black cycle has one parent entry and one entry for each white child. -/
theorem length_blackCycle (t : PlaneTree) (b : BlackVertex t) :
    (blackCycle t b).length = childCount t b.1.1 + 1 := by
  simp [blackCycle, Nat.add_comm]

/-- The first entry of a black cycle is the white parent. -/
theorem blackCycle_get_zero (t : PlaneTree) (b : BlackVertex t) :
    (blackCycle t b)[0]'(by rw [length_blackCycle]; omega) = blackParent t b := rfl

/-- The entry after the parent at offset `i` is the `i`-th white child. -/
theorem blackCycle_get_succ (t : PlaneTree) (b : BlackVertex t)
    (i : Fin (childCount t b.1.1)) :
    (blackCycle t b)[(i : ℕ) + 1]'(by rw [length_blackCycle]; exact Nat.succ_lt_succ i.isLt) =
      blackWhiteChild t b i := by
  simp only [blackCycle, List.getElem_cons_succ, List.getElem_ofFn]

/-- The simplified cactus graph on white vertices. Its underlying directed relation contains the
ordered cycle of every black vertex; `fromRel` adds the reverse edges, removes reflexive edges and
forgets all multiplicities. -/
def cactusGraph (t : PlaneTree) : SimpleGraph (WhiteVertex t) :=
  SimpleGraph.fromRel fun x y =>
    ∃ b : BlackVertex t, (x, y) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)

/-- Adjacency in the cactus is a non-reflexive cyclic-successor pair in either direction.
 -/
theorem cactusGraph_adj_iff (t : PlaneTree) (x y : WhiteVertex t) :
    (cactusGraph t).Adj x y ↔ x ≠ y ∧
      ((∃ b : BlackVertex t, (x, y) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)) ∨
        ∃ b : BlackVertex t, (y, x) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)) := by
  change (SimpleGraph.fromRel _).Adj x y ↔ _
  exact SimpleGraph.fromRel_adj _ _ _


private theorem mem_zip_rotate_one {α : Type*} {x y : α} {l : List α} :
    (x, y) ∈ l.zip (l.rotate 1) ↔
      ∃ i, ∃ hi : i < l.length, x = l[i] ∧
        y = l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega)) := by
  constructor
  · intro h
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp h
    have hi' : i < l.length := by simpa using hi
    simp only [List.getElem_zip, Prod.mk.injEq] at hget
    rw [List.getElem_rotate] at hget
    exact ⟨i, hi', hget.1.symm, hget.2.symm⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp [hi], ?_⟩
    simp only [List.getElem_zip, List.getElem_rotate]

/-- The directed address-level form of a cactus cycle successor: parent to first child,
consecutive child to next child, or last child back to parent. Positivity excludes the truncated
`0` and subtraction cases at a childless black vertex. -/
def cactusAddressRel (t : PlaneTree) (x y : WhiteVertex t) : Prop :=
  (∃ b : BlackVertex t, x.1.1 = b.1.1.dropLast ∧
      y.1.1 = b.1.1 ++ [0] ∧ 0 < childCount t b.1.1) ∨
    (∃ (b : BlackVertex t) (i : ℕ), i + 1 < childCount t b.1.1 ∧
      x.1.1 = b.1.1 ++ [i] ∧ y.1.1 = b.1.1 ++ [i + 1]) ∨
    ∃ b : BlackVertex t, 0 < childCount t b.1.1 ∧
      x.1.1 = b.1.1 ++ [childCount t b.1.1 - 1] ∧ y.1.1 = b.1.1.dropLast

private theorem cactusAddressRel_of_directed (t : PlaneTree) {x y : WhiteVertex t}
    (hne : x ≠ y) (b : BlackVertex t)
    (h : (x, y) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1)) :
    cactusAddressRel t x y := by
  obtain ⟨i, hi, hx, hy⟩ := mem_zip_rotate_one.mp h
  simp only [length_blackCycle] at hi hx hy
  cases i with
  | zero =>
    rw [blackCycle_get_zero] at hx
    by_cases hk : childCount t b.1.1 = 0
    · simp only [hk, Nat.mod_self] at hy
      rw [blackCycle_get_zero] at hy
      exact (hne (hx.trans hy.symm)).elim
    · simp only [Nat.mod_eq_of_lt (by omega : 1 < childCount t b.1.1 + 1)] at hy
      rw [blackCycle_get_succ t b ⟨0, by omega⟩] at hy
      exact Or.inl ⟨b, congrArg (fun w : WhiteVertex t => w.1.1) hx,
        congrArg (fun w : WhiteVertex t => w.1.1) hy, by omega⟩
  | succ j =>
    have hj : j < childCount t b.1.1 := by omega
    rw [blackCycle_get_succ t b ⟨j, hj⟩] at hx
    by_cases hlast : j + 1 = childCount t b.1.1
    · simp only [hlast, Nat.mod_self] at hy
      rw [blackCycle_get_zero] at hy
      refine Or.inr (Or.inr ⟨b, by omega, ?_, congrArg
        (fun w : WhiteVertex t => w.1.1) hy⟩)
      have hji : childCount t b.1.1 - 1 = j := by omega
      simpa only [hji, blackWhiteChild] using congrArg (fun w : WhiteVertex t => w.1.1) hx
    · simp only [Nat.mod_eq_of_lt (by omega : j + 2 < childCount t b.1.1 + 1)] at hy
      rw [blackCycle_get_succ t b ⟨j + 1, by omega⟩] at hy
      exact Or.inr (Or.inl ⟨b, j, by omega,
        congrArg (fun w : WhiteVertex t => w.1.1) hx,
        congrArg (fun w : WhiteVertex t => w.1.1) hy⟩)

private theorem directed_of_cactusAddressRel (t : PlaneTree) {x y : WhiteVertex t}
    (h : cactusAddressRel t x y) :
    ∃ b : BlackVertex t, (x, y) ∈ (blackCycle t b).zip ((blackCycle t b).rotate 1) := by
  rcases h with ⟨b, hx, hy, hk⟩ | ⟨b, i, hi, hx, hy⟩ | ⟨b, hk, hx, hy⟩
  · have hxp : x = blackParent t b := Subtype.ext (Subtype.ext hx)
    have hyc : y = blackWhiteChild t b ⟨0, hk⟩ := Subtype.ext (Subtype.ext hy)
    refine ⟨b, mem_zip_rotate_one.mpr ⟨0, by simp [length_blackCycle],
      hxp.trans (blackCycle_get_zero t b).symm, ?_⟩⟩
    simpa only [length_blackCycle, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 <
      childCount t b.1.1 + 1)] using
          hyc.trans (blackCycle_get_succ t b ⟨0, hk⟩).symm
  · have hxc : x = blackWhiteChild t b ⟨i, by omega⟩ := Subtype.ext (Subtype.ext hx)
    have hyc : y = blackWhiteChild t b ⟨i + 1, hi⟩ := Subtype.ext (Subtype.ext hy)
    refine ⟨b, mem_zip_rotate_one.mpr ⟨i + 1, by simp [length_blackCycle]; omega,
      hxc.trans (blackCycle_get_succ t b ⟨i, by omega⟩).symm, ?_⟩⟩
    simpa only [length_blackCycle, Nat.mod_eq_of_lt (by omega : i + 2 <
      childCount t b.1.1 + 1)] using
        hyc.trans (blackCycle_get_succ t b ⟨i + 1, hi⟩).symm
  · have hxc : x = blackWhiteChild t b ⟨childCount t b.1.1 - 1, by omega⟩ :=
      Subtype.ext (Subtype.ext hx)
    have hyp : y = blackParent t b := Subtype.ext (Subtype.ext hy)
    have hx0 : x = (blackCycle t b)[childCount t b.1.1]'(by
        simp [length_blackCycle]) := by
      simpa only [Nat.sub_add_cancel hk] using hxc.trans
        (blackCycle_get_succ t b ⟨childCount t b.1.1 - 1, by omega⟩).symm
    refine ⟨b, mem_zip_rotate_one.mpr ⟨childCount t b.1.1,
      by simp [length_blackCycle], hx0, ?_⟩⟩
    simpa only [length_blackCycle, Nat.add_sub_cancel, Nat.mod_self] using
      hyp.trans (blackCycle_get_zero t b).symm

/-- Geometric characterization of cactus adjacency by the addresses of a cyclic-successor pair.
Unlike the list-membership form, this directly supports concrete adjacency and non-adjacency
checks. -/
theorem cactusGraph_adj_address_iff (t : PlaneTree) (x y : WhiteVertex t) :
    (cactusGraph t).Adj x y ↔ x ≠ y ∧
      (cactusAddressRel t x y ∨ cactusAddressRel t y x) := by
  rw [cactusGraph_adj_iff]
  constructor
  · rintro ⟨hne, h | h⟩
    · obtain ⟨b, h⟩ := h
      exact ⟨hne, Or.inl (cactusAddressRel_of_directed t hne b h)⟩
    · obtain ⟨b, h⟩ := h
      exact ⟨hne, Or.inr (cactusAddressRel_of_directed t hne.symm b h)⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (directed_of_cactusAddressRel t h)⟩
    · exact ⟨hne, Or.inr (directed_of_cactusAddressRel t h)⟩


/-- A valid vertex whose fringe is the singleton tree. -/
def LeafPoint (t : PlaneTree) := {v : t.Vertex // t.IsLeaf v.1}

/-- Send a leaf to its last-child-chain class. -/
def leafToContracted (t : PlaneTree) (x : LeafPoint t) : ContractedLoopPoint t :=
  toContracted t ⟨x.1⟩

private theorem eq_of_reflTransGen_of_isLeaf {τ : PlaneTree} {x y : LoopPrimePoint τ}
    (hx : τ.IsLeaf x.val.1) (h : Relation.ReflTransGen (lastChildRel τ) x y) : x = y := by
  induction h with
  | refl => rfl
  | @tail y z hxy hyz ih =>
    have heq : x = y := ih
    subst y
    have hk : 0 < childCount τ x.val.1 := hyz.1
    rw [childCount, hx] at hk
    simp [PlaneTree.leaf, PlaneTree.rootDegree] at hk

/-- Two leaves in the same last-child-chain class are equal: the terminal leaf in a chain is
unique. -/
theorem leafToContracted_injective (t : PlaneTree) :
    Function.Injective (leafToContracted t) := by
  intro x y hxy
  have hq : toContracted t ⟨x.1⟩ = toContracted t ⟨y.1⟩ := hxy
  obtain ⟨z, hzx, hzy⟩ := exists_common_ancestor_of_eqvGen
    ((toContracted_eq_iff t ⟨x.1⟩ ⟨y.1⟩).mp hq)
  rcases Relation.ReflTransGen.total_of_right_unique (lastChildRel_right_unique t) hzx hzy with
    hxy' | hyx'
  · have heq := eq_of_reflTransGen_of_isLeaf x.2 hxy'
    exact Subtype.ext (congrArg LoopPrimePoint.val heq)
  · have heq := eq_of_reflTransGen_of_isLeaf y.2 hyx'
    exact Subtype.ext (congrArg LoopPrimePoint.val heq.symm)

private theorem childCount_pos_of_not_isLeaf {τ : PlaneTree} (x : LoopPrimePoint τ)
    (hx : ¬τ.IsLeaf x.val.1) : 0 < childCount τ x.val.1 := by
  by_contra h
  have hk : childCount τ x.val.1 = 0 := Nat.eq_zero_of_not_pos h
  obtain ⟨s, hs⟩ := x.val.property
  have hdeg : s.rootDegree = 0 := by simpa [childCount, hs] using hk
  have hsleaf : s = PlaneTree.leaf := by
    apply PlaneTree.ext
    have hc : s.children = [] := List.length_eq_zero_iff.mp hdeg
    simp [PlaneTree.leaf, hc]
  apply hx
  rw [PlaneTree.IsLeaf, hs, hsleaf]

private theorem exists_leaf_toContracted (τ : PlaneTree) :
    ∀ n : ℕ, ∀ x : LoopPrimePoint τ, τ.treeHeight - x.val.1.length ≤ n →
      ∃ y : LeafPoint τ, toContracted τ x = toContracted τ ⟨y.1⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hleaf : τ.IsLeaf x.val.1
    · exact ⟨⟨x.val, hleaf⟩, rfl⟩
    · have hk := childCount_pos_of_not_isLeaf x hleaf
      obtain ⟨s, hs⟩ := x.val.property
      have hyv : τ.IsVertex (x.val.1 ++ [childCount τ x.val.1 - 1]) :=
        (isVertex_append_singleton_iff hs _).2 (by
          have hk' : childCount τ x.val.1 = s.rootDegree := by simp [childCount, hs]
          omega)
      let y : LoopPrimePoint τ := ⟨⟨x.val.1 ++ [childCount τ x.val.1 - 1], hyv⟩⟩
      have hstep : lastChildRel τ x y := ⟨hk, rfl⟩
      have hylen : y.val.1.length = x.val.1.length + 1 := by simp [y]
      have hyheight := BGW.PlaneTree.vertex_length_le_treeHeight hyv
      simp only [List.length_append, List.length_singleton] at hyheight
      have hmeasure : τ.treeHeight - y.val.1.length < n := by
        rw [hylen]
        omega
      obtain ⟨z, hz⟩ := ih (τ.treeHeight - y.val.1.length) hmeasure y (Nat.le_refl _)
      exact ⟨z, (toContracted_eq_iff τ x y).2 (.rel _ _ hstep) |>.trans hz⟩

/-- Every last-child-chain class contains a terminal leaf. -/
theorem leafToContracted_surjective (t : PlaneTree) :
    Function.Surjective (leafToContracted t) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨y, hy⟩ := exists_leaf_toContracted t (t.treeHeight - x.val.1.length) x (Nat.le_refl _)
  exact ⟨y, hy.symm⟩

/-- The equivalence between last-child-chain classes and their unique terminal leaves. This is the
inverse of `Equiv.ofBijective (leafToContracted t)`. -/
noncomputable def contractedLoopPointEquivLeaf (t : PlaneTree) :
    ContractedLoopPoint t ≃ LeafPoint t :=
  (Equiv.ofBijective (leafToContracted t)
    ⟨leafToContracted_injective t, leafToContracted_surjective t⟩).symm

/-- Sending the terminal-leaf representative of a contracted class back to that class is the
identity. This exposes the inverse orientation of `contractedLoopPointEquivLeaf`. -/
theorem leafToContracted_contractedLoopPointEquivLeaf
    (t : PlaneTree) (x : ContractedLoopPoint t) :
    leafToContracted t (contractedLoopPointEquivLeaf t x) = x := by
  let e : LeafPoint t ≃ ContractedLoopPoint t := Equiv.ofBijective (leafToContracted t)
    ⟨leafToContracted_injective t, leafToContracted_surjective t⟩
  change e (e.symm x) = x
  exact e.apply_symm_apply x


/-- Transport a valid source vertex to its address in `jsCollapseEven t`. At each node,
`data t = (rootDegree, (evenMap, oddMap))`; the public map is `evenMap`, since the root of an
even-rooted tree is white. At an even vertex the empty address maps to the list of root degrees
of its black children; at an odd vertex it remains empty. Descending from an even vertex through
its `i`-th odd child prepends the last-child prefix, namely the root degrees of the first `i`
black children, and continues with that child's odd map. Descending from an odd vertex through
child `i` keeps `i` and continues with that child's even map. Inline recursion uses junk `[]`
only at invalid addresses, unreachable from a `Vertex`. -/
def jsVertexAddress (t : PlaneTree) (v : t.Vertex) : List ℕ :=
  let data : PlaneTree → ℕ × ((List ℕ → List ℕ) × (List ℕ → List ℕ)) :=
    PlaneTree.fold fun rs =>
    (rs.length,
      (fun u =>
        match u with
        | [] => rs.map (fun r => r.1)
        | i :: u =>
            (rs.take i).map (fun r => r.1) ++
              (match rs[i]? with
              | some r => r.2.2 u
              | none => []),
       fun u =>
        match u with
        | [] => []
        | i :: u =>
            match rs[i]? with
            | some r => i :: r.2.1 u
            | none => []))

  let evenMap : List ℕ → List ℕ := (data t).2.1
  evenMap v.1


private theorem cactus_appendLastChild (s c : PlaneTree) :
    appendLastChild s c = PlaneTree.node (s.children ++ [c]) := rfl

private theorem cactus_jsChain_nil : jsChain [] = PlaneTree.leaf := rfl

private theorem cactus_jsChain_cons (s : PlaneTree) (ss : List PlaneTree) :
    jsChain (s :: ss) = appendLastChild s (jsChain ss) := rfl

/-- The transported address of every valid source vertex is a valid JS-tree vertex. -/
theorem isVertex_jsVertexAddress (t : PlaneTree) (v : t.Vertex) :
    (jsCollapseEven t).IsVertex (jsVertexAddress t v) := by
  exact (isVertex_jsAddress_pair cactus_appendLastChild cactus_jsChain_nil cactus_jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t).1 v

/-- The valid-vertex map underlying `jsVertexEquiv`. -/
def jsVertexMap (t : PlaneTree) (v : t.Vertex) : (jsCollapseEven t).Vertex :=
  ⟨jsVertexAddress t v, isVertex_jsVertexAddress t v⟩


/-- The valid-vertex JS transport is bijective. -/
theorem jsVertexMap_bijective (t : PlaneTree) :
    Function.Bijective (jsVertexMap t) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro w
    obtain ⟨v, hv⟩ := exists_vertex_jsEvenAddress cactus_appendLastChild cactus_jsChain_nil
      cactus_jsChain_cons jsCollapseEven_node jsCollapseOdd_node t w
    exact ⟨v, Subtype.ext hv⟩
  · rw [BGW.ContinuumTrees.FiniteTree.card_vertex,
      BGW.ContinuumTrees.FiniteTree.card_vertex, size_jsCollapseEven]

/-- The JS collapse induces a bijection on all original vertices, not only on white vertices or
leaves. -/
noncomputable def jsVertexEquiv (t : PlaneTree) : t.Vertex ≃ (jsCollapseEven t).Vertex :=
  Equiv.ofBijective (jsVertexMap t) (jsVertexMap_bijective t)

/-- The underlying address of the JS vertex equivalence is the explicitly transported address.
 -/
theorem jsVertexEquiv_apply (t : PlaneTree) (v : t.Vertex) :
    (jsVertexEquiv t v).1 = jsVertexAddress t v := by
  rfl


/-- A collapsed vertex is a leaf exactly when its source vertex is white. -/
theorem isLeaf_jsVertexEquiv_iff (t : PlaneTree) (v : t.Vertex) :
    (jsCollapseEven t).IsLeaf (jsVertexEquiv t v).1 ↔ Even v.1.length := by
  rw [jsVertexEquiv_apply]
  exact isLeaf_jsEvenAddress_iff cactus_appendLastChild cactus_jsChain_nil cactus_jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t v

/-- White source vertices correspond to terminal leaves of the collapsed tree. -/
noncomputable def jsWhiteLeafEquiv (t : PlaneTree) :
    WhiteVertex t ≃ LeafPoint (jsCollapseEven t) :=
  (jsVertexEquiv t).subtypeEquiv (fun v => (isLeaf_jsVertexEquiv_iff t v).symm)

/-- Identify a white vertex with a last-child-chain class of the collapsed tree, by composing the
white-leaf equivalence with the terminal-leaf representatives of contracted classes. -/
noncomputable def cactusContractedEquiv (t : PlaneTree) :
    WhiteVertex t ≃ ContractedLoopPoint (jsCollapseEven t) :=
  (jsWhiteLeafEquiv t).trans (contractedLoopPointEquivLeaf (jsCollapseEven t)).symm

/-- The contracted image of a white vertex is the class of its explicit JS leaf image. -/
theorem toContracted_jsVertexEquiv_white (t : PlaneTree) (w : WhiteVertex t) :
    toContracted (jsCollapseEven t) ⟨jsVertexEquiv t w.1⟩ = cactusContractedEquiv t w := by
  let e := contractedLoopPointEquivLeaf (jsCollapseEven t)
  calc
    toContracted (jsCollapseEven t) ⟨jsVertexEquiv t w.1⟩ =
        leafToContracted _ (jsWhiteLeafEquiv t w) := rfl
    _ = leafToContracted _ (e (cactusContractedEquiv t w)) := by
      congr 1
      exact (e.apply_symm_apply (jsWhiteLeafEquiv t w)).symm
    _ = cactusContractedEquiv t w := leafToContracted_contractedLoopPointEquivLeaf _ _

/-- The `i`-th black child of a white vertex. Its validity follows from the valid fringe at `w`
and `i.isLt`; its address is one longer than an even-length address. -/
def whiteBlackChild (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1)) : BlackVertex t :=
  ⟨⟨w.1.1 ++ [(i : ℕ)],
      by
        obtain ⟨s, hs⟩ := w.1.2
        apply (isVertex_append_singleton_iff hs (i : ℕ)).2
        simpa [childCount, hs] using i.isLt⟩,
    by
      simpa only [List.length_append, List.length_singleton] using w.2.add_one⟩

/-- The images of the black children of `w`, in plane order, followed by the image of `w` itself.
The index type has `childCount + 1` elements, so childless white vertices have a singleton chain.
 -/
noncomputable def jsWhiteChainPoint (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1 + 1)) : LoopPrimePoint (jsCollapseEven t) :=
  Fin.lastCases (motive := fun _ => LoopPrimePoint (jsCollapseEven t))
    ⟨jsVertexEquiv t w.1⟩
    (fun j => ⟨jsVertexEquiv t (whiteBlackChild t w j).1⟩) i

/-- At a `castSucc` index, the chain entry is the JS image of the corresponding black child. -/
theorem jsWhiteChainPoint_castSucc (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1)) :
    jsWhiteChainPoint t w i.castSucc = ⟨jsVertexEquiv t (whiteBlackChild t w i).1⟩ := by
  rw [jsWhiteChainPoint, Fin.lastCases_castSucc]

/-- The last chain entry is the JS image of the white vertex itself. -/
theorem jsWhiteChainPoint_last (t : PlaneTree) (w : WhiteVertex t) :
    jsWhiteChainPoint t w (Fin.last (childCount t w.1.1)) = ⟨jsVertexEquiv t w.1⟩ := by
  rw [jsWhiteChainPoint, Fin.lastCases_last]

private theorem jsVertexAddress_eq_jsEvenAddress (t : PlaneTree) (v : t.Vertex) :
    jsVertexAddress t v = jsEvenAddress t v.1 := rfl

private theorem jsVertexEquiv_lastChildChain_aux (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1)) :
    lastChildRel (jsCollapseEven t) (jsWhiteChainPoint t w i.castSucc)
      (jsWhiteChainPoint t w i.succ) := by
  obtain ⟨s, hs⟩ := w.1.2
  have hnext_of_lt : (i : ℕ) + 1 < childCount t w.1.1 →
      t.IsVertex (w.1.1 ++ [(i : ℕ) + 1]) := by
    intro hi
    exact (isVertex_append_singleton_iff hs _).2 (by simpa [childCount, hs] using hi)
  let b := whiteBlackChild t w i
  obtain ⟨r, hr⟩ := b.1.2
  have hd := rootDegree_fringe_jsEvenAddress_of_odd cactus_appendLastChild cactus_jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t b.1 b.2
  rw [hr] at hd
  have hc : childCount (jsCollapseEven t) (jsVertexAddress t b.1) = r.rootDegree + 1 := by
    rw [childCount, jsVertexAddress_eq_jsEvenAddress, hd]
    rfl
  have hstep := jsEvenAddress_whiteStep t w.1 w.2 (i : ℕ) b.1.2
  have hdeg : ((t.fringe? b.1.1).map PlaneTree.rootDegree).getD 0 = r.rootDegree := by
    rw [hr]
    rfl
  change ((t.fringe? (w.1.1 ++ [(i : ℕ)])).map PlaneTree.rootDegree).getD 0 =
    r.rootDegree at hdeg
  rw [← jsVertexAddress_eq_jsEvenAddress, hdeg] at hstep
  have hcur : jsWhiteChainPoint t w i.castSucc = ⟨jsVertexEquiv t b.1⟩ := by
    exact jsWhiteChainPoint_castSucc t w i
  rw [hcur]
  by_cases hn : t.IsVertex (w.1.1 ++ [(i : ℕ) + 1])
  · simp only [hn, ↓reduceIte] at hstep
    have hik : (i : ℕ) + 1 < childCount t w.1.1 := by
      obtain ⟨q, hq⟩ := hn
      have hi' := (isVertex_append_singleton_iff hs _).mp ⟨q, hq⟩
      simpa [childCount, hs] using hi'
    let j : Fin (childCount t w.1.1) := ⟨(i : ℕ) + 1, hik⟩
    have hij : i.succ = j.castSucc := Fin.ext (by rfl)
    refine ⟨by rw [jsVertexEquiv_apply, hc]; omega, ?_⟩
    rw [hij]
    simp only [jsWhiteChainPoint_castSucc]
    rw [jsVertexEquiv_apply, jsVertexEquiv_apply, hc]
    have hstep' : jsVertexAddress t (whiteBlackChild t w j).1 =
        jsVertexAddress t b.1 ++ [r.rootDegree] := hstep.symm
    simpa only [Nat.add_sub_cancel] using hstep'
  · simp only [hn, ↓reduceIte] at hstep
    have hlast : (i : ℕ) + 1 = childCount t w.1.1 := by
      by_contra h
      exact hn (hnext_of_lt (by omega))
    have hij : i.succ = Fin.last _ := Fin.ext (by simpa using hlast)
    refine ⟨by rw [jsVertexEquiv_apply, hc]; omega, ?_⟩
    rw [hij]
    simp only [jsWhiteChainPoint_last]
    rw [jsVertexEquiv_apply, jsVertexEquiv_apply, hc]
    have hstep' : jsVertexAddress t w.1 = jsVertexAddress t b.1 ++ [r.rootDegree] := hstep.symm
    simpa only [Nat.add_sub_cancel] using hstep'

/-- Every entry of the explicit JS chain, including the sole entry of a singleton chain, lies in
the contracted class selected by `cactusContractedEquiv`. -/
theorem toContracted_jsWhiteChainPoint (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1 + 1)) :
    toContracted (jsCollapseEven t) (jsWhiteChainPoint t w i) = cactusContractedEquiv t w := by
  induction i using Fin.reverseInduction with
  | last =>
    simpa only [jsWhiteChainPoint_last] using toContracted_jsVertexEquiv_white t w
  | cast i ih =>
    calc
      toContracted _ (jsWhiteChainPoint t w i.castSucc) =
          toContracted _ (jsWhiteChainPoint t w i.succ) :=
        (toContracted_eq_iff _ _ _).2 (.rel _ _ (jsVertexEquiv_lastChildChain_aux t w i))
      _ = cactusContractedEquiv t w := ih

/-- Consecutive entries of `jsWhiteChainPoint` are directed last-child steps. Membership of every
entry in the class selected by `cactusContractedEquiv` is separately exposed by
`toContracted_jsWhiteChainPoint`. Vacuous when `w` has no children. -/
theorem jsVertexEquiv_lastChildChain (t : PlaneTree) (w : WhiteVertex t)
    (i : Fin (childCount t w.1.1)) :
    lastChildRel (jsCollapseEven t) (jsWhiteChainPoint t w i.castSucc)
      (jsWhiteChainPoint t w i.succ) := by
  exact jsVertexEquiv_lastChildChain_aux t w i


private noncomputable def jsWhiteFirstPoint (t : PlaneTree) (w : WhiteVertex t) :
    LoopPrimePoint (jsCollapseEven t) :=
  jsWhiteChainPoint t w ⟨0, by omega⟩

private theorem jsWhiteFirstPoint_address (t : PlaneTree) (w : WhiteVertex t) :
    (jsWhiteFirstPoint t w).val.1 = jsEvenAddress t (w.1.1 ++ [0]) := by
  by_cases hk : 0 < childCount t w.1.1
  · let j : Fin (childCount t w.1.1) := ⟨0, hk⟩
    have h0 : (⟨0, by omega⟩ : Fin (childCount t w.1.1 + 1)) = j.castSucc := Fin.ext rfl
    rw [jsWhiteFirstPoint, h0, jsWhiteChainPoint_castSucc, jsVertexEquiv_apply]
    exact jsVertexAddress_eq_jsEvenAddress t _
  · have h0 : (⟨0, by omega⟩ : Fin (childCount t w.1.1 + 1)) = Fin.last _ :=
      Fin.ext (by simp; omega)
    simp only [jsWhiteFirstPoint, h0, jsWhiteChainPoint_last]
    rw [jsVertexEquiv_apply]
    apply (jsEvenAddress_emptyChild_zero t w.1 w.2 ?_).symm
    obtain ⟨s, hs⟩ := w.1.2
    rw [hs]
    simpa [childCount, hs] using Nat.eq_zero_of_not_pos hk

private theorem jsWhiteFirstPoint_blackChild (t : PlaneTree) (b : BlackVertex t)
    (i : Fin (childCount t b.1.1)) :
    (jsWhiteFirstPoint t (blackWhiteChild t b i)).val.1 =
      jsVertexAddress t b.1 ++ [(i : ℕ)] := by
  rw [jsWhiteFirstPoint_address]
  exact jsEvenAddress_blackChild_zero t b.1 b.2 i (blackWhiteChild t b i).1.2

private noncomputable def blackIndex (t : PlaneTree) (b : BlackVertex t) :
    Fin (childCount t (blackParent t b).1.1) :=
  let hn : b.1.1 ≠ [] := by
    obtain ⟨k, hk⟩ := b.2
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_nil] at hlen
    omega
  ⟨b.1.1.getLast hn, by
    have hv := b.1.2
    rw [← List.dropLast_append_getLast hn] at hv
    obtain ⟨s, hs⟩ := isVertex_dropLast b.1.2
    change _ < childCount t b.1.1.dropLast
    simpa [childCount, hs] using (isVertex_append_singleton_iff hs _).mp hv⟩

private theorem whiteBlackChild_blackIndex (t : PlaneTree) (b : BlackVertex t) :
    whiteBlackChild t (blackParent t b) (blackIndex t b) = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact List.dropLast_append_getLast _

private theorem toContracted_jsVertex_black_parent (t : PlaneTree) (b : BlackVertex t) :
    toContracted (jsCollapseEven t) ⟨jsVertexEquiv t b.1⟩ =
      cactusContractedEquiv t (blackParent t b) := by
  have h := toContracted_jsWhiteChainPoint t (blackParent t b) (blackIndex t b).castSucc
  simpa only [jsWhiteChainPoint_castSucc, whiteBlackChild_blackIndex] using h

private theorem loopAdj_black_first (t : PlaneTree) (b : BlackVertex t)
    (hk : 0 < childCount t b.1.1) :
    (loopPrimeGraph (jsCollapseEven t)).Adj ⟨jsVertexEquiv t b.1⟩
      (jsWhiteFirstPoint t (blackWhiteChild t b ⟨0, hk⟩)) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  have ha : (jsWhiteFirstPoint t (blackWhiteChild t b ⟨0, hk⟩)).val.1 =
      (jsVertexEquiv t b.1).1 ++ [0] := by
    rw [jsWhiteFirstPoint_blackChild, jsVertexEquiv_apply]
  refine ⟨?_, Or.inl (Or.inr (Or.inl ha))⟩
  intro h
  have hl := congrArg (fun z : LoopPrimePoint (jsCollapseEven t) => z.val.1.length) h
  rw [ha] at hl
  simp at hl

private theorem loopAdj_black_sibling (t : PlaneTree) (b : BlackVertex t) (i : ℕ)
    (hi : i + 1 < childCount t b.1.1) :
    (loopPrimeGraph (jsCollapseEven t)).Adj
      (jsWhiteFirstPoint t (blackWhiteChild t b ⟨i, by omega⟩))
      (jsWhiteFirstPoint t (blackWhiteChild t b ⟨i + 1, hi⟩)) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  have ha : (jsWhiteFirstPoint t (blackWhiteChild t b ⟨i, by omega⟩)).val.1 =
      (jsVertexEquiv t b.1).1 ++ [i] := by
    rw [jsWhiteFirstPoint_blackChild, jsVertexEquiv_apply]
  have hb : (jsWhiteFirstPoint t (blackWhiteChild t b ⟨i + 1, hi⟩)).val.1 =
      (jsVertexEquiv t b.1).1 ++ [i + 1] := by
    rw [jsWhiteFirstPoint_blackChild, jsVertexEquiv_apply]
  refine ⟨?_, Or.inl (Or.inl ⟨(jsVertexEquiv t b.1).1, i, ha, hb⟩)⟩
  intro h
  have he := congrArg (fun z : LoopPrimePoint (jsCollapseEven t) => z.val.1) h
  rw [ha, hb] at he
  have hi0 : i ≠ i + 1 := by omega
  exact hi0 (List.singleton_inj.mp (List.append_cancel_left he))

private noncomputable def jsAfterBlack (t : PlaneTree) (b : BlackVertex t) :
    LoopPrimePoint (jsCollapseEven t) :=
  jsWhiteChainPoint t (blackParent t b) (blackIndex t b).succ

private theorem toContracted_jsAfterBlack (t : PlaneTree) (b : BlackVertex t) :
    toContracted (jsCollapseEven t) (jsAfterBlack t b) =
      cactusContractedEquiv t (blackParent t b) :=
  toContracted_jsWhiteChainPoint t (blackParent t b) (blackIndex t b).succ

private theorem loopAdj_black_closing (t : PlaneTree) (b : BlackVertex t)
    (hk : 0 < childCount t b.1.1) :
    (loopPrimeGraph (jsCollapseEven t)).Adj
      (jsWhiteFirstPoint t (blackWhiteChild t b ⟨childCount t b.1.1 - 1, by omega⟩))
      (jsAfterBlack t b) := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
  have hnext := (jsVertexEquiv_lastChildChain t (blackParent t b) (blackIndex t b)).2
  change (jsAfterBlack t b).val.1 =
    (jsWhiteChainPoint t (blackParent t b) (blackIndex t b).castSucc).val.1 ++
      [childCount (jsCollapseEven t) _ - 1] at hnext
  simp only [jsWhiteChainPoint_castSucc, whiteBlackChild_blackIndex] at hnext
  obtain ⟨r, hr⟩ := b.1.2
  have hd := rootDegree_fringe_jsEvenAddress_of_odd cactus_appendLastChild cactus_jsChain_cons
    jsCollapseEven_node jsCollapseOdd_node t b.1 b.2
  rw [hr] at hd
  have hc : childCount (jsCollapseEven t) (jsVertexAddress t b.1) = r.rootDegree + 1 := by
    rw [childCount, jsVertexAddress_eq_jsEvenAddress, hd]
    rfl
  have hrk : r.rootDegree = childCount t b.1.1 := by simp [childCount, hr]
  have ha : (jsWhiteFirstPoint t (blackWhiteChild t b
      ⟨childCount t b.1.1 - 1, by omega⟩)).val.1 =
      jsVertexAddress t b.1 ++ [childCount t b.1.1 - 1] := by
    rw [jsWhiteFirstPoint_blackChild]
  simp only [jsVertexEquiv_apply] at hnext
  rw [hc, hrk] at hnext
  have hnext' : (jsAfterBlack t b).val.1 =
      jsVertexAddress t b.1 ++ [childCount t b.1.1 - 1 + 1] := by
    simpa only [Nat.add_sub_cancel, Nat.sub_add_cancel hk] using hnext
  refine ⟨?_, Or.inl (Or.inl ⟨jsVertexAddress t b.1,
    childCount t b.1.1 - 1, ha, hnext'⟩)⟩
  intro h
  have he := congrArg (fun z : LoopPrimePoint (jsCollapseEven t) => z.val.1) h
  rw [ha, hnext'] at he
  have hlast : childCount t b.1.1 - 1 + 1 = childCount t b.1.1 := by omega
  rw [hlast] at he
  have hne : childCount t b.1.1 - 1 ≠ childCount t b.1.1 := by omega
  exact hne (List.singleton_inj.mp (List.append_cancel_left he))


private theorem contractedAdj_of_cactusAddressRel (t : PlaneTree) {x y : WhiteVertex t}
    (hne : x ≠ y) (h : cactusAddressRel t x y) :
    (contractedGraph (jsCollapseEven t)).Adj (cactusContractedEquiv t x)
      (cactusContractedEquiv t y) := by
  have hcne : cactusContractedEquiv t x ≠ cactusContractedEquiv t y :=
    fun he => hne ((cactusContractedEquiv t).injective he)
  have hfirst (z : WhiteVertex t) :
      toContracted (jsCollapseEven t) (jsWhiteFirstPoint t z) = cactusContractedEquiv t z :=
    toContracted_jsWhiteChainPoint t z ⟨0, by omega⟩
  rcases h with ⟨b, hx, hy, hk⟩ | ⟨b, i, hi, hx, hy⟩ | ⟨b, hk, hx, hy⟩
  · have hx' : x = blackParent t b := Subtype.ext (Subtype.ext hx)
    have hy' : y = blackWhiteChild t b ⟨0, hk⟩ := Subtype.ext (Subtype.ext hy)
    subst x
    subst y
    exact (contractedGraph_adj_iff _ _ _).2 ⟨hcne, _, _, loopAdj_black_first t b hk,
      toContracted_jsVertex_black_parent t b, hfirst _⟩
  · have hi0 : i < childCount t b.1.1 := by omega
    have hx' : x = blackWhiteChild t b ⟨i, hi0⟩ := Subtype.ext (Subtype.ext hx)
    have hy' : y = blackWhiteChild t b ⟨i + 1, hi⟩ := Subtype.ext (Subtype.ext hy)
    subst x
    subst y
    exact (contractedGraph_adj_iff _ _ _).2 ⟨hcne, _, _, loopAdj_black_sibling t b i hi,
      hfirst _, hfirst _⟩
  · have hx' : x = blackWhiteChild t b ⟨childCount t b.1.1 - 1, by omega⟩ :=
      Subtype.ext (Subtype.ext hx)
    have hy' : y = blackParent t b := Subtype.ext (Subtype.ext hy)
    subst x
    subst y
    exact (contractedGraph_adj_iff _ _ _).2 ⟨hcne, _, _, loopAdj_black_closing t b hk,
      hfirst _, toContracted_jsAfterBlack t b⟩


private theorem loop_direct_cases (t : PlaneTree) (u v : LoopPrimePoint (jsCollapseEven t))
    (h : (∃ p i, u.val.1 = p ++ [i] ∧ v.val.1 = p ++ [i + 1]) ∨
      v.val.1 = u.val.1 ++ [0] ∨
      (0 < childCount (jsCollapseEven t) u.val.1 ∧
        v.val.1 = u.val.1 ++ [childCount (jsCollapseEven t) u.val.1 - 1])) :
    toContracted _ u = toContracted _ v ∨
      ∃ x y : WhiteVertex t, toContracted _ u = cactusContractedEquiv t x ∧
        toContracted _ v = cactusContractedEquiv t y ∧ cactusAddressRel t x y := by
  have black_parent (P : List ℕ) (i : ℕ) (hv : (jsCollapseEven t).IsVertex (P ++ [i])) :
      ∃ b : BlackVertex t, jsVertexAddress t b.1 = P ∧
        childCount (jsCollapseEven t) P = childCount t b.1.1 + 1 := by
    have hp : (jsCollapseEven t).IsVertex P := hv.prefix
    let a := (jsVertexEquiv t).symm ⟨P, hp⟩
    have ha : jsVertexEquiv t a = ⟨P, hp⟩ := (jsVertexEquiv t).apply_symm_apply ⟨P, hp⟩
    by_cases he : Even a.1.length
    · have hl := (isLeaf_jsVertexEquiv_iff t a).2 he
      rw [ha] at hl
      obtain ⟨s, hs⟩ := hp
      have hi := (isVertex_append_singleton_iff hs i).mp hv
      have hsleaf : s = PlaneTree.leaf := Option.some.inj (hs.symm.trans hl)
      subst s
      simp [PlaneTree.rootDegree] at hi
    · obtain ⟨r, hr⟩ := a.2
      let b : BlackVertex t := ⟨a, Nat.not_even_iff_odd.mp he⟩
      have hb : jsVertexAddress t b.1 = P := by rw [← jsVertexEquiv_apply, ha]
      refine ⟨b, hb, ?_⟩
      have hd := rootDegree_fringe_jsEvenAddress_of_odd cactus_appendLastChild
        cactus_jsChain_cons jsCollapseEven_node jsCollapseOdd_node t b.1 b.2
      rw [← jsVertexAddress_eq_jsEvenAddress, hb, hr] at hd
      rw [childCount, hd]
      simp [childCount, hr, b]
  rcases h with ⟨P, i, hu, hv⟩ | hv | ⟨hk, hv⟩
  · obtain ⟨b, hb, hc⟩ := black_parent P i (hu ▸ u.val.2)
    have hnext : (jsCollapseEven t).IsVertex (P ++ [i + 1]) := hv ▸ v.val.2
    obtain ⟨s, hs⟩ := show (jsCollapseEven t).IsVertex P from hnext.prefix
    have hbnd : i + 1 < childCount (jsCollapseEven t) P := by
      simpa [childCount, hs] using (isVertex_append_singleton_iff hs (i + 1)).mp hnext
    rw [hc] at hbnd
    by_cases hlast : i + 1 = childCount t b.1.1
    · let x := blackWhiteChild t b ⟨i, by omega⟩
      let y := blackParent t b
      have hux : toContracted _ u = cactusContractedEquiv t x := by
        rw [← toContracted_jsWhiteChainPoint t x ⟨0, by omega⟩]
        change toContracted _ u = toContracted _ (jsWhiteFirstPoint t x)
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [jsWhiteFirstPoint_blackChild, hb]
        exact hu
      have hvy : toContracted _ v = cactusContractedEquiv t y := by
        rw [← toContracted_jsAfterBlack t b]
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        have hn := (jsVertexEquiv_lastChildChain t (blackParent t b) (blackIndex t b)).2
        change (jsAfterBlack t b).val.1 =
          (jsWhiteChainPoint t (blackParent t b) (blackIndex t b).castSucc).val.1 ++
            [childCount (jsCollapseEven t) _ - 1] at hn
        simp only [jsWhiteChainPoint_castSucc,
          whiteBlackChild_blackIndex] at hn
        rw [jsVertexEquiv_apply, hb, hc] at hn
        rw [Nat.add_sub_cancel] at hn
        rw [hlast] at hv
        exact hv.trans hn.symm
      refine Or.inr ⟨x, y, hux, hvy, Or.inr (Or.inr ⟨b, by omega, ?_, ?_⟩)⟩
      · change b.1.1 ++ [i] = b.1.1 ++ [childCount t b.1.1 - 1]
        exact congrArg (fun j => b.1.1 ++ [j]) (by omega)
      · rfl
    · have hindex : i + 1 < childCount t b.1.1 := by omega
      let bi : Fin (childCount t b.1.1) := ⟨i, by omega⟩
      let bj : Fin (childCount t b.1.1) := ⟨i + 1, hindex⟩
      let x := blackWhiteChild t b bi
      let y := blackWhiteChild t b bj
      have hux : toContracted _ u = cactusContractedEquiv t x := by
        rw [← toContracted_jsWhiteChainPoint t x ⟨0, by omega⟩]
        change toContracted _ u = toContracted _ (jsWhiteFirstPoint t x)
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [jsWhiteFirstPoint_blackChild, hb]
        exact hu
      have hvy : toContracted _ v = cactusContractedEquiv t y := by
        rw [← toContracted_jsWhiteChainPoint t y ⟨0, by omega⟩]
        change toContracted _ v = toContracted _ (jsWhiteFirstPoint t y)
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [jsWhiteFirstPoint_blackChild, hb]
        exact hv
      exact Or.inr ⟨x, y, hux, hvy, Or.inr (Or.inl ⟨b, i, hindex, rfl, rfl⟩)⟩
  · obtain ⟨b, hb, hc⟩ := black_parent u.val.1 0 (by simpa [hv] using v.val.2)
    by_cases hk : childCount t b.1.1 = 0
    · left
      calc
        toContracted _ u = cactusContractedEquiv t (blackParent t b) := by
          rw [← toContracted_jsVertex_black_parent t b]
          congr 1
          apply LoopPrimePoint.ext
          apply Subtype.ext
          exact hb.symm
        _ = toContracted _ (jsAfterBlack t b) := (toContracted_jsAfterBlack t b).symm
        _ = toContracted _ v := by
          congr 1
          apply LoopPrimePoint.ext
          apply Subtype.ext
          have hn := (jsVertexEquiv_lastChildChain t (blackParent t b) (blackIndex t b)).2
          change (jsAfterBlack t b).val.1 =
            (jsWhiteChainPoint t (blackParent t b) (blackIndex t b).castSucc).val.1 ++
              [childCount (jsCollapseEven t) _ - 1] at hn
          simp only [jsWhiteChainPoint_castSucc,
            whiteBlackChild_blackIndex] at hn
          rw [jsVertexEquiv_apply, hb, hc, hk] at hn
          simpa using hn.trans hv.symm
    · let x := blackParent t b
      let y := blackWhiteChild t b ⟨0, by omega⟩
      have hux : toContracted _ u = cactusContractedEquiv t x := by
        rw [← toContracted_jsVertex_black_parent t b]
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact hb.symm
      have hvy : toContracted _ v = cactusContractedEquiv t y := by
        rw [← toContracted_jsWhiteChainPoint t y ⟨0, by omega⟩]
        change toContracted _ v = toContracted _ (jsWhiteFirstPoint t y)
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        rw [jsWhiteFirstPoint_blackChild, hb]
        exact hv
      exact Or.inr ⟨x, y, hux, hvy, Or.inl ⟨b, rfl, rfl, by omega⟩⟩
  · obtain ⟨b, hb, hc⟩ := black_parent u.val.1 0 (by
      obtain ⟨s, hs⟩ := u.val.2
      apply (isVertex_append_singleton_iff hs 0).2
      simpa [childCount, hs] using hk)
    left
    calc
      toContracted _ u = cactusContractedEquiv t (blackParent t b) := by
        rw [← toContracted_jsVertex_black_parent t b]
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        exact hb.symm
      _ = toContracted _ (jsAfterBlack t b) := (toContracted_jsAfterBlack t b).symm
      _ = toContracted _ v := by
        congr 1
        apply LoopPrimePoint.ext
        apply Subtype.ext
        have hn := (jsVertexEquiv_lastChildChain t (blackParent t b) (blackIndex t b)).2
        change (jsAfterBlack t b).val.1 =
          (jsWhiteChainPoint t (blackParent t b) (blackIndex t b).castSucc).val.1 ++
            [childCount (jsCollapseEven t) _ - 1] at hn
        simp only [jsWhiteChainPoint_castSucc,
          whiteBlackChild_blackIndex] at hn
        rw [jsVertexEquiv_apply, hb] at hn
        exact hn.trans hv.symm


/-- Adjacency is preserved by the white-vertex/contracted-class equivalence. -/
theorem cactusContractedIso_adj_iff (t : PlaneTree) (x y : WhiteVertex t) :
    (contractedGraph (jsCollapseEven t)).Adj (cactusContractedEquiv t x)
      (cactusContractedEquiv t y) ↔ (cactusGraph t).Adj x y := by
  constructor
  · intro h
    obtain ⟨hne, u, v, huv, hu, hv⟩ := (contractedGraph_adj_iff _ _ _).1 h
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at huv
    have hr : toContracted _ u = toContracted _ v ∨
        ∃ a b : WhiteVertex t, toContracted _ u = cactusContractedEquiv t a ∧
          toContracted _ v = cactusContractedEquiv t b ∧
          (cactusAddressRel t a b ∨ cactusAddressRel t b a) := by
      rcases huv.2 with hd | hd
      · rcases loop_direct_cases t u v hd with he | ⟨a, b, ha, hb, hr⟩
        · exact Or.inl he
        · exact Or.inr ⟨a, b, ha, hb, Or.inl hr⟩
      · rcases loop_direct_cases t v u hd with he | ⟨a, b, ha, hb, hr⟩
        · exact Or.inl he.symm
        · exact Or.inr ⟨b, a, hb, ha, Or.inr hr⟩
    apply (cactusGraph_adj_address_iff t x y).2
    refine ⟨fun he => hne (congrArg (cactusContractedEquiv t) he), ?_⟩
    rcases hr with he | ⟨a, b, ha, hb, hr⟩
    · rw [hu, hv] at he
      exact (hne he).elim
    · have ha' : a = x := (cactusContractedEquiv t).injective (ha.symm.trans hu)
      have hb' : b = y := (cactusContractedEquiv t).injective (hb.symm.trans hv)
      rwa [← ha', ← hb']
  · intro h
    rw [cactusGraph_adj_address_iff] at h
    exact h.2.elim (contractedAdj_of_cactusAddressRel t h.1)
      (fun hr => (contractedAdj_of_cactusAddressRel t h.1.symm hr).symm)

/-- The simplified cactus of a finite even-rooted alternating tree is graph-isomorphic to the
contracted looptree of its finite JS collapse. This is the simplified-graph comparison of
Lemma 4.3 of [CurienKortchemski2015]. The formalization concerns the underlying simple graphs.
 -/
noncomputable def cactusContractedIso (t : PlaneTree) :
    cactusGraph t ≃g contractedGraph (jsCollapseEven t) where
  toEquiv := cactusContractedEquiv t
  map_rel_iff' := cactusContractedIso_adj_iff t _ _

end BGW.Looptrees
