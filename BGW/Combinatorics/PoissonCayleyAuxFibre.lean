/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.VertexGraphTree
public import BGW.Tree.Finite
public import BGW.Combinatorics.LabelledTreeCount
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Fibres of the order-forgetting map on labelled plane trees

Private helper module for `BGW.Combinatorics.PoissonCayley`. A size-`n` plane tree with a
bijective labelling by `Fin n` is sent to its labelled parent-child graph and its root label.
Within a fibre, the last address entry of each non-root vertex is an injective child-order code:
for every label `v` it orders the children of `v` in the labelled graph rooted at the root label.
Hence the fibre over `(G, r)` has at most `∏ v, c_v!` elements, where `c_v` is the number of
children of `v`. Every plane tree in that fibre has inverse-factorial weight `∏ v, 1 / c_v!`, so
the total weight of a fibre is at most one.
-/

@[expose] public section

namespace BGW.Combinatorics.PoissonCayleyAux

open BGW BGW.PlaneTree
open scoped BigOperators

/-- The outdegree at a vertex address. -/
def deg (t : PlaneTree) (u : t.Vertex) : ℕ := ((t.fringe? u.1).map rootDegree).getD 0

private theorem isVertex_append_singleton_iff_deg (t : PlaneTree) (u : t.Vertex) (i : ℕ) :
    t.IsVertex (u.1 ++ [i]) ↔ i < deg t u := by
  obtain ⟨s, hs⟩ := u.2
  rw [isVertex_append_singleton_iff hs]
  simp [deg, hs]

/-- A plane tree is determined by its set of vertex addresses. -/
private theorem eq_of_isVertex_iff (t : PlaneTree) :
    ∀ s : PlaneTree, (∀ u, t.IsVertex u ↔ s.IsVertex u) → t = s := by
  induction t with
  | node ts ih =>
    intro s h
    cases s with
    | node ss =>
      have key : ∀ i, i < ts.length ↔ i < ss.length := fun i => by
        simpa using h [i]
      have hlen : ts.length = ss.length := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · exact absurd ((key ts.length).2 hl) (lt_irrefl _)
        · exact absurd ((key ss.length).1 hl) (lt_irrefl _)
      rw [node_inj]
      apply List.ext_getElem hlen
      intro i hi hi'
      apply ih _ (List.getElem_mem hi)
      intro u
      have := h (i :: u)
      simpa [IsVertex, hi, hi'] using this

/-- Graph distance is invariant under graph isomorphisms of connected graphs. -/
private theorem iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : G.Connected) (a b : V) : H.dist (f a) (f b) = G.dist a b := by
  have hH : H.Connected := f.connected_iff.mp hG
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    calc H.dist (f a) (f b) ≤ (p.map f.toHom).length := SimpleGraph.dist_le _
      _ = G.dist a b := by rw [SimpleGraph.Walk.length_map, hp]
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (f a) (f b)
    calc G.dist a b = G.dist (f.symm (f a)) (f.symm (f b)) := by simp
      _ ≤ (p.map f.symm.toHom).length := SimpleGraph.dist_le _
      _ = H.dist (f a) (f b) := by rw [SimpleGraph.Walk.length_map, hp]

/-- A size-`n` plane tree with an arbitrary bijective labelling. -/
abbrev RLPT (n : ℕ) := Σ t : {t : PlaneTree // t.size = n}, t.1.Vertex ≃ Fin n

/-- The labelled graph obtained by forgetting the child order. -/
def graphOf {n : ℕ} (x : RLPT n) : SimpleGraph (Fin n) := x.1.1.vertexGraph.comap x.2.symm

/-- The label of the plane-tree root. -/
def rootLabel {n : ℕ} (x : RLPT n) : Fin n := x.2 (BGW.ContinuumTrees.FiniteTree.root x.1.1)

private theorem graphOf_adj {n : ℕ} (x : RLPT n) (a b : Fin n) :
    (graphOf x).Adj a b ↔ x.1.1.vertexGraph.Adj (x.2.symm a) (x.2.symm b) := Iff.rfl

private theorem graphOf_connected {n : ℕ} (x : RLPT n) : (graphOf x).Connected :=
  (SimpleGraph.Iso.comap x.2.symm x.1.1.vertexGraph).connected_iff.mpr
    (vertexGraph_connected _)

private theorem graphOf_dist {n : ℕ} (x : RLPT n) (a b : Fin n) :
    (graphOf x).dist a b = graphDist (x.2.symm a).1 (x.2.symm b).1 := by
  rw [← vertexGraph_dist]
  exact (iso_dist_eq (SimpleGraph.Iso.comap x.2.symm x.1.1.vertexGraph)
    (graphOf_connected x) a b).symm

private theorem graphOf_dist_root {n : ℕ} (x : RLPT n) (a : Fin n) :
    (graphOf x).dist (rootLabel x) a = (x.2.symm a).1.length := by
  rw [graphOf_dist, rootLabel, Equiv.symm_apply_apply]
  exact graphDist_root _

/-- The children of `v` in `G` rooted at `r`. -/
private def Child {n : ℕ} (G : SimpleGraph (Fin n)) (r v : Fin n) : Type :=
  {a : Fin n // G.Adj v a ∧ G.dist r a = G.dist r v + 1}

open Classical in
/-- The children of a label form a finite type. -/
private noncomputable scoped instance childFintype {n : ℕ} (G : SimpleGraph (Fin n))
    (r v : Fin n) : Fintype (Child G r v) := by
  unfold Child
  infer_instance

open scoped BGW.Combinatorics.PoissonCayleyAux

/-- The number of children of `v` in `G` rooted at `r`. -/
private noncomputable def cnt {n : ℕ} (G : SimpleGraph (Fin n)) (r v : Fin n) : ℕ :=
  Fintype.card (Child G r v)

/-- The last entry of an address, with value `0` at the root. -/
private def lastIdx (l : List ℕ) : ℕ := l.reverse.headD 0

@[local simp] private theorem lastIdx_append_singleton (l : List ℕ) (i : ℕ) :
    lastIdx (l ++ [i]) = i := by
  simp [lastIdx]

private theorem child_addr {n : ℕ} (x : RLPT n) {v : Fin n}
    (a : Child (graphOf x) (rootLabel x) v) :
    (x.2.symm a.1).1 = (x.2.symm v).1 ++ [lastIdx (x.2.symm a.1).1] := by
  obtain ⟨a, hadj, hd⟩ := a
  rw [graphOf_dist_root, graphOf_dist_root] at hd
  rw [graphOf_adj, vertexGraph_adj_iff] at hadj
  rcases hadj.2 with ⟨i, hi⟩ | ⟨i, hi⟩
  · simp [hi]
  · rw [hi] at hd
    simp only [List.length_append, List.length_singleton] at hd
    omega

private theorem lastIdx_lt_deg {n : ℕ} (x : RLPT n) {v : Fin n}
    (a : Child (graphOf x) (rootLabel x) v) :
    lastIdx (x.2.symm a.1).1 < deg x.1.1 (x.2.symm v) := by
  rw [← isVertex_append_singleton_iff_deg, ← child_addr]
  exact (x.2.symm a.1).2

/-- A vertex from an address and a membership proof. -/
private def mkV (t : PlaneTree) (u : List ℕ) (h : t.IsVertex u) : t.Vertex := ⟨u, h⟩

@[local simp] private theorem mkV_val (t : PlaneTree) (u : List ℕ) (h : t.IsVertex u) :
    (mkV t u h).1 = u := rfl

private theorem symm_apply_val {n : ℕ} (x : RLPT n) (w : x.1.1.Vertex) :
    (x.2.symm (x.2 w)).1 = w.1 := by
  rw [Equiv.symm_apply_apply]

/-- The `i`-th child of `x.2.symm v`, as a child label. -/
private def childOf {n : ℕ} (x : RLPT n) (v : Fin n) (i : Fin (deg x.1.1 (x.2.symm v))) :
    Child (graphOf x) (rootLabel x) v :=
  ⟨x.2 (mkV x.1.1 ((x.2.symm v).1 ++ [i.1]) ((isVertex_append_singleton_iff_deg _ _ _).2 i.2)),
    by
    refine ⟨?_, ?_⟩
    · rw [graphOf_adj, vertexGraph_adj_iff, symm_apply_val, mkV_val]
      refine ⟨fun h => ?_, Or.inl ⟨i.1, rfl⟩⟩
      have := congrArg (fun w : x.1.1.Vertex => w.1.length) h
      simp only [Equiv.symm_apply_apply, mkV_val, List.length_append,
        List.length_singleton] at this
      omega
    · rw [graphOf_dist_root, graphOf_dist_root, symm_apply_val, mkV_val]
      simp⟩

private theorem childOf_val {n : ℕ} (x : RLPT n) (v : Fin n) (i : Fin (deg x.1.1 (x.2.symm v))) :
    (x.2.symm (childOf x v i).1).1 = (x.2.symm v).1 ++ [i.1] := by
  simp only [childOf]
  rw [symm_apply_val, mkV_val]

private theorem cnt_eq {n : ℕ} (x : RLPT n) (v : Fin n) :
    cnt (graphOf x) (rootLabel x) v = deg x.1.1 (x.2.symm v) := by
  rw [cnt, ← Fintype.card_fin (deg x.1.1 (x.2.symm v))]
  symm
  apply Fintype.card_of_bijective (f := childOf x v)
  constructor
  · intro i j h
    have h1 := congrArg (fun a : Child (graphOf x) (rootLabel x) v => (x.2.symm a.1).1) h
    simp only [childOf_val, List.append_cancel_left_eq, List.cons.injEq, and_true] at h1
    exact Fin.ext h1
  · intro a
    refine ⟨⟨_, lastIdx_lt_deg x a⟩, ?_⟩
    apply Subtype.ext
    apply x.2.symm.injective
    apply Subtype.ext
    rw [childOf_val]
    exact (child_addr x a).symm

/-- The inverse-factorial weight of a plane tree. -/
noncomputable def wt (t : PlaneTree) : ℝ := ∏ u : t.Vertex, ((deg t u).factorial : ℝ)⁻¹

/-- The common weight of a fibre, read off the labelled graph. -/
private noncomputable def omega {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : ℝ :=
  ∏ v : Fin n, ((cnt G r v).factorial : ℝ)⁻¹

private theorem wt_eq_omega {n : ℕ} (x : RLPT n) :
    wt x.1.1 = omega (graphOf x) (rootLabel x) := by
  apply Fintype.prod_equiv x.2
  intro u
  rw [cnt_eq, Equiv.symm_apply_apply]

/-- The child-order code of a labelled plane tree in the fibre over `(G, r)`. -/
private noncomputable def codeAt {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (x : RLPT n)
    (hx : graphOf x = G ∧ rootLabel x = r) : ∀ v : Fin n, Child G r v ↪ Fin (cnt G r v) :=
  fun v => ⟨fun a => ⟨lastIdx (x.2.symm a.1).1, by
      obtain ⟨rfl, rfl⟩ := hx
      rw [cnt_eq]
      exact lastIdx_lt_deg x a⟩,
    by
      obtain ⟨rfl, rfl⟩ := hx
      intro a b h
      have h1 : lastIdx (x.2.symm a.1).1 = lastIdx (x.2.symm b.1).1 := congrArg Fin.val h
      apply Subtype.ext
      apply x.2.symm.injective
      apply Subtype.ext
      rw [child_addr x a, child_addr x b, h1]⟩

private theorem rootLabel_symm {n : ℕ} (x : RLPT n) : (x.2.symm (rootLabel x)).1 = [] := by
  rw [rootLabel, symm_apply_val]
  rfl

private theorem eq_rootLabel_of_addr_nil {n : ℕ} (x : RLPT n) (a : Fin n)
    (h : (x.2.symm a).1 = []) : a = rootLabel x := by
  apply x.2.symm.injective
  apply Subtype.ext
  rw [h, rootLabel_symm]

private theorem exists_parent {n : ℕ} (x : RLPT n) (a : Fin n) (h0 : (x.2.symm a).1 ≠ []) :
    ∃ v, (graphOf x).Adj v a ∧
      (graphOf x).dist (rootLabel x) a = (graphOf x).dist (rootLabel x) v + 1 ∧
      (x.2.symm v).1.length < (x.2.symm a).1.length := by
  have hpos := List.length_pos_iff.mpr h0
  refine ⟨x.2 (mkV x.1.1 (x.2.symm a).1.dropLast (isVertex_dropLast (x.2.symm a).2)),
    ?_, ?_, ?_⟩
  · rw [graphOf_adj, vertexGraph_adj_iff, symm_apply_val, mkV_val]
    refine ⟨fun h => ?_,
      Or.inl ⟨(x.2.symm a).1.getLast h0, (List.dropLast_append_getLast h0).symm⟩⟩
    have := congrArg (fun w : x.1.1.Vertex => w.1.length) h
    simp only [Equiv.symm_apply_apply, mkV_val, List.length_dropLast] at this
    omega
  · rw [graphOf_dist_root, graphOf_dist_root, symm_apply_val, mkV_val, List.length_dropLast]
    omega
  · rw [symm_apply_val, mkV_val, List.length_dropLast]
    omega

private theorem addr_eq_of_code {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (x y : RLPT n)
    (hx : graphOf x = G ∧ rootLabel x = r) (hy : graphOf y = G ∧ rootLabel y = r)
    (hc : ∀ v (a : Child G r v), lastIdx (x.2.symm a.1).1 = lastIdx (y.2.symm a.1).1)
    (a : Fin n) : (x.2.symm a).1 = (y.2.symm a).1 := by
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨hG, hr⟩ := hy
  suffices h : ∀ d, ∀ a, (x.2.symm a).1.length = d → (x.2.symm a).1 = (y.2.symm a).1 from
    h _ a rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd
  by_cases h0 : (x.2.symm a).1 = []
  · have ha := eq_rootLabel_of_addr_nil x a h0
    rw [h0, ha, ← hr, rootLabel_symm]
  · obtain ⟨v, hadj, hdist, hlen⟩ := exists_parent x a h0
    have hxa : (x.2.symm a).1 = (x.2.symm v).1 ++ [lastIdx (x.2.symm a).1] :=
      child_addr x ⟨a, hadj, hdist⟩
    have hya : (y.2.symm a).1 = (y.2.symm v).1 ++ [lastIdx (y.2.symm a).1] :=
      child_addr y ⟨a, by rw [hG, hr]; exact ⟨hadj, hdist⟩⟩
    have hca : lastIdx (x.2.symm a).1 = lastIdx (y.2.symm a).1 := hc v ⟨a, hadj, hdist⟩
    rw [hxa, hya, hca, ih _ (by omega) v rfl]

private theorem eq_of_code {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (x y : RLPT n)
    (hx : graphOf x = G ∧ rootLabel x = r) (hy : graphOf y = G ∧ rootLabel y = r)
    (hc : ∀ v (a : Child G r v), lastIdx (x.2.symm a.1).1 = lastIdx (y.2.symm a.1).1) :
    x = y := by
  have hA := addr_eq_of_code G r x y hx hy hc
  have ht : x.1.1 = y.1.1 := by
    apply eq_of_isVertex_iff
    intro u
    constructor
    · intro hu
      have := (y.2.symm (x.2 (mkV _ u hu))).2
      rwa [← hA, symm_apply_val, mkV_val] at this
    · intro hu
      have := (x.2.symm (y.2 (mkV _ u hu))).2
      rwa [hA, symm_apply_val, mkV_val] at this
  obtain ⟨⟨t, htn⟩, L⟩ := x
  obtain ⟨⟨s, hsn⟩, M⟩ := y
  simp only at ht
  subst ht
  have hLM : L = M := by
    apply Equiv.symm_bijective.injective
    exact Equiv.ext fun a => Subtype.ext (hA a)
  subst hLM
  rfl

open Classical in
/-- The fibre over `(G, r)` has at most the product over all labels of the factorials of their
child counts. -/
private theorem fibre_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    Fintype.card {x : RLPT n // graphOf x = G ∧ rootLabel x = r} ≤
      ∏ v, (cnt G r v).factorial := by
  calc _ ≤ Fintype.card (∀ v, Child G r v ↪ Fin (cnt G r v)) :=
        Fintype.card_le_of_injective (fun x => codeAt G r x.1 x.2) (by
          intro x y hxy
          apply Subtype.ext
          apply eq_of_code G r x.1 y.1 x.2 y.2
          intro v a
          exact congrArg (fun f => (f v a).1) hxy)
    _ = ∏ v, (cnt G r v).factorial := by
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.descFactorial_self _

open Classical in
/-- The total inverse-factorial weight of each order-forgetting fibre is at most one. -/
theorem fibre_sum_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) :
    ∑ x : {x : RLPT n // graphOf x = G ∧ rootLabel x = r}, wt x.1.1.1 ≤ 1 := by
  have hw : ∀ x : {x : RLPT n // graphOf x = G ∧ rootLabel x = r}, wt x.1.1.1 = omega G r :=
    fun x => by rw [wt_eq_omega, x.2.1, x.2.2]
  have h0 : 0 ≤ omega G r := Finset.prod_nonneg fun _ _ => by positivity
  rw [Finset.sum_congr rfl (fun x _ => hw x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card {x : RLPT n // graphOf x = G ∧ rootLabel x = r} : ℝ) * omega G r
      ≤ ((∏ v, (cnt G r v).factorial : ℕ) : ℝ) * omega G r :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast fibre_card_le G r) h0
    _ = 1 := by
        rw [omega, Nat.cast_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun v _ => mul_inv_cancel₀ (by positivity)

end BGW.Combinatorics.PoissonCayleyAux
