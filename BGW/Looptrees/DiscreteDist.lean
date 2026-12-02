/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.Discrete
public import BGW.Looptrees.CycleDist
public import BGW.Graph.Distance

/-!
# Exact distances in finite looptrees

The sum of vertex-cycle distances is a potential changing by at most one along an edge.
For the reverse bound, join the two ancestral arms through their common ancestor's cycle.
-/

@[expose] public section

open BGW.PlaneTree

namespace BGW.Looptrees

open scoped Classical

private theorem position_nil_nil : cyclePosition [] [] = 0 := by
  simp [cyclePosition]
@[simp] private theorem position_nil_cons (a : ℕ) (u : List ℕ) :
    cyclePosition [] (a :: u) = a + 1 := by
  simp [cyclePosition]
@[simp] private theorem position_cons_nil (a : ℕ) (w : List ℕ) :
    cyclePosition (a :: w) [] = 0 := by
  simp [cyclePosition]
@[simp] private theorem position_cons_cons (a b : ℕ) (w u : List ℕ) :
    cyclePosition (a :: w) (b :: u) = if a = b then cyclePosition w u else 0 := by
  by_cases h : a = b
  · subst b
    simp [cyclePosition, List.cons_prefix_cons]
  · simp [cyclePosition, List.cons_prefix_cons, h]

@[simp] private theorem position_self (w : List ℕ) : cyclePosition w w = 0 := by
  induction w with
  | nil => exact position_nil_nil
  | cons a w ih => simp [ih]

private theorem position_child (p : List ℕ) (a : ℕ) :
    cyclePosition p (p ++ [a]) = a + 1 := by
  induction p with
  | nil => simp
  | cons b p ih => simp [ih]

/-- Address-only locality: appending one entry changes only the coordinate of its parent. -/
private theorem position_child_off (w p : List ℕ) (a : ℕ) (h : w ≠ p) :
    cyclePosition w (p ++ [a]) = cyclePosition w p := by
  induction p generalizing w with
  | nil =>
    cases w with
    | nil => exact False.elim (h rfl)
    | cons b w => cases w <;> simp
  | cons b p ih =>
    cases w with
    | nil => simp
    | cons c w =>
      by_cases hc : c = b
      · subst c
        simp only [List.cons_append, position_cons_cons, ↓reduceIte]
        exact ih w (by intro hw; exact h (congrArg (List.cons b) hw))
      · simp [hc]

/-- Exact child range, using the tree's fringe API. -/
private theorem child_lt {τ : PlaneTree} {p : List ℕ} {a : ℕ}
    (h : τ.IsVertex (p ++ [a])) : a < childCount τ p := by
  obtain ⟨t, ht⟩ := h.prefix
  have ha := (isVertex_append_singleton_iff ht a).mp h
  simpa [childCount, ht] using ha

/-- No cycle-metric assumption is needed for this elementary inequality. -/
private theorem cycleDist_triangle_nat {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    cycleDist m a c ≤ cycleDist m a b + cycleDist m b c := by
  simp only [cycleDist, Nat.dist]
  omega

/-- The position of a vertex address on the cycle of any `w` lies in
`Fin (childCount τ w + 1)`, also when `w` is not a vertex (then the position is `0`). -/
theorem cyclePosition_lt_childCount_add_one {τ : PlaneTree} (w : List ℕ) {u : List ℕ}
    (hu : τ.IsVertex u) :
    cyclePosition w u < childCount τ w + 1 := by
  induction w generalizing τ u with
  | nil =>
    cases u with
    | nil => simp
    | cons a u =>
      obtain ⟨t, ht, htu⟩ := (isVertex_append_iff τ [a] u).mp hu
      have hv : τ.IsVertex [a] := ⟨t, ht⟩
      have ha := child_lt (p := []) (a := a) hv
      simpa using ha
  | cons a w ih =>
    cases u with
    | nil => simp
    | cons b u =>
      by_cases hab : a = b
      · subst b
        obtain ⟨t, ht, htu⟩ := (isVertex_append_iff τ [a] u).mp hu
        have he : childCount τ (a :: w) = childCount t w := by
          simp only [childCount, show a :: w = [a] ++ w from rfl, fringe?_append, ht,
            Option.bind_some]
        simpa [he] using ih htu
      · simp [hab]

/-- Owner-locality for each oriented generating relation. -/
private theorem edge_locality_rel (τ : PlaneTree) (x y : LoopPrimePoint τ)
    (h : (∃ p a, x.val.1 = p ++ [a] ∧ y.val.1 = p ++ [a + 1]) ∨
      y.val.1 = x.val.1 ++ [0] ∨
      (0 < childCount τ x.val.1 ∧ y.val.1 = x.val.1 ++ [childCount τ x.val.1 - 1])) :
    ∃ p : τ.Vertex,
      (∀ w : List ℕ, w ≠ p.1 → cyclePosition w x.val.1 = cyclePosition w y.val.1) ∧
      cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 x.val.1)
        (cyclePosition p.1 y.val.1) ≤ 1 := by
  rcases h with ⟨p, a, hx, hy⟩ | hy | ⟨hk, hy⟩
  · have hp : τ.IsVertex p := (hx ▸ x.val.2).prefix
    refine ⟨⟨p, hp⟩, ?_, ?_⟩
    · intro w hw
      rw [hx, hy, position_child_off w p a hw, position_child_off w p (a + 1) hw]
    · rw [hx, hy, position_child, position_child]
      simp only [cycleDist, Nat.dist]
      omega
  · refine ⟨x.val, ?_, ?_⟩
    · intro w hw
      rw [hy, position_child_off w x.val.1 0 hw]
    · rw [hy, position_self, position_child]
      simp [cycleDist, Nat.dist]
  · refine ⟨x.val, ?_, ?_⟩
    · intro w hw
      rw [hy, position_child_off w x.val.1 _ hw]
    · rw [hy, position_self, position_child]
      simp only [cycleDist, Nat.dist]
      omega

/-- Adjacent points differ only on their owning vertex-cycle. -/
private theorem edge_locality (τ : PlaneTree) (x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    ∃ p : τ.Vertex,
      (∀ w : List ℕ, w ≠ p.1 → cyclePosition w x.val.1 = cyclePosition w y.val.1) ∧
      cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 x.val.1)
        (cyclePosition p.1 y.val.1) ≤ 1 := by
  rw [loopPrimeGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact edge_locality_rel τ x y h
  · obtain ⟨p, hp, hd⟩ := edge_locality_rel τ y x h
    exact ⟨p, fun w hw => (hp w hw).symm, by rwa [cycleDist_comm]⟩

/-- Natural-valued version of the proposed potential. -/
private noncomputable def potential (τ : PlaneTree) (u x : LoopPrimePoint τ) : ℕ :=
  ∑ w : τ.Vertex, cycleDist (childCount τ w.1 + 1)
    (cyclePosition w.1 u.val.1) (cyclePosition w.1 x.val.1)

@[simp] private theorem potential_self (τ : PlaneTree) (u : LoopPrimePoint τ) :
    potential τ u u = 0 := by
  simp [potential, cycleDist_self]

/-- The potential increases by at most one on an edge. -/
private theorem potential_edge_le (τ : PlaneTree) (u x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) : potential τ u x ≤ potential τ u y + 1 := by
  classical
  obtain ⟨p, hp, hd⟩ := edge_locality τ x y h
  let f := fun (z : LoopPrimePoint τ) (w : τ.Vertex) =>
    cycleDist (childCount τ w.1 + 1) (cyclePosition w.1 u.val.1) (cyclePosition w.1 z.val.1)
  have he : ∑ w ∈ Finset.univ.erase p, f x w = ∑ w ∈ Finset.univ.erase p, f y w := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w.1 ≠ p.1 := by
      intro heq
      exact (Finset.mem_erase.mp hw).1 (Subtype.ext heq)
    simp only [f, hp w.1 hw']
  have ht : f x p ≤ f y p + 1 := by
    have ht := cycleDist_triangle_nat (cyclePosition_lt_childCount_add_one p.1 u.val.2)
      (cyclePosition_lt_childCount_add_one p.1 y.val.2)
      (cyclePosition_lt_childCount_add_one p.1 x.val.2)
    rw [cycleDist_comm (childCount τ p.1 + 1) (cyclePosition p.1 y.val.1)] at ht
    exact le_trans ht (Nat.add_le_add_left hd _)
  have hx := Finset.sum_erase_add Finset.univ (f x) (Finset.mem_univ p)
  have hy := Finset.sum_erase_add Finset.univ (f y) (Finset.mem_univ p)
  change (∑ w, f x w) ≤ (∑ w, f y w) + 1
  omega

/-- The real-valued potential changes by at most one on an edge. -/
private theorem potential_edge_abs (τ : PlaneTree) (u x y : LoopPrimePoint τ)
    (h : (loopPrimeGraph τ).Adj x y) :
    |(potential τ u x : ℝ) - (potential τ u y : ℝ)| ≤ 1 := by
  have hxy : (potential τ u x : ℝ) ≤ (potential τ u y : ℝ) + 1 := by
    exact_mod_cast potential_edge_le τ u x y h
  have hyx : (potential τ u y : ℝ) ≤ (potential τ u x : ℝ) + 1 := by
    exact_mod_cast potential_edge_le τ u y x h.symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The edge estimate bounds the potential by graph distance. -/
private theorem potential_le_dist (τ : PlaneTree) (u v : LoopPrimePoint τ) :
    potential τ u v ≤ (loopPrimeGraph τ).dist u v := by
  have h := SimpleGraph.Reachable.abs_sub_le_dist
    (f := fun x => (potential τ u x : ℝ)) (potential_edge_abs τ u)
    ((loopPrimeGraph_connected τ).preconnected u v)
  simp only [potential_self, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (show (0 : ℝ) ≤ (potential τ u v : ℝ) from Nat.cast_nonneg _)] at h
  exact_mod_cast h

/-- The cycle position of the `r`-th cycle address of `w` is `r`, for every `r : ℕ`, with no
bound or vertex hypothesis. -/
@[simp] theorem cyclePosition_cycleVertex (w : List ℕ) (r : ℕ) :
    cyclePosition w (cycleVertex w r) = r := by
  by_cases hr : r = 0
  · simp [cycleVertex, hr]
  · simp only [cycleVertex, ite_eq_right hr, position_child]
    omega

/-- Present parent plus the index bound gives a present child. -/
private theorem child_present {τ : PlaneTree} (w : τ.Vertex) {a : ℕ}
    (ha : a < childCount τ w.1) : τ.IsVertex (w.1 ++ [a]) := by
  obtain ⟨t, ht⟩ := w.2
  apply (isVertex_append_singleton_iff ht a).mpr
  simpa [childCount, ht] using ha

/-- Every position of the cycle of a vertex `w` is a vertex: `w` itself or one of its children. -/
theorem isVertex_cycleVertex {τ : PlaneTree} (w : τ.Vertex)
    (r : Fin (childCount τ w.1 + 1)) : τ.IsVertex (cycleVertex w.1 r) := by
  by_cases hr : r.1 = 0
  · simpa [cycleVertex, hr] using w.2
  · simpa only [cycleVertex, ite_eq_right hr] using
      child_present w (a := r.1 - 1) (by omega)

/-- The embedding of the face of `w`, of length `childCount τ w.1 + 1`, into `Loop′(τ)`: position
`0` is `w`, position `r ≥ 1` is the child `w ++ [r - 1]`. -/
def vertexCyclePoint (τ : PlaneTree) (w : τ.Vertex) (r : Fin (childCount τ w.1 + 1)) :
    LoopPrimePoint τ :=
  ⟨⟨cycleVertex w.1 r, isVertex_cycleVertex w r⟩⟩

/-- Address of a cycle point. -/
@[simp] theorem vertexCyclePoint_val_coe (τ : PlaneTree) (w : τ.Vertex)
    (r : Fin (childCount τ w.1 + 1)) : (vertexCyclePoint τ w r).val.1 = cycleVertex w.1 r := rfl

/-- Cyclic adjacency gives a consecutive pair or a closing pair of positions. -/
private theorem cycle_adj_cases {k : ℕ} (a b : Fin (k + 1))
    (h : (SimpleGraph.cycleGraph (k + 1)).Adj a b) :
    a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨
      (a.1 = 0 ∧ b.1 = k) ∨ (b.1 = 0 ∧ a.1 = k) := by
  have hd := SimpleGraph.dist_eq_one_iff_adj.mpr h
  rw [cycleGraph_dist_eq_cycleDist] at hd
  have ha := a.isLt
  have hb := b.isLt
  simp only [cycleDist, Nat.dist] at hd
  omega

/-- Each vertex-cycle maps to the looptree graph. -/
private def cycleHom (τ : PlaneTree) (w : τ.Vertex) :
    SimpleGraph.cycleGraph (childCount τ w.1 + 1) →g loopPrimeGraph τ where
  toFun := vertexCyclePoint τ w
  map_rel' := by
    intro a b hab
    have hne : vertexCyclePoint τ w a ≠ vertexCyclePoint τ w b := by
      intro he
      have hp := congrArg (fun x : LoopPrimePoint τ => cyclePosition w.1 x.val.1) he
      simp only [vertexCyclePoint_val_coe, cyclePosition_cycleVertex] at hp
      exact hab.ne (Fin.ext hp)
    rw [loopPrimeGraph, SimpleGraph.fromRel_adj]
    refine ⟨hne, ?_⟩
    have hstep : ∀ a b : Fin (childCount τ w.1 + 1), a.1 + 1 = b.1 →
        (∃ p i, (vertexCyclePoint τ w a).val.1 = p ++ [i] ∧
          (vertexCyclePoint τ w b).val.1 = p ++ [i + 1]) ∨
        (vertexCyclePoint τ w b).val.1 = (vertexCyclePoint τ w a).val.1 ++ [0] ∨
        (0 < childCount τ (vertexCyclePoint τ w a).val.1 ∧
          (vertexCyclePoint τ w b).val.1 = (vertexCyclePoint τ w a).val.1 ++
            [childCount τ (vertexCyclePoint τ w a).val.1 - 1]) := by
      intro a b hs
      by_cases ha : a.1 = 0
      · right; left
        have hb : b.1 = 1 := by omega
        simp [cycleVertex, ha, hb]
      · left
        refine ⟨w.1, a.1 - 1, ?_, ?_⟩
        · simp [cycleVertex, ha]
        · have hb : b.1 ≠ 0 := by omega
          have hs' : b.1 - 1 = (a.1 - 1) + 1 := by omega
          simp [cycleVertex, hb, hs']
    have hclose : ∀ a b : Fin (childCount τ w.1 + 1), a ≠ b →
        a.1 = 0 → b.1 = childCount τ w.1 →
        0 < childCount τ (vertexCyclePoint τ w a).val.1 ∧
          (vertexCyclePoint τ w b).val.1 = (vertexCyclePoint τ w a).val.1 ++
            [childCount τ (vertexCyclePoint τ w a).val.1 - 1] := by
      intro a b hne ha hb
      have hk : 0 < childCount τ w.1 := by
        by_contra hk
        have he : a = b := Fin.ext (by omega)
        exact hne he
      have hb' : b.1 ≠ 0 := by omega
      simp [cycleVertex, ha, hb, Nat.ne_of_gt hk, hk]
    rcases cycle_adj_cases a b hab with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact Or.inl (hstep a b h)
    · exact Or.inr (hstep b a h)
    · exact Or.inl (Or.inr (Or.inr (hclose a b hab.ne ha hb)))
    · exact Or.inr (Or.inr (Or.inr (hclose b a hab.ne.symm hb ha)))

/-- A cycle walk bounds the distance between any two positions on that cycle. -/
private theorem dist_cyclePoint_le (τ : PlaneTree) (w : τ.Vertex)
    (a b : Fin (childCount τ w.1 + 1)) :
    (loopPrimeGraph τ).dist (vertexCyclePoint τ w a) (vertexCyclePoint τ w b) ≤
      cycleDist (childCount τ w.1 + 1) a b := by
  obtain ⟨p, hp⟩ := SimpleGraph.connected_cycleGraph_add_one.exists_walk_length_eq_dist a b
  calc
    (loopPrimeGraph τ).dist (vertexCyclePoint τ w a) (vertexCyclePoint τ w b) ≤
        (p.map (cycleHom τ w)).length := SimpleGraph.dist_le _
    _ = p.length := SimpleGraph.Walk.length_map _ _
    _ = cycleDist (childCount τ w.1 + 1) a b := hp.trans (cycleGraph_dist_eq_cycleDist a b)

/-- Prefix arm cost, including the cycle at its starting vertex. -/
private noncomputable def armCost (τ : PlaneTree) (w x : List ℕ) : ℕ :=
  ∑ p : τ.Vertex, if w <+: p.1 then
    cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 x) else 0

@[simp] private theorem position_append_cons (w : List ℕ) (a : ℕ) (s : List ℕ) :
    cyclePosition w (w ++ a :: s) = a + 1 := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih]

/-- Each arm splits into its first cycle segment and the smaller child arm. -/
private theorem armCost_step (τ : PlaneTree) (w : τ.Vertex) (a : ℕ) (x : List ℕ)
    (hc : w.1 ++ [a] <+: x) :
    armCost τ w.1 x = cycleDist (childCount τ w.1 + 1) 0 (a + 1) +
      armCost τ (w.1 ++ [a]) x := by
  classical
  let c := w.1 ++ [a]
  let f := fun p : τ.Vertex => cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 x)
  have hcw : ¬ c <+: w.1 := by
    intro h
    have hl := h.length_le
    simp only [c, List.length_append, List.length_singleton] at hl
    omega
  have hterm (p : τ.Vertex) :
      (if w.1 <+: p.1 then f p else 0) =
        (if p = w then f w else 0) + (if c <+: p.1 then f p else 0) := by
    by_cases hp : p = w
    · subst p; simp [hcw]
    by_cases hcp : c <+: p.1
    · have hwp : w.1 <+: p.1 := (List.prefix_append w.1 [a]).trans hcp
      simp [hp, hcp, hwp]
    by_cases hwp : w.1 <+: p.1
    · have hpx : ¬ p.1 <+: x := by
        intro hpx
        have hlen : w.1.length < p.1.length := by
          have hl := hwp.length_le
          by_contra hn
          exact hp (Subtype.ext (hwp.eq_of_length (by omega)).symm)
        apply hcp
        exact List.prefix_of_prefix_length_le hc hpx (by simpa [c] using hlen)
      have hf : f p = 0 := by simp [f, cyclePosition, hpx, cycleDist_self]
      simp [hp, hcp, hwp, hf]
    · simp [hp, hcp, hwp]
  have hfw : f w = cycleDist (childCount τ w.1 + 1) 0 (a + 1) := by
    obtain ⟨s, hs⟩ := hc
    dsimp only [f]
    rw [← hs]
    simp [List.append_assoc]
  unfold armCost
  change (∑ p, if w.1 <+: p.1 then f p else 0) =
    cycleDist (childCount τ w.1 + 1) 0 (a + 1) + ∑ p, if c <+: p.1 then f p else 0
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [hfw]

/-- The two-point specialization of the embedded-cycle bound. -/
private theorem dist_parent_child_le (τ : PlaneTree) (w : τ.Vertex) (a : ℕ)
    (ha : a < childCount τ w.1) :
    (loopPrimeGraph τ).dist ⟨w⟩ ⟨⟨w.1 ++ [a], child_present w ha⟩⟩ ≤
      cycleDist (childCount τ w.1 + 1) 0 (a + 1) := by
  have h := dist_cyclePoint_le τ w ⟨0, by omega⟩ ⟨a + 1, by omega⟩
  have hzero : vertexCyclePoint τ w ⟨0, by omega⟩ = ⟨w⟩ := by
    apply LoopPrimePoint.ext; apply Subtype.ext; simp [cycleVertex]
  have hchild : vertexCyclePoint τ w ⟨a + 1, by omega⟩ =
      ⟨⟨w.1 ++ [a], child_present w ha⟩⟩ := by
    apply LoopPrimePoint.ext; apply Subtype.ext; simp [cycleVertex]
  simpa only [hzero, hchild] using h

/-- The ancestor arm inequality by induction on the suffix length. -/
private theorem arm_bound_aux (τ : PlaneTree) (s : List ℕ) (w : τ.Vertex)
    (hx : τ.IsVertex (w.1 ++ s)) :
    (loopPrimeGraph τ).dist ⟨w⟩ ⟨⟨w.1 ++ s, hx⟩⟩ ≤ armCost τ w.1 (w.1 ++ s) := by
  induction s generalizing w with
  | nil =>
    have he : (LoopPrimePoint.mk ⟨w.1 ++ [], hx⟩) = ⟨w⟩ := by
      apply LoopPrimePoint.ext; apply Subtype.ext; simp
    rw [he, SimpleGraph.dist_self]
    exact Nat.zero_le _
  | cons a s ih =>
    have hx' : τ.IsVertex ((w.1 ++ [a]) ++ s) := by
      simpa only [List.append_assoc, List.singleton_append] using hx
    have hc : τ.IsVertex (w.1 ++ [a]) := hx'.prefix
    let c : τ.Vertex := ⟨w.1 ++ [a], hc⟩
    have ha : a < childCount τ w.1 := child_lt hc
    have ht := (loopPrimeGraph_connected τ).dist_triangle
      (u := (⟨w⟩ : LoopPrimePoint τ)) (v := ⟨c⟩) (w := ⟨⟨w.1 ++ a :: s, hx⟩⟩)
    have hi := ih c hx'
    have hd := dist_parent_child_le τ w a ha
    have hs : w.1 ++ [a] <+: w.1 ++ a :: s := ⟨s, by simp⟩
    rw [armCost_step τ w a _ hs]
    have haddr : c.1 ++ s = w.1 ++ a :: s := by simp [c]
    have hpoint : (LoopPrimePoint.mk ⟨c.1 ++ s, hx'⟩) = ⟨⟨w.1 ++ a :: s, hx⟩⟩ := by
      apply LoopPrimePoint.ext; exact Subtype.ext haddr
    rw [hpoint, haddr] at hi
    exact le_trans ht (Nat.add_le_add hd hi)

/-- An ancestral arm gives a walk bounded by its cycle costs. -/
private theorem arm_bound (τ : PlaneTree) (w x : τ.Vertex) (h : w.1 <+: x.1) :
    (loopPrimeGraph τ).dist ⟨w⟩ ⟨x⟩ ≤ armCost τ w.1 x.1 := by
  obtain ⟨s, hs⟩ := h
  have hx : τ.IsVertex (w.1 ++ s) := hs.symm ▸ x.2
  have hb := arm_bound_aux τ s w hx
  have he : (LoopPrimePoint.mk ⟨w.1 ++ s, hx⟩) = ⟨x⟩ := by
    apply LoopPrimePoint.ext; exact Subtype.ext hs
  rwa [he, hs] at hb

/-- The point of the face of `w` through which `x` hangs: the child `w ++ [i]` when `x` lies in
its fringe, and `w` itself otherwise (`x = w` or `x` not below `w`). -/
def cycleAttachment (τ : PlaneTree) (w : τ.Vertex) (x : LoopPrimePoint τ) : LoopPrimePoint τ :=
  vertexCyclePoint τ w
    ⟨cyclePosition w.1 x.val.1, cyclePosition_lt_childCount_add_one w.1 x.val.2⟩

/-- The attachment is itself on the address path to the point. -/
private theorem attachment_prefix (τ : PlaneTree) (w x : τ.Vertex) (h : w.1 <+: x.1) :
    (cycleAttachment τ w ⟨x⟩).val.1 <+: x.1 := by
  change cycleVertex w.1 (cyclePosition w.1 x.1) <+: x.1
  obtain ⟨s, hs⟩ := h
  rw [← hs]
  cases s with
  | nil => simp [cycleVertex]
  | cons a s =>
    simp only [position_append_cons, cycleVertex, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨s, by simp⟩

private def commonAncestor (τ : PlaneTree) (u v : LoopPrimePoint τ) : τ.Vertex :=
  ⟨lca u.val.1 v.val.1, isVertex_lca u.val.2 v.val.2⟩

private theorem position_strict_prefix {p a x : List ℕ}
    (hpa : p <+: a) (hne : p ≠ a) (hax : a <+: x) :
    cyclePosition p x = cyclePosition p a := by
  obtain ⟨s, rfl⟩ := hax
  induction a generalizing p with
  | nil =>
    have := List.prefix_nil.mp hpa
    exact False.elim (hne this)
  | cons b a ih =>
    cases p with
    | nil => simp
    | cons c p =>
      obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hpa
      simp only [List.cons_append, position_cons_cons, ↓reduceIte]
      exact ih hp (by intro h; exact hne (congrArg (List.cons c) h))

private theorem prefix_cycleVertex (a : List ℕ) (r : ℕ) : a <+: cycleVertex a r := by
  unfold cycleVertex
  split
  · exact List.prefix_rfl
  · exact List.prefix_append _ _

private theorem cycleVertex_length_le (a : List ℕ) (r : ℕ) :
    (cycleVertex a r).length ≤ a.length + 1 := by
  unfold cycleVertex
  split <;> simp

private theorem position_attachment_prefix {a u : List ℕ} (hau : a <+: u) :
    cycleVertex a (cyclePosition a u) <+: u := by
  obtain ⟨s, rfl⟩ := hau
  cases s with
  | nil => simp [cycleVertex]
  | cons b s =>
    simp only [position_append_cons, cycleVertex, Nat.add_eq_zero_iff,
      Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact ⟨s, by simp⟩

private theorem attachment_term (m : ℕ) {a u p : List ℕ} (hau : a <+: u) :
    (if cycleVertex a (cyclePosition a u) <+: p then
      cycleDist m 0 (cyclePosition p u) else 0) =
    if a <+: p ∧ a ≠ p then cycleDist m 0 (cyclePosition p u) else 0 := by
  by_cases hpu : p <+: u
  · by_cases hap : a <+: p ∧ a ≠ p
    · have hlen : a.length + 1 ≤ p.length := by
        have := hap.1.length_le
        by_contra hn
        exact hap.2 (hap.1.eq_of_length (by omega))
      have hc := List.prefix_of_prefix_length_le (position_attachment_prefix hau) hpu
        ((cycleVertex_length_le a _).trans hlen)
      simp [hap, hc]
    · by_cases hc : cycleVertex a (cyclePosition a u) <+: p
      · have hap' : a <+: p := (prefix_cycleVertex _ _).trans hc
        have he : a = p := by tauto
        subst p
        have hz : cyclePosition a u = 0 := by
          by_contra hn
          have hl := hc.length_le
          simp only [cycleVertex, ite_eq_right hn, List.length_append, List.length_singleton] at hl
          omega
        simp [hz, cycleDist_self]
      · simp [hap, hc]
  · simp [cyclePosition, hpu, cycleDist_self]

private theorem lca_term (τ : PlaneTree) (u v : LoopPrimePoint τ) (p : τ.Vertex) :
    let a := commonAncestor τ u v
    cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 u.val.1)
        (cyclePosition p.1 v.val.1) =
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 u.val.1) else 0) +
      (if p = a then
        cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1)
          (cyclePosition a.1 v.val.1) else 0) +
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 v.val.1) else 0) := by
  let a := commonAncestor τ u v
  change cycleDist (childCount τ p.1 + 1) (cyclePosition p.1 u.val.1)
      (cyclePosition p.1 v.val.1) =
    (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
      cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 u.val.1) else 0) +
    (if p = a then
      cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1)
        (cyclePosition a.1 v.val.1) else 0) +
    (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
      cycleDist (childCount τ p.1 + 1) 0 (cyclePosition p.1 v.val.1) else 0)
  have hau : a.1 <+: u.val.1 := lca_prefix_left _ _
  have hav : a.1 <+: v.val.1 := lca_prefix_right _ _
  by_cases hpa : p = a
  · subst p
    simp [a]
  have hne : p.1 ≠ a.1 := by intro h; exact hpa (Subtype.ext h)
  by_cases hpre : p.1 <+: a.1
  · have hu := position_strict_prefix hpre hne hau
    have hv := position_strict_prefix hpre hne hav
    have hn : ¬ (a.1 <+: p.1 ∧ a.1 ≠ p.1) := by
      rintro ⟨h, hn⟩
      exact hn (h.eq_of_length_le hpre.length_le)
    simp only [hpa, ↓reduceIte, hn, hu, hv, cycleDist_self, add_zero]
  · have hnotboth : ¬ (p.1 <+: u.val.1 ∧ p.1 <+: v.val.1) := by
      exact fun h => hpre ((prefix_lca_iff _ _ _).mpr h)
    by_cases hpu : p.1 <+: u.val.1
    · have hpv : ¬ p.1 <+: v.val.1 := fun h => hnotboth ⟨hpu, h⟩
      have hap : a.1 <+: p.1 := List.prefix_of_prefix_length_le hau hpu (by
        by_contra h
        exact hpre (List.prefix_of_prefix_length_le hpu hau (by omega)))
      simp [hpa, hap, Ne.symm hne, cyclePosition, hpv, cycleDist_comm, cycleDist_self]
    · by_cases hpv : p.1 <+: v.val.1
      · have hap : a.1 <+: p.1 := List.prefix_of_prefix_length_le hav hpv (by
          by_contra h
          exact hpre (List.prefix_of_prefix_length_le hpv hav (by omega)))
        simp [hpa, hap, Ne.symm hne, cyclePosition, hpu, cycleDist_self]
      · simp [hpa, cyclePosition, hpu, hpv, cycleDist_self]

/-- The potential splits into the two attachment arms and the common ancestor's cycle. -/
private def LcaSplit (τ : PlaneTree) (u v : LoopPrimePoint τ) : Prop :=
  let a := commonAncestor τ u v
  let c := cycleAttachment τ a u
  let d := cycleAttachment τ a v
  potential τ u v = armCost τ c.val.1 u.val.1 +
    cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) +
    armCost τ d.val.1 v.val.1

private theorem lca_split (τ : PlaneTree) (u v : LoopPrimePoint τ) : LcaSplit τ u v := by
  classical
  let a := commonAncestor τ u v
  have hau : a.1 <+: u.val.1 := lca_prefix_left _ _
  have hav : a.1 <+: v.val.1 := lca_prefix_right _ _
  change potential τ u v =
    armCost τ (cycleVertex a.1 (cyclePosition a.1 u.val.1)) u.val.1 +
    cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1)
      (cyclePosition a.1 v.val.1) +
    armCost τ (cycleVertex a.1 (cyclePosition a.1 v.val.1)) v.val.1
  unfold potential armCost
  simp_rw [attachment_term _ hau, attachment_term _ hav]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset τ.Vertex)) rfl
    (fun p _ => lca_term τ u v p)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using h

/-- Join the ancestral arms through the common ancestor's cycle. -/
private theorem upper_of_lca_split (τ : PlaneTree) (u v : LoopPrimePoint τ) (hs : LcaSplit τ u v) :
    (loopPrimeGraph τ).dist u v ≤ potential τ u v := by
  let a := commonAncestor τ u v
  let c := cycleAttachment τ a u
  let d := cycleAttachment τ a v
  have hc : c.val.1 <+: u.val.1 :=
    attachment_prefix τ a u.val (lca_prefix_left u.val.1 v.val.1)
  have hd : d.val.1 <+: v.val.1 :=
    attachment_prefix τ a v.val (lca_prefix_right u.val.1 v.val.1)
  have hu := arm_bound τ c.val u.val hc
  have hv := arm_bound τ d.val v.val hd
  have hm := dist_cyclePoint_le τ a
    ⟨cyclePosition a.1 u.val.1, cyclePosition_lt_childCount_add_one a.1 u.val.2⟩
    ⟨cyclePosition a.1 v.val.1, cyclePosition_lt_childCount_add_one a.1 v.val.2⟩
  have huc : (loopPrimeGraph τ).dist u c ≤ armCost τ c.val.1 u.val.1 := by
    rw [SimpleGraph.dist_comm]
    exact hu
  have hdv : (loopPrimeGraph τ).dist d v ≤ armCost τ d.val.1 v.val.1 := hv
  have hcd : (loopPrimeGraph τ).dist c d ≤
      cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) := hm
  have ht1 := (loopPrimeGraph_connected τ).dist_triangle (u := u) (v := c) (w := v)
  have ht2 := (loopPrimeGraph_connected τ).dist_triangle (u := c) (v := d) (w := v)
  change potential τ u v = armCost τ c.val.1 u.val.1 +
    cycleDist (childCount τ a.1 + 1) (cyclePosition a.1 u.val.1) (cyclePosition a.1 v.val.1) +
    armCost τ d.val.1 v.val.1 at hs
  omega

/-- The potential equals graph distance after the LCA partition. -/
private theorem formula_of_lca_split (τ : PlaneTree) (u v : LoopPrimePoint τ)
    (hs : LcaSplit τ u v) :
    (loopPrimeGraph τ).dist u v =
      ∑ w : τ.Vertex, cycleDist (childCount τ w.1 + 1)
        (cyclePosition w.1 u.val.1) (cyclePosition w.1 v.val.1) :=
  le_antisymm (upper_of_lca_split τ u v hs) (potential_le_dist τ u v)


/-- The distance of `Loop′(τ)` is the sum over all vertices `w` of the cycle distances between the
positions of the two points on the cycle of `w`. -/
theorem dist_loopPrime_eq_sum (τ : PlaneTree) (x y : LoopPrimePoint τ) :
    (loopPrimeGraph τ).dist x y =
      ∑ w : τ.Vertex, cycleDist (childCount τ w.1 + 1)
        (cyclePosition w.1 x.val.1) (cyclePosition w.1 y.val.1) := by
  exact formula_of_lca_split τ x y (lca_split τ x y)


/-- The face of `w` is isometrically embedded: the `Loop′` distance between two of its positions
is their cycle distance on `childCount τ w.1 + 1` positions. The upper bound maps a cycle walk
through `cycleHom`, which unfolds the generating relation directly. The lower bound uses the
`w`-term of `dist_loopPrime_eq_sum`. -/
theorem dist_vertexCyclePoint (τ : PlaneTree) (w : τ.Vertex)
    (a b : Fin (childCount τ w.1 + 1)) :
    dist (vertexCyclePoint τ w a) (vertexCyclePoint τ w b) =
      (cycleDist (childCount τ w.1 + 1) a b : ℝ) := by
  rw [dist_loopPrime_eq]
  congr 1
  apply le_antisymm
  · exact dist_cyclePoint_le τ w a b
  · rw [dist_loopPrime_eq_sum]
    have h := Finset.single_le_sum
      (f := fun p : τ.Vertex => cycleDist (childCount τ p.1 + 1)
        (cyclePosition p.1 (vertexCyclePoint τ w a).val.1)
        (cyclePosition p.1 (vertexCyclePoint τ w b).val.1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    simpa only [vertexCyclePoint_val_coe, cyclePosition_cycleVertex] using h


end BGW.Looptrees
