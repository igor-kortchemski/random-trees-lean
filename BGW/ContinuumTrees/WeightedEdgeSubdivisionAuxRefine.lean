/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.WeightedEdgeSubdivision
public import BGW.Tree.ContourVertices
public import BGW.ContinuumTrees.WeightedEdgeSubdivisionAux
public import BGW.ContinuumTrees.ContourEmbedding
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary time changes for integral subdivision

Positions in a prefix refinement are located by partial sums of segment lengths. A
piecewise-linear time change with integral slopes carries a polygonal function to the polygonal
function of its unit-step refinement, and a monotone continuous surjective time change between
coding functions induces an isometry of the coded spaces.
All declarations in `BGW.ContinuumTrees.WeightedEdgeSubdivisionAux` are implementation
helpers of `BGW.ContinuumTrees.WeightedEdgeSubdivision` and have no stable API.
-/

@[expose] public section

open Metric Set

namespace BGW.ContinuumTrees.WeightedEdgeSubdivisionAux

open BGW.PlaneTree BGW.PlaneTree.WeightedEdgeSubdivision

/-! ### Prefix refinement and the contour of a subdivision -/

/-- For prefix-comparable endpoints, the address path from `x` towards `y`, starting at `x` and
excluding `y`. Equal lengths give `[]`. -/
def prefixSegment (x y : List ℕ) : List (List ℕ) :=
  if x.length ≤ y.length then
    (List.range (y.length - x.length)).map fun k => x ++ (y.drop x.length).take k
  else (List.range (x.length - y.length)).map fun k => x.take (x.length - k)

/-- Refine a list of addresses by inserting the chain of prefixes between consecutive entries.
The final entry of the list is omitted. -/
def prefixRefine : List (List ℕ) → List (List ℕ)
  | a :: b :: r => prefixSegment a b ++ prefixRefine (b :: r)
  | _ => []

theorem prefixRefine_cons_cons (a b : List ℕ) (r : List (List ℕ)) :
    prefixRefine (a :: b :: r) = prefixSegment a b ++ prefixRefine (b :: r) := rfl

@[local simp] theorem prefixRefine_singleton (a : List ℕ) : prefixRefine [a] = [] := rfl

/-- The number of steps from `x` to `y` is the difference of their lengths. -/
theorem length_prefixSegment (x y : List ℕ) :
    (prefixSegment x y).length =
      if x.length ≤ y.length then y.length - x.length else x.length - y.length := by
  unfold prefixSegment
  split_ifs <;> simp

/-- The entries of a prefix segment have consecutive lengths, starting at the length of `x`. -/
theorem length_of_getElem?_prefixSegment {x y w : List ℕ} {m : ℕ}
    (h : (prefixSegment x y)[m]? = some w) :
    w.length = if x.length ≤ y.length then x.length + m else x.length - m := by
  unfold prefixSegment at h
  split_ifs at h ⊢ with hxy
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.length_map, List.length_range] at hlt
    simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_take,
      List.length_drop]
    omega
  · obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
    simp only [List.length_map, List.length_range] at hlt
    simp only [List.getElem_map, List.getElem_range, List.length_take]
    omega

/-- A nonempty prefix segment starts at its first endpoint. -/
theorem getElem?_zero_prefixSegment {x y : List ℕ} (h : 0 < (prefixSegment x y).length) :
    (prefixSegment x y)[0]? = some x := by
  unfold prefixSegment at h ⊢
  split_ifs at h ⊢
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
    simp
  · rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using h)]
    simp [List.take_of_length_le]

private theorem prefixSegment_append_left (p x y : List ℕ) :
    prefixSegment (p ++ x) (p ++ y) = (prefixSegment x y).map (p ++ ·) := by
  unfold prefixSegment
  simp only [List.length_append, Nat.add_le_add_iff_left]
  split_ifs with h
  · rw [List.map_map, show p.length + y.length - (p.length + x.length) =
      y.length - x.length by omega]
    apply List.map_congr_left
    intro k _
    simp [List.drop_append, List.drop_eq_nil_of_le]
  · rw [List.map_map, show p.length + x.length - (p.length + y.length) =
      x.length - y.length by omega]
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    simp only [Function.comp_apply]
    rw [show p.length + x.length - k = p.length + (x.length - k) by omega]
    simp [List.take_append, List.take_of_length_le]

private theorem prefixRefine_cons_append_cons (y : List ℕ) (xs zs : List (List ℕ)) :
    ∀ a : List ℕ, prefixRefine (a :: (xs ++ y :: zs)) =
      prefixRefine (a :: (xs ++ [y])) ++ prefixRefine (y :: zs) := by
  induction xs with
  | nil => intro a; simp [prefixRefine_cons_cons]
  | cons b xs ih =>
    intro a
    simp only [List.cons_append, prefixRefine_cons_cons]
    rw [ih b, List.append_assoc]

private theorem prefixRefine_map_append (p : List ℕ) : ∀ l : List (List ℕ),
    prefixRefine (l.map (p ++ ·)) = (prefixRefine l).map (p ++ ·)
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    have ih := prefixRefine_map_append p (b :: r)
    simp only [List.map_cons] at ih ⊢
    rw [prefixRefine_cons_cons (p ++ a), ih, prefixRefine_cons_cons a, List.map_append,
      prefixSegment_append_left]

private theorem prefixRefine_nil_cons_flatten : ∀ Bs : List (List (List ℕ)),
    (∀ B ∈ Bs, ∃ C, B = C ++ [[]]) →
    prefixRefine ([] :: Bs.flatten) = (Bs.map fun B => prefixRefine ([] :: B)).flatten
  | [], _ => rfl
  | B :: Bs, h => by
    obtain ⟨C, rfl⟩ := h B List.mem_cons_self
    rw [List.flatten_cons, List.append_assoc, List.singleton_append,
      prefixRefine_cons_append_cons, prefixRefine_nil_cons_flatten Bs
        (fun B hB => h B (List.mem_cons_of_mem _ hB)), List.map_cons, List.flatten_cons]

private theorem nil_cons_flatten_shift : ∀ Xs : List (List (List ℕ)),
    [] :: (Xs.map (· ++ [[]])).flatten = (Xs.map (List.cons [])).flatten ++ [[]]
  | [] => rfl
  | X :: Xs => by
    have ih := nil_cons_flatten_shift Xs
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [← ih]

private theorem prefixRefine_child (P : List ℕ) (V : List (List ℕ))
    (hhead : V.head? = some []) (hlast : V.getLast? = some []) :
    prefixRefine ([] :: (V.map (P ++ ·) ++ [[]])) =
      prefixSegment [] P ++ (prefixRefine V).map (P ++ ·) ++ prefixSegment P [] := by
  obtain ⟨V0, hV0⟩ := List.getLast?_eq_some_iff.mp hlast
  obtain ⟨V1, hV1⟩ := List.head?_eq_some_iff.mp hhead
  have e1 : V.map (P ++ ·) ++ [[]] = V0.map (P ++ ·) ++ P :: [[]] := by
    rw [hV0]
    simp
  have e2 : V0.map (P ++ ·) ++ [P] = V.map (P ++ ·) := by
    rw [hV0]
    simp
  have e3 : V.map (P ++ ·) = P :: V1.map (P ++ ·) := by
    rw [hV1]
    simp
  rw [e1, prefixRefine_cons_append_cons, e2, e3, prefixRefine_cons_cons [], ← e3,
    prefixRefine_map_append, prefixRefine_cons_cons P]
  simp

private theorem prefixSegment_nil_left (i m : ℕ) :
    prefixSegment [] (i :: List.replicate m 0) =
      [] :: ((List.range m).map fun k => List.replicate k 0).map (List.cons i) := by
  unfold prefixSegment
  simp only [List.length_nil, List.length_cons, List.length_replicate, Nat.zero_le,
    ↓reduceIte, Nat.sub_zero, List.drop_zero, List.nil_append]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.take_zero, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one, List.take_succ_cons, List.take_replicate]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [min_eq_left (List.mem_range.mp hk).le]

private theorem prefixSegment_nil_right (i m : ℕ) :
    prefixSegment (i :: List.replicate m 0) [] =
      (i :: List.replicate m 0) ::
        ((List.range m).map fun k => List.replicate (m - 1 - k) 0).map (List.cons i) := by
  unfold prefixSegment
  simp only [List.length_nil, List.length_cons, List.length_replicate, Nat.le_zero,
    Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_zero]
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, Nat.sub_zero, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one]
  rw [List.take_of_length_le (l := i :: List.replicate m 0) (i := m + 1) (by simp)]
  congr 1
  apply List.map_congr_left
  intro k hk
  have hkm := List.mem_range.mp hk
  have h1 : m + 1 - (k + 1) = (m - 1 - k) + 1 := by omega
  have h2 : min (m - 1 - k) m = m - 1 - k := by omega
  simp only [h1, List.take_succ_cons, List.take_replicate, h2]

private theorem vertexContour_iterate (m : ℕ) (S : BGW.PlaneTree) :
    ((fun s => node [s])^[m] S).vertexContour =
      (List.range m).map (fun k => List.replicate k 0) ++
        S.vertexContour.map (List.replicate m 0 ++ ·) ++
        (List.range m).map (fun k => List.replicate (m - 1 - k) 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hD : (List.range (m + 1)).map (fun k => List.replicate k 0) =
        [] :: ((List.range m).map (fun k => List.replicate k 0)).map (List.cons 0) := by
      simp [List.range_succ_eq_map, Function.comp_def, List.replicate_succ]
    have hU : (List.range (m + 1)).map (fun k => List.replicate (m + 1 - 1 - k) 0) =
        ((List.range m).map (fun k => List.replicate (m - 1 - k) 0)).map (List.cons 0) ++
          [[]] := by
      rw [List.range_succ, List.map_append, List.map_map]
      simp only [List.map_singleton, Nat.add_sub_cancel, Nat.sub_self, List.replicate_zero]
      congr 1
      apply List.map_congr_left
      intro k hk
      have hkm := List.mem_range.mp hk
      simp only [Function.comp_apply]
      rw [show m - k = (m - 1 - k) + 1 by omega, List.replicate_succ]
    have hS : S.vertexContour.map (List.replicate (m + 1) 0 ++ ·) =
        (S.vertexContour.map (List.replicate m 0 ++ ·)).map (List.cons 0) := by
      simp [List.map_map, Function.comp_def, List.replicate_succ]
    rw [Function.iterate_succ_apply', vertexContour_node, hD, hU, hS]
    simp [ih, List.map_append, List.append_assoc]

/-- The vertex contour of an integral subdivision refines the original contour, taken at the
original addresses, by the inserted chain vertices. -/
theorem vertexContour_integralSubdivide (length : List ℕ → ℕ) (t : BGW.PlaneTree) :
    (integralSubdivide length t).vertexContour =
      prefixRefine (t.vertexContour.map (integralSubdivideOriginalAddress length)) ++ [[]] := by
  induction t generalizing length with
  | node ts ih =>
    let Xs : List (List (List ℕ)) := ts.mapIdx fun i s =>
      ((fun s => node [s])^[length [i] - 1]
        (integralSubdivide (fun v => length (i :: v)) s)).vertexContour.map (List.cons i)
    rw [integralSubdivide_node, vertexContour_node, vertexContour_node, List.map_cons,
      List.map_flatten, integralSubdivideOriginalAddress_nil, prefixRefine_nil_cons_flatten]
    · have hL : ((ts.mapIdx fun i s => (fun s => node [s])^[length [i] - 1]
          (integralSubdivide (fun v => length (i :: v)) s)).mapIdx fun i c =>
            c.vertexContour.map (List.cons i) ++ [[]]) = Xs.map (· ++ [[]]) := by
        apply List.ext_getElem (by simp [Xs])
        intro k h1 h2
        simp [Xs]
      have hR : ((ts.mapIdx fun i s => s.vertexContour.map (List.cons i) ++ [[]]).map
          (List.map (integralSubdivideOriginalAddress length))).map
            (fun B => prefixRefine ([] :: B)) = Xs.map (List.cons []) := by
        apply List.ext_getElem (by simp [Xs])
        intro k h1 h2
        have hk : k < ts.length := by simpa using h1
        simp only [List.getElem_map, List.getElem_mapIdx, Xs]
        have hA : ts[k].vertexContour.map
            (integralSubdivideOriginalAddress length ∘ List.cons k) =
            (ts[k].vertexContour.map
              (integralSubdivideOriginalAddress fun v => length (k :: v))).map
              ((k :: List.replicate (length [k] - 1) 0) ++ ·) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro u _
          exact integralSubdivideOriginalAddress_cons length k u
        rw [List.map_append, List.map_map, List.map_singleton,
          integralSubdivideOriginalAddress_nil, hA,
          prefixRefine_child (k :: List.replicate (length [k] - 1) 0)
            (ts[k].vertexContour.map (integralSubdivideOriginalAddress fun v => length (k :: v)))
            (by simp [integralSubdivideOriginalAddress_nil])
            (by simp [integralSubdivideOriginalAddress_nil]),
          vertexContour_iterate, ih ts[k] (List.getElem_mem hk) (fun v => length (k :: v)),
          prefixSegment_nil_left, prefixSegment_nil_right]
        simp [List.map_append, List.map_map, Function.comp_def, List.append_assoc]
      rw [hL, hR]
      exact nil_cons_flatten_shift Xs
    · intro B hB
      obtain ⟨B0, hB0, rfl⟩ := List.mem_map.mp hB
      obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hB0
      exact ⟨(ts[i].vertexContour.map (List.cons i)).map (integralSubdivideOriginalAddress length),
        by simp [integralSubdivideOriginalAddress_nil]⟩

/-! ### Positions in a prefix refinement -/

/-- The position in `prefixRefine l` at which the refinement reaches the entry of index `k`. -/
def segStart (l : List (List ℕ)) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length

theorem segStart_cons_cons_succ (a b : List ℕ) (r : List (List ℕ)) (k : ℕ) :
    segStart (a :: b :: r) (k + 1) = (prefixSegment a b).length + segStart (b :: r) k := by
  unfold segStart
  rw [Finset.sum_range_succ']
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  omega

theorem getElem?_prefixRefine : ∀ (l : List (List ℕ)) (k m : ℕ), k + 1 < l.length →
    m < (prefixSegment (l.getD k []) (l.getD (k + 1) [])).length →
    (prefixRefine l)[segStart l k + m]? =
      (prefixSegment (l.getD k []) (l.getD (k + 1) []))[m]?
  | [], _, _, h, _ => by simp at h
  | [_], _, _, h, _ => by simp at h
  | a :: b :: r, 0, m, _, hm => by
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hm ⊢
    rw [show segStart (a :: b :: r) 0 = 0 from Finset.sum_range_zero _, Nat.zero_add,
      prefixRefine_cons_cons, List.getElem?_append_left hm]
  | a :: b :: r, k + 1, m, hk, hm => by
    simp only [List.getD_cons_succ] at hm ⊢
    rw [segStart_cons_cons_succ, prefixRefine_cons_cons, Nat.add_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact getElem?_prefixRefine (b :: r) k m (by simpa using hk) hm

theorem length_prefixRefine : ∀ (l : List (List ℕ)), l ≠ [] →
    (prefixRefine l).length = segStart l (l.length - 1)
  | [], h => absurd rfl h
  | [_], _ => by simp [segStart]
  | a :: b :: r, _ => by
    rw [prefixRefine_cons_cons, List.length_append, length_prefixRefine (b :: r) (by simp),
      show (a :: b :: r).length - 1 = r.length + 1 by simp, segStart_cons_cons_succ]
    simp

theorem segStart_mono (l : List (List ℕ)) {j k : ℕ} (hjk : j ≤ k) :
    segStart l j ≤ segStart l k :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hjk)

theorem segStart_succ (l : List (List ℕ)) (k : ℕ) :
    segStart l (k + 1) =
      segStart l k + (prefixSegment (l.getD k []) (l.getD (k + 1) [])).length :=
  Finset.sum_range_succ _ _

/-- With nonempty segments, the entry of index `k` sits at position `segStart l k` of the
refinement completed by the final entry. -/
theorem getElem?_prefixRefine_append_segStart (l : List (List ℕ)) (z : List ℕ)
    (hz : l.getLast? = some z)
    (hpos : ∀ j, j + 1 < l.length →
      0 < (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length)
    {k : ℕ} (hk : k < l.length) :
    (prefixRefine l ++ [z])[segStart l k]? = some (l.getD k []) := by
  have hl : l ≠ [] := by rintro rfl; simp at hk
  by_cases hkN : k + 1 < l.length
  · have hlt : segStart l k < (prefixRefine l).length := by
      rw [length_prefixRefine l hl]
      have h1 := segStart_mono l (show k + 1 ≤ l.length - 1 by omega)
      rw [segStart_succ] at h1
      have := hpos k hkN
      omega
    rw [List.getElem?_append_left hlt]
    have h := getElem?_prefixRefine l k 0 hkN (hpos k hkN)
    rw [Nat.add_zero] at h
    rw [h, getElem?_zero_prefixSegment (hpos k hkN)]
  · have hk' : k = l.length - 1 := by omega
    rw [List.getElem?_append_right (le_of_eq (by rw [length_prefixRefine l hl, hk'])),
      length_prefixRefine l hl, ← hk', Nat.sub_self]
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hz
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hk'
    rw [hk']
    simp [List.getD_eq_getElem?_getD]

/-- Along the `j`-th segment, the refined lengths interpolate linearly between the lengths of the
two endpoints. -/
theorem getElem?_map_length_prefixRefine (l : List (List ℕ)) (z : List ℕ)
    (hz : l.getLast? = some z)
    (hpos : ∀ j, j + 1 < l.length →
      0 < (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length)
    {j : ℕ} (hj : j + 1 < l.length) {m : ℕ}
    (hm : m ≤ (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length) :
    ((prefixRefine l ++ [z]).map fun w => (w.length : ℝ))[segStart l j + m]? =
      some (((l.getD j []).length : ℝ) +
        (((l.getD (j + 1) []).length : ℝ) - (l.getD j []).length) * m /
          (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length) := by
  have hl : l ≠ [] := by rintro rfl; simp at hj
  have hnpos := hpos j hj
  have hnR : ((prefixSegment (l.getD j []) (l.getD (j + 1) [])).length : ℝ) ≠ 0 := by
    positivity
  have hlen := length_prefixSegment (l.getD j []) (l.getD (j + 1) [])
  rw [List.getElem?_map]
  rcases Nat.lt_or_ge m (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length with hmn | hmn
  · have hlt : segStart l j + m < (prefixRefine l).length := by
      rw [length_prefixRefine l hl]
      have h1 := segStart_mono l (show j + 1 ≤ l.length - 1 by omega)
      rw [segStart_succ] at h1
      omega
    rw [List.getElem?_append_left hlt, getElem?_prefixRefine l j m hj hmn,
      List.getElem?_eq_getElem hmn]
    dsimp only [Option.map]
    have hw := length_of_getElem?_prefixSegment (List.getElem?_eq_getElem hmn)
    rw [hw]
    congr 1
    split_ifs at hlen ⊢ with hxy
    · rw [hlen] at hmn hnpos ⊢
      have hne : ((l.getD (j + 1) []).length : ℝ) - (l.getD j []).length ≠ 0 := by
        have : (l.getD j []).length < (l.getD (j + 1) []).length := by omega
        have : ((l.getD j []).length : ℝ) < (l.getD (j + 1) []).length := by exact_mod_cast this
        linarith
      rw [Nat.cast_sub hxy, mul_div_cancel_left₀ _ hne, Nat.cast_add]
    · rw [hlen] at hmn hnpos ⊢
      have hne : ((l.getD j []).length : ℝ) - (l.getD (j + 1) []).length ≠ 0 := by
        have : (l.getD (j + 1) []).length < (l.getD j []).length := by omega
        have : ((l.getD (j + 1) []).length : ℝ) < (l.getD j []).length := by exact_mod_cast this
        linarith
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      field_simp
      ring
  · have hmeq : m = (prefixSegment (l.getD j []) (l.getD (j + 1) [])).length :=
      le_antisymm hm hmn
    subst hmeq
    rw [← segStart_succ, getElem?_prefixRefine_append_segStart l z hz hpos hj]
    dsimp only [Option.map]
    congr 1
    rw [mul_div_assoc, div_self hnR, mul_one]
    ring

/-! ### A piecewise-linear time change -/

/-- Unnormalized time change: `n j` is the increment over grid segment `j`, so its slope in `s`
is `N * n j`. -/
noncomputable def stepTime (N : ℕ) (n : ℕ → ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (n j : ℝ) * max 0 (min ((N : ℝ) * s - j) 1)

theorem stepTime_eval {N : ℕ} (n : ℕ → ℕ) {k : ℕ} (hk : k + 1 ≤ N) {s : ℝ}
    (hlo : (k : ℝ) ≤ N * s) (hhi : (N : ℝ) * s ≤ k + 1) :
    stepTime N n s = (∑ j ∈ Finset.range k, (n j : ℝ)) + n k * ((N : ℝ) * s - k) := by
  unfold stepTime
  rw [← Finset.sum_range_add_sum_Ico _ hk, Finset.sum_range_succ]
  have h1 : ∀ j ∈ Finset.range k, (n j : ℝ) * max 0 (min ((N : ℝ) * s - j) 1) = n j := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.mp hj
    rw [min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]
  have h2 : ∀ j ∈ Finset.Ico (k + 1) N,
      (n j : ℝ) * max 0 (min ((N : ℝ) * s - j) 1) = 0 := by
    intro j hj
    have hj' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hmin := min_le_left ((N : ℝ) * s - j) 1
    rw [max_eq_left (by linarith), mul_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero,
    min_eq_left (by linarith), max_eq_right (by linarith)]

theorem monotone_stepTime (N : ℕ) (n : ℕ → ℕ) : Monotone (stepTime N n) := by
  intro s s' hss
  unfold stepTime
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : (N : ℝ) * s ≤ N * s' := mul_le_mul_of_nonneg_left hss (Nat.cast_nonneg _)
  exact max_le_max le_rfl (min_le_min_right _ (by linarith))

theorem continuous_stepTime (N : ℕ) (n : ℕ → ℕ) : Continuous (stepTime N n) := by
  unfold stepTime
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.max
    (((continuous_const.mul continuous_id).sub continuous_const).min continuous_const))

/-- At a grid time, the time change is the partial sum of the slopes. -/
theorem stepTime_of_grid {N : ℕ} (hN : 1 ≤ N) (n : ℕ → ℕ) {a : ℕ} (ha : a ≤ N) {s : ℝ}
    (hs : (N : ℝ) * s = a) : stepTime N n s = ∑ j ∈ Finset.range a, (n j : ℝ) := by
  rcases Nat.lt_or_ge a N with haN | haN
  · rw [stepTime_eval n (k := a) (by omega) (by rw [hs]) (by rw [hs]; linarith), hs]
    ring
  · have haN' : a = N := le_antisymm ha haN
    rw [haN'] at hs ⊢
    have hk : N - 1 + 1 = N := Nat.sub_add_cancel hN
    have hkR : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast hk
    rw [stepTime_eval n (k := N - 1) (by omega) (by rw [hs]; linarith) (by rw [hs]; linarith),
      hs, show (N : ℝ) - ((N - 1 : ℕ) : ℝ) = 1 by linarith, mul_one, ← Finset.sum_range_succ, hk]

/-- A real number between `0` and a positive integer lies on one of its unit segments. -/
theorem exists_nat_segment {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    ∃ k : ℕ, k + 1 ≤ M ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  by_cases hfl : Nat.floor x ≤ M - 1
  · exact ⟨Nat.floor x, by omega, Nat.floor_le hx0, (Nat.lt_floor_add_one _).le⟩
  · refine ⟨M - 1, by omega, ?_, ?_⟩
    · have h1 : ((M - 1 : ℕ) : ℝ) ≤ (Nat.floor x : ℝ) := by
        exact_mod_cast (show M - 1 ≤ Nat.floor x by omega)
      exact h1.trans (Nat.floor_le hx0)
    · have : ((M - 1 : ℕ) : ℝ) + 1 = M := by exact_mod_cast Nat.sub_add_cancel hM
      linarith

/-- The polygonal interpolation of a unit-step refinement, read through the time change, is the
polygonal interpolation of the original list. -/
theorem gridInterp_stepTime (l L : List ℝ) (d : ℕ → ℝ) (N : ℕ) (n : ℕ → ℕ) (hN : 1 ≤ N)
    (hl : l.length = N + 1) (hd : ∀ j ≤ N, l[j]? = some (d j)) (hn : ∀ j < N, 1 ≤ n j)
    (hL : L.length = (∑ j ∈ Finset.range N, n j) + 1)
    (hidx : ∀ j < N, ∀ m ≤ n j, L[(∑ i ∈ Finset.range j, n i) + m]? =
      some (d j + (d (j + 1) - d j) * m / n j))
    (s τs : unitInterval)
    (hτ : ((∑ j ∈ Finset.range N, n j : ℕ) : ℝ) * (τs : ℝ) = stepTime N n s) :
    gridInterp L τs = gridInterp l s := by
  have hNR : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨k, hk, hks, hsk⟩ := exists_nat_segment hN (mul_nonneg hNR s.2.1)
    (by nlinarith [s.2.2])
  have hnk := hn k (by omega)
  have hnkR : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
  have hθ0 : (0 : ℝ) ≤ (N : ℝ) * s - k := by linarith
  have hθ1 : (N : ℝ) * s - k ≤ 1 := by linarith
  obtain ⟨m, hm, hml, hmu⟩ := exists_nat_segment hnk (x := n k * ((N : ℝ) * s - k))
    (mul_nonneg (Nat.cast_nonneg _) hθ0) (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ1)
  have hTk : (∑ i ∈ Finset.range (k + 1), n i) ≤ ∑ i ∈ Finset.range N, n i :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)
  rw [Finset.sum_range_succ] at hTk
  have hLlen : ((L.length - 1 : ℕ) : ℝ) = ((∑ j ∈ Finset.range N, n j : ℕ) : ℝ) := by
    rw [hL, Nat.add_sub_cancel]
  have hT : ((∑ j ∈ Finset.range N, n j : ℕ) : ℝ) * (τs : ℝ) =
      ((∑ i ∈ Finset.range k, n i : ℕ) : ℝ) + n k * ((N : ℝ) * s - k) := by
    rw [hτ, stepTime_eval n hk hks hsk, Nat.cast_sum]
  have hidxL : (∑ i ∈ Finset.range k, n i) + m + 1 < L.length := by rw [hL]; omega
  have hseg := gridInterp_on_segment L ((∑ i ∈ Finset.range k, n i) + m) τs hidxL
    (by rw [hLlen, hT]; push_cast; linarith) (by rw [hLlen, hT]; push_cast; linarith)
  dsimp only at hseg
  have hv0 := hidx k (by omega) m (by omega)
  have hv1 := hidx k (by omega) (m + 1) hm
  rw [← Nat.add_assoc] at hv1
  have e0 : L[(∑ i ∈ Finset.range k, n i) + m]'(by omega) =
      d k + (d (k + 1) - d k) * m / n k :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hv0)
  have e1 : L[(∑ i ∈ Finset.range k, n i) + m + 1]'hidxL =
      d k + (d (k + 1) - d k) * ((m + 1 : ℕ) : ℝ) / n k :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hv1)
  have hlk : k + 1 < l.length := by rw [hl]; omega
  have hsegl := gridInterp_on_segment l k s hlk
    (by rw [hl, Nat.add_sub_cancel]; exact hks) (by rw [hl, Nat.add_sub_cancel]; exact hsk)
  dsimp only at hsegl
  have f0 : l[k]'(by omega) = d k :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hd k (by omega)))
  have f1 : l[k + 1]'hlk = d (k + 1) :=
    Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (hd (k + 1) (by omega)))
  rw [hseg, hsegl, e0, e1, f0, f1, hLlen, hT, hl, Nat.add_sub_cancel]
  have hnk0 : (n k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ### Time changes between coding functions -/

theorem exists_preimage_of_continuous {τ : unitInterval → unitInterval} (hτ : Continuous τ)
    (s s' : unitInterval) {r' : unitInterval} (hr' : r' ∈ Set.uIcc (τ s) (τ s')) :
    ∃ r ∈ Set.uIcc s s', τ r = r' := by
  let h : ℝ → ℝ := fun x => (τ (Set.projIcc 0 1 zero_le_one x) : ℝ)
  have hcont : Continuous h := continuous_subtype_val.comp (hτ.comp continuous_projIcc)
  have hs : h s = τ s := by simp [h, Set.projIcc_val]
  have hs' : h s' = τ s' := by simp [h, Set.projIcc_val]
  have hr'R : (r' : ℝ) ∈ Set.uIcc (h s) (h s') := by
    rw [hs, hs']
    rcases Set.mem_uIcc.mp hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h1, h2⟩)
  obtain ⟨x, hx, hxr⟩ := intermediate_value_uIcc hcont.continuousOn hr'R
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨s.2.1.trans h1, h2.trans s'.2.2⟩
    · exact ⟨s'.2.1.trans h1, h2.trans s.2.2⟩
  refine ⟨⟨x, hx01⟩, ?_, ?_⟩
  · rcases Set.mem_uIcc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.mpr (Or.inl ⟨h1, h2⟩)
    · exact Set.mem_uIcc.mpr (Or.inr ⟨h1, h2⟩)
  · apply Subtype.ext
    rw [← hxr]
    simp [h, Set.projIcc_of_mem _ hx01]

/-- A monotone continuous time change carrying `f` to `g` preserves coded distances. -/
theorem codingDist_comp_of_monotone (f g : C(unitInterval, ℝ)) {τ : unitInterval → unitInterval}
    (hmono : Monotone τ) (hcont : Continuous τ) (hfg : ∀ s, g (τ s) = f s)
    (s s' : unitInterval) :
    Coding.codingDist g (τ s) (τ s') = Coding.codingDist f s s' := by
  have hmin : Coding.intervalMin g (τ s) (τ s') = Coding.intervalMin f s s' := by
    apply le_antisymm
    · obtain ⟨r, hr, heq⟩ := Coding.exists_intervalMin f s s'
      rw [heq, ← hfg r]
      apply Coding.intervalMin_le
      rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Set.mem_uIcc.mpr (Or.inl ⟨hmono h1, hmono h2⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨hmono h1, hmono h2⟩)
    · apply Coding.le_intervalMin
      intro r' hr'
      obtain ⟨r, hr, rfl⟩ := exists_preimage_of_continuous hcont s s' hr'
      rw [hfg]
      exact Coding.intervalMin_le f s s' hr
  simp only [Coding.codingDist, hmin, hfg]

/-- A monotone continuous surjective time change carrying `f` to `g` induces an isometry of the
coded spaces, sending the projection of each time to the projection of its image. -/
theorem exists_isometryEquiv_of_timeChange (f g : C(unitInterval, ℝ))
    {τ : unitInterval → unitInterval} (hmono : Monotone τ) (hcont : Continuous τ)
    (hsurj : Function.Surjective τ) (hfg : ∀ s, g (τ s) = f s) :
    ∃ e : Coding.Space f ≃ᵢ Coding.Space g,
      ∀ s, e (Coding.projection f s) = Coding.projection g (τ s) := by
  let F : Coding.Space f → Coding.Space g :=
    SeparationQuotient.lift (fun x : Coding.Point f => Coding.projection g (τ x.time)) (by
      intro x y hxy
      apply dist_eq_zero.mp
      rw [Coding.dist_projection, codingDist_comp_of_monotone f g hmono hcont hfg]
      exact Metric.inseparable_iff.mp hxy)
  have hF : ∀ s, F (Coding.projection f s) = Coding.projection g (τ s) := fun _ => rfl
  have hiso : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨s, rfl⟩ := Coding.projection_surjective f x
    obtain ⟨s', rfl⟩ := Coding.projection_surjective f y
    rw [hF, hF, Coding.dist_projection, Coding.dist_projection,
      codingDist_comp_of_monotone f g hmono hcont hfg]
  have hsurjF : Function.Surjective F := by
    intro y
    obtain ⟨r', rfl⟩ := Coding.projection_surjective g y
    obtain ⟨r, rfl⟩ := hsurj r'
    exact ⟨Coding.projection f r, rfl⟩
  exact ⟨{ toEquiv := Equiv.ofBijective F ⟨hiso.injective, hsurjF⟩
           isometry_toFun := hiso }, hF⟩

/-! ### Contour visits of finite trees -/

/-- Every address visited by the contour is a vertex. -/
theorem visit_isVertex {t : BGW.PlaneTree} {k : ℕ} {a : List ℕ}
    (ha : t.vertexContour[k]? = some a) : t.IsVertex a := by
  obtain ⟨hk, hka⟩ := List.getElem?_eq_some_iff.mp ha
  exact (mem_vertexContour_iff t a).mp (hka ▸ List.getElem_mem hk)

/-- Addresses at graph distance one are a parent and one of its children. -/
theorem parent_child_of_graphDist_eq_one {u v : List ℕ} (h : graphDist u v = 1) :
    (∃ i, v = u ++ [i]) ∨ (∃ i, u = v ++ [i]) := by
  have hu := lca_prefix_left u v
  have hv := lca_prefix_right u v
  have hul := hu.length_le
  have hvl := hv.length_le
  unfold graphDist at h
  have key : ∀ {x y : List ℕ}, lca u v <+: x → lca u v <+: y →
      y.length = (lca u v).length → x.length = (lca u v).length + 1 →
      ∃ i, x = y ++ [i] := by
    intro x y hx hy hyl hxl
    have hyeq : lca u v = y := hy.eq_of_length hyl.symm
    obtain ⟨w, hw⟩ := hx
    rw [hyeq] at hw
    have hwl : w.length = 1 := by
      have := congrArg List.length hw
      simp only [List.length_append] at this
      omega
    cases w with
    | nil => simp only [List.length_nil] at hwl; omega
    | cons j w =>
      cases w with
      | nil => exact ⟨j, hw.symm⟩
      | cons _ _ => simp only [List.length_cons] at hwl; omega
  rcases Nat.lt_or_ge (lca u v).length u.length with hlt | hge
  · exact Or.inr (key hu hv (by omega) (by omega))
  · exact Or.inl (key hv hu (by omega) (by omega))

theorem unitInterval_eq_of_mul {c : ℝ} (hc : 0 < c) {x y : unitInterval}
    (h : c * (x : ℝ) = c * (y : ℝ)) : x = y :=
  Subtype.ext (mul_left_cancel₀ hc.ne' h)

theorem segment_time_mem {N k : ℕ} (hN : 1 ≤ N) (hk : k + 1 ≤ N) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : ((k : ℝ) + θ) / N ∈ Icc (0 : ℝ) 1 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hkR : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · exact div_nonneg (by linarith [hθ.1]) hNR.le
  · rw [div_le_one hNR]
    linarith [hθ.2]

theorem mem_inits_tail_ne_nil {u v : List ℕ} (hv : v ∈ u.inits.tail) : v ≠ [] := by
  cases u with
  | nil => simp at hv
  | cons a u =>
    rw [List.inits_cons, List.tail_cons] at hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    simp

/-- Every contour visit time of a plane tree projects to the embedding of the visited vertex. -/
theorem projection_contourTime_eq_vertexEmbedding (s : BGW.PlaneTree)
    (c : Fin s.contour.length) {a : List ℕ} (ha : s.vertexContour[c.val]? = some a)
    (hv : s.IsVertex a) :
    Coding.projection s.contourFunction (s.contourTime c) =
      FiniteTree.vertexEmbedding s ⟨a, hv⟩ := by
  have hu : s.vertices[s.vertices.idxOf a]? = some a :=
    List.getElem?_idxOf ((mem_vertices_iff s a).mpr hv)
  let b : Fin s.contour.length := ⟨2 * s.vertices.idxOf a - a.length,
    (List.getElem?_eq_some_iff.mp (getElem?_contour_first_visit hu)).1⟩
  have hb : s.vertexContour[b.val]? = some a := by
    obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
      (idxOf?_vertexContour_of_getElem?_vertices hu)
    exact List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩
  change _ = Coding.projection s.contourFunction (s.contourTime b)
  rw [Coding.projection_eq_iff, ContourCoding.codingDist_contourTime_of_vertices c b ha hb,
    graphDist_self, Nat.cast_zero]

/-- The first visit of a vertex is a contour visit of that vertex. -/
theorem vertexContour_vertexTimeIndex {t : BGW.PlaneTree} (u : t.Vertex) :
    t.vertexContour[2 * t.vertices.idxOf u.val - u.val.length]? = some u.val := by
  have hu : t.vertices[t.vertices.idxOf u.val]? = some u.val :=
    List.getElem?_idxOf ((mem_vertices_iff t u.val).mpr u.property)
  obtain ⟨hlt, haddr, _⟩ := List.idxOf?_eq_some_iff.mp
    (idxOf?_vertexContour_of_getElem?_vertices hu)
  exact List.getElem?_eq_some_iff.mpr ⟨hlt, haddr⟩

/-- The discrete contour function is the polygonal interpolation of the cast contour list. -/
theorem gridInterp_cast_contour (t : BGW.PlaneTree) :
    gridInterp (t.contour.map fun n : ℕ => (n : ℝ)) = t.contourFunction := by
  apply ContinuousMap.ext
  intro s
  simp only [gridInterp, PlaneTree.contourFunction, ContinuousMap.coe_mk, List.getElem_map]
  let e : Fin (List.map (fun n : ℕ => (n : ℝ)) t.contour).length ≃ Fin t.contour.length :=
    finCongr (List.length_map (fun n : ℕ => (n : ℝ)))
  apply Fintype.sum_equiv e
  intro i
  simp [e, List.length_map, Fin.cast]

end BGW.ContinuumTrees.WeightedEdgeSubdivisionAux
