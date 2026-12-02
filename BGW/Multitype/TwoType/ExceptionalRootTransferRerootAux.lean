/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCountAux

/-!
# First-white-corner rerooting

Rerooting at the first white corner and its explicit inverse preserve the two colour counts. The
transported offspring weights therefore have exactly the original black-root normalizer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Re-root a black-rooted tree at its first white corner. The resulting colour is white. With
first child `node us`, the old root with its remaining children is appended after `us`; a leaf is
unchanged. -/
def rerootFirstWhiteCorner (t : BGW.PlaneTree) : BGW.PlaneTree :=
  match t.children with
  | [] => t
  | first :: rest => .node (first.children ++ [.node rest])

/-- Inverse of first-white-corner rerooting on its white-rooted image. The last root child is the
old black root; all preceding root children are the children of the original first white child.
The empty-list convention is the black leaf and is outside the `N>0` image. -/
def unrerootFirstWhiteCorner (t : BGW.PlaneTree) : BGW.PlaneTree :=
  match t.children.reverse with
  | [] => .leaf
  | oldRoot :: revFirst => .node (.node revFirst.reverse :: oldRoot.children)

/-- Rerooting at the first white corner is inverted by `unrerootFirstWhiteCorner` on every plane
tree, including a leaf. -/
theorem unreroot_rerootFirstWhiteCorner (t : BGW.PlaneTree) :
    unrerootFirstWhiteCorner (rerootFirstWhiteCorner t) = t := by
  cases t with
  | node ts =>
      cases ts with
      | nil => simp [rerootFirstWhiteCorner, unrerootFirstWhiteCorner, BGW.PlaneTree.leaf]
      | cons first rest =>
          cases first with
          | node us =>
              simp [rerootFirstWhiteCorner, unrerootFirstWhiteCorner, List.reverse_append]

/-- Unrerooting is inverted by first-white-corner rerooting on every plane tree. -/
theorem reroot_unrerootFirstWhiteCorner (t : BGW.PlaneTree) :
    rerootFirstWhiteCorner (unrerootFirstWhiteCorner t) = t := by
  cases t with
  | node ts =>
      cases h : ts.reverse with
      | nil =>
          have hts : ts = [] := List.reverse_eq_nil_iff.mp h
          subst ts
          rfl
      | cons oldRoot revFirst =>
          have hts : ts = revFirst.reverse ++ [oldRoot] := by
            rw [← List.reverse_inj]
            simp [h]
          subst ts
          simp [unrerootFirstWhiteCorner, rerootFirstWhiteCorner]

/-- Exact root-degree transport: if the old black root has degree `a = rest.length + 1` and its
first white child has `k = first.children.length` black children, the new white root has degree
`k+1`, while the old black root, now the last child, has degree `a-1`. -/
theorem rerootFirstWhiteCorner_degrees (first : BGW.PlaneTree)
    (rest : List BGW.PlaneTree) :
    (rerootFirstWhiteCorner (.node (first :: rest))).rootDegree =
        first.children.length + 1 ∧
      ((rerootFirstWhiteCorner (.node (first :: rest))).children.getLast?.map
        BGW.PlaneTree.rootDegree) = some ((first :: rest).length - 1) := by
  simp [rerootFirstWhiteCorner, BGW.PlaneTree.rootDegree, List.getLast?_append]

private theorem children_ne_empty_of_odd_pos {N A : ℕ} (t : CountCell .even N A)
    (hA : 0 < A) : t.1.tree.children ≠ [] := by
  intro hc
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have hcount := t.2.2.2
  rw [← htroot] at hcount
  change (parityDegrees t.1.tree).2.length = A at hcount
  have hp : (parityDegrees t.1.tree).2.length = 0 := by
    rw [← BGW.PlaneTree.node_children t.1.tree, hc]
    simp
  omega

private theorem children_ne_empty_of_even_pos_oddRoot {N A : ℕ} (t : CountCell .odd N A)
    (hN : 0 < N) : t.1.tree.children ≠ [] := by
  intro hc
  have htroot : (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  have hcount := t.2.2.1
  rw [← htroot] at hcount
  change (parityDegrees t.1.tree).2.length = N at hcount
  have hp : (parityDegrees t.1.tree).2.length = 0 := by
    rw [← BGW.PlaneTree.node_children t.1.tree, hc]
    simp
  omega

private theorem children_unrerootFirstWhiteCorner_ne_empty (t : BGW.PlaneTree)
    (ht : t.children ≠ []) : (unrerootFirstWhiteCorner t).children ≠ [] := by
  cases t with
  | node ts =>
      cases h : ts.reverse with
      | nil =>
          have hnil : ts = [] := List.reverse_eq_nil_iff.mp h
          exact (ht (by simp [hnil])).elim
      | cons oldRoot revFirst =>
          simp only [unrerootFirstWhiteCorner, h, BGW.PlaneTree.children_node]
          exact List.cons_ne_nil _ _

private theorem count_even_rerootFirstWhiteCorner (t : BGW.PlaneTree)
    (ht : t.children ≠ []) :
    count ⟨rerootFirstWhiteCorner t, .odd⟩ .even = count ⟨t, .even⟩ .even := by
  cases t with
  | node ts =>
      cases ts with
      | nil => exact (ht rfl).elim
      | cons first rest =>
          rw [← BGW.PlaneTree.node_children first]
          simp only [rerootFirstWhiteCorner, BGW.PlaneTree.children_node, count,
            parityDegrees_node, List.length_cons, List.length_flatten, List.map_append,
            List.flatten_append, List.flatten_singleton, List.length_append,
            List.map_map, Function.comp_def, List.map_cons, List.sum_cons, List.map_nil]
          ring

private theorem count_odd_rerootFirstWhiteCorner (t : BGW.PlaneTree)
    (ht : t.children ≠ []) :
    count ⟨rerootFirstWhiteCorner t, .odd⟩ .odd = count ⟨t, .even⟩ .odd := by
  cases t with
  | node ts =>
      cases ts with
      | nil => exact (ht rfl).elim
      | cons first rest =>
          rw [← BGW.PlaneTree.node_children first]
          simp only [rerootFirstWhiteCorner, BGW.PlaneTree.children_node, count,
            parityDegrees_node, List.length_cons, List.length_flatten, List.map_append,
            List.flatten_append, List.flatten_singleton, List.length_append,
            List.map_map, Function.comp_def, List.map_cons, List.sum_cons, List.map_nil]
          ring

/-- Bypass the odd-depth vertices of a plane tree, preserving the order of even-depth grafts. -/
@[no_expose]
def reduceEvenDepth (t : BGW.PlaneTree) : BGW.PlaneTree :=
  (BGW.PlaneTree.fold (fun rs => (.node (rs.map Prod.snd).flatten, rs.map Prod.fst)) t).1

/-- Reroot at the first white corner and then bypass the black vertices. -/
def reducedWhiteSubtree (t : BGW.PlaneTree) : BGW.PlaneTree :=
  reduceEvenDepth (rerootFirstWhiteCorner t)

/-- Exact weight transported by inverse rerooting. This is used on white-rooted cells and retains
the original black-root weight, including the two modified root degrees. At `(N,A) = (0,1)` the
white leaf is sent to the fallback black leaf and receives weight `w .even 0`. -/
noncomputable def rerootedWhiteRootWeight (w : VertexType → ℕ → ℝ≥0)
    (t : TwoTypeTree) : ℝ≥0 :=
  twoTypeWeight w ⟨unrerootFirstWhiteCorner t.tree, .even⟩

/-- Total transported weight on a white-rooted `(N,A)` cell. -/
noncomputable def rerootedWhiteRootNormalizer (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) : ℝ≥0 :=
  ∑ t : CountCell .odd N A, rerootedWhiteRootWeight w t.1

/-- White-rooted weighted law with the exact rerooted degrees `(a,k) ↦ (a-1,k+1)`. -/
noncomputable def rerootedWhiteRootPMF (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rerootedWhiteRootNormalizer w N A) : PMF (CountCell .odd N A) :=
  BGW.Probability.weightedFinitePMFNNReal _ h

/-- Atom formula for the exactly reweighted white-rooted law. -/
theorem rerootedWhiteRootPMF_apply (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rerootedWhiteRootNormalizer w N A) (t : CountCell .odd N A) :
    rerootedWhiteRootPMF w N A h t =
      (rerootedWhiteRootWeight w t.1 : ℝ≥0∞) /
        (rerootedWhiteRootNormalizer w N A : ℝ≥0∞) := by
  unfold rerootedWhiteRootPMF BGW.Probability.weightedFinitePMFNNReal rerootedWhiteRootNormalizer
  rw [BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

/-- Exact transport of the original ordinary weight under rerooting. -/
theorem rerootedWhiteRootWeight_reroot (w : VertexType → ℕ → ℝ≥0) {N A : ℕ}
    (t : CountCell .even N A) :
    rerootedWhiteRootWeight w ⟨rerootFirstWhiteCorner t.1.tree, .odd⟩ =
      twoTypeWeight w t.1 := by
  rcases t with ⟨⟨tree, root⟩, hr, hN, hA⟩
  cases root with
  | odd => contradiction
  | even => simp [rerootedWhiteRootWeight, unreroot_rerootFirstWhiteCorner]

/-- On strictly positive colour totals, the transported white-root normalizer equals the
original black-root normalizer. -/
theorem rerootedWhiteRootNormalizer_eq (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) :
    rerootedWhiteRootNormalizer w N A = countNormalizer w .even N A := by
  cases N with
  | zero => omega
  | succ N =>
    cases A with
    | zero => omega
    | succ A =>
      classical
      let e : CountCell .even (N + 1) (A + 1) ≃
          CountCell .odd (N + 1) (A + 1) :=
        { toFun := fun t => ⟨⟨rerootFirstWhiteCorner t.1.tree, .odd⟩, rfl,
            (count_even_rerootFirstWhiteCorner t.1.tree
              (children_ne_empty_of_odd_pos t (Nat.succ_pos A))).trans (by
              have he : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
                TwoTypeTree.ext rfl t.2.1.symm
              rw [he]
              exact t.2.2.1),
            (count_odd_rerootFirstWhiteCorner t.1.tree
              (children_ne_empty_of_odd_pos t (Nat.succ_pos A))).trans (by
              have he : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
                TwoTypeTree.ext rfl t.2.1.symm
              rw [he]
              exact t.2.2.2)⟩
          invFun := fun t => ⟨⟨unrerootFirstWhiteCorner t.1.tree, .even⟩, rfl, by
              rw [← count_even_rerootFirstWhiteCorner (unrerootFirstWhiteCorner t.1.tree)
              (children_unrerootFirstWhiteCorner_ne_empty t.1.tree
                (children_ne_empty_of_even_pos_oddRoot t (Nat.succ_pos N))),
                reroot_unrerootFirstWhiteCorner,
              show (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 from
                TwoTypeTree.ext rfl t.2.1.symm]
              exact t.2.2.1, by
              rw [← count_odd_rerootFirstWhiteCorner (unrerootFirstWhiteCorner t.1.tree)
              (children_unrerootFirstWhiteCorner_ne_empty t.1.tree
                (children_ne_empty_of_even_pos_oddRoot t (Nat.succ_pos N))),
                reroot_unrerootFirstWhiteCorner,
              show (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 from
                TwoTypeTree.ext rfl t.2.1.symm]
              exact t.2.2.2⟩
          left_inv := by
            intro t
            apply Subtype.ext
            apply TwoTypeTree.ext
            · exact unreroot_rerootFirstWhiteCorner t.1.tree
            · change VertexType.even = (t.1).rootType
              exact t.2.1.symm
          right_inv := by
            intro t
            apply Subtype.ext
            apply TwoTypeTree.ext
            · exact reroot_unrerootFirstWhiteCorner t.1.tree
            · change VertexType.odd = (t.1).rootType
              exact t.2.1.symm
        }
      unfold rerootedWhiteRootNormalizer countNormalizer
      rw [← Equiv.sum_comp e
        (fun t : CountCell .odd (N + 1) (A + 1) => rerootedWhiteRootWeight w t.1)]
      apply Finset.sum_congr rfl
      intro t ht
      exact rerootedWhiteRootWeight_reroot w t

/-- Positivity of the exactly transported white-root normalizer. -/
theorem rerootedWhiteRootNormalizer_pos (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) (h : 0 < countNormalizer w .even N A) :
    0 < rerootedWhiteRootNormalizer w N A := by
  rw [rerootedWhiteRootNormalizer_eq w N A hN hA]
  exact h

/-- Uniform domination criterion between the exactly reweighted white-root law and the ordinary
white-root count law. The cross-multiplied bound is uniform in the cell, so
[FerayKortchemski2018] rows need only
control the displayed weight and normalizer ratios. -/
theorem rerootedWhiteRootPMF_le_countPMF (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (C : ℝ≥0∞) (hr : 0 < rerootedWhiteRootNormalizer w N A)
    (ho : 0 < countNormalizer w .odd N A)
    (hbound : ∀ t : CountCell .odd N A,
      (rerootedWhiteRootWeight w t.1 : ℝ≥0∞) * (countNormalizer w .odd N A : ℝ≥0∞) ≤
        C * (twoTypeWeight w t.1 : ℝ≥0∞) * (rerootedWhiteRootNormalizer w N A : ℝ≥0∞)) :
    ∀ t, rerootedWhiteRootPMF w N A hr t ≤ C * countPMF w .odd N A ho t := by
  classical
  intro t
  rw [rerootedWhiteRootPMF_apply, countPMF_apply]
  apply (ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.coe_ne_zero.mpr hr.ne'))
    (Or.inl ENNReal.coe_ne_top)).2
  calc
    (rerootedWhiteRootWeight w t.1 : ℝ≥0∞) =
        (rerootedWhiteRootWeight w t.1 : ℝ≥0∞) *
          (countNormalizer w .odd N A : ℝ≥0∞) /
            (countNormalizer w .odd N A : ℝ≥0∞) := by
      rw [ENNReal.mul_div_cancel_right (ENNReal.coe_ne_zero.mpr ho.ne') ENNReal.coe_ne_top]
    _ ≤ (C * (twoTypeWeight w t.1 : ℝ≥0∞) *
          (rerootedWhiteRootNormalizer w N A : ℝ≥0∞)) /
            (countNormalizer w .odd N A : ℝ≥0∞) := by
      exact ENNReal.div_le_div_right (hbound t) _
    _ = (C * ((twoTypeWeight w t.1 : ℝ≥0∞) /
          (countNormalizer w .odd N A : ℝ≥0∞))) *
          (rerootedWhiteRootNormalizer w N A : ℝ≥0∞) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl

/-- First-white-corner rerooting sends an even-rooted count cell to the odd-rooted cell with
the same two colour totals. -/
private theorem count_rerootFirstWhiteCorner {N A : ℕ} (t : CountCell .even N A) (hA : 0 < A) :
    count ⟨rerootFirstWhiteCorner t.1.tree, .odd⟩ .even = N ∧
      count ⟨rerootFirstWhiteCorner t.1.tree, .odd⟩ .odd = A := by
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  constructor
  · rw [count_even_rerootFirstWhiteCorner t.1.tree (children_ne_empty_of_odd_pos t hA),
      htroot]
    exact t.2.2.1
  · rw [count_odd_rerootFirstWhiteCorner t.1.tree (children_ne_empty_of_odd_pos t hA),
      htroot]
    exact t.2.2.2

/-- The inverse rerooting sends an odd-rooted count cell to the even-rooted cell with the same
two colour totals. -/
private theorem count_unrerootFirstWhiteCorner {N A : ℕ} (t : CountCell .odd N A) (hN : 0 < N) :
    count ⟨unrerootFirstWhiteCorner t.1.tree, .even⟩ .even = N ∧
      count ⟨unrerootFirstWhiteCorner t.1.tree, .even⟩ .odd = A := by
  have hc := children_unrerootFirstWhiteCorner_ne_empty t.1.tree
    (children_ne_empty_of_even_pos_oddRoot t hN)
  have htroot : (⟨t.1.tree, .odd⟩ : TwoTypeTree) = t.1 :=
    TwoTypeTree.ext rfl t.2.1.symm
  constructor
  · rw [← count_even_rerootFirstWhiteCorner (unrerootFirstWhiteCorner t.1.tree) hc,
      reroot_unrerootFirstWhiteCorner, htroot]
    exact t.2.2.1
  · rw [← count_odd_rerootFirstWhiteCorner (unrerootFirstWhiteCorner t.1.tree) hc,
      reroot_unrerootFirstWhiteCorner, htroot]
    exact t.2.2.2

private theorem reduceEvenDepth_fold_snd (t : BGW.PlaneTree) :
    (BGW.PlaneTree.fold
      (fun rs => (.node (rs.map Prod.snd).flatten, rs.map Prod.fst)) t).2 =
      t.children.map reduceEvenDepth := by
  induction t with
  | node ts ih =>
      rw [BGW.PlaneTree.fold_node]
      simp only [BGW.PlaneTree.children_node, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro s hs
      rfl

/-- The children of the reduced tree are the reduced grandchildren of the original root. -/
private theorem reduceEvenDepth_children (ts : List BGW.PlaneTree) :
    (reduceEvenDepth (.node ts)).children =
      (ts.map fun s => s.children.map reduceEvenDepth).flatten := by
  simp only [reduceEvenDepth, BGW.PlaneTree.fold_node, BGW.PlaneTree.children_node,
    List.map_map, Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro s hs
  exact reduceEvenDepth_fold_snd s

private theorem succBound_algebra (re ro C a0 a1 b0 b1 X : ℝ≥0)
    (ha : re * a0 ≤ a1 ∧ a1 ≤ C * re * a0) (hb : ro * b0 ≤ b1 ∧ b1 ≤ C * ro * b0) :
    ro * (a1 * b0 * X) ≤ C * re * (b1 * a0 * X) ∧
      re * (b1 * a0 * X) ≤ C * ro * (a1 * b0 * X) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  constructor
  · calc ro * (a1 * b0 * X) ≤ ro * (C * re * a0 * b0 * X) := by gcongr
      _ = C * re * a0 * X * (ro * b0) := by ring
      _ ≤ C * re * a0 * X * b1 := by gcongr
      _ = C * re * (b1 * a0 * X) := by ring
  · calc re * (b1 * a0 * X) ≤ re * (C * ro * b0 * a0 * X) := by gcongr
      _ = C * ro * b0 * X * (re * a0) := by ring
      _ ≤ C * ro * b0 * X * a1 := by gcongr
      _ = C * ro * (a1 * b0 * X) := by ring

private theorem twoTypeWeight_rerootPair (w : VertexType → ℕ → ℝ≥0)
    (us oc : List BGW.PlaneTree) :
    twoTypeWeight w ⟨.node (us ++ [.node oc]), .odd⟩ =
        w .odd (us.length + 1) * w .even oc.length *
          ((us.map fun u => (parityWeights (w .even) (w .odd) u).1).prod *
            (oc.map fun c => (parityWeights (w .even) (w .odd) c).2).prod) ∧
      rerootedWhiteRootWeight w ⟨.node (us ++ [.node oc]), .odd⟩ =
        w .even (oc.length + 1) * w .odd us.length *
          ((us.map fun u => (parityWeights (w .even) (w .odd) u).1).prod *
            (oc.map fun c => (parityWeights (w .even) (w .odd) c).2).prod) := by
  constructor
  · simp only [twoTypeWeight, parityWeights_odd_node, parityWeights_even_node,
      List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, List.length_append, List.length_singleton]
    ring
  · simp only [rerootedWhiteRootWeight, unrerootFirstWhiteCorner, BGW.PlaneTree.children_node,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.reverse_reverse, twoTypeWeight, parityWeights_even_node,
      parityWeights_odd_node, List.map_cons, List.prod_cons, List.length_cons]
    ring

/-- Bounds on successive offspring weights yield domination after normalization. For
[FerayKortchemski2018] the
successive kernel ratio `(1 + 1/(k+1))^k` is in `[1,e]`, so take `C=e` and the two tilt
parameters as `r`. They cancel in the normalized comparison. -/
theorem rerootedWhiteRootPMF_le_countPMF_of_succ_bounds
    (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) (C : ℝ≥0) (r : VertexType → ℝ≥0)
    (hr : 0 < rerootedWhiteRootNormalizer w N A)
    (ho : 0 < countNormalizer w .odd N A) (hN : 0 < N)
    (hrpos : ∀ c, 0 < r c)
    (hsucc : ∀ c k, r c * w c k ≤ w c (k + 1) ∧ w c (k + 1) ≤ C * r c * w c k) :
    ∀ t, rerootedWhiteRootPMF w N A hr t ≤ (C : ℝ≥0∞) ^ 2 * countPMF w .odd N A ho t := by
  have hpt : ∀ t : CountCell .odd N A,
      r .odd * rerootedWhiteRootWeight w t.1 ≤ C * r .even * twoTypeWeight w t.1 ∧
        r .even * twoTypeWeight w t.1 ≤ C * r .odd * rerootedWhiteRootWeight w t.1 := by
    intro t
    have hc := children_ne_empty_of_even_pos_oddRoot t hN
    have ht1 : t.1 = ⟨t.1.tree, .odd⟩ := TwoTypeTree.ext rfl t.2.1
    rw [ht1]
    generalize t.1.tree = tree at hc ⊢
    cases tree with
    | node cs =>
      rw [BGW.PlaneTree.children_node] at hc
      rw [← List.dropLast_concat_getLast hc]
      generalize cs.dropLast = us
      generalize cs.getLast hc = old
      cases old with
      | node oc =>
        obtain ⟨hw1, hw2⟩ := twoTypeWeight_rerootPair w us oc
        rw [hw1, hw2]
        exact succBound_algebra (r .even) (r .odd) C _ _ _ _ _ (hsucc .even oc.length)
          (hsucc .odd us.length)
  have hsumle : r .even * countNormalizer w .odd N A ≤
      C * r .odd * rerootedWhiteRootNormalizer w N A := by
    unfold countNormalizer rerootedWhiteRootNormalizer
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => (hpt t).2
  apply rerootedWhiteRootPMF_le_countPMF w N A ((C : ℝ≥0∞) ^ 2) hr ho
  intro t
  have h1 := (hpt t).1
  have hnn : rerootedWhiteRootWeight w t.1 * countNormalizer w .odd N A ≤
      C ^ 2 * twoTypeWeight w t.1 * rerootedWhiteRootNormalizer w N A := by
    have hpos : 0 < r .odd * r .even := mul_pos (hrpos _) (hrpos _)
    refine le_of_mul_le_mul_left ?_ hpos
    calc r .odd * r .even * (rerootedWhiteRootWeight w t.1 * countNormalizer w .odd N A)
        = (r .odd * rerootedWhiteRootWeight w t.1) *
            (r .even * countNormalizer w .odd N A) := by ring
      _ ≤ (C * r .even * twoTypeWeight w t.1) *
            (C * r .odd * rerootedWhiteRootNormalizer w N A) := by gcongr
      _ = r .odd * r .even *
            (C ^ 2 * twoTypeWeight w t.1 * rerootedWhiteRootNormalizer w N A) := by ring
  exact_mod_cast hnn

end BGW.Multitype.TwoType
