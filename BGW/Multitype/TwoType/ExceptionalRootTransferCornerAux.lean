/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferJ1Aux
public import BGW.Multitype.TwoType.ExceptionalRootTransferReducedAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferJ1Aux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

/-!
# Corner comparison with the dominant graft

After the first visit to a vertex inside the subtree of the `i`-th root child, the contour
returns to the root once at the end of each of the last `n - i` child blocks, and the remaining
visits to proper ancestors are those of the child's own contour with the depth parity exchanged.
For a black vertex inside a graft the black right-corner count is therefore the root term plus
the count inside the graft. The count inside any graft is at most its number of white vertices.
Comparing maxima, the black right-corner maximum exceeds that of the dominant graft by at most the
number of white root children plus the non-dominant white count.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-! ### Filtered contour visits -/

/-- Contour visits after the first visit to `v`, at addresses of depth parity `p` that are
proper prefixes of `v`. -/
private def visitsAfter (l : List (List ℕ)) (v : List ℕ) (p : ℕ) : ℕ :=
  ((l.drop (l.idxOf v + 1)).filter fun u =>
    decide (u.length % 2 = p ∧ u.length < v.length ∧ u <+: v)).length

private theorem length_filter_range_getD {α : Type*} (Q : α → Prop) [DecidablePred Q] (d : α) :
    ∀ l : List α, ((List.range l.length).filter fun r => decide (Q (l.getD r d))).length =
      (l.filter fun u => decide (Q u)).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_range_getD Q d l
    have hmap : ((List.range l.length).map Nat.succ).filter
        (fun r => decide (Q ((a :: l).getD r d))) =
        ((List.range l.length).filter fun r => decide (Q (l.getD r d))).map Nat.succ := by
      rw [List.filter_map]
      apply congrArg (List.map Nat.succ)
      apply List.filter_congr
      intro r _
      simp
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hmap, List.filter_cons]
    by_cases hQ : Q a <;>
      simp only [List.getD_cons_zero, hQ, decide_true, decide_false, ↓reduceIte,
        Bool.false_eq_true, List.length_cons, List.length_map, ih]

private theorem length_filter_range_after {α : Type*} (Q : α → Prop) [DecidablePred Q]
    (d : α) : ∀ (l : List α) (k : ℕ), ((List.range l.length).filter fun r =>
      decide (k < r ∧ Q (l.getD r d))).length =
      ((l.drop (k + 1)).filter fun u => decide (Q u)).length
  | [], _ => rfl
  | a :: l, k => by
    have hmap : ((List.range l.length).map Nat.succ).filter
        (fun r => decide (k < r ∧ Q ((a :: l).getD r d))) =
        ((List.range l.length).filter fun r =>
          decide (k < r + 1 ∧ Q (l.getD r d))).map Nat.succ := by
      rw [List.filter_map]
      apply congrArg (List.map Nat.succ)
      apply List.filter_congr
      intro r _
      simp
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, hmap]
    simp only [Nat.not_lt_zero, false_and, decide_false, Bool.false_eq_true, ite_false,
      List.length_map]
    cases k with
    | zero =>
      have h0 : ∀ r : ℕ, (0 < r + 1 ∧ Q (l.getD r d)) ↔ Q (l.getD r d) := fun r =>
        ⟨fun h => h.2, fun h => ⟨Nat.succ_pos r, h⟩⟩
      simp only [h0, zero_add, List.drop_succ_cons, List.drop_zero]
      exact length_filter_range_getD Q d l
    | succ k =>
      have h0 : ∀ r : ℕ, (k + 1 < r + 1 ∧ Q (l.getD r d)) ↔ (k < r ∧ Q (l.getD r d)) :=
        fun r => ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      simp only [h0, List.drop_succ_cons]
      exact length_filter_range_after Q d l k

private theorem blackCornersRightOf_eq (t : BGW.PlaneTree) (v : List ℕ) :
    blackCornersRightOf t v = visitsAfter t.vertexContour v 0 := by
  unfold blackCornersRightOf visitsAfter
  exact length_filter_range_after
    (fun u : List ℕ => u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v) [] _ _

private theorem visitsAfter_nil (l : List (List ℕ)) (p : ℕ) : visitsAfter l [] p = 0 := by
  unfold visitsAfter
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro u _
  simp

private theorem cn_idxOf_map_cons (cs : List (List ℕ)) (j : ℕ) (u : List ℕ) :
    (cs.map (List.cons j)).idxOf (j :: u) = cs.idxOf u := by
  induction cs with
  | nil => rfl
  | cons v cs ih => simp [List.idxOf_cons, ih]

private theorem drop_idxOf_append_of_notMem {l₁ l₂ : List (List ℕ)} {v : List ℕ}
    (h : v ∉ l₁) :
    (l₁ ++ l₂).drop ((l₁ ++ l₂).idxOf v + 1) = l₂.drop (l₂.idxOf v + 1) := by
  rw [List.idxOf_append_of_notMem h, List.drop_append, List.drop_eq_nil_of_le (by omega),
    List.nil_append]
  congr 1
  omega

private theorem drop_idxOf_append_of_mem {l₁ l₂ : List (List ℕ)} {v : List ℕ}
    (h : v ∈ l₁) :
    (l₁ ++ l₂).drop ((l₁ ++ l₂).idxOf v + 1) = l₁.drop (l₁.idxOf v + 1) ++ l₂ := by
  rw [List.idxOf_append_of_mem h,
    List.drop_append_of_le_length (List.idxOf_lt_length_of_mem h)]

private theorem filter_map_cons_length (D : List (List ℕ)) (i : ℕ) (v' : List ℕ) (p : ℕ)
    (hp : p < 2) :
    ((D.map (List.cons i)).filter fun u =>
        decide (u.length % 2 = p ∧ u.length < (i :: v').length ∧ u <+: i :: v')).length =
      (D.filter fun u =>
        decide (u.length % 2 = (p + 1) % 2 ∧ u.length < v'.length ∧ u <+: v')).length := by
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro u _
  simp only [Function.comp_apply, List.length_cons, List.cons_prefix_cons, true_and,
    decide_eq_decide]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, by omega, h3⟩

private theorem filter_blocks_other (i : ℕ) (v' : List ℕ) (p : ℕ) (L : List BGW.PlaneTree) :
    ∀ g : ℕ → ℕ, (∀ k, g k ≠ i) →
      (((L.mapIdx fun k c => c.vertexContour.map (List.cons (g k)) ++ [[]]).flatten).filter
        fun u => decide (u.length % 2 = p ∧
          u.length < (i :: v').length ∧ u <+: i :: v')).length =
        L.length * (if p = 0 then 1 else 0) := by
  induction L with
  | nil => intro g hg; simp
  | cons c L ih =>
    intro g hg
    have h1 : ((c.vertexContour.map (List.cons (g 0))).filter fun u =>
        decide (u.length % 2 = p ∧ u.length < (i :: v').length ∧ u <+: i :: v')) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨u', -, rfl⟩ := List.mem_map.mp hu
      simp [hg 0]
    have h2 := ih (fun k => g (k + 1)) (fun k => hg (k + 1))
    simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.length_append, h1,
      List.length_nil, zero_add] at h2 ⊢
    rw [h2]
    by_cases hp : p = 0
    · simp [hp, Nat.add_comm]
    · have hp' : ¬0 = p := fun h => hp h.symm
      simp [hp, hp']

private theorem not_mem_prefix_blocks (ts : List BGW.PlaneTree) (i : ℕ) (v' : List ℕ) :
    i :: v' ∉ [] :: ((ts.take i).mapIdx fun k c =>
      c.vertexContour.map (List.cons k) ++ [[]]).flatten := by
  intro hmem
  rcases List.mem_cons.mp hmem with h | h
  · exact List.cons_ne_nil _ _ h
  · obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hl
    rw [List.length_take] at hk
    rcases List.mem_append.mp hvl with h' | h'
    · obtain ⟨u, -, hu⟩ := List.mem_map.mp h'
      have := (List.cons.inj hu).1
      omega
    · simp at h'

/-- The visit count recursion at the root. -/
private theorem visitsAfter_node (ts : List BGW.PlaneTree) (i : ℕ) (hi : i < ts.length)
    (v' : List ℕ) (hv : v' ∈ ts[i].vertexContour) (p : ℕ) (hp : p < 2) :
    visitsAfter (BGW.PlaneTree.node ts).vertexContour (i :: v') p =
      visitsAfter ts[i].vertexContour v' ((p + 1) % 2) +
        (if p = 0 then ts.length - i else 0) := by
  have hsplit : ts = ts.take i ++ ts[i] :: ts.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hcont : (BGW.PlaneTree.node ts).vertexContour =
      ([] :: ((ts.take i).mapIdx fun k c => c.vertexContour.map (List.cons k) ++ [[]]).flatten)
        ++ (ts[i].vertexContour.map (List.cons i) ++
          ([[]] ++ ((ts.drop (i + 1)).mapIdx fun k c =>
            c.vertexContour.map (List.cons (k + 1 + i)) ++ [[]]).flatten)) := by
    rw [BGW.PlaneTree.vertexContour_node]
    conv_lhs => rw [hsplit]
    rw [List.mapIdx_append, List.mapIdx_cons, List.flatten_append, List.flatten_cons]
    simp only [List.length_take, Nat.min_eq_left hi.le, zero_add, List.cons_append,
      List.append_assoc]
  have hvi : i :: v' ∈ ts[i].vertexContour.map (List.cons i) := List.mem_map_of_mem hv
  unfold visitsAfter
  rw [hcont, drop_idxOf_append_of_notMem (not_mem_prefix_blocks ts i v'),
    drop_idxOf_append_of_mem hvi, cn_idxOf_map_cons, ← List.map_drop, List.filter_append,
    List.length_append, filter_map_cons_length _ _ _ _ hp, List.filter_append,
    List.length_append,
    filter_blocks_other i v' p _ (fun k => k + 1 + i) (fun k => by omega), List.length_drop]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [ite_true]
    have : ([[]].filter fun u : List ℕ => decide (u.length % 2 = 0 ∧
        u.length < (i :: v').length ∧ u <+: i :: v')).length = 1 := by simp
    rw [this]
    omega
  · have : ([[]].filter fun u : List ℕ => decide (u.length % 2 = p ∧
        u.length < (i :: v').length ∧ u <+: i :: v')).length = 0 := by
      simp only [List.filter_cons, List.filter_nil, List.length_nil, List.length_cons]
      split_ifs with h
      · simp at h
        omega
      · rfl
    rw [this, ite_eq_right hp0]
    simp [hp0]

private theorem visitsAfter_cons (t : BGW.PlaneTree) (i : ℕ) (hi : i < t.children.length)
    (v' : List ℕ) (hv : v' ∈ t.children[i].vertexContour) (p : ℕ) (hp : p < 2) :
    visitsAfter t.vertexContour (i :: v') p =
      visitsAfter t.children[i].vertexContour v' ((p + 1) % 2) +
        (if p = 0 then t.children.length - i else 0) := by
  have h := visitsAfter_node t.children i hi v' hv p hp
  rw [BGW.PlaneTree.node_children] at h
  exact h

private theorem mem_vertexContour_cons {t : BGW.PlaneTree} {i : ℕ} {v' : List ℕ}
    (h : i :: v' ∈ t.vertexContour) :
    ∃ hi : i < t.children.length, v' ∈ t.children[i].vertexContour := by
  rw [BGW.PlaneTree.mem_vertexContour_iff] at h
  obtain ⟨s, hs⟩ := h
  rw [BGW.PlaneTree.fringe?_cons] at hs
  by_cases hi : i < t.children.length
  · refine ⟨hi, (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ⟨s, ?_⟩⟩
    simp [hi] at hs
    exact hs
  · simp [hi] at hs

private theorem sum_ge_of_one_le (f : BGW.PlaneTree → ℕ) :
    ∀ (ts : List BGW.PlaneTree), (∀ t ∈ ts, 1 ≤ f t) → ∀ i (hi : i < ts.length),
      f ts[i] + (ts.length - 1) ≤ (ts.map f).sum
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: ts, hf, i, hi => by
    have hts : ts.length ≤ (ts.map f).sum := by
      have := List.length_le_sum_of_one_le (ts.map f) (fun a ha => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
        exact hf s (List.mem_cons_of_mem _ hs))
      simpa using this
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.length_cons, List.map_cons, List.sum_cons]
      omega
    | succ i =>
      have := sum_ge_of_one_le f ts (fun s hs => hf s (List.mem_cons_of_mem _ hs)) i
        (by simpa using hi)
      have h1 := hf t List.mem_cons_self
      simp only [List.getElem_cons_succ, List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem one_le_parityDegrees_fst (t : BGW.PlaneTree) :
    1 ≤ (parityDegrees t).1.length := by
  rw [parityDegrees_fst_eq_cons]
  simp

/-- Visit counts are bounded by the number of vertices of the opposite parity. -/
private theorem visitsAfter_le (t : BGW.PlaneTree) :
    ∀ v ∈ t.vertexContour, visitsAfter t.vertexContour v 0 ≤ (parityDegrees t).2.length ∧
      visitsAfter t.vertexContour v 1 + 1 ≤ (parityDegrees t).1.length := by
  induction t with
  | node ts ih =>
    intro v hv
    cases v with
    | nil =>
      rw [visitsAfter_nil, visitsAfter_nil]
      exact ⟨Nat.zero_le _, by simp⟩
    | cons i v' =>
      obtain ⟨hi, hv'⟩ := mem_vertexContour_cons hv
      simp only [BGW.PlaneTree.children_node] at hi hv'
      have h0 := visitsAfter_node ts i hi v' hv' 0 (by decide)
      have h1 := visitsAfter_node ts i hi v' hv' 1 (by decide)
      simp only [ite_true, one_ne_zero, ite_false, add_zero, Nat.zero_add, Nat.one_mod,
        Nat.mod_self] at h0 h1
      obtain ⟨hb0, hb1⟩ := ih ts[i] (List.getElem_mem hi) v' hv'
      have hs2 : (parityDegrees ts[i]).2.length ≤
          (ts.map fun s => (parityDegrees s).2.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
      have hs1 := sum_ge_of_one_le (fun s => (parityDegrees s).1.length) ts
        (fun s _ => one_le_parityDegrees_fst s) i hi
      rw [h0, h1]
      simp only [parityDegrees_node, List.length_cons, List.length_flatten, List.map_map,
        Function.comp_def]
      constructor <;> omega

/-! ### Black vertices below the root -/

private theorem mem_evenDepth_iff (t : BGW.PlaneTree) (v : List ℕ) :
    v ∈ evenDepthAddresses t ↔ t.IsVertex v ∧ v.length % 2 = 0 := by
  rw [evenDepthAddresses, List.mem_filter, BGW.PlaneTree.mem_vertices_iff, decide_eq_true_iff]

private theorem isVertex_cons_iff (t : BGW.PlaneTree) (i : ℕ) (v' : List ℕ) :
    t.IsVertex (i :: v') ↔ ∃ hi : i < t.children.length, t.children[i].IsVertex v' := by
  constructor
  · rintro ⟨s, hs⟩
    rw [BGW.PlaneTree.fringe?_cons] at hs
    by_cases hi : i < t.children.length
    · exact ⟨hi, s, by simpa [hi] using hs⟩
    · simp [hi] at hs
  · rintro ⟨hi, s, hs⟩
    exact ⟨s, by rw [BGW.PlaneTree.fringe?_cons]; simp [hi, hs]⟩

private theorem mem_evenDepth_graft {t : BGW.PlaneTree} {i j : ℕ} {w : List ℕ}
    (hi : i < t.children.length) (hj : j < t.children[i].children.length)
    (hw : w ∈ evenDepthAddresses t.children[i].children[j]) :
    i :: j :: w ∈ evenDepthAddresses t := by
  rw [mem_evenDepth_iff] at hw ⊢
  refine ⟨(isVertex_cons_iff _ _ _).mpr
    ⟨hi, (isVertex_cons_iff _ _ _).mpr ⟨hj, hw.1⟩⟩, ?_⟩
  simp only [List.length_cons]
  omega

private theorem evenDepth_cases {t : BGW.PlaneTree} {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) :
    v = [] ∨ ∃ i j w, v = i :: j :: w ∧ ∃ (hi : i < t.children.length)
      (hj : j < t.children[i].children.length),
      w ∈ evenDepthAddresses t.children[i].children[j] := by
  rw [mem_evenDepth_iff] at hv
  obtain ⟨hvert, hpar⟩ := hv
  rcases v with _ | ⟨i, _ | ⟨j, w⟩⟩
  · exact Or.inl rfl
  · simp at hpar
  · right
    obtain ⟨hi, hv1⟩ := (isVertex_cons_iff _ _ _).mp hvert
    obtain ⟨hj, hv2⟩ := (isVertex_cons_iff _ _ _).mp hv1
    refine ⟨i, j, w, rfl, hi, hj, (mem_evenDepth_iff _ _).mpr ⟨hv2, ?_⟩⟩
    simp only [List.length_cons] at hpar
    omega

/-- Black right corners of a vertex inside a graft: root returns plus the graft's own corners. -/
private theorem blackCornersRightOf_graft {t : BGW.PlaneTree} {i j : ℕ} {w : List ℕ}
    (hi : i < t.children.length) (hj : j < t.children[i].children.length)
    (hw : w ∈ evenDepthAddresses t.children[i].children[j]) :
    blackCornersRightOf t (i :: j :: w) =
      blackCornersRightOf t.children[i].children[j] w + (t.children.length - i) := by
  have hwv : w ∈ t.children[i].children[j].vertexContour :=
    (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr ((mem_evenDepth_iff _ _).mp hw).1
  have hjv : j :: w ∈ t.children[i].vertexContour :=
    (BGW.PlaneTree.mem_vertexContour_iff _ _).mpr
      ((isVertex_cons_iff _ _ _).mpr ⟨hj, (BGW.PlaneTree.mem_vertexContour_iff _ _).mp hwv⟩)
  rw [blackCornersRightOf_eq, blackCornersRightOf_eq, visitsAfter_cons t i hi _ hjv 0 (by decide),
    visitsAfter_cons _ j hj _ hwv 1 (by decide)]
  simp

private theorem blackCornersRightOf_le (g : BGW.PlaneTree) {w : List ℕ}
    (hw : w ∈ evenDepthAddresses g) :
    blackCornersRightOf g w ≤ count ⟨g, .even⟩ .odd := by
  rw [blackCornersRightOf_eq, count_mk_even_odd]
  exact (visitsAfter_le g w ((BGW.PlaneTree.mem_vertexContour_iff _ _).mpr
    ((mem_evenDepth_iff _ _).mp hw).1)).1

private theorem blackCornersRightOf_root (t : BGW.PlaneTree) : blackCornersRightOf t [] = 0 := by
  rw [blackCornersRightOf_eq, visitsAfter_nil]

/-! ### Maxima -/

private theorem countCellMax_le {N A : ℕ} (t : CountCell .even N A) (X : ℕ)
    (h : ∀ v ∈ evenDepthAddresses t.1.tree, blackCornersRightOf t.1.tree v ≤ X) :
    countCellBlackRightCornerMax t ≤ X := by
  apply Finset.sup_le
  intro i _
  exact h _ (List.get_mem _ _)

private theorem le_countCellMax {N A : ℕ} (t : CountCell .even N A) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t.1.tree) :
    blackCornersRightOf t.1.tree v ≤ countCellBlackRightCornerMax t := by
  obtain ⟨k, hk⟩ := List.get_of_mem hv
  have h := Finset.le_sup (f := countCellBlackCorner t) (Finset.mem_univ
    (Fin.cast (length_evenDepthAddresses t) k))
  refine le_of_eq_of_le ?_ h
  rw [← hk]
  rfl

private theorem treeMax_le (g : BGW.PlaneTree) (X : ℕ)
    (h : ∀ v ∈ evenDepthAddresses g, blackCornersRightOf g v ≤ X) :
    treeBlackRightCornerMax g ≤ X := by
  apply Finset.sup_le
  intro i _
  exact h _ (List.get_mem _ _)

private theorem le_treeMax (g : BGW.PlaneTree) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses g) :
    blackCornersRightOf g v ≤ treeBlackRightCornerMax g := by
  obtain ⟨k, hk⟩ := List.get_of_mem hv
  have h := Finset.le_sup (f := blackCornerAt g) (Finset.mem_univ k)
  refine le_of_eq_of_le ?_ h
  rw [← hk]
  rfl

private theorem treeMax_leaf : treeBlackRightCornerMax blackLeaf = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply treeMax_le
  intro v hv
  rcases evenDepth_cases hv with rfl | ⟨i, j, w, -, hi, -⟩
  · rw [blackCornersRightOf_root]
  · simp [blackLeaf, BGW.PlaneTree.leaf] at hi

/-- Corner comparison: the full maximum lies between the dominant maximum and the dominant
maximum plus the white root degree and the non-dominant white count. -/
private theorem dominantGraft_corner_le {N A : ℕ} (t : CountCell .even N A) :
    let d := rootGraftData t.1.tree
    dominantBlackRightCornerMax d ≤ countCellBlackRightCornerMax t ∧
      countCellBlackRightCornerMax t ≤
        dominantBlackRightCornerMax d + d.whiteDegree + (nonDominantCounts d).1 := by
  intro d
  have hgr : ∀ (i : ℕ) (hi : i < t.1.tree.children.length)
      (j : ℕ) (hj : j < t.1.tree.children[i].children.length),
      (⟨t.1.tree.children[i].children[j], .even⟩ : TwoTypeTree) ∈ d.grafts := by
    intro i hi j hj
    change _ ∈ rootGrafts t.1.tree
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hi,
      List.mem_map_of_mem (List.getElem_mem hj)⟩
  have hwd : d.whiteDegree = t.1.tree.children.length := by
    simp [d, rootGraftData, RootGraftData.whiteDegree]
  cases hj : dominantGraft d with
  | none =>
    have hg : d.grafts = [] := (dominantGraft_eq_none_iff d).mp hj
    have hdom : dominantBlackRightCornerMax d = 0 := by
      simp only [dominantBlackRightCornerMax, dominantGraftTreeOrLeaf, dominantGraftTree, hj,
        Option.map_none, Option.getD_none]
      exact treeMax_leaf
    rw [hdom]
    refine ⟨Nat.zero_le _, ?_⟩
    apply countCellMax_le
    intro v hv
    rcases evenDepth_cases hv with rfl | ⟨i, j, w, -, hi, hj', -⟩
    · rw [blackCornersRightOf_root]
      exact Nat.zero_le _
    · have := hgr i hi j hj'
      rw [hg] at this
      simp at this
  | some k =>
    set G := (d.grafts.get k).tree with hG
    have hdom : dominantBlackRightCornerMax d = treeBlackRightCornerMax G := by
      simp [dominantBlackRightCornerMax, dominantGraftTreeOrLeaf, dominantGraftTree, hj, G]
    have hroot : ∀ g ∈ d.grafts, g.rootType = .even := by
      intro g hg
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hg
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      rfl
    have hU : (nonDominantCounts d).1 = ((d.eraseGraft k).map fun u => count u .odd).sum := by
      simp [nonDominantCounts, nonDominantGrafts, hj]
    rw [hdom]
    constructor
    · -- the dominant graft sits below some white root child
      apply treeMax_le
      intro w hw
      have hmem : d.grafts.get k ∈ d.grafts := List.get_mem _ _
      change d.grafts.get k ∈ rootGrafts t.1.tree at hmem
      obtain ⟨u, hu, hgu⟩ := List.mem_flatMap.mp hmem
      obtain ⟨c, hc, hcg⟩ := List.mem_map.mp hgu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hc
      have hcG : t.1.tree.children[i].children[j] = G := by
        rw [hG, ← hcg]
      rw [← hcG] at hw ⊢
      have h := blackCornersRightOf_graft hi hj' hw
      have h2 := le_countCellMax t (mem_evenDepth_graft hi hj' hw)
      omega
    · apply countCellMax_le
      intro v hv
      rcases evenDepth_cases hv with rfl | ⟨i, j, w, rfl, hi, hj', hw⟩
      · rw [blackCornersRightOf_root]
        exact Nat.zero_le _
      · rw [blackCornersRightOf_graft hi hj' hw]
        have hwi : t.1.tree.children.length - i ≤ d.whiteDegree := by omega
        by_cases hcG : (⟨t.1.tree.children[i].children[j], .even⟩ : TwoTypeTree) =
            d.grafts.get k
        · have hcG' : t.1.tree.children[i].children[j] = G := by rw [hG, ← hcG]
          rw [hcG'] at hw ⊢
          have := le_treeMax G hw
          omega
        · have hmem := hgr i hi j hj'
          have hdecomp : d.grafts = d.grafts.take k.1 ++ d.grafts.get k ::
              d.grafts.drop (k.1 + 1) := by
            change d.grafts = d.grafts.take k.1 ++ d.grafts[k.1] :: d.grafts.drop (k.1 + 1)
            rw [List.getElem_cons_drop k.isLt, List.take_append_drop]
          have hmem' : (⟨t.1.tree.children[i].children[j], .even⟩ : TwoTypeTree) ∈
              d.eraseGraft k := by
            rw [hdecomp] at hmem
            simp only [RootGraftData.eraseGraft]
            rcases List.mem_append.mp hmem with h | h
            · exact List.mem_append_left _ h
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h hcG
              · exact List.mem_append_right _ h
          have hle : count ⟨t.1.tree.children[i].children[j], .even⟩ .odd ≤
              (nonDominantCounts d).1 := by
            rw [hU]
            exact List.le_sum_of_mem (List.mem_map_of_mem hmem')
          have := blackCornersRightOf_le _ hw
          omega

/-- Align the internal jumps of the contiguous dominant black DFS block by a J1 time change.
The two endpoints remain fixed. The selected coding path's last increment is `-1`, so its
possibly unaligned terminal jump fits the spatial bound. The same graft controls the corners. -/
theorem dominantGraft_comparison {N A : ℕ} (t : CountCell .even N A)
    (B : ℝ) (hB : 0 < B) :
    let d := rootGraftData t.1.tree
    let E := d.whiteDegree + d.graftCount + (nonDominantCounts d).1 +
      (nonDominantCounts d).2 + 2
    let index := ((dominantGraft d).map Fin.val).getD 0
    let start := 1 + ((d.grafts.take index).map fun u => count u .even).sum
    let M := (dominantGraftCounts d).1
    ∃ σ : BGW.Skorokhod.TimeChange 1,
      (∀ k : ℕ, 0 < k → k < M → ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = ((start + k : ℕ) : ℝ) / N ∧ (σ s : ℝ) = (k : ℝ) / M) ∧
      (⨆ s, |((σ s : ℝ)) - s|) ≤ (E : ℝ) / N ∧
      (⨆ s, dist (blackResidualPath t.1.tree B s) (dominantBlackResidualPath d B (σ s))) ≤
        2 * (E : ℝ) / B ∧
      |(countCellBlackRightCornerMax t : ℝ) - dominantBlackRightCornerMax d| ≤
        2 * (E : ℝ) := by
  intro d E index start M
  obtain ⟨σ, h1, h2, h3⟩ := dominantGraft_timeChange t B hB
  refine ⟨σ, h1, h2, h3, ?_⟩
  obtain ⟨hlo, hhi⟩ := dominantGraft_corner_le t
  rw [abs_le]
  have hlo' : (dominantBlackRightCornerMax d : ℝ) ≤ countCellBlackRightCornerMax t := by
    exact_mod_cast hlo
  have hhi' : (countCellBlackRightCornerMax t : ℝ) ≤
      dominantBlackRightCornerMax d + d.whiteDegree + (nonDominantCounts d).1 := by
    exact_mod_cast hhi
  have hE : ((d.whiteDegree + (nonDominantCounts d).1 : ℕ) : ℝ) ≤ E := by
    exact_mod_cast (by simp only [E]; omega)
  push_cast at hE
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  constructor <;> linarith


/-! ### Reduced-tree corner bounds -/

/-- Contour returns to proper ancestors having the target's depth parity. -/
private def sameParityVisits (l : List (List ℕ)) (v : List ℕ) : ℕ :=
  ((l.drop (l.idxOf v + 1)).filter fun u =>
    decide (u.length % 2 = v.length % 2 ∧ u.length < v.length ∧ u <+: v)).length

private theorem sameParityVisits_eq (t : BGW.PlaneTree) (v : List ℕ) :
    sameParityVisits t.vertexContour v = visitsAfter t.vertexContour v (v.length % 2) := by
  rfl

private theorem sameParityVisits_nil (l : List (List ℕ)) :
    sameParityVisits l [] = 0 := by
  exact visitsAfter_nil _ _

private theorem sameParityVisits_cons (t : BGW.PlaneTree) (i : ℕ)
    (hi : i < t.children.length) (v' : List ℕ) (hv : v' ∈ t.children[i].vertexContour) :
    sameParityVisits t.vertexContour (i :: v') =
      sameParityVisits t.children[i].vertexContour v' +
        (if (i :: v').length % 2 = 0 then t.children.length - i else 0) := by
  rw [sameParityVisits_eq, visitsAfter_cons t i hi v' hv _ (Nat.mod_lt _ (by decide)),
    sameParityVisits_eq]
  have hpar : ((i :: v').length % 2 + 1) % 2 = v'.length % 2 := by
    simp only [List.length_cons]
    omega
  rw [hpar]

private theorem lukasiewicz_le_maximum (t : BGW.PlaneTree) (k : ℕ) (hk : k < t.size) :
    0 ≤ t.lukasiewicz k ∧ t.lukasiewicz k ≤ lukasiewiczMaximum t := by
  let S := (Finset.range t.size).image t.lukasiewicz
  have hne : S.Nonempty := Finset.Nonempty.image
    ⟨0, Finset.mem_range.mpr t.size_pos⟩ t.lukasiewicz
  have hmem : t.lukasiewicz k ∈ S := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)
  have hle := S.le_max' _ hmem
  have hnonneg := BGW.PlaneTree.sum_take_increments_nonneg t
    (i := k) (by simpa only [BGW.PlaneTree.length_increments] using hk)
  constructor
  · exact hnonneg
  · unfold lukasiewiczMaximum
    change t.lukasiewicz k ≤ (S.max' hne).toNat
    omega

private theorem length_le_treeHeight (t : BGW.PlaneTree) (v : List ℕ)
    (hv : v ∈ t.vertices) : v.length ≤ t.treeHeight := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hv
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  let i : Fin t.size := ⟨k, by simpa only [BGW.PlaneTree.length_vertices] using hkl⟩
  have hle := Finset.le_sup (f := t.height) (Finset.mem_univ i)
  change v.length ≤ t.treeHeight
  have hval : t.height i = v.length := by
    change (t.vertices[k]'(by simpa only [BGW.PlaneTree.length_vertices] using hkl)).length = _
    rw [(List.getElem?_eq_some_iff.mp hk).2]
  rw [← hval]
  exact hle

private theorem take_increments_prefix (ts : List BGW.PlaneTree) (i : ℕ)
    (hi : i < ts.length) (k : ℕ) (hk : k < ts[i].size) :
    ((ts.map BGW.PlaneTree.increments).flatten.take
      (((ts.take i).map BGW.PlaneTree.size).sum + k)) =
      ((ts.take i).map BGW.PlaneTree.increments).flatten ++
        (ts[i].increments.take k) := by
  have hsplit : ts = ts.take i ++ ts[i] :: ts.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hinc : ts.map BGW.PlaneTree.increments =
      (ts.take i).map BGW.PlaneTree.increments ++
        ts[i].increments :: (ts.drop (i + 1)).map BGW.PlaneTree.increments := by
    simpa only [List.map_append, List.map_cons] using
      congrArg (List.map BGW.PlaneTree.increments) hsplit
  rw [hinc, List.flatten_append, List.flatten_cons, List.take_append]
  have hlen : (((ts.take i).map BGW.PlaneTree.increments).flatten).length =
      ((ts.take i).map BGW.PlaneTree.size).sum := by
    simp only [List.length_flatten, List.map_map, Function.comp_def,
      BGW.PlaneTree.length_increments]
  rw [hlen, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hk' : k ≤ ts[i].increments.length := by
    simpa only [BGW.PlaneTree.length_increments] using hk.le
  rw [List.take_append_of_le_length hk']

private theorem offset_cons_lt_size (ts : List BGW.PlaneTree) (i : ℕ) (hi : i < ts.length)
    (k : ℕ) (hk : k < ts[i].size) :
    1 + ((ts.take i).map BGW.PlaneTree.size).sum + k < (BGW.PlaneTree.node ts).size := by
  have hsplit : ts = ts.take i ++ ts[i] :: ts.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hsum : (ts.map BGW.PlaneTree.size).sum =
      ((ts.take i).map BGW.PlaneTree.size).sum + ts[i].size +
        ((ts.drop (i + 1)).map BGW.PlaneTree.size).sum := by
    simpa only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Nat.add_assoc] using congrArg (fun l => (l.map BGW.PlaneTree.size).sum) hsplit
  rw [BGW.PlaneTree.size_node, hsum]
  omega

private theorem lukasiewicz_node_cons (ts : List BGW.PlaneTree) (i : ℕ)
    (hi : i < ts.length) (k : ℕ) (hk : k < ts[i].size) :
    (BGW.PlaneTree.node ts).lukasiewicz
        (1 + ((ts.take i).map BGW.PlaneTree.size).sum + k) =
      (ts.length : ℤ) - 1 - i + ts[i].lukasiewicz k := by
  have hprev : (((ts.take i).map BGW.PlaneTree.increments).flatten).sum = -(i : ℤ) := by
    have h := BGW.PlaneForest.sum_increments (ts.take i)
    simpa only [BGW.PlaneForest.increments, List.length_take, Nat.min_eq_left hi.le] using h
  rw [BGW.PlaneTree.lukasiewicz, BGW.PlaneTree.increments_node,
    show 1 + ((ts.take i).map BGW.PlaneTree.size).sum + k =
      (((ts.take i).map BGW.PlaneTree.size).sum + k) + 1 by omega,
    List.take_succ_cons, List.sum_cons, take_increments_prefix ts i hi k hk,
    List.sum_append, hprev]
  change (ts.length : ℤ) - 1 + (-(i : ℤ) + (ts[i].increments.take k).sum) = _
  rw [← BGW.PlaneTree.lukasiewicz]
  omega

private theorem length_vertex_blocks (ts : List BGW.PlaneTree) (f : ℕ → ℕ) :
    ((ts.mapIdx fun k c => c.vertices.map (List.cons (f k))).flatten).length =
      (ts.map BGW.PlaneTree.size).sum := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.length_append, List.length_map,
        BGW.PlaneTree.length_vertices, List.map_cons, List.sum_cons]
      rw [ih (fun i => f (i + 1))]

private theorem not_mem_vertex_blocks (ts : List BGW.PlaneTree) (i : ℕ) (v' : List ℕ) :
    i :: v' ∉ ((ts.take i).mapIdx fun k c => c.vertices.map (List.cons k)).flatten := by
  intro hmem
  obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp hmem
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.mp hl
  obtain ⟨u, -, hu⟩ := List.mem_map.mp hvl
  have hku := (List.cons.inj hu).1
  rw [List.length_take] at hk
  omega

private theorem vertices_idxOf_cons (ts : List BGW.PlaneTree) (i : ℕ) (hi : i < ts.length)
    (v' : List ℕ) (hv : v' ∈ ts[i].vertices) :
    (BGW.PlaneTree.node ts).vertices.idxOf (i :: v') =
      1 + ((ts.take i).map BGW.PlaneTree.size).sum + ts[i].vertices.idxOf v' := by
  have hsplit : ts = ts.take i ++ ts[i] :: ts.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hvert : (BGW.PlaneTree.node ts).vertices =
      [] :: (((ts.take i).mapIdx fun k c => c.vertices.map (List.cons k)).flatten ++
        (ts[i].vertices.map (List.cons i) ++
          ((ts.drop (i + 1)).mapIdx fun k c =>
            c.vertices.map (List.cons (k + 1 + i))).flatten)) := by
    rw [BGW.PlaneTree.vertices_node]
    conv_lhs => rw [hsplit]
    rw [List.mapIdx_append, List.mapIdx_cons, List.flatten_append, List.flatten_cons]
    simp only [List.length_take, Nat.min_eq_left hi.le, zero_add]
  rw [hvert]
  simp only [List.idxOf_cons]
  rw [ite_eq_right (by simp)]
  rw [List.idxOf_append_of_notMem (not_mem_vertex_blocks ts i v'),
    List.idxOf_append_of_mem (List.mem_map_of_mem hv), cn_idxOf_map_cons]
  rw [length_vertex_blocks _ (fun k => k)]
  omega

private theorem sameParityVisits_le_lukasiewicz_add_length (t : BGW.PlaneTree) :
    ∀ v ∈ t.vertexContour, sameParityVisits t.vertexContour v ≤
      (t.lukasiewicz (t.vertices.idxOf v)).toNat + v.length := by
  induction t with
  | node ts ih =>
    intro v hv
    cases v with
    | nil => simp [sameParityVisits_nil]
    | cons i v' =>
      obtain ⟨hi, hv'⟩ := mem_vertexContour_cons hv
      simp only [BGW.PlaneTree.children_node] at hi hv'
      have hi' : i < (BGW.PlaneTree.node ts).children.length := by simpa using hi
      have hv'' : v' ∈ (BGW.PlaneTree.node ts).children[i].vertexContour := by simpa using hv'
      rw [sameParityVisits_cons (.node ts) i hi' v' hv'']
      simp only [BGW.PlaneTree.children_node]
      have hrec := ih ts[i] (List.getElem_mem hi) v' hv'
      have hmem : v' ∈ ts[i].vertices := (BGW.PlaneTree.mem_vertices_iff _ _).mpr
        ((BGW.PlaneTree.mem_vertexContour_iff _ _).mp hv')
      have hidxcons := vertices_idxOf_cons ts i hi v' hmem
      rw [hidxcons]
      have hidx : (ts[i].vertices.idxOf v') < ts[i].size := by
        simpa only [BGW.PlaneTree.length_vertices] using List.idxOf_lt_length_of_mem hmem
      have hmax := lukasiewicz_le_maximum ts[i] _ hidx
      have hlt := offset_cons_lt_size ts i hi _ hidx
      have hgmax := lukasiewicz_le_maximum (.node ts) _ hlt
      have hg := lukasiewicz_node_cons ts i hi _ hidx
      have hroot : (0 : ℤ) ≤ (ts.length : ℤ) - 1 - i := by omega
      have hrecCast : (sameParityVisits ts[i].vertexContour v' : ℤ) ≤
          (ts[i].lukasiewicz (ts[i].vertices.idxOf v')).toNat + v'.length := by
        exact_mod_cast hrec
      have hnonneg := hmax.1
      have hgl : ((lukasiewiczMaximum (.node ts) : ℤ)) ≥
          (ts.length : ℤ) - 1 - i + ts[i].lukasiewicz (ts[i].vertices.idxOf v') := by
        rw [← hg]
        exact hgmax.2
      split_ifs with hpar
      · have hrootcast : (ts.length : ℤ) - i = ((ts.length - i : ℕ) : ℤ) := by omega
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

private theorem sameParityVisits_le_maximum_add_length (t : BGW.PlaneTree)
    (v : List ℕ) (hv : v ∈ t.vertexContour) :
    sameParityVisits t.vertexContour v ≤ lukasiewiczMaximum t + v.length := by
  have h := sameParityVisits_le_lukasiewicz_add_length t v hv
  have hidx : t.vertices.idxOf v < t.size := by
    have hmem := (BGW.PlaneTree.mem_vertexContour_iff _ _).mp hv
    simpa only [BGW.PlaneTree.length_vertices] using List.idxOf_lt_length_of_mem
      ((BGW.PlaneTree.mem_vertices_iff _ _).mpr hmem)
  have hm := lukasiewicz_le_maximum t _ hidx
  omega

private def flattenOffset {α : Type*} (L : List (List α)) (i j : ℕ) : ℕ :=
  ((L.take i).map List.length).sum + j

private theorem flattenOffset_lt {α : Type*} (L : List (List α)) (i : ℕ)
    (hi : i < L.length) (j : ℕ) (hj : j < L[i].length) :
    flattenOffset L i j < L.flatten.length ∧
      L[i].length - j ≤ L.flatten.length - flattenOffset L i j := by
  have hsplit : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hlen : L.flatten.length = ((L.take i).map List.length).sum + L[i].length +
      ((L.drop (i + 1)).map List.length).sum := by
    simpa only [List.flatten_append, List.flatten_cons, List.length_append,
      List.length_flatten, Nat.add_assoc] using congrArg (fun x => x.flatten.length) hsplit
  unfold flattenOffset
  omega

private theorem getElem?_flattenOffset {α : Type*} (L : List (List α)) (i : ℕ)
    (hi : i < L.length) (j : ℕ) (hj : j < L[i].length) :
    L.flatten[flattenOffset L i j]? = some L[i][j] := by
  have hsplit : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [List.getElem_cons_drop hi, List.take_append_drop]
  have hflat : L.flatten = (L.take i).flatten ++
      (L[i] ++ (L.drop (i + 1)).flatten) := by
    simpa only [List.flatten_append, List.flatten_cons, List.append_assoc] using
      congrArg List.flatten hsplit
  have hlen : (L.take i).flatten.length = ((L.take i).map List.length).sum :=
    List.length_flatten
  rw [hflat, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right _ _)]
  have hidx : flattenOffset L i j - (L.take i).flatten.length = j := by
    rw [hlen]
    exact Nat.add_sub_cancel_left _ _
  rw [hidx, List.getElem?_append_left hj]
  exact List.getElem?_eq_getElem hj

private def allAncestorVisits (t : BGW.PlaneTree) (v : List ℕ) : ℕ :=
  visitsAfter t.vertexContour v 0 + visitsAfter t.vertexContour v 1

private theorem allAncestorVisits_nil (t : BGW.PlaneTree) : allAncestorVisits t [] = 0 := by
  simp [allAncestorVisits, visitsAfter_nil]

private theorem allAncestorVisits_cons (t : BGW.PlaneTree) (i : ℕ)
    (hi : i < t.children.length) (v' : List ℕ) (hv : v' ∈ t.children[i].vertexContour) :
    allAncestorVisits t (i :: v') =
      allAncestorVisits t.children[i] v' + (t.children.length - i) := by
  rw [allAncestorVisits, visitsAfter_cons t i hi v' hv 0 (by decide),
    visitsAfter_cons t i hi v' hv 1 (by decide), allAncestorVisits]
  simp only [ite_true, Nat.zero_add, Nat.one_mod, one_ne_zero, ite_false, add_zero,
    Nat.mod_self]
  omega

private theorem allAncestorVisits_le_lukasiewicz_add_length (t : BGW.PlaneTree) :
    ∀ v ∈ t.vertexContour, allAncestorVisits t v ≤
      (t.lukasiewicz (t.vertices.idxOf v)).toNat + v.length := by
  induction t with
  | node ts ih =>
    intro v hv
    cases v with
    | nil => simp [allAncestorVisits_nil]
    | cons i v' =>
      obtain ⟨hi, hv'⟩ := mem_vertexContour_cons hv
      simp only [BGW.PlaneTree.children_node] at hi hv'
      have hi' : i < (BGW.PlaneTree.node ts).children.length := by simpa using hi
      have hv'' : v' ∈ (BGW.PlaneTree.node ts).children[i].vertexContour := by simpa using hv'
      rw [allAncestorVisits_cons (.node ts) i hi' v' hv'']
      simp only [BGW.PlaneTree.children_node]
      have hrec := ih ts[i] (List.getElem_mem hi) v' hv'
      have hmem : v' ∈ ts[i].vertices := (BGW.PlaneTree.mem_vertices_iff _ _).mpr
        ((BGW.PlaneTree.mem_vertexContour_iff _ _).mp hv')
      rw [vertices_idxOf_cons ts i hi v' hmem]
      have hidx : (ts[i].vertices.idxOf v') < ts[i].size := by
        simpa only [BGW.PlaneTree.length_vertices] using List.idxOf_lt_length_of_mem hmem
      have hmax := lukasiewicz_le_maximum ts[i] _ hidx
      have hlt := offset_cons_lt_size ts i hi _ hidx
      have hgmax := lukasiewicz_le_maximum (.node ts) _ hlt
      have hg := lukasiewicz_node_cons ts i hi _ hidx
      have hroot : (0 : ℤ) ≤ (ts.length : ℤ) - 1 - i := by omega
      have hrecCast : (allAncestorVisits ts[i] v' : ℤ) ≤
          (ts[i].lukasiewicz (ts[i].vertices.idxOf v')).toNat + v'.length := by
        exact_mod_cast hrec
      have hnonneg := hmax.1
      have hgl : ((lukasiewiczMaximum (.node ts) : ℤ)) ≥
          (ts.length : ℤ) - 1 - i + ts[i].lukasiewicz (ts[i].vertices.idxOf v') := by
        rw [← hg]
        exact hgmax.2
      have hrootcast : (ts.length : ℤ) - i = ((ts.length - i : ℕ) : ℤ) := by omega
      simp only [List.length_cons]
      omega

private theorem allAncestorVisits_le_maximum_add_height (t : BGW.PlaneTree)
    (v : List ℕ) (hv : v ∈ t.vertexContour) :
    allAncestorVisits t v ≤ lukasiewiczMaximum t + t.treeHeight := by
  have h := allAncestorVisits_le_lukasiewicz_add_length t v hv
  have hidx : t.vertices.idxOf v < t.size := by
    have hmem := (BGW.PlaneTree.mem_vertexContour_iff _ _).mp hv
    simpa only [BGW.PlaneTree.length_vertices] using List.idxOf_lt_length_of_mem
      ((BGW.PlaneTree.mem_vertices_iff _ _).mpr hmem)
  have hm := lukasiewicz_le_maximum t _ hidx
  have hh := length_le_treeHeight t v ((BGW.PlaneTree.mem_vertices_iff _ _).mpr
    ((BGW.PlaneTree.mem_vertexContour_iff _ _).mp hv))
  omega

end BGW.Multitype.TwoType
