/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding

import BGW.Laminations.FactorizationBrownianReductionsAuxContour
import all BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux

/-!
# Filtered contour lists for [FerayKortchemski2018]

Black-corner filtering, first occurrences and suffix counts for the [FerayKortchemski2018] dual-tree
coding.
-/

@[expose] public section

open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType

namespace BGW.Laminations.LongCycleFactorization.AuxCorners

/-- Dropping a filtered list at its first occurrence agrees with filtering the suffix at the
first occurrence in the original list. -/
private theorem drop_idxOf_filter {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (p : α → Bool) {a : α} (ha : a ∈ l) (hp : p a) :
    (l.filter p).drop ((l.filter p).idxOf a) = (l.drop (l.idxOf a)).filter p := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
      by_cases hba : b = a
      · subst b
        simp [hp]
      · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        by_cases hpb : p b
        · simp [hba, hpb, ih ha']
        · simp [hba, hpb, ih ha']

/-- The suffix beginning at the first occurrence is headed by that occurrence. -/
private theorem drop_idxOf_eq_cons {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) {a : α} (ha : a ∈ l) :
    l.drop (l.idxOf a) = a :: l.drop (l.idxOf a + 1) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
      by_cases hba : b = a
      · subst b
        simp
      · have ha' : a ∈ l := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
        simp [hba, ih ha']

/-- The public right-corner count is the proper-ancestor count after the first retained black
corner. The private proof import is used only for `blackCornersRightOf_eq`, `visitsAfter` and
`visitsAfter_nil`. -/
theorem blackCornersRightOf_eq_drop_count_aux (t : PlaneTree) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) :
    blackCornersRightOf t v =
      ((contourBlackCorners t).drop ((contourBlackCorners t).idxOf v)).countP fun u =>
        u.isPrefixOf v && u != v := by
  by_cases hv0 : v = []
  · subst v
    simp [blackCornersRightOf_eq, visitsAfter_nil, contourBlackCorners]
    symm
    apply List.countP_eq_zero.mpr
    intro u hu
    cases u <;> simp
  have hv' := List.mem_filter.mp hv
  have hvc : v ∈ t.vertexContour :=
    (PlaneTree.mem_vertexContour_iff t v).mpr ((PlaneTree.mem_vertices_iff t v).mp hv'.1)
  have hvTail : v ∈ t.vertexContour.tail := by
    cases hc : t.vertexContour with
    | nil => exact (PlaneTree.vertexContour_ne_nil t hc).elim
    | cons a l =>
        have ha : a = [] := by simpa [hc] using PlaneTree.head?_vertexContour t
        subst a
        simp only [List.tail_cons]
        rw [hc, List.mem_cons] at hvc
        exact hvc.resolve_left hv0
  have hp : decide (v.length % 2 = 0) = true := by simpa using hv'.2
  rw [blackCornersRightOf_eq]
  unfold visitsAfter
  have hfull : t.vertexContour = [] :: t.vertexContour.tail := by
    cases hc : t.vertexContour with
    | nil => exact (PlaneTree.vertexContour_ne_nil t hc).elim
    | cons a l =>
        have ha : a = [] := by simpa [hc] using PlaneTree.head?_vertexContour t
        subst a
        rfl
  have hdrop : t.vertexContour.drop (t.vertexContour.idxOf v + 1) =
      t.vertexContour.tail.drop (t.vertexContour.tail.idxOf v + 1) := by
    calc
      _ = ([] :: t.vertexContour.tail).drop
          (([] :: t.vertexContour.tail).idxOf v + 1) := by rw [← hfull]
      _ = _ := by simp [Ne.symm hv0]
  rw [hdrop]
  unfold contourBlackCorners
  rw [List.countP_eq_length_filter, drop_idxOf_filter _ _ hvTail hp,
    drop_idxOf_eq_cons _ hvTail]
  simp only [List.filter_cons, hp, ↓reduceIte, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro u hu
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix, bne_iff_ne]
  constructor
  · rintro ⟨hpar, hlen, hup⟩
    exact ⟨⟨hup, fun h => by subst u; exact (Nat.lt_irrefl _ hlen)⟩, hpar⟩
  · rintro ⟨⟨hup, hne⟩, hpar⟩
    have hlen : u.length < v.length := by
      by_cases heq : u.length = v.length
      · exact (hne (hup.eq_of_length heq)).elim
      · have hle := hup.length_le
        omega
    exact ⟨hpar, hlen, hup⟩

/-! ### Corner identities from the contour decomposition -/

open BGW.Laminations.LongCycleFactorization.AuxContour BGW.Laminations.LongCycleFactorization.AuxCoding

private theorem idxOf_append_cons_of_notMem {α : Type*} [BEq α] [LawfulBEq α]
    (X Y : List α) {a : α} (ha : a ∉ X) : (X ++ a :: Y).idxOf a = X.length := by
  induction X with
  | nil => simp
  | cons b X ih =>
      have hb : (b == a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun h => ha (h ▸ List.mem_cons_self)
      have ha' : a ∉ X := fun h => ha (List.mem_cons_of_mem _ h)
      simp only [List.cons_append, List.idxOf_cons, hb, Bool.false_eq_true, ↓reduceIte,
        ih ha', List.length_cons]

private theorem drop_idxOf_append_cons {α : Type*} [BEq α] [LawfulBEq α]
    (X Y : List α) {a : α} (ha : a ∉ X) :
    (X ++ a :: Y).drop ((X ++ a :: Y).idxOf a + 1) = Y := by
  rw [idxOf_append_cons_of_notMem X Y ha, List.drop_append]
  simp

private theorem last_idx_of_split {α : Type*} [BEq α] [LawfulBEq α] (X Y Z : List α) {a : α}
    (hY : Y.getLast? = some a) (hZ : a ∉ Z) :
    (X ++ Y ++ Z).length - 1 - (X ++ Y ++ Z).reverse.idxOf a = X.length + Y.length - 1 := by
  obtain ⟨Y₀, rfl⟩ := List.getLast?_eq_some_iff.mp hY
  have hrev :
      (X ++ (Y₀ ++ [a]) ++ Z).reverse = Z.reverse ++ a :: (Y₀.reverse ++ X.reverse) := by
    simp
  rw [hrev, idxOf_append_cons_of_notMem _ _ (by simpa using hZ)]
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
  omega

private theorem filter_even_map_append {v : List ℕ} (hv : v.length % 2 = 0)
    (l : List (List ℕ)) :
    (l.map fun u => v ++ u).filter (fun u => decide (u.length % 2 = 0)) =
      (l.filter fun u => decide (u.length % 2 = 0)).map fun u => v ++ u := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro u _
  simp only [Function.comp_apply, List.length_append, decide_eq_decide]
  constructor <;> intro h <;> omega

private theorem getLast?_filter_of_getLast? {α : Type*} (l : List α) (p : α → Bool) {a : α}
    (hl : l.getLast? = some a) (hp : p a) : (l.filter p).getLast? = some a := by
  obtain ⟨l₀, rfl⟩ := List.getLast?_eq_some_iff.mp hl
  simp [List.filter_append, hp]

private theorem vertexContour_eq_nil_cons (s : PlaneTree) :
    s.vertexContour = [] :: s.vertexContour.tail := by
  cases hc : s.vertexContour with
  | nil => exact (PlaneTree.vertexContour_ne_nil s hc).elim
  | cons a l =>
      have ha : a = [] := by simpa [hc] using PlaneTree.head?_vertexContour s
      subst a
      rfl

private theorem length_filter_even_vertexContour (s : PlaneTree) :
    (s.vertexContour.filter fun u => decide (u.length % 2 = 0)).length = s.size := by
  have hlen : (contourBlackCorners s).length = s.size - 1 := length_contourBlackCorners
    (⟨s, (Nat.succ_pred_eq_of_pos (PlaneTree.size_pos s)).symm⟩ :
      {t : PlaneTree // t.size = s.size - 1 + 1})
  rw [vertexContour_eq_nil_cons s]
  simp only [List.filter_cons, List.length_nil, Nat.zero_mod, decide_true, ↓reduceIte,
    List.length_cons]
  change (contourBlackCorners s).length + 1 = s.size
  have := PlaneTree.size_pos s
  omega

/-- Contour data at a nonroot black vertex: first corner, last corner, right-corner count and the
counting identity behind `lem:OnBlockLabels`. -/
theorem black_split (t : PlaneTree) {v : List ℕ} (hv : v ∈ evenDepthAddresses t)
    (hv0 : v ≠ []) {s : PlaneTree} (hs : t.fringe? v = some s) :
    ∃ A₀ B V W : List (List ℕ),
      (contourBlackCorners t).idxOf v = (A₀.filter fun u => decide (u.length % 2 = 0)).length ∧
      (contourBlackCorners t).length - 1 - (contourBlackCorners t).reverse.idxOf v =
        (A₀.filter fun u => decide (u.length % 2 = 0)).length + (s.size - 1) ∧
      blackCornersRightOf t v = (B.filter fun u =>
        decide (u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v)).length ∧
      t.vertices = V ++ v :: W ∧
      (A₀.filter fun u => decide (u.length % 2 = 0)).length + 1 +
          (B.filter fun u => decide (u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v)).length =
        ((V.filter fun u => decide (u.length % 2 = 0)).map
          fun u => fringeRootDegree t u + 1).sum ∧
      (V.filter fun u => decide (u.length % 2 = 0)).length ≤
        (A₀.filter fun u => decide (u.length % 2 = 0)).length + 1 := by
  obtain ⟨A, B, V, W, hC, hV, hA, hB, hP, hsub⟩ := contour_split t v s hs
  have hvE : v.length % 2 = 0 := by simpa using (List.mem_filter.mp hv).2
  set E : List ℕ → Bool := fun u => decide (u.length % 2 = 0) with hE
  -- the prefix starts with the root visit
  obtain ⟨A₀, rfl⟩ : ∃ A₀, A = [] :: A₀ := by
    cases A with
    | nil =>
        exfalso
        have h := PlaneTree.head?_vertexContour t
        rw [hC, vertexContour_eq_nil_cons s] at h
        simp only [List.nil_append, List.map_cons, List.append_nil, List.cons_append,
          List.head?_cons, Option.some.injEq] at h
        exact hv0 h
    | cons a A₀ =>
        have h := PlaneTree.head?_vertexContour t
        rw [hC] at h
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
        exact ⟨A₀, by rw [h]⟩
  have hvA₀ : v ∉ A₀ := fun h => hA (List.mem_cons_of_mem _ h)
  have hS : s.vertexContour.map (fun u => v ++ u) =
      v :: s.vertexContour.tail.map (fun u => v ++ u) := by
    conv_lhs => rw [vertexContour_eq_nil_cons s]
    simp
  have hSE : (s.vertexContour.map fun u => v ++ u).filter E =
      v :: (s.vertexContour.tail.filter E).map (fun u => v ++ u) := by
    rw [filter_even_map_append hvE, vertexContour_eq_nil_cons s]
    simp [hE]
  have hBC : contourBlackCorners t =
      A₀.filter E ++ (s.vertexContour.map fun u => v ++ u).filter E ++ B.filter E := by
    unfold contourBlackCorners
    rw [hC]
    simp [List.filter_append, hE]
  have hnotA : v ∉ A₀.filter E := fun h => hvA₀ (List.mem_filter.mp h).1
  have hnotB : v ∉ B.filter E := fun h => hB (List.mem_filter.mp h).1
  refine ⟨A₀, B, V, W, ?_, ?_, ?_, hV, ?_, ?_⟩
  · rw [hBC, hSE, List.append_assoc, List.cons_append]
    exact idxOf_append_cons_of_notMem _ _ hnotA
  · rw [hBC, last_idx_of_split _ _ _ ?_ hnotB]
    · rw [filter_even_map_append hvE, List.length_map, length_filter_even_vertexContour]
      have := PlaneTree.size_pos s
      omega
    · rw [filter_even_map_append hvE, List.getLast?_map,
        getLast?_filter_of_getLast? _ _ (PlaneTree.getLast?_vertexContour s) (by simp)]
      simp
  · rw [blackCornersRightOf_eq]
    unfold visitsAfter
    have hL : t.vertexContour =
        ([] :: A₀) ++ v :: (s.vertexContour.tail.map (fun u => v ++ u) ++ B) := by
      rw [hC, hS]
      simp
    rw [hL, drop_idxOf_append_cons _ _ hA, List.filter_append, List.length_append]
    have hnil : (s.vertexContour.tail.map fun u => v ++ u).filter
        (fun u => decide (u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro u hu
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      simp only [List.length_append, decide_eq_true_eq, not_and]
      intro _ h
      omega
    rw [hnil, List.length_nil, Nat.zero_add]
  · have hcount := hP.countP_eq E
    rw [countP_repl, List.countP_append, List.countP_cons, List.countP_eq_length_filter,
      List.countP_eq_length_filter, List.filter_filter] at hcount
    rw [← hcount]
    have hfilt : (B.filter fun a => E a && strictPrefix v a) =
        B.filter fun u => decide (u.length % 2 = 0 ∧ u.length < v.length ∧ u <+: v) := by
      apply List.filter_congr
      intro u _
      simp [hE, strictPrefix]
    rw [hfilt]
    simp [hE]
  · have hnd : (V.filter E).Nodup := by
      have h := PlaneTree.nodup_vertices t
      rw [hV] at h
      exact (List.nodup_append.mp h).1.filter _
    have hss : V.filter E ⊆ ([] :: A₀).filter E := by
      intro u hu
      obtain ⟨huV, huE⟩ := List.mem_filter.mp hu
      exact List.mem_filter.mpr ⟨hsub u huV, huE⟩
    have hle := (hnd.subperm hss).length_le
    simpa [hE] using hle

private theorem evenDepthAddresses_zero (t : PlaneTree) (h : 0 < (evenDepthAddresses t).length) :
    (evenDepthAddresses t)[0] = [] := by
  cases t with
  | node ts => simp [evenDepthAddresses]

/-- Nonzero black indices are nonroot addresses. -/
theorem evenDepth_ne_nil (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) : (evenDepthAddresses t)[i] ≠ [] := by
  intro h
  have hnd : (evenDepthAddresses t).Nodup := (PlaneTree.nodup_vertices t).filter _
  have h0 := evenDepthAddresses_zero t (by omega)
  have := (hnd.getElem_inj_iff (i := i) (j := 0) (hi := hi) (hj := by omega)).mp (h.trans h0.symm)
  omega

/-- Indexed form of the contour data at a nonroot black vertex. -/
theorem black_index_data (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) :
    ∃ (s : PlaneTree) (A₀ B : List (List ℕ)),
      t.fringe? (evenDepthAddresses t)[i] = some s ∧
      (contourBlackCorners t).idxOf (evenDepthAddresses t)[i] =
        (A₀.filter fun u => decide (u.length % 2 = 0)).length ∧
      blackCornersRightOf t (evenDepthAddresses t)[i] = B.length ∧
      (A₀.filter fun u => decide (u.length % 2 = 0)).length + 1 + B.length =
        i + ((parityDegrees t).1.take i).sum ∧
      i ≤ (A₀.filter fun u => decide (u.length % 2 = 0)).length + 1 := by
  set v := (evenDepthAddresses t)[i] with hvdef
  have hv : v ∈ evenDepthAddresses t := List.getElem_mem hi
  have hv0 : v ≠ [] := evenDepth_ne_nil t hi0 hi
  obtain ⟨s, hs⟩ : t.IsVertex v :=
    (PlaneTree.mem_vertices_iff t v).mp (List.mem_filter.mp hv).1
  obtain ⟨A₀, B, V, W, hF, -, hR, hV, hsum, hle⟩ := black_split t hv hv0 hs
  have hvE : decide (v.length % 2 = 0) = true := (List.mem_filter.mp hv).2
  have hED : evenDepthAddresses t = V.filter (fun u => decide (u.length % 2 = 0)) ++
      v :: W.filter (fun u => decide (u.length % 2 = 0)) := by
    unfold evenDepthAddresses
    rw [hV, List.filter_append, List.filter_cons]
    simp only [hvE, ↓reduceIte]
  have hnd : (evenDepthAddresses t).Nodup := (PlaneTree.nodup_vertices t).filter _
  set X := V.filter (fun u => decide (u.length % 2 = 0)) with hX
  have hXlt : X.length < (evenDepthAddresses t).length := by rw [hED]; simp
  have hXget : (evenDepthAddresses t)[X.length] = v := by
    simp only [hED, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
  have hXi : X.length = i :=
    (hnd.getElem_inj_iff (hi := hXlt) (hj := hi)).mp (hXget.trans hvdef)
  have htake : (evenDepthAddresses t).take i = X := by
    rw [hED, ← hXi]
    exact List.take_left
  have hHbar : (X.map fun u => fringeRootDegree t u + 1).sum =
      i + ((parityDegrees t).1.take i).sum := by
    rw [sum_map_add_one, hXi, ← htake, List.map_take, (fringeRoots_eq_parityDegrees t).1]
  refine ⟨s, A₀, _, hs, hF, hR, ?_, ?_⟩
  · rw [← hHbar, ← hsum]
  · rw [← hXi]
    exact hle

/-- The white vertices of a fringe subtree at a black vertex are white in the whole tree. -/
theorem whiteCount_fringe_le (t : PlaneTree) {v : List ℕ} (hvE : v.length % 2 = 0)
    {s : PlaneTree} (hs : t.fringe? v = some s) :
    whiteVertexCount s ≤ whiteVertexCount t := by
  unfold whiteVertexCount
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hnd : ((s.vertices.filter fun u => decide (u.length % 2 = 1)).map
      fun u => v ++ u).Nodup :=
    ((PlaneTree.nodup_vertices s).filter _).map (fun a b h => List.append_cancel_left h)
  have hss : ((s.vertices.filter fun u => decide (u.length % 2 = 1)).map fun u => v ++ u) ⊆
      t.vertices.filter fun u => decide (u.length % 2 = 1) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨huV, huO⟩ := List.mem_filter.mp hu
    apply List.mem_filter.mpr
    constructor
    · apply (PlaneTree.mem_vertices_iff t _).mpr
      exact (PlaneTree.isVertex_append_iff t v u).mpr
        ⟨s, hs, (PlaneTree.mem_vertices_iff s u).mp huV⟩
    · simp only [decide_eq_true_eq, List.length_append] at huO ⊢
      omega
  simpa using (hnd.subperm hss).length_le

/-- Black and white counts add up to the size; the root is black. -/
theorem blackCount_add_whiteCount (s : PlaneTree) :
    blackVertexCount s + whiteVertexCount s = s.size ∧ 1 ≤ blackVertexCount s := by
  constructor
  · unfold blackVertexCount whiteVertexCount
    rw [← PlaneTree.length_vertices, List.length_eq_countP_add_countP
      (fun u : List ℕ => decide (u.length % 2 = 0))]
    congr 1
    apply List.countP_congr
    intro u _
    simp only [decide_eq_true_eq]
    omega
  · unfold blackVertexCount
    apply List.countP_pos_iff.mpr
    refine ⟨[], ?_, by simp⟩
    cases s with
    | node ts => simp

end BGW.Laminations.LongCycleFactorization.AuxCorners
