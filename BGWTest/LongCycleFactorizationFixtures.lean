/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.LongCycleFactorization
import BGW.Multitype.TwoType.LongCycleFactorizationAuxFinite

/-! Helpers for the narrow [FerayKortchemski2018] cross-layer checks. -/

@[expose] public section

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal

namespace LongCycleFactorizationFixtures

open BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
open BGW.Combinatorics.NonCrossing
open scoped BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType

private def outDegree (t : BGW.PlaneTree) (u : List ℕ) : ℕ :=
  ((t.fringe? u).map BGW.PlaneTree.rootDegree).getD 0

private theorem outDegree_nil (t : BGW.PlaneTree) :
    outDegree t [] = t.rootDegree := by
  cases t; rfl

private def childDegree (F : ℕ → BGW.PlaneTree) (u : List ℕ) : ℕ :=
  match u with
  | [] => 0
  | i :: v => outDegree (F i) v

private theorem mapIdx_congr {α β : Type*} (ts : List α) (f g : ℕ → α → β)
    (h : ∀ i (hi : i < ts.length), f i ts[i] = g i ts[i]) :
    ts.mapIdx f = ts.mapIdx g := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_mapIdx]
  exact h i (by simpa using hi)

private theorem filter_flatten {α : Type*} (p : α → Bool) (ls : List (List α)) :
    ls.flatten.filter p = (ls.map (List.filter p)).flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [ih]

private theorem mapIdx_const {α β : Type*} (ts : List α) (f : α → β) :
    ts.mapIdx (fun _ x => f x) = ts.map f := by
  induction ts with
  | nil => rfl
  | cons s ts ih => simp [ih]

private theorem map_mapIdx {α β γ : Type*} (ts : List α)
    (f : ℕ → α → β) (g : β → γ) :
    (ts.mapIdx f).map g = ts.mapIdx (fun i x => g (f i x)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_mapIdx]

private theorem prod_filter_blocks (ts : List BGW.PlaneTree) (F : ℕ → BGW.PlaneTree)
    (hF : ∀ i (hi : i < ts.length), F i = ts[i]) (r : ℕ) (hr : r < 2)
    (w : ℕ → ℝ≥0) :
    ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
        fun u => u.length % 2 = r).map fun u => w (childDegree F u)).prod =
      (ts.mapIdx fun i t => (((t.vertices.filter
        fun u => u.length % 2 = (r + 1) % 2)).map
          fun u => w (outDegree (F i) u)).prod).prod := by
  induction ts generalizing F r w with
  | nil => rfl
  | cons s ts ih =>
      have hF0 : F 0 = s := by
        have h := hF 0 (by simp)
        change F 0 = s at h
        exact h
      have hFs : ∀ i (hi : i < ts.length), F (i + 1) = ts[i] := by
        intro i hi
        exact hF (i + 1) (by simpa using hi)
      have hshift :
          ((((ts.mapIdx fun i t => t.vertices.map (List.cons (i + 1))).flatten).filter
              fun u => u.length % 2 = r).map fun u => w (childDegree F u)) =
            ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
              fun u => u.length % 2 = r).map fun u => w (childDegree (F <| · + 1) u)) := by
        rw [filter_flatten, filter_flatten]
        simp only [List.map_flatten, map_mapIdx]
        apply congrArg List.flatten
        apply mapIdx_congr
        intro i hi
        simp only [List.filter_map, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro u hu
        rfl
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
        List.map_append, List.prod_append]
      rw [hshift, ih (fun i => F (i + 1)) hFs r hr w]
      congr 1
      have hfilter : (s.vertices.filter fun u : List ℕ => (0 :: u).length % 2 = r) =
          (s.vertices.filter fun u => u.length % 2 = (r + 1) % 2) := by
        apply List.filter_congr
        intro u hu
        simp only [List.length_cons, decide_eq_decide]
        omega
      rw [hF0]
      simp only [List.filter_map, List.map_map, Function.comp_def]
      rw [hfilter]
      apply congrArg List.prod
      apply List.map_congr_left
      intro u hu
      change w (outDegree (F 0) u) = w (outDegree s u)
      rw [hF0]

private theorem childDegree_eq_outDegree (ts : List BGW.PlaneTree) (i : ℕ)
    (hi : i < ts.length) (u : List ℕ) :
    childDegree (fun j => ts.getD j .leaf) (i :: u) = outDegree (.node ts) (i :: u) := by
  simp only [childDegree, outDegree, BGW.PlaneTree.fringe?_node_cons,
    List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi, Option.bind_some]

private theorem shift_childDegree (ts : List BGW.PlaneTree)
    (u : List ℕ) (hu : u ∈ ((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten)) :
    childDegree (fun j => ts.getD j .leaf) u = outDegree (.node ts) u := by
  obtain ⟨block, hblock, hu⟩ := List.mem_flatten.mp hu
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hblock
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
  exact childDegree_eq_outDegree ts i hi v

/-- The filtered vertex-outdegree products are the parity-degree products. -/
private theorem outDegree_parityDegrees (t : BGW.PlaneTree) (w : ℕ → ℝ≥0) :
    ((t.vertices.filter fun u => u.length % 2 = 0).map
        fun u => w (outDegree t u)).prod = ((parityDegrees t).1.map w).prod ∧
      ((t.vertices.filter fun u => u.length % 2 = 1).map
        fun u => w (outDegree t u)).prod = ((parityDegrees t).2.map w).prod := by
  induction t generalizing w with
  | node ts ih =>
      have hF : ∀ i (hi : i < ts.length), ts.getD i .leaf = ts[i] := by
        intro i hi
        exact List.getD_eq_getElem _ _ hi
      have hblocks (r : ℕ) (hr : r < 2) :
          ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
              fun u => u.length % 2 = r).map fun u => w (outDegree (.node ts) u)).prod =
            (ts.mapIdx fun i s => (((s.vertices.filter
              fun u => u.length % 2 = (r + 1) % 2)).map
                fun u => w (outDegree s u)).prod).prod := by
        rw [show ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
              fun u => u.length % 2 = r).map fun u => w (outDegree (.node ts) u)) =
            ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
              fun u => u.length % 2 = r).map fun u =>
                w (childDegree (fun j => ts.getD j .leaf) u)) from by
          apply List.map_congr_left
          intro u hu
          exact congrArg w (shift_childDegree ts u (List.mem_of_mem_filter hu)).symm]
        rw [prod_filter_blocks ts (fun j => ts.getD j .leaf) hF r hr w]
        apply congrArg List.prod
        apply mapIdx_congr
        intro i hi
        rw [List.getD_eq_getElem _ _ hi]
      constructor
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.map_cons, List.prod_cons,
          parityDegrees_node, List.map_cons, List.prod_cons, outDegree_nil,
          BGW.PlaneTree.rootDegree_node, List.map_map, Function.comp_def,
          List.map_flatten, List.prod_flatten]
        rw [hblocks 0 (by decide)]
        apply congrArg (w ts.length * ·)
        rw [mapIdx_const]
        apply congrArg List.prod
        apply List.map_congr_left
        intro s hs
        simpa only [Function.comp_def, Nat.zero_add, Nat.one_mod] using (ih s hs w).2
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, parityDegrees_node, List.map_map,
          Function.comp_def, List.map_flatten, List.prod_flatten]
        rw [ite_eq_right (by decide), hblocks 1 (by decide)]
        rw [mapIdx_const]
        apply congrArg List.prod
        apply List.map_congr_left
        intro s hs
        simpa only [Function.comp_def, Nat.add_mod, Nat.one_mod, Nat.mod_self,
          Nat.zero_add] using (ih s hs w).1


/-- The nonroot even-degree product, without isolating a zero-degree factor. -/
private theorem outDegree_parityDegrees_tail (t : BGW.PlaneTree) (w : ℕ → ℝ≥0) :
    (((t.vertices.filter fun u => u.length % 2 = 0).tail.map
      fun u => w (outDegree t u))).prod = ((parityDegrees t).1.tail.map w).prod := by
  cases t with
  | node ts =>
    have hF : ∀ i (hi : i < ts.length), ts.getD i .leaf = ts[i] := by
      intro i hi
      exact List.getD_eq_getElem _ _ hi
    have hblocks :
        ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).map fun u => w (outDegree (.node ts) u)).prod =
          (ts.mapIdx fun i s => (((s.vertices.filter
            fun u => u.length % 2 = 1)).map fun u => w (outDegree s u)).prod).prod := by
      rw [show ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).map fun u => w (outDegree (.node ts) u)) =
          ((((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).map fun u =>
              w (childDegree (fun j => ts.getD j .leaf) u)) from by
        apply List.map_congr_left
        intro u hu
        exact congrArg w (shift_childDegree ts u (List.mem_of_mem_filter hu)).symm]
      rw [prod_filter_blocks ts (fun j => ts.getD j .leaf) hF 0 (by decide) w]
      apply congrArg List.prod
      apply mapIdx_congr
      intro i hi
      rw [List.getD_eq_getElem _ _ hi]
    simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
      Nat.zero_mod, decide_true, ite_true, List.tail_cons, parityDegrees_node,
      List.map_flatten, List.prod_flatten]
    rw [hblocks, mapIdx_const]
    apply congrArg List.prod
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro s hs
    simpa only [Function.comp_def, Nat.zero_add, Nat.one_mod] using
      (outDegree_parityDegrees s w).2

private theorem getLast_filter_even_root (l : List (List ℕ))
    (h : l.getLast? = some []) :
    (l.filter fun u => decide (u.length % 2 = 0)).getLast? = some [] := by
  induction l using List.reverseRecOn with
  | nil => simp at h
  | append_singleton l a =>
    simp at h
    subst a
    simp

private theorem getLast_blackCorners {n : ℕ} (hn : 1 ≤ n)
    (t : {t : BGW.PlaneTree // t.size = n + 1}) :
    (contourBlackCorners t.1).getLast? = some [] := by
  apply getLast_filter_even_root
  rw [List.getLast?_tail, BGW.PlaneTree.getLast?_vertexContour]
  have hlen : t.1.vertexContour.length ≠ 1 := by
    rw [BGW.PlaneTree.length_vertexContour, t.2]
    omega
  rw [ite_eq_right hlen]

private theorem blackCorner_last {n : ℕ} (hn : 1 ≤ n)
    (t : {t : BGW.PlaneTree // t.size = n + 1}) :
    contourBlackCorner t ⟨n - 1, by omega⟩ = [] := by
  have hne : contourBlackCorners t.1 ≠ [] := by
    intro h
    have hlen := length_contourBlackCorners t
    rw [h] at hlen
    simp at hlen
    omega
  have h := getLast_blackCorners hn t
  rw [List.getLast?_eq_getLast_of_ne_nil hne] at h
  have h' := Option.some.inj h
  change (contourBlackCorners t.1)[n - 1]'(by
    simp only [length_contourBlackCorners t]
    omega) = []
  simpa only [List.getLast_eq_getElem, length_contourBlackCorners t,
    Nat.add_sub_cancel] using h'

private theorem blackCorner_mem_filter {n : ℕ}
    (t : {t : BGW.PlaneTree // t.size = n + 1}) (i : Fin n) :
    contourBlackCorner t i ∈
      (t.1.vertices.filter fun u => decide (u.length % 2 = 0)).toFinset := by
  classical
  rw [List.mem_toFinset, List.mem_filter]
  have hm : contourBlackCorner t i ∈ contourBlackCorners t.1 := List.get_mem _ _
  have hm' := List.mem_filter.mp hm
  have hv := (BGW.PlaneTree.mem_vertexContour_iff t.1 _).mp
    (List.mem_of_mem_tail hm'.1)
  exact ⟨(BGW.PlaneTree.mem_vertices_iff t.1 _).mpr hv, hm'.2⟩

private theorem outDegree_eq_of_fringe (t : BGW.PlaneTree) (u : List ℕ)
    (s : BGW.PlaneTree) (hs : t.fringe? u = some s) :
    outDegree t u = s.rootDegree := by
  simp [outDegree, hs]

private theorem whiteCorner_mem_filter {n : ℕ}
    (t : {t : BGW.PlaneTree // t.size = n + 1}) (i : Fin n) :
    contourWhiteCorner t i ∈
      (t.1.vertices.filter fun u => decide (u.length % 2 = 1)).toFinset := by
  classical
  rw [List.mem_toFinset, List.mem_filter]
  have hm : contourWhiteCorner t i ∈ contourWhiteCorners t.1 := by
    apply List.mem_rotate.mp
    exact List.get_mem _ _
  have hm' := List.mem_filter.mp hm
  have hv := (BGW.PlaneTree.mem_vertexContour_iff t.1 _).mp
    (List.mem_of_mem_tail hm'.1)
  exact ⟨(BGW.PlaneTree.mem_vertices_iff t.1 _).mpr hv, hm'.2⟩

/-- Complementary block weights are products over the white degrees, shifted by one. -/
theorem blockWeight_whiteDegrees {n : ℕ} (P : NonCrossingPartition n) (w : ℕ → ℝ≥0) :
    blockWeight w (krewerasComplement P) =
      ((parityDegrees (blackCornerDualTreeEquiv n P).1).2.map fun d => w (d + 1)).prod := by
  classical
  let t := blackCornerDualTreeEquiv n P
  calc
    blockWeight w (krewerasComplement P) =
        ∏ u ∈ (t.1.vertices.filter fun u => decide (u.length % 2 = 1)).toFinset,
          w (outDegree t.1 u + 1) := by
      unfold blockWeight
      apply Finset.prod_bij (fun B hB => contourWhiteCorner t
        (B.min' ((krewerasComplement P).1.nonempty_of_mem_parts hB)))
      · intro B hB
        exact whiteCorner_mem_filter t _
      · intro B₁ h₁ B₂ h₂ heq
        let i := B₁.min' ((krewerasComplement P).1.nonempty_of_mem_parts h₁)
        let j := B₂.min' ((krewerasComplement P).1.nonempty_of_mem_parts h₂)
        have hj : j ∈ (krewerasComplement P).1.part i :=
          ((blackCornerDualTreeEquiv_degrees P).2.1 i j).mpr heq
        have hpart : (krewerasComplement P).1.part i = B₁ :=
          (krewerasComplement P).1.part_eq_of_mem h₁ (B₁.min'_mem _)
        exact (krewerasComplement P).1.eq_of_mem_parts h₁ h₂
          (hpart ▸ hj) (B₂.min'_mem _)
      · intro u hu
        have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu)
        have hv := (BGW.PlaneTree.mem_vertices_iff t.1 u).mp hu'.1
        have hu0 : u ≠ [] := by
          intro h
          subst u
          simp at hu'
        have hm : u ∈ contourWhiteCorners t.1 := by
          rw [contourWhiteCorners, List.mem_filter]
          have hcont := (BGW.PlaneTree.mem_vertexContour_iff t.1 u).mpr hv
          cases hc : t.1.vertexContour with
          | nil => exact (BGW.PlaneTree.vertexContour_ne_nil t.1 hc).elim
          | cons a l =>
            have hhead := BGW.PlaneTree.head?_vertexContour t.1
            simp only [hc, List.head?_cons, Option.some.injEq] at hhead
            subst a
            simp only [hc, List.mem_cons] at hcont
            exact ⟨hcont.resolve_left hu0, by simp [hu'.2]⟩
        have hmrot : u ∈ (contourWhiteCorners t.1).rotate 1 := List.mem_rotate.mpr hm
        obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hmrot
        let i : Fin n := ⟨k, by
          rw [List.length_rotate, length_contourWhiteCorners] at hk
          exact hk⟩
        let B := (krewerasComplement P).1.part i
        have hB : B ∈ (krewerasComplement P).1.parts :=
          (krewerasComplement P).1.part_mem.mpr (Finset.mem_univ i)
        refine ⟨B, hB, ?_⟩
        let j := B.min' ((krewerasComplement P).1.nonempty_of_mem_parts hB)
        have hj : j ∈ (krewerasComplement P).1.part i := B.min'_mem _
        have hc : contourWhiteCorner t i = contourWhiteCorner t j :=
          ((blackCornerDualTreeEquiv_degrees P).2.1 i j).mp hj
        rw [← hc]
        change ((contourWhiteCorners t.1).rotate 1)[k] = u
        exact hku
      · intro B hB
        let i := B.min' ((krewerasComplement P).1.nonempty_of_mem_parts hB)
        have hpart : (krewerasComplement P).1.part i = B :=
          (krewerasComplement P).1.part_eq_of_mem hB (B.min'_mem _)
        obtain ⟨s, hs, hcard⟩ := (blackCornerDualTreeEquiv_degrees P).2.2 i
        have hout : outDegree t.1 (contourWhiteCorner t i) = s.rootDegree :=
          outDegree_eq_of_fringe t.1 _ s hs
        apply congrArg w
        calc
          B.card = ((krewerasComplement P).1.part i).card := congrArg Finset.card hpart.symm
          _ = s.rootDegree + 1 := hcard
          _ = outDegree t.1 (contourWhiteCorner t i) + 1 := by rw [hout]
    _ = ((t.1.vertices.filter fun u => decide (u.length % 2 = 1)).map
          fun u => w (outDegree t.1 u + 1)).prod := by
      apply List.prod_toFinset
      exact (BGW.PlaneTree.nodup_vertices t.1).filter _
    _ = ((parityDegrees t.1).2.map fun d => w (d + 1)).prod :=
      (outDegree_parityDegrees t.1 fun d => w (d + 1)).2


/-- Block weights are the shifted black-tail products times the ordinary root factor. -/
theorem blockWeight_blackDegrees {n : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) (w : ℕ → ℝ≥0) :
    blockWeight w P = w (blackCornerDualTreeEquiv n P).1.rootDegree *
      ((parityDegrees (blackCornerDualTreeEquiv n P).1).1.tail.map fun d => w (d + 1)).prod := by
  classical
  let t := blackCornerDualTreeEquiv n P
  let S := (t.1.vertices.filter fun u => decide (u.length % 2 = 0)).toFinset
  calc
    blockWeight w P = ∏ u ∈ S, if u = [] then w t.1.rootDegree else w (outDegree t.1 u + 1) := by
      unfold blockWeight
      apply Finset.prod_bij (fun B hB => contourBlackCorner t
        (B.min' (P.1.nonempty_of_mem_parts hB)))
      · intro B hB
        exact blackCorner_mem_filter t _
      · intro B₁ h₁ B₂ h₂ heq
        let i := B₁.min' (P.1.nonempty_of_mem_parts h₁)
        let j := B₂.min' (P.1.nonempty_of_mem_parts h₂)
        have hm := mem_blackCornerPartitionOfTree_part_iff t i j
        rw [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at hm
        have hj : j ∈ P.1.part i := hm.mpr heq
        have hpart : P.1.part i = B₁ := P.1.part_eq_of_mem h₁ (B₁.min'_mem _)
        exact P.1.eq_of_mem_parts h₁ h₂ (hpart ▸ hj) (B₂.min'_mem _)
      · intro u hu
        have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu)
        by_cases hu0 : u = []
        · subst u
          let last : Fin n := ⟨n - 1, by omega⟩
          let B := P.1.part last
          have hB : B ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ last)
          refine ⟨B, hB, ?_⟩
          let j := B.min' (P.1.nonempty_of_mem_parts hB)
          have hm := mem_blackCornerPartitionOfTree_part_iff t last j
          rw [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at hm
          have hc : contourBlackCorner t last = contourBlackCorner t j := hm.mp (B.min'_mem _)
          change contourBlackCorner t j = []
          rw [← hc, blackCorner_last hn t]
        · have hv := (BGW.PlaneTree.mem_vertices_iff t.1 u).mp hu'.1
          have hm : u ∈ contourBlackCorners t.1 := by
            rw [contourBlackCorners, List.mem_filter]
            have hcont := (BGW.PlaneTree.mem_vertexContour_iff t.1 u).mpr hv
            cases hc : t.1.vertexContour with
            | nil => exact (BGW.PlaneTree.vertexContour_ne_nil t.1 hc).elim
            | cons a l =>
              have hhead := BGW.PlaneTree.head?_vertexContour t.1
              simp only [hc, List.head?_cons, Option.some.injEq] at hhead
              subst a
              simp only [hc, List.mem_cons] at hcont
              exact ⟨hcont.resolve_left hu0, by simp [hu'.2]⟩
          obtain ⟨k, hk, hku⟩ := List.getElem_of_mem hm
          let i : Fin n := ⟨k, by rw [length_contourBlackCorners] at hk; exact hk⟩
          let B := P.1.part i
          have hB : B ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ i)
          refine ⟨B, hB, ?_⟩
          let j := B.min' (P.1.nonempty_of_mem_parts hB)
          have hj : j ∈ P.1.part i := B.min'_mem _
          have hm := mem_blackCornerPartitionOfTree_part_iff t i j
          rw [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at hm
          have hc : contourBlackCorner t i = contourBlackCorner t j := hm.mp hj
          rw [← hc]
          change (contourBlackCorners t.1)[k] = u
          exact hku
      · intro B hB
        let i := B.min' (P.1.nonempty_of_mem_parts hB)
        have hpart : P.1.part i = B := P.1.part_eq_of_mem hB (B.min'_mem _)
        by_cases hi : contourBlackCorner t i = []
        · change w B.card = if contourBlackCorner t i = [] then w t.1.rootDegree
            else w (outDegree t.1 (contourBlackCorner t i) + 1)
          rw [ite_eq_left hi]
          let last : Fin n := ⟨n - 1, by omega⟩
          have hm := mem_blackCornerPartitionOfTree_part_iff t i last
          rw [blackCornerPartitionOfTree_blackCornerDualTreeEquiv P] at hm
          have hlast : last ∈ P.1.part i := hm.mpr (hi.trans (blackCorner_last hn t).symm)
          have hblocks : P.1.part i = P.1.part last :=
            P.1.eq_of_mem_parts (P.1.part_mem.mpr (Finset.mem_univ i))
              (P.1.part_mem.mpr (Finset.mem_univ last)) hlast (P.1.mem_part (Finset.mem_univ last))
          apply congrArg w
          calc
            B.card = (P.1.part i).card := congrArg Finset.card hpart.symm
            _ = (P.1.part last).card := congrArg Finset.card hblocks
            _ = t.1.rootDegree := (blackCornerDualTreeEquiv_rootDegree hn P).symm
        · change w B.card = if contourBlackCorner t i = [] then w t.1.rootDegree
            else w (outDegree t.1 (contourBlackCorner t i) + 1)
          rw [ite_eq_right hi]
          obtain ⟨s, hs, hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 i hi
          have hout : outDegree t.1 (contourBlackCorner t i) = s.rootDegree :=
            outDegree_eq_of_fringe t.1 _ s hs
          apply congrArg w
          calc
            B.card = (P.1.part i).card := congrArg Finset.card hpart.symm
            _ = s.rootDegree + 1 := hcard
            _ = outDegree t.1 (contourBlackCorner t i) + 1 := by rw [hout]
    _ = ((t.1.vertices.filter fun u => decide (u.length % 2 = 0)).map
          fun u => if u = [] then w t.1.rootDegree else w (outDegree t.1 u + 1)).prod := by
      apply List.prod_toFinset
      exact (BGW.PlaneTree.nodup_vertices t.1).filter _
    _ = w t.1.rootDegree *
        (((t.1.vertices.filter fun u => decide (u.length % 2 = 0)).tail.map
          fun u => w (outDegree t.1 u + 1))).prod := by
      rcases t with ⟨tree, ht⟩
      cases tree with
      | node ts =>
        simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, List.map_cons, List.prod_cons,
          List.tail_cons, ↓reduceIte]
        apply congrArg (w (BGW.PlaneTree.node ts).rootDegree * ·)
        apply congrArg List.prod
        apply List.map_congr_left
        intro u hu
        rw [ite_eq_right]
        intro h
        subst u
        have hn := (BGW.PlaneTree.nodup_vertices (.node ts)).filter
          (fun u => decide (u.length % 2 = 0))
        simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.nodup_cons] at hn
        exact hn.1 hu
    _ = w t.1.rootDegree * ((parityDegrees t.1).1.tail.map fun d => w (d + 1)).prod := by
      rw [outDegree_parityDegrees_tail t.1 fun d => w (d + 1)]

end LongCycleFactorizationFixtures

/-! Independent finite check of the `(2,3,5,7)` Borel weights: each of the three size-`(2,2)` cells
has weight `2100` and the normalizer is `6300` (moved from the narrow consumer for file size). -/

namespace BGW.Multitype.TwoType.LongCycleFactorization

open BGW.Combinatorics.NonCrossing
open scoped BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType

example :
    (∀ t : CountCell .even 2 2,
      rootTwoTypeWeight
        (Function.update (borelWeights 2 3 5 7) .even
          (degreeShift ((borelWeights 2 3 5 7) .even)))
        (borelWeights 2 3 5 7) t = 2100) ∧
      rootCountNormalizer
        (Function.update (borelWeights 2 3 5 7) .even
          (degreeShift ((borelWeights 2 3 5 7) .even)))
        (borelWeights 2 3 5 7) .even 2 2 = 6300 := by
  have hw (t : CountCell .even 2 2) :
      rootTwoTypeWeight
        (Function.update (borelWeights 2 3 5 7) .even
          (degreeShift ((borelWeights 2 3 5 7) .even)))
        (borelWeights 2 3 5 7) t = 2100 := by
    rcases LongCycleFactorizationAuxFinite.cell_two_two_cases t with rfl | rfl | rfl <;>
      norm_num [LongCycleFactorizationAuxFinite.pathCell,
        LongCycleFactorizationAuxFinite.forkLeftCell, LongCycleFactorizationAuxFinite.forkRightCell,
        LongCycleFactorizationAuxFinite.pathFour, LongCycleFactorizationAuxFinite.forkLeftFour,
        LongCycleFactorizationAuxFinite.forkRightFour, rootTwoTypeWeight, borelWeights, borelWeight]
  have hnorm : rootCountNormalizer
      (Function.update (borelWeights 2 3 5 7) .even
        (degreeShift ((borelWeights 2 3 5 7) .even)))
      (borelWeights 2 3 5 7) .even 2 2 = 6300 := by
    rw [rootCountNormalizer, ← Equiv.sum_comp LongCycleFactorizationAuxFinite.cellTwoTwoEquiv.symm]
    norm_num [LongCycleFactorizationAuxFinite.cellTwoTwoEquiv,
      LongCycleFactorizationAuxFinite.pathCell, LongCycleFactorizationAuxFinite.forkLeftCell,
      LongCycleFactorizationAuxFinite.forkRightCell, LongCycleFactorizationAuxFinite.pathFour,
      LongCycleFactorizationAuxFinite.forkLeftFour, LongCycleFactorizationAuxFinite.forkRightFour,
      Fin.sum_univ_three, rootTwoTypeWeight, borelWeights, borelWeight]
  exact ⟨hw, hnorm⟩

end BGW.Multitype.TwoType.LongCycleFactorization
