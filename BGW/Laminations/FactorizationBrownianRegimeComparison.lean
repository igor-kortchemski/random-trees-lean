/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.FactorizationBrownianRegime
import BGW.Multitype.TwoType.LongCycleFactorization
import BGW.Multitype.TwoType.LongCycleFactorizationAuxFinite

/-!
# Comparison of the [FerayKortchemski2018] prefix and shifted-root laws

The private arithmetic and degree-product helpers below are reproduced from
`BGWTest/LongCycleFactorizationFixtures.lean` and `BGWTest/LongCycleFactorizationNarrow.lean`.
A library module cannot import those consumer modules; the attribution records their origin.
-/

public section

open BGW BGW.Combinatorics
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal

namespace BGW.Laminations.LongCycleFactorization

open BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType BGW.Multitype.TwoType.LongCycleFactorization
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
private theorem blockWeight_whiteDegrees {n : ℕ}
    (P : NonCrossingPartition n) (w : ℕ → ℝ≥0) :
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
private theorem blockWeight_blackDegrees {n : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) (w : ℕ → ℝ≥0) :
    blockWeight w P = w (blackCornerDualTreeEquiv n P).1.rootDegree *
      ((parityDegrees (blackCornerDualTreeEquiv n P).1).1.tail.map fun d => w (d + 1)).prod := by
  classical
  let t := blackCornerDualTreeEquiv n P
  let S := (t.1.vertices.filter fun u => decide (u.length % 2 = 0)).toFinset
  calc
    blockWeight w P = ∏ u ∈ S,
        if u = [] then w t.1.rootDegree else w (outDegree t.1 u + 1) := by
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

private theorem parityLengthFilterBlocks (ts : List PlaneTree) (r : ℕ) (hr : r < 2)
    (f : ℕ → ℕ) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).length =
    (ts.map fun t => ((t.vertices.filter
      fun u => u.length % 2 = (r + 1) % 2)).length).sum := by
  induction ts generalizing r f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
        List.length_append, List.map_cons, List.sum_cons]
      rw [ih r hr fun i => f (i + 1)]
      congr 1
      simp only [List.filter_map, Function.comp_def, List.length_map, List.length_cons]
      apply congrArg List.length
      apply List.filter_congr
      intro u hu
      simp only [decide_eq_decide]
      omega

private theorem parityLengthFilterVertices (t : PlaneTree) :
    (t.vertices.filter fun u => u.length % 2 = 0).length = (parityDegrees t).1.length ∧
      (t.vertices.filter fun u => u.length % 2 = 1).length = (parityDegrees t).2.length := by
  induction t with
  | node ts ih =>
      constructor
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.length_cons, parityDegrees_node,
          List.length_flatten]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (0 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parityLengthFilterBlocks ts 0 (by decide) id
        rw [hb]
        simp only [Nat.zero_add, Nat.one_mod, List.map_map, Function.comp_def]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).2
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_eq_true_eq, parityDegrees_node, List.length_flatten]
        rw [ite_eq_right (by decide)]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 1).length =
          (ts.map fun t => ((t.vertices.filter
            fun u => u.length % 2 = (1 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parityLengthFilterBlocks ts 1 (by decide) id
        rw [hb]
        norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
        simp only [List.map_map, Function.comp_def]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).1

private theorem blackVertexCount_eq_parity_length (t : PlaneTree) :
    blackVertexCount t = (parityDegrees t).1.length := by
  rw [blackVertexCount, List.countP_eq_length_filter]
  exact (parityLengthFilterVertices t).1

private theorem whiteVertexCount_eq_parity_length (t : PlaneTree) :
    whiteVertexCount t = (parityDegrees t).2.length := by
  rw [whiteVertexCount, List.countP_eq_length_filter]
  exact (parityLengthFilterVertices t).2

private theorem blackVertexCount_eq_count (t : PlaneTree) :
    blackVertexCount t = count (⟨t, .even⟩ : TwoTypeTree) .even := by
  rw [blackVertexCount_eq_parity_length, count_mk_even_even]

private theorem whiteVertexCount_eq_count (t : PlaneTree) :
    whiteVertexCount t = count (⟨t, .even⟩ : TwoTypeTree) .odd := by
  rw [whiteVertexCount_eq_parity_length, count_mk_even_odd]

private theorem borelWeight_factorizationWeight (a b : ℝ≥0) (i : ℕ) :
    borelWeight a b i = a * b ^ i * factorizationWeight (i + 1) := by
  simp [borelWeight, factorizationWeight, mul_div_assoc]

private theorem prefixPartitionLaw_map_blackCornerDualTreeEquiv_apply {n K : ℕ}
    (hF : Nonempty (MinimalFactorization (finRotate n))) (P : NonCrossingPartition n) :
    (prefixPartitionLaw n K hF).map (fun Q =>
        (⟨(blackCornerDualTreeEquiv n Q).1, .even⟩ : TwoTypeTree))
      (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree) =
        prefixPartitionLaw n K hF P := by
  classical
  apply LongCycleFactorizationAuxFinite.map_apply_of_injective
  intro Q R h
  apply (blackCornerDualTreeEquiv n).injective
  apply Subtype.ext
  exact congrArg TwoTypeTree.tree h

private theorem rootCountPMF_map_val_apply {rootW w : VertexType → ℕ → ℝ≥0}
    {N A : ℕ} (hR : 0 < rootCountNormalizer rootW w .even N A)
    (t : CountCell .even N A) :
    (rootCountPMF rootW w .even N A hR).map (fun s : CountCell .even N A => s.1) t.1 =
      rootCountPMF rootW w .even N A hR t := by
  classical
  exact LongCycleFactorizationAuxFinite.map_apply_of_injective Subtype.val_injective _ t

private noncomputable def fiberCellEquiv {n K : ℕ} (hKn : K < n) :
    {P : NonCrossingPartition n // blockCount P = n - K} ≃
      CountCell .even (n - K) (K + 1) := by
  classical
  let toCell : {P : NonCrossingPartition n // blockCount P = n - K} →
      CountCell .even (n - K) (K + 1) := fun P =>
    ⟨⟨(blackCornerDualTreeEquiv n P.1).1, .even⟩, rfl, by
      rw [← blackVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).1, P.2], by
      rw [← whiteVertexCount_eq_count, (blackCornerDualTreeEquiv_counts (by omega) P.1).2]
      have hc := blockCount_krewerasComplement (n := n) (by omega) P.1
      omega⟩
  let ofCell : CountCell .even (n - K) (K + 1) →
      {P : NonCrossingPartition n // blockCount P = n - K} := fun t =>
    ⟨(blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := by
        simpa only [size] using countCell_size t
      omega⟩, by
      let P := (blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩
      have hc := blackCornerDualTreeEquiv_counts (n := n) (by omega) P
      simp only [P, Equiv.apply_symm_apply] at hc
      change blockCount P = n - K
      rw [← hc.1, blackVertexCount_eq_count]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.1⟩
  exact
    { toFun := toCell
      invFun := ofCell
      left_inv := by
        intro P
        apply Subtype.ext
        exact (blackCornerDualTreeEquiv n).symm_apply_apply P.1
      right_inv := by
        intro t
        apply Subtype.ext
        apply TwoTypeTree.ext
        · change ((blackCornerDualTreeEquiv n) ((blackCornerDualTreeEquiv n).symm _)).1 = t.1.tree
          rw [Equiv.apply_symm_apply]
        · exact t.2.1.symm }

private theorem borelWeight_prod (a b : ℝ≥0) (l : List ℕ) :
    (l.map (borelWeight a b)).prod =
      a ^ l.length * b ^ l.sum * (l.map fun i => factorizationWeight (i + 1)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih,
        borelWeight_factorizationWeight]
      ring

/-- Evaluation of the finite bitype law at a tree in the prescribed count cell. -/
private theorem borel_prop_bitype_apply {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc) {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K < n)
    (hF : Nonempty (MinimalFactorization (finRotate n)))
    (t : CountCell .even (n - K) (K + 1)) :
    rootCountPMF
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
      (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn) t =
    prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := countCell_size t
      omega⟩) := by
  classical
  let c : ℝ≥0 := aBullet ^ (n - K) * bBullet ^ K *
    aCirc ^ (K + 1) * bCirc ^ (n - K - 1)
  let C : ℝ≥0 := ((Nat.factorial K : ℝ≥0) * (Nat.factorial (n - K - 1) : ℝ≥0)) /
    (n : ℝ≥0) ^ (n - 2)
  let d : ℝ≥0 := c / C
  have hC : 0 < C := by
    have hn : (0 : ℝ≥0) < n := by exact_mod_cast (show 0 < n by omega)
    dsimp [C]
    positivity
  have hCd : d * C = c := by
    dsimp [d]
    exact div_mul_cancel₀ c hC.ne'
  have hfactor (t : CountCell .even (n - K) (K + 1)) :
      (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 : ℝ≥0∞) =
        (d : ℝ≥0∞) * prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm
          ⟨t.1.tree, by
            have ht : t.1.tree.size = (n - K) + (K + 1) := by
              simpa only [size] using countCell_size t
            omega⟩) := by
    let s : {u : PlaneTree // u.size = n + 1} := ⟨t.1.tree, by
      have ht : t.1.tree.size = (n - K) + (K + 1) := by
        simpa only [size] using countCell_size t
      omega⟩
    let P := (blackCornerDualTreeEquiv n).symm s
    have hd : blackCornerDualTreeEquiv n P = s := (blackCornerDualTreeEquiv n).apply_symm_apply s
    have hroot : 0 < s.1.rootDegree := by
      rw [← hd, blackCornerDualTreeEquiv_rootDegree (by omega) P]
      exact Finset.card_pos.mpr (P.1.nonempty_of_mem_parts
        (P.1.part_mem.mpr (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))))
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hroot.ne'
    let B := (parityDegrees t.1.tree).1.tail
    let W := (parityDegrees t.1.tree).2
    have hhead := parityDegrees_fst_eq_cons t.1.tree
    have hBN : (parityDegrees t.1.tree).1.length = n - K := by
      rw [← count_mk_even_even]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.1
    have hWK : W.length = K + 1 := by
      rw [← count_mk_even_odd]
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot]
      exact t.2.2.2
    have hBlen : B.length + 1 = n - K := by
      rw [hhead, List.length_cons] at hBN
      simpa only [B] using hBN
    have hBsum : i + B.sum = K := by
      have hs : t.1.tree.rootDegree + B.sum = W.length := by
        have hh := congrArg List.sum hhead
        simp only [List.sum_cons] at hh
        rw [(parityDegrees_sums t.1.tree).1] at hh
        exact hh.symm
      rw [show t.1.tree.rootDegree = i + 1 from hi, hWK] at hs
      omega
    have hWsum : W.sum + 1 = n - K := by
      exact (parityDegrees_sums t.1.tree).2.trans hBN
    have hb := blockWeight_blackDegrees (by omega) P factorizationWeight
    have hw := blockWeight_whiteDegrees P factorizationWeight
    rw [hd] at hb hw
    change blockWeight factorizationWeight P = factorizationWeight t.1.tree.rootDegree *
      (B.map fun j => factorizationWeight (j + 1)).prod at hb
    change blockWeight factorizationWeight (krewerasComplement P) =
      (W.map fun j => factorizationWeight (j + 1)).prod at hw
    have hweight : rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 =
        d * (C * blockWeight factorizationWeight P *
          blockWeight factorizationWeight (krewerasComplement P)) := by
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [← htroot, rootTwoTypeWeight_mk_even, Function.update_self]
      change s.1.rootDegree = i + 1 at hi
      rw [hi, degreeShift_succ]
      simp only [borelWeights]
      rw [borelWeight_factorizationWeight]
      change aBullet * bBullet ^ i * factorizationWeight (i + 1) *
        ((B.map (borelWeight aBullet bBullet)).prod *
          (W.map (borelWeight aCirc bCirc)).prod) = _
      rw [borelWeight_prod, borelWeight_prod, hb, hw]
      change s.1.rootDegree = i + 1 at hi
      rw [hi]
      have ha : aBullet * aBullet ^ B.length = aBullet ^ (n - K) := by
        calc
          _ = aBullet ^ (B.length + 1) := by rw [pow_succ]; ac_rfl
          _ = _ := by rw [hBlen]
      have hp : bBullet ^ i * bBullet ^ B.sum = bBullet ^ K := by
        calc
          _ = bBullet ^ (i + B.sum) := (pow_add _ _ _).symm
          _ = bBullet ^ K := by rw [hBsum]
      have hq : bCirc ^ W.sum = bCirc ^ (n - K - 1) := by
        exact congrArg (fun k => bCirc ^ k) (by omega)
      calc
        _ = (aBullet * aBullet ^ B.length) * (bBullet ^ i * bBullet ^ B.sum) *
            (aCirc ^ W.length * bCirc ^ W.sum) * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by ring
        _ = c * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by
          rw [ha, hp, hWK, hq]
          dsimp [c]
          ring
        _ = d * (C * (factorizationWeight (i + 1) *
              (B.map fun j => factorizationWeight (j + 1)).prod) *
              (W.map fun j => factorizationWeight (j + 1)).prod) := by
          rw [← hCd]
          ring
    have hP : blockCount P = n - K := by
      have hc := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).1
      rw [hd, blackVertexCount_eq_count] at hc
      have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 :=
        TwoTypeTree.ext rfl t.2.1.symm
      rw [htroot] at hc
      exact hc.symm.trans t.2.2.1
    have hprefix : prefixPartitionLaw n K hF P =
        (((C * blockWeight factorizationWeight P *
          blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞)) := by
      rw [prefixPartitionLaw_apply hK hKn]
      simp only [hP, ↓reduceIte, C]
    have hweightENN : (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) t.1 : ℝ≥0∞) =
        (d : ℝ≥0∞) * prefixPartitionLaw n K hF P := by
      calc
        _ = ((d * (C * blockWeight factorizationWeight P *
            blockWeight factorizationWeight (krewerasComplement P)) : ℝ≥0) : ℝ≥0∞) :=
          congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hweight
        _ = (d : ℝ≥0∞) * ((C * blockWeight factorizationWeight P *
            blockWeight factorizationWeight (krewerasComplement P) : ℝ≥0) : ℝ≥0∞) := by
          simp only [ENNReal.coe_mul]
        _ = (d : ℝ≥0∞) * prefixPartitionLaw n K hF P := by rw [← hprefix]
    exact hweightENN
  let e := fiberCellEquiv hKn
  have hsum : ∑ P : {P : NonCrossingPartition n // blockCount P = n - K},
      prefixPartitionLaw n K hF P.1 = 1 := by
    have hz : ∑ P : {P : NonCrossingPartition n // ¬ blockCount P = n - K},
        prefixPartitionLaw n K hF P.1 = 0 := by
      apply Finset.sum_eq_zero
      intro P hP
      rw [prefixPartitionLaw_apply hK hKn]
      simp only [P.2, ↓reduceIte]
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun P : NonCrossingPartition n => blockCount P = n - K)
      (prefixPartitionLaw n K hF)
    rw [hz, add_zero] at hsplit
    rw [hsplit]
    simpa only [tsum_fintype] using (PMF.tsum_coe (prefixPartitionLaw n K hF))
  have hnorm : (rootCountNormalizer
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1) : ℝ≥0∞) =
      (d : ℝ≥0∞) := by
    change ((∑ u : CountCell .even (n - K) (K + 1), rootTwoTypeWeight
      (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
        (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
      (borelWeights aBullet bBullet aCirc bCirc) u.1 : ℝ≥0) : ℝ≥0∞) = (d : ℝ≥0∞)
    rw [ENNReal.ofNNReal_finsetSum]
    let V : CountCell .even (n - K) (K + 1) → ℝ≥0∞ := fun u =>
      (rootTwoTypeWeight
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) u.1 : ℝ≥0∞)
    change (∑ u : CountCell .even (n - K) (K + 1), V u) = (d : ℝ≥0∞)
    calc
      (∑ t : CountCell .even (n - K) (K + 1), V t) =
          ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K}, V (e Q) :=
        (Equiv.sum_comp e V).symm
      _ = ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K},
          (d : ℝ≥0∞) * prefixPartitionLaw n K hF Q.1 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hh := hfactor (e Q)
        convert hh using 1
        apply congrArg ((d : ℝ≥0∞) * ·)
        apply congrArg (prefixPartitionLaw n K hF)
        apply Subtype.ext
        exact congrArg Subtype.val ((blackCornerDualTreeEquiv n).symm_apply_apply Q.1).symm
      _ = (d : ℝ≥0∞) * ∑ Q : {Q : NonCrossingPartition n // blockCount Q = n - K},
          prefixPartitionLaw n K hF Q.1 := by rw [Finset.mul_sum]
      _ = (d : ℝ≥0∞) := by rw [hsum, mul_one]
  rw [rootCountPMF_apply, hnorm, hfactor]
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (div_pos (by dsimp [c]; positivity) hC).ne'
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  simpa using (ENNReal.mul_div_mul_left
    (prefixPartitionLaw n K hF ((blackCornerDualTreeEquiv n).symm
      ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩)) 1 hd0 hdt)

/-- The general finite Borel comparison underlying the shifted-root specialization. -/
private theorem borel_prop_bitype {aBullet bBullet aCirc bCirc : ℝ≥0}
    (haBullet : 0 < aBullet) (hbBullet : 0 < bBullet)
    (haCirc : 0 < aCirc) (hbCirc : 0 < bCirc) {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K < n)
    (hF : Nonempty (MinimalFactorization (finRotate n))) :
    (prefixPartitionLaw n K hF).map (fun P =>
        (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree)) =
      (rootCountPMF
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
        (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn)).map
          (fun t : CountCell .even (n - K) (K + 1) => t.1) := by
  classical
  apply PMF.ext
  intro u
  by_cases hu : ∃ t : CountCell .even (n - K) (K + 1), t.1 = u
  · obtain ⟨t, rfl⟩ := hu
    let s : {t : PlaneTree // t.size = n + 1} :=
      ⟨t.1.tree, by
        have ht : t.1.tree.size = (n - K) + (K + 1) := by
          simpa only [size] using countCell_size t
        omega⟩
    let P := (blackCornerDualTreeEquiv n).symm s
    have hs : blackCornerDualTreeEquiv n P = s := (blackCornerDualTreeEquiv n).apply_symm_apply s
    have hPt : (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree) = t.1 := by
      apply TwoTypeTree.ext
      · rw [hs]
      · exact t.2.1.symm
    rw [← hPt, prefixPartitionLaw_map_blackCornerDualTreeEquiv_apply]
    rw [hPt, rootCountPMF_map_val_apply]
    exact (borel_prop_bitype_apply haBullet hbBullet haCirc hbCirc hK hKn hF t).symm
  · have hz : (rootCountPMF
        (Function.update (borelWeights aBullet bBullet aCirc bCirc) .even
          (degreeShift ((borelWeights aBullet bBullet aCirc bCirc) .even)))
        (borelWeights aBullet bBullet aCirc bCirc) .even (n - K) (K + 1)
        (borelRootCountNormalizer_pos haBullet hbBullet haCirc hbCirc hKn)).map
          (fun t : CountCell .even (n - K) (K + 1) => t.1) u = 0 := by
      rw [PMF.map_apply]
      apply ENNReal.tsum_eq_zero.mpr
      intro t
      have h : u ≠ t.1 := by
        intro h
        exact hu ⟨t, h.symm⟩
      simp [h]
    rw [hz, PMF.map_apply]
    apply ENNReal.tsum_eq_zero.mpr
    intro P
    by_cases h : u = (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree)
    · rw [ite_eq_left h]
      have hcount : blockCount P ≠ n - K := by
        intro hc
        apply hu
        have hcomp := blockCount_krewerasComplement (n := n) (by omega) P
        have hb := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).1
        have hw := (blackCornerDualTreeEquiv_counts (n := n) (by omega) P).2
        let t : CountCell .even (n - K) (K + 1) :=
          ⟨⟨(blackCornerDualTreeEquiv n P).1, .even⟩, rfl, by
            rw [← blackVertexCount_eq_count, hb, hc], by
            rw [← whiteVertexCount_eq_count, hw]
            omega⟩
        exact ⟨t, h.symm⟩
      rw [prefixPartitionLaw_apply hK hKn]
      simp [hcount]
    · simp [h]

/-- The exponential Borel scale attached to a subcritical row parameter. -/
private noncomputable def borelExpWeight (p : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (-(p : ℝ)), (Real.exp_pos _).le⟩

private theorem borelExpWeight_pos (p : ℝ≥0) : 0 < borelExpWeight p := by
  change (0 : ℝ) < Real.exp (-(p : ℝ))
  exact Real.exp_pos _

/-- An [FerayKortchemski2018] row is the Borel row with parameters `exp(-p)` and `p * exp(-p)`. -/
private theorem row_eq_borelWeight (p : ℝ≥0) (k : ℕ) :
    row p k = borelWeight (borelExpWeight p) (p * borelExpWeight p) k := by
  apply NNReal.eq
  rw [coe_row]
  simp only [borelWeight, borelExpWeight, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_natCast]
  push_cast
  have hk : (((k : ℝ) + 1) ^ k / (k + 1).factorial) =
      (((k + 1 : ℕ) : ℝ) ^ (k - 1) / k.factorial) := by
    cases k with
    | zero => norm_num
    | succ k =>
        rw [Nat.factorial_succ]
        push_cast
        rw [div_eq_div_iff (by positivity) (by positivity)]
        rw [pow_succ]
        ring
  rw [hk]
  change _ = (↑(borelExpWeight p * (p * borelExpWeight p) ^ k) : ℝ) *
    (((k : ℝ) + 1) ^ (k - 1)) / k.factorial
  rw [show (↑(borelExpWeight p * (p * borelExpWeight p) ^ k) : ℝ) =
    Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k from rfl]
  push_cast
  ring

/-- [FerayKortchemski2018, Proposition 2.5], specialized to the shifted-root rows: the uniform
prefix partition, coded by its dual tree, has the shifted-root conditional law for the
[FerayKortchemski2018]
offspring rows with cell counts `(n - K, K + 1)`; both colour parameters lie in `(0, 1)` since
these counts are positive. -/
theorem prefixPartitionLaw_map_dualTree_eq_shiftedRootCountLaw {n K : ℕ}
    (hK : 1 ≤ K) (hKn : K < n)
    (hF : Nonempty (MinimalFactorization (finRotate n))) :
    (prefixPartitionLaw n K hF).map
        (fun P => (⟨(blackCornerDualTreeEquiv n P).1, .even⟩ : TwoTypeTree)) =
      (BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw n K hKn).map Subtype.val := by
  let pBullet := parameter (n - K) (K + 1) .even
  let pCirc := parameter (n - K) (K + 1) .odd
  let aBullet := borelExpWeight pBullet
  let bBullet := pBullet * aBullet
  let aCirc := borelExpWeight pCirc
  let bCirc := pCirc * aCirc
  have hN : 0 < n - K := by omega
  have hA : 0 < K + 1 := by omega
  have hpBullet : 0 < pBullet := parameter_pos hN hA .even
  have hpCirc : 0 < pCirc := parameter_pos hN hA .odd
  have haBullet : 0 < aBullet := borelExpWeight_pos _
  have haCirc : 0 < aCirc := borelExpWeight_pos _
  have hbBullet : 0 < bBullet := mul_pos hpBullet haBullet
  have hbCirc : 0 < bCirc := mul_pos hpCirc haCirc
  have hrows : rows (n - K) (K + 1) =
      borelWeights aBullet bBullet aCirc bCirc := by
    funext c k
    cases c <;> exact row_eq_borelWeight _ _
  have h := borel_prop_bitype haBullet hbBullet haCirc hbCirc hK hKn hF
  simpa only [BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw, hrows] using h

end BGW.Laminations.LongCycleFactorization
