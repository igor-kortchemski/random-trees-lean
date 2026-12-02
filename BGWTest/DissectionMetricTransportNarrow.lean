/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.MetricTransport

/-!
# Narrow consumer for deterministic dissection metric transport

This consumer exercises the root-aware induced metric, logarithmic approximation bounds,
[CurienHaasKortchemski2015]
boundary equivalence, finite distortion controls and the empty-triangle convergence sequence.
-/

@[expose] public section

noncomputable section

open Metric
open BGW.MetricMeasure
open scoped Topology

namespace BGW.Combinatorics.Dissection

open BGW.PlaneTree

private local instance consumerVertexNonempty (t : PlaneTree) : Nonempty t.Vertex :=
  ⟨⟨[], BGW.PlaneTree.isVertex_nil t⟩⟩

example (t : PlantedTree) : Nonempty (PlantedLeafPoint t) := inferInstance

example (t : PlantedTree) : Fintype (PlantedLeafPoint t) := inferInstance

example (t : PlantedTree) : MetricSpace (PlantedLeafPoint t) := inferInstance

example (t : PlantedTree) (l l' : PlantedLeafPoint t) :
    dist l l' = dist l.1 l'.1 := PlantedLeafPoint.dist_eq t l l'

local notation "cherry" =>
  plantTree (BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf])
local notation "singleton" => plantTree (BGW.PlaneTree.leaf)

example : leafApproximationDist cherry (PlantedLeafPoint.root cherry).1 = 0 := by
  simp

example (v : cherry.1.Vertex) : leafApproximationDist cherry v ≤
    Real.log (Fintype.card (PlantedLeafPoint cherry) : ℝ) / Real.log 2 := by
  apply leafApproximationDist_le_log
  decide

example : GromovHausdorff.ghDist (PlantedLeafPoint cherry) cherry.1.Vertex ≤
    Real.log (Fintype.card (PlantedLeafPoint cherry) : ℝ) / Real.log 2 := by
  apply ghDist_leafTree_le_log
  decide

example : leafApproximationDist singleton (PlantedLeafPoint.root singleton).1 = 0 := by
  simp

example : leafApproximationDist cherry (⟨[0], ⟨_, rfl⟩⟩ : cherry.1.Vertex) = 1 := by
  let v : cherry.1.Vertex := ⟨[0], ⟨_, rfl⟩⟩
  change leafApproximationDist cherry v = 1
  apply le_antisymm
  · calc
      leafApproximationDist cherry v ≤ dist v (PlantedLeafPoint.root cherry).1 :=
        leafApproximationDist_le_dist cherry v (PlantedLeafPoint.root cherry)
      _ = 1 := by
        rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
        norm_num [v, PlantedLeafPoint.root, BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]
  · obtain ⟨l, hl⟩ := exists_dist_eq_leafApproximationDist cherry v
    rw [← hl]
    rcases l with ⟨⟨u, hu⟩, hp⟩
    have hmem := (BGW.PlaneTree.mem_vertices_iff cherry.1 u).mpr hu
    simp [plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.vertices_node,
      BGW.PlaneTree.leaf] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
      norm_num [v, BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]
    · simp [BGW.PlaneTree.IsLeaf, plantTree, BGW.PlaneTree.plant] at hp
      have hsize := congrArg BGW.PlaneTree.size hp
      simp [BGW.PlaneTree.size_node, BGW.PlaneTree.leaf] at hsize
    · rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
      norm_num [v, BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]
    · rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
      norm_num [v, BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]

example (v : singleton.1.Vertex) : leafApproximationDist singleton v ≤
    Real.log (Fintype.card (PlantedLeafPoint singleton) : ℝ) / Real.log 2 := by
  apply leafApproximationDist_le_log
  decide


example : dist (PlantedLeafPoint.root singleton)
    (⟨⟨[0], ⟨_, rfl⟩⟩, Or.inr rfl⟩ : PlantedLeafPoint singleton) = 1 := by
  rw [PlantedLeafPoint.dist_eq, BGW.PlaneTree.dist_vertex_eq_graphDist]
  norm_num [PlantedLeafPoint.root]


example {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [Nonempty X] [CompactSpace X] [Nonempty Y] [CompactSpace Y]
    (e : X ≃ Y) {δ : ℝ} (h : ∀ x y, |dist x y - dist (e x) (e y)| ≤ δ) :
    GromovHausdorff.ghDist X Y ≤ δ / 2 :=
  BGW.MetricMeasure.ghDist_le_half_of_equiv_distortion e h

local notation "E₃" => reflectToClockwise (PolygonDissection.empty 3)

example : Fintype.card (PlantedLeafPoint
    (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror)) = 4 := by
  simpa using card_plantedLeafPoint_clockwiseMirroredDual (n := 3) (by omega) E₃

example : (clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) 0 =
    PlantedLeafPoint.root (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror) := by
  exact clockwiseVertexEquivPlantedDualLeaf_zero _ _

example (v : (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror).1.Vertex) :
    leafApproximationDist (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror) v ≤
      Real.log 4 / Real.log 2 := by
  simpa using leafApproximationDist_clockwiseMirroredDual_le_log (n := 3) (by omega) E₃ v

example :
    GromovHausdorff.ghDist
      (PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror))
      (plantTree (clockwiseSuccessorDualTree (n := 3) (by omega) E₃).mirror).1.Vertex ≤
    Real.log 4 / Real.log 2 := by
  simpa using ghDist_clockwiseMirroredDual_leaves_vertices_le_log (n := 3) (by omega) E₃

private theorem boundary_isLeaf {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    {k : Fin (n + 1)} (hk : k ≠ 0) :
    (plantTree (clockwiseSuccessorDualTree hn D).mirror).1.IsLeaf (clockwiseBoundaryDual hn D k).1 := by
  rw [← clockwiseVertexEquivPlantedDualLeaf_apply hn D k]
  apply ((clockwiseVertexEquivPlantedDualLeaf hn D k).property.resolve_left)
  intro hroot
  apply hk
  apply (clockwiseVertexEquivPlantedDualLeaf hn D).injective
  rw [clockwiseVertexEquivPlantedDualLeaf_zero]
  apply PlantedLeafPoint.ext
  apply Subtype.ext
  exact hroot

private local instance (n : ℕ) (e : Sym2 (Fin (n + 1))) : Decidable (IsBoundary e) := by
  delta IsBoundary
  infer_instance

private local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (a : Dart n) :
    Decidable (IsClockwiseDart D a) := by
  delta IsClockwiseDart
  infer_instance

private local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (e : Sym2 (Fin (n + 1))) :
    Decidable (IsEdge D.dissection e) := by
  delta IsEdge
  infer_instance

private def computedNext {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) : Dart n :=
  let C := (Finset.univ : Finset (Fin (n + 1))).filter
    (fun k : Fin (n + 1) => k ≠ 0 ∧ IsEdge (n := n) D.dissection s(a.2, a.1 + k))
  (a.2, if h : C.Nonempty then a.1 + C.min' h else a.1)

private theorem computedNext_eq {n : ℕ} (D : ClockwiseDissection (n + 1)) :
    computedNext D = clockwiseNextDart D := by
  funext a
  let C := (Finset.univ : Finset (Fin (n + 1))).filter
    (fun k : Fin (n + 1) => k ≠ 0 ∧ IsEdge (n := n) D.dissection s(a.2, a.1 + k))
  let S := {w | w ≠ a.1 ∧ IsEdge D.dissection s(a.2,w)}
  have coord (k : Fin (n + 1)) : k ∈ C ↔ a.1 + k ∈ S := by
    simp [C, S]
  have coord' {w : Fin (n + 1)} (h : w ∈ S) : w - a.1 ∈ C := by
    apply (coord _).mpr
    simpa [add_comm] using h
  refine Prod.ext (by rfl) ?_
  change (if h : C.Nonempty then a.1 + C.min' h else a.1) = clockwiseNextVertex D a.2 a.1
  by_cases h : C.Nonempty
  · rw [dite_eq_left h]
    have hw := (coord _).mp (Finset.min'_mem C h)
    have hS : Set.Nonempty S := ⟨_, hw⟩
    rw [clockwiseNextVertex, dite_eq_left hS]
    let f := fun w : Fin (n + 1) => (w - a.1).val
    let b := Function.argminOn f S hS
    have hb := Function.argminOn_mem f S hS
    have h₁ : C.min' h ≤ b - a.1 := Finset.min'_le C _ (coord' hb)
    have h₂ : b - a.1 ≤ C.min' h := by
      change f b ≤ (C.min' h).val
      simpa [f, add_comm] using Function.argminOn_le f S hw
    have he := congrArg (a.1 + ·) (le_antisymm h₁ h₂)
    change a.1 + C.min' h = b
    simpa [add_comm] using he
  · have hS : ¬ Set.Nonempty S := by
      rintro ⟨w, hw⟩
      exact h ⟨_, coord' hw⟩
    rw [dite_eq_right h, clockwiseNextVertex, dite_eq_right hS]

private def computedFaces {n : ℕ} (D : ClockwiseDissection (n + 1))
    (next : Dart n → Dart n) : Finset (Finset (Dart n)) :=
  ((Finset.univ : Finset (Dart n)).filter (IsClockwiseDart D)).image fun a =>
    (List.iterate next a (Fintype.card (Dart n))).toFinset

private theorem computedFaces_eq {n : ℕ} (D : ClockwiseDissection (n + 1))
    (next : Dart n → Dart n) (hnext : next = clockwiseNextDart D) :
    computedFaces D next = (clockwiseDarts D).image (clockwiseFaceOf D) := by
  unfold computedFaces clockwiseFaceOf
  rw [hnext]
  congr 1
  ext a
  simp

private abbrev Raw (n : ℕ) := Finset (Dart n) ⊕ Fin (n + 1)

private def rawConnect {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) (x : Raw n) : Prop :=
  match x with
  | .inl F => s(a.1, a.2) ∈ D.dissection.diagonals ∧ (a.2, a.1) ∈ F
  | .inr k => a = (k, k - 1)

private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) (x : Raw n) :
    Decidable (rawConnect D a x) :=
  match x with
  | .inl F => inferInstanceAs
    (Decidable (s(a.1, a.2) ∈ D.dissection.diagonals ∧ (a.2, a.1) ∈ F))
  | .inr k => inferInstanceAs (Decidable (a = (k, k - 1)))

private def rawAdj {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : Raw n) : Prop :=
  match x, y with
  | .inl F, _ => ∃ a ∈ F, rawConnect D a y
  | .inr _, .inl F => ∃ a ∈ F, rawConnect D a x
  | .inr _, .inr _ => False

private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : Raw n) :
    Decidable (rawAdj D x y) :=
  match x, y with
  | .inl F, y => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a y))
  | .inr k, .inl F => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a (.inr k)))
  | .inr _, .inr _ => isFalse id

private def isChild (p u : List ℕ) : Prop := u = p ++ [u.getLastD 0]

private local instance (p u : List ℕ) : Decidable (isChild p u) := by
  delta isChild
  infer_instance

private theorem isChild_append (p : List ℕ) (i : ℕ) : isChild p (p ++ [i]) := by
  simp [isChild]

private def rawOrder {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
    (x y : Raw n) (a : Dart n) (F : Finset (Dart n)) : Prop :=
  ∃ b ∈ F, ∃ c ∈ F, rawConnect D b x ∧ rawConnect D c y ∧
    ∃ r s : Fin F.card, 0 < r.val ∧ r < s ∧
      next^[r.val] a = c ∧ next^[s.val] a = b

private local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
    (x y : Raw n) (a : Dart n) (F : Finset (Dart n)) : Decidable (rawOrder D next x y a F) := by
  delta rawOrder
  infer_instance

private def forgetFace {n : ℕ} {D : ClockwiseDissection (n + 1)}
    (x : ClockwiseDualFaces D ⊕ Fin (n + 1)) : Raw n :=
  x.map Subtype.val id

private theorem forgetFace_injective {n : ℕ} {D : ClockwiseDissection (n + 1)} :
    Function.Injective (forgetFace (D := D)) := by
  intro x y h
  rcases x with x | x <;> rcases y with y | y
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · cases h
  · cases h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private theorem rawConnect_iff {n : ℕ} (D : ClockwiseDissection (n + 1)) (d : Dart n)
    (x : ClockwiseDualFaces D ⊕ Fin (n + 1)) :
    rawConnect D d (forgetFace x) ↔ ClockwiseDualConnects D d x := by
  cases x <;> rfl

private def rawFaceMem {n : ℕ} (faces : Finset (Finset (Dart n))) (x : Raw n) : Prop :=
  match x with
  | .inl F => F ∈ faces
  | .inr _ => True

private local instance {n : ℕ} (faces : Finset (Finset (Dart n))) (x : Raw n) :
    Decidable (rawFaceMem faces x) :=
  match x with
  | .inl F => inferInstanceAs (Decidable (F ∈ faces))
  | .inr _ => isTrue True.intro

private def childrenInOrder {n : ℕ} (D : ClockwiseDissection (n + 1))
    (t : PlaneTree) (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (p u : List ℕ) (x : Raw n) : Prop :=
  match x with
  | .inr _ => True
  | .inl F =>
    ∀ a ∈ F, rawConnect D a (lab p) →
      ∀ v ∈ t.vertices, ∀ w ∈ t.vertices, isChild u v → isChild u w →
        (v.getLastD 0 < w.getLastD 0 ↔ rawOrder D next (lab v) (lab w) a F)

private local instance {n : ℕ} (D : ClockwiseDissection (n + 1))
    (t : PlaneTree) (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (p u : List ℕ) (x : Raw n) : Decidable (childrenInOrder D t lab next p u x) :=
  match x with
  | .inr _ => isTrue True.intro
  | .inl F => inferInstanceAs (Decidable (
      ∀ a ∈ F, rawConnect D a (lab p) →
        ∀ v ∈ t.vertices, ∀ w ∈ t.vertices, isChild u v → isChild u w →
          (v.getLastD 0 < w.getLastD 0 ↔ rawOrder D next (lab v) (lab w) a F)))

private def verifiedModel {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlaneTree)
    (lab : List ℕ → Raw n) (next : Dart n → Dart n)
    (faces : Finset (Finset (Dart n))) : Prop :=
  lab [] = .inr 0 ∧
  (∀ u ∈ t.vertices, rawFaceMem faces (lab u)) ∧
  (∀ u ∈ t.vertices, ∀ v ∈ t.vertices, lab u = lab v → u = v) ∧
  (∀ F ∈ faces, ∃ u ∈ t.vertices, lab u = .inl F) ∧
  (∀ k, ∃ u ∈ t.vertices, lab u = .inr k) ∧
  (∀ u ∈ t.vertices, ∀ v ∈ t.vertices,
    (u ≠ v ∧ (isChild u v ∨ isChild v u)) ↔ rawAdj D (lab u) (lab v)) ∧
  (∀ p ∈ t.vertices, ∀ u ∈ t.vertices,
    isChild p u → childrenInOrder D t lab next p u (lab u))

private structure Fixture {n : ℕ} (D : ClockwiseDissection (n + 1)) (t : PlaneTree)
    (lab : List ℕ → Raw n) where
  next : Dart n → Dart n
  faces : Finset (Finset (Dart n))
  next_eq : next = clockwiseNextDart D
  faces_eq : faces = (clockwiseDarts D).image (clockwiseFaceOf D)
  spec : verifiedModel D t lab next faces

private def verifyTables {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (next : Dart n → Dart n) (faces : Finset (Finset (Dart n)))
    (hn : ∀ a, next a = computedNext D a) (hf : faces = computedFaces D next)
    (hv : verifiedModel D t lab next faces) : Fixture D t lab :=
  let hnext := (funext hn).trans (computedNext_eq D)
  ⟨next, faces, hnext, hf.trans (computedFaces_eq D next hnext), hv⟩

private theorem isChild_iff (p u : List ℕ) :
    isChild p u ↔ ∃ i, u = p ++ [i] :=
  ⟨fun h => ⟨_, h⟩, fun ⟨i, h⟩ => h.symm ▸ isChild_append p i⟩

private theorem lab_mem {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) {u : List ℕ} (hu : u ∈ t.vertices)
    {F : Finset (Dart n)} (hF : lab u = .inl F) :
    F ∈ (clockwiseDarts D).image (clockwiseFaceOf D) := by
  have hm := h.spec.2.1 u hu
  rw [hF] at hm
  have hm' : F ∈ h.faces := hm
  exact h.faces_eq ▸ hm'

private noncomputable def certifiedFun {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) (u : t.Vertex) :
    ClockwiseDualFaces D ⊕ Fin (n + 1) :=
  match hF : lab u.1 with
  | .inl F => .inl ⟨F, lab_mem h ((mem_vertices_iff t u.1).mpr u.2) hF⟩
  | .inr k => .inr k

private theorem certifiedFun_val {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlaneTree}
    {lab : List ℕ → Raw n} (h : Fixture D t lab) (u : t.Vertex) :
    forgetFace (certifiedFun h u) = lab u.1 := by
  unfold certifiedFun
  split <;> simp [forgetFace, *]

private noncomputable def certifiedLabel {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) : ClockwiseDualLabelling D t :=
  Equiv.ofBijective (certifiedFun h) ⟨by
    intro u v he
    apply Subtype.ext
    apply h.spec.2.2.1 u.1 ((mem_vertices_iff t.1 u.1).mpr u.2) v.1
      ((mem_vertices_iff t.1 v.1).mpr v.2)
    simpa only [certifiedFun_val] using congrArg forgetFace he, by
    intro x
    have hex : ∃ u ∈ t.1.vertices, lab u = forgetFace x := by
      cases x with
      | inl F => exact h.spec.2.2.2.1 F.1 (h.faces_eq.symm ▸ F.2)
      | inr k => exact h.spec.2.2.2.2.1 k
    obtain ⟨u, hu, he⟩ := hex
    exact ⟨⟨u, (mem_vertices_iff t.1 u).mp hu⟩,
      forgetFace_injective ((certifiedFun_val h _).trans he)⟩⟩

private theorem certifiedLabel_val {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) (u : t.1.Vertex) :
    forgetFace (certifiedLabel h u) = lab u.1 :=
  certifiedFun_val h u

private theorem certifiedLabel_spec {n : ℕ} {D : ClockwiseDissection (n + 1)} {t : PlantedTree}
    {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) :
    IsClockwiseMirroredPlantedDualLabel D t (certifiedLabel h) := by
  let L := certifiedLabel h
  have hmem (u : t.1.Vertex) : u.1 ∈ t.1.vertices := (mem_vertices_iff t.1 _).mpr u.2
  refine ⟨forgetFace_injective ((certifiedLabel_val h _).trans h.spec.1), ?_, ?_⟩
  · intro u v
    rw [vertexGraph_adj_iff, ← isChild_iff, ← isChild_iff]
    have he : u ≠ v ↔ u.1 ≠ v.1 := not_congr Subtype.ext_iff
    rw [he, h.spec.2.2.2.2.2.1 _ (hmem u) _ (hmem v),
      ← certifiedLabel_val h u, ← certifiedLabel_val h v]
    change rawAdj D (forgetFace (L u)) (forgetFace (L v)) ↔ _
    generalize L u = x
    generalize L v = y
    cases x <;> cases y <;> rfl
  · intro p u k F hpu hu a ha hp v w i j hv hw
    have H := h.spec.2.2.2.2.2.2 _ (hmem p) _ (hmem u) (hpu ▸ isChild_append p.1 k)
    rw [← certifiedLabel_val h u, hu] at H
    unfold childrenInOrder at H
    have hp' : rawConnect D a (lab p.1) := by
      rw [← certifiedLabel_val h p]
      exact (rawConnect_iff D _ _).mpr hp
    have hv' : isChild u.1 v.1 := hv.symm ▸ isChild_append u.1 i
    have hw' : isChild u.1 w.1 := hw.symm ▸ isChild_append u.1 j
    have Ho := H a ha hp' _ (hmem v) _ (hmem w) hv' hw'
    have hvi : v.1.getLastD 0 = i := by simp [hv]
    have hwj : w.1.getLastD 0 = j := by simp [hw]
    rw [hvi, hwj, ← certifiedLabel_val h v, ← certifiedLabel_val h w] at Ho
    refine Ho.trans ?_
    unfold rawOrder
    rw [h.next_eq]
    refine exists_congr fun b => and_congr_right fun _ =>
      exists_congr fun c => and_congr_right fun _ => ?_
    rw [rawConnect_iff, rawConnect_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨r, s, r0, hrs, hr, hs⟩
      exact ⟨r.val, s.val, r0, hrs, s.isLt, hr, hs⟩
    · rintro ⟨r, s, r0, hrs, hs, he, he'⟩
      exact ⟨⟨r, hrs.trans hs⟩, ⟨s, hs⟩, r0, hrs, he, he'⟩

private theorem fixture_tree {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t : PlantedTree} {lab : List ℕ → Raw n} (h : Fixture D t.1 lab) :
    t = plantTree (clockwiseSuccessorDualTree hn D).mirror :=
  (isClockwiseMirroredPlantedDual_iff_eq_plant_mirror hn D t).mp
    ((isClockwiseMirroredPlantedDual_iff_exists_label D t).mpr ⟨hn, _, certifiedLabel_spec h⟩)

private theorem fixture_address {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t : PlantedTree} {lab : List ℕ → Raw n} (h : Fixture D t.1 lab)
    (k : Fin (n + 1)) (a : List ℕ) (ha : a ∈ t.1.vertices) (hl : lab a = .inr k) :
    (clockwiseBoundaryDual hn D k).1 = a := by
  have H (s : PlantedTree) (he : t = s) :
      ∃ L : ClockwiseDualLabelling D s, IsClockwiseMirroredPlantedDualLabel D s L ∧
        (L.symm (.inr k)).1 = a := by
    subst s
    let u : t.1.Vertex := ⟨a, (mem_vertices_iff _ _).mp ha⟩
    have hu : certifiedLabel h u = .inr k :=
      forgetFace_injective ((certifiedLabel_val h u).trans hl)
    refine ⟨certifiedLabel h, certifiedLabel_spec h, ?_⟩
    rw [← hu, Equiv.symm_apply_apply]
  obtain ⟨L, hL, haddr⟩ := H _ (fixture_tree hn h)
  rwa [clockwiseBoundaryDual_eq_of_label hn D k hL] at haddr


local notation "T₃" => (plantTree (BGW.PlaneTree.mirror
  (clockwiseSuccessorDualTree (n := 3) (by omega) E₃)))
local notation "Q₃" => plantTree (BGW.PlaneTree.node
  [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf, BGW.PlaneTree.leaf])

private def quadrilateralLabel : List ℕ → Raw 3
  | [0] => .inl {(0, 3), (3, 2), (2, 1), (1, 0)}
  | [0, 0] => .inr 1
  | [0, 1] => .inr 2
  | [0, 2] => .inr 3
  | _ => .inr 0

private def quadrilateralNext (a : Dart 3) : Dart 3 :=
  (a.2, (![
    ![1, 2, 1, 2],
    ![3, 2, 3, 2],
    ![3, 0, 3, 0],
    ![1, 0, 1, 0]
  ]) a.1 a.2)

private def quadrilateralFaces : Finset (Finset (Dart 3)) :=
  {{(0, 3), (3, 2), (2, 1), (1, 0)}}

set_option maxRecDepth 4096 in
private def quadrilateralCertificate : Fixture E₃ Q₃.1 quadrilateralLabel :=
  verifyTables quadrilateralNext quadrilateralFaces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [quadrilateralFaces, Finset.mem_singleton] at hF
      subst F
      exact ⟨[0], by decide, rfl⟩
    · decide
    · decide
    · decide)

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) 0).1.1 = [] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply, clockwiseBoundaryDual_zero]

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) 1).1.1 = [0, 0] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) quadrilateralCertificate 1 [0, 0] (by decide) rfl

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) 2).1.1 = [0, 1] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) quadrilateralCertificate 2 [0, 1] (by decide) rfl

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) 3).1.1 = [0, 2] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) quadrilateralCertificate 3 [0, 2] (by decide) rfl

example : Function.Injective (clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) :=
  (clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃).injective

example {k : Fin 4} (hk : k ≠ 0) : T₃.1.IsLeaf
    ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₃) k).1.1 := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact boundary_isLeaf (by omega) E₃ hk

private def diagonal02 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(0,2) (by unfold IsDiagonal; decide)⟩

local notation "E₀₂" => diagonal02
local notation "T₀₂" => (plantTree (BGW.PlaneTree.mirror
  (clockwiseSuccessorDualTree (n := 3) (by omega) E₀₂)))
local notation "Q₀₂" => plantTree (BGW.PlaneTree.node
  [BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf])

private def diagonal02Label : List ℕ → Raw 3
  | [0] => .inl {(0, 3), (3, 2), (2, 0)}
  | [0, 0] => .inl {(0, 2), (2, 1), (1, 0)}
  | [0, 0, 0] => .inr 1
  | [0, 0, 1] => .inr 2
  | [0, 1] => .inr 3
  | _ => .inr 0

private def diagonal02Next (a : Dart 3) : Dart 3 :=
  (a.2, (![
    ![1, 2, 1, 2],
    ![2, 2, 3, 2],
    ![3, 0, 3, 0],
    ![1, 0, 0, 0]
  ]) a.1 a.2)

private def diagonal02Faces : Finset (Finset (Dart 3)) :=
  {{(0, 3), (3, 2), (2, 0)}, {(0, 2), (2, 1), (1, 0)}}

set_option maxRecDepth 4096 in
private def diagonal02Certificate : Fixture E₀₂ Q₀₂.1 diagonal02Label :=
  verifyTables diagonal02Next diagonal02Faces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [diagonal02Faces, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact ⟨[0], by decide, rfl⟩
      · exact ⟨[0, 0], by decide, rfl⟩
    · decide
    · decide
    · decide)

private theorem diagonal02_address (k : Fin 4) :
    (clockwiseBoundaryDual (n := 3) (by omega) E₀₂ k).1 =
      ![[] , [0, 0, 0], [0, 0, 1], [0, 1]] k := by
  fin_cases k
  · simp
  · exact fixture_address (by omega) diagonal02Certificate 1 [0, 0, 0] (by decide) rfl
  · exact fixture_address (by omega) diagonal02Certificate 2 [0, 0, 1] (by decide) rfl
  · exact fixture_address (by omega) diagonal02Certificate 3 [0, 1] (by decide) rfl

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 0).1.1 = [] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply, clockwiseBoundaryDual_zero]

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 1).1.1 = [0, 0, 0] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) diagonal02Certificate 1 [0, 0, 0] (by decide) rfl

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 2).1.1 = [0, 0, 1] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) diagonal02Certificate 2 [0, 0, 1] (by decide) rfl

example : ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 3).1.1 = [0, 1] := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  exact fixture_address (by omega) diagonal02Certificate 3 [0, 1] (by decide) rfl

private theorem diagonal02_graph_dist_zero_two :
    (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 0 2 = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, ClockwiseDissection.graph_adj]
  exact Or.inr (by decide)

private theorem diagonal02_graph_dist_one_three :
    (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 1 3 = 2 := by
  have h12 : (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).Adj 1 2 := by
    rw [ClockwiseDissection.graph_adj]
    exact Or.inl ⟨1, rfl⟩
  have h23 : (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).Adj 2 3 := by
    rw [ClockwiseDissection.graph_adj]
    exact Or.inl ⟨2, rfl⟩
  have hn : ¬ (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).Adj 1 3 := by
    rw [ClockwiseDissection.graph_adj]
    decide
  have hl : 1 < (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 1 3 :=
    (ClockwiseDissection.graph_connected (n := 3) (by omega) E₀₂).one_lt_dist_of_ne_of_not_adj
      (by decide) hn
  let walk := SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h23 .nil)
  have hu := SimpleGraph.dist_le walk
  change (ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 1 3 ≤ 2 at hu
  omega

example :
    |((ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 0 2 : ℝ) -
      ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ)) : ℝ) *
        dist ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 0)
          ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 2)| = 1 / 2 := by
  rw [diagonal02_graph_dist_zero_two, PlantedLeafPoint.dist_eq,
    clockwiseVertexEquivPlantedDualLeaf_apply, clockwiseVertexEquivPlantedDualLeaf_apply,
    BGW.PlaneTree.dist_vertex_eq_graphDist, diagonal02_address, diagonal02_address]
  norm_num [BGW.PlaneTree.graphDist]

example :
    |((ClockwiseDissection.graph (n := 3) (by omega) E₀₂).dist 1 3 : ℝ) -
      ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ)) : ℝ) *
        dist ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 1)
          ((clockwiseVertexEquivPlantedDualLeaf (n := 3) (by omega) E₀₂) 3)| = 1 / 2 := by
  rw [diagonal02_graph_dist_one_three, PlantedLeafPoint.dist_eq,
    clockwiseVertexEquivPlantedDualLeaf_apply, clockwiseVertexEquivPlantedDualLeaf_apply,
    BGW.PlaneTree.dist_vertex_eq_graphDist, diagonal02_address, diagonal02_address]
  norm_num [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]

local notation "E₂" => reflectToClockwise (PolygonDissection.empty 2)
local notation "hn₂" => (Nat.le_refl 2)
local notation "T₂" => (plantTree (BGW.PlaneTree.mirror (clockwiseSuccessorDualTree hn₂ E₂)))

private theorem dual_triangle : (clockwiseSuccessorDualTree hn₂ E₂).mirror =
    BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf] := by
  rw [clockwiseSuccessorDualTree_reflectToClockwise, dualTree_empty, BGW.PlaneTree.leafStar_eq]
  simp [BGW.PlaneTree.mirror_node, BGW.PlaneTree.leaf]

private theorem triangle_leaf_address (l : PlantedLeafPoint T₂) :
    l.1.1 = [] ∨ l.1.1 = [0, 0] ∨ l.1.1 = [0, 1] := by
  rcases l with ⟨⟨u, hu⟩, hp⟩
  have hmem := (BGW.PlaneTree.mem_vertices_iff T₂.1 u).mpr hu
  rw [dual_triangle] at hmem
  simp [plantTree, BGW.PlaneTree.plant, BGW.PlaneTree.vertices_node,
    BGW.PlaneTree.leaf] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · simp [BGW.PlaneTree.IsLeaf, plantTree, BGW.PlaneTree.plant] at hp
    have hsize := congrArg BGW.PlaneTree.size hp
    rw [dualTree_empty, BGW.PlaneTree.leafStar_eq] at hsize
    simp [BGW.PlaneTree.mirror_node, BGW.PlaneTree.size_node, BGW.PlaneTree.leaf] at hsize
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem triangle_leaf_dist {x y : PlantedLeafPoint T₂} (hne : x ≠ y) :
    dist x.1 y.1 = 2 := by
  have hx := triangle_leaf_address x
  have hy := triangle_leaf_address y
  rw [BGW.PlaneTree.dist_vertex_eq_graphDist]
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  all_goals rw [hx, hy]
  all_goals
    try (exfalso; exact hne (PlantedLeafPoint.ext (Subtype.ext (hx.trans hy.symm))))
  all_goals norm_num [BGW.PlaneTree.graphDist, BGW.PlaneTree.lca]

private theorem triangle_graph_dist {k l : Fin 3} (hne : k ≠ l) :
    (ClockwiseDissection.graph hn₂ E₂).dist k l = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj, ClockwiseDissection.graph_adj]
  fin_cases k <;> fin_cases l <;>
    simp_all [IsEdge, IsBoundary, boundarySide, reflectToClockwise, reflect] <;> decide

private theorem triangle_abs_half (k l : Fin 3) :
    |((ClockwiseDissection.graph hn₂ E₂).dist k l : ℝ) -
      ((⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ)) : ℝ) *
        dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) k)
          ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) l)| = 0 := by
  by_cases hkl : k = l
  · subst l
    simp
  · rw [triangle_graph_dist hkl, PlantedLeafPoint.dist_eq,
      triangle_leaf_dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂).injective.ne hkl)]
    norm_num

private theorem triangle_distortion_half : clockwiseBoundaryDistortion hn₂ E₂
    (⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ)) = 0 := by
  apply le_antisymm
  · apply clockwiseBoundaryDistortion_le
    intro k l
    rw [triangle_abs_half]
  · exact clockwiseBoundaryDistortion_nonneg _ _ _


private theorem triangle_abs_one_ne {k l : Fin 3} (hkl : k ≠ l) :
    |((ClockwiseDissection.graph hn₂ E₂).dist k l : ℝ) -
      ((⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) : ℝ) *
        dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) k)
          ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) l)| = 1 := by
  rw [triangle_graph_dist hkl, PlantedLeafPoint.dist_eq,
    triangle_leaf_dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂).injective.ne hkl)]
  norm_num

private theorem triangle_abs_one_le (k l : Fin 3) :
    |((ClockwiseDissection.graph hn₂ E₂).dist k l : ℝ) -
      ((⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) : ℝ) *
        dist ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) k)
          ((clockwiseVertexEquivPlantedDualLeaf hn₂ E₂) l)| ≤ 1 := by
  by_cases hkl : k = l
  · subst l
    norm_num
  · rw [triangle_abs_one_ne hkl]

private theorem triangle_distortion_one : clockwiseBoundaryDistortion hn₂ E₂
    (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) = 1 := by
  apply le_antisymm
  · apply clockwiseBoundaryDistortion_le
    intro k l
    exact triangle_abs_one_le k l
  · have h := abs_clockwiseGraph_dist_sub_scaledLeafDist_le hn₂ E₂
      (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)) 0 1
    rw [triangle_abs_one_ne (by decide : (0 : Fin 3) ≠ 1)] at h
    exact h

example : Filter.Tendsto (fun i =>
    clockwiseBoundaryDistortion hn₂ E₂
      (if i = 0 then (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ))
      else ⟨1 / 2, by norm_num⟩)) Filter.atTop (𝓝 0) := by
  have hev : ∀ᶠ i : ℕ in Filter.atTop,
      clockwiseBoundaryDistortion hn₂ E₂
        (if i = 0 then (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ))
        else ⟨1 / 2, by norm_num⟩) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    exact triangle_distortion_half
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds

example : Filter.Tendsto (fun i =>
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    GromovHausdorff.ghDist (Fin 3)
      (ScaledMetric
        (if i = 0 then (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ))
        else ⟨1 / 2, by norm_num⟩) (PlantedLeafPoint T₂)))
    Filter.atTop (𝓝 0) := by
  apply tendsto_ghDist_clockwiseDissection_of_boundaryDistortion (fun _ => 2) (fun _ => hn₂)
    (fun _ => E₂) (fun i =>
      if i = 0 then (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ))
      else ⟨1 / 2, by norm_num⟩)
  have hev : ∀ᶠ i : ℕ in Filter.atTop,
      clockwiseBoundaryDistortion hn₂ E₂
        (if i = 0 then (⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ))
        else ⟨1 / 2, by norm_num⟩) = 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    exact triangle_distortion_half
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds


example {k : Fin 3} (hk : k ≠ 0) :
    T₂.1.IsLeaf (clockwiseBoundaryDual hn₂ E₂ k).1 := boundary_isLeaf hn₂ E₂ hk

example :
    letI := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
    GromovHausdorff.ghDist (Fin 3)
      (ScaledMetric (⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))
        (PlantedLeafPoint T₂)) ≤ 0 := by
  let _ := (ClockwiseDissection.graph_connected hn₂ E₂).metricSpace
  have h := ghDist_clockwiseDissection_le_boundaryDistortion hn₂ E₂
    (⟨1 / 2, by norm_num⟩ : Set.Ioi (0 : ℝ))
  rw [triangle_distortion_half] at h
  simpa using h

end BGW.Combinatorics.Dissection
