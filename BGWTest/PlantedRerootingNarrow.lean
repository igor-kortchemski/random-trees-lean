/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module


public import BGW.Combinatorics.Dissection.Rerooting

import all BGW.Tree.Reroot
import all BGW.Combinatorics.Dissection.Rerooting
import all BGW.Combinatorics.Dissection.RerootingAuxRotation
import all BGW.Combinatorics.Dissection.RerootingAuxSampling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Finite checks for planted rerooting

The two triangulations of a quadrilateral test the orientation of the
dual, all boundary pairs and their full output triples. The empty
quadrilateral supplies a positive-mass deviation event.
-/

assert_not_imported BrownianMotion
assert_not_imported KolmogorovExtension4

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Combinatorics.Dissection

open BGW.PlaneTree BGW.LocallyFinite

local notation "E₃" => reflectToClockwise (PolygonDissection.empty 3)
local notation "hn₃" => (by decide : 2 ≤ (3 : ℕ))

/-! The finite certificate construction is the one used by the metric-transport consumer. -/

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


/-- The second triangulation uses the other diagonal. -/
private def diagonal13 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(1,3) (by unfold IsDiagonal; decide)⟩

local notation "E₁₃" => diagonal13

private theorem rotate_quad02_one : clockwiseRotate E₀₂ 1 = E₁₃ := by
  apply clockwiseDissection_ext
  decide

private theorem rotate_quad13_one : clockwiseRotate E₁₃ 1 = E₀₂ := by
  apply clockwiseDissection_ext
  decide

private theorem rotate_quad02_even (k : Fin 4) :
    clockwiseRotate E₀₂ k = if k.val % 2 = 0 then E₀₂ else E₁₃ := by
  fin_cases k <;> apply clockwiseDissection_ext <;> decide

private theorem rotate_quad13_even (k : Fin 4) :
    clockwiseRotate E₁₃ k = if k.val % 2 = 0 then E₁₃ else E₀₂ := by
  fin_cases k <;> apply clockwiseDissection_ext <;> decide

private def addressP (k : Fin 4) : List ℕ := ![[], [0,0,0], [0,0,1], [0,1]] k
private def addressQ (k : Fin 4) : List ℕ := ![[], [0,0], [0,1,0], [0,1,1]] k
private def addressStar (k : Fin 4) : List ℕ := ![[], [0,0], [0,1], [0,2]] k

private theorem addr02 (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ k).1.1 = addressP k := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply, diagonal02_address]
  fin_cases k <;> rfl

private theorem addrEmpty (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₃ k).1.1 = addressStar k := by
  rw [clockwiseVertexEquivPlantedDualLeaf_apply]
  fin_cases k
  · exact congrArg Subtype.val (clockwiseBoundaryDual_zero hn₃ E₃)
  · exact fixture_address hn₃ quadrilateralCertificate 1 [0, 0] (by decide) rfl
  · exact fixture_address hn₃ quadrilateralCertificate 2 [0, 1] (by decide) rfl
  · exact fixture_address hn₃ quadrilateralCertificate 3 [0, 2] (by decide) rfl

private theorem quadPlanted02 : (plantTree (clockwiseSuccessorDualTree hn₃ E₀₂).mirror) = Q₀₂ :=
  (fixture_tree hn₃ diagonal02Certificate).symm

private theorem addr13 (k : Fin 4) : (clockwiseVertexEquivPlantedDualLeaf hn₃ E₁₃ k).1.1 = addressQ k := by
  have h := (leafOnlyRerootLeafEquiv_apply_address (clockwiseMirroredDualLeafTree hn₃ E₀₂)
    (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ 1) (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ (k + 1))).symm.trans
      (clockwiseVertexEquivPlantedDualLeaf_clockwiseRotate hn₃ E₀₂ 1 (k + 1))
  have ht : (plantTree (clockwiseMirroredDualLeafTree hn₃ E₀₂).1).1 = Q₀₂.1 :=
    congrArg Subtype.val quadPlanted02
  rw [rotate_quad02_one, add_sub_cancel_right, addr02, addr02, ht] at h
  rw [← h]
  fin_cases k <;> rfl

private def treeP : PlaneTree := .node [.node [leaf, leaf], leaf]
private def treeQ : PlaneTree := .node [leaf, .node [leaf, leaf]]

local notation "P" => (plantTree treeP)
local notation "Q" => (plantTree treeQ)

example : P.1.mirror = Q.1 := rfl

private theorem four_root_choices (k : Fin 4) :
    reroot P.1 (addressP k) = if k.val % 2 = 0 then P.1 else Q.1 := by
  fin_cases k <;> rfl

example : P.1 ≠ Q.1 := by
  intro he
  exact (by decide : P.1.vertices ≠ Q.1.vertices) (congrArg PlaneTree.vertices he)

example : (Finset.univ.filter (fun k : Fin 4 => k.val % 2 = 0)).card = 2 ∧
    (Finset.univ.filter (fun k : Fin 4 => k.val % 2 = 1)).card = 2 := by
  decide

example : reroot (.node [leaf, .node [leaf]]) [0] =
    .node [.node [.node [leaf]]] :=
  reroot_node_cons_singleton_zero leaf [.node [leaf]]

example : reroot P.1 [3] = P.1 ∧ rerootAddress P.1 [3] [0,0,1] = [0,0,1] := by
  exact ⟨rfl, rfl⟩

example : reroot P.1 [0,3] = P.1 ∧ rerootAddress P.1 [0,3] [0,0,1] = [0,0,1] := by
  exact ⟨rfl, rfl⟩

example : rerootAddress P.1 [0,0,1] [0,0,2] = [0,0,2] := rfl

example : reroot (plantTree (.node [leaf, leaf, .node [leaf]])).1 [0,1] =
    .node [.node [.node [leaf], leaf, leaf]] := rfl

example (k : Fin 4) :
    reroot (reroot P.1 (addressP k)) (rerootAddress P.1 (addressP k) []) = P.1 := by
  fin_cases k <;> rfl

example (i j : Fin 4) :
    graphDist (rerootAddress P.1 (addressP i) (addressP j))
      (rerootAddress P.1 (addressP i) []) = graphDist (addressP j) [] := by
  fin_cases i <;> fin_cases j <;> rfl

example (i j k : Fin 4) :
    graphDist (rerootAddress P.1 (addressP k) (addressP i))
      (rerootAddress P.1 (addressP k) (addressP j)) = graphDist (addressP i) (addressP j) := by
  have ht : (plantTree (clockwiseSuccessorDualTree hn₃ E₀₂).mirror).1 = P.1 :=
    congrArg Subtype.val quadPlanted02
  rw [← ht, ← addr02 i, ← addr02 j]
  exact graphDist_rerootAddress _ (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ i).1
    (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ j).1

private theorem marked_quad_round_trip (D : ClockwiseDissection 4) (i j : Fin 4) :
    (rerootLeafPairEquiv 3).symm
      (rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ D i j)) = rerootedMarkedPair hn₃ D i j :=
  (rerootLeafPairEquiv 3).symm_apply_apply _

private theorem marked_quad_no_collision (D : ClockwiseDissection 4) (i j : Fin 4) (hij : i ≠ j) :
    rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ D i i) ≠
      rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ D j j) := by
  intro h
  have he := (rerootLeafPairEquiv 3).injective h
  have haddr := congrArg (fun p : RerootLeafPair 3 => p.2.1.1.1) he
  exact hij ((clockwiseVertexEquivPlantedDualLeaf hn₃ D).injective (PlantedLeafPoint.ext (Subtype.ext haddr)))

example :
    rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ E₀₂ 1 1) ≠
      rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ E₀₂ 2 2) :=
  marked_quad_no_collision E₀₂ 1 2 (by decide)

example :
    rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ E₁₃ 2 2) ≠
      rerootLeafPairEquiv 3 (rerootedMarkedPair hn₃ E₁₃ 3 3) :=
  marked_quad_no_collision E₁₃ 2 3 (by decide)

example (D : ClockwiseDissection 4) (i j k : Fin 4) :
    dist (leafOnlyRerootLeafEquiv (clockwiseMirroredDualLeafTree hn₃ D) (clockwiseVertexEquivPlantedDualLeaf hn₃ D k)
      (clockwiseVertexEquivPlantedDualLeaf hn₃ D i))
      (leafOnlyRerootLeafEquiv (clockwiseMirroredDualLeafTree hn₃ D) (clockwiseVertexEquivPlantedDualLeaf hn₃ D k)
        (clockwiseVertexEquivPlantedDualLeaf hn₃ D j)) =
      dist (clockwiseVertexEquivPlantedDualLeaf hn₃ D i) (clockwiseVertexEquivPlantedDualLeaf hn₃ D j) :=
  dist_leafOnlyRerootLeafEquiv _ _ _ _

example (D : ClockwiseDissection 4) (i : Fin 4) (hi : i ≠ 0) :
    (plantTree (leafOnlyReroot (clockwiseMirroredDualLeafTree hn₃ D) (clockwiseVertexEquivPlantedDualLeaf hn₃ D i)).1).1.IsLeaf
      (leafOnlyRerootLeafEquiv (clockwiseMirroredDualLeafTree hn₃ D) (clockwiseVertexEquivPlantedDualLeaf hn₃ D i)
        (PlantedLeafPoint.root _)).1.1 := by
  apply isLeaf_leafOnlyRerootLeafEquiv_root
  intro h
  apply (clockwiseVertexEquivPlantedDualLeaf hn₃ D).injective.ne hi
  exact h.trans (clockwiseVertexEquivPlantedDualLeaf_zero hn₃ D).symm

private theorem address_transport_projections (D : ClockwiseDissection 4) (i j : Fin 4) :
    let t := clockwiseMirroredDualLeafTree hn₃ D
    let l := clockwiseVertexEquivPlantedDualLeaf hn₃ D i
    let q := clockwiseVertexEquivPlantedDualLeaf hn₃ D j
    (plantedRerootLeafEquiv (plantTree t.1) l q).1.1 =
        rerootAddress (plantTree t.1).1 l.1.1 q.1.1 ∧
      (leafOnlyRerootLeafEquiv t l q).1.1 = rerootAddress (plantTree t.1).1 l.1.1 q.1.1 :=
  ⟨plantedRerootLeafEquiv_apply_address _ _ _, leafOnlyRerootLeafEquiv_apply_address _ _ _⟩

private theorem quad_graph_distance (D : ClockwiseDissection 4) (i j : Fin 4) :
    (ClockwiseDissection.graph hn₃ D).dist i j =
      if i = j then 0 else if IsEdge D.dissection s(i,j) then 1 else 2 := by
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]
  have hconn := ClockwiseDissection.graph_connected hn₃ D
  by_cases he : IsEdge D.dissection s(i,j)
  · rw [ite_eq_left he]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr he
  rw [ite_eq_right he]
  have hd : ¬IsBoundary (n := 3) s(i,j) := fun hb => he (Or.inl hb)
  have hb : ∀ u v : Fin 4, u ≠ v → ¬IsBoundary (n := 3) s(u,v) →
      ∃ k : Fin 4, IsBoundary (n := 3) s(u,k) ∧ IsBoundary (n := 3) s(k,v) := by decide
  obtain ⟨k, hi, hj⟩ := hb i j h hd
  have hi' : (ClockwiseDissection.graph hn₃ D).dist i k = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl hi)
  have hj' : (ClockwiseDissection.graph hn₃ D).dist k j = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inl hj)
  have ht : (ClockwiseDissection.graph hn₃ D).dist i j ≤
      (ClockwiseDissection.graph hn₃ D).dist i k + (ClockwiseDissection.graph hn₃ D).dist k j :=
    hconn.dist_triangle
  rw [hi', hj'] at ht
  have hzero : (ClockwiseDissection.graph hn₃ D).dist i j ≠ 0 :=
    fun h0 => h (hconn.dist_eq_zero_iff.mp h0)
  have hone : (ClockwiseDissection.graph hn₃ D).dist i j ≠ 1 :=
    fun h => he (SimpleGraph.dist_eq_one_iff_adj.mp h)
  omega

private def quadTriangulation : Bool → ClockwiseDissection 4
  | false => E₀₂
  | true => E₁₃

private theorem quadMarked_apply_and_symm (b : Bool) (i j : Fin 4) :
    let x := rerootedMarkedPair hn₃ (quadTriangulation b) i j
    let d := if i.val % 2 = 0 then quadTriangulation b else quadTriangulation (!b)
    let y := rerootedMarkedPair hn₃ d (-i) (j - i)
    rerootLeafPairEquiv 3 x = y ∧ (rerootLeafPairEquiv 3).symm x = y := by
  have hd : clockwiseRotate (quadTriangulation b) i =
      if i.val % 2 = 0 then quadTriangulation b else quadTriangulation (!b) := by
    cases b
    · exact rotate_quad02_even i
    · exact rotate_quad13_even i
  have h := rerootMarkedPair_rotate hn₃ (quadTriangulation b) i j
  rw [hd] at h
  exact ⟨h, h⟩

private def quadDistanceTable (b : Bool) (i j : Fin 4) : ℕ :=
  if i = j then 0 else if i.val % 2 = j.val % 2 ∧ i.val % 2 ≠ b.toNat then 2 else 1

private theorem quad_graph_table (b : Bool) (i j : Fin 4) :
    (ClockwiseDissection.graph hn₃ (quadTriangulation b)).dist i j = quadDistanceTable b i j := by
  rw [quad_graph_distance]
  cases b <;> fin_cases i <;> fin_cases j <;> rfl

private theorem quadUnplanted02 : (clockwiseMirroredDualLeafTree hn₃ E₀₂).1 = treeP := by
  exact (unplantTree_plantTree (clockwiseSuccessorDualTree hn₃ E₀₂).mirror).symm.trans
    ((congrArg unplantTree quadPlanted02).trans (unplantTree_plantTree treeP))

private theorem quadUnplanted13 : (clockwiseMirroredDualLeafTree hn₃ E₁₃).1 = treeQ := by
  have h := clockwiseMirroredDualLeafTree_clockwiseRotate hn₃ E₀₂ 1
  rw [rotate_quad02_one] at h
  have ht : (plantTree (clockwiseMirroredDualLeafTree hn₃ E₀₂).1).1 = P.1 :=
    congrArg Subtype.val quadPlanted02
  have he : (plantedReroot (plantTree (clockwiseMirroredDualLeafTree hn₃ E₀₂).1)
      (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ 1)).1 = Q.1 := by
    change reroot (plantTree (clockwiseMirroredDualLeafTree hn₃ E₀₂).1).1
      (clockwiseVertexEquivPlantedDualLeaf hn₃ E₀₂ 1).1.1 = _
    rw [ht, addr02]
    rfl
  exact (congrArg (fun t : LeafOnlyTree 3 => t.1) h).trans
    ((congrArg unplantTree (Subtype.ext he)).trans (unplantTree_plantTree treeQ))

private def markedTripleTable (b : Bool) (i j : Fin 4) : ℕ × ℕ × PlaneTree :=
  let addr := if b then addressQ else addressP
  (quadDistanceTable b i j, graphDist (addr i) (addr j),
    if i.val % 2 = b.toNat then treeP else treeQ)

private theorem quadReroot_tree_table (b : Bool) (i : Fin 4) :
    (leafOnlyReroot (clockwiseMirroredDualLeafTree hn₃ (quadTriangulation b))
      (clockwiseVertexEquivPlantedDualLeaf hn₃ (quadTriangulation b) i)).1 =
        if i.val % 2 = b.toNat then treeP else treeQ := by
  let dual (D : ClockwiseDissection 4) : PlaneTree := (clockwiseMirroredDualLeafTree hn₃ D).1
  have hd (D : ClockwiseDissection 4) :
      (leafOnlyReroot (clockwiseMirroredDualLeafTree hn₃ D) (clockwiseVertexEquivPlantedDualLeaf hn₃ D i)).1 =
        dual (clockwiseRotate D i) :=
    (congrArg (fun t : LeafOnlyTree 3 => t.1) (clockwiseMirroredDualLeafTree_clockwiseRotate hn₃ D i)).symm
  have hP : dual E₀₂ = treeP := quadUnplanted02
  have hQ : dual E₁₃ = treeQ := quadUnplanted13
  cases b
  · refine (hd E₀₂).trans ((congrArg dual (rotate_quad02_even i)).trans ?_)
    change dual (ite (i.val % 2 = 0) E₀₂ E₁₃) = ite (i.val % 2 = 0) treeP treeQ
    rw [apply_ite dual, hP, hQ]
  · refine (hd E₁₃).trans ((congrArg dual (rotate_quad13_even i)).trans ?_)
    change dual (ite (i.val % 2 = 0) E₁₃ E₀₂) = ite (i.val % 2 = 1) treeP treeQ
    rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;> simp [hi, hP, hQ]

private theorem markedTripleTable_eq (b : Bool) (i j : Fin 4) :
    let x := rerootedPairTriple hn₃ (quadTriangulation b) i j
    (x.1, x.2.1, x.2.2.1) = markedTripleTable b i j := by
  refine Prod.ext (quad_graph_table b i j) (Prod.ext ?_ (quadReroot_tree_table b i))
  cases b
  · exact congrArg₂ graphDist (addr02 i) (addr02 j)
  · exact congrArg₂ graphDist (addr13 i) (addr13 j)

example :
    (rerootedPairTriple hn₃ E₀₂ 0 2).1 = 1 ∧ (rerootedPairTriple hn₃ E₀₂ 0 2).2.1 = 3 ∧
    (rerootedPairTriple hn₃ E₀₂ 0 2).2.2 = clockwiseMirroredDualLeafTree hn₃ E₀₂ := by
  refine ⟨?_, ?_, ?_⟩
  · change (ClockwiseDissection.graph hn₃ E₀₂).dist 0 2 = _
    rw [quad_graph_distance]
    rfl
  · change graphDist _ _ = _
    rw [addr02, addr02]
    rfl
  · exact (clockwiseMirroredDualLeafTree_clockwiseRotate hn₃ E₀₂ 0).symm.trans
      (congrArg (clockwiseMirroredDualLeafTree hn₃) (clockwiseRotate_zero E₀₂))

example :
    (rerootedPairTriple hn₃ E₀₂ 1 1).1 = 0 ∧ (rerootedPairTriple hn₃ E₀₂ 1 1).2.1 = 0 ∧
    (rerootedPairTriple hn₃ E₀₂ 1 1).2.2 = clockwiseMirroredDualLeafTree hn₃ E₁₃ := by
  refine ⟨SimpleGraph.dist_self, graphDist_self _, ?_⟩
  exact (clockwiseMirroredDualLeafTree_clockwiseRotate hn₃ E₀₂ 1).symm.trans
    (congrArg (clockwiseMirroredDualLeafTree hn₃) rotate_quad02_one)

example :
    (rerootedPairTriple hn₃ E₀₂ 1 3).1 = 2 ∧ (rerootedPairTriple hn₃ E₀₂ 1 3).2.1 = 3 ∧
    (rerootedPairTriple hn₃ E₀₂ 1 3).2.2 = clockwiseMirroredDualLeafTree hn₃ E₁₃ := by
  refine ⟨?_, ?_, ?_⟩
  · change (ClockwiseDissection.graph hn₃ E₀₂).dist 1 3 = _
    rw [quad_graph_distance]
    rfl
  · change graphDist _ _ = _
    rw [addr02, addr02]
    rfl
  · exact (clockwiseMirroredDualLeafTree_clockwiseRotate hn₃ E₀₂ 1).symm.trans
      (congrArg (clockwiseMirroredDualLeafTree hn₃) rotate_quad02_one)

private theorem quad_cases (D : ClockwiseDissection 4) : D = E₃ ∨ D = E₀₂ ∨ D = E₁₃ := by
  let _ : DecidablePred (IsDiagonal (n := 3)) := fun e => by
    unfold IsDiagonal
    infer_instance
  let _ : DecidableRel (Cross (n := 3)) := fun e f => by
    unfold Cross CyclicBetween
    infer_instance
  have hd : ∀ e : Sym2 (Fin 4), IsDiagonal (n := 3) e → e = s(0,2) ∨ e = s(1,3) := by decide
  have hcross : Cross (n := 3) s(0,2) s(1,3) := by decide
  have hmem (e : Sym2 (Fin 4)) (he : e ∈ D.dissection.diagonals) : e = s(0,2) ∨ e = s(1,3) :=
    hd _ (D.dissection.isDiagonal e he)
  by_cases h02 : s(0,2) ∈ D.dissection.diagonals
  · have h13 : s(1,3) ∉ D.dissection.diagonals :=
      fun h13 => D.dissection.noncrossing _ h02 _ h13 hcross
    right
    left
    apply clockwiseDissection_ext
    change D.dissection.diagonals = {s(0,2)}
    ext e
    simp only [Finset.mem_singleton]
    refine ⟨fun he => (hmem e he).resolve_right fun h => h13 (h ▸ he), fun h => h.symm ▸ h02⟩
  by_cases h13 : s(1,3) ∈ D.dissection.diagonals
  · right
    right
    apply clockwiseDissection_ext
    change D.dissection.diagonals = {s(1,3)}
    ext e
    simp only [Finset.mem_singleton]
    refine ⟨fun he => (hmem e he).resolve_left fun h => h02 (h ▸ he), fun h => h.symm ▸ h13⟩
  · left
    apply clockwiseDissection_ext
    change D.dissection.diagonals = ∅
    exact Finset.eq_empty_iff_forall_notMem.2 fun e he =>
      (hmem e he).elim (fun h => h02 (h ▸ he)) (fun h => h13 (h ▸ he))

private def quadEquiv : Fin 3 ≃ ClockwiseDissection 4 := by
  refine Equiv.ofBijective (![E₃, E₀₂, E₁₃] : Fin 3 → _) ⟨?_, ?_⟩
  · intro i j h
    have he := congrArg (fun d : ClockwiseDissection 4 => d.dissection.diagonals) h
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; revert he; decide
  · intro D
    rcases quad_cases D with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private theorem weight_empty_quad (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w E₃ = w 3 := by
  rw [clockwiseDissectionWeight, Equiv.symm_apply_apply, dissectionWeight_empty w hn₃]

private theorem weight_quad02 (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w E₀₂ = w 2 * w 2 := by
  have hn : diagonal02Next = clockwiseNextDart E₀₂ :=
    (show diagonal02Next = computedNext E₀₂ from by decide).trans (computedNext_eq E₀₂)
  have hf : computedFaces E₀₂ diagonal02Next = diagonal02Faces := by decide
  rw [clockwiseDissectionWeight_eq_prod w hn₃, ← computedFaces_eq E₀₂ _ hn, hf]
  rw [diagonal02Faces, Finset.prod_insert (by decide), Finset.prod_singleton]
  rfl

private theorem weight_quad13 (w : ℕ → ℝ≥0∞) : clockwiseDissectionWeight w E₁₃ = w 2 * w 2 := by
  rw [← rotate_quad02_one, clockwiseDissectionWeight_clockwiseRotate, weight_quad02]

private theorem quad_normalizer (w : ℕ → ℝ≥0∞) :
    clockwiseDissectionNormalizer w 3 = w 3 + w 2 * w 2 + w 2 * w 2 := by
  rw [clockwiseDissectionNormalizer, ← quadEquiv.sum_comp (fun D => clockwiseDissectionWeight w D),
    Fin.sum_univ_three]
  change clockwiseDissectionWeight w E₃ + clockwiseDissectionWeight w E₀₂ + clockwiseDissectionWeight w E₁₃ = _
  rw [weight_empty_quad, weight_quad02, weight_quad13]

private def smallWeights (a b c : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then a else if k = 2 then b else if k = 3 then c else 0

private def smallPMF (a b c : ℝ≥0) (h : a + b + c = 1) : PMF ℕ :=
  PMF.ofFinset (smallWeights a b c) {0,2,3} (by
    simp [smallWeights, ← ENNReal.coe_add, ← add_assoc, h]) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [smallWeights, hk.1, hk.2.1, hk.2.2])

private def fairBinary : PMF ℕ := smallPMF (1/2) (1/2) 0 (by norm_num)

private def positiveEmpty : PMF ℕ := smallPMF (2047/4096) (1/2) (1/4096) (by norm_num)

private theorem fairBinary_pos : 0 < clockwiseDissectionNormalizer fairBinary 3 := by
  rw [quad_normalizer]
  change 0 < (0 : ℝ≥0∞) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0)
  norm_num [← ENNReal.coe_mul, ← ENNReal.coe_add]

private theorem positiveEmpty_pos : 0 < clockwiseDissectionNormalizer positiveEmpty 3 := by
  rw [quad_normalizer]
  change 0 < (↑(1/4096 : ℝ≥0) : ℝ≥0∞) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0) +
    ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0)
  norm_num [← ENNReal.coe_mul, ← ENNReal.coe_add]

private theorem fairBinary_atom (i : Fin 3) : clockwiseDissectionPMF fairBinary 3 fairBinary_pos
    (quadEquiv i) = if i = 0 then 0 else ↑(1/2 : ℝ≥0) := by
  have hn : clockwiseDissectionNormalizer fairBinary 3 = ↑(1/2 : ℝ≥0) := by
    rw [quad_normalizer]
    change 0 + (↑(1/2 : ℝ≥0) : ℝ≥0∞) * ↑(1/2 : ℝ≥0) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0) = _
    rw [zero_add, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    exact_mod_cast (by norm_num : (1/2 : ℝ≥0) * (1/2) + (1/2) * (1/2) = 1/2)
  have hq02 : clockwiseDissectionWeight fairBinary E₀₂ = ↑(1/4 : ℝ≥0) := by
    rw [weight_quad02]
    change (↑(1/2 : ℝ≥0) : ℝ≥0∞) * ↑(1/2 : ℝ≥0) = _
    rw [← ENNReal.coe_mul]
    exact_mod_cast (by norm_num : (1/2 : ℝ≥0) * (1/2) = 1/4)
  have hq13 : clockwiseDissectionWeight fairBinary E₁₃ = ↑(1/4 : ℝ≥0) := by
    rw [← rotate_quad02_one, clockwiseDissectionWeight_clockwiseRotate, hq02]
  rw [clockwiseDissectionPMF_apply, hn]
  fin_cases i
  · change clockwiseDissectionWeight fairBinary E₃ / ↑(1/2 : ℝ≥0) = 0
    rw [weight_empty_quad]
    change (0 : ℝ≥0∞) / ↑(1/2 : ℝ≥0) = _
    simp
  · change clockwiseDissectionWeight fairBinary E₀₂ / ↑(1/2 : ℝ≥0) = ↑(1/2 : ℝ≥0)
    rw [hq02, ← ENNReal.coe_div (by norm_num)]
    exact_mod_cast (by norm_num : (1/4 : ℝ≥0) / (1/2) = 1/2)
  · change clockwiseDissectionWeight fairBinary E₁₃ / ↑(1/2 : ℝ≥0) = ↑(1/2 : ℝ≥0)
    rw [hq13, ← ENNReal.coe_div (by norm_num)]
    exact_mod_cast (by norm_num : (1/4 : ℝ≥0) / (1/2) = 1/2)

private theorem positiveEmpty_atom :
    clockwiseDissectionPMF positiveEmpty 3 positiveEmpty_pos E₃ = ↑(1/2049 : ℝ≥0) := by
  rw [clockwiseDissectionPMF_apply, quad_normalizer, weight_empty_quad]
  change (↑(1/4096 : ℝ≥0) : ℝ≥0∞) /
    (↑(1/4096 : ℝ≥0) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0) + ↑(1/2 : ℝ≥0) * ↑(1/2 : ℝ≥0)) =
      ↑(1/2049 : ℝ≥0)
  rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_add,
    ← ENNReal.coe_div (by norm_num)]
  exact_mod_cast (by norm_num :
    (1/4096 : ℝ≥0) / (1/4096 + (1/2) * (1/2) + (1/2) * (1/2)) = 1/2049)

private theorem four_squared : (4 : ℝ≥0∞) ^ 2 = 16 := by
  exact_mod_cast (show (4 : ℕ) ^ 2 = 16 by decide)

private theorem coverage_four :
    (16 : ℝ≥0∞) * (1 - 1 / 16) ^ 64 ≤ 16 * ENNReal.ofReal (Real.exp (-4)) := by
  gcongr
  simpa only [Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat, four_squared, one_div] using
    coverage_pow_le_exp 3

private theorem exponential_bound_lt_one :
    (64 : ℝ) / 2049 + 16 * Real.exp (-4) < 1 := by
  have h : (5/2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (5/2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h (by norm_num) (by decide)
  have he : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [← he] at hpow
  rw [Real.exp_neg]
  have hinv : (Real.exp 4)⁻¹ < (1/32 : ℝ) := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num at hpow ⊢
    linarith
  linarith

private noncomputable def fairRootAtoms (x : LeafDistanceTreeTriple 3) (D : ClockwiseDissection 4) : ℝ≥0∞ := by
  classical
  exact ∑ j : Fin 4, if x = rootLeafTriple hn₃ D j then (4 : ℝ≥0∞)⁻¹ else 0

private noncomputable def fairJointAtoms (x : LeafDistanceTreeTriple 3) (D : ClockwiseDissection 4) : ℝ≥0∞ := by
  classical
  exact ∑ k : Fin 4, (4 : ℝ≥0∞)⁻¹ *
    ∑ j : Fin 4, if x = rerootedPairTriple hn₃ D k j then (4 : ℝ≥0∞)⁻¹ else 0

private theorem fairBinary_full_atoms (x : LeafDistanceTreeTriple 3) :
    let atom := fairRootAtoms x
    let mass := (↑(1/2 : ℝ≥0) : ℝ≥0∞) * atom E₀₂ + ↑(1/2 : ℝ≥0) * atom E₁₃
    rerootedJointTripleLaw fairBinary hn₃ fairBinary_pos x = mass ∧
      rootLeafTripleLaw fairBinary hn₃ fairBinary_pos x = mass := by
  classical
  rw [rerootedJointTripleLaw_boundary, rootLeafTripleLaw_boundary]
  have hfour : (4 : ℝ≥0∞)⁻¹ * 2 = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  have hjoint (D : ClockwiseDissection 4) :
      ((uniformBoundary 3).bind fun k =>
        (uniformBoundary 3).map (rerootedPairTriple hn₃ D k)) x = fairJointAtoms x D := by
    rw [PMF.bind_apply, tsum_fintype, fairJointAtoms]
    simp [uniformBoundary, PMF.map_apply, tsum_fintype, Finset.mul_sum, mul_ite]
  have hroot (D : ClockwiseDissection 4) :
      ((uniformBoundary 3).map (rootLeafTriple hn₃ D)) x = fairRootAtoms x D := by
    rw [PMF.map_apply, tsum_fintype, fairRootAtoms]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x = rootLeafTriple hn₃ D j <;> simp [hj, uniformBoundary]
  have hrotate (D : ClockwiseDissection 4) (k : Fin 4) :
      (∑ j : Fin 4, if x = rerootedPairTriple hn₃ D k j then (4 : ℝ≥0∞)⁻¹ else 0) =
        fairRootAtoms x (clockwiseRotate D k) := by
    simp_rw [rerootedPairTriple_rotate]
    rw [fairRootAtoms]
    simpa only [Equiv.subRight_apply] using
      (Equiv.subRight k).sum_comp
        (fun j : Fin 4 => if x = rootLeafTriple hn₃ (clockwiseRotate D k) j
          then (4 : ℝ≥0∞)⁻¹ else 0)
  have hjoint_rotate (D : ClockwiseDissection 4) :
      fairJointAtoms x D = ∑ k : Fin 4, (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x (clockwiseRotate D k) := by
    rw [fairJointAtoms]
    apply Finset.sum_congr rfl
    intro k _
    rw [hrotate]
  have hquad02 : fairJointAtoms x E₀₂ =
      (↑(1/2 : ℝ≥0) : ℝ≥0∞) * fairRootAtoms x E₀₂ +
        ↑(1/2 : ℝ≥0) * fairRootAtoms x E₁₃ := by
    rw [hjoint_rotate]
    simp only [Fin.sum_univ_four, rotate_quad02_even]
    norm_num
    calc
      (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₀₂ + (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₁₃ +
          (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₀₂ + (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₁₃ =
        ((4 : ℝ≥0∞)⁻¹ * 2) * fairRootAtoms x E₀₂ +
          ((4 : ℝ≥0∞)⁻¹ * 2) * fairRootAtoms x E₁₃ := by ring
      _ = _ := by simp only [hfour]
  have hquad13 : fairJointAtoms x E₁₃ =
      (↑(1/2 : ℝ≥0) : ℝ≥0∞) * fairRootAtoms x E₀₂ +
        ↑(1/2 : ℝ≥0) * fairRootAtoms x E₁₃ := by
    rw [hjoint_rotate]
    simp only [Fin.sum_univ_four, rotate_quad13_even]
    norm_num
    calc
      (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₁₃ + (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₀₂ +
          (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₁₃ + (4 : ℝ≥0∞)⁻¹ * fairRootAtoms x E₀₂ =
        ((4 : ℝ≥0∞)⁻¹ * 2) * fairRootAtoms x E₀₂ +
          ((4 : ℝ≥0∞)⁻¹ * 2) * fairRootAtoms x E₁₃ := by ring
      _ = _ := by simp only [hfour]
  simp only [PMF.bind_apply, hjoint, hroot, tsum_fintype]
  rw [← quadEquiv.sum_comp (fun D => clockwiseDissectionPMF fairBinary 3 fairBinary_pos D *
    fairJointAtoms x D), Fin.sum_univ_three]
  rw [← quadEquiv.sum_comp (fun D => clockwiseDissectionPMF fairBinary 3 fairBinary_pos D *
    fairRootAtoms x D), Fin.sum_univ_three]
  simp only [fairBinary_atom]
  simp only [show quadEquiv 0 = E₃ from rfl,
    show quadEquiv 1 = E₀₂ from rfl, show quadEquiv 2 = E₁₃ from rfl]
  norm_num [hquad02, hquad13]
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    calc
      (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * 2 := by ring
      _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by simp)
  rw [← add_mul, hhalf, one_mul]

private def halfScale : Set.Ioi (0 : ℝ) := ⟨1/2, by norm_num⟩

private theorem triangulation_distortion (b : Bool) :
    clockwiseBoundaryDistortion hn₃ (quadTriangulation b) halfScale ≤ (1/2 : ℝ) := by
  apply clockwiseBoundaryDistortion_le
  intro i j
  simp only [PlantedLeafPoint.dist_eq, dist_vertex_eq_graphDist]
  have h := markedTripleTable_eq b i j
  have h1 := congrArg (fun x : ℕ × ℕ × PlaneTree => x.1) h
  have h2 := congrArg (fun x : ℕ × ℕ × PlaneTree => x.2.1) h
  change (ClockwiseDissection.graph hn₃ (quadTriangulation b)).dist i j = _ at h1
  change graphDist (clockwiseVertexEquivPlantedDualLeaf hn₃ (quadTriangulation b) i).1.1
    (clockwiseVertexEquivPlantedDualLeaf hn₃ (quadTriangulation b) j).1.1 = _ at h2
  rw [h1, h2]
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [markedTripleTable, quadDistanceTable, halfScale, addressP, addressQ, graphDist, lca]

private def rootBadQuad (D : ClockwiseDissection 4) : Prop :=
  ∃ l : PlantedLeafPoint (plantTree (clockwiseSuccessorDualTree hn₃ D).mirror),
    (1 : ℝ) ≤ |((ClockwiseDissection.graph hn₃ D).dist 0
        ((clockwiseVertexEquivPlantedDualLeaf hn₃ D).symm l) : ℝ) - (1/2 : ℝ) * (graphDist [] l.1.1 : ℝ)|

private theorem triangle_not_rootBad (b : Bool) : ¬rootBadQuad (quadTriangulation b) := by
  rintro ⟨l, hl⟩
  let D := quadTriangulation b
  let j := (clockwiseVertexEquivPlantedDualLeaf hn₃ D).symm l
  have he := (clockwiseVertexEquivPlantedDualLeaf hn₃ D).apply_symm_apply l
  have hf := abs_clockwiseGraph_dist_sub_scaledLeafDist_le hn₃ D halfScale 0 j
  rw [clockwiseVertexEquivPlantedDualLeaf_zero, PlantedLeafPoint.dist_eq, dist_vertex_eq_graphDist, he] at hf
  change |((ClockwiseDissection.graph hn₃ D).dist 0 j : ℝ) -
    (1/2 : ℝ) * (graphDist [] l.1.1 : ℝ)| ≤ _ at hf
  linarith [hf.trans (triangulation_distortion b)]

private theorem rootBadQuad_iff (D : ClockwiseDissection 4) : rootBadQuad D ↔ D = E₃ := by
  constructor
  · intro h
    rcases quad_cases D with rfl | rfl | rfl
    · rfl
    · exact (triangle_not_rootBad false h).elim
    · exact (triangle_not_rootBad true h).elim
  · intro h
    subst D
    refine ⟨clockwiseVertexEquivPlantedDualLeaf hn₃ E₃ 2, ?_⟩
    rw [Equiv.symm_apply_apply, addrEmpty, quad_graph_distance]
    have he : ¬IsEdge (reflectToClockwise (PolygonDissection.empty 3)).dissection s(0,2) := by decide
    norm_num [he, addressStar, graphDist_root]

private theorem positiveEmpty_root_bound :
    (clockwiseDissectionPMF positiveEmpty 3 positiveEmpty_pos).toOuterMeasure {D | rootBadQuad D} ≤
      ↑(1/2049 : ℝ≥0) := by
  have h : {D | rootBadQuad D} = {E₃} := Set.ext rootBadQuad_iff
  rw [h, PMF.toOuterMeasure_apply_singleton, positiveEmpty_atom]

example :
    let mass := (clockwiseDissectionPMF positiveEmpty 3 positiveEmpty_pos).toOuterMeasure
      {D | ∃ u v : Fin 4, rerootedPairDistanceBad hn₃ (1/2) 1 D (u,v)}
    (mass ≤ (64 : ℝ≥0∞) * ↑(1/2049 : ℝ≥0) + 16 * (1 - 1/16) ^ 64) ∧
      (mass ≤ (64 : ℝ≥0∞) * ↑(1/2049 : ℝ≥0) + 16 * ENNReal.ofReal (Real.exp (-4))) := by
  have h := dissection_allPairs_probability_le positiveEmpty hn₃ positiveEmpty_pos (1/2) 1
    (↑(1/2049 : ℝ≥0) : ℝ≥0∞) positiveEmpty_root_bound
  have hfour : (3 : ℝ≥0∞) + 1 = 4 := by
    exact_mod_cast (show (3 : ℕ) + 1 = 4 by decide)
  have hc : (4 : ℝ≥0∞) ^ 3 = 64 := by
    exact_mod_cast (show (4 : ℕ) ^ 3 = 64 by decide)
  simpa only [rerootedPairDistanceBad, pairDistanceBad, rerootedPairTriple, hfour, hc, four_squared,
    Nat.reduceAdd, Nat.reducePow, Nat.cast_ofNat, one_div] using h

end BGW.Combinatorics.Dissection
