/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.Combinatorics.Dissection.Exploration
import BGW.Combinatorics.Dissection.Geodesic

/-!
# Geodesic comparison fixtures

The empty triangle, empty square, two squares with one diagonal each, and the octagon from
the geodesic example give explicit dual labellings, boundary distances and exploration heights.
-/

namespace BGW.Combinatorics.Dissection

open ExplorationPosition BGW.PlaneTree

example : explorationStep L 0 0 = (0, L) := by decide
example : explorationStep L 2 0 = (1, R) := by decide
example : explorationStep L 1 0 = (1, U) := by decide
example : explorationStep L 1 1 = (1, L) := by decide
example : explorationStep R 0 0 = (0, R) := by decide
example : explorationStep R 0 2 = (1, L) := by decide
example : explorationStep R 0 1 = (1, U) := by decide
example : explorationStep U 1 0 = (0, R) := by decide
example : explorationStep U 0 1 = (0, L) := by decide
example : explorationStep U 1 1 = (1, U) := by decide

example (g d : ℕ → ℕ) : explorationRun g d 0 = (0, L) := explorationRun_zero g d

example : (explorationStep R 3 2).1 ≤ 1 + max 3 2 :=
  explorationStep_fst_le R 3 2

example : explorationHeight (node [leaf]) [] = 0 := explorationHeight_nil _

example : explorationHeight (node [node [leaf, leaf], leaf]) [0, 1] = 1 := by decide

example {s t : BGW.PlaneTree} {u v : List ℕ}
    (hlen : u.length = v.length)
    (hdata : ∀ i, i + 1 < u.length → ancestralData s u i = ancestralData t v i) :
    explorationHeight s u = explorationHeight t v :=
  explorationHeight_congr hlen hdata

private def localTree₁ : BGW.PlaneTree :=
  (plantTree (node [leaf, leaf])).1

private def localTree₂ : BGW.PlaneTree :=
  (plantTree (node [node [leaf, leaf], leaf])).1

example : localTree₁ ≠ localTree₂ := by
  intro h
  have he := congrArg (fun t : PlaneTree => t.degreeAt [0, 0]) h
  change (0 : ℕ) = 2 at he
  omega

example : localTree₁.IsVertex [0, 1] ∧ localTree₂.IsVertex [0, 1] :=
  ⟨⟨leaf, rfl⟩, ⟨leaf, rfl⟩⟩

example : explorationHeight localTree₁ [0, 1] = explorationHeight localTree₂ [0, 1] := by
  apply explorationHeight_eq_of_degreeAt_eq
  intro i hi
  change i + 1 < 2 at hi
  have hi0 : i = 0 := by omega
  subst i
  decide

private def square : ClockwiseDissection 4 := ⟨PolygonDissection.empty 3⟩

private theorem squareSize : 2 ≤ 3 := by decide

example : (square.graph squareSize).Connected := square.graph_connected squareSize

example : (clockwiseBoundaryDual squareSize square 0).1 = [] := by simp

example : (square.graph squareSize).dist 0 2 = 2 := by
  have h₀₁ : (square.graph squareSize).Adj 0 1 := Or.inl ⟨0, rfl⟩
  have h₁₂ : (square.graph squareSize).Adj 1 2 := Or.inl ⟨1, rfl⟩
  have hn : ¬ (square.graph squareSize).Adj 0 2 := by
    have h : ¬ IsBoundary (n := 3) s(0,2) := by
      unfold IsBoundary boundarySide
      decide
    exact fun he => he.elim h (Finset.notMem_empty _)
  have hl := (square.graph_connected squareSize).one_lt_dist_of_ne_of_not_adj (by decide) hn
  let walk := SimpleGraph.Walk.cons h₀₁ (SimpleGraph.Walk.cons h₁₂ .nil)
  have hu := SimpleGraph.dist_le walk
  change (square.graph squareSize).dist 0 2 ≤ 2 at hu
  omega

example (k : Fin 4) :
    |((square.graph squareSize).dist 0 k : ℝ) -
      (explorationHeight (plantTree (clockwiseSuccessorDualTree squareSize square).mirror).1
        (clockwiseBoundaryDual squareSize square k).1 : ℝ)| ≤ 1 :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one squareSize square k

example :
    (plantTree (clockwiseSuccessorDualTree squareSize square).mirror).1.degreeAt
      (clockwiseBoundaryDual squareSize square 2).1 = 0 :=
  degreeAt_clockwiseBoundaryDual squareSize square (by decide)

local instance (n : ℕ) (e : Sym2 (Fin (n + 1))) : Decidable (IsBoundary e) := by
  delta IsBoundary
  infer_instance

local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (a : Dart n) :
    Decidable (IsClockwiseDart D a) := by
  delta IsClockwiseDart
  infer_instance

local instance (n : ℕ) (D : ClockwiseDissection (n + 1)) (e : Sym2 (Fin (n + 1))) :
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

local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (a : Dart n) (x : Raw n) :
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

local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (x y : Raw n) :
    Decidable (rawAdj D x y) :=
  match x, y with
  | .inl F, y => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a y))
  | .inr k, .inl F => inferInstanceAs (Decidable (∃ a ∈ F, rawConnect D a (.inr k)))
  | .inr _, .inr _ => isFalse id

private def isChild (p u : List ℕ) : Prop := u = p ++ [u.getLastD 0]

local instance (p u : List ℕ) : Decidable (isChild p u) := by
  delta isChild
  infer_instance

private theorem isChild_append (p : List ℕ) (i : ℕ) : isChild p (p ++ [i]) := by
  simp [isChild]

private def rawOrder {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
    (x y : Raw n) (a : Dart n) (F : Finset (Dart n)) : Prop :=
  ∃ b ∈ F, ∃ c ∈ F, rawConnect D b x ∧ rawConnect D c y ∧
    ∃ r s : Fin F.card, 0 < r.val ∧ r < s ∧
      next^[r.val] a = c ∧ next^[s.val] a = b

local instance {n : ℕ} (D : ClockwiseDissection (n + 1)) (next : Dart n → Dart n)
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

local instance {n : ℕ} (faces : Finset (Finset (Dart n))) (x : Raw n) :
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

local instance {n : ℕ} (D : ClockwiseDissection (n + 1))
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

private def squareFace : Finset (Dart 3) := {(0,3), (3,2), (2,1), (1,0)}

private def squareTree : PlantedTree := plantTree (node [leaf, leaf, leaf])

private def squareLabel : List ℕ → Raw 3
  | [0] => .inl squareFace
  | [0, 0] => .inr 1
  | [0, 1] => .inr 2
  | [0, 2] => .inr 3
  | _ => .inr 0

private def squareNext (a : Dart 3) : Dart 3 :=
  (a.2, (![
    ![1, 2, 1, 2],
    ![3, 2, 3, 2],
    ![3, 0, 3, 0],
    ![1, 0, 1, 0]
  ]) a.1 a.2)

private def squareFaces : Finset (Finset (Dart 3)) :=
  {{(0,3), (3,2), (2,1), (1,0)}}

-- The finite certificate checks nested quantifiers over the explicitly listed addresses.
set_option maxRecDepth 4096 in
private def squareCertificate : Fixture square squareTree.1 squareLabel :=
  verifyTables squareNext squareFaces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [squareFaces, Finset.mem_singleton] at hF
      subst F
      exact ⟨[0], by decide, rfl⟩
    · decide
    · decide
    · decide)

example : (clockwiseBoundaryDual squareSize square 2).1 = [0, 1] :=
  fixture_address squareSize squareCertificate 2 _ (by decide) rfl

example :
    explorationHeight (plantTree (clockwiseSuccessorDualTree squareSize square).mirror).1
      (clockwiseBoundaryDual squareSize square 2).1 = 1 := by
  rw [fixture_address squareSize squareCertificate 2 [0, 1] (by decide) rfl,
    ← fixture_tree squareSize squareCertificate]
  decide

private def triangle : ClockwiseDissection 3 := ⟨PolygonDissection.empty 2⟩

private def triangleTree : PlantedTree := plantTree (node [leaf, leaf])

private def triangleLabel : List ℕ → Raw 2
  | [0] => .inl {(0,2), (2,1), (1,0)}
  | [0,0] => .inr 1
  | [0,1] => .inr 2
  | _ => .inr 0

private def triangleNext (a : Dart 2) : Dart 2 :=
  (a.2, (![
    ![1, 2, 1],
    ![2, 2, 0],
    ![1, 0, 0]
  ]) a.1 a.2)

private def triangleFaces : Finset (Finset (Dart 2)) :=
  {{(0,2), (2,1), (1,0)}}

set_option maxRecDepth 4096 in
private def triangleCertificate : Fixture triangle triangleTree.1 triangleLabel :=
  verifyTables triangleNext triangleFaces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [triangleFaces, Finset.mem_singleton] at hF
      subst F
      exact ⟨[0], by decide, rfl⟩
    · decide
    · decide
    · decide)

private def square02 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(0,2) (by unfold IsDiagonal; decide)⟩

private def square02Tree : PlantedTree := plantTree (node [node [leaf, leaf], leaf])

private def square02Label : List ℕ → Raw 3
  | [0] => .inl {(0,3), (3,2), (2,0)}
  | [0,0] => .inl {(0,2), (2,1), (1,0)}
  | [0,0,0] => .inr 1
  | [0,0,1] => .inr 2
  | [0,1] => .inr 3
  | _ => .inr 0

private def square02Next (a : Dart 3) : Dart 3 :=
  (a.2, (![
    ![1, 2, 1, 2],
    ![2, 2, 3, 2],
    ![3, 0, 3, 0],
    ![1, 0, 0, 0]
  ]) a.1 a.2)

private def square02Faces : Finset (Finset (Dart 3)) :=
  {{(0,3), (3,2), (2,0)},
    {(0,2), (2,1), (1,0)}}

set_option maxRecDepth 4096 in
private def square02Certificate : Fixture square02 square02Tree.1 square02Label :=
  verifyTables square02Next square02Faces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [square02Faces, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact ⟨[0], by decide, rfl⟩
      · exact ⟨[0,0], by decide, rfl⟩
    · decide
    · decide
    · decide)

private def square13 : ClockwiseDissection 4 :=
  ⟨PolygonDissection.singleton s(1,3) (by unfold IsDiagonal; decide)⟩

private def square13Tree : PlantedTree := plantTree (node [leaf, node [leaf, leaf]])

private def square13Label : List ℕ → Raw 3
  | [0] => .inl {(0,3), (3,1), (1,0)}
  | [0,0] => .inr 1
  | [0,1] => .inl {(1,3), (3,2), (2,1)}
  | [0,1,0] => .inr 2
  | [0,1,1] => .inr 3
  | _ => .inr 0

private def square13Next (a : Dart 3) : Dart 3 :=
  (a.2, (![
    ![1, 2, 1, 1],
    ![3, 2, 3, 2],
    ![3, 3, 3, 0],
    ![1, 0, 1, 0]
  ]) a.1 a.2)

private def square13Faces : Finset (Finset (Dart 3)) :=
  {{(0,3), (3,1), (1,0)},
    {(1,3), (3,2), (2,1)}}

set_option maxRecDepth 4096 in
private def square13Certificate : Fixture square13 square13Tree.1 square13Label :=
  verifyTables square13Next square13Faces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [square13Faces, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact ⟨[0], by decide, rfl⟩
      · exact ⟨[0,1], by decide, rfl⟩
    · decide
    · decide
    · decide)

private def octagonDiagonals : Finset (Sym2 (Fin 8)) := {s(1,7), s(1,6), s(2,4), s(4,6)}

private def octagon : ClockwiseDissection 8 where
  dissection := {
    diagonals := octagonDiagonals
    isDiagonal := by
      let (e : Sym2 (Fin 8)) : Decidable (IsDiagonal e) := by unfold IsDiagonal; infer_instance
      decide
    noncrossing := by
      let (e f : Sym2 (Fin 8)) : Decidable (Cross e f) := by
        unfold Cross CyclicBetween
        infer_instance
      decide
  }

private def octagonTree : PlantedTree :=
  let cherry := node [leaf, leaf]
  plantTree (node [leaf, node [node [leaf, cherry, cherry], leaf]])

private def octagonLabel : List ℕ → Raw 7
  | [0] => .inl {(0,7), (7,1), (1,0)}
  | [0,0] => .inr 1
  | [0,1] => .inl {(1,7), (7,6), (6,1)}
  | [0,1,0] => .inl {(1,6), (6,4), (4,2), (2,1)}
  | [0,1,0,0] => .inr 2
  | [0,1,0,1] => .inl {(2,4), (4,3), (3,2)}
  | [0,1,0,1,0] => .inr 3
  | [0,1,0,1,1] => .inr 4
  | [0,1,0,2] => .inl {(4,6), (6,5), (5,4)}
  | [0,1,0,2,0] => .inr 5
  | [0,1,0,2,1] => .inr 6
  | [0,1,1] => .inr 7
  | _ => .inr 0

private def octagonNext (a : Dart 7) : Dart 7 :=
  (a.2, (![
    ![1, 2, 1, 2, 2, 4, 1, 1],
    ![7, 2, 3, 2, 2, 4, 4, 6],
    ![7, 6, 3, 4, 3, 4, 4, 6],
    ![7, 6, 4, 4, 5, 4, 4, 6],
    ![7, 6, 1, 2, 5, 6, 5, 6],
    ![7, 6, 1, 2, 6, 6, 7, 6],
    ![7, 7, 1, 2, 2, 4, 7, 0],
    ![1, 0, 1, 2, 2, 4, 1, 0]
  ]) a.1 a.2)

private def octagonFaces : Finset (Finset (Dart 7)) :=
  {{(0,7), (7,1), (1,0)},
    {(1,7), (7,6), (6,1)},
    {(1,6), (6,4), (4,2), (2,1)},
    {(2,4), (4,3), (3,2)},
    {(4,6), (6,5), (5,4)}}

private def octagonBranchOrder (p : List ℕ) : Prop :=
  ∀ u ∈ octagonTree.1.vertices,
    isChild p u →
      childrenInOrder octagon octagonTree.1 octagonLabel octagonNext p u (octagonLabel u)

set_option maxRecDepth 4096 in
private theorem octagonOrderRoot : octagonBranchOrder [] := by
  delta octagonBranchOrder
  decide

set_option maxRecDepth 4096 in
private theorem octagonOrderFace₁ : octagonBranchOrder [0] := by
  delta octagonBranchOrder
  decide

set_option maxRecDepth 4096 in
private theorem octagonOrderFace₂ : octagonBranchOrder [0,1] := by
  delta octagonBranchOrder
  decide

set_option maxRecDepth 4096 in
private theorem octagonOrderFace₃ : octagonBranchOrder [0,1,0] := by
  delta octagonBranchOrder
  decide

private theorem octagonOtherParents :
    ∀ p ∈ octagonTree.1.vertices, ∀ u ∈ octagonTree.1.vertices, isChild p u →
      p = [] ∨ p = [0] ∨ p = [0,1] ∨ p = [0,1,0] ∨ ∃ k, octagonLabel u = .inr k := by
  decide

private theorem octagonOrder :
    ∀ p ∈ octagonTree.1.vertices, octagonBranchOrder p := by
  intro p hp u hu hpu
  rcases octagonOtherParents p hp u hu hpu with rfl | rfl | rfl | rfl | ⟨k, hk⟩
  · exact octagonOrderRoot u hu hpu
  · exact octagonOrderFace₁ u hu hpu
  · exact octagonOrderFace₂ u hu hpu
  · exact octagonOrderFace₃ u hu hpu
  · rw [hk]
    trivial

set_option maxRecDepth 4096 in
private def octagonCertificate : Fixture octagon octagonTree.1 octagonLabel :=
  verifyTables octagonNext octagonFaces (by decide) (by decide) (by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · intro F hF
      simp only [octagonFaces, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl
      · exact ⟨[0], by decide, rfl⟩
      · exact ⟨[0,1], by decide, rfl⟩
      · exact ⟨[0,1,0], by decide, rfl⟩
      · exact ⟨[0,1,0,1], by decide, rfl⟩
      · exact ⟨[0,1,0,2], by decide, rfl⟩
    · decide
    · decide
    · exact octagonOrder)

example :
    let t := (plantTree (clockwiseSuccessorDualTree (n := 7) (by decide) octagon).mirror).1
    t.IsVertex [0,1,0,2] ∧
      ancestralData t [0,1,0,2] 0 = (1,0) ∧ ancestralData t [0,1,0,2] 1 = (0,1) ∧
      ancestralData t [0,1,0,2] 2 = (2,0) ∧ explorationHeight t [0,1,0,2] = 2 := by
  dsimp only
  rw [← fixture_tree (by decide) octagonCertificate]
  exact ⟨⟨node [leaf, leaf], rfl⟩, by decide⟩

private theorem fixture_heights {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    {t : PlantedTree} {lab : List ℕ → Raw n} (h : Fixture D t.1 lab)
    (address : Fin (n + 1) → List ℕ) (height : Fin (n + 1) → ℕ)
    (hc : ∀ k, address k ∈ t.1.vertices ∧ lab (address k) = .inr k ∧
      explorationHeight t.1 (address k) = height k) (k : Fin (n + 1)) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree hn D).mirror).1 (clockwiseBoundaryDual hn D k).1 =
      height k := by
  obtain ⟨hm, hl, hh⟩ := hc k
  rw [fixture_address hn h k (address k) hm hl, ← fixture_tree hn h]
  exact hh

private theorem fixture_distances {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (d : Fin (n + 1) → ℕ) (h0 : d 0 = 0) (hz : ∀ k, d k = 0 → k = 0)
    (hl : ∀ a b, IsEdge (n := n) D.dissection s(a,b) → d b ≤ d a + 1)
    (hu : ∀ k, 0 < d k → ∃ j, IsEdge (n := n) D.dissection s(j,k) ∧ d j + 1 = d k)
    (k : Fin (n + 1)) :
    (D.graph hn).dist 0 k = d k := by
  apply le_antisymm
  · suffices H : ∀ m (x : Fin (n + 1)), d x = m → (D.graph hn).dist 0 x ≤ m from
      H _ k rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x hx
      by_cases h : m = 0
      · have hx' : x = 0 := hz _ (hx.trans h)
        simp [hx', h]
      obtain ⟨j, hj, hdj⟩ := hu x (by omega)
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mpr
        ((D.graph_adj hn j x).mpr hj)
      have ht := (D.graph_connected hn).dist_triangle (u := 0) (v := j) (w := x)
      have hj' := ih (d j) (by omega) j rfl
      omega
  · have H {a b : Fin (n + 1)} (p : (D.graph hn).Walk a b) :
        d b ≤ d a + p.length := by
      induction p with
      | nil => simp
      | @cons a b c h p ih =>
        have he := hl a b ((D.graph_adj hn a b).mp h)
        simp only [SimpleGraph.Walk.length_cons]
        omega
    obtain ⟨p, hp⟩ := (D.graph_connected hn).exists_walk_length_eq_dist 0 k
    simpa only [h0, zero_add, hp] using H p

example (k : Fin 3) : (triangle.graph (by decide)).dist 0 k = ![0,1,1] k :=
  fixture_distances (by decide) triangle _ rfl (by decide) (by decide) (by decide) k

example (k : Fin 3) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree (by decide) triangle).mirror).1
      (clockwiseBoundaryDual (by decide) triangle k).1 = ![0,0,1] k :=
  fixture_heights (by decide) triangleCertificate ![[],[0,0],[0,1]] _ (by decide) k

example (k : Fin 4) : (square.graph squareSize).dist 0 k = ![0,1,2,1] k :=
  fixture_distances squareSize square _ rfl (by decide) (by decide) (by decide) k

example (k : Fin 4) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree squareSize square).mirror).1
      (clockwiseBoundaryDual squareSize square k).1 = ![0,0,1,1] k :=
  fixture_heights squareSize squareCertificate ![[],[0,0],[0,1],[0,2]] _ (by decide) k

example (k : Fin 4) : (square02.graph squareSize).dist 0 k = ![0,1,1,1] k :=
  fixture_distances squareSize square02 _ rfl (by decide) (by decide) (by decide) k

example (k : Fin 4) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree squareSize square02).mirror).1
      (clockwiseBoundaryDual squareSize square02 k).1 = ![0,0,1,1] k :=
  fixture_heights squareSize square02Certificate ![[],[0,0,0],[0,0,1],[0,1]] _ (by decide) k

example (k : Fin 4) : (square13.graph squareSize).dist 0 k = ![0,1,2,1] k :=
  fixture_distances squareSize square13 _ rfl (by decide) (by decide) (by decide) k

example (k : Fin 4) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree squareSize square13).mirror).1
      (clockwiseBoundaryDual squareSize square13 k).1 = ![0,0,1,1] k :=
  fixture_heights squareSize square13Certificate ![[],[0,0],[0,1,0],[0,1,1]] _ (by decide) k

example (k : Fin 8) : (octagon.graph (by decide)).dist 0 k = ![0,1,2,3,3,3,2,1] k :=
  fixture_distances (by decide) octagon _ rfl (by decide) (by decide) (by decide) k

example (k : Fin 8) :
    explorationHeight (plantTree (clockwiseSuccessorDualTree (by decide) octagon).mirror).1
      (clockwiseBoundaryDual (by decide) octagon k).1 = ![0,0,1,2,3,3,2,1] k :=
  fixture_heights (by decide) octagonCertificate
    ![[],[0,0],[0,1,0,0],[0,1,0,1,0],[0,1,0,1,1],[0,1,0,2,0],[0,1,0,2,1],[0,1,1]]
    _ (by decide) k

example :
    let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel squareSize square)
    ClockwiseDualConnects square (0, 3) (label (clockwiseBoundaryDual squareSize square 0)) := by
  dsimp only
  exact (clockwiseDualConnects_boundaryDual squareSize square 0
    (Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel squareSize square)) (0, 3)).mpr rfl

example :
    let label := Classical.choose (exists_isClockwiseMirroredPlantedDualLabel squareSize square)
    ClockwiseDualConnects square (2, 1) (label (clockwiseBoundaryDual squareSize square 2)) ∧
      ¬ ClockwiseDualConnects square (1, 2) (label (clockwiseBoundaryDual squareSize square 2)) := by
  dsimp only
  have hlabel := Classical.choose_spec (exists_isClockwiseMirroredPlantedDualLabel squareSize square)
  have hne : ((1, 2) : Dart 3) ≠ (2, 2 - 1) := by decide
  exact ⟨(clockwiseDualConnects_boundaryDual squareSize square 2 hlabel (2, 1)).mpr rfl,
    fun h => hne ((clockwiseDualConnects_boundaryDual squareSize square 2 hlabel (1, 2)).mp h)⟩

private def boundaryComparison {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1)) : Prop :=
  ∀ k, |((D.graph hn).dist 0 k : ℝ) -
    (explorationHeight (plantTree (clockwiseSuccessorDualTree hn D).mirror).1
      (clockwiseBoundaryDual hn D k).1 : ℝ)| ≤ 1

example : boundaryComparison (by decide) triangle :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one _ _

example : boundaryComparison squareSize square02 :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one _ _

example : boundaryComparison squareSize square13 :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one _ _

example : boundaryComparison (by decide) octagon :=
  abs_clockwiseGraph_dist_zero_sub_explorationHeight_le_one _ _

end BGW.Combinatorics.Dissection
