/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.Law
import BGW.Combinatorics.Dissection.MetricTransport

/-!
# Rotation of the native polygon

Relabelling all vertices by a common offset preserves edges, dart orbits,
face weights and graph distances.
-/

noncomputable section

open scoped ENNReal BigOperators

namespace BGW.Combinatorics.Dissection

private theorem mem_image_iff_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) {f : α → β} (hf : Function.Injective f) (x : α) :
    f x ∈ s.image f ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp h
    exact hf he ▸ hy
  · exact Finset.mem_image_of_mem f

private theorem clockwiseDissection_ext {n : ℕ} {D E : ClockwiseDissection (n + 1)}
    (h : D.dissection.diagonals = E.dissection.diagonals) : D = E := by
  cases D
  cases E
  exact congrArg ClockwiseDissection.mk (PolygonDissection.ext h)

private def rotationIndex {n : ℕ} (k : Fin (n + 1)) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun j := j - k
  invFun j := j + k
  left_inv j := sub_add_cancel j k
  right_inv j := add_sub_cancel_right j k

private theorem rotation_offset {n : ℕ} (k u v : Fin (n + 1)) :
    (u - k) - (v - k) = u - v := by abel

private theorem rotation_boundarySide {n : ℕ} (k i : Fin (n + 1)) :
    Sym2.map (rotationIndex k) (boundarySide i) = boundarySide (i - k) := by
  change s(i - k, (i + 1) - k) = s(i - k, (i - k) + 1)
  congr 1
  abel

private theorem isBoundary_rotation {n : ℕ} (k : Fin (n + 1)) (a : Sym2 (Fin (n + 1))) :
    IsBoundary (Sym2.map (rotationIndex k) a) ↔ IsBoundary a := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + k, (Sym2.map.injective (rotationIndex k).injective) ?_⟩
    rw [hi, rotation_boundarySide, add_sub_cancel_right]
  · rintro ⟨i, rfl⟩
    exact ⟨i - k, rotation_boundarySide k i⟩

private theorem cyclicBetween_rotation {n : ℕ} (k a b c : Fin (n + 1)) :
    CyclicBetween (a - k) (b - k) (c - k) ↔ CyclicBetween a b c := by
  simp only [CyclicBetween, rotation_offset]

private theorem cross_rotation {n : ℕ} (k : Fin (n + 1)) (e f : Sym2 (Fin (n + 1))) :
    Cross (Sym2.map (rotationIndex k) e) (Sym2.map (rotationIndex k) f) ↔ Cross e f := by
  constructor
  · rintro ⟨a, b, c, d, he, hf, hab, hcd⟩
    have hmap := Sym2.map.injective (rotationIndex k).injective
    refine ⟨a + k, b + k, c + k, d + k, hmap ?_, hmap ?_, ?_, ?_⟩
    · change Sym2.map (rotationIndex k) e = s(a + k - k, c + k - k)
      simpa only [add_sub_cancel_right] using he
    · change Sym2.map (rotationIndex k) f = s(b + k - k, d + k - k)
      simpa only [add_sub_cancel_right] using hf
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hab
    · apply (cyclicBetween_rotation k _ _ _).1
      simpa only [add_sub_cancel_right] using hcd
  · rintro ⟨a, b, c, d, rfl, rfl, hab, hcd⟩
    exact ⟨a - k, b - k, c - k, d - k, rfl, rfl, (cyclicBetween_rotation k _ _ _).2 hab,
      (cyclicBetween_rotation k _ _ _).2 hcd⟩

/-- Rotate raw [CurienHaasKortchemski2015] diagonal labels by `-k` modulo the polygon size.
    Private helper. -/
private def clockwiseRotateDiagonals {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    Finset (Sym2 (Fin (n + 1))) :=
  D.dissection.diagonals.image (Sym2.map fun u => u - k)

/-- Polygon rotation preserves diagonal validity. -/
private theorem isDiagonal_clockwiseRotateDiagonals {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (e : Sym2 (Fin (n + 1))) (he : e ∈ clockwiseRotateDiagonals D k) :
    IsDiagonal e := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  have hd := D.dissection.isDiagonal a ha
  exact ⟨fun h => hd.1 ((Sym2.isDiag_map (rotationIndex k).injective).1 h),
    fun h => hd.2 ((isBoundary_rotation k a).1 h)⟩

/-- Polygon rotation preserves noncrossing. -/
private theorem noncrossing_clockwiseRotateDiagonals {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (e f : Sym2 (Fin (n + 1)))
    (he : e ∈ clockwiseRotateDiagonals D k) (hf : f ∈ clockwiseRotateDiagonals D k) :
    ¬Cross e f := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
  exact fun h => D.dissection.noncrossing a ha b hb ((cross_rotation k a b).1 h)

/-- Rotate a clockwise [CurienHaasKortchemski2015] dissection by `-k` modulo `n+1`. Private body
    helper. -/
private def clockwiseRotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    ClockwiseDissection (n + 1) :=
  ⟨{ diagonals := clockwiseRotateDiagonals D k
     isDiagonal := isDiagonal_clockwiseRotateDiagonals D k
     noncrossing := fun e he f hf => noncrossing_clockwiseRotateDiagonals D k e f he hf }⟩

private theorem mem_diagonals_rotate {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (a : Sym2 (Fin (n + 1))) :
    Sym2.map (rotationIndex k) a ∈ (clockwiseRotate D k).dissection.diagonals ↔
      a ∈ D.dissection.diagonals := by
  change Sym2.map (rotationIndex k) a ∈ D.dissection.diagonals.image
    (Sym2.map (rotationIndex k)) ↔ _
  exact mem_image_iff_of_inj _ (Sym2.map.injective (rotationIndex k).injective) a

private theorem isEdge_rotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k u v : Fin (n + 1)) :
    IsEdge (clockwiseRotate D k).dissection s(u - k, v - k) ↔ IsEdge D.dissection s(u, v) :=
  or_congr (isBoundary_rotation k s(u,v)) (mem_diagonals_rotate D k s(u,v))

private def rotationDart {n : ℕ} (k : Fin (n + 1)) : Dart n ≃ Dart n :=
  Equiv.prodCongr (rotationIndex k) (rotationIndex k)

private theorem isClockwiseDart_rotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1))
    (d : Dart n) : IsClockwiseDart (clockwiseRotate D k) (rotationDart k d) ↔ IsClockwiseDart D d := by
  unfold IsClockwiseDart
  refine or_congr (mem_diagonals_rotate D k s(d.1,d.2)) ?_
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i + k, (rotationDart k).injective (hi.trans ?_)⟩
    apply Prod.ext
    · change i = i + k - k
      abel
    · change i - 1 = i + k - 1 - k
      abel
  · rintro ⟨i, rfl⟩
    refine ⟨i - k, Prod.ext rfl ?_⟩
    change i - 1 - k = i - k - 1
    abel

private theorem clockwiseRotate_zero {n : ℕ} (D : ClockwiseDissection (n + 1)) : clockwiseRotate D 0 = D := by
  apply clockwiseDissection_ext
  change D.dissection.diagonals.image (Sym2.map (fun u : Fin (n + 1) => u - 0)) =
    D.dissection.diagonals
  simp

private theorem clockwiseRotate_rotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k l : Fin (n + 1)) :
    clockwiseRotate (clockwiseRotate D k) l = clockwiseRotate D (k + l) := by
  have h : (clockwiseRotate (clockwiseRotate D k) l).dissection.diagonals =
      (clockwiseRotate D (k + l)).dissection.diagonals := by
    change (D.dissection.diagonals.image (Sym2.map (fun u => u - k))).image
      (Sym2.map (fun u => u - l)) = D.dissection.diagonals.image (Sym2.map (fun u => u - (k + l)))
    rw [Finset.image_image]
    congr 1
    funext e
    induction e using Sym2.ind with
    | h a b => simp only [Function.comp_def, Sym2.map_mk, sub_sub]
  exact clockwiseDissection_ext h

private theorem clockwiseNextVertex_rotate {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k u v : Fin (n + 1)) :
    clockwiseNextVertex (clockwiseRotate D k) (v - k) (u - k) = clockwiseNextVertex D v u - k := by
  classical
  let e := rotationIndex k
  let A : Set (Fin (n + 1)) := {w | w ≠ u ∧ IsEdge D.dissection s(v,w)}
  let B : Set (Fin (n + 1)) := {w |
    w ≠ u - k ∧ IsEdge (clockwiseRotate D k).dissection s(v - k,w)}
  have hmem (w : Fin (n + 1)) : e w ∈ B ↔ w ∈ A := by
    exact and_congr e.injective.ne_iff (isEdge_rotate D k v w)
  have hnonempty : B.Nonempty ↔ A.Nonempty := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨e.symm w, (hmem _).1 (by rwa [Equiv.apply_symm_apply])⟩
    · rintro ⟨w, hw⟩
      exact ⟨e w, (hmem _).2 hw⟩
  by_cases hA : A.Nonempty
  · have hB := hnonempty.2 hA
    unfold clockwiseNextVertex
    rw [dite_eq_left hB, dite_eq_left hA]
    let a := Function.argminOn (fun w : Fin (n + 1) => (w - u).val) A hA
    let b := Function.argminOn (fun w : Fin (n + 1) => (w - (u - k)).val) B hB
    change b = e a
    have ha : a ∈ A := Function.argminOn_mem _ _ _
    have hb : b ∈ B := Function.argminOn_mem _ _ _
    have hab : e a ∈ B := (hmem a).2 ha
    have hba : e.symm b ∈ A := (hmem _).1 (by rwa [Equiv.apply_symm_apply])
    have ho (w : Fin (n + 1)) : e w - (u - k) = w - u := rotation_offset k w u
    have hle := Function.argminOn_le (fun w : Fin (n + 1) => (w - (u - k)).val) B hab
    have hge := Function.argminOn_le (fun w : Fin (n + 1) => (w - u).val) A hba
    change (b - (u - k)).val ≤ (e a - (u - k)).val at hle
    rw [← ho a, ← ho (e.symm b), Equiv.apply_symm_apply] at hge
    have he := Fin.ext (le_antisymm hle hge : (b - (u - k)).val = (e a - (u - k)).val)
    exact sub_left_injective he
  · unfold clockwiseNextVertex
    rw [dite_eq_right (fun h => hA (hnonempty.1 h)), dite_eq_right hA]

private theorem clockwiseNextDart_rotate {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (d : Dart n) :
    clockwiseNextDart (clockwiseRotate D k) (rotationDart k d) =
      rotationDart k (clockwiseNextDart D d) := by
  exact Prod.ext rfl (clockwiseNextVertex_rotate D k d.1 d.2)

private theorem clockwiseFaceOf_rotate {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (d : Dart n) :
    clockwiseFaceOf (clockwiseRotate D k) (rotationDart k d) = (clockwiseFaceOf D d).image (rotationDart k) := by
  classical
  have h (m : ℕ) (d : Dart n) :
      List.iterate (clockwiseNextDart (clockwiseRotate D k)) (rotationDart k d) m =
        (List.iterate (clockwiseNextDart D) d m).map (rotationDart k) := by
    induction m generalizing d with
    | zero => rfl
    | succ m ih => simp only [List.iterate, clockwiseNextDart_rotate, List.map_cons, ih]
  rw [clockwiseFaceOf, clockwiseFaceOf, h]
  ext a
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]


private theorem rotationFace_injective {n : ℕ} (k : Fin (n + 1)) :
    Function.Injective (Finset.image (rotationDart k)) := by
  intro F G h
  ext d
  constructor <;> intro hd
  · have he : rotationDart k d ∈ G.image (rotationDart k) :=
      h ▸ Finset.mem_image_of_mem (rotationDart k) hd
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
    exact (rotationDart k).injective he ▸ ha
  · have he : rotationDart k d ∈ F.image (rotationDart k) :=
      h.symm ▸ Finset.mem_image_of_mem (rotationDart k) hd
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
    exact (rotationDart k).injective he ▸ ha

private theorem nativeFaces_rotate {n : ℕ} (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    (clockwiseDarts (clockwiseRotate D k)).image (clockwiseFaceOf (clockwiseRotate D k)) =
      ((clockwiseDarts D).image (clockwiseFaceOf D)).image (Finset.image (rotationDart k)) := by
  classical
  have hd : clockwiseDarts (clockwiseRotate D k) = (clockwiseDarts D).image (rotationDart k) := by
    ext d
    obtain ⟨d, rfl⟩ := (rotationDart k).surjective d
    rw [mem_image_iff_of_inj _ (rotationDart k).injective d, mem_clockwiseDarts,
      mem_clockwiseDarts, isClockwiseDart_rotate]
  rw [hd, Finset.image_image, Finset.image_image]
  congr 1
  funext d
  exact clockwiseFaceOf_rotate D k d

private theorem clockwiseRotate_eq_small {n : ℕ} (D : ClockwiseDissection (n + 1))
    (k : Fin (n + 1)) (hn : n ≤ 1) : clockwiseRotate D k = D := by
  have noDiag : ∀ e : Sym2 (Fin (n + 1)), ¬IsDiagonal e := by
    have hd : n = 0 ∨ n = 1 := by omega
    rcases hd with rfl | rfl
    · let _ : DecidablePred (IsDiagonal (n := 0)) := fun e => by
        unfold IsDiagonal IsBoundary
        infer_instance
      decide
    · let _ : DecidablePred (IsDiagonal (n := 1)) := fun e => by
        unfold IsDiagonal IsBoundary
        infer_instance
      decide
  apply clockwiseDissection_ext
  have h : D.dissection.diagonals = ∅ := Finset.eq_empty_iff_forall_notMem.2
    fun e he => noDiag e (D.dissection.isDiagonal e he)
  change D.dissection.diagonals.image (Sym2.map (rotationIndex k)) = D.dissection.diagonals
  simp [h]

/-- Polygon rotation preserves every product face weight. -/
private theorem clockwiseDissectionWeight_clockwiseRotate (w : ℕ → ℝ≥0∞) {n : ℕ}
    (D : ClockwiseDissection (n + 1)) (k : Fin (n + 1)) :
    clockwiseDissectionWeight w (clockwiseRotate D k) = clockwiseDissectionWeight w D := by
  by_cases hn : 2 ≤ n
  · rw [clockwiseDissectionWeight_eq_prod w hn, clockwiseDissectionWeight_eq_prod w hn,
      nativeFaces_rotate, Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro F _
      rw [faceDegree, faceDegree, Finset.card_image_of_injective _ (rotationDart k).injective]
    · exact fun _ _ _ _ he => (rotationFace_injective k) he
  · rw [clockwiseRotate_eq_small D k (by omega)]

/-- Native dissection-graph distance is transported by polygon rotation. Private milestone. -/
private theorem dist_clockwiseRotate {n : ℕ} (hn : 2 ≤ n) (D : ClockwiseDissection (n + 1))
    (k u v : Fin (n + 1)) :
    (ClockwiseDissection.graph hn (clockwiseRotate D k)).dist (u - k) (v - k) =
      (ClockwiseDissection.graph hn D).dist u v := by
  let e : (ClockwiseDissection.graph hn D) ≃g (ClockwiseDissection.graph hn (clockwiseRotate D k)) :=
    { toEquiv := rotationIndex k
      map_rel_iff' := fun {u v} => isEdge_rotate D k u v }
  change (ClockwiseDissection.graph hn (clockwiseRotate D k)).dist (e u) (e v) =
    (ClockwiseDissection.graph hn D).dist u v
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (ClockwiseDissection.graph_connected hn D).exists_walk_length_eq_dist u v
    have h := SimpleGraph.dist_le (p.map e.toHom)
    change (ClockwiseDissection.graph hn (clockwiseRotate D k)).dist (e u) (e v) ≤ _ at h
    rwa [SimpleGraph.Walk.length_map, hp] at h
  · obtain ⟨p, hp⟩ := (ClockwiseDissection.graph_connected hn (clockwiseRotate D k)).exists_walk_length_eq_dist
      (e u) (e v)
    have h := SimpleGraph.dist_le (p.map e.symm.toHom)
    change (ClockwiseDissection.graph hn D).dist (e.toEquiv.symm (e.toEquiv u))
      (e.toEquiv.symm (e.toEquiv v)) ≤ _ at h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, SimpleGraph.Walk.length_map, hp] at h

end BGW.Combinatorics.Dissection
