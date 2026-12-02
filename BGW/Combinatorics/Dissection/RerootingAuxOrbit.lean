/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.MetricTransport
import BGW.Combinatorics.Dissection.GeodesicAux
import all BGW.Combinatorics.Dissection.DualTreeAux
import Mathlib.Data.List.Rotate

/-!
# Face orbits and incidence under a change of parent

Within one face period each dart has a unique rank from a chosen incident
dart. Changing that dart shifts all ranks modulo the face degree.
-/

namespace BGW.Combinatorics.Dissection

open Internal

private theorem faceOrbit_reflect {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a : Dart n} (ha : a ∈ F.1) :
    flipDart a ∈ darts (reflect D.dissection) ∧
      faceDegree (faceOf (reflect D.dissection) (flipDart a)) = F.1.card ∧ a ∈ clockwiseDarts D := by
  let M := geodesicFaceModel hn D
  obtain ⟨G, hG⟩ := (clockwiseFaceEquiv M).surjective F
  have he : G.1.image flipDart = F.1 := (clockwiseFaceEquiv_val M G).symm.trans
    (congrArg Subtype.val hG)
  have hmem : flipDart a ∈ G.1 := by
    apply (mem_image_flipDart (a := flipDart a)).1
    simpa only [flipDart_flipDart, he] using ha
  have hvalid := mem_darts_of_mem_faces G.2 hmem
  refine ⟨hvalid, ?_, (M.mem_valid _).2 hvalid⟩
  rw [eq_faceOf_of_mem_faces G.2 hmem, faceDegree, ← he, Finset.card_image_of_injective]
  exact (show Function.Involutive (flipDart : Dart n → Dart n) from flipDart_flipDart).injective

private theorem faceIterate_mod {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a : Dart n} (ha : a ∈ F.1) (j : ℕ) :
    (clockwiseNextDart D)^[j % F.1.card] a = (clockwiseNextDart D)^[j] a := by
  obtain ⟨hv, hc, hD⟩ := faceOrbit_reflect hn F ha
  let M := geodesicFaceModel hn D
  apply (show Function.Involutive (flipDart : Dart n → Dart n)
    from flipDart_flipDart).injective
  have hmap (k : ℕ) : (nextDart (reflect D.dissection))^[k] (flipDart a) =
      flipDart ((clockwiseNextDart D)^[k] a) := M.map_iterate a hD k
  rw [← hmap, ← hmap, ← val_iterate_faceSucc _ ⟨_, hv⟩,
    ← val_iterate_faceSucc _ ⟨_, hv⟩, ← hc, faceDegree_faceOf hv,
    Function.iterate_mod_minimalPeriod_eq]

private theorem faceIterate_inj {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a : Dart n} (ha : a ∈ F.1) {i j : ℕ}
    (hi : i < F.1.card) (hj : j < F.1.card) (h : (clockwiseNextDart D)^[i] a = (clockwiseNextDart D)^[j] a) :
    i = j := by
  obtain ⟨hv, hc, hD⟩ := faceOrbit_reflect hn F ha
  let M := geodesicFaceModel hn D
  apply iterate_nextDart_injective_below_faceDegree hv (by rwa [hc]) (by rwa [hc])
  rw [M.map_iterate a hD, M.map_iterate a hD]
  exact congrArg flipDart h

private theorem faceIterate_surj {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a b : Dart n} (ha : a ∈ F.1) (hb : b ∈ F.1) :
    ∃ j < F.1.card, (clockwiseNextDart D)^[j] a = b := by
  let M := geodesicFaceModel hn D
  obtain ⟨G, hG⟩ := (clockwiseFaceEquiv M).surjective F
  have he : G.1.image flipDart = F.1 := (clockwiseFaceEquiv_val M G).symm.trans
    (congrArg Subtype.val hG)
  have hmem (c : Dart n) (hc : c ∈ F.1) : flipDart c ∈ G.1 := by
    apply (mem_image_flipDart (a := flipDart c)).1
    simpa only [flipDart_flipDart, he] using hc
  obtain ⟨j, hj⟩ := (mem_face_iff G.2 (hmem a ha)).mp (hmem b hb)
  obtain ⟨_, _, hD⟩ := faceOrbit_reflect hn F ha
  rw [M.map_iterate a hD] at hj
  refine ⟨j % F.1.card, Nat.mod_lt _ (Finset.card_pos.mpr ⟨a, ha⟩), ?_⟩
  rw [faceIterate_mod hn F ha]
  exact (show Function.Involutive (flipDart : Dart n → Dart n)
    from flipDart_flipDart).injective hj

private theorem faceConnects_unique {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) (x : ClockwiseDualFaces D ⊕ Fin (n + 1))
    {a b : Dart n} (ha : a ∈ F.1) (hb : b ∈ F.1)
    (hax : ClockwiseDualConnects D a x) (hbx : ClockwiseDualConnects D b x) : a = b := by
  let E := reflect D.dissection
  let M := geodesicFaceModel hn D
  obtain ⟨G, hG⟩ := (clockwiseFaceEquiv M).surjective F
  obtain ⟨y, hy⟩ := (clockwiseLabelEquiv M).surjective x
  have he : G.1.image flipDart = F.1 := (clockwiseFaceEquiv_val M G).symm.trans
    (congrArg Subtype.val hG)
  have hmem (c : Dart n) (hc : c ∈ F.1) : flipDart c ∈ G.1 := by
    apply (mem_image_flipDart (a := flipDart c)).1
    simpa only [flipDart_flipDart, he] using hc
  have hinc (c : Dart n) (hc : ClockwiseDualConnects D c x) : plantedConnects (flipDart c) y := by
    apply (clockwiseConnects_iff M _ y).1
    have hc' : clockwiseConnects M c x := by
      cases x <;> exact hc
    simpa only [flipDart_flipDart, hy] using hc'
  apply (show Function.Involutive (flipDart : Dart n → Dart n)
    from flipDart_flipDart).injective
  rcases y with ⟨⟩ | y
  · exact (hinc a hax).trans (hinc b hbx).symm
  obtain ⟨P, hP⟩ := (spanFaceEquiv hn E).surjective G
  obtain ⟨Q, hQ⟩ := (spanNodeEquiv hn E).surjective y
  have hi (c : Dart n) (hc : c ∈ F.1) (hx : ClockwiseDualConnects D c x) :
      (Q ∈ kids P.1 ∧ flipDart c = fwd Q) ∨
        (P.1 ∈ kids Q ∧ flipDart c = back P.1) := by
    apply (span_incidence hn P.1 Q P.2 _).1
    constructor
    · have h := hmem c hc
      rw [← hP] at h
      exact h
    · have h : dualConnects E (flipDart c) y := hinc c hx
      rw [← hQ] at h
      exact h
  rcases hi a ha hax with ⟨hPa, ha'⟩ | ⟨hQa, ha'⟩ <;>
    rcases hi b hb hbx with ⟨hPb, hb'⟩ | ⟨hQb, hb'⟩
  · exact ha'.trans hb'.symm
  · exact (lt_asymm (kid_width_lt hPa) (kid_width_lt hQb)).elim
  · exact (lt_asymm (kid_width_lt hPb) (kid_width_lt hQa)).elim
  · exact ha'.trans hb'.symm

private noncomputable def faceRank {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a : Dart n} (ha : a ∈ F.1) (b : Dart n) : ℕ := by
  classical
  exact if hb : b ∈ F.1 then (faceIterate_surj hn F ha hb).choose else 0

private theorem faceRank_spec {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a b : Dart n} (ha : a ∈ F.1) (hb : b ∈ F.1) :
    faceRank hn F ha b < F.1.card ∧
      (clockwiseNextDart D)^[faceRank hn F ha b] a = b := by
  classical
  rw [faceRank, dite_eq_left hb]
  exact (faceIterate_surj hn F ha hb).choose_spec

private theorem faceRank_eq {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a b : Dart n} (ha : a ∈ F.1) (hb : b ∈ F.1) {j : ℕ}
    (hj : j < F.1.card) (he : (clockwiseNextDart D)^[j] a = b) : faceRank hn F ha b = j :=
  faceIterate_inj hn F ha (faceRank_spec hn F ha hb).1 hj
    ((faceRank_spec hn F ha hb).2.trans he.symm)

private def shiftRank (m p j : ℕ) : ℕ :=
  if p ≤ j then j - p else m + j - p

private theorem faceRank_shift {n : ℕ} (hn : 2 ≤ n) {D : ClockwiseDissection (n + 1)}
    (F : ClockwiseDualFaces D) {a p b : Dart n} (ha : a ∈ F.1) (hp : p ∈ F.1) (hb : b ∈ F.1) :
    faceRank hn F hp b =
      shiftRank F.1.card (faceRank hn F ha p) (faceRank hn F ha b) := by
  generalize hm : F.1.card = m
  have ⟨hr, hr'⟩ := faceRank_spec hn F ha hp
  have ⟨hs, hs'⟩ := faceRank_spec hn F ha hb
  rw [hm] at hr hs
  let r := faceRank hn F ha p
  let s := faceRank hn F ha b
  change r < m at hr
  change s < m at hs
  change (clockwiseNextDart D)^[r] a = p at hr'
  change (clockwiseNextDart D)^[s] a = b at hs'
  change faceRank hn F hp b = shiftRank m r s
  apply faceRank_eq hn F hp hb
  · rw [hm]
    unfold shiftRank
    split <;> omega
  · rw [← hr', ← Function.iterate_add_apply, ← faceIterate_mod hn F ha, hm]
    suffices (shiftRank m r s + r) % m = s by rwa [this]
    unfold shiftRank
    split_ifs with h
    · rw [show s - r + r = s by omega, Nat.mod_eq_of_lt hs]
    · rw [show m + s - r + r = m + s by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hs]

private theorem ge_last_of_descending {l : List ℕ} (hn : l ≠ [])
    (h : l.Pairwise (· > ·)) {a : ℕ} (ha : a ∈ l) : l.getLast hn ≤ a := by
  have he := List.dropLast_append_getLast hn
  rw [← he, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · rw [← he] at h
    exact ((List.pairwise_append.mp h).2.2 _ ha _ (by simp)).le
  · exact le_rfl

private theorem desc_shift_of_ge {l : List ℕ} (h : l.Pairwise (· > ·))
    (p m : ℕ) (hge : ∀ a ∈ l, p ≤ a) : (l.map (shiftRank m p)).Pairwise (· > ·) := by
  rw [List.pairwise_map]
  apply h.imp_of_mem
  intro a b ha hb hab
  have ha' : p ≤ a := hge a ha
  have hb' : p ≤ b := hge b hb
  simp only [shiftRank, ite_eq_left ha', ite_eq_left hb']
  omega

private theorem desc_shift_rotated {m p : ℕ} {l q : List ℕ}
    (hrot : List.IsRotated l (q ++ [p])) (h : l.Pairwise (· > ·))
    (hbound : ∀ a ∈ l, a < m) :
    ((q ++ [p]).map (shiftRank m p)).Pairwise (· > ·) := by
  obtain ⟨k, hk, hrot⟩ := List.isRotated_iff_mod.mp hrot
  rw [List.rotate_eq_drop_append_take hk] at hrot
  let A := l.take k
  let B := l.drop k
  change B ++ A = q ++ [p] at hrot
  have hab : A ++ B = l := List.take_append_drop _ _
  have ⟨hA, hB, hAB⟩ := List.pairwise_append.mp (hab.symm ▸ h)
  by_cases ha : A = []
  · have he : l = q ++ [p] := by
      simpa only [ha, List.append_nil, List.nil_append, ← hab] using hrot
    rw [← he]
    apply desc_shift_of_ge h
    intro a ha
    have hn : l ≠ [] := by simp [he]
    have hp : l.getLast hn = p := by
      apply Option.some.inj
      rw [← List.getLast?_eq_some_getLast hn, he, List.getLast?_concat]
    exact hp ▸ ge_last_of_descending hn h ha
  · have hp : A.getLast ha = p := by
      have hen : B ++ A ≠ [] := by simp [ha]
      have hlast : (B ++ A).getLast hen = p := by
        apply Option.some.inj
        rw [← List.getLast?_eq_some_getLast hen, hrot, List.getLast?_concat]
      rwa [List.getLast_append_right ha] at hlast
    have hpA : p ∈ A := hp ▸ List.getLast_mem ha
    have haGe (a : ℕ) (ha' : a ∈ A) : p ≤ a := hp ▸ ge_last_of_descending ha hA ha'
    have hbLt (b : ℕ) (hb : b ∈ B) : b < p := hAB p hpA b hb
    rw [← hrot, List.map_append, List.pairwise_append]
    refine ⟨?_, desc_shift_of_ge hA p m haGe, ?_⟩
    · rw [List.pairwise_map]
      apply hB.imp_of_mem
      intro a b ha hb hlt
      have ha' : a < p := hbLt a ha
      have hb' : b < p := hbLt b hb
      have hp' : p < m := hbound p (hab ▸ List.mem_append_left B hpA)
      simp only [shiftRank, ite_eq_right (not_le.mpr ha'), ite_eq_right (not_le.mpr hb')]
      omega
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have hy' : y < m := hbound y (hab ▸ List.mem_append_left B hy)
      have hx' : x < p := hbLt x hx
      have hp' : p ≤ y := haGe y hy
      simp only [shiftRank, ite_eq_right (not_le.mpr hx'), ite_eq_left hp']
      omega

end BGW.Combinatorics.Dissection
