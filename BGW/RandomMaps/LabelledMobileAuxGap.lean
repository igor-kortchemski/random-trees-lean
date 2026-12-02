/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion
import all BGW.RandomMaps.LabelledMobileAuxFaces

/-!
# Successor arcs in a contour interval

A cyclic coordinate starting at a given corner lets us express the first label descent
and the order of the incoming darts in the target wedge.
-/

noncomputable section
namespace BGW.RandomMaps

private def contourAdvance {N : ℕ} (j : Fin N) (k : ℕ) : Fin N :=
  ⟨(j.1 + k) % N, Nat.mod_lt _ j.pos⟩

private theorem contourAdvance_zero {N : ℕ} (j : Fin N) : contourAdvance j 0 = j :=
  Fin.ext (by simp [contourAdvance, Nat.mod_eq_of_lt j.2])

private theorem contourAdvance_add {N : ℕ} (j : Fin N) (a b : ℕ) :
    contourAdvance (contourAdvance j a) b = contourAdvance j (a + b) :=
  Fin.ext (by simp [contourAdvance, Nat.add_assoc])

private theorem contourAdvance_period {N : ℕ} (j : Fin N) (a : ℕ) :
    contourAdvance j (a + N) = contourAdvance j a :=
  Fin.ext (by simp [contourAdvance, ← Nat.add_assoc])

private theorem contourAdvance_full {N : ℕ} (j : Fin N) : contourAdvance j N = j := by
  simpa only [Nat.zero_add] using (contourAdvance_period j 0).trans (contourAdvance_zero j)

private def contourOffset {N : ℕ} (j i : Fin N) : ℕ := (i.1 + N - j.1) % N

private theorem contourOffset_lt {N : ℕ} (j i : Fin N) : contourOffset j i < N :=
  Nat.mod_lt _ j.pos

private theorem contourAdvance_offset {N : ℕ} (j i : Fin N) :
    contourAdvance j (contourOffset j i) = i := by
  apply Fin.ext
  change (j.1 + (i.1 + N - j.1) % N) % N = i.1
  rw [Nat.add_mod_mod, show j.1 + (i.1 + N - j.1) = i.1 + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private theorem contourOffset_advance {N : ℕ} (j : Fin N) (k : ℕ) :
    contourOffset j (contourAdvance j k) = k % N := by
  change ((j.1 + k) % N + N - j.1) % N = k % N
  have hj := j.2
  have hh := Nat.mod_lt (j.1 + k) j.pos
  have hcancel : (j.1 + k) % N + N - j.1 + j.1 = (j.1 + k) % N + N := by omega
  apply Nat.ModEq.add_right_cancel' j.1
  rw [hcancel, Nat.add_comm k j.1]
  exact (Nat.mod_modEq _ _).add_right N |>.trans (by simp [Nat.ModEq])

private theorem contourAdvance_inj {N : ℕ} (j : Fin N) {a b : ℕ}
    (ha : a < N) (hb : b < N) (h : contourAdvance j a = contourAdvance j b) : a = b := by
  have he := congrArg (contourOffset j) h
  simpa only [contourOffset_advance, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using he

private theorem contourAdvance_pred {N : ℕ} (j : Fin N) :
    contourAdvance j (N - 1) = (finRotate N).symm j := by
  rw [← precedingCorner_zero j]
  apply Fin.ext
  change (j.1 + (N - 1)) % N = (j.1 + N - 1 - 0) % N
  congr 1
  have := j.pos
  omega

private def cellContourLabel {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) : ℤ :=
  whiteContourLabel T.1 (cellSource T i)

private theorem cellContourLabel_step {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (k : ℕ) :
    cellContourLabel T (contourAdvance j (k + 1)) ≥
      cellContourLabel T (contourAdvance j k) - 1 := by
  let i := contourAdvance j k
  have hc : cellSource T (contourAdvance i 1) = contourAdvance (cellSource T i) 1 := by
    apply Fin.ext
    change (i.1 + 1) % (n - 1) = (i.1 + 1) % (T.1.tree.size - 1)
    rw [T.2.1]
  rw [← contourAdvance_add]
  change whiteContourLabel T.1 (cellSource T (contourAdvance i 1)) ≥
    whiteContourLabel T.1 (cellSource T i) - 1
  rw [hc]
  exact whiteContourLabel_cyclic_step T.1 (cellSource T i)

private theorem cellSuccessor_none {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    cellSuccessor T i = none ↔ cellContourLabel T i = minLabel T.1 := by
  rw [cellSuccessor, Option.map_eq_none_iff]
  exact bdgjsSuccessor_none_iff T.1 (cellSource T i)

private theorem cellContourLabel_min {n K : ℕ} (T : LabelledMobileCell n K) (i : Fin (n - 1)) :
    minLabel T.1 ≤ cellContourLabel T i := by
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(whiteContourLeaf T.1 (cellSource T i)).1, Finset.mem_univ _, rfl⟩

private theorem cellSuccessor_some_iff {n K : ℕ} (T : LabelledMobileCell n K)
    (i j : Fin (n - 1)) : cellSuccessor T i = some j ↔
    cellContourLabel T j = cellContourLabel T i - 1 ∧
      ∃ k, 0 < k ∧ k < n - 1 ∧ contourAdvance i k = j ∧
        ∀ l, 0 < l → l < k →
          cellContourLabel T (contourAdvance i l) ≠ cellContourLabel T i - 1 := by
  let p (u : Fin (T.1.tree.size - 1)) := decide (whiteContourLabel T.1 u = cellContourLabel T i - 1)
  let l := cyclicWhiteContour T.1 (cellSource T i)
  have hl : l.length = n - 1 := by simp [l, cyclicWhiteContour, T.2.1]
  have hc (k : ℕ) (hk : k < l.length) :
      l[k] = cellSource T (contourAdvance i (k + 1)) := by
    apply Fin.ext
    simp only [l, cyclicWhiteContour, List.getElem_map, List.getElem_range, cellSource,
      Fin.val_cast, contourAdvance]
    rw [T.2.1, Nat.add_right_comm, Nat.add_assoc]
  have hmap (a : Option (Fin (T.1.tree.size - 1))) :
      a.map (Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1)) = some j ↔
        a = some (cellSource T j) := by
    cases a with
    | none => simp
    | some a =>
      simp only [Option.map_some, Option.some.injEq]
      constructor <;> intro h <;> apply Fin.ext
      · have e := congrArg Fin.val h
        exact e
      · have e := congrArg Fin.val h
        exact e
  have hs : cellSuccessor T i = some j ↔
      cellContourLabel T i ≠ minLabel T.1 ∧ l.find? p = some (cellSource T j) := by
    rw [cellSuccessor, hmap, bdgjsSuccessor]
    change (if cellContourLabel T i = minLabel T.1 then none else l.find? p) = _ ↔ _
    split <;> simp_all
  rw [hs, List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨_, hj, a, ha, he, hmin⟩
    have heq : contourAdvance i (a + 1) = j := by
      have e := congrArg Fin.val ((hc a ha).symm.trans he)
      exact Fin.ext e
    have hp : cellContourLabel T j = cellContourLabel T i - 1 := of_decide_eq_true hj
    have hlt : a + 1 < n - 1 := by
      by_contra! hn
      have heN : a + 1 = n - 1 := by omega
      rw [heN, contourAdvance_full] at heq
      subst j
      omega
    refine ⟨hp, a + 1, by omega, hlt, heq, fun b hb hab h => ?_⟩
    have hn := hmin (b - 1) (by omega)
    rw [hc, show b - 1 + 1 = b by omega] at hn
    have ht : p (cellSource T (contourAdvance i b)) = true := decide_eq_true h
    rw [ht] at hn
    cases hn
  · rintro ⟨hj, a, ha, haN, rfl, hmin⟩
    refine ⟨?_, decide_eq_true hj, a - 1, by omega, ?_, ?_⟩
    · have h := cellContourLabel_min T (contourAdvance i a)
      omega
    · rw [hc, show a - 1 + 1 = a by omega]
    · intro b hb
      rw [hc]
      have hn : ¬ p (cellSource T (contourAdvance i (b + 1))) = true := by
        intro ht
        exact hmin (b + 1) (by omega) (by omega) (of_decide_eq_true ht)
      rw [Bool.eq_false_iff.mpr hn]
      rfl

private theorem first_weakly_lower_label (z : ℕ → ℤ)
    (hstep : ∀ k, z (k + 1) ≥ z k - 1) {a b : ℕ} {h : ℤ}
    (ha : z a > h) (hab : a < b) (hb : z b ≤ h) :
    ∃ r, a < r ∧ r ≤ b ∧ z r = h ∧ ∀ k, a ≤ k → k < r → h < z k := by
  let hex : ∃ r, a < r ∧ z r ≤ h := ⟨b, hab, hb⟩
  let r := Nat.find hex
  have hr : a < r ∧ z r ≤ h := Nat.find_spec hex
  have hmin (k : ℕ) (hak : a ≤ k) (hkr : k < r) : h < z k := by
    rcases eq_or_lt_of_le hak with rfl | hak
    · exact ha
    · by_contra! hle
      exact (Nat.find_min hex hkr) ⟨hak, hle⟩
  have hprev := hmin (r - 1) (by omega) (by omega)
  have hs := hstep (r - 1)
  rw [show r - 1 + 1 = r by omega] at hs
  exact ⟨r, hr.1, Nat.find_min' hex ⟨hab, hb⟩, by omega, hmin⟩

private theorem cellSuccessor_of_firstDrop {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) {a b : ℕ} (hab : a < b) (hb : b ≤ a + (n - 1) - 1)
    (he : cellContourLabel T (contourAdvance j b) =
      cellContourLabel T (contourAdvance j a) - 1)
    (hbefore : ∀ c, a < c → c < b → cellContourLabel T (contourAdvance j c) ≠
      cellContourLabel T (contourAdvance j a) - 1) :
    cellSuccessor T (contourAdvance j a) = some (contourAdvance j b) := by
  apply (cellSuccessor_some_iff T _ _).mpr
  refine ⟨he, b - a, by omega, by omega, ?_, ?_⟩
  · rw [contourAdvance_add, Nat.add_sub_of_le hab.le]
  · intro d hd hdb
    rw [contourAdvance_add]
    exact hbefore (a + d) (by omega) (by omega)

end BGW.RandomMaps
