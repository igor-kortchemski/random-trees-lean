/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxGap
import all BGW.RandomMaps.LabelledMobileAuxFaces
import all BGW.RandomMaps.LabelledMobileAuxInsertion

/-!
# The face walk across a contour gap

The walk follows successive label descents until it reaches the label at the corner
immediately before the gap. It then returns to the target dart of that corner.
-/

noncomputable section
namespace BGW.RandomMaps

private def reverseCornerScan {N : ℕ} (j : Fin N) : List (Fin N) :=
  (List.finRange N).map (precedingCorner j)

private theorem length_reverseCornerScan {N : ℕ} (j : Fin N) :
    (reverseCornerScan j).length = N := by simp [reverseCornerScan]

private theorem getElem_reverseCornerScan {N : ℕ} (j : Fin N) (k : ℕ)
    (hk : k < (reverseCornerScan j).length) :
    (reverseCornerScan j)[k] = contourAdvance j (N - 1 - k) := by
  have hkN : k < N := by simpa only [length_reverseCornerScan] using hk
  apply Fin.ext
  simp only [reverseCornerScan, List.getElem_map, List.getElem_finRange, precedingCorner,
    contourAdvance, Fin.val_cast]
  congr 1
  omega

private theorem reverseCornerScan_rotated {N : ℕ} (j : Fin N) :
    reverseCornerScan j = ((List.finRange N).rotate j.1).reverse := by
  apply List.ext_getElem (by simp [length_reverseCornerScan])
  intro k hk hk'
  rw [getElem_reverseCornerScan, List.getElem_reverse, List.getElem_rotate, List.getElem_finRange]
  apply Fin.ext
  simp only [List.length_rotate, List.length_finRange, contourAdvance, Fin.val_cast]
  rw [Nat.add_comm j.1]

private theorem getElem_reverseCornerScan_advance {N : ℕ} (j : Fin N)
    (b k : ℕ) (hk : k < (reverseCornerScan (contourAdvance j b)).length) :
    (reverseCornerScan (contourAdvance j b))[k] =
      contourAdvance j (if k < b then b - 1 - k else b + (N - 1 - k)) := by
  have hkN : k < N := by simpa only [length_reverseCornerScan] using hk
  rw [getElem_reverseCornerScan, contourAdvance_add]
  split
  · rw [show b + (N - 1 - k) = (b - 1 - k) + N by omega, contourAdvance_period]
  · rfl

private theorem filtered_suffix_at {α : Type*} (l : List α) (p : α → Bool)
    (r : ℕ) (hr : r < l.length) (hp : p l[r] = true) :
    l.filter p = (l.take r).filter p ++ l[r] :: (l.drop (r + 1)).filter p := by
  conv_lhs =>
    rw [← List.take_append_drop r l, ← List.getElem_cons_drop hr, List.filter_append,
      List.filter_cons_of_pos hp]

private theorem filtered_drop_eq_nil {α : Type*} (l : List α) (p : α → Bool) (r : ℕ)
    (h : ∀ k (hk : k < l.length), r ≤ k → p l[k] = false) :
    (l.drop r).filter p = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hx
  exact Bool.eq_false_iff.mp (h (r + k) (by omega) (by omega))

private theorem filtered_drop_starts_at {α : Type*} (l : List α) (p : α → Bool) (r s : ℕ)
    (hrs : r ≤ s) (hs : s < l.length) (hp : p l[s] = true)
    (h : ∀ k (hk : k < l.length), r ≤ k → k < s → p l[k] = false) :
    (l.drop r).filter p = l[s] :: (l.drop (s + 1)).filter p := by
  have hidx : s - r < (l.drop r).length := by simp only [List.length_drop]; omega
  have helem : (l.drop r)[s - r] = l[s] := by
    simp only [List.getElem_drop, Nat.add_sub_of_le hrs]
  have hsplit := filtered_suffix_at (l.drop r) p (s - r) hidx (by rwa [helem])
  rw [hsplit]
  have hnil : (((l.drop r).take (s - r)).filter p) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hx
    rw [List.getElem_drop]
    simp only [List.length_drop] at hk
    exact Bool.eq_false_iff.mp (h (r + k) (by omega) (by omega) (by omega))
  rw [hnil, List.nil_append, helem, List.drop_drop,
    show r + (s - r + 1) = s + 1 by omega]

private theorem q_source_of_cornerSuffix {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (i j : Fin (n - 1))
    (hij : cellSuccessor T i = some j) (xs ys : List (Fin (2 * (n - 1)))) (d : Fin (2 * (n - 1)))
    (hl : cornerDarts T j = xs ++ targetDart i :: d :: ys) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)) (sourceDart i) = d := by
  rw [Equiv.trans_apply, paired_source, insertedCornerPermutation_withinCorner hn T i j hij, hl]
  apply cyclicListSuccessor_split
  intro hm
  have hd := cornerDarts_nodup T j
  rw [hl] at hd
  exact hd.disjoint hm List.mem_cons_self

private theorem q_source_lastArc {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a b : ℕ)
    (hab : a < b) (hb : b < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = some (contourAdvance j b))
    (h : ∀ k, b - 1 - a < k → k < n - 1 →
      cellSuccessor T (contourAdvance j (if k < b then b - 1 - k else b + (n - 1 - 1 - k))) ≠
        some (contourAdvance j b)) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = sourceDart (contourAdvance j b) := by
  let y := contourAdvance j b
  let l := reverseCornerScan y
  let p (i : Fin (n - 1)) := cellSuccessor T i == some y
  let r := b - 1 - a
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have he : l[r] = contourAdvance j a := by
    rw [getElem_reverseCornerScan_advance j]
    rw [ite_eq_left (by dsimp [r]; omega), show b - 1 - r = a by dsimp [r]; omega]
  have hp : p l[r] = true := by rw [he]; exact beq_iff_eq.mpr hi
  have hsuf : (l.drop (r + 1)).filter p = [] := by
    apply filtered_drop_eq_nil
    intro k hk hkr
    dsimp only [p]
    rw [getElem_reverseCornerScan_advance j]
    apply Bool.eq_false_iff.mpr
    have hkN : k < n - 1 := by
      rwa [show l.length = n - 1 from length_reverseCornerScan y] at hk
    exact fun hx => h k (by omega) hkN (beq_iff_eq.mp hx)
  apply q_source_of_cornerSuffix hn T _ y hi (((l.take r).filter p).map targetDart) []
  rw [cornerDarts_eq]
  change ((l.filter p).map targetDart) ++ _ = _
  rw [filtered_suffix_at l p r hr hp, he, hsuf]
  simp [y]

private theorem q_source_arcBeforeCut {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a b : ℕ)
    (hab : a < b) (hb : b < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = some (contourAdvance j b))
    (hj : cellSuccessor T (contourAdvance j (n - 1 - 1)) = some (contourAdvance j b))
    (h : ∀ c, c < a → cellSuccessor T (contourAdvance j c) ≠ some (contourAdvance j b)) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = targetDart (contourAdvance j (n - 1 - 1)) := by
  let y := contourAdvance j b
  let l := reverseCornerScan y
  let p (i : Fin (n - 1)) := cellSuccessor T i == some y
  let r := b - 1 - a
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have hbl : b < l.length := by rwa [length_reverseCornerScan]
  have he : l[r] = contourAdvance j a := by
    rw [getElem_reverseCornerScan_advance j]
    rw [ite_eq_left (by dsimp [r]; omega), show b - 1 - r = a by dsimp [r]; omega]
  have hj' : l[b] = contourAdvance j (n - 1 - 1) := by
    rw [getElem_reverseCornerScan_advance j, ite_eq_right (Nat.lt_irrefl _)]
    congr 1
    omega
  have hp : p l[r] = true := by rw [he]; exact beq_iff_eq.mpr hi
  have hpb : p l[b] = true := by rw [hj']; exact beq_iff_eq.mpr hj
  have hsuf : (l.drop (r + 1)).filter p = l[b] :: (l.drop (b + 1)).filter p := by
    apply filtered_drop_starts_at l p _ _ (by dsimp [r]; omega) hbl hpb
    intro k hk hkr hkb
    dsimp only [p]
    rw [getElem_reverseCornerScan_advance j, ite_eq_left hkb]
    apply Bool.eq_false_iff.mpr
    exact fun hx => h (b - 1 - k) (by dsimp [r] at hkr; omega) (beq_iff_eq.mp hx)
  apply q_source_of_cornerSuffix hn T _ y hi (((l.take r).filter p).map targetDart)
    ((((l.drop (b + 1)).filter p).map targetDart) ++ [sourceDart y])
  rw [cornerDarts_eq]
  change ((l.filter p).map targetDart) ++ _ = _
  rw [filtered_suffix_at l p r hr hp, hsuf, he, hj']
  simp

private theorem q_source_pointBeforeCut {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a : ℕ) (ha : a < n - 1)
    (hi : cellSuccessor T (contourAdvance j a) = none)
    (hj : cellSuccessor T (contourAdvance j (n - 1 - 1)) = none)
    (h : ∀ c, c < a → cellSuccessor T (contourAdvance j c) ≠ none) :
    ((pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T))
      (sourceDart (contourAdvance j a)) = targetDart (contourAdvance j (n - 1 - 1)) := by
  let i := contourAdvance j a
  let l := reverseCornerScan j
  let p (i : Fin (n - 1)) := (cellSuccessor T i).isNone
  let r := n - 1 - 1 - a
  let ds := (l.filter p).map targetDart
  have hr : r < l.length := by rw [length_reverseCornerScan]; dsimp [r]; omega
  have hzero : 0 < l.length := by rw [length_reverseCornerScan]; omega
  have he : l[r] = i := by
    rw [getElem_reverseCornerScan]
    congr 1
    dsimp [r]
    omega
  have hp : p l[r] = true := by simp [p, he, i, hi]
  have hzero' : p l[0] = true := by
    rw [getElem_reverseCornerScan]
    simp [p, hj]
  have hsuf : (l.drop (r + 1)).filter p = [] := by
    apply filtered_drop_eq_nil
    intro k hk hkr
    unfold p
    rw [getElem_reverseCornerScan]
    have hkN : k < n - 1 := by
      rwa [show l.length = n - 1 from length_reverseCornerScan j] at hk
    have hc := h (n - 1 - 1 - k) (by dsimp [r] at hkr; omega)
    cases hval : cellSuccessor T (contourAdvance j (n - 1 - 1 - k)) with
    | none => exact (hc hval).elim
    | some _ => rfl
  have hlast : ds = ((l.take r).filter p).map targetDart ++ [targetDart i] := by
    dsimp only [ds]
    rw [filtered_suffix_at l p r hr hp, he, hsuf]
    simp
  have hhead : ds.head? = some (targetDart (contourAdvance j (n - 1 - 1))) := by
    have hstart := filtered_drop_starts_at l p 0 0 (Nat.le_refl 0) hzero hzero'
      (fun k _ _ hk => (Nat.not_lt_zero k hk).elim)
    rw [List.drop_zero] at hstart
    dsimp only [ds]
    rw [hstart]
    simp only [List.map_cons, List.head?_cons, Option.some.injEq]
    have hz : l[0] = contourAdvance j (n - 1 - 1) := by
      change (reverseCornerScan j)[0] = _
      rw [getElem_reverseCornerScan, Nat.sub_zero]
    rw [hz]
  have hrot : List.IsRotated (insertedVertexDarts hn T none) ds := by
    dsimp only [ds]
    rw [show l = ((List.finRange (n - 1)).rotate j.1).reverse from reverseCornerScan_rotated j,
      List.rotate_eq_drop_append_take (by simp)]
    let as := (List.finRange (n - 1)).take j.1
    let bs := (List.finRange (n - 1)).drop j.1
    have hall : List.finRange (n - 1) = as ++ bs := (List.take_append_drop _ _).symm
    change List.IsRotated (((List.finRange (n - 1)).filter p).reverse.map targetDart)
      (((bs ++ as).reverse.filter p).map targetDart)
    simp only [hall, List.filter_reverse, List.filter_append, List.reverse_append,
      List.map_append]
    exact List.isRotated_append
  have hnd : ds.Nodup := hrot.nodup_iff.mp (insertedVertexDarts_nodup hn T none)
  have hmem : targetDart i ∈ ds := by rw [hlast]; simp
  have hv : cellDartVertex T (targetDart i) = none := by
    rw [cellDartVertex, cellCorner_target, hi]
    rfl
  rw [Equiv.trans_apply, paired_source]
  change insertedCornerSuccessor hn T (targetDart i) = _
  rw [insertedCornerSuccessor_eq_formPerm, hv,
    List.formPerm_eq_of_isRotated (insertedVertexDarts_nodup hn T none) hrot,
    ← cyclicListSuccessor_eq_formPerm _ hnd _ hmem]
  nth_rw 1 [hlast]
  have hnot : targetDart i ∉ ((l.take r).filter p).map targetDart := by
    rw [hlast] at hnd
    exact fun hm => hnd.disjoint hm (List.mem_singleton_self _)
  rw [cyclicListSuccessor_endBlock _ _ _ hnot, ← hlast, hhead]
  rfl

private theorem contourGap_head_source {n K : ℕ} (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (h : cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j) :
    cornerHead T j = sourceDart j ∧
      cellContourLabel T (contourAdvance j (n - 1 - 1)) ≤ cellContourLabel T j := by
  let z (k : ℕ) := cellContourLabel T (contourAdvance j k)
  let m := n - 1 - 1
  have hm : m < n - 1 := by have := j.pos; dsimp [m]; omega
  have hz0 : z 0 = cellContourLabel T j := congrArg (cellContourLabel T) (contourAdvance_zero j)
  have hm1 : m + 1 = n - 1 := by dsimp [m]; omega
  have hzN : z (m + 1) = z 0 := by
    change cellContourLabel T (contourAdvance j (m + 1)) =
      cellContourLabel T (contourAdvance j 0)
    rw [hm1, contourAdvance_full, contourAdvance_zero]
  have hz : z m ≤ z 0 := by
    have hs := cellContourLabel_step T j m
    change z (m + 1) ≥ z m - 1 at hs
    rw [hzN] at hs
    by_contra! hlt
    have hmp : 0 < m := by
      by_contra! hzero
      have he : m = 0 := by omega
      rw [he] at hlt
      exact (lt_irrefl _ hlt)
    have hdrop : z (m + 1) = z m - 1 := by omega
    have hsuc := cellSuccessor_of_firstDrop T j (show m < m + 1 by omega)
      (show m + 1 ≤ m + (n - 1) - 1 by omega) hdrop (by omega)
    rw [hm1, contourAdvance_full] at hsuc
    exact h ((contourAdvance_pred j) ▸ hsuc)
  have hin (i : Fin (n - 1)) : cellSuccessor T i ≠ some j := by
    intro hs
    let a := contourOffset j i
    have ha : a < n - 1 := contourOffset_lt j i
    have hai : contourAdvance j a = i := contourAdvance_offset j i
    have hzi := ((cellSuccessor_some_iff T i j).mp hs).1
    have hza : z a = z 0 + 1 := by
      change cellContourLabel T (contourAdvance j a) = z 0 + 1
      rw [hai, hz0]
      omega
    have ham : a < m := by
      by_contra! hge
      have hea : a = m := by dsimp [m] at ha hge ⊢; omega
      rw [hea] at hza
      omega
    obtain ⟨b, hab, hbm, hb, hbefore⟩ := first_weakly_lower_label z
      (cellContourLabel_step T j) (show z a > z 0 by omega) ham hz
    have hs' := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega)
      (show z b = z a - 1 by omega)
      (fun c hac hcb => show z c ≠ z a - 1 by have := hbefore c hac.le hcb; omega)
    rw [hai, hs, Option.some.injEq] at hs'
    have := contourAdvance_inj j (a := 0) (b := b) (Nat.zero_lt_of_lt hm)
      (hbm.trans_lt hm) ((contourAdvance_zero j).trans hs')
    omega
  refine ⟨?_, hz.trans_eq hz0⟩
  have hnil : ((reverseCornerScan j).filter (fun i => cellSuccessor T i == some j)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    exact fun hi => hin i (beq_iff_eq.mp hi)
  rw [cornerHead, cornerDarts_eq]
  change ((((reverseCornerScan j).filter (fun i => cellSuccessor T i == some j)).map targetDart)
    ++ [sourceDart j]).head?.getD _ = _
  rw [hnil]
  rfl

private theorem q_source_at_first_label {n K : ℕ} (hn : 2 ≤ n)
    (T : LabelledMobileCell n K) (j : Fin (n - 1)) (a : ℕ) (ha : a < n - 1)
    (hprior : ∀ c, c < a → cellContourLabel T (contourAdvance j a) <
      cellContourLabel T (contourAdvance j c))
    (hle : cellContourLabel T (contourAdvance j (n - 1 - 1)) ≤
      cellContourLabel T (contourAdvance j a)) :
    let z := fun k => cellContourLabel T (contourAdvance j k)
    let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
    if z a = z (n - 1 - 1) then
      q (sourceDart (contourAdvance j a)) = targetDart ((finRotate (n - 1)).symm j)
    else ∃ b, b < n - 1 ∧ z b = z a - 1 ∧ (∀ c, c < b → z b < z c) ∧
      q (sourceDart (contourAdvance j a)) = sourceDart (contourAdvance j b) := by
  let z (k : ℕ) := cellContourLabel T (contourAdvance j k)
  let m := n - 1 - 1
  have hm : m < n - 1 := by dsimp [m]; omega
  have hle' : z m ≤ z a := hle
  change (if z a = z m then _ else _)
  have hzperiod (c : ℕ) : z (c + (n - 1)) = z c := by simp only [z, contourAdvance_period]
  by_cases heq : z a = z m
  · rw [ite_eq_left heq, ← contourAdvance_pred]
    by_cases hbelow : ∃ b, a < b ∧ b ≤ m ∧ z b < z a
    · obtain ⟨b₀, hab₀, hb₀m, hb₀⟩ := hbelow
      obtain ⟨b, hab, hbb₀, hb, hseg⟩ := first_weakly_lower_label z
        (cellContourLabel_step T j) (show z a > z a - 1 by omega) hab₀
        (show z b₀ ≤ z a - 1 by omega)
      have hbm : b < m := by
        have hle : b ≤ m := hbb₀.trans hb₀m
        by_contra! hg
        have he : b = m := by omega
        rw [he] at hb
        omega
      have hblt := hbm.trans hm
      have hs := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega) hb
        (fun c hac hcb => (ne_of_gt (hseg c hac.le hcb)))
      have hex : cellSuccessor T (contourAdvance j m) = some (contourAdvance j b) := by
        have hs' := cellSuccessor_of_firstDrop T j (a := m) (b := b + (n - 1))
          (by dsimp [m]; omega) (by dsimp [m] at hbm ⊢; omega)
          (show z (b + (n - 1)) = z m - 1 by rw [hzperiod]; omega) (by
            intro d hmd hdb
            have hdN : n - 1 ≤ d := by dsimp [m] at hmd; omega
            let c := d - (n - 1)
            have hc : c < b := by dsimp [c]; omega
            have hez : z d = z c := by rw [← hzperiod c]; congr 1; omega
            change z d ≠ z m - 1
            rw [hez, ← heq]
            rcases lt_or_ge c a with hlt | hge
            · have hz := hprior c hlt
              change z a < z c at hz
              omega
            · exact ne_of_gt (hseg c hge hc))
        rwa [contourAdvance_period] at hs'
      apply q_source_arcBeforeCut hn T j a b hab hblt hs hex
      intro c hca hcs
      have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
      change z b = z c - 1 at hlabel
      have hh := hprior c hca
      change z a < z c at hh
      omega
    · have hmin : z a = minLabel T.1 := by
        have hsize : 1 < T.1.tree.size := by rw [T.2.1]; omega
        let i := Fin.cast (congrArg (fun k : ℕ => k - 1) T.2.1) (minimumSource T.1 hsize)
        let c := contourOffset j i
        have hc := contourOffset_lt j i
        have hzmin : z c = minLabel T.1 := by
          change cellContourLabel T (contourAdvance j (contourOffset j i)) = minLabel T.1
          rw [contourAdvance_offset]
          have e : cellSource T i = minimumSource T.1 hsize := Fin.ext rfl
          unfold cellContourLabel
          rw [e]
          exact minimumSource_minimal T.1 _
        have hzc : z a ≤ z c := by
          rcases lt_trichotomy c a with hac | hac | hac
          · exact (hprior c hac).le
          · rw [hac]
          · by_contra! hlt
            exact hbelow ⟨c, hac, by dsimp [m]; omega, hlt⟩
        have hmin' := cellContourLabel_min T (contourAdvance j a)
        change minLabel T.1 ≤ z a at hmin'
        omega
      apply q_source_pointBeforeCut hn T j a ha
      · exact (cellSuccessor_none T _).mpr hmin
      · exact (cellSuccessor_none T _).mpr (heq.symm.trans hmin)
      · intro c hca hcs
        have hzc := (cellSuccessor_none T _).mp hcs
        change z c = minLabel T.1 at hzc
        have hh := hprior c hca
        change z a < z c at hh
        omega
  · rw [ite_eq_right heq]
    have ham : a < m := by
      by_contra! he
      have ham : a = m := by dsimp [m] at ha he ⊢; omega
      exact heq (congrArg z ham)
    obtain ⟨b, hab, hbm, hb, hseg⟩ := first_weakly_lower_label z
      (cellContourLabel_step T j) (show z a > z a - 1 by omega) ham (by omega)
    have hblt := hbm.trans_lt hm
    have hs := cellSuccessor_of_firstDrop T j hab (by dsimp [m] at hbm; omega) hb
      (fun c hac hcb => ne_of_gt (hseg c hac.le hcb))
    refine ⟨b, hblt, hb, ?_, ?_⟩
    · intro c hcb
      change z b < z c
      rcases lt_or_ge c a with hac | hac
      · have hh := hprior c hac
        change z a < z c at hh
        omega
      · rw [hb]
        exact hseg c hac hcb
    · apply q_source_lastArc hn T j a b hab hblt hs
      intro k hkr hk hcs
      split at hcs
      · rename_i hkb
        have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
        change z b = z (b - 1 - k) - 1 at hlabel
        have hh := hprior (b - 1 - k) (by omega)
        change z a < z (b - 1 - k) at hh
        omega
      · rename_i hkb
        let c := b + (n - 1 - 1 - k)
        have hbc : b ≤ c := by dsimp [c]; omega
        have hcm : c ≤ m := by dsimp [c, m]; omega
        have hlabel := ((cellSuccessor_some_iff T _ _).mp hcs).1
        change z b = z c - 1 at hlabel
        have hcb : b < c := by
          by_contra! hh
          have he : b = c := by omega
          rw [he] at hlabel
          omega
        have hcm' : c < m := by
          by_contra! hh
          have he : c = m := by omega
          rw [he] at hlabel
          omega
        obtain ⟨e, hce, hem, he, hes⟩ := first_weakly_lower_label z
          (cellContourLabel_step T j) (show z c > z c - 1 by omega) hcm' (by omega)
        have hs' := cellSuccessor_of_firstDrop T j hce (by dsimp [m] at hem; omega) he
          (fun d hcd hde => ne_of_gt (hes d hcd.le hde))
        rw [hcs, Option.some.injEq] at hs'
        have := contourAdvance_inj j hblt (hem.trans_lt hm) hs'
        omega

private theorem firstReturn_contourGap {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (j : Fin (n - 1)) (h : cellSuccessor T ((finRotate (n - 1)).symm j) ≠ some j) :
    let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
    ∃ k : ℕ, (q ^ k) (cornerHead T j) = targetDart ((finRotate (n - 1)).symm j) ∧
      ∀ l : ℕ, l < k → ∀ i, (q ^ l) (cornerHead T j) ≠ targetDart i := by
  let q := (pairedDartPerm (n - 1)).trans (insertedCornerPermutation hn T)
  let z (r : ℕ) := cellContourLabel T (contourAdvance j r)
  let m := n - 1 - 1
  obtain ⟨hh, hz⟩ := contourGap_head_source T j h
  have hz0 : z 0 = cellContourLabel T j := congrArg (cellContourLabel T) (contourAdvance_zero j)
  have hle : z m ≤ z 0 := hz.trans_eq hz0.symm
  let k := (z 0 - z m).toNat
  have hk : (k : ℤ) = z 0 - z m := Int.toNat_of_nonneg (by omega)
  have hpath (l : ℕ) (hl : l ≤ k) : ∃ a, a < n - 1 ∧ z a = z 0 - l ∧
      (∀ c, c < a → z a < z c) ∧ (q ^ l) (cornerHead T j) = sourceDart (contourAdvance j a) := by
    induction l with
    | zero =>
      refine ⟨0, j.pos, by simp, fun c hc => (Nat.not_lt_zero c hc).elim, ?_⟩
      rw [pow_zero, Equiv.Perm.one_apply, hh, contourAdvance_zero]
    | succ l ih =>
      obtain ⟨a, ha, hza, hprior, hq⟩ := ih (by omega)
      have hml : z m < z a := by omega
      have hs := q_source_at_first_label hn T j a ha hprior hml.le
      change (if z a = z m then _ else _) at hs
      rw [ite_eq_right (ne_of_gt hml)] at hs
      obtain ⟨b, hb, hzb, hmin, hd⟩ := hs
      change z b = z a - 1 at hzb
      refine ⟨b, hb, by omega, hmin, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hq]
      exact hd
  obtain ⟨a, ha, hza, hprior, hq⟩ := hpath k le_rfl
  have he : z a = z m := by omega
  have hs := q_source_at_first_label hn T j a ha hprior he.ge
  change (if z a = z m then _ else _) at hs
  rw [ite_eq_left he] at hs
  refine ⟨k + 1, ?_, ?_⟩
  · rw [pow_succ', Equiv.Perm.mul_apply, hq]
    exact hs
  · intro l hl i
    obtain ⟨b, _, _, _, hb⟩ := hpath l (by omega)
    rw [hb]
    exact (targetDart_ne_sourceDart i _).symm

end BGW.RandomMaps
