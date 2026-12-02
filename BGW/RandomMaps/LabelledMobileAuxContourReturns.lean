/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomMaps.LabelledMobileAuxGap
import all BGW.RandomMaps.LabelledMobileAuxFaces

/-!
# Returns to a vertex in the tree contour

Between two consecutive visits to one vertex, parent-child steps stay in one
component of the tree with that vertex removed.
-/

noncomputable section
namespace BGW.RandomMaps

open BGW.PlaneTree

private theorem parent_or_child_of_dist_one (u v : List ℕ) (h : graphDist u v = 1) :
    (∃ i, v = u ++ [i]) ∨ ∃ i, u = v ++ [i] := by
  let a := lca u v
  have hu : a <+: u := lca_prefix_left u v
  have hv : a <+: v := lca_prefix_right u v
  have ha : 1 + 2 * a.length = u.length + v.length := h ▸ graphDist_add_two_lca u v
  have hule := hu.length_le
  have hvle := hv.length_le
  by_cases he : a.length = u.length
  · have hau := hu.eq_of_length he
    obtain ⟨s, hs⟩ := hv
    symm at hs
    rw [hau] at hs
    have hl : s.length = 1 := by rw [hs, List.length_append] at ha; omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Or.inl ⟨i, hs⟩
  · have hav := hv.eq_of_length (by omega)
    obtain ⟨s, hs⟩ := hu
    symm at hs
    rw [hav] at hs
    have hl : s.length = 1 := by rw [hs, List.length_append] at ha; omega
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Or.inr ⟨i, hs⟩

private def addressBranch (u v : List ℕ) : Option ℕ := by
  classical
  exact if u <+: v then (v.drop u.length).head? else none

private theorem addressBranch_child (u : List ℕ) (i : ℕ) :
    addressBranch u (u ++ [i]) = some i := by
  unfold addressBranch
  rw [ite_eq_left ⟨[i], rfl⟩, List.drop_left]
  rfl

private theorem addressBranch_parent (u : List ℕ) (i : ℕ) :
    addressBranch (u ++ [i]) u = none := by
  unfold addressBranch
  apply ite_eq_right
  intro h
  have hl := h.length_le
  simp at hl

private theorem addressBranch_append (u v : List ℕ) (i : ℕ)
    (hv : v ≠ u) (hi : v ++ [i] ≠ u) : addressBranch u (v ++ [i]) = addressBranch u v := by
  unfold addressBranch
  by_cases h : u <+: v
  · have h' : u <+: v ++ [i] := h.trans ⟨[i], rfl⟩
    rw [ite_eq_left h, ite_eq_left h', List.drop_append_of_le_length h.length_le]
    have hn : v.drop u.length ≠ [] := by
      intro he
      exact hv (h.eq_of_length_le (List.drop_eq_nil_iff.mp he)).symm
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hn
    rw [hx]
    rfl
  · have hn : ¬ u <+: v ++ [i] := by
      intro h'
      have hlen : u.length ≤ v.length := by
        by_contra! hb
        have hl := h'.length_le
        have he : u.length = (v ++ [i]).length := by simp at hl ⊢; omega
        exact hi (h'.eq_of_length he).symm
      have hp := (List.prefix_take_iff.mpr ⟨h', hlen⟩ : u <+: (v ++ [i]).take v.length)
      exact h (by simpa only [List.take_left] using hp)
    rw [ite_eq_right h, ite_eq_right hn]

private theorem addressBranch_step {u v w : List ℕ} (h : graphDist v w = 1)
    (hv : v ≠ u) (hw : w ≠ u) : addressBranch u v = addressBranch u w := by
  rcases parent_or_child_of_dist_one v w h with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (addressBranch_append u v i hv hw).symm
  · exact addressBranch_append u w i hw hv

private theorem addressBranch_inj_of_neighbors {u v w : List ℕ}
    (hv : graphDist u v = 1) (hw : graphDist u w = 1)
    (he : addressBranch u v = addressBranch u w) : v = w := by
  rcases parent_or_child_of_dist_one u v hv with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases parent_or_child_of_dist_one u w hw with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hi, hj, addressBranch_child, addressBranch_child, Option.some.injEq] at he
    rw [hi, hj, he]
  · rw [hi, addressBranch_child, hj, addressBranch_parent] at he
    contradiction
  · rw [hj, addressBranch_child, hi, addressBranch_parent] at he
    contradiction
  · have heq := congrArg List.dropLast (hi.symm.trans hj)
    simpa using heq

private theorem contourAdvance_succ {N : ℕ} (i : Fin N) (k : ℕ) :
    finRotate N (contourAdvance i k) = contourAdvance i (k + 1) := by
  apply (finRotate N).symm.injective
  rw [Equiv.symm_apply_apply, ← contourAdvance_pred, contourAdvance_add,
    show k + 1 + (N - 1) = k + N by have := i.pos; omega, contourAdvance_period]

private theorem formPerm_of_filter_rotated {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (p : α → Bool) (k : ℕ) (hk : k ≤ l.length) :
    ((l.rotate k).filter p).formPerm = (l.filter p).formPerm := by
  rw [List.rotate_eq_drop_append_take hk]
  have he : l.filter p = (l.take k).filter p ++ (l.drop k).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  symm
  apply List.formPerm_eq_of_isRotated (hl.filter p)
  rw [he, List.filter_append]
  exact List.isRotated_append

private theorem rotatedFinRange_get {N : ℕ} (i : Fin N) (k : ℕ)
    (hk : k < ((List.finRange N).rotate i.1).length) :
    ((List.finRange N).rotate i.1)[k] = contourAdvance i k := by
  rw [List.getElem_rotate, List.getElem_finRange]
  apply Fin.ext
  simp only [List.length_finRange, contourAdvance, Fin.val_cast]
  rw [Nat.add_comm i.1]

private theorem firstVisit_formPerm {N : ℕ} (i : Fin N) (p : Fin N → Bool) (hi : p i = true) :
    ∃ r, 0 < r ∧ r ≤ N ∧ ((List.finRange N).filter p).formPerm i = contourAdvance i r ∧
      ∀ k, 0 < k → k < r → p (contourAdvance i k) = false := by
  let l := (List.finRange N).rotate i.1
  have hlen : l.length = N := by simp [l]
  have h0 : 0 < l.length := by rw [hlen]; exact i.pos
  have hhead : l[0] = i := (rotatedFinRange_get i 0 h0).trans (contourAdvance_zero i)
  have hl : l = i :: l.drop 1 := by
    rw [← hhead]
    simpa only [List.drop_zero] using List.drop_eq_getElem_cons h0
  let ts := l.drop 1
  have hnd : l.Nodup := List.nodup_rotate.mpr (List.nodup_finRange _)
  have hfil : l.filter p = i :: ts.filter p := by
    conv_lhs => rw [hl, List.filter_cons_of_pos hi]
  have hnext : ((List.finRange N).filter p).formPerm i = (ts.find? p).getD i := by
    rw [← formPerm_of_filter_rotated _ (List.nodup_finRange N) p i.1 (by simp)]
    change (l.filter p).formPerm i = _
    rw [← cyclicListSuccessor_eq_formPerm _ (hnd.filter p) _ (by rw [hfil]; simp), hfil]
    change cyclicListSuccessor ([] ++ i :: ts.filter p) i = _
    rw [cyclicListSuccessor_endBlock [] _ _ (by simp)]
    simp
  have ht (k : ℕ) (hk : k < ts.length) : ts[k] = contourAdvance i (k + 1) := by
    simp only [ts, List.getElem_drop]
    exact (rotatedFinRange_get i (1 + k) _).trans (congrArg (contourAdvance i) (Nat.add_comm 1 k))
  have htlen : ts.length = N - 1 := by simp only [ts, List.length_drop, hlen]
  cases hfind : ts.find? p with
  | none =>
    refine ⟨N, i.pos, le_rfl, ?_, ?_⟩
    · rw [hnext, hfind, contourAdvance_full]
      rfl
    · intro k hk hkN
      have h := List.find?_eq_none.mp hfind (ts[k - 1]'(by omega)) (List.getElem_mem (by omega))
      rw [ht, show k - 1 + 1 = k by omega] at h
      exact Bool.eq_false_iff.mpr h
  | some j =>
    obtain ⟨_, k, hk, he, hj⟩ := List.find?_eq_some_iff_getElem.mp hfind
    rw [ht] at he
    refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
    · rw [hnext, hfind, he]
      rfl
    · intro a ha hak
      have h := hj (a - 1) (by omega)
      rw [ht, show a - 1 + 1 = a by omega] at h
      cases hp : p (contourAdvance i a) with
      | false => rfl
      | true =>
        rw [hp] at h
        contradiction

end BGW.RandomMaps
