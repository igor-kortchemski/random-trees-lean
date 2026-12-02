/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxFringe

/-! Record minima in the cyclically aligned residual. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open BGW.PlaneTree BGW.Probability.WordStatistics

/-- Partial sum of a finite increment word, with the usual totalized prefix length. -/
def wordSum (ds : List ℤ) (i : ℕ) : ℤ := (ds.take i).sum

/-- Count backward record minima at an index of a finite word. Past the end of the word,
`wordSum` repeats the total sum, so the record test continues with that constant value. -/
noncomputable def wordHeight (ds : List ℤ) (i : ℕ) : ℕ := by
  classical
  exact ((Finset.range i).filter
    (fun j => ∀ k, j ≤ k → k ≤ i → wordSum ds j ≤ wordSum ds k)).card

private lemma increment_split (t : PlaneTree) :
    let i := firstMaxIndex t.degrees
    ∃ a : ℤ, t.increments = t.increments.take i ++ a :: t.increments.drop (i + 1) ∧
      residualSteps t.degrees = t.increments.drop (i + 1) ++ t.increments.take i := by
  obtain ⟨pre, post, hpre, hw, _⟩ := deleteMaxCounts_first (ds := t.degrees) (by
    cases t with | node ts => simp [PlaneTree.degrees_node])
  have hi : firstMaxIndex t.degrees = pre.length := by
    have he := congrArg (List.idxOf (listMaxDegree t.degrees)) hw
    simpa [firstMaxIndex, List.idxOf_append_of_notMem hpre] using he
  have hstep := congrArg (List.map fun d : ℕ => (d : ℤ) - 1) hw
  rw [List.map_append, List.map_cons] at hstep
  let f := fun d : ℕ => (d : ℤ) - 1
  let a := (listMaxDegree t.degrees : ℤ) - 1
  change t.increments = pre.map f ++ a :: post.map f at hstep
  refine ⟨a, ?_, ?_⟩
  · simp only [hi]
    have h₀ : t.increments.take pre.length = pre.map f := by
      rw [hstep, ← List.length_map (f := f), List.take_append_length]
    have h₁ : t.increments.drop (pre.length + 1) = post.map f := by
      rw [hstep, ← List.length_map (f := f), ← List.drop_drop, List.drop_left]
      rfl
    rw [h₀, h₁]
    exact hstep
  · rw [residualSteps, NongenericAttachedIndependence.alignedCounts_append_max hw hpre, List.map_append, hi]
    have h₀ : t.increments.take pre.length = pre.map f := by
      rw [hstep, ← List.length_map (f := f), List.take_append_length]
    have h₁ : t.increments.drop (pre.length + 1) = post.map f := by
      rw [hstep, ← List.length_map (f := f), ← List.drop_drop, List.drop_left]
      rfl
    rw [h₀, h₁]

/-- At an interior fringe index, the tree height is the offset plus a residual record count. -/
lemma heightSeq_fringe_records (t : PlaneTree) (j : ℕ)
    (hbelow : firstMaxIndex t.degrees < j)
    (habove : j < firstMaxIndex t.degrees + t.maxDegreeFringe.size) :
    t.heightSeq j = 1 + t.maxDegreeDepth +
      wordHeight (residualSteps t.degrees) (j - firstMaxIndex t.degrees - 1) := by
  classical
  let i := firstMaxIndex t.degrees
  let s := t.maxDegreeFringe
  have hi : t.vertices[i]? = some t.maxDegreeVertex :=
    t.maxDegreeVertex_eq_getElem?_firstMaxIndex
  have hfr : t.fringe? t.maxDegreeVertex = some s := t.fringe_maxDegreeVertex
  have hsize : j < t.size := habove.trans_le (fringe_end_le_size hi hfr)
  obtain ⟨_, _, hres⟩ := increment_split t
  change residualSteps t.degrees = t.increments.drop (i + 1) ++ t.increments.take i at hres
  let z := residualSteps t.degrees
  let l := j - i - 1
  have hgeometry (k : ℕ) (hk : i ≤ k) (hkj : k ≤ j) :
      t.lukasiewicz i ≤ t.lukasiewicz k :=
    lukasiewicz_ge_at_fringe hi hfr hk (hkj.trans_lt habove)
  have hstep (k : ℕ) (hk : k ≤ l) :
      t.lukasiewicz (i + 1 + k) = t.lukasiewicz (i + 1) + wordSum z k := by
    have hk' : k ≤ (t.increments.drop (i + 1)).length := by
      rw [List.length_drop, length_increments]
      dsimp [l] at hk
      omega
    dsimp [wordSum, z, lukasiewicz]
    rw [List.take_add, List.sum_append, hres, List.take_append_of_le_length hk']
  let U := (Finset.range i).filter fun a =>
    ∀ b, a ≤ b → b ≤ i → t.lukasiewicz a ≤ t.lukasiewicz b
  let V := (Finset.range l).filter fun a =>
    ∀ b, a ≤ b → b ≤ l → wordSum z a ≤ wordSum z b
  let W := V.map ⟨fun k => i + 1 + k, by
    intro a b hab
    change i + 1 + a = i + 1 + b at hab
    omega⟩
  let S := (Finset.range j).filter fun a =>
    ∀ b, a ≤ b → b ≤ j → t.lukasiewicz a ≤ t.lukasiewicz b
  have hS : S = (insert i U) ∪ W := by
    ext a
    simp only [S, U, V, W, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro ⟨haj, ha⟩
      rcases lt_trichotomy a i with hai | rfl | hia
      · exact Or.inl (Or.inr ⟨hai, fun k hk hki => ha k hk (hki.trans hbelow.le)⟩)
      · exact Or.inl (Or.inl rfl)
      · let a' := a - i - 1
        have he : i + 1 + a' = a := by dsimp [a']; omega
        have ha' : a' < l := by dsimp [a', l]; omega
        refine Or.inr ⟨a', ⟨ha', ?_⟩, he⟩
        intro b hb hbl
        have hh := ha (i + 1 + b) (by omega) (by dsimp [l] at hbl; omega)
        rw [← he, hstep a' ha'.le, hstep b hbl] at hh
        omega
    · rintro ((rfl | ⟨hai, ha⟩) | ⟨a', ⟨ha', ha⟩, rfl⟩)
      · exact ⟨hbelow, hgeometry⟩
      · refine ⟨hai.trans hbelow, fun b hab hbj => ?_⟩
        by_cases hbi : b ≤ i
        · exact ha b hab hbi
        · exact (ha i hai.le le_rfl).trans (hgeometry b (by omega) hbj)
      · change i + 1 + a' < j ∧ ∀ b, i + 1 + a' ≤ b → b ≤ j →
          t.lukasiewicz (i + 1 + a') ≤ t.lukasiewicz b
        refine ⟨by dsimp [l] at ha'; omega, fun b hab hbj => ?_⟩
        let b' := b - i - 1
        have he : i + 1 + b' = b := by dsimp [b']; omega
        have hbl : b' ≤ l := by dsimp [b', l]; omega
        have hb := ha b' (by omega) hbl
        rw [← he, hstep a' ha'.le, hstep b' hbl]
        omega
  have hdis : Disjoint (insert i U) W := by
    apply Finset.disjoint_left.mpr
    intro a h₁ h₂
    simp only [W, Finset.mem_map] at h₂
    have hle : a ≤ i := by
      rcases Finset.mem_insert.mp h₁ with rfl | h
      · exact le_rfl
      · exact (Finset.mem_range.mp (Finset.mem_filter.mp h).1).le
    obtain ⟨b, _, he⟩ := h₂
    change i + 1 + b = a at he
    omega
  have hnot : i ∉ U := fun hmem => (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1).false
  have hU : U.card = t.maxDegreeDepth := by
    simpa only [U, maxDegreeDepth] using (length_eq_card_recordMin_of_getElem?_vertices hi).symm
  rw [heightSeq_of_lt t hsize, height_eq_card_recordMin]
  change S.card = 1 + t.maxDegreeDepth + V.card
  rw [hS, Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hnot,
    show W.card = V.card by simp [W], hU]
  omega

private lemma sum_take_suffix (xs : List ℤ) (i k : ℕ) :
    wordSum xs (i + k) = wordSum xs i + wordSum (xs.drop i) k := by
  simp only [wordSum, List.take_add, List.sum_append]

private lemma wordSum_append_right (xs ys : List ℤ) (k : ℕ) :
    wordSum (xs ++ ys) (xs.length + k) = xs.sum + wordSum ys k := by
  simp only [wordSum, List.take_add, List.take_append_length, List.drop_left, List.sum_append]

/-- The first minimum of the aligned residual occurs at the seam between suffix and prefix. -/
lemma residual_first_min (t : PlaneTree) :
    let ds := residualSteps t.degrees
    let i := firstMaxIndex t.degrees
    let b := t.size - (i + 1)
    ds.length = t.size - 1 ∧
      (∀ k, k ≤ ds.length → wordSum ds b ≤ wordSum ds k) ∧
      (∀ k, k < b → wordSum ds b < wordSum ds k) := by
  let i := firstMaxIndex t.degrees
  have hi : i < t.size := by
    have hl := (List.getElem?_eq_some_iff.mp t.maxDegreeVertex_eq_getElem?_firstMaxIndex).1
    rwa [length_vertices] at hl
  obtain ⟨_, _, hres⟩ := increment_split t
  let xs := t.increments.drop (i + 1)
  let ys := t.increments.take i
  let ds := residualSteps t.degrees
  let b := t.size - (i + 1)
  have hxs : xs.length = b := by simp [xs, b]
  have hys : ys.length = i := by simp [ys, Nat.min_eq_left hi.le]
  change ds = xs ++ ys at hres
  have hds : ds.length = t.size - 1 := by
    rw [hres, List.length_append, hxs, hys]
    omega
  have hseam : wordSum ds b = xs.sum := by
    rw [hres, wordSum, ← hxs, List.take_append_length]
  have hs : wordSum t.increments (i + 1) + xs.sum = -1 := by
    have he := sum_take_suffix t.increments (i + 1) b
    rw [show i + 1 + b = t.size by dsimp [b]; omega] at he
    have hs : wordSum t.increments t.size = -1 := by
      unfold wordSum
      rw [← length_increments, List.take_length, sum_increments]
    rw [hs] at he
    change -1 = wordSum t.increments (i + 1) + (xs.take b).sum at he
    rw [← hxs, List.take_length] at he
    exact he.symm
  have hearly (k : ℕ) (hk : k < b) : wordSum ds b < wordSum ds k := by
    rw [hseam, hres, wordSum, List.take_append_of_le_length (by simpa only [hxs] using hk.le)]
    have h := sum_take_suffix t.increments (i + 1) k
    have hnonneg := sum_take_increments_nonneg t (i := i + 1 + k) (by
      rw [length_increments]
      dsimp [b] at hk
      omega)
    change 0 ≤ wordSum t.increments (i + 1 + k) at hnonneg
    rw [h] at hnonneg
    change 0 ≤ wordSum t.increments (i + 1) + (xs.take k).sum at hnonneg
    omega
  refine ⟨hds, fun k hk => ?_, hearly⟩
  by_cases hkb : k < b
  · exact (hearly k hkb).le
  · have hbk : b ≤ k := le_of_not_gt hkb
    have hk' : k - b ≤ i := by
      rw [hds] at hk
      dsimp [b] at *
      omega
    have hnonneg := sum_take_increments_nonneg t (i := k - b) (by
      rw [length_increments]
      exact hk'.trans_lt hi)
    have hys' : wordSum ys (k - b) = wordSum t.increments (k - b) := by
      simp [ys, wordSum, List.take_take, Nat.min_eq_left hk']
    have he : wordSum ds k = xs.sum + wordSum ys (k - b) := by
      rw [hres, ← wordSum_append_right, hxs, Nat.add_sub_of_le hbk]
    rw [hseam, he, hys']
    change 0 ≤ wordSum t.increments (k - b) at hnonneg
    omega

/-- The first minimum of the residual, measured backward from the endpoint. -/
noncomputable def terminalShift (ds : List ℤ) : ℕ :=
  ds.length - sInf {j | j ≤ ds.length ∧ ∀ k ≤ ds.length, wordSum ds j ≤ wordSum ds k}

lemma terminalShift_residual (t : PlaneTree) :
    terminalShift (residualSteps t.degrees) = firstMaxIndex t.degrees := by
  let i := firstMaxIndex t.degrees
  let b := t.size - (i + 1)
  let ds := residualSteps t.degrees
  obtain ⟨hlen, hmin, hstrict⟩ := residual_first_min t
  change ds.length = t.size - 1 at hlen
  have hi : i < t.size := by
    have h := (List.getElem?_eq_some_iff.mp t.maxDegreeVertex_eq_getElem?_firstMaxIndex).1
    rwa [length_vertices] at h
  let S := {j | j ≤ ds.length ∧ ∀ k ≤ ds.length, wordSum ds j ≤ wordSum ds k}
  have hb : b ∈ S := ⟨by dsimp [b]; omega, hmin⟩
  have hle : sInf S ≤ b := Nat.sInf_le hb
  have hS : sInf S ∈ S := Nat.sInf_mem ⟨b, hb⟩
  have he : sInf S = b := by
    refine hle.antisymm (le_of_not_gt fun hlt => ?_)
    exact (hstrict _ hlt).not_ge (hS.2 b hb.1)
  change ds.length - sInf S = i
  rw [he]
  dsimp [b]
  omega

lemma wordHeight_residual_terminal (t : PlaneTree) :
    wordHeight (residualSteps t.degrees) (residualSteps t.degrees).length = t.maxDegreeDepth := by
  classical
  let i := firstMaxIndex t.degrees
  let b := t.size - (i + 1)
  let ds := residualSteps t.degrees
  let xs := t.increments.drop (i + 1)
  let ys := t.increments.take i
  have hi : i < t.size := by
    have h := (List.getElem?_eq_some_iff.mp t.maxDegreeVertex_eq_getElem?_firstMaxIndex).1
    rwa [length_vertices] at h
  have hlookup : t.vertices[i]? = some t.maxDegreeVertex :=
    t.maxDegreeVertex_eq_getElem?_firstMaxIndex
  obtain ⟨_, _, hres⟩ := increment_split t
  change ds = xs ++ ys at hres
  obtain ⟨hlen, _, hstrict⟩ := residual_first_min t
  change ds.length = t.size - 1 at hlen
  have hbi : ds.length = b + i := by dsimp [b]; omega
  have hsum (k : ℕ) (hk : k ≤ i) : wordSum ds (b + k) = xs.sum + t.lukasiewicz k := by
    have hlen' : xs.length = b := by simp [xs, b]
    have he := wordSum_append_right xs ys k
    rw [hlen', ← hres] at he
    rw [he]
    congr 1
    simp [ys, wordSum, lukasiewicz, List.take_take, Nat.min_eq_left hk]
  let e : ℕ ↪ ℕ := ⟨fun k => b + k, by
    intro k l h
    change b + k = b + l at h
    omega⟩
  let U := (Finset.range i).filter fun a =>
    ∀ j, a ≤ j → j ≤ i → t.lukasiewicz a ≤ t.lukasiewicz j
  let V := (Finset.range ds.length).filter fun a =>
    ∀ j, a ≤ j → j ≤ ds.length → wordSum ds a ≤ wordSum ds j
  have hV : V = U.map e := by
    ext a
    simp only [U, V, e, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨ha, hr⟩
      have hab : b ≤ a := by
        by_contra hn
        have hn' := lt_of_not_ge hn
        exact (hstrict a hn').not_ge (hr b hn'.le (by omega))
      have haj : a - b < i := by omega
      refine ⟨a - b, ⟨haj, ?_⟩, Nat.add_sub_of_le hab⟩
      intro k hk hki
      have h := hr (b + k) (by omega) (by omega)
      rw [← Nat.add_sub_of_le hab, hsum _ haj.le, hsum _ hki] at h
      omega
    · rintro ⟨l, ⟨hl, hr⟩, rfl⟩
      change b + l < ds.length ∧ ∀ k, b + l ≤ k → k ≤ ds.length →
        wordSum ds (b + l) ≤ wordSum ds k
      refine ⟨by omega, ?_⟩
      intro k hk hki
      have hk' : k - b ≤ i := by omega
      have h := hr (k - b) (by omega) hk'
      rw [hsum _ hl.le, ← Nat.add_sub_of_le (show b ≤ k by omega), hsum _ hk']
      omega
  change V.card = t.maxDegreeDepth
  rw [hV, Finset.card_map]
  simpa only [U, maxDegreeDepth] using (length_eq_card_recordMin_of_getElem?_vertices hlookup).symm

end BGW.LocallyFinite.NongenericHeight
