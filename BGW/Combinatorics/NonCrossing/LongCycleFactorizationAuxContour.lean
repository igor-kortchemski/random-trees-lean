/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree
public import BGW.Tree.ContourMetric
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Contour indices for the [FerayKortchemski2018] corner lists

The depth of a vertex visited by the contour has the parity of the visit time. Consequently,
the even and odd corner lists obtained after removing the initial root visit have explicit
indices in the full vertex contour.
-/

@[expose] public section

namespace BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxContour

open BGW BGW.PlaneTree

private theorem vertexContour_parity (t : PlaneTree) (i : ℕ)
    (hi : i < t.vertexContour.length) : t.vertexContour[i].length % 2 = i % 2 := by
  induction i with
  | zero =>
    have h := head?_vertexContour t
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.some.injEq] at h
    simp [h]
  | succ i ih =>
    have hi' : i < t.vertexContour.length := by omega
    have hprev := ih hi'
    have hadj := List.isChain_iff_getElem.mp (isChain_vertexContour t) i hi
    have hdist := graphDist_add_two_lca t.vertexContour[i] t.vertexContour[i + 1]
    omega

private theorem getElem?_filter_alternate {α : Type*} (p : α → Bool)
    (l : List α) (hp : ∀ i (hi : i < l.length), p l[i] = (i % 2 == 0)) (j : ℕ) :
    (l.filter p)[j]? = l[2 * j]? := by
  cases l with
  | nil => simp
  | cons a l =>
    have ha : p a = true := hp 0 (by simp)
    cases l with
    | nil =>
      simp only [List.filter_cons, ha, List.filter_nil, ↓reduceIte]
      cases j <;> simp
    | cons b l =>
      have hb : p b = false := hp 1 (by simp)
      have hl (i : ℕ) (hi : i < l.length) : p l[i] = (i % 2 == 0) := by
        have hp' := hp (i + 2) (by simp only [List.length_cons]; omega)
        have hmod : (i + 2) % 2 = i % 2 := by omega
        simpa only [List.getElem_cons_succ, hmod] using hp'
      cases j with
      | zero => simp [ha]
      | succ j =>
        rw [show 2 * (j + 1) = 2 * j + 2 by omega]
        simpa only [List.filter_cons, ha, hb, ↓reduceIte, Bool.false_eq_true,
          List.getElem?_cons_succ] using getElem?_filter_alternate p l hl j
termination_by l.length

/-- The `j`-th black corner is the full contour visit at time `2 * (j + 1)`. -/
theorem getElem?_blackCorners (t : PlaneTree) (j : ℕ) :
    (t.vertexContour.tail.filter fun u => decide (u.length % 2 = 0))[j]? =
      t.vertexContour[2 * (j + 1)]? := by
  have hhead := head?_vertexContour t
  cases hc : t.vertexContour with
  | nil => exact (vertexContour_ne_nil t hc).elim
  | cons a l =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [List.tail_cons]
    have hp (i : ℕ) (hi : i < (([] : List ℕ) :: l).length) :
        (decide ((([] : List ℕ) :: l)[i].length % 2 = 0)) = (i % 2 == 0) := by
      have hpar := vertexContour_parity t i (by simpa only [hc] using hi)
      simp only [hc] at hpar
      simp only [beq_eq_decide, decide_eq_decide]
      omega
    have h := getElem?_filter_alternate (fun u : List ℕ => decide (u.length % 2 = 0))
      (([] : List ℕ) :: l) hp (j + 1)
    simpa using h

/-- The `j`-th white corner is the full contour visit at time `2 * j + 1`. -/
theorem getElem?_whiteCorners (t : PlaneTree) (j : ℕ) :
    (t.vertexContour.tail.filter fun u => decide (u.length % 2 = 1))[j]? =
      t.vertexContour[2 * j + 1]? := by
  have hhead := head?_vertexContour t
  cases hc : t.vertexContour with
  | nil => exact (vertexContour_ne_nil t hc).elim
  | cons a l =>
    simp only [hc, List.head?_cons, Option.some.injEq] at hhead
    subst a
    rw [List.tail_cons]
    have hp (i : ℕ) (hi : i < l.length) :
        (decide (l[i].length % 2 = 1)) = (i % 2 == 0) := by
      have hi' : i + 1 < (([] : List ℕ) :: l).length := by
        simp only [List.length_cons]
        omega
      have hpar := vertexContour_parity t (i + 1) (by simpa only [hc] using hi')
      simp only [hc, List.getElem_cons_succ] at hpar
      simp only [beq_eq_decide, decide_eq_decide]
      omega
    have h := getElem?_filter_alternate (fun u : List ℕ => decide (u.length % 2 = 1)) l hp j
    rw [h]
    cases j with
    | zero => simp
    | succ j => simp only [List.getElem?_cons_succ]

/-- Two alternating pairs of visits to the same addresses force those addresses to agree. -/
theorem eq_of_alternating_vertexContour {t : PlaneTree} {a b c d : ℕ} {u v : List ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : t.vertexContour[2 * (a + 1)]? = some u)
    (hb : t.vertexContour[2 * (b + 1)]? = some v)
    (hc : t.vertexContour[2 * (c + 1)]? = some u)
    (hd : t.vertexContour[2 * (d + 1)]? = some v) : u = v := by
  have huv : u <+: v := by
    simpa only [PlaneTree.lca_self] using
      PlaneTree.lca_prefix_vertexContour_between_visits ha hc
        (show min (2 * (a + 1)) (2 * (c + 1)) ≤ 2 * (b + 1) by omega)
        (show 2 * (b + 1) ≤ max (2 * (a + 1)) (2 * (c + 1)) by omega) hb
  have hvu : v <+: u := by
    simpa only [PlaneTree.lca_self] using
      PlaneTree.lca_prefix_vertexContour_between_visits hb hd
        (show min (2 * (b + 1)) (2 * (d + 1)) ≤ 2 * (c + 1) by omega)
        (show 2 * (c + 1) ≤ max (2 * (b + 1)) (2 * (d + 1)) by omega) hc
  exact huv.eq_of_length_le hvu.length_le

/-- Offset contour blocks contain no address beginning with the preceding offset. -/
private theorem notMem_offset_vertexContourBlocks (cs : List (List (List ℕ)))
    (k : ℕ) (v : List ℕ) :
    k :: v ∉ (cs.mapIdx fun i c => c.map (List.cons (i + k + 1)) ++ [[]]).flatten := by
  intro hm
  obtain ⟨d, hd, hm⟩ := List.mem_flatten.mp hm
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hd
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hm
  rcases hm with ⟨w, hw, heq⟩ | heq
  · have hh := congrArg (fun l : List ℕ => l.head?) heq
    simp at hh
    omega
  · simp at heq

/-- Count an address within the contour block carrying its head index. -/
theorem count_cons_vertexContourBlocks (cs : List (List (List ℕ)))
    (k i : ℕ) (v : List ℕ) :
    ((cs.mapIdx fun j c => c.map (List.cons (j + k)) ++ [[]]).flatten).count ((i + k) :: v) =
      if h : i < cs.length then (cs[i]'h).count v else 0 := by
  induction cs generalizing i k with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero =>
      have hm := List.count_map_of_injective c (List.cons k)
        (fun _ _ h => List.cons.inj h |>.2) v
      simp only [List.mapIdx_cons, List.flatten_cons, List.count_append,
        List.length_cons, Nat.zero_add]
      rw [hm]
      have hzero : List.count (k :: v) (cs.mapIdx
          (fun i c => c.map (List.cons (i + (k + 1))) ++ [[]])).flatten = 0 := by
        apply List.count_eq_zero_of_not_mem
        simpa only [Nat.add_assoc] using notMem_offset_vertexContourBlocks cs k v
      have hzero' : List.count (k :: v) (cs.mapIdx
          (fun i c => c.map (List.cons (i + 1 + k)) ++ [[]])).flatten = 0 := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hzero
      rw [hzero']
      simp
    | succ i =>
      have hhead : List.count ((i + 1 + k) :: v) (c.map (List.cons k)) = 0 := by
        apply List.count_eq_zero_of_not_mem
        intro hm
        simp only [List.mem_map] at hm
        obtain ⟨w, hw, heq⟩ := hm
        have hh := congrArg (fun l : List ℕ => l.head?) heq
        simp at hh
      simp only [List.mapIdx_cons, List.flatten_cons, List.count_append,
        List.length_cons, List.getElem_cons_succ, Nat.zero_add]
      rw [hhead]
      have hi := ih (k + 1) i
      have heq : i + 1 + k = i + (k + 1) := by omega
      rw [heq]
      simp only [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hi]
      by_cases h : i < cs.length <;> simp [h]

/-- The contour steps immediately inside and outside two consecutive visits to one address lead
to the same child address. -/
private theorem eq_adjacent_of_consecutive_vertexContour {t : PlaneTree} {p q : ℕ}
    {u v w : List ℕ} (hp : t.vertexContour[p]? = some u)
    (hq : t.vertexContour[q]? = some u)
    (hp1 : t.vertexContour[p + 1]? = some v)
    (hq1 : t.vertexContour[q - 1]? = some w) (hpq : p < q)
    (hno : ∀ k, p < k → k < q → t.vertexContour[k]? ≠ some u) : v = w := by
  obtain ⟨hpb, hp'⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨hqb, hq'⟩ := List.getElem?_eq_some_iff.mp hq
  obtain ⟨hp1b, hp1'⟩ := List.getElem?_eq_some_iff.mp hp1
  obtain ⟨hq1b, hq1'⟩ := List.getElem?_eq_some_iff.mp hq1
  have hdv : graphDist u v = 1 := by
    have h := List.isChain_iff_getElem.mp (isChain_vertexContour t) p hp1b
    rwa [hp', hp1'] at h
  have hdw : graphDist w u = 1 := by
    have h := List.isChain_iff_getElem.mp (isChain_vertexContour t) (q - 1) (by omega)
    rw [hq1'] at h
    simpa only [show q - 1 + 1 = q by omega, hq'] using h
  by_cases hqnext : q = p + 1
  · subst q
    simp only [Nat.add_sub_cancel] at hq1
    have hvu : v = u := Option.some.inj (hp1.symm.trans hq)
    have hwu : w = u := Option.some.inj (hq1.symm.trans hp)
    exact hvu.trans hwu.symm
  have hpq' : p + 1 < q := by omega
  have huv : u <+: v := by
    have h := lca_prefix_vertexContour_between_visits hp hq
      (k := p + 1) (by simp only [min_eq_left hpq.le]; omega)
      (by simp only [max_eq_right hpq.le]; omega) hp1
    simpa only [lca_self] using h
  have huw : u <+: w := by
    have h := lca_prefix_vertexContour_between_visits hp hq
      (k := q - 1) (by simp only [min_eq_left hpq.le]; omega)
      (by simp only [max_eq_right hpq.le]; omega) hq1
    simpa only [lca_self] using h
  have hvl : v.length = u.length + 1 := by
    have hl : lca u v = u := (lca_eq_left_iff u v).mpr huv
    have h := graphDist_add_two_lca u v
    rw [hdv, hl] at h
    omega
  have hwl : w.length = u.length + 1 := by
    have hl : lca w u = u := by
      rw [lca_comm]
      exact (lca_eq_left_iff u w).mpr huw
    have h := graphDist_add_two_lca w u
    rw [hdw, hl] at h
    omega
  by_contra hvw
  have hupre : u <+: lca v w := (prefix_lca_iff u v w).mpr ⟨huv, huw⟩
  have hlenlt : (lca v w).length < v.length := by
    by_contra hn
    have heq : lca v w = v := (lca_prefix_left v w).eq_of_length
      (Nat.le_antisymm (lca_prefix_left v w).length_le (Nat.le_of_not_gt hn))
    have hpref : v <+: w := heq ▸ lca_prefix_right v w
    exact hvw (hpref.eq_of_length_le (by omega))
  have hul : u = lca v w := hupre.eq_of_length_le (by omega)
  obtain ⟨k, hklo, hkhi, hk⟩ := lca_visit_between_contour_visits hp1 hq1
  rw [← hul] at hk
  apply hno k
  · simp only [min_eq_left (show p + 1 ≤ q - 1 by omega)] at hklo
    omega
  · simp only [max_eq_right (show p + 1 ≤ q - 1 by omega)] at hkhi
    omega
  · exact hk

theorem length_parityFilteredContourBlocks (cs : List (List (List ℕ))) (r : ℕ)
    (hr : r < 2) (f : ℕ → ℕ) :
    (((cs.mapIdx fun i c => c.map (List.cons (f i)) ++ [[]]).flatten).filter
      fun u => decide (u.length % 2 = r)).length =
      (cs.map fun c => (c.filter fun u =>
        decide (u.length % 2 = (r + 1) % 2)).length).sum +
        if r = 0 then cs.length else 0 := by
  induction cs generalizing r f with
  | nil => simp
  | cons c cs ih =>
    simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append, List.length_append,
      List.map_cons, List.sum_cons, List.length_cons]
    rw [ih r hr fun i => f (i + 1)]
    have hc : ((c.map (List.cons (f 0))).filter fun u =>
        decide (u.length % 2 = r)).length =
        (c.filter fun u => decide (u.length % 2 = (r + 1) % 2)).length := by
      simp only [List.filter_map, Function.comp_def, List.length_map]
      apply congrArg List.length
      apply List.filter_congr
      intro u hu
      simp only [List.length_cons, decide_eq_decide]
      omega
    rw [hc]
    by_cases hr0 : r = 0
    · subst r
      simp
      omega
    · have hr1 : r = 1 := by omega
      subst r
      simp

theorem mapIdx_vertexContour (ts : List PlaneTree) :
    (ts.map PlaneTree.vertexContour).mapIdx
      (fun i c => c.map (List.cons i) ++ [[]]) =
      ts.mapIdx fun i t => t.vertexContour.map (List.cons i) ++ [[]] := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_mapIdx, List.getElem_map]

theorem sum_map_add_length (ts : List PlaneTree) (F : PlaneTree → ℕ) :
    (ts.map fun s => F s).sum + ts.length = (ts.map fun s => F s + 1).sum := by
  induction ts with
  | nil => rfl
  | cons s ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [← ih]
    omega

private theorem contour_step {t : PlaneTree} {k : ℕ} {u v : List ℕ}
    (hu : t.vertexContour[k]? = some u) (hv : t.vertexContour[k + 1]? = some v) :
    graphDist u v = 1 := by
  obtain ⟨_, hu'⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨hk, hv'⟩ := List.getElem?_eq_some_iff.mp hv
  have h := List.isChain_iff_getElem.mp (isChain_vertexContour t) k hk
  rwa [hu', hv'] at h

private theorem adjacent_prefix_crossing {u v w : List ℕ}
    (h : graphDist v w = 1) (hv : ¬ u <+: v) (hw : u <+: w) :
    w = u ∧ v = u.dropLast := by
  have hlv := (lca_prefix_left v w).length_le
  have hlw := (lca_prefix_right v w).length_le
  have hdist := graphDist_add_two_lca v w
  have hlt : (lca v w).length < u.length := by
    by_contra hn
    have hu := List.prefix_of_prefix_length_le hw (lca_prefix_right v w) (by omega)
    exact hv (hu.trans (lca_prefix_left v w))
  have hwu : w = u := hw.eq_of_length (by have := hw.length_le; omega) |>.symm
  subst w
  have he : lca v u = v := (lca_prefix_left v u).eq_of_length (by omega)
  have hp : v <+: u := he ▸ lca_prefix_right v u
  have hlen : v.length = u.length - 1 := by omega
  rw [List.dropLast_eq_take, ← hlen]
  exact ⟨rfl, List.prefix_iff_eq_take.mp hp⟩

private theorem contour_at {t : PlaneTree} {a : ℕ} (ha : a < t.vertexContour.length) :
    ∃ u, t.vertexContour[a]? = some u :=
  ⟨_, List.getElem?_eq_getElem ha⟩

private theorem contour_entry_parent {t : PlaneTree} {q : ℕ} {u w : List ℕ}
    (hq : t.vertexContour[q]? = some u) (hw : t.vertexContour[q - 1]? = some w)
    (hu : u ≠ [])
    (hfirst : ∀ k < q, t.vertexContour[k]? ≠ some u) : w = u.dropLast := by
  classical
  let P (k : ℕ) := ∃ z, t.vertexContour[k]? = some z ∧ u <+: z
  have hex : ∃ k, P k := ⟨q, u, hq, List.prefix_refl _⟩
  let k := Nat.find hex
  obtain ⟨z, hz, huz⟩ := Nat.find_spec hex
  change t.vertexContour[k]? = some z at hz
  have hkq : k ≤ q := Nat.find_min' hex ⟨u, hq, List.prefix_refl _⟩
  have hk0 : 0 < k := by
    by_contra! hk
    have hzero : t.vertexContour[0]? = some [] := by
      rw [← List.head?_eq_getElem?, head?_vertexContour]
    have hk' : k = 0 := by omega
    rw [hk', hzero] at hz
    rw [← Option.some.inj hz] at huz
    exact hu (List.eq_nil_of_prefix_nil huz)
  obtain ⟨v, hv⟩ := contour_at (t := t) (a := k - 1)
    (by have := (List.getElem?_eq_some_iff.mp hz).1; omega)
  have hd : graphDist v z = 1 :=
    contour_step hv (by rwa [show k - 1 + 1 = k by omega])
  have hcross := adjacent_prefix_crossing hd
    (fun hvp => Nat.find_min hex (show k - 1 < k by omega) ⟨v, hv, hvp⟩) huz
  have he : k = q := by
    by_contra he
    exact hfirst k (by omega) (by simpa [hcross.1] using hz)
  exact (Option.some.inj (hw.symm.trans (by simpa [he] using hv))).trans hcross.2

private theorem contour_exit_parent {t : PlaneTree} {p : ℕ} {u v : List ℕ}
    (hp : t.vertexContour[p]? = some u) (hv : t.vertexContour[p + 1]? = some v)
    (hu : u ≠ [])
    (hlast : ∀ k, p < k → t.vertexContour[k]? ≠ some u) : v = u.dropLast := by
  classical
  let e := t.vertexContour.length - 1
  have he : t.vertexContour[e]? = some [] := by
    rw [← List.getLast?_eq_getElem?, getLast?_vertexContour]
  have hpe : p < e := by
    have hb := (List.getElem?_eq_some_iff.mp hv).1
    omega
  let P (k : ℕ) := p < k ∧ ∃ z, t.vertexContour[k]? = some z ∧ ¬ u <+: z
  have hex : ∃ k, P k := ⟨e, hpe, [], he, fun h => hu (List.eq_nil_of_prefix_nil h)⟩
  let k := Nat.find hex
  obtain ⟨hpk, z, hz, huz⟩ := Nat.find_spec hex
  change p < k at hpk
  change t.vertexContour[k]? = some z at hz
  have hk0 : 0 < k := by omega
  obtain ⟨w, hw⟩ := contour_at (t := t) (a := k - 1)
    (by have := (List.getElem?_eq_some_iff.mp hz).1; omega)
  have huw : u <+: w := by
    by_cases h : p < k - 1
    · by_contra hn
      exact Nat.find_min hex (show k - 1 < k by omega) ⟨h, w, hw, hn⟩
    · have hkp : k - 1 = p := by omega
      have hwu : w = u := Option.some.inj (hw.symm.trans (by simpa [hkp] using hp))
      rw [hwu]
  have hd : graphDist z w = 1 := by
    rw [graphDist_comm]
    exact contour_step hw (by rwa [show k - 1 + 1 = k by omega])
  have hcross := adjacent_prefix_crossing hd huz huw
  have hk : k = p + 1 := by
    by_contra hn
    exact hlast (k - 1) (by omega) (by simpa [hcross.1] using hw)
  exact (Option.some.inj (hv.symm.trans (by simpa [hk] using hz))).trans hcross.2

/-- At the wrap of a nonroot vertex's corner cycle, both adjacent visits are to
its parent. -/
private theorem eq_adjacent_of_wrap_vertexContour {t : PlaneTree} {q p : ℕ} {u v w : List ℕ}
    (hq : t.vertexContour[q]? = some u) (hp : t.vertexContour[p]? = some u)
    (hv : t.vertexContour[p + 1]? = some v) (hw : t.vertexContour[q - 1]? = some w)
    (hu : u ≠ [])
    (hfirst : ∀ k < q, t.vertexContour[k]? ≠ some u)
    (hlast : ∀ k, p < k → t.vertexContour[k]? ≠ some u) : v = w :=
  (contour_exit_parent hp hv hu hlast).trans (contour_entry_parent hq hw hu hfirst).symm

/-- A contour step across a sorted black block preserves the adjacent white address.
The initial and final root visits are identified when the block wraps. -/
theorem white_of_ordered_black_step {n : ℕ} {t : PlaneTree}
    (ht : t.size = n + 1) (B W : Fin n → List ℕ)
    (hB : ∀ i : Fin n, t.vertexContour[2 * (i.val + 1)]? = some (B i))
    (hW : ∀ i : Fin n, t.vertexContour[2 * (finRotate n i).val + 1]? = some (W i))
    (i p : Fin n) (hpair : B p = B (finRotate n i))
    (hord : (p < finRotate n i ∧
        ∀ z : Fin n, B z = B p → ¬ (p < z ∧ z < finRotate n i)) ∨
      ((∀ z : Fin n, B z = B p → z ≤ p) ∧
        ∀ z : Fin n, B z = B p → finRotate n i ≤ z)) :
    W p = W i := by
  classical
  let q := finRotate n i
  have hlen : t.vertexContour.length = 2 * n + 1 := by simp [ht]
  have hq := hB q
  rw [← hpair] at hq
  have hw : t.vertexContour[2 * (q.val + 1) - 1]? = some (W i) := by
    rw [show 2 * (q.val + 1) - 1 = 2 * q.val + 1 by omega]
    exact hW i
  have hroot : t.vertexContour[0]? = some [] := by
    rw [← List.head?_eq_getElem?, head?_vertexContour]
  have hlast : t.vertexContour[2 * n]? = some [] := by
    simpa only [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel] using
      getLast?_vertexContour t
  have hr (a : Fin n) : (finRotate n a).val = (a.val + 1) % n := by
    have := a.neZero
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have visit (k : ℕ) (hk : 0 < k) (hvis : t.vertexContour[k]? = some (B p)) :
      ∃ z : Fin n, k = 2 * (z.val + 1) ∧ B z = B p := by
    obtain ⟨hb, he⟩ := List.getElem?_eq_some_iff.mp hvis
    obtain ⟨hp, hep⟩ := List.getElem?_eq_some_iff.mp (hB p)
    have h₁ := vertexContour_parity t k hb
    have h₂ := vertexContour_parity t (2 * (p.val + 1)) hp
    rw [he] at h₁
    rw [hep] at h₂
    let z : Fin n := ⟨k / 2 - 1, by omega⟩
    have hz : k = 2 * (z.val + 1) := by dsimp [z]; omega
    exact ⟨z, hz, Option.some.inj ((hB z).symm.trans (hz ▸ hvis))⟩
  by_cases hp : p.val + 1 < n
  · have hv : t.vertexContour[2 * (p.val + 1) + 1]? = some (W p) := by
      simpa only [hr p, Nat.mod_eq_of_lt hp] using hW p
    rcases hord with ⟨hlt, hbetween⟩ | ⟨hmax, hmin⟩
    · apply eq_adjacent_of_consecutive_vertexContour (hB p) hq hv hw
        (by have := Fin.lt_def.mp hlt; omega)
      intro k hpk hkq he
      obtain ⟨z, hz, hzb⟩ := visit k (by omega) he
      exact hbetween z hzb ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · have hne : B p ≠ [] := by
        intro he
        obtain ⟨z, hz, hzb⟩ := visit (2 * n) (by have := p.isLt; omega) (by rwa [he])
        have := Fin.le_def.mp (hmax z hzb)
        omega
      apply eq_adjacent_of_wrap_vertexContour hq (hB p) hv hw hne
      · intro k hk he
        by_cases hk0 : k = 0
        · subst k
          exact hne (Option.some.inj (he.symm.trans hroot))
        · obtain ⟨z, hz, hzb⟩ := visit k (by omega) he
          have := Fin.le_def.mp (hmin z hzb)
          omega
      · intro k hk he
        obtain ⟨z, hz, hzb⟩ := visit k (by omega) he
        have := Fin.le_def.mp (hmax z hzb)
        omega
  · have hp' : p.val + 1 = n := by have := p.isLt; omega
    have hpb : B p = [] := by
      apply Option.some.inj
      exact (hB p).symm.trans (by simpa only [hp'] using hlast)
    have hv : t.vertexContour[1]? = some (W p) := by
      simpa only [hr p, hp', Nat.mod_self, Nat.mul_zero, Nat.zero_add] using hW p
    rw [hpb] at hq
    apply eq_adjacent_of_consecutive_vertexContour hroot hq hv hw (by omega)
    intro k hk0 hkq he
    obtain ⟨z, hz, hzb⟩ := visit k hk0 (by rwa [hpb])
    rcases hord with ⟨hlt, _⟩ | ⟨_, hmin⟩
    · have := Fin.lt_def.mp hlt
      have := q.isLt
      omega
    · have := Fin.le_def.mp (hmin z hzb)
      omega

end BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxContour
