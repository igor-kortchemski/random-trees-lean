/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
public import BGW.Combinatorics.Dissection.Basic
public import BGW.Laminations.TreeDissectionPolygonAux
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Max
import BGW.Laminations.ChordCrossing
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Recovering chords from finite disk codings

A nondegenerate chord contained in a finite coding occurs among its chords. For an independently
given polygon dissection, a face is identified by its reverse dart and its forward child darts.
-/

open Set BGW
open scoped Affine Fin.NatCast BigOperators

namespace BGW.Laminations.ConditionedDissection

private theorem unit_on_line {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (h : c ∈ line[ℝ, a, b]) : c = a ∨ c = b := by
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  have hc' : c = a + u • (b - a) := by
    rw [← hu, AffineMap.lineMap_apply]
    exact add_comm _ _
  by_cases hab : a = b
  · exact Or.inl (by simpa [hab] using hc')
  have ha' : Complex.normSq a = 1 := by simp [Complex.normSq_eq_norm_sq, ha]
  have hb' : Complex.normSq b = 1 := by simp [Complex.normSq_eq_norm_sq, hb]
  have hc'' : Complex.normSq c = 1 := by simp [Complex.normSq_eq_norm_sq, hc]
  rw [hc'] at hc''
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at ha' hb' hc''
  have hprod : u * (u - 1) * ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) = 0 := by
    linear_combination hc'' - u * hb' + (u - 1) * ha'
  have hden : (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 ≠ 0 := by
    intro hzero
    have hre : (b.re - a.re) ^ 2 = 0 := by nlinarith [sq_nonneg (b.im - a.im)]
    have him : (b.im - a.im) ^ 2 = 0 := by nlinarith [sq_nonneg (b.re - a.re)]
    apply hab
    apply Complex.ext <;> nlinarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hden) with h0 | h1
  · exact Or.inl (by simpa [h0] using hc')
  · exact Or.inr (by simpa [sub_eq_zero.mp h1] using hc')

private theorem segment_mem_line {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ line[ℝ, a, b] := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨r, _, rfl⟩ := hz
  exact AffineMap.lineMap_mem_affineSpan_pair r a b

private theorem chord_eq_of_two_mem {a b c d : unitInterval} {x y : ClosedDisk}
    (hxa : x ∈ chord a b) (hya : y ∈ chord a b)
    (hxc : x ∈ chord c d) (hyc : y ∈ chord c d) (hxy : x ≠ y) :
    chord a b = chord c d := by
  have hne : (x : ℂ) ≠ (y : ℂ) := fun h => hxy (Subtype.ext h)
  have hline : line[ℝ, (boundaryPoint a : ℂ), (boundaryPoint b : ℂ)] =
      line[ℝ, (boundaryPoint c : ℂ), (boundaryPoint d : ℂ)] :=
    (affineSpan_pair_eq_of_mem_of_mem_of_ne (segment_mem_line hxa)
      (segment_mem_line hya) hne).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne (segment_mem_line hxc)
        (segment_mem_line hyc) hne)
  have hon (v : unitInterval)
      (hv : (boundaryPoint v : ℂ) ∈
        line[ℝ, (boundaryPoint c : ℂ), (boundaryPoint d : ℂ)]) :
      (boundaryPoint v : ℂ) = boundaryPoint a ∨
        (boundaryPoint v : ℂ) = boundaryPoint b := by
    rw [← hline] at hv
    exact unit_on_line (BrownianAux.norm_boundaryPoint a)
      (BrownianAux.norm_boundaryPoint b) (BrownianAux.norm_boundaryPoint v) hv
  have hcd : (boundaryPoint c : ℂ) ≠ (boundaryPoint d : ℂ) := by
    intro h
    have hx : (x : ℂ) = boundaryPoint c := by simpa [chord, ← h] using hxc
    have hy : (y : ℂ) = boundaryPoint c := by simpa [chord, ← h] using hyc
    exact hne (hx.trans hy.symm)
  rcases hon c (left_mem_affineSpan_pair _ _ _) with hc | hc <;>
    rcases hon d (right_mem_affineSpan_pair _ _ _) with hd | hd
  · exact (hcd (hc.trans hd.symm)).elim
  · simp only [chord, hc, hd]
  · simp only [chord, hc, hd, segment_symm ℝ (boundaryPoint b : ℂ)]
  · exact (hcd (hc.trans hd.symm)).elim

private theorem infinite_chord {a b : unitInterval} (hab : boundaryPoint a ≠ boundaryPoint b) :
    (chord a b).Infinite := by
  have hne : (boundaryPoint a : ℂ) ≠ (boundaryPoint b : ℂ) :=
    fun h => hab (Subtype.ext h)
  intro hfin
  have hi : (segment ℝ (boundaryPoint a : ℂ) (boundaryPoint b : ℂ)).Infinite := by
    rw [segment_eq_image_lineMap]
    exact ((Ioo_infinite (zero_lt_one (α := ℝ))).mono Ioo_subset_Icc_self).image
      (AffineMap.lineMap_injective ℝ hne).injOn
  apply hi
  apply (hfin.image Subtype.val).subset
  intro z hz
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) 1) := convex_closedBall _ _
  exact ⟨⟨z, hconv.segment_subset (boundaryPoint a).2 (boundaryPoint b).2 hz⟩, hz, rfl⟩

/-- A nondegenerate chord in a finite disk coding equals one of the supplied chords. -/
public theorem exists_chord_eq_of_subset_codedCompactsOfRelation
    {E : Set (unitInterval × unitInterval)} (hE : E.Finite)
    {a b : unitInterval} (hab : boundaryPoint a ≠ boundaryPoint b)
    (hsub : chord a b ⊆ (codedCompactsOfRelation E : Set ClosedDisk)) :
    ∃ p ∈ E, chord a b = chord p.1 p.2 := by
  classical
  by_contra! hmiss
  let S := insert ((0, 0) : unitInterval × unitInterval) E
  let : Finite S := (hE.insert _).to_subtype
  have hfin (p : S) : (chord a b ∩ chord p.1.1 p.1.2).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hne
    have heq := chord_eq_of_two_mem hx.1 hy.1 hx.2 hy.2 hne
    rcases Set.mem_insert_iff.mp p.2 with hp | hp
    · rw [hp] at heq
      have hs : chord (0 : unitInterval) 0 = {boundaryPoint 0} := by
        ext z
        simp [chord, Subtype.ext_iff]
      exact hne ((Set.mem_singleton_iff.mp (hs ▸ heq ▸ hx.1)).trans
        (Set.mem_singleton_iff.mp (hs ▸ heq ▸ hy.1)).symm)
    · exact hmiss p.1 hp heq
  apply infinite_chord hab
  refine (Set.finite_iUnion hfin).subset ?_
  intro z hz
  have hclosed := (isCompact_codedSet_of_isClosed hE.isClosed).isClosed
  have hz' := hsub hz
  change z ∈ closure (codedSet E) at hz'
  rw [hclosed.closure_eq] at hz'
  rcases hz' with hz' | hz'
  · exact Set.mem_iUnion.mpr ⟨⟨(0, 0), Set.mem_insert _ _⟩, hz, hz'⟩
  · simp only [Set.mem_iUnion] at hz'
    obtain ⟨p, hp, hz'⟩ := hz'
    exact Set.mem_iUnion.mpr ⟨⟨p, Set.mem_insert_of_mem _ hp⟩, hz, hz'⟩

/-- Below time one the clockwise boundary parametrization is injective. -/
public theorem boundaryPoint_injOn_lt_one :
    Set.InjOn boundaryPoint {a : unitInterval | (a : ℝ) < 1} := by
  intro a ha b hb h
  let angle (t : unitInterval) : ℝ := -2 * Real.pi * (t : ℝ)
  have hm (t : unitInterval) (ht : (t : ℝ) < 1) :
      angle t ∈ Ioc (-2 * Real.pi) 0 := by
    exact ⟨by dsimp [angle]; nlinarith [Real.pi_pos],
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) t.2.1⟩
  have he : Circle.exp (angle a) = Circle.exp (angle b) := by
    apply Subtype.ext
    have hangle (t : unitInterval) : (Circle.exp (angle t) : ℂ) = boundaryPoint t := by
      rw [Circle.coe_exp]
      change Complex.exp _ = Complex.exp _
      congr 1
      push_cast [angle]
      ring
    simpa only [hangle] using congrArg Subtype.val h
  have hang := Circle.exp_injOn_Ioc (a := -2 * Real.pi) (b := 0) (by ring_nf; exact le_rfl)
    (hm a ha) (hm b hb) he
  apply Subtype.ext
  exact mul_left_cancel₀ (by nlinarith [Real.pi_pos] : (-2 * Real.pi) ≠ 0) hang

/-- Equality of two nondegenerate chords recovers their unordered endpoint times on `[0,1)`. -/
public theorem endpoints_of_chord_eq {a b c d : unitInterval}
    (ha : (a : ℝ) < 1) (hb : (b : ℝ) < 1) (hc : (c : ℝ) < 1) (hd : (d : ℝ) < 1)
    (hab : a ≠ b) (heq : chord a b = chord c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have aux (t : unitInterval) (ht : (t : ℝ) < 1) (hm : boundaryPoint t ∈ chord c d) :
      t = c ∨ t = d := by
    rcases BrownianAux.endpoint_mem_segment_of_norm_one (BrownianAux.norm_boundaryPoint c)
      (BrownianAux.norm_boundaryPoint d) (BrownianAux.norm_boundaryPoint t) hm with h | h
    · exact Or.inl (boundaryPoint_injOn_lt_one ht hc (Subtype.ext h))
    · exact Or.inr (boundaryPoint_injOn_lt_one ht hd (Subtype.ext h))
  have hleft : boundaryPoint a ∈ chord a b := left_mem_segment ℝ _ _
  have hright : boundaryPoint b ∈ chord a b := right_mem_segment ℝ _ _
  rw [heq] at hleft hright
  rcases aux a ha hleft with h | h <;> rcases aux b hb hright with h' | h'
  · exact (hab (h.trans h'.symm)).elim
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h, h'⟩
  · exact (hab (h.trans h'.symm)).elim

open BGW.Combinatorics.Dissection

private theorem boundary_of_consecutive {n : ℕ} {i j : Fin (n + 1)}
    (h : j.val = i.val + 1) : IsBoundary s(i, j) := by
  refine ⟨i, ?_⟩
  have hi : i < Fin.last n := by
    have hj := j.is_lt
    change i.val < n
    omega
  have he : j = i + 1 := Fin.ext (h.trans (Fin.val_add_one_of_lt hi).symm)
  rw [boundarySide, he]

private theorem boundary_of_ends {n : ℕ} : IsBoundary s((0 : Fin (n + 1)), Fin.last n) :=
  ⟨Fin.last n, by rw [boundarySide, Fin.last_add_one]; exact Sym2.eq_swap⟩

private theorem boundary_classify {n : ℕ} {i j : Fin (n + 1)} (hij : i < j)
    (h : IsBoundary s(i, j)) : j.val = i.val + 1 ∨ i.val = 0 ∧ j.val = n := by
  obtain ⟨k, hk⟩ := h
  rw [boundarySide, Sym2.eq_iff] at hk
  by_cases hlast : k = Fin.last n
  · have hzero : k + 1 = 0 := hlast ▸ Fin.last_add_one n
    rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hj, hzero] at hij
      exact (Nat.not_lt_zero _ hij).elim
    · exact Or.inr ⟨by rw [hi, hzero]; rfl, by rw [hj, hlast]; rfl⟩
  · have hval := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hlast)
    rcases hk with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact Or.inl (by rw [hi, hj, hval])
    · rw [hi, hj] at hij
      change (k + 1).val < k.val at hij
      rw [hval] at hij
      omega

/-- Edges of a dissection viewed as intervals of leaf positions, with the smaller endpoint first. -/
@[expose] public def polygonIntervals {n : ℕ} (D : PolygonDissection n) : Set (ℕ × ℕ) :=
  {p | ∃ i j : Fin (n + 1), i < j ∧ IsEdge D s(i, j) ∧ p = (i.val, j.val)}

public theorem polygonIntervals_bounds {n : ℕ} {D : PolygonDissection n}
    {p : ℕ × ℕ} (hp : p ∈ polygonIntervals D) : p.1 < p.2 ∧ p.2 ≤ n := by
  obtain ⟨i, j, hij, _, rfl⟩ := hp
  exact ⟨hij, j.is_le⟩

public theorem polygonIntervals_unit {n : ℕ} (D : PolygonDissection n)
    {i : ℕ} (hi : i < n) : (i, i + 1) ∈ polygonIntervals D :=
  ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, by exact Nat.lt_succ_self _,
    Or.inl (boundary_of_consecutive rfl), rfl⟩

public theorem polygonIntervals_root {n : ℕ} (D : PolygonDissection n)
    (hn : 0 < n) : (0, n) ∈ polygonIntervals D :=
  ⟨0, Fin.last n, hn, Or.inl boundary_of_ends, rfl⟩

public theorem polygonIntervals_nonCrossing {n : ℕ} {D : PolygonDissection n}
    (x y z w : ℕ) (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (he : (x, z) ∈ polygonIntervals D) (hf : (y, w) ∈ polygonIntervals D) : False := by
  obtain ⟨i, k, hik, hi, he⟩ := he
  obtain ⟨j, l, hjl, hj, hf⟩ := hf
  have hix : x = i.val := congrArg Prod.fst he
  have hjy : y = j.val := congrArg Prod.fst hf
  have hkz : z = k.val := congrArg Prod.snd he
  have hlw : w = l.val := congrArg Prod.snd hf
  have hil := l.is_le
  rcases hi with hi | hi
  · rcases boundary_classify hik hi with hi | ⟨_, hi⟩ <;> omega
  · rcases hj with hj | hj
    · rcases boundary_classify hjl hj with hj | ⟨hj, _⟩ <;> omega
    · apply D.noncrossing _ hi _ hj
      rw [cross_iff_strictlyAlternating]
      exact ⟨i, j, k, l, ⟨by omega, by omega, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Realize an interval family by its genuine diagonals. -/
public theorem exists_polygon_of_intervals {n : ℕ} (P : Set (ℕ × ℕ))
    (hpos : ∀ p ∈ P, p.1 < p.2 ∧ p.2 ≤ n)
    (hunit : ∀ i < n, (i, i + 1) ∈ P) (hroot : (0, n) ∈ P)
    (hcross : ∀ x y z w : ℕ, x < y → y < z → z < w → (x, z) ∈ P → (y, w) ∉ P) :
    ∃ D : PolygonDissection n, polygonIntervals D = P := by
  classical
  let IsSpan (e : Sym2 (Fin (n + 1))) :=
    ∃ i j : Fin (n + 1), i < j ∧ (i.val, j.val) ∈ P ∧ e = s(i, j)
  let diag : Finset (Sym2 (Fin (n + 1))) :=
    Finset.univ.filter (fun e => IsDiagonal e ∧ IsSpan e)
  have hdiag {e : Sym2 (Fin (n + 1))} :
      e ∈ diag ↔ IsDiagonal e ∧ IsSpan e := by simp [diag]
  have hSpan {i j : Fin (n + 1)} (hij : i < j) (he : IsSpan s(i, j)) : (i.val, j.val) ∈ P := by
    obtain ⟨k, l, hkl, hp, he⟩ := he
    rw [Sym2.eq_iff] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact (hij.not_gt hkl).elim
  have hnc : ∀ e ∈ diag, ∀ f ∈ diag, ¬Cross e f := by
    intro e he f hf hc
    obtain ⟨i, j, k, l, ⟨hij, hjk, hkl⟩, h⟩ := cross_iff_strictlyAlternating.mp hc
    have hE := (hdiag.mp he).2
    have hF := (hdiag.mp hf).2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcross i j k l hij hjk hkl (hSpan (hij.trans hjk) hE) (hSpan (hjk.trans hkl) hF)
    · exact hcross i j k l hij hjk hkl (hSpan (hij.trans hjk) hF) (hSpan (hjk.trans hkl) hE)
  let D : PolygonDissection n := ⟨diag, fun _ he => (hdiag.mp he).1, hnc⟩
  refine ⟨D, ?_⟩
  ext p
  constructor
  · rintro ⟨i, j, hij, (he | he), rfl⟩
    · rcases boundary_classify hij he with h | ⟨hi, hj⟩
      · rw [h]
        exact hunit _ (by have := j.is_le; omega)
      · rw [hi, hj]
        exact hroot
    · exact hSpan hij (hdiag.mp he).2
  · intro hp
    obtain ⟨hl, hr⟩ := hpos p hp
    let i : Fin (n + 1) := ⟨p.1, by omega⟩
    let j : Fin (n + 1) := ⟨p.2, by omega⟩
    refine ⟨i, j, hl, ?_, Prod.eta _⟩
    by_cases hb : IsBoundary s(i, j)
    · exact Or.inl hb
    · exact Or.inr (hdiag.mpr ⟨⟨fun h => hl.ne
        (congrArg Fin.val (Sym2.mk_isDiag_iff.mp h)), hb⟩, i, j, hl, hp, rfl⟩)

/-- Any polygon edge has distinct endpoints in a genuine polygon. -/
public theorem edge_ne {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {i j : Fin (n + 1)} (he : IsEdge D s(i, j)) : i ≠ j := by
  rintro rfl
  rcases he with ⟨k, hk⟩ | hd
  · rw [boundarySide, Sym2.eq_iff] at hk
    have he : k = k + 1 := hk.elim (fun h => h.1.symm.trans h.2)
      (fun h => h.2.symm.trans h.1)
    have h01 : (0 : Fin (n + 1)) = 1 :=
      add_left_cancel (by simpa only [add_zero] using he)
    have hval := congrArg Fin.val h01
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · exact (D.isDiagonal _ hd).1 (Sym2.mk_isDiag_iff.mpr rfl)

private def IsChild {n : ℕ} (D : PolygonDissection n)
    (a b x y : Fin (n + 1)) : Prop :=
  a ≤ x ∧ x < y ∧ y ≤ b ∧ IsEdge D s(x, y) ∧ (x, y) ≠ (a, b) ∧
    ∀ u v, a ≤ u → u ≤ x → y ≤ v → v ≤ b → (u, v) ≠ (a, b) →
      IsEdge D s(u, v) →
      (u, v) = (x, y)

private theorem ordered_no_cross {n : ℕ} {D : PolygonDissection n}
    {x y z w : Fin (n + 1)} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (he : IsEdge D s(x, z)) (hf : IsEdge D s(y, w)) : False :=
  polygonIntervals_nonCrossing x.val y.val z.val w.val hxy hyz hzw
    ⟨x, z, hxy.trans hyz, he, rfl⟩ ⟨y, w, hyz.trans hzw, hf, rfl⟩

private theorem val_sub {n : ℕ} (u v : Fin (n + 1)) :
    (u - v).val = if v ≤ u then u.val - v.val else n + 1 + u.val - v.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · rw [Fin.val_sub, Nat.mod_eq_of_lt] <;> omega

private theorem next_after_reverse {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b c : Fin (n + 1)} (hd : (b, a) ∈ darts D) (hc : IsChild D a b a c) :
    nextDart D (b, a) = (a, c) := by
  obtain ⟨_, hac, hcb, hca, hne, hmax⟩ := hc
  have hcb' : c < b := lt_of_le_of_ne hcb (fun h => hne (Prod.ext rfl h))
  let w := nextVertex D a b
  have hw : w ≠ b := nextVertex_ne hn D hd
  have hwe : IsEdge D s(a, w) := isEdge_nextVertex hn D hd
  have hno : ¬(c < w ∧ w < b) := by
    intro ⟨hcw, hwb⟩
    have he := hmax a w le_rfl le_rfl hcw.le hwb.le (fun h => hw (congrArg Prod.snd h)) hwe
    exact hcw.ne (congrArg Prod.snd he).symm
  have hle : (b - c).val ≤ (b - w).val := by
    rw [val_sub, val_sub, ite_eq_left hcb]
    split_ifs with h <;> omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hcb'.ne hca hle).symm

private theorem next_after_last {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x : Fin (n + 1)} (hd : (x, b) ∈ darts D) (ha : IsEdge D s(a, b))
    (hc : IsChild D a b x b) :
    nextDart D (x, b) = (b, a) := by
  obtain ⟨hax, _, _, _, hne, hmax⟩ := hc
  have hax' : a < x := lt_of_le_of_ne hax (fun h => hne (Prod.ext h.symm rfl))
  let w := nextVertex D b x
  have hw : w ≠ x := nextVertex_ne hn D hd
  have he : s(w, b) = s(b, w) := Sym2.eq_swap
  have hwe : IsEdge D s(w, b) := he ▸ isEdge_nextVertex hn D hd
  have hno : ¬(a < w ∧ w < x) := by
    intro ⟨haw, hwx⟩
    have he := hmax w b haw.le hwx.le le_rfl le_rfl
      (fun h => haw.ne (congrArg Prod.fst h).symm) hwe
    exact hwx.ne (congrArg Prod.fst he)
  have hle : (x - a).val ≤ (x - w).val := by
    rw [val_sub, val_sub, ite_eq_left hax]
    split_ifs with h <;> omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hax'.ne (Sym2.eq_swap ▸ ha) hle).symm

private theorem next_between_children {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x y z : Fin (n + 1)} (hd : (x, y) ∈ darts D) (ha : IsEdge D s(a, b))
    (hp : IsChild D a b x y) (hq : IsChild D a b y z) :
    nextDart D (x, y) = (y, z) := by
  obtain ⟨hax, hxy, hyb, _, _, hmax⟩ := hp
  obtain ⟨_, hyz, hzb, hez, _, hzmax⟩ := hq
  let w := nextVertex D y x
  have hw : w ≠ x := nextVertex_ne hn D hd
  have hwe : IsEdge D s(y, w) := isEdge_nextVertex hn D hd
  have hay : a < y := hax.trans_lt hxy
  have hyb' : y < b := hyz.trans_le hzb
  have hxw : x < w := by
    by_contra! h
    have hwx : w < x := lt_of_le_of_ne h hw
    have he : IsEdge D s(w, y) := Sym2.eq_swap ▸ hwe
    by_cases hwa : w < a
    · exact ordered_no_cross hwa hay hyb' he ha
    · have eq := hmax w y (le_of_not_gt hwa) hwx.le le_rfl hyb
        (fun h => hyb'.ne (congrArg Prod.snd h)) he
      exact hwx.ne (congrArg Prod.fst eq)
  have hwz : w ≤ z := by
    by_contra! hzw
    by_cases hwb : b < w
    · exact ordered_no_cross hay hyb' hwb ha hwe
    · have eq := hzmax y w hay.le le_rfl hzw.le (le_of_not_gt hwb)
        (fun h => hay.ne (congrArg Prod.fst h).symm) hwe
      exact hzw.ne (congrArg Prod.snd eq).symm
  have hxz := hxy.trans hyz
  have hle : (x - z).val ≤ (x - w).val := by
    rw [val_sub, val_sub, ite_eq_right (not_le_of_gt hxz), ite_eq_right (not_le_of_gt hxw)]
    omega
  exact Prod.ext rfl (eq_nextVertex_of_le D hxz.ne' hez hle).symm

private theorem consecutive_val {n : ℕ} {x b : Fin (n + 1)} (h : x < b) :
    (x + 1).val = x.val + 1 := by
  exact Fin.val_add_one_of_lt (h.trans_le (Fin.le_last _))

private theorem first_child {n : ℕ} (D : PolygonDissection n)
    {a b : Fin (n + 1)} (hab : a.val + 1 < b.val) :
    ∃ c, IsChild D a b a c := by
  classical
  have hlt : a < b := by change a.val < b.val; omega
  have hval := consecutive_val hlt
  let choices := (Finset.univ : Finset (Fin (n + 1))).filter
    fun w => a < w ∧ w < b ∧ IsEdge D s(a, w)
  have hne : choices.Nonempty := by
    refine ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : a < a + 1 := by change a.val < (a + 1).val; rw [hval]; omega
    have h₂ : a + 1 < b := by change (a + 1).val < b.val; rwa [hval]
    exact ⟨h₁, h₂, Or.inl ⟨a, rfl⟩⟩
  let c := choices.max' hne
  obtain ⟨hac, hcb, hce⟩ := (Finset.mem_filter.mp (Finset.max'_mem choices hne)).2
  refine ⟨c, le_rfl, hac, hcb.le, hce, fun h => hcb.ne (congrArg Prod.snd h), ?_⟩
  intro u v hau hua hcv hvb hneq hv
  have huu : u = a := le_antisymm hua hau
  subst u
  have hvb' : v < b := lt_of_le_of_ne hvb (fun h => hneq (Prod.ext rfl h))
  have hmem : v ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.trans_le hcv, hvb', hv⟩
  exact Prod.ext rfl (le_antisymm (choices.le_max' _ hmem) hcv)

private theorem next_child {n : ℕ} {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (hp : IsChild D a b x y) (hyb : y < b) :
    ∃ z, IsChild D a b y z := by
  classical
  obtain ⟨hax, hxy, _, hxe, _, hxm⟩ := hp
  have hay := hax.trans_lt hxy
  have hval := consecutive_val hyb
  let choices := (Finset.univ : Finset (Fin (n + 1))).filter
    fun w => y < w ∧ w ≤ b ∧ IsEdge D s(y, w)
  have hne : choices.Nonempty := by
    refine ⟨y + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h₁ : y < y + 1 := by change y.val < (y + 1).val; rw [hval]; omega
    have h₂ : y + 1 ≤ b := by
      change (y + 1).val ≤ b.val
      rw [hval]
      exact hyb
    exact ⟨h₁, h₂, Or.inl ⟨y, rfl⟩⟩
  let z := choices.max' hne
  obtain ⟨hyz, hzb, hze⟩ := (Finset.mem_filter.mp (Finset.max'_mem choices hne)).2
  refine ⟨z, hay.le, hyz, hzb, hze, fun h => hay.ne (congrArg Prod.fst h).symm, ?_⟩
  intro u v hau huy hzv hvb hneq hv
  have huv := hyz.trans_le hzv
  have hu : u = y := by
    by_contra hne
    have huy' := lt_of_le_of_ne huy hne
    by_cases hxu : x < u
    · exact ordered_no_cross hxu huy' huv hxe hv
    · have heq := hxm u v hau (le_of_not_gt hxu) huv.le hvb hneq hv
      exact huv.ne (congrArg Prod.snd heq).symm
  subst u
  have hmem : v ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvb, hv⟩
  exact Prod.ext rfl (le_antisymm (choices.le_max' _ hmem) hzv)

private theorem iterate_reverse {n : ℕ} {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) {k : ℕ} (he : (nextDart D)^[k] d = e) :
    ∃ j, (nextDart D)^[j] e = d := by
  let next : darts D → darts D := fun x => ⟨nextDart D x, isDart_nextDart x.2⟩
  have hinj : Function.Injective next := fun x y h => Subtype.ext
    (injectiveOn_nextDart D x.2 y.2 (congrArg Subtype.val h))
  have hval (p : ℕ) (x : darts D) : ((next^[p] x : darts D) : Dart n) =
      (nextDart D)^[p] x.1 := by
    induction p with
    | zero => rfl
    | succ p ih => simp only [Function.iterate_succ_apply', next, ih]
  obtain ⟨p, hpos, hp⟩ := Function.mem_periodicPts.mp (hinj.mem_periodicPts ⟨d, hd⟩)
  have he' : (nextDart D)^[p] d = d := by
    have h := congrArg Subtype.val hp
    rwa [hval] at h
  refine ⟨k * p + p - k, ?_⟩
  have hle : k ≤ k * p + p := by
    have hh : k * 1 ≤ k * p := Nat.mul_le_mul_left _ hpos
    omega
  rw [← he, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  simpa only [Nat.add_mul, Nat.one_mul] using
    ((show Function.IsPeriodicPt (nextDart D) p d from he').const_mul (k + 1)).eq

private theorem child_reaches_reverse {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (he : IsEdge D s(a, b))
    (hd : (x, y) ∈ darts D) (hc : IsChild D a b x y) :
    ∃ k, (nextDart D)^[k] (x, y) = (b, a) := by
  generalize hm : b.val - y.val = m
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    have hyb := hc.2.2.1
    rcases eq_or_lt_of_le hyb with rfl | hlt
    · exact ⟨1, next_after_last hn hd he hc⟩
    · obtain ⟨z, hz⟩ := next_child hc hlt
      have hstep := next_between_children hn hd he hc hz
      have hd' := hstep ▸ isDart_nextDart hd
      have hyz := hz.2.1
      have hdec : b.val - z.val < m := by omega
      obtain ⟨k, hk⟩ := ih _ hdec hd' hz rfl
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep, hk]⟩

private theorem faceOf_reverse_iff {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (ha : a.val + 1 < b.val) (he : IsEdge D s(a, b))
    (hd : (b, a) ∈ darts D) {d : Dart n} :
    d ∈ faceOf D (b, a) ↔ d = (b, a) ∨ (d ∈ darts D ∧ IsChild D a b d.1 d.2) := by
  constructor
  · intro hf
    obtain ⟨k, rfl⟩ := (mem_faceOf_iff_unbounded hd).mp hf
    clear hf
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | ⟨hvalid, hchild⟩
      · rw [h]
        obtain ⟨c, hc⟩ := first_child D ha
        have hh := next_after_reverse hn hd hc
        exact Or.inr ⟨isDart_nextDart hd, by rw [hh]; exact hc⟩
      · generalize hd' : (nextDart D)^[k] (b, a) = d' at hvalid hchild ⊢
        obtain ⟨x, y⟩ := d'
        rcases eq_or_lt_of_le hchild.2.2.1 with h | h
        · change y = b at h
          subst y
          exact Or.inl (next_after_last hn hvalid he hchild)
        · obtain ⟨z, hz⟩ := next_child hchild h
          exact Or.inr ⟨isDart_nextDart hvalid,
            by rw [next_between_children hn hvalid he hchild hz]; exact hz⟩
  · rintro (rfl | ⟨hv, hc⟩)
    · exact (mem_faceOf_iff_unbounded hd).mpr ⟨0, rfl⟩
    · obtain ⟨k, hk⟩ := child_reaches_reverse hn he hv hc
      exact (mem_faceOf_iff_unbounded hd).mpr (iterate_reverse hv hk)

private theorem reverse_dart {n : ℕ} {D : PolygonDissection n} {a b : Fin (n + 1)}
    (hab : a.val + 1 < b.val) (he : IsEdge D s(a, b)) : (b, a) ∈ darts D := by
  rw [mem_darts]
  rcases he with he | he
  · have hlt : a < b := by change a.val < b.val; omega
    rcases boundary_classify hlt he with h | ⟨ha, hb⟩
    · omega
    · have h0 : a = 0 := Fin.ext ha
      have hn : b = Fin.last n := Fin.ext hb
      exact Or.inr ⟨b, Prod.ext rfl (by rw [hn, h0, Fin.last_add_one])⟩
  · exact Or.inl (Sym2.eq_swap ▸ he)

private theorem span_of_reverse_dart {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (h : a < b) (hd : (b, a) ∈ darts D) :
    a.val + 1 < b.val ∧ IsEdge D s(a, b) := by
  rcases mem_darts.mp hd with he | ⟨i, hi⟩
  · have hdiag : s(a, b) ∈ D.diagonals := Sym2.eq_swap ▸ he
    have hgap : a.val + 1 < b.val := by
      by_contra! hgap
      have hle : a.val < b.val := h
      have heq : b.val = a.val + 1 := by omega
      exact (D.isDiagonal _ hdiag).2 (boundary_of_consecutive heq)
    exact ⟨hgap, Or.inr hdiag⟩
  · have hb : b = i := congrArg Prod.fst hi
    have ha : a = i + 1 := congrArg Prod.snd hi
    have hil : i = Fin.last n := by
      by_contra hne
      have hval := Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hne)
      rw [ha, hb] at h
      change (i + 1).val < i.val at h
      rw [hval] at h
      omega
    rw [ha, hb, hil, Fin.last_add_one]
    exact ⟨hn, Or.inl boundary_of_ends⟩

private theorem edge_of_dart {n : ℕ} {D : PolygonDissection n} {d : Dart n}
    (hd : d ∈ darts D) : IsEdge D s(d.1, d.2) := by
  rcases mem_darts.mp hd with h | ⟨i, rfl⟩
  · exact Or.inr h
  · exact Or.inl ⟨i, rfl⟩

private theorem forward_dart_ne_outer {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hd : (a, b) ∈ darts D) : (a, b) ≠ (0, Fin.last n) := by
  rintro h
  rw [h] at hd
  rcases mem_darts.mp hd with h | ⟨i, hi⟩
  · exact (D.isDiagonal _ h).2 boundary_of_ends
  · have hi' : i = 0 := (congrArg Prod.fst hi).symm
    have he := congrArg Prod.snd hi
    rw [hi', zero_add] at he
    have hv := congrArg Fin.val he
    rw [Fin.val_last, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem exists_parent {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {x y : Fin (n + 1)} (hxy : x < y) (hd : (x, y) ∈ darts D) :
    ∃ a b : Fin (n + 1), a.val + 1 < b.val ∧ IsEdge D s(a, b) ∧ IsChild D a b x y := by
  classical
  let P (k : ℕ) := ∃ a b : Fin (n + 1), a ≤ x ∧ y ≤ b ∧ (x, y) ≠ (a, b) ∧
    IsEdge D s(a, b) ∧ b.val - a.val = k
  have hP : ∃ k, P k := ⟨n, 0, Fin.last n, Nat.zero_le _, Fin.le_last _,
    forward_dart_ne_outer hn hd, Or.inl boundary_of_ends, rfl⟩
  obtain ⟨a, b, hax, hyb, hne, he, hk⟩ := Nat.find_spec hP
  have hlt : a.val + 1 < b.val := by
    have h₁ : a.val ≤ x.val := hax
    have h₂ : y.val ≤ b.val := hyb
    have h₃ : x.val < y.val := hxy
    by_contra! h
    exact hne (Prod.ext (Fin.ext (by change x.val = a.val; omega))
      (Fin.ext (by change y.val = b.val; omega)))
  refine ⟨a, b, hlt, he, hax, hxy, hyb, edge_of_dart hd, hne, ?_⟩
  intro u v hau hux hyv hvb hparent huv
  by_contra! hneq
  have hh : P (v.val - u.val) := ⟨u, v, hux, hyv, hneq.symm, huv, rfl⟩
  have hlow := Nat.find_min' hP hh
  have hi : a.val ≤ u.val := hau
  have hj : v.val ≤ b.val := hvb
  have hx : u.val ≤ x.val := hux
  have hy : y.val ≤ v.val := hyv
  have hxy' : x.val < y.val := hxy
  exact hparent (Prod.ext (Fin.ext (by change u.val = a.val; omega))
    (Fin.ext (by change v.val = b.val; omega)))

private theorem faceOf_eq_of_reached {n : ℕ} {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) {k : ℕ} (hk : (nextDart D)^[k] d = e) :
    faceOf D d = faceOf D e := by
  obtain ⟨j, hj⟩ := iterate_reverse hd hk
  have he : e ∈ darts D := hk ▸ isDart_iterate_nextDart hd k
  ext f
  rw [mem_faceOf_iff_unbounded hd, mem_faceOf_iff_unbounded he]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l + j, by rw [Function.iterate_add_apply, hj, hl]⟩
  · rintro ⟨l, hl⟩
    exact ⟨l + k, by rw [Function.iterate_add_apply, hk, hl]⟩

private theorem face_has_reverse {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {F : Finset (Dart n)} (hF : F ∈ faces D) :
    ∃ a b : Fin (n + 1), a.val + 1 < b.val ∧ IsEdge D s(a, b) ∧
      F = faceOf D (b, a) := by
  obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_faces.mp hF
  rcases lt_or_gt_of_ne (edge_ne hn (edge_of_dart hd)) with hxy | hyx
  · obtain ⟨a, b, hab, he, hc⟩ := exists_parent hn hxy hd
    obtain ⟨k, hk⟩ := child_reaches_reverse hn he hd hc
    exact ⟨a, b, hab, he, faceOf_eq_of_reached hd hk⟩
  · obtain ⟨hgap, he⟩ := span_of_reverse_dart hn hyx hd
    exact ⟨y, x, hgap, he, rfl⟩

private theorem child_dart {n : ℕ} {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (hc : IsChild D a b x y) : (x, y) ∈ darts D := by
  obtain ⟨hax, hxy, hyb, he, hne, _⟩ := hc
  rw [mem_darts]
  rcases he with he | he
  · rcases boundary_classify hxy he with h | ⟨hx, hy⟩
    · exact Or.inr ⟨x, Prod.ext rfl (Fin.ext (h.trans (consecutive_val hxy).symm))⟩
    · have h₁ : a.val ≤ x.val := hax
      have h₂ : y.val ≤ b.val := hyb
      have h₃ := b.is_le
      exact (hne (Prod.ext (Fin.ext (by change x.val = a.val; omega))
        (Fin.ext (by change y.val = b.val; omega)))).elim
  · exact Or.inl he

private theorem finSpan_iff {n : ℕ} {D : PolygonDissection n} {a b : Fin (n + 1)} :
    (a.val, b.val) ∈ polygonIntervals D ↔ a < b ∧ IsEdge D s(a, b) := by
  constructor
  · rintro ⟨x, y, hlt, he, hv⟩
    have ha := Fin.ext (congrArg Prod.fst hv)
    have hb := Fin.ext (congrArg Prod.snd hv)
    rw [ha, hb]
    exact ⟨hlt, he⟩
  · rintro ⟨hlt, he⟩
    exact ⟨a, b, hlt, he, rfl⟩

private theorem child_iff {n : ℕ} {D : PolygonDissection n} {a b x y : Fin (n + 1)} :
    IsChild D a b x y ↔ (x.val, y.val) ∈
      intervalChildren (polygonIntervals D) (a.val, b.val) := by
  rw [mem_intervalChildren_iff]
  constructor
  · rintro ⟨hax, hxy, hyb, he, hne, hmax⟩
    refine ⟨finSpan_iff.mpr ⟨hxy, he⟩, fun h => hne (Prod.ext
      (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))), hax, hyb, ?_⟩
    rintro _ ⟨u, v, _, huv, rfl⟩ hnu hau hvb hux hyv
    have h := hmax u v hau hux hyv hvb (fun h => hnu (congrArg
      (fun q : Dart n => (q.1.val, q.2.val)) h)) huv
    exact congrArg (fun q : Dart n => (q.1.val, q.2.val)) h
  · rintro ⟨hxy, hne, hax, hyb, hmax⟩
    obtain ⟨hlt, he⟩ := finSpan_iff.mp hxy
    refine ⟨hax, hlt, hyb, he, fun h => hne
      (congrArg (fun q : Dart n => (q.1.val, q.2.val)) h), ?_⟩
    intro u v hau hux hyv hvb hne' huv
    have huvm := finSpan_iff.mpr ⟨hux.trans_lt (hlt.trans_le hyv), huv⟩
    have heq := hmax _ huvm (fun h => hne' (Prod.ext (Fin.ext (congrArg Prod.fst h))
      (Fin.ext (congrArg Prod.snd h)))) hau hvb hux hyv
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))

private theorem reverse_degree {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b : Fin (n + 1)} (hgap : a.val + 1 < b.val) (he : IsEdge D s(a, b)) :
    (intervalChildren (polygonIntervals D) (a.val, b.val)).ncard =
      faceDegree (faceOf D (b, a)) - 1 := by
  have hd := reverse_dart hgap he
  let f (p : Dart n) : ℕ × ℕ := (p.1.val, p.2.val)
  have hf : Function.Injective f := fun _ _ h =>
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have himage : f '' ((faceOf D (b, a)).erase (b, a) : Set (Dart n)) =
      intervalChildren (polygonIntervals D) (a.val, b.val) := by
    ext p
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
      have ho := (faceOf_reverse_iff hn hgap he hd).mp hm
      exact child_iff.mp ((ho.resolve_left hne).2)
    · intro hp
      have hmem := (mem_intervalChildren_iff.mp hp).1
      obtain ⟨x, y, hxy, _, rfl⟩ := hmem
      have hc := child_iff.mpr hp
      refine ⟨(x, y), Finset.mem_erase.mpr ⟨?_,
        (faceOf_reverse_iff hn hgap he hd).mpr (Or.inr ⟨child_dart hc, hc⟩)⟩, rfl⟩
      intro h
      have h₁ := congrArg (fun d : Dart n => d.1.val) h
      have h₂ := congrArg (fun d : Dart n => d.2.val) h
      have hxy' : x.val < y.val := hxy
      dsimp at h₁ h₂
      omega
  have hr : (b, a) ∈ faceOf D (b, a) :=
    (mem_faceOf_iff_unbounded hd).mpr ⟨0, rfl⟩
  rw [← himage, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset,
    Finset.card_erase_of_mem hr]
  rfl

private theorem face_reverse_injective {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {a b x y : Fin (n + 1)} (hab : a.val + 1 < b.val) (hxy : x.val + 1 < y.val)
    (he : IsEdge D s(a, b)) (hf : IsEdge D s(x, y))
    (h : faceOf D (b, a) = faceOf D (y, x)) : (a, b) = (x, y) := by
  have hd := reverse_dart hab he
  have hm : (b, a) ∈ faceOf D (y, x) := h ▸ (mem_faceOf_iff_unbounded hd).mpr ⟨0, rfl⟩
  rcases (faceOf_reverse_iff hn hxy hf (reverse_dart hxy hf)).mp hm with hsame | ⟨_, hc⟩
  · exact congrArg Prod.swap hsame
  · have hlt : b.val < a.val := hc.2.1
    omega

private theorem face_fibre_eq {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n)
    {k : ℕ} (hk : k ≠ 0) :
    {p | p ∈ polygonIntervals D ∧ (intervalChildren (polygonIntervals D) p).ncard = k}.ncard =
      ((faces D).1.map (fun F => faceDegree F - 1)).count k := by
  classical
  let vertex (i : ℕ) : Fin (n + 1) := ⟨i % (n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hv (i : Fin (n + 1)) : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.is_lt)
  let A := {p | p ∈ polygonIntervals D ∧ (intervalChildren (polygonIntervals D) p).ncard = k}
  let B := {F | F ∈ faces D ∧ faceDegree F - 1 = k}
  let g (p : ℕ × ℕ) := faceOf D (vertex p.2, vertex p.1)
  have hgap {a b : Fin (n + 1)} (ha : (a.val, b.val) ∈ A) : a.val + 1 < b.val := by
    have hlt : a.val < b.val := (finSpan_iff.mp ha.1).1
    by_contra! h
    have he : intervalChildren (polygonIntervals D) (a.val, b.val) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm, hne, hleft, hright, _⟩ := mem_intervalChildren_iff.mp hp
      have hp' := (polygonIntervals_bounds hm).1
      exact hne (Prod.ext (by omega) (by omega))
    have hc := ha.2
    exact hk (hc.symm.trans (he ▸ Set.ncard_empty _))
  have hval {a b : Fin (n + 1)} (h : (a.val, b.val) ∈ A) :
      IsEdge D s(a, b) := (finSpan_iff.mp h.1).2
  have hbij : Set.BijOn g A B := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨a, b, _, _, rfl⟩ := hp.1
      have he := hval hp
      have hgap' := hgap hp
      change (faceOf D (vertex b.val, vertex a.val)) ∈ B
      rw [hv, hv]
      exact ⟨mem_faces.mpr ⟨_, reverse_dart hgap' he, rfl⟩,
        (reverse_degree hn hgap' he).symm.trans hp.2⟩
    · intro p hp q hq he
      obtain ⟨a, b, _, _, rfl⟩ := hp.1
      obtain ⟨x, y, _, _, rfl⟩ := hq.1
      change faceOf D (vertex b.val, vertex a.val) = faceOf D (vertex y.val, vertex x.val) at he
      rw [hv, hv, hv, hv] at he
      exact congrArg (fun p : Dart n => (p.1.val, p.2.val))
        (face_reverse_injective hn (hgap hp) (hgap hq) (hval hp) (hval hq) he)
    · intro F hF
      obtain ⟨a, b, hgap, he, heq⟩ := face_has_reverse hn hF.1
      have hlt : a < b := by change a.val < b.val; omega
      have hmem := finSpan_iff.mpr ⟨hlt, he⟩
      have hcount := reverse_degree hn hgap he
      refine ⟨(a.val, b.val), ⟨hmem, hcount.trans (by rw [← heq]; exact hF.2)⟩, ?_⟩
      change faceOf D (vertex b.val, vertex a.val) = F
      rw [hv, hv, heq]
  change A.ncard = _
  rw [hbij.ncard_eq, Multiset.count_map]
  have he : B = ((faces D).filter (fun F => k = faceDegree F - 1) : Set (Finset (Dart n))) := by
    ext F
    simp only [B, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  rw [he, Set.ncard_coe_finset]
  rfl

private theorem faceDegree_ge_two {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {F : Finset (Dart n)} (hF : F ∈ faces D) : 2 ≤ faceDegree F := by
  obtain ⟨d, hd, rfl⟩ := mem_faces.mp hF
  apply Finset.one_lt_card_iff.mpr
  refine ⟨d, nextDart D d, (mem_faceOf_iff_unbounded hd).mpr ⟨0, rfl⟩,
    (mem_faceOf_iff_unbounded hd).mpr ⟨1, rfl⟩, ?_⟩
  exact fun he => edge_ne hn (edge_of_dart hd) (congrArg Prod.fst he)

/-- The face degrees minus one recover the positive outdegrees of the interval tree. -/
public theorem degrees_of_leafIntervals {n : ℕ} (hn : 2 ≤ n) {D : PolygonDissection n}
    {t : BGW.PlaneTree} (ht : 0 ∉ t.increments) (hz : t.degrees.count 0 = n)
    (he : leafIntervals t.increments = polygonIntervals D) :
    (t.degrees : Multiset ℕ) =
      (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0 := by
  ext k
  rw [Multiset.coe_count, Multiset.count_add]
  by_cases hk : k = 0
  · subst k
    have h0 : ((faces D).1.map (fun F => faceDegree F - 1)).count 0 = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro hm
      obtain ⟨F, hF, hf⟩ := Multiset.mem_map.mp hm
      have hdeg := faceDegree_ge_two hn (Finset.mem_def.mpr hF)
      omega
    simp [hz, h0]
  · have hc := intervalDegreeFibre_tree_count t k ht
    rw [he, face_fibre_eq hn D hk] at hc
    rw [← hc]
    have hz' : k ∉ Multiset.replicate n 0 := fun h => hk (Multiset.mem_replicate.mp h).2
    rw [Multiset.count_eq_zero_of_notMem hz', add_zero]

/-- The set of ordered edge intervals determines the underlying dissection. -/
public theorem polygonIntervals_injective (n : ℕ) :
    Function.Injective (polygonIntervals (n := n)) := by
  intro D E h
  have transfer {D E : PolygonDissection n} (h : polygonIntervals D = polygonIntervals E)
      (e : Sym2 (Fin (n + 1))) (he : e ∈ D.diagonals) : e ∈ E.diagonals := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hdiag := D.isDiagonal _ he
      have hab : a ≠ b := fun h => hdiag.1 (Sym2.mk_isDiag_iff.mpr h)
      apply Or.resolve_left ?_ hdiag.2
      rcases lt_or_gt_of_ne hab with hab | hab
      · exact (finSpan_iff.mp (h ▸ finSpan_iff.mpr ⟨hab, Or.inr he⟩)).2
      · rw [show s(a, b) = s(b, a) from Sym2.eq_swap]
        have hs : IsEdge D s(b, a) := Or.inr (Sym2.eq_swap ▸ he)
        exact (finSpan_iff.mp (h ▸ finSpan_iff.mpr ⟨hab, hs⟩)).2
  exact PolygonDissection.ext (Finset.Subset.antisymm (transfer h) (transfer h.symm))

/-- Removing the leaf factors gives the product over geometric face degrees. -/
public theorem faceProduct_of_degree_multiset {A : Type*} [CommMonoid A]
    (f : ℕ → A) {n : ℕ} (hn : 2 ≤ n) {ds : List ℕ} {D : PolygonDissection n}
    (h : (ds : Multiset ℕ) =
      (faces D).1.map (fun F => faceDegree F - 1) + Multiset.replicate n 0) :
    ((ds.filter (fun k => 0 < k)).map f).prod = ∏ F ∈ faces D, f (faceDegree F - 1) := by
  let p (k : ℕ) : Prop := 0 < k
  have hf : Multiset.filter p ((faces D).1.map (fun F => faceDegree F - 1)) =
      (faces D).1.map (fun F => faceDegree F - 1) := by
    apply Multiset.filter_eq_self.mpr
    intro k hk
    obtain ⟨F, hF, rfl⟩ := Multiset.mem_map.mp hk
    have hdeg := faceDegree_ge_two hn (Finset.mem_def.mpr hF)
    change 0 < faceDegree F - 1
    omega
  have hr : Multiset.filter p (Multiset.replicate n 0) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro k hk
    have he := (Multiset.mem_replicate.mp hk).2
    simp [p, he]
  have hfilter := congrArg (Multiset.filter p) h
  rw [Multiset.filter_add, hf, hr, add_zero] at hfilter
  change ((Multiset.filter p (ds : Multiset ℕ)).map f).prod = _
  rw [hfilter, Multiset.map_map, Finset.prod_map_val]
  rfl

end BGW.Laminations.ConditionedDissection
