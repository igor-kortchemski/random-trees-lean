/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.DualTreeAux

/-!
# Interval geometry for polygon dissections

Elementary linear-order consequences of noncrossing, used to construct the ordered dual tree.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection.Internal

private theorem isDiagonal_of_lt_gap {n : ℕ} {D : PolygonDissection n}
    {a b : Fin (n+1)} (hab : a < b) (hgap : a.val + 1 < b.val)
    (hend : 0 < a.val ∨ b.val < n) (he : IsEdge D s(a,b)) : s(a,b) ∈ D.diagonals := by
  rcases he with hb | hd
  · exfalso
    obtain ⟨i, hi⟩ := hb
    rw [boundarySide, Sym2.eq_iff] at hi
    rcases hi with ⟨hai, hbi⟩ | ⟨hai, hbi⟩
    · subst a
      have hadd := congrArg Fin.val hbi
      simp only [Fin.val_add, Fin.val_one'] at hadd
      rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hadd
      rw [Nat.mod_eq_of_lt (show i.val + 1 < n+1 by omega)] at hadd
      omega
    · subst b
      have hadd := congrArg Fin.val hai
      have hi : i.val + 1 < n+1 := by
        rcases hend with ha | hb
        · by_contra h
          have hilast : i = Fin.last n := Fin.ext (by
            simp only [Fin.val_last]
            omega)
          subst i
          have ha0 : a = 0 := by simpa using hai
          simp [ha0] at ha
        · omega
      simp only [Fin.val_add, Fin.val_one'] at hadd
      rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hadd
      rw [Nat.mod_eq_of_lt hi] at hadd
      omega
  · exact hd

/-- Strictly alternating edges of a dissection cannot occur: they are crossing diagonals. -/
theorem no_interleave {n : ℕ} {D : PolygonDissection n} {a b c d : Fin (n+1)}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : IsEdge D s(a,c)) (hbd : IsEdge D s(b,d)) : False := by
  have hac' : s(a,c) ∈ D.diagonals :=
    isDiagonal_of_lt_gap (hab.trans hbc) (by omega) (Or.inr (by omega)) hac
  have hbd' : s(b,d) ∈ D.diagonals :=
    isDiagonal_of_lt_gap (hbc.trans hcd) (by omega) (Or.inl (by omega)) hbd
  apply D.noncrossing _ hac' _ hbd'
  exact (cross_iff_strictlyAlternating).mpr
    ⟨a,b,c,d,⟨hab,hbc,hcd⟩,Or.inl ⟨rfl,rfl⟩⟩

/-- Rotate a cut coordinate to its polygon vertex, with the last cut coordinate mapped to zero. -/
def cutVertex {n : ℕ} (i : Fin (n+1)) : Fin (n+1) := i+1

private theorem ne_last_of_lt {n : ℕ} {i j : Fin (n+1)} (hij : i < j) :
    i ≠ Fin.last n := by
  intro hi
  subst i
  exact (not_lt_of_ge (Fin.le_last j)) hij

private theorem val_cutVertex_of_ne_last {n : ℕ} {i : Fin (n+1)}
    (hi : i ≠ Fin.last n) : (cutVertex i).val = i.val + 1 := by
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    subst n
    exact hi (Fin.ext (by omega))
  simp only [cutVertex, Fin.val_add, Fin.val_one']
  rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  apply Nat.mod_eq_of_lt
  have hlt : i.val < n := by
    by_contra h
    apply hi
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  omega

private theorem cutVertex_lt_cutVertex {n : ℕ} {i j : Fin (n+1)} (hij : i < j)
    (hj : j ≠ Fin.last n) : cutVertex i < cutVertex j := by
  apply Fin.lt_def.mpr
  rw [val_cutVertex_of_ne_last (ne_last_of_lt hij), val_cutVertex_of_ne_last hj]
  exact Nat.add_lt_add_right (Fin.lt_def.mp hij) 1

private theorem val_sub_eq_ite_aux {n : ℕ} (a b : Fin (n+1)) :
    (a-b).val = if b ≤ a then a.val-b.val else n+1+a.val-b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · rw [Fin.val_sub, Nat.mod_eq_of_lt] <;> omega

/-- Alternating edges remain impossible in coordinates cut immediately after the root dart. -/
theorem no_interleave_v {n : ℕ} {D : PolygonDissection n} {a b c d : Fin (n+1)}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hac : IsEdge D s(cutVertex a,cutVertex c))
    (hbd : IsEdge D s(cutVertex b,cutVertex d)) : False := by
  by_cases hd : d = Fin.last n
  · subst d
    have hc : c ≠ Fin.last n := ne_of_lt hcd
    have hb : b ≠ Fin.last n := ne_of_lt (hbc.trans hcd)
    have hac' : s(cutVertex a,cutVertex c) ∈ D.diagonals := by
      apply isDiagonal_of_lt_gap (cutVertex_lt_cutVertex (hab.trans hbc) hc)
      · rw [val_cutVertex_of_ne_last (ne_last_of_lt hab), val_cutVertex_of_ne_last hc]
        have hlt := Fin.lt_def.mp (hab.trans hbc)
        omega
      · exact Or.inl (by
          rw [val_cutVertex_of_ne_last (ne_last_of_lt hab)]
          omega)
      · exact hac
    have hvl : cutVertex (Fin.last n) = (0 : Fin (n+1)) := by
      simp [cutVertex]
    rw [hvl] at hbd
    have hbd' : s(cutVertex b,0) ∈ D.diagonals := by
      rcases hbd with hside | hdiag
      · exfalso
        obtain ⟨i, hi⟩ := hside
        rw [boundarySide, Sym2.eq_iff] at hi
        rcases hi with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · have hb1 : b.val+1 < n := by
            have hbc' := Fin.lt_def.mp hbc
            have hcd' := Fin.lt_def.mp hcd
            simp only [Fin.val_last] at hcd'
            omega
          have he : (0 : Fin (n+1)) = cutVertex b+1 :=
            h2.trans (congrArg (·+1) h1.symm)
          have hv := congrArg Fin.val he
          simp only [Fin.val_zero, Fin.val_add, Fin.val_one',
            val_cutVertex_of_ne_last hb] at hv
          rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hv
          rw [Nat.mod_eq_of_lt (show b.val+1+1 < n+1 by omega)] at hv
          omega
        · have hi0 : i = 0 := h2.symm
          subst i
          have hv : (cutVertex b).val = 1 := by
            simpa [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] using
              congrArg Fin.val h1
          rw [val_cutVertex_of_ne_last hb] at hv
          have hb0 : b = 0 := Fin.ext (by simp; omega)
          subst b
          exact (not_lt_of_ge (Fin.zero_le a)) hab
      · exact hdiag
    apply D.noncrossing _ hac' _ hbd'
    refine ⟨cutVertex a,cutVertex b,cutVertex c,0,rfl,rfl,?_,?_⟩
    · unfold CyclicBetween
      have hva : cutVertex a ≤ cutVertex b :=
        le_of_lt (cutVertex_lt_cutVertex hab hb)
      have hvc : cutVertex a ≤ cutVertex c :=
        le_of_lt (cutVertex_lt_cutVertex (hab.trans hbc) hc)
      constructor
      · rw [Fin.sub_val_of_le hva]
        exact Nat.sub_pos_of_lt (Fin.lt_def.mp (cutVertex_lt_cutVertex hab hb))
      · rw [Fin.sub_val_of_le hva, Fin.sub_val_of_le hvc]
        have hbc' := Fin.lt_def.mp (cutVertex_lt_cutVertex hbc hc)
        omega
    · unfold CyclicBetween
      have hvc0 : ¬cutVertex c ≤ 0 := by
        apply not_le_of_gt
        apply Fin.lt_def.mpr
        rw [Fin.val_zero, val_cutVertex_of_ne_last hc]
        omega
      have hvca : ¬cutVertex c ≤ cutVertex a :=
        not_le_of_gt (cutVertex_lt_cutVertex (hab.trans hbc) hc)
      constructor
      · simp only [val_sub_eq_ite_aux, hvc0, ite_false, Fin.val_zero,
          val_cutVertex_of_ne_last hc]
        omega
      · simp only [val_sub_eq_ite_aux, hvc0, hvca, ite_false, Fin.val_zero,
          val_cutVertex_of_ne_last hc]
        have hva0 : 0 < (cutVertex a).val := by
          rw [val_cutVertex_of_ne_last (ne_last_of_lt hab)]
          omega
        omega
  · have hc : c ≠ Fin.last n := ne_last_of_lt hcd
    have hb : b ≠ Fin.last n := ne_last_of_lt hbc
    exact no_interleave (cutVertex_lt_cutVertex hab hb) (cutVertex_lt_cutVertex hbc hc)
      (cutVertex_lt_cutVertex hcd hd) hac hbd

/-- An oriented edge interval in coordinates cut immediately after the root dart. -/
abbrev Span {n : ℕ} (D : PolygonDissection n) :=
  {p : Fin (n+1) × Fin (n+1) //
    p.1 < p.2 ∧ IsEdge D s(cutVertex p.1,cutVertex p.2)}

/-- Left endpoint of an edge interval. -/
def lo {n : ℕ} {D : PolygonDissection n} (P : Span D) : Fin (n+1) := P.1.1

/-- Right endpoint of an edge interval. -/
def hi {n : ℕ} {D : PolygonDissection n} (P : Span D) : Fin (n+1) := P.1.2

/-- Number of unit steps across an edge interval. -/
def width {n : ℕ} {D : PolygonDissection n} (P : Span D) : ℕ := (hi P).val-(lo P).val

/-- Containment of edge intervals, including equality. -/
def inside {n : ℕ} {D : PolygonDissection n} (Q P : Span D) : Prop :=
  lo P ≤ lo Q ∧ hi Q ≤ hi P

@[ext] private theorem span_ext {n : ℕ} {D : PolygonDissection n} {P Q : Span D}
    (hlo : lo P = lo Q) (hhi : hi P = hi Q) : P = Q := by
  exact Subtype.ext (Prod.ext hlo hhi)

private theorem lo_lt_hi {n : ℕ} {D : PolygonDissection n} (P : Span D) : lo P < hi P := P.2.1

private theorem edge_span {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    IsEdge D s(cutVertex (lo P),cutVertex (hi P)) := P.2.2

private theorem width_pos {n : ℕ} {D : PolygonDissection n} (P : Span D) : 0 < width P := by
  unfold width
  have := Fin.lt_def.mp (lo_lt_hi P)
  omega

private theorem inside_refl {n : ℕ} {D : PolygonDissection n} (P : Span D) : inside P P :=
  ⟨le_rfl,le_rfl⟩

private theorem inside_trans {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hPQ : inside P Q) (hQR : inside Q R) : inside P R :=
  ⟨hQR.1.trans hPQ.1,hPQ.2.trans hQR.2⟩

private theorem width_lt_of_inside_ne {n : ℕ} {D : PolygonDissection n} {Q P : Span D}
    (h : inside Q P) (hne : Q ≠ P) : width Q < width P := by
  have hlo : lo P ≠ lo Q ∨ hi Q ≠ hi P := by
    by_cases hl : lo P = lo Q
    · exact Or.inr (fun hr => hne (span_ext hl.symm hr))
    · exact Or.inl hl
  have hlt := Fin.lt_def.mp (lo_lt_hi Q)
  have hle1 := Fin.le_def.mp h.1
  have hle2 := Fin.le_def.mp h.2
  unfold width
  rcases hlo with hl | hr
  · have := Fin.lt_def.mp (lt_of_le_of_ne h.1 hl)
    omega
  · have := Fin.lt_def.mp (lt_of_le_of_ne h.2 hr)
    omega

/-- A maximal proper edge interval contained in the specified interval. -/
def IsChild {n : ℕ} {D : PolygonDissection n} (P Q : Span D) : Prop :=
  Q ≠ P ∧ inside Q P ∧ ∀ R : Span D, inside R P → inside Q R → R = Q ∨ R = P

/-- Maximal proper subintervals, sorted by left endpoint. -/
noncomputable def kids {n : ℕ} {D : PolygonDissection n} (P : Span D) : List (Span D) := by
  classical
  exact (Finset.univ.filter (IsChild P)).toList.mergeSort
    (fun Q R => decide (lo Q ≤ lo R))

/-- Membership in the sorted child list is the maximal-child predicate. -/
theorem mem_kids {n : ℕ} {D : PolygonDissection n} {P Q : Span D} :
    Q ∈ kids P ↔ IsChild P Q := by
  classical
  have hmem := (List.mergeSort_perm (Finset.univ.filter (IsChild P)).toList
    (fun Q R => decide (lo Q ≤ lo R))).mem_iff (a := Q)
  rw [kids]
  rw [hmem]
  simp

private theorem exists_min_image_finset {α β : Type*} [LinearOrder β]
    (s : Finset α) (f : α → β) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image s (fun x => OrderDual.toDual (f x)) hs
  exact ⟨x,hx,fun y hy => hmax y hy⟩

private theorem exists_kid_containing {n : ℕ} {D : PolygonDissection n} {P R : Span D}
    (hR : inside R P) (hne : R ≠ P) : ∃ Q ∈ kids P, inside R Q := by
  classical
  let S : Finset (Span D) := Finset.univ.filter (fun Q => Q ≠ P ∧ inside Q P ∧ inside R Q)
  have hRS : R ∈ S := by simp [S,hne,hR,inside_refl]
  obtain ⟨Q,hQS,hmax⟩ := Finset.exists_max_image S width ⟨R,hRS⟩
  have hQ := (Finset.mem_filter.mp hQS)
  simp only [Finset.mem_univ,true_and] at hQ
  refine ⟨Q,(mem_kids).mpr ⟨hQ.1,hQ.2.1,?_⟩,hQ.2.2⟩
  intro T hTP hQT
  by_cases hTQ : T = Q
  · exact Or.inl hTQ
  by_cases hTP' : T = P
  · exact Or.inr hTP'
  exfalso
  have hTS : T ∈ S := by simp [S,hTP',hTP,inside_trans hQ.2.2 hQT]
  have hle := hmax T hTS
  have hlt := width_lt_of_inside_ne hQT (Ne.symm hTQ)
  omega

private theorem kids_nonoverlap {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hQ : Q ∈ kids P) (hR : R ∈ kids P) (hlo : lo Q ≤ lo R) : hi Q ≤ lo R ∨ Q = R := by
  have hQ' := (mem_kids.mp hQ)
  have hR' := (mem_kids.mp hR)
  by_cases hQR : Q = R
  · exact Or.inr hQR
  apply Or.inl
  by_contra hn
  have hl : lo R < hi Q := lt_of_not_ge hn
  rcases eq_or_lt_of_le hlo with heq | hlt
  · rcases lt_or_ge (hi R) (hi Q) with hr | hr
    · have hinside : inside R Q := ⟨le_of_eq heq,le_of_lt hr⟩
      rcases hR'.2.2 Q hQ'.2.1 hinside with h | h
      · exact hQR h
      · exact hQ'.1 h
    · have hinside : inside Q R := ⟨le_of_eq heq.symm,hr⟩
      rcases hQ'.2.2 R hR'.2.1 hinside with h | h
      · exact hQR h.symm
      · exact hR'.1 h
  · rcases lt_or_ge (hi R) (hi Q) with hr | hr
    · have hinside : inside R Q := ⟨le_of_lt hlt,le_of_lt hr⟩
      rcases hR'.2.2 Q hQ'.2.1 hinside with h | h
      · exact hQR h
      · exact hQ'.1 h
    · rcases eq_or_lt_of_le hr with heq | hr'
      · have hinside : inside R Q := ⟨le_of_lt hlt,le_of_eq heq.symm⟩
        rcases hR'.2.2 Q hQ'.2.1 hinside with h | h
        · exact hQR h
        · exact hQ'.1 h
      · exact no_interleave_v hlt hl hr' (edge_span Q) (edge_span R)

private theorem nested_of_common {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hP : inside R P) (hQ : inside R Q) : inside P Q ∨ inside Q P := by
  rcases le_total (lo P) (lo Q) with hlo | hlo
  · rcases eq_or_lt_of_le hlo with heq | hlt
    · by_cases hhi : hi P ≤ hi Q
      · exact Or.inl ⟨le_of_eq heq.symm,hhi⟩
      · exact Or.inr ⟨le_of_eq heq,le_of_lt (lt_of_not_ge hhi)⟩
    · by_cases hhi : hi Q ≤ hi P
      · exact Or.inr ⟨hlo,hhi⟩
      · have hmid : lo Q < hi P := hQ.1.trans_lt ((lo_lt_hi R).trans_le hP.2)
        exact (no_interleave_v hlt hmid (lt_of_not_ge hhi)
          (edge_span P) (edge_span Q)).elim
  · rcases eq_or_lt_of_le hlo with heq | hlt
    · by_cases hhi : hi Q ≤ hi P
      · exact Or.inr ⟨le_of_eq heq.symm,hhi⟩
      · exact Or.inl ⟨le_of_eq heq,le_of_lt (lt_of_not_ge hhi)⟩
    · by_cases hhi : hi P ≤ hi Q
      · exact Or.inl ⟨hlo,hhi⟩
      · have hmid : lo P < hi Q := hP.1.trans_lt ((lo_lt_hi R).trans_le hQ.2)
        exact (no_interleave_v hlt hmid (lt_of_not_ge hhi)
          (edge_span Q) (edge_span P)).elim


/-- A proper child has strictly smaller width than its parent. -/
theorem kid_width_lt {n : ℕ} {D : PolygonDissection n} {P Q : Span D}
    (hQ : Q ∈ kids P) : width Q < width P :=
  width_lt_of_inside_ne (mem_kids.mp hQ).2.1 (mem_kids.mp hQ).1

/-- Every strict subspan lies in exactly one maximal child. -/
theorem existsUnique_kid_containing {n : ℕ} {D : PolygonDissection n} {P R : Span D}
    (hR : inside R P) (hne : R ≠ P) :
    ∃! Q : Span D, Q ∈ kids P ∧ inside R Q := by
  obtain ⟨Q,hQ,hRQ⟩ := exists_kid_containing hR hne
  refine ⟨Q,⟨hQ,hRQ⟩,?_⟩
  intro S hS
  rcases le_total (lo Q) (lo S) with hle | hle
  · rcases kids_nonoverlap hQ hS.1 hle with hsep | heq
    · exfalso
      have hlt := Fin.lt_def.mp (lo_lt_hi R)
      have h1 := Fin.le_def.mp hS.2.1
      have h2 := Fin.le_def.mp hRQ.2
      have h3 := Fin.le_def.mp hsep
      omega
    · exact heq.symm
  · rcases kids_nonoverlap hS.1 hQ hle with hsep | heq
    · exfalso
      have hlt := Fin.lt_def.mp (lo_lt_hi R)
      have h1 := Fin.le_def.mp hRQ.1
      have h2 := Fin.le_def.mp hS.2.2
      have h3 := Fin.le_def.mp hsep
      omega
    · exact heq

/-- The outer edge interval, whose forward dart is the reversed root dart. -/
def top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) : Span D := by
  refine ⟨⟨0,Fin.last n⟩,?_,?_⟩
  · apply Fin.lt_def.mpr
    simp only [Fin.val_zero,Fin.val_last]
    omega
  · apply Or.inl
    refine ⟨0,?_⟩
    have hzero : cutVertex (0 : Fin (n+1)) = 1 := by
      apply Fin.ext
      simp [cutVertex,Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
    have hlast : cutVertex (Fin.last n) = 0 := by simp [cutVertex]
    rw [hzero,hlast,boundarySide,Fin.zero_add]
    exact Sym2.eq_swap

private theorem inside_top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D) :
    inside P (top hn D) := by
  exact ⟨Fin.zero_le _,Fin.le_last _⟩

/-- Every non-top edge interval has exactly one parent of which it is a maximal child. -/
theorem existsUnique_parent {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (Q : Span D)
    (hne : Q ≠ top hn D) : ∃! P : Span D, Q ∈ kids P := by
  classical
  let S : Finset (Span D) := Finset.univ.filter
    (fun P => Q ≠ P ∧ inside Q P)
  have htop : top hn D ∈ S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨hne,inside_top hn D Q⟩
  obtain ⟨P,hPS,hmin⟩ := exists_min_image_finset S width ⟨top hn D,htop⟩
  have hP := Finset.mem_filter.mp hPS
  simp only [Finset.mem_univ,true_and] at hP
  have hchild : Q ∈ kids P := (mem_kids).mpr ⟨hP.1,hP.2,?_⟩
  · refine ⟨P,hchild,?_⟩
    intro R hR
    rcases nested_of_common (mem_kids.mp hchild).2.1 (mem_kids.mp hR).2.1 with hPR | hRP
    · rcases (mem_kids.mp hR).2.2 P hPR (mem_kids.mp hchild).2.1 with h | h
      · exact hP.1 h.symm |>.elim
      · exact h.symm
    · rcases (mem_kids.mp hchild).2.2 R hRP (mem_kids.mp hR).2.1 with h | h
      · exact (mem_kids.mp hR).1 h.symm |>.elim
      · exact h
  · intro R hRP hQR
    by_cases hRQ : R = Q
    · exact Or.inl hRQ
    by_cases hRP' : R = P
    · exact Or.inr hRP'
    exfalso
    have hRS : R ∈ S := by
      simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨Ne.symm hRQ,hQR⟩
    have hle := hmin R hRS
    have hlt := width_lt_of_inside_ne hRP hRP'
    omega

private theorem kids_nodup {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    (kids P).Nodup := by
  classical
  exact ((List.mergeSort_perm (Finset.univ.filter (IsChild P)).toList
    (fun Q R => decide (lo Q ≤ lo R))).nodup_iff).mpr (Finset.nodup_toList _)

private theorem pairwise_lo_kids {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    (kids P).Pairwise (fun Q R => lo Q ≤ lo R) := by
  classical
  let _ : Std.Total (fun Q R : Span D => lo Q ≤ lo R) := ⟨fun _ _ => le_total _ _⟩
  let _ : IsTrans (Span D) (fun Q R => lo Q ≤ lo R) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_mergeSort' _ _

private theorem strictMono_lo_kids {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    StrictMono (fun i : Fin (kids P).length => lo ((kids P).get i)) := by
  intro i j hij
  have hle := List.pairwise_iff_get.mp (pairwise_lo_kids P) i j hij
  have hne : (kids P).get i ≠ (kids P).get j := by
    intro h
    have := (kids_nodup P).get_inj_iff.mp h
    exact (Fin.ne_of_lt hij) this
  rcases kids_nonoverlap (List.get_mem _ _) (List.get_mem _ _) hle with hsep | heq
  · exact (lo_lt_hi _).trans_le hsep
  · exact (hne heq).elim

private theorem kids_eq_of_lo_eq {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hQ : Q ∈ kids P) (hR : R ∈ kids P) (hlo : lo Q = lo R) : Q = R := by
  rcases kids_nonoverlap hQ hR (le_of_eq hlo) with hsep | heq
  · exfalso
    exact (not_le_of_gt (lo_lt_hi Q)) (hlo ▸ hsep)
  · exact heq

private def succCut {n : ℕ} (i : Fin (n+1)) (hi : i ≠ Fin.last n) : Fin (n+1) :=
  ⟨i.val+1,by
    have hlt : i.val < n := by
      by_contra h
      apply hi
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    omega⟩

private theorem succCut_eq_add_one {n : ℕ} (i : Fin (n+1)) (hi : i ≠ Fin.last n) :
    succCut i hi = i+1 := by
  apply Fin.ext
  change (succCut i hi).val = (cutVertex i).val
  rw [val_cutVertex_of_ne_last hi]
  rfl

private def unitSpan {n : ℕ} (D : PolygonDissection n) (i : Fin (n+1))
    (hi : i ≠ Fin.last n) : Span D := by
  refine ⟨⟨i,succCut i hi⟩,?_,?_⟩
  · apply Fin.lt_def.mpr
    simp [succCut]
  · apply Or.inl
    refine ⟨cutVertex i,?_⟩
    change s(cutVertex i,cutVertex (succCut i hi)) = s(cutVertex i,cutVertex i+1)
    rw [succCut_eq_add_one]
    rfl

private theorem width_unitSpan {n : ℕ} (D : PolygonDissection n) (i : Fin (n+1))
    (hlast : i ≠ Fin.last n) : width (unitSpan D i hlast) = 1 := by
  simp [width,unitSpan,succCut,lo,hi]

private theorem lo_unitSpan {n : ℕ} (D : PolygonDissection n) (i : Fin (n+1))
    (hlast : i ≠ Fin.last n) : lo (unitSpan D i hlast) = i := rfl

private theorem hi_unitSpan {n : ℕ} (D : PolygonDissection n) (i : Fin (n+1))
    (hlast : i ≠ Fin.last n) : hi (unitSpan D i hlast) = succCut i hlast := rfl

private theorem exists_kid_cover {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) (i : Fin (n+1)) (hlo : lo P ≤ i) (hhi : i < hi P) :
    ∃ Q ∈ kids P, lo Q ≤ i ∧ i < hi Q := by
  have hneLast : i ≠ Fin.last n := ne_of_lt (hhi.trans_le (Fin.le_last _))
  let R := unitSpan D i hneLast
  have hRi : succCut i hneLast ≤ hi P := by
    have hval := Fin.lt_def.mp hhi
    apply Fin.le_def.mpr
    simp only [succCut]
    omega
  have hRP : inside R P := by
    refine ⟨hlo,?_⟩
    exact hRi
  have hne : R ≠ P := by
    intro h
    have hw : width P = 1 := by
      rw [←h]
      exact width_unitSpan D i hneLast
    omega
  obtain ⟨Q,⟨hQ,hRQ⟩,_⟩ := existsUnique_kid_containing hRP hne
  refine ⟨Q,hQ,?_,?_⟩
  · exact hRQ.1.trans (le_of_eq (lo_unitSpan D i hneLast))
  · apply Fin.lt_def.mpr
    have hle := Fin.le_def.mp hRQ.2
    change i.val < (hi Q).val
    change (succCut i hneLast).val ≤ (hi Q).val at hle
    simp only [succCut] at hle
    omega

private theorem kids_cover_gap {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hP : 1 < width P) (hQ : Q ∈ kids P) (hR : R ∈ kids P) (hlo : lo Q < lo R)
    (hmid : ∀ S ∈ kids P, ¬(lo Q < lo S ∧ lo S < lo R)) : hi Q = lo R := by
  have hne : Q ≠ R := by intro h; subst R; exact (lt_irrefl _ hlo).elim
  have hle : hi Q ≤ lo R := by
    rcases kids_nonoverlap hQ hR (le_of_lt hlo) with h | h
    · exact h
    · exact (hne h).elim
  apply le_antisymm hle
  by_contra hn
  have hgap : hi Q < lo R := lt_of_not_ge hn
  have hQhi : hi Q < hi P := hgap.trans_le
    ((le_of_lt (lo_lt_hi R)).trans (mem_kids.mp hR).2.1.2)
  obtain ⟨S,hS,hl,hr⟩ := exists_kid_cover P hP (hi Q)
    ((mem_kids.mp hQ).2.1.1.trans (le_of_lt (lo_lt_hi Q))) hQhi
  have hloS : lo Q < lo S := by
    by_contra hnot
    have hle' : lo S ≤ lo Q := le_of_not_gt hnot
    rcases kids_nonoverlap hS hQ hle' with hsep | heq
    · have : hi Q < lo Q := hr.trans_le hsep
      exact (not_lt_of_ge (le_of_lt (lo_lt_hi Q))) this
    · subst S
      exact (lt_irrefl _ hr).elim
  have hSR : lo S < lo R := hl.trans_lt hgap
  exact hmid S hS ⟨hloS,hSR⟩

private theorem exists_kid_start {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) : ∃ Q ∈ kids P, lo Q = lo P := by
  obtain ⟨Q,hQ,hlo,hhi⟩ := exists_kid_cover P hP (lo P) le_rfl (lo_lt_hi P)
  exact ⟨Q,hQ,le_antisymm hlo ((mem_kids.mp hQ).2.1.1)⟩

private theorem kids_hi_last {n : ℕ} {D : PolygonDissection n} {P Q : Span D}
    (hP : 1 < width P) (hQ : Q ∈ kids P)
    (hmax : ∀ S ∈ kids P, lo S ≤ lo Q) : hi Q = hi P := by
  apply le_antisymm (mem_kids.mp hQ).2.1.2
  by_contra hn
  have hgap : hi Q < hi P := lt_of_not_ge hn
  obtain ⟨S,hS,hl,hr⟩ := exists_kid_cover P hP (hi Q)
    ((mem_kids.mp hQ).2.1.1.trans (le_of_lt (lo_lt_hi Q))) hgap
  have hloS : lo Q < lo S := by
    by_contra hnot
    have hle : lo S ≤ lo Q := le_of_not_gt hnot
    rcases kids_nonoverlap hS hQ hle with hsep | heq
    · have : hi Q < lo Q := hr.trans_le hsep
      exact (not_lt_of_ge (le_of_lt (lo_lt_hi Q))) this
    · subst S
      exact (lt_irrefl _ hr).elim
  exact (not_lt_of_ge (hmax S hS)) hloS

private theorem kids_adjacent {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hP : 1 < width P) (i : Fin (kids P).length) (j : Fin (kids P).length)
    (hj : j.val = i.val+1) :
    hi ((kids P).get i) = lo ((kids P).get j) := by
  apply kids_cover_gap hP (List.get_mem _ _) (List.get_mem _ _)
  · apply strictMono_lo_kids
    exact Fin.lt_def.mpr (by omega)
  · intro S hS
    rw [List.mem_iff_get] at hS
    obtain ⟨k,rfl⟩ := hS
    intro hmid
    have hik : i < k := (strictMono_lo_kids P).lt_iff_lt.mp hmid.1
    have hkj : k < j := (strictMono_lo_kids P).lt_iff_lt.mp hmid.2
    have hik' := Fin.lt_def.mp hik
    have hkj' := Fin.lt_def.mp hkj
    omega

private noncomputable def childBoundary {n : ℕ} {D : PolygonDissection n}
    (P : Span D) (j : Fin ((kids P).length+1)) : Fin (n+1) :=
  if h : j.val < (kids P).length then lo ((kids P).get ⟨j.val,h⟩) else hi P

private theorem childBoundary_castSucc {n : ℕ} {D : PolygonDissection n}
    (P : Span D) (j : Fin (kids P).length) :
    childBoundary P j.castSucc = lo ((kids P).get j) := by
  exact dite_eq_left j.isLt

private theorem childBoundary_succ_of_lt {n : ℕ} {D : PolygonDissection n}
    (P : Span D) (j : Fin (kids P).length) (h : j.val+1 < (kids P).length) :
    childBoundary P j.succ = lo ((kids P).get ⟨j.val+1,h⟩) := by
  exact dite_eq_left h

private theorem childBoundary_succ_of_ge {n : ℕ} {D : PolygonDissection n}
    (P : Span D) (j : Fin (kids P).length) (h : ¬j.val+1 < (kids P).length) :
    childBoundary P j.succ = hi P := by
  exact dite_eq_right h

/-- On a nonunit interval, the sorted children tile it from its left to its right endpoint. -/
theorem kids_chain {n : ℕ} {D : PolygonDissection n} (P : Span D) (hP : 1 < width P) :
    ∃ b : Fin ((kids P).length+1) → Fin (n+1),
      StrictMono b ∧ b 0 = lo P ∧ b (Fin.last (kids P).length) = hi P ∧
      ∀ j : Fin (kids P).length,
        ((kids P).get j).val = (b j.castSucc,b j.succ) := by
  classical
  obtain ⟨Q,hQ,hstart⟩ := exists_kid_start P hP
  have hlen : 0 < (kids P).length := List.length_pos_of_mem hQ
  let _ : NeZero (kids P).length := ⟨by omega⟩
  let b := childBoundary P
  have hb0 : b 0 = lo P := by
    have hb := childBoundary_castSucc P (0 : Fin (kids P).length)
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hQ
    have hle := (strictMono_lo_kids P).monotone (Fin.zero_le k)
    have hloQ : lo ((kids P).get (0 : Fin (kids P).length)) ≤ lo Q := by
      simpa only [hk] using hle
    have hlofirst : lo ((kids P).get (0 : Fin (kids P).length)) = lo P :=
      le_antisymm (hstart ▸ hloQ) (mem_kids.mp (List.get_mem _ _)).2.1.1
    have hfirst : (kids P).get (0 : Fin (kids P).length) = Q :=
      kids_eq_of_lo_eq (List.get_mem _ _) hQ (hlofirst.trans hstart.symm)
    have hb' : b 0 = lo ((kids P).get (0 : Fin (kids P).length)) := by
      simpa only [b,Fin.castSucc_zero] using hb
    rw [hb',hfirst,hstart]
  have hblast : b (Fin.last (kids P).length) = hi P := by
    change childBoundary P (Fin.last (kids P).length) = hi P
    exact dite_eq_right (by simp)
  have hstep : ∀ j : Fin (kids P).length,
      ((kids P).get j).val = (b j.castSucc,b j.succ) := by
    intro j
    apply Prod.ext (childBoundary_castSucc P j).symm
    change hi ((kids P).get j) = childBoundary P j.succ
    by_cases h : j.val+1 < (kids P).length
    · rw [childBoundary_succ_of_lt P j h]
      exact kids_adjacent P hP j ⟨j.val+1,h⟩ rfl
    · rw [childBoundary_succ_of_ge P j h]
      apply kids_hi_last hP (List.get_mem _ _)
      intro S hS
      rw [List.mem_iff_get] at hS
      obtain ⟨k,rfl⟩ := hS
      by_cases hkj : k = j
      · subst k
        exact le_rfl
      · have hlt : k < j := by
          apply Fin.lt_def.mpr
          have hk := k.isLt
          have hj : j.val+1 = (kids P).length := by omega
          have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
          omega
        exact (strictMono_lo_kids P hlt).le
  refine ⟨b,?_,hb0,hblast,hstep⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have hp := congrArg Prod.snd (hstep j)
  change hi ((kids P).get j) = b j.succ at hp
  rw [←hp]
  change childBoundary P j.castSucc < hi ((kids P).get j)
  rw [childBoundary_castSucc]
  exact lo_lt_hi _

private theorem boundary_span_cases {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hb : IsBoundary s(cutVertex (lo P),cutVertex (hi P))) :
    hi P = lo P+1 ∨ (lo P = 0 ∧ hi P = Fin.last n) := by
  obtain ⟨i,hi⟩ := hb
  rw [boundarySide,Sym2.eq_iff] at hi
  rcases hi with ⟨hleft,hright⟩ | ⟨hleft,hright⟩
  · apply Or.inl
    have h : cutVertex (hi P) = cutVertex (lo P)+1 := by
      simpa only [hleft] using hright
    apply add_right_cancel (b := (1 : Fin (n+1)))
    simpa only [cutVertex,add_assoc] using h
  · have h : cutVertex (lo P) = cutVertex (hi P)+1 := by
      rw [hleft,hright]
    have he : lo P = hi P+1 := by
      apply add_right_cancel (b := (1 : Fin (n+1)))
      simpa only [cutVertex,add_assoc] using h
    have hlast : hi P = Fin.last n := by
      by_contra hn
      have hv := congrArg Fin.val he
      change (lo P).val = (cutVertex (hi P)).val at hv
      rw [val_cutVertex_of_ne_last hn] at hv
      have hlt := Fin.lt_def.mp (lo_lt_hi P)
      omega
    exact Or.inr ⟨by rw [he,hlast]; simp,hlast⟩

private theorem width_eq_one_of_boundary {n : ℕ} {D : PolygonDissection n} (P : Span D)
    (hb : IsBoundary s(cutVertex (lo P),cutVertex (hi P)))
    (hne : ¬(lo P = 0 ∧ hi P = Fin.last n)) : width P = 1 := by
  rcases boundary_span_cases P hb with h | h
  · have hlast : lo P ≠ Fin.last n := by
      intro hl
      have : lo P < lo P+1 := h ▸ lo_lt_hi P
      rw [hl] at this
      simp at this
    unfold width
    rw [h]
    change (cutVertex (lo P)).val-(lo P).val = 1
    rw [val_cutVertex_of_ne_last hlast]
    omega
  · exact (hne h).elim

/-- The forward dart of an edge interval. -/
def fwd {n : ℕ} {D : PolygonDissection n} (P : Span D) : Dart n :=
  (cutVertex (lo P),cutVertex (hi P))

/-- The backward dart of an edge interval. -/
def back {n : ℕ} {D : PolygonDissection n} (P : Span D) : Dart n := (fwd P).swap

@[simp] private theorem back_top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    back (top hn D) = rootDart n := by
  have hlast : cutVertex (Fin.last n) = (0 : Fin (n+1)) := by simp [cutVertex]
  have hzero : cutVertex (0 : Fin (n+1)) = 1 := by
    apply Fin.ext
    simp [cutVertex,Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
  apply Prod.ext
  · exact hlast
  · exact hzero

/-- Forward interval darts are valid exactly away from the top interval. -/
theorem fwd_mem_darts {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D) :
    fwd P ∈ darts D ↔ P ≠ top hn D := by
  constructor
  · intro hd heq
    subst P
    have h := mem_darts.mp hd
    have hzero : cutVertex (0 : Fin (n+1)) = 1 := by
      apply Fin.ext
      simp [cutVertex,Nat.mod_eq_of_lt (show 1 < n+1 by omega)]
    have hlast : cutVertex (Fin.last n) = 0 := by simp [cutVertex]
    have hfwd : fwd (top hn D) = ((1 : Fin (n+1)),0) := Prod.ext hzero hlast
    rw [hfwd] at h
    rcases h with hdiag | ⟨i,hi⟩
    · apply (D.isDiagonal _ hdiag).2
      exact ⟨0,by simp [boundarySide]⟩
    · have h1 : i = 1 := (congrArg Prod.fst hi).symm
      have hz : i+1 = 0 := (congrArg Prod.snd hi).symm
      rw [h1] at hz
      have hv := congrArg Fin.val hz
      simp only [Fin.val_add,Fin.val_one',Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hv
      rw [Nat.mod_eq_of_lt (show 1+1 < n+1 by omega)] at hv
      omega
  · intro hne
    apply mem_darts.mpr
    rcases edge_span P with hb | hd
    · have hnot : ¬(lo P = 0 ∧ hi P = Fin.last n) := by
        intro h
        apply hne
        exact span_ext h.1 h.2
      have hw := width_eq_one_of_boundary P hb hnot
      rcases boundary_span_cases P hb with h | h
      · apply Or.inr
        refine ⟨cutVertex (lo P),?_⟩
        apply Prod.ext
        · rfl
        change cutVertex (hi P) = cutVertex (lo P)+1
        simp only [h,cutVertex,add_assoc]
      · exact (hnot h).elim
    · exact Or.inl hd

private theorem eq_add_one_of_width_eq_one {n : ℕ} {D : PolygonDissection n} {P : Span D}
    (hw : width P = 1) : hi P = lo P+1 := by
  have hlast : lo P ≠ Fin.last n := by
    intro h
    have hl := Fin.lt_def.mp (lo_lt_hi P)
    rw [h] at hl
    simp only [Fin.val_last] at hl
    have hile : (hi P).val ≤ n := Nat.le_of_lt_succ (hi P).isLt
    omega
  apply Fin.ext
  change (hi P).val = (cutVertex (lo P)).val
  rw [val_cutVertex_of_ne_last hlast]
  have hw' : (hi P).val-(lo P).val = 1 := hw
  have hlt := Fin.lt_def.mp (lo_lt_hi P)
  omega

/-- Backward interval darts are valid exactly for nonunit intervals. -/
theorem back_mem_darts {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D) :
    back P ∈ darts D ↔ 1 < width P := by
  by_cases htop : P = top hn D
  · subst P
    have hw : width (top hn D) = n := by simp [width,top,lo,hi]
    rw [back_top hn D, hw]
    have hd := rootDart_mem_darts D
    constructor
    · intro _
      omega
    · intro _
      exact hd
  · have htop' : ¬(lo P = 0 ∧ hi P = Fin.last n) := by
      intro h
      exact htop (span_ext h.1 h.2)
    rcases edge_span P with hb | hd
    · have hw : width P = 1 := width_eq_one_of_boundary P hb htop'
      have hback : back P ∉ darts D := by
        intro hdart
        rcases mem_darts.mp hdart with hdiag | ⟨i,hid⟩
        · apply (D.isDiagonal _ hdiag).2
          simpa [back,fwd,Sym2.eq_swap] using hb
        · have hnext := eq_add_one_of_width_eq_one hw
          have hpair1 : cutVertex (hi P) = i := congrArg Prod.fst hid
          have hpair2 : cutVertex (lo P) = i+1 := (congrArg Prod.snd hid)
          rw [hnext] at hpair1
          have hli : lo P = i := add_right_cancel (by simpa only [cutVertex] using hpair2)
          rw [←hli] at hpair1
          have htwo : (1+1 : Fin (n+1)) = 0 := by
            apply add_left_cancel (a := lo P)
            simpa only [add_assoc,add_zero,cutVertex] using hpair1
          have hv := congrArg Fin.val htwo
          simp only [Fin.val_add,Fin.val_one',Fin.val_zero] at hv
          rw [Nat.mod_eq_of_lt (show 1 < n+1 by omega)] at hv
          rw [Nat.mod_eq_of_lt (show 1+1 < n+1 by omega)] at hv
          omega
      constructor
      · exact (hback · |>.elim)
      · intro h
        omega
    · have hw : 1 < width P := by
        by_contra h
        have hw' : width P = 1 := by have := width_pos P; omega
        have hnext := eq_add_one_of_width_eq_one hw'
        apply (D.isDiagonal _ hd).2
        refine ⟨cutVertex (lo P),?_⟩
        change s(cutVertex (lo P),cutVertex (hi P)) =
          s(cutVertex (lo P),cutVertex (lo P)+1)
        rw [hnext]
        rfl
      constructor
      · intro _
        exact hw
      · intro _
        exact mem_darts.mpr (Or.inl (by simpa [back,fwd,Sym2.eq_swap] using hd))

/-- Rotating the cut coordinates is injective. -/
theorem cutVertex_injective (n : ℕ) :
    Function.Injective (cutVertex : Fin (n+1) → Fin (n+1)) :=
  fun _ _ h => add_right_cancel h

/-- Width of the interval representing the root side. -/
@[simp] theorem width_top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    width (top hn D) = n := by
  simp [width,top,lo,hi]

/-- All intervals are contained in the top interval. -/
theorem span_inside_top {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D) :
    inside P (top hn D) :=
  inside_top hn D P

/-- The pivot of the top interval is the root dart. -/
theorem back_top_eq_rootDart {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) :
    back (top hn D) = rootDart n :=
  back_top hn D

/-- Forward darts retain both endpoints of the interval. -/
theorem fwd_injective {n : ℕ} (D : PolygonDissection n) :
    Function.Injective (fwd : Span D → Dart n) := by
  intro P Q h
  exact span_ext (cutVertex_injective n (congrArg Prod.fst h))
    (cutVertex_injective n (congrArg Prod.snd h))

/-- Taking the opposite orientation also retains both endpoints. -/
theorem back_injective {n : ℕ} (D : PolygonDissection n) :
    Function.Injective (back : Span D → Dart n) := by
  intro P Q h
  apply fwd_injective D
  simpa [back] using congrArg Prod.swap h

/-- Forward and backward darts have opposite order in the cut coordinates. -/
theorem fwd_ne_back {n : ℕ} {D : PolygonDissection n} (P Q : Span D) :
    fwd P ≠ back Q := by
  intro h
  have h₁ : lo P = hi Q := cutVertex_injective n (congrArg Prod.fst h)
  have h₂ : hi P = lo Q := cutVertex_injective n (congrArg Prod.snd h)
  have hlt := lo_lt_hi P
  rw [h₁, h₂] at hlt
  exact (lt_asymm (lo_lt_hi Q)) hlt

/-- A unit interval gives the boundary dart from its left endpoint. -/
theorem fwd_of_width_eq_one {n : ℕ} {D : PolygonDissection n} {P : Span D}
    (h : width P = 1) : fwd P = (cutVertex (lo P), cutVertex (lo P) + 1) := by
  simp [fwd, eq_add_one_of_width_eq_one h, cutVertex, add_assoc]

/-- Every retained boundary side gives a unit interval. -/
theorem exists_unitSpan_of_ne_zero {n : ℕ} (D : PolygonDissection n) (i : Fin (n+1))
    (hi : i ≠ 0) : ∃ P : Span D, width P = 1 ∧ cutVertex (lo P) = i := by
  have heq : cutVertex (i-1) = i := sub_add_cancel i 1
  have hlast : i-1 ≠ Fin.last n := by
    intro h
    rw [h] at heq
    exact hi (by simpa [cutVertex] using heq.symm)
  exact ⟨unitSpan D _ hlast, width_unitSpan D _ _, heq⟩

/-- A span represents a diagonal exactly when it is nonunit and nontop. -/
theorem span_diagonal_iff {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) (P : Span D) :
    s((fwd P).1,(fwd P).2) ∈ D.diagonals ↔ 1 < width P ∧ P ≠ top hn D := by
  constructor
  · intro h
    exact ⟨(back_mem_darts hn D P).mp (mem_darts.mpr (Or.inl (by
      simpa [back, Sym2.eq_swap] using h))),
      (fwd_mem_darts hn D P).mp (mem_darts.mpr (Or.inl h))⟩
  · rintro ⟨hw, ht⟩
    rcases edge_span P with hb | hd
    · have hu := width_eq_one_of_boundary P hb (fun h => ht (span_ext h.1 h.2))
      omega
    · exact hd

/-- The sorted list of maximal proper intervals contains each span at most once. -/
theorem nodup_kids {n : ℕ} {D : PolygonDissection n} (P : Span D) : (kids P).Nodup :=
  kids_nodup P

/-- Unit spans have no children. -/
theorem kids_eq_nil_of_width_eq_one {n : ℕ} {D : PolygonDissection n} {P : Span D}
    (hP : width P = 1) : kids P = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro Q hQ
  have hlt := kid_width_lt hQ
  have hpos := width_pos Q
  omega

/-- Child spans are sorted by left endpoint. -/
theorem kids_pairwise_left_le {n : ℕ} {D : PolygonDissection n} (P : Span D) :
    (kids P).Pairwise (fun Q R => lo Q ≤ lo R) :=
  pairwise_lo_kids P

/-- The maximal children over a span have distinct left endpoints. -/
theorem child_eq_of_left_eq {n : ℕ} {D : PolygonDissection n} {P Q R : Span D}
    (hQ : Q ∈ kids P) (hR : R ∈ kids P) (hlo : lo Q = lo R) : Q = R :=
  kids_eq_of_lo_eq hQ hR hlo

end BGW.Combinatorics.Dissection.Internal
