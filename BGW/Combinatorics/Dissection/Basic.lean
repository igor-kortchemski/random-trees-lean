/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.List.Count
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym
public import Mathlib.Order.WellFounded
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Polygon dissections and interior faces

A dissection is encoded by its noncrossing genuine diagonals. Vertices are labelled
counterclockwise from `0`. Diagonal darts have both orientations; boundary darts have only their
interior orientation. The next dart reverses the incoming dart and selects the first remaining
edge in clockwise order. Faces are finite next-dart orbits and face degree is dart count.

For `2 ≤ n`, `rootSide` is `0 → 1`, the side in [CurienKortchemski2014NonCrossing] from `1` to
`exp(2πi/(n+1))`. The totalized
`nextVertex` falls back to the incoming source `u` if no other edge is available. Consequently
`faceOf` from an invalid start is only the bounded list orbit and is not asserted to be a
geometric face. At `n = 0` the unique dart is fixed and the formal face degree is `1`; at `n = 1`
the successor swaps the two valid darts and the formal root-face degree is `2`. The root orbit is
always the orbit of `rootDart`; the dual-tree interface is restricted to genuine sizes `2 ≤ n`.
-/

@[expose] public section

namespace BGW.Combinatorics

/-- Four labels occur in strict linear order, the shared noncrossing quadruple form. -/
def StrictlyAlternating {n : ℕ} (a b c d : Fin n) : Prop :=
  a < b ∧ b < c ∧ c < d

/-- The partition predicate is exactly the shared alternating-quadruple form. -/
theorem isNonCrossing_iff_strictlyAlternating {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsNonCrossing P ↔ ∀ B ∈ P.parts, ∀ C ∈ P.parts, ∀ a b c d : Fin n,
      StrictlyAlternating a b c d → a ∈ B → c ∈ B → b ∈ C → d ∈ C → B = C := by
  simp only [IsNonCrossing, StrictlyAlternating]
  aesop

end BGW.Combinatorics

namespace BGW.Combinatorics.Dissection

open scoped Fin.NatCast

/-- A side of the polygon, indexed by its counterclockwise initial vertex. -/
def boundarySide {n : ℕ} (i : Fin (n+1)) : Sym2 (Fin (n+1)) :=
  s(i, i+1)

/-- Boundary sides include the closing side `last → 0`. -/
def IsBoundary {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop :=
  ∃ i, e = boundarySide i

/-- A diagonal is nondegenerate and is not a boundary edge. -/
def IsDiagonal {n : ℕ} (e : Sym2 (Fin (n+1))) : Prop :=
  ¬e.IsDiag ∧ ¬IsBoundary e

/-- `b` lies strictly between `a` and `c` in counterclockwise order. -/
def CyclicBetween {n : ℕ} (a b c : Fin (n+1)) : Prop :=
  0 < (b-a).val ∧ (b-a).val < (c-a).val

/-- Two chords cross when their endpoints strictly alternate on the boundary. -/
def Cross {n : ℕ} (e f : Sym2 (Fin (n+1))) : Prop :=
  ∃ a b c d : Fin (n+1), e = s(a,c) ∧ f = s(b,d) ∧
    CyclicBetween a b c ∧ CyclicBetween c d a

/-- Cyclic crossing of unordered chords has the linear alternating-quadruple form. -/
theorem cross_iff_strictlyAlternating {n : ℕ} {e f : Sym2 (Fin (n+1))} :
    Cross e f ↔ ∃ a b c d : Fin (n+1), StrictlyAlternating a b c d ∧
      ((e = s(a,c) ∧ f = s(b,d)) ∨ (e = s(b,d) ∧ f = s(a,c))) := by
  constructor
  · rintro ⟨a, b, c, d, rfl, rfl, hb, hd⟩
    have h :
        (a < b ∧ b < c ∧ c < d) ∨ (b < c ∧ c < d ∧ d < a) ∨
        (c < d ∧ d < a ∧ a < b) ∨ (d < a ∧ a < b ∧ b < c) := by
      simp only [CyclicBetween] at hb hd
      fin_omega
    rcases h with h | h | h | h
    · exact ⟨a, b, c, d, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, c, d, a, h, Or.inr ⟨Sym2.eq_swap, rfl⟩⟩
    · exact ⟨c, d, a, b, h, Or.inl ⟨Sym2.eq_swap, Sym2.eq_swap⟩⟩
    · exact ⟨d, a, b, c, h, Or.inr ⟨rfl, Sym2.eq_swap⟩⟩
  · rintro ⟨a, b, c, d, h, hef⟩
    obtain ⟨hab, hbc, hcd⟩ := h
    rcases hef with hef | hef
    · exact ⟨a, b, c, d, hef.1, hef.2,
        by simp only [CyclicBetween]; fin_omega,
        by simp only [CyclicBetween]; fin_omega⟩
    · exact ⟨d, a, b, c, hef.1.trans Sym2.eq_swap, hef.2,
        by simp only [CyclicBetween]; fin_omega,
        by simp only [CyclicBetween]; fin_omega⟩

/-- A polygon dissection is a noncrossing set of genuine diagonals. -/
@[ext] structure PolygonDissection (n : ℕ) where
  /-- The selected genuine diagonals, as unordered pairs of boundary vertices. -/
  diagonals : Finset (Sym2 (Fin (n+1)))
  isDiagonal : ∀ e ∈ diagonals, IsDiagonal e
  noncrossing : ∀ e ∈ diagonals, ∀ f ∈ diagonals, ¬Cross e f

/-- The finite type of dissections of a fixed finite polygon. -/
noncomputable instance PolygonDissection.instFintype (n : ℕ) : Fintype (PolygonDissection n) :=
  Fintype.ofInjective PolygonDissection.diagonals fun _ _ h => PolygonDissection.ext h

/-- A chord does not cross itself. -/
@[simp] theorem cross_irrefl {n : ℕ} (e : Sym2 (Fin (n+1))) : ¬Cross e e := by
  rw [cross_iff_strictlyAlternating]
  rintro ⟨a, b, c, d, h, he⟩
  have heq : s(a,c) = s(b,d) := by
    rcases he with he | he
    · exact he.1.symm.trans he.2
    · exact he.2.symm.trans he.1
  rw [Sym2.eq_iff] at heq
  obtain ⟨hab, hbc, hcd⟩ := h
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Crossing is symmetric; this is not a simp lemma. -/
theorem cross_comm {n : ℕ} {e f : Sym2 (Fin (n+1))} : Cross e f ↔ Cross f e := by
  rw [cross_iff_strictlyAlternating, cross_iff_strictlyAlternating]
  constructor <;> rintro ⟨a, b, c, d, h, he⟩
  · rcases he with he | he
    · exact ⟨a, b, c, d, h, Or.inr ⟨he.2, he.1⟩⟩
    · exact ⟨a, b, c, d, h, Or.inl ⟨he.2, he.1⟩⟩
  · rcases he with he | he
    · exact ⟨a, b, c, d, h, Or.inr ⟨he.2, he.1⟩⟩
    · exact ⟨a, b, c, d, h, Or.inl ⟨he.2, he.1⟩⟩

/-- The dissection with no diagonals. -/
def PolygonDissection.empty (n : ℕ) : PolygonDissection n where
  diagonals := ∅
  isDiagonal := by simp
  noncrossing := by simp

/-- The dissection containing exactly one proved diagonal. -/
def PolygonDissection.singleton {n : ℕ} (e : Sym2 (Fin (n+1))) (he : IsDiagonal e) :
    PolygonDissection n where
  diagonals := {e}
  isDiagonal := by simpa using he
  noncrossing := by
    intro f hf g hg
    rw [Finset.mem_singleton] at hf hg
    subst f
    subst g
    exact cross_irrefl e

/-- Projection equation for the empty dissection's diagonal finset. -/
@[simp] theorem diagonals_empty (n : ℕ) : (PolygonDissection.empty n).diagonals = ∅ := rfl

/-- Membership in a singleton dissection. -/
@[simp] theorem mem_diagonals_singleton {n : ℕ} {e f : Sym2 (Fin (n+1))}
    {he : IsDiagonal e} : f ∈ (PolygonDissection.singleton e he).diagonals ↔ f = e := by
  exact Finset.mem_singleton

/-- An undirected edge is either a side or a selected diagonal. -/
def IsEdge {n : ℕ} (D : PolygonDissection n) (e : Sym2 (Fin (n+1))) : Prop :=
  IsBoundary e ∨ e ∈ D.diagonals

/-- A dart is an ordered pair of polygon vertices. -/
abbrev Dart (n : ℕ) := Fin (n+1) × Fin (n+1)

/-- A valid dart is either orientation of a diagonal, or an interior boundary dart. -/
def IsDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Prop :=
  s(d.1,d.2) ∈ D.diagonals ∨ ∃ i, d = (i,i+1)

/-- The finite set of valid darts. -/
noncomputable def darts {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) := by
  classical
  exact Finset.univ.filter (IsDart D)

/-- Membership in `darts` unfolds to the valid-dart predicate. -/
@[simp] theorem mem_darts {n : ℕ} {D : PolygonDissection n} {d : Dart n} :
    d ∈ darts D ↔ IsDart D d := by
  classical
  simp [darts]

/-- The next vertex after `u` around `v`, excluding the reversed edge when another edge exists.
If no eligible vertex exists, the totalized definition returns `u`. -/
noncomputable def nextVertex {n : ℕ} (D : PolygonDissection n) (v u : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if h : {w | w ≠ u ∧ IsEdge D s(v,w)}.Nonempty then
    Function.argminOn (fun w : Fin (n+1) => (u-w).val) _ h
  else u

/-- On a valid dart in a genuine polygon, an eligible successor vertex exists. -/
private theorem nonempty_nextVertex_aux {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) (d : Dart n) :
    {w | w ≠ d.1 ∧ IsEdge D s(d.2,w)}.Nonempty := by
  by_cases h : d.2 + 1 = d.1
  · refine ⟨d.2 - 1, ?_, Or.inl ⟨d.2 - 1, ?_⟩⟩
    · rw [← h]
      intro heq
      have he : (-1 : Fin (n+1)) = 1 := by
        have hh := congrArg (fun x => x - d.2) heq
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hh
      have hv := congrArg Fin.val he
      rw [Fin.coe_neg_one, Fin.val_one'] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [boundarySide, sub_add_cancel]
      exact Sym2.eq_swap
  · exact ⟨d.2 + 1, h, Or.inl ⟨d.2, rfl⟩⟩

/-- On a valid dart in a genuine polygon, an eligible successor vertex exists.
Dart validity records the intended domain; geometric nonemptiness does not use it. -/
@[nolint unusedArguments] theorem nonempty_nextVertex {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) {d : Dart n}
    (_hd : d ∈ darts D) : {w | w ≠ d.1 ∧ IsEdge D s(d.2,w)}.Nonempty := by
  exact nonempty_nextVertex_aux hn D d

/-- The selected successor spans an edge with the target of the incoming dart. -/
theorem isEdge_nextVertex {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) {d : Dart n}
    (hd : d ∈ darts D) : IsEdge D s(d.2,nextVertex D d.2 d.1) := by
  classical
  rw [nextVertex, dite_eq_left (nonempty_nextVertex hn D hd)]
  exact (Function.argminOn_mem
    (fun w : Fin (n+1) => (d.1-w).val)
    {w | w ≠ d.1 ∧ IsEdge D s(d.2,w)} (nonempty_nextVertex hn D hd)).2

/-- The selected successor differs from the source of the incoming dart. -/
theorem nextVertex_ne {n : ℕ} (hn : 2 ≤ n) (D : PolygonDissection n) {d : Dart n}
    (hd : d ∈ darts D) : nextVertex D d.2 d.1 ≠ d.1 := by
  classical
  rw [nextVertex, dite_eq_left (nonempty_nextVertex hn D hd)]
  exact (Function.argminOn_mem
    (fun w : Fin (n+1) => (d.1-w).val)
    {w | w ≠ d.1 ∧ IsEdge D s(d.2,w)} (nonempty_nextVertex hn D hd)).1

/-- The selected successor minimizes the clockwise modular offset among eligible vertices. -/
theorem nextVertex_le {n : ℕ} (D : PolygonDissection n) {u v w : Fin (n+1)}
    (hwu : w ≠ u) (hw : IsEdge D s(v,w)) :
    (u-nextVertex D v u).val ≤ (u-w).val := by
  classical
  rw [nextVertex]
  split_ifs with h
  · exact Function.argminOn_le (fun w : Fin (n+1) => (u-w).val)
      {w | w ≠ u ∧ IsEdge D s(v,w)} (show w ≠ u ∧ IsEdge D s(v,w) from ⟨hwu, hw⟩)
  · simp

/-- No other eligible vertex has an offset at most the selected minimum. -/
theorem eq_nextVertex_of_le {n : ℕ} (D : PolygonDissection n) {u v w : Fin (n+1)}
    (hwu : w ≠ u) (hw : IsEdge D s(v,w))
    (hle : (u-w).val ≤ (u-nextVertex D v u).val) : w = nextVertex D v u := by
  classical
  rw [nextVertex] at hle ⊢
  split_ifs with h
  · have hm := Function.argminOn_mem
      (fun w : Fin (n+1) => (u-w).val) {w | w ≠ u ∧ IsEdge D s(v,w)} h
    simp only [dite_eq_left h] at hle
    have heq : (u-w).val =
        (u-Function.argminOn (fun w : Fin (n+1) => (u-w).val) _ h).val :=
      le_antisymm hle (Function.argminOn_le
        (fun w : Fin (n+1) => (u-w).val) {w | w ≠ u ∧ IsEdge D s(v,w)}
          (show w ≠ u ∧ IsEdge D s(v,w) from ⟨hwu, hw⟩))
    exact sub_right_injective (Fin.ext heq)
  · simp only [dite_eq_right h] at hle
    have hle' : (u-w).val ≤ 0 := by simpa using hle
    have hval : (u-w).val = 0 := Nat.eq_zero_of_le_zero hle'
    exfalso
    apply hwu
    have hu : u = w := sub_eq_zero.mp (Fin.ext hval)
    exact hu.symm

/-- The face successor reverses the dart, then takes the next edge at its target. -/
noncomputable def nextDart {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Dart n :=
  (d.2, nextVertex D d.2 d.1)

private theorem val_sub_eq_ite {n : ℕ} (a b : Fin (n+1)) :
    (a-b).val = if b ≤ a then a.val - b.val else n+1+a.val-b.val := by
  split_ifs with h
  · exact Fin.sub_val_of_le h
  · rw [Fin.val_sub, Nat.mod_eq_of_lt] <;> omega

private theorem isEdge_dart {n : ℕ} {D : PolygonDissection n} {d : Dart n}
    (hd : d ∈ darts D) : IsEdge D s(d.1,d.2) := by
  rcases mem_darts.mp hd with h | ⟨i, hi⟩
  · exact Or.inr h
  · exact Or.inl ⟨i, congrArg (fun d : Dart n => s(d.1,d.2)) hi⟩

private theorem diagonals_eq_empty_zero (D : PolygonDissection 0) : D.diagonals = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hdiag := D.isDiagonal e he
  revert hdiag
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  have hab : a = b := by apply Fin.ext; omega
  exact hdiag.1 (Sym2.mk_isDiag_iff.mpr hab)

private theorem diagonals_eq_empty_one (D : PolygonDissection 1) : D.diagonals = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hdiag := D.isDiagonal e he
  revert hdiag
  refine Sym2.inductionOn e (fun a b => ?_)
  intro hdiag
  fin_cases a <;> fin_cases b <;>
    simp_all [IsDiagonal, IsBoundary, boundarySide]

private theorem nextDart_zero (D : PolygonDissection 0) (d : Dart 0) :
    nextDart D d = d := by
  have hd : d = (0,0) := by
    apply Prod.ext <;> apply Fin.ext <;> omega
  subst d
  simp only [nextDart]
  congr
  apply Fin.ext
  omega

private theorem nextDart_one (D : PolygonDissection 1) {d : Dart 1}
    (hd : d ∈ darts D) : nextDart D d = d.swap := by
  have hempty := diagonals_eq_empty_one D
  have hd' := mem_darts.mp hd
  unfold IsDart at hd'
  simp only [hempty, Finset.notMem_empty, false_or] at hd'
  have hp : d = (0,1) ∨ d = (1,0) := by
    rcases hd' with ⟨i, hi⟩
    fin_cases i <;> simp_all
  rcases hp with rfl | rfl
  · rw [nextDart, nextVertex]
    have hnone : ¬{w : Fin 2 | w ≠ 0 ∧ IsEdge D s(1,w)}.Nonempty := by
      rintro ⟨w, hw, he⟩
      fin_cases w
      · exact hw rfl
      · rcases he with ⟨i, hi⟩ | he
        · fin_cases i <;> simp [boundarySide] at hi
        · rw [hempty] at he
          simp at he
    rw [dite_eq_right hnone]
    rfl
  · rw [nextDart, nextVertex]
    have hnone : ¬{w : Fin 2 | w ≠ 1 ∧ IsEdge D s(0,w)}.Nonempty := by
      rintro ⟨w, hw, he⟩
      fin_cases w
      · rcases he with ⟨i, hi⟩ | he
        · fin_cases i <;> simp [boundarySide] at hi
        · rw [hempty] at he
          simp at he
      · exact hw rfl
    rw [dite_eq_right hnone]
    rfl

/-- The successor of a valid dart is valid, including the totalized small sizes. -/
theorem isDart_nextDart {n : ℕ} {D : PolygonDissection n} {d : Dart n}
    (hd : d ∈ darts D) : nextDart D d ∈ darts D := by
  by_cases hn : 2 ≤ n
  · have he := isEdge_nextVertex hn D hd
    rw [mem_darts, nextDart]
    rcases he with he | he
    · obtain ⟨i, hi⟩ := he
      rw [boundarySide, Sym2.eq_iff] at hi
      rcases hi with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exact Or.inr ⟨i, Prod.ext hv hw⟩
      · exfalso
        have hne : nextVertex D d.2 d.1 ≠ d.1 := nextVertex_ne hn D hd
        have hne' : d.2 + 1 ≠ d.1 := by
          intro heq
          have hd' := mem_darts.mp hd
          rcases hd' with hdiag | ⟨j, hj⟩
          · apply (D.isDiagonal _ hdiag).2
            refine ⟨d.2, ?_⟩
            rw [boundarySide, ← heq]
            exact Sym2.eq_swap
          · rw [hj] at heq
            change j + 1 + 1 = j at heq
            have he : (1 + 1 : Fin (n+1)) = 0 := by
              calc
                1 + 1 = j + 1 + 1 - j := by
                  rw [sub_eq_add_neg]
                  calc
                    1 + 1 = j + -j + (1 + 1) := by rw [add_neg_cancel, zero_add]
                    _ = j + 1 + 1 + -j := by ac_rfl
                _ = j - j := by rw [heq]
                _ = 0 := sub_self j
            have hv := congrArg Fin.val he
            have hmod : 1 % (n+1) = 1 := Nat.mod_eq_of_lt (by omega)
            simp only [Fin.val_add, Fin.val_one', Fin.val_zero, hmod] at hv
            rw [Nat.mod_eq_of_lt (by omega)] at hv
            omega
        have hle := nextVertex_le D hne' (Or.inl ⟨d.2, rfl⟩ :
          IsEdge D s(d.2,d.2+1))
        have horig : d.1 ≠ d.2 := by
          intro heq
          have hd' := mem_darts.mp hd
          rcases hd' with hdiag | ⟨j, hj⟩
          · apply (D.isDiagonal _ hdiag).1
            exact Sym2.mk_isDiag_iff.mpr heq
          · rw [hj] at heq
            change j = j + 1 at heq
            have he0 : (0 : Fin (n+1)) = 1 := by
              calc
                0 = j - j := (sub_self j).symm
                _ = (j + 1) - j := congrArg (fun x : Fin (n+1) => x - j) heq
                _ = 1 := by simp
            have hvj := congrArg Fin.val he0
            simp only [Fin.val_zero, Fin.val_one'] at hvj
            rw [Nat.mod_eq_of_lt (by omega)] at hvj
            omega
        subst i
        simp only [val_sub_eq_ite] at hle
        have hneval : d.1.val ≠ (nextVertex D d.2 d.1).val := by
          exact fun h => hne (Fin.ext h.symm)
        have horigval : d.1.val ≠ d.2.val := fun h => horig (Fin.ext h)
        by_cases hwlast : nextVertex D d.2 d.1 = Fin.last n
        · have hv0 : d.2 = 0 := by rw [hwlast] at hv; simpa using hv
          have hc1 : d.2 + 1 = 1 := by simp [hv0]
          have hvval : d.2.val = 0 := by rw [hv0, Fin.val_zero]
          have hcval : (d.2 + 1).val = 1 := by
            rw [hc1, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          rw [hwlast, Fin.val_last] at hle hneval
          rw [hc1] at hle
          have hu0 : d.1 ≠ 0 := by
            intro hu
            apply horig
            rw [hu, hv0]
          have hulast : ¬Fin.last n ≤ d.1 := by
            intro hu
            apply hne
            rw [hwlast]
            exact le_antisymm hu (Fin.le_last _)
          simp only [ite_eq_right hulast,
            ite_eq_left (Fin.one_le_of_ne_zero hu0)] at hle
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hle
          omega
        · have hvval : d.2.val = (nextVertex D d.2 d.1).val + 1 :=
            (congrArg Fin.val hv).trans
              (Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hwlast))
          by_cases hw1last : d.2 = Fin.last n
          · have hc0 : d.2 + 1 = 0 := by rw [hw1last]; exact Fin.last_add_one n
            have hcval : (d.2 + 1).val = 0 := by rw [hc0, Fin.val_zero]
            have hvlastval : d.2.val = n := by rw [hw1last, Fin.val_last]
            rw [hvlastval] at hvval horigval
            rw [hcval] at hle
            split_ifs at hle <;> omega
          · have hcval : (d.2 + 1).val = d.2.val + 1 :=
              Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hw1last)
            rw [hcval] at hle
            split_ifs at hle <;> omega
    · exact Or.inl he
  · have hn' : n ≤ 1 := by omega
    interval_cases n
    · rw [nextDart_zero]
      exact hd
    · rw [nextDart_one D hd, mem_darts]
      have hd' := mem_darts.mp hd
      unfold IsDart at hd' ⊢
      simp only [diagonals_eq_empty_one D, Finset.notMem_empty, false_or] at hd' ⊢
      rcases hd' with ⟨i, hi⟩
      fin_cases i <;> simp_all

/-- Every iterate of a valid dart remains valid. -/
theorem isDart_iterate_nextDart {n : ℕ} {D : PolygonDissection n} {d : Dart n}
    (hd : d ∈ darts D) (k : ℕ) : (nextDart D)^[k] d ∈ darts D := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply] using hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact isDart_nextDart ih

/-- Face successor is injective on valid darts. -/
theorem injectiveOn_nextDart {n : ℕ} (D : PolygonDissection n) :
    Set.InjOn (nextDart D) (darts D) := by
  intro d hd e he hde
  by_cases hn : 2 ≤ n
  · by_cases hde1 : d.1 = e.1
    · have h1 : d.2 = e.2 := congrArg Prod.fst hde
      exact Prod.ext hde1 h1
    · have h1 : d.2 = e.2 := congrArg Prod.fst hde
      have h2 := congrArg Prod.snd hde
      simp only [nextDart] at h2
      have hc : nextVertex D d.2 d.1 = nextVertex D d.2 e.1 := by
        simpa only [h1] using h2
      have hnD : nextVertex D d.2 d.1 ≠ d.1 := nextVertex_ne hn D hd
      have hnE : nextVertex D d.2 e.1 ≠ e.1 := by
        simpa only [h1] using nextVertex_ne hn D he
      have hrevD : IsEdge D s(d.2,d.1) := by
        have h := isEdge_dart hd
        rwa [Sym2.eq_swap]
      have hrevE : IsEdge D s(d.2,e.1) := by
        have h := isEdge_dart he
        rw [h1]
        rwa [Sym2.eq_swap]
      have hleD := nextVertex_le D (u := d.1) (v := d.2) (w := e.1)
        (Ne.symm hde1) hrevE
      have hleE := nextVertex_le D (u := e.1) (v := d.2) (w := d.1) hde1 hrevD
      rw [← hc] at hleE
      simp only [val_sub_eq_ite] at hleD hleE
      have hneval : d.1.val ≠ e.1.val := fun h => hde1 (Fin.ext h)
      have hnDval : d.1.val ≠ (nextVertex D d.2 d.1).val := by
        exact fun h => hnD (Fin.ext h.symm)
      have hnEval : e.1.val ≠ (nextVertex D d.2 d.1).val := by
        rw [hc]
        exact fun h => hnE (Fin.ext h.symm)
      split_ifs at hleD hleE <;> exfalso <;> omega
  · have hn' : n ≤ 1 := by omega
    interval_cases n
    · rw [nextDart_zero, nextDart_zero] at hde
      exact hde
    · rw [nextDart_one D hd, nextDart_one D he] at hde
      exact Prod.swap_injective hde

/-- The bounded next-dart orbit from a possibly invalid start. From an invalid start this is
only the totalized list orbit, with no claim that its elements are geometrically valid. -/
noncomputable def faceOf {n : ℕ} (D : PolygonDissection n) (d : Dart n) : Finset (Dart n) :=
  (List.iterate (nextDart D) d (Fintype.card (Dart n))).toFinset

/-- All faces, with duplicate orbit representations identified. -/
noncomputable def faces {n : ℕ} (D : PolygonDissection n) : Finset (Finset (Dart n)) :=
  (darts D).image (faceOf D)

/-- A face is nonempty. -/
theorem nonempty_of_mem_faces {n : ℕ} {D : PolygonDissection n} {F : Finset (Dart n)}
    (hF : F ∈ faces D) : F.Nonempty := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hF
  refine ⟨d, List.mem_toFinset.mpr (List.mem_iterate.mpr ⟨0, Fintype.card_pos, rfl⟩)⟩

/-- Membership in the collection of faces. -/
theorem mem_faces {n : ℕ} {D : PolygonDissection n} {F : Finset (Dart n)} :
    F ∈ faces D ↔ ∃ d ∈ darts D, faceOf D d = F := by
  simp [faces]

/-- Bounded membership in the totalized orbit. -/
theorem mem_faceOf_iff {n : ℕ} {D : PolygonDissection n} {d e : Dart n} :
    e ∈ faceOf D d ↔ ∃ k < Fintype.card (Dart n), (nextDart D)^[k] d = e := by
  simp only [faceOf, List.mem_toFinset, List.mem_iterate]
  constructor <;> rintro ⟨k, hk, hke⟩ <;> exact ⟨k, hk, hke.symm⟩

private noncomputable def nextValid {n : ℕ} (D : PolygonDissection n) : darts D → darts D :=
  fun d => ⟨nextDart D d, isDart_nextDart d.property⟩

private theorem nextValid_injective {n : ℕ} (D : PolygonDissection n) :
    Function.Injective (nextValid D) := by
  intro d e h
  apply Subtype.ext
  exact injectiveOn_nextDart D d.property e.property (congrArg Subtype.val h)

private theorem val_iterate_nextValid {n : ℕ} (D : PolygonDissection n)
    (d : darts D) (k : ℕ) : ((nextValid D)^[k] d : darts D).1 = (nextDart D)^[k] d.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', nextValid, ih]

/-- From a valid start, face membership has an unbounded forward-iteration characterization. -/
theorem mem_faceOf_iff_unbounded {n : ℕ} {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) : e ∈ faceOf D d ↔ ∃ k : ℕ, (nextDart D)^[k] d = e := by
  constructor
  · rw [mem_faceOf_iff]
    exact fun ⟨k, _, hk⟩ => ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    let d' : darts D := ⟨d, hd⟩
    have hp := (nextValid_injective D).mem_periodicPts d'
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hp
    have hle : Function.minimalPeriod (nextValid D) d' ≤ Fintype.card (Dart n) :=
      (Function.minimalPeriod_le_card.trans (by
        classical
        rw [Fintype.card_coe]
        exact Finset.card_le_univ (darts D)))
    rw [mem_faceOf_iff]
    refine ⟨k % Function.minimalPeriod (nextValid D) d',
      (Nat.mod_lt _ hpos).trans_le hle, ?_⟩
    have hi := Function.iterate_mod_minimalPeriod_eq (f := nextValid D)
      (x := d') (n := k)
    have hval := congrArg Subtype.val hi
    simpa only [val_iterate_nextValid] using hval

/-- Every dart in the orbit of a valid start is valid. -/
theorem mem_darts_of_mem_faceOf {n : ℕ} {D : PolygonDissection n} {d e : Dart n}
    (hd : d ∈ darts D) (he : e ∈ faceOf D d) : e ∈ darts D := by
  obtain ⟨k, rfl⟩ := (mem_faceOf_iff_unbounded hd).mp he
  exact isDart_iterate_nextDart hd k

/-- Face degree counts the oriented sides traversed around the face. -/
def faceDegree {n : ℕ} (F : Finset (Dart n)) : ℕ := F.card

/-- The rooting dart of [CurienKortchemski2014NonCrossing] `0 → 1`. -/
def rootDart (n : ℕ) : Dart n := (0,1)

/-- The removed exterior side in [CurienKortchemski2014NonCrossing]. -/
def rootSide (n : ℕ) : Sym2 (Fin (n+1)) := s(0,1)

/-- The root dart is valid for every size by the totalized boundary-dart convention. -/
theorem rootDart_mem_darts {n : ℕ} (D : PolygonDissection n) : rootDart n ∈ darts D := by
  exact mem_darts.mpr (Or.inr ⟨0, by simp [rootDart]⟩)

/-- The interior root face of [CurienKortchemski2014NonCrossing]: the totalized next-dart orbit of
`rootDart`. -/
noncomputable def rootFace {n : ℕ} (D : PolygonDissection n) : Finset (Dart n) :=
  faceOf D (rootDart n)

/-- The totalized root orbit belongs to the finite face collection at every size. -/
theorem rootFace_mem_faces {n : ℕ} {D : PolygonDissection n} : rootFace D ∈ faces D := by
  exact Finset.mem_image.mpr ⟨rootDart n, rootDart_mem_darts D, rfl⟩

private theorem nextDart_empty {n : ℕ} (hn : 2 ≤ n) {d : Dart n}
    (hd : d ∈ darts (PolygonDissection.empty n)) :
    nextDart (PolygonDissection.empty n) d = (d.2,d.2+1) := by
  have hd' := mem_darts.mp hd
  simp only [IsDart, PolygonDissection.empty, Finset.notMem_empty, false_or] at hd'
  obtain ⟨j, rfl⟩ := hd'
  have he := isEdge_nextVertex hn (PolygonDissection.empty n) hd
  have hne := nextVertex_ne hn (PolygonDissection.empty n) hd
  have hb : IsBoundary s((j,j+1).2,nextVertex (PolygonDissection.empty n)
      (j,j+1).2 (j,j+1).1) := by
    rcases he with hb | hb
    · exact hb
    · simp at hb
  obtain ⟨i, hi⟩ := hb
  rw [boundarySide, Sym2.eq_iff] at hi
  simp only [nextDart]
  rcases hi with ⟨hv, hw⟩ | ⟨hv, hw⟩
  · apply congrArg (fun x : Fin (n+1) => (j+1,x))
    exact hw.trans (congrArg (· + 1) hv.symm)
  · exfalso
    apply hne
    have hji : j = i := add_right_cancel hv
    exact hw.trans hji.symm

private theorem iterate_nextDart_empty {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+1)) (k : ℕ) :
    (nextDart (PolygonDissection.empty n))^[k] (i,i+1) =
      (i+(k : Fin (n+1)),i+1+(k : Fin (n+1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [show i+1+(k : Fin (n+1)) = (i+(k : Fin (n+1)))+1 by abel]
    rw [nextDart_empty hn (mem_darts.mpr
      (Or.inr ⟨i+(k : Fin (n+1)), rfl⟩))]
    apply Prod.ext <;> simp only [Nat.cast_succ] <;> abel

private theorem add_card_sub_self_eq_zero {n : ℕ} (i : Fin (n+1)) :
    i + ((n+1-i.val : ℕ) : Fin (n+1)) = 0 := by
  apply Fin.ext
  have hadd : (i + ((n+1-i.val : ℕ) : Fin (n+1))).val =
      (i.val + (n+1-i.val)) % (n+1) := by
    rw [Fin.val_add]
    simp
  have hsum : i.val + (n+1-i.val) = n+1 := by omega
  rw [hadd, hsum, Nat.mod_self, Fin.val_zero]

private theorem natCast_val_self {n : ℕ} (i : Fin (n+1)) :
    (i.val : Fin (n+1)) = i := by
  apply Fin.ext
  simp

private theorem boundary_of_mem_darts_empty {n : ℕ} {d : Dart n}
    (hd : d ∈ darts (PolygonDissection.empty n)) : ∃ i, d = (i,i+1) := by
  have hd' := mem_darts.mp hd
  simpa only [IsDart, PolygonDissection.empty, Finset.notMem_empty, false_or] using hd'

private theorem rootFace_empty_eq_darts {n : ℕ} (hn : 2 ≤ n) :
    rootFace (PolygonDissection.empty n) = darts (PolygonDissection.empty n) := by
  ext d
  constructor
  · exact mem_darts_of_mem_faceOf (rootDart_mem_darts (PolygonDissection.empty n))
  · intro hd
    obtain ⟨i, rfl⟩ := boundary_of_mem_darts_empty hd
    apply (mem_faceOf_iff_unbounded (rootDart_mem_darts (PolygonDissection.empty n))).mpr
    refine ⟨i.val, ?_⟩
    simpa only [rootDart, zero_add, add_zero, natCast_val_self, add_comm] using
      (iterate_nextDart_empty hn 0 i.val)

private theorem faceOf_empty_eq_rootFace {n : ℕ} (hn : 2 ≤ n) {d : Dart n}
    (hd : d ∈ darts (PolygonDissection.empty n)) :
    faceOf (PolygonDissection.empty n) d = rootFace (PolygonDissection.empty n) := by
  ext e
  constructor
  · intro he
    rw [rootFace_empty_eq_darts hn]
    exact mem_darts_of_mem_faceOf hd he
  · intro he
    obtain ⟨i, hi⟩ := boundary_of_mem_darts_empty hd
    obtain ⟨j, hj⟩ := boundary_of_mem_darts_empty
      (mem_darts_of_mem_faceOf (rootDart_mem_darts (PolygonDissection.empty n)) he)
    have hroot : (nextDart (PolygonDissection.empty n))^[n+1-i.val] (i,i+1) =
        (0,1) := by
      rw [iterate_nextDart_empty hn]
      apply Prod.ext
      · exact add_card_sub_self_eq_zero i
      · dsimp only
        have hzero := add_card_sub_self_eq_zero i
        calc
          i+1+((n+1-i.val : ℕ) : Fin (n+1)) =
              (i+((n+1-i.val : ℕ) : Fin (n+1)))+1 := by abel
          _ = 0+1 := by rw [hzero]
          _ = 1 := zero_add 1
    have heq : (nextDart (PolygonDissection.empty n))^[j.val] (0,1) = (j,j+1) := by
      simpa only [zero_add, add_zero, natCast_val_self, add_comm] using
        iterate_nextDart_empty hn 0 j.val
    rw [← hi] at hroot
    rw [← hj] at heq
    apply (mem_faceOf_iff_unbounded hd).mpr
    refine ⟨j.val+(n+1-i.val), ?_⟩
    rw [Function.iterate_add_apply, hroot]
    exact heq

/-- The empty dissection has exactly one geometric face for `2 ≤ n`. -/
theorem faces_empty {n : ℕ} (_hn : 2 ≤ n) : (faces (PolygonDissection.empty n)).card = 1 := by
  have hfaces : faces (PolygonDissection.empty n) = {rootFace (PolygonDissection.empty n)} := by
    ext F
    rw [mem_faces, Finset.mem_singleton]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact faceOf_empty_eq_rootFace _hn hd
    · rintro rfl
      exact ⟨rootDart n, rootDart_mem_darts _, rfl⟩
  rw [hfaces, Finset.card_singleton]

/-- For `2 ≤ n`, the empty dissection's root face has degree `n+1`. -/
theorem faceDegree_rootFace_empty {n : ℕ} (_hn : 2 ≤ n) :
    faceDegree (rootFace (PolygonDissection.empty n)) = n+1 := by
  let equiv : Fin (n+1) ≃ darts (PolygonDissection.empty n) :=
    { toFun := fun i => ⟨(i,i+1), mem_darts.mpr (Or.inr ⟨i, rfl⟩)⟩
      invFun := fun d => d.1.1
      left_inv := fun _ => rfl
      right_inv := fun d => by
        obtain ⟨i, hi⟩ := boundary_of_mem_darts_empty d.2
        have hfst := congrArg Prod.fst hi
        apply Subtype.ext
        dsimp only
        rw [hfst]
        exact hi.symm }
  have hcard : (darts (PolygonDissection.empty n)).card = n+1 := by
    rw [← Fintype.card_coe]
    simpa only [Fintype.card_fin] using (Fintype.card_congr equiv).symm
  rw [faceDegree, rootFace_empty_eq_darts _hn, hcard]

end BGW.Combinatorics.Dissection
