/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Tree.AttachedForestHeight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Deterministic geodesic exploration

The finite-tree automaton and strict-ancestor height functional used for the geodesic comparison
in [CurienHaasKortchemski2015], §2.2.
-/

@[expose] public section

namespace BGW.Combinatorics.Dissection

/-- The three positions in the deterministic geodesic exploration of [CurienHaasKortchemski2015]. -/
inductive ExplorationPosition : Type
  | L
  | R
  | U
  deriving DecidableEq, Repr

open ExplorationPosition

/-- One [CurienHaasKortchemski2015] transition, returning the increment `X_(i+1)` and the next
position. -/
def explorationStep : ExplorationPosition → ℕ → ℕ → ℕ × ExplorationPosition
  | L, g, d =>
      if g < d + 1 then (g, L) else if d + 1 < g then (d + 1, R) else (g, U)
  | R, g, d =>
      if d < g + 1 then (d, R) else if g + 1 < d then (g + 1, L) else (d, U)
  | U, g, d =>
      if d < g then (d, R) else if g < d then (g, L) else (d, U)

/-- The determined left branch, when `g < d+1`. -/
@[simp] theorem explorationStep_L_of_lt {g d : ℕ} (h : g < d + 1) :
    explorationStep L g d = (g, L) := by
  simp [explorationStep, h]

/-- The determined right branch from the left position, when `d+1 < g`. -/
@[simp] theorem explorationStep_L_of_gt {g d : ℕ} (h : d + 1 < g) :
    explorationStep L g d = (d + 1, R) := by
  simp [explorationStep, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- The undetermined left branch at `g=d+1`. -/
@[simp] theorem explorationStep_L_of_tie {g d : ℕ} (h : g = d + 1) :
    explorationStep L g d = (g, U) := by
  simp [explorationStep, h]

/-- The determined right branch, when `d < g+1`. -/
@[simp] theorem explorationStep_R_of_lt {g d : ℕ} (h : d < g + 1) :
    explorationStep R g d = (d, R) := by
  simp [explorationStep, h]

/-- The determined left branch from the right position, when `g+1 < d`. -/
@[simp] theorem explorationStep_R_of_gt {g d : ℕ} (h : g + 1 < d) :
    explorationStep R g d = (g + 1, L) := by
  simp [explorationStep, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- The undetermined right branch at `d=g+1`. -/
@[simp] theorem explorationStep_R_of_tie {g d : ℕ} (h : d = g + 1) :
    explorationStep R g d = (d, U) := by
  simp [explorationStep, h]

/-- The undetermined branch becomes right-determined when `d < g`. -/
@[simp] theorem explorationStep_U_of_lt {g d : ℕ} (h : d < g) :
    explorationStep U g d = (d, R) := by
  simp [explorationStep, h]

/-- The undetermined branch becomes left-determined when `g < d`. -/
@[simp] theorem explorationStep_U_of_gt {g d : ℕ} (h : g < d) :
    explorationStep U g d = (g, L) := by
  simp [explorationStep, h, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- The undetermined branch remains undetermined when `g=d`. -/
@[simp] theorem explorationStep_U_of_tie {g d : ℕ} (h : g = d) :
    explorationStep U g d = (d, U) := by
  simp [explorationStep, h]

/-- Every automaton increment is at most `1+max(g,d)`. -/
theorem explorationStep_fst_le (p : ExplorationPosition) (g d : ℕ) :
    (explorationStep p g d).1 ≤ 1 + max g d := by
  cases p <;> simp only [explorationStep] <;> split_ifs <;>
    simp only <;> omega

/-- The increment and position sequence of [CurienHaasKortchemski2015], with `X_0=0` and `p_0=L`. -/
def explorationRun (g d : ℕ → ℕ) : ℕ → ℕ × ExplorationPosition
  | 0 => (0, L)
  | i + 1 => explorationStep (explorationRun g d i).2 (g i) (d i)

/-- The initial increment and position are `(0,L)`. -/
@[simp] theorem explorationRun_zero (g d : ℕ → ℕ) :
    explorationRun g d 0 = (0, L) := by
  rfl

/-- The successor increment and position use the current strict-ancestor data. -/
@[simp] theorem explorationRun_succ (g d : ℕ → ℕ) (i : ℕ) :
    explorationRun g d (i + 1) =
      explorationStep (explorationRun g d i).2 (g i) (d i) := by
  rfl

/-- The cumulative `s_n=X_0+⋯+X_n`, including the initial zero term. -/
def explorationSum (g d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (explorationRun g d i).1

/-- Strict-ancestor data `(j,C-1-j)`, with `ℕ`-truncated subtraction. Unused indices
return `(0,0)`; at a valid address, `j<C` gives the true complement. In-range data at an
invalid address is a totalized value with no geometric interpretation. -/
def ancestralData (t : BGW.PlaneTree) (u : List ℕ) (i : ℕ) : ℕ × ℕ :=
  let j := u.getD (i + 1) 0
  let C := t.degreeAt (u.take (i + 1))
  if i + 1 < u.length then (j, C - 1 - j) else (0, 0)

/-- At a valid address on the strict-ancestor range, return the selected child and its
right complement, with `ℕ`-truncated subtraction, and certify that the child index is in range.
Validity gives `j < C`, hence `j ≤ C-1`, so the subtraction is the exact right-child count;
it is zero exactly for the last child (`j = C-1`). -/
theorem ancestralData_of_lt (t : BGW.PlaneTree) (u : List ℕ) {i : ℕ}
    (hu : t.IsVertex u) (hi : i + 1 < u.length) :
    ancestralData t u i =
      (u.getD (i + 1) 0, t.degreeAt (u.take (i + 1)) - 1 - u.getD (i + 1) 0) ∧
    u.getD (i + 1) 0 < t.degreeAt (u.take (i + 1)) := by
  refine ⟨by simp [ancestralData, hi], ?_⟩
  have hpre : t.IsVertex (u.take (i + 1)) := by
    apply BGW.PlaneTree.IsVertex.prefix (v := u.drop (i + 1))
    simpa using hu
  obtain ⟨q, hq⟩ := hpre
  have hnext : t.IsVertex (u.take (i + 1) ++ [u.getD (i + 1) 0]) := by
    have h := BGW.PlaneTree.IsVertex.prefix (u := u.take (i + 2))
      (v := u.drop (i + 2)) (by simpa using hu)
    simpa [List.take_add_one, List.getElem?_eq_getElem hi] using h
  rw [BGW.PlaneTree.degreeAt_of_fringe hq]
  exact (BGW.PlaneTree.isVertex_append_singleton_iff hq _).mp hnext

/-- The finite-tree height functional of [CurienHaasKortchemski2015], totalized at invalid
addresses. -/
def explorationHeight (t : BGW.PlaneTree) (u : List ℕ) : ℕ :=
  if u.length = 0 then 0 else
    explorationSum (fun i => (ancestralData t u i).1)
      (fun i => (ancestralData t u i).2) (u.length - 1)

/-- The root has exploration height zero. -/
@[simp] theorem explorationHeight_nil (t : BGW.PlaneTree) :
    explorationHeight t [] = 0 := by
  simp [explorationHeight]

/-- At positive depth `h`, the height is the sum of `X_0` through `X_(h-1)`. -/
theorem explorationHeight_of_length_pos (t : BGW.PlaneTree) {u : List ℕ}
    (hu : 0 < u.length) :
    explorationHeight t u =
      explorationSum (fun i => (ancestralData t u i).1)
        (fun i => (ancestralData t u i).2) (u.length - 1) := by
  simp [explorationHeight, Nat.ne_of_gt hu]

/-- Finite-tree locality: only depths and strict-ancestor child data determine the height. -/
theorem explorationHeight_congr {s t : BGW.PlaneTree} {u v : List ℕ}
    (hlen : u.length = v.length)
    (hdata : ∀ i, i + 1 < u.length → ancestralData s u i = ancestralData t v i) :
    explorationHeight s u = explorationHeight t v := by
  have hrun : ∀ i, i < u.length →
      explorationRun (fun j => (ancestralData s u j).1)
          (fun j => (ancestralData s u j).2) i =
        explorationRun (fun j => (ancestralData t v j).1)
          (fun j => (ancestralData t v j).2) i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      rw [explorationRun_succ, explorationRun_succ, ih (by omega), hdata i hi]
  by_cases hu : u.length = 0
  · have hv : v.length = 0 := by omega
    simp [explorationHeight, hu, hv]
  · have hv : v.length ≠ 0 := by omega
    have hupos : 1 ≤ u.length := Nat.one_le_iff_ne_zero.mpr hu
    simp only [explorationHeight, hu, ↓reduceIte, ← hlen]
    unfold explorationSum
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [hrun i (by omega)]

/-- Same-address locality depends only on degrees at the strict internal ancestors. -/
theorem explorationHeight_eq_of_degreeAt_eq {s t : BGW.PlaneTree} {u : List ℕ}
    (hdeg : ∀ i, i + 1 < u.length →
      s.degreeAt (u.take (i + 1)) = t.degreeAt (u.take (i + 1))) :
    explorationHeight s u = explorationHeight t u := by
  apply explorationHeight_congr rfl
  intro i hi
  simp only [ancestralData, hi, ↓reduceIte, hdeg i hi]

end BGW.Combinatorics.Dissection
