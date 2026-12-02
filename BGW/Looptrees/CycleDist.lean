/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Nat.Dist
public import BGW.Graph.Distance

/-!
# Distances on discrete cycles

This file defines the circular distance on positions modulo `m`, proves its elementary metric
properties, and identifies it with the graph distance on Mathlib's cycle graph.
-/

@[expose] public section

namespace BGW.Looptrees

/-- The distance between positions `a` and `b` on a cycle of length `m`,
`min (|a - b|) (m - |a - b|)` (`δ` in [CurienKortchemski2014], l. 1058). It is a metric on `Fin m`,
the only range used;
on arbitrary naturals the subtraction truncates. -/
def cycleDist (m a b : ℕ) : ℕ := min (Nat.dist a b) (m - Nat.dist a b)

/-- The cycle distance is symmetric. -/
theorem cycleDist_comm (m a b : ℕ) : cycleDist m a b = cycleDist m b a := by
  simp [cycleDist, Nat.dist_comm]

/-- A position is at cycle distance zero from itself. -/
theorem cycleDist_self (m a : ℕ) : cycleDist m a a = 0 := by
  simp [cycleDist]

/-- On `Fin m`, the cycle distance vanishes only on the diagonal. -/
theorem cycleDist_eq_zero_iff {m : ℕ} (a b : Fin m) : cycleDist m a b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Fin.ext
    apply Nat.eq_of_dist_eq_zero
    have ha := a.isLt
    have hb := b.isLt
    simp only [cycleDist, Nat.dist] at h ⊢
    omega
  · rintro rfl
    exact cycleDist_self _ _

/-- The triangle inequality for the cycle distance on `Fin m`. -/
theorem cycleDist_triangle {m : ℕ} (a b c : Fin m) :
    cycleDist m a c ≤ cycleDist m a b + cycleDist m b c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [cycleDist, Nat.dist]
  omega

/-- Simultaneous reflection `a ↦ (m - a) % m` (an involution of `Fin m` fixing `0`) preserves
the cycle distance. -/
theorem cycleDist_reflect {m : ℕ} (a b : Fin m) :
    cycleDist m ((m - a) % m) ((m - b) % m) = cycleDist m a b := by
  have hm : 0 < m := Nat.zero_lt_of_lt a.isLt
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0
  · simp [ha, hb]
  · have hb' : (m - (b : ℕ)) % m = m - (b : ℕ) :=
      Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hb_lt := b.isLt
    simp [ha, hb', cycleDist, Nat.dist]
    omega
  · have ha' : (m - (a : ℕ)) % m = m - (a : ℕ) :=
      Nat.mod_eq_of_lt (by have := a.isLt; omega)
    have ha_lt := a.isLt
    simp [hb, ha', cycleDist, Nat.dist]
    omega
  · have ha' : (m - (a : ℕ)) % m = m - (a : ℕ) :=
      Nat.mod_eq_of_lt (by have := a.isLt; omega)
    have hb' : (m - (b : ℕ)) % m = m - (b : ℕ) :=
      Nat.mod_eq_of_lt (by have := b.isLt; omega)
    simp only [ha', hb', cycleDist, Nat.dist]
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    omega

private def cycleGraphRotate {n : ℕ} (c : Fin (n + 3)) :
    SimpleGraph.cycleGraph (n + 3) ≃g SimpleGraph.cycleGraph (n + 3) where
  toEquiv := Equiv.addRight c
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]

private theorem cycleGraph_dist_rotate {n : ℕ} (a b c : Fin (n + 3)) :
    (SimpleGraph.cycleGraph (n + 3)).dist (a + c) (b + c) =
      (SimpleGraph.cycleGraph (n + 3)).dist a b := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (SimpleGraph.preconnected_cycleGraph a b).exists_walk_length_eq_dist
    rw [← hp]
    rw [← SimpleGraph.Walk.length_map (p := p) (cycleGraphRotate c).toHom]
    simpa [cycleGraphRotate] using SimpleGraph.dist_le (p.map (cycleGraphRotate c).toHom)
  · obtain ⟨p, hp⟩ :=
      (SimpleGraph.preconnected_cycleGraph (a + c) (b + c)).exists_walk_length_eq_dist
    rw [← hp]
    rw [← SimpleGraph.Walk.length_map (p := p) (cycleGraphRotate c).symm.toHom]
    simpa [cycleGraphRotate] using
      SimpleGraph.dist_le (p.map (cycleGraphRotate c).symm.toHom)

private theorem cycleGraph_dist_zero_le {n : ℕ} (b : Fin (n + 1)) :
    (SimpleGraph.cycleGraph (n + 1)).dist 0 b ≤ b.val := by
  induction b using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hadj : (SimpleGraph.cycleGraph (n + 1)).Adj i.castSucc i.succ := by
      rw [SimpleGraph.cycleGraph_adj']
      right
      have hle : i.castSucc ≤ i.succ := by
        change i.val ≤ i.val + 1
        omega
      rw [Fin.coe_sub_iff_le.mpr hle]
      change i.val + 1 - i.val = 1
      omega
    calc
      (SimpleGraph.cycleGraph (n + 1)).dist 0 i.succ ≤
          (SimpleGraph.cycleGraph (n + 1)).dist 0 i.castSucc +
            (SimpleGraph.cycleGraph (n + 1)).dist i.castSucc i.succ :=
        (SimpleGraph.preconnected_cycleGraph 0 i.castSucc).dist_triangle_left i.succ
      _ ≤ i.val + 1 := by
        simpa [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] using add_le_add_right ih 1
      _ = i.succ.val := (Fin.val_succ i).symm

private theorem cycleGraph_dist_le_cycleDist {n : ℕ} (a b : Fin (n + 3)) :
    (SimpleGraph.cycleGraph (n + 3)).dist a b ≤ cycleDist (n + 3) a b := by
  have hforward :
      (SimpleGraph.cycleGraph (n + 3)).dist a b ≤ (b - a).val := by
    rw [← cycleGraph_dist_rotate a b (-a)]
    simpa [sub_eq_add_neg, add_assoc] using cycleGraph_dist_zero_le (b - a)
  have hbackward :
      (SimpleGraph.cycleGraph (n + 3)).dist a b ≤ (a - b).val := by
    rw [SimpleGraph.dist_comm]
    rw [← cycleGraph_dist_rotate b a (-b)]
    simpa [sub_eq_add_neg, add_assoc] using cycleGraph_dist_zero_le (a - b)
  by_cases hab : a < b
  · have habv : (a - b).val = (n + 3) + a.val - b.val :=
      Fin.coe_sub_iff_lt.mpr hab
    have hbav : (b - a).val = b.val - a.val :=
      Fin.coe_sub_iff_le.mpr hab.le
    simp only [cycleDist, Nat.dist, habv, hbav] at hforward hbackward ⊢
    omega
  · by_cases hba : b < a
    · have habv : (a - b).val = a.val - b.val :=
        Fin.coe_sub_iff_le.mpr hba.le
      have hbav : (b - a).val = (n + 3) + b.val - a.val :=
        Fin.coe_sub_iff_lt.mpr hba
      simp only [cycleDist, Nat.dist, habv, hbav] at hforward hbackward ⊢
      omega
    · have habv : (a - b).val = a.val - b.val :=
        Fin.coe_sub_iff_le.mpr (by omega)
      have hbav : (b - a).val = b.val - a.val :=
        Fin.coe_sub_iff_le.mpr (by omega)
      simp only [cycleDist, Nat.dist, habv, hbav] at hforward hbackward ⊢
      omega

private theorem cycleDist_eq_one_of_adj {n : ℕ} {a b : Fin (n + 3)}
    (h : (SimpleGraph.cycleGraph (n + 3)).Adj a b) : cycleDist (n + 3) a b = 1 := by
  rw [SimpleGraph.cycleGraph_adj'] at h
  by_cases hab : a < b
  · have habv : (a - b).val = (n + 3) + a.val - b.val :=
      Fin.coe_sub_iff_lt.mpr hab
    have hbav : (b - a).val = b.val - a.val :=
      Fin.coe_sub_iff_le.mpr hab.le
    simp only [habv, hbav] at h
    simp only [cycleDist, Nat.dist]
    omega
  · by_cases hba : b < a
    · have habv : (a - b).val = a.val - b.val :=
        Fin.coe_sub_iff_le.mpr hba.le
      have hbav : (b - a).val = (n + 3) + b.val - a.val :=
        Fin.coe_sub_iff_lt.mpr hba
      simp only [habv, hbav] at h
      simp only [cycleDist, Nat.dist]
      omega
    · have habv : (a - b).val = a.val - b.val :=
        Fin.coe_sub_iff_le.mpr (by omega)
      have hbav : (b - a).val = b.val - a.val :=
        Fin.coe_sub_iff_le.mpr (by omega)
      simp only [habv, hbav] at h
      omega

private theorem cycleDist_le_cycleGraph_dist {n : ℕ} (a b : Fin (n + 3)) :
    cycleDist (n + 3) a b ≤ (SimpleGraph.cycleGraph (n + 3)).dist a b := by
  have hLip : ∀ x y, (SimpleGraph.cycleGraph (n + 3)).Adj x y →
      |(cycleDist (n + 3) a x : ℝ) - cycleDist (n + 3) a y| ≤ 1 := by
    intro x y hxy
    have hEdge := cycleDist_eq_one_of_adj hxy
    have h₁ := cycleDist_triangle a x y
    have h₂ := cycleDist_triangle a y x
    rw [hEdge] at h₁
    rw [cycleDist_comm (n + 3) y x, hEdge] at h₂
    have h₁' : (cycleDist (n + 3) a y : ℝ) ≤ cycleDist (n + 3) a x + 1 := by
      exact_mod_cast h₁
    have h₂' : (cycleDist (n + 3) a x : ℝ) ≤ cycleDist (n + 3) a y + 1 := by
      exact_mod_cast h₂
    rw [abs_le]
    constructor <;> linarith
  have h := (SimpleGraph.preconnected_cycleGraph a b).abs_sub_le_dist hLip
  simp [cycleDist_self] at h
  exact_mod_cast h

/-- The graph distance of Mathlib's cycle graph is the cycle distance, including `m = 1` (one
point) and `m = 2` (two points at distance one). -/
theorem cycleGraph_dist_eq_cycleDist {m : ℕ} (a b : Fin m) :
    (SimpleGraph.cycleGraph m).dist a b = cycleDist m a b := by
  match m with
  | 0 => exact a.elim0
  | 1 =>
    have hab : a = b := Subsingleton.elim _ _
    subst b
    simp [SimpleGraph.cycleGraph_one_eq_bot, cycleDist_self]
  | 2 =>
    rw [SimpleGraph.cycleGraph_two_eq_top, SimpleGraph.dist_top]
    fin_cases a <;> fin_cases b <;> simp [cycleDist, Nat.dist]
  | n + 3 =>
    exact le_antisymm (cycleGraph_dist_le_cycleDist a b) (cycleDist_le_cycleGraph_dist a b)

end BGW.Looptrees
