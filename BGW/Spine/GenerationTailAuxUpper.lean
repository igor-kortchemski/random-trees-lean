/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.HeightTail

/-!
# Auxiliary geometric-mean estimates

Private positive-constant algebra for the joint exact-size generation tails.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.GenerationTailAuxUpper

private theorem two_tail_geometric_mean {P A B c d x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hP : 0 ≤ P)
    (hPA : P ≤ A * Real.exp (-c * y)) (hPB : P ≤ B * Real.exp (-d * x)) :
    P ≤ Real.sqrt (max 1 A * max 1 B) *
      Real.exp (-(min c d / 2) * (x + y)) := by
  let M := max 1 A * max 1 B
  let k := min c d / 2
  have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) B))
  have hk : 0 < k := half_pos (lt_min hc hd)
  have hR : 0 < Real.sqrt M * Real.exp (-k * (x + y)) := mul_pos
    (Real.sqrt_pos.mpr hM) (Real.exp_pos _)
  have hAB : A * B ≤ M := mul_le_mul (le_max_right (1 : ℝ) A) (le_max_right (1 : ℝ) B)
    hB.le (le_trans zero_le_one (le_max_left (1 : ℝ) A))
  have hck : k ≤ c / 2 := by
    dsimp [k]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr (min_le_left _ _)
  have hdk : k ≤ d / 2 := by
    dsimp [k]
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mpr (min_le_right _ _)
  have hck' : k ≤ c := hck.trans (half_le_self hc.le)
  have hdk' : k ≤ d := hdk.trans (half_le_self hd.le)
  have hprod : (A * Real.exp (-c * y)) * (B * Real.exp (-d * x)) ≤
      M * Real.exp (-(2 * k) * (x + y)) := by
    rw [show (A * Real.exp (-c * y)) * (B * Real.exp (-d * x)) =
      (A * B) * (Real.exp (-c * y) * Real.exp (-d * x)) by ring, ← Real.exp_add]
    apply mul_le_mul hAB _ (Real.exp_nonneg _) hM.le
    apply Real.exp_le_exp.mpr
    have hy' : -c * y ≤ -k * y := mul_le_mul_of_nonneg_right (neg_le_neg hck') hy
    have hx' : -d * x ≤ -k * x := mul_le_mul_of_nonneg_right (neg_le_neg hdk') hx
    nlinarith [mul_nonneg (add_nonneg hx hy) hk.le]
  have hsq : P ^ 2 ≤ (Real.sqrt M * Real.exp (-k * (x + y))) ^ 2 := by
    calc
      P ^ 2 = P * P := by ring
      _ ≤ (A * Real.exp (-c * y)) * (B * Real.exp (-d * x)) :=
        mul_le_mul hPA hPB hP (mul_nonneg hA.le (Real.exp_nonneg _))
      _ ≤ M * Real.exp (-(2 * k) * (x + y)) := hprod
      _ = (Real.sqrt M * Real.exp (-k * (x + y))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM.le, ← Real.exp_nat_mul]
        congr 2
        ring
  by_contra hlt
  have hlt' : Real.sqrt M * Real.exp (-k * (x + y)) < P := lt_of_not_ge hlt
  exact (not_lt_of_ge hsq) (show (Real.sqrt M * Real.exp (-k * (x + y))) ^ 2 < P ^ 2 by
    nlinarith [mul_self_lt_mul_self hR.le hlt'])

end BGW.Spine.GenerationTailAuxUpper
