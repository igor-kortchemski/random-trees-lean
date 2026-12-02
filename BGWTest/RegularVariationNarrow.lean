/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Consequences
public import BGW.Analysis.RegularVariation.Karamata

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Narrow consumer examples: regularly varying sequences

These examples use only `BGW.Analysis.RegularVariation.Consequences` and
`BGW.Analysis.RegularVariation.Karamata` from BGW.  They establish regular variation of the
identity sequence directly, then obtain a ratio limit and a positive-tail summability statement
through the library consequences.
-/

@[expose] public section

open Filter
open scoped Topology

namespace BGW.StableTrees
open BGW.Analysis.RegularVariation

/-- The sequence of nonnegative integers, coerced to `ℝ`, is regularly varying of index one. -/
theorem regularlyVaryingSeq_natCast : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  rw [Real.rpow_one]
  convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
    tendsto_natCast_atTop_atTop using 1
  funext n
  rfl

private lemma monotone_natCast : Monotone (fun n : ℕ => (n : ℝ)) := by
  intro m n hmn
  show (m : ℝ) ≤ (n : ℝ)
  exact_mod_cast hmn

private lemma natCast_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) := by
  exact_mod_cast (Nat.zero_lt_of_lt hn)

/-- For `a n = n`, the general ratio consequence gives `a (3 * n + 1) / a n → 3`. -/
theorem tendsto_natCast_triple_add_one_div :
    Tendsto (fun n : ℕ => ((3 * n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 3) := by
  have hk : Tendsto (fun n : ℕ => ((3 * n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 3) := by
    have h : Tendsto (fun n : ℕ => 3 + 1 / (n : ℝ)) atTop (𝓝 (3 + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    push_cast
    field_simp
  simpa only [Real.rpow_one] using
    regularlyVaryingSeq_natCast.tendsto_ratio_of_tendsto_div
      monotone_natCast (fun _ hn => natCast_pos hn) (by norm_num : (0 : ℝ) < 3) hk

/-- The series of `1 / (n * a n)` over `n ≥ 1` is summable for `a n = n`.
The library theorem sums over all natural numbers; its extra term at zero is `0` by Lean's
convention, so restriction to the positive subtype is immediate. -/
theorem summable_natCast_inv_mul :
    Summable (fun n : {n : ℕ // 1 ≤ n} => 1 / ((n : ℝ) * (n : ℝ))) := by
  exact (regularlyVaryingSeq_natCast.summable_inv_mul
    monotone_natCast (fun _ hn => natCast_pos hn) zero_lt_one).subtype _

end BGW.StableTrees
