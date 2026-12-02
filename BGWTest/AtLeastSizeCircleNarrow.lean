/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.AtLeastSizeCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! # Narrow checks for at-least-size conditioning and the Pareto tail -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical

attribute [local instance] planeTreeMeasurableSpace

namespace BGWTest.AtLeastSizeCircleNarrow

open BGW BGW.Looptrees BGW.StableTrees.DiscreteForest
open BGW.StableTrees.Attraction

/-- The reciprocal-square tail at positive integer `n + 1`. -/
private noncomputable def witnessTail (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ) ^ (-2 : ℤ)

/-- `ζ(2)`, written as the defining reciprocal-square series. -/
private noncomputable def zetaTwo : ℝ := ∑' n : ℕ, witnessTail n

/-- The [KortchemskiRichier2020] normalizing constant `C = 1 / (2 ζ(2))`. -/
private noncomputable def witnessC : ℝ := 1 / (2 * zetaTwo)

/-- Consumer-private [KortchemskiRichier2020] offspring masses, defined in `ℝ` before conversion. -/
private noncomputable def witnessMass (k : ℕ) : ℝ :=
  match k with
  | 0 => 1 - witnessC
  | n + 1 => witnessC * (witnessTail n - witnessTail (n + 1))

private theorem witnessTail_pos (n : ℕ) : 0 < witnessTail n := by
  simp only [witnessTail, zpow_neg, zpow_ofNat]
  positivity

private theorem witnessTail_nonneg (n : ℕ) : 0 ≤ witnessTail n := (witnessTail_pos n).le

private theorem witnessTail_summable : Summable witnessTail := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) 1).2 h
  exact hs.congr fun n => by simp [witnessTail]

private theorem witnessTail_antitone (n : ℕ) : witnessTail (n + 1) ≤ witnessTail n := by
  have hbase : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)) hbase 2
  simpa only [witnessTail, zpow_neg, zpow_ofNat, one_div] using
    one_div_le_one_div_of_le hpos hpow

private theorem witnessTail_lt (n : ℕ) : witnessTail (n + 1) < witnessTail n := by
  have hbase : ((n + 1 : ℕ) : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hpow := pow_lt_pow_left₀ hbase (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)) (by omega : 2 ≠ 0)
  simpa only [witnessTail, zpow_neg, zpow_ofNat, one_div] using
    one_div_lt_one_div_of_lt hpos hpow

private theorem witnessDiff_nonneg (n : ℕ) : 0 ≤ witnessTail n - witnessTail (n + 1) :=
  sub_nonneg.mpr (witnessTail_antitone n)

private theorem witnessDiff_summable : Summable (fun n => witnessTail n - witnessTail (n + 1)) :=
  witnessTail_summable.sub ((summable_nat_add_iff 1).2 witnessTail_summable)

private theorem witnessDiff_tsum : ∑' n, (witnessTail n - witnessTail (n + 1)) = 1 := by
  have hs := (summable_nat_add_iff (f := witnessTail) 1).2 witnessTail_summable
  rw [Summable.tsum_sub witnessTail_summable hs]
  have hsplit := witnessTail_summable.sum_add_tsum_nat_add 1
  have hhead : ∑ n ∈ Finset.range 1, witnessTail n = 1 := by simp [witnessTail]
  rw [hhead] at hsplit
  have htail : ∑' n, witnessTail (n + 1) = zetaTwo - 1 := by
    dsimp [zetaTwo]
    rw [← hsplit]
    ring
  rw [htail]
  simp [zetaTwo]

private theorem zetaTwo_ge_one : 1 ≤ zetaTwo := by
  have hs := witnessTail_summable.sum_add_tsum_nat_add 1
  have hhead : ∑ n ∈ Finset.range 1, witnessTail n = 1 := by simp [witnessTail]
  rw [hhead] at hs
  have hrest : 0 ≤ ∑' n, witnessTail (n + 1) := tsum_nonneg fun n => witnessTail_nonneg (n + 1)
  dsimp [zetaTwo]
  linarith

private theorem zetaTwo_gt_one : 1 < zetaTwo := by
  have hs := witnessTail_summable.sum_add_tsum_nat_add 2
  have hhead : ∑ n ∈ Finset.range 2, witnessTail n = 1 + witnessTail 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [witnessTail]
  rw [hhead] at hs
  have hrest : 0 ≤ ∑' n, witnessTail (n + 2) := tsum_nonneg fun n => witnessTail_nonneg (n + 2)
  dsimp [zetaTwo]
  linarith [witnessTail_pos 1]

private theorem zetaTwo_pos : 0 < zetaTwo := zero_lt_one.trans zetaTwo_gt_one

private theorem witnessC_pos : 0 < witnessC := by
  dsimp [witnessC]
  positivity [zetaTwo_pos]

private theorem witnessC_lt_one : witnessC < 1 := by
  rw [witnessC, div_lt_one (by positivity [zetaTwo_pos])]
  linarith [zetaTwo_gt_one]

private theorem witnessMass_nonneg (k : ℕ) : 0 ≤ witnessMass k := by
  cases k with
  | zero => exact sub_nonneg.mpr witnessC_lt_one.le
  | succ n => exact mul_nonneg witnessC_pos.le (witnessDiff_nonneg n)

private theorem witnessMass_summable : Summable witnessMass := by
  apply (summable_nat_add_iff 1).1
  exact (witnessDiff_summable.mul_left witnessC).congr fun _ => rfl

private theorem witnessMass_tsum : ∑' k, witnessMass k = 1 := by
  have hs := witnessMass_summable.sum_add_tsum_nat_add 1
  have htail : ∑' n, witnessMass (n + 1) = witnessC := by
    rw [show (fun n => witnessMass (n + 1)) =
      fun n => witnessC * (witnessTail n - witnessTail (n + 1)) from rfl]
    rw [tsum_mul_left, witnessDiff_tsum, mul_one]
  calc
    (∑' k, witnessMass k) = witnessMass 0 + ∑' n, witnessMass (n + 1) := by
      simpa using hs.symm
    _ = (1 - witnessC) + witnessC := by rw [htail]; rfl
    _ = 1 := sub_add_cancel 1 witnessC

private noncomputable def witnessRaw (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (witnessMass k)

private theorem witnessRaw_tsum : ∑' k, witnessRaw k = 1 := by
  have h := ENNReal.ofReal_tsum_of_nonneg witnessMass_nonneg witnessMass_summable
  rw [witnessMass_tsum] at h
  simpa only [witnessRaw, ENNReal.ofReal_one] using h.symm

/-- The consumer-private offspring law. -/
private noncomputable def witnessLaw : PMF ℕ :=
  PMF.normalize witnessRaw (by simp [witnessRaw_tsum]) (by simp [witnessRaw_tsum])

private theorem witnessLaw_apply (k : ℕ) : witnessLaw k = witnessRaw k := by
  rw [witnessLaw, PMF.normalize_apply, witnessRaw_tsum, inv_one, mul_one]

private theorem witnessLaw_zero_pos : 0 < witnessLaw 0 := by
  rw [witnessLaw_apply]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr witnessC_lt_one)

private theorem witnessLaw_zero_ne_zero : witnessLaw 0 ≠ 0 := witnessLaw_zero_pos.ne'

private theorem witnessLaw_succ_pos (n : ℕ) : 0 < witnessLaw (n + 1) := by
  rw [witnessLaw_apply, witnessRaw, witnessMass]
  exact ENNReal.ofReal_pos.mpr (mul_pos witnessC_pos (sub_pos.mpr (witnessTail_lt n)))

private theorem witnessLaw_nondegenerate : witnessLaw 1 ≠ 1 := by
  intro h
  have hsupport := witnessLaw.apply_eq_one_iff 1 |>.mp h
  have hz : witnessLaw 0 = 0 := by
    apply witnessLaw.apply_eq_zero_iff 0 |>.mpr
    rw [hsupport]
    simp
  exact witnessLaw_zero_ne_zero hz

private theorem witnessLaw_unboundedSupport (k : ℕ) :
    ∃ j : ℕ, k ≤ j ∧ witnessLaw j ≠ 0 := by
  exact ⟨k + 1, by omega, (witnessLaw_succ_pos k).ne'⟩

private def natAddEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun n := ⟨n + k, by omega⟩
  invFun n := n.val - k
  left_inv n := by simp
  right_inv n := by
    rcases n with ⟨n, hn⟩
    apply Subtype.ext
    exact Nat.sub_add_cancel hn

private theorem tsum_nat_succ_eq_tsum_ne_zero (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, if n = 0 then 0 else f n := by
  let e : ℕ ≃ {n : ℕ // n ≠ 0} :=
    { toFun n := ⟨n + 1, Nat.succ_ne_zero _⟩
      invFun n := n.val - 1
      left_inv n := by simp
      right_inv n := by
        rcases n with ⟨n, hn⟩
        apply Subtype.ext
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hn) }
  calc
    ∑' n : ℕ, f (n + 1) = ∑' n : {n : ℕ // n ≠ 0}, f n.val := by
      simpa [e] using e.tsum_eq (fun n : {n : ℕ // n ≠ 0} => f n.val)
    _ = ∑' n : ℕ, if n = 0 then 0 else f n := by
      calc
        _ = ∑' n : ℕ, {n : ℕ | n ≠ 0}.indicator (fun n => f n) n := tsum_subtype _ _
        _ = _ := by
          apply tsum_congr
          intro n
          by_cases hn : n = 0 <;> simp [hn]

private theorem witnessTail_shift_summable (k : ℕ) : Summable (fun n => witnessTail (n + k)) :=
  (summable_nat_add_iff k).2 witnessTail_summable

private theorem witnessDiff_shift_tsum (k : ℕ) :
    ∑' n, (witnessTail (n + k) - witnessTail (n + k + 1)) = witnessTail k := by
  have hnext : Summable (fun n => witnessTail (n + k + 1)) := by
    convert witnessTail_shift_summable (k + 1) using 1
  rw [Summable.tsum_sub (witnessTail_shift_summable k) hnext]
  have hs := (witnessTail_shift_summable k).sum_add_tsum_nat_add 1
  have hhead : ∑ n ∈ Finset.range 1, witnessTail (n + k) = witnessTail k := by simp
  rw [hhead] at hs
  have heq : (∑' n, witnessTail (n + k + 1)) = ∑' n, witnessTail (n + 1 + k) := by
    apply tsum_congr
    intro n
    apply congrArg witnessTail
    omega
  rw [heq, ← hs]
  ring

private theorem witnessRaw_tail_from (k : ℕ) :
    ∑' n, witnessRaw (n + (k + 1)) = ENNReal.ofReal (witnessC * witnessTail k) := by
  have hnext : Summable (fun n => witnessTail (n + k + 1)) := by
    convert witnessTail_shift_summable (k + 1) using 1
  have hs : Summable (fun n => witnessC * (witnessTail (n + k) - witnessTail (n + k + 1))) :=
    ((witnessTail_shift_summable k).sub hnext).mul_left _
  have h := ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg witnessC_pos.le
      (sub_nonneg.mpr (witnessTail_antitone (n + k)))) hs
  rw [tsum_mul_left, witnessDiff_shift_tsum] at h
  rw [h]
  apply tsum_congr
  intro n
  simp only [witnessRaw, Nat.add_assoc]
  congr 1

private theorem witnessLaw_measure_Ici_succ (k : ℕ) :
    witnessLaw.toMeasure (Set.Ici (k + 1)) = ENNReal.ofReal (witnessC * witnessTail k) := by
  rw [PMF.toMeasure_apply_eq_tsum witnessLaw (Set.Ici (k + 1))]
  have htail : (∑' n : ℕ, (Set.Ici (k + 1)).indicator witnessLaw n) =
      ∑' n : {n : ℕ // k ≤ n}, witnessRaw (n.val + 1) := by
    calc
      _ = ∑' n : ℕ, if k ≤ n then witnessRaw (n + 1) else 0 := by
        let F := (Set.Ici (k + 1)).indicator witnessLaw
        have hF0 : F 0 = 0 := by simp [F]
        have hsplit : (∑' n : ℕ, F n) = ∑' n : ℕ, F (n + 1) := by
          calc
            _ = F 0 + ∑' n : ℕ, if n = 0 then 0 else F n :=
              ENNReal.summable.tsum_eq_add_tsum_ite' 0
            _ = ∑' n : ℕ, if n = 0 then 0 else F n := by rw [hF0, zero_add]
            _ = _ := (tsum_nat_succ_eq_tsum_ne_zero F).symm
        change (∑' n : ℕ, F n) = _
        rw [hsplit]
        apply tsum_congr
        intro n
        by_cases hn : k ≤ n <;> simp [F, hn, witnessLaw_apply]
      _ = ∑' n : {n : ℕ // k ≤ n}, witnessRaw (n.val + 1) := by
        calc
          _ = ∑' n : ℕ, {n : ℕ | k ≤ n}.indicator (fun n => witnessRaw (n + 1)) n := by
            apply tsum_congr
            intro n
            by_cases hn : k ≤ n <;> simp [Set.indicator, hn]
          _ = _ := (tsum_subtype (s := {n : ℕ | k ≤ n})
            (fun n => witnessRaw (n + 1))).symm
  rw [htail, ← (natAddEquiv k).tsum_eq (fun n : {n : ℕ // k ≤ n} => witnessRaw (n.val + 1))]
  simpa [natAddEquiv, Nat.add_assoc] using witnessRaw_tail_from k

private theorem witness_tail_toReal {i : ℕ} (hi : 1 ≤ i) :
    (witnessLaw.toMeasure (Set.Ici i)).toReal = witnessC / (i : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + k = k + 1 by omega, witnessLaw_measure_Ici_succ,
    ENNReal.toReal_ofReal (mul_nonneg witnessC_pos.le (witnessTail_nonneg k))]
  simp only [witnessTail, Nat.cast_add, Nat.cast_one, zpow_neg, zpow_ofNat]
  ring

private noncomputable def witnessWeightedDiff (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (witnessTail n - witnessTail (n + 1))

private theorem witnessWeightedDiff_sum_range (N : ℕ) :
    (∑ n ∈ Finset.range N, witnessWeightedDiff n) =
      (∑ n ∈ Finset.range N, witnessTail n) - (N : ℝ) * witnessTail N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    dsimp [witnessWeightedDiff]
    push_cast
    ring

private theorem witnessBoundary_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * witnessTail n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-(2 - 1 : ℝ))) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 - 1)).comp
      (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        tendsto_natCast_atTop_atTop)
  have hmul : ∀ᶠ n : ℕ in atTop, 0 ≤ (n : ℝ) * witnessTail n :=
    Eventually.of_forall fun n => mul_nonneg (by positivity) (witnessTail_nonneg n)
  have hbound : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * witnessTail n ≤ ((n : ℝ) + 1) ^ (-(2 - 1 : ℝ)) :=
    Eventually.of_forall fun n => by
      calc
        (n : ℝ) * witnessTail n ≤ ((n : ℝ) + 1) * witnessTail n :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
            (witnessTail_nonneg n)
        _ = ((n : ℝ) + 1) ^ (-(2 - 1 : ℝ)) := by
          simp only [witnessTail, Nat.cast_add, Nat.cast_one, zpow_neg, zpow_ofNat]
          norm_num
          rw [Real.rpow_neg_one]
          have hr : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp
  exact squeeze_zero' hmul hbound hpow

private theorem witnessWeightedDiff_hasSum : HasSum witnessWeightedDiff zetaTwo := by
  have hpartial : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, witnessWeightedDiff n) atTop
      (𝓝 zetaTwo) := by
    have hs := witnessTail_summable.hasSum.tendsto_sum_nat.sub witnessBoundary_tendsto
    convert hs using 1
    · exact funext fun N => witnessWeightedDiff_sum_range N
    · simp [zetaTwo]
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (by positivity) (witnessDiff_nonneg n)) _).2 hpartial

private noncomputable def witnessMoment (k : ℕ) : ℝ := witnessMass k * (k : ℝ)

private theorem witnessMoment_nonneg (k : ℕ) : 0 ≤ witnessMoment k :=
  mul_nonneg (witnessMass_nonneg k) (Nat.cast_nonneg k)

private theorem witnessMoment_summable : Summable witnessMoment := by
  apply (summable_nat_add_iff 1).1
  exact (witnessWeightedDiff_hasSum.summable.mul_left witnessC).congr fun n => by
    dsimp [witnessMoment, witnessWeightedDiff]
    rw [witnessMass]
    push_cast
    ring

private theorem witnessMoment_tsum : ∑' k, witnessMoment k = 1 / 2 := by
  have hsplit : ∑' k, witnessMoment k = ∑' n, witnessMoment (n + 1) := by
    have hs := witnessMoment_summable.sum_add_tsum_nat_add 1
    simpa [witnessMoment, witnessMass] using hs.symm
  rw [hsplit]
  calc
    (∑' n, witnessMoment (n + 1)) = ∑' n, witnessC * witnessWeightedDiff n := by
      apply tsum_congr
      intro n
      dsimp [witnessMoment, witnessWeightedDiff]
      rw [witnessMass]
      push_cast
      ring
    _ = witnessC * zetaTwo := by rw [tsum_mul_left, witnessWeightedDiff_hasSum.tsum_eq]
    _ = 1 / 2 := by
      rw [witnessC]
      field_simp [zetaTwo_pos.ne']

private theorem witnessMean : BGW.LocallyFinite.offspringMean witnessLaw.toMeasure = 1 / 2 := by
  rw [BGW.LocallyFinite.offspringMean_toMeasure]
  have h := ENNReal.ofReal_tsum_of_nonneg witnessMoment_nonneg witnessMoment_summable
  rw [witnessMoment_tsum] at h
  calc
    (∑' k : ℕ, (k : ℝ≥0∞) * witnessLaw k) = ∑' k, ENNReal.ofReal (witnessMoment k) := by
      apply tsum_congr
      intro k
      rw [witnessLaw_apply, witnessRaw, witnessMoment, ← ENNReal.ofReal_natCast,
        mul_comm (ENNReal.ofReal (k : ℝ)) (ENNReal.ofReal (witnessMass k)),
        ← ENNReal.ofReal_mul (witnessMass_nonneg k)]
    _ = ENNReal.ofReal (1 / 2) := h.symm
    _ = 1 / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num

private theorem witnessMean_le_one : BGW.LocallyFinite.offspringMean witnessLaw.toMeasure ≤ 1 := by
  rw [witnessMean]
  norm_num

private theorem mean_lt_one_zero_ne_zero {μ : PMF ℕ}
    (hm : BGW.LocallyFinite.offspringMean μ.toMeasure < 1) : μ 0 ≠ 0 := by
  intro hzero
  apply (not_le_of_gt hm)
  rw [BGW.LocallyFinite.offspringMean_toMeasure, ← PMF.tsum_coe μ]
  apply ENNReal.tsum_le_tsum
  intro k
  cases k with
  | zero => simp [hzero]
  | succ k =>
      calc
        μ (k + 1) = 1 * μ (k + 1) := by simp
        _ ≤ (k + 1 : ℕ) * μ (k + 1) := by
          gcongr
          exact_mod_cast Nat.succ_pos k

private theorem mean_lt_one_one_ne_one {μ : PMF ℕ}
    (hm : BGW.LocallyFinite.offspringMean μ.toMeasure < 1) : μ 1 ≠ 1 := by
  intro hone
  apply (ne_of_lt hm)
  rw [BGW.LocallyFinite.offspringMean_toMeasure, tsum_eq_single 1]
  · simp [hone]
  · intro j hj
    have hjzero : μ j = 0 := by
      apply (μ.apply_eq_zero_iff j).mpr
      rw [(μ.apply_eq_one_iff 1).mp hone]
      simp [hj]
    simp [hjzero]

private theorem exists_pos_degree_of_eventually_tail_ne_zero {μ : PMF ℕ}
    (htail : ∀ᶠ n : ℕ in atTop, μ.toMeasure (Set.Ici n) ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ μ j ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  let k := max N 1
  have hk := hN k (le_max_left N 1)
  rw [PMF.toMeasure_apply_eq_tsum] at hk
  apply hk
  have hindicator : (Set.Ici k).indicator μ = 0 := by
    funext j
    by_cases hj : k ≤ j
    · simp [Set.indicator, hj, h j ((le_max_right N 1).trans hj)]
    · simp [Set.indicator, hj]
  rw [hindicator]
  simp

/-- Strictly subcritical offspring with an eventually positive cumulative tail has all the guards
used by the decoded size-tail theorem. -/
private theorem subcriticalTailGuards (μ : PMF ℕ)
    (hm : BGW.LocallyFinite.offspringMean μ.toMeasure < 1)
    (htail : ∀ᶠ n : ℕ in atTop, μ.toMeasure (Set.Ici n) ≠ 0) :
    μ 0 ≠ 0 ∧ μ 1 ≠ 1 ∧ (∃ j : ℕ, 1 ≤ j ∧ μ j ≠ 0) ∧
      (∀ n : ℕ, BGW.LocallyFinite.bienaymeLaw μ.toMeasure (sizeGeEvent n) ≠ 0) ∧
      (∀ _n : ℕ, ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw μ.toMeasure,
        BGW.LocallyFinite.FiniteVertices T) := by
  have hzero := mean_lt_one_zero_ne_zero hm
  have hne := mean_lt_one_one_ne_one hm
  have hj := exists_pos_degree_of_eventually_tail_ne_zero htail
  refine ⟨hzero, hne, hj, fun n => ?_, fun _n => ?_⟩
  · exact BGW.LocallyFinite.bienaymeLaw_sizeGeEvent_ne_zero_of_exists_pos_degree μ hzero hj n
  · exact BGW.LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hm.le (by
      simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)] using hne)

private theorem witnessGuards :
    witnessLaw 0 ≠ 0 ∧ witnessLaw 1 ≠ 1 ∧ (∃ j : ℕ, 1 ≤ j ∧ witnessLaw j ≠ 0) ∧
      (∀ n : ℕ, BGW.LocallyFinite.bienaymeLaw witnessLaw.toMeasure (sizeGeEvent n) ≠ 0) ∧
      (∀ _n : ℕ, ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw witnessLaw.toMeasure,
        BGW.LocallyFinite.FiniteVertices T) := by
  apply subcriticalTailGuards witnessLaw
  · rw [witnessMean]
    norm_num
  · refine eventually_atTop.2 ⟨1, fun i hi => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [show 1 + k = k + 1 by omega, witnessLaw_measure_Ici_succ]
    exact (ENNReal.ofReal_pos.mpr (mul_pos witnessC_pos (witnessTail_pos k))).ne'

private theorem witnessFinite :
    ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw witnessLaw.toMeasure,
      BGW.LocallyFinite.FiniteVertices T := witnessGuards.2.2.2.2 0

private theorem witnessMass_nonzero (n : ℕ) :
    BGW.LocallyFinite.bienaymeLaw witnessLaw.toMeasure (sizeGeEvent n) ≠ 0 :=
  witnessGuards.2.2.2.1 n

private theorem witness_ae_size (n : ℕ) :
    ∀ᵐ τ ∂(tailPlaneTreeLaw witnessLaw n : Measure BGW.PlaneTree), n ≤ τ.size :=
  ae_tailPlaneTreeLaw_sizeGe witnessLaw n (witnessMass_nonzero n) witnessFinite

private theorem witness_ae_finite (n : ℕ) :
    ∀ᵐ T ∂(tailTreeLaw witnessLaw n).toMeasure, BGW.LocallyFinite.FiniteVertices T :=
  ae_finiteVertices_tailTreeLaw witnessLaw witnessMean_le_one witnessLaw_nondegenerate n

private theorem witness_leaf_measure_zero :
    (tailPlaneTreeLaw witnessLaw 2 : Measure BGW.PlaneTree) {BGW.PlaneTree.leaf} = 0 := by
  apply measure_mono_null (show {BGW.PlaneTree.leaf} ⊆ {τ : BGW.PlaneTree | ¬2 ≤ τ.size} by simp)
  exact mem_ae_iff.mp (witness_ae_size 2)

private theorem witness_gamma : 1 - (BGW.LocallyFinite.offspringMean witnessLaw.toMeasure).toReal =
    1 / 2 := by rw [witnessMean]; norm_num

private theorem witness_pareto (x : ℝ) (hx : 1 / 2 ≤ x) :
    (paretoMeasure (1 / 2 : ℝ) 2).real (Set.Ici x) = (1 / (2 * x)) ^ 2 := by
  have hscale : 0 < 1 - (BGW.LocallyFinite.offspringMean witnessLaw.toMeasure).toReal := by
    rw [witness_gamma]
    norm_num
  have hx' : 1 - (BGW.LocallyFinite.offspringMean witnessLaw.toMeasure).toReal ≤ x := by
    rwa [witness_gamma]
  have hpareto := paretoMeasure_real_Ici hscale (by norm_num : (0 : ℝ) < 2) hx'
  rw [witness_gamma] at hpareto
  rw [hpareto]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  congr 1
  norm_num [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

private theorem witness_pareto_boundary :
    (paretoMeasure (1 / 2 : ℝ) 2).real (Set.Ici (1 / 2 : ℝ)) = 1 := by
  rw [witness_pareto (1 / 2 : ℝ) le_rfl]
  norm_num

private def unaryOffspring : BGW.LocallyFinite.Address → ℕ
  | [] => 1
  | j :: u => if j = 1 then unaryOffspring u else 0

private theorem unaryOffspring_canonical : BGW.LocallyFinite.Canonical unaryOffspring := by
  intro u
  induction u with
  | nil =>
    intro j hj
    by_cases hj1 : j = 1
    · subst j
      simp [unaryOffspring] at hj
    · simp [unaryOffspring, hj1]
  | cons k u ih =>
    intro j hj
    by_cases hk : k = 1
    · subst k
      change unaryOffspring (u ++ [j]) = 0
      apply ih j
      simpa [unaryOffspring] using hj
    · simp [unaryOffspring, hk]

private def unaryTree : BGW.LocallyFinite.Tree := ⟨unaryOffspring, unaryOffspring_canonical⟩

private theorem unaryTree_degree : BGW.LocallyFinite.degree unaryTree = 1 := by
  simp [BGW.LocallyFinite.degree, unaryTree, unaryOffspring]

private theorem unaryTree_child : BGW.LocallyFinite.child unaryTree 1 = unaryTree := by
  apply Subtype.ext
  funext u
  simp [BGW.LocallyFinite.child, unaryTree, unaryOffspring]

private theorem unaryTree_present (n : ℕ) :
    BGW.LocallyFinite.Present unaryTree (List.replicate n 1) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨by omega, by rw [unaryTree_degree], by rwa [unaryTree_child]⟩

private theorem unaryTree_not_finite : ¬BGW.LocallyFinite.FiniteVertices unaryTree := by
  intro hf
  obtain ⟨n, hn⟩ := hf.exists_height_bound
  have hlen := hn (List.replicate (n + 1) 1) (unaryTree_present (n + 1))
  simp at hlen

private theorem decoder_finite_leaf :
    finiteTreeOrLeaf BGW.LocallyFinite.leaf = BGW.PlaneTree.leaf := by
  rw [← BGW.PlaneTree.toLocallyFinite_leaf, finiteTreeOrLeaf_toLocallyFinite]

private theorem decoder_infinite_junk : finiteTreeOrLeaf unaryTree = BGW.PlaneTree.leaf := by
  simp [finiteTreeOrLeaf, unaryTree_not_finite]

private theorem tailPlaneTreeLaw_zero (μ : PMF ℕ) :
    tailPlaneTreeLaw μ 0 =
      ProbabilityMeasure.map
        (⟨BGW.LocallyFinite.bienaymeLaw μ.toMeasure, inferInstance⟩ :
          ProbabilityMeasure BGW.LocallyFinite.Tree) finiteTreeOrLeaf := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map finiteTreeOrLeaf (tailTreeLaw μ 0).toMeasure = _
  have hevent : sizeGeEvent 0 = Set.univ := by
    ext T
    simp [sizeGeEvent]
  have hmass : BGW.LocallyFinite.bienaymeLaw μ.toMeasure (sizeGeEvent 0) ≠ 0 := by
    rw [hevent]
    simpa only [measure_univ] using (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  rw [tailTreeLaw_toMeasure μ 0 hmass, hevent, cond_univ]
  rfl

private theorem pureZero_tail_mass_zero :
    BGW.LocallyFinite.bienaymeLaw (PMF.pure 0).toMeasure (sizeGeEvent 2) = 0 := by
  have hleaf : BGW.LocallyFinite.bienaymeLaw (PMF.pure 0).toMeasure
      {BGW.LocallyFinite.leaf} = 1 := by
    rw [BGW.LocallyFinite.bienaymeLaw_leaf,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
    simp
  have hcompl : BGW.LocallyFinite.bienaymeLaw (PMF.pure 0).toMeasure
      {BGW.LocallyFinite.leaf}ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton BGW.LocallyFinite.leaf)).mpr hleaf
  apply measure_mono_null
    (μ := BGW.LocallyFinite.bienaymeLaw (PMF.pure 0).toMeasure) ?_ hcompl
  intro T hT hleafmem
  have hTeq : T = BGW.LocallyFinite.leaf := hleafmem
  subst T
  have hbad := hT
  rw [← BGW.PlaneTree.toLocallyFinite_leaf] at hbad
  change (¬BGW.LocallyFinite.FiniteVertices BGW.PlaneTree.leaf.toLocallyFinite ∨
    2 ≤ {u | BGW.LocallyFinite.Present BGW.PlaneTree.leaf.toLocallyFinite u}.ncard) at hbad
  rw [BGW.LocallyFinite.ncard_present_toLocallyFinite] at hbad
  have hfin : BGW.LocallyFinite.FiniteVertices BGW.PlaneTree.leaf.toLocallyFinite :=
    BGW.PlaneTree.leaf.finiteVertices_toLocallyFinite
  rcases hbad with hinf | hsize
  · exact hinf hfin
  · simp at hsize

private theorem pureZero_negative_control :
    (tailPlaneTreeLaw (PMF.pure 0) 2 : Measure BGW.PlaneTree) =
      Measure.dirac BGW.PlaneTree.leaf := by
  change Measure.map finiteTreeOrLeaf (tailTreeLaw (PMF.pure 0) 2).toMeasure = _
  have htail : (tailTreeLaw (PMF.pure 0) 2).toMeasure =
      Measure.dirac BGW.LocallyFinite.leaf := by
    simp [tailTreeLaw, pureZero_tail_mass_zero]
  rw [htail, Measure.map_dirac' measurable_finiteTreeOrLeaf, decoder_finite_leaf]

private theorem pureZero_size_conclusion_fails :
    ¬∀ᵐ τ ∂(tailPlaneTreeLaw (PMF.pure 0) 2 : Measure BGW.PlaneTree), 2 ≤ τ.size := by
  rw [pureZero_negative_control, ae_dirac_iff
    (measurableSet_le measurable_const measurable_from_top)]
  simp

end BGWTest.AtLeastSizeCircleNarrow
