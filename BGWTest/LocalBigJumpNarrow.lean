/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
import BGW.Analysis.RegularVariation.Karamata
import BGW.Probability.OneLargeJump.LocalBigJump
import BGW.Probability.RandomWalk.LatticeConcentration
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.AbstractLocalLimit
import BGW.StableTrees.Scalar.Density
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Narrow checks for the non-generic random-jump bridge
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open BGW.Probability.BridgeConvergence (driftPath linearPath)
open BGW.Skorokhod

noncomputable section

/-- `oneJumpPath 2 (1/2)` is `0` before and `2` from time `1/2` on. -/
private theorem acceptance_oneJumpPath_values :
    oneJumpPath 2 (1 / 2) ⟨1 / 4, by norm_num, by norm_num⟩ = 0 ∧
      oneJumpPath 2 (1 / 2) ⟨1 / 2, by norm_num, by norm_num⟩ = 2 ∧
      oneJumpPath 2 (1 / 2) ⟨3 / 4, by norm_num, by norm_num⟩ = 2 := by
  norm_num [oneJumpPath_apply]

/-- `finStepPath 2 1 ![3, -1]` takes the values `0`, `3`, `2` at times `1/4`, `1/2`, `1`. -/
private theorem acceptance_finStepPath_values :
    finStepPath 2 1 ![3, -1] ⟨1 / 4, by norm_num, by norm_num⟩ = 0 ∧
      finStepPath 2 1 ![3, -1] ⟨1 / 2, by norm_num, by norm_num⟩ = 3 ∧
      finStepPath 2 1 ![3, -1] ⟨1, by norm_num, by norm_num⟩ = 2 := by
  norm_num [finStepPath_apply, Fin.sum_univ_two, Finset.sum_filter]

/-- The zero-size random-jump bridge is the Dirac mass at the zero path. -/
private theorem acceptance_oneJumpBridgeLaw_zero :
    (oneJumpBridgeLaw 0 : Measure (D 1 ℝ)) = Measure.dirac (oneJumpPath 0 0) := by
  rw [oneJumpBridgeLaw_toMeasure]
  have h : (fun v : unitInterval => oneJumpPath 0 v) = fun _ => oneJumpPath 0 0 := by
    funext v
    apply BGW.Skorokhod.ext
    simp
  rw [h]
  simp

/-- The drift-corrected midpoint jump has the expected three hand-check values. -/
private theorem acceptance_driftPath_values (γ : ℝ) :
    driftPath γ (oneJumpPath γ (1 / 2)) ⟨1 / 4, by norm_num, by norm_num⟩ = -γ / 4 ∧
      driftPath γ (oneJumpPath γ (1 / 2)) ⟨3 / 4, by norm_num, by norm_num⟩ = γ / 4 ∧
      driftPath γ (oneJumpPath γ (1 / 2)) ⟨1, by norm_num, by norm_num⟩ = 0 := by
  constructor
  · norm_num [driftPath, linearPath, oneJumpPath_apply, BGW.Skorokhod.ofContinuous]
    ring
  constructor
  · norm_num [driftPath, linearPath, oneJumpPath_apply, BGW.Skorokhod.ofContinuous]
    ring
  · norm_num [driftPath, linearPath, oneJumpPath_apply, BGW.Skorokhod.ofContinuous]

/-- A size-two jump has occurred by time `1/2` with probability `1/2`. -/
private theorem acceptance_oneJumpBridgeLaw_event_mass :
    (oneJumpBridgeLaw 2 : Measure (D 1 ℝ))
      {p | p ⟨1 / 2, by norm_num, by norm_num⟩ = 2} = 1 / 2 := by
  let t : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmeas : MeasurableSet {p : D 1 ℝ | p t = 2} :=
    (measurable_eval (T := 1) (E := ℝ) t) measurableSet_eq
  change (oneJumpBridgeLaw 2 : Measure (D 1 ℝ)) {p | p t = 2} = 1 / 2
  have hf : Measurable (fun v : unitInterval => oneJumpPath 2 v) :=
    (measurable_oneJumpPath 2).comp measurable_subtype_coe
  rw [oneJumpBridgeLaw_toMeasure, Measure.map_apply hf hmeas]
  have hpre : (fun v : unitInterval => oneJumpPath 2 v) ⁻¹' {p : D 1 ℝ | p t = 2} =
      Set.Iic ⟨1 / 2, by norm_num, by norm_num⟩ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, oneJumpPath_apply, Set.mem_Iic,
      Subtype.coe_le_coe]
    by_cases h : v ≤ t
    · simp only [h, ↓reduceIte, true_iff]
      change v ≤ t
      exact h
    · have h' : t < v := lt_of_not_ge h
      simp only [h, ↓reduceIte, OfNat.zero_ne_ofNat, false_iff, not_le]
      change t < v
      exact h'
  rw [hpre, unitInterval.volume_Iic]
  change ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The terminal finite-path sum is scaled by `b = 2`. -/
private theorem acceptance_finStepPath_scaled_terminal :
    finStepPath 2 2 ![3, -1] ⟨1, by norm_num, by norm_num⟩ = 1 := by
  norm_num [finStepPath_apply, Fin.sum_univ_two, Finset.sum_filter]

private theorem acceptance_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 1) ≤ 1 + 1 / s := by
  apply Real.tsum_le_of_sum_range_le (fun j => Real.rpow_nonneg (by positivity) _)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
      have hshift : ∀ M : ℕ,
          (∑ j ∈ Finset.range M, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
            ∑ q ∈ Finset.Ioc 1 (M + 1), (q : ℝ) ^ (-s - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega : 1 ≤ M + 1)]
      calc
        (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-s - 1)) =
            ((0 : ℝ) + 1) ^ (-s - 1) +
              ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1) := by
          rw [Finset.sum_range_succ', add_comm (((0 : ℝ) + 1) ^ (-s - 1))]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
          · norm_num
        _ = 1 + ∑ q ∈ Finset.Ioc 1 (N + 1), (q : ℝ) ^ (-s - 1) := by
          rw [hshift]
          norm_num
        _ ≤ 1 + (1 : ℝ) ^ (-s) / s := by
          simpa only [Nat.cast_one] using add_le_add (le_refl (1 : ℝ))
            (BGW.Analysis.RegularVariation.sum_Ioc_rpow_neg_le hs le_rfl (N + 1))
        _ = 1 + 1 / s := by norm_num

private def acceptancePowerLaw (p c : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k

private theorem acceptance_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])

private theorem acceptancePowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]

private theorem acceptancePowerLaw_apply (p c : ℝ) (k : ℕ) :
    acceptancePowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  classical
  simp only [acceptancePowerLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((i : ℝ) ^ (-p) / c)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by
      dsimp only [f]
      simp only [ite_true, mul_one]
      split_ifs <;> rfl

private theorem acceptancePowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptancePowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp [w, hk, hbound]
    · simp only [w, hk, ↓reduceIte, g]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g, Real.zero_rpow (by linarith : -p ≠ 0)], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by
        rw [acceptancePowerLaw_tsum_tail hp]
        simp [w]
  refine ⟨?_⟩
  change (Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k) Set.univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by
      rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one


/-- The hypothesis `p > 1` ensures summability of the normalization series. -/
@[nolint unusedArguments]
private theorem acceptancePowerLaw_integral {p c : ℝ} (_hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [acceptancePowerLaw, integral_sum_dirac (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      else ENNReal.ofReal ((k : ℝ) ^ (-p) / c))
    (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring

private theorem acceptancePowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  have hp1 : 1 < p := by linarith
  rw [acceptancePowerLaw_integral hp1 hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) := by
      have hs := (acceptance_shifted_summable (p := p - 1) (by linarith)).div_const c
      simpa only [show -(p - 1) = -p + 1 by ring] using hs
    have hshift_term (k : ℕ) : ((k + 1 : ℕ) : ℝ) * g (k + 1) =
        ((k : ℝ) + 1) ^ (-p + 1) / c := by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => (hshift_term k).symm)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) =
        ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1) / c := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ = _ := tsum_div_const

private theorem acceptancePowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) :
    (acceptancePowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, acceptancePowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le

/-- Offspring law of example A: `μ_k = k^{-5/2}/4` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k

/-- Offspring law of example B: `μ_k = k^{-4}/2` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringB : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2)
    else ENNReal.ofReal ((k : ℝ) ^ (-(4 : ℝ)) / 2)) • Measure.dirac k

private instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

private instance acceptanceOffspringB_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringB := by
  change IsProbabilityMeasure (acceptancePowerLaw 4 2)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Example A satisfies `(H_{3/2})` with `L ≡ 1/4` (infinite variance). -/
private theorem acceptanceOffspringA_isNongeneric :
    IsNongenericLaw acceptanceOffspringA (3 / 2) (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
    simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 / 2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringA := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw (5 / 2) 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

/-- Example B satisfies `(H_3)` with `L ≡ 1/2` (finite variance). -/
private theorem acceptanceOffspringB_isNongeneric :
    IsNongenericLaw acceptanceOffspringB 3 (fun _ => 1 / 2) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 4 2) = _
    simpa only [show -(4 : ℝ) + 1 = -(3 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 4) (c := 2) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringB := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 4 2).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 : ℝ) = 4 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

/-- Example A: `eq:estimee` at every linear threshold. -/
private theorem acceptanceOffspringA_estimee :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => centeredIncrementLaw acceptanceOffspringA γ).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (centeredIncrementLaw acceptanceOffspringA γ).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  dsimp only
  apply acceptanceOffspringA_isNongeneric.window_sum_ratio_linear (γ :=
    1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA)
  ring

/-- Example B: `eq:estimee` at every linear threshold. -/
private theorem acceptanceOffspringB_estimee :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => centeredIncrementLaw acceptanceOffspringB γ).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (centeredIncrementLaw acceptanceOffspringB γ).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  dsimp only
  apply acceptanceOffspringB_isNongeneric.window_sum_ratio_linear (γ :=
    1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB)
  ring

/-- Example A: `thm:AL` at every linear threshold. -/
private theorem acceptanceOffspringA_al_linear :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          centeredIncrementLaw acceptanceOffspringA γ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) =>
          centeredIncrementLaw acceptanceOffspringA γ) ≤ τ := by
  dsimp only
  apply acceptanceOffspringA_isNongeneric.tvDist_swapDrop_linear (γ :=
    1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA)
  ring

/-- Example A: ordered bridge deletion and `prop:invGW` with `γ = 1 - m`. -/
private theorem acceptanceOffspringA_invariance :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    Tendsto (fun n : ℕ => tvDist ((bridgeCountsLaw acceptanceOffspringA n).map
        (deletedIncrements n))
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw acceptanceOffspringA)) atTop (𝓝 0) ∧
    ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ, Tendsto (fun n : ℕ =>
      ∫ ω, f ω ∂((bridgeCountsLaw acceptanceOffspringA n).map
        (fun c => finStepPath n n (fun i => (c i : ℝ) - 1))))
      atTop (𝓝 (∫ ω, f ω
        ∂((oneJumpBridgeLaw γ : Measure (D 1 ℝ)).map (driftPath γ)))) := by
  dsimp only
  have hm : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by ring
  exact ⟨acceptanceOffspringA_isNongeneric.tendsto_tvDist_deletedIncrements,
    acceptanceOffspringA_isNongeneric.tendsto_bridgePath hm⟩

/-- Example B (finite variance): `prop:invGW`. -/
private theorem acceptanceOffspringB_bridge :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    ∀ f : BoundedContinuousFunction (D 1 ℝ) ℝ, Tendsto (fun n : ℕ =>
      ∫ ω, f ω ∂((bridgeCountsLaw acceptanceOffspringB n).map
        (fun c => finStepPath n n (fun i => (c i : ℝ) - 1))))
      atTop (𝓝 (∫ ω, f ω
        ∂((oneJumpBridgeLaw γ : Measure (D 1 ℝ)).map (driftPath γ)))) := by
  dsimp only
  apply acceptanceOffspringB_isNongeneric.tendsto_bridgePath (γ :=
    1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB)
  ring

/-- Example A: the AL criterion of [Kortchemski2015NongenericTrees] at the explicit threshold
`(γ/2) n`; the endpoint `γ n - 2` eventually
lies above it, so the ordered deletion bound `orderedDeleted_tvDist_le_of_al_criterion` applies
with `d = ℓ = (γ/2) n`. -/
private theorem acceptanceOffspringA_endpoint_threshold :
    let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    (∀ᶠ n : ℕ in atTop, γ / 2 * n ≤ γ * n - 2) ∧
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, γ / 2 * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          centeredIncrementLaw acceptanceOffspringA γ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) =>
          centeredIncrementLaw acceptanceOffspringA γ) ≤ τ := by
  dsimp only
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
  have hm : ∫ k, (k : ℝ) ∂acceptanceOffspringA = 1 - γ := by dsimp [γ]; ring
  have hγ : 0 < γ := by
    dsimp [γ]
    exact sub_pos.mpr acceptanceOffspringA_isNongeneric.mean_lt_one
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, γ / 2 * n ≤ γ * n - 2 := by
    have he := hlim.eventually_ge_atTop (4 / γ)
    filter_upwards [he] with n hn
    have hn' : 4 ≤ γ * (n : ℝ) := by
      calc
        4 = (4 / γ) * γ := by field_simp
        _ ≤ (n : ℝ) * γ := mul_le_mul_of_nonneg_right hn hγ.le
        _ = γ * (n : ℝ) := by ring
    nlinarith
  refine ⟨hlarge, fun τ hτ => ?_⟩
  exact acceptanceOffspringA_isNongeneric.tvDist_swapDrop_linear hm (γ / 2)
    (half_pos hγ) τ hτ

/-- Example A: the explicit-threshold AL bound gives the ordered bridge deletion bound after
rewriting with `alSwapDrop_orderedDeleted_tvDist_eq` at `(γn - 2, γn - 1]`. -/
private theorem acceptanceOffspringA_endpoint_deleted :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop,
      tvDist ((bridgeCountsLaw acceptanceOffspringA n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw acceptanceOffspringA) ≤ τ := by
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
  obtain ⟨hlarge, hlinear⟩ := acceptanceOffspringA_endpoint_threshold
  intro τ hτ
  filter_upwards [hlinear τ hτ, hlarge, eventually_gt_atTop 0] with n hn hx hn0
  specialize hn (γ * n - 2) hx
  rw [← alSwapDrop_orderedDeleted_tvDist_eq acceptanceOffspringA γ (Nat.ne_of_gt hn0)]
  have hend : γ * (n : ℝ) - 2 + 1 = γ * n - 1 := by ring
  simpa only [hend] using hn

end

end BGW.LocallyFinite

namespace BGW.Probability.OneLargeJump

open BGW.LocallyFinite (acceptance_shifted_rpow_sum_le acceptance_shifted_summable)
open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open MeasureTheory Filter
open scoped Topology BigOperators ENNReal

noncomputable section

/-- Integer law with atom `w z` at each `z`, as a sum of Dirac masses. -/
private def acceptanceAtomLaw (w : ℤ → ℝ≥0∞) : Measure ℤ :=
  Measure.sum fun z : ℤ => w z • Measure.dirac z

/-- Step law of example A: the atom at step `z ≥ 0` has mass `(z+1)^(-5/2)/4`; step `-1`
gets the remaining mass. -/
private def acceptanceStepA : Measure ℤ :=
  acceptanceAtomLaw fun z =>
    if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-(5 / 2 : ℝ)) / 4) else 0

/-- Step law of example `B` (`θ = 3`, finite variance): offspring `μ_k = k^{-4}/2`. -/
private def acceptanceStepB : Measure ℤ :=
  acceptanceAtomLaw fun z =>
    if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2)
    else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-(4 : ℝ)) / 2) else 0

/-- Step law of example `C` (`θ = 2`, boundary case): offspring `μ_k = k^{-3}/2`. -/
private def acceptanceStepC : Measure ℤ :=
  acceptanceAtomLaw fun z =>
    if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2)
    else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-(3 : ℝ)) / 2) else 0


private theorem acceptanceAtomLaw_apply (w : ℤ → ℝ≥0∞) (z : ℤ) :
    acceptanceAtomLaw w {z} = w z := by
  classical
  rw [acceptanceAtomLaw, Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
  · simp [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton z)]
  · intro j hj
    simp [hj, Measure.dirac_apply' _ (measurableSet_singleton z)]

private theorem acceptance_power_step_prob {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptanceAtomLaw fun z =>
      if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-p) / c) else 0) := by
  let g : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ (-p) / c
  let b : ℝ := 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
  let w : ℤ → ℝ≥0∞ := fun z => if z = -1 then ENNReal.ofReal b
    else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-p) / c) else 0
  change IsProbabilityMeasure (acceptanceAtomLaw w)
  constructor
  simp only [acceptanceAtomLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  let e := Equiv.intEquivNatSumNat.symm
  rw [← e.tsum_eq w]
  have hts := Summable.tsum_sum (f := fun z : ℕ ⊕ ℕ => w (e z))
    (ENNReal.summable (f := fun j : ℕ => w (e (Sum.inl j))))
    (ENNReal.summable (f := fun j : ℕ => w (e (Sum.inr j))))
  change (∑' z : ℕ ⊕ ℕ, w (e z)) = 1
  rw [hts]
  have hnat (j : ℕ) : w (e (Sum.inl j)) = ENNReal.ofReal (g j) := by
    change w (j : ℤ) = _
    have hn : (j : ℤ) ≠ -1 := by omega
    simp [w, g, hn]
  have hneg : (∑' j : ℕ, w (e (Sum.inr j))) = ENNReal.ofReal b := by
    rw [tsum_eq_single 0]
    · rfl
    · intro j hj
      change w (Int.negSucc j) = 0
      have h₁ : Int.negSucc j ≠ -1 := by omega
      have h₂ : ¬ (0 : ℤ) ≤ Int.negSucc j := by omega
      simp [w, h₁, h₂]
  rw [hneg]
  simp_rw [hnat]
  have hg : ∀ j : ℕ, 0 ≤ g j := fun _ => by dsimp [g]; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hg ((acceptance_shifted_summable hp).div_const _),
    ← ENNReal.ofReal_add (tsum_nonneg hg) (sub_nonneg.mpr hbound)]
  simp [g, tsum_div_const]

private theorem acceptance_power_step_regVary {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    IsLocalRegVaryStepLaw (acceptanceAtomLaw fun z =>
      if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-p) / c) else 0)
      (p - 1) (fun _ => 1 / c) := by
  let w : ℤ → ℝ≥0∞ := fun z =>
    if z = -1 then ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else if 0 ≤ z then ENNReal.ofReal (((z : ℝ) + 1) ^ (-p) / c) else 0
  change IsLocalRegVaryStepLaw (acceptanceAtomLaw w) (p - 1) (fun _ => 1 / c)
  refine ⟨by linarith, ?_, fun _ _ => one_div_pos.mpr hc, measurable_const, ?_, ?_⟩
  · rw [acceptanceAtomLaw, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z < -1
    · have h₁ : z ≠ -1 := ne_of_lt hz
      have h₂ : ¬ (0 : ℤ) ≤ z := by omega
      simp [w, h₁, h₂]
    · rw [Measure.smul_apply, Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
      simp [hz]
  · intro x _
    simp [hc.ne']
  · have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hadd' : Tendsto (fun j : ℕ => (1 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    have hadd : Tendsto (fun j : ℕ => (1 : ℝ) + (j : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero] using hadd'
    have hlim : Tendsto (fun j : ℕ => (1 + (j : ℝ)⁻¹) ^ (-p)) atTop (𝓝 1) := by
      simpa only [add_zero, Real.one_rpow] using
        hadd.rpow_const (x := (1 : ℝ)) (p := -p) (Or.inl one_ne_zero)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    have hjn : (j : ℤ) ≠ -1 := by omega
    have hnonneg : 0 ≤ ((j : ℝ) + 1) ^ (-p) / c := by positivity
    rw [measureReal_def, acceptanceAtomLaw_apply]
    simp only [w, hjn, ite_false, Int.natCast_nonneg, ite_true, Int.cast_natCast,
      ENNReal.toReal_ofReal hnonneg]
    rw [show (1 : ℝ) + (p - 1) = p by ring,
      show 1 + (j : ℝ)⁻¹ = ((j : ℝ) + 1) / j by field_simp,
      Real.div_rpow (by positivity) hj'.le, Real.rpow_neg hj'.le]
    field_simp [(Real.rpow_pos_of_pos hj' p).ne', hc.ne']

private instance acceptanceStepA_isProbabilityMeasure : IsProbabilityMeasure acceptanceStepA := by
  apply acceptance_power_step_prob (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

private instance acceptanceStepB_isProbabilityMeasure : IsProbabilityMeasure acceptanceStepB := by
  apply acceptance_power_step_prob (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Example `A` is locally regularly varying with `θ = 3/2` and constant `L = 1/4`. -/
private theorem acceptanceStepA_isLocalRegVary :
    IsLocalRegVaryStepLaw acceptanceStepA (3 / 2) (fun _ => 1 / 4) := by
  convert acceptance_power_step_regVary (p := 5 / 2) (c := 4) (by norm_num) (by norm_num)
    using 1 <;> norm_num [acceptanceStepA]

/-- Example `B` is locally regularly varying with `θ = 3` and constant `L = 1/2`. -/
private theorem acceptanceStepB_isLocalRegVary :
    IsLocalRegVaryStepLaw acceptanceStepB 3 (fun _ => 1 / 2) := by
  convert acceptance_power_step_regVary (p := 4) (c := 2) (by norm_num) (by norm_num)
    using 1 <;> norm_num [acceptanceStepB]

/-- Example `C` is locally regularly varying with `θ = 2` and constant `L = 1/2`. -/
private theorem acceptanceStepC_isLocalRegVary :
    IsLocalRegVaryStepLaw acceptanceStepC 2 (fun _ => 1 / 2) := by
  convert acceptance_power_step_regVary (p := 3) (c := 2) (by norm_num) (by norm_num)
    using 1 <;> norm_num [acceptanceStepC]

/-- `eq:estimee` and `thm:AL` at linear thresholds for example `A` (infinite variance). -/
private theorem acceptanceStepA_linear :
    let γ : ℝ := -∫ z, (z : ℝ) ∂acceptanceStepA
    (∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => acceptanceStepA.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (acceptanceStepA.map (fun z : ℤ => (z : ℝ) + γ)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ) ∧
    (∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          acceptanceStepA.map (fun z : ℤ => (z : ℝ) + γ))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => acceptanceStepA.map (fun z : ℤ => (z : ℝ) + γ))
          ≤ τ) := by
  exact ⟨acceptanceStepA_isLocalRegVary.window_sum_ratio_linear (by simp),
    acceptanceStepA_isLocalRegVary.tvDist_swapDrop_linear (by simp)⟩

/-- `eq:estimee` and `thm:AL` at linear thresholds for example `B` (finite variance, `θ = 3`). -/
private theorem acceptanceStepB_linear :
    let γ : ℝ := -∫ z, (z : ℝ) ∂acceptanceStepB
    (∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => acceptanceStepB.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (acceptanceStepB.map (fun z : ℤ => (z : ℝ) + γ)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ) ∧
    (∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n =>
          acceptanceStepB.map (fun z : ℤ => (z : ℝ) + γ))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => acceptanceStepB.map (fun z : ℤ => (z : ℝ) + γ))
          ≤ τ) := by
  exact ⟨acceptanceStepB_isLocalRegVary.window_sum_ratio_linear (by simp),
    acceptanceStepB_isLocalRegVary.tvDist_swapDrop_linear (by simp)⟩

/-- Exclusion from the moderate theorem: every local regular-variation bundle of example `B`
(finite variance) or example `C` (`θ = 2`, infinite variance) has `¬ θ < 2`. -/
private theorem acceptance_moderate_excluded {θ : ℝ} {L : ℝ → ℝ} :
    (IsLocalRegVaryStepLaw acceptanceStepB θ L → ¬ θ < 2) ∧
      (IsLocalRegVaryStepLaw acceptanceStepC θ L → ¬ θ < 2) := by
  constructor
  · intro h
    have he := h.index_eq acceptanceStepB_isLocalRegVary
    linarith
  · intro h
    have he := h.index_eq acceptanceStepC_isLocalRegVary
    linarith

/-- The integer walk measure is the pushforward of product measure under the coordinate sum. -/
private theorem acceptance_intWalk_eq_map_sum (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℕ) :
    intWalk ν m = (Measure.pi (fun _ : Fin m => ν)).map (fun ω => ∑ i, ω i) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
    rfl
  | succ m ih =>
    rw [intWalk, Measure.conv, ih]
    have hpres := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
    have hW : Measure.pi (fun _ : Fin (m + 1) => ν) =
        (ν.prod (Measure.pi (fun _ : Fin m => ν))).map
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℤ) 0).symm := by
      rw [← hpres.symm.map_eq]
    have hprod : ((Measure.pi (fun _ : Fin m => ν)).map (fun ω => ∑ i, ω i)).prod ν =
        ((Measure.pi (fun _ : Fin m => ν)).prod ν).map (Prod.map (fun ω => ∑ i, ω i) id) := by
      rw [← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id]
    rw [hW, Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hprod,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
      ← Measure.prod_swap, Measure.map_map (measurable_of_countable _)
        (measurable_of_countable _)]
    congr 1
    funext p
    simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.map,
      Prod.fst_swap, Prod.snd_swap, id]
    rw [Fin.sum_univ_succAbove _ 0]
    simp [Fin.insertNthEquiv, add_comm]


private theorem acceptance_real_sum_mass (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | ∑ i, y i ∈ E} =
      (intWalk ν n).real {z | (z : ℝ) + (n : ℝ) * γ ∈ E} := by
  let f : ℤ → ℝ := fun z => (z : ℝ) + γ
  have hf : Measurable f := measurable_of_countable _
  have hF : Measurable (fun (z : Fin n → ℤ) i => f (z i)) :=
    measurable_pi_iff.mpr fun i => hf.comp (measurable_pi_apply i)
  have hS : MeasurableSet {y : Fin n → ℝ | ∑ i, y i ∈ E} := hE.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  change (Measure.pi fun _ : Fin n => ν.map f).real _ = _
  rw [← Measure.pi_map_pi (fun _ : Fin n => hf.aemeasurable),
    map_measureReal_apply hF hS, acceptance_intWalk_eq_map_sum,
    map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  congr 1
  ext z
  change (∑ i, ((z i : ℝ) + γ)) ∈ E ↔ (((∑ i, z i : ℤ) : ℝ) + (n : ℝ) * γ) ∈ E
  push_cast
  simp [Finset.sum_add_distrib, nsmul_eq_mul]

private theorem acceptanceStepA_span_one : HasSpan acceptanceStepA 1 := by
  let L : ℝ → ℝ := fun x => ((1 / 4 : ℝ) / x ^ (1 + (3 / 2 : ℝ))) * x ^ (2 : ℕ)
  apply hasSpan_one_of_local (L := L)
  refine acceptanceStepA_isLocalRegVary.local_asymp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Set.ofPred_eq_eq_singleton]
  dsimp [L]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))]

private theorem acceptanceStepA_not_lattice : ¬ IsLatticeLaw acceptanceStepA := by
  rintro ⟨b, d, hd, hbd⟩
  exact (show ¬ d ≤ 1 by omega) (Nat.le_of_dvd (by norm_num)
    (acceptanceStepA_span_one.2.2 d ⟨b, hbd⟩))

private theorem acceptance_tight_attracted (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {θ : ℝ} {a : ℕ → ℝ} (h : IsStableAttracted ν θ (mean ν) a) :
    ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂ν)).real
        {y | A * a n < |∑ i, y i|} ≤ τ := by
  obtain ⟨Q, hQ, -, hconv⟩ := h.converges
  let _ := hQ
  let P (n : ℕ) : ProbabilityMeasure ℝ :=
    ⟨(intWalk ν n).map (fun z : ℤ => ((z : ℝ) - n * mean ν) / a n), inferInstance⟩
  let Q' : ProbabilityMeasure ℝ := ⟨Q, hQ⟩
  have hP : Tendsto P atTop (𝓝 Q') := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    hconv
  have hcompact := hP.isCompact_insert_range
  have hc : IsCompact (closure (Set.range P)) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hcompact.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hc
  have hT : IsTightMeasureSet (Set.range fun n => (P n : Measure ℝ)) := by
    apply ht.subset
    rintro _ ⟨n, rfl⟩
    exact ⟨P n, ⟨n, rfl⟩, rfl⟩
  intro τ hτ
  have htail := (tendsto_measure_norm_gt_of_isTightMeasureSet hT).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hτ))
  obtain ⟨A, hA⟩ := htail.exists
  change (⨆ μ ∈ Set.range fun n => (P n : Measure ℝ), μ {x | A < ‖x‖}) <
    ENNReal.ofReal τ at hA
  obtain ⟨N, hN⟩ := h.pos
  refine ⟨A, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : (P n : Measure ℝ).real {x | A < |x|} ≤ τ := by
    have hh : (P n : Measure ℝ) {x | A < ‖x‖} ≤
        ⨆ μ ∈ Set.range fun n => (P n : Measure ℝ), μ {x | A < ‖x‖} :=
      le_iSup_of_le (P n : Measure ℝ) (le_iSup_of_le ⟨n, rfl⟩ le_rfl)
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh.trans hA.le)
    rw [ENNReal.toReal_ofReal hτ.le] at hr
    have hr' : (P n : Measure ℝ).real {x | A < ‖x‖} ≤ τ := by
      exact hr
    simpa only [Real.norm_eq_abs] using hr'
  have hset : MeasurableSet {x : ℝ | A * a n < |x|} :=
    measurableSet_lt measurable_const (by fun_prop)
  change (Measure.pi fun _ : Fin n => ν.map
    (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂ν)).real
    {y | ∑ i, y i ∈ {x | A * a n < |x|}} ≤ τ
  rw [acceptance_real_sum_mass ν (-∫ z, (z : ℝ) ∂ν) n hset]
  change ((intWalk ν n).map (fun z : ℤ => ((z : ℝ) - n * mean ν) / a n)).real
    {x | A < |x|} ≤ τ at he
  rw [map_measureReal_apply (measurable_of_countable _)
    (measurableSet_lt measurable_const (by fun_prop))] at he
  refine le_of_eq_of_le ?_ he
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_div, abs_of_pos (hN n hn)]
  rw [lt_div_iff₀ (hN n hn), mean, sub_eq_add_neg, mul_neg]

private theorem acceptance_window_mass (ν : Measure ℤ) [IsProbabilityMeasure ν] (γ : ℝ)
    (n : ℕ) (x : ℝ) :
    (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} =
      intWalkProb ν n (⌊x - (n : ℝ) * γ⌋ + 1) := by
  rw [acceptance_real_sum_mass ν γ n measurableSet_Ioc, intWalkProb]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hh⟩
    have h : ⌊x - (n : ℝ) * γ⌋ = z - 1 := Int.floor_eq_iff.mpr (by
      constructor <;> push_cast <;> linarith)
    omega
  · rintro rfl
    have hl := Int.lt_floor_add_one (x - (n : ℝ) * γ)
    have hh := Int.floor_le (x - (n : ℝ) * γ)
    push_cast
    exact ⟨by linarith, by linarith⟩

/-- Tightness and unit-window concentration at the canonical norming for example A. -/
private theorem acceptanceStepA_canonical_scale :
    let a := norming acceptanceStepA (3 / 2)
    Tendsto a atTop atTop ∧
      (∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
        (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | A * a n < |∑ i, y i|} ≤ τ) ∧
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ C / a n) := by
  let a := norming acceptanceStepA (3 / 2)
  let hν := acceptanceStepA_isLocalRegVary
  have hθ1 : 1 < (3 / 2 : ℝ) := by norm_num
  have hθ2 : (3 / 2 : ℝ) < 2 := by norm_num
  have ha : IsStableAttracted acceptanceStepA (3 / 2) (mean acceptanceStepA) a :=
    CanonicalAttraction.isStableAttracted_of_regVary_tail hν.skipFree hν.integrable
      hθ1 hθ2 hν.tail_isRegVaryAtTop
  have htop : Tendsto a atTop atTop := by
    dsimp [a]
    rw [LaplaceExpansion.norming_eq_tailNorming hν.skipFree hθ1 hθ2 hν.tail_isRegVaryAtTop]
    exact LaplaceExpansion.tailNorming_tendsto_atTop hθ1 hθ2 hν.tail_isRegVaryAtTop
  have hmono : Monotone a :=
    (Norming.locallimit_ii acceptanceStepA hν.skipFree hν.integrable ⟨a, ha⟩).1
  refine ⟨htop, acceptance_tight_attracted acceptanceStepA ha, ?_⟩
  obtain ⟨C, -, hC⟩ := BGW.StableTrees.Scalar.exists_stableDensity_le (α := 3 / 2)
  obtain ⟨N, hN⟩ := BGW.StableTrees.Scalar.AbstractLaw.llt_abstract acceptanceStepA
    hν.integrable acceptanceStepA_not_lattice hmono ha one_pos
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop N, htop.eventually_gt_atTop 0] with n hn hnpos
  intro x
  rw [acceptance_window_mass]
  apply (le_div_iff₀ hnpos).mpr
  let k : ℤ := ⌊x - (n : ℝ) * (-∫ z, (z : ℝ) ∂acceptanceStepA)⌋ + 1
  let z : ℝ := ((k : ℝ) - n * mean acceptanceStepA) / a n
  have he := hN n hn k
  have hmain := (abs_le.mp he).2
  change a n * intWalkProb acceptanceStepA n k -
    BGW.StableTrees.Scalar.stableDensity (3 / 2) z ≤ 1 at hmain
  change intWalkProb acceptanceStepA n k * a n ≤ C + 1
  linarith [hC z, le_abs_self (BGW.StableTrees.Scalar.stableDensity (3 / 2) z)]

/-- Example `A` admits a scale tending to infinity with tight centred sums and a uniform
unit-window concentration bound at that scale. -/
private theorem acceptanceStepA_scale :
    ∃ a : ℕ → ℝ, Tendsto a atTop atTop ∧
      (∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
        (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | A * a n < |∑ i, y i|} ≤ τ) ∧
      (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ C / a n) := by
  exact ⟨norming acceptanceStepA (3 / 2), acceptanceStepA_canonical_scale⟩

/-- Moderate ratio and swap-and-drop TV bounds for example `A` at `d_n = a_n log n`, given the
two probabilistic scale inputs at the same `a`. -/
private theorem acceptanceStepA_moderate {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => acceptanceStepA.map
        (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
        {y | A * a n < |∑ i, y i|} ≤ τ)
    (hconc : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      (Measure.pi fun _ : Fin n => acceptanceStepA.map
        (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
        {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} ≤ C / a n) :
    (∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a n * Real.log n ≤ x →
      |(Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ) ∧
    (∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a n * Real.log n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)) ≤ τ) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => a n * Real.log n / a n) atTop atTop := by
    apply hlog.congr'
    filter_upwards [haTop.eventually_gt_atTop 0] with n hn
    field_simp
  exact ⟨acceptanceStepA_isLocalRegVary.window_sum_ratio_moderate (by norm_num)
      (by simp) haTop htight hconc hd,
    acceptanceStepA_isLocalRegVary.tvDist_swapDrop_moderate (by norm_num)
      (by simp) haTop htight hconc hd⟩


/-- Both moderate conclusions at the same canonical norming for example A. -/
private theorem acceptanceStepA_canonical_moderate :
    let a := norming acceptanceStepA (3 / 2)
    (∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a n * Real.log n ≤ x →
      |(Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * (acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)).real
          (Set.Ioc x (x + 1))) - 1| ≤ τ) ∧
    (∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, a n * Real.log n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA))
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => acceptanceStepA.map
          (fun z : ℤ => (z : ℝ) + -∫ z, (z : ℝ) ∂acceptanceStepA)) ≤ τ) := by
  obtain ⟨haTop, htight, hconc⟩ := acceptanceStepA_canonical_scale
  exact acceptanceStepA_moderate haTop htight hconc


end

end BGW.Probability.OneLargeJump
