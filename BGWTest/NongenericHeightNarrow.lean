/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.NongenericHeight
import BGW.Analysis.RegularVariation.Karamata
import BGW.LocallyFinite.Normalization
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Narrow consumer for non-generic heights

This standalone specification instantiates all five public results at a genuine subcritical
power-law law, checks the concrete prefix maximum and cutoff, and computes an atom of the
shared-offset geometric target.
-/

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.PlaneTree
open BGW.MetricMeasure GromovHausdorff

noncomputable section

local instance narrowPlaneTreeMeasurableSpace : MeasurableSpace PlaneTree := ⊤
local instance narrowPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
local instance narrowOptionPlaneTreeMeasurableSpace : MeasurableSpace (Option PlaneTree) := ⊤
local instance narrowOptionPlaneTreeMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩
local instance narrowGHMeasurableSpace : MeasurableSpace GHSpace := borel GHSpace
local instance narrowGHBorelSpace : BorelSpace GHSpace := ⟨rfl⟩

namespace NongenericHeightNarrow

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


private theorem acceptancePowerLaw_integral {p c : ℝ} (hc : 0 < c)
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
  rw [acceptancePowerLaw_integral hc hbound]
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

private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k
private local instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith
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

private theorem acceptanceOffspringA_mean :
    ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
  simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
    (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)

private theorem acceptanceOffspringA_mean_gap :
    ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      1 - (1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA) := by
  ring


private def acceptanceP : unitInterval :=
  ⟨1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA,
    sub_nonneg.mpr acceptanceOffspringA_isNongeneric.mean_lt_one.le,
    by linarith [acceptanceOffspringA_isNongeneric.mean_pos]⟩

private theorem acceptanceP_spec :
    ∫ k, (k : ℝ) ∂acceptanceOffspringA = 1 - (acceptanceP : ℝ) := by
  simp only [acceptanceP]
  ring

/-- The growing-prefix transfer holds with the prefix laws. -/
example : Tendsto (fun n : ℕ => tvDist
    ((attachedTreePrefixLaw acceptanceOffspringA n
      (nongenericHeightBranchCutoff acceptanceP n)).map attachedTreePrefixMaxHeight)
    ((iidAttachedTreeLaw acceptanceOffspringA
      (nongenericHeightBranchCutoff acceptanceP n)).map attachedTreePrefixMaxHeight))
    atTop (𝓝 0) :=
  nongeneric_attachedPrefixMaxHeight_tvDist acceptanceP acceptanceOffspringA_isNongeneric
    acceptanceP_spec

/-- All four asymptotic height results accept the same non-vacuous power-law witness. -/
example :
    IsTightMeasureSet (Set.range fun n : ℕ =>
      nongenericCenteredHeightLaw acceptanceOffspringA (1 - (acceptanceP : ℝ)) n) := by
  exact nongeneric_height_log_concentration acceptanceP acceptanceOffspringA_isNongeneric
    acceptanceP_spec

example : Tendsto (fun n : ℕ =>
    (∫ t, (t.treeHeight : ℝ) ^ (3 / 2 : ℝ) ∂
      sizeConditionedPlaneTreeLaw acceptanceOffspringA n) /
      (nongenericHeightLogNorm (1 - (acceptanceP : ℝ)) n) ^ (3 / 2 : ℝ))
    atTop (𝓝 1) := by
  exact nongeneric_height_moment_asymp acceptanceP acceptanceOffspringA_isNongeneric
    acceptanceP_spec (by norm_num)

example : ¬ IsTightMeasureSet (Set.range fun n : ℕ =>
    nongenericLogScaledGHLaw acceptanceOffspringA n) := by
  exact nongeneric_logScaled_gh_notTight acceptanceP acceptanceOffspringA_isNongeneric
    acceptanceP_spec

private def acceptanceTime : Fin 2 → ℝ := ![1 / 3, 2 / 3]

private theorem acceptanceTime_strictMono : StrictMono acceptanceTime := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [acceptanceTime] at *

example (f : BoundedContinuousFunction (Fin 2 → ℕ) ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂
      nongenericHeightVectorLaw acceptanceOffspringA acceptanceTime n) atTop
      (𝓝 (∫ x, f x ∂nongenericSharedGeometricHeightLaw acceptanceP 2)) := by
  apply nongeneric_height_fdd acceptanceP acceptanceOffspringA_isNongeneric acceptanceP_spec
  · intro j
    fin_cases j <;> norm_num [acceptanceTime]
  · intro j
    fin_cases j <;> norm_num [acceptanceTime]
  · exact acceptanceTime_strictMono

private def halfP : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The selected prefix cutoff is two at `p = 1/2, n = 8`, and zero initially. -/
example : nongenericHeightBranchCutoff halfP 0 = 0 ∧
    nongenericHeightBranchCutoff halfP 8 = 2 := by
  constructor
  · simp [nongenericHeightBranchCutoff, attachedForestCutoff]
  · change ⌊(1 / 2 : ℝ) * (1 / 2) * (8 : ℝ)⌋₊ = 2
    rw [show (1 / 2 : ℝ) * (1 / 2) * 8 = (2 : ℕ) by norm_num, Nat.floor_natCast]

/-- A present positive-height tree dominates an absent slot in the prefix maximum. -/
example : attachedTreePrefixMaxHeight (fun j : Fin 2 =>
    if j = 0 then some (PlaneTree.node [PlaneTree.leaf]) else none) = 1 := by decide

/-- Two coordinates pay the same zeroth offset and distinct independent innovations. -/
example : nongenericSharedGeometricHeightLaw halfP 2 =
    (Measure.pi fun _ : Fin 3 => geometricMeasure halfP).map
      (fun e => ![1 + e 0 + e 1, 1 + e 0 + e 2]) := by
  change (Measure.pi fun _ : Fin 3 => geometricMeasure halfP).map
      (fun e (j : Fin 2) => 1 + e 0 + e j.succ) = _
  congr 1
  funext e j
  fin_cases j <;> rfl

/-- At `(1,1)`, all three independent zero-based geometrics vanish, giving mass `1/8`. -/
example : nongenericSharedGeometricHeightLaw halfP 2
    {fun _ : Fin 2 => 1} = ENNReal.ofReal (1 / 8) := by
  let F : (Fin (2 + 1) → ℕ) → (Fin 2 → ℕ) := fun e j => 1 + e 0 + e j.succ
  have hpre : F ⁻¹' {fun _ : Fin 2 => 1} = {fun _ : Fin (2 + 1) => 0} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, F]
    constructor
    · intro he
      funext i
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      change 1 + e 0 + e 1 = 1 at h0
      change 1 + e 0 + e 2 = 1 at h1
      have hzero : e 0 = 0 := by omega
      have hone : e 1 = 0 := by omega
      have htwo : e 2 = 0 := by omega
      fin_cases i
      · exact hzero
      · exact hone
      · exact htwo
    · intro he
      subst e
      funext j
      fin_cases j <;> rfl
  rw [nongenericSharedGeometricHeightLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _), hpre, Measure.pi_singleton]
  have hp : halfP ≠ 0 := by
    intro h
    have hval : (halfP : ℝ) = 0 := congrArg Subtype.val h
    change (1 / 2 : ℝ) = 0 at hval
    norm_num at hval
  simp only [geometricMeasure_singleton hp, pow_zero, one_mul]
  rw [Fin.prod_const]
  change ENNReal.ofReal (1 / 2 : ℝ) ^ 3 = _
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  norm_num

end NongenericHeightNarrow

end

end BGW.LocallyFinite
