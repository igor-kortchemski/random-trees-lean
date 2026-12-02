/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.ArmendarizLoulakis
import BGW.StableTrees.IndexOne.BergerWindow
import BGW.StableTrees.IndexOne.BergerLocalLimit
public import BGW.Probability.OneLargeJump.ArmendarizLoulakisCentered

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Centered maximum-deletion total variation

This module supplies the centered residual estimates behind Proposition 4.1 of
[KortchemskiRichier2020]. The fixed endpoint is `-2`, the residual centre is the floor of the
truncated centering, and the residual scale is the stable norming. Unit intervals under the
translated integer law are reduced to their unique integer atoms, and the fixed real endpoint
window is reduced to the integer endpoint event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.OneLargeJump.ArmendarizLoulakis
open BGW.Analysis.RegularVariation

/-- The integer residual centre `q_n = ⌊truncCentering ν a n⌋`. This total definition uses
the totalized truncated integral for arbitrary measures; at `n = 0` the centre is zero. -/
noncomputable def deletedResidualCentre (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : ℤ :=
  ⌊truncCentering ν a n⌋

/-- The moving reference atom `z_n = -q_n-1`, with no Euler-constant shift. At `n = 0` it is
`-1`, including for arbitrary measures under the totalized truncated integral. -/
noncomputable def deletedResidualAtom (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) : ℤ :=
  -deletedResidualCentre ν a n - 1

/-- The Berger endpoint `z_n+q_n` is exactly the sole integer in `(-2,-1]`. -/
@[simp]
theorem deletedResidualAtom_add_centre (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) :
    deletedResidualAtom ν a n + deletedResidualCentre ν a n = -1 := by
  unfold deletedResidualAtom
  omega

/-- The fixed real endpoint window contains exactly the integer `-1`. -/
private theorem integer_mem_deletedResidualWindow (s : ℤ) :
    (s : ℝ) ∈ Set.Ioc (-2) (-1) ↔ s = -1 := by
  constructor
  · intro h
    have hlo : (-2 : ℤ) < s := by exact_mod_cast h.1
    have hhi : s ≤ -1 := by exact_mod_cast h.2
    omega
  · rintro rfl
    norm_num

/-- The centered reference window has exactly the real mass of `deletedResidualAtom`. -/
theorem deletedResidual_referenceWindow (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) :
    ((translatedStepLaw ν 0)
      (Set.Ioc (-2 - (deletedResidualCentre ν a n : ℝ))
        (-2 - (deletedResidualCentre ν a n : ℝ) + 1))).toReal =
      (ν {deletedResidualAtom ν a n}).toReal := by
  change (translatedStepLaw ν 0).real _ = ν.real _
  rw [translatedStepLaw_real_Ioc]
  congr 2
  have hfloor : ⌊-2 - (deletedResidualCentre ν a n : ℝ)⌋ =
      -2 - deletedResidualCentre ν a n := by
    rw [show -2 - (deletedResidualCentre ν a n : ℝ) =
      ((-2 - deletedResidualCentre ν a n : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
  simp only [sub_zero]
  rw [hfloor]
  unfold deletedResidualAtom
  omega

/-- The shifted centered window selects `z_n + ⌊-y⌋`; for integer `y`, this is `z_n-y`. -/
theorem deletedResidual_shiftedWindow (ν : Measure ℤ) (a : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ((translatedStepLaw ν 0)
      (Set.Ioc ((-2 - (deletedResidualCentre ν a n : ℝ)) - y)
        ((-2 - (deletedResidualCentre ν a n : ℝ)) - y + 1))).toReal =
      (ν {deletedResidualAtom ν a n + ⌊-y⌋}).toReal := by
  change (translatedStepLaw ν 0).real _ = ν.real _
  rw [translatedStepLaw_real_Ioc]
  congr 2
  have hfloor : ⌊(-2 - (deletedResidualCentre ν a n : ℝ)) - y⌋ =
      -2 - deletedResidualCentre ν a n + ⌊-y⌋ := by
    rw [show (-2 - (deletedResidualCentre ν a n : ℝ)) - y =
      ((-2 - deletedResidualCentre ν a n : ℤ) : ℝ) + (-y) by push_cast; ring,
      Int.floor_intCast_add]
  simp only [sub_zero]
  rw [hfloor]
  unfold deletedResidualAtom
  omega

/-- The fixed real product window is the integer endpoint event `Σx = -1`. -/
theorem pi_sum_deletedResidualWindow (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.pi fun _ : Fin n => translatedStepLaw ν 0).real
        {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)} =
      (Measure.pi fun _ : Fin n => ν).real {y | ∑ i, y i = -1} := by
  unfold translatedStepLaw
  rw [← Measure.pi_map_pi (fun _ : Fin n => (measurable_of_countable _).aemeasurable)]
  rw [map_measureReal_apply (s := {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (-2) (-1)})
    (measurable_of_countable _) (measurableSet_Ioc.preimage (by fun_prop))]
  congr 1
  ext y
  simp only [add_zero, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← Int.cast_sum]
  exact integer_mem_deletedResidualWindow (∑ i, y i)

/-- Mean zero, skip-freeness, and a positive large atom force positive mass at `-1`. -/
private theorem atom_neg_one_pos_of_mean_zero {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    0 < ν.real {-1} := by
  by_contra hnot
  have hzeroReal : ν.real {-1} = 0 :=
    le_antisymm (le_of_not_gt hnot) measureReal_nonneg
  have hzero : ν {-1} = 0 := (measureReal_eq_zero_iff (measure_ne_top ν _)).1 hzeroReal
  have hnonneg : ∀ᵐ z : ℤ ∂ν, (0 : ℝ) ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree,
      measure_eq_zero_iff_ae_notMem.mp hzero] with z hz hzneg
    have hz1 : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
    have hzne : z ≠ -1 := by simpa using hzneg
    have hz0 : 0 ≤ z := by omega
    exact_mod_cast hz0
  have haezero : (fun z : ℤ => (z : ℝ)) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hν.integrable).1 hmean
  have hnull : ν {z : ℤ | 0 < (z : ℝ)} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [haezero] with z hz hpos
    simp only [Pi.zero_apply] at hz
    linarith
  have hrealzero : ν.real {z : ℤ | 0 < (z : ℝ)} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top ν _)).2 hnull
  have hpos : 0 < ν.real {z : ℤ | (0 : ℝ) < (z : ℝ)} := hν.tail_pos 0
  linarith

/-- The truncated mean converges to the full mean along the stable scale. -/
private theorem truncMean_tendsto_of_deleted_scale {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    Tendsto (fun n => truncMean ν (a n)) atTop (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
  let s : ℝ → Set ℤ := fun t => {z : ℤ | |(z : ℝ)| ≤ t}
  have hmono : Monotone s := by
    intro t u htu z hz
    exact hz.trans htu
  have hunion : ⋃ t, s t = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨|(z : ℝ)|, show |(z : ℝ)| ≤ |(z : ℝ)| from le_rfl⟩
  have ht : Tendsto (fun t : ℝ => ∫ z in s t, (z : ℝ) ∂ν) atTop
      (𝓝 (∫ z, (z : ℝ) ∂ν)) := by
    have hlim := tendsto_setIntegral_of_monotone (μ := ν)
      (f := fun z : ℤ => (z : ℝ)) (s := s) (fun _ => MeasurableSet.of_discrete) hmono
      (by simpa only [hunion, integrableOn_univ] using hν.integrable)
    simpa only [hunion, Measure.restrict_univ] using hlim
  have hcomp := ht.comp (hν.tendsto_scale_atTop ha)
  apply hcomp.congr'
  filter_upwards [] with n
  change (∫ z in s (a n), (z : ℝ) ∂ν) = truncMean ν (a n)
  unfold truncMean
  rw [← integral_indicator MeasurableSet.of_discrete]
  rfl

/-- For a mean-zero law, the moving atom diverges relative to the stable norming:
`z_n/a_n → +∞`. Every Berger threshold `R*a_n ≤ z_n` therefore holds eventually. -/
theorem tendsto_deletedResidualAtom_div
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    Tendsto (fun n : ℕ => (deletedResidualAtom ν a n : ℝ) / a n) atTop atTop := by
  have hB := cauchyAL_centering_div_scale hν hpos hLmeas hLsv hlocal ha
    (γ := 0) (by simpa using hmean)
  simp only [zero_mul, add_zero] at hB
  have hr := cauchyAL_a_div_scale hν hpos hLmeas hLsv hlocal ha
  have haTop := hν.tendsto_scale_atTop ha
  have hc := cauchyALScale_pos hpos (hν.summable_localModel hpos hlocal) a
  have hrpos : ∀ᶠ n : ℕ in atTop, 0 < a n / cauchyALScale L a n := by
    filter_upwards [haTop.eventually_gt_atTop 0, hc] with n ha0 hc0
    exact div_pos ha0 hc0
  have hrWithin : Tendsto (fun n : ℕ => a n / cauchyALScale L a n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr, hrpos⟩
  have hBA0 := hB.neg_mul_atTop (by norm_num) hrWithin.inv_tendsto_nhdsGT_zero
  have hBA : Tendsto (fun n : ℕ => truncCentering ν a n / a n) atTop atBot := by
    apply hBA0.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, hc] with n ha0 hc0
    simp only [Pi.inv_apply]
    field_simp [ha0.ne', hc0.ne']
  have hInvA : Tendsto (fun n : ℕ => (a n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp haTop
  have hmain : Tendsto (fun n : ℕ =>
      -(truncCentering ν a n / a n) - 1 / a n) atTop atTop := by
    simpa only [Function.comp_def, sub_eq_add_neg, one_div] using
      (tendsto_neg_atBot_atTop.comp hBA).atTop_add hInvA.neg
  refine tendsto_atTop_mono' atTop ?_ hmain
  filter_upwards [haTop.eventually_gt_atTop 0] with n ha0
  have hfloor := Int.floor_le (truncCentering ν a n)
  have hz : -truncCentering ν a n - 1 ≤ (deletedResidualAtom ν a n : ℝ) := by
    unfold deletedResidualAtom deletedResidualCentre
    push_cast
    linarith
  rw [show -(truncCentering ν a n / a n) - 1 / a n =
    (-truncCentering ν a n - 1) / a n by ring]
  exact div_le_div_of_nonneg_right hz ha0.le

/-- Fixed-endpoint centered `h26`: Berger's centered local limit ([Berger2019], Theorem 2.4)
at the moving atom `z_n`, with denominator the real mass of the reference window. -/
theorem centered_h26_of_berger
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      |((Measure.pi fun _ : Fin n => translatedStepLaw ν 0)
          {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)}).toReal /
        ((n : ℝ) * ((translatedStepLaw ν 0)
          (Set.Ioc (-2 - (deletedResidualCentre ν a n : ℝ))
            (-2 - (deletedResidualCentre ν a n : ℝ) + 1))).toReal) - 1| ≤ τ := by
  intro τ hτ
  have hminus := atom_neg_one_pos_of_mean_zero hν hmean
  obtain ⟨N, R, hberger⟩ := hν.pi_sum_local_limit hpos hLmeas hLsv hlocal hminus ha τ hτ
  have hdiv := tendsto_deletedResidualAtom_div hν hpos hLmeas hLsv hlocal ha hmean
  have haTop := hν.tendsto_scale_atTop ha
  filter_upwards [eventually_ge_atTop N, hdiv.eventually_ge_atTop R,
    haTop.eventually_gt_atTop 0] with n hn hR ha0
  have hz : R * a n ≤ (deletedResidualAtom ν a n : ℝ) :=
    (le_div_iff₀ ha0).1 hR
  have h := hberger n hn (deletedResidualAtom ν a n) hz
  change |(Measure.pi fun _ : Fin n => ν).real
    {x | ∑ i, x i = deletedResidualAtom ν a n + deletedResidualCentre ν a n} /
    ((n : ℝ) * ν.real {deletedResidualAtom ν a n}) - 1| ≤ τ at h
  have hwin : (translatedStepLaw ν 0).real
      (Set.Ioc (-2 - (deletedResidualCentre ν a n : ℝ))
        (-2 - (deletedResidualCentre ν a n : ℝ) + 1)) =
      ν.real {deletedResidualAtom ν a n} := deletedResidual_referenceWindow ν a n
  rw [deletedResidualAtom_add_centre, ← pi_sum_deletedResidualWindow, ← hwin] at h
  change |(Measure.pi fun _ : Fin n => translatedStepLaw ν 0).real
    {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)} /
    ((n : ℝ) * (translatedStepLaw ν 0).real
      (Set.Ioc (-2 - (deletedResidualCentre ν a n : ℝ))
        (-2 - (deletedResidualCentre ν a n : ℝ) + 1))) - 1| ≤ τ
  simpa only [deletedResidualCentre] using h

/-- Centered tightness of `S_{n-1}-q_n` at scale `a_n`, with no restriction on the mean. -/
theorem indexOne_deletedResidual_htight
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) :
    ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ((Measure.pi fun _ : Fin (n - 1) => translatedStepLaw ν 0)
        {r | A * a n < |∑ i, r i - (deletedResidualCentre ν a n : ℝ)|}).toReal ≤ τ := by
  intro τ hτ
  obtain ⟨K, hK, N, hbound⟩ := measureReal_pi_deviation_tight hν ha τ hτ
  refine ⟨2 * K, ?_⟩
  have hmeanLim := truncMean_tendsto_of_deleted_scale hν ha
  have hmeanBound : ∀ᶠ n : ℕ in atTop,
      |truncMean ν (a n)| ≤ |(∫ z, (z : ℝ) ∂ν)| + 1 := by
    filter_upwards [hmeanLim.eventually (Ioo_mem_nhds
      (sub_lt_self _ zero_lt_one) (lt_add_one _))] with n hn
    have hmlo := neg_abs_le (∫ z, (z : ℝ) ∂ν)
    have hmhi := le_abs_self (∫ z, (z : ℝ) ∂ν)
    rw [abs_le]
    constructor <;> linarith [hn.1, hn.2]
  have haLarge : ∀ᶠ n : ℕ in atTop,
      |(∫ z, (z : ℝ) ∂ν)| + 2 ≤ K * a n := by
    filter_upwards [(hν.tendsto_scale_atTop ha).eventually_ge_atTop
      ((|(∫ z, (z : ℝ) ∂ν)| + 2) / K)] with n hn
    have h := (div_le_iff₀ hK).1 hn
    nlinarith
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0, hmeanBound, haLarge,
    (hν.tendsto_scale_atTop ha).eventually_gt_atTop 0] with n hn hn0 ht hKa ha0
  have hsrc := hbound n hn (n - 1) (Nat.sub_le n 1)
  have hn1 : 1 ≤ n := hn0
  have hcorr : |(deletedResidualCentre ν a n : ℝ) -
      ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)| ≤ |truncMean ν (a n)| + 1 := by
    have hfloorLo := Int.floor_le (truncCentering ν a n)
    have hfloorHi := Int.lt_floor_add_one (truncCentering ν a n)
    have hid : (deletedResidualCentre ν a n : ℝ) -
        ((n - 1 : ℕ) : ℝ) * truncMean ν (a n) =
        ((⌊truncCentering ν a n⌋ : ℝ) - truncCentering ν a n) + truncMean ν (a n) := by
      unfold deletedResidualCentre truncCentering
      rw [Nat.cast_sub hn1]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(⌊truncCentering ν a n⌋ : ℝ) - truncCentering ν a n| +
          |truncMean ν (a n)| := abs_add_le _ _
      _ ≤ 1 + |truncMean ν (a n)| := by
        have hfloorAbs : |(⌊truncCentering ν a n⌋ : ℝ) - truncCentering ν a n| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith
        exact add_le_add hfloorAbs le_rfl
      _ = _ := by ring
  unfold translatedStepLaw
  rw [← Measure.pi_map_pi (fun _ : Fin (n - 1) => (measurable_of_countable _).aemeasurable)]
  change (Measure.map _ _).real _ ≤ τ
  rw [map_measureReal_apply
    (s := {r : Fin (n - 1) → ℝ |
      2 * K * a n < |∑ i, r i - (deletedResidualCentre ν a n : ℝ)|})
    (measurable_of_countable _) (measurableSet_lt measurable_const (by fun_prop))]
  calc
    _ ≤ (Measure.pi fun _ : Fin (n - 1) => ν).real
        {y | K * a n < |(∑ i, (y i : ℝ)) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)|} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro y hy
      simp only [add_zero, Set.mem_preimage, Set.mem_ofPred_eq] at hy ⊢
      by_contra hnot
      have hle : |(∑ i, (y i : ℝ)) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)| ≤
          K * a n := le_of_not_gt hnot
      have htri : |∑ i, (y i : ℝ) - (deletedResidualCentre ν a n : ℝ)| ≤
          |(∑ i, (y i : ℝ)) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)| +
          |(deletedResidualCentre ν a n : ℝ) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)| := by
        rw [show (∑ i, (y i : ℝ) - (deletedResidualCentre ν a n : ℝ)) =
          ((∑ i, (y i : ℝ)) - ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)) -
          ((deletedResidualCentre ν a n : ℝ) -
            ((n - 1 : ℕ) : ℝ) * truncMean ν (a n)) by ring]
        exact abs_sub _ _
      nlinarith
    _ ≤ τ := hsrc

/-- Eventual positivity of every integer atom above a base tending to infinity. -/
private theorem eventually_atom_pos_above_deleted {ν : Measure ℤ} {L : ℝ → ℝ}
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {base : ℕ → ℝ} (hbase : Tendsto base atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, base n ≤ (z : ℝ) → 0 < ν.real {z} := by
  have hatom : ∀ᶠ k : ℕ in atTop, 0 < ν.real {(k : ℤ)} := by
    filter_upwards [hlocal.eventually (Ioi_mem_nhds zero_lt_one)] with k hk
    have hne : ν.real {z : ℤ | z = (k : ℤ)} ≠ 0 := by
      intro hz
      rw [hz, zero_div] at hk
      exact lt_irrefl 0 hk
    have hpos := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    simpa only [Set.ofPred_eq_eq_singleton] using hpos
  obtain ⟨K, hK⟩ := eventually_atTop.mp hatom
  filter_upwards [hbase.eventually_ge_atTop (K : ℝ)] with n hn z hz
  have hzK : (K : ℝ) ≤ (z : ℝ) := hn.trans hz
  have hznonneg : 0 ≤ z := by
    have hz0 : (0 : ℝ) ≤ z := (Nat.cast_nonneg K).trans hzK
    exact_mod_cast hz0
  have hzz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hznonneg
  have hKn : K ≤ z.toNat := by
    rw [← hzz] at hzK
    exact_mod_cast hzK
  simpa only [hzz] using hK z.toNat hKn

/-- Two nearby positive reals have their ratios in a fixed reciprocal interval. -/
private theorem ratios_mem_reciprocal_deleted {r z k : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hk : 0 < k) (hd : |z - k| ≤ (1 - r) * k) :
    (z / k ∈ Set.Icc r r⁻¹) ∧ (k / z ∈ Set.Icc r r⁻¹) := by
  rw [abs_le] at hd
  have hlow : r * k ≤ z := by nlinarith [hd.1]
  have hz : 0 < z := (mul_pos hr hk).trans_le hlow
  have hupp : r * z ≤ k := by nlinarith [hd.2]
  have hupk : z / k ≤ r⁻¹ := by
    rw [div_le_iff₀ hk, show r⁻¹ * k = k / r by ring]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hupp)
  have hupz : k / z ≤ r⁻¹ := by
    rw [div_le_iff₀ hz, show r⁻¹ * z = z / r by ring]
    exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hlow)
  exact ⟨⟨(le_div_iff₀ hk).mpr hlow, hupk⟩,
    ⟨(le_div_iff₀ hz).mpr hupp, hupz⟩⟩

/-- Centered `h32`: moving atoms in shifted reference windows, uniformly for residual
deviations `|y| ≤ A*a_n`. The quotient is totalized; eventual `h26` excludes zero denominators. -/
theorem indexOne_deletedResidual_h32
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    ∀ A : ℝ, 0 < A → ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, ∀ y : ℝ,
      |y| ≤ A * a n →
        1 - ((translatedStepLaw ν 0)
            (Set.Ioc ((-2 - (deletedResidualCentre ν a n : ℝ)) - y)
              ((-2 - (deletedResidualCentre ν a n : ℝ)) - y + 1))).toReal /
          ((translatedStepLaw ν 0)
            (Set.Ioc (-2 - (deletedResidualCentre ν a n : ℝ))
              (-2 - (deletedResidualCentre ν a n : ℝ) + 1))).toReal ≤ τ := by
  intro A hA τ hτ
  let δ := min τ (1 / 4)
  have hδ : 0 < δ := lt_min hτ (by norm_num)
  have hδτ : δ ≤ τ := min_le_left _ _
  have hδquarter : δ ≤ 1 / 4 := min_le_right _ _
  have hδhalf : δ < 1 / 2 := hδquarter.trans_lt (by norm_num)
  let r := 1 - δ / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : r ≤ 1 := by dsimp [r]; linarith
  let z : ℕ → ℤ := deletedResidualAtom ν a
  have hdiv := tendsto_deletedResidualAtom_div hν hpos hLmeas hLsv hlocal ha hmean
  have haTop := hν.tendsto_scale_atTop ha
  have hzTop : Tendsto (fun n => (z n : ℝ)) atTop atTop := by
    have hprod := hdiv.atTop_mul_atTop₀ haTop
    apply hprod.congr'
    filter_upwards [haTop.eventually_gt_atTop 0] with n ha0
    change (z n : ℝ) / a n * a n = (z n : ℝ)
    field_simp [ha0.ne']
  let base : ℕ → ℝ := fun n => (z n : ℝ) / 2
  have hbase : Tendsto base atTop atTop := by
    have h := hzTop.const_mul_atTop (show 0 < (1 / 2 : ℝ) by norm_num)
    simpa only [base, div_eq_mul_inv, mul_comm, one_mul] using h
  have hrat := atom_ratio_compact_of_local ν hpos hLmeas hLsv hlocal
    (r := r) (s := r⁻¹) hr hbase (δ / 4) (by positivity)
  have hposAbove := eventually_atom_pos_above_deleted hlocal hbase
  filter_upwards [hrat, hposAbove, hdiv.eventually_ge_atTop (4 * (A + 1) / δ),
    haTop.eventually_ge_atTop 1, haTop.eventually_gt_atTop 0] with
    n hn hnat hR ha1 ha0 y hy
  let w := z n + ⌊-y⌋
  have hzBig : 4 * (A + 1) * a n ≤ δ * (z n : ℝ) := by
    have h := (le_div_iff₀ ha0).1 hR
    have hmul := mul_le_mul_of_nonneg_left h hδ.le
    field_simp [hδ.ne'] at hmul
    nlinarith
  have hzpos : 0 < (z n : ℝ) := by nlinarith [mul_pos hA ha0]
  have hfloor : |(⌊-y⌋ : ℝ)| ≤ |y| + 1 := by
    have hlo := Int.floor_le (-y)
    have hhi := Int.lt_floor_add_one (-y)
    have hylo := neg_abs_le y
    have hyhi := le_abs_self y
    rw [abs_le]
    constructor <;> linarith
  have hdiff : |(w : ℝ) - (z n : ℝ)| ≤ (1 - r) * (z n : ℝ) := by
    have hw : (w : ℝ) - (z n : ℝ) = (⌊-y⌋ : ℝ) := by
      dsimp [w]
      push_cast
      ring
    rw [hw]
    dsimp [r]
    have hAy : |y| + 1 ≤ A * a n + 1 := add_le_add hy le_rfl
    nlinarith
  have hzbase : base n ≤ (z n : ℝ) := by dsimp [base]; linarith
  have hratio := ratios_mem_reciprocal_deleted hr hr1 hzpos hdiff
  have hwpos : 0 < (w : ℝ) := by
    have hlow : r * (z n : ℝ) ≤ (w : ℝ) := by
      rw [abs_le] at hdiff
      nlinarith [hdiff.1]
    exact (mul_pos hr hzpos).trans_le hlow
  have hwbase : base n ≤ (w : ℝ) := by
    have hlow : r * (z n : ℝ) ≤ (w : ℝ) := by
      rw [abs_le] at hdiff
      nlinarith [hdiff.1]
    have hrHalf : (1 / 2 : ℝ) ≤ r := by dsimp [r]; linarith
    dsimp [base]
    calc
      (z n : ℝ) / 2 ≤ r * (z n : ℝ) := by nlinarith
      _ ≤ (w : ℝ) := hlow
  have hpz : 0 < ν.real {z n} := hnat (z n) hzbase
  have hpw : 0 < ν.real {w} := hnat w hwbase
  have hl : ν.real {z n} / ν.real {w} < (r ^ 2)⁻¹ + δ / 4 :=
    hn w (z n) hwbase hratio.2
  have hU : (r ^ 2)⁻¹ + δ / 4 ≤ 1 + δ := by
    have hrsq : 1 - δ / 2 ≤ r ^ 2 := by dsimp [r]; nlinarith [sq_nonneg δ]
    have hfactor : 0 ≤ 1 + 3 * δ / 4 := by positivity
    have hh := mul_le_mul_of_nonneg_left hrsq hfactor
    have hp : 0 ≤ δ * (2 - 3 * δ) := mul_nonneg hδ.le (by linarith)
    have hdiv : 1 / r ^ 2 ≤ 1 + 3 * δ / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr)]
      nlinarith
    rw [inv_eq_one_div]
    linarith
  have hl' : ν.real {z n} < (1 + δ) * ν.real {w} :=
    (div_lt_iff₀ hpw).mp (hl.trans_le hU)
  have hlower : (1 - δ) * ν.real {z n} ≤ ν.real {w} := by
    have hh := mul_lt_mul_of_pos_left hl' (show 0 < 1 - δ by linarith)
    have hcoef : (1 - δ) * (1 + δ) ≤ 1 := by
      rw [show (1 - δ) * (1 + δ) = 1 - δ ^ 2 by ring]
      exact sub_le_self _ (sq_nonneg δ)
    calc
      (1 - δ) * ν.real {z n} ≤ (1 - δ) * ((1 + δ) * ν.real {w}) := hh.le
      _ = ((1 - δ) * (1 + δ)) * ν.real {w} := by ring
      _ ≤ 1 * ν.real {w} := mul_le_mul_of_nonneg_right hcoef hpw.le
      _ = ν.real {w} := one_mul _
  rw [deletedResidual_shiftedWindow, deletedResidual_referenceWindow]
  change 1 - ν.real {w} / ν.real {z n} ≤ τ
  have hratioLower : 1 - δ ≤ ν.real {w} / ν.real {z n} :=
    (le_div_iff₀ hpz).2 hlower
  linarith

/-- Centered maximum tail with the literal cutoff `z_n-1-K*a_n`. Enlarging the fixed comparison
scale absorbs the unit in the regular-variation estimate. -/
theorem indexOne_deletedResidual_htail
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    ∀ K τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ((translatedStepLaw ν 0)
        (Set.Ioi ((deletedResidualAtom ν a n : ℝ) - 1 - K * a n))).toReal ≤ τ := by
  intro K τ hτ
  let u := 2 / τ
  have hu : 0 < u := by dsimp [u]; positivity
  have huτ : 1 / u < τ := by
    have heq : 1 / u = τ / 2 := by
      dsimp [u]
      field_simp [hτ.ne']
    rw [heq]
    linarith
  have htail := hν.tendsto_rescaled_strictTail ha hu
  have hdiv := tendsto_deletedResidualAtom_div hν hpos hLmeas hLsv hlocal ha hmean
  have haTop := hν.tendsto_scale_atTop ha
  filter_upwards [htail.eventually (Iio_mem_nhds huτ),
    hdiv.eventually_gt_atTop (u + K + 1), haTop.eventually_ge_atTop 1,
    haTop.eventually_gt_atTop 0] with n hn hR ha1 ha0
  have hcut : u * a n < (deletedResidualAtom ν a n : ℝ) - 1 - K * a n := by
    have hmul := (lt_div_iff₀ ha0).1 hR
    nlinarith
  change (n : ℝ) * (translatedStepLaw ν 0).real
    (Set.Ioi ((deletedResidualAtom ν a n : ℝ) - 1 - K * a n)) ≤ τ
  unfold translatedStepLaw
  rw [map_measureReal_apply (s := Set.Ioi
    ((deletedResidualAtom ν a n : ℝ) - 1 - K * a n))
    (measurable_of_countable _) measurableSet_Ioi]
  calc
    (n : ℝ) * ν.real ((fun z : ℤ => (z : ℝ) + 0) ⁻¹'
        Set.Ioi ((deletedResidualAtom ν a n : ℝ) - 1 - K * a n)) ≤
      (n : ℝ) * ν.real {z : ℤ | u * a n < (z : ℝ)} := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        apply measureReal_mono _ (measure_ne_top ν _)
        intro z hz
        simp only [Set.mem_preimage, Set.mem_Ioi, add_zero] at hz ⊢
        exact hcut.trans hz
    _ ≤ τ := hn.le

/-- For a mean-zero law, the conditioned real swap-drop residual is eventually TV-close to
the real residual product law, using the centered criterion at `x = -2`, `b = q_n`,
`c = a_n`. At size one the residual is the singleton empty vector. The supplied `h26`
at tolerance below one also gives eventual non-null conditioning on the centre window. -/
theorem indexOne_deletedResidual_tv
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) (hmean : (∫ z, (z : ℝ) ∂ν) = 0) :
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop, n ≠ 0 →
      tvDist (((Measure.pi fun _ : Fin n => translatedStepLaw ν 0)[|
          {y | ∑ i, y i ∈ Set.Ioc (-2) (-1)}]).map (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => translatedStepLaw ν 0) ≤ τ := by
  intro τ hτ
  let ε := min (1 / 2 : ℝ) (τ / 8)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h8 : 8 * ε ≤ τ := by
    have h := min_le_right (1 / 2 : ℝ) (τ / 8)
    dsimp [ε] at h ⊢
    linarith
  obtain ⟨A₀, htight₀⟩ := indexOne_deletedResidual_htight hν ha ε hε
  let A := max A₀ 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA₀ : A₀ ≤ A := le_max_left _ _
  have h26 := centered_h26_of_berger hν hpos hLmeas hLsv hlocal ha hmean ε hε
  have h32 := indexOne_deletedResidual_h32 hν hpos hLmeas hLsv hlocal ha hmean A hA ε hε
  have htail := indexOne_deletedResidual_htail hν hpos hLmeas hLsv hlocal ha hmean A ε hε
  filter_upwards [h26, h32, htight₀, htail,
    (hν.tendsto_scale_atTop ha).eventually_ge_atTop 0] with
    n hn26 hn32 hntight hntail ha0 hn0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have htight : ((Measure.pi fun _ : Fin m => translatedStepLaw ν 0)
      {r | A * a (m + 1) <
        |∑ i, r i - (deletedResidualCentre ν a (m + 1) : ℝ)|}).toReal ≤ ε := by
    apply (measureReal_mono ?_ (measure_ne_top _ _)).trans hntight
    intro r hr
    exact (mul_le_mul_of_nonneg_right hA₀ ha0).trans_lt hr
  have htail' : ((m + 1 : ℕ) : ℝ) * ((translatedStepLaw ν 0)
      (Set.Ioi ((-2 - (deletedResidualCentre ν a (m + 1) : ℝ)) -
        A * a (m + 1)))).toReal ≤ ε := by
    have hcut : (-2 - (deletedResidualCentre ν a (m + 1) : ℝ)) - A * a (m + 1) =
        (deletedResidualAtom ν a (m + 1) : ℝ) - 1 - A * a (m + 1) := by
      unfold deletedResidualAtom
      push_cast
      ring
    rw [hcut]
    exact hntail
  have hn26' : |((Measure.pi fun _ : Fin (m + 1) => translatedStepLaw ν 0)
      {z | ∑ i, z i ∈ Set.Ioc (-2) (-2 + 1)}).toReal /
      (((m + 1 : ℕ) : ℝ) * ((translatedStepLaw ν 0)
        (Set.Ioc (-2 - (deletedResidualCentre ν a (m + 1) : ℝ))
          (-2 - (deletedResidualCentre ν a (m + 1) : ℝ) + 1))).toReal) - 1| ≤ ε := by
    simpa only [Nat.succ_eq_add_one, show (-2 : ℝ) + 1 = -1 by norm_num] using hn26
  have hcrit := al_fixed_estimate_centered (m := m) (translatedStepLaw ν 0)
    (deletedResidualCentre ν a (m + 1) : ℝ) ε A (-2) (a (m + 1)) hε hε1
    hn26' hn32 htight htail'
  rw [show (-2 : ℝ) + 1 = -1 by norm_num] at hcrit
  exact hcrit.trans h8

end BGW.StableTrees.IndexOne
