/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.OffSpineMoments
import BGW.Spine.HeightTail
import BGW.Tree.Width
import BGW.Spine.GenerationSizeBias
import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.Probability.TotalVariation.Discrete
import all BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail
import BGW.StableTrees.Attraction.MonotoneDensity
import BGW.LocallyFinite.SubcriticalSurvivalCriterion
import BGW.Probability.RandomWalk.NegativeDriftPathLimit
import Mathlib.Probability.Distributions.Binomial

/-!
# Pareto narrow consumer for the size-biased Laplace comparison

Concrete instances of the spine law, Laplace comparison, and exact-size tree tail interfaces.
-/

noncomputable section

namespace BGWTest.OffSpineHeightTailParetoNarrow

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

open BGW BGW.LocallyFinite BGW.PlaneTree BGW.Spine BGW.StableTrees
open BGW.StableTrees.Scalar BGW.StableTrees.Attraction BGW.StableTrees.Survival

local instance : DecidableEq PlaneTree := fun t u =>
  decidable_of_iff (t.degrees = u.degrees)
    ⟨fun h => PlaneTree.degrees_injective h, congrArg PlaneTree.degrees⟩

private noncomputable def paretoZeta : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private theorem paretoZeta_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
  have hh := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
  simpa [Nat.cast_add] using (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) 1).2 hh

private theorem paretoZeta_gt_one : 1 < paretoZeta := by
  have h := paretoZeta_summable.sum_add_tsum_nat_add 2
  have hp : 0 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
  have hn : 0 ≤ ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
    tsum_nonneg fun _ => by positivity
  push_cast at hn
  norm_num [Finset.sum_range_succ, Real.one_rpow] at h
  dsimp [paretoZeta]
  linarith

private noncomputable def paretoWeight : ℝ := 1 / paretoZeta

private theorem paretoWeight_pos : 0 < paretoWeight :=
  one_div_pos.mpr (zero_lt_one.trans paretoZeta_gt_one)

private theorem paretoWeight_lt_one : paretoWeight < 1 :=
  (div_lt_one (zero_lt_one.trans paretoZeta_gt_one)).2 paretoZeta_gt_one

private noncomputable def paretoRounded : Measure ℕ :=
  (BGW.Probability.RandomWalk.paretoJumpLaw (β := 3 / 2) (γ := 1)
    (by norm_num) (by norm_num)).toMeasure.map (fun x : ℝ => ⌊x⌋₊)

private noncomputable def paretoDiscreteMeasure : Measure ℕ :=
  ENNReal.ofReal paretoWeight • paretoRounded +
    ENNReal.ofReal (1 - paretoWeight) • Measure.dirac 0

private theorem isProbabilityMeasure_paretoDiscrete : IsProbabilityMeasure paretoDiscreteMeasure :=
  ⟨by
    rw [paretoDiscreteMeasure, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    have hr : paretoRounded Set.univ = 1 := by unfold paretoRounded; exact measure_univ
    simp only [smul_eq_mul, hr, measure_univ, mul_one, ← ENNReal.ofReal_add
      paretoWeight_pos.le (sub_nonneg.mpr paretoWeight_lt_one.le)]
    simp⟩

private noncomputable def paretoDiscrete : PMF ℕ :=
  letI := isProbabilityMeasure_paretoDiscrete
  paretoDiscreteMeasure.toPMF

private theorem paretoDiscrete_toMeasure : paretoDiscrete.toMeasure = paretoDiscreteMeasure := by
  let := isProbabilityMeasure_paretoDiscrete
  exact Measure.toPMF_toMeasure (μ := paretoDiscreteMeasure)

private theorem paretoDiscrete_tail {j : ℕ} (hj : 1 ≤ j) :
    paretoDiscrete.toMeasure.real (Set.Ici j) = (j : ℝ) ^ (-(3 / 2 : ℝ)) * paretoWeight := by
  rw [measureReal_def, paretoDiscrete_toMeasure, paretoDiscreteMeasure,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Ici]
  have h0 : 0 ∉ Set.Ici j := by simp; omega
  simp only [Set.indicator_of_notMem h0, smul_eq_mul, mul_zero, add_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal paretoWeight_pos.le]
  have hpre :
      (fun x : ℝ => ⌊x⌋₊) ⁻¹' Set.Ici j = Set.Ici (j : ℝ) := by
    ext x
    exact Nat.le_floor_iff' (by omega)
  rw [paretoRounded, Measure.map_apply Nat.measurable_floor measurableSet_Ici, hpre]
  change paretoWeight * (BGW.Probability.RandomWalk.paretoJumpLaw (β := 3 / 2) (γ := 1)
    (by norm_num) (by norm_num)).toMeasure.real (Set.Ici (j : ℝ)) = _
  rw [BGW.Probability.RandomWalk.paretoJumpLaw_real_Ici (by norm_num) (by norm_num)
    (show (1 : ℝ) ≤ j by exact_mod_cast hj), one_div, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), mul_comm]

private theorem paretoDiscrete_critical : IsCritical paretoDiscrete := by
  apply (isCritical_iff_offspringMean_eq_one _).2
  rw [offspringMean_eq_tsum_tail]
  have hterm (n : ℕ) : paretoDiscrete.toMeasure (Set.Ioi n) =
      ENNReal.ofReal (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) * paretoWeight) := by
    rw [show Set.Ioi n = Set.Ici (n + 1) by ext k; exact Nat.lt_iff_add_one_le,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num,
      ← paretoDiscrete_tail (by omega : 1 ≤ n + 1), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n : ℕ =>
    mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) _)
      paretoWeight_pos.le) (paretoZeta_summable.mul_right paretoWeight), tsum_mul_right]
  change ENNReal.ofReal (paretoZeta * paretoWeight) = 1
  simp [paretoWeight, (zero_lt_one.trans paretoZeta_gt_one).ne']

private theorem paretoDiscrete_nondegenerate : paretoDiscrete 1 ≠ 1 := by
  intro h
  have hs := (paretoDiscrete.apply_eq_one_iff 1).mp h
  have hz : paretoDiscrete 0 = 0 :=
    (paretoDiscrete.apply_eq_zero_iff 0).2 (by rw [hs]; simp)
  have ha : 0 < paretoDiscrete.toMeasure {0} := by
    simp only [paretoDiscrete_toMeasure, paretoDiscreteMeasure, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
    exact (ENNReal.ofReal_pos.2 (sub_pos.mpr paretoWeight_lt_one)).trans_le le_add_self
  exact ha.ne' (by simpa [PMF.toMeasure_apply_singleton] using hz)

private theorem paretoDiscrete_domain : ∃ a, StableDomain paretoDiscrete (3 / 2) a := by
  apply exists_stableDomain_of_tail paretoDiscrete_critical paretoDiscrete_nondegenerate
    (by norm_num) measurable_const (fun _ _ => paretoWeight_pos.le)
  · intro c hc
    simpa only [div_self paretoWeight_pos.ne'] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  · intro j hj
    exact paretoDiscrete_tail hj

private noncomputable def paretoTail (n : ℕ) : ℝ :=
  paretoDiscrete.toMeasure.real (Set.Ici n)

private theorem paretoMean : offspringMean paretoDiscrete.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one _).mp paretoDiscrete_critical

private noncomputable def paretoSizeBiased : PMF ℕ :=
  sizeBiased paretoDiscrete.toMeasure (by rw [paretoMean]; exact one_ne_zero)
    (by rw [paretoMean]; exact ENNReal.one_ne_top)

private theorem paretoTail_apply {n : ℕ} (hn : 1 ≤ n) :
    paretoTail n = (n : ℝ) ^ (-(3 / 2 : ℝ)) * paretoWeight := by
  exact paretoDiscrete_tail hn

private theorem paretoTail_summable : Summable paretoTail := by
  apply (summable_nat_add_iff (f := paretoTail) 1).1
  have h := paretoZeta_summable.mul_right paretoWeight
  apply h.congr
  intro n
  rw [paretoTail_apply (by omega)]
  push_cast
  rfl

private theorem paretoTail_pointwise :
    Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) * paretoTail n)
      atTop (𝓝 paretoWeight) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [paretoTail_apply hn]
  symm
  calc
    (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
        ((n : ℝ) ^ (-(3 / 2 : ℝ)) * paretoWeight) =
      ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) *
        (n : ℝ) ^ (-(3 / 2 : ℝ))) * paretoWeight := by rw [Real.rpow_one]; ring
    _ = paretoWeight := by
      rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
      norm_num

private theorem paretoTail_sum_scaled :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (1 / 2 : ℝ) * ∑' k : ℕ, paretoTail (n + k))
      atTop (𝓝 (2 * paretoWeight)) := by
  have hpow : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2) := by
    intro c hc
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow hc.le hx.le,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hseq := hpow.regularlyVaryingSeq
    (fun x hx => Real.rpow_pos_of_pos hx _)
    (Or.inl (fun x hx y hy hxy => Real.rpow_le_rpow hx.le hxy (by norm_num)))
  have h := BGW.StableTrees.LeafConditioning.StableAnalysis.SizeTail.weighted_tail_tendsto
    (a := fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ)) (p := paretoTail)
    (by norm_num : (0 : ℝ) < 1 / 2) hseq
    (fun n m hnm => Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hnm) (by norm_num))
    (fun n hn => Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    paretoTail_summable paretoTail_pointwise
  convert h using 1; ring

private theorem paretoTail_single_scaled :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) * paretoTail n)
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp
    tendsto_natCast_atTop_atTop
  have hw := h.const_mul paretoWeight
  rw [mul_zero] at hw
  apply hw.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  dsimp only [Function.comp_apply]
  rw [paretoTail_apply hn]
  rw [show (-1 : ℝ) = 1 / 2 + -(3 / 2) by norm_num, Real.rpow_add hn0]
  ring

private theorem paretoSizeBiased_atom (k : ℕ) :
    paretoSizeBiased.toMeasure.real {k} =
      (k : ℝ) * (paretoTail k - paretoTail (k + 1)) := by
  have hset : Set.Ici k = {k} ∪ Set.Ici (k + 1) := by
    ext j
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]
    omega
  have hd : Disjoint ({k} : Set ℕ) (Set.Ici (k + 1)) := by
    simp only [Set.disjoint_left, Set.mem_singleton_iff, Set.mem_Ici]
    omega
  have htail := measureReal_union (μ := paretoDiscrete.toMeasure) hd
    (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (k + 1)))
  rw [← hset] at htail
  have hk : paretoDiscrete.toMeasure.real {k} = paretoTail k - paretoTail (k + 1) := by
    dsimp only [paretoTail]
    linarith
  rw [← hk]
  simp only [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    paretoSizeBiased, sizeBiased_apply, paretoMean, div_one, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

private theorem paretoSizeBiased_tail_apply {n : ℕ} (hn : 1 ≤ n) :
    paretoSizeBiased.toMeasure.real (Set.Ici n) =
      ((n : ℝ) - 1) * paretoTail n + ∑' k : ℕ, paretoTail (n + k) := by
  let q : ℕ → ℝ := paretoTail
  let f : ℕ → ℝ := fun k => ((n + k : ℕ) : ℝ) * (q (n + k) - q (n + k + 1))
  have hpartial (N : ℕ) : ∑ k ∈ Finset.range N, f k =
      ((n : ℝ) - 1) * q n + (∑ k ∈ Finset.range (N + 1), q (n + k)) -
        ((n + N : ℕ) : ℝ) * q (n + N) := by
    induction N with
    | zero => simp [f]; ring
    | succ N ih =>
      calc
        ∑ k ∈ Finset.range (N + 1), f k =
            (∑ k ∈ Finset.range N, f k) + f N := Finset.sum_range_succ _ _
        _ = (((n : ℝ) - 1) * q n + (∑ k ∈ Finset.range (N + 1), q (n + k)) -
            ((n + N : ℕ) : ℝ) * q (n + N)) + f N := by rw [ih]
        _ = ((n : ℝ) - 1) * q n + (∑ k ∈ Finset.range (N + 1 + 1), q (n + k)) -
            ((n + (N + 1) : ℕ) : ℝ) * q (n + (N + 1)) := by
          have hs : (∑ k ∈ Finset.range (N + 1 + 1), q (n + k)) =
              (∑ k ∈ Finset.range (N + 1), q (n + k)) + q (n + (N + 1)) :=
            Finset.sum_range_succ _ _
          rw [hs]
          dsimp only [f]
          simp only [Nat.add_assoc]
          push_cast
          ring
  have hboundary : Tendsto (fun N : ℕ => ((n + N : ℕ) : ℝ) * q (n + N))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun N : ℕ => ((n + N : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_add, Nat.add_comm n] using
        (tendsto_atTop_add_const_right atTop (n : ℝ) tendsto_natCast_atTop_atTop)
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htop).const_mul
      paretoWeight
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [] with N
    dsimp only [q, Function.comp_apply]
    rw [paretoTail_apply (by omega)]
    push_cast
    rw [show (-(1 / 2) : ℝ) = 1 + -(3 / 2) by norm_num,
      Real.rpow_add (by positivity : (0 : ℝ) < n + N), Real.rpow_one]
    ring
  have hs : Summable (fun k : ℕ => q (n + k)) := by
    simpa only [q, Nat.add_comm] using
      (summable_nat_add_iff (f := paretoTail) n).2 paretoTail_summable
  have hsum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), q (n + k))
      atTop (𝓝 (∑' k : ℕ, q (n + k))) := by
    exact hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun _ : ℕ => ((n : ℝ) - 1) * q n) atTop
      (𝓝 (((n : ℝ) - 1) * q n)) := tendsto_const_nhds
  have hlim := (hc.add hsum).sub hboundary
  rw [sub_zero] at hlim
  have hfnonneg (k : ℕ) : 0 ≤ f k := by
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sub_nonneg.mpr
    apply measureReal_mono _ (measure_ne_top _ _)
    intro j hj
    change n + k + 1 ≤ j at hj
    change n + k ≤ j
    omega
  have hf : HasSum f (((n : ℝ) - 1) * q n + ∑' k : ℕ, q (n + k)) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hfnonneg _).2
    apply hlim.congr'
    filter_upwards [] with N
    exact (hpartial N).symm
  let e : ℕ ≃ Set.Ici n :=
    { toFun := fun k => ⟨n + k, by simp⟩
      invFun := fun k => k.val - n
      left_inv := fun k => by dsimp; omega
      right_inv := fun k => by
        apply Subtype.ext
        dsimp
        have hk : n ≤ k.val := k.property
        omega }
  calc
    paretoSizeBiased.toMeasure.real (Set.Ici n) =
        ∑' k : ℕ, (Set.Ici n).indicator
          (fun k => paretoSizeBiased.toMeasure.real {k}) k :=
      (BGW.Probability.TotalVariation.tsum_indicator_measureReal _ _).symm
    _ = ∑' k : Set.Ici n, paretoSizeBiased.toMeasure.real {k.val} :=
      (tsum_subtype (s := Set.Ici n) _).symm
    _ = ∑' k : ℕ, f k := by
      rw [← e.tsum_eq (fun k : Set.Ici n => paretoSizeBiased.toMeasure.real {k.val})]
      apply tsum_congr
      intro k
      dsimp only [e, f, q]
      rw [paretoSizeBiased_atom]
      congr 2
    _ = ((n : ℝ) - 1) * paretoTail n + ∑' k : ℕ, paretoTail (n + k) := hf.tsum_eq

private theorem paretoSizeBiased_tail_nat_scaled :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 : ℝ) *
      paretoSizeBiased.toMeasure.real (Set.Ici n)) atTop (𝓝 (3 * paretoWeight)) := by
  have hmain := paretoTail_sum_scaled
  have hboundary : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (1 / 2 : ℝ) * (((n : ℝ) - 1) * paretoTail n))
      atTop (𝓝 paretoWeight) := by
    have hpoint := paretoTail_pointwise
    have hsingle := paretoTail_single_scaled
    have h := hpoint.sub hsingle
    rw [sub_zero] at h
    apply h.congr
    intro n
    ring
  have h := hmain.add hboundary
  rw [show 2 * paretoWeight + paretoWeight = 3 * paretoWeight by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [paretoSizeBiased_tail_apply hn, mul_add]
  ring

private noncomputable def paretoShiftTail (x : ℝ) : ℝ :=
  paretoSizeBiased.toMeasure.real {k : ℕ | x < (k : ℝ) - 1}

private theorem paretoShiftTail_set {x : ℝ} (hx : 0 ≤ x) :
    {k : ℕ | x < (k : ℝ) - 1} = Set.Ici (⌊x⌋₊ + 2) := by
  ext k
  change x < (k : ℝ) - 1 ↔ ⌊x⌋₊ + 2 ≤ k
  rw [show (k : ℝ) - 1 = (((k : ℤ) - 1 : ℤ) : ℝ) by norm_num]
  cases k with
  | zero => norm_num; linarith
  | succ k =>
    push_cast
    simp only [add_sub_cancel_right]
    rw [← Nat.floor_lt hx]
    omega

private theorem paretoShiftTail_scaled :
    Tendsto (fun x : ℝ => paretoShiftTail x / x ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 (3 * paretoWeight)) := by
  have hn : Tendsto (fun x : ℝ => ⌊x⌋₊ + 2) atTop atTop :=
    (tendsto_add_atTop_nat 2).comp tendsto_nat_floor_atTop
  have hcomp := paretoSizeBiased_tail_nat_scaled.comp hn
  have hf : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) + 2) / x) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0))
    simpa only [add_zero, add_div] using h
  have hi := hf.inv₀ one_ne_zero
  simp only [inv_one] at hi
  have hr := hi.rpow_const (p := 1 / 2) (Or.inl one_ne_zero)
  simp only [Real.one_rpow] at hr
  have h := hcomp.mul hr
  simp only [mul_one] at h
  dsimp only [Function.comp_apply] at h
  simp only [inv_div] at h
  push_cast at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) + 2 := by positivity
  change ((⌊x⌋₊ : ℝ) + 2) ^ (1 / 2 : ℝ) *
      paretoSizeBiased.toMeasure.real (Set.Ici (⌊x⌋₊ + 2)) *
      (x / ((⌊x⌋₊ : ℝ) + 2)) ^ (1 / 2 : ℝ) = paretoShiftTail x / x ^ (-(1 / 2 : ℝ))
  rw [paretoShiftTail, paretoShiftTail_set hx.le,
    Real.div_rpow hx.le hpos.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  field_simp [(Real.rpow_pos_of_pos hx _).ne', (Real.rpow_pos_of_pos hpos _).ne']

private theorem paretoShiftTail_nonneg (x : ℝ) : 0 ≤ paretoShiftTail x :=
  measureReal_nonneg

private theorem paretoShiftTail_le_one (x : ℝ) : paretoShiftTail x ≤ 1 := by
  apply (measureReal_mono (Set.subset_univ _)).trans
  simp

private theorem paretoShiftTail_antitone : Antitone paretoShiftTail := by
  intro x y hxy
  apply measureReal_mono _ (measure_ne_top _ _)
  intro k hk
  exact lt_of_le_of_lt hxy hk

private noncomputable def paretoShiftTailRatio (x : ℝ) : ℝ :=
  paretoShiftTail (max x 1) / max x 1

private theorem paretoShiftTailRatio_nonneg (x : ℝ) : 0 ≤ paretoShiftTailRatio x := by
  exact div_nonneg (paretoShiftTail_nonneg _) (by positivity)

private theorem paretoShiftTailRatio_antitone : Antitone paretoShiftTailRatio := by
  intro x y hxy
  have hm : max x 1 ≤ max y 1 := max_le_max hxy le_rfl
  have hx : (0 : ℝ) < max x 1 := by positivity
  have hy : (0 : ℝ) < max y 1 := by positivity
  calc
    paretoShiftTailRatio y = paretoShiftTail (max y 1) / max y 1 := rfl
    _ ≤ paretoShiftTail (max x 1) / max y 1 :=
      div_le_div_of_nonneg_right (paretoShiftTail_antitone hm) hy.le
    _ ≤ paretoShiftTail (max x 1) / max x 1 :=
      div_le_div_of_nonneg_left (paretoShiftTail_nonneg _) hx hm
    _ = paretoShiftTailRatio x := rfl

private theorem paretoShiftTailRatio_regularlyVarying :
    BGW.Analysis.RegularVariation.IsRegVaryAtTop paretoShiftTailRatio (-(3 / 2 : ℝ)) := by
  have hpow : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono
      (fun x hx => Real.rpow_pos_of_pos hx _), ?_⟩
    intro c hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow hc.le hx.le, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hvar := hpow.of_ratio (mul_pos (by norm_num) paretoWeight_pos) paretoShiftTail_scaled
  intro c hc
  have h := (hvar.2 c hc).div_const c
  rw [show c ^ (-(1 / 2 : ℝ)) / c = c ^ (-(3 / 2 : ℝ)) by
    rw [show -(3 / 2 : ℝ) = -(1 / 2) - 1 by norm_num, Real.rpow_sub hc,
      Real.rpow_one]
  ] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hcx : 1 ≤ c * x := by
    have hxc : 1 / c ≤ x := (le_max_right _ _).trans hx
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hxc
  change paretoShiftTail (c * x) / paretoShiftTail x / c =
    paretoShiftTailRatio (c * x) / paretoShiftTailRatio x
  rw [paretoShiftTailRatio, paretoShiftTailRatio, max_eq_left hx1, max_eq_left hcx]
  field_simp [hc.ne', (show (0 : ℝ) < x by linarith).ne']

private noncomputable def paretoIntegratedTail (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, paretoShiftTail t

private theorem paretoIntegratedTail_scaled :
    Tendsto (fun x : ℝ => paretoIntegratedTail x / x ^ (1 / 2 : ℝ))
      atTop (𝓝 (6 * paretoWeight)) := by
  let R := paretoShiftTailRatio
  let I := paretoIntegratedTail
  have hintT (a b : ℝ) : IntervalIntegrable paretoShiftTail volume a b :=
    paretoShiftTail_antitone.intervalIntegrable
  have hintR (a b : ℝ) : IntervalIntegrable (fun u => u * R u) volume a b :=
    (paretoShiftTailRatio_antitone.intervalIntegrable.continuousOn_mul
      continuous_id.continuousOn : _)
  have hRreg := paretoShiftTailRatio_regularlyVarying
  have hkar := BGW.Analysis.RegularVariation.MonotoneDensity.karamata_antitone
    paretoShiftTailRatio_nonneg paretoShiftTailRatio_antitone
    (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (3 / 2 : ℝ) < 2) hRreg
  norm_num only [one_div, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, inv_eq_one_div,
    one_div_one_div] at hkar
  let D : ℝ := (∫ u in (0 : ℝ)..1, u * R u) - ∫ u in (0 : ℝ)..1, paretoShiftTail u
  have hcut {x : ℝ} (hx : 1 ≤ x) : (∫ u in (0 : ℝ)..x, u * R u) = I x + D := by
    have e1 := (intervalIntegral.integral_add_adjacent_intervals
      (hintR 0 1) (hintR 1 x)).symm
    have e2 := (intervalIntegral.integral_add_adjacent_intervals
      (hintT 0 1) (hintT 1 x)).symm
    have e3 : (∫ u in (1 : ℝ)..x, u * R u) = ∫ u in (1 : ℝ)..x, paretoShiftTail u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      dsimp only [R, paretoShiftTailRatio]
      rw [max_eq_left hu.1]
      have hu0 : u ≠ 0 := by linarith [hu.1]
      field_simp [hu0]
    dsimp only [I, D, paretoIntegratedTail]
    rw [e1, e2, e3]
    ring
  have hkar' : Tendsto (fun x : ℝ => (I x + D) / (x * paretoShiftTail x))
      atTop (𝓝 2) := by
    apply hkar.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [hcut hx]
    dsimp only [R, paretoShiftTailRatio]
    rw [max_eq_left hx]
    have hx0 : (0 : ℝ) < x := by linarith
    field_simp [hx0.ne']
  have hprod := hkar'.mul paretoShiftTail_scaled
  have hpowpos : ∀ᶠ x : ℝ in atTop, 0 < paretoShiftTail x := by
    have hpow : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
        (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (-(1 / 2 : ℝ)) := by
      refine ⟨(eventually_gt_atTop (0 : ℝ)).mono
        (fun x hx => Real.rpow_pos_of_pos hx _), ?_⟩
      intro c hc
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.mul_rpow hc.le hx.le, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
    exact (hpow.of_ratio (mul_pos (by norm_num) paretoWeight_pos)
      paretoShiftTail_scaled).1
  have hprod' : Tendsto (fun x : ℝ => (I x + D) / x ^ (1 / 2 : ℝ))
      atTop (𝓝 (2 * (3 * paretoWeight))) := by
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpowpos] with x hx hTx
    rw [Real.rpow_neg hx.le]
    field_simp [hx.ne', hTx.ne', (Real.rpow_pos_of_pos hx _).ne']
    have hsquare : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [hsquare]
  have hzero : Tendsto (fun _ : ℝ => D) atTop (𝓝 D) := tendsto_const_nhds
  have hsub := hprod'.sub (hzero.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)))
  rw [sub_zero, show 2 * (3 * paretoWeight) = 6 * paretoWeight by ring] at hsub
  apply hsub.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change (I x + D) / x ^ (1 / 2 : ℝ) - D / x ^ (1 / 2 : ℝ) =
    paretoIntegratedTail x / x ^ (1 / 2 : ℝ)
  dsimp only [I, paretoIntegratedTail]
  ring

private noncomputable def paretoTailMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (paretoShiftTail x))

private instance : IsLocallyFiniteMeasure paretoTailMeasure := by
  apply Measure.isLocallyFiniteMeasure_of_le (μ := volume)
  have h := withDensity_mono (μ := (volume : Measure ℝ))
    (f := fun y => ENNReal.ofReal (paretoShiftTail y)) (g := fun _ => 1)
    (ae_of_all _ fun y => by simpa using
      ENNReal.ofReal_le_ofReal (paretoShiftTail_le_one y))
  change paretoTailMeasure ≤ volume.withDensity (1 : ℝ → ℝ≥0∞) at h
  rwa [withDensity_one] at h

private theorem paretoTailMeasure_laplace_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ici 0) paretoTailMeasure := by
  rw [IntegrableOn, paretoTailMeasure, restrict_withDensity measurableSet_Ici,
    integrable_withDensity_iff paretoShiftTail_antitone.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
  simp only [ENNReal.toReal_ofReal (paretoShiftTail_nonneg _)]
  apply hi.mono' (((measurable_const.mul measurable_id).exp.mul
    paretoShiftTail_antitone.measurable).aestronglyMeasurable)
  exact ae_of_all _ fun y => by
    dsimp only [Pi.mul_apply, id_eq]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (paretoShiftTail_nonneg y))]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (paretoShiftTail_le_one y)

private theorem paretoTailMeasure_cumulative {x : ℝ} (hx : 0 ≤ x) :
    BGW.Analysis.RegularVariation.KaramataTransforms.cumulative paretoTailMeasure x =
      paretoIntegratedTail x := by
  unfold BGW.Analysis.RegularVariation.KaramataTransforms.cumulative paretoIntegratedTail
  have hone : paretoTailMeasure.real (Set.Icc 0 x) =
      ∫ _ in Set.Icc 0 x, (1 : ℝ) ∂paretoTailMeasure := by simp
  rw [hone, paretoTailMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
    paretoShiftTail_antitone.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  simp only [ENNReal.toReal_ofReal (paretoShiftTail_nonneg _), smul_eq_mul, mul_one]
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hx]

private theorem paretoExp_integral_Iio {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    (∫ y : ℝ, (Set.Iio a).indicator (fun y => Real.exp (-s * y)) y ∂
      volume.restrict (Set.Ici 0)) = (1 - Real.exp (-s * a)) / s := by
  let η : Measure ℝ := volume.restrict (Set.Ici 0)
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
  have hsplit := integral_add_compl (μ := η) (s := Set.Iio a) measurableSet_Iio hi
  have hfull : (∫ y : ℝ, Real.exp (-s * y) ∂η) = 1 / s := by
    rw [show η = volume.restrict (Set.Ici 0) from rfl, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    simp
  have hrest : (∫ y in (Set.Iio a)ᶜ, Real.exp (-s * y) ∂η) = Real.exp (-s * a) / s := by
    rw [Set.compl_Iio, show η = volume.restrict (Set.Ici 0) from rfl,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr ha), integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    ring
  change (∫ y : ℝ, (Set.Iio a).indicator (fun y => Real.exp (-s * y)) y ∂η) = _
  rw [integral_indicator measurableSet_Iio]
  rw [hfull, hrest] at hsplit
  rw [sub_div]
  linarith

private theorem paretoTailMeasure_laplace {s : ℝ} (hs : 0 < s) :
    BGW.Analysis.RegularVariation.KaramataTransforms.laplace paretoTailMeasure s =
      (1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂paretoSizeBiased.toMeasure) / s := by
  let μ := paretoSizeBiased.toMeasure
  let η : Measure ℝ := volume.restrict (Set.Ici 0)
  let F : ℕ × ℝ → ℝ := fun p =>
    if p.2 < (p.1 : ℝ) - 1 then Real.exp (-s * p.2) else 0
  have hkm : Measurable F := by
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_snd)).ite
      (measurableSet_lt measurable_snd
        (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst).sub
          measurable_const)) measurable_const
  have hi : Integrable (fun y : ℝ => Real.exp (-s * y)) η :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)
  have hslice (k : ℕ) : Integrable (fun y => F (k, y)) η := by
    change Integrable ((Set.Iio ((k : ℝ) - 1)).indicator
      (fun y => Real.exp (-s * y))) η
    exact hi.indicator measurableSet_Iio
  have hfull : (∫ y : ℝ, Real.exp (-s * y) ∂η) = 1 / s := by
    rw [show η = volume.restrict (Set.Ici 0) from rfl, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    simp
  have hbound (k : ℕ) : ∫ y : ℝ, ‖F (k, y)‖ ∂η ≤ 1 / s := by
    have hnonneg (y : ℝ) : 0 ≤ F (k, y) := by
      dsimp only [F]
      split_ifs <;> positivity
    simp_rw [Real.norm_of_nonneg (hnonneg _)]
    calc
      (∫ y : ℝ, F (k, y) ∂η) ≤ ∫ y : ℝ, Real.exp (-s * y) ∂η := by
        apply integral_mono (hslice k) hi
        intro y
        dsimp only [F]
        split_ifs with h
        · exact le_rfl
        · positivity
      _ = 1 / s := hfull
  have hki : Integrable F (μ.prod η) := by
    apply (integrable_prod_iff hkm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ hslice, ?_⟩
    have hb : Integrable (fun _ : ℕ => 1 / s) μ := integrable_const _
    apply hb.mono' hkm.aestronglyMeasurable.norm.integral_prod_right'
    exact ae_of_all _ fun k => by
      rw [Real.norm_of_nonneg (integral_nonneg fun y => by positivity)]
      exact hbound k
  have hzero : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by
    apply (ae_iff_of_countable).2
    intro k hk
    by_contra hk0
    subst k
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0),
      paretoSizeBiased, sizeBiased_zero] at hk
    exact hk rfl
  have hexp : Integrable (fun k : ℕ => Real.exp (-s * ((k : ℝ) - 1))) μ := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hzero] with k hk
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  have hD : (1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂μ) =
      ∫ k : ℕ, (1 - Real.exp (-s * ((k : ℝ) - 1))) ∂μ := by
    rw [integral_sub (integrable_const 1) hexp, integral_const]
    simp
  have hslice_eq (k : ℕ) (hk : k ≠ 0) : (∫ y : ℝ, F (k, y) ∂η) =
      (1 - Real.exp (-s * ((k : ℝ) - 1))) / s := by
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    dsimp only [F, η]
    exact paretoExp_integral_Iio hs (by linarith)
  have hswap := integral_integral_swap (f := fun k y => F (k, y)) hki
  have hleft : (∫ k : ℕ, ∫ y : ℝ, F (k, y) ∂η ∂μ) =
      (1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂μ) / s := by
    rw [hD, ← integral_div]
    apply integral_congr_ae
    filter_upwards [hzero] with k hk
    exact hslice_eq k hk
  have hright : (∫ y : ℝ, ∫ k : ℕ, F (k, y) ∂μ ∂η) =
      BGW.Analysis.RegularVariation.KaramataTransforms.laplace paretoTailMeasure s := by
    unfold BGW.Analysis.RegularVariation.KaramataTransforms.laplace paretoTailMeasure
    rw [show η = volume.restrict (Set.Ici 0) from rfl,
      setIntegral_withDensity_eq_setIntegral_toReal_smul
        paretoShiftTail_antitone.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [F]
    rw [show (fun k : ℕ => if y < (k : ℝ) - 1 then Real.exp (-s * y) else 0) =
        {k : ℕ | y < (k : ℝ) - 1}.indicator (fun _ => Real.exp (-s * y)) by
      funext k
      by_cases hk : y < (k : ℝ) - 1 <;> simp [Set.indicator, hk]]
    rw [integral_indicator MeasurableSet.of_discrete, integral_const]
    simp only [ENNReal.toReal_ofReal (paretoShiftTail_nonneg y), smul_eq_mul,
      measureReal_restrict_apply_univ]
    dsimp only [paretoShiftTail, μ]
  rw [hleft, hright] at hswap
  exact hswap.symm

private theorem paretoStepTail_scaled :
    Tendsto (fun x : ℝ => (stepLaw paretoDiscrete).real {z : ℤ | x < (z : ℝ)} /
      x ^ (-(3 / 2 : ℝ))) atTop (𝓝 paretoWeight) := by
  have hf : Tendsto (fun x : ℝ => ((⌊x⌋₊ : ℝ) + 2) / x) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun x : ℝ => 2 / x) atTop (𝓝 0))
    simpa only [add_zero, add_div] using h
  have h := (hf.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl one_ne_zero)).mul_const paretoWeight
  simp only [Real.one_rpow, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpre : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | x < (z : ℝ)} =
      Set.Ici (⌊x⌋₊ + 2) := by
    ext k
    change x < (((k : ℤ) - 1 : ℤ) : ℝ) ↔ ⌊x⌋₊ + 2 ≤ k
    cases k with
    | zero => norm_num; linarith
    | succ k =>
      push_cast
      simp only [add_sub_cancel_right]
      rw [← Nat.floor_lt hx.le]
      omega
  rw [measureReal_def, stepLaw, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete, hpre, ← measureReal_def, paretoDiscrete_tail (by omega)]
  rw [Real.div_rpow (by positivity) hx.le]
  push_cast
  ring

private theorem paretoTrunc_scaled :
    Tendsto (fun x : ℝ => truncSecondMoment (stepLaw paretoDiscrete) x / x ^ (1 / 2 : ℝ))
      atTop (𝓝 (3 * paretoWeight)) := by
  let ν := stepLaw paretoDiscrete
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let r : ℝ := -(3 / 2)
  have hpow : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (fun x : ℝ => x ^ r) r := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono
      (fun x hx => Real.rpow_pos_of_pos hx _), ?_⟩
    intro c hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow hc.le hx.le, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hvar := hpow.of_ratio paretoWeight_pos paretoStepTail_scaled
  have hK := BGW.StableTrees.Attraction.MonotoneDensity.truncSecondMoment_div_tendsto
    ν (stepLaw_lt_neg_one paretoDiscrete) (θ := 3 / 2) (by norm_num) (by norm_num) hvar.2
  norm_num at hK
  refine (hK.mul paretoStepTail_scaled).congr' ?_
  filter_upwards [hvar.1, eventually_gt_atTop (0 : ℝ)] with x hTx hx
  change truncSecondMoment ν x / (x ^ 2 * T x) * (T x / x ^ r) =
    truncSecondMoment ν x / x ^ (1 / 2 : ℝ)
  rw [div_mul_div_comm, mul_assoc (x ^ 2), mul_comm (T x), ← mul_assoc,
    show x ^ 2 * x ^ r = x ^ (1 / 2 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx]; norm_num [r]]
  exact mul_div_mul_right _ _ hTx.ne'

private theorem paretoReciprocalTrunc_scaled :
    Tendsto (fun s : ℝ => truncSecondMoment (stepLaw paretoDiscrete) (1 / s) /
        s ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 (3 * paretoWeight)) := by
  refine (paretoTrunc_scaled.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  dsimp only [Function.comp_apply]
  simp only [one_div, Real.inv_rpow hs0.le, Real.rpow_neg hs0.le]

private theorem paretoSizeBiased_laplace_scaled :
    Tendsto (fun s : ℝ =>
      (1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂paretoSizeBiased.toMeasure) /
        s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (3 * Real.Gamma (1 / 2) * paretoWeight)) := by
  let L : ℝ → ℝ := fun s =>
    1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂paretoSizeBiased.toMeasure
  let M := paretoTailMeasure
  let U := BGW.Analysis.RegularVariation.KaramataTransforms.cumulative M
  have hUscaled : Tendsto (fun x : ℝ => U x / x ^ (1 / 2 : ℝ))
      atTop (𝓝 (6 * paretoWeight)) := by
    apply paretoIntegratedTail_scaled.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact congrArg (fun y : ℝ => y / x ^ (1 / 2 : ℝ))
      (paretoTailMeasure_cumulative hx).symm
  have hpow : BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (fun x : ℝ => x ^ (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    refine ⟨(eventually_gt_atTop (0 : ℝ)).mono
      (fun x hx => Real.rpow_pos_of_pos hx _), ?_⟩
    intro c hc
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.mul_rpow hc.le hx.le, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hx _).ne']
  have hC : 0 < 6 * paretoWeight := mul_pos (by norm_num) paretoWeight_pos
  have hU := hpow.of_ratio hC hUscaled
  have hfinite : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun y : ℝ => Real.exp (-s * y)) (Set.Ici 0) M := by
    intro s hs
    exact paretoTailMeasure_laplace_integrable hs
  have hA := BGW.Analysis.RegularVariation.KaramataTransforms.laplace_abelian_ratio
    M (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hfinite hU
  have hprod := hA.mul hUscaled
  norm_num only [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at hprod
  have hprod' : Tendsto (fun x : ℝ => L (1 / x) * x ^ (1 / 2 : ℝ)) atTop
      (𝓝 (Real.Gamma (3 / 2) * (6 * paretoWeight))) := by
    apply hprod.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hU.1] with x hx hUx
    change (BGW.Analysis.RegularVariation.KaramataTransforms.laplace M (1 / x) / U x) *
      (U x / x ^ (1 / 2 : ℝ)) = L (1 / x) * x ^ (1 / 2 : ℝ)
    rw [show L (1 / x) = (1 - ∫ k : ℕ, Real.exp (-(1 / x) * ((k : ℝ) - 1))
        ∂paretoSizeBiased.toMeasure) from rfl,
      paretoTailMeasure_laplace (one_div_pos.2 hx)]
    field_simp [hx.ne', hUx.ne', (Real.rpow_pos_of_pos hx _).ne']
    have hsquare : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [hsquare]
    ring
  have hcomp := hprod'.comp tendsto_inv_nhdsGT_zero
  have hconst : Real.Gamma (3 / 2) * (6 * paretoWeight) =
      3 * Real.Gamma (1 / 2) * paretoWeight := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    ring
  rw [hconst] at hcomp
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  dsimp only [L, Function.comp_apply]
  simp only [inv_inv, Real.inv_rpow hs0.le, div_eq_mul_inv, one_mul]

example : Real.Gamma (3 / 2) / (1 / 2) = Real.sqrt Real.pi := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

example :
    let L : ℝ → ℝ := fun s =>
      1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂paretoSizeBiased.toMeasure
    Tendsto (fun s : ℝ => L s / s ^ (1 / 2 : ℝ)) (𝓝[>] 0)
        (𝓝 (3 * Real.Gamma (1 / 2) * paretoWeight)) ∧
      Tendsto (fun s : ℝ => L s /
        (s ^ (1 / 2 : ℝ) * truncSecondMoment (stepLaw paretoDiscrete) (1 / s)))
        (𝓝[>] 0) (𝓝 0) := by
  dsimp only
  have hL := paretoSizeBiased_laplace_scaled
  have hD : Tendsto (fun s : ℝ => s ^ (1 / 2 : ℝ) *
      truncSecondMoment (stepLaw paretoDiscrete) (1 / s)) (𝓝[>] 0)
      (𝓝 (3 * paretoWeight)) := by
    apply paretoReciprocalTrunc_scaled.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    rw [Real.rpow_neg hs0.le, div_eq_mul_inv, inv_inv]
    ring
  have hsqrt : Tendsto (fun s : ℝ => s ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ)
      (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2))).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hL0 := hL.mul hsqrt
  rw [mul_zero] at hL0
  have hL0' : Tendsto (fun s : ℝ =>
      1 - ∫ k : ℕ, Real.exp (-s * ((k : ℝ) - 1)) ∂paretoSizeBiased.toMeasure)
      (𝓝[>] 0) (𝓝 0) := by
    apply hL0.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    field_simp [(Real.rpow_pos_of_pos hs0 _).ne']
  have hzero := hL0'.div hD (mul_pos (by norm_num) paretoWeight_pos).ne'
  rw [zero_div] at hzero
  exact ⟨hL, hzero⟩

end BGWTest.OffSpineHeightTailParetoNarrow
