/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.FirstPassageSubexponential
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Narrow checks for negative-drift hitting tails

This fixture constructs a square-tailed offspring law on `ℕ`, shifts it to an integer
step law, and checks the sum-tail, right-tail and first-passage limits at index two.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal Classical
open BGW.Analysis.RegularVariation BGW.Probability.RandomWalk

namespace NegativeDriftHittingTailNarrow

private noncomputable def squareTail (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2

private theorem squareTail_nonneg (n : ℕ) : 0 ≤ squareTail n := by unfold squareTail; positivity

private theorem squareTail_anti : Antitone squareTail := by
  intro low high hle
  unfold squareTail
  have hcast : (low : ℝ) ≤ high := by exact_mod_cast hle
  gcongr

private theorem squareTail_summable : Summable squareTail := by
  have hnonneg (n : ℕ) : 0 ≤ 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
    apply sub_nonneg.mpr
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    gcongr
    norm_num
  have hpartial (N : ℕ) :
      (∑ n ∈ Finset.range N, (2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2))) =
        2 - 2 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ]
        have hN : (N : ℝ) + 1 ≠ 0 := by positivity
        have hNs : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp
        ring
  have hmajor : Summable (fun n : ℕ => 2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2)) := by
    refine ((hasSum_iff_tendsto_nat_of_nonneg hnonneg 2).mpr ?_).summable
    have hzero := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub (hzero.const_mul (2 : ℝ))
    have hfun : (fun N : ℕ =>
        ∑ n ∈ Finset.range N, (2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2))) =
        fun N : ℕ => 2 - 2 * ((N : ℝ) + 1)⁻¹ := by
      funext N
      rw [hpartial]
      ring
    rw [hfun]
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, one_mul, mul_zero, one_div,
      sub_zero] using hlim
  apply hmajor.of_nonneg_of_le squareTail_nonneg
  intro n
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hpos2 : 0 < (n : ℝ) + 2 := by positivity
  unfold squareTail
  rw [div_sub_div _ _ hpos.ne' hpos2.ne',
    div_le_div_iff₀ (sq_pos_of_pos hpos) (mul_pos hpos hpos2)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private noncomputable def normalizer : ℝ := 1 / (2 * ∑' n, squareTail n)

private theorem series_one_le : 1 ≤ ∑' n, squareTail n := by
  simpa [squareTail] using squareTail_summable.le_tsum 0 (fun n _ => squareTail_nonneg n)

private theorem normalizer_pos : 0 < normalizer :=
  one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le series_one_le))

private theorem normalizer_le : normalizer ≤ 1 := by
  unfold normalizer
  exact (div_le_one (by linarith [series_one_le])).2 (by linarith [series_one_le])

private noncomputable def atom (n : ℕ) : ℝ := normalizer * (squareTail n - squareTail (n + 1))

private theorem atom_nonneg (n : ℕ) : 0 ≤ atom n :=
  mul_nonneg normalizer_pos.le (sub_nonneg.mpr (squareTail_anti (Nat.le_succ _)))

private theorem atom_summable : Summable atom := by
  change Summable (fun n : ℕ => normalizer * (squareTail n - squareTail (n + 1)))
  have hshift := (summable_nat_add_iff 1).2 squareTail_summable
  exact (squareTail_summable.sub hshift).mul_left normalizer

private theorem tsum_atom_add (m : ℕ) :
    ∑' n : ℕ, atom (n + m) = normalizer * squareTail m := by
  have h := ((summable_nat_add_iff m).2 atom_summable).hasSum.tendsto_sum_nat
  have hfinite (N : ℕ) : (∑ n ∈ Finset.range N, atom (n + m)) =
      normalizer * (squareTail m - squareTail (N + m)) := by
    simp only [atom, ← Finset.mul_sum, show ∀ n : ℕ, n + m + 1 = n + 1 + m by omega]
    rw [Finset.sum_range_sub' (fun n => squareTail (n + m))]
    simp
  simp only [hfinite] at h
  have hzero := squareTail_summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat m)
  have hconst : Tendsto (fun _ : ℕ => squareTail m) atTop (𝓝 (squareTail m)) :=
    tendsto_const_nhds
  have hlim := (hconst.sub hzero).const_mul normalizer
  exact tendsto_nhds_unique h (by simpa [Function.comp_def] using hlim)

/-- The reciprocal-square integer step law used by the narrow test fixtures. -/
public noncomputable def steps : Measure ℤ :=
  ENNReal.ofReal (1 - normalizer) • Measure.dirac (-1) +
    Measure.sum (fun n : ℕ => ENNReal.ofReal (atom n) • Measure.dirac (n : ℤ))

private theorem steps_apply (s : Set ℤ) : steps s =
    (if (-1 : ℤ) ∈ s then ENNReal.ofReal (1 - normalizer) else 0) +
      ∑' n : ℕ, if (n : ℤ) ∈ s then ENNReal.ofReal (atom n) else 0 := by
  classical
  simp only [steps, Measure.add_apply, Measure.sum_apply _ (MeasurableSet.of_discrete),
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator, Pi.one_apply, mul_ite, mul_one, mul_zero]

/-- The reciprocal-square integer step law is a probability measure. -/
public theorem steps_isProbabilityMeasure : IsProbabilityMeasure steps := by
  refine ⟨?_⟩
  rw [steps_apply]
  simp only [mem_univ, ite_true, ← ENNReal.ofReal_tsum_of_nonneg atom_nonneg atom_summable]
  have hsum : ∑' n, atom n = normalizer := by simpa [squareTail] using tsum_atom_add 0
  rw [hsum, ← ENNReal.ofReal_add (sub_nonneg.mpr normalizer_le) normalizer_pos.le]
  simp

local instance : IsProbabilityMeasure steps := steps_isProbabilityMeasure

public theorem steps_skip : steps {z : ℤ | z < -1} = 0 := by
  rw [steps_apply]
  simp

private theorem steps_rightTail (x : ℝ) (hx : -1 < x) :
    rightTail steps x = normalizer * squareTail ⌈x⌉₊ := by
  classical
  let m := ⌈x⌉₊
  let f := fun n : ℕ => if m ≤ n then atom n else 0
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; split_ifs <;> simp [atom_nonneg]
  have hfs : Summable f := atom_summable.of_nonneg_of_le hf0 (fun n => by
    dsimp [f]; split_ifs <;> simp [atom_nonneg])
  have hsplit := hfs.sum_add_tsum_nat_add m
  have hzero : ∑ n ∈ Finset.range m, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f, not_le.mpr (Finset.mem_range.mp hn)]
  simp only [hzero, zero_add] at hsplit
  have htail : (fun n : ℕ => f (n + m)) = fun n => atom (n + m) := by
    funext n
    simp [f]
  rw [htail, tsum_atom_add] at hsplit
  have hs (n : ℕ) : x ≤ ((n : ℤ) : ℝ) ↔ m ≤ n := by push_cast; exact Nat.ceil_le.symm
  unfold rightTail
  rw [measureReal_def, steps_apply]
  simp only [mem_ofPred_eq, Int.cast_neg, Int.cast_one, not_le.mpr hx, ite_false, zero_add, hs]
  have hof (n : ℕ) : ENNReal.ofReal (f n) =
      (if m ≤ n then ENNReal.ofReal (atom n) else 0) := by
    by_cases hn : m ≤ n <;> simp [f, hn]
  simp_rw [← hof]
  rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfs, ← hsplit,
    ENNReal.toReal_ofReal (mul_nonneg normalizer_pos.le (squareTail_nonneg _))]

example : rightTail steps (-1) = 1 := by
  have h : {z : ℤ | (-1 : ℝ) ≤ (z : ℝ)} = {z : ℤ | z < -1}ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_compl_iff, not_lt]
    exact_mod_cast Iff.rfl
  rw [rightTail, h, probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_def,
    steps_skip]
  simp

example : rightTail steps 0 = normalizer := by
  rw [steps_rightTail _ (by norm_num)]
  norm_num [squareTail]

example : rightTail steps 1 = normalizer / 4 := by
  rw [steps_rightTail _ (by norm_num)]
  norm_num [squareTail, mul_one_div]

example : rightTail steps (-1 / 2) = normalizer := by
  rw [steps_rightTail _ (by norm_num), Nat.ceil_eq_zero.mpr (by norm_num)]
  norm_num [squareTail, mul_one_div]

example : rightTail steps (1 / 2) = normalizer / 4 := by
  have hceil : ⌈(1 : ℝ) / 2⌉₊ = 1 := by
    refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.succ_le_of_lt ?_)
    rw [Nat.lt_ceil]
    norm_num
  rw [steps_rightTail _ (by norm_num), hceil]
  norm_num [squareTail, mul_one_div]

public theorem steps_regularVariation : IsRegVaryAtTop (rightTail steps) (-2) := by
  have hceil : Tendsto (fun x : ℝ => ((⌈x⌉₊ : ℝ) + 1) / x) atTop (𝓝 1) := by
    have hupper : Tendsto (fun x : ℝ => 1 + 2 * x⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (le_div_iff₀ hx).mpr (by linarith [Nat.le_ceil x])
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      apply (div_le_iff₀ hx).mpr
      rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx.ne', mul_one]
      linarith [Nat.ceil_lt_add_one hx.le]
  intro c hc
  have htop : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hdiv := hceil.div (hceil.comp htop) (by norm_num : (1 : ℝ) ≠ 0)
  have hlim := (hdiv.const_mul c⁻¹).pow 2
  simp only [div_one, mul_one] at hlim
  rw [← Real.rpow_natCast, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le] at hlim
  norm_num only [Nat.cast_ofNat] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcx : 0 < c * x := mul_pos hc hx
  change (c⁻¹ * ((((⌈x⌉₊ : ℝ) + 1) / x) /
    (((⌈c * x⌉₊ : ℝ) + 1) / (c * x)))) ^ 2 = _
  rw [steps_rightTail x (by linarith), steps_rightTail (c * x) (by linarith), squareTail,
    squareTail]
  field_simp [hc.ne', hx.ne', normalizer_pos.ne',
    show (⌈x⌉₊ : ℝ) + 1 ≠ 0 by positivity,
    show (⌈c * x⌉₊ : ℝ) + 1 ≠ 0 by positivity]

private theorem weightedAtom_sum :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * atom n) (1 / 2 : ℝ) := by
  have hfinite (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * atom n) =
      normalizer * ((∑ n ∈ Finset.range N, squareTail n) - (N : ℝ) * squareTail N) := by
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, atom, Nat.cast_succ]
        ring
  have hnonneg (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * atom n :=
    mul_nonneg (by positivity) (atom_nonneg n)
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) * atom n) := by
    refine summable_of_sum_range_le (c := normalizer * ∑' n, squareTail n) hnonneg (fun N => ?_)
    rw [hfinite]
    exact mul_le_mul_of_nonneg_left
      ((sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (squareTail_nonneg _))).trans
        (squareTail_summable.sum_le_tsum _ (fun n _ => squareTail_nonneg n))) normalizer_pos.le
  have herr : Tendsto (fun N : ℕ => (N : ℝ) * squareTail N) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun N => mul_nonneg (Nat.cast_nonneg _) (squareTail_nonneg _)) (fun N => ?_)
    simp only [Function.comp_def, squareTail, Nat.cast_add, Nat.cast_one]
    have hpos : 0 < (N : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    nlinarith
  apply hs.hasSum_iff_tendsto_nat.mpr
  simp only [hfinite]
  have ht := (squareTail_summable.hasSum.tendsto_sum_nat.sub herr).const_mul normalizer
  rwa [sub_zero, show normalizer * (∑' n, squareTail n) = 1 / 2 by
    unfold normalizer
    field_simp [ne_of_gt (zero_lt_one.trans_le series_one_le)]] at ht

private theorem steps_lintegral_shift :
    (∫⁻ z : ℤ, ENNReal.ofReal ((z : ℝ) + 1) ∂steps) = ENNReal.ofReal (1 / 2) := by
  simp only [steps, lintegral_add_measure, lintegral_sum_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, Int.cast_neg, Int.cast_one, neg_add_cancel,
    ENNReal.ofReal_zero, mul_zero, zero_add, Int.cast_natCast]
  have hmul (n : ℕ) : ENNReal.ofReal (atom n) * ENNReal.ofReal ((n : ℝ) + 1) =
      ENNReal.ofReal (((n : ℝ) + 1) * atom n) := by
    rw [mul_comm, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hmul]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (atom_nonneg n))
    weightedAtom_sum.summable, weightedAtom_sum.tsum_eq]

private theorem shift_nonneg_ae : ∀ᵐ z : ℤ ∂steps, 0 ≤ (z : ℝ) + 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp steps_skip] with z hz
  have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
  linarith

public theorem steps_integrable : Integrable (fun z : ℤ => (z : ℝ)) steps := by
  have hshift : Integrable (fun z : ℤ => (z : ℝ) + 1) steps := by
    apply (lintegral_ofReal_ne_top_iff_integrable (measurable_of_countable _).aestronglyMeasurable
      shift_nonneg_ae).mp
    rw [steps_lintegral_shift]
    exact ENNReal.ofReal_ne_top
  have he : (fun z : ℤ => (z : ℝ) + 1) - (fun _ : ℤ => (1 : ℝ)) =
      fun z : ℤ => (z : ℝ) := by
    funext z
    exact add_sub_cancel_right (z : ℝ) 1
  exact he ▸ hshift.sub (integrable_const (1 : ℝ))

public theorem steps_mean : mean steps = -(1 / 2) := by
  have h := integral_eq_lintegral_of_nonneg_ae shift_nonneg_ae
    (measurable_of_countable (fun z : ℤ => (z : ℝ) + 1)).aestronglyMeasurable
  rw [steps_lintegral_shift, ENNReal.toReal_ofReal (by norm_num),
    integral_add steps_integrable (integrable_const _), integral_const, probReal_univ,
    one_smul] at h
  unfold mean
  linarith

private noncomputable def offspring : Measure ℕ :=
  steps.map fun z : ℤ => (z + 1).toNat

private theorem offspring_tail_aux (n : ℕ) :
    offspring.real {k : ℕ | n < k} = normalizer * squareTail n := by
  have hset : (fun z : ℤ => (z + 1).toNat) ⁻¹' {k : ℕ | n < k} =
      {z : ℤ | (n : ℤ) ≤ z} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq]
    omega
  have hsetR : {z : ℤ | (n : ℤ) ≤ z} = {z : ℤ | (n : ℝ) ≤ (z : ℝ)} := by
    ext z
    exact_mod_cast Iff.rfl
  rw [measureReal_def, offspring, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.of_discrete, hset, hsetR, ← measureReal_def, ← rightTail,
    steps_rightTail (n : ℝ) (by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)]
  simp

private theorem offspring_mean_aux : (∫ n : ℕ, (n : ℝ) ∂offspring) = 1 / 2 := by
  rw [offspring, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hcongr : (fun z : ℤ => (((z + 1).toNat : ℕ) : ℝ)) =ᵐ[steps]
      fun z : ℤ => (z : ℝ) + 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp steps_skip] with z hz
    have hzR : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
    have hzi : 0 ≤ z + 1 := by
      exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) + 1 by linarith)
    have hnat : (((z + 1).toNat : ℕ) : ℤ) = z + 1 := Int.toNat_of_nonneg hzi
    exact_mod_cast hnat
  rw [integral_congr_ae hcongr, integral_add steps_integrable (integrable_const _),
    integral_const, probReal_univ, one_smul]
  have hm := steps_mean
  unfold mean at hm
  linarith

private theorem offspring_shift_aux : offspring.map (fun n : ℕ => (n : ℤ) - 1) = steps := by
  rw [offspring, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hcongr : (fun z : ℤ => (((z + 1).toNat : ℤ) - 1)) =ᵐ[steps] id := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp steps_skip] with z hz
    have hzR : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
    have hzi : 0 ≤ z + 1 := by
      exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) + 1 by linarith)
    change (((z + 1).toNat : ℤ) - 1) = z
    rw [Int.toNat_of_nonneg hzi]
    simp
  change Measure.map (fun z : ℤ => (((z + 1).toNat : ℤ) - 1)) steps = steps
  rw [Measure.map_congr hcongr, Measure.map_id]

example : sumTail steps 0 = 1 := sumTail_zero steps

example : survivalTail steps 0 = 1 := survivalTail_zero steps

example : survivalTail steps 1 = 1 := survivalTail_one steps

example : Measurable (rightTail steps) := measurable_rightTail steps

example (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i} :=
  measurableSet_survivalTail n

example (n : ℕ) : sumTail steps n = (Measure.infinitePi fun _ : ℕ => steps).real
    {ω | 0 ≤ ∑ i ∈ Finset.range n, ω i} := sumTail_eq_infinitePi steps n

example (n : ℕ) : {ω : ℕ → ℤ | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i} =
    {ω | (n : WithTop ℕ) ≤ hittingAfter
      (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Iio 0) 1 ω} :=
  survivalTail_event_eq_hittingAfter n

example (ω : ℕ → ℤ) : (∀ k < 2, 0 ≤ ∑ i ∈ Finset.range k, ω i) ↔ 0 ≤ ω 0 := by
  constructor
  · intro h
    simpa using h 1 (by decide)
  · intro h k hk
    interval_cases k <;> simp [h]

example : ∀ᶠ x : ℝ in atTop, 0 < rightTail steps x :=
  eventually_rightTail_pos steps steps_regularVariation

example : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * rightTail steps ((1 / 2) * (n : ℝ)) := by
  have htop : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [htop.eventually (eventually_rightTail_pos steps steps_regularVariation),
    eventually_gt_atTop (0 : ℕ)] with n htail hn
  exact mul_pos (by exact_mod_cast hn) htail

example (n : ℕ) (hn : 0 < n) : 0 < sumTail steps n / (n : ℝ) := by
  apply div_pos _ (by exact_mod_cast hn)
  let μ := Measure.pi fun _ : Fin n => steps
  have hmass : steps.real (Ici (0 : ℤ)) = normalizer := by
    have hs : (Ici (0 : ℤ)) = {z : ℤ | (0 : ℝ) ≤ (z : ℝ)} := by
      ext z
      simp
    rw [hs, ← rightTail, steps_rightTail _ (by norm_num)]
    norm_num [squareTail]
  have hbox : μ.real (univ.pi fun _ => Ici (0 : ℤ)) = normalizer ^ n := by
    dsimp only [μ]
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    simp only [← measureReal_def, hmass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : (univ.pi fun _ => Ici (0 : ℤ)) ⊆
      (fun ω : Fin n → ℤ => ∑ i, ω i) ⁻¹' Ici 0 := by
    intro ω hω
    change 0 ≤ ∑ i, ω i
    exact Finset.sum_nonneg (fun i _ => mem_Ici.mp (hω i trivial))
  rw [sumTail, ← map_sum_pi_eq_intWalk, measureReal_def, Measure.map_apply (by fun_prop)
    MeasurableSet.of_discrete, ← measureReal_def]
  have hpos : 0 < μ.real (univ.pi fun _ => Ici (0 : ℤ)) := hbox.symm ▸ pow_pos normalizer_pos n
  exact hpos.trans_le (measureReal_mono hsub)

public theorem steps_summable : Summable (fun n : ℕ => survivalTail steps (n + 1)) :=
  summable_survivalTail_add_one steps (by norm_num) steps_integrable steps_mean steps_skip

example : 1 ≤ expectedHittingTime steps := one_le_expectedHittingTime steps steps_summable

example : (∫⁻ ω, ENat.toENNReal (hittingAfter
    (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Iio 0) 1 ω)
    ∂(Measure.infinitePi fun _ : ℕ => steps)) ≠ ⊤ :=
  (expectedHittingTime_eq_lintegral_toReal steps steps_summable).1

example : expectedHittingTime steps = (∫⁻ ω, ENat.toENNReal (hittingAfter
    (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Iio 0) 1 ω)
    ∂(Measure.infinitePi fun _ : ℕ => steps)).toReal :=
  (expectedHittingTime_eq_lintegral_toReal steps steps_summable).2

public theorem steps_expectedHittingTime : expectedHittingTime steps = 2 := by
  simpa using expectedHittingTime_eq_inv steps (by norm_num) steps_integrable steps_mean steps_skip

example : Tendsto (fun n : ℕ => sumTail steps n /
    ((n : ℝ) * rightTail steps ((1 / 2) * (n : ℝ)))) atTop (𝓝 1) :=
  tendsto_sumTail_div_natCast_mul_rightTail steps (by norm_num) (by norm_num)
    steps_integrable steps_mean steps_skip steps_regularVariation

example : Tendsto (fun n : ℕ => survivalTail steps n /
    (2 * (sumTail steps n / (n : ℝ)))) atTop (𝓝 1) := by
  simpa only [steps_expectedHittingTime] using
    tendsto_survivalTail_div_expectedHittingTime_mul_sumTail_div_natCast steps
      (by norm_num) (by norm_num) steps_integrable steps_mean steps_skip steps_regularVariation

example : Tendsto (fun n : ℕ => survivalTail steps n /
    (2 * rightTail steps ((n : ℝ) / 2))) atTop (𝓝 1) := by
  have hscale (n : ℕ) : (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 := by ring
  simpa only [steps_expectedHittingTime, hscale] using
    tendsto_survivalTail_div_expectedHittingTime_mul_rightTail steps (by norm_num) (by norm_num)
      steps_integrable steps_mean steps_skip steps_regularVariation

example : ∃ d : ℝ, 0 < d ∧ d < (1 / 2) / 2 ∧ Tendsto (fun n : ℕ =>
    (Measure.pi fun _ : Fin n => steps).real
      {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ d * (n : ℝ) - 1} /
      rightTail steps ((1 / 2) * (n : ℝ))) atTop (𝓝 0) :=
  exists_tendsto_truncatedSumTail_div_rightTail steps (by norm_num) (by norm_num)
    steps_integrable steps_mean steps_skip steps_regularVariation

example : expectedHittingTime (Measure.dirac (-1)) = 1 := by
  simpa using expectedHittingTime_eq_inv (Measure.dirac (-1)) (γ := 1) zero_lt_one
    (integrable_dirac (by simp)) (by simp [mean]) (by simp)

example (β : ℝ) : ¬ IsRegVaryAtTop (rightTail (Measure.dirac (-1))) (-β) := by
  intro hreg
  have hpos := eventually_rightTail_pos _ hreg
  have hzero : ∀ᶠ x : ℝ in atTop, rightTail (Measure.dirac (-1)) x = 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp [rightTail, measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      show ¬ x ≤ -1 by linarith]
  exact (hpos.and hzero).exists.elim (fun _ hc => (hc.2 ▸ hc.1).false)

/-- Public shared reciprocal-square step-law fixture. -/
public noncomputable abbrev fixtureSteps : Measure ℤ := steps

local instance : IsProbabilityMeasure offspring := by
  unfold offspring
  infer_instance

/-- The offspring PMF inducing the shared reciprocal-square step law. -/
public noncomputable def fixtureOffspring : PMF ℕ := offspring.toPMF

/-- Shifting the fixture offspring count down by one recovers the shared step law. -/
public theorem offspring_shift :
    fixtureOffspring.toMeasure.map (fun n : ℕ => (n : ℤ) - 1) = fixtureSteps := by
  rw [fixtureOffspring, Measure.toPMF_toMeasure]
  exact offspring_shift_aux

/-- The offspring tail has the positive reciprocal-square coefficient of the shared fixture. -/
public theorem offspring_tail :
    ∃ C : ℝ, 0 < C ∧ C = 1 / (2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) ∧
      ∀ n : ℕ, fixtureOffspring.toMeasure.real {k : ℕ | n < k} = C / ((n : ℝ) + 1) ^ 2 := by
  refine ⟨normalizer, normalizer_pos, rfl, fun n => ?_⟩
  rw [fixtureOffspring, Measure.toPMF_toMeasure, offspring_tail_aux]
  simp [squareTail, div_eq_mul_inv]

/-- The real offspring mean of the shared fixture is one half. -/
public theorem offspring_mean : (∫ n : ℕ, (n : ℝ) ∂fixtureOffspring.toMeasure) = 1 / 2 := by
  rw [fixtureOffspring, Measure.toPMF_toMeasure]
  exact offspring_mean_aux

/-- The shared fixture is downward-skip-free. -/
public theorem fixtureSteps_skip : fixtureSteps {z : ℤ | z < -1} = 0 := steps_skip

/-- The shared fixture has reciprocal-square regular variation at index two. -/
public theorem fixtureSteps_regularVariation : IsRegVaryAtTop (rightTail fixtureSteps) (-2) :=
  steps_regularVariation

/-- The shared fixture has integrable integer steps. -/
public theorem fixtureSteps_integrable : Integrable (fun z : ℤ => (z : ℝ)) fixtureSteps :=
  steps_integrable

/-- The shared fixture has mean minus one half. -/
public theorem fixtureSteps_mean : mean fixtureSteps = -(1 / 2) := steps_mean

/-- The shifted survival tail of the shared fixture is summable. -/
public theorem fixtureSteps_summable : Summable (fun n : ℕ => survivalTail fixtureSteps (n + 1)) :=
  steps_summable

/-- The shared fixture has expected hitting time two. -/
public theorem fixtureSteps_expectedHittingTime : expectedHittingTime fixtureSteps = 2 :=
  steps_expectedHittingTime

end NegativeDriftHittingTailNarrow
