/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RealWalk
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Private exponential-clock calculations for uniformization

Sums of independent unit exponentials have integer-shape gamma laws. The accumulated holding
times define a counting index, whose events are intersections of gamma distributed block sums and
independent exponential tails.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory BigOperators

namespace BGW.Probability.Feller.UniformizationAux

open BGW.Probability.RealWalk


private theorem gammaPDFReal_nat (n : ℕ) (x : ℝ) :
    gammaPDFReal (n + 1) 1 x =
      if 0 ≤ x then x ^ n / (n.factorial : ℝ) * Real.exp (-x) else 0 := by
  simp [gammaPDFReal, Real.Gamma_nat_eq_factorial, Real.rpow_natCast,
    div_eq_inv_mul, mul_comm]


private theorem gammaPDFReal_one (x : ℝ) :
    gammaPDFReal 1 1 x = if 0 ≤ x then Real.exp (-x) else 0 := by
  norm_num [gammaPDFReal]

private noncomputable def convIntegrand (n : ℕ) (x y : ℝ) : ℝ :=
  gammaPDFReal (n + 1) 1 y * gammaPDFReal 1 1 (-y + x)

private theorem convIntegrand_eq_indicator (n : ℕ) {x : ℝ} (y : ℝ) :
    convIntegrand n x y = (Set.Icc 0 x).indicator
      (fun y => y ^ n / (n.factorial : ℝ) * Real.exp (-x)) y := by
  by_cases hy : y ∈ Set.Icc (0 : ℝ) x
  · rw [Set.indicator_of_mem hy, convIntegrand, gammaPDFReal_nat, gammaPDFReal_one]
    simp only [neg_add_eq_sub, hy.1, sub_nonneg.mpr hy.2, ite_true]
    rw [show y ^ n / (n.factorial : ℝ) * Real.exp (-y) *
        (Real.exp (-(x - y))) = y ^ n / (n.factorial : ℝ) *
          (Real.exp (-y) * Real.exp (-(x - y))) by ring,
      ← Real.exp_add]
    congr 2
    ring
  · by_cases hy0 : 0 ≤ y
    · have hy' : x < y := lt_of_not_ge fun hxy => hy ⟨hy0, hxy⟩
      simp [convIntegrand, gammaPDFReal_nat, gammaPDFReal_one, neg_add_eq_sub,
        not_le_of_gt (sub_neg.mpr hy'), Set.indicator_of_notMem hy]
    · simp [convIntegrand, gammaPDFReal_nat, hy0]

private theorem convIntegrand_eq_zero (n : ℕ) {x : ℝ} (hx : x < 0) :
    convIntegrand n x = 0 := by
  funext y
  by_cases hy : 0 ≤ y
  · simp [convIntegrand, gammaPDFReal_nat, gammaPDFReal_one, neg_add_eq_sub, hy,
      not_le_of_gt (by linarith : x - y < 0)]
  · simp [convIntegrand, gammaPDFReal_nat, hy]

private theorem gammaPDF_conv_one (n : ℕ) (x : ℝ) :
    (gammaPDF (n + 1) 1 ⋆ₗ gammaPDF 1 1) x = gammaPDF (n + 2) 1 x := by
  by_cases hx : 0 ≤ x
  · have hF := convIntegrand_eq_indicator n (x := x)
    have hfi : Integrable (convIntegrand n x) := by
      rw [funext hF, integrable_indicator_iff measurableSet_Icc]
      exact (by fun_prop : Continuous fun y : ℝ =>
        y ^ n / (n.factorial : ℝ) * Real.exp (-x)).integrableOn_Icc
    have hnn : 0 ≤ᵐ[volume] convIntegrand n x := by
      filter_upwards [] with y
      exact mul_nonneg
        (gammaPDFReal_nonneg (x := y) (a := (n : ℝ) + 1) (by positivity) zero_lt_one)
        (gammaPDFReal_nonneg (x := -y + x) (a := 1) zero_lt_one zero_lt_one)
    rw [lconvolution_def]
    have hof (y : ℝ) : gammaPDF (n + 1) 1 y * gammaPDF 1 1 (-y + x) =
        ENNReal.ofReal (convIntegrand n x y) := by
      rw [gammaPDF, gammaPDF, ← ENNReal.ofReal_mul
        (gammaPDFReal_nonneg (x := y) (a := (n : ℝ) + 1) (by positivity) zero_lt_one)]
      rfl
    simp_rw [hof]
    rw [← ofReal_integral_eq_lintegral_ofReal hfi hnn]
    congr 1
    simp_rw [hF]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div,
      integral_pow]
    rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, gammaPDFReal_nat]
    simp only [hx, ite_true]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · have hzero := convIntegrand_eq_zero n (lt_of_not_ge hx)
    have hof (y : ℝ) : gammaPDF (n + 1) 1 y * gammaPDF 1 1 (-y + x) =
        ENNReal.ofReal (convIntegrand n x y) := by
      rw [gammaPDF, gammaPDF, ← ENNReal.ofReal_mul
        (gammaPDFReal_nonneg (x := y) (a := (n : ℝ) + 1) (by positivity) zero_lt_one)]
      rfl
    simp only [lconvolution_def]
    simp_rw [hof]
    rw [hzero]
    simp [gammaPDF, gammaPDFReal, hx]


private theorem sumLaw_exp (n : ℕ) :
    (sumLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ (n + 1) : Measure ℝ) =
      gammaMeasure (n + 1) 1 := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  change (sumLaw ν (n + 1) : Measure ℝ) = gammaMeasure (n + 1) 1
  induction n with
  | zero =>
      rw [sumLaw_succ ν 0, sumLaw_zero, Measure.dirac_zero_conv]
      rw [show ((0 : ℕ) : ℝ) + 1 = 1 by norm_num]
      change expMeasure 1 = gammaMeasure 1 1
      rfl
  | succ n ih =>
      rw [sumLaw_succ, ih, show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by
        push_cast; ring]
      change gammaMeasure (n + 1) 1 ∗ expMeasure 1 = gammaMeasure (n + 2) 1
      rw [gammaMeasure, expMeasure, gammaMeasure, gammaMeasure,
        conv_withDensity_eq_lconvolution]
      · congr 1
        funext x
        exact gammaPDF_conv_one n x
      · exact (measurable_gammaPDFReal _ _).ennreal_ofReal
      · exact (measurable_gammaPDFReal _ _).ennreal_ofReal

private noncomputable def clockLaw : Measure (ℕ → ℝ) :=
  (iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ : Measure (ℕ → ℝ))

private noncomputable def jumpTime (clock : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (partialSum (fun i => max 0 (clock i)) k)

private def goodClock (clock : ℕ → ℝ) : Prop :=
  (∀ i, 0 < clock i) ∧ ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < jumpTime clock k

private theorem monotone_jumpTime (clock : ℕ → ℝ) : Monotone (jumpTime clock) := by
  apply monotone_nat_of_le_succ
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [partialSum, partialSum, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_left _ _)

private theorem jumpTime_add_one_lt_succ {clock : ℕ → ℝ} {k : ℕ}
    (hk : 1 < clock k) : jumpTime clock k + 1 < jumpTime clock (k + 1) := by
  have hsum : 0 ≤ partialSum (fun i => max 0 (clock i)) k := by
    apply Finset.sum_nonneg
    intro i hi
    exact le_max_left _ _
  rw [jumpTime, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hsum (by norm_num)]
  rw [jumpTime, partialSum, partialSum, Finset.sum_range_succ,
    max_eq_right (le_trans (by norm_num) hk.le)]
  apply ENNReal.ofReal_lt_ofReal_iff'.2
  change (∑ i ∈ Finset.range k, max 0 (clock i)) + 1 <
      (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k ∧
    0 < (∑ i ∈ Finset.range k, max 0 (clock i)) + clock k
  constructor
  · exact add_lt_add_right hk _
  · change 0 < partialSum (fun i => max 0 (clock i)) k + clock k
    linarith

private theorem ae_clock_pos : ∀ᵐ clock ∂clockLaw, ∀ i, 0 < clock i := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  rw [show {clock : ℕ → ℝ | ¬0 < clock i} =
    (fun clock => clock i) ⁻¹' Set.Iic 0 by ext clock; simp]
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic]
  change Measure.map (fun clock : ℕ → ℝ => clock i) (iidLaw ν : Measure _) _ = 0
  rw [map_coord]
  change expMeasure 1 (Set.Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
  norm_num

private theorem ae_clock_unbounded : ∀ᵐ clock ∂clockLaw,
    ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < jumpTime clock k := by
  let _ : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  let s : ℕ → Set (ℕ → ℝ) := fun n => {clock | 1 < clock n}
  have hsm (n : ℕ) : MeasurableSet (s n) := measurableSet_lt measurable_const
    (measurable_pi_apply n)
  have hs : iIndepSet s clockLaw := by
    rw [iIndepSet_iff_iIndepSets_singleton hsm]
    intro u f hf
    have h := (iIndepFun_coord ν).iIndep.meas_biInter (S := u) (s := f) (by
      intro i hi
      have hfi : f i = s i := Set.mem_singleton_iff.mp (hf i hi)
      rw [hfi]
      change MeasurableSet[MeasurableSpace.comap (fun clock : ℕ → ℝ => clock i) inferInstance]
        ((fun clock : ℕ → ℝ => clock i) ⁻¹' Set.Ioi 1)
      exact ⟨Set.Ioi 1, measurableSet_Ioi, rfl⟩)
    simpa only [Kernel.const_apply, ae_dirac_eq, Filter.eventually_pure,
      clockLaw, ν] using h
  have hcoord (n : ℕ) : clockLaw (s n) = expMeasure 1 (Set.Ioi 1) := by
    change (iidLaw ν : Measure (ℕ → ℝ)) (s n) = _
    change (iidLaw ν : Measure (ℕ → ℝ))
      ((fun clock => clock n) ⁻¹' Set.Ioi 1) = _
    rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi, map_coord]
    rfl
  have hIic : expMeasure 1 (Set.Iic 1) = ENNReal.ofReal (1 - Real.exp (-1)) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    norm_num
  have hpos : 0 < expMeasure 1 (Set.Ioi 1) := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [show Set.Ioi (1 : ℝ) = (Set.Iic 1)ᶜ by ext; simp]
    rw [measure_compl measurableSet_Iic (measure_ne_top _ _), hIic, measure_univ]
    apply tsub_pos_of_lt
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hexp := Real.exp_pos (-1 : ℝ)
    linarith
  have htop : ∑' n, clockLaw (s n) = ∞ := by
    simp_rw [hcoord]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos.ne'
  have hlim := measure_limsup_eq_one hsm hs htop
  have hcomp := measure_compl (μ := clockLaw)
    (MeasurableSet.measurableSet_limsup hsm) (measure_ne_top _ _)
  rw [hlim, measure_univ] at hcomp
  have hae : ∀ᵐ clock ∂clockLaw, clock ∈ Filter.limsup s atTop := by
    apply ae_iff.2
    change clockLaw (Filter.limsup s atTop)ᶜ = 0
    simpa only [tsub_self] using hcomp
  filter_upwards [hae] with clock hclock
  rw [mem_limsup_iff_frequently_mem] at hclock
  intro M
  induction M with
  | zero =>
      obtain ⟨n, hn, hcn⟩ := frequently_atTop.1 hclock 0
      refine ⟨n + 1, ?_⟩
      have hgt := jumpTime_add_one_lt_succ hcn
      exact lt_of_le_of_lt (by simp) hgt
  | succ M ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨n, hkn, hcn⟩ := frequently_atTop.1 hclock k
      refine ⟨n + 1, ?_⟩
      have hgt := jumpTime_add_one_lt_succ hcn
      have hle := monotone_jumpTime clock hkn
      have hnext : (M : ℝ≥0∞) + 1 < jumpTime clock n + 1 :=
        (ENNReal.add_lt_add_iff_right ENNReal.one_ne_top).2 (hk.trans_le hle)
      simpa only [Nat.cast_add, Nat.cast_one] using hnext.trans hgt

private theorem ae_goodClock : ∀ᵐ clock ∂clockLaw, goodClock clock := by
  filter_upwards [ae_clock_pos, ae_clock_unbounded] with clock hpos hunbounded
  exact ⟨hpos, hunbounded⟩

private theorem partialSum_max_eq_of_pos {clock : ℕ → ℝ}
    (hpos : ∀ i, 0 < clock i) (n : ℕ) :
    partialSum (fun i => max 0 (clock i)) n = partialSum clock n := by
  unfold partialSum
  apply Finset.sum_congr rfl
  intro i hi
  exact max_eq_right (hpos i).le

private theorem measurable_jumpTime (k : ℕ) :
    Measurable (fun clock => jumpTime clock k) := by
  apply Measurable.ennreal_ofReal
  exact (measurable_partialSum k).comp
    (Measurable.of_eval fun i => measurable_const.max (measurable_pi_apply i))

private noncomputable def clockCount (clock : ℕ → ℝ) (a : ℝ) : ℕ := by
  classical
  exact if h : ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1) then Nat.find h else 0

private theorem exists_clockCount_index {clock : ℕ → ℝ}
    (hunbounded : ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < jumpTime clock k) (a : ℝ) :
    ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1) := by
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ENNReal.ofReal_ne_top : ENNReal.ofReal a ≠ ∞)
  obtain ⟨k, hk⟩ := hunbounded M
  exact ⟨k, hM.trans (hk.trans_le (monotone_jumpTime clock (Nat.le_succ k)))⟩

private theorem clockCount_eq_of_interval (clock : ℕ → ℝ) (a : ℝ) (k : ℕ)
    (hlower : jumpTime clock k ≤ ENNReal.ofReal a)
    (hupper : ENNReal.ofReal a < jumpTime clock (k + 1)) :
    clockCount clock a = k := by
  classical
  unfold clockCount
  let h : ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1) := ⟨k, hupper⟩
  rw [dite_eq_left h]
  apply le_antisymm (Nat.find_le hupper)
  by_contra hnot
  have hlt : Nat.find h < k := Nat.lt_of_not_ge hnot
  have hstep : Nat.find h + 1 ≤ k := hlt
  have hle := monotone_jumpTime clock hstep
  have hspec : ENNReal.ofReal a < jumpTime clock (Nat.find h + 1) := Nat.find_spec h
  exact (not_lt_of_ge (hle.trans hlower)) hspec

private theorem jumpTime_zero (clock : ℕ → ℝ) : jumpTime clock 0 = 0 := by
  simp [jumpTime, partialSum]


private theorem clockCount_index_spec (clock : ℕ → ℝ) (a : ℝ)
    (hunbounded : ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < jumpTime clock k) :
    let h := exists_clockCount_index hunbounded a
    clockCount clock a = Nat.find h ∧
      (Nat.find h = 0 ∨ jumpTime clock (Nat.find h) ≤ ENNReal.ofReal a) ∧
      ENNReal.ofReal a < jumpTime clock (Nat.find h + 1) := by
  classical
  let h := exists_clockCount_index hunbounded a
  have hcount : clockCount clock a = Nat.find h := by
    unfold clockCount
    rw [dite_eq_left h]
  refine ⟨hcount, ?_, Nat.find_spec h⟩
  cases hn : Nat.find h with
  | zero => exact Or.inl rfl
  | succ k =>
      right
      apply le_of_not_gt
      have hm := Nat.find_min h (m := k) (by omega)
      simpa only [hn] using hm

private theorem clockCount_eq_iff (clock : ℕ → ℝ) {a : ℝ}
    (hunbounded : ∀ M : ℕ, ∃ k, (M : ℝ≥0∞) < jumpTime clock k) (k : ℕ) :
    clockCount clock a = k ↔
      jumpTime clock k ≤ ENNReal.ofReal a ∧
        ENNReal.ofReal a < jumpTime clock (k + 1) := by
  constructor
  · intro hk
    let h := exists_clockCount_index hunbounded a
    obtain ⟨hcount, hlower, hupper⟩ := clockCount_index_spec clock a hunbounded
    change clockCount clock a = Nat.find h at hcount
    have hkfind : Nat.find h = k := hcount.symm.trans hk
    rw [hkfind] at hlower hupper
    refine ⟨?_, hupper⟩
    rcases hlower with hzero | hpos
    · rw [hzero, jumpTime_zero]
      exact bot_le
    · exact hpos
  · rintro ⟨hlower, hupper⟩
    exact clockCount_eq_of_interval clock a k hlower hupper

private theorem integral_convIntegrand (n : ℕ) (a : ℝ) :
    ∫ x, convIntegrand n a x = gammaPDFReal (n + 2) 1 a := by
  by_cases ha : 0 ≤ a
  · have hF := convIntegrand_eq_indicator n (x := a)
    simp_rw [hF]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_div, integral_pow]
    rw [show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      gammaPDFReal_nat]
    simp only [ha, ite_true]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [convIntegrand_eq_zero n (lt_of_not_ge ha)]
    simp [gammaPDFReal, ha]

private noncomputable def betweenSet (a : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ≤ a ∧ a < z.1 + z.2}

private theorem measurableSet_betweenSet (a : ℝ) : MeasurableSet (betweenSet a) := by
  exact (measurable_fst measurableSet_Iic).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

private theorem exp_tail_real (z : ℝ) :
    (expMeasure 1).real (Set.Ioi z) = if 0 ≤ z then Real.exp (-z) else 1 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [show Set.Ioi z = (Set.Iic z)ᶜ by ext; simp, measureReal_compl measurableSet_Iic,
    ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  split_ifs with hz
  · simp
  · simp

private theorem integral_betweenSet_snd (a x : ℝ) :
    ∫ y, (betweenSet a).indicator 1 (x, y) ∂expMeasure 1 =
      gammaPDFReal 1 1 (a - x) := by
  by_cases hx : 0 ≤ a - x
  · have hxa : x ≤ a := sub_nonneg.mp hx
    have hset : (fun y : ℝ => (x, y)) ⁻¹' betweenSet a = Set.Ioi (a - x) := by
      ext y
      simp [betweenSet, hxa, sub_lt_iff_lt_add, add_comm]
    rw [show (fun y : ℝ => (betweenSet a).indicator 1 (x, y)) =
        (Set.Ioi (a - x)).indicator 1 by
      funext y
      rw [← hset]
      rfl]
    rw [integral_indicator_one measurableSet_Ioi, exp_tail_real, gammaPDFReal_one]
    simp only [hx, ite_true]
  · have hzero : (fun y : ℝ => (betweenSet a).indicator 1 (x, y)) = (0 : ℝ → ℝ) := by
      funext y
      apply Set.indicator_of_notMem
      intro hy
      exact hx (sub_nonneg.mpr hy.1)
    rw [hzero, integral_zero']
    simp only [gammaPDFReal_one, hx, ite_false]

private theorem prod_real_betweenSet (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ((gammaMeasure (n + 1) 1).prod (expMeasure 1)).real (betweenSet a) =
      Real.exp (-a) * a ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (gammaMeasure (n + 1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) zero_lt_one
  have hint : Integrable ((betweenSet a).indicator (1 : (ℝ × ℝ) → ℝ))
      ((gammaMeasure (n + 1) 1).prod (expMeasure 1)) := by
    apply Integrable.of_bound
      (measurable_one.indicator (measurableSet_betweenSet a)).aestronglyMeasurable
      1
    filter_upwards [] with z
    simp only [Set.indicator]
    split_ifs <;> norm_num
  rw [← integral_indicator_one (measurableSet_betweenSet a), integral_prod _ hint]
  simp_rw [integral_betweenSet_snd]
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · have hconv (x : ℝ) : (gammaPDF (n + 1) 1 x).toReal •
        gammaPDFReal 1 1 (a - x) = convIntegrand n a x := by
      rw [gammaPDF, ENNReal.toReal_ofReal
        (gammaPDFReal_nonneg (x := x) (a := (n : ℝ) + 1) (by positivity) zero_lt_one),
        smul_eq_mul]
      rw [convIntegrand, show a - x = -x + a by abel]
    simp_rw [hconv]
    rw [integral_convIntegrand, show (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 by
      push_cast; ring, gammaPDFReal_nat]
    simp only [ha, ite_true]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · exact (measurable_gammaPDFReal _ _).ennreal_ofReal
  · filter_upwards [] with x
    exact ENNReal.ofReal_lt_top

private theorem map_blockSum_pair (n : ℕ) :
    Measure.map (fun clock : ℕ → ℝ => (blockSum clock 0 n, clock n)) clockLaw =
      ((sumLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ n : Measure ℝ).prod
        (expMeasure 1)) := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have hpair : (fun clock : ℕ → ℝ => (blockSum clock 0 n, clock n)) =
      (fun clock => (blockSum clock 0 n, blockSum clock n 1)) := by
    funext clock
    simp [blockSum]
  change Measure.map (fun clock : ℕ → ℝ => (blockSum clock 0 n, clock n))
    (iidLaw ν : Measure (ℕ → ℝ)) = _
  rw [hpair, (indepFun_blockSum ν n 1).map_prod_eq_prod_map_map
    (measurable_blockSum 0 n).aemeasurable (measurable_blockSum n 1).aemeasurable,
    iidLaw_map_blockSum]
  congr 1
  simpa [blockSum, ν] using map_coord ν n

private theorem measurable_clockCount (a : ℝ) : Measurable (fun clock => clockCount clock a) := by
  classical
  let P : ℕ → (ℕ → ℝ) → Prop := fun k clock =>
    (¬∃ k, ENNReal.ofReal a < jumpTime clock (k + 1)) ∨
      ENNReal.ofReal a < jumpTime clock (k + 1)
  have hP (clock : ℕ → ℝ) : ∃ k, P k clock := by
    by_cases h : ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1)
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inr hk⟩
    · exact ⟨0, Or.inl h⟩
  have hPm (k : ℕ) : MeasurableSet {clock | P k clock} := by
    apply MeasurableSet.union
    · apply MeasurableSet.compl
      have hm : MeasurableSet (⋃ k : ℕ, {clock : ℕ → ℝ |
          ENNReal.ofReal a < jumpTime clock (k + 1)}) := by
        apply MeasurableSet.iUnion
        intro k
        exact measurableSet_lt measurable_const (measurable_jumpTime (k + 1))
      have heq : {clock : ℕ → ℝ | ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1)} =
          ⋃ k : ℕ, {clock : ℕ → ℝ | ENNReal.ofReal a < jumpTime clock (k + 1)} := by
        ext clock
        simp
      rw [← heq] at hm
      exact hm
    · exact measurableSet_lt measurable_const (measurable_jumpTime (k + 1))
  have hm : Measurable (fun clock : ℕ → ℝ => Nat.find (hP clock)) :=
    Measurable.find (f := fun k (_ : ℕ → ℝ) => k)
      (p := P) (fun k => measurable_const) hPm hP
  convert hm using 1
  funext clock
  by_cases h : ∃ k, ENNReal.ofReal a < jumpTime clock (k + 1)
  · have heq : Nat.find (hP clock) = Nat.find h := Nat.find_congr' (by
      intro k
      simp only [P, h, not_true_eq_false, false_or])
    change clockCount clock a = Nat.find (hP clock)
    unfold clockCount
    rw [dite_eq_left h, heq]
  · have hz : Nat.find (hP clock) = 0 := (Nat.find_eq_zero _).2 (Or.inl h)
    change clockCount clock a = Nat.find (hP clock)
    unfold clockCount
    rw [dite_eq_right h, hz]

private theorem count_real_singleton_zero {a : ℝ} (ha : 0 ≤ a) :
    (Measure.map (fun clock => clockCount clock a) clockLaw).real {0} =
      Real.exp (-a) := by
  rw [measureReal_def, Measure.map_apply (measurable_clockCount a) (measurableSet_singleton 0)]
  have hset : (fun clock => clockCount clock a) ⁻¹' {0} =ᵐ[clockLaw]
      (fun clock : ℕ → ℝ => clock 0) ⁻¹' Set.Ioi a := by
    filter_upwards [ae_goodClock] with clock hclock
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi]
    rw [clockCount_eq_iff clock hclock.2 0]
    simp only [jumpTime, Nat.zero_add,
      partialSum, Finset.sum_range_zero, Finset.sum_range_one, max_eq_right (hclock.1 0).le,
      ENNReal.ofReal_zero, zero_le, true_and]
    rw [ENNReal.ofReal_lt_ofReal_iff (hclock.1 0)]
  rw [measure_congr hset, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  change ((Measure.map (fun clock : ℕ → ℝ => clock 0)
    (iidLaw ν : Measure (ℕ → ℝ))) (Set.Ioi a)).toReal = _
  rw [map_coord ν]
  change (expMeasure 1).real (Set.Ioi a) = Real.exp (-a)
  simpa [ha] using exp_tail_real a

private theorem count_real_singleton_succ (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (Measure.map (fun clock => clockCount clock a) clockLaw).real {n + 1} =
      Real.exp (-a) * a ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [measureReal_def, Measure.map_apply (measurable_clockCount a)
    (measurableSet_singleton (n + 1))]
  have hset : (fun clock => clockCount clock a) ⁻¹' {n + 1} =ᵐ[clockLaw]
      (fun clock : ℕ → ℝ => (blockSum clock 0 (n + 1), clock (n + 1))) ⁻¹'
        betweenSet a := by
    filter_upwards [ae_goodClock] with clock hclock
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [clockCount_eq_iff clock hclock.2 (n + 1)]
    simp only [betweenSet, Set.mem_ofPred_eq, jumpTime,
      partialSum_max_eq_of_pos hclock.1]
    rw [show partialSum clock (n + 1) = blockSum clock 0 (n + 1) by
      exact partialSum_eq_blockSum clock (n + 1),
      show partialSum clock (n + 1 + 1) = blockSum clock 0 (n + 1) + clock (n + 1) by
      simp [partialSum_eq_blockSum, blockSum, Finset.sum_range_succ]]
    have hpos : 0 < blockSum clock 0 (n + 1) + clock (n + 1) := by
      apply add_pos_of_nonneg_of_pos
      · apply Finset.sum_nonneg
        intro i hi
        exact (hclock.1 (0 + i)).le
      · exact hclock.1 (n + 1)
    rw [ENNReal.ofReal_le_ofReal_iff ha, ENNReal.ofReal_lt_ofReal_iff hpos]
  rw [measure_congr hset, ← Measure.map_apply
    ((measurable_blockSum 0 (n + 1)).prodMk (measurable_pi_apply (n + 1)))
    (measurableSet_betweenSet a), map_blockSum_pair, sumLaw_exp]
  exact prod_real_betweenSet n ha

private theorem map_clockCount {a : ℝ} (ha : 0 ≤ a) :
    Measure.map (fun clock => clockCount clock a) clockLaw =
      poissonMeasure ⟨a, ha⟩ := by
  let r : ℝ≥0 := ⟨a, ha⟩
  change Measure.map (fun clock => clockCount clock a) clockLaw = poissonMeasure r
  let _ : IsProbabilityMeasure clockLaw := by unfold clockLaw; infer_instance
  let _ : IsProbabilityMeasure (Measure.map (fun clock => clockCount clock a) clockLaw) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_clockCount a).aemeasurable).2 inferInstance
  apply MeasureTheory.ext_iff_measureReal_singleton.2
  intro n
  cases n with
  | zero =>
      rw [count_real_singleton_zero ha, poissonMeasure_real_singleton r]
      norm_num [r]
      rfl
  | succ n =>
      rw [count_real_singleton_succ n ha, poissonMeasure_real_singleton r]
      rfl

end BGW.Probability.Feller.UniformizationAux
