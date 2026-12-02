/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.YuleIndividualClocks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Yule population marginals

For `lam > 0` and `t ≥ 0`, the Yule population started from one individual has the geometric law
`P(Y_t = k) = exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ (k - 1)` for `k ≥ 1`, under both the
holding-time construction and the individual-clock construction. The population level sets are
measurable, so these masses are genuine probabilities under the two probability laws.

The population is right-continuous at birth times. At `t = 0` its law is
`MeasureTheory.Measure.dirac 1`. The exponent `k - 1` is natural subtraction, fenced by `1 ≤ k`;
Lean's convention `0 ^ 0 = 1` gives mass one at `k = 1`, while `k > 1` has mass zero.
Nonexplosion excludes the population-zero fallback almost surely.

For a holding-time path `ω : ℕ → ℝ`, `RealWalk.partialSum ω n` remains the birth time `J_n`.
Population probabilities are actual set masses under `yuleHoldingLaw lam`, with the real formula
converted by `ENNReal.ofReal`. For individual clocks, the population is evaluated directly on
`fun n => yuleClockGap ξ n`.

Source: [Kortchemski2015], Proposition 1.3(ii).
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory Set
open BGW.Probability
open scoped BigOperators ENNReal

private theorem integral_exp_mul_zero {c t : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..t, Real.exp (c * x)) = (Real.exp (c * t) - 1) / c := by
  have hderiv (x : ℝ) : deriv (fun x => Real.exp (c * x) / c) x =
      Real.exp (c * x) := by
    simpa [hc] using (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).deriv
  rw [intervalIntegral.integral_deriv_eq_sub'
    (f := fun x => Real.exp (c * x) / c) (funext hderiv)
    (fun x _ => (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).differentiableAt) (by fun_prop)]
  simp [mul_zero, Real.exp_zero]
  field_simp

private theorem yule_integral_recurrence (lam : ℝ) (hlam : 0 < lam) {t : ℝ}
    (ht : 0 ≤ t) (n : ℕ) :
    (∫ x, (Set.Iic t).indicator
      (fun x => (1 - Real.exp (-(lam * (t - x)))) ^ n) x
      ∂expMeasure (lam * ((n : ℝ) + 1))) =
      (1 - Real.exp (-(lam * t))) ^ (n + 1) := by
  let r : ℝ := lam * ((n : ℝ) + 1)
  have hr : 0 < r := mul_pos hlam (by positivity)
  change (∫ x, (Set.Iic t).indicator
    (fun x => (1 - Real.exp (-(lam * (t - x)))) ^ n) x ∂expMeasure r) = _
  change (∫ x, (Set.Iic t).indicator
    (fun x => (1 - Real.exp (-(lam * (t - x)))) ^ n) x
    ∂volume.withDensity (exponentialPDF r)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDF r)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hreal : (∫ x, (exponentialPDF r x).toReal •
      (Set.Iic t).indicator (fun x => (1 - Real.exp (-(lam * (t - x)))) ^ n) x) =
      ∫ x in Set.Icc 0 t, r * Real.exp (-(r * x)) *
        (1 - Real.exp (-(lam * (t - x)))) ^ n := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) t
    · have hx0 : 0 ≤ x := hx.1
      have hxt : x ≤ t := hx.2
      simp only [Set.indicator_of_mem hx, smul_eq_mul]
      rw [Set.indicator_of_mem (s := Set.Iic t) hxt]
      rw [exponentialPDF_of_nonneg hx0,
        ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_pos _).le)]
    · have hnot : ¬(0 ≤ x ∧ x ≤ t) := by simpa [Set.mem_Icc] using hx
      simp only [Set.indicator_of_notMem hx]
      by_cases hx0 : 0 ≤ x
      · have hxt : ¬x ≤ t := fun h => hnot ⟨hx0, h⟩
        rw [Set.indicator_of_notMem (s := Set.Iic t) hxt]
        simp
      · have hxneg : x < 0 := lt_of_not_ge hx0
        have hpdf : exponentialPDF r x = 0 := exponentialPDF_of_neg hxneg
        simp [hpdf]
  rw [hreal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  have hpow (x : ℝ) : (1 - Real.exp (-(lam * (t - x)))) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * Real.exp (-(lam * (t - x))) ^ j * n.choose j := by
    rw [show 1 - Real.exp (-(lam * (t - x))) =
      -Real.exp (-(lam * (t - x))) + 1 by ring, add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [one_pow, mul_one]
    rw [neg_pow]
  simp_rw [hpow, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
        (∫ x in (0 : ℝ)..t, r * Real.exp (-(r * x)) *
          ((-1 : ℝ) ^ j * Real.exp (-(lam * (t - x))) ^ j * n.choose j)) =
        (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
          (Real.exp (-(lam * t)) ^ j - Real.exp (-(lam * t)) ^ (n + 1)) := by
      have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hc : lam * (j : ℝ) - r ≠ 0 := by
        have hjn : (j : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hjle
        have hpos : 0 < lam * ((n : ℝ) + 1 - j) := mul_pos hlam (sub_pos.mpr hjn)
        rw [show lam * (j : ℝ) - r = -(lam * ((n : ℝ) + 1 - j)) by
          dsimp [r]; ring]
        exact neg_ne_zero.mpr hpos.ne'
      have hexp (x : ℝ) : Real.exp (-(lam * (t - x))) ^ j =
          Real.exp (-(lam * t)) ^ j * Real.exp ((lam * (j : ℝ)) * x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      have hfun : (fun x : ℝ => r * Real.exp (-(r * x)) *
          ((-1 : ℝ) ^ j * Real.exp (-(lam * (t - x))) ^ j * n.choose j)) =
          (fun x : ℝ => ((-1 : ℝ) ^ j * Real.exp (-(lam * t)) ^ j *
            (n.choose j : ℝ) * r) * Real.exp ((lam * (j : ℝ) - r) * x)) := by
        funext x
        rw [hexp]
        calc
          _ = ((-1 : ℝ) ^ j * Real.exp (-(lam * t)) ^ j * (n.choose j : ℝ) * r) *
              (Real.exp (-(r * x)) * Real.exp ((lam * (j : ℝ)) * x)) := by ring
          _ = ((-1 : ℝ) ^ j * Real.exp (-(lam * t)) ^ j * (n.choose j : ℝ) * r) *
              Real.exp (-(r * x) + (lam * (j : ℝ)) * x) := by rw [Real.exp_add]
          _ = _ := by congr 2; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_exp_mul_zero hc]
      have hexpt : Real.exp ((lam * (j : ℝ) - r) * t) *
          Real.exp (-(lam * t)) ^ j = Real.exp (-(lam * t)) ^ (n + 1) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        dsimp [r]
        push_cast
        ring
      have hchoose := Nat.choose_mul_succ_eq n j
      have hchooseR : (n.choose j : ℝ) * ((n : ℝ) + 1) =
          ((n + 1).choose j : ℝ) * ((n : ℝ) + 1 - j) := by
        have hcR := congrArg (fun m : ℕ => (m : ℝ)) hchoose
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcR
        rw [Nat.cast_sub (by omega : j ≤ n + 1)] at hcR
        push_cast at hcR
        exact hcR
      have ha : Real.exp (-(lam * t)) ^ j ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
      rw [(eq_div_iff ha).mpr hexpt]
      field_simp [hc, ha]
      dsimp [r] at *
      ring_nf at hchooseR ⊢
      linear_combination
        (lam * (Real.exp (-(lam * t)) * Real.exp (-(lam * t)) ^ n -
          Real.exp (-(lam * t)) ^ j)) * hchooseR
    rw [Finset.sum_congr rfl hterm]
    have haltsum : (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) = (-1 : ℝ) ^ n := by
      have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := n)
      simpa [Nat.choose_self] using congrArg (fun z : ℤ => (z : ℝ)) h
    have hbin : (1 - Real.exp (-(lam * t))) ^ (n + 1) =
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * Real.exp (-(lam * t)) ^ j) +
        (-1 : ℝ) ^ (n + 1) * Real.exp (-(lam * t)) ^ (n + 1) := by
      rw [show 1 - Real.exp (-(lam * t)) = -Real.exp (-(lam * t)) + 1 by ring,
        add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
      rw [neg_pow]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [neg_pow]
      ring
    calc
      (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
          (Real.exp (-(lam * t)) ^ j - Real.exp (-(lam * t)) ^ (n + 1))) =
          (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) *
            Real.exp (-(lam * t)) ^ j) - Real.exp (-(lam * t)) ^ (n + 1) *
          (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
      _ = _ := by rw [hbin, haltsum]; ring
  · intro j hj
    exact (by fun_prop : Continuous (fun x : ℝ => r * Real.exp (-(r * x)) *
      ((-1 : ℝ) ^ j * Real.exp (-(lam * (t - x))) ^ j * n.choose j))).intervalIntegrable 0 t

private theorem yuleBirthTime_ae_nonneg (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    ∀ᵐ ω ∂yuleHoldingLaw lam, 0 ≤ RealWalk.partialSum ω n := by
  filter_upwards [ae_forall_pos_of_exponential (yuleHoldingLaw lam)
    (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) (fun i : ℕ => lam * ((i : ℝ) + 1))
    (fun _ => measurable_pi_apply _) (yuleHoldingLaw_map_eval lam hlam)] with ω hω
  exact Finset.sum_nonneg fun i _ => (hω i).le

private theorem yuleBirthTime_cdf (lam : ℝ) (hlam : 0 < lam) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (yuleHoldingLaw lam) {ω | RealWalk.partialSum ω n ≤ t} =
      ENNReal.ofReal ((1 - Real.exp (-(lam * t))) ^ n) := by
  let _ : IsProbabilityMeasure (yuleHoldingLaw lam) :=
    isProbabilityMeasure_yuleHoldingLaw lam hlam
  induction n generalizing t with
  | zero => simp [RealWalk.partialSum, ht]
  | succ n ih =>
      let r : ℝ := lam * ((n : ℝ) + 1)
      have hr : 0 < r := mul_pos hlam (by positivity)
      let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
      let f : ℝ → ℝ := (Set.Iic t).indicator
        (fun x => (1 - Real.exp (-(lam * (t - x)))) ^ n)
      have hf_of_le (x : ℝ) (hx : x ≤ t) :
          f x = (1 - Real.exp (-(lam * (t - x)))) ^ n := by
        dsimp [f]
        exact Set.indicator_of_mem (s := Set.Iic t) hx _
      have hf_of_not_le (x : ℝ) (hx : ¬x ≤ t) : f x = 0 := by
        dsimp [f]
        exact Set.indicator_of_notMem (s := Set.Iic t) hx _
      have hf_meas : Measurable f := by
        dsimp [f]
        exact Measurable.indicator (by fun_prop) measurableSet_Iic
      have hf_nonneg (x : ℝ) : 0 ≤ f x := by
        by_cases hx : x ≤ t
        · rw [hf_of_le x hx]
          exact pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
            have := sub_nonneg.mpr hx
            nlinarith))) n
        · rw [hf_of_not_le x hx]
      have hf_le (x : ℝ) : ‖f x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hf_nonneg x)]
        by_cases hx : x ≤ t
        · rw [hf_of_le x hx]
          apply pow_le_one₀
          · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
              have := sub_nonneg.mpr hx
              nlinarith))
          · linarith [Real.exp_pos (-(lam * (t - x)))]
        · rw [hf_of_not_le x hx]
          exact zero_le_one
      have hf_int : Integrable f (expMeasure r) :=
        Integrable.of_bound hf_meas.aestronglyMeasurable 1
          (Filter.Eventually.of_forall hf_le)
      have hpair : Measurable (fun ω : ℕ → ℝ =>
          (RealWalk.partialSum ω n, ω n)) :=
        (RealWalk.measurable_partialSum n).prodMk (measurable_pi_apply n)
      have hi := (iIndepFun_yuleHoldingLaw lam hlam).indepFun_sum_range_succ
        (fun _ => measurable_pi_apply _) n
      have hi' : IndepFun (fun ω : ℕ → ℝ => RealWalk.partialSum ω n)
          (fun ω : ℕ → ℝ => ω n) (yuleHoldingLaw lam) := by
        have hsum : (∑ j ∈ Finset.range n, fun ω : ℕ → ℝ => ω j) =
            (fun ω : ℕ → ℝ => RealWalk.partialSum ω n) := by
          funext ω
          simp [RealWalk.partialSum]
        rw [hsum] at hi
        exact hi
      have hprod := hi'.map_prod_eq_prod_map_map
        (RealWalk.measurable_partialSum n).aemeasurable
        (measurable_pi_apply n).aemeasurable
      have hset : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ t} :=
        measurableSet_le (measurable_fst.add measurable_snd) measurable_const
      have hcalc : (yuleHoldingLaw lam) {ω | RealWalk.partialSum ω (n + 1) ≤ t} =
          ∫⁻ x, ENNReal.ofReal (f x) ∂expMeasure r := by
        calc
          (yuleHoldingLaw lam) {ω | RealWalk.partialSum ω (n + 1) ≤ t} =
              ((yuleHoldingLaw lam).map (fun ω : ℕ → ℝ =>
                (RealWalk.partialSum ω n, ω n))) {z : ℝ × ℝ | z.1 + z.2 ≤ t} := by
            rw [Measure.map_apply hpair hset]
            congr 1
            ext ω
            simp [RealWalk.partialSum, Finset.sum_range_succ]
          _ = (((yuleHoldingLaw lam).map (fun ω : ℕ → ℝ =>
                RealWalk.partialSum ω n)).prod
              ((yuleHoldingLaw lam).map (fun ω : ℕ → ℝ => ω n)))
                {z : ℝ × ℝ | z.1 + z.2 ≤ t} := by rw [hprod]
          _ = (((yuleHoldingLaw lam).map (fun ω : ℕ → ℝ =>
                RealWalk.partialSum ω n)).prod (expMeasure r))
                {z : ℝ × ℝ | z.1 + z.2 ≤ t} := by
            rw [yuleHoldingLaw_map_eval lam hlam n]
          _ = ∫⁻ x, ((yuleHoldingLaw lam).map (fun ω : ℕ → ℝ =>
                RealWalk.partialSum ω n)) {y : ℝ | y + x ≤ t} ∂expMeasure r := by
            rw [Measure.prod_apply_symm hset]
            apply lintegral_congr
            intro x
            rfl
          _ = ∫⁻ x, (yuleHoldingLaw lam)
                {ω | RealWalk.partialSum ω n ≤ t - x} ∂expMeasure r := by
            apply lintegral_congr
            intro x
            rw [show {y : ℝ | y + x ≤ t} = Set.Iic (t - x) by
              ext y
              simp [le_sub_iff_add_le], Measure.map_apply
              (RealWalk.measurable_partialSum n) measurableSet_Iic]
            rfl
          _ = ∫⁻ x, ENNReal.ofReal (f x) ∂expMeasure r := by
            apply lintegral_congr
            intro x
            by_cases hx : x ≤ t
            · rw [ih (sub_nonneg.mpr hx), hf_of_le x hx]
            · have hs : t - x < 0 := sub_neg.mpr (lt_of_not_ge hx)
              have hnull : (yuleHoldingLaw lam)
                  {ω | RealWalk.partialSum ω n ≤ t - x} = 0 := by
                have heq : {ω | RealWalk.partialSum ω n ≤ t - x} =ᵐ[yuleHoldingLaw lam]
                    (∅ : Set (ℕ → ℝ)) := by
                  filter_upwards [yuleBirthTime_ae_nonneg lam hlam n] with ω hω
                  apply propext
                  simp only [Set.mem_empty_iff_false, iff_false]
                  exact not_le_of_gt (hs.trans_le hω)
                rw [measure_congr heq]
                simp
              rw [hnull, hf_of_not_le x hx, ENNReal.ofReal_zero]
      rw [hcalc, ← ofReal_integral_eq_lintegral_ofReal hf_int
        (Filter.Eventually.of_forall hf_nonneg), yule_integral_recurrence lam hlam ht n]

/-- For a positive-rate Yule process started from one individual, the population at every
nonnegative time has the geometric marginal
`P(Y_t = k) = exp (-(lam * t)) * (1 - exp (-(lam * t))) ^ (k - 1)` for `1 ≤ k`.
This is [Kortchemski2015], Proposition 1.3(ii), including its Dirac-at-one boundary case
`t = 0`. -/
theorem yuleHoldingLaw_yulePopulation_eq
    (lam : ℝ) (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    (yuleHoldingLaw lam) {ω | yulePopulation ω t = k} =
      ENNReal.ofReal (Real.exp (-(lam * t)) *
        (1 - Real.exp (-(lam * t))) ^ (k - 1)) := by
  let P := yuleHoldingLaw lam
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let M : Set (ℕ → ℝ) := {ω |
    RealWalk.partialSum ω (k - 1) ≤ RealWalk.partialSum ω k}
  let A : Set (ℕ → ℝ) := {ω | RealWalk.partialSum ω (k - 1) ≤ t} ∩ M
  let B : Set (ℕ → ℝ) := {ω | RealWalk.partialSum ω k ≤ t} ∩ M
  have hm : ∀ᵐ ω ∂P, ω ∈ M := by
    filter_upwards [yule_strictMono_birthTimes lam hlam] with ω hω
    exact hω.monotone (Nat.sub_le k 1)
  have hM : MeasurableSet M :=
    measurableSet_le (RealWalk.measurable_partialSum (k - 1))
      (RealWalk.measurable_partialSum k)
  have hB : MeasurableSet B :=
    (measurableSet_le (RealWalk.measurable_partialSum k) measurable_const).inter hM
  have hsub : B ⊆ A := by
    intro ω hω
    change RealWalk.partialSum ω k ≤ t ∧
      RealWalk.partialSum ω (k - 1) ≤ RealWalk.partialSum ω k at hω
    change RealWalk.partialSum ω (k - 1) ≤ t ∧
      RealWalk.partialSum ω (k - 1) ≤ RealWalk.partialSum ω k
    exact ⟨hω.2.trans hω.1, hω.2⟩
  have heq : {ω | yulePopulation ω t = k} =ᵐ[P] A \ B := by
    filter_upwards [hm, yule_strictMono_birthTimes lam hlam] with ω hω hstrict
    apply propext
    have hiff := yulePopulation_eq_iff (t := t) (k := k) hstrict.monotone hk
    change yulePopulation ω t = k ↔
      (RealWalk.partialSum ω (k - 1) ≤ t ∧ RealWalk.partialSum ω (k - 1) ≤
        RealWalk.partialSum ω k) ∧
      ¬(RealWalk.partialSum ω k ≤ t ∧ RealWalk.partialSum ω (k - 1) ≤
        RealWalk.partialSum ω k)
    rw [show (RealWalk.partialSum ω (k - 1) ≤ t ∧
        t < RealWalk.partialSum ω k) ↔
      (RealWalk.partialSum ω (k - 1) ≤ t ∧ RealWalk.partialSum ω (k - 1) ≤
        RealWalk.partialSum ω k) ∧
      ¬(RealWalk.partialSum ω k ≤ t ∧ RealWalk.partialSum ω (k - 1) ≤
        RealWalk.partialSum ω k) from by
          constructor
          · rintro ⟨hprev, hcur⟩
            exact ⟨⟨hprev, hω⟩, fun h => (not_lt_of_ge h.1) hcur⟩
          · rintro ⟨⟨hprev, hmle⟩, hnot⟩
            exact ⟨hprev, lt_of_not_ge fun hcur => hnot ⟨hcur, hmle⟩⟩] at hiff
    exact hiff
  have hmeasureA : P A = P {ω | RealWalk.partialSum ω (k - 1) ≤ t} := by
    apply measure_congr
    filter_upwards [hm] with ω hω
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left hω]
  have hmeasureB : P B = P {ω | RealWalk.partialSum ω k ≤ t} := by
    apply measure_congr
    filter_upwards [hm] with ω hω
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left hω]
  rw [measure_congr heq, measure_sdiff hsub hB.nullMeasurableSet (measure_ne_top _ _),
    hmeasureA, hmeasureB, yuleBirthTime_cdf lam hlam (k - 1) ht,
    yuleBirthTime_cdf lam hlam k ht, ← ENNReal.ofReal_sub
      ((1 - Real.exp (-(lam * t))) ^ (k - 1)) (pow_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) k)]
  congr 1
  have hkpow : (1 - Real.exp (-(lam * t))) ^ k =
      (1 - Real.exp (-(lam * t))) ^ (k - 1) * (1 - Real.exp (-(lam * t))) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hkpow]
  ring

/-- The population built from the individual clocks has the same geometric marginal as the
holding-time construction. Equality of the whole gap-sequence laws transports every time
marginal, with no separate finite-prefix argument required from downstream consumers. -/
theorem yuleClockSourceLaw_yulePopulation_eq
    (lam : ℝ) (hlam : 0 < lam) {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    (yuleClockSourceLaw lam hlam)
        {ξ | yulePopulation (fun n => yuleClockGap ξ n) t = k} =
      ENNReal.ofReal (Real.exp (-(lam * t)) *
        (1 - Real.exp (-(lam * t))) ^ (k - 1)) := by
  rw [← yuleHoldingLaw_yulePopulation_eq lam hlam ht hk,
    ← yuleClockGap_sequence_law lam hlam,
    Measure.map_apply (Measurable.of_eval fun n => measurable_yuleClockGap n)
      (measurableSet_eq_fun (measurable_yulePopulation t) measurable_const)]
  apply congrArg (fun s : Set (ℕ → ℝ) => yuleClockSourceLaw lam hlam s)
  ext ξ
  rfl

end BGW.RandomGrowth
