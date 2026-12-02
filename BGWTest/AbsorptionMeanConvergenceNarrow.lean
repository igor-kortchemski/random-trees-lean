/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionMeanConvergence
import BGW.Analysis.RegularVariation.Consequences
import BGW.Skorokhod.DLocBasic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Narrow test consumer for absorption-time real moments and mean convergence. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory BoundedContinuousFunction
namespace BGW.Probability.TimeChange
open BGW.Skorokhod BGW.Analysis.RegularVariation BGW.Probability

/-! The seven public declarations are available at their exact elaborated signatures through
an ordinary import of `AbsorptionMeanConvergence`. -/
example : type_of% @tendsto_integral_rpow_of_lintegral_rpow_le :=
  @tendsto_integral_rpow_of_lintegral_rpow_le
example : type_of% @lintegral_absorptionTime_div_rpow_le :=
  @lintegral_absorptionTime_div_rpow_le
example : type_of% @tendsto_absorptionTime_rpow_div_integral :=
  @tendsto_absorptionTime_rpow_div_integral
example : type_of% @lintegral_exponentialClockLifetime_eq :=
  @lintegral_exponentialClockLifetime_eq
example : type_of% @ae_exponentialClockLifetime_ne_top_of_exp :=
  @ae_exponentialClockLifetime_ne_top_of_exp
example : type_of% @lintegral_absorptionTime_le_add_sum :=
  @lintegral_absorptionTime_le_add_sum
example : type_of% @tendsto_absorptionTime_mean_div :=
  @tendsto_absorptionTime_mean_div

private noncomputable abbrev acceptanceDescent : Kernel ℕ ℕ :=
  Kernel.deterministic (fun j : ℕ => j - 1) (measurable_of_countable _)
private theorem descent_law (i : ℕ) : canonicalChainMeasure acceptanceDescent i = Measure.dirac
    (fun k => i - k) := by
  rw [canonicalChainMeasure_deterministic]
  congr 1
  funext k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; omega
private theorem descent_hit (L i : ℕ) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic L) 0 (fun k => i - k) =
      ((i - L : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · exact hittingAfter_le_of_mem (Nat.zero_le _) (show i - (i - L) ≤ L by omega)
  · by_contra! hlt
    obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp hlt
    have hj' : j < i - L := by exact_mod_cast hj.2
    change i - j ≤ L at hmem
    omega
private theorem descent_time (L i : ℕ) :
    extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) L (fun k => i - k) =
      (i - L : ℕ) := by
  exact (congrArg (fun m : WithTop ℕ => ENat.toENNReal m) (descent_hit L i)).trans
    (ENat.toENNReal_coe (i - L))
private theorem regularlyVaryingSeq_natCast : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  rw [Real.rpow_one]
  convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
    tendsto_natCast_atTop_atTop using 1
  rfl
private theorem descent_nonexplosive (c : ℝ) : ∀ M i, ∀ᵐ x ∂canonicalChainMeasure
    acceptanceDescent i, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x = ⊤ →
      ¬ Summable (fun k => (c * (x k : ℝ))⁻¹) := by
  intro M i
  rw [descent_law]
  have h : ∀ᵐ x ∂Measure.dirac (fun k => i - k), x = fun k => i - k := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  filter_upwards [h] with x hx htop
  rw [hx, descent_time] at htop; exact (ENNReal.natCast_ne_top _ htop).elim
private theorem exists_descent_coupling (c : ℝ) (hc : 0 < c) (n : ℕ) : ∃ (Ω : Type) (_ :
    MeasurableSpace Ω), Nonempty (LampertiCoupling Ω acceptanceDescent (fun j : ℕ => c * (j :
    ℝ)) n) := by
  apply exists_lampertiCoupling (P := acceptanceDescent) (a := fun j => c * (j : ℝ))
    (fun j hj => mul_pos hc (by exact_mod_cast (show 0 < j by omega))) (descent_nonexplosive c)
private theorem measureReal_mono_ae' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) :
    μ.real s ≤ μ.real t :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
private theorem diracProba_map_const {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (x : Ω) (y : Ω') :
    (diracProba x).map (fun _ => y) = diracProba y := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun _ : Ω => y) (Measure.dirac x) = Measure.dirac y
  rw [Measure.map_const, measure_univ, one_smul]
private theorem measurable_local_eval (L : DLoc) : Measurable L.1 := DLoc.measurable_eval₂.comp
    (measurable_const.prodMk measurable_id)
private theorem descent_raw_rate {Ω : Type*} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) (C : LampertiCoupling Ω acceptanceDescent
      (fun j : ℕ => c * (j : ℝ)) n) {ω : Ω} (hchain : C.chain ω = fun k => n - k)
    (M : ℕ) (T : ℝ≥0) :
    let a (j : ℕ) := c * (j : ℝ)
    let k := ⌊C.clock ω (a n * lampertiCappedIntegral a M n (C.logPath M ω) T)⌋₊
    let j := n - min k (n - M)
    stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp ((C.logPath M ω).1 T)⌋₊ / a n =
      if M < j then (j : ℝ) / n else 0 := by
  intro a k j
  have he := C.logPath_eval M ω T hn
  change (n : ℝ) * Real.exp ((C.logPath M ω).1 T) =
    (if M = 0 ∧ stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
      (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0) k (C.chain ω) = 0 then 1 / 2 else
      max 1 (stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
        (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0) k (C.chain ω))) at he
  simp only [hchain, stoppedProcess, descent_hit] at he
  change (n : ℝ) * Real.exp ((C.logPath M ω).1 T) =
    (if M = 0 ∧ (j : ℝ) = 0 then 1 / 2 else max 1 ↑j) at he
  rw [he]
  by_cases hj : j = 0
  · by_cases hM : M = 0
    · simp only [hj, hM, Nat.cast_zero, and_self, ite_true, lt_self_iff_false, ite_false]
      norm_num
    · have hle : 1 ≤ M := Nat.pos_of_ne_zero hM
      simp [hj, hM, stoppedLampertiRate_of_le hle]
  · have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Nat.cast_eq_zero, hj, and_false, ite_false, max_eq_right hjpos, Nat.floor_natCast]
    unfold stoppedLampertiRate
    split_ifs
    · dsimp only [a]
      exact mul_div_mul_left _ _ hc.ne'
    · simp
private theorem descent_scaled_regVar {c : ℝ} (hc : 0 < c) : RegularlyVaryingSeq 1 (fun n : ℕ =>
    c * (n : ℝ)) := by
  intro r hr
  convert regularlyVaryingSeq_natCast r hr using 1
  funext n
  exact mul_div_mul_left _ _ hc.ne'
private theorem descent_chain_ae {Ω : Type*} [MeasurableSpace Ω] {a : ℕ → ℝ} {n : ℕ} (C :
    LampertiCoupling Ω acceptanceDescent a n) :
    ∀ᵐ ω ∂(C.law : Measure Ω), C.chain ω = fun k => n - k := by
  have h : ∀ᵐ x ∂canonicalChainMeasure acceptanceDescent n, x = fun k => n - k := by
    rw [descent_law, ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  rw [← C.chain_law] at h
  exact ae_of_ae_map C.measurable_chain.aemeasurable h
private theorem descent_exponential_error {Ω : Type*} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c)
    {M n : ℕ} (hM : 1 ≤ M) (hn : M ≤ n) (C : LampertiCoupling Ω acceptanceDescent
      (fun j : ℕ => c * (j : ℝ)) n) {ω : Ω} (hchain : C.chain ω = fun k => n - k)
    (T : ℝ≥0)
    {e : ℝ} (he : 0 ≤ e)
    (hclock : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), |C.clock ω (c * n * t) / (c * n) - t| ≤ e) :
    Antitone (fun u : ℝ≥0 => Real.exp ((C.logPath M ω).1 u)) ∧
      ∀ u : ℝ≥0, u ≤ T → |Real.exp ((C.logPath M ω).1 u) - Real.exp (-(c * u))| ≤
        (M : ℝ) / n + c * e + c * Real.sqrt (2 * (T : ℝ) ^ 2 * (2 *
    (M : ℝ) / n + c * e)) := by
  let a (j : ℕ) := c * (j : ℝ)
  let L := C.logPath M ω
  let r (s : ℝ) := stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ / a n
  let I (s : ℝ) := ∫ v in 0..s, r v
  let W (s : ℝ) := C.clock ω (a n * I s)
  let J (s : ℝ) := n - min ⌊W s⌋₊ (n - M)
  have hn₁ := hM.trans hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn₁
  have han : 0 < a n := mul_pos hc hn₀
  have hrate (s : ℝ≥0) := descent_raw_rate hc hn₁ C hchain M s
  have hb (s : ℝ) : 0 ≤ r s ∧ r s ≤ 1 := by
    have h := hrate s.toNNReal
    change r s = if M < n - min _ (n - M) then ((n - min _ (n - M) : ℕ) : ℝ) / n
      else 0 at h
    rw [h]
    split_ifs
    · exact ⟨by positivity, (div_le_one hn₀).mpr (by exact_mod_cast Nat.sub_le _ _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hrm : Measurable r :=
    ((measurable_of_countable (stoppedLampertiRate a M)).comp
      (Nat.measurable_floor.comp (measurable_const.mul (Real.measurable_exp.comp
          ((measurable_local_eval L).comp continuous_real_toNNReal.measurable))))).div_const _
  have hint (u v : ℝ) : IntervalIntegrable r volume u v :=
    intervalIntegrable_iff.mpr
      (IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
        hrm.aestronglyMeasurable 1 (ae_of_all _ fun s => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hb s).1] using (hb s).2))
  have hI : Continuous I := intervalIntegral.continuous_primitive hint 0
  have hEq (s : ℝ) (hs : 0 ≤ s) : I s = lampertiCappedIntegral a M n L s.toNNReal := by
    rw [show I s = ∫ v in 0..s, r v from rfl, intervalIntegral.integral_of_le hs,
      lampertiCappedIntegral, Real.coe_toNNReal _ hs]
  have hslope (s : ℝ) (hs : 0 ≤ s) : r s = if M < J s then (J s : ℝ) / n else 0 := by
    have h := hrate s.toNNReal
    dsimp only at h
    rw [← hEq s hs] at h
    exact h
  have hIRange (s : ℝ) (hs : 0 ≤ s) : I s ∈ Icc 0 s := by
    refine ⟨intervalIntegral.integral_nonneg_of_forall hs (fun t => (hb t).1), ?_⟩
    have hh := intervalIntegral.integral_mono_on hs (hint 0 s)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => (hb t).2)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] using hh
  have hIm : Monotone I := by
    intro u v huv
    have h := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u v)
    exact (le_add_of_nonneg_right
      (intervalIntegral.integral_nonneg_of_forall huv (fun t => (hb t).1))).trans_eq h
  have hW (s : ℝ) : ContinuousWithinAt W (Ici s) s := by
    have hm : Continuous (fun u : ℝ => a n * I u) := continuous_const.mul hI
    have hmap : MapsTo (fun u : ℝ => a n * I u) (Ici s) (Ici (a n * I s)) :=
      fun _ ht => mul_le_mul_of_nonneg_left (hIm ht) han.le
    have hw := continuousWithinAt_Ioi_iff_Ici.mp ((C.clock_poisson.2.1 ω).1 (a n * I s))
    exact ContinuousWithinAt.comp (f := fun u : ℝ => a n * I u)
      hw hm.continuousAt.continuousWithinAt hmap
  have hright (s : ℝ) (hs : 0 ≤ s) : ContinuousWithinAt r (Ici s) s := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp (hW s) 1 zero_lt_one, self_mem_nhdsWithin]
      with v hv hvs
    obtain ⟨j, hj⟩ := C.clock_poisson.2.2.2.2.1 ω (a n * I s)
    obtain ⟨k, hk⟩ := C.clock_poisson.2.2.2.2.1 ω (a n * I v)
    change W s = j at hj
    change W v = k at hk
    rw [Real.dist_eq, hj, hk, abs_lt] at hv
    have heq : j = k := by
      by_contra h
      rcases lt_or_gt_of_ne h with h' | h'
      · have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h'
        linarith
      · have hh : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h'
        linarith
    rw [hslope v (hs.trans hvs), hslope s hs, show J v = J s from by simp only [J, hj, hk, heq]]
  let G (s : ℝ) := max (1 - c * s) 0
  let g (s : ℝ) := (1 - Real.exp (-(c * s))) / c
  let d (s : ℝ) := I s - g s
  let B := 2 * (M : ℝ) / n + c * e
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG : Antitone G := fun u v huv =>
    max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left huv hc.le) _) le_rfl
  have hJBound (s : ℝ) {k : ℕ} (hk : W s = k) :
      |(J s : ℝ) / n - max (1 - (k : ℝ) / n) 0| ≤ (M : ℝ) / n := by
    have hJ : J s = max M (n - k) := by
      dsimp [J]
      rw [hk, Nat.floor_natCast]
      omega
    have hmax : max (1 - (k : ℝ) / n) 0 = (↑(n - k) : ℝ) / n := by
      by_cases hk' : k ≤ n
      · rw [Nat.cast_sub hk', sub_div, div_self hn₀.ne',
          max_eq_left (sub_nonneg.mpr ((div_le_one hn₀).mpr (by exact_mod_cast hk')))]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk'), Nat.cast_zero, zero_div,
          max_eq_right (sub_nonpos.mpr
            ((one_le_div₀ hn₀).mpr (by exact_mod_cast le_of_not_ge hk')))]
    rw [hJ, hmax, Nat.cast_max, ← sub_div, abs_div, abs_of_pos hn₀,
      div_le_div_iff_of_pos_right hn₀, ← max_sub_sub_right, sub_self]
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hR (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) : |r s - G (I s)| ≤ B := by
    obtain ⟨k, hk⟩ := C.clock_poisson.2.2.2.2.1 ω (a n * I s)
    change W s = k at hk
    have hj : |r s - (J s : ℝ) / n| ≤ (M : ℝ) / n := by
      rw [hslope s hs.1]
      split_ifs with h
      · simp [div_nonneg (Nat.cast_nonneg M) hn₀.le]
      · rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_of_not_gt h) hn₀.le
    have hj' := hJBound s hk
    have hsmall := hclock (I s) ⟨(hIRange s hs.1).1, (hIRange s hs.1).2.trans hs.2⟩
    change |W s / (c * n) - I s| ≤ e at hsmall
    rw [hk] at hsmall
    have heq : 1 - (k : ℝ) / n - (1 - c * I s) = -c * ((k : ℝ) / (c * n) - I s) := by
      field_simp
      ring
    have htail := abs_max_sub_max_le_abs (1 - (k : ℝ) / n) (1 - c * I s) 0
    rw [heq, abs_mul, abs_neg, abs_of_pos hc] at htail
    have ht := htail.trans (mul_le_mul_of_nonneg_left hsmall hc.le)
    have htri := (dist_triangle4 (r s) ((J s : ℝ) / n) (max (1 - (k : ℝ) / n) 0) (G (I s)))
    simp only [Real.dist_eq] at htri
    refine htri.trans ?_
    change _ + _ + |max (1 - (k : ℝ) / n) 0 - G (I s)| ≤ B
    change |max (1 - (k : ℝ) / n) 0 - G (I s)| ≤ c * e at ht
    exact (add_le_add (add_le_add hj hj') ht).trans_eq (by dsimp [B]; ring)
  have hg' (s : ℝ) : HasDerivAt g (Real.exp (-(c * s))) s := by
    have h := (hasDerivAt_id s).const_mul c |>.neg
    have hp := ((hasDerivAt_const s (1 : ℝ)).sub h.exp).div_const c
    have hc' : c ≠ 0 := hc.ne'
    convert hp using 1
    · rfl
    · simp only [id_eq, Pi.neg_apply, mul_one, zero_sub, mul_neg, neg_neg,
        mul_div_cancel_right₀ _ hc']
  have hg₀ (s : ℝ) (hs : 0 ≤ s) : g s ∈ Icc 0 s := by
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hs))
    refine ⟨div_nonneg (sub_nonneg.mpr he) hc.le, ?_⟩
    apply (div_le_iff₀ hc).mpr
    linarith [Real.add_one_le_exp (-(c * s))]
  have hGg (s : ℝ) : G (g s) = Real.exp (-(c * s)) := by
    have heq : 1 - c * g s = Real.exp (-(c * s)) := by
      rw [show c * g s = 1 - Real.exp (-(c * s)) from mul_div_cancel₀ _ hc.ne']
      ring
    simp only [G, heq, max_eq_left (Real.exp_nonneg _)]
  have hd' (s : ℝ) (hs : 0 ≤ s) :
      HasDerivWithinAt d (r s - Real.exp (-(c * s))) (Ici s) s :=
    (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici s) (t := Ioi s) (hint 0 s)
      hrm.stronglyMeasurable.stronglyMeasurableAtFilter
      ((hright s hs).mono Ioi_subset_Ici_self)).sub (hg' s).hasDerivWithinAt
  have hF (s : ℝ) (hs : s ∈ Ico 0 (T : ℝ)) :
      2 * d s * (r s - Real.exp (-(c * s))) ≤ 2 * (T : ℝ) * B := by
    have hneg : d s * (G (I s) - G (g s)) ≤ 0 := by
      rcases le_total (I s) (g s) with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr (hG h))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hG h))
    have hdT : |d s| ≤ (T : ℝ) := by
      have h₁ := hIRange s hs.1
      have h₂ := hg₀ s hs.1
      exact abs_le.mpr ⟨by dsimp [d]; linarith [h₁.1, h₂.2, hs.2],
        by dsimp [d]; linarith [h₁.2, h₂.1, hs.2]⟩
    have hh : d s * (r s - G (I s)) ≤ (T : ℝ) * B := by
      calc
        _ ≤ |d s * (r s - G (I s))| := le_abs_self _
        _ = |d s| * |r s - G (I s)| := abs_mul _ _
        _ ≤ _ := mul_le_mul hdT (hR s ⟨hs.1, hs.2.le⟩) (abs_nonneg _) T.2
    rw [← hGg]
    linarith only [hneg, hh, mul_add (d s) (r s - G (I s)) (G (I s) - G (g s))]
  have hd0 : d 0 = 0 := by simp [d, I, g]
  have hsq (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) : d s ^ 2 ≤ 2 * (T : ℝ) ^ 2 * B := by
    have hdc : Continuous d := hI.sub (by dsimp [g]; fun_prop)
    have h := image_le_of_deriv_right_le_deriv_boundary (f := fun s => d s ^ 2)
      (hdc.pow 2).continuousOn (f' := fun s => 2 * d s * (r s - Real.exp (-(c * s))))
      (fun s hs => by convert (hd' s hs.1).pow 2 using 1; ring)
      (B := fun s => 2 * (T : ℝ) * B * s) (B' := fun _ => 2 * (T : ℝ) * B)
      (by simp only [hd0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl])
      (by fun_prop)
      (fun s _ => by
        simpa only [id_eq, mul_one] using
          ((hasDerivAt_id s).const_mul (2 * (T : ℝ) * B)).hasDerivWithinAt)
      hF hs
    exact h.trans (by
      calc
        _ ≤ (2 * (T : ℝ) * B) * (T : ℝ) :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
        _ = _ := by ring)
  have hJlog (u : ℝ≥0) : Real.exp (L.1 u) = (J u : ℝ) / n := by
    have hl := C.logPath_eval M ω u hn₁
    rw [show lampertiCappedIntegral a M n L u = I u from by simpa using (hEq u u.2).symm] at hl
    have hj : 1 ≤ J u := by dsimp [J]; omega
    simp only [show M ≠ 0 by omega, false_and, ite_false, hchain, stoppedProcess,
      descent_hit] at hl
    change (n : ℝ) * Real.exp (L.1 u) = max 1 (J u : ℝ) at hl
    rw [max_eq_right (by exact_mod_cast hj)] at hl
    exact (eq_div_iff hn₀.ne').mpr ((mul_comm _ _).trans hl)
  have hJm : Antitone J := by
    intro u v huv
    have hWv := C.clock_poisson.2.2.1 ω (mul_le_mul_of_nonneg_left (hIm huv) han.le)
    exact Nat.sub_le_sub_left (min_le_min_right _ (Nat.floor_le_floor hWv)) _
  refine ⟨?_, fun u hu => ?_⟩
  · intro u v huv
    change Real.exp (L.1 v) ≤ Real.exp (L.1 u)
    rw [hJlog u, hJlog v]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hJm huv) hn₀.le
  let s : ℝ := u
  have hs : s ∈ Icc 0 (T : ℝ) := ⟨u.2, hu⟩
  have hD : |d s| ≤ Real.sqrt (2 * (T : ℝ) ^ 2 * B) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    exact hsq s hs
  obtain ⟨k, hk⟩ := C.clock_poisson.2.2.2.2.1 ω (a n * I s)
  change W s = k at hk
  have hjs := hJBound s hk
  have hsmall := hclock (I s) ⟨(hIRange s hs.1).1, (hIRange s hs.1).2.trans hs.2⟩
  change |W s / (c * n) - I s| ≤ e at hsmall
  rw [hk] at hsmall
  have hclockEq : 1 - (k : ℝ) / n - (1 - c * I s) = -c * ((k : ℝ) / (c * n) - I s) := by
    field_simp
    ring
  have hq := abs_max_sub_max_le_abs (1 - (k : ℝ) / n) (1 - c * I s) 0
  rw [hclockEq, abs_mul, abs_neg, abs_of_pos hc] at hq
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hsmall hc.le)
  have hb := abs_max_sub_max_le_abs (1 - c * I s) (1 - c * g s) 0
  rw [show 1 - c * I s - (1 - c * g s) = -c * d s by dsimp [d]; ring,
    abs_mul, abs_neg, abs_of_pos hc] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_left hD hc.le)
  change |G (I s) - G (g s)| ≤ _ at hb'
  have ht := dist_triangle4 ((J s : ℝ) / n) (max (1 - (k : ℝ) / n) 0) (G (I s)) (G (g s))
  rw [hGg] at ht hb'
  rw [hJlog u]
  simp only [Real.dist_eq] at ht
  exact ht.trans (add_le_add (add_le_add hjs hq') hb')
private noncomputable def scaledDescentLimit (c : ℝ) : DLoc := ⟨fun u => -(c * (u : ℝ)), (by
    fun_prop : Continuous (fun u : ℝ≥0 => -(c * (u : ℝ)))).isCadlag⟩
private theorem scaledDescentLimit_decay {c : ℝ} (hc : 0 < c) :
    Tendsto (scaledDescentLimit c).1 atTop atBot :=
  tendsto_neg_atTop_atBot.comp ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hc)
private theorem scaledDescentLimit_clock {c : ℝ} (hc : 0 < c) (T : ℝ≥0) :
    exponentialClock 1 (scaledDescentLimit c).1 T = (1 - Real.exp (-(c * T))) / c := by
  have hi : exponentialClock 1 (scaledDescentLimit c).1 T =
      ∫ s in 0..(T : ℝ), Real.exp (1 * (-(c * (s.toNNReal : ℝ)))) := by
    rw [exponentialClock]
    erw [← intervalIntegral.integral_of_le (μ := volume) T.2]
    rfl
  rw [hi]
  calc
    _ = ∫ s in 0..(T : ℝ), Real.exp (-(c * s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs₀ : 0 ≤ s := (uIcc_of_le T.2 ▸ hs).1
      simp [Real.coe_toNNReal _ hs₀]
    _ = _ := by
      rw [intervalIntegral.integral_comp_mul_left (f := fun u : ℝ => Real.exp (-u)) hc.ne']
      rw [mul_zero, intervalIntegral.integral_comp_neg, integral_exp, neg_zero, Real.exp_zero]
      ring
private theorem scaledDescentLimit_lifetime {c : ℝ} (hc : 0 < c) : exponentialClockLifetime 1
    (scaledDescentLimit c).1 = ENNReal.ofReal (1 / c) := by
  have hm : Monotone (fun T : ℝ≥0 =>
      ENNReal.ofReal (exponentialClock 1 (scaledDescentLimit c).1 T)) :=
    ENNReal.ofReal_mono.comp (monotone_exponentialClock
      (exponentialClockLocallyIntegrable_of_isCadlag (scaledDescentLimit c).2))
  have ht := Real.tendsto_exp_atBot.comp (scaledDescentLimit_decay hc)
  have hlim : Tendsto (fun T => exponentialClock 1 (scaledDescentLimit c).1 T)
      atTop (𝓝 (1 / c)) := by
    simp_rw [scaledDescentLimit_clock hc]
    simpa only [sub_zero, Function.comp_def, scaledDescentLimit] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).div_const c
  exact tendsto_nhds_unique (tendsto_atTop_iSup hm)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
private theorem descent_exponential_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {c : ℝ} (hc : 0 < c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent
      (fun j : ℕ => c * (j : ℝ)) n) {M : ℕ} (hM : 1 ≤ M) (T : ℝ≥0) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun n => ((C n).law : Measure (Ω n)).real
      {ω | ∃ u : ℝ≥0, u ≤ T ∧ δ < |Real.exp (((C n).logPath M ω).1 u) -
    Real.exp (-(c * u))|}) atTop (𝓝 0) := by
  let E (e q : ℝ) := q + c * e + c * Real.sqrt (2 * (T : ℝ) ^ 2 * (2 * q + c * e))
  have hE (e : ℝ) : Continuous (E e) := by dsimp [E]; fun_prop
  have hE' : Continuous (fun e => E e 0) := by dsimp [E]; fun_prop
  have hE₀ : E 0 0 = 0 := by simp [E]
  have hevt : ∀ᶠ e : ℝ in 𝓝[>] 0, E e 0 < δ :=
    ((hE'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by rwa [hE₀]))
  obtain ⟨e, hEδ, he⟩ := (hevt.and self_mem_nhdsWithin).exists
  have he' : 0 < e := he
  have hlim : Tendsto (fun n : ℕ => E e ((M : ℝ) / (n : ℝ))) atTop (𝓝 (E e 0)) :=
    (hE e).continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hclock := tendsto_measureReal_poissonClock_uniform_sub (fun n => (C n).law)
    (fun n => (C n).clock_poisson) (tendsto_natCast_atTop_atTop.const_mul_atTop hc) T e he'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hclock
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hlim.eventually_lt_const hEδ, eventually_ge_atTop M] with n hn hnM
  apply measureReal_mono_ae'
  filter_upwards [descent_chain_ae (C n)] with ω hω ⟨u, hu, h⟩
  by_contra! hw
  have hbound := (descent_exponential_error hc hM hnM (C n) hω T he'.le hw).2 u hu
  exact h.not_ge (hbound.trans (by simpa only [E, mul_div_assoc] using hn.le))
private theorem descent_restricted_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {c : ℝ} (hc : 0 < c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent
      (fun j : ℕ => c * (j : ℝ)) n) {M : ℕ} (hM : 1 ≤ M) (T : ℝ≥0) :
    Tendsto (fun n => (C n).law.map (fun ω => DLoc.restrict
    T ((C n).logPath M ω))) atTop (𝓝 (diracProba (DLoc.restrict T (scaledDescentLimit c)))) :=
    by
  let y := DLoc.restrict T (scaledDescentLimit c)
  let X (n : ℕ) (ω : Ω n) := DLoc.restrict T ((C n).logPath M ω)
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  let f (n : ℕ) := ((C n).law.map (X n) : Measure (D (T : ℝ) ℝ)).real F
  have hco : IsCoboundedUnder (· ≤ ·) atTop f := by
    refine ⟨0, ?_⟩
    intro r h
    change ∀ᶠ n in atTop, f n ≤ r at h
    obtain ⟨n, hn⟩ := h.exists
    exact (measureReal_nonneg (μ := (C n).law.map (X n)) (s := F)).trans hn
  change limsup f atTop ≤ _
  by_cases hy : y ∈ F
  · change _ ≤ (Measure.dirac y).real F
    rw [measureReal_def, Measure.dirac_apply_of_mem hy, ENNReal.toReal_one]
    exact limsup_le_of_le hco
      (Eventually.of_forall fun _ => measureReal_le_one)
  change _ ≤ (Measure.dirac y).real F
  rw [measureReal_def, Measure.dirac_apply' _ hF.measurableSet, indicator_of_notMem hy,
    ENNReal.toReal_zero]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl y hy
  let ε := ρ / 2
  have hε : 0 < ε := half_pos hρ
  let a := Real.exp (-(c * (T : ℝ)))
  let d := a * min (1 - Real.exp (-ε)) (Real.exp ε - 1) / 2
  have ha : 0 < a := Real.exp_pos _
  have hminus : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
  have hplus : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  have hd : 0 < d := half_pos (mul_pos ha (lt_min hminus hplus))
  have hcomp (n : ℕ) : ((C n).law.map (X n) : Measure (D (T : ℝ) ℝ)).real F ≤
      ((C n).law : Measure (Ω n)).real {ω | ∃ u : ℝ≥0, u ≤ T ∧
        d < |Real.exp (((C n).logPath M ω).1 u) - Real.exp (-(c * u))|} := by
    have hmx : Measurable (X n) :=
      (DLoc.measurable_restrict T).comp ((C n).measurable_logPath M)
    change ((Measure.map (X n) ((C n).law : Measure (Ω n))) F).toReal ≤ _
    rw [Measure.map_apply hmx hF.measurableSet, ← measureReal_def]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    change X n ω ∈ F at hω
    change ∃ u : ℝ≥0, u ≤ T ∧
      d < |Real.exp (((C n).logPath M ω).1 u) - Real.exp (-(c * u))|
    by_contra! hg
    have hf : dist (X n ω) y ≤ ε := by
      let _ : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
      apply (dist_le_iSup_dist _ _).trans
      apply ciSup_le
      intro t
      let u : ℝ≥0 := ⟨t.1, t.2.1⟩
      have hU : u ≤ T := t.2.2
      have ha' : a ≤ Real.exp (-(c * u)) := Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hU) hc.le))
      let l := ((C n).logPath M ω).1 u
      have hb := abs_le.mp (hg u hU)
      have hlo : Real.exp (-(c * u) - ε) ≤ Real.exp l := by
        rw [sub_eq_add_neg, Real.exp_add]
        have hh := mul_le_mul_of_nonneg_right ha' hminus.le
        have hb' : d ≤ a * (1 - Real.exp (-ε)) :=
          (half_le_self (mul_nonneg ha.le (le_min hminus.le hplus.le))).trans
            (mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le)
        linarith only [hb.1, hb', hh]
      have hhi : Real.exp l ≤ Real.exp (-(c * u) + ε) := by
        rw [Real.exp_add]
        have hh := mul_le_mul_of_nonneg_right ha' hplus.le
        have hb' : d ≤ a * (Real.exp ε - 1) :=
          (half_le_self (mul_nonneg ha.le (le_min hminus.le hplus.le))).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le)
        linarith only [hb.2, hb', hh]
      change dist l (-(c * u)) ≤ ε
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [Real.exp_le_exp.mp hlo, Real.exp_le_exp.mp hhi]
    exact (hball (show X n ω ∈ Metric.ball y ρ from hf.trans_lt (half_lt_self hρ))) hω
  have ht := descent_exponential_tail hc C hM T hd
  refine (limsup_le_limsup (Eventually.of_forall hcomp) hco ⟨1, ?_⟩).trans_eq ht.limsup_eq
  change ∀ᶠ n : ℕ in atTop, ((C n).law : Measure (Ω n)).real
    {ω | ∃ u : ℝ≥0, u ≤ T ∧
      d < |Real.exp (((C n).logPath M ω).1 u) - Real.exp (-(c * u))|} ≤ 1
  exact Eventually.of_forall fun _ => measureReal_le_one
private abbrev DescentData (c : ℝ) (M : ℕ) : Prop := ∃ (Ω : ℕ → Type)
  (_ : ∀ n, MeasurableSpace (Ω n))
    (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ)) n),
    ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 ((diracProba (0 : ℕ)).map
        (fun _ => DLoc.restrict T (scaledDescentLimit c))))
private theorem descent_data (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (hM : 1 ≤ M) :
    DescentData c M := by
  classical
  choose Ω m h using exists_descent_coupling c (zero_lt_one.trans_le hc)
  let _ : ∀ n, MeasurableSpace (Ω n) := m
  let C (n : ℕ) := Classical.choice (h n)
  refine ⟨Ω, m, C, fun T => ?_⟩
  rw [diracProba_map_const]
  exact descent_restricted_limit (zero_lt_one.trans_le hc) C hM T
private theorem scaled_exp (c : ℝ) (s : ℝ≥0) :
    (∫⁻ _x : ℕ, ENNReal.ofReal (Real.exp
      (1 * (scaledDescentLimit c).1 s)) ∂Measure.dirac 0) =
      ENNReal.ofReal (Real.exp ((s : ℝ) * (-c))) := by
  rw [lintegral_dirac]
  congr 2
  change 1 * -(c * (s : ℝ)) = (s : ℝ) * -c
  ring
private theorem constant_dirac_rpow :
    Tendsto (fun _ : ℕ => ∫ x, |x| ^ (3 / 2 : ℝ)
      ∂(diracProba (1 : ℝ) : Measure ℝ)) atTop (𝓝 1) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun _ => diracProba (1 : ℝ)
  have h := tendsto_integral_rpow_of_lintegral_rpow_le μ (diracProba (1 : ℝ))
    (β := 2) (q := 3 / 2) (C := 1) tendsto_const_nhds (by norm_num) (by norm_num)
    (fun n => by
      simp [μ, diracProba, Real.enorm_eq_ofReal_abs])
  have ht := h.2.2
  simp only [μ, diracProba, ProbabilityMeasure.coe_mk, integral_dirac, abs_one,
    Real.one_rpow] at ht
  simp only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac, abs_one, Real.one_rpow]
  exact ht
private theorem unit_lifetime_lintegral :
    (∫⁻ _ : ℕ, exponentialClockLifetime 1 (scaledDescentLimit 1).1
      ∂Measure.dirac 0) = 1 := by
  have h := lintegral_exponentialClockLifetime_eq (diracProba (0 : ℕ))
    (x₀ := fun _ => scaledDescentLimit 1) (γ := 1) (Ψ := -1) measurable_const
    (fun s => scaled_exp 1 s) (by norm_num)
  simpa only [diracProba, ProbabilityMeasure.coe_mk, neg_inv, neg_neg, inv_one,
    ENNReal.ofReal_one] using h
private theorem foster_two (c : ℝ) :
    IsFosterExponentPair 2 2 ∧
      (∀ j : ℕ, Integrable (fun k : ℕ => (c * (k : ℝ)) ^ (2 : ℝ))
        (acceptanceDescent j)) ∧
      ∀ j : ℕ, (∫ k : ℕ, (c * (k : ℝ)) ^ (2 : ℝ) ∂acceptanceDescent j) -
        (c * (j : ℝ)) ^ (2 : ℝ) ≤ -c * (c * (j : ℝ)) ^ (2 - 1 : ℝ) := by
  refine ⟨IsFosterExponentPair.of_one_le (by norm_num), ?_, ?_⟩
  · intro j
    change Integrable _ (Measure.dirac (j - 1))
    exact integrable_dirac (by simp only [enorm_lt_top])
  · intro j
    change (∫ k : ℕ, (c * (k : ℝ)) ^ (2 : ℝ) ∂Measure.dirac (j - 1)) - _ ≤ _
    rw [integral_dirac]
    rw [show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one]
    simp only [Real.rpow_two, pow_two]
    by_cases hj : j = 0
    · subst j
      simp
    · have hj' : (1 : ℝ) ≤ j := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hj), Nat.cast_one]
      nlinarith [sq_nonneg c]
private theorem unit_uniform_foster_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x /
        ENNReal.ofReal (1 * (n : ℝ))) ^ (2 : ℝ)
        ∂canonicalChainMeasure acceptanceDescent n) ≤ ENNReal.ofReal C := by
  obtain ⟨hp, hi, hd⟩ := foster_two 1
  exact lintegral_absorptionTime_div_rpow_le
    (P := acceptanceDescent) (a := fun j : ℕ => 1 * (j : ℝ))
    (M := 1) (p := 2) (β := 2) (c := 1) hp one_pos
    (fun j => by positivity)
    (fun n hn => by
      simp only [one_mul]
      exact_mod_cast (show 0 < n by omega))
    (fun j _ => hi j) (fun j _ => hd j)
private theorem descent_mean (c : ℝ) (hc : 1 ≤ c) :
    Tendsto (fun n => (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) / (c * n)) atTop (𝓝 (1 / c)) := by
  obtain ⟨Ω, m, C, hrl⟩ := descent_data c hc 1 le_rfl
  let _ : ∀ n, MeasurableSpace (Ω n) := m
  obtain ⟨hp, hi, hd⟩ := foster_two c
  have h := tendsto_absorptionTime_mean_div C (K := 1) (M := 1)
    (β := 2) (γ := 1) (Ψ := -c) (p := 2) (c := c) le_rfl (descent_scaled_regVar
    (zero_lt_one.trans_le hc)) (fun _ _ hij => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hij) (zero_lt_one.trans_le hc).le)
    (fun n hn => mul_pos (zero_lt_one.trans_le hc)
      (by exact_mod_cast (show 0 < n by omega))) one_pos hp
    (by norm_num) (zero_lt_one.trans_le hc)
    (fun j => mul_nonneg (zero_lt_one.trans_le hc).le (Nat.cast_nonneg j))
    (fun j _ => hi j) (fun j _ => hd j) (diracProba (0 : ℕ))
    (x₀ := fun _ => scaledDescentLimit c) measurable_const
    (fun _ => scaledDescentLimit_decay (zero_lt_one.trans_le hc))
    (fun s => scaled_exp c s)
    (neg_lt_zero.mpr (zero_lt_one.trans_le hc)) hrl
    (fun j hj hjM => by omega)
  simpa only [neg_inv, neg_neg, one_div] using h
private theorem unit_assembly_mean : Tendsto
    (fun n => (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) / n) atTop (𝓝 1) := by
  simpa using descent_mean 1 le_rfl
private theorem unit_moment : Tendsto
    (fun n : ℕ => (((n : ℝ) - 1) / n) ^ (3 / 2 : ℝ)) atTop (𝓝 1) := by
  obtain ⟨Ω, m, C, hrl⟩ := descent_data 1 le_rfl 1 le_rfl
  let _ : ∀ n, MeasurableSpace (Ω n) := m
  obtain ⟨hp, hi, hd⟩ := foster_two 1
  have hfin := ae_exponentialClockLifetime_ne_top_of_exp (diracProba (0 : ℕ))
    (x₀ := fun _ => scaledDescentLimit 1) measurable_const (fun s => scaled_exp 1 s)
    (by norm_num : (-1 : ℝ) < 0)
  have h := tendsto_absorptionTime_rpow_div_integral C (M := 1) (β := 2) (γ := 1)
    (q := 3 / 2) (p := 2) (c := 1) (descent_scaled_regVar one_pos)
    (fun _ _ hij => by
      simp only [one_mul]
      exact_mod_cast hij)
    (fun n hn => by
      simp only [one_mul]
      exact_mod_cast (show 0 < n by omega))
    one_pos hp one_pos (fun j => by positivity) (fun j _ => hi j) (fun j _ => hd j)
    (diracProba (0 : ℕ)) (x₀ := fun _ => scaledDescentLimit 1) measurable_const
    (fun _ => scaledDescentLimit_decay one_pos) hfin hrl (by norm_num) (by norm_num)
  have ht := h.2.2
  simp only [scaledDescentLimit_lifetime one_pos, div_one, ENNReal.ofReal_one,
    ENNReal.toReal_one, diracProba, ProbabilityMeasure.coe_mk, integral_dirac,
    Real.one_rpow] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [descent_law, integral_dirac, descent_time, ENNReal.toReal_natCast]
  simp only [one_mul, Nat.cast_sub hn, Nat.cast_one]
private theorem transfer_mean : Tendsto
    (fun n => (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) / n) atTop (𝓝 1) := by
  obtain ⟨Ω, m, C, hrl⟩ := descent_data 1 le_rfl 2 (by norm_num)
  let _ : ∀ n, MeasurableSpace (Ω n) := m
  obtain ⟨hp, hi, hd⟩ := foster_two 1
  have h := tendsto_absorptionTime_mean_div C (K := 1) (M := 2)
    (β := 2) (γ := 1) (Ψ := -1) (p := 2) (c := 1) (by norm_num)
    (descent_scaled_regVar one_pos) (fun _ _ hij => by
      simp only [one_mul]
      exact_mod_cast hij)
    (fun _ _ => by positivity) one_pos hp (by norm_num) one_pos (fun j => by positivity)
    (fun j _ => hi j) (fun j _ => hd j) (diracProba (0 : ℕ))
    (x₀ := fun _ => scaledDescentLimit 1) measurable_const
    (fun _ => scaledDescentLimit_decay one_pos) (fun s => scaled_exp 1 s)
    (by norm_num) hrl (fun j hj hjM => by
      have hj' : j = 2 := by omega
      subst j
      rw [descent_law, lintegral_dirac, descent_time]
      simp)
  simpa only [one_mul, neg_inv, neg_neg, inv_one] using h
private theorem descent_exact_means {n : ℕ} (hn : 2 ≤ n) :
    (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) = (n : ℝ) - 1 ∧
    (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 2 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) =
      (n : ℝ) - 2 := by
  constructor
  · rw [descent_law, integral_dirac, descent_time, ENNReal.toReal_natCast, Nat.cast_sub (by omega),
      Nat.cast_one]
  · rw [descent_law, integral_dirac, descent_time, ENNReal.toReal_natCast, Nat.cast_sub hn,
      Nat.cast_ofNat]
private noncomputable abbrev overshootKernel : Kernel ℕ ℕ := Kernel.deterministic
  (fun j => if j = 2 then 3 else if j = 3 then 1 else 0) (measurable_of_countable _)
private theorem overshoot_correction :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
      ∂canonicalChainMeasure overshootKernel 2) = 2 ∧
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 2 x
      ∂canonicalChainMeasure overshootKernel 2) = 0 := by
  have hpath : canonicalChainMeasure overshootKernel 2 = Measure.dirac
      (fun k => (fun j => if j = 2 then 3 else if j = 3 then 1 else 0)^[k] 2) := by
    exact canonicalChainMeasure_deterministic (measurable_of_countable _) 2
  have hhit : hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic 1) 0
      (fun k => (fun j => if j = 2 then 3 else if j = 3 then 1 else 0)^[k] 2) = 2 := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le 2) (by decide)
    · apply le_of_not_gt
      intro h
      obtain ⟨j, hj, hjle⟩ := hittingAfter_lt_iff.mp h
      have hjlt : j < 2 := by exact_mod_cast hj.2
      interval_cases j <;> norm_num [Function.iterate_succ_apply] at hjle
  constructor
  · rw [hpath, lintegral_dirac]
    exact (congrArg ENat.toENNReal hhit).trans (ENat.toENNReal_coe 2)
  · rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_apply_zero_canonicalChainMeasure overshootKernel 2] with x hx
    exact extendedAbsorptionTime_eq_zero_of_mem (by simp [hx])
private theorem mean_twelve :
    (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent 12) / 12 = (11 / 12 : ℝ) := by
  have h := (descent_exact_means (n := 12) (by norm_num)).1
  rw [h]
  norm_num
private theorem scale_mean :
    Tendsto (fun n => (∫ x, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x).toReal
      ∂canonicalChainMeasure acceptanceDescent n) / (2 * n)) atTop (𝓝 (1 / 2)) := by
  exact descent_mean 2 (by norm_num)
private theorem overshoot_sum_equality :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
      ∂canonicalChainMeasure overshootKernel 2) =
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 2 x
      ∂canonicalChainMeasure overshootKernel 2) +
        ∑ j ∈ Finset.Ioc 1 2,
          ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
            ∂canonicalChainMeasure overshootKernel j := by
  have hv := overshoot_correction
  have hc := lintegral_absorptionTime_le_add_sum (P := overshootKernel)
    (K := 1) (M := 2) (by decide) 2
  have hs : (∑ j ∈ Finset.Ioc 1 2,
      ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
        ∂canonicalChainMeasure overshootKernel j) =
      ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
        ∂canonicalChainMeasure overshootKernel 2 := by
    rw [show Finset.Ioc 1 2 = {2} by decide, Finset.sum_singleton]
  rw [hs, hv.2, zero_add] at hc ⊢
private theorem immediate_and_empty_correction :
    (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
      ∂canonicalChainMeasure acceptanceDescent 1) = 0 ∧
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
        ∂canonicalChainMeasure acceptanceDescent 3) ≤
        ∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 x
          ∂canonicalChainMeasure acceptanceDescent 3 := by
  constructor
  · rw [descent_law, lintegral_dirac, descent_time]
    simp
  · simpa only [Finset.Ioc_self, Finset.sum_empty, add_zero] using
      lintegral_absorptionTime_le_add_sum (P := acceptanceDescent)
        (K := 1) (M := 1) le_rfl 3
private noncomputable def smallWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / ((n : ℝ) + 1))
private noncomputable def largeWeight (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((n : ℝ) / (n + 1))
private noncomputable abbrev rareMeasure (n : ℕ) : Measure ℝ :=
  smallWeight n • Measure.dirac ((n : ℝ) + 1) + largeWeight n • Measure.dirac 0
private theorem weights_sum (n : ℕ) : smallWeight n + largeWeight n = 1 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [smallWeight, largeWeight, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring
private noncomputable abbrev rareLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨rareMeasure n, ⟨by
    simp only [rareMeasure, Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact weights_sum n⟩⟩
private theorem rareLaw_toMeasure (n : ℕ) :
    (rareLaw n : Measure ℝ) = rareMeasure n := rfl
private theorem rare_integral (n : ℕ) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂(rareLaw n : Measure ℝ)) =
      (smallWeight n).toReal * f ((n : ℝ) + 1) + (largeWeight n).toReal * f 0 := by
  have h₁ : Integrable f (smallWeight n • Measure.dirac ((n : ℝ) + 1)) :=
    (integrable_dirac (by simp only [enorm_lt_top])).smul_measure (by simp [smallWeight])
  have h₂ : Integrable f (largeWeight n • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp only [enorm_lt_top])).smul_measure (by simp [largeWeight])
  rw [rareLaw_toMeasure, rareMeasure, integral_add_measure h₁ h₂]
  simp [integral_smul_measure]
private theorem smallWeight_toReal (n : ℕ) :
    (smallWeight n).toReal = 1 / ((n : ℝ) + 1) := by
  rw [smallWeight]
  exact ENNReal.toReal_ofReal (div_nonneg zero_le_one (by positivity))
private theorem largeWeight_toReal (n : ℕ) :
    (largeWeight n).toReal = (n : ℝ) / (n + 1) := by
  rw [largeWeight]
  exact ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg n) (by positivity))
private theorem rare_law_tendsto : Tendsto rareLaw atTop (𝓝 (diracProba 0)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp_rw [rare_integral, smallWeight_toReal, largeWeight_toReal]
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    convert h using 1
    · ext n
      field_simp
      ring
    · norm_num
  have hz : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * f ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    change Tendsto (fun n : ℕ => |(1 / ((n : ℝ) + 1)) * f ((n : ℝ) + 1)|)
      atTop (𝓝 0)
    apply squeeze_zero (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) * ‖f‖)
      (fun _ => abs_nonneg _)
    · intro n
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by positivity)
    · simpa using hs.mul_const ‖f‖
  simpa [diracProba] using hz.add (hl.mul_const (f 0))
private theorem rare_first_moment (n : ℕ) :
    (∫ x, |x| ^ (1 : ℝ) ∂(rareLaw n : Measure ℝ)) = 1 := by
  have h₁ : Integrable (fun x : ℝ => |x| ^ (1 : ℝ))
      (smallWeight n • Measure.dirac ((n : ℝ) + 1)) :=
    (integrable_dirac (by simp only [enorm_lt_top])).smul_measure (by simp [smallWeight])
  have h₂ : Integrable (fun x : ℝ => |x| ^ (1 : ℝ))
      (largeWeight n • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp only [enorm_lt_top])).smul_measure (by simp [largeWeight])
  rw [rareLaw_toMeasure, rareMeasure, integral_add_measure h₁ h₂]
  simp only [integral_smul_measure, integral_dirac, Real.rpow_one, abs_zero, smul_eq_mul,
    mul_zero, add_zero,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  rw [smallWeight, ENNReal.toReal_ofReal (by positivity)]
  field_simp
private theorem rare_failure :
    ¬ Tendsto (fun n => ∫ x, |x| ^ (1 : ℝ) ∂(rareLaw n : Measure ℝ)) atTop
      (𝓝 (∫ x, |x| ^ (1 : ℝ) ∂(diracProba (0 : ℝ) : Measure ℝ))) := by
  simp_rw [rare_first_moment]
  simp only [diracProba, ProbabilityMeasure.coe_mk, integral_dirac, Real.rpow_one, abs_zero]
  intro h
  have heq := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h
  norm_num at heq
private theorem rare_extended_first_moment (n : ℕ) :
    (∫⁻ x, ‖x‖ₑ ^ (1 : ℝ) ∂(rareLaw n : Measure ℝ)) = 1 := by
  rw [rareLaw_toMeasure, rareMeasure]
  simp only [ENNReal.rpow_one, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, Real.enorm_eq_ofReal_abs,
    Real.enorm_eq_ofReal_abs, abs_zero, ENNReal.ofReal_zero, smul_eq_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  rw [smallWeight,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity),
    ← ENNReal.ofReal_one]
  field_simp
  ring
end BGW.Probability.TimeChange
