/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
import BGW.Probability.TimeChange.LampertiAssembly
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! Narrow consumer for the Lamperti assembly test fixtures. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace BGW.Probability.TimeChange
open BGW.Skorokhod BGW.Analysis.RegularVariation BGW.Probability AbsorbedConvergenceAux
private theorem poisson_fixture : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure
    Ω) (N : Ω → ℝ → ℝ), IsUnitPoissonClock (ν : Measure Ω) N ∧ (ν : Measure Ω).real {ω | N ω 1 =
    0} = Real.exp (-1) ∧ (∀ ε : ℝ, 0 < ε → (ν : Measure Ω).real {ω | ε < |N ω 1 - 1|} ≤ 1 / ε ^
    2) ∧ (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (ν : Measure Ω).real {ω | ∃ t ∈ Icc 0 2, ε < |N
    ω ((n : ℝ) * t) / n - t|}) atTop (𝓝 0)) := by
  obtain ⟨Ω, hΩ, ν, N, hN⟩ := exists_unitPoissonClock
  refine ⟨Ω, hΩ, ν, N, hN, ?_, ?_, ?_⟩
  · have hm : Measurable (N · 1) := hN.1.comp (measurable_id.prodMk measurable_const)
    have h := hN.2.2.2.2.2.2 (s := (0 : ℝ)) (t := (1 : ℝ)) le_rfl zero_le_one
    have hmap : (ν : Measure Ω).map (N · 1) = Po(ℝ, 1) := by
      simpa only [hN.2.2.2.1 _ 0 le_rfl, sub_zero, Real.toNNReal_one] using h
    have hmass := Measure.map_apply (μ := (ν : Measure Ω)) hm
      (measurableSet_singleton (0 : ℝ))
    rw [hmap, Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurableSet_singleton (0 : ℝ))] at hmass
    have he : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by ext k; simp
    rw [he] at hmass
    change ((ν : Measure Ω) ((N · 1) ⁻¹' {0})).toReal = _
    rw [← hmass, ← measureReal_def, poissonMeasure_real_singleton]; norm_num
  · intro ε hε
    exact measureReal_poissonClock_centered_deviation_le _ hN zero_le_one hε
  · intro ε hε
    exact tendsto_measureReal_poissonClock_uniform_sub (fun _ => ν) (fun _ => hN)
      tendsto_natCast_atTop_atTop 2 ε hε
private noncomputable def acceptanceDecay : DLoc :=
  ⟨fun u => -(u : ℝ), (continuous_neg.comp continuous_subtype_val).isCadlag⟩
private theorem acceptanceDecay_tendsto : Tendsto acceptanceDecay.1 atTop atBot := by
  exact tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
private theorem decay_clock (c : ℝ) (R : ℝ≥0) : exponentialClock 1 (fun u => -(u : ℝ) + c) R =
    Real.exp c * (1 - Real.exp (-(R : ℝ))) := by
  have heq : exponentialClock 1 (fun u => -(u : ℝ) + c) R =
      ∫ t in 0..(R : ℝ), Real.exp (1 * (-(t.toNNReal : ℝ) + c)) := by
    rw [exponentialClock]
    erw [← intervalIntegral.integral_of_le (μ := volume) R.2]; rfl
  rw [heq]
  calc
    _ = ∫ s in 0..(R : ℝ), Real.exp c * Real.exp (-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs₀ : 0 ≤ s := by
        rcases mem_uIcc.mp hs with h | h
        · exact h.1
        · exact R.2.trans h.1
      change Real.exp (1 * (-(s.toNNReal : ℝ) + c)) = Real.exp c * Real.exp (-s)
      rw [Real.coe_toNNReal _ hs₀, one_mul, Real.exp_add, mul_comm]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]
      simp
private theorem decay_lifetime (c : ℝ) : exponentialClockLifetime 1 (fun u => -(u : ℝ) + c) =
    ENNReal.ofReal (Real.exp c) := by
  have hm : Monotone (fun R : ℝ≥0 =>
      ENNReal.ofReal (exponentialClock 1 (fun u => -(u : ℝ) + c) R)) :=
    ENNReal.ofReal_mono.comp (monotone_exponentialClock
      (exponentialClockLocallyIntegrable_of_continuous (by fun_prop)))
  have hlim : Tendsto (fun R : ℝ≥0 => Real.exp (-(R : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp acceptanceDecay_tendsto
  have hclock : Tendsto (fun R => exponentialClock 1 (fun u => -(u : ℝ) + c) R) atTop
      (𝓝 (Real.exp c)) := by
    simpa only [decay_clock, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).const_mul (Real.exp c)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hm)
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hclock)
private theorem limiting_clock_fixture (R : ℝ≥0) : exponentialClock 1 acceptanceDecay.1 R = 1 -
    Real.exp (-(R : ℝ)) ∧ exponentialClockLifetime 1 acceptanceDecay.1 = 1 ∧ exponentialClock 1
    acceptanceDecay.1 0 = 0 := by
  refine ⟨?_, ?_, exponentialClock_zero _ _⟩
  · simpa [acceptanceDecay] using decay_clock 0 R
  · simpa [acceptanceDecay] using decay_lifetime 0
private theorem infinite_clock_fixture : exponentialClockLifetime 1 (fun _ => (0 : ℝ)) = ⊤ ∧ ¬
    (exponentialClockLifetime 1 (fun _ => (0 : ℝ)) ≠ ⊤) := by
  rw [exponentialClockLifetime_zero_path]; simp
private theorem stopped_rate_fixture : stoppedLampertiRate (fun j : ℕ => (j : ℝ)) 1 1 = 0 ∧
    stoppedLampertiRate (fun j : ℕ => (j : ℝ)) 1 2 = 2 := ⟨stoppedLampertiRate_of_le (by
    norm_num), stoppedLampertiRate_of_lt (by norm_num)⟩
private theorem disconnected_zero_cap_fixture (H : ℝ) (hH : 0 ≤ H) : ∃ L : DLoc,
    lampertiCappedIntegral (fun j : ℕ => (j : ℝ)) 1 12 L 0 = 0 ∧ stoppedExpPath L 1 L.1
    (exponentialClockLocallyIntegrable_of_isCadlag L.2) 0 H ⟨0, le_rfl, hH⟩ ≠ 1 := by
  let L : DLoc := ⟨fun _ => Real.log 2, IsCadlag.const⟩
  refine ⟨L, lampertiCappedIntegral_zero _ _ _ _, ?_⟩
  change Real.exp (Real.log 2) ≠ 1; rw [Real.exp_log (by norm_num)]; norm_num
private noncomputable abbrev acceptanceDescent : Kernel ℕ ℕ :=
  Kernel.deterministic (fun j : ℕ => j - 1) (measurable_of_countable _)
private abbrev coord (k : ℕ) (ω : ℕ → ℕ) : ℕ := ω k
private theorem descent_law (i : ℕ) : canonicalChainMeasure acceptanceDescent i = Measure.dirac
    (fun k => i - k) := by
  rw [canonicalChainMeasure_deterministic]
  congr 1
  funext k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; omega
private theorem descent_hit (L i : ℕ) : hittingAfter coord (Iic L) 0 (fun k => i - k) = ((i - L
    : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · exact hittingAfter_le_of_mem (Nat.zero_le _) (show i - (i - L) ≤ L by omega)
  · by_contra! hlt
    obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp hlt
    have hj' : j < i - L := by exact_mod_cast hj.2
    change i - j ≤ L at hmem
    omega
private theorem descent_time (L i : ℕ) : extendedAbsorptionTime coord L (fun k => i - k) = (i -
    L : ℕ) := by
  exact (congrArg (fun m : WithTop ℕ => ENat.toENNReal m) (descent_hit L i)).trans
    (ENat.toENNReal_coe (i - L))
private theorem regularlyVaryingSeq_natCast : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  rw [Real.rpow_one]
  convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
    tendsto_natCast_atTop_atTop using 1
  rfl
private theorem descent_nonexplosive (c : ℝ) : ∀ M i, ∀ᵐ x ∂canonicalChainMeasure
    acceptanceDescent i, extendedAbsorptionTime coord M x = ⊤ → ¬ Summable (fun k => (c * (x k :
    ℝ))⁻¹) := by
  intro M i
  rw [descent_law]
  have h : ∀ᵐ x ∂Measure.dirac (fun k => i - k), x = fun k => i - k := by
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  filter_upwards [h] with x hx htop
  rw [hx, descent_time] at htop; exact (ENNReal.natCast_ne_top _ htop).elim
private theorem descent_time_fixture (n : ℕ) : extendedAbsorptionTime coord 1 (fun k => n - k) =
    (n - 1 : ℕ) ∧ (extendedAbsorptionTime coord 1 (fun k => n - k)).toReal / n = ((n - 1 : ℕ) :
    ℝ) / n := by rw [descent_time, ENNReal.toReal_natCast]; exact ⟨rfl, rfl⟩
private theorem descent_twelve_fixture : (extendedAbsorptionTime coord 1 (fun k => 12 -
    k)).toReal / 12 = (11 / 12 : ℝ) := by
  rw [descent_time, ENNReal.toReal_natCast]; norm_num
private theorem descent_initial_fixture (M n : ℕ) (hn : n ≤ M) : extendedAbsorptionTime coord M
    (fun k => n - k) = 0 := extendedAbsorptionTime_eq_zero_of_mem (by simpa using hn)
private theorem descent_foster_fixture : IsFosterExponentPair 1 (1 / 2) ∧ (∀ j : ℕ, Integrable (fun
    k : ℕ => (k : ℝ) ^ (1 : ℝ)) (acceptanceDescent j)) ∧ (∀ j : ℕ, 1 < j → (∫ k, (k : ℝ) ^ (1 :
    ℝ) ∂acceptanceDescent j) - (j : ℝ) ^ (1 : ℝ) ≤ -1 * (j : ℝ) ^ (1 - 1 : ℝ)) := by
  refine ⟨IsFosterExponentPair.of_lt (by norm_num) (by norm_num) le_rfl, ?_, ?_⟩
  · intro j
    change Integrable (fun k : ℕ => (k : ℝ) ^ (1 : ℝ)) (Measure.dirac (j - 1))
    exact integrable_dirac (by simp only [enorm_lt_top])
  · intro j hj
    change (∫ k, (k : ℝ) ^ (1 : ℝ) ∂Measure.dirac (j - 1)) -
      (j : ℝ) ^ (1 : ℝ) ≤ -1 * (j : ℝ) ^ (1 - 1 : ℝ)
    rw [integral_dirac, Real.rpow_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]; linarith
private theorem descent_moment_fixture : ∃ C : ℝ, 0 < C ∧ ∀ i, (∫⁻ x, extendedAbsorptionTime
    coord 1 x ^ (1 / 2 : ℝ) ∂ canonicalChainMeasure acceptanceDescent i) ≤ ENNReal.ofReal (C *
    (i : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨hpair, hintegrable, hdrift⟩ := descent_foster_fixture
  obtain ⟨C, hC, hbound⟩ :=
    exists_absorptionTime_rpow_bound hpair (c := 1) one_pos
  refine ⟨C, hC, hbound (P := acceptanceDescent) (a := fun j => (j : ℝ)) (M := 1)
    (fun j => Nat.cast_nonneg j) (fun j hj => ?_) (fun j _ => hintegrable j) hdrift⟩
  exact_mod_cast (show 0 < j by omega)
private theorem exists_descent_coupling (c : ℝ) (hc : 0 < c) (n : ℕ) : ∃ (Ω : Type) (_ :
    MeasurableSpace Ω), Nonempty (LampertiCoupling Ω acceptanceDescent (fun j : ℕ => c * (j :
    ℝ)) n) := by
  apply exists_lampertiCoupling (P := acceptanceDescent) (a := fun j => c * (j : ℝ))
    (fun j hj => mul_pos hc (by exact_mod_cast (show 0 < j by omega))) (descent_nonexplosive c)
private theorem measureReal_mono_ae' {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)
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
      (hittingAfter coord (Iic M) 0) k (C.chain ω) = 0 then 1 / 2 else
      max 1 (stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
        (hittingAfter coord (Iic M) 0) k (C.chain ω))) at he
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
    LampertiCoupling Ω acceptanceDescent a n) : ∀ᵐ ω ∂(C.law : Measure Ω), C.chain ω = fun k =>
    n - k := by
  have h : ∀ᵐ x ∂canonicalChainMeasure acceptanceDescent n, x = fun k => n - k := by
    rw [descent_law, ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  rw [← C.chain_law] at h
  exact ae_of_ae_map C.measurable_chain.aemeasurable h
private theorem descent_exponential_error {Ω : Type*} [MeasurableSpace Ω] {c : ℝ} (hc : 0 < c)
    {M n : ℕ} (hM : 1 ≤ M) (hn : M ≤ n) (C : LampertiCoupling Ω acceptanceDescent (fun j : ℕ =>
    c * (j : ℝ)) n) {ω : Ω} (hchain : C.chain ω = fun k => n - k) (T : ℝ≥0) {e : ℝ} (he : 0 ≤ e)
    (hclock : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), |C.clock ω (c * n * t) / (c * n) - t| ≤ e) : Antitone
    (fun u : ℝ≥0 => Real.exp ((C.logPath M ω).1 u)) ∧ ∀ u : ℝ≥0, u ≤ T → |Real.exp ((C.logPath M
    ω).1 u) - Real.exp (-(c * u))| ≤ (M : ℝ) / n + c * e + c * Real.sqrt (2 * (T : ℝ) ^ 2 * (2 *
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
      (by simp only [hd0, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, le_refl]) (by fun_prop)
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
private theorem descent_cemetery_fixture {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n) (C
    : LampertiCoupling Ω acceptanceDescent (fun j : ℕ => 1 * (j : ℝ)) n) {ω : Ω} (hchain : C.chain ω
    = fun k => n - k) (hfin : C.absorptionIntegral 0 ω ≠ ⊤) : ∃ T : ℝ≥0, ((n : ℝ) ≤ C.clock ω
    ((n : ℝ) * lampertiCappedIntegral (fun j : ℕ => (j : ℝ)) 0 n (C.logPath 0 ω) T)) ∧
    (n : ℝ) * Real.exp ((C.logPath 0 ω).1 T) = 1 / 2 ∧ ⌊(n : ℝ) * Real.exp ((C.logPath 0 ω).1
    T)⌋₊ = 0 ∧ ∀ U ≥ T, lampertiCappedIntegral (fun j : ℕ => (j : ℝ)) 0 n (C.logPath 0 ω) U =
    lampertiCappedIntegral (fun j : ℕ => (j : ℝ)) 0 n (C.logPath 0 ω) T := by
  let a (j : ℕ) : ℝ := j
  let L := C.logPath 0 ω
  let f (s : ℝ) := stoppedLampertiRate a 0 ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ / a n
  let I (u : ℝ≥0) := lampertiCappedIntegral a 0 n L u
  have hindex {k : ℕ} (hk : n ≤ k) :
      (min (k : WithTop ℕ) (hittingAfter coord (Iic 0) 0 (C.chain ω))).untopA = n := by
    rw [hchain, descent_hit, Nat.sub_zero, min_comm]
    exact congrArg WithTop.untopA (min_eq_left (WithTop.coe_le_coe.mpr hk))
  have hstate (U : ℝ≥0) (hU : (n : ℝ) ≤ C.clock ω (a n * I U)) :
      (n : ℝ) * Real.exp (L.1 U) = 1 / 2 := by
    have h := C.logPath_eval 0 ω U hn
    simp only [one_mul] at h
    let k := ⌊C.clock ω (a n * I U)⌋₊
    have he : stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
        (hittingAfter coord (Iic 0) 0) k (C.chain ω) = 0 := by
      change (C.chain ω ((min (k : WithTop ℕ)
        (hittingAfter coord (Iic 0) 0 (C.chain ω))).untopA) : ℝ) = 0
      have he := hindex (k := k) (Nat.le_floor hU)
      rw [he, hchain]
      simp
    change (n : ℝ) * Real.exp (L.1 U) = if True ∧
      stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ)) (hittingAfter coord (Iic 0) 0)
        k (C.chain ω) = 0 then 1 / 2 else
          max 1 (stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
            (hittingAfter coord (Iic 0) 0) k (C.chain ω)) at h
    simpa only [he, eq_self, and_self, ite_true] using h
  have hf : Measurable f := ((measurable_of_countable (stoppedLampertiRate a 0)).comp
    (Nat.measurable_floor.comp (measurable_const.mul (Real.measurable_exp.comp
    ((measurable_local_eval L).comp continuous_real_toNNReal.measurable))))).div_const _
  have hnonneg (s : ℝ) : 0 ≤ f s := by
    unfold f stoppedLampertiRate a
    split_ifs <;> positivity
  have hf_le (s : ℝ) : f s ≤ 1 := by
    have hlog := C.logPath_eval 0 ω s.toNNReal hn
    unfold stoppedProcess at hlog
    simp only [hchain, one_mul] at hlog
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb : (n : ℝ) * Real.exp (L.1 s.toNNReal) ≤ n := by
      rw [hlog]
      split_ifs
      · linarith
      · exact max_le hn' (by exact_mod_cast Nat.sub_le _ _)
    apply (div_le_one (zero_lt_one.trans_le hn')).mpr
    unfold stoppedLampertiRate
    split_ifs
    · change (⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ : ℝ) ≤ n
      exact_mod_cast Nat.floor_le_of_le hb
    · positivity
  have hI (u v : ℝ) : IntervalIntegrable f volume u v :=
    intervalIntegrable_iff.mpr
      (IntegrableOn.of_bound (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
        hf.aestronglyMeasurable 1 (ae_of_all _ fun s => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg s)] using hf_le s))
  have heq (U : ℝ≥0) : I U = ∫ s in 0..(U : ℝ), f s := (intervalIntegral.integral_of_le
    U.2).symm
  have hadd (U V : ℝ≥0) : I U + (∫ s in (U : ℝ)..(V : ℝ), f s) = I V := by
    rw [heq U, heq V, intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  have hm : Monotone I := fun U V h =>
    (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall h hnonneg)).trans_eq
      (hadd U V)
  have hconst (T : ℝ≥0) (hT : (n : ℝ) ≤ C.clock ω (a n * I T)) : ∀ U ≥ T, I U = I T := by
    intro U hU
    have hz : (∫ s in (T : ℝ)..(U : ℝ), f s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro s hs
      rw [uIcc_of_le (show (T : ℝ) ≤ U from hU)] at hs
      have hTs : T ≤ s.toNNReal := by exact_mod_cast hs.1.trans (Real.le_coe_toNNReal s)
      have hsc : (n : ℝ) ≤ C.clock ω (a n * I s.toNNReal) := hT.trans
        (C.clock_poisson.2.2.1 ω (mul_le_mul_of_nonneg_left (hm hTs) (Nat.cast_nonneg n)))
      have hf' : ⌊(1 / 2 : ℝ)⌋₊ = 0 := by norm_num
      simp only [f, hstate s.toNNReal hsc, hf', stoppedLampertiRate_of_le le_rfl, zero_div]
    rw [← hadd T U, hz, add_zero]
  have hcap : ∃ T : ℝ≥0, (n : ℝ) ≤ C.clock ω (a n * I T) := by
    by_contra! h
    have h' (T : ℝ≥0) : C.clock ω ((n : ℝ) * lampertiCappedIntegral (fun j : ℕ => (j : ℝ))
        0 n (C.logPath 0 ω) T) < n := by simpa only [a, I, L] using h T
    have hrate (s : ℝ) : 1 / (n : ℝ) ≤ f s := by
      have hr := descent_raw_rate (c := 1) one_pos hn C hchain 0 s.toNNReal
      simp only [one_mul] at hr
      change 1 / (n : ℝ) ≤ stoppedLampertiRate a 0
        ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ / a n
      let k := ⌊C.clock ω ((n : ℝ) * lampertiCappedIntegral (fun j : ℕ => (j : ℝ))
        0 n (C.logPath 0 ω) s.toNNReal)⌋₊
      have hk : k < n := (Nat.floor_lt' (by omega)).mpr (h' s.toNNReal)
      have hj : 0 < n - min k n := by omega
      rw [hr]
      change 1 / (n : ℝ) ≤ if 0 < n - min k n then ((n - min k n : ℕ) : ℝ) / n else 0
      simp only [hj, ite_true]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤
        n - min k n by omega)) (Nat.cast_nonneg n)
    have hlower (T : ℝ≥0) : (T : ℝ) / n ≤ I T := by
      rw [heq]
      have hi := intervalIntegral.integral_mono_on T.2 intervalIntegrable_const (hI 0 T)
        (fun s _ => hrate s)
      simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv] using hi
    have hIe := C.absorptionIntegral_eq 0 ω hn (by simpa using (show (0 : ℝ) < n by
      exact_mod_cast hn)) (fun j hj => by simpa using (show (0 : ℝ) < j by exact_mod_cast hj))
    simp only [one_mul] at hIe
    obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) * (C.absorptionIntegral 0 ω).toReal)
    have hle : ENNReal.ofReal (I k) ≤ C.absorptionIntegral 0 ω := by
      rw [hIe]
      exact le_iSup (fun j : ℕ => ENNReal.ofReal (I j)) k
    have hto := ENNReal.toReal_mono hfin hle
    have hI0 : 0 ≤ I k := by
      rw [heq]
      exact intervalIntegral.integral_nonneg_of_forall (Nat.cast_nonneg k) hnonneg
    rw [ENNReal.toReal_ofReal hI0] at hto
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk' := (div_le_iff₀ hn').mp ((hlower k).trans hto)
    change (k : ℝ) ≤ (C.absorptionIntegral 0 ω).toReal * n at hk'
    nlinarith [hk, hk']
  obtain ⟨T, hT⟩ := hcap
  exact ⟨T, hT, hstate T hT, by rw [hstate T hT]; norm_num, hconst T hT⟩
private theorem descent_zero_coupling_fixture : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (C :
    LampertiCoupling Ω acceptanceDescent (fun j : ℕ => (j : ℝ)) 0), ∀ᵐ ω ∂(C.law : Measure Ω),
    C.absorptionIntegral 0 ω = 0 ∧ extendedPoissonCount (fun t => C.clock ω ((0 : ℝ) * t))
    (C.absorptionIntegral 0 ω) = 0 := by
  obtain ⟨Ω, hΩ, ⟨C⟩⟩ :
      ∃ (Ω : Type) (_ : MeasurableSpace Ω),
        Nonempty (LampertiCoupling Ω acceptanceDescent (fun j : ℕ => (j : ℝ)) 0) := by
    simpa only [one_mul] using exists_descent_coupling 1 one_pos 0
  refine ⟨Ω, hΩ, C, ?_⟩
  have hstart : ∀ᵐ ω ∂(C.law : Measure Ω), C.chain ω 0 = 0 := by
    change ∀ᵐ ω ∂(C.law : Measure Ω), C.chain ω 0 ∈ ({0} : Set ℕ)
    rw [← ae_map_iff C.measurable_chain.aemeasurable
      (measurable_pi_apply 0 (measurableSet_singleton 0)), C.chain_law, descent_law, ae_dirac_eq]
    simp
  filter_upwards [hstart, C.absorption_count 0 (fun h => (Nat.not_lt_zero _ h).elim)]
    with ω hω hC
  have hmem : C.chain ω 0 ∈ Iic 0 := by simp [hω]
  have hA : C.absorptionIntegral 0 ω = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0, by simp, hmem⟩
  refine ⟨hA, ?_⟩
  simpa only [Nat.cast_zero] using hC.symm.trans (extendedAbsorptionTime_eq_zero_of_mem hmem)
private theorem descent_cemetery_coupling_fixture {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (C : LampertiCoupling Ω acceptanceDescent
      (fun j : ℕ => 1 * (j : ℝ)) n), ∀ᵐ ω ∂(C.law : Measure Ω), ∃ T : ℝ≥0, ((n : ℝ) ≤ C.clock ω
      ((n : ℝ) * lampertiCappedIntegral (fun j : ℕ => (j : ℝ)) 0 n (C.logPath 0 ω) T)) ∧
      (n : ℝ) * Real.exp ((C.logPath 0 ω).1 T) = 1 / 2 := by
  obtain ⟨Ω, hΩ, ⟨C⟩⟩ := exists_descent_coupling 1 one_pos n
  refine ⟨Ω, hΩ, C, ?_⟩
  have hfin : ∀ᵐ x ∂canonicalChainMeasure acceptanceDescent n,
      extendedAbsorptionTime coord 0 x ≠ ⊤ := by
    rw [descent_law, ae_dirac_eq]
    exact Filter.eventually_pure.mpr (by simp [descent_time])
  have hA := ae_absorptionIntegral_ne_top C
    (fun j hj => by simpa only [one_mul] using (show (0 : ℝ) < j by exact_mod_cast hj)) hfin
  filter_upwards [descent_chain_ae C, hA] with ω hchain hfin
  obtain ⟨T, hT, hstate, _⟩ := descent_cemetery_fixture hn C hchain hfin
  exact ⟨T, hT, hstate⟩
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
private theorem descent_exponential_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {c : ℝ}
    (hc : 0 < c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ))
    n) {M : ℕ} (hM : 1 ≤ M) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun n => ((C n).law :
    Measure (Ω n)).real {ω | ∃ u : ℝ≥0, u ≤ T ∧ δ < |Real.exp (((C n).logPath M ω).1 u) -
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
private theorem descent_restricted_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {c : ℝ}
    (hc : 0 < c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ))
    n) {M : ℕ} (hM : 1 ≤ M) (T : ℝ≥0) : Tendsto (fun n => (C n).law.map (fun ω => DLoc.restrict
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
private theorem descent_postCap {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {c : ℝ} (hc : 0 <
    c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ)) n) {M : ℕ}
    (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) : ∃ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, ((C n).law : Measure
    (Ω n)).real {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < Real.exp (((C n).logPath M ω).1 u)} < ε := by
  have hlim := Real.tendsto_exp_atBot.comp (scaledDescentLimit_decay hc)
  apply Eventually.frequently
  filter_upwards [hlim.eventually_le_const (half_pos hε)] with T hT
  filter_upwards [(descent_exponential_tail hc C hM T (half_pos hε)).eventually_lt_const hε,
    eventually_ge_atTop M] with n hn hnM
  refine (measureReal_mono_ae' ?_).trans_lt hn
  filter_upwards [descent_chain_ae (C n)] with ω hω ⟨u, hTu, h⟩
  have hh : ∀ t ∈ Icc (0 : ℝ) (0 : ℝ), |(C n).clock ω (c * n * t) / (c * n) - t| ≤ 0 := by
    intro t ht
    rw [le_antisymm ht.2 ht.1, mul_zero, (C n).clock_poisson.2.2.2.1 ω 0 le_rfl]
    simp
  have hm := (descent_exponential_error hc hM hnM (C n) hω 0 le_rfl hh).1 hTu
  refine ⟨T, le_rfl, ?_⟩
  exact (by change Real.exp (-(c * T)) ≤ _ at hT
            have hh' := h.trans_le hm
            exact (lt_sub_iff_add_lt.mpr (by linarith)).trans_le (le_abs_self _))
private theorem descent_continuous (c : ℝ) : Continuous (scaledDescentLimit c).1 := by
  change Continuous (fun u : ℝ≥0 => -(c * (u : ℝ)))
  fun_prop
private theorem map_dirac_fixture {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (x : E)
    (y : F) : (diracProba x).map (fun _ => y) = diracProba y := Subtype.ext (Measure.map_dirac'
    measurable_const x)
private theorem descent_capped_and_comparison {Ω : ℕ → Type*} [∀ n,
    MeasurableSpace (Ω n)] (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => 1 *
    (j : ℝ)) n) (ε : ℝ) (hε : 0 < ε) : BddAbove ((scaledDescentLimit 1).1 '' Icc 0 (1 : ℝ≥0)) ∧
    Tendsto (fun n => (C n).law.map (fun ω => ((C n).cappedPath 1 1 2 ω, lampertiCappedIntegral
    (fun j : ℕ => 1 * (j : ℝ)) 1 n ((C n).logPath 1 ω) 1))) atTop (𝓝 (diracProba (stoppedExpPath
    (scaledDescentLimit 1) 1 (scaledDescentLimit 1).1
    (exponentialClockLocallyIntegrable_of_isCadlag (scaledDescentLimit 1).2) 1 2,
    exponentialClock 1 (scaledDescentLimit 1).1 1))) ∧ Tendsto (fun n => ((C n).law : Measure (Ω
    n)).real {ω | ε < poissonFloorJ1Dist (C n) 1 2 ω}) atTop (𝓝 0) := by
  let ν := diracProba (0 : ℕ)
  let x₀ : ℕ → DLoc := fun _ => scaledDescentLimit 1
  have hrl (T : ℝ≥0) : Tendsto (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath
    1 ω))) atTop (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))) := by
    change Tendsto _ atTop (𝓝 ((diracProba (0 : ℕ)).map
      (fun _ => DLoc.restrict T (scaledDescentLimit 1))))
    rw [map_dirac_fixture]
    exact descent_restricted_limit one_pos C le_rfl T
  have hx : Measurable x₀ := measurable_const
  have hp (j : ℕ) (hj : 1 ≤ j) : (0 : ℝ) < j := by exact_mod_cast hj
  have hmono : Monotone (fun j : ℕ => 1 * (j : ℝ)) := by simpa only [one_mul] using
      (Nat.mono_cast : Monotone (fun j : ℕ => (j : ℝ)))
  have hcont := descent_continuous 1
  refine ⟨(isCompact_Icc.image hcont).bddAbove, ?_, ?_⟩
  · have h := tendsto_probabilityMap_lamperti_and_cappedIntegral C (descent_scaled_regVar one_pos)
      hmono (fun j hj => by simpa only [one_mul] using hp j hj) one_pos
      (by norm_num : 0 ≤ (2 : ℝ))
      ν hx 1 (hrl 1)
      (ae_of_all _ fun _ _ _ => hcont.continuousAt)
      (ae_of_all _ fun _ _ _ => hcont.continuousWithinAt)
    change Tendsto _ atTop (𝓝 ((diracProba (0 : ℕ)).map (fun _ =>
      (stoppedExpPath (scaledDescentLimit 1) 1 (scaledDescentLimit 1).1
        (exponentialClockLocallyIntegrable_of_isCadlag (scaledDescentLimit 1).2) 1 2,
        exponentialClock 1 (scaledDescentLimit 1).1 1)))) at h
    rwa [map_dirac_fixture] at h
  · have hp' (j : ℕ) (hj : 1 ≤ j) := mul_pos one_pos (hp j hj)
    exact tendsto_measureReal_poissonFloorJ1Dist C (descent_scaled_regVar one_pos) hmono hp'
      one_pos (by norm_num : 0 ≤ (2 : ℝ)) ν hx hrl
      (fun _ => ae_of_all _ fun _ _ _ => hcont.continuousAt)
      (fun _ => ae_of_all _ fun _ _ _ => hcont.continuousWithinAt)
      (descent_postCap one_pos C le_rfl) hε
private noncomputable def ramp (c : ℝ) : D 2 ℝ := ⟨fun t => max (1 - c * t.1) 0, (by fun_prop :
    Continuous (fun t : Icc (0 : ℝ) 2 => max (1 - c * t.1) 0)).isCadlag⟩
private theorem absorbed_descent_eq_ramp {c : ℝ} (hc : 0 < c) :
    absorbedExpPath (scaledDescentLimit c) 1 (scaledDescentLimit_decay hc) 2 = ramp c := by
  ext t
  rw [absorbedExpPath_apply]
  by_cases ht : t.1 < 1 / c
  · have hlt : ENNReal.ofReal t.1 < exponentialClockLifetime 1 (scaledDescentLimit c).1 := by
      rw [scaledDescentLimit_lifetime hc]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2.1).mpr ht
    rw [absorbedExponentialTimeChange_eq_exp hlt]
    have hfin := exponentialClockInverse_ne_top hlt
    have hi := exponentialClock_exponentialClockInverse
      (exponentialClockLocallyIntegrable_of_isCadlag (scaledDescentLimit c).2) t.2.1 hfin
    rw [scaledDescentLimit_clock hc] at hi
    have he := (div_eq_iff hc.ne').mp hi
    change Real.exp (-(c * _)) = max (1 - c * t.1) 0
    have hct := (lt_div_iff₀ hc).mp ht
    rw [max_eq_left (by linarith only [hct])]
    linarith only [he]
  · have ht' : exponentialClockLifetime 1 (scaledDescentLimit c).1 ≤ ENNReal.ofReal t.1 := by
      rw [scaledDescentLimit_lifetime hc]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt ht)
    rw [absorbedExponentialTimeChange_eq_zero ht']
    change 0 = max (1 - c * t.1) 0
    have h := (div_le_iff₀ hc).mp (le_of_not_gt ht)
    rw [max_eq_right (by linarith)]
private abbrev DescentLimit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {c : ℝ} (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ)) n) :
    Prop := Tendsto (fun n => (C n).law.map (fun ω => ((C n).floorPath 1 2 ω,
      (extendedAbsorptionTime coord 1 ((C n).chain ω)).toReal / (c * n)))) atTop
      (𝓝 (diracProba (ramp c, 1 / c))) ∧ Tendsto (fun n => (C n).law.map (fun ω =>
      (extendedAbsorptionTime coord 1 ((C n).chain ω)).toReal / (c * n))) atTop
      (𝓝 (diracProba (1 / c)))
private theorem descent_joint_then_scalar {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {c : ℝ}
    (hc : 1 ≤ c) (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ))
    n) {M : ℕ} (hM : 1 ≤ M) : DescentLimit C := by
  have hc₀ := zero_lt_one.trans_le hc
  let ν := diracProba (0 : ℕ)
  let x₀ : ℕ → DLoc := fun _ => scaledDescentLimit c
  have hrl (T : ℝ≥0) : Tendsto (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath
    M ω))) atTop (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))) := by
    change Tendsto _ atTop (𝓝 ((diracProba (0 : ℕ)).map
      (fun _ => DLoc.restrict T (scaledDescentLimit c))))
    rw [map_dirac_fixture]
    exact descent_restricted_limit hc₀ C hM T
  have hpair : IsFosterExponentPair 1 (1 / 2) :=
    IsFosterExponentPair.of_lt (by norm_num) (by norm_num) le_rfl
  have hi (j : ℕ) : Integrable (fun k : ℕ => (c * k) ^ (1 : ℝ)) (acceptanceDescent j) := by
    change Integrable _ (Measure.dirac (j - 1))
    exact integrable_dirac (by simp only [enorm_lt_top])
  have hd (j : ℕ) (hj : M < j) : (∫ k : ℕ, (c * k) ^ (1 : ℝ) ∂acceptanceDescent j) - (c * j) ^
    (1 : ℝ) ≤ -1 * (c * j) ^ (1 - 1 : ℝ) := by
    change (∫ k : ℕ, (c * k) ^ (1 : ℝ) ∂Measure.dirac (j - 1)) - (c * j) ^ (1 : ℝ) ≤ _
    rw [integral_dirac, Real.rpow_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have haccess (j : ℕ) (_ : 1 < j) (_ : j ≤ M) : ∃ r : ℕ, 0 < (canonicalChainMeasure
    acceptanceDescent j).real {x | ∃ k ≤ r, x k ∈ Iic 1} := by
    refine ⟨j, ?_⟩
    rw [descent_law, measureReal_def, Measure.dirac_apply_of_mem, ENNReal.toReal_one]
    · exact zero_lt_one
    · exact ⟨j, le_rfl, by simp⟩
  have hcont := descent_continuous c
  have hpath := tendsto_lamperti_path_and_absorptionTime C (H := 2) hM (descent_scaled_regVar hc₀)
    (fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc₀.le)
    (fun j hj => mul_pos hc₀ (by exact_mod_cast hj))
    one_pos (by norm_num) (δ := 1 / 2) (by norm_num) (by norm_num) (c := 1)
    hpair one_pos (fun j => mul_nonneg hc₀.le (Nat.cast_nonneg j)) (fun j _ => hi j) hd haccess
    ν (x₀ := x₀) measurable_const (fun _ => scaledDescentLimit_decay hc₀)
    (ae_of_all _ fun _ => (scaledDescentLimit_lifetime hc₀).trans_ne ENNReal.ofReal_ne_top)
    hrl (fun _ => ae_of_all _ fun _ _ _ => hcont.continuousAt)
    (fun _ => ae_of_all _ fun _ _ _ => hcont.continuousWithinAt)
  have hlimit : (ν.map (fun _ => (absorbedExpPath (scaledDescentLimit c) 1
    (scaledDescentLimit_decay hc₀) 2, (exponentialClockLifetime 1 (scaledDescentLimit
    c).1).toReal))) = diracProba (ramp c, 1 / c) := by
    rw [absorbed_descent_eq_ramp hc₀, scaledDescentLimit_lifetime hc₀,
      ENNReal.toReal_ofReal (by positivity)]
    exact map_dirac_fixture _ _
  change Tendsto _ atTop (𝓝 (ν.map (fun _ => _))) at hpath
  rw [hlimit] at hpath
  refine ⟨hpath, ?_⟩
  have hA (n : ℕ) : Measurable (fun ω => (extendedAbsorptionTime coord 1
      ((C n).chain ω)).toReal / (c * n)) :=
    (((measurable_extendedAbsorptionTime coord measurable_pi_apply 1).comp
      (C n).measurable_chain).ennreal_toReal).div_const _
  have hscalar := tendsto_absorptionTime_div (fun n => (C n).law) ν
    (fun n => (C n).measurable_floorPath 1 2) hA
    (y₀ := fun _ => ramp c) (I₀ := fun _ => 1 / c) measurable_const measurable_const
    (by change Tendsto _ atTop (𝓝 ((diracProba (0 : ℕ)).map (fun _ => (ramp c, 1 / c))))
        rwa [map_dirac_fixture])
  change Tendsto _ atTop (𝓝 ((diracProba (0 : ℕ)).map (fun _ => 1 / c))) at hscalar
  rwa [map_dirac_fixture] at hscalar
private noncomputable def retryMeasure : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 :
    ℝ≥0∞)⁻¹ • Measure.dirac 2
private instance : IsProbabilityMeasure retryMeasure where
    measure_univ := by simp [retryMeasure, ENNReal.inv_two_add_inv_two]
private noncomputable abbrev acceptanceRetry : Kernel ℕ ℕ :=
  Kernel.piecewise (measurableSet_singleton 1) (Kernel.const ℕ retryMeasure)
    (Kernel.deterministic (fun j => if j = 0 then 0 else 1) (measurable_of_countable _))
private theorem retry_access (j
    : ℕ) (hj : 0 < j) (hj₁ : j ≤ 1) : ∃ r : ℕ, 0 < (canonicalChainMeasure acceptanceRetry
    j).real {x | ∃ k ≤ r, x k ∈ Iic 0} := by
  have hj' : j = 1 := by omega
  subst j
  refine ⟨1, lt_of_lt_of_le ?_ (measureReal_mono (fun x hx => by
    change x 1 = 0 at hx
    exact ⟨1, le_rfl, by simp [hx]⟩) (measure_ne_top _ _))⟩
  change 0 < (canonicalChainMeasure acceptanceRetry 1).real ((fun x => x 1) ⁻¹' {0})
  rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 0),
    map_one_canonicalChainMeasure]
  change 0 < (retryMeasure {0}).toReal
  simp [retryMeasure]
private theorem retry_return (i : ℕ) (hi : 1 < i) : ∀ᵐ x ∂canonicalChainMeasure acceptanceRetry
    i, extendedAbsorptionTime coord 1 x ≠ ⊤ := by
  have hlaw : (canonicalChainMeasure acceptanceRetry i).map (fun x => x 1) = Measure.dirac 1 := by
    rw [map_one_canonicalChainMeasure]
    simp [acceptanceRetry, Kernel.piecewise_apply, Kernel.deterministic_apply,
      show i ≠ 0 by omega, show i ≠ 1 by omega]
  have h : ∀ᵐ y ∂(canonicalChainMeasure acceptanceRetry i).map (fun x => x 1), y = 1 := by
    rw [hlaw, ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  filter_upwards [ae_map_iff (measurable_pi_apply 1).aemeasurable measurableSet_eq |>.mp h]
    with x hx htop
  simpa [coord, hx] using extendedAbsorptionTime_eq_top_iff.mp htop 1
private theorem stochastic_return_retry_fixture : (∀ᵐ x ∂canonicalChainMeasure acceptanceRetry
    1, extendedAbsorptionTime coord 0 x ≠ ⊤) ∧ acceptanceRetry 1 {0} = 2⁻¹ ∧ acceptanceRetry 1
    {2} = 2⁻¹ ∧ canonicalChainMeasure acceptanceRetry 1
      {x | x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 0} = 1 / 4 := by
  have h0 : acceptanceRetry 1 {0} = 2⁻¹ := by change retryMeasure {0} = _; simp [retryMeasure]
  have h2 : acceptanceRetry 1 {2} = 2⁻¹ := by change retryMeasure {2} = _; simp [retryMeasure]
  refine ⟨ae_extendedAbsorptionTime_ne_top_of_accessible retry_access retry_return 1
    zero_lt_one le_rfl, h0, h2, ?_⟩
  · have hstep (i k j : ℕ) {B : Set (ℕ → ℕ)} (hB : MeasurableSet B) :
        canonicalChainMeasure acceptanceRetry i
          ({x | x k = j} ∩ (fun (x : ℕ → ℕ) n => x (k + n)) ⁻¹' B) =
        canonicalChainMeasure acceptanceRetry i {x | x k = j} *
          canonicalChainMeasure acceptanceRetry j B :=
      Lamperti.canonicalChain_shift_inter_of_measurable i k j
        ((stronglyAdapted_chain k).measurable (measurableSet_singleton j)) (fun _ hx => hx) hB
    have hmass (i j : ℕ) : canonicalChainMeasure acceptanceRetry i {x | x 1 = j} =
        acceptanceRetry i {j} := by
      change canonicalChainMeasure acceptanceRetry i ((fun x : ℕ → ℕ => x 1) ⁻¹' {j}) = _
      rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton j),
        map_one_canonicalChainMeasure]
    have hlast : MeasurableSet {x : ℕ → ℕ | x 1 = 0} :=
      measurable_pi_apply 1 (measurableSet_singleton 0)
    have hmid : MeasurableSet {x : ℕ → ℕ | x 1 = 1 ∧ x 2 = 0} :=
      (measurable_pi_apply 1 (measurableSet_singleton 1)).inter
        (measurable_pi_apply 2 (measurableSet_singleton 0))
    have hl := hstep 1 1 2 hmid
    have hm := hstep 2 1 1 hlast
    change canonicalChainMeasure acceptanceRetry 1 {x | x 1 = 2 ∧ x 2 = 1 ∧ x 3 = 0} = _ at hl
    change canonicalChainMeasure acceptanceRetry 2 {x | x 1 = 1 ∧ x 2 = 0} = _ at hm
    rw [hl, hm, hmass, hmass, hmass]
    have ht : acceptanceRetry 2 {1} = 1 := by
      simp [acceptanceRetry, Kernel.piecewise_apply, Kernel.deterministic_apply]
    rw [ht, one_mul, h0, h2, ← ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inr (by norm_num))]
    norm_num
private abbrev ExistsDescentLimit (c : ℝ) : Prop := ∃ (Ω : ℕ → Type)
  (_ : ∀ n, MeasurableSpace (Ω n))
    (C : ∀ n, LampertiCoupling (Ω n) acceptanceDescent (fun j : ℕ => c * (j : ℝ)) n), DescentLimit C
private theorem descent_family (c : ℝ) (hc : 1 ≤ c) (M : ℕ) (hM : 1 ≤ M) :
    ExistsDescentLimit c := by
  classical
  choose Ω m h using exists_descent_coupling c (zero_lt_one.trans_le hc)
  let _ : ∀ n, MeasurableSpace (Ω n) := m
  let C (n : ℕ) := Classical.choice (h n)
  exact ⟨Ω, m, C, descent_joint_then_scalar hc C (M := M) hM⟩
private theorem descent_three_cases : ExistsDescentLimit 1 ∧ ExistsDescentLimit 2 ∧
    ExistsDescentLimit 1 := by
  exact ⟨descent_family 1 le_rfl 1 le_rfl, descent_family 2 (by norm_num) 1 le_rfl,
    descent_family 1 le_rfl 2 (by norm_num)⟩
end BGW.Probability.TimeChange
