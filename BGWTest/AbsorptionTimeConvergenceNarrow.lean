/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionTimeConvergence
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Narrow consumer for joint absorption convergence

The decaying family tests varying lifetimes across the cemetery at horizon two. Deterministic
descent tests restart bounds, level change, and the continuous remainder on a clock coupling.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Analysis.RegularVariation BGW.Probability

/-! ## Narrow consumer: decaying family across the cemetery -/

/-- The continuous decaying limit path `u ↦ -u`. -/
private noncomputable def acceptanceDecay : DLoc :=
  ⟨fun u => -(u : ℝ), (continuous_neg.comp continuous_subtype_val).isCadlag⟩

/-- The negative shift of the `n`th approximant; the division is in `ℝ`. -/
private noncomputable def acceptanceDecayShift (n : ℕ) : ℝ :=
  -(1 / (n + 1))

/-- The varying family `u ↦ -u - 1/(n+1)`. -/
private noncomputable def acceptanceDecayFamily (n : ℕ) : DLoc :=
  ⟨fun u => acceptanceDecay.1 u + acceptanceDecayShift n,
    acceptanceDecay.2.add IsCadlag.const⟩

/-- The limit path decays to `-∞`. -/
private theorem acceptanceDecay_tendsto : Tendsto acceptanceDecay.1 atTop atBot := by
  exact tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

/-- Every approximant decays to `-∞`. -/
private theorem acceptanceDecayFamily_tendsto (n : ℕ) :
    Tendsto (acceptanceDecayFamily n).1 atTop atBot := by
  exact tendsto_atBot_add_const_right _ _ acceptanceDecay_tendsto

/-- One approximating Dirac image of the absorbed path paired with the real lifetime. -/
private noncomputable def acceptanceJointLawAt (n : ℕ) (H : ℝ) :
    ProbabilityMeasure (D H ℝ × ℝ) :=
  (diracProba (0 : ℕ)).map (fun _ => (absorbedExpPath (acceptanceDecayFamily n) 1
    (acceptanceDecayFamily_tendsto n) H,
      (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal))

/-- The limiting Dirac image of the absorbed path paired with the real lifetime. -/
private noncomputable def acceptanceJointLaw (H : ℝ) : ProbabilityMeasure (D H ℝ × ℝ) :=
  (diracProba (0 : ℕ)).map (fun _ => (absorbedExpPath acceptanceDecay 1
    acceptanceDecay_tendsto H, (exponentialClockLifetime 1 acceptanceDecay.1).toReal))

private theorem decay_clock (c : ℝ) (R : ℝ≥0) :
    exponentialClock 1 (fun u => -(u : ℝ) + c) R =
      Real.exp c * (1 - Real.exp (-(R : ℝ))) := by
  have heq : exponentialClock 1 (fun u => -(u : ℝ) + c) R =
      ∫ t in 0..(R : ℝ), Real.exp (1 * (-(t.toNNReal : ℝ) + c)) := by
    rw [exponentialClock]
    erw [← intervalIntegral.integral_of_le (μ := volume) R.2]
    rfl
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

private theorem decay_lifetime (c : ℝ) :
    exponentialClockLifetime 1 (fun u => -(u : ℝ) + c) = ENNReal.ofReal (Real.exp c) := by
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

private theorem acceptanceDecayShift_nonpos (n : ℕ) : acceptanceDecayShift n ≤ 0 := by
  exact neg_nonpos.mpr (by positivity)

private theorem tendsto_acceptanceDecayShift : Tendsto acceptanceDecayShift atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0)
  simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg

/-- Clocks and lifetimes: `I_n(R) = e^{-c}(1 - e^{-R})`, `I_n = e^{-c}` with `c = 1/(n+1)`, and
`I(R) = 1 - e^{-R}`, `I = 1`. -/
private theorem acceptance_clock_values (n : ℕ) (R : ℝ≥0) :
    exponentialClock 1 (acceptanceDecayFamily n).1 R =
        Real.exp (acceptanceDecayShift n) * (1 - Real.exp (-(R : ℝ))) ∧
      exponentialClockLifetime 1 (acceptanceDecayFamily n).1 =
        ENNReal.ofReal (Real.exp (acceptanceDecayShift n)) ∧
      exponentialClock 1 acceptanceDecay.1 R = 1 - Real.exp (-(R : ℝ)) ∧
      exponentialClockLifetime 1 acceptanceDecay.1 = 1 := by
  refine ⟨decay_clock _ _, decay_lifetime _, ?_, ?_⟩
  · simpa [acceptanceDecay] using decay_clock 0 R
  · simpa [acceptanceDecay] using decay_lifetime 0

/-- Both clock remainders are at most `e^{-R}`; the limit remainder is exactly `e^{-R}`. -/
private theorem acceptance_remainders (n : ℕ) (R : ℝ≥0) :
    (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal -
        exponentialClock 1 (acceptanceDecayFamily n).1 R ≤ Real.exp (-(R : ℝ)) ∧
      (exponentialClockLifetime 1 acceptanceDecay.1).toReal -
        exponentialClock 1 acceptanceDecay.1 R = Real.exp (-(R : ℝ)) := by
  obtain ⟨hclock, htime, hclock₀, htime₀⟩ := acceptance_clock_values n R
  rw [hclock, htime, hclock₀, htime₀, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  constructor
  · have h := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
      (acceptanceDecayShift_nonpos n)) (Real.exp_nonneg (-(R : ℝ)))
    linarith
  · ring

/-- Both path remainders are at most `e^{-R}`. -/
private theorem acceptance_path_remainders (n : ℕ) (R : ℝ≥0) (H : ℝ) :
    dist (absorbedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily_tendsto n) H)
        (stoppedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily n).1
          (exponentialClockLocallyIntegrable_of_isCadlag (acceptanceDecayFamily n).2) R H) ≤
        Real.exp (-(R : ℝ)) ∧
      dist (absorbedExpPath acceptanceDecay 1 acceptanceDecay_tendsto H)
        (stoppedExpPath acceptanceDecay 1 acceptanceDecay.1
          (exponentialClockLocallyIntegrable_of_isCadlag acceptanceDecay.2) R H) ≤
        Real.exp (-(R : ℝ)) := by
  constructor
  · apply dist_absorbedExpPath_stoppedExpPath_le
    intro u hu
    apply Real.exp_le_exp.mpr
    change -(u : ℝ) + acceptanceDecayShift n ≤ -(R : ℝ)
    have hu' : (R : ℝ) ≤ u := hu
    linarith [acceptanceDecayShift_nonpos n]
  · apply dist_absorbedExpPath_stoppedExpPath_le
    intro u hu
    exact Real.exp_le_exp.mpr (neg_le_neg hu)

/-- The varying lifetimes `e^{-1/(n+1)}` converge to one. -/
private theorem acceptance_lifetimes_tendsto :
    Tendsto (fun n => (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal) atTop
      (𝓝 1) := by
  simp only [show ∀ n, exponentialClockLifetime 1 (acceptanceDecayFamily n).1 =
    ENNReal.ofReal (Real.exp (acceptanceDecayShift n)) from fun n => decay_lifetime _,
    ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  simpa only [Function.comp_def, Real.exp_zero] using
    Real.continuous_exp.continuousAt.tendsto.comp
    tendsto_acceptanceDecayShift

private theorem acceptance_diracProba_map_const {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] (a : Ω) (b : S) :
    (diracProba a).map (fun _ => b) = diracProba b :=
  Subtype.ext (Measure.map_dirac' measurable_const a)

private theorem tendsto_acceptanceDecay_restrict (T : ℝ≥0) :
    Tendsto (fun n => DLoc.restrict T (acceptanceDecayFamily n)) atTop
      (𝓝 (DLoc.restrict T acceptanceDecay)) := by
  let _ : Nonempty (Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, le_rfl, T.2⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp tendsto_acceptanceDecayShift ε hε] with n hn
  apply (dist_le_iSup_dist _ _).trans_lt
  apply (ciSup_le fun t => ?_).trans_lt hn
  change dist (acceptanceDecay.1 ⟨t, t.2.1⟩ + acceptanceDecayShift n)
    (acceptanceDecay.1 ⟨t, t.2.1⟩) ≤ dist (acceptanceDecayShift n) 0
  rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero]

/-- The capped pair at `H = 2` and every cap, by `tendsto_probabilityMap_cappedPath_and_clock`
on Dirac laws. -/
private theorem acceptance_capped_pair (T : ℝ≥0) :
    Tendsto (fun n => (diracProba (0 : ℕ)).map (fun _ =>
      (stoppedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily n).1
        (exponentialClockLocallyIntegrable_of_isCadlag (acceptanceDecayFamily n).2) T 2,
        exponentialClock 1 (acceptanceDecayFamily n).1 T))) atTop
      (𝓝 ((diracProba (0 : ℕ)).map (fun _ =>
        (stoppedExpPath acceptanceDecay 1 acceptanceDecay.1
          (exponentialClockLocallyIntegrable_of_isCadlag acceptanceDecay.2) T 2,
          exponentialClock 1 acceptanceDecay.1 T)))) := by
  refine tendsto_probabilityMap_cappedPath_and_clock (fun _ => diracProba (0 : ℕ))
    (diracProba (0 : ℕ)) T (by norm_num)
    (x := fun n _ => acceptanceDecayFamily n) (x₀ := fun _ => acceptanceDecay)
    (fun _ => measurable_const) measurable_const ?_ ?_ ?_
  · simp only [acceptance_diracProba_map_const]
    exact continuous_diracProba.continuousAt.tendsto.comp (tendsto_acceptanceDecay_restrict T)
  · filter_upwards with ω _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt
  · filter_upwards with ω _ _
    exact (continuous_neg.comp continuous_subtype_val).continuousAt.continuousWithinAt

/-- Joint path and lifetime convergence at `H = 2`, beyond every lifetime, by
`tendsto_probabilityMap_path_and_lifetime`. -/
private theorem acceptance_joint_two :
    Tendsto (fun n => acceptanceJointLawAt n 2) atTop (𝓝 (acceptanceJointLaw 2)) := by
  refine tendsto_probabilityMap_path_and_lifetime (fun _ => diracProba (0 : ℕ))
    (diracProba (0 : ℕ)) (_hH := by norm_num)
    (fun n _ => absorbedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily_tendsto n) 2)
    (fun n _ => (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal)
    (fun n T _ => stoppedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily n).1
      (exponentialClockLocallyIntegrable_of_isCadlag (acceptanceDecayFamily n).2) T 2)
    (fun n T _ => exponentialClock 1 (acceptanceDecayFamily n).1 T)
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ _ => measurable_const)
    (fun _ _ => measurable_const) measurable_const (fun _ => acceptanceDecay_tendsto)
    ?_ (hcapped := acceptance_capped_pair) ?_
  · filter_upwards with ω
    rw [(acceptance_clock_values 0 0).2.2.2]
    exact ENNReal.one_ne_top
  · intro ε hε
    have hlim : Tendsto (fun R : ℝ≥0 => Real.exp (-(R : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp acceptanceDecay_tendsto
    apply Eventually.frequently
    filter_upwards [hlim.eventually_lt_const hε] with T hT
    apply Eventually.of_forall
    intro n
    have hdist := (acceptance_path_remainders n T 2).1.trans hT.le
    have hclock := (acceptance_remainders n T).1.trans hT.le
    obtain ⟨hA, hI, _, _⟩ := acceptance_clock_values n T
    have hnonneg : 0 ≤ (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal -
        exponentialClock 1 (acceptanceDecayFamily n).1 T := by
      rw [hA, hI, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      calc
        _ = Real.exp (acceptanceDecayShift n) * Real.exp (-(T : ℝ)) := by ring
        _ ≥ 0 := by positivity
    have hdistClock : dist (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal
        (exponentialClock 1 (acceptanceDecayFamily n).1 T) ≤ ε := by
      rwa [Real.dist_eq, abs_of_nonneg hnonneg]
    simp only [not_lt_of_ge hdist, not_lt_of_ge hdistClock, ofPred_false, measureReal_empty]
    exact ⟨hε, hε⟩

/-- At `R = 0` the capped clock vanishes and the limit remainder is the whole lifetime. -/
private theorem acceptance_zero_cap (f : D ((0 : ℝ≥0) : ℝ) ℝ) :
    exponentialClockOn 1 0 f = 0 ∧
      (exponentialClockLifetime 1 acceptanceDecay.1).toReal -
        exponentialClock 1 acceptanceDecay.1 0 = 1 := by
  rw [exponentialClockOn, exponentialClock_zero, exponentialClock_zero,
    (acceptance_clock_values 0 0).2.2.2, ENNReal.toReal_one, sub_zero]
  exact ⟨rfl, rfl⟩

/-- Negative example: the zero path has infinite lifetime, junk real lifetime zero, and does not
decay, so it satisfies neither fence of the joint theorem. -/
private theorem acceptance_zero_path :
    exponentialClockLifetime 1 (fun _ => (0 : ℝ)) = ⊤ ∧
      (exponentialClockLifetime 1 (fun _ => (0 : ℝ))).toReal = 0 ∧
      ¬ Tendsto (fun _ : ℝ≥0 => (0 : ℝ)) atTop atBot := by
  rw [exponentialClockLifetime_zero_path, ENNReal.toReal_top]
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hn : ∀ᶠ u : ℝ≥0 in atTop, (0 : ℝ) ≤ -1 := tendsto_atBot.mp h (-1)
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) hn.exists.choose_spec

/-! ## Narrow consumer: the adapter on the deterministic descent -/

/-- The deterministic descent kernel `j ↦ j - 1` (natural subtraction). -/
private noncomputable abbrev acceptanceDescent : Kernel ℕ ℕ :=
  Kernel.deterministic (fun j : ℕ => j - 1) (measurable_of_countable _)

private abbrev coord (k : ℕ) (ω : ℕ → ℕ) : ℕ := ω k

private theorem descent_law (i : ℕ) :
    canonicalChainMeasure acceptanceDescent i = Measure.dirac (fun k => i - k) := by
  rw [canonicalChainMeasure_deterministic]
  congr 1
  funext k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    omega

private theorem descent_hit (L i : ℕ) :
    hittingAfter coord (Iic L) 0 (fun k => i - k) = ((i - L : ℕ) : WithTop ℕ) := by
  apply le_antisymm
  · exact hittingAfter_le_of_mem (Nat.zero_le _) (show i - (i - L) ≤ L by omega)
  · by_contra! hlt
    obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp hlt
    have hj' : j < i - L := by exact_mod_cast hj.2
    change i - j ≤ L at hmem
    omega

private theorem descent_time (L i : ℕ) :
    extendedAbsorptionTime coord L (fun k => i - k) = (i - L : ℕ) := by
  exact (congrArg (fun m : WithTop ℕ => ENat.toENNReal m) (descent_hit L i)).trans
    (ENat.toENNReal_coe (i - L))

private theorem diracReal_one {Ω : Type*} [MeasurableSpace Ω] {x : Ω} {S : Set Ω}
    (hx : x ∈ S) : (Measure.dirac x).real S = 1 := by
  exact Measure.dirac_real_apply_of_mem hx

private theorem diracReal_zero {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : Ω} {S : Set Ω} (hx : x ∉ S) : (Measure.dirac x).real S = 0 := by
  rw [Measure.dirac_real_apply, Set.indicator_of_notMem hx]

/-- Restart at the constant cap `1` from start `5` into `Iic 1`: the event has probability one at
`s = 2` (the bound `P_4(2 < A) = 1` is attained) and probability zero at `s = 3`. -/
private theorem acceptance_restart :
    (canonicalChainMeasure acceptanceDescent 5).real {ω | ∃ k : ℕ,
        (fun _ => ((1 : ℕ) : WithTop ℕ)) ω = k ∧ ω k ∈ Iic 4 ∧
        (k : ℝ≥0∞) + 2 < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} = 1 ∧
      (canonicalChainMeasure acceptanceDescent 4).real
        {ω | (2 : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} = 1 ∧
      (canonicalChainMeasure acceptanceDescent 5).real {ω | ∃ k : ℕ,
        (fun _ => ((1 : ℕ) : WithTop ℕ)) ω = k ∧ ω k ∈ Iic 4 ∧
        (k : ℝ≥0∞) + 3 < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [descent_law]
    apply diracReal_one
    refine ⟨1, rfl, show 5 - 1 ≤ 4 by norm_num, ?_⟩
    change ((1 : ℕ) : ℝ≥0∞) + 2 < extendedAbsorptionTime coord 1 (fun k => 5 - k)
    rw [descent_time]
    norm_num
  · rw [descent_law]
    apply diracReal_one
    change (2 : ℝ≥0∞) < extendedAbsorptionTime coord 1 (fun k => 4 - k)
    rw [descent_time]
    norm_num
  · apply measureReal_absorptionTime_restart_le (isStoppingTime_const _ _) 5 1 (Iic 4) 3 le_rfl
    intro j hj hj'
    rw [descent_law]
    refine (diracReal_zero (Ω := ℕ → ℕ) ?_).le
    change ¬ (3 : ℝ≥0∞) < extendedAbsorptionTime coord 1 (fun k => j - k)
    rw [descent_time, not_lt]
    exact_mod_cast (show j - 1 ≤ 3 by exact Nat.sub_le_of_le_add hj)

/-- The post-cap event at `(n, i, η, t) = (12, 4, 1/4, 1/4)` with cap `1` has probability one. -/
private theorem acceptance_postCap :
    (canonicalChainMeasure acceptanceDescent 4).real {ω | ∃ k : ℕ,
        (fun _ => ((1 : ℕ) : WithTop ℕ)) ω = k ∧ (ω k : ℝ) ≤ 1 / 4 * ((12 : ℕ) : ℝ) ∧
        (k : ℝ≥0∞) + ENNReal.ofReal (1 / 4 * ((12 : ℕ) : ℝ) / 2) <
          extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} = 1 := by
  rw [descent_law]
  apply diracReal_one
  refine ⟨1, rfl, by norm_num, ?_⟩
  change ((1 : ℕ) : ℝ≥0∞) + ENNReal.ofReal (1 / 4 * ((12 : ℕ) : ℝ) / 2) <
    extendedAbsorptionTime coord 1 (fun k => 4 - k)
  rw [descent_time, ← ENNReal.ofReal_natCast 1,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact (ENNReal.ofReal_lt_natCast (by decide)).mpr (by norm_num)

private theorem descent_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      (∫⁻ ω, extendedAbsorptionTime coord 1 ω ^ (1 / 2 : ℝ) ∂
        canonicalChainMeasure acceptanceDescent i) ≤ ENNReal.ofReal (C * (i : ℝ) ^ (1 / 2 : ℝ)) :=
  by
    have hp : IsFosterExponentPair 1 (1 / 2) :=
      IsFosterExponentPair.of_lt (by norm_num) (by norm_num) le_rfl
    obtain ⟨C, hC, h⟩ := exists_absorptionTime_rpow_bound hp one_pos
    refine ⟨C, hC, h (P := acceptanceDescent) (M := 1) (a := fun j => (j : ℝ))
      (fun j => Nat.cast_nonneg j) (fun j hj => by exact_mod_cast (show 0 < j by omega))
      (fun j _ => ?_) (fun j hj => ?_)⟩
    · rw [Kernel.deterministic_apply]
      exact integrable_dirac enorm_lt_top
    · rw [Kernel.deterministic_apply, integral_dirac, Real.rpow_one, Real.rpow_one,
        sub_self, Real.rpow_zero, mul_one, Nat.cast_sub (by omega)]
      simp

private theorem regularlyVaryingSeq_natCast : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  rw [Real.rpow_one]
  convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
    tendsto_natCast_atTop_atTop using 1
  rfl

/-- The post-cap theorem on the descent with `a = id`, level `1` and `(β, γ, δ) =
(1/2, 1, 1/2)`: its uniform constant exists and satisfies
`1 ≤ C * (1/4) ^ (-(1/2)) * (1/4) ^ (1/4)`, by `acceptance_postCap`. -/
private theorem acceptance_postCap_bound :
    ∃ C : ℝ, 0 < C ∧
      1 ≤ C * (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 4 : ℝ) ^ ((1 / 2 : ℝ) * (1 - 1 / 2)) ∧
      ∀ (t η : ℝ) (n i : ℕ) (σ : (ℕ → ℕ) → WithTop ℕ),
        IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) σ →
        0 < t → 0 < η → η ≤ 1 → 1 ≤ n →
          (canonicalChainMeasure acceptanceDescent i).real {ω | ∃ k : ℕ, σ ω = k ∧
            (ω k : ℝ) ≤ η * n ∧
            (k : ℝ≥0∞) + ENNReal.ofReal (t * (n : ℝ) / 2) <
              extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} ≤
            C * t ^ (-(1 / 2 : ℝ)) * η ^ ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
  obtain ⟨C₂, hC₂, hm⟩ := descent_moment
  obtain ⟨C, hC, hbound⟩ := exists_measureReal_absorptionTime_postCap_le
    (P := acceptanceDescent) (a := fun j => (j : ℝ)) (M := 1) (δ := 1 / 2)
    (by norm_num) hC₂ (fun i _ => hm i) regularlyVaryingSeq_natCast
    (fun _ _ h => Nat.cast_le.mpr h) (fun i hi => by exact_mod_cast Nat.succ_le_iff.mp hi)
    (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_, hbound⟩
  have hc := hbound (1 / 4) (1 / 4) 12 4 (fun _ => ((1 : ℕ) : WithTop ℕ))
    (isStoppingTime_const _ _) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [acceptance_postCap] at hc

private theorem floor_clock_error {a t : ℝ} (ha : 0 < a) :
    |(⌊a * t⌋ : ℝ) / a - t| ≤ 1 / a := by
  have hle := Int.floor_le (a * t)
  have hlt := Int.lt_floor_add_one (a * t)
  rw [abs_le]
  constructor
  · have h : t - 1 / a ≤ (⌊a * t⌋ : ℝ) / a := by
      apply (le_div_iff₀ ha).mpr
      rw [sub_mul, div_mul_cancel₀ _ ha.ne']
      linarith
    linarith
  · have h : (⌊a * t⌋ : ℝ) / a ≤ t := (div_le_iff₀ ha).mpr (by linarith)
    exact (sub_nonpos.mpr h).trans (by positivity)

/-- The floor clock `⌊(n+1) t⌋` normalized by `n + 1` is uniformly within `1/(n+1)` of the
identity, so it satisfies the counting-clock premise. -/
private theorem acceptance_floor_clock (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((diracProba (0 : ℕ) : ProbabilityMeasure ℕ) : Measure ℕ).real
      {_ω | ∃ t ∈ Icc 0 R, ε < |(⌊((n : ℝ) + 1) * t⌋ : ℝ) / ((n : ℝ) + 1) - t|}) atTop
      (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually_lt_const hε]
    with n hn
  refine (diracReal_zero ?_).symm
  rintro ⟨t, _, ht⟩
  exact (ht.trans_le (floor_clock_error (by positivity))).not_gt hn

/-- Replacing the lifetime by its floor count `⌊(n+1) e^{-c}⌋ / (n+1)` keeps the joint limit, by
`tendsto_probabilityMap_of_countingClock_replacement` applied to `acceptance_joint_two`. -/
private theorem acceptance_count_replacement :
    Tendsto (fun n => (diracProba (0 : ℕ)).map (fun _ =>
      (absorbedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily_tendsto n) 2,
        (⌊((n : ℝ) + 1) * (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal⌋ :
          ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 (acceptanceJointLaw 2)) := by
  refine tendsto_probabilityMap_of_countingClock_replacement
    (fun _ => diracProba (0 : ℕ)) (a := fun n => (n : ℝ) + 1)
    (Y := fun n _ =>
      absorbedExpPath (acceptanceDecayFamily n) 1 (acceptanceDecayFamily_tendsto n) 2)
    (α := fun n _ => (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal)
    (A := fun n _ => (⌊((n : ℝ) + 1) *
      (exponentialClockLifetime 1 (acceptanceDecayFamily n).1).toReal⌋ : ℝ))
    (N := fun n _ t => (⌊((n : ℝ) + 1) * t⌋ : ℝ))
    (fun _ => measurable_const) (fun _ => measurable_const) (fun _ => measurable_const)
    (fun _ => Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (fun _ => Eventually.of_forall fun _ => rfl) acceptance_floor_clock acceptance_joint_two

/-! ## Level change on the descent -/

private theorem isCadlag_floor_sample (n : ℕ) (v : ℕ → ℝ) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 => v ⌊(n : ℝ) * t⌋₊) := by
  by_cases hn : n = 0
  · subst n
    simp
  let g : Icc (0 : ℝ) 1 → ℝ := fun t => n * t
  have hg : Continuous g := continuous_const.mul continuous_subtype_val
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hm : StrictMono g := fun _ _ h => mul_lt_mul_of_pos_left h hn'
  constructor
  · intro t
    let k := ⌊g t⌋
    have hgk : g t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hnear : ∀ᶠ u in 𝓝[>] t, g u < (k : ℝ) + 1 :=
      (hg.continuousAt.tendsto.eventually_lt_const hgk).filter_mono nhdsWithin_le_nhds
    change Tendsto (fun u => v ⌊g u⌋₊) (𝓝[>] t) (𝓝 (v ⌊g t⌋₊))
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin, hnear] with u (hu : t < u) hu'
    have hf : ⌊g u⌋ = k := Int.floor_eq_iff.mpr
      ⟨(Int.floor_le (g t)).trans (hm hu).le, hu'⟩
    rw [← Int.floor_toNat, ← Int.floor_toNat, hf]
  · intro t
    let k := ⌈g t⌉ - 1
    have hk : (k : ℝ) < g t := by
      dsimp [k]
      push_cast
      linarith [Int.ceil_lt_add_one (g t)]
    have htk : g t ≤ (k : ℝ) + 1 := by
      dsimp [k]
      push_cast
      linarith [Int.le_ceil (g t)]
    have hnear : ∀ᶠ u in 𝓝[<] t, (k : ℝ) < g u :=
      (hg.continuousAt.tendsto.eventually_const_lt hk).filter_mono nhdsWithin_le_nhds
    refine ⟨v k.toNat, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, hnear] with u (hu : u < t) hu'
    have hf : ⌊g u⌋ = k := Int.floor_eq_iff.mpr ⟨hu'.le, (hm hu).trans_le htk⟩
    change v k.toNat = v ⌊g u⌋₊
    rw [← Int.floor_toNat, hf]

private theorem adapted_coord :
    StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ)) coord := by
  intro k
  apply Measurable.stronglyMeasurable
  rw [Filtration.piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (X := fun _ : Finset.Iic k => ℕ) ⟨k, by simp⟩).comp
    (comap_measurable _)

private theorem descent_stop (L : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (hittingAfter coord (Iic L) 0) :=
  adapted_coord.adapted.isStoppingTime_hittingAfter MeasurableSet.of_discrete

private noncomputable def acceptanceDescentPath (L n : ℕ) (x : ℕ → ℕ) : D 1 ℝ :=
  let v := fun k => stoppedProcess (fun k ω => (ω k : ℝ) / n)
    (hittingAfter coord (Iic L) 0) k x
  ⟨fun t => v ⌊(n : ℝ) * t⌋₊, isCadlag_floor_sample n v⟩

private theorem measurable_acceptanceDescentPath (L n : ℕ) :
    Measurable (acceptanceDescentPath L n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (acceptanceDescentPath L n)
    (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := (1 : ℝ))
    (E := ℝ) (S := univ) dense_univ zero_le_one (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp, Function.comp_def]
  intro t _
  have had : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (fun k ω => (ω k : ℝ) / n) :=
    fun k => ((measurable_of_countable (fun j : ℕ => (j : ℝ) / n)).comp
      (adapted_coord k).measurable).stronglyMeasurable
  exact ((had.isStronglyProgressive_of_discrete.stronglyAdapted_stoppedProcess
    (descent_stop L) ⌊(n : ℝ) * t⌋₊).measurable.mono
      ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le ⌊(n : ℝ) * t⌋₊) le_rfl).comap_le

private noncomputable def linePath : D 1 ℝ :=
  ⟨fun t => 1 - (t : ℝ), (continuous_const.sub continuous_subtype_val).isCadlag⟩

private theorem untopA_natCast (k : ℕ) : (↑k : WithTop ℕ).untopA = k := by
  have hk : (↑k : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
  exact (WithTop.untopA_eq_untop hk).trans ((WithTop.untop_eq_iff hk).2 rfl)

private theorem acceptanceDescentPath_eval (L n : ℕ) (t : Icc (0 : ℝ) 1) :
    acceptanceDescentPath L n (fun k => n - k) t =
      ((n - min ⌊(n : ℝ) * t⌋₊ (n - L) : ℕ) : ℝ) / n := by
  change stoppedProcess (fun k (ω : ℕ → ℕ) => (ω k : ℝ) / n)
    (hittingAfter coord (Iic L) 0) ⌊(n : ℝ) * t⌋₊ (fun k => n - k) = _
  simp only [stoppedProcess, descent_hit]
  let j := ⌊(n : ℝ) * t⌋₊
  have hmin : (min (j : WithTop ℕ) ((n - L : ℕ) : WithTop ℕ)).untopA = min j (n - L) :=
    (congrArg (fun k : WithTop ℕ => k.untopA) (WithTop.coe_min j (n - L)).symm).trans
      (untopA_natCast _)
  exact congrArg (fun k : ℕ => ((n - k : ℕ) : ℝ) / n) hmin

private theorem descent_path_error {n : ℕ} (hn : 2 ≤ n) :
    dist (acceptanceDescentPath 2 n (fun k => n - k)) linePath ≤ 2 / (n : ℝ) := by
  let _ : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  apply (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  rw [acceptanceDescentPath_eval, Real.dist_eq]
  let q := ⌊(n : ℝ) * t⌋₊
  let m := min q (n - 2)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : m ≤ n := (min_le_right _ _).trans (Nat.sub_le _ _)
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have ht' : (t : ℝ) ≤ 1 := t.2.2
  have hq : (q : ℝ) ≤ (n : ℝ) * t := Nat.floor_le (mul_nonneg hn₀.le ht)
  have hfloor : (n : ℝ) * t < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm' : (m : ℝ) ≤ (n : ℝ) * t := (Nat.cast_le.mpr (min_le_left _ _)).trans hq
  have hgap : (n : ℝ) * t - (m : ℝ) ≤ 2 := by
    by_cases h : q ≤ n - 2
    · rw [show m = q from min_eq_left h]
      linarith
    · rw [show m = n - 2 from min_eq_right (le_of_not_ge h), Nat.cast_sub hn, Nat.cast_ofNat]
      have hprod : (n : ℝ) * t ≤ n := by
        simpa using mul_le_mul_of_nonneg_left ht' hn₀.le
      linarith
  change |((n - m : ℕ) : ℝ) / ↑n - (1 - t)| ≤ _
  rw [Nat.cast_sub hm, abs_le]
  have he : ((n : ℝ) - m) / n - (1 - t) = ((n : ℝ) * t - m) / n := by
    field_simp
    ring
  rw [he]
  exact ⟨(neg_nonpos.mpr (by positivity)).trans (div_nonneg (sub_nonneg.mpr hm') hn₀.le),
    (div_le_div_iff_of_pos_right hn₀).mpr hgap⟩

private theorem descent_path_level_difference {n : ℕ} (hn : 2 ≤ n) (t : Icc (0 : ℝ) 1) :
    (acceptanceDescentPath 2 n (fun k => n - k) t -
      acceptanceDescentPath 1 n (fun k => n - k) t) =
      if n - 1 ≤ ⌊(n : ℝ) * t⌋₊ then 1 / (n : ℝ) else 0 := by
  rw [acceptanceDescentPath_eval, acceptanceDescentPath_eval]
  split_ifs with h
  · rw [min_eq_right h, min_eq_right (show n - 2 ≤ ⌊(n : ℝ) * t⌋₊ by omega),
      show n - (n - 2) = 2 by omega, show n - (n - 1) = 1 by omega,
      Nat.cast_ofNat, Nat.cast_one, ← sub_div]
    norm_num
  · have h' : ⌊(n : ℝ) * t⌋₊ ≤ n - 2 := by omega
    rw [min_eq_left h', min_eq_left (show ⌊(n : ℝ) * t⌋₊ ≤ n - 1 by omega), sub_self]

private noncomputable def acceptanceDescentLaw (n : ℕ) : ProbabilityMeasure (ℕ → ℕ) :=
  diracProba (fun k => n - k)

private noncomputable def acceptanceDescentPair (L n : ℕ) (x : ℕ → ℕ) : D 1 ℝ × ℝ :=
  (acceptanceDescentPath L n x, (extendedAbsorptionTime coord L x).toReal / n)

private theorem measurable_acceptanceDescentPair (L n : ℕ) :
    Measurable (acceptanceDescentPair L n) :=
  (measurable_acceptanceDescentPath L n).prodMk
    ((measurable_extendedAbsorptionTime _ measurable_pi_apply L).ennreal_toReal.div_const _)

private theorem acceptance_descent_two :
    Tendsto (fun n => (acceptanceDescentLaw n).map (acceptanceDescentPair 2 n))
      atTop (𝓝 (diracProba (linePath, (1 : ℝ)))) := by
  have he (n : ℕ) : (acceptanceDescentLaw n).map (acceptanceDescentPair 2 n) =
      diracProba (acceptanceDescentPair 2 n (fun k => n - k)) :=
    Subtype.ext (Measure.map_dirac' (measurable_acceptanceDescentPair 2 n) _)
  simp only [he]
  apply continuous_diracProba.continuousAt.tendsto.comp
  apply Tendsto.prodMk_nhds
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).eventually_lt_const hε] with n hn heps
    exact (descent_path_error hn).trans_lt heps
  · have ht : Tendsto (fun n : ℕ => 1 - 2 / (n : ℝ)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [descent_time, ENNReal.toReal_natCast, Nat.cast_sub hn, Nat.cast_ofNat, sub_div,
      div_self (by exact_mod_cast (show n ≠ 0 by omega))]

private theorem ae_dirac_of {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {x : Ω} {f : Ω → Prop} (h : f x) : ∀ᵐ y ∂Measure.dirac x, f y := by
  apply ae_iff.mpr
  rw [Measure.dirac_apply, indicator_of_notMem (show x ∉ {y | ¬ f y} from fun hn => hn h)]

private theorem acceptance_level_change :
    Tendsto (fun n => (acceptanceDescentLaw n).map (acceptanceDescentPair 1 n))
      atTop (𝓝 (diracProba (linePath, (1 : ℝ)))) := by
  refine tendsto_probabilityMap_of_absorptionLevel_change acceptanceDescentLaw
    (P := acceptanceDescent) (K := 1) (M := 2) (by decide) (start := id)
    (X := fun _ => id) (fun _ => measurable_id)
    (sample := fun n t _ => ⌊(n : ℝ) * t⌋₊)
    (YK := acceptanceDescentPath 1) (YM := acceptanceDescentPath 2)
    (a := fun n => (n : ℝ))
    (hlaw := fun n => by rw [Measure.map_id]; exact (descent_law n).symm)
    (measurable_acceptanceDescentPath 1) (measurable_acceptanceDescentPath 2)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) tendsto_natCast_atTop_atTop ?_
    acceptance_descent_two
  intro j _ _
  rw [descent_law]
  apply ae_dirac_of
  change extendedAbsorptionTime coord 1 (fun k => j - k) ≠ ⊤
  rw [descent_time]
  exact ENNReal.natCast_ne_top _

/-! ## Continuous post-cap remainder on the descent coupling -/

private noncomputable def descentClockLaw : ProbabilityMeasure Unit := diracProba ()

private noncomputable def descentCoupling (n : ℕ) : ProbabilityMeasure ((ℕ → ℕ) × Unit) :=
  ⟨(canonicalChainMeasure acceptanceDescent n).prod descentClockLaw, inferInstance⟩

private theorem descentCoupling_dirac (n : ℕ) :
    (descentCoupling n : Measure ((ℕ → ℕ) × Unit)) = Measure.dirac (fun k => n - k, ()) := by
  change (canonicalChainMeasure acceptanceDescent n).prod (Measure.dirac ()) = _
  rw [descent_law, Measure.dirac_prod_dirac]

private noncomputable def descentAlpha (n : ℕ) (p : (ℕ → ℕ) × Unit) : ℝ :=
  (min (extendedAbsorptionTime coord 1 p.1) (n : ℝ≥0∞)).toReal / n

private noncomputable def descentCap (n : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × Unit) : ℝ :=
  min (descentAlpha n p) T

private noncomputable def descentSigma (n : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × Unit) : ℕ :=
  ⌊(n : ℝ) * descentCap n T p⌋₊

private theorem descent_cap_nonneg (n : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × Unit) :
    0 ≤ descentCap n T p :=
  le_min (div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) T.2

private theorem descentSigma_eq (n : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × Unit) :
    (descentSigma n T p : WithTop ℕ) =
      min (min (hittingAfter coord (Iic 1) 0 p.1) n) (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℕ) := by
  by_cases hn : n = 0
  · subst n
    simp [descentSigma]
  have hne : min (hittingAfter coord (Iic 1) 0 p.1) (n : WithTop ℕ) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
  let τ : ℕ∞ := hittingAfter coord (Iic 1) 0 p.1
  have hcast : min (extendedAbsorptionTime coord 1 p.1) (n : ℝ≥0∞) = (k : ℝ≥0∞) := by
    calc
      _ = min (ENat.toENNReal τ) (ENat.toENNReal (n : ℕ∞)) :=
        congrArg (min (ENat.toENNReal τ)) (ENat.toENNReal_coe n).symm
      _ = ENat.toENNReal (min τ (n : ℕ∞)) := (ENat.toENNReal_min τ n).symm
      _ = _ := (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [descentSigma, descentCap, descentAlpha, hcast, ENNReal.toReal_natCast, ← hk]
  have hm : (n : ℝ) * min ((k : ℝ) / n) (T : ℝ) = min (k : ℝ) ((n : ℝ) * T) := by
    rw [mul_min_of_nonneg _ _ hn₀.le, mul_div_cancel₀ _ hn₀.ne']
  rw [hm]
  have hf : ⌊min (k : ℝ) ((n : ℝ) * T)⌋₊ =
      min ⌊(k : ℝ)⌋₊ ⌊(n : ℝ) * T⌋₊ :=
    (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_le_floor h).map_min
  rw [hf, Nat.floor_natCast]
  exact WithTop.coe_min _ _

private theorem acceptance_descent_half_cap :
    dist (descentAlpha 12 (fun k => 12 - k, ()))
      (descentCap 12 (1 / 2) (fun k => 12 - k, ())) = 5 / 12 := by
  have ha : descentAlpha 12 (fun k => 12 - k, ()) = 11 / 12 := by
    rw [descentAlpha, descent_time]
    norm_num
  rw [descentCap, ha, Real.dist_eq]
  norm_num [NNReal.coe_div]

private theorem acceptance_descent_cap_remainder :
    ∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (descentCoupling n : Measure ((ℕ → ℕ) × Unit)).real
        {p | ε < dist (descentAlpha n p) (descentCap n T p)} < ε := by
  obtain ⟨C₂, hC₂, hm⟩ := descent_moment
  refine eventually_measureReal_dist_absorptionTime_cap_lt
    (P := acceptanceDescent) (M := 1) (a := fun n => (n : ℝ))
    (start := id) (β := 1 / 2) (δ := 1 / 2) (C₂ := C₂)
    (N := fun n _ t => (⌊(n : ℝ) * t⌋₊ : ℝ)) (σ := descentSigma)
    descentCoupling (fun _ => descentClockLaw) (fun _ => rfl) (by norm_num) hC₂
    (fun i _ => hm i) regularlyVaryingSeq_natCast
    (fun _ _ h => Nat.cast_le.mpr h) (fun n hn => by exact_mod_cast Nat.succ_le_iff.mp hn)
    (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n _ u v huv
    exact Nat.cast_le.mpr (Nat.floor_le_floor (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg n)))
  · intro R ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with n hn he
    refine (diracReal_zero ?_).symm
    rintro ⟨t, ht, hbad⟩
    have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht.1
    rw [natCast_floor_eq_intCast_floor hnt] at hbad
    exact (hbad.trans_le (floor_clock_error (by exact_mod_cast Nat.succ_le_iff.mp hn))).not_gt he
  · intro n
    rw [descentCoupling_dirac]
    apply ae_dirac_of
    change extendedAbsorptionTime coord 1 (fun k => n - k) =
      ENNReal.ofReal (⌊(n : ℝ) * descentAlpha n (fun k => n - k, ())⌋₊ : ℝ)
    by_cases hn : n = 0
    · subst n
      simp
    have hle : ((n - 1 : ℕ) : ℝ≥0∞) ≤ n := by exact_mod_cast Nat.sub_le n 1
    simp only [descentAlpha, descent_time, min_eq_left hle, ENNReal.toReal_natCast]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hn), Nat.floor_natCast, ENNReal.ofReal_natCast]
  · exact descent_cap_nonneg
  · exact fun _ _ _ => min_le_left _ _
  · exact fun _ _ _ => rfl
  · intro n T
    exact ((measurable_const.mul
      ((((measurable_extendedAbsorptionTime _ measurable_pi_apply 1).comp
        measurable_fst).min measurable_const).ennreal_toReal.div_const _ |>.min
          measurable_const))).nat_floor
  · intro n T w
    simp only [descentSigma_eq]
    exact ((descent_stop 1).min (isStoppingTime_const _ n)).min (isStoppingTime_const _ _)
  · intro T ε hε
    refine ⟨T, Eventually.of_forall fun n => ?_⟩
    have he : {p | (T : ℝ) < descentCap n T p} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun p (hp : (T : ℝ) < descentCap n T p) =>
        (min_le_right (descentAlpha n p) (T : ℝ)).not_gt hp
    rwa [he, measureReal_empty]
  · intro η hη
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with T hT
    apply Eventually.of_forall
    intro n
    rw [descentCoupling_dirac, diracReal_zero]
    · exact hη
    · rintro ⟨hbad, _⟩
      rw [descent_time] at hbad
      have hfloor : n ≤ ⌊(n : ℝ) * (T : ℝ)⌋₊ :=
        Nat.le_floor (by
          have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hT' (Nat.cast_nonneg n))
      have hσ := descentSigma_eq n T (fun k => n - k, ())
      rw [descent_hit] at hσ
      have hle : ((n - 1 : ℕ) : WithTop ℕ) ≤ (n : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.sub_le n 1)
      have hle' : ((n - 1 : ℕ) : WithTop ℕ) ≤ (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℕ) :=
        WithTop.coe_le_coe.mpr ((Nat.sub_le n 1).trans hfloor)
      have he : (descentSigma n T (fun k => n - k, ()) : WithTop ℕ) =
          ((n - 1 : ℕ) : WithTop ℕ) :=
        (hσ.trans (congrArg (fun k : WithTop ℕ => min k (⌊(n : ℝ) * (T : ℝ)⌋₊ : ℕ))
          (min_eq_left hle))).trans (min_eq_left hle')
      have he' : descentSigma n T (fun k => n - k, ()) = n - 1 :=
        WithTop.coe_injective he
      exact lt_irrefl _ ((congrArg (fun k : ℕ => (k : ℝ≥0∞)) he'.symm).trans_lt hbad)

end BGW.Probability.TimeChange
