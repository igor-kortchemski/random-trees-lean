/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Probability.TimeChange.CappedLifetimeConvergence
public import BGW.Probability.TimeChange.FosterLifetime
public import BGW.Probability.TimeChange.AbsorptionTimeConvergence
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BGW.Analysis.RegularVariation.Consequences
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.AbsorbedConvergenceAux
import all BGW.Probability.TimeChange.LampertiAssemblyAuxArrivals
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapIdentification
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapLaw
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCapped
import all BGW.Probability.TimeChange.LampertiAssemblyAuxClockBounds
import all BGW.Probability.TimeChange.LampertiAssemblyAuxCompletion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxConstructor
import all BGW.Probability.TimeChange.LampertiAssemblyAuxExcursion
import all BGW.Probability.TimeChange.LampertiAssemblyAuxExtended
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral
import all BGW.Probability.TimeChange.LampertiAssemblyAuxMatching
import all BGW.Probability.TimeChange.LampertiAssemblyAuxMoments
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRates
import all BGW.Probability.TimeChange.LampertiAssemblyAuxProductBounds
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRecurrence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRemainders
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRestart
import all BGW.Probability.TimeChange.LampertiAssemblyAuxSampleComparison
import all BGW.Probability.TimeChange.LampertiAssemblyAuxSampler
import all BGW.Probability.TimeChange.LampertiAssemblyAuxWeak
import all BGW.Probability.TimeChange.StoppedClockConvergence
/-!
# Lamperti coupling and absorbed assembly
One canonical chain has an independent unit Poisson clock. The conditional assembly compares the
samplers and identifies absorption. Rates use `/0 = 0`; the extended count uses finite-cap suprema.
-/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace BGW.Probability.TimeChange
open BGW.Skorokhod BGW.Analysis.RegularVariation
/-- A càdlàg natural-valued counting path with independent stationary unit-rate Poisson
increments. -/
def IsUnitPoissonClock {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (N : Ω → ℝ → ℝ) : Prop :=
  Measurable (fun p : Ω × ℝ => N p.1 p.2) ∧ (∀ ω, IsCadlag (N ω)) ∧ (∀ ω, Monotone (N ω)) ∧
    (∀ ω t, t ≤ 0 → N ω t = 0) ∧ (∀ ω t, ∃ k : ℕ, N ω t = k) ∧
    HasIndepIncrements (fun t ω => N ω t) ν ∧
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      ν.map (fun ω => N ω t - N ω s) = Po(ℝ, (t - s).toNNReal)
private theorem isProbabilityMeasure_of_isUnitPoissonClock
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {N : Ω → ℝ → ℝ}
    (hN : IsUnitPoissonClock ν N) : IsProbabilityMeasure ν := by
  have hm : Measurable (fun ω => N ω 0 - N ω 0) := by
    have hm₀ : Measurable (fun ω => N ω 0) :=
      hN.1.comp (measurable_id.prodMk measurable_const)
    exact hm₀.sub hm₀
  have hlaw := hN.2.2.2.2.2.2 (s := 0) (t := 0) le_rfl le_rfl
  have : IsProbabilityMeasure (ν.map (fun ω => N ω 0 - N ω 0)) := by rw [hlaw]; infer_instance
  exact Measure.isProbabilityMeasure_of_map hm.aemeasurable
private theorem isUnitPoissonClock_expCount :
    IsUnitPoissonClock Lamperti.iidExp
      (fun z t => (Lamperti.expCount z t : ℝ)) := by
  refine ⟨?_, Lamperti.isCadlag_expCount, ?_, ?_, ?_,
    Lamperti.expCount_hasIndepIncrements, ?_⟩
  · exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp Lamperti.measurable_expCount
  · exact fun z => Nat.mono_cast.comp (Lamperti.monotone_expCount z)
  · intro z t ht
    change (Lamperti.expCount z t : ℝ) = 0; rw [Lamperti.expCount_nonpos z ht, Nat.cast_zero]
  · exact fun z t => ⟨Lamperti.expCount z t, rfl⟩
  · exact fun hs hst => Lamperti.map_expCount_increment hs hst
private theorem isUnitPoissonClock_comp {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : MeasurePreserving f μ ν)
    {N : Ω' → ℝ → ℝ} (hN : IsUnitPoissonClock ν N) : IsUnitPoissonClock μ (N ∘ f) := by
  have hm (t : ℝ) : Measurable (fun ω => N ω t) :=
    hN.1.comp (measurable_id.prodMk measurable_const)
  refine ⟨hN.1.comp ((hf.measurable.comp measurable_fst).prodMk measurable_snd),
    fun ω => hN.2.1 (f ω), fun ω => hN.2.2.1 (f ω), fun ω => hN.2.2.2.1 (f ω),
    fun ω => hN.2.2.2.2.1 (f ω), ?_, ?_⟩
  · intro l t ht
    exact Lamperti.iIndepFun_comp_of_preserving hf
      (fun i : Fin l => (hm (t i.succ)).sub (hm (t i.castSucc))) (hN.2.2.2.2.2.1 l t ht)
  · intro s t hs hst
    exact (Lamperti.map_comp_of_preserving hf ((hm t).sub (hm s))).trans
      (hN.2.2.2.2.2.2 hs hst)
/-- There is a probability space carrying a genuine unit-rate Poisson counting process,
constructed from independent exponential arrival times. -/
theorem exists_unitPoissonClock :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω)
      (N : Ω → ℝ → ℝ), IsUnitPoissonClock (ν : Measure Ω) N :=
  ⟨ℕ → ℝ, inferInstance, ⟨Lamperti.iidExp,
    Lamperti.iidExp_isProbabilityMeasure⟩, _, isUnitPoissonClock_expCount⟩
/-- Chebyshev's centered second-moment bound for a unit Poisson clock, with exact mean and
variance `t`. -/
theorem measureReal_poissonClock_centered_deviation_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock ν N)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    ν.real {ω | ε < |N ω t - t|} ≤ t / ε ^ 2 := by
  have hNmeas : Measurable (fun ω => N ω t) :=
    hN.1.comp (measurable_id.prodMk measurable_const)
  have hlaw : ν.map (fun ω => N ω t) = Po(ℝ, t.toNNReal) := by
    simpa only [hN.2.2.2.1 _ 0 le_rfl, sub_zero] using hN.2.2.2.2.2.2 le_rfl ht
  have hset : MeasurableSet {x : ℝ | ε < |x - t|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hmap := Measure.map_apply (μ := ν) hNmeas hset; rw [hlaw] at hmap
  change (ν ((fun ω => N ω t) ⁻¹' {x : ℝ | ε < |x - t|})).toReal ≤ _
  rw [← hmap]
  simpa only [measureReal_def, Real.coe_toNNReal _ ht] using
    Lamperti.poisson_centered_deviation_le t.toNNReal hε
private theorem ae_clock_has_every_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ t ≥ 0, N ω t = k := by
  have := isProbabilityMeasure_of_isUnitPoissonClock hN
  have hlarge (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      μ.real {ω | 2 ≤ N ω t - N ω s} ≤ (t - s) ^ 2 := by
    have hm : Measurable (fun ω => N ω t - N ω s) :=
      (hN.1.comp (measurable_id.prodMk measurable_const)).sub
        (hN.1.comp (measurable_id.prodMk measurable_const))
    have hmap := Measure.map_apply (μ := μ) hm (measurableSet_Ici (a := (2 : ℝ)))
    rw [hN.2.2.2.2.2.2 hs hst] at hmap
    change (μ ((fun ω => N ω t - N ω s) ⁻¹' Ici 2)).toReal ≤ _
    rw [← hmap]
    simpa only [measureReal_def, Real.coe_toNNReal _ (sub_nonneg.mpr hst)] using
      Lamperti.poisson_large_increment_le (t - s).toNNReal
  exact Lamperti.ae_clock_hits_every_count μ
    (fun ω => hN.2.2.2.1 ω 0 le_rfl) hN.2.2.2.2.1 hlarge
    (fun _ _ ht hε => measureReal_poissonClock_centered_deviation_le μ hN ht hε)
/-- Compact-uniform concentration in outer probability for scaled unit Poisson clocks. -/
theorem tendsto_measureReal_poissonClock_uniform_sub
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : (n : ℕ) → ProbabilityMeasure (Ω n)) {N : (n : ℕ) → Ω n → ℝ → ℝ}
    (hN : ∀ n, IsUnitPoissonClock (ν n : Measure (Ω n)) (N n))
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (ν n : Measure (Ω n)).real
      {ω | ∃ t ∈ Icc 0 R, ε < |N n ω (a n * t) / a n - t|}) atTop (𝓝 0) :=
  Lamperti.tendsto_measureReal_clock_uniform_sub ν
    (fun n => (hN n).2.2.1)
    (fun n => measureReal_poissonClock_centered_deviation_le _ (hN n)) ha R ε hε
/-- The state-dependent rate absorbed at `M`, with no rescaling of its input sequence. -/
def stoppedLampertiRate (a : ℕ → ℝ) (M j : ℕ) : ℝ := if M < j then a j else 0
/-- States at or below the absorbing level have zero stopped rate. -/
@[simp] theorem stoppedLampertiRate_of_le {a : ℕ → ℝ} {M j : ℕ} (h : j ≤ M) :
    stoppedLampertiRate a M j = 0 := by simp [stoppedLampertiRate, not_lt_of_ge h]
/-- States strictly above the absorbing level retain their original rate. -/
@[simp] theorem stoppedLampertiRate_of_lt {a : ℕ → ℝ} {M j : ℕ} (h : M < j) :
    stoppedLampertiRate a M j = a j := by simp [stoppedLampertiRate, h]
/-- The raw-cap integral of the stopped Lamperti rate, divided by the original `a n`. -/
noncomputable def lampertiCappedIntegral (a : ℕ → ℝ) (M n : ℕ) (L : DLoc) (T : ℝ≥0) : ℝ :=
  ∫ s in Ioc 0 (T : ℝ),
    stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ / a n
/-- Evaluation of a real counting clock at an extended time, by finite-cap approximation. -/
noncomputable def extendedPoissonCount (N : ℝ → ℝ) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (N (min t (k : ℝ≥0∞)).toReal)
private theorem extendedPoissonCount_eq_of_monotone {N : ℝ → ℝ} (hN : Monotone N)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    extendedPoissonCount N t = ENNReal.ofReal (N t.toReal) :=
  Lamperti.extended_ofReal_min_eq hN ht
private theorem extendedPoissonCount_monotone {N : ℝ → ℝ} (hN : Monotone N) :
    Monotone (extendedPoissonCount N) := Lamperti.extended_ofReal_min_monotone hN
/-- A product coupling of the canonical chain started at `n` and an independent unit Poisson
clock. -/
structure LampertiCoupling (Ω : Type*) [MeasurableSpace Ω]
    (P : Kernel ℕ ℕ) [IsMarkovKernel P] (a : ℕ → ℝ) (n : ℕ) where
  /-- Joint probability measure on the common sample space. -/
  law : ProbabilityMeasure Ω
  /-- Canonical discrete chain started at `n`. -/
  chain : Ω → ℕ → ℕ
  /-- Unit-rate Poisson count, independent of the chain. -/
  clock : Ω → ℝ → ℝ
  /-- Raw Lamperti log path at each absorbing level. -/
  logPath : ℕ → Ω → DLoc
  /-- Rescaled stopped chain sampled at the Poisson count. -/
  poissonPath : ℕ → (H : ℝ) → Ω → D H ℝ
  /-- Rescaled stopped chain sampled at the floor clock. -/
  floorPath : ℕ → (H : ℝ) → Ω → D H ℝ
  chain_law : (law : Measure Ω).map chain = canonicalChainMeasure P n
  independent_clock : IndepFun chain clock (law : Measure Ω)
  clock_poisson : IsUnitPoissonClock (law : Measure Ω) clock
  measurable_chain : Measurable chain
  measurable_logPath : ∀ M, Measurable (logPath M)
  measurable_poissonPath : ∀ M H, Measurable (poissonPath M H)
  measurable_floorPath : ∀ M H, Measurable (floorPath M H)
  poissonPath_eval : ∀ M H ω t, poissonPath M H ω t =
    stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
      ⌊clock ω (a n * t.1)⌋₊ (chain ω)
  floorPath_eval : ∀ M H ω t, floorPath M H ω t =
    stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
      ⌊a n * t.1⌋₊ (chain ω)
  /-- At `M = 0`, the stopped cemetery state is encoded by `1 / 2`, whose floor is zero. -/
  logPath_eval : ∀ M ω (u : ℝ≥0), 1 ≤ n →
      let j := stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ))
        (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
        ⌊clock ω (a n * lampertiCappedIntegral a M n (logPath M ω) u)⌋₊ (chain ω)
      (n : ℝ) * Real.exp ((logPath M ω).1 u) =
        if M = 0 ∧ j = 0 then 1 / 2 else max 1 j
/-- The time-one marginal of the canonical chain is its one-step kernel. -/
theorem map_one_canonicalChainMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ) :
    (canonicalChainMeasure P i).map (fun x => x 1) = P i := by
  rw [BGW.Probability.TimeChange.canonicalChainMeasure_eq_traj,
    ← Kernel.map_apply _ (measurable_pi_apply 1), Kernel.map_traj_succ_self]; rfl
namespace LampertiCoupling
/-- Sample the common stopped chain with the Poisson clock capped at the physical time
corresponding to the raw cap `T`.  For `H < 0`, the empty time domain gives the unique path.
After the capped physical time, the path is constant. -/
noncomputable def cappedPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (T : ℝ≥0) (H : ℝ) (ω : Ω) : D H ℝ where
  toFun t :=
    stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
      ⌊C.clock ω (a n * min t.1 (lampertiCappedIntegral a M n (C.logPath M ω) T))⌋₊
      (C.chain ω)
  isCadlag' := by
    let cap := lampertiCappedIntegral a M n (C.logPath M ω) T
    let sample (u : ℝ) :=
      stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
        (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
        ⌊C.clock ω (a n * u)⌋₊ (C.chain ω)
    change IsCadlag (fun t : Icc (0 : ℝ) H => sample (min t.1 cap))
    by_cases hcap : 0 ≤ cap
    · convert BGW.Skorokhod.isCadlag (BGW.Skorokhod.stop cap (C.poissonPath M H ω)) using 1
      funext t
      change sample (min t.1 cap) =
        C.poissonPath M H ω ⟨max 0 (min t.1 cap), le_max_left _ _,
          max_le (t.2.1.trans t.2.2) ((min_le_left _ _).trans t.2.2)⟩
      rw [C.poissonPath_eval]
      simp only [sample, max_eq_right (le_min t.2.1 hcap)]
    · have heq : (fun t : Icc (0 : ℝ) H => sample (min t.1 cap)) = fun _ => sample cap := by
        funext t
        rw [min_eq_right ((le_of_not_ge hcap).trans t.2.1)]
      rw [heq]
      exact ⟨fun _ => tendsto_const_nhds, fun _ => ⟨_, tendsto_const_nhds⟩⟩
/-- Evaluation of the capped common-chain sampler. -/
theorem cappedPath_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (T : ℝ≥0) (H : ℝ) (ω : Ω)
    (t : Icc (0 : ℝ) H) : C.cappedPath M T H ω t =
    stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0)
      ⌊C.clock ω (a n * min t.1 (lampertiCappedIntegral a M n (C.logPath M ω) T))⌋₊
      (C.chain ω) := rfl
/-- The capped path is measurable as a map from the common sample space. -/
theorem measurable_cappedPath {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (T : ℝ≥0) (H : ℝ) :
    Measurable (C.cappedPath M T H) := by
  apply AbsorbedConvergenceAux.measurable_path_of_eval
  intro t
  simp only [cappedPath_eval]
  have hcap : Measurable (fun ω => lampertiCappedIntegral a M n (C.logPath M ω) T) :=
    ((Lamperti.measurable_floor_exp_eval (C.measurable_logPath M) n
      (fun j => stoppedLampertiRate a M j / a n)).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioc 0 (T : ℝ)))).measurable
  exact (measurable_of_countable (fun j : ℕ => (j : ℝ) / n)).comp
    (Lamperti.measurable_stoppedState M C.measurable_chain
      (Nat.measurable_floor.comp (C.clock_poisson.1.comp
        (measurable_id.prodMk (measurable_const.mul (measurable_const.min hcap))))))
/-- Joint sample/time measurability of the unit clock, projected from `clock_poisson`. -/
theorem measurable_clock {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) : Measurable (fun p : Ω × ℝ => C.clock p.1 p.2) :=
  C.clock_poisson.1
/-- First physical entrance into `Iic M`, including entrance zero at an initially absorbed
start.  If entrance never occurs, the infimum of the empty set is `⊤`. -/
noncomputable def absorptionIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ k : ℕ,
    (k : ℝ≥0∞) ≤ extendedPoissonCount (fun u => C.clock ω (a n * u)) t ∧
      C.chain ω k ∈ Iic M}
private theorem scaledClock_monotoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω) :
    MonotoneOn (fun t => C.clock ω (a n * t)) (Ici 0) := by
  intro u hu v hv huv
  change C.clock ω (a n * u) ≤ C.clock ω (a n * v)
  by_cases han : 0 ≤ a n
  · exact C.clock_poisson.2.2.1 ω (mul_le_mul_of_nonneg_left huv han)
  · rw [C.clock_poisson.2.2.2.1 _ _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge han) hu),
      C.clock_poisson.2.2.2.1 _ _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge han) hv)]
private theorem scaledClock_extended_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω) {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    extendedPoissonCount (fun u => C.clock ω (a n * u)) t =
      ENNReal.ofReal (C.clock ω (a n * t.toReal)) := by
  by_cases han : 0 ≤ a n
  · exact extendedPoissonCount_eq_of_monotone (fun u v huv =>
      C.clock_poisson.2.2.1 ω (mul_le_mul_of_nonneg_left huv han)) ht
  · unfold extendedPoissonCount
    simp only [C.clock_poisson.2.2.2.1 ω _
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge han) ENNReal.toReal_nonneg),
      ENNReal.ofReal_zero, iSup_const]
/-- Measurability of the first physical entrance time. -/
theorem measurable_absorptionIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) : Measurable (C.absorptionIntegral M) := by
  apply Lamperti.measurable_first_entrance C.measurable_chain
    (F := fun ω t => C.clock ω (a n * t)) ?_ (scaledClock_monotoneOn C)
    (fun ω {_} h => scaledClock_extended_eq C ω h) M
  intro t
  exact C.measurable_clock.comp (measurable_id.prodMk measurable_const)
private theorem cappedIntegral_rate_clock {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω) (hn : 1 ≤ n) (u : ℝ≥0) :
    let t := lampertiCappedIntegral a M n (C.logPath M ω) u
    let j := Lamperti.stoppedState M ⌊C.clock ω (a n * t)⌋₊ (C.chain ω)
    stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp ((C.logPath M ω).1 u)⌋₊ =
      stoppedLampertiRate a M j := by
  intro t j
  have heq := C.logPath_eval M ω u hn
  change (n : ℝ) * Real.exp ((C.logPath M ω).1 u) =
    (if M = 0 ∧ (j : ℝ) = 0 then 1 / 2 else max 1 (j : ℝ)) at heq
  rw [heq]
  exact Lamperti.encode_floor_rate (fun _ h => stoppedLampertiRate_of_le h) j
/-- With positive norming and positive live rates, first physical entrance is the supremum of
the natural-cap integrals. -/
theorem absorptionIntegral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω)
    (hn : 1 ≤ n) (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j) :
    C.absorptionIntegral M ω =
      ⨆ k : ℕ, ENNReal.ofReal (lampertiCappedIntegral a M n (C.logPath M ω) k) := by
  let F (t : ℝ) := C.clock ω (a n * t)
  have hF : Monotone F := fun _ _ h => C.clock_poisson.2.2.1 ω
    (mul_le_mul_of_nonneg_left h han.le)
  symm
  refine Lamperti.iSup_cappedRate_eq_entrance M n (C.logPath M ω)
    (b := fun j => stoppedLampertiRate a M j / a n) (F := F) (C.chain ω) hF
    (fun t => C.clock_poisson.2.2.2.2.1 ω (a n * t)) (extendedPoissonCount_monotone hF)
    (fun hf => extendedPoissonCount_eq_of_monotone hF hf) ?_
    (fun h => by rw [stoppedLampertiRate_of_le h, zero_div])
    (fun j hj => by rw [stoppedLampertiRate_of_lt hj]; exact div_pos (ha j hj) han)
    (fun _ => rfl) (fun u => congrArg (fun b : ℝ => b / a n)
      (C.cappedIntegral_rate_clock M ω hn u))
  intro j
  unfold stoppedLampertiRate
  split_ifs with hj
  · exact div_nonneg (ha _ hj).le han.le
  · exact div_nonneg le_rfl han.le
/-- Almost surely, the chain's extended absorption count is the Poisson clock evaluated at
first entrance. -/
theorem absorption_count {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (han : M < n → 0 < a n) :
    ∀ᵐ ω ∂(C.law : Measure Ω),
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M (C.chain ω) =
        extendedPoissonCount (fun t => C.clock ω (a n * t)) (C.absorptionIntegral M ω) := by
  let μ := (C.law : Measure Ω)
  let F (ω : Ω) (t : ℝ) := C.clock ω (a n * t)
  by_cases hMn : M < n
  · have han' := han hMn
    have hpaths := ae_clock_has_every_count C.clock_poisson
    filter_upwards [hpaths] with ω hω
    have hFm : Monotone (F ω) :=
      fun _ _ h => C.clock_poisson.2.2.1 ω (mul_le_mul_of_nonneg_left h han'.le)
    obtain ⟨A, hA₀, hA, hAc, hlevel⟩ := Lamperti.scaled_clock_arrivalTimes
      han' (C.clock_poisson.2.2.2.1 ω 0 le_rfl) (C.clock_poisson.2.2.1 ω)
      (C.clock_poisson.2.1 ω).1 hω
    exact Lamperti.count_eq_at_entrance (extendedPoissonCount_monotone hFm)
      (fun hf => extendedPoissonCount_eq_of_monotone hFm hf) hA₀ hA.monotone hAc
      (fun t => C.clock_poisson.2.2.2.2.1 ω (a n * t)) hlevel (C.chain ω) M
  · have hstart : ∀ᵐ ω ∂μ, C.chain ω 0 = n := by
      change ∀ᵐ ω ∂μ, C.chain ω 0 ∈ ({n} : Set ℕ)
      rw [← ae_map_iff C.measurable_chain.aemeasurable
        (measurable_pi_apply 0 (measurableSet_singleton n)), C.chain_law]
      exact ae_apply_zero_canonicalChainMeasure P n
    filter_upwards [hstart] with ω hω
    have hm : C.chain ω 0 ∈ Iic M := by simpa only [mem_Iic, hω] using le_of_not_gt hMn
    have habs : C.absorptionIntegral M ω = 0 := by
      apply le_antisymm _ bot_le
      exact sInf_le ⟨0, by simp, hm⟩
    rw [extendedAbsorptionTime_eq_zero_of_mem hm, habs,
      scaledClock_extended_eq C ω (by simp)]
    simp [C.clock_poisson.2.2.2.1 ω 0 le_rfl]
end LampertiCoupling
/-- Rates positive from index one and almost-sure orbitwise nonexplosion give the coupling on
a product of the canonical chain and independent exponential arrivals. -/
theorem exists_lampertiCoupling {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    (ha : ∀ j, 1 ≤ j → 0 < a j)
    (hnonexplosive : ∀ M i, ∀ᵐ x ∂canonicalChainMeasure P i,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x = ⊤ →
        ¬ Summable (fun k => (a (x k))⁻¹)) (n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω), Nonempty (LampertiCoupling Ω P a n) := by
  classical
  let μ := canonicalChainMeasure P n
  let ν := Lamperti.iidExp
  have : IsProbabilityMeasure ν := Lamperti.iidExp_isProbabilityMeasure
  let r := Lamperti.regularPair a n
  have hr : MeasurePreserving r (μ.prod ν) (μ.prod ν) :=
    ⟨Lamperti.measurable_regularPair a n,
      Lamperti.map_regularPair ha n (fun M => hnonexplosive M n)⟩
  let N (z : ℕ → ℝ) (t : ℝ) : ℝ := Lamperti.expCount z t
  have hs := (measurePreserving_snd (μ := μ) (ν := ν)).comp hr
  have hf := (measurePreserving_fst (μ := μ) (ν := ν)).comp hr
  let clock := N ∘ Prod.snd ∘ r
  have hind := Lamperti.indepFun_count_of_preserving hr
  have hclock : IsUnitPoissonClock (μ.prod ν) clock :=
    isUnitPoissonClock_comp hs isUnitPoissonClock_expCount
  let law : ProbabilityMeasure Lamperti.Carrier := ⟨μ.prod ν, inferInstance⟩
  refine ⟨Lamperti.Carrier, inferInstance,
    ⟨{ law := law
       chain := Prod.fst ∘ r
       clock := clock
       logPath := fun M ω => Lamperti.sampledLogPath ha M n (r ω)
        (Lamperti.regularPair_good ha n ω)
       poissonPath := fun M H => Lamperti.sampledPoissonPath a M n H ∘ r
       floorPath := fun M H => Lamperti.sampledFloorPath a M n H ∘ r
       chain_law := hf.map_eq
       independent_clock := hind
       clock_poisson := hclock
       measurable_chain := hf.measurable
       measurable_logPath := fun M => Lamperti.measurable_sampledLogPath ha M n
       measurable_poissonPath := fun M H =>
         (Lamperti.measurable_sampledPoissonPath a M n H).comp hr.measurable
       measurable_floorPath := fun M H =>
         (Lamperti.measurable_sampledFloorPath a M n H).comp hr.measurable
       poissonPath_eval := ?_
       floorPath_eval := by intros; rfl
       logPath_eval := ?_ }⟩⟩
  · intro M H ω t
    change (Lamperti.stoppedState M
      (Lamperti.expCount (r ω).2 (a n * t.1)) (r ω).1 : ℝ) / n = _
    simp only [clock, Function.comp_def, N, Nat.floor_natCast]
    rfl
  · intro M ω u hn
    dsimp only [clock, Function.comp_def, N]
    simp only [Nat.floor_natCast]
    simpa only [lampertiCappedIntegral, stoppedLampertiRate, stoppedProcess, Nat.cast_eq_zero]
      using Lamperti.sampledLogPath_link ha M hn (r ω)
        (Lamperti.regularPair_good ha n ω) u
/-- The capped Lamperti integral vanishes at raw cap zero. -/
@[simp] theorem lampertiCappedIntegral_zero (a : ℕ → ℝ) (M n : ℕ) (L : DLoc) :
    lampertiCappedIntegral a M n L 0 = 0 := by simp [lampertiCappedIntegral]
private theorem stoppedLampertiRate_monotone {a : ℕ → ℝ} (M : ℕ)
    (hmono : Monotone a) (hpos : ∀ n, 1 ≤ n → 0 < a n) :
    Monotone (stoppedLampertiRate a M) :=
  Lamperti.monotone_stopped_rate M hmono hpos
private theorem measurable_lampertiCappedIntegral {Ω : Type*} [MeasurableSpace Ω]
    {a : ℕ → ℝ} {M n : ℕ} {L : Ω → DLoc} (hL : Measurable L) (T : ℝ≥0) :
    Measurable (fun ω => lampertiCappedIntegral a M n (L ω) T) :=
  ((Lamperti.measurable_floor_exp_eval hL n
    (fun j => stoppedLampertiRate a M j / a n)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc 0 (T : ℝ)))).measurable
/-- Regular variation transports uniform convergence of real log-paths to compact-uniform
convergence of the normalized stopped rate. -/
theorem tendstoUniformlyOn_stoppedLampertiRate
    {a : ℕ → ℝ} {γ : ℝ} (M : ℕ) (hrv : RegularlyVaryingSeq γ a)
    (hmono : Monotone a) (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    {x : ℕ → ℝ≥0 → ℝ} {x₀ : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hbdd : BddAbove (x₀ '' Icc 0 T))
    (hx : TendstoUniformlyOn x x₀ atTop (Icc 0 T)) :
    TendstoUniformlyOn
      (fun (n : ℕ) (s : ℝ≥0) =>
        stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp (x n s)⌋₊ / a n)
      (fun (s : ℝ≥0) => Real.exp (γ * x₀ s)) atTop (Icc 0 T) :=
  Lamperti.tendstoUniformlyOn_scaled_rate hrv hpos hγ
    (stoppedLampertiRate_monotone M hmono hpos) (by simp)
    (fun _ h => stoppedLampertiRate_of_lt h) hbdd hx
/-- Existing distance between the two stopped lattice step paths sampled by the Poisson and
floor clocks. -/
noncomputable abbrev poissonFloorJ1Dist {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {n : ℕ} (C : LampertiCoupling Ω P a n)
    (M : ℕ) (H : ℝ) (ω : Ω) : ℝ :=
  dist (C.poissonPath M H ω) (C.floorPath M H ω)
private noncomputable abbrev latticeValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  (Lamperti.stoppedState M k (C.chain ω) : ℝ) / n
private noncomputable abbrev poissonValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  latticeValue C M ω ⌊C.clock ω (a n * t)⌋₊
private theorem poissonValue_clock_link {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω) (hn : 1 ≤ n) (u : ℝ≥0) :
    let c := lampertiCappedIntegral a M n (C.logPath M ω) u
    let z := Real.exp ((C.logPath M ω).1 u)
    0 ≤ poissonValue C M ω c ∧ poissonValue C M ω c ≤ z ∧
      dist (poissonValue C M ω c) z ≤ 1 / (n : ℝ) := by
  intro c z
  exact Lamperti.div_le_encoded_and_dist_le
    (by exact_mod_cast hn) (C.logPath_eval M ω u hn)
private theorem lampertiCappedIntegral_continuous_monotone {a : ℕ → ℝ} {M n : ℕ}
    (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j) (L : DLoc) :
    Continuous (lampertiCappedIntegral a M n L) ∧ Monotone (lampertiCappedIntegral a M n L) :=
  Lamperti.continuous_monotone_stopped_integral han ha L
private theorem poissonValue_cap_error {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) (M : ℕ) (ω : Ω)
    (hn : 1 ≤ n) (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j)
    (T : ℝ≥0) {η : ℝ} (hM : (M : ℝ) / n ≤ η)
    (hpost : ∀ u ≥ T, Real.exp ((C.logPath M ω).1 u) ≤ η)
    {A : ℕ → ℝ}
    (hlevel : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ C.clock ω (a n * t) ↔ A k ≤ t))
    (t : ℝ) (ht : 0 ≤ t) :
    dist (poissonValue C M ω t)
      (poissonValue C M ω (min t (lampertiCappedIntegral a M n (C.logPath M ω) T))) ≤ η := by
  obtain ⟨hc, hm⟩ := lampertiCappedIntegral_continuous_monotone han ha (C.logPath M ω)
  refine Lamperti.dist_clip_le hc hm (v := poissonValue C M ω) (T := T)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((Real.exp_nonneg _).trans (hpost T le_rfl))
    (fun u hu => (poissonValue_clock_link C M ω hn u).2.1.trans (hpost u hu)) ?_ ht
  intro u hu h
  let j := Lamperti.stoppedIndex M ⌊C.clock ω (a n * u)⌋₊ (C.chain ω)
  have hj : M < C.chain ω j := by
    by_contra! hj
    exact h.not_ge ((div_le_div_of_nonneg_right (by exact_mod_cast hj)
      (Nat.cast_nonneg n)).trans hM)
  rw [← C.absorptionIntegral_eq M ω hn han ha]
  exact Lamperti.ofReal_lt_entrance_of_live hlevel
    (fun v => C.clock_poisson.2.2.2.2.1 ω (a n * v))
    (fun hf => LampertiCoupling.scaledClock_extended_eq C ω hf) (C.chain ω) M hu hj
/-- Restricted stopped Lamperti convergence and regular variation give joint capped
convergence of the coupled stopped path and its raw capped integral, with exactly the
endpoint hypotheses. -/
theorem tendsto_probabilityMap_lamperti_and_cappedIntegral
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {M : ℕ} {γ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) (hH : 0 ≤ H)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (T : ℝ≥0)
    (hrestricted : Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) :
    Tendsto (fun n => (C n).law.map (fun ω => ((C n).cappedPath M T H ω,
      lampertiCappedIntegral a M n ((C n).logPath M ω) T))) atTop
      (𝓝 (ν.map (fun ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
          exponentialClock γ (x₀ ω).1 T)))) :=
  Lamperti.tendsto_capped_sampled_pair (fun n => (C n).law)
    hrv hpos hγ hH (stoppedLampertiRate_monotone M hmono hpos)
    (by simp) (fun _ h => stoppedLampertiRate_of_lt h)
    (fun n => (C n).logPath M) (fun n => (C n).measurable_logPath M)
    (fun n ω => lampertiCappedIntegral a M n ((C n).logPath M ω)) (fun _ _ _ => rfl)
    (fun n ω => poissonValue (C n) M ω)
    (fun n ω hn u => (poissonValue_clock_link (C n) M ω hn u).2.2)
    ν hx₀ T (fun n => (C n).cappedPath M T H) (fun n => (C n).measurable_cappedPath M T H)
    (fun n => measurable_lampertiCappedIntegral ((C n).measurable_logPath M) T)
    (fun n ω t => (C n).cappedPath_eval M T H ω t) hrestricted hendpoint hcap
/-- Finite-horizon `J₁` comparison of Poisson-sampled and floor-sampled stopped paths. -/
theorem tendsto_measureReal_poissonFloorJ1Dist
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {M : ℕ} {γ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) (hH : 0 ≤ H)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T)
    (hpostCap : ∀ ε : ℝ, 0 < ε → ∃ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      ((C n).law : Measure (Ω n)).real
        {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < Real.exp (((C n).logPath M ω).1 u)} < ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((C n).law : Measure (Ω n)).real
      {ω | ε < poissonFloorJ1Dist (C n) M H ω}) atTop (𝓝 0) := by
  by_cases hH₀ : H = 0
  · subst H
    have heq (n : ℕ) (ω : Ω n) : (C n).poissonPath M 0 ω = (C n).floorPath M 0 ω := by
      ext t
      have ht : (t : ℝ) = 0 := t.2.1.antisymm' t.2.2
      rw [(C n).poissonPath_eval, (C n).floorPath_eval, ht, mul_zero,
        (C n).clock_poisson.2.2.2.1 ω 0 le_rfl]
    simpa only [poissonFloorJ1Dist, heq, dist_self, hε.not_gt, ofPred_false, measureReal_empty]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact Lamperti.tendsto_sampledJ1Dist (fun n => (C n).law)
    hrv hmono hpos hγ (lt_of_le_of_ne hH (Ne.symm hH₀))
    (stoppedLampertiRate_monotone M hmono hpos)
    (by simp) (fun _ h => stoppedLampertiRate_of_lt h)
    (fun n => (C n).logPath M) (fun n => (C n).measurable_logPath M)
    (fun n => (C n).clock) (fun n => (C n).clock_poisson.2.2.1)
    (fun n ω => (C n).clock_poisson.2.2.2.1 ω 0 le_rfl)
    (fun n ω => ((C n).clock_poisson.2.1 ω).1)
    (fun n => ae_clock_has_every_count (C n).clock_poisson)
    (tendsto_measureReal_poissonClock_uniform_sub (fun n => (C n).law)
      (fun n => (C n).clock_poisson) (hrv.tendsto_atTop hmono hpos hγ))
    (fun n => latticeValue (C n) M) (fun n => (C n).poissonPath M H)
    (fun n => (C n).floorPath M H) (fun n => (C n).poissonPath_eval M H)
    (fun n => (C n).floorPath_eval M H)
    (fun n ω => lampertiCappedIntegral a M n ((C n).logPath M ω)) (fun _ _ _ => rfl)
    (fun n ω hn u => (poissonValue_clock_link (C n) M ω hn u).2.2)
    (fun n ω hn T _ => poissonValue_cap_error (C n) M ω hn (hpos n hn)
      (fun j hj => hpos j (by omega)) T)
    ν hx₀ hrestricted hendpoint hcap hpostCap hε
/-- Finite absorption transfers from `M` to the accessible lower level `K` for every
intermediate start. -/
theorem ae_extendedAbsorptionTime_ne_top_of_accessible
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ}
    (haccess : ∀ j, K < j → j ≤ M → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K})
    (hret : ∀ i, M < i → ∀ᵐ x ∂canonicalChainMeasure P i,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x ≠ ⊤)
    (j : ℕ) (hKj : K < j) (hjM : j ≤ M) :
    ∀ᵐ x ∂canonicalChainMeasure P j,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x ≠ ⊤ :=
  Lamperti.ae_finite_absorption_of_accessible haccess hret j hKj hjM
open Lamperti
private theorem ae_clockGaps_recover {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, (expCount (clockGaps (N ω)) t : ℝ) = N ω t := by
  filter_upwards [ae_clock_has_every_count hN] with ω hω
  exact clockGaps_matches (hN.2.2.1 ω) (hN.2.1 ω).1 (hN.2.2.2.2.1 ω)
    (hN.2.2.2.1 ω) hω
private theorem lamperti_product_match {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n M q k : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω) (hn : 1 ≤ n)
    (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j) (z : ℕ → ℝ)
    (hz : ∀ t : ℝ, (expCount z t : ℝ) = C.clock ω t)
    (hk : chainHit M (C.chain ω) = (k : WithTop ℕ)) (hq : k ≤ q) :
    let p := (C.chain ω, z)
    (C.absorptionIntegral M ω).toReal = productEntrance M q (a n) p ∧
      (C.absorptionIntegral M ω ≠ ⊤) ∧ ∀ T : ℝ≥0,
        lampertiCappedIntegral a M n (C.logPath M ω) T = productCap a M q n T p ∧
        capIndex a M q T p =
          ⌊C.clock ω (a n * lampertiCappedIntegral a M n (C.logPath M ω) T)⌋₊ := by
  intro p
  have hb (j : ℕ) : 0 ≤ stoppedLampertiRate a M j := by
    unfold stoppedLampertiRate
    split_ifs with h
    · exact (ha _ h).le
    · exact le_rfl
  have hr (j : ℕ) (u : ℝ≥0)
      (hj : expCount z (a n * lampertiCappedIntegral a M n (C.logPath M ω) u) = j)
      (hjk : (j : WithTop ℕ) < chainHit M (C.chain ω)) :
      stoppedLampertiRate a M ⌊(n : ℝ) * Real.exp ((C.logPath M ω).1 u)⌋₊ =
        a (C.chain ω j) := by
    have he := C.cappedIntegral_rate_clock M ω hn u
    dsimp only at he
    rw [← hz, hj, Nat.floor_natCast] at he
    have hidx : stoppedState M j (C.chain ω) = C.chain ω j := stoppedProcess_eq_of_le hjk.le
    have hlive : M < C.chain ω j :=
      lt_of_not_ge (notMem_of_lt_hittingAfter hjk (Nat.zero_le _))
    rwa [hidx, stoppedLampertiRate_of_lt hlive] at he
  obtain ⟨hα, hf, hcap⟩ := productMatch_of_integratedLog p han ha hb (C.logPath M ω)
    (lampertiCappedIntegral_continuous_monotone han ha _).2 (fun _ => rfl) hr hk hq
    (D := extendedPoissonCount (fun u => C.clock ω (a n * u)))
    (fun hf => (LampertiCoupling.scaledClock_extended_eq C ω hf).trans
      (congrArg ENNReal.ofReal (hz _).symm)) rfl (C.absorptionIntegral_eq M ω hn han ha)
  · refine ⟨hα, hf, fun T => ⟨(hcap T).1, (hcap T).2.trans ?_⟩⟩
    change expCount z (a n * lampertiCappedIntegral a M n (C.logPath M ω) T) = _
    rw [← hz, Nat.floor_natCast]
private theorem measurable_couplingGaps {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) :
    Measurable (fun ω => clockGaps (C.clock ω)) :=
  measurable_clockGaps fun _ => C.measurable_clock.comp (measurable_id.prodMk measurable_const)
private theorem couplingGaps_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {n : ℕ}
    (C : LampertiCoupling Ω P a n) :
    (C.law : Measure Ω).map (fun ω => (C.chain ω, clockGaps (C.clock ω))) =
      (canonicalChainMeasure P n).prod ((C.law : Measure Ω).map
        (fun ω => clockGaps (C.clock ω))) := by
  have hi := C.independent_clock.comp measurable_id
    (measurable_clockGaps (N := id) fun t => measurable_pi_apply t)
  rw [hi.map_prod_eq_prod_map_map C.measurable_chain.aemeasurable
    (measurable_couplingGaps C).aemeasurable, C.chain_law]
private theorem tendsto_product_clock_uniform {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    (C : ∀ n, LampertiCoupling (Ω n) P a n) (ha : Tendsto a atTop atTop)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (R ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ((C n).law.map (fun ω => clockGaps ((C n).clock ω)) :
      Measure (ℕ → ℝ)).real
        {z | ∃ t ∈ Icc 0 R, ε < |(expCount z (positiveScale (a n) * t) : ℝ) / a n - t|})
      atTop (𝓝 0) :=
  tendsto_gap_clock_uniform (fun n => (C n).law) ha hpos
    (fun n ω => clockGaps ((C n).clock ω)) (fun n => measurable_couplingGaps (C n))
    (fun n => (C n).clock) (fun n => ae_clockGaps_recover (C n).clock_poisson)
    (fun n {t e} ht he => measureReal_poissonClock_centered_deviation_le _
      (C n).clock_poisson (t := t) (ε := e) ht he)
    R ε hε
private theorem ae_lamperti_count_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M n : ℕ}
    (C : LampertiCoupling Ω P a n) (hpos : ∀ j, 1 ≤ j → 0 < a j)
    (hfin : ∀ᵐ x ∂canonicalChainMeasure P n, chainAbsorption M x ≠ ⊤) :
    ∀ᵐ ω ∂(C.law : Measure Ω),
      (C.absorptionIntegral M ω ≠ ⊤) ∧
      chainAbsorption M (C.chain ω) =
        ENNReal.ofReal (C.clock ω (a n * (C.absorptionIntegral M ω).toReal)) := by
  by_cases hn : n = 0
  · have hz := ae_apply_zero_canonicalChainMeasure P n
    rw [← C.chain_law] at hz
    filter_upwards [ae_of_ae_map C.measurable_chain.aemeasurable hz] with ω hω
    have hmem : C.chain ω 0 ∈ Iic M := by simp [hω, hn]
    have hA : C.absorptionIntegral M ω = 0 := le_antisymm
      (sInf_le ⟨0, by simp, hmem⟩) bot_le
    rw [hA, ENNReal.toReal_zero, mul_zero, C.clock_poisson.2.2.2.1 ω 0 le_rfl,
      ENNReal.ofReal_zero]
    exact ⟨ENNReal.zero_ne_top, extendedAbsorptionTime_eq_zero_of_mem hmem⟩
  have hfin' := hfin
  rw [← C.chain_law] at hfin'
  filter_upwards [ae_of_ae_map C.measurable_chain.aemeasurable hfin',
    ae_clockGaps_recover C.clock_poisson, C.absorption_count M (fun h => hpos n (by omega))]
    with ω hω hz hc
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp hω)
  have hn' : 1 ≤ n := by omega
  have hm := lamperti_product_match C ω hn' (hpos _ hn') (fun j hj => hpos j (by omega))
    (clockGaps (C.clock ω)) hz hk.symm le_rfl
  exact ⟨hm.2.1, hc.trans (LampertiCoupling.scaledClock_extended_eq C ω hm.2.1)⟩
/-- Finite chain absorption makes the physical entrance integral almost surely finite. -/
theorem ae_absorptionIntegral_ne_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M n : ℕ}
    (C : LampertiCoupling Ω P a n) (hpos : ∀ j, 1 ≤ j → 0 < a j)
    (hfin : ∀ᵐ x ∂canonicalChainMeasure P n,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M x ≠ ⊤) :
    ∀ᵐ ω ∂(C.law : Measure Ω), C.absorptionIntegral M ω ≠ ⊤ :=
  (ae_lamperti_count_real C hpos hfin).mono fun _ h => h.1
private theorem lamperti_postCap_crosses {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M n k : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω) (hn : 1 ≤ n)
    (hpos : ∀ j, 1 ≤ j → 0 < a j) {ε : ℝ} (hε : 0 < ε)
    (hM : ((M : ℝ) + 1) / n ≤ ε / 2) {T u : ℝ≥0} (hTu : T ≤ u)
    (hk : k = ⌊C.clock ω (a n * lampertiCappedIntegral a M n (C.logPath M ω) T)⌋₊)
    (high : ε < Real.exp ((C.logPath M ω).1 u)) :
    ((k : WithTop ℕ) < chainHit M (C.chain ω)) ∧
      highBeforeLow chainCoord M (chainHighLevel (ε / 2) n)
        (fun l => C.chain ω (k + l)) := by
  let x := C.chain ω
  let c := lampertiCappedIntegral a M n (C.logPath M ω)
  let i := ⌊C.clock ω (a n * c u)⌋₊
  let j := stoppedIndex M i x
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcap := (lampertiCappedIntegral_continuous_monotone (M := M) (hpos _ hn)
    (fun l hl => hpos l (by omega)) (C.logPath M ω)).2 hTu
  have hki : k ≤ i := by
    rw [hk]
    exact Nat.floor_le_floor (C.clock_poisson.2.2.1 ω
      (mul_le_mul_of_nonneg_left hcap (hpos _ hn).le))
  apply postCap_crosses_of_index x hn₀ (half_pos hε)
    ((div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn₀.le).trans hM) hki
  have hb := (poissonValue_clock_link C M ω hn u).2.2
  change dist ((x j : ℝ) / n) (Real.exp ((C.logPath M ω).1 u)) ≤ 1 / (n : ℝ) at hb
  rw [Real.dist_eq] at hb
  have hb₀ : (1 : ℝ) ≤ (M : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg M)
  have h₁ := (div_le_div_of_nonneg_right hb₀ hn₀.le).trans hM
  linarith [(abs_le.mp hb).1]
private theorem lamperti_cap_le_entrance {Ω : Type*} [MeasurableSpace Ω]
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M n : ℕ}
    (C : LampertiCoupling Ω P a n) (ω : Ω)
    (hpos : ∀ j, 1 ≤ j → 0 < a j) (hf : C.absorptionIntegral M ω ≠ ⊤) (T : ℝ≥0) :
    lampertiCappedIntegral a M n (C.logPath M ω) T ≤ (C.absorptionIntegral M ω).toReal := by
  by_cases hn : n = 0
  · subst n
    simpa only [lampertiCappedIntegral, Nat.cast_zero, zero_mul, Nat.floor_zero,
      stoppedLampertiRate_of_le (Nat.zero_le M), zero_div, integral_zero] using
      (ENNReal.toReal_nonneg : 0 ≤ (C.absorptionIntegral M ω).toReal)
  have h₁ : 1 ≤ n := by omega
  have ha (j : ℕ) (hj : M < j) := hpos j (by omega)
  obtain ⟨l, hl⟩ := exists_nat_ge T
  have he := C.absorptionIntegral_eq M ω h₁ (hpos _ h₁) ha
  have hle : ENNReal.ofReal (lampertiCappedIntegral a M n (C.logPath M ω) l) ≤
      C.absorptionIntegral M ω := he ▸ le_iSup (fun k : ℕ =>
        ENNReal.ofReal (lampertiCappedIntegral a M n (C.logPath M ω) k)) l
  exact ((lampertiCappedIntegral_continuous_monotone (hpos _ h₁) ha _).2 hl).trans
    ((ENNReal.ofReal_le_iff_le_toReal hf).mp hle)
private theorem lamperti_cap_controls
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : ∀ n, LampertiCoupling (Ω n) P a n) {M : ℕ} {β C₂ γ δ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ)
    (hβ : 0 < β) (hC₂ : 0 < C₂) (hδ : 0 < δ) (hδγ : δ < γ)
    (hmoment : ∀ i, M < i →
      (∫⁻ x, chainAbsorption M x ^ β ∂canonicalChainMeasure P i) ≤
      ENNReal.ofReal (C₂ * a i ^ β))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hCapped : Tendsto (fun n => (C n).law.map (fun ω => ((C n).cappedPath M 1 H ω,
      lampertiCappedIntegral a M n ((C n).logPath M ω) 1))) atTop
      (𝓝 (ν.map (fun ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) 1 H,
          exponentialClock γ (x₀ ω).1 1))))) :
    (∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, ((C n).law : Measure (Ω n)).real
      {ω | ε < dist ((C n).absorptionIntegral M ω).toReal
        (lampertiCappedIntegral a M n ((C n).logPath M ω) T)} < ε) ∧
    (∀ ε b : ℝ, 0 < ε → 0 < b → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      ((C n).law : Measure (Ω n)).real
        {ω | ∃ u : ℝ≥0, T ≤ u ∧ ε < Real.exp (((C n).logPath M ω).1 u)} < b) := by
  obtain ⟨t, d, ht, hd, htail⟩ := eventually_positive_upper_tail (fun n => (C n).law) ν
    (fun n => (C n).measurable_cappedPath M 1 H)
    (fun n => measurable_lampertiCappedIntegral ((C n).measurable_logPath M) 1)
    (measurable_stoppedExpPath hx₀ γ 1 H)
    (measurable_exponentialClock_apply (measurable_localPath_eval hx₀) 1)
    (fun ω => by
      rw [← exponentialClock_zero γ (x₀ ω).1]
      exact strictMono_exponentialClock
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) zero_lt_one) hCapped
  have hα (n : ℕ) := ae_lamperti_count_real (C n) hpos
    (ae_canonical_absorption_ne_top hβ hmoment n)
  have hclock := tendsto_measureReal_poissonClock_uniform_sub (fun n => (C n).law)
    (fun n => (C n).clock_poisson) (hrv.tendsto_atTop hmono hpos hγ) t (t / 4) (by positivity)
  have hsurv := eventually_survival_of_upper_tail (fun n => (C n).law)
    (fun n => (C n).measurable_chain) (fun n => (C n).chain_law)
    (α := fun n ω => ((C n).absorptionIntegral M ω).toReal)
    (N := fun n ω s => (C n).clock ω (a n * s))
    (fun n => (hα n).mono fun ω hf => ⟨lamperti_cap_le_entrance (C n) ω hpos hf.1 1, hf.2⟩)
    (fun n hn ω _ _ h => (C n).clock_poisson.2.2.1 ω
      (mul_le_mul_of_nonneg_left h (hpos n hn).le))
    hpos ht hd htail hclock
  have hsmall := fun η b hη hb => eventually_small_at_raw_cap (fun n => (C n).law) ν
    (fun n => (C n).measurable_logPath M) hx₀ hdecay₀ hrestricted (η := η) (b := b) hη hb
  refine cap_remainders_of_product (fun n => (C n).law) hrv hmono hpos hβ hC₂ hδ hδγ
    hmoment (fun n => (C n).chain) (fun n ω => clockGaps ((C n).clock ω))
    (fun n => (C n).measurable_chain) (fun n => measurable_couplingGaps (C n))
    (fun n => (C n).chain_law) (fun n => couplingGaps_prod (C n))
    (tendsto_product_clock_uniform C (hrv.tendsto_atTop hmono hpos hγ) hpos)
    (fun n ω => ((C n).absorptionIntegral M ω).toReal)
    (fun n T ω => lampertiCappedIntegral a M n ((C n).logPath M ω) T)
    (fun n T ω =>
      ⌊(C n).clock ω (a n * lampertiCappedIntegral a M n ((C n).logPath M ω) T)⌋₊)
    (fun n ω T => Real.exp (((C n).logPath M ω).1 T)) ?_ ?_ ?_ hsmall ht (half_pos hd) hsurv
  · intro n hn q
    filter_upwards [ae_clockGaps_recover (C n).clock_poisson] with ω hω hb
    have hfin := ne_top_of_le_ne_top (ENNReal.natCast_ne_top q) hb
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (ENat.toENNReal_ne_top.mp hfin)
    have hk' : chainAbsorption M ((C n).chain ω) = (k : ℝ≥0∞) :=
      (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)
    have hq : k ≤ q := by rw [hk'] at hb; exact_mod_cast hb
    have hm := lamperti_product_match (C n) ω hn (hpos n hn)
      (fun j hj => hpos j (by omega)) (clockGaps ((C n).clock ω)) hω hk.symm hq
    exact ⟨hm.1, hm.2.2⟩
  · intro n hn ω T hlive
    have h := (poissonValue_clock_link (C n) M ω hn T).2.1
    let k := ⌊(C n).clock ω (a n * lampertiCappedIntegral a M n ((C n).logPath M ω) T)⌋₊
    change (stoppedState M k ((C n).chain ω) : ℝ) / n ≤ _ at h
    have he : stoppedState M k ((C n).chain ω) = (C n).chain ω k :=
      stoppedProcess_eq_of_le hlive.le
    rwa [he] at h
  · intro n hn ω ε hε hM T u hTu hlarge
    exact lamperti_postCap_crosses (C n) ω hn hpos hε hM hTu rfl hlarge
/-- Uncapped joint convergence of the Poisson-sampled path and continuous Lamperti integral. -/
theorem tendsto_probabilityMap_lamperti_path_and_lifetime
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {M : ℕ} {β C₂ γ δ H : ℝ}
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) (hH : 0 ≤ H)
    (hβ : 0 < β) (hC₂ : 0 < C₂) (hδ : 0 < δ) (hδγ : δ < γ)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal (C₂ * a i ^ β))
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hfin₀ : ∀ᵐ ω ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) :
    Tendsto (fun n => (C n).law.map (fun ω => ((C n).poissonPath M H ω,
      ((C n).absorptionIntegral M ω).toReal))) atTop
      (𝓝 (ν.map (fun ω => (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H,
        (exponentialClockLifetime γ (x₀ ω).1).toReal)))) := by
  have hCapped (T : ℝ≥0) :=
    tendsto_probabilityMap_lamperti_and_cappedIntegral C hrv hmono hpos hγ hH ν hx₀ T
      (hrestricted T) (hendpoint T) (hcap T)
  obtain ⟨hclockErr, hpost⟩ := lamperti_cap_controls C hrv hmono hpos hγ hβ hC₂ hδ hδγ
    hmoment ν hx₀ hdecay₀ hrestricted (hCapped 1)
  refine tendsto_probabilityMap_path_and_lifetime (fun n => (C n).law) ν hH
    (fun n => (C n).poissonPath M H) (fun n ω => ((C n).absorptionIntegral M ω).toReal)
    (fun n T => (C n).cappedPath M T H)
    (fun n T ω => lampertiCappedIntegral a M n ((C n).logPath M ω) T)
    (fun n => (C n).measurable_poissonPath M H)
    (fun n => ((C n).measurable_absorptionIntegral M).ennreal_toReal)
    (fun n T => (C n).measurable_cappedPath M T H)
    (fun n T => measurable_lampertiCappedIntegral ((C n).measurable_logPath M) T)
    hx₀ hdecay₀ hfin₀ hCapped ?_
  have hpath := eventually_path_cap_bound (fun n => (C n).law)
    (fun n => (C n).poissonPath M H) (fun n T => (C n).cappedPath M T H)
    (fun n => (C n).logPath M) hpost (M := M) (fun n hn T η hη hM => by
      filter_upwards [ae_clock_has_every_count (C n).clock_poisson] with ω hω hpostω
      obtain ⟨A, _, _, _, hlevel⟩ := scaled_clock_arrivalTimes (hpos _ hn)
        ((C n).clock_poisson.2.2.2.1 ω 0 le_rfl)
        ((C n).clock_poisson.2.2.1 ω) ((C n).clock_poisson.2.1 ω).1 hω
      apply dist_cadlag_le_of_eval _ _ hη.le
      intro t
      rw [(C n).poissonPath_eval, LampertiCoupling.cappedPath_eval]
      exact poissonValue_cap_error (C n) M ω hn (hpos _ hn) (fun j hj => hpos j (by omega))
        T hM hpostω hlevel _ t.2.1)
  intro ε hε
  exact ((hpath ε hε).and (hclockErr ε hε) |>.mono fun T hT => hT.1.and hT.2).frequently
/-- Conditional assembly toward [BertoinKortchemski2016], Theorem 2.5(i), on the common
coupling from constructed stopped-process convergence and Foster drift. -/
theorem tendsto_lamperti_path_and_absorptionTime
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) P a n) {K M : ℕ} {β γ δ H : ℝ}
    (hKM : K ≤ M) (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hγ : 0 < γ) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hδγ : δ < γ) {p c : ℝ}
    (hpβ : BGW.Probability.IsFosterExponentPair p β) (hc : 0 < c)
    (ha0 : ∀ j, 0 ≤ a j)
    (hintegrable : ∀ j, M < j → Integrable (fun k => a k ^ p) (P j))
    (hdrift : ∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1))
    (haccess : ∀ j, K < j → j ≤ M → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K})
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hfin₀ : ∀ᵐ ω ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤)
    (hrestricted : ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun ω => DLoc.restrict T ((C n).logPath M ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ T : ℝ≥0, ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) :
    Tendsto (fun n => (C n).law.map (fun ω => ((C n).floorPath K H ω,
      (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K ((C n).chain ω)).toReal /
        a n))) atTop
      (𝓝 (ν.map (fun ω => (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H,
        (exponentialClockLifetime γ (x₀ ω).1).toReal)))) := by
  have hβ : 0 < β := hpβ.2.1
  have ha (j : ℕ) (hj : M < j) := hpos j (by omega)
  obtain ⟨C₂, hC₂, hmoment⟩ := exists_absorptionTime_rpow_bound hpβ hc
  have hmoment' (i : ℕ) (_ : M < i) :=
    hmoment ha0 ha hintegrable hdrift i
  have hret := ae_canonical_absorption_ne_top hβ hmoment'
  have hnorm := hrv.tendsto_atTop hmono hpos hγ
  have hCapped := tendsto_probabilityMap_lamperti_and_cappedIntegral C hrv hmono hpos hγ hH
    ν hx₀ 1 (hrestricted 1) (hendpoint 1) (hcap 1)
  have hpost := (lamperti_cap_controls C hrv hmono hpos hγ hβ hC₂ hδ hδγ hmoment'
    ν hx₀ hdecay₀ hrestricted hCapped).2
  have hlim := tendsto_probabilityMap_lamperti_path_and_lifetime C hrv hmono hpos hγ hH
    hβ hC₂ hδ hδγ hmoment' ν hx₀ hdecay₀ hfin₀ hrestricted hendpoint hcap
  let μ (n : ℕ) := (C n).law
  let A (n : ℕ) (ω : Ω n) := (chainAbsorption M ((C n).chain ω)).toReal
  have hA (n : ℕ) : Measurable (A n) :=
    ((measurable_chainAbsorption M).comp (C n).measurable_chain).ennreal_toReal
  have hc₀ (n : ℕ) : ∀ᵐ ω ∂(μ n : Measure (Ω n)),
      A n ω = (C n).clock ω (a n * ((C n).absorptionIntegral M ω).toReal) := by
    filter_upwards [ae_lamperti_count_real (C n) hpos (hret n)] with ω h
    have he := congrArg ENNReal.toReal h.2
    obtain ⟨j, hj⟩ := (C n).clock_poisson.2.2.2.2.1 ω
      (a n * ((C n).absorptionIntegral M ω).toReal)
    rwa [ENNReal.toReal_ofReal (hj ▸ Nat.cast_nonneg j)] at he
  have hPoisson := tendsto_probabilityMap_of_countingClock_replacement μ
    (fun n => (C n).measurable_poissonPath M H)
    (fun n => ((C n).measurable_absorptionIntegral M).ennreal_toReal) hA
    (fun _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg) hc₀
    (tendsto_measureReal_poissonClock_uniform_sub μ (fun n => (C n).clock_poisson) hnorm) hlim
  have hFloor := tendsto_probabilityMap_exchange_path μ
    (fun n => (C n).measurable_poissonPath M H) (fun n => (C n).measurable_floorPath M H)
    (fun n => (hA n).div_const (a n))
    (fun ε hε => tendsto_measureReal_poissonFloorJ1Dist C hrv hmono hpos hγ hH ν hx₀
      hrestricted hendpoint hcap (fun e he => (hpost e e he he).frequently) hε) hPoisson
  exact tendsto_probabilityMap_of_absorptionLevel_change μ hKM
    (fun n => (C n).measurable_chain) (fun n => (C n).chain_law)
    (sample := fun n t _ => ⌊a n * t⌋₊)
    (fun n => (C n).measurable_floorPath K H) (fun n => (C n).measurable_floorPath M H)
    (fun n => (C n).floorPath_eval K H) (fun n => (C n).floorPath_eval M H)
    hnorm (fun j hj hjM => ae_extendedAbsorptionTime_ne_top_of_accessible haccess
      (fun i _ => hret i) j hj hjM) hFloor
/-- Scalar absorption-time projection, applied only to an already established joint
path/lifetime limit. -/
theorem tendsto_absorptionTime_div
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E] [BorelSpace E]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {Y : (n : ℕ) → Ω n → E} {A : (n : ℕ) → Ω n → ℝ}
    {y₀ : Ω₀ → E} {I₀ : Ω₀ → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hA : ∀ n, Measurable (A n))
    (hy₀ : Measurable y₀) (hI₀ : Measurable I₀)
    (hjoint : Tendsto (fun n => (μ n).map (fun ω => (Y n ω, A n ω))) atTop
      (𝓝 (ν.map (fun ω => (y₀ ω, I₀ ω))))) :
    Tendsto (fun n => (μ n).map (A n)) atTop (𝓝 (ν.map I₀)) :=
  Lamperti.tendsto_probabilityMap_snd μ ν hY hA hy₀ hI₀ hjoint
end BGW.Probability.TimeChange
