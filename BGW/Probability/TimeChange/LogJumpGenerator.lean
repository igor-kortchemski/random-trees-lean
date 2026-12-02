/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxDynkin
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxUniqueness
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevy
import BGW.Probability.TimeChange.LogJumpGeneratorAuxSuppliers
import BGW.Probability.TimeChange.LogJumpGeneratorAuxJump
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxSharedPaths
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxSharedPrefix
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoffLaw
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoffUniformization
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxUniformized
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoff
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxOrbit
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxLampertiTransport
import BGW.Probability.TimeChange.LogJumpGeneratorAuxNormalizedKernelIdentity
import BGW.Probability.TimeChange.LogJumpGeneratorAuxUniformized
import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxRealTransport
import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevyUniqueness
import BGW.Probability.TimeChange.LogJumpGeneratorAuxDensity
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxAssembly
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernel
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxIntegrability
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxCompensated
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTail
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxConvergence
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxExitLaw
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxContinuity
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxInterpolation
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxStopped
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxTruncated
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxTruncated
public import BGW.Probability.Feller.GeneratorConvergence
public import BGW.Skorokhod.MeasurableLaws
public import BGW.Probability.TimeChange.LampertiAssembly
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
/-!
# Generator convergence for the [BertoinKortchemski2016] time change

This module defines the cutoff and Lévy generators of [BertoinKortchemski2016], their
fixed-horizon path laws, and the projective local convergence interface used by the Lamperti
time-change theorem.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- General Lévy existence from the valid triple; this is not an extra premise of `tendstoOnFixedHorizonRestrictions_localProcessLaw_levyLocalLaw`. -/
theorem exists_levyLocalLaw (data : LogJumpGeneratorData)
    (hdata : validLevyData data) (x : ℝ) : ∃ μ, IsLevyLocalLaw data x μ := by
  exact LogJumpApproximation.exists_levyLocalLaw_of_fellerCore data hdata x

/-- The selected limiting Lévy law; invalid data give the canonical zero-path Dirac law. -/
noncomputable def levyLocalLaw (data : LogJumpGeneratorData) (x : ℝ) :
    ProbabilityMeasure DLoc := by
  classical
  exact if h : validLevyData data then Classical.choose (exists_levyLocalLaw data h x)
  else ⟨Measure.dirac DLoc.zero, inferInstance⟩

/-- The selected valid Lévy law satisfies its full independent-increment specification. -/
theorem levyLocalLaw_spec (data : LogJumpGeneratorData) (hdata : validLevyData data)
    (x : ℝ) : IsLevyLocalLaw data x (levyLocalLaw data x) := by
  classical
  have hlaw : levyLocalLaw data x =
      Classical.choose (exists_levyLocalLaw data hdata x) := by
    unfold levyLocalLaw
    exact dite_eq_left hdata
  rw [hlaw]
  exact Classical.choose_spec (exists_levyLocalLaw data hdata x)

/-- The full Lévy specification determines the local path law. -/
theorem levyLocalLaw_unique (data : LogJumpGeneratorData) (hdata : validLevyData data)
    (x : ℝ) (μ : ProbabilityMeasure DLoc) (hμ : IsLevyLocalLaw data x μ) :
    μ = levyLocalLaw data x := by
  exact LogJumpApproximation.levyLocalLaw_unique_of_spec μ _ hμ (levyLocalLaw_spec data hdata x)

/-- The invalid-data junk branch reduces to the canonical zero-path Dirac law. -/
theorem levyLocalLaw_of_not_valid (data : LogJumpGeneratorData) (x : ℝ)
    (h : ¬validLevyData data) :
    levyLocalLaw data x = ⟨Measure.dirac DLoc.zero, inferInstance⟩ := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  simp [levyLocalLaw, h]

/-- Time-`t` characteristic function of the selected valid Lévy law. -/
theorem charFun_levyLocalLaw (data : LogJumpGeneratorData) (h : validLevyData data)
    (x : ℝ) (t : ℝ≥0) (u : ℝ) :
    charFun ((levyLocalLaw data x : Measure DLoc).map (DLoc.eval t)) u =
      Complex.exp (Complex.I * u * x + (t : ℝ) * logJumpLevyExponent data u) := by
  exact LogJumpApproximation.charFun_of_levy_spec data x _ (levyLocalLaw_spec data h x) t u

/-- A fixed-horizon Feller model for the selected Lévy restrictions and their generator graph
core. The smooth graph core is supplied by Sato, *Lévy Processes and Infinitely Divisible
Distributions*, revised edition (2013), Theorem 31.5, as cited by `Sat13` in
[BertoinKortchemski2016]. -/
structure LevyFellerModel (data : LogJumpGeneratorData) where
  /-- The limiting Feller semigroup. -/
  semigroup : C0FellerSemigroup ℝ
  /-- The compatible fixed-horizon path laws of the semigroup. -/
  path : ∀ T : ℝ≥0, HasFellerPathLaw semigroup (T := (T : ℝ))
  /-- The generator represented on the smooth common core. -/
  generator : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)
  core : IsGeneratorCoreOn semigroup generator smoothCompactSupportCore
  pathLaw_eq : ∀ (T : ℝ≥0) (x : ℝ), (path T).pathLaw x =
    (levyLocalLaw data x).map (DLoc.restrict T)
  generator_eq : ∀ f, f ∈ smoothCompactSupportCore → ∀ x,
    generator f x = logJumpLevyGenerator data f x

/-- The selected Lévy restrictions admit the required Feller-semigroup and graph-core model. -/
theorem exists_levyFellerModel (data : LogJumpGeneratorData)
    (hdata : validLevyData data) : Nonempty (LevyFellerModel data) := by
  let triple : Levy.RealLevyTriple := ⟨data.b, data.σ, data.Pi⟩
  have htriple : Levy.IsValidRealLevyTriple triple := hdata
  obtain ⟨ν, hsg, hexp⟩ := Levy.exists_levy_convolution_semigroup triple htriple
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hgen, hP⟩ :=
    Levy.exists_levyFellerCore triple htriple ν hsg hexp
  have hcore_eq : smoothCompactSupportCore = Levy.levyCore := by
    ext f
    constructor
    · intro hf
      exact Levy.mem_levyCore_of_mem_levyTestSet f
        (LogJumpApproximation.mem_smoothCompactSupportTestSet_of_mem_smoothCompactSupportCore f hf)
    · intro hf
      exact mem_smoothCompactSupportCore_of_mem_smoothCompactSupportTestSet f
        (Levy.mem_levyTestSet_of_mem_levyCore f hf)
  have hspec : ∀ x, IsLevyLocalLaw data x (μ.map (Levy.levyTranslatePath x)) :=
    fun x => LogJumpApproximation.translated_levyLocalLaw_spec data x ν μ hμ hexp
  have hselected : ∀ x, (μ.map (Levy.levyTranslatePath x)) = levyLocalLaw data x :=
    fun x => levyLocalLaw_unique data hdata x _ (hspec x)
  refine ⟨{
    semigroup := S
    path := P
    generator := A
    core := by rw [hcore_eq]; exact hcore
    pathLaw_eq := ?_
    generator_eq := ?_ }⟩
  · intro T y
    rw [hP, ← hselected y]
    apply ProbabilityMeasure.toMeasure_injective
    exact (Measure.map_map (DLoc.measurable_restrict T)
      (Levy.measurable_levyTranslatePath y)).symm
  · intro f hf y
    exact hgen f (hcore_eq ▸ hf) y

/-- The selected fixed-horizon Feller model of the limiting Lévy law. -/
noncomputable def levyFellerModel (data : LogJumpGeneratorData)
    (hdata : validLevyData data) : LevyFellerModel data :=
  Classical.choice (exists_levyFellerModel data hdata)

/-- The limiting core is dense in `C₀`; graph density is supplied separately by the
Lévy model. -/
theorem dense_smoothCompactSupportCore : Dense (smoothCompactSupportCore : Set C₀(ℝ, ℝ)) := by
  exact LogJumpApproximation.dense_smoothCompactSupportCore_aux

/-- Integrability of a smooth compactly supported increment against a valid discrete jump law. -/
private theorem integrable_logRatioJumpLaw_sub (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (j : ℕ) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x) (logRatioJumpLaw data.P j) := by
  exact LogJumpApproximation.integrable_logRatioJumpLaw_sub data hdata f hf j x

/-- The compensated small-jump and large-jump quadratic bound for a smooth compactly supported
test. -/
private theorem exists_levyCompensated_quadratic_bound (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (x : ℝ) : ∃ C : ℝ, ∀ y,
      |f (x + y) - f x - Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y| ≤
        C * min 1 (y ^ 2) := by
  exact LogJumpApproximation.exists_levyCompensated_quadratic_bound f hf x

/-- Integrability of the compensated Lévy-generator integrand under the valid-triple bound. -/
private theorem integrable_levy_compensated (data : LogJumpGeneratorData)
    (hdata : validLevyData data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x -
      Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y) data.Pi := by
  exact LogJumpApproximation.integrable_levy_compensated data hdata f hf x

/-- Integrability against the truncated kernel supplies the Bochner-linearity step in the cutoff
identity. -/
private theorem integrable_truncated_sub (data : LogJumpGeneratorData) (hdata : data.Valid)
    (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) (n : ℕ) (x : ℝ) :
    Integrable (fun y => f (x + y) - f x) (truncatedJumpKernel data n x) := by
  exact LogJumpApproximation.integrable_truncated_sub data hdata f hf n x

/-- A1/A2 and valid data give compact-uniform convergence of compound-Poisson generators. -/
theorem tendstoUniformlyOn_compoundGenerator_of_isCompact (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet)
    (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => compoundGenerator data n f x)
      (logJumpLevyGenerator data f) atTop K := by
  exact compound_tendstoUniformlyOn data hdata hA1 hA2 f hf K hK

/-- A1/A2 and valid data give `C₀`-uniform convergence of compound-Poisson generators. -/
theorem tendstoUniformly_compoundGenerator (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    TendstoUniformly (fun n x => compoundGenerator data n f x)
      (logJumpLevyGenerator data f) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := compoundGenerator_uniform_at_infinity_aux data hdata hA1 f hf
    (ε / 4) (by positivity)
  have htail (x : ℝ) (hx : R < |x|) : |logJumpLevyGenerator data f x| ≤ ε / 4 := by
    have hconv := (tendstoUniformlyOn_compoundGenerator_of_isCompact data hdata hA1 hA2 f hf
      {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)
    exact le_of_tendsto hconv.abs (Eventually.of_forall fun n => hR n x hx)
  have hmain := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_compoundGenerator_of_isCompact data hdata hA1 hA2 f hf (Icc (-R) R) isCompact_Icc)
    (ε / 2) (half_pos hε)
  filter_upwards [hmain] with n hn
  intro x
  by_cases hx : |x| ≤ R
  · exact (hn x (Set.mem_Icc.2 ⟨(abs_le.1 hx).1, (abs_le.1 hx).2⟩)).trans
      (by linarith)
  · have hxR : R < |x| := lt_of_not_ge hx
    rw [Real.dist_eq]
    calc
      |logJumpLevyGenerator data f x - compoundGenerator data n f x| ≤
          |logJumpLevyGenerator data f x| + |compoundGenerator data n f x| := abs_sub _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (htail x hxR) (hR n x hxR)
      _ < ε := by linarith

/-- The all-`n` uniform-at-infinity estimate used in the convergence proof. -/
theorem truncatedGenerator_uniform_at_infinity (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    ∀ ε > 0, ∃ R : ℝ, ∀ n x, R < |x| → |truncatedGenerator data n f x| ≤ ε := by
  exact truncatedGenerator_uniform_at_infinity_aux data hdata hA1 f hf

/-- Compact convergence and the tail estimate yield global uniform convergence of the truncated
interpolated generators. -/
theorem tendstoUniformly_truncatedGenerator (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (f : ℝ → ℝ) (hf : f ∈ smoothCompactSupportTestSet) :
    TendstoUniformly (fun n x => truncatedGenerator data n f x)
      (logJumpLevyGenerator data f) atTop := by
  have hcompact (K : Set ℝ) (hK : IsCompact K) :
      TendstoUniformlyOn (fun n x => truncatedGenerator data n f x)
        (logJumpLevyGenerator data f) atTop K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have hbound {x : ℝ} (hx : x ∈ K) : |x| ≤ R := by
      simpa [Real.dist_eq] using hR hx
    have hfloor : Tendsto (fun n => interpFloor n (-R)) atTop atTop := by
      apply tendsto_nat_floor_atTop.comp
      exact (tendsto_mul_const_atTop_of_pos (Real.exp_pos (-R))).mpr
        tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hA := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_compoundGenerator_of_isCompact data hdata hA1 hA2 f hf K hK)
      (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hA
    filter_upwards [hfloor.eventually_ge_atTop N, hlog.eventually_gt_atTop R,
      eventually_ge_atTop 1] with n hnfloor hnlog hn
    intro x hx
    have hxR : |x| ≤ R := hbound hx
    have hxlow : -R ≤ x := (abs_le.1 hxR).1
    have hxlog : x < Real.log n := (abs_le.1 hxR).2.trans_lt hnlog
    have hfloor_mono : interpFloor n (-R) ≤ interpFloor n x := by
      apply Nat.floor_le_floor
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hxlow) (Nat.cast_nonneg n)
    have hNj : N ≤ interpFloor n x := hnfloor.trans hfloor_mono
    have hNj1 : N ≤ interpFloor n x + 1 := hNj.trans (Nat.le_add_right _ _)
    have hj := (hN _ hNj x hx).le
    have hj1 := (hN _ hNj1 x hx).le
    rw [Real.dist_eq, truncatedGenerator_eq_interpolate data hdata hn f hf hxlog]
    have heq : interpGenerator data n f x - logJumpLevyGenerator data f x =
        (1 - interpFraction n x) *
            (compoundGenerator data (interpFloor n x) f x - logJumpLevyGenerator data f x) +
          interpFraction n x *
            (compoundGenerator data (interpFloor n x + 1) f x -
              logJumpLevyGenerator data f x) := by
      unfold interpGenerator
      ring
    rw [abs_sub_comm, heq]
    have hq0 : 0 ≤ interpFraction n x := Nat.zero_le_self_sub_floor (by positivity)
    have hq1 : interpFraction n x ≤ 1 := (Nat.self_sub_floor_lt_one _).le
    have hq0' : 0 ≤ 1 - interpFraction n x := sub_nonneg.2 hq1
    have hj' : |compoundGenerator data (interpFloor n x) f x -
        logJumpLevyGenerator data f x| ≤ ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hj
    have hj1' : |compoundGenerator data (interpFloor n x + 1) f x -
        logJumpLevyGenerator data f x| ≤ ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hj1
    calc
      |(1 - interpFraction n x) *
            (compoundGenerator data (interpFloor n x) f x - logJumpLevyGenerator data f x) +
          interpFraction n x * (compoundGenerator data (interpFloor n x + 1) f x -
            logJumpLevyGenerator data f x)| ≤
          (1 - interpFraction n x) *
            |compoundGenerator data (interpFloor n x) f x - logJumpLevyGenerator data f x| +
          interpFraction n x * |compoundGenerator data (interpFloor n x + 1) f x -
            logJumpLevyGenerator data f x| := by
        calc
          _ ≤ |(1 - interpFraction n x) *
              (compoundGenerator data (interpFloor n x) f x - logJumpLevyGenerator data f x)| +
            |interpFraction n x * (compoundGenerator data (interpFloor n x + 1) f x -
              logJumpLevyGenerator data f x)| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hq0', abs_of_nonneg hq0]
      _ ≤ (1 - interpFraction n x) * (ε / 2) + interpFraction n x * (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hj' hq0')
          (mul_le_mul_of_nonneg_left hj1' hq0)
      _ = ε / 2 := by ring
      _ < ε := by linarith
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := truncatedGenerator_uniform_at_infinity data hdata hA1 f hf
    (ε / 4) (by positivity)
  have htail (x : ℝ) (hx : R < |x|) : |logJumpLevyGenerator data f x| ≤ ε / 4 := by
    have hpoint := (hcompact {x} isCompact_singleton).tendsto_at (Set.mem_singleton x)
    exact le_of_tendsto hpoint.abs (Eventually.of_forall fun n => hR n x hx)
  have hmain := Metric.tendstoUniformlyOn_iff.mp
    (hcompact (Icc (-R) R) isCompact_Icc) (ε / 2) (half_pos hε)
  filter_upwards [hmain] with n hn
  intro x
  by_cases hx : |x| ≤ R
  · exact (hn x (Set.mem_Icc.2 ⟨(abs_le.1 hx).1, (abs_le.1 hx).2⟩)).trans
      (by linarith)
  · have hxR : R < |x| := lt_of_not_ge hx
    rw [Real.dist_eq]
    calc
      |logJumpLevyGenerator data f x - truncatedGenerator data n f x| ≤
          |logJumpLevyGenerator data f x| + |truncatedGenerator data n f x| := abs_sub _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add (htail x hxR) (hR n x hxR)
      _ < ε := by linarith

/-- Graph-norm form of truncated-generator convergence on the shared linear core. -/
theorem truncatedGenerator_tendsto_core (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (G : ℕ → C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (Glimit : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (hG : ∀ n f, f ∈ smoothCompactSupportCore → ∀ x, G n f x = truncatedGenerator data n f x)
    (hGlimit : ∀ f, f ∈ smoothCompactSupportCore → ∀ x, Glimit f x = logJumpLevyGenerator data f x) :
    ∀ f, f ∈ smoothCompactSupportCore → Tendsto (fun n => ‖G n f - Glimit f‖) atTop (𝓝 0) := by
  apply LogJumpApproximation.tendsto_norm_of_truncatedGenerator_tendsto data G Glimit hG hGlimit
  intro f hf
  exact tendstoUniformly_truncatedGenerator data hdata hA1 hA2 f hf

/-- Construction of every truncated Feller model from the discrete data. -/
theorem exists_truncatedProcessLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (T : ℝ≥0) : Nonempty (TruncatedFellerModel data n T) := by
  exact LogJumpApproximation.exists_truncatedFellerModel_uniformized data hdata n T

/-- The selected truncated Feller model. -/
noncomputable def truncatedFellerModel (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (T : ℝ≥0) : TruncatedFellerModel data n T :=
  Classical.choice (exists_truncatedProcessLaw data hdata n T)

/-- The selected real-valued truncated process law at a real start. -/
noncomputable def truncatedProcessLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) (T : ℝ≥0) : ProbabilityMeasure (D (T : ℝ) ℝ) :=
  (truncatedFellerModel data hdata n T).path.pathLaw x

/-- Generator convergence gives fixed-horizon convergence of the nonexploding truncated laws. -/
theorem truncatedProcessLaw_tendsto (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) (T : ℝ≥0) :
    Tendsto (fun n => truncatedProcessLaw data hdata n x T) atTop
      (𝓝 ((levyLocalLaw data x).map (DLoc.restrict T))) := by
  let L := levyFellerModel data hdata.2.2.2.2
  have hconv : ∀ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet →
      TendstoUniformly (fun n y => truncatedGenerator data n f y)
        (logJumpLevyGenerator data f) atTop := by
    intro f hf
    exact tendstoUniformly_truncatedGenerator data hdata hA1 hA2 f hf
  apply LogJumpApproximation.processLaw_tendsto_of_generic data x T
    (fun n => truncatedFellerModel data hdata n T) L.semigroup (L.path T) L.generator
    L.core L.generator_eq (levyLocalLaw data x) (L.pathLaw_eq T x) hconv
  intro S S₀ P P₀ A A₀ C hC hC₀ y y₀ hy hgen
  exact tendsto_pathLaw_of_generator_convergence S S₀ P P₀ A A₀ C hC hC₀ hy hgen

/-- Minimal-process construction with cemetery and almost-sure jump-and-hold evaluation under its
canonical source law; no nonexplosion is assumed here. -/
theorem nonempty_minimalCemeteryProcess (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) : Nonempty (MinimalCemeteryProcess data n x) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let κ := LogJumpApproximation.normalizedCemeteryKernel data n
  let _ : IsMarkovKernel κ := LogJumpApproximation.isMarkovKernel_normalizedCemeteryKernel data n
    (LogJumpApproximation.bounded_cemeteryRate data n)
  exact LogJumpApproximation.exists_minimalProcess_of_jumpHold data n x κ (fun _ => rfl)
    (LogJumpApproximation.measurable_cemeteryRate data n)
    (LogJumpApproximation.normalizedCemeteryKernel_coe_top data n (LogJumpApproximation.bounded_cemeteryRate data n))
    (LogJumpApproximation.bounded_cemeteryRate data n)

/-- The selected minimal cemetery process, including its almost-sure evaluation identity and
canonical pushforward law at every horizon. -/
noncomputable def minimalCemeteryProcess (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) : MinimalCemeteryProcess data n x :=
  Classical.choice (nonempty_minimalCemeteryProcess data hdata n x)

/-- The canonical rate/holding/killing specification determines every selected horizon law. -/
theorem minimalCemeteryProcess_law_unique (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (x : ℝ) (Q : MinimalCemeteryProcess data n x) (T : ℝ≥0) :
    Q.law T = (minimalCemeteryProcess data hdata n x).law T := by
  exact LogJumpApproximation.minimalCemeteryProcess_law_unique_of_spec data n x Q
    (minimalCemeteryProcess data hdata n x) T

/-- The canonical minimal process satisfies the ordinary integrable Dynkin formula. -/
theorem minimalCemeteryProcess_dynkin (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    CemeteryDynkin data n x T ((minimalCemeteryProcess data hdata n x).law T) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let Q := minimalCemeteryProcess data hdata n x
  have hκ : Q.jumpKernel = LogJumpApproximation.normalizedCemeteryKernel data n := by
    ext z
    rw [Q.jumpKernel_apply]
    rfl
  let _ : IsMarkovKernel Q.jumpKernel := Q.jumpKernel_markov
  have hlaw : JumpHold.pathLaw Q.jumpKernel Q.jumpKernel_markov x (Q.path T) =
      (Q.law T : Measure (CemeteryPath (T : ℝ))) := by
    change ((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
      iidUnitExponentialLaw).map (Q.path T) = (Q.law T : Measure _)
    exact (Q.law_eq T).symm
  exact LogJumpApproximation.dynkin_of_jumpHold (hκ := Q.jumpKernel_markov) data n x T Q.jumpKernel
    (cemeteryRate data n)
    (LogJumpApproximation.measurable_cemeteryRate data n) (Q.path T) (Q.law T : Measure _)
    (by
      intro z
      rw [hκ]
      exact LogJumpApproximation.normalizedCemeteryKernel_coe_top data n
        (LogJumpApproximation.bounded_cemeteryRate data n) z)
    (LogJumpApproximation.bounded_cemeteryRate data n) (Q.measurable_path T) (Q.path_eval T) hlaw
    (by intro f hf z; rw [hκ]; exact LogJumpApproximation.jumpHold_generator_normalized data hdata f hf n z)

/-- The canonical minimal process satisfies stopped integrable Dynkin formulas. -/
theorem minimalCemeteryProcess_stoppedDynkin (data : LogJumpGeneratorData) (hdata : data.Valid)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    CemeteryStoppedDynkin data n x T ((minimalCemeteryProcess data hdata n x).law T) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let Q := minimalCemeteryProcess data hdata n x
  have hκ : Q.jumpKernel = LogJumpApproximation.normalizedCemeteryKernel data n := by
    ext z
    rw [Q.jumpKernel_apply]
    rfl
  let _ : IsMarkovKernel Q.jumpKernel := Q.jumpKernel_markov
  have hlaw : JumpHold.pathLaw Q.jumpKernel Q.jumpKernel_markov x (Q.path T) =
      (Q.law T : Measure (CemeteryPath (T : ℝ))) := by
    change ((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
      iidUnitExponentialLaw).map (Q.path T) = (Q.law T : Measure _)
    exact (Q.law_eq T).symm
  exact LogJumpApproximation.stoppedDynkin_of_jumpHold (hκ := Q.jumpKernel_markov) data n x T Q.jumpKernel
    (cemeteryRate data n)
    (LogJumpApproximation.measurable_cemeteryRate data n) (Q.path T) (Q.law T : Measure _)
    (by
      intro z
      rw [hκ]
      exact LogJumpApproximation.normalizedCemeteryKernel_coe_top data n
        (LogJumpApproximation.bounded_cemeteryRate data n) z)
    (LogJumpApproximation.bounded_cemeteryRate data n) (Q.measurable_path T) (Q.path_eval T) hlaw
    (by intro f hf z; rw [hκ]; exact LogJumpApproximation.jumpHold_generator_normalized data hdata f hf n z)

/-- A1/A2 give measurable terminal cemetery avoidance through the compact-exit estimate. The proof
applies `CemeteryStoppedDynkin` at raw stopping times on finite time grids and then passes to the
limit; alternatively, it must justify a right-continuous coordinate filtration. A closed-compact
first exit is not assumed to be a raw stopping time. -/
theorem minimalCemeteryProcess_terminalCemeteryAvoidance (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    ((minimalCemeteryProcess data hdata n x).law T :
      Measure (CemeteryPath (T : ℝ))) {p | p.1 ⟨T, T.coe_nonneg, le_rfl⟩ = ⊤} = 0 := by
  exact terminalAvoidance_of_A1_A2_stoppedDynkin data hdata hA1 hA2 n x T
    ((minimalCemeteryProcess data hdata n x).law T) (minimalCemeteryProcess_stoppedDynkin data hdata n x T)

/-- A1/A2 imply almost-sure cemetery avoidance at every time of every fixed horizon. -/
theorem minimalCemeteryProcess_nonexplosive (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂((minimalCemeteryProcess data hdata n x).law T :
      Measure (CemeteryPath (T : ℝ))), ∀ t, p.1 t ≠ ⊤ := by
  have hterminal := minimalCemeteryProcess_terminalCemeteryAvoidance data hdata hA1 hA2 n x T
  have hterminal' := measure_eq_zero_iff_ae_notMem.mp hterminal
  filter_upwards [hterminal'] with p hp
  intro t ht
  apply hp
  exact p.2.2 t _ ht t.2.2

/-- A compatible real-process family transported from the same selected cemetery realization after
nonexplosion. -/
structure RealLogJumpPathLaws (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) where
  /-- The real path law at each deterministic horizon. -/
  law : ∀ T : ℝ≥0, ProbabilityMeasure (D (T : ℝ) ℝ)
  compatible : ∀ S T : ℝ≥0, ∀ h : (S : ℝ) ≤ (T : ℝ),
    (law T).map (BGW.Skorokhod.restrict h) = law S
  transport : ∀ T : ℝ≥0, ∃ F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ,
    Measurable F ∧ (law T : Measure _) =
      ((minimalCemeteryProcess data hdata n x).law T : Measure _).map F ∧
      ∀ᵐ p ∂((minimalCemeteryProcess data hdata n x).law T : Measure _),
        ∀ t, F p t = (p.1 t).recTopCoe 0 id

/-- Nonexplosion transports the cemetery construction to genuine real path laws. -/
theorem nonempty_realLogJumpPathLaws (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) :
    Nonempty (RealLogJumpPathLaws data hdata hA1 hA2 n x) := by
  obtain ⟨law, hcompatible, htransport⟩ := LogJumpApproximation.realTransportFamily_of_minimal
    (minimalCemeteryProcess data hdata n x) (minimalCemeteryProcess_nonexplosive data hdata hA1 hA2 n x)
  exact ⟨{ law := law, compatible := hcompatible, transport := htransport }⟩

/-- The selected nonexploding real process. -/
noncomputable def realLogJumpPathLaws (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) :
    RealLogJumpPathLaws data hdata hA1 hA2 n x :=
  Classical.choice (nonempty_realLogJumpPathLaws data hdata hA1 hA2 n x)

/-- Transport of the canonical cemetery realization determines every real horizon law. -/
theorem realLogJumpPathLaws_law_unique (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ)
    (Q : RealLogJumpPathLaws data hdata hA1 hA2 n x) (T : ℝ≥0) :
    Q.law T = (realLogJumpPathLaws data hdata hA1 hA2 n x).law T := by
  apply LogJumpApproximation.realLaw_unique_of_transport
    (μ := ((minimalCemeteryProcess data hdata n x).law T : Measure _))
  · exact Q.transport T
  · exact (realLogJumpPathLaws data hdata hA1 hA2 n x).transport T

/-- The transported real process satisfies its integrable Dynkin formula. -/
theorem realLogJumpPathLaws_dynkin (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    RealDynkin data n x T ((realLogJumpPathLaws data hdata hA1 hA2 n x).law T) := by
  let _ : IsMarkovKernel data.P := hdata.1
  exact LogJumpApproximation.realDynkin_of_cemeteryDynkin data n x T
    ((minimalCemeteryProcess data hdata n x).law T)
    ((realLogJumpPathLaws data hdata hA1 hA2 n x).law T)
    ((realLogJumpPathLaws data hdata hA1 hA2 n x).transport T)
    (minimalCemeteryProcess_nonexplosive data hdata hA1 hA2 n x T)
    (minimalCemeteryProcess_dynkin data hdata n x T)

/-- The selected fixed-horizon untruncated real path law. -/
noncomputable def fixedHorizonProcessLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) : ProbabilityMeasure (D (T : ℝ) ℝ) :=
  (realLogJumpPathLaws data hdata hA1 hA2 n x).law T

/-- A common-source cutoff coupling with a measurable first-exit time and shared-jump path
coincidence through the cutoff-exit jump. -/
structure CutoffCoupling (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (Ω : Type*) [MeasurableSpace Ω] where
  /-- The common-source probability law. -/
  law : ProbabilityMeasure Ω
  /-- The coupled cutoff process. -/
  truncatedPath : Ω → D (T : ℝ) ℝ
  /-- The coupled untruncated process. -/
  untruncatedPath : Ω → D (T : ℝ) ℝ
  /-- The first log-cutoff exit time on the common source. -/
  exitTime : Ω → ℝ≥0∞
  measurable_truncatedPath : Measurable truncatedPath
  measurable_untruncatedPath : Measurable untruncatedPath
  measurable_exitTime : Measurable exitTime
  truncated_law : law.map truncatedPath = truncatedProcessLaw data hdata n x T
  untruncated_law : law.map untruncatedPath = fixedHorizonProcessLaw data hdata hA1 hA2 n x T
  exitTime_spec : ∀ w, exitTime w = sInf {t : ℝ≥0∞ | ∃ _ht : t ≠ ⊤,
    ∃ hT : t.toReal ≤ (T : ℝ), Real.log n <
      |untruncatedPath w ⟨t.toReal, ENNReal.toReal_nonneg, hT⟩|}
  coincide_through_exit : ∀ᵐ w ∂(law : Measure Ω), ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
    ENNReal.ofReal t.1 ≤ exitTime w → truncatedPath w t = untruncatedPath w t

/-- The selected laws admit their canonical shared-jump cutoff coupling. -/
theorem exists_cutoffCoupling (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω),
      Nonempty (CutoffCoupling data hdata hA1 hA2 n x T Ω) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let Q := truncatedFellerModel data hdata n T
  obtain ⟨B, hBtop, hB⟩ := truncatedJumpKernel_bounded data n
  let C : ℝ≥0∞ := B + 1
  have hC₀ : C ≠ 0 := by simp [C]
  have hCtop : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hBtop, ENNReal.one_ne_top⟩
  have hq (y : ℝ) : truncatedJumpKernel data n y univ ≤ C :=
    (hB y).trans (le_add_of_nonneg_right bot_le)
  let _ := LogJumpApproximation.isMarkovKernel_paddedJumpKernel data n hC₀ hCtop hq
  have huniform := LogJumpApproximationCutoffLaw.truncatedLaw_eq_uniformized data hdata n T x Q
    (fun S A P hc ha => tendsto_pathLaw_of_generator_convergence (fun _ => Q.semigroup) S
      (fun _ => Q.path) P (fun _ => Q.generator) A smoothCompactSupportCore (fun _ => Q.core)
      hc tendsto_const_nhds ha) hC₀ hCtop hq
  obtain ⟨_, _, htransport⟩ := LogJumpApproximationCutoff.exists_cutoffRealTransport data hdata n x
  obtain ⟨G, hG, _, hGeval⟩ := htransport T
  suffices hident : ((LogJumpApproximationCutoff.cutoffMinimalProcess data hdata n x).law T : Measure _).map G =
      uniformizedPathLaw (LogJumpApproximation.paddedJumpKernel data n C) C.toNNReal T x by
    obtain ⟨F, hF, hFlaw, hFeval⟩ := (realLogJumpPathLaws data hdata hA1 hA2 n x).transport T
    obtain ⟨μ, X, Y, hX, hY, hXlaw, hYlaw, hcoincide⟩ :=
      LogJumpApproximationSharedPaths.exists_sharedCutoffPaths hdata (minimalCemeteryProcess data hdata n x) T
        F G hF hG hFeval hGeval (minimalCemeteryProcess_nonexplosive data hdata hA1 hA2 n x T)
    refine ⟨LogJumpApproximationSharedPaths.Source, inferInstance, ⟨{
      law := μ
      truncatedPath := Y
      untruncatedPath := X
      exitTime := LogJumpApproximationSharedPrefix.cutoffExit (Real.log n) ∘ X
      measurable_truncatedPath := hY
      measurable_untruncatedPath := hX
      measurable_exitTime := (LogJumpApproximationSharedPrefix.measurable_cutoffExit _).comp hX
      truncated_law := ?_
      untruncated_law := ?_
      exitTime_spec := fun _ => rfl
      coincide_through_exit := hcoincide }⟩⟩
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact hYlaw.trans (hident.trans huniform.symm)
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      exact hXlaw.trans hFlaw.symm
  exact LogJumpApproximationCutoffUniformization.cutoffTransport_eq_uniformized data hdata n x T
    hC₀ hCtop hq G hG hGeval

/-- The measurable probability of cutoff exit on a fixed horizon becomes uniformly small. -/
theorem cutoffExit_probability_eventually_lt (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) (T : ℝ≥0) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n, N ≤ n → ∀ (Ω : Type) [MeasurableSpace Ω]
      (C : CutoffCoupling data hdata hA1 hA2 n x T Ω),
      (C.law : Measure Ω).real {w | C.exitTime w ≤ (T : ℝ≥0∞)} < ε := by
  let bad (R : ℝ) : Set (D (T : ℝ) ℝ) := {p | R ≤ ⨆ t, |p t|}
  have hbdd (p : D (T : ℝ) ℝ) : BddAbove (Set.range fun t => |p t|) := by
    obtain ⟨R, hR⟩ := (BGW.Skorokhod.isBounded_range p).subset_closedBall 0
    refine ⟨R, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Real.dist_eq] using Metric.mem_closedBall.1 (hR ⟨t, rfl⟩)
  have hbad_closed (R : ℝ) : IsClosed (bad R) := by
    let _ : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) :=
      ⟨⟨0, le_rfl, T.coe_nonneg⟩⟩
    apply IsSeqClosed.isClosed
    intro u p hu hup
    obtain ⟨σ, _hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hup
    change R ≤ ⨆ t, |p t|
    have hle (n : ℕ) : R ≤ (⨆ t, |p t|) +
        (⨆ t, dist (u n (σ n t)) (p t)) := by
      apply (show R ≤ ⨆ t, |u n t| from hu n).trans
      apply ciSup_le
      intro t
      calc
        |u n t| = |u n (σ n ((σ n).symm t))| := by rw [(σ n).apply_symm_apply]
        _ ≤ |p ((σ n).symm t)| + dist (u n (σ n ((σ n).symm t)))
            (p ((σ n).symm t)) := by
          rw [Real.dist_eq]
          linarith [abs_sub_abs_le_abs_sub (u n (σ n ((σ n).symm t)))
            (p ((σ n).symm t))]
        _ ≤ (⨆ t, |p t|) + (⨆ t, dist (u n (σ n t)) (p t)) := by
          apply add_le_add
          · exact le_ciSup (hbdd p) ((σ n).symm t)
          · exact le_ciSup (bddAbove_comp_dist T.coe_nonneg (u n) p (σ n))
              ((σ n).symm t)
    have hlim : Tendsto (fun n => (⨆ t, |p t|) +
        (⨆ t, dist (u n (σ n t)) (p t))) atTop (𝓝 (⨆ t, |p t|)) := by
      simpa using (tendsto_const_nhds.add hpath)
    exact ge_of_tendsto hlim (Eventually.of_forall hle)
  have hbad_anti : Antitone (fun m : ℕ => bad m) := by
    intro m k hmk p hp
    change (k : ℝ) ≤ ⨆ t, |p t| at hp
    change (m : ℝ) ≤ ⨆ t, |p t|
    exact (Nat.cast_le.2 hmk).trans hp
  have hbad_iInter : (⋂ m : ℕ, bad m) = ∅ := by
    ext p
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨m, hm⟩ := exists_nat_gt (⨆ t, |p t|)
    exact (not_le_of_gt hm) (hp m)
  let μ : ℕ → ProbabilityMeasure (D (T : ℝ) ℝ) := fun n =>
    truncatedProcessLaw data hdata n x T
  let μ₀ : ProbabilityMeasure (D (T : ℝ) ℝ) :=
    (levyLocalLaw data x).map (DLoc.restrict T)
  have hμ : Tendsto μ atTop (𝓝 μ₀) :=
    truncatedProcessLaw_tendsto data hdata hA1 hA2 x T
  intro ε hε
  have hzero : Tendsto (fun m : ℕ => (μ₀ : Measure (D (T : ℝ) ℝ)) (bad m))
      atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (μ := (μ₀ : Measure (D (T : ℝ) ℝ))) (s := fun m : ℕ => bad m)
      (fun m => (hbad_closed m).measurableSet.nullMeasurableSet)
      hbad_anti ⟨0, measure_ne_top _ _⟩
    simpa only [hbad_iInter, measure_empty, Function.comp_def] using h
  have hzero_real : Tendsto (fun m : ℕ =>
      (μ₀ : Measure (D (T : ℝ) ℝ)).real (bad m)) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hzero
  obtain ⟨m, hm⟩ := (hzero_real.eventually (Iio_mem_nhds (half_pos hε))).exists
  have hm' : (μ₀ : Measure (D (T : ℝ) ℝ)) (bad m) <
      ENNReal.ofReal (ε / 2) := by
    apply (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simpa [Measure.real, ENNReal.toReal_ofReal (half_pos hε).le] using hm
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    hμ (hbad_closed m)
  have hsmall : limsup (fun n => (μ n : Measure (D (T : ℝ) ℝ)) (bad m))
      atTop < ENNReal.ofReal (ε / 2) := by
    apply lt_of_le_of_lt _ hm'
    simpa only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hport
  have hn : ∀ᶠ k in atTop, (μ k : Measure (D (T : ℝ) ℝ)) (bad m) <
      ENNReal.ofReal (ε / 2) := Filter.eventually_lt_of_limsup_lt hsmall
  have hn_real : ∀ᶠ k in atTop,
      (μ k : Measure (D (T : ℝ) ℝ)).real (bad m) < ε / 2 := by
    filter_upwards [hn] with k hk
    simpa only [Measure.real, ENNReal.toReal_ofReal (half_pos hε).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hk
  obtain ⟨Nμ, hNμ⟩ := eventually_atTop.1 hn_real
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.1 (hlog.eventually (eventually_gt_atTop (m : ℝ)))
  refine ⟨max Nμ Nlog, fun n hn Ω _ C => ?_⟩
  have hNm : (m : ℝ) < Real.log n := hNlog n (le_trans (le_max_right _ _) hn)
  have hn_real' := hNμ n (le_trans (le_max_left _ _) hn)
  have hsub : {w | C.exitTime w ≤ (T : ℝ≥0∞)} ≤ᵐ[(C.law : Measure Ω)]
      C.truncatedPath ⁻¹' bad m := by
    filter_upwards [C.coincide_through_exit] with w hw
    intro hexit
    let S : Set ℝ≥0∞ := {t | ∃ _ht : t ≠ ⊤, ∃ hT : t.toReal ≤ (T : ℝ),
      Real.log n < |C.untruncatedPath w ⟨t.toReal, ENNReal.toReal_nonneg, hT⟩|}
    have hspec : C.exitTime w = sInf S := by simpa [S] using C.exitTime_spec w
    have hne : C.exitTime w ≠ ⊤ := by
      intro htop
      rw [htop] at hexit
      exact (not_le_of_gt (ENNReal.coe_lt_top (r := T))) hexit
    have hS : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : C.exitTime w = ⊤ := by rw [hspec, hempty, sInf_empty]
      exact hne htop
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hS ⟨0, fun _ _ => bot_le⟩
    have hu' : Tendsto u atTop (𝓝 (C.exitTime w)) := by simpa [← hspec] using hu
    have huS' (k : ℕ) : ∃ _ht : u k ≠ ⊤, ∃ hT : (u k).toReal ≤ (T : ℝ),
        Real.log n < |C.untruncatedPath w
          ⟨(u k).toReal, ENNReal.toReal_nonneg, hT⟩| := huS k
    let exitCoord : Set.Icc (0 : ℝ) (T : ℝ) :=
      ⟨(C.exitTime w).toReal, ENNReal.toReal_nonneg,
        ENNReal.toReal_mono (by simp) hexit⟩
    let v : ℕ → Set.Icc (0 : ℝ) (T : ℝ) := fun k =>
      ⟨(u k).toReal, ENNReal.toReal_nonneg, (huS' k).choose_spec.choose⟩
    have huv (k : ℕ) : exitCoord ≤ v k := by
      change (C.exitTime w).toReal ≤ (u k).toReal
      apply ENNReal.toReal_mono (huS' k).choose
      rw [hspec]
      exact sInf_le (huS k)
    have hv : Tendsto v atTop (𝓝 exitCoord) := by
      apply tendsto_subtype_rng.mpr
      exact (ENNReal.tendsto_toReal hne).comp hu'
    have hv' : Tendsto v atTop (𝓝[≥] exitCoord) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall huv⟩
    have hlim := (continuousWithinAt_Ioi_iff_Ici.mp
      ((BGW.Skorokhod.isCadlag (C.untruncatedPath w)).isRightContinuous
        exitCoord)).tendsto.comp hv'
    have hlarge (k : ℕ) : Real.log n < |C.untruncatedPath w (v k)| :=
      (huS' k).choose_spec.choose_spec
    have hle : Real.log n ≤ |C.untruncatedPath w exitCoord| :=
      ge_of_tendsto hlim.abs (Eventually.of_forall fun k => (hlarge k).le)
    have hofReal : ENNReal.ofReal exitCoord.1 ≤ C.exitTime w := by
      change ENNReal.ofReal (C.exitTime w).toReal ≤ C.exitTime w
      rw [ENNReal.ofReal_toReal hne]
    have hsame := hw exitCoord hofReal
    change (m : ℝ) ≤ ⨆ t, |C.truncatedPath w t|
    apply (hNm.le.trans hle).trans
    rw [← hsame]
    exact le_ciSup (hbdd (C.truncatedPath w)) exitCoord
  have hmeasure : (C.law : Measure Ω) {w | C.exitTime w ≤ (T : ℝ≥0∞)} ≤
      ((C.law : Measure Ω).map C.truncatedPath) (bad m) := by
    calc
      (C.law : Measure Ω) {w | C.exitTime w ≤ (T : ℝ≥0∞)} ≤
          (C.law : Measure Ω) (C.truncatedPath ⁻¹' bad m) :=
        measure_mono_ae hsub
      _ = ((C.law : Measure Ω).map C.truncatedPath) (bad m) :=
        (Measure.map_apply C.measurable_truncatedPath
          (hbad_closed m).measurableSet).symm
  have hmap : (C.law : Measure Ω).map C.truncatedPath =
      (μ n : Measure (D (T : ℝ) ℝ)) := congrArg ProbabilityMeasure.toMeasure C.truncated_law
  rw [hmap] at hmeasure
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hmeasure).trans_lt
    (hn_real'.trans (half_lt_self hε))

/-- Common-coupling removal of the `log n` cutoff: fixed-horizon untruncated real laws converge for
every real start. -/
theorem fixedHorizonProcessLaw_tendsto_of_cutoff (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) (T : ℝ≥0) :
    Tendsto (fun n => fixedHorizonProcessLaw data hdata hA1 hA2 n x T) atTop
      (𝓝 ((levyLocalLaw data x).map (DLoc.restrict T))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).2
  intro F
  have htrunc := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (truncatedProcessLaw_tendsto data hdata hA1 hA2 x T)) F
  have hdiff (n : ℕ) {Ω : Type} [MeasurableSpace Ω]
      (C : CutoffCoupling data hdata hA1 hA2 n x T Ω) :
      dist (∫ p, F p ∂(fixedHorizonProcessLaw data hdata hA1 hA2 n x T : Measure _))
          (∫ p, F p ∂(truncatedProcessLaw data hdata n x T : Measure _)) ≤
        2 * ‖F‖ * (C.law : Measure Ω).real {w | C.exitTime w ≤ (T : ℝ≥0∞)} := by
    let A : Set Ω := {w | C.exitTime w ≤ (T : ℝ≥0∞)}
    have hA : MeasurableSet A := measurableSet_le C.measurable_exitTime measurable_const
    have hIFU : Integrable (fun w => F (C.untruncatedPath w)) (C.law : Measure Ω) :=
      (F.integrable ((C.law : Measure Ω).map C.untruncatedPath)).comp_measurable
        C.measurable_untruncatedPath
    have hIFT : Integrable (fun w => F (C.truncatedPath w)) (C.law : Measure Ω) :=
      (F.integrable ((C.law : Measure Ω).map C.truncatedPath)).comp_measurable
        C.measurable_truncatedPath
    have hbound : ∀ᵐ w ∂(C.law : Measure Ω),
        ‖F (C.untruncatedPath w) - F (C.truncatedPath w)‖ ≤
          A.indicator (fun _ => 2 * ‖F‖) w := by
      filter_upwards [C.coincide_through_exit] with w hw
      by_cases hwA : w ∈ A
      · rw [Set.indicator_of_mem hwA]
        calc
          ‖F (C.untruncatedPath w) - F (C.truncatedPath w)‖ ≤
              ‖F (C.untruncatedPath w)‖ + ‖F (C.truncatedPath w)‖ := norm_sub_le _ _
          _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _)
          _ = 2 * ‖F‖ := by ring
      · rw [Set.indicator_of_notMem hwA]
        have hT : (T : ℝ≥0∞) < C.exitTime w := lt_of_not_ge hwA
        have hsame : C.untruncatedPath w = C.truncatedPath w := by
          apply BGW.Skorokhod.ext
          intro t
          apply Eq.symm
          apply hw t
          calc
            ENNReal.ofReal t.1 ≤ (T : ℝ≥0∞) := by
              simpa only [ENNReal.ofReal_coe_nnreal] using
                (ENNReal.ofReal_le_ofReal t.2.2)
            _ ≤ C.exitTime w := hT.le
        rw [hsame]
        simp
    rw [dist_eq_norm, ← C.untruncated_law, ← C.truncated_law,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map C.measurable_untruncatedPath.aemeasurable
        F.continuous.aestronglyMeasurable,
      integral_map C.measurable_truncatedPath.aemeasurable
        F.continuous.aestronglyMeasurable,
      ← integral_sub hIFU hIFT]
    calc
      ‖∫ w, F (C.untruncatedPath w) - F (C.truncatedPath w) ∂(C.law : Measure Ω)‖ ≤
          ∫ w, ‖F (C.untruncatedPath w) - F (C.truncatedPath w)‖ ∂(C.law : Measure Ω) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ w, A.indicator (fun _ => 2 * ‖F‖) w ∂(C.law : Measure Ω) :=
        integral_mono_ae (hIFU.sub hIFT).norm ((integrable_const _).indicator hA) hbound
      _ = 2 * ‖F‖ * (C.law : Measure Ω).real A := by
        rw [integral_indicator_const _ hA]
        simp only [smul_eq_mul, mul_comm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := 2 * ‖F‖ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := cutoffExit_probability_eventually_lt data hdata hA1 hA2 x T
    (ε / (2 * c)) (by positivity)
  have hεtrunc : ∀ᶠ n in atTop,
      dist (∫ p, F p ∂(truncatedProcessLaw data hdata n x T : Measure _))
        (∫ p, F p ∂((levyLocalLaw data x).map (DLoc.restrict T) : Measure _)) < ε / 2 :=
    (Metric.tendsto_nhds.1 htrunc) (ε / 2) (half_pos hε)
  filter_upwards [hεtrunc, eventually_ge_atTop N] with n hn hnN
  obtain ⟨Ω, mΩ, ⟨C⟩⟩ := exists_cutoffCoupling data hdata hA1 hA2 n x T
  let _ : MeasurableSpace Ω := mΩ
  have hs := hN n hnN Ω C
  have hcoef : 2 * ‖F‖ * (C.law : Measure Ω).real
      {w | C.exitTime w ≤ (T : ℝ≥0∞)} < ε / 2 := by
    calc
      2 * ‖F‖ * (C.law : Measure Ω).real {w | C.exitTime w ≤ (T : ℝ≥0∞)} ≤
          2 * ‖F‖ * (ε / (2 * c)) :=
        mul_le_mul_of_nonneg_left hs.le (by positivity)
      _ < c * (ε / (2 * c)) := by
        apply mul_lt_mul_of_pos_right _ (by positivity)
        dsimp [c]
        linarith [norm_nonneg F]
      _ = ε / 2 := by field_simp
  calc
    dist (∫ p, F p ∂(fixedHorizonProcessLaw data hdata hA1 hA2 n x T : Measure _))
        (∫ p, F p ∂((levyLocalLaw data x).map (DLoc.restrict T) : Measure _)) ≤
      dist (∫ p, F p ∂(fixedHorizonProcessLaw data hdata hA1 hA2 n x T : Measure _))
          (∫ p, F p ∂(truncatedProcessLaw data hdata n x T : Measure _)) +
        dist (∫ p, F p ∂(truncatedProcessLaw data hdata n x T : Measure _))
          (∫ p, F p ∂((levyLocalLaw data x).map (DLoc.restrict T) : Measure _)) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt ((hdiff n C).trans_lt hcoef).le hn
    _ = ε := by ring

/-- Existence and uniqueness of a local path law with exactly the selected fixed-horizon
restrictions, using the measurable compatible-path equivalence. -/
theorem exists_localProcessLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) :
    ∃! μ : ProbabilityMeasure DLoc, ∀ T : ℝ≥0,
      μ.map (DLoc.restrict T) = fixedHorizonProcessLaw data hdata hA1 hA2 n x T := by
  apply LogJumpApproximation.exists_unique_localProcessLaw
    (fun T => fixedHorizonProcessLaw data hdata hA1 hA2 n x T)
  exact (realLogJumpPathLaws data hdata hA1 hA2 n x).compatible

/-- The selected local untruncated path law. -/
noncomputable def localProcessLaw (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (n : ℕ) (x : ℝ) : ProbabilityMeasure DLoc :=
  Classical.choose (exists_localProcessLaw data hdata hA1 hA2 n x)

/-- Projective local-`J₁` convergence on `DLoc`: every fixed-horizon restriction converges. -/
def TendstoOnFixedHorizonRestrictions (μ : ℕ → ProbabilityMeasure DLoc)
    (μlimit : ProbabilityMeasure DLoc) : Prop :=
  ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (DLoc.restrict T)) atTop
    (𝓝 (μlimit.map (DLoc.restrict T)))

/-- Coupling bridge with the actual convergence premise made explicit. Measurability of `L n` and
`x₀` is required because `ProbabilityMeasure.map` returns a fixed Dirac mass for non-AEMeasurable
maps. The statement and proof obligation accompany `TendstoOnFixedHorizonRestrictions` in `LogJumpGenerator`;
the use of path types places them outside the scalar interface. Its
`hlocal` premise requires every index; the canonical construction uses the direct eventual adapter.
No arbitrary law selectors. -/
theorem restrictedPathLaw_tendsto_of_coupling {μ : ℕ → ProbabilityMeasure DLoc}
    {μlimit : ProbabilityMeasure DLoc} (hcvL : TendstoOnFixedHorizonRestrictions μ μlimit)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μC : (n : ℕ) → ProbabilityMeasure (Ω n)) (L : (n : ℕ) → Ω n → DLoc)
    (hL : ∀ n, Measurable (L n)) (hlocal : ∀ n, (μC n).map (L n) = μ n)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) (x₀ : Ω₀ → DLoc)
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = μlimit) :
    ∀ T : ℝ≥0, Tendsto
      (fun n => (μC n).map (fun w => DLoc.restrict T (L n w))) atTop
      (𝓝 (ν.map (fun w => DLoc.restrict T (x₀ w)))) := by
  intro T
  have hμ := hcvL T
  have hC : ∀ n, (μC n).map (fun w => DLoc.restrict T (L n w)) =
      (μ n).map (DLoc.restrict T) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hlocal n]
    exact (Measure.map_map (DLoc.measurable_restrict T) (hL n)).symm
  have hν : ν.map (fun w => DLoc.restrict T (x₀ w)) = μlimit.map (DLoc.restrict T) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [← hlimit]
    exact (Measure.map_map (DLoc.measurable_restrict T) hx₀).symm
  simpa only [hC, hν] using hμ

/-- The selected local law has the selected fixed-horizon restrictions. -/
theorem localProcessLaw_restrict (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    (localProcessLaw data hdata hA1 hA2 n x).map (DLoc.restrict T) =
      fixedHorizonProcessLaw data hdata hA1 hA2 n x T := by
  exact (Classical.choose_spec
    (exists_localProcessLaw data hdata hA1 hA2 n x)).1 T

/-- [BertoinKortchemski2016] `prop:cvL` in projective local-`J₁` form, for every real start. -/
theorem tendstoOnFixedHorizonRestrictions_localProcessLaw_levyLocalLaw (data : LogJumpGeneratorData) (hdata : data.Valid)
    (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (x : ℝ) :
    TendstoOnFixedHorizonRestrictions (fun n => localProcessLaw data hdata hA1 hA2 n x)
      (levyLocalLaw data x) := by
  intro T
  exact (fixedHorizonProcessLaw_tendsto_of_cutoff data hdata hA1 hA2 x T).congr'
    (Filter.Eventually.of_forall fun n =>
      (localProcessLaw_restrict data hdata hA1 hA2 n x T).symm)

/-- At every positive index, the canonical lattice jump/holding and Lamperti-clock construction
identifies the coupled log path with the stopped local law of [BertoinKortchemski2016]. -/
theorem logPath_map_eq_stoppedLocalProcessLaw (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P data.a n) (M : ℕ) :
    ∀ n, 1 ≤ n → (C n).law.map ((C n).logPath M) =
      localProcessLaw (stoppedRateData data M) (valid_stoppedRateData data hdata M)
        (scaledJumpRatioVagueConvergence_stopped data hA1 M) (scaledTruncatedLogJumpMomentsConverge_stopped data hA2 M) n 0 := by
  intro n hn
  let d := stoppedRateData data M
  let hd := valid_stoppedRateData data hdata M
  let h₁ := scaledJumpRatioVagueConvergence_stopped data hA1 M
  let h₂ := scaledTruncatedLogJumpMomentsConverge_stopped data hA2 M
  apply (Classical.choose_spec (exists_localProcessLaw d hd h₁ h₂ n 0)).2
  intro T
  obtain ⟨F, hF, hlaw, htrans⟩ := (realLogJumpPathLaws d hd h₁ h₂ n 0).transport T
  apply ProbabilityMeasure.toMeasure_injective
  change (((C n).law : Measure _).map ((C n).logPath M)).map (DLoc.restrict T) =
    ((realLogJumpPathLaws d hd h₁ h₂ n 0).law T : Measure _)
  rw [Measure.map_map (DLoc.measurable_restrict T) ((C n).measurable_logPath M), hlaw]
  exact LogJumpApproximationLampertiTransport.map_restrict_eq_of_transport data hdata (C n) hn hpos M T
    (minimalCemeteryProcess d hd n 0) F hF htrans (minimalCemeteryProcess_nonexplosive d hd h₁ h₂ n 0 T)

/-- Restriction adapter: positive-index law identification with the stopped constructed process
gives exactly the `hrestricted` premise without assuming path convergence. -/
theorem logPath_restrict_tendsto (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P data.a n) (M : ℕ)
    (hident : ∀ n, 1 ≤ n → (C n).law.map ((C n).logPath M) =
      localProcessLaw (stoppedRateData data M) (valid_stoppedRateData data hdata M)
        (scaledJumpRatioVagueConvergence_stopped data hA1 M) (scaledTruncatedLogJumpMomentsConverge_stopped data hA2 M) n 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = levyLocalLaw data 0) :
    ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun w => DLoc.restrict T ((C n).logPath M w))) atTop
      (𝓝 (ν.map (fun w => DLoc.restrict T (x₀ w)))) := by
  intro T
  have hstopped : levyLocalLaw (stoppedRateData data M) 0 =
      levyLocalLaw data 0 := by
    apply levyLocalLaw_unique data hdata.2.2.2.2 0
    simpa only [IsLevyLocalLaw, logJumpLevyExponent, stoppedRateData] using
      levyLocalLaw_spec (stoppedRateData data M)
        (valid_stoppedRateData data hdata M).2.2.2.2 0
  have hlimit_map : (ν.map x₀).map (DLoc.restrict T) =
      ν.map (fun w => DLoc.restrict T (x₀ w)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (DLoc.measurable_restrict T) hx₀
  have hcv := tendstoOnFixedHorizonRestrictions_localProcessLaw_levyLocalLaw (stoppedRateData data M) (valid_stoppedRateData data hdata M)
    (scaledJumpRatioVagueConvergence_stopped data hA1 M) (scaledTruncatedLogJumpMomentsConverge_stopped data hA2 M) 0 T
  rw [hstopped, ← hlimit, hlimit_map] at hcv
  apply hcv.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hident n hn]
  exact Measure.map_map (DLoc.measurable_restrict T) ((C n).measurable_logPath M)

/-- The unconditional restriction adapter obtained from the canonical identification. -/
theorem logPath_restrict_tendsto_of_canonical (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (C : (n : ℕ) → LampertiCoupling (Ω n) data.P data.a n) (M : ℕ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : ProbabilityMeasure Ω₀) {x₀ : Ω₀ → DLoc}
    (hx₀ : Measurable x₀) (hlimit : ν.map x₀ = levyLocalLaw data 0) :
    ∀ T : ℝ≥0, Tendsto
      (fun n => (C n).law.map (fun w => DLoc.restrict T ((C n).logPath M w))) atTop
      (𝓝 (ν.map (fun w => DLoc.restrict T (x₀ w)))) := by
  exact logPath_restrict_tendsto data hdata hA1 hA2 C M
    (logPath_map_eq_stoppedLocalProcessLaw data hdata hA1 hA2 hpos C M)
    ν hx₀ hlimit

/-- Nonexplosion supplies the precise orbitwise nonsummability premise of the concrete coupling
constructor on infinite-absorption-time trajectories. -/
theorem orbitwise_nonsummable_inv_rates (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data)
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) : ∀ M i,
      ∀ᵐ trajectory ∂canonicalChainMeasure data.P i,
        extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M trajectory = ⊤ →
        ¬ Summable (fun k => (data.a (trajectory k))⁻¹) := by
  intro M i
  exact LogJumpApproximationOrbit.nonsummable_of_avoidance data hdata hpos M i
    (minimalCemeteryProcess data hdata i 0) (minimalCemeteryProcess_nonexplosive data hdata hA1 hA2 i 0)

end BGW.Probability.TimeChange

