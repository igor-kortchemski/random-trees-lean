/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.Levy.CadlagLaw
public import BGW.Probability.Levy.Convolution
import all BGW.Probability.Levy.FellerCoreAuxCylinder
import all BGW.Probability.Levy.FellerCoreAuxDerivative
import all BGW.Probability.Levy.FellerCoreAuxGraph
public import BGW.Skorokhod.DLoc
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Feller semigroup and smooth graph core of a real Lévy process

The semigroup parameter lies in `ℝ≥0`. The convolution semigroup starts at `dirac 0`,
uses addition of independent increments, and is continuous in the weak topology on probability
measures. The Lévy compensator is `y` on `[-1, 1]`. The smooth core is the linear span of real
compactly supported infinitely differentiable tests in `C₀(ℝ, ℝ)`; its graph approximates
every pair in the full right-derivative graph. The zero triple gives the identity semigroup and
zero generator, while `(b, 0, 0)` gives translation at velocity `b` and generator `b f'`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy

open BGW.Skorokhod BGW.Probability.Feller

/-! ## General Feller semigroup, smooth graph core, and translated restrictions -/

/-- A zero-start càdlàg law with independent increments and the prescribed increment laws. -/
def IsCadlagConvolutionLaw (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure DLoc) : Prop :=
  (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0 ∧
    HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc) ∧
    ∀ s t, s ≤ t →
      (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) = (ν (t - s) : Measure ℝ)

/-- Infinitely differentiable compactly supported ordinary tests. -/
def levyTestSet : Set (ℝ → ℝ) := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}

/-- Smooth compactly supported elements of `C₀(ℝ, ℝ)`. -/
private def levyTestCore : Set C₀(ℝ, ℝ) := {f | (f : ℝ → ℝ) ∈ levyTestSet}

/-- The common smooth core: the linear span of compactly supported smooth tests. -/
@[no_expose]
def levyCore : Submodule ℝ C₀(ℝ, ℝ) := Submodule.span ℝ levyTestCore

/-- Every smooth compactly supported element of `C₀` belongs to the linear core. -/
theorem mem_levyCore_of_mem_levyTestSet (f : C₀(ℝ, ℝ))
    (hf : (f : ℝ → ℝ) ∈ levyTestSet) : f ∈ levyCore := by
  exact Submodule.subset_span hf

/-- Membership in the linear span preserves smoothness and compact support. -/
theorem mem_levyTestSet_of_mem_levyCore (f : C₀(ℝ, ℝ)) (hf : f ∈ levyCore) :
    (f : ℝ → ℝ) ∈ levyTestSet := by
  change ContDiff ℝ ∞ (f : ℝ → ℝ) ∧ HasCompactSupport (f : ℝ → ℝ)
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero =>
      refine ⟨contDiff_zero_fun, ?_⟩
      change HasCompactSupport (fun _ : ℝ => (0 : ℝ))
      exact HasCompactSupport.zero
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul c f _ hf => exact ⟨hf.1.const_smul c, hf.2.smul_left⟩

/-- The general integro-differential generator in the closed-unit-interval compensation
convention used by [BertoinKortchemski2016]. The intended arguments are a valid triple and
`f ∈ levyTestSet`; the main theorem uses the formula on
`levyCore`. Outside that domain, `deriv` and the Bochner integral retain their totalized values
(`deriv = 0` where no derivative exists, and integral zero for a nonintegrable integrand). The
graph-core fact is Sato's revised 2013 Theorem 31.5, cited by [BertoinKortchemski2016] under the
article-internal key `Sat13`. -/
noncomputable def levyGenerator (data : RealLevyTriple) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (data.σ : ℝ) ^ 2 * deriv (deriv f) x + data.b * deriv f x +
    ∫ y, (f (x + y) - f x -
      Set.indicator (Icc (-1) 1) (fun z => deriv f x * z) y) ∂data.Pi

/-- Left translation of a local càdlàg path by a deterministic real start. -/
def levyTranslatePath (x : ℝ) (p : DLoc) : DLoc :=
  ⟨fun t => x + p.1 t, IsCadlag.const.add p.2⟩

@[simp] theorem levyTranslatePath_apply (x : ℝ) (p : DLoc) (t : ℝ≥0) :
    (levyTranslatePath x p).1 t = x + p.1 t := rfl

theorem levyTranslatePath_sub (x : ℝ) (p : DLoc) (s t : ℝ≥0) :
    (levyTranslatePath x p).1 t - (levyTranslatePath x p).1 s = p.1 t - p.1 s := by
  simp

/-- Deterministic translation is measurable for the evaluation σ-algebra on `DLoc`. -/
theorem measurable_levyTranslatePath (x : ℝ) : Measurable (levyTranslatePath x) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (levyTranslatePath x)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
  intro t
  change MeasurableSpace.comap (fun p : DLoc => x + p.1 t) inferInstance ≤ _
  exact (measurable_const.add (DLoc.measurable_eval t)).comap_le

/-- Translation followed by restriction to a fixed horizon is measurable. -/
theorem measurable_levyTranslateRestrict (T : ℝ≥0) (x : ℝ) :
    Measurable (fun p => DLoc.restrict T (levyTranslatePath x p)) := by
  exact (DLoc.measurable_restrict T).comp (measurable_levyTranslatePath x)

private noncomputable def levyCoreGenerator (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (f : C₀(ℝ, ℝ))
    (hf : (f : ℝ → ℝ) ∈ levyTestSet) : C₀(ℝ, ℝ) := by
  let d2 : C₀(ℝ, ℝ) := {
    toFun := deriv (deriv (f : ℝ → ℝ))
    continuous_toFun := LevyFellerConstruction.continuous_secondDeriv_of_contDiff hf.1
    zero_at_infty' := hf.2.deriv.deriv.is_zero_at_infty }
  exact LevyFellerConstruction.generatorC0 data hdata hf.1 hf.2
    (fun z => f.toBCF.norm_coe_le_norm z) (fun z => d2.toBCF.norm_coe_le_norm z)

private theorem levyCoreGenerator_apply (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (f : C₀(ℝ, ℝ))
    (hf : (f : ℝ → ℝ) ∈ levyTestSet) (x : ℝ) :
    levyCoreGenerator data hdata f hf x = levyGenerator data f x := by
  unfold levyCoreGenerator
  change LevyFellerConstruction.generatorValue data (f : ℝ → ℝ) x = levyGenerator data f x
  rfl

private noncomputable def levyGeneratorMap (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (f : C₀(ℝ, ℝ)) : C₀(ℝ, ℝ) := by
  classical
  exact if hf : (f : ℝ → ℝ) ∈ levyTestSet then levyCoreGenerator data hdata f hf else 0

private theorem levyGeneratorMap_apply (data : RealLevyTriple)
    (hdata : IsValidRealLevyTriple data) (f : C₀(ℝ, ℝ))
    (hf : (f : ℝ → ℝ) ∈ levyTestSet) (x : ℝ) :
    levyGeneratorMap data hdata f x = levyGenerator data f x := by
  classical
  change (if hf : (f : ℝ → ℝ) ∈ levyTestSet then
    levyCoreGenerator data hdata f hf else 0) x = levyGenerator data f x
  rw [dite_eq_left hf]
  exact levyCoreGenerator_apply data hdata f hf x

private theorem conv_eq_map_prod_add (μ ν : Measure ℝ) :
    μ.conv ν = (μ.prod ν).map (fun p => p.1 + p.2) := rfl

private theorem exists_levyPathModel (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν) :
    ∃ (S : C0FellerSemigroup ℝ) (μ : ProbabilityMeasure DLoc)
      (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
      IsCadlagConvolutionLaw ν μ ∧
        (∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ)) ∧
        ∀ T x, (P T).pathLaw x =
          μ.map (fun p => DLoc.restrict T (levyTranslatePath x p)) := by
  let S := convolutionC0Semigroup ν hsg
  have hadd (s t : ℝ≥0) : (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2) :=
    (hsg.2.1 s t).trans (conv_eq_map_prod_add _ _)
  obtain ⟨μ, hzero, hind, hinc⟩ := exists_cadlag_convolution_law ν hsg.1 hadd hsg.2.2
  let F : ∀ T : ℝ≥0, ℝ × DLoc → D (T : ℝ) ℝ := fun T q =>
    DLoc.restrict T (levyTranslatePath q.1 q.2)
  have hF (T : ℝ≥0) : Measurable (F T) := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (F T) (inferInstance : MeasurableSpace (D (T : ℝ) ℝ)) ≤ _
    rw [measurableSpace_eq_iSup_comap_eval dense_univ T.coe_nonneg (Set.mem_univ _)]
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
    intro t _ht
    change MeasurableSpace.comap (fun q : ℝ × DLoc => q.1 + q.2.1 ⟨t.1, t.2.1⟩)
      inferInstance ≤ _
    exact (measurable_fst.add ((DLoc.measurable_eval _).comp measurable_snd)).comap_le
  have hFeval (T : ℝ≥0) (x : ℝ) (p : DLoc) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
      F T (x, p) t = x + p.1 t.1.toNNReal := by
    change x + p.1 ⟨t.1, t.2.1⟩ = x + p.1 t.1.toNNReal
    have ht : (⟨t.1, t.2.1⟩ : ℝ≥0) = t.1.toNNReal := by
      apply Subtype.ext
      exact (Real.coe_toNNReal _ t.2.1).symm
    rw [ht]
  let P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ)) := fun T => {
    horizon_nonneg := T.coe_nonneg
    pathLaw := LevyFellerConstruction.pathProbability μ (F T) (hF T)
    measurable_pathLaw := LevyFellerConstruction.measurable_pathProbability μ (F T) (hF T)
    start_law := LevyFellerConstruction.pathProbability_start μ (F T) (hF T) hzero (fun _ _ => rfl)
    markov := LevyFellerConstruction.markov_pathProbability ν hsg μ (F T) (hF T)
      (hFeval T) hzero hind hinc }
  have hP (T : ℝ≥0) (x : ℝ) : (P T).pathLaw x =
      μ.map (fun p => DLoc.restrict T (levyTranslatePath x p)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact LevyFellerConstruction.pathProbability_apply μ (F T) (hF T) x
  refine ⟨S, μ, P, ⟨hzero, hind, hinc⟩, ?_, hP⟩
  intro t f x
  exact convolutionC0Semigroup_apply ν hsg t f x

/-- The Lévy Feller-core construction. The hypotheses `hsg` and `hexp` separate the convolution
semigroup from its characteristic exponent. The semigroup has the exact convolution formula, the
full right-derivative graph has the smooth graph core, and the supplied path law at every fixed
horizon is the corresponding translated restriction of the zero-start càdlàg law. The final
equation and `(P T).markov` give ordered-cylinder compatibility;
`IsGeneratorCoreOn.graph_dense` covers every full generator graph pair, not only pairs already on
the core. The graph-core supplier is Sato's revised 2013 Theorem 31.5, cited by
[BertoinKortchemski2016] under the article-internal key `Sat13`. -/
theorem exists_levyFellerCore (data : RealLevyTriple) (hdata : IsValidRealLevyTriple data)
    (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hsg : IsContinuousConvolutionSemigroup ν)
    (hexp : HasLevyExponent data ν) :
    ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
      (μ : ProbabilityMeasure DLoc)
      (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
      IsCadlagConvolutionLaw ν μ ∧
        (∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(ν t : Measure ℝ)) ∧
        IsGeneratorCoreOn S A levyCore ∧
        (∀ f, f ∈ levyCore → ∀ x, A f x = levyGenerator data f x) ∧
        ∀ T x, (P T).pathLaw x =
          μ.map (fun p => DLoc.restrict T (levyTranslatePath x p)) := by
  obtain ⟨S, μ, P, hμ, hS, hP⟩ := exists_levyPathModel ν hsg
  let A := levyGeneratorMap data hdata
  refine ⟨S, A, μ, P, hμ, hS, ?_, ?_, hP⟩
  · have hform (f : C₀(ℝ, ℝ)) (hs : ContDiff ℝ ∞ (f : ℝ → ℝ))
        (hc : HasCompactSupport f) (x : ℝ) :
        A f x = LevyFellerConstruction.generatorValue data f x :=
      levyGeneratorMap_apply data hdata f ⟨hs, hc⟩ x
    have hgen (f : C₀(ℝ, ℝ)) (hs : ContDiff ℝ ∞ (f : ℝ → ℝ))
        (hc : HasCompactSupport f) : LevyFellerConstruction.IsGraphPair S f (A f) :=
      LevyFellerConstruction.generator_derivative data hdata ν hexp S hS hs hc (hform f hs hc)
    constructor
    · intro f hf
      obtain ⟨hs, hc⟩ := mem_levyTestSet_of_mem_levyCore f hf
      exact hgen f hs hc
    · intro f g hfg
      obtain ⟨u, hu, huf, hug⟩ := LevyFellerConstruction.generator_graph_dense data hdata S A ν hS hform hgen hfg
      exact ⟨u, fun n => mem_levyCore_of_mem_levyTestSet (u n) (hu n), huf, hug⟩
  · intro f hf x
    exact levyGeneratorMap_apply data hdata f (mem_levyTestSet_of_mem_levyCore f hf) x


end BGW.Probability.Levy
