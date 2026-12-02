/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.FellerCore
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevy

/-!
# Specialization of the Lévy supplier to [BertoinKortchemski2016]

This module translates the zero-start càdlàg law supplied by the general Lévy Feller core and
checks the characteristic-function specification used by [BertoinKortchemski2016].
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private theorem translated_hasIndepIncrements {μ : ProbabilityMeasure DLoc} (x : ℝ)
    (h : HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc)) :
    HasIndepIncrements (fun t (p : DLoc) => p.1 t)
      ((μ.map (Levy.levyTranslatePath x) : ProbabilityMeasure DLoc) : Measure DLoc) := by
  intro n t ht
  let d : Fin n → DLoc → ℝ := fun i p => p.1 (t i.succ) - p.1 (t i.castSucc)
  change iIndepFun d (Measure.map (Levy.levyTranslatePath x) (μ : Measure DLoc))
  have hd (i : Fin n) : Measurable (d i) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  have hmap : Measurable (Levy.levyTranslatePath x) := Levy.measurable_levyTranslatePath x
  have hjoint : Measurable (fun p (i : Fin n) => d i p) := measurable_pi_iff.mpr hd
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hd i).aemeasurable)).2
  calc
    (Measure.map (Levy.levyTranslatePath x) (μ : Measure DLoc)).map
        (fun p (i : Fin n) => d i p) =
        (μ : Measure DLoc).map (fun p (i : Fin n) =>
          d i (Levy.levyTranslatePath x p)) := Measure.map_map hjoint hmap
    _ = (μ : Measure DLoc).map (fun p (i : Fin n) => d i p) := by
      congr 1
      funext p i
      exact Levy.levyTranslatePath_sub x p _ _
    _ = Measure.pi (fun i => (μ : Measure DLoc).map (d i)) :=
      iIndepFun.map_fun_eq_pi_map (fun i => (hd i).aemeasurable) (h n t ht)
    _ = Measure.pi (fun i =>
        (Measure.map (Levy.levyTranslatePath x) (μ : Measure DLoc)).map (d i)) := by
      congr 1
      funext i
      rw [Measure.map_map (hd i) hmap]
      congr 1
      funext p
      exact (Levy.levyTranslatePath_sub x p _ _).symm

/-- A translated convolution law has the [BertoinKortchemski2016] characteristic specification. -/
theorem translated_levyLocalLaw_spec (data : LogJumpGeneratorData) (x : ℝ)
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure DLoc)
    (hμ : Levy.IsCadlagConvolutionLaw ν μ)
    (hexp : Levy.HasLevyExponent ⟨data.b, data.σ, data.Pi⟩ ν) :
    IsLevyLocalLaw data x (μ.map (Levy.levyTranslatePath x)) := by
  let μx : ProbabilityMeasure DLoc := μ.map (Levy.levyTranslatePath x)
  refine ⟨?_, translated_hasIndepIncrements x hμ.2.1, ?_⟩
  · change Measure.map (DLoc.eval 0)
      (Measure.map (Levy.levyTranslatePath x) (μ : Measure DLoc)) = Measure.dirac x
    calc
      _ = (μ : Measure DLoc).map (DLoc.eval 0 ∘ Levy.levyTranslatePath x) :=
        Measure.map_map (DLoc.measurable_eval 0) (Levy.measurable_levyTranslatePath x)
      _ = (μ : Measure DLoc).map (fun p => x + p.1 0) := rfl
      _ = ((μ : Measure DLoc).map (DLoc.eval 0)).map (fun y => x + y) :=
        (Measure.map_map (measurable_const.add measurable_id)
          (DLoc.measurable_eval 0)).symm
      _ = Measure.dirac x := by rw [hμ.1]; simp
  · intro s t hst u
    have hmaps : ((μx : Measure DLoc).map (fun p => p.1 t - p.1 s)) =
        (ν (t - s) : Measure ℝ) := by
      change Measure.map (fun p : DLoc => p.1 t - p.1 s)
        (Measure.map (Levy.levyTranslatePath x) (μ : Measure DLoc)) = (ν (t - s) : Measure ℝ)
      calc
        _ = (μ : Measure DLoc).map (fun p =>
            (Levy.levyTranslatePath x p).1 t - (Levy.levyTranslatePath x p).1 s) :=
          Measure.map_map ((DLoc.measurable_eval t).sub (DLoc.measurable_eval s))
            (Levy.measurable_levyTranslatePath x)
        _ = (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) := by
          congr 1
          funext p
          exact Levy.levyTranslatePath_sub x p s t
        _ = (ν (t - s) : Measure ℝ) := hμ.2.2 s t hst
    rw [hmaps, hexp]
    rfl

/-- The zero-start convolution law, translated to `x`, has the required specification of
[BertoinKortchemski2016]. -/
theorem exists_levyLocalLaw_of_fellerCore (data : LogJumpGeneratorData)
    (hdata : validLevyData data) (x : ℝ) : ∃ μ, IsLevyLocalLaw data x μ := by
  let triple : Levy.RealLevyTriple := ⟨data.b, data.σ, data.Pi⟩
  have htriple : Levy.IsValidRealLevyTriple triple := hdata
  obtain ⟨ν, hsg, hexp⟩ := Levy.exists_levy_convolution_semigroup triple htriple
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hgen, hP⟩ :=
    Levy.exists_levyFellerCore triple htriple ν hsg hexp
  exact ⟨μ.map (Levy.levyTranslatePath x),
    translated_levyLocalLaw_spec data x ν μ hμ hexp⟩

end LogJumpApproximation
end BGW.Probability.TimeChange
