/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Levy.FellerCore
import BGW.Probability.CompoundPoisson
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Narrow outside consumer for the Lévy Feller core. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Levy

open BGW.Skorokhod BGW.Probability.Feller

private noncomputable def acceptanceZeroTriple : RealLevyTriple := ⟨0, 0, 0⟩

private noncomputable def acceptanceDriftTriple : RealLevyTriple := ⟨1, 0, 0⟩

private noncomputable def acceptanceZeroLaw : ℝ≥0 → ProbabilityMeasure ℝ :=
  fun _ => diracProba 0

private noncomputable def acceptanceDriftLaw : ℝ≥0 → ProbabilityMeasure ℝ :=
  fun t => diracProba t

private theorem acceptanceZeroLaw_hsg :
    IsContinuousConvolutionSemigroup acceptanceZeroLaw := by
  refine ⟨rfl, ?_, continuous_const⟩
  intro s t
  change Measure.dirac (0 : ℝ) = (Measure.dirac (0 : ℝ)).conv (Measure.dirac 0)
  rw [Measure.dirac_conv_dirac, add_zero]

private theorem acceptanceDriftLaw_hsg :
    IsContinuousConvolutionSemigroup acceptanceDriftLaw := by
  refine ⟨rfl, ?_, continuous_diracProba.comp NNReal.continuous_coe⟩
  intro s t
  change Measure.dirac ((s + t : ℝ≥0) : ℝ) = (Measure.dirac (s : ℝ)).conv (Measure.dirac t)
  rw [Measure.dirac_conv_dirac, NNReal.coe_add]

private theorem acceptanceZeroLaw_hexp :
    HasLevyExponent acceptanceZeroTriple acceptanceZeroLaw := by
  intro t u
  change charFun (Measure.dirac (0 : ℝ)) u = _
  simp [acceptanceZeroTriple, levyExponent]

private theorem acceptanceDriftLaw_hexp :
    HasLevyExponent acceptanceDriftTriple acceptanceDriftLaw := by
  intro t u
  change charFun (Measure.dirac (t : ℝ)) u = _
  rw [charFun_dirac]
  simp [acceptanceDriftTriple, levyExponent]
  ring_nf

private noncomputable def acceptanceZeroPath : DLoc :=
  ⟨fun _ => 0, IsCadlag.const⟩

private noncomputable def acceptanceDriftPath : DLoc :=
  ⟨fun t => t, NNReal.continuous_coe.isCadlag⟩

private theorem acceptance_ae_of_map_eq_dirac {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] {μ : Measure Ω} {f : Ω → β}
    (hf : Measurable f) {a : β} (h : μ.map f = Measure.dirac a) : f =ᵐ[μ] fun _ => a := by
  apply (ae_map_iff hf.aemeasurable (measurableSet_singleton a)).mp
  rw [h]
  exact (ae_dirac_iff (measurableSet_singleton a)).2 rfl

private theorem acceptance_law_eq_dirac (μ : ProbabilityMeasure DLoc) (ρ : DLoc)
    (hzero : (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0)
    (hind : HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc))
    (hinc : ∀ t, (μ : Measure DLoc).map (fun p => p.1 t - p.1 0) =
      Measure.dirac (ρ.1 t)) : μ = diracProba ρ := by
  have heval (t : ℝ≥0) : (fun p : DLoc => p.1 t) =ᵐ[(μ : Measure DLoc)] fun _ => ρ.1 t := by
    have h0 : (fun p : DLoc => p.1 0) =ᵐ[(μ : Measure DLoc)] fun _ => 0 :=
      acceptance_ae_of_map_eq_dirac (DLoc.measurable_eval 0) hzero
    have hi : (fun p : DLoc => p.1 0) ⟂ᵢ[(μ : Measure DLoc)]
        (fun p : DLoc => p.1 t - p.1 0) :=
      hind.indepFun_eval_sub (r := 0) (s := 0) (t := t) le_rfl t.2 h0
    have hp := hi.map_prod_eq_prod_map_map (DLoc.measurable_eval 0).aemeasurable
      ((DLoc.measurable_eval t).sub (DLoc.measurable_eval 0)).aemeasurable
    have hpdirac : (μ : Measure DLoc).map (fun p : DLoc => (p.1 0, p.1 t - p.1 0)) =
        Measure.dirac (0, ρ.1 t) := by
      erw [hp, hzero, hinc t, Measure.dirac_prod_dirac]
    have hpae := acceptance_ae_of_map_eq_dirac
      ((DLoc.measurable_eval 0).prodMk
        ((DLoc.measurable_eval t).sub (DLoc.measurable_eval 0))) hpdirac
    filter_upwards [hpae] with p hp
    have hp0 : p.1 0 = 0 := congrArg Prod.fst hp
    have hpt : p.1 t - p.1 0 = ρ.1 t := congrArg Prod.snd hp
    rw [hp0, sub_zero] at hpt
    exact hpt
  apply ProbabilityMeasure.toMeasure_injective
  apply DLoc.measure_ext_of_restrict
  intro n
  let P : ProbabilityMeasure (D (((n : ℝ≥0) : ℝ)) ℝ) := μ.map (DLoc.restrict (n : ℝ≥0))
  let Q : ProbabilityMeasure (D (((n : ℝ≥0) : ℝ)) ℝ) := (diracProba ρ).map (DLoc.restrict (n : ℝ≥0))
  suffices P = Q by exact congrArg ProbabilityMeasure.toMeasure this
  apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ (by positivity)
    (Set.mem_univ _)
  intro s _hs
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure DLoc).map (DLoc.restrict (n : ℝ≥0))).map
    (fun q : D (((n : ℝ≥0) : ℝ)) ℝ => fun t : s => q t) =
    ((Measure.dirac ρ).map (DLoc.restrict (n : ℝ≥0))).map
      (fun q : D (((n : ℝ≥0) : ℝ)) ℝ => fun t : s => q t)
  have hm : Measurable (fun q : D (((n : ℝ≥0) : ℝ)) ℝ => fun t : s => q t) :=
    Measurable.of_eval fun t => BGW.Skorokhod.measurable_eval t.1
  erw [Measure.map_map hm (DLoc.measurable_restrict _), Measure.map_map hm
    (DLoc.measurable_restrict _)]
  have hq : ∀ᵐ q ∂(μ : Measure DLoc), ∀ t : s,
      q.1 ⟨t.1.1, t.1.2.1⟩ = ρ.1 ⟨t.1.1, t.1.2.1⟩ := by
    rw [MeasureTheory.ae_all_iff]
    exact fun t => heval ⟨t.1.1, t.1.2.1⟩
  have hfun : (fun q : DLoc => fun t : s => q.1 ⟨t.1.1, t.1.2.1⟩) =ᵐ[(μ : Measure DLoc)]
      fun _ => fun t : s => ρ.1 ⟨t.1.1, t.1.2.1⟩ := by
    filter_upwards [hq] with q hq
    exact funext hq
  simp only [Function.comp_def, DLoc.restrict]
  change (μ : Measure DLoc).map (fun q : DLoc => fun t : s =>
    q.1 ⟨t.1.1, t.1.2.1⟩) = (Measure.dirac ρ).map (fun q : DLoc => fun t : s =>
      q.1 ⟨t.1.1, t.1.2.1⟩)
  calc
    _ = (μ : Measure DLoc).map (fun _ : DLoc => fun t : s =>
      ρ.1 ⟨t.1.1, t.1.2.1⟩) := Measure.map_congr hfun
    _ = Measure.dirac (fun t : s => ρ.1 ⟨t.1.1, t.1.2.1⟩) := by simp
    _ = (Measure.dirac ρ).map (fun q : DLoc => fun t : s =>
      q.1 ⟨t.1.1, t.1.2.1⟩) := (Measure.map_dirac'
        (Measurable.of_eval fun t : s => DLoc.measurable_eval _) ρ).symm

private noncomputable def acceptanceBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def acceptanceTest : C₀(ℝ, ℝ) :=
  ⟨⟨acceptanceBump, (acceptanceBump.contDiff (n := 1)).continuous⟩,
    acceptanceBump.hasCompactSupport.is_zero_at_infty⟩

private theorem acceptanceTest_mem : (acceptanceTest : ℝ → ℝ) ∈ levyTestSet := by
  change ContDiff ℝ ∞ (acceptanceBump : ℝ → ℝ) ∧ HasCompactSupport (acceptanceBump : ℝ → ℝ)
  exact ⟨acceptanceBump.contDiff, acceptanceBump.hasCompactSupport⟩

private theorem acceptanceTest_zero : acceptanceTest 0 = 1 := by
  change acceptanceBump 0 = 1
  exact acceptanceBump.one_of_mem_closedBall (x := 0) (by simp [acceptanceBump])

private theorem acceptanceTest_two : acceptanceTest 2 = 0 := by
  change acceptanceBump 2 = 0
  apply acceptanceBump.zero_of_le_dist
  norm_num [acceptanceBump, Real.dist_eq]

private noncomputable def acceptanceTent : C₀(ℝ, ℝ) := by
  let f : ℝ → ℝ := fun x => max (1 - |x|) 0
  have hc : Continuous f := (continuous_const.sub continuous_abs).max continuous_const
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    intro x hx
    have hx' : 1 < |x| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith : x < 0)]
        linarith
      · rw [abs_of_pos (by linarith : 0 < x)]
        exact hx
    exact max_eq_right (by linarith)
  exact ⟨⟨f, hc⟩, hs.is_zero_at_infty⟩

private theorem acceptanceTent_apply (x : ℝ) : acceptanceTent x = max (1 - |x|) 0 := rfl

example : ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (μ : ProbabilityMeasure DLoc) (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
    μ = diracProba acceptanceZeroPath ∧
    (∀ x, (P 1).pathLaw x =
      diracProba (DLoc.restrict 1 (levyTranslatePath x acceptanceZeroPath))) ∧
    acceptanceTest ∈ levyCore ∧ acceptanceTest ≠ 0 ∧
    (∀ x, S.op 0 acceptanceTest x = acceptanceTest x ∧
      S.op 1 acceptanceTest x = acceptanceTest x) ∧
    S.op 1 acceptanceTest 0 = acceptanceTest 0 ∧
    S.op 1 acceptanceTest 1 = acceptanceTest 1 ∧
    (∀ x, A acceptanceTest x = 0) ∧ A acceptanceTest 0 = 0 ∧ A acceptanceTest 1 = 0 := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore acceptanceZeroTriple (by simp [acceptanceZeroTriple,
      IsValidRealLevyTriple]) acceptanceZeroLaw acceptanceZeroLaw_hsg acceptanceZeroLaw_hexp
  have hinc (t : ℝ≥0) : (μ : Measure DLoc).map (fun p => p.1 t - p.1 0) =
      Measure.dirac (acceptanceZeroPath.1 t) := by
    simpa [acceptanceZeroLaw, acceptanceZeroPath, diracProba] using hμ.2.2 0 t t.2
  have hμpath : μ = diracProba acceptanceZeroPath :=
    acceptance_law_eq_dirac μ acceptanceZeroPath hμ.1 hμ.2.1 hinc
  have hrestrict (x : ℝ) : (P 1).pathLaw x =
      diracProba (DLoc.restrict 1 (levyTranslatePath x acceptanceZeroPath)) := by
    rw [hP 1 x, hμpath]
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac' (measurable_levyTranslateRestrict 1 x) acceptanceZeroPath
  have hmem : acceptanceTest ∈ levyCore :=
    mem_levyCore_of_mem_levyTestSet acceptanceTest acceptanceTest_mem
  have hne : acceptanceTest ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [acceptanceTest_zero] at h0
    norm_num at h0
  have hId (t : ℝ≥0) (x : ℝ) : S.op t acceptanceTest x = acceptanceTest x := by
    rw [hS]
    simp [acceptanceZeroLaw, diracProba]
  have hgen (x : ℝ) : A acceptanceTest x = 0 := by
    rw [hA acceptanceTest hmem x]
    simp [levyGenerator, acceptanceZeroTriple]
  exact ⟨S, A, μ, P, hμpath, hrestrict, hmem, hne, fun x => ⟨hId 0 x, hId 1 x⟩,
    hId 1 0, hId 1 1, hgen, hgen 0, hgen 1⟩

example : ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
    (μ : ProbabilityMeasure DLoc) (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
    μ = diracProba acceptanceDriftPath ∧
    (∀ x, (P 1).pathLaw x =
      diracProba (DLoc.restrict 1 (levyTranslatePath x acceptanceDriftPath))) ∧
    acceptanceTest ∈ levyCore ∧ acceptanceTest ≠ 0 ∧
    (∀ x, S.op 0 acceptanceTest x = acceptanceTest x ∧
      S.op 1 acceptanceTest x = acceptanceTest (x + 1)) ∧
    S.op 1 acceptanceTest (-1) = 1 ∧ S.op 1 acceptanceTest 1 = 0 ∧
    (∀ x, A acceptanceTest x = deriv acceptanceTest x) := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore acceptanceDriftTriple (by simp [acceptanceDriftTriple,
      IsValidRealLevyTriple]) acceptanceDriftLaw acceptanceDriftLaw_hsg acceptanceDriftLaw_hexp
  have hinc (t : ℝ≥0) : (μ : Measure DLoc).map (fun p => p.1 t - p.1 0) =
      Measure.dirac (acceptanceDriftPath.1 t) := by
    simpa [acceptanceDriftLaw, acceptanceDriftPath, diracProba] using hμ.2.2 0 t t.2
  have hμpath : μ = diracProba acceptanceDriftPath :=
    acceptance_law_eq_dirac μ acceptanceDriftPath hμ.1 hμ.2.1 hinc
  have hrestrict (x : ℝ) : (P 1).pathLaw x =
      diracProba (DLoc.restrict 1 (levyTranslatePath x acceptanceDriftPath)) := by
    rw [hP 1 x, hμpath]
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_dirac' (measurable_levyTranslateRestrict 1 x) acceptanceDriftPath
  have hmem : acceptanceTest ∈ levyCore :=
    mem_levyCore_of_mem_levyTestSet acceptanceTest acceptanceTest_mem
  have hne : acceptanceTest ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    rw [acceptanceTest_zero] at h0
    norm_num at h0
  have h0 (x : ℝ) : S.op 0 acceptanceTest x = acceptanceTest x := by
    rw [hS]
    simp [acceptanceDriftLaw, diracProba]
  have h1 (x : ℝ) : S.op 1 acceptanceTest x = acceptanceTest (x + 1) := by
    rw [hS]
    simp [acceptanceDriftLaw, diracProba]
  refine ⟨S, A, μ, P, hμpath, hrestrict, hmem, hne, fun x => ⟨h0 x, h1 x⟩, ?_, ?_,
    fun x => ?_⟩
  · rw [h1, neg_add_cancel, acceptanceTest_zero]
  · rw [h1, one_add_one_eq_two, acceptanceTest_two]
  · rw [hA acceptanceTest hmem x]
    simp [levyGenerator, acceptanceDriftTriple]

example : ∃ (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)) (u : ℕ → C₀(ℝ, ℝ)),
    (∀ k, u k ∈ levyCore) ∧ Tendsto u atTop (𝓝 acceptanceTent) ∧
    (∀ k, A (u k) = 0) ∧ Tendsto (fun k => A (u k)) atTop (𝓝 0) := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore acceptanceZeroTriple (by simp [acceptanceZeroTriple,
      IsValidRealLevyTriple]) acceptanceZeroLaw acceptanceZeroLaw_hsg acceptanceZeroLaw_hexp
  have hId (t : ℝ≥0) : S.op t acceptanceTent = acceptanceTent := by
    ext x
    rw [hS]
    simp [acceptanceZeroLaw, diracProba]
  have hpair : Tendsto (fun h : ℝ => h⁻¹ •
      (S.op h.toNNReal acceptanceTent - acceptanceTent)) (𝓝[>] 0) (𝓝 0) := by
    simp [hId]
  have hzero (f : C₀(ℝ, ℝ)) (hf : f ∈ levyCore) : A f = 0 := by
    ext x
    rw [hA f hf x]
    simp [levyGenerator, acceptanceZeroTriple]
  obtain ⟨u, hu, huf, huA⟩ := hcore.graph_dense acceptanceTent 0 hpair
  exact ⟨A, u, hu, huf, fun k => hzero (u k) (hu k), huA⟩

private noncomputable def acceptanceTimeZero : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) :=
  ⟨0, by norm_num, by norm_num⟩

private noncomputable def acceptanceTimeOne : Set.Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) :=
  ⟨1, by norm_num, by norm_num⟩

example : ∃ (S : C0FellerSemigroup ℝ) (μ : ProbabilityMeasure DLoc)
    (P : ∀ T : ℝ≥0, HasFellerPathLaw S (T := (T : ℝ))),
    ∀ x, (P 1).pathLaw x = μ.map (fun p => DLoc.restrict 1 (levyTranslatePath x p)) ∧
      (∫ _p : D ((1 : ℝ≥0) : ℝ) ℝ, (1 : ℝ) ∂((P 1).pathLaw x : Measure _)) = 1 ∧
      (∫ p : D ((1 : ℝ≥0) : ℝ) ℝ,
        acceptanceTest (p acceptanceTimeZero) ∂((P 1).pathLaw x : Measure _)) =
        acceptanceTest x ∧
      (∫ p : D ((1 : ℝ≥0) : ℝ) ℝ,
        acceptanceTest (p acceptanceTimeOne) ∂((P 1).pathLaw x : Measure _)) =
        acceptanceTest (x + 1) ∧
      (∫ p : D ((1 : ℝ≥0) : ℝ) ℝ,
        acceptanceTest (p acceptanceTimeZero) * acceptanceTest (p acceptanceTimeOne)
        ∂((P 1).pathLaw x : Measure _)) = acceptanceTest x * acceptanceTest (x + 1) := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore acceptanceDriftTriple (by simp [acceptanceDriftTriple,
      IsValidRealLevyTriple]) acceptanceDriftLaw acceptanceDriftLaw_hsg acceptanceDriftLaw_hexp
  refine ⟨S, μ, P, fun x => ⟨hP 1 x, ?_, ?_, ?_, ?_⟩⟩
  · have hc := (fellerMarkovCompatible_iff_cylinders S (P 1).pathLaw).mp
      (P 1).markov x [] [] rfl (by simp)
    simpa using hc
  · have hc := (fellerMarkovCompatible_iff_cylinders S (P 1).pathLaw).mp
      (P 1).markov x [acceptanceTimeZero] [acceptanceTest] rfl (List.pairwise_singleton _ _)
    simpa [acceptanceTimeZero, hS, acceptanceDriftLaw, diracProba] using hc
  · have hc := (fellerMarkovCompatible_iff_cylinders S (P 1).pathLaw).mp
      (P 1).markov x [acceptanceTimeOne] [acceptanceTest] rfl (List.pairwise_singleton _ _)
    simpa [acceptanceTimeOne, hS, acceptanceDriftLaw, diracProba] using hc
  · have h01 : acceptanceTimeZero ≤ acceptanceTimeOne := by
      change (0 : ℝ) ≤ 1
      exact zero_le_one
    have hordered : [acceptanceTimeZero, acceptanceTimeOne].Pairwise (· ≤ ·) := by
      exact List.pairwise_pair.mpr h01
    have hc := (fellerMarkovCompatible_iff_cylinders S (P 1).pathLaw).mp
      (P 1).markov x [acceptanceTimeZero, acceptanceTimeOne]
        [acceptanceTest, acceptanceTest] rfl hordered
    simpa [acceptanceTimeZero, acceptanceTimeOne, hS, acceptanceDriftLaw, diracProba] using hc


private theorem fixtureSemigroup {data : RealLevyTriple} {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hexp : HasLevyExponent data ν) : IsContinuousConvolutionSemigroup ν := by
  refine ⟨?_, ?_, ?_⟩
  · apply Measure.ext_of_charFun
    funext u
    rw [hexp 0 u]
    simp
  · intro s t
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_conv, hexp, hexp, hexp, ← Complex.exp_add]
    push_cast
    ring_nf
  · apply continuous_iff_seqContinuous.mpr
    intro seq x hseq
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro u
    simp only [Function.comp_apply]
    simp_rw [show ∀ t, charFun (ν t : Measure ℝ) u =
      Complex.exp ((t : ℝ) * levyExponent data u) from fun t => hexp t u]
    have hc : Continuous (fun t : ℝ≥0 => Complex.exp ((t : ℝ) * levyExponent data u)) := by
      fun_prop
    exact hc.continuousAt.tendsto.comp hseq

private def gaussianTriple : RealLevyTriple := ⟨0, 1, 0⟩

private noncomputable def gaussianLaw (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 t, inferInstance⟩

private theorem gaussianLaw_exponent : HasLevyExponent gaussianTriple gaussianLaw := by
  intro t u
  change charFun (gaussianReal 0 t) u = _
  rw [charFun_gaussianReal]
  congr 1
  simp [levyExponent, gaussianTriple]
  ring_nf

example : ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)),
    ∀ f ∈ levyCore, ∀ x,
      S.op 1 f x = (∫ y, f (x + y) ∂gaussianReal 0 1) ∧
      A f x = (1 / 2 : ℝ) * deriv (deriv f) x := by
  have hvalid : IsValidRealLevyTriple gaussianTriple := by
    simp [IsValidRealLevyTriple, gaussianTriple]
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore gaussianTriple hvalid gaussianLaw
      (fixtureSemigroup gaussianLaw_exponent) gaussianLaw_exponent
  refine ⟨S, A, fun f hf x => ⟨hS 1 f x, ?_⟩⟩
  rw [hA f hf x]
  simp [levyGenerator, gaussianTriple]

private theorem charFun_eq_integral (μ : Measure ℝ) (u : ℝ) :
    charFun μ u = ∫ y, Complex.exp (Complex.I * u * y) ∂μ := by
  rw [charFun_apply_real]
  congr 1
  funext y
  congr 1
  ring_nf

private theorem integrable_jumpExp (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (Complex.I * u * y)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp [Complex.norm_exp]

private theorem finite_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    IsFiniteMeasure (convPow μ k) := by
  induction k with
  | zero => rw [convPow_zero]; infer_instance
  | succ k ih => rw [convPow_succ]; infer_instance

private theorem charFun_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) (k : ℕ) :
    charFun (convPow μ k) u = charFun μ u ^ k := by
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
    have := finite_convPow μ k
    rw [convPow_succ, charFun_conv, ih, pow_succ]

private theorem charFun_compoundPoisson (J : FiniteMeasure ℝ) (u : ℝ) :
    charFun (compoundPoisson J : Measure ℝ) u =
      Complex.exp (∫ y, (Complex.exp (Complex.I * u * y) - 1) ∂(J : Measure ℝ)) := by
  have hi := integrable_jumpExp (compoundPoisson J : Measure ℝ) u
  rw [coe_compoundPoisson_eq_sum_convPow] at hi
  rw [charFun_eq_integral, coe_compoundPoisson_eq_sum_convPow, integral_sum_measure hi]
  have hterm (k : ℕ) :
      (∫ y, Complex.exp (Complex.I * u * y) ∂
        (ENNReal.ofReal (Real.exp (-(J.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (J : Measure ℝ) k)) =
        Complex.exp (-(J.mass : ℂ)) *
          (charFun (J : Measure ℝ) u ^ k / (k.factorial : ℂ)) := by
    rw [integral_smul_measure, ← charFun_eq_integral, charFun_convPow,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    ring_nf
  rw [tsum_congr hterm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp (charFun (J : Measure ℝ) u)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
    integral_sub (integrable_jumpExp _ _) (integrable_const 1)]
  have hmass : (∫ _ : ℝ, (1 : ℂ) ∂(J : Measure ℝ)) = (J.mass : ℂ) := by
    rw [integral_const]
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass, Complex.real_smul]
  rw [hmass, ← charFun_eq_integral]
  congr 1
  ring_nf

private noncomputable def atomTriple (a : ℝ) (c : ℝ≥0) : RealLevyTriple :=
  ⟨0, 0, c • Measure.dirac a⟩

private noncomputable def atomIntensity (a : ℝ) (c t : ℝ≥0) : FiniteMeasure ℝ :=
  ⟨t • (c • Measure.dirac a), inferInstance⟩

private theorem atomIntensity_coe (a : ℝ) (c t : ℝ≥0) :
    (atomIntensity a c t : Measure ℝ) = t • (c • Measure.dirac a) := rfl

private theorem atomTriple_valid (a : ℝ) (c : ℝ≥0)
    (h₀ : a ≠ 0) (h₁ : a ≠ -1) (h₂ : a ≠ 1) :
    IsValidRealLevyTriple (atomTriple a c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [atomTriple, Measure.dirac_apply', h₀]
  · simp [atomTriple, Measure.dirac_apply', h₁]
  · simp [atomTriple, Measure.dirac_apply', h₂]
  · exact (integrable_dirac (f := fun y : ℝ => min 1 (y ^ 2)) enorm_lt_top).smul_measure
      (by simp)

private noncomputable def largeJumpLaw (c t : ℝ≥0) : ProbabilityMeasure ℝ :=
  compoundPoisson (atomIntensity 2 c t)

private noncomputable def smallJumpLaw (c t : ℝ≥0) : ProbabilityMeasure ℝ :=
  compoundPoissonShift (atomIntensity (1 / 2) c t) (-((c : ℝ) * t / 2))

private theorem largeJumpLaw_exponent (c : ℝ≥0) :
    HasLevyExponent (atomTriple 2 c) (largeJumpLaw c) := by
  intro t u
  have ha : (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by norm_num
  rw [largeJumpLaw, charFun_compoundPoisson]
  unfold levyExponent
  simp only [atomIntensity_coe, atomTriple, NNReal.coe_zero, Complex.ofReal_zero, zero_pow
    (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, neg_zero, zero_add]
  simp [integral_smul_nnreal_measure, integral_dirac, ha, NNReal.smul_def, Complex.real_smul]

private theorem smallJumpLaw_exponent (c : ℝ≥0) :
    HasLevyExponent (atomTriple (1 / 2) c) (smallJumpLaw c) := by
  intro t u
  have ha : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [smallJumpLaw, coe_compoundPoissonShift, charFun_map_add_const,
    charFun_compoundPoisson, ← Complex.exp_add]
  unfold levyExponent
  simp only [atomIntensity_coe, atomTriple, NNReal.coe_zero, Complex.ofReal_zero, zero_pow
    (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, neg_zero, zero_add]
  simp only [integral_smul_nnreal_measure, integral_dirac, Set.indicator_of_mem ha,
    NNReal.smul_def, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_mul, Real.inner_apply]
  congr 1
  ring_nf

example (c : ℝ≥0) : ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)),
    (∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(largeJumpLaw c t : Measure ℝ)) ∧
    ∀ f ∈ levyCore, ∀ x, A f x = c * (f (x + 2) - f x) := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore (atomTriple 2 c) (atomTriple_valid 2 c
      (by norm_num) (by norm_num) (by norm_num)) (largeJumpLaw c)
      (fixtureSemigroup (largeJumpLaw_exponent c)) (largeJumpLaw_exponent c)
  refine ⟨S, A, hS, fun f hf x => ?_⟩
  have ha : (2 : ℝ) ∉ Icc (-1 : ℝ) 1 := by norm_num
  rw [hA f hf x]
  simp [levyGenerator, atomTriple, integral_smul_nnreal_measure, integral_dirac, ha,
    NNReal.smul_def]

example (c : ℝ≥0) : ∃ (S : C0FellerSemigroup ℝ) (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ)),
    (∀ t f x, S.op t f x = ∫ y, f (x + y) ∂(smallJumpLaw c t : Measure ℝ)) ∧
    ∀ f ∈ levyCore, ∀ x, A f x = c * (f (x + 1 / 2) - f x - deriv f x / 2) := by
  obtain ⟨S, A, μ, P, hμ, hS, hcore, hA, hP⟩ :=
    exists_levyFellerCore (atomTriple (1 / 2) c) (atomTriple_valid (1 / 2) c
      (by norm_num) (by norm_num) (by norm_num)) (smallJumpLaw c)
      (fixtureSemigroup (smallJumpLaw_exponent c)) (smallJumpLaw_exponent c)
  refine ⟨S, A, hS, fun f hf x => ?_⟩
  have ha : (2 : ℝ)⁻¹ ∈ Icc (-1 : ℝ) 1 := by norm_num
  rw [hA f hf x]
  simp [levyGenerator, atomTriple, integral_smul_nnreal_measure, integral_dirac,
    Set.indicator_of_mem ha, NNReal.smul_def, div_eq_mul_inv]

end BGW.Probability.Levy
