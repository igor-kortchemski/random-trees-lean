/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxJointChain
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxSharedPrefix
import all BGW.Probability.JumpHoldAuxClock
import BGW.Probability.TimeChange.LogJumpGeneratorAuxJump
import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoffLaw
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoff

/-!
# Real path transports of coupled minimal jump-and-hold processes
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange.LogJumpApproximationSharedPaths

open BGW.Skorokhod LogJumpApproximationJointChain LogJumpApproximationSharedPrefix

private abbrev Source := (ℕ → WithTop ℝ × WithTop ℝ) × (ℕ → ℝ)

private theorem exists_sharedPaths {data d : LogJumpGeneratorData} {n : ℕ} {x R : ℝ}
    (Q : MinimalCemeteryProcess data n x) (P : MinimalCemeteryProcess d n x) (T : ℝ≥0)
    (F G : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (hFeval : ∀ᵐ p ∂(Q.law T : Measure _), ∀ t, F p t = (p.1 t).recTopCoe 0 id)
    (hGeval : ∀ᵐ p ∂(P.law T : Measure _), ∀ t, G p t = (p.1 t).recTopCoe 0 id)
    (hno : ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))), ∀ t, p.1 t ≠ ⊤)
    (hq : ∀ y, cemeteryRate data n y ≠ ⊤) (hr : ∀ y, cemeteryRate d n y ≠ ⊤)
    (hrows : ∀ y : WithTop ℝ, |y.recTopCoe 0 id| ≤ R →
      Q.jumpKernel y = P.jumpKernel y ∧ cemeteryRate data n y = cemeteryRate d n y) :
    ∃ (μ : ProbabilityMeasure Source) (X Y : Source → D (T : ℝ) ℝ),
      Measurable X ∧ Measurable Y ∧
      (μ : Measure Source).map X = (Q.law T : Measure _).map F ∧
      (μ : Measure Source).map Y = (P.law T : Measure _).map G ∧
      ∀ᵐ w ∂(μ : Measure Source), ∀ t : Icc (0 : ℝ) (T : ℝ),
        ENNReal.ofReal t.1 ≤ cutoffExit R (X w) → Y w t = X w t := by
  let U : Set (WithTop ℝ) := {y | |y.recTopCoe 0 id| ≤ R}
  have hU : MeasurableSet U :=
    measurableSet_le (continuous_abs.measurable.comp (WithTop.measurable_untopD 0)) measurable_const
  let _ := Q.jumpKernel_markov
  let _ := P.jumpKernel_markov
  obtain ⟨ν, hν₁, hν₂, hν⟩ := exists_jointChain Q.jumpKernel P.jumpKernel hU
    (fun y hy => (hrows y hy).1) (x : WithTop ℝ)
  let _ : IsProbabilityMeasure iidUnitExponentialLaw :=
    JumpHold.isProbabilityMeasure_unitExponentialLaw
  let μ : ProbabilityMeasure Source := ⟨(ν : Measure _).prod iidUnitExponentialLaw, inferInstance⟩
  let pr₁ : Source → (ℕ → WithTop ℝ) × (ℕ → ℝ) :=
    Prod.map (fun z j => (z j).1) id
  let pr₂ : Source → (ℕ → WithTop ℝ) × (ℕ → ℝ) :=
    Prod.map (fun z j => (z j).2) id
  have hpr₁ : Measurable pr₁ := by dsimp only [pr₁]; fun_prop
  have hpr₂ : Measurable pr₂ := by dsimp only [pr₂]; fun_prop
  have hm₁ : MeasurePreserving pr₁ (μ : Measure Source)
      ((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (x : WithTop ℝ)).prod
        iidUnitExponentialLaw) := by
    refine ⟨hpr₁, ?_⟩
    change ((ν : Measure _).prod iidUnitExponentialLaw).map pr₁ = _
    dsimp only [pr₁]
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    exact congrArg (fun η : Measure (ℕ → WithTop ℝ) => η.prod iidUnitExponentialLaw) hν₁
  have hm₂ : MeasurePreserving pr₂ (μ : Measure Source)
      ((canonicalCemeteryChainLaw P.jumpKernel P.jumpKernel_markov (x : WithTop ℝ)).prod
        iidUnitExponentialLaw) := by
    refine ⟨hpr₂, ?_⟩
    change ((ν : Measure _).prod iidUnitExponentialLaw).map pr₂ = _
    dsimp only [pr₂]
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    exact congrArg (fun η : Measure (ℕ → WithTop ℝ) => η.prod iidUnitExponentialLaw) hν₂
  have hQc : MeasurePreserving (Q.path T ∘ pr₁) (μ : Measure Source) (Q.law T : Measure _) :=
    (⟨Q.measurable_path T, (Q.law_eq T).symm⟩ : MeasurePreserving (Q.path T) _ _).comp hm₁
  have hPc : MeasurePreserving (P.path T ∘ pr₂) (μ : Measure Source) (P.law T : Measure _) :=
    (⟨P.measurable_path T, (P.law_eq T).symm⟩ : MeasurePreserving (P.path T) _ _).comp hm₂
  refine ⟨μ, F ∘ Q.path T ∘ pr₁, G ∘ P.path T ∘ pr₂, hF.comp hQc.measurable,
    hG.comp hPc.measurable, (Measure.map_map hF hQc.measurable).symm.trans
      (congrArg (Measure.map F) hQc.map_eq), (Measure.map_map hG hPc.measurable).symm.trans
      (congrArg (Measure.map G) hPc.map_eq), ?_⟩
  have hpos : ∀ᵐ e ∂iidUnitExponentialLaw, ∀ i, 0 < e i := JumpHold.ae_expClocks_pos
  have hclock : ∀ᵐ w ∂(μ : Measure Source), ∀ i, 0 < w.2 i :=
    (Measure.quasiMeasurePreserving_snd (μ := (ν : Measure (ℕ → WithTop ℝ × WithTop ℝ)))
      (ν := iidUnitExponentialLaw)).ae hpos
  filter_upwards [
    Measure.quasiMeasurePreserving_fst (ν := iidUnitExponentialLaw) |>.ae hν,
    hclock,
    hm₁.quasiMeasurePreserving.ae (Q.path_eval T),
    hm₂.quasiMeasurePreserving.ae (P.path_eval T),
    hQc.quasiMeasurePreserving.ae hFeval, hPc.quasiMeasurePreserving.ae hGeval,
    hQc.quasiMeasurePreserving.ae hno] with w hw he hQ hP hXu hYu hfinite
  let z := (pr₁ w).1
  let v := (pr₂ w).1
  have hzero : z 0 = v 0 := by
    change (w.1 0).1 = (w.1 0).2
    rw [hw.1]
  have hstep j (hj : z j = v j) (hsafe : |(z j).recTopCoe 0 id| ≤ R) :
      cemeteryRate data n (z j) = cemeteryRate d n (v j) ∧ z (j + 1) = v (j + 1) :=
    ⟨hj ▸ (hrows (z j) hsafe).2, hw.2 j ⟨hj, hsafe⟩⟩
  have hp (s : Icc (0 : ℝ) (T : ℝ)) : (F ∘ Q.path T ∘ pr₁) w s =
      (minimalCemeteryPathValue z (cemeteryRate data n) w.2 s.1).recTopCoe 0 id :=
    (hXu s).trans (congrArg (WithTop.untopD (0 : ℝ)) (hQ s))
  have hfin (s : Icc (0 : ℝ) (T : ℝ)) :
      minimalCemeteryPathValue z (cemeteryRate data n) w.2 s.1 ≠ ⊤ := by
    intro htop
    exact hfinite s ((hQ s).trans htop)
  intro t ht
  have hsame := sharedPrefix_through_exit ((F ∘ Q.path T ∘ pr₁) w) z v
    (cemeteryRate data n) (cemeteryRate d n) w.2 hzero he
    (fun j => hq (z j)) (fun j => hr (v j)) hstep hp hfin t ht
  exact (hYu t).trans
    ((congrArg (WithTop.untopD (0 : ℝ)) ((hP t).trans hsame)).trans (hp t).symm)

open LogJumpApproximation LogJumpApproximationCutoff LogJumpApproximationCutoffLaw

private theorem exists_sharedCutoffPaths {data : LogJumpGeneratorData} (hdata : data.Valid)
    {n : ℕ} {x : ℝ} (Q : MinimalCemeteryProcess data n x) (T : ℝ≥0)
    (F G : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ)
    (hF : Measurable F) (hG : Measurable G)
    (hFeval : ∀ᵐ p ∂(Q.law T : Measure _), ∀ t, F p t = (p.1 t).recTopCoe 0 id)
    (hGeval : ∀ᵐ p ∂((cutoffMinimalProcess data hdata n x).law T : Measure _),
      ∀ t, G p t = (p.1 t).recTopCoe 0 id)
    (hno : ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))), ∀ t, p.1 t ≠ ⊤) :
    ∃ (μ : ProbabilityMeasure Source) (X Y : Source → D (T : ℝ) ℝ),
      Measurable X ∧ Measurable Y ∧
      (μ : Measure Source).map X = (Q.law T : Measure _).map F ∧
      (μ : Measure Source).map Y = ((cutoffMinimalProcess data hdata n x).law T : Measure _).map G ∧
      ∀ᵐ w ∂(μ : Measure Source), ∀ t : Icc (0 : ℝ) (T : ℝ),
        ENNReal.ofReal t.1 ≤ cutoffExit (Real.log n) (X w) → Y w t = X w t := by
  let _ : IsMarkovKernel data.P := hdata.1
  let _ : IsMarkovKernel (cutoffData data n).P := hdata.1
  have hrate (d : LogJumpGeneratorData) [IsMarkovKernel d.P] (z : WithTop ℝ) :
      cemeteryRate d n z ≠ ⊤ := by
    by_cases hq : cemeteryRate d n z = 0
    · simp [hq]
    · exact cemeteryRate_ne_top_of_le (bounded_cemeteryRate d n) hq
  apply exists_sharedPaths Q (cutoffMinimalProcess data hdata n x) T F G hF hG
    hFeval hGeval hno (hrate data) (hrate (cutoffData data n))
  intro z hz
  induction z using WithTop.recTopCoe with
  | top =>
      have hq (d : LogJumpGeneratorData) : cemeteryRate d n ⊤ = 0 := by
        simp [cemeteryRate, cemeteryJumpMeasure]
      rw [Q.jumpKernel_apply, (cutoffMinimalProcess data hdata n x).jumpKernel_apply,
        hq data, hq (cutoffData data n)]
      simp
  | coe y =>
      have hy : y ≤ Real.log n := (le_abs_self y).trans hz
      exact ⟨normalizedKernel_eq_cutoff_of_le_log data hdata n Q hy,
        congrArg (fun m : Measure (WithTop ℝ) => m univ)
          (jumpMeasure_eq_cutoff_of_le_log data n y hy)⟩

end BGW.Probability.TimeChange.LogJumpApproximationSharedPaths
