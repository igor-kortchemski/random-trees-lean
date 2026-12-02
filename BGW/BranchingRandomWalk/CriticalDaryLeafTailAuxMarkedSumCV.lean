/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxMarkedSum
public import BGW.Probability.OneLargeJump.CauchyMarkedSum

/-!
# Tails of the marked exit sum at finite barrier

The marked exit sum `F_L = Σ_{u ∈ H(L)} e^{ρ (V(u) - L)} D(desc_u)` is a mixture of sums of
independent copies of the derivative-martingale limit `D` with the exit configuration as fixed
weights: by the stopping-line Laplace identity and the Laplace bridge of the Cauchy marked-sum
interface, `P(F_L > s)` is the average of the marked-sum tail over the configuration law
`ν_L = (P|_{H(L) > 0}) ∘ (criticalDaryExitConfig d L x)⁻¹`. The uniform convolution bound of
  that interface,
fed by a uniform second moment of the exit weight, gives
`|s P(F_L > s) - (1 / ρ) E W_L| ≤ ε P(H(L) > 0)` for all large `s`, simultaneously in `L`
([AidekonHuZindy2013], (7.20)--(7.24), with Lemma 16(i) at finite `L`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryLeafTailAux BGW.Probability.OneLargeJump

/-- The hitting event `{H(L) > 0}` is measurable. -/
private theorem measurableSet_absorbedAtLevel_ne_zero (d : ℕ) (_hd : 2 ≤ d) (L x : ℝ) :
    MeasurableSet {ω : ReproductionField | absorbedAtLevel L x ω ≠ 0} := by
  have hm : Measurable (fun ω : ReproductionField => absorbedAtLevel L x ω) := by
    have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_absorbedAtLevel L).comp hp
  exact (measurableSet_singleton 0).compl.preimage hm

/-- Off the hitting event the exit configuration is identically zero. -/
private theorem criticalDaryExitConfig_eq_zero_of_absorbedAtLevel_eq_zero (d : ℕ) (_hd : 2 ≤ d)
  {L x : ℝ} {ω : ReproductionField}
    (hω : absorbedAtLevel L x ω = 0) : criticalDaryExitConfig d L x ω = 0 := by
  rw [absorbedAtLevel_eq_tsum_indicator, ENNReal.tsum_eq_zero] at hω
  funext u
  have hu : ω ∉ upperExitEvent L x u := fun h => by
    have := hω u
    rw [Set.indicator_of_mem h, Pi.one_apply] at this
    exact one_ne_zero this
  rw [criticalDaryExitConfig, ite_eq_right hu, Pi.zero_apply]

/-- The marked-sum tail of the zero configuration vanishes at every threshold. -/
private theorem daryLeafTail_weightedMarkTail_zero {ι : Type*} (γ : Measure ℝ)
    [IsProbabilityMeasure γ] (s : ℝ) : weightedMarkTail γ (0 : ι → ℝ) s = 0 := by
  have hempty : {g : ι → ℝ | ENNReal.ofReal s < weightedMarkSum (0 : ι → ℝ) g} = ∅ := by
    ext g
    simp [weightedMarkSum]
  rw [weightedMarkTail, hempty, measureReal_empty]

/-- The mixture identity: for `0 ≤ x ≤ L` and every real `s`, the strict tail of the marked exit
sum is the expected marked-sum tail of independent copies of `D` with the exit configuration as
weights. -/
private theorem measure_lt_criticalDaryMarkedExitSum_eq (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0
  ≤ x) (hxL : x ≤ L) (s : ℝ) :
    fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | ENNReal.ofReal s <
      criticalDaryMarkedExitSum d hd L x ω} =
      ∫⁻ ω, ENNReal.ofReal (weightedMarkTail
        ((fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
          (criticalDaryDerivativeMartingaleLimit d hd))
        (criticalDaryExitConfig d L x ω) s) ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) :=
  measure_lt_eq_lintegral_weightedMarkTail_of_laplace
    (γ := (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
      (criticalDaryDerivativeMartingaleLimit d hd))
    (map_criticalDaryDerivativeMartingaleLimit_Iio_zero d hd)
      (measurable_criticalDaryMarkedExitSum d hd L x)
    (ae_criticalDaryMarkedExitSum_ne_top d hd hx hxL) (measurable_criticalDaryExitConfig d L x)
    (ae_unitWeights_criticalDaryExitConfig d hd hx hxL) (fun _ hr =>
      lintegral_exp_neg_criticalDaryMarkedExitSum d hd hx hxL hr) s

/-- The mixture identity on the configuration law: for `0 ≤ x ≤ L` and every real `s`, the real
strict tail of the marked exit sum is the integral of the marked-sum tail against
`ν_L = (P|_{H(L) > 0}) ∘ (criticalDaryExitConfig d L x)⁻¹`. -/
private theorem measureReal_lt_criticalDaryMarkedExitSum_eq_integral (d : ℕ) (hd : 2 ≤ d) {L x
  : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    (s : ℝ) :
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real {ω | ENNReal.ofReal s <
      criticalDaryMarkedExitSum d hd L x ω} =
      ∫ y, weightedMarkTail
        ((fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
          (criticalDaryDerivativeMartingaleLimit d hd)) y s
        ∂((fieldLaw (sharedShiftCriticalDaryLaw d hd)).restrict
          {ω | absorbedAtLevel L x ω ≠ 0}).map (criticalDaryExitConfig d L x) := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set γ := P.map (criticalDaryDerivativeMartingaleLimit d hd)
  set H := {ω : ReproductionField | absorbedAtLevel L x ω ≠ 0}
  have hH : MeasurableSet H := measurableSet_absorbedAtLevel_ne_zero d hd L x
  have hT : Measurable (fun y : Address → ℝ => weightedMarkTail γ y s) :=
    measurable_weightedMarkTail γ s
  have hind : (fun ω => ENNReal.ofReal (weightedMarkTail γ (criticalDaryExitConfig d L x ω) s)) =
      H.indicator (fun ω => ENNReal.ofReal (weightedMarkTail γ (criticalDaryExitConfig d L x ω)
        s)) := by
    funext ω
    by_cases hω : ω ∈ H
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      have h0 : absorbedAtLevel L x ω = 0 := by simpa [H] using hω
      rw [criticalDaryExitConfig_eq_zero_of_absorbedAtLevel_eq_zero d hd h0,
        daryLeafTail_weightedMarkTail_zero γ s,
        ENNReal.ofReal_zero]
  rw [measureReal_def, measure_lt_criticalDaryMarkedExitSum_eq d hd hx hxL s, hind,
    lintegral_indicator hH,
    ← lintegral_map hT.ennreal_ofReal (measurable_criticalDaryExitConfig d L x),
    integral_eq_lintegral_of_nonneg_ae (f := fun y => weightedMarkTail γ y s)
      (ae_of_all _ fun y => measureReal_nonneg) hT.aestronglyMeasurable]

/-- The uniform convolution at finite barrier: under the derivative-martingale tail, for every
family `𝓛` of barriers `L ≥ x ≥ 0` on which `E W_L² ≤ B P(H(L) > 0)`, and every `ε > 0`,
eventually in `s`, simultaneously for `L ∈ 𝓛`,
`|s P(F_L > s) - (1 / ρ) E W_L| ≤ ε P(H(L) > 0)`. -/
private theorem exists_abs_mul_measureReal_criticalDaryMarkedExitSum_sub_le (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x B : ℝ} (hx : 0 ≤ x) (𝓛 : Set ℝ) (h𝓛 : ∀ L ∈ 𝓛, x ≤ L)
    (hB : ∀ L ∈ 𝓛, ∫⁻ ω, criticalDaryExitWeight d L x ω ^ 2 ∂fieldLaw
      (sharedShiftCriticalDaryLaw d hd) ≤
      ENNReal.ofReal B * fieldLaw (sharedShiftCriticalDaryLaw d hd) {ω | absorbedAtLevel L x ω ≠ 0})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ L ∈ 𝓛,
      |s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal s < criticalDaryMarkedExitSum d hd L x ω} -
        (1 / sharedShiftCriticalTilt d) *
          (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
            hd)).toReal| ≤
        ε * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real {ω | absorbedAtLevel L x ω ≠ 0} := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set γ := P.map (criticalDaryDerivativeMartingaleLimit d hd)
  have hγtail : Tendsto (fun t : ℝ => t * γ.real (Ioi t)) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)) := by
    refine htail.congr fun t => ?_
    rw [map_measureReal_apply (measurable_criticalDaryDerivativeMartingaleLimit d hd)
      measurableSet_Ioi]
    rfl
  let ν : 𝓛 → Measure (Address → ℝ) := fun L =>
    (P.restrict {ω | absorbedAtLevel L x ω ≠ 0}).map (criticalDaryExitConfig d L x)
  have hadm (L : 𝓛) : ∀ᵐ y ∂ν L, UnitWeights y :=
    ae_map_unitWeights_criticalDaryExitConfig d hd hx (h𝓛 L L.2) _
  have hsq (L : 𝓛) : ∫⁻ y, ENNReal.ofReal ((∑' u, y u) ^ 2) ∂ν L ≤
      ENNReal.ofReal B * ν L univ := by
    refine (lintegral_map_criticalDaryExitConfig_sq_le d hd hx (h𝓛 L L.2) _).trans ((hB L
      L.2).trans_eq ?_)
    rw [map_restrict_criticalDaryExitConfig_univ]
  have hui : ∀ δ > 0, ∃ K, ∀ L : 𝓛, ∫⁻ y in {y | K < ∑' u, y u},
      ENNReal.ofReal ((∑' u, y u) * (1 + Real.log (1 + ∑' u, y u))) ∂ν L ≤
        ENNReal.ofReal δ * ν L univ :=
    fun δ hδ => exists_setLIntegral_mul_log_le_of_lintegral_sq_le ν hsq hδ
  have hE := eventually_abs_mul_integral_weightedMarkTail_sub_le γ
    (map_criticalDaryDerivativeMartingaleLimit_Iio_zero d hd) hγtail ν hadm hui hε
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.mp hE
  refine ⟨s₀, fun s hs L hL => ?_⟩
  have h := hs₀ s hs ⟨L, hL⟩
  rw [measureReal_lt_criticalDaryMarkedExitSum_eq_integral d hd hx (h𝓛 L hL) s,
    ← integral_map_criticalDaryExitConfig_tsum d hd hx (h𝓛 L hL), measureReal_def,
    ← map_restrict_criticalDaryExitConfig_univ d hd L x {ω | absorbedAtLevel L x ω ≠ 0}]
  exact h

end BGW.BranchingRandomWalk
