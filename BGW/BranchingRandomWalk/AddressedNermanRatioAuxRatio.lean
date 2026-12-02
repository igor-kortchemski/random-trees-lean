/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import all BGW.BranchingRandomWalk.AddressedNermanRatioAuxSampling

/-!
# The abstract almost-sure ratio theorem for addressed reproduction
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio

/-- [Nerman1981, Theorem 6.3], Malthusian parameter one and beta-zero envelopes. -/
theorem ae_tendsto_characteristicSum_div_on_survival
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law]
    (hintensity : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hnonlattice : M.NonLattice) (hmalthusian : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (hmean : M.PositiveFiniteDiscountedMeanAge)
    (φ ψ : AddressedReproduction.Characteristic Ω) (hφ : M.RegularCharacteristic φ)
    (hψ : M.RegularCharacteristic ψ)
    (hjoint : iIndepFun (fun u ω => (M.reproduction u ω, φ ω u, ψ ω u)) M.law)
    (hI : 0 < M.discountedExpectation ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ)) := by
  exact BranchingProcess.ae_tendsto_characteristicSum_div_on_survival_of_birthReads M hintensity hpos
    hnonlattice hmalthusian hlitter hmean φ ψ hφ hψ
    (hjoint.comp (fun _ => Prod.fst) (fun _ => measurable_fst)) hI

/-- The source ratio argument gives eventual denominator positivity on survival. -/
theorem eventually_characteristicSum_pos_on_survival
    {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    [IsProbabilityMeasure M.law]
    (hintensity : M.HasReproductionIntensity) (hpos : M.PositiveBirths)
    (hnonlattice : M.NonLattice) (hmalthusian : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (hmean : M.PositiveFiniteDiscountedMeanAge)
    (ψ : AddressedReproduction.Characteristic Ω) (hψ : M.RegularCharacteristic ψ)
    (hI : 0 < M.discountedExpectation ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      ∀ᶠ t : ℝ in atTop, 0 < M.characteristicSum ψ t ω := by
  apply BranchingProcess.eventually_characteristicSum_pos_of_ratio M ψ
    (BranchingProcess.regularCharacteristic_nonneg M ψ hψ) hI
  exact ae_tendsto_characteristicSum_div_on_survival M hintensity hpos hnonlattice
    hmalthusian hlitter hmean ψ ψ hψ hψ
      (BranchingProcess.iIndepFun_pair_pair M ψ
      (BranchingProcess.regularCharacteristic_iIndepFun M ψ hψ)) hI
end BGW.BranchingRandomWalk.AddressedNermanRatio
