/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import all BGW.BranchingRandomWalk.AddressedNermanRatioAuxBirthOrder
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.Probability.AdaptiveSampling

/-!
# Sampling laws for the chronological birth order

The queue uses the litter projection of each observation. The same replay argument therefore
identifies the sampled addresses for both litter reads and joint litter/characteristic reads.
-/

noncomputable section

open BGW.LocallyFinite BGW.Probability Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

private def chooseBirthRead {α : Type*} (litter : α → Reproduction)
    (n : ℕ) (history : Fin n → α) : Address :=
  nextBirthRead (replayBirthQueue n fun k => litter (history k))

private theorem chooseBirthRead_eq {α : Type*} (litter : α → Reproduction)
    (X : Address → Ω → α) (hlitter : ∀ u ω, litter (X u ω) = M.reproduction u ω)
    (ω : Ω) (n : ℕ) :
    chooseBirthRead litter n (fun k => X (birthRead M k ω) ω) = birthRead M n ω := by
  unfold chooseBirthRead
  simp only [hlitter]
  exact congrArg nextBirthRead (replayBirthQueue_eq M ω n)

private theorem samplingHistory_eq_birthReads {α : Type*} (litter : α → Reproduction)
    (X : Address → Ω → α) (hlitter : ∀ u ω, litter (X u ω) = M.reproduction u ω)
    (ω : Ω) (n : ℕ) :
    samplingHistory (chooseBirthRead litter) X n ω = fun k : Fin n => X (birthRead M k ω) ω := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [samplingHistory, ih, chooseBirthRead_eq M litter X hlitter]
    funext k
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [Fin.snoc_last, Fin.val_last]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]

private theorem birthReads_independent [IsProbabilityMeasure M.law]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    (litter : α → Reproduction) (hprojection : Measurable litter) (X : Address → Ω → α)
    (hlitter : ∀ u ω, litter (X u ω) = M.reproduction u ω)
    (hX : ∀ u, Measurable (X u)) (hindep : iIndepFun X M.law)
    (hlaw : ∀ u, M.law.map (X u) = μ) :
    iIndepFun (fun n ω => X (birthRead M n ω) ω) M.law ∧
      ∀ n, M.law.map (fun ω => X (birthRead M n ω) ω) = μ := by
  have hindex (n : ℕ) (ω : Ω) :
      sampledIndex (chooseBirthRead litter) X n ω = birthRead M n ω := by
    rw [sampledIndex, samplingHistory_eq_birthReads M litter X hlitter]
    exact chooseBirthRead_eq M litter X hlitter ω n
  have hchoose : MeasurableChoice (chooseBirthRead litter) := fun n =>
    measurable_nextBirthRead.comp ((measurable_replayBirthQueue n).comp
      (Measurable.of_eval fun k => hprojection.comp (measurable_pi_apply k)))
  have hfresh : FreshChoice (chooseBirthRead litter) X M.law :=
    ae_of_all _ fun ω n k => by
      rw [hindex, hindex]
      exact fun h => k.isLt.ne ((birthRead_injective M ω) h).symm
  have hreads : HasLaw (fun ω n => X (birthRead M n ω) ω)
      (Measure.infinitePi (fun _ : ℕ => μ)) M.law := by
    simpa only [sampledValue, hindex] using
      adaptiveSampling X hX hindep hlaw (chooseBirthRead litter) hchoose hfresh
  have hmarg (n : ℕ) : M.law.map (fun ω => X (birthRead M n ω) ω) = μ :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n).fun_comp_hasLaw hreads).map_eq
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map₀ hreads.aemeasurable).mpr ?_, hmarg⟩
  simpa only [hmarg] using hreads.map_eq

private theorem litterSampling [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hindep : iIndepFun M.reproduction M.law) : LitterSampling M := by
  obtain ⟨hmeas, _, hlaw⟩ := reproduction_laws_of_regular M χ hχ
  exact birthReads_independent M id measurable_id M.reproduction (fun _ _ => rfl)
    hmeas hindep hlaw

private theorem markedSampling [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ) :
    MarkedSampling M χ := by
  have hregular := (regularCharacteristic_iff M χ).mp hχ
  exact birthReads_independent M Prod.fst measurable_fst
    (fun u ω => (M.reproduction u ω, χ ω u)) (fun _ _ => rfl)
    hregular.2.2.2.1 hregular.2.2.2.2.1 ((sameJointLaw_iff M χ).mp hregular.2.2.2.2.2.1)

/-- Discharge the chronological sampling hypotheses in the real-time ratio argument. -/
private theorem ae_tendsto_characteristicSum_div_on_survival_of_birthReads
    [IsProbabilityMeasure M.law] (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths)
    (hnl : M.NonLattice) (hone : M.MalthusianOne) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hmean : M.PositiveFiniteDiscountedMeanAge)
    (φ ψ : AddressedReproduction.Characteristic Ω) (hφ : M.RegularCharacteristic φ)
    (hψ : M.RegularCharacteristic ψ) (hindep : iIndepFun M.reproduction M.law)
    (hI : 0 < M.discountedExpectation ψ) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ)) :=
  ae_tendsto_characteristicSum_div_on_survival_of_adaptiveSampling M hint hp hnl hone hlitter
    hmean φ ψ hφ hψ hI (litterSampling M φ hφ hindep) (markedSampling M φ hφ)
    (markedSampling M ψ hψ)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
