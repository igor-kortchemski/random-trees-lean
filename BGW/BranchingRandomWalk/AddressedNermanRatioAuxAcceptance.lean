/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRatio

/-!
# Transport from independent fillers to the original field
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- An almost-sure product event invariant under its second coordinate holds on every section. -/
theorem ae_product_section {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (P : Measure Ω) (Q : Measure Φ) [IsProbabilityMeasure Q] {p : Ω × Φ → Prop}
    (g : Ω → Φ) (hinv : ∀ ω f, p (ω, f) → p (ω, g ω))
    (hp : ∀ᵐ w ∂P.prod Q, p w) :
    ∀ᵐ ω ∂P, p (ω, g ω) := by
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with ω hω
  obtain ⟨f, hf⟩ := hω.exists
  exact hinv ω f hf

/-- Filler-invariant characteristic ratios transfer to regrouped sums on the original field. -/
theorem ae_regrouped_ratio {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (P : Measure Ω) (Q : Measure Φ) [IsProbabilityMeasure Q] (g : Ω → Φ)
    {a b : ℝ → Ω × Φ → ℝ} {v w : ℝ → Ω → ℝ} {L : ℝ}
    (ha : ∀ t ω f, a t (ω, f) = a t (ω, g ω))
    (hb : ∀ t ω f, b t (ω, f) = b t (ω, g ω))
    (hlim : ∀ᵐ p ∂P.prod Q, Tendsto (fun t => a t p / b t p) atTop (𝓝 L))
    (hregroup : ∀ᵐ ω ∂P, ∀ᶠ t in atTop, a t (ω, g ω) = v t ω ∧ b t (ω, g ω) = w t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t => v t ω / w t ω) atTop (𝓝 L) := by
  have hsec := ae_product_section P Q g (p := fun p =>
    Tendsto (fun t => a t p / b t p) atTop (𝓝 L))
    (fun ω f h => h.congr fun t => by rw [ha t ω f, hb t ω f]) hlim
  filter_upwards [hsec, hregroup] with ω hω hreg
  exact hω.congr' (hreg.mono fun t ht => by rw [ht.1, ht.2])

/-- Swapping two characteristic coordinates preserves joint independence over addresses. -/
theorem iIndepFun_swap_characteristics {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (φ ψ : AddressedReproduction.Characteristic Ω)
    (h : iIndepFun (fun u ω => (M.reproduction u ω, φ ω u, ψ ω u)) M.law) :
    iIndepFun (fun u ω => (M.reproduction u ω, ψ ω u, φ ω u)) M.law := by
  simpa only [Function.comp_def] using h.comp (fun _ p => (p.1, p.2.2, p.2.1))
    (fun _ => measurable_fst.prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))

/-- The exponential-to-count limit expressed in terms of the strict undershoot constant. -/
theorem exponential_ratio_constant :
    (Real.sqrt 2 / 2) / (1 + Real.sqrt 2) = (Real.sqrt 2 - 1) / Real.sqrt 2 := by
  have hpos : 0 < Real.sqrt 2 := by positivity
  have hone : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp [hpos.ne', hone.ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The remainder-to-count limit expressed in terms of the strict undershoot constant. -/
theorem remainder_ratio_constant :
    (1 / 2 : ℝ) / (1 + Real.sqrt 2) = (Real.sqrt 2 - 1) / 2 := by
  have hone : 0 < 1 + Real.sqrt 2 := by positivity
  field_simp [hone.ne']
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- A sample-level ratio theorem specializes to the original law through the two regroupings. -/
theorem ae_regrouped_ratio_of_regular {Ω Φ : Type*} [MeasurableSpace Ω] [MeasurableSpace Φ]
    (P : Measure Ω) (Q : Measure Φ) [IsProbabilityMeasure Q] (g : Ω → Φ)
    (M : AddressedReproduction (Ω × Φ)) [IsProbabilityMeasure M.law]
    (hlaw : M.law = P.prod Q)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hnl : M.NonLattice)
    (hmal : M.MalthusianOne) (hlitter : M.intensity Set.univ ≠ ⊤)
    (hmean : M.PositiveFiniteDiscountedMeanAge)
    (φ ψ : AddressedReproduction.Characteristic (Ω × Φ))
    (hφ : M.RegularCharacteristic φ) (hψ : M.RegularCharacteristic ψ)
    (hjoint : iIndepFun (fun u ω => (M.reproduction u ω, ψ ω u, φ ω u)) M.law)
    (hI : 0 < M.discountedExpectation ψ)
    (hsurv : ∀ᵐ p ∂M.law, p ∈ M.survival)
    {v w : ℝ → Ω → ℝ} {L : ℝ}
    (hL : M.discountedExpectation φ / M.discountedExpectation ψ = L)
    (ha : ∀ t ω f, M.characteristicSum φ t (ω, f) = M.characteristicSum φ t (ω, g ω))
    (hb : ∀ t ω f, M.characteristicSum ψ t (ω, f) = M.characteristicSum ψ t (ω, g ω))
    (hregroup : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t →
      M.characteristicSum φ t (ω, g ω) = v t ω ∧
        M.characteristicSum ψ t (ω, g ω) = w t ω) :
    ∀ᵐ ω ∂P, Tendsto (fun t => v t ω / w t ω) atTop (𝓝 L) := by
  refine ae_regrouped_ratio P Q g ha hb ?_ ?_
  · rw [← hlaw]
    have h := ae_tendsto_characteristicSum_div_on_survival M hint hpos hnl hmal hlitter hmean
      φ ψ hφ hψ (iIndepFun_swap_characteristics M ψ φ hjoint) hI
    rw [hL] at h
    exact (h.and hsurv).mono fun _ h => h.1 h.2
  · exact hregroup.mono fun _ h => (eventually_ge_atTop (0 : ℝ)).mono fun _ ht => h _ ht

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
