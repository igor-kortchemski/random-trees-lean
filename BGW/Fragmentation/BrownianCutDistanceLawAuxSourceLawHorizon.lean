/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianSource
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealed

/-!
# The annealed horizon rain law
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees BGW.Probability
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private theorem measurable_horizon (he : Measurable e) (hv : Measurable v)
    (hp : ∀ q, Measurable (fun ω => points ω q)) (T : ℝ≥0) :
    Measurable (fun ω => horizonRainMeasure (codedStickLengths (e ω) (v ω)) (points ω) T) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hh : MeasurableSet {p : ℝ≥0 × (ℕ × ℝ) | p.1 ∈ Ioc 0 T} :=
    measurable_fst measurableSet_Ioc
  simp only [horizonRainMeasure, Measure.restrict_apply hA]
  exact (Measure.measurable_coe (hA.inter hh)).comp
    (measurable_rainMeasure_joint.comp
      ((measurable_codedStickLengths.comp (he.prodMk hv)).prodMk
        (measurable_pi_iff.mpr hp)))

private theorem markCoordinates_map (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => (e ω, v ω)) = brownianMarkCoordinatesLaw.toMeasure := by
  rw [hP.independent_excursion_times.map_prod_eq_prod_map_map
    hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  rfl

private theorem map_eq_bind_of_conditional_law {A B : Type*}
    [mA : MeasurableSpace A] [mB : MeasurableSpace B] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {R : Ω → A} {L : Ω → B} {F : B → Measure A}
    (hR : Measurable[mΩ] R) (hL : Measurable[mΩ] L) (hF : Measurable F)
    (hK : ∀ᵐ ω ∂μ,
      @Measure.map Ω A mΩ mA R (condExpKernel (mΩ := mΩ) μ m ω) = F (L ω)) :
    @Measure.map Ω A mΩ mA R μ = (@Measure.map Ω B mΩ mB L μ).bind F := by
  let : MeasurableSpace Ω := mΩ
  apply Measure.ext
  intro A hA
  have hpre : MeasurableSet (R ⁻¹' A) := hR hA
  calc
    μ.map R A = μ (R ⁻¹' A) := Measure.map_apply hR hA
    _ = (condExpKernel μ m ∘ₘ μ.trim hm) (R ⁻¹' A) := by
      rw [condExpKernel_comp_trim (μ := μ) hm]
    _ = ∫⁻ ω, condExpKernel μ m ω (R ⁻¹' A) ∂μ.trim hm :=
      Measure.bind_apply hpre (condExpKernel μ m).aemeasurable
    _ = ∫⁻ ω, condExpKernel μ m ω (R ⁻¹' A) ∂μ :=
      lintegral_trim hm (measurable_condExpKernel hpre)
    _ = ∫⁻ ω, F (L ω) A ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hK] with ω hω
      rw [← Measure.map_apply hR hA, hω]
    _ = (μ.map L).bind F A := by
      rw [Measure.bind_apply hA hF.aemeasurable]
      have hG : Measurable (fun b => F b A) := (Measure.measurable_coe hA).comp hF
      exact (lintegral_map hG hL).symm

variable [StandardBorelSpace Ω]

omit [StandardBorelSpace Ω] in
private theorem stickCoordinates_map (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map (fun ω => codedStickLengths (e ω) (v ω)) =
      brownianMarkCoordinatesLaw.toMeasure.map (fun z => codedStickLengths z.1 z.2) := by
  let Z := fun ω => (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  change (P : Measure Ω).map ((fun z => codedStickLengths z.1 z.2) ∘ Z) = _
  rw [← Measure.map_map measurable_codedStickLengths hZ, markCoordinates_map hP]

private theorem ae_conditional_horizon (hP : IsBrownianCutRainSource P e v points ξ)
    (T : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      (condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v) ω).map
        (fun ω' => horizonRainMeasure (codedStickLengths (e ω') (v ω')) (points ω') T) =
          stickExhaustionCutLaw T (codedStickLengths (e ω) (v ω)) := by
  exact (conditional_codedRain_law (P : Measure Ω) e v hP.measurable_excursion hP.measurable_times
    points ξ hP.measurable_points hP.poisson_slabs hP.representation hP.independent_slabs
    hP.independent_marks_slabs).mono fun _ hω => hω T

/-- After annealed rerooting, integrating the conditional horizon law of the Brownian rain gives the
mixed Brownian law for the coordinate rain. -/
private theorem brownianHorizonRain_law_of_brownianRootedStickSequence_law
    (hstick : brownianMarkCoordinatesLaw.toMeasure.map (fun z => codedStickLengths z.1 z.2) =
      brownianSampledStickLaw)
    (hP : IsBrownianCutRainSource P e v points ξ) (T : ℝ≥0) :
    HasLaw (fun ω => horizonRainMeasure (codedStickLengths (e ω) (v ω)) (points ω) T)
      (brownianSkeletonCutLaw T) (P : Measure Ω) := by
  let μ : Measure Ω := P
  let Z := fun ω => (e ω, v ω)
  let ℓ := fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) => codedStickLengths z.1 z.2
  let L := ℓ ∘ Z
  let R := fun ω => horizonRainMeasure (codedStickLengths (e ω) (v ω)) (points ω) T
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  have hℓ : Measurable ℓ := measurable_codedStickLengths
  have hL : Measurable L := hℓ.comp hZ
  have hR : Measurable R :=
    measurable_horizon hP.measurable_excursion hP.measurable_times hP.measurable_points T
  have hLlaw : μ.map L = brownianSampledStickLaw := (stickCoordinates_map hP).trans hstick
  have hm : excursionMarkMeasurableSpace e v ≤ mΩ := hZ.comap_le
  have hK : ∀ᵐ ω ∂μ,
      (condExpKernel μ (excursionMarkMeasurableSpace e v) ω).map R =
        stickExhaustionCutLaw T (L ω) := ae_conditional_horizon hP T
  refine ⟨hR.aemeasurable, ?_⟩
  change μ.map R = brownianSampledStickLaw.bind (stickExhaustionCutLaw T)
  exact (map_eq_bind_of_conditional_law μ hm hR hL
    (measurable_stickExhaustionCutLaw T) hK).trans
      (congrArg (fun ν => ν.bind (stickExhaustionCutLaw T)) hLlaw)

/-- After annealed rerooting, integrating the conditional horizon law of the Brownian rain gives the
mixed Brownian law for the coordinate rain. -/
theorem brownianHorizonRain_law (hP : IsBrownianCutRainSource P e v points ξ) (T : ℝ≥0) :
    HasLaw (fun ω => horizonRainMeasure (codedStickLengths (e ω) (v ω)) (points ω) T)
      (brownianSkeletonCutLaw T) (P : Measure Ω) := by
  exact brownianHorizonRain_law_of_brownianRootedStickSequence_law
    brownianRootedStickSequence_law hP T

end

end BGW.Fragmentation
