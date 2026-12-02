/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs

/-!
# Conditional Poisson counts on single arcs
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Probability
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Conditional rain kernel given the excursion and retained coding times. -/
abbrev sourceKernel (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ))
    (v : Ω → ℕ → unitInterval) :=
  condExpKernel (P : Measure Ω) (excursionMarkMeasurableSpace e v)

private theorem ae_kernel_fibre (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ᵐ ω' ∂sourceKernel P e v ω, (e ω', v ω') = (e ω, v ω) := by
  let Z := fun ω => (e ω, v ω)
  let m := excursionMarkMeasurableSpace e v
  let : MeasurableSpace Ω := mΩ
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  have hm : m ≤ mΩ := hZ.comap_le
  have hZm : Measurable[m] Z := Measurable.of_comap_le le_rfl
  have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id'' hm).prodMk measurable_id
  have hS : @MeasurableSet (Ω × Ω) (m.prod mΩ) {p : Ω × Ω | Z p.2 = Z p.1} :=
    measurableSet_eq_fun (hZ.comp (@measurable_snd Ω Ω m mΩ))
      (hZm.comp (@measurable_fst Ω Ω m mΩ))
  apply ae_of_ae_trim hm
  apply Measure.ae_ae_of_ae_compProd (p := fun p => Z p.2 = Z p.1)
  rw [compProd_trim_condExpKernel (μ := (P : Measure Ω)) hm]
  have hmap := @ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) (P : Measure Ω)
    Function.diag (⟨Function.diag, hdiag, ae_of_all _ fun _ => rfl⟩)
    (fun p => Z p.2 = Z p.1) hS
  exact hmap.mpr (ae_of_all _ fun _ => rfl)

private theorem ae_of_kernel_ae (hP : IsBrownianCutRainSource P e v points ξ)
    {p : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    (h : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, p ω') :
    ∀ᵐ ω ∂(P : Measure Ω), p ω := by
  let μ : Measure Ω := P
  let m := excursionMarkMeasurableSpace e v
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  have hz : (fun ω => sourceKernel P e v ω {ω' | ¬ p ω'}) =ᵐ[μ] 0 :=
    h.mono fun _ hω => ae_iff.mp hω
  have hzt := ae_eq_trim_of_measurable hm ((sourceKernel P e v).measurable_coe hp.compl)
    measurable_const hz
  have ht : ∀ᵐ ω ∂μ.trim hm, ∀ᵐ ω' ∂sourceKernel P e v ω, p ω' :=
    hzt.mono fun _ hω => ae_iff.mpr hω
  have hcomp := Measure.ae_comp_of_ae_ae hp ht
  rwa [condExpKernel_comp_trim (μ := μ) hm] at hcomp

private theorem strip_intensity {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] (h4 : FourPoint Y)
    (hseg : ∀ a b : Y, ∃ γ, IsSegment a b γ)
    (a b : Y) (s : ℝ≥0) :
    (lebNN.prod (lengthMeasure Y)) (arcStrip a b s) =
      (s : ℝ≥0∞) * ENNReal.ofReal (dist a b) := by
  have hS : arcStrip a b s = Iic s ×ˢ segment a b := by
    ext p
    rfl
  let := sigmaFinite_lengthMeasure h4 hseg
  rw [hS, Measure.prod_prod, lengthMeasure_segment h4 (hseg a b)]
  exact congrArg (· * ENNReal.ofReal (dist a b)) (BGW.StableTrees.lebNN_Iic s)

private theorem ae_finite_count {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure A} {η : Measure Y} {ζ : A → Measure Y}
    (h : IsPoissonRandomMeasure μ ζ η) (S : Set Y) (hS : MeasurableSet S) (hf : η S < ⊤) :
    ∀ᵐ z ∂μ,
      ζ z S = ((⌊(ζ z S).toNNReal⌋₊ : ℕ) : ℝ≥0∞) ∧ ζ z S ≠ ⊤ := by
  filter_upwards [h.counting S hS hf] with z hz
  obtain ⟨L, hL⟩ := hz
  have hlen : ζ z S = (L.length : ℝ≥0∞) := by
    rw [← Measure.restrict_apply_univ, hL]
    clear hL
    induction L with
    | nil => simp
    | cons a L ih => simp [Measure.add_apply, ih, add_comm]
  simp [hlen]

private theorem measure_count_eq_zero {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    {μ : Measure A} {η : Measure Y} {ζ : A → Measure Y}
    (h : IsPoissonRandomMeasure μ ζ η) (S : Set Y) (hS : MeasurableSet S) (hf : η S < ⊤) :
    μ {z | ζ z S = 0} = ENNReal.ofReal (Real.exp (-(η S).toReal)) := by
  have hNat : Measurable (fun z => ⌊(ζ z S).toNNReal⌋₊) :=
    (((Measure.measurable_coe hS).comp h.measurable).ennreal_toNNReal).nat_floor
  calc
    μ {z | ζ z S = 0} = μ {z | ⌊(ζ z S).toNNReal⌋₊ = 0} := by
      apply measure_congr
      filter_upwards [ae_finite_count h S hS hf] with z hz
      apply propext
      rw [hz.1]
      simp
    _ = poissonMeasure (η S).toNNReal {0} := by
      rw [← h.poisson S hS hf, Measure.map_apply hNat (measurableSet_singleton _)]
      rfl
    _ = _ := by simp [poissonMeasure_singleton, ENNReal.coe_toNNReal_eq_toReal]

private theorem ae_frozen_rain (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      IsPoissonRandomMeasure (sourceKernel P e v ω)
        (fun ω' => geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω)))
          (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
          (codedMarks (e ω) (v ω)) (points ω'))
        (lebNN.prod (lengthMeasure (Coding.Space (codedExcursion (e ω))))) :=
  conditional_brownianGeometricRain_isPoissonRandomMeasure (P : Measure Ω) e v
    hP.measurable_excursion hP.measurable_times hP.excursion_law hP.time_law
    hP.independent_excursion_times points ξ hP.measurable_points hP.poisson_slabs
    hP.representation hP.independent_slabs hP.independent_marks_slabs

/-- Bounded-time arc counts are finite almost surely on the Brownian rain source. -/
theorem ae_arcCount_ne_top (hP : IsBrownianCutRainSource P e v points ξ)
    {a b : Ω → unitInterval} (ha : Measurable a) (hb : Measurable b)
    (hfa : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, a ω' = a ω)
    (hfb : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, b ω' = b ω)
    (s : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω), arcCount (e ω) (v ω) (points ω) (a ω) (b ω) s ≠ ⊤ := by
  have hm := measurable_arcCount hP.measurable_excursion hP.measurable_times
    hP.measurable_points ha hb (measurable_const (a := (s : ℝ)))
  apply ae_of_kernel_ae hP ((measurableSet_eq_fun hm measurable_const).compl)
  filter_upwards [ae_frozen_rain hP, ae_kernel_fibre hP, hfa, hfb] with ω hω hZ hA hB
  let g := codedExcursion (e ω)
  let x := Coding.projection g (a ω)
  let y := Coding.projection g (b ω)
  let S := arcStrip x y s
  have hfin : (lebNN.prod (lengthMeasure (Coding.Space g))) S < ⊤ := by
    rw [strip_intensity (Coding.fourPoint g) (fun u w => (Coding.isRealTree g u w).1) x y s]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_finite_count hω S (measurableSet_arcStrip _ _ _) hfin, hZ, hA, hB]
    with ω' hcount heq haeq hbeq
  obtain ⟨he, hv⟩ := Prod.mk.inj heq
  rw [he, hv, haeq, hbeq]
  exact hcount.2

private theorem kernel_arcCount_zero (hP : IsBrownianCutRainSource P e v points ξ)
    {a b : Ω → unitInterval}
    (hfa : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, a ω' = a ω)
    (hfb : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, b ω' = b ω)
    (s : ℝ≥0) :
    ∀ᵐ ω ∂(P : Measure Ω),
      sourceKernel P e v ω {ω' | arcCount (e ω') (v ω') (points ω') (a ω') (b ω') s = 0} =
        ENNReal.ofReal (Real.exp (-(s : ℝ) *
          dist (Coding.projection (codedExcursion (e ω)) (a ω))
            (Coding.projection (codedExcursion (e ω)) (b ω)))) := by
  filter_upwards [ae_frozen_rain hP, ae_kernel_fibre hP, hfa, hfb] with ω hω hZ hA hB
  let g := codedExcursion (e ω)
  let x := Coding.projection g (a ω)
  let y := Coding.projection g (b ω)
  let S := arcStrip x y s
  have hη := strip_intensity (Coding.fourPoint g) (fun u w => (Coding.isRealTree g u w).1) x y s
  have hfin : (lebNN.prod (lengthMeasure (Coding.Space g))) S < ⊤ := by
    rw [hη]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hc := measure_count_eq_zero hω S (measurableSet_arcStrip _ _ _) hfin
  change _ = ENNReal.ofReal (Real.exp (-((lebNN.prod (lengthMeasure (Coding.Space g)))
    (arcStrip x y s)).toReal)) at hc
  rw [hη, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal dist_nonneg,
    ← neg_mul] at hc
  change _ = ENNReal.ofReal (Real.exp (-(s : ℝ) * dist x y))
  rw [← hc]
  apply measure_congr
  filter_upwards [hZ, hA, hB] with ω' heq haeq hbeq
  obtain ⟨he, hv⟩ := Prod.mk.inj heq
  rw [he, hv, haeq, hbeq]
  rfl

/-- Conditional fibres retain the coding-time representative of every marked label. -/
theorem ae_kernel_markTime (hP : IsBrownianCutRainSource P e v points ξ) (i : ℕ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∀ᵐ ω' ∂sourceKernel P e v ω, markTime (v ω') i = markTime (v ω) i := by
  filter_upwards [ae_kernel_fibre hP] with ω hω
  exact hω.mono fun _ heq => congrArg (fun z => markTime z.2 i) heq

/-- The annealed void probability is the average of the conditional exponential survival. -/
theorem measure_arcCount_zero (hP : IsBrownianCutRainSource P e v points ξ)
    {a b : Ω → unitInterval} (ha : Measurable a) (hb : Measurable b)
    (hfa : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, a ω' = a ω)
    (hfb : ∀ᵐ ω ∂(P : Measure Ω), ∀ᵐ ω' ∂sourceKernel P e v ω, b ω' = b ω)
    (s : ℝ≥0) :
    (P : Measure Ω) {ω | arcCount (e ω) (v ω) (points ω) (a ω) (b ω) s = 0} =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(s : ℝ) *
        dist (Coding.projection (codedExcursion (e ω)) (a ω))
          (Coding.projection (codedExcursion (e ω)) (b ω)))) ∂(P : Measure Ω) := by
  let μ : Measure Ω := P
  let m := excursionMarkMeasurableSpace e v
  let : MeasurableSpace Ω := mΩ
  have hm : m ≤ mΩ := (hP.measurable_excursion.prodMk hP.measurable_times).comap_le
  let S := {ω | arcCount (e ω) (v ω) (points ω) (a ω) (b ω) s = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (measurable_arcCount hP.measurable_excursion hP.measurable_times hP.measurable_points ha hb
      (measurable_const (a := (s : ℝ)))) measurable_const
  calc
    μ S = (sourceKernel P e v ∘ₘ μ.trim hm) S := by
      rw [condExpKernel_comp_trim (μ := μ) hm]
    _ = ∫⁻ ω, sourceKernel P e v ω S ∂μ.trim hm :=
      Measure.bind_apply hS (sourceKernel P e v).aemeasurable
    _ = ∫⁻ ω, sourceKernel P e v ω S ∂μ := lintegral_trim hm (measurable_condExpKernel hS)
    _ = _ := lintegral_congr_ae (kernel_arcCount_zero hP hfa hfb s)

end

end BGW.Fragmentation.BrownianCutDistanceLaw
