/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Exponential

/-! Compensation by integrating out one coordinate of a finite exponential clock field. -/

@[expose] public section

open Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.Fragmentation.CayleyCutCompensatorAuxClock

variable {E : Type*} [Fintype E] {rate : ℝ}

/-- The product law of a finite field of clocks of rate `rate`. For positive rates this is a
probability law. For nonpositive rates it is zero on a nonempty label set; on an empty label set
it is the unit empty product. -/
noncomputable abbrev clockLaw (rate : ℝ) : Measure (E → ℝ) :=
  Measure.pi fun _ : E => expMeasure rate

private theorem expMeasure_eq_withDensity (rate : ℝ) :
    expMeasure rate = volume.withDensity (exponentialPDF rate) := rfl

local instance expNullSingleton : NullSingletonClass (expMeasure rate) := by
  rw [expMeasure_eq_withDensity]
  infer_instance

private theorem expMeasure_real_Ici (hrate : 0 < rate) {x : ℝ} (hx : 0 ≤ x) :
    (expMeasure rate).real (Ici x) = Real.exp (-(rate * x)) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, cdf_expMeasure_eq hrate, ite_eq_left hx]
  ring

private theorem measurePreserving_update (μ : Measure ℝ) [IsProbabilityMeasure μ] [DecidableEq E]
    (e : E) :
    MeasurePreserving (fun z : (E → ℝ) × ℝ => update z.1 e z.2)
      ((Measure.pi fun _ : E => μ).prod μ) (Measure.pi fun _ : E => μ) := by
  refine ⟨measurable_update', (Measure.pi_eq (fun S hS => ?_)).symm⟩
  have hpre : (fun z : (E → ℝ) × ℝ => update z.1 e z.2) ⁻¹' (univ.pi S) =
      (univ.pi (update S e univ)) ×ˢ S e := by
    ext ⟨τ, x⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h e⟩
      by_cases hj : j = e
      · simp [hj]
      · simpa [update_of_ne hj] using h j
    · rintro ⟨h, hx⟩ j
      by_cases hj : j = e
      · simpa [hj] using hx
      · simpa [update_of_ne hj] using h j
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi countable_univ fun i _ => hS i),
    hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod :
      ∏ j : E, μ (update S e univ j) = ∏ j ∈ Finset.univ.erase e, μ (S j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), update_self, measure_univ,
      one_mul]
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun j => μ (S j)) (Finset.mem_univ e)

/-- Every clock is strictly positive almost surely. -/
theorem ae_clock_pos (hrate : 0 < rate) :
    ∀ᵐ τ ∂(clockLaw (E := E) rate), ∀ e, 0 < τ e := by
  let _ := isProbabilityMeasure_expMeasure hrate
  have hzero : (expMeasure rate) (Iic (0 : ℝ)) = 0 := by
    have hr := cdf_expMeasure_eq hrate 0
    rw [cdf_eq_real, ite_eq_left le_rfl] at hr
    simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, measureReal_def] at hr
    rw [ENNReal.toReal_eq_zero_iff] at hr
    exact hr.resolve_right (measure_ne_top _ _)
  rw [ae_all_iff]
  intro e
  have hae : ∀ᵐ x ∂expMeasure rate, 0 < x := by
    rw [ae_iff]
    simpa only [not_lt, Set.Iic] using hzero
  exact (measurePreserving_eval (fun _ : E => expMeasure rate) e).quasiMeasurePreserving.ae hae

/-- Distinct labels have distinct clock values almost surely. -/
theorem ae_clock_injective (hrate : 0 < rate) :
    ∀ᵐ τ ∂(clockLaw (E := E) rate), Injective τ := by
  classical
  let _ := isProbabilityMeasure_expMeasure hrate
  have h (e f : E) :
      ∀ᵐ τ ∂(clockLaw (E := E) rate), τ e = τ f → e = f := by
    by_cases hef : e = f
    · exact Filter.Eventually.of_forall fun _ _ => hef
    have hp := measurePreserving_update (expMeasure rate) e
    rw [ae_iff, clockLaw, ← hp.map_eq, Measure.map_apply hp.measurable (by
      simp only [hef, imp_false, not_not]
      exact measurableSet_eq_fun (measurable_pi_apply e) (measurable_pi_apply f))]
    have hpre : (fun z : (E → ℝ) × ℝ => update z.1 e z.2) ⁻¹'
        {τ | ¬ (τ e = τ f → e = f)} = {z | z.2 = z.1 f} := by
      ext z
      simp [hef, Ne.symm hef]
    have hm : MeasurableSet {z : (E → ℝ) × ℝ | z.2 = z.1 f} :=
      measurableSet_eq_fun measurable_snd ((measurable_pi_apply f).comp measurable_fst)
    rw [hpre, Measure.prod_apply hm]
    have hsec (τ : E → ℝ) : Prod.mk τ ⁻¹' {z : (E → ℝ) × ℝ | z.2 = z.1 f} =
        {τ f} := rfl
    simp_rw [hsec, measure_singleton, lintegral_zero]
  simpa only [Injective, ae_all_iff] using h

/-- Compensation identity for a bounded test evaluated immediately before the edge cut.
The test may use other clocks and any information about its own clock up to the test time: its
value is invariant when the selected clock moves among values at least the test time. -/
theorem integral_clock_test (hrate : 0 < rate) [DecidableEq E] (e : E)
    {B : Set ℝ} (hB : MeasurableSet B) (hpos : B ⊆ Ici 0)
    (w : ℝ × (E → ℝ) → ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ u ∈ B, ∀ τ, ‖w (u, τ)‖ ≤ C)
    (hleft : ∀ u ∈ B, ∀ τ x, u ≤ x → w (u, update τ e x) = w (u, update τ e u)) :
    (∫ τ, B.indicator (fun u => w (u, τ)) (τ e) ∂(clockLaw rate)) =
      rate * ∫ u in B, ∫ τ, (Ici u).indicator (fun _ => w (u, τ)) (τ e) ∂(clockLaw rate) := by
  let _ := isProbabilityMeasure_expMeasure hrate
  let P : Measure (E → ℝ) := clockLaw rate
  let Q : Measure ℝ := expMeasure rate
  have hp := measurePreserving_update Q e
  let W (τ : E → ℝ) (x : ℝ) := update τ e x
  have hmap : Measure.map (fun z : (E → ℝ) × ℝ => W z.1 z.2) (P.prod Q) = P :=
    hp.map_eq
  have measW : Measurable (fun z : (E → ℝ) × ℝ => W z.1 z.2) := hp.measurable
  let L (τ : E → ℝ) := B.indicator (fun u => w (u, τ)) (τ e)
  have hL : Measurable L :=
    ((hw.comp ((measurable_pi_apply e).prodMk measurable_id)).indicator
      ((measurable_pi_apply e) hB))
  let D (z : ℝ × (E → ℝ)) := w (z.1, W z.2 z.1)
  have htail (u : ℝ) (hu : u ∈ B) :
      (∫ τ, (Ici u).indicator (fun _ => w (u, τ)) (τ e) ∂P) =
        Real.exp (-(rate * u)) * ∫ τ, D (u, τ) ∂P := by
    let R (τ : E → ℝ) := (Ici u).indicator (fun _ => w (u, τ)) (τ e)
    have hR : Measurable R :=
      (hw.comp (measurable_const.prodMk measurable_id)).indicator
        ((measurable_pi_apply e) measurableSet_Ici)
    have hRi : Integrable (fun z : (E → ℝ) × ℝ => R (W z.1 z.2)) (P.prod Q) := by
      apply Integrable.of_bound (hR.comp measW).aestronglyMeasurable C
      filter_upwards [] with z
      change ‖R (W z.1 z.2)‖ ≤ C
      by_cases hx : (W z.1 z.2) e ∈ Ici u
      · simpa only [R, indicator_of_mem hx] using hbound u hu (W z.1 z.2)
      · simpa [R, indicator_of_notMem hx] using hC
    change (∫ τ, R τ ∂P) = _
    conv_lhs =>
      rw [← hmap, integral_map measW.aemeasurable hR.aestronglyMeasurable,
        integral_prod _ hRi]
    have hres (τ : E → ℝ) (x : ℝ) :
        R (W τ x) = (Ici u).indicator (fun _ => D (u, τ)) x := by
      change (Ici u).indicator (fun _ => w (u, W τ x)) (W τ x e) = _
      rw [show W τ x e = x from update_self _ _ _]
      by_cases hx : x ∈ Ici u
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact hleft u hu τ x hx
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    have hQ : Q.real (Ici u) = Real.exp (-(rate * u)) :=
      expMeasure_real_Ici hrate (hpos hu)
    simp_rw [hres, integral_indicator measurableSet_Ici, setIntegral_const, hQ, smul_eq_mul,
      integral_const_mul]
  have hLi : Integrable (fun z : (E → ℝ) × ℝ => L (W z.1 z.2)) (P.prod Q) := by
    apply Integrable.of_bound (hL.comp measW).aestronglyMeasurable C
    filter_upwards [] with z
    change ‖L (W z.1 z.2)‖ ≤ C
    by_cases hx : W z.1 z.2 e ∈ B
    · simpa only [L, indicator_of_mem hx] using hbound _ hx (W z.1 z.2)
    · simpa [L, indicator_of_notMem hx] using hC
  change (∫ τ, L τ ∂P) = _
  conv_lhs =>
    rw [← hmap, integral_map measW.aemeasurable hL.aestronglyMeasurable,
      integral_prod_symm _ hLi]
  have hupdate (x : ℝ) (τ : E → ℝ) :
      L (W τ x) = B.indicator (fun u => D (u, τ)) x := by
    by_cases h : x ∈ B <;> simp [L, W, D, h]
  simp_rw [hupdate]
  have hfun (u : ℝ) :
      (∫ τ, B.indicator (fun x => D (x, τ)) u ∂P) =
        B.indicator (fun x => ∫ τ, D (x, τ) ∂P) u := by
    by_cases hu : u ∈ B <;> simp [hu]
  simp_rw [hfun]
  rw [integral_indicator hB]
  change (∫ u in B, (∫ τ, D (u, τ) ∂P) ∂expMeasure rate) = _
  rw [expMeasure_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      (show Measurable (exponentialPDF rate) from
        (measurable_exponentialPDFReal rate).ennreal_ofReal).aemeasurable
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hB, ← integral_const_mul]
  apply setIntegral_congr_fun hB
  intro u hu
  change (exponentialPDF rate u).toReal • (∫ τ, D (u, τ) ∂P) =
    rate * ∫ τ, (Ici u).indicator (fun _ => w (u, τ)) (τ e) ∂P
  rw [htail u hu, exponentialPDF_of_nonneg (hpos hu),
    ENNReal.toReal_ofReal (mul_nonneg hrate.le (Real.exp_pos _).le), smul_eq_mul]
  ring

end BGW.Fragmentation.CayleyCutCompensatorAuxClock
