/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxMixture
public import BGW.Probability.LaplaceUniqueness
public import Mathlib.Probability.Independence.Integration

/-!
# Marked sums with fixed weights: the finite-product Laplace bridge

Implementation helpers for `BGW.Probability.OneLargeJump.CauchyMarkedSum`. For marks
supported on `[0, ∞)` and a finitely supported nonnegative configuration, the Laplace transform
of the marked sum is the finite product of the one-dimensional transforms, which is also the
infimum of the finite products over all finsets. A random variable whose Laplace transform is
the mixture of these products therefore has the law of the marked sum with a randomized
configuration, by uniqueness of Laplace transforms on `[0, ∞)`.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.CauchyMarkedSumAux

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*}

/-- A law with no mass on `(-∞, 0)` is supported on `[0, ∞)` almost everywhere. -/
theorem ae_nonneg_of_measure_Iio {γ : Measure ℝ} (hγ : γ (Iio 0) = 0) : ∀ᵐ x ∂γ, 0 ≤ x := by
  refine ae_iff.2 ?_
  have : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp [not_le]
  rw [this]
  exact hγ

/-- The `ofReal` of a real number truncated at zero. -/
theorem ofReal_max_zero (s : ℝ) : ENNReal.ofReal (max s 0) = ENNReal.ofReal s := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- An infimum of finite products of factors at most one, equal to one off a finset `F`, is
the product over `F`. -/
theorem iInf_prod_eq_prod (ψ : ι → ℝ≥0∞) (F : Finset ι) (h1 : ∀ i, ψ i ≤ 1)
    (hF : ∀ i ∉ F, ψ i = 1) : ⨅ G : Finset ι, ∏ i ∈ G, ψ i = ∏ i ∈ F, ψ i := by
  classical
  refine le_antisymm (iInf_le _ F) (le_iInf fun G => ?_)
  have hGF : ∏ i ∈ F ∩ G, ψ i = ∏ i ∈ G, ψ i :=
    Finset.prod_subset Finset.inter_subset_right fun i hiG hi =>
      hF i fun hiF => hi (Finset.mem_inter.2 ⟨hiF, hiG⟩)
  rw [← hGF, ← Finset.prod_inter_mul_prod_sdiff F G ψ]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun i _ => h1 i)

variable {γ : Measure ℝ} [IsProbabilityMeasure γ]

/-- Lower integrals of functions of one coordinate of the infinite product. -/
theorem lintegral_comp_coord (i : ι) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f (g i) ∂(Measure.infinitePi fun _ : ι => γ) = ∫⁻ x, f x ∂γ := by
  have h := lintegral_map (μ := Measure.infinitePi fun _ : ι => γ) hf (measurable_pi_apply i)
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

omit [IsProbabilityMeasure γ] in
/-- For marks supported on `[0, ∞)`, the exponential `x ↦ exp (-(r w x))` is bounded by one
almost everywhere when `r w ≥ 0`. -/
theorem ae_norm_exp_le_one (hγ : γ (Iio 0) = 0) {r w : ℝ} (hrw : 0 ≤ r * w) :
    ∀ᵐ x ∂γ, ‖Real.exp (-(r * w * x))‖ ≤ 1 := by
  filter_upwards [ae_nonneg_of_measure_Iio hγ] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hrw hx))

/-- The one-dimensional Laplace factor is at most one. -/
theorem ofReal_integral_exp_le_one (hγ : γ (Iio 0) = 0) {r w : ℝ} (hrw : 0 ≤ r * w) :
    ENNReal.ofReal (∫ x, Real.exp (-(r * w * x)) ∂γ) ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 ((le_abs_self _).trans ?_)
  have h := norm_integral_le_of_norm_le_const (ae_norm_exp_le_one hγ hrw)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

/-- The finite-product Laplace transform of the marked sum of a finitely supported nonnegative
configuration. -/
theorem lintegral_exp_markSum (hγ : γ (Iio 0) = 0) (y : ι → ℝ) (F : Finset ι)
    (hF : ∀ i ∉ F, y i = 0) (hy : ∀ i ∈ F, 0 ≤ y i) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(r *
        (∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i)).toReal)))
        ∂(Measure.infinitePi fun _ : ι => γ) =
      ∏ i ∈ F, ENNReal.ofReal (∫ x, Real.exp (-(r * y i * x)) ∂γ) := by
  have hpt : ∀ g : ι → ℝ, ENNReal.ofReal (Real.exp (-(r *
      (∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i)).toReal))) =
      ∏ i ∈ F, ENNReal.ofReal (Real.exp (-(r * y i * max (g i) 0))) := by
    intro g
    rw [tsum_ofReal_mul_eq y g F hF hy, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i hi =>
      mul_nonneg (hy i hi) (le_max_right _ _)), Finset.mul_sum, ← Finset.sum_neg_distrib,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc]
  have hind : iIndepFun (fun i (g : ι → ℝ) => ENNReal.ofReal (Real.exp (-(r * y i * max (g i) 0))))
      (Measure.infinitePi fun _ : ι => γ) :=
    iIndepFun_infinitePi (P := fun _ : ι => γ)
      (X := fun i (x : ℝ) => ENNReal.ofReal (Real.exp (-(r * y i * max x 0))))
      (fun i => show Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(r * y i * max x 0))))
        by fun_prop)
  calc _ = ∫⁻ g, ∏ i ∈ F, ENNReal.ofReal (Real.exp (-(r * y i * max (g i) 0)))
          ∂(Measure.infinitePi fun _ : ι => γ) := lintegral_congr hpt
    _ = ∏ i ∈ F, ∫⁻ g, ENNReal.ofReal (Real.exp (-(r * y i * max (g i) 0)))
          ∂(Measure.infinitePi fun _ : ι => γ) :=
        lintegral_prod_eq_prod_lintegral_of_indepFun F _ hind fun i => by fun_prop
    _ = _ := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [lintegral_comp_coord i
          (f := fun x => ENNReal.ofReal (Real.exp (-(r * y i * max x 0)))) (by fun_prop)]
        have hrw : 0 ≤ r * y i := mul_nonneg hr (hy i hi)
        rw [ofReal_integral_eq_lintegral_ofReal
          (Integrable.of_bound (by fun_prop) 1 (ae_norm_exp_le_one hγ hrw))
          (ae_of_all _ fun x => (Real.exp_pos _).le)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_nonneg_of_measure_Iio hγ] with x hx
        rw [max_eq_left hx]

/-- For an admissible configuration, the Laplace transform of the marked sum is the infimum of
the finite products of one-dimensional Laplace factors. -/
theorem lintegral_exp_markSum_eq_iInf (hγ : γ (Iio 0) = 0) {y : ι → ℝ}
    (hy : (Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(r *
        (∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i)).toReal)))
        ∂(Measure.infinitePi fun _ : ι => γ) =
      ⨅ G : Finset ι, ∏ i ∈ G, ENNReal.ofReal (∫ x, Real.exp (-(r * y i * x)) ∂γ) := by
  obtain ⟨F, hF0, hF1, -⟩ := exists_finset_of_unit hy
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    by_cases hi : i ∈ F
    · linarith [hF1 i hi]
    · rw [hF0 i hi]
  rw [lintegral_exp_markSum hγ y F hF0 (fun i _ => hy0 i) hr]
  refine (iInf_prod_eq_prod _ F (fun i => ofReal_integral_exp_le_one hγ
    (mul_nonneg hr (hy0 i))) fun i hi => ?_).symm
  simp [hF0 i hi]

/-- The finite-product Laplace bridge for the marked tail. -/
theorem measure_lt_eq_lintegral_markTail_of_laplace [Countable ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hγ : γ (Iio 0) = 0)
    {S : Ω → ℝ≥0∞} (hS : Measurable S) (hSfin : ∀ᵐ ω ∂P, S ω ≠ ⊤) {Y : Ω → ι → ℝ}
    (hY : Measurable Y)
    (hYadm : ∀ᵐ ω ∂P, (Function.support (Y ω)).Finite ∧ ∀ i, Y ω i ≠ 0 → 1 ≤ Y ω i)
    (hlap : ∀ r : ℝ, 0 < r →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (S ω).toReal))) ∂P =
        ∫⁻ ω, ⨅ F : Finset ι,
          ∏ i ∈ F, ENNReal.ofReal (∫ g, Real.exp (-(r * Y ω i * g)) ∂γ) ∂P)
    (s : ℝ) :
    P {ω | ENNReal.ofReal s < S ω} = ∫⁻ ω, ENNReal.ofReal (markTail γ (Y ω) s) ∂P := by
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  let Sm : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞ := fun p =>
    ∑' i, ENNReal.ofReal (p.1 i) * ENNReal.ofReal (p.2 i)
  have hSm : Measurable Sm := by fun_prop
  let T : Ω × (ι → ℝ) → ℝ≥0∞ := fun q => Sm (Y q.1, q.2)
  have hT : Measurable T := hSm.comp ((hY.comp measurable_fst).prodMk measurable_snd)
  have hSmfin : ∀ y : ι → ℝ, ((Function.support y).Finite ∧ ∀ i, y i ≠ 0 → 1 ≤ y i) →
      ∀ g, Sm (y, g) ≠ ⊤ := by
    intro y hy g
    obtain ⟨F, hF0, hF1, -⟩ := exists_finset_of_unit hy
    simp only [Sm]
    rw [tsum_ofReal_mul_eq y g F hF0 fun i hi => by linarith [hF1 i hi]]
    exact ENNReal.ofReal_ne_top
  let ρ₁ : Measure ℝ := P.map (fun ω => (S ω).toReal)
  let ρ₂ : Measure ℝ := (P.prod μ).map (fun q => (T q).toReal)
  have hρ₁ : ∀ A, MeasurableSet A → ρ₁ A = P ((fun ω => (S ω).toReal) ⁻¹' A) := fun A hA =>
    Measure.map_apply hS.ennreal_toReal hA
  have hρ₂ : ∀ A, MeasurableSet A → ρ₂ A = (P.prod μ) ((fun q => (T q).toReal) ⁻¹' A) :=
    fun A hA => Measure.map_apply hT.ennreal_toReal hA
  -- integrability of the negative exponentials
  have hint : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ], ρ (Iio 0) = 0 →
      ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-r * x)) ρ := by
    intro ρ _ hρ r hr
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have := ae_norm_exp_le_one hρ (w := 1) (by linarith : (0 : ℝ) ≤ r * 1)
    filter_upwards [this] with x hx
    simpa [neg_mul] using hx
  have hρ₁0 : ρ₁ (Iio 0) = 0 := by
    rw [hρ₁ _ measurableSet_Iio]
    convert measure_empty (μ := P)
    ext ω
    simp
  have hρ₂0 : ρ₂ (Iio 0) = 0 := by
    rw [hρ₂ _ measurableSet_Iio]
    convert measure_empty (μ := P.prod μ)
    ext q
    simp
  -- equality of the Laplace transforms
  have hL : ∀ r : ℝ, 0 < r →
      ∫ x, Real.exp (-r * x) ∂ρ₁ = ∫ x, Real.exp (-r * x) ∂ρ₂ := by
    intro r hr
    have hm1 : Measurable (fun ω => Real.exp (-r * (S ω).toReal)) :=
      (measurable_const.mul hS.ennreal_toReal).exp
    have hm2 : Measurable (fun q => Real.exp (-r * (T q).toReal)) :=
      (measurable_const.mul hT.ennreal_toReal).exp
    rw [integral_map hS.ennreal_toReal.aemeasurable (by fun_prop),
      integral_map hT.ennreal_toReal.aemeasurable (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        hm1.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        hm2.aestronglyMeasurable]
    congr 1
    simp only [neg_mul]
    rw [hlap r hr, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hYadm] with ω hω
    exact (lintegral_exp_markSum_eq_iInf hγ hω hr.le).symm
  have hρ : ρ₁ = ρ₂ := BGW.Probability.measure_eq_of_laplace_eq_Ioi (hint ρ₁ hρ₁0)
    (hint ρ₂ hρ₂0) hL
  -- evaluation at the strict tail `(max s 0, ∞)`
  have h1 : P {ω | ENNReal.ofReal s < S ω} = ρ₁ (Ioi (max s 0)) := by
    rw [hρ₁ _ measurableSet_Ioi]
    refine measure_congr ?_
    filter_upwards [hSfin] with ω hω
    change (ENNReal.ofReal s < S ω) = (max s 0 < (S ω).toReal)
    rw [← ofReal_max_zero s, ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _) hω]
  have hE : MeasurableSet ((fun q => (T q).toReal) ⁻¹' Ioi (max s 0)) :=
    hT.ennreal_toReal measurableSet_Ioi
  have h2 : ∫⁻ ω, ENNReal.ofReal (markTail γ (Y ω) s) ∂P = ρ₂ (Ioi (max s 0)) := by
    rw [hρ₂ _ measurableSet_Ioi, Measure.prod_apply hE]
    refine lintegral_congr_ae ?_
    filter_upwards [hYadm] with ω hω
    rw [markTail, ofReal_measureReal]
    congr 1
    ext g
    change (ENNReal.ofReal s < Sm (Y ω, g)) ↔ (max s 0 < (Sm (Y ω, g)).toReal)
    rw [← ofReal_max_zero s, ENNReal.ofReal_lt_iff_lt_toReal (le_max_right _ _)
      (hSmfin _ hω g)]
  rw [h1, h2, hρ]

end

end BGW.Probability.OneLargeJump.CauchyMarkedSumAux
