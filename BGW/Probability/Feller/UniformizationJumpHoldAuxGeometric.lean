/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialSums
public import BGW.Probability.LaplaceUniqueness
public import BGW.Probability.RealWalk
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Geometric mixtures of independent exponential sums

This private helper identifies the positive-rate waiting-time law used when a padded clock is
thinned. The transform calculation treats accepted self-draws and off-state draws identically.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.RealWalk

private theorem lintegral_exp_neg_mul_sum_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ι → Ω → ℝ) (q : ι → ℝ) (s : Finset ι) (c : ℝ) (hc : 0 < c)
    (hE : ∀ i ∈ s, Measurable (E i)) (hind : iIndepFun E P)
    (hlaw : ∀ i ∈ s, P.map (E i) = expMeasure (q i))
    (hq : ∀ i ∈ s, 0 < q i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-c * ∑ i ∈ s, E i ω)) ∂P =
      ∏ i ∈ s, ENNReal.ofReal (q i / (q i + c)) := by
  let X : s → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (-c * E i ω))
  have hXm : ∀ i, Measurable (X i) := fun i => by
    exact (Real.measurable_exp.comp (measurable_const.mul (hE i.1 i.2))).ennreal_ofReal
  have hXi : iIndepFun X P := by
    exact (hind.precomp Subtype.val_injective).comp
      (fun _ x => ENNReal.ofReal (Real.exp (-c * x)))
      (fun _ => (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal)
  have hterm (i : s) :
      ∫⁻ ω, X i ω ∂P = ENNReal.ofReal (q i / (q i + c)) := by
    change (∫⁻ ω, ENNReal.ofReal (Real.exp (-c * E i ω)) ∂P) = _
    rw [← lintegral_map
      (f := fun x : ℝ => ENNReal.ofReal (Real.exp (-c * x))) (by fun_prop) (hE i.1 i.2),
      hlaw i.1 i.2]
    simpa [sub_neg_eq_add] using
      lintegral_exp_mul_expMeasure (r := q i) (c := -c) (hq i.1 i.2)
        (by have := hq i.1 i.2; linarith)
  calc
    (∫⁻ ω, ENNReal.ofReal (Real.exp (-c * ∑ i ∈ s, E i ω)) ∂P) =
        ∫⁻ ω, ∏ i : s, X i ω ∂P := by
      apply lintegral_congr
      intro ω
      change ENNReal.ofReal (Real.exp (-c * ∑ i ∈ s, E i ω)) =
        ∏ i : s, ENNReal.ofReal (Real.exp (-c * E i ω))
      rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (f := fun i : s => Real.exp (-c * E i ω))
        (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
      congr 2
      rw [Finset.mul_sum]
      exact (Finset.sum_attach s (fun i => -c * E i ω)).symm
    _ = ∏ i : s, ∫⁻ ω, X i ω ∂P :=
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hXi hXm
    _ = ∏ i : s, ENNReal.ofReal (q i / (q i + c)) :=
      Finset.prod_congr rfl fun i _ => hterm i
    _ = ∏ i ∈ s, ENNReal.ofReal (q i / (q i + c)) :=
      Finset.prod_attach s (fun i => ENNReal.ofReal (q i / (q i + c)))

private noncomputable def geometricExponentialMixture {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    Measure ℝ :=
  (geometricMeasure ⟨p, hp.le, hp1⟩).bind fun n =>
    (sumLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ (n + 1) : Measure ℝ)

private theorem lintegral_geometricExponentialMixture {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-c * t)) ∂geometricExponentialMixture hp hp1 =
      ENNReal.ofReal (p / (p + c)) := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have hν : Measurable (fun n => (sumLaw ν (n + 1) : Measure ℝ)) :=
    measurable_of_countable _
  have hsum (n : ℕ) :
      ∫⁻ t, ENNReal.ofReal (Real.exp (-c * t)) ∂(sumLaw ν (n + 1) : Measure ℝ) =
        ENNReal.ofReal (1 / (1 + c)) ^ (n + 1) := by
    rw [coe_sumLaw, lintegral_map (by fun_prop) (measurable_partialSum (n + 1))]
    have h := lintegral_exp_neg_mul_sum_of_iIndepFun
      (iidLaw ν : Measure (ℕ → ℝ)) (fun i (ω : ℕ → ℝ) => ω i)
      (fun _ => 1) (Finset.range (n + 1)) c hc
      (fun _ _ => measurable_pi_apply _) (iIndepFun_coord ν)
      (fun i _ => map_coord ν i) (fun _ _ => one_pos)
    simpa [RealWalk.partialSum, Finset.prod_const, ← ENNReal.ofReal_pow (by positivity),
      div_eq_mul_inv] using h
  have hp' : (⟨p, hp.le, hp1⟩ : unitInterval) ≠ 0 := by
    intro h
    have : p = 0 := congrArg Subtype.val h
    linarith
  rw [geometricExponentialMixture, Measure.lintegral_bind hν.aemeasurable (by fun_prop)]
  simp_rw [hsum]
  rw [geometricMeasure_eq hp', lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm (n : ℕ) :
      ENNReal.ofReal ((1 - (⟨p, hp.le, hp1⟩ : unitInterval) : ℝ) ^ n * p) *
          ENNReal.ofReal (1 / (1 + c)) ^ (n + 1) =
        ENNReal.ofReal (p / (1 + c) * ((1 - p) / (1 + c)) ^ n) := by
    change ENNReal.ofReal ((1 - p) ^ n * p) *
      ENNReal.ofReal (1 / (1 + c)) ^ (n + 1) = _
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [pow_succ, div_pow, one_pow]
    field_simp [show 1 + c ≠ 0 by positivity]
  simp_rw [hterm]
  let r : ℝ := (1 - p) / (1 + c)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
  have hr1 : r < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hgeo : HasSum (fun n => p / (1 + c) * r ^ n) (p / (1 + c) / (1 - r)) :=
    (hasSum_geometric_of_lt_one hr hr1).mul_left (p / (1 + c))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (pow_nonneg hr n))
    hgeo.summable, hgeo.tsum_eq]
  congr 1
  dsimp [r]
  field_simp [show p + c ≠ 0 by positivity]
  ring_nf
  rw [← add_mul, mul_inv_cancel₀ (add_pos hp hc).ne']

private theorem isProbabilityMeasure_geometricExponentialMixture
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (geometricExponentialMixture hp hp1) := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have hν : Measurable (fun n => (sumLaw ν (n + 1) : Measure ℝ)) :=
    measurable_of_countable _
  constructor
  rw [geometricExponentialMixture, Measure.bind_apply MeasurableSet.univ hν.aemeasurable]
  simp

private theorem geometricExponentialMixture_eq_expMeasure
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    geometricExponentialMixture hp hp1 = expMeasure p := by
  let _ := isProbabilityMeasure_geometricExponentialMixture hp hp1
  let _ := isProbabilityMeasure_expMeasure hp
  apply measure_eq_of_laplace_eq_Ioi
  · intro c hc
    refine ⟨(by fun_prop : Measurable fun t : ℝ => Real.exp (-c * t)).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun t : ℝ => (Real.exp_pos (-c * t)).le),
      lintegral_geometricExponentialMixture hp hp1 hc]
    exact ENNReal.ofReal_lt_top
  · intro c hc
    simpa using (integral_exp_mul_expMeasure (r := p) (c := -c) hp (by linarith)).1
  · intro c hc
    have hM := lintegral_geometricExponentialMixture hp hp1 hc
    have hE := lintegral_exp_mul_expMeasure (r := p) (c := -c) hp (by linarith)
    have hintM : Integrable (fun t : ℝ => Real.exp (-c * t))
        (geometricExponentialMixture hp hp1) := by
      refine ⟨(by fun_prop : Measurable fun t : ℝ =>
        Real.exp (-c * t)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun t : ℝ => (Real.exp_pos (-c * t)).le), hM]
      exact ENNReal.ofReal_lt_top
    have hintE : Integrable (fun t : ℝ => Real.exp (-c * t)) (expMeasure p) := by
      simpa using (integral_exp_mul_expMeasure (r := p) (c := -c) hp (by linarith)).1
    have hnonneg (μ : Measure ℝ) : 0 ≤ ∫ t, Real.exp (-c * t) ∂μ :=
      integral_nonneg fun t => (Real.exp_pos _).le
    have hofM := ofReal_integral_eq_lintegral_ofReal hintM
      (Eventually.of_forall fun t : ℝ => (Real.exp_pos (-c * t)).le)
    have hofE := ofReal_integral_eq_lintegral_ofReal hintE
      (Eventually.of_forall fun t : ℝ => (Real.exp_pos (-c * t)).le)
    have heq : ENNReal.ofReal (∫ t, Real.exp (-c * t) ∂geometricExponentialMixture hp hp1) =
        ENNReal.ofReal (∫ t, Real.exp (-c * t) ∂expMeasure p) := by
      rw [hofM, hofE, hM]
      simpa [sub_neg_eq_add] using hE.symm
    exact (ENNReal.ofReal_eq_ofReal_iff (hnonneg _) (hnonneg _)).mp heq

private theorem map_geometricExponentialMixture_mul_rate {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) :
    (geometricExponentialMixture hp hp1).map (fun t => p * t) = expMeasure 1 := by
  have hm : Measurable (fun t : ℝ => p * t) := measurable_const.mul measurable_id
  rw [geometricExponentialMixture_eq_expMeasure hp hp1]
  let _ := isProbabilityMeasure_expMeasure hp
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let _ : IsProbabilityMeasure ((expMeasure p).map (fun t => p * t)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro t
  have hs : (fun u : ℝ => p * u) ⁻¹' Iic t = Iic (t / p) := by
    ext u
    change p * u ≤ t ↔ u ≤ t / p
    rw [le_div_iff₀ hp, mul_comm u p]
  rw [Measure.map_apply hm measurableSet_Iic, hs, ← ofReal_cdf, ← ofReal_cdf,
    cdf_expMeasure_eq hp, cdf_expMeasure_eq (show 0 < (1 : ℝ) from one_pos)]
  have ht : 0 ≤ t / p ↔ 0 ≤ t := (le_div_iff₀ hp).trans (by simp)
  simp only [ht, one_mul, mul_div_cancel₀ _ hp.ne']

end BGW.Probability.Feller.UniformizationJumpHoldAux
