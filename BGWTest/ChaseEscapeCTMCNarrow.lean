/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.ChaseEscapeCTMC
import BGW.Probability.ExponentialResidual

/-!
# Narrow consumer for the chase--escape CTMC

These examples use the ordinary public import boundary.  They check the transition kernels,
finite-cylinder interface, source-clock coupling, count observables and finite-set adapter,
including boundary cases.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open Set Function

/-! ### Local one-child fixture -/
/-- The locally finite tree whose only non-root vertex is `[1]`. -/
private def chaseEscapeOneChildTree : Tree :=
  prune (fun u => if u = [] then 1 else 0)
/-- The full vertex set of `chaseEscapeOneChildTree`. -/
private def chaseEscapeOneChildVertices : Finset Address := {[], [1]}
private theorem finite_pair_sum {β : Type*} [AddCommMonoid β]
    (f : ↥chaseEscapeOneChildVertices → β) : (∑ x, f x) = f ⟨[], by simp
    [chaseEscapeOneChildVertices]⟩ +
      (f ⟨[1], by simp [chaseEscapeOneChildVertices]⟩ + 0) := by
  rfl
private theorem expMeasure_Iio_zero {r : ℝ} : expMeasure r (Iio 0) = 0 := by
  change (volume.withDensity (exponentialPDF r)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio, lintegral_exponentialPDF_of_nonpos le_rfl]

private theorem expMeasure_Ici_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Ici 0) = 1 := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), expMeasure_Iio_zero,
    measure_univ]
  simp

private theorem expMeasure_Iic_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
    BGW.Probability.expMeasure_Ioi_of_nonneg hr hx, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]

private theorem expMeasure_Icc_zero_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Icc 0 x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  rw [← expMeasure_Iic_of_nonneg hr hx, ← Iio_union_Icc_eq_Iic hx,
    measure_union (by
      rw [Set.disjoint_left]
      intro a ha ha'
      exact (not_le_of_gt ha ha'.1).elim) measurableSet_Icc,
    expMeasure_Iio_zero, zero_add]

private theorem expMeasure_Ioc_of_nonneg {r x y : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hxy : x ≤ y) :
    expMeasure r (Ioc x y) = ENNReal.ofReal (Real.exp (-(r * x)) - Real.exp (-(r * y))) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have ht : Ioi y ⊆ Ioi x := Ioi_subset_Ioi hxy
  have hm : expMeasure r (Ioc x y) = expMeasure r (Ioi x) - expMeasure r (Ioi y) := by
    rw [← Ioi_sdiff_Ioi, measure_sdiff ht nullMeasurableSet_Ioi (measure_ne_top _ _)]
  rw [hm, BGW.Probability.expMeasure_Ioi_of_nonneg hr hx,
    BGW.Probability.expMeasure_Ioi_of_nonneg hr (hx.trans hxy),
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

private theorem integral_exp_mul_interval {c t : ℝ} (hc : c ≠ 0) :
    (∫ x in (0 : ℝ)..t, Real.exp (c * x)) = (Real.exp (c * t) - 1) / c := by
  have hd (x : ℝ) : deriv (fun x => Real.exp (c * x) / c) x = Real.exp (c * x) := by
    simpa [hc] using (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).deriv
  rw [intervalIntegral.integral_deriv_eq_sub'
    (f := fun x => Real.exp (c * x) / c) (funext hd)
    (fun x _ => (((Real.hasDerivAt_exp (c * x)).comp x
      ((hasDerivAt_id x).const_mul c)).div_const c).differentiableAt) (by fun_prop)]
  simp [mul_zero, Real.exp_zero]
  field_simp

private theorem oneChild_truncated_lintegral (lam s : ℝ) (hlam : 0 < lam) (hs : 0 ≤ s) :
    (∫⁻ r in Icc 0 s, ENNReal.ofReal
      ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r))) ∂expMeasure (1 : ℝ)) =
    ENNReal.ofReal (Real.exp (-s) * (s - (1 - Real.exp (-(lam * s))) / lam)) := by
  let F : ℝ → ℝ := fun r =>
    (1 - Real.exp (-(lam * r))) * Real.exp (-(s - r))
  have hF : Continuous F := by
    dsimp [F]
    fun_prop
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsFiniteMeasureOnCompacts (expMeasure (1 : ℝ)) :=
    ⟨fun _K _hK => measure_lt_top _ _⟩
  have hint : IntegrableOn F (Icc 0 s) (expMeasure (1 : ℝ)) := by
    exact hF.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr =>
      mul_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hr.1))))
        (Real.exp_pos _).le)]
  congr 1
  change (∫ r in Icc 0 s, F r ∂expMeasure (1 : ℝ)) = _
  have hreal : (∫ r in Icc 0 s, F r ∂expMeasure (1 : ℝ)) =
      ∫ r in Icc 0 s, Real.exp (-r) * F r := by
    change (∫ r in Icc 0 s, F r ∂volume.withDensity (exponentialPDF (1 : ℝ))) = _
    rw [← integral_indicator measurableSet_Icc]
    rw [integral_withDensity_eq_integral_toReal_smul
      (BGW.Probability.measurable_exponentialPDF (1 : ℝ))
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Icc (0 : ℝ) s
    · simp only [Set.indicator_of_mem hr, smul_eq_mul]
      rw [exponentialPDF_of_nonneg hr.1,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 : ℝ) * Real.exp (-(1 * r)))]
      simp only [one_mul]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hr0 : 0 ≤ r
      · simp
      · simp [exponentialPDF_of_neg (lt_of_not_ge hr0)]
  rw [hreal, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hfun : (fun r => Real.exp (-r) * F r) =
      fun r => Real.exp (-s) * (1 - Real.exp (-(lam * r))) := by
    funext r
    dsimp [F]
    rw [show -s = -r + -(s - r) by ring, Real.exp_add]
    ring
  have hi₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s := intervalIntegrable_const
  have hi₂ : IntervalIntegrable (fun x : ℝ => Real.exp (-(lam * x))) volume 0 s :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-(lam * x))).intervalIntegrable 0 s
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const]
  have heq : (∫ x in (0 : ℝ)..s, Real.exp (-(lam * x))) =
      (Real.exp (-(lam * s)) - 1) / (-lam) := by
    simpa only [neg_mul] using
      (integral_exp_mul_interval (c := -lam) (t := s) (neg_ne_zero.mpr hlam.ne'))
  rw [heq]
  simp
  field_simp [hlam.ne']
  ring

private theorem oneChild_clock_cylinder_formula {lam s t : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ)))
      {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.2.1 ≤ s ∧
        0 ≤ p.2.2 ∧ s < p.1 + p.2.2} =
    ENNReal.ofReal ((1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t)) + Real.exp (-s) *
        (s - (1 - Real.exp (-(lam * s))) / lam)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let E := (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ)))
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.1 ≤ t ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.2.1 ≤ s ∧
      0 ≤ p.2.2 ∧ s < p.1 + p.2.2}
  let S₁ : Set (ℝ × (ℝ × ℝ)) := Ioc s t ×ˢ (Icc 0 s ×ˢ Ici 0)
  let S₂ : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)}
  have hS : S = S₁ ∪ S₂ := by
    ext p
    simp only [S, S₁, S₂, mem_union, mem_prod, mem_Ioc, mem_Icc, mem_Ici, mem_Ioi,
      mem_ofPred_eq]
    constructor
    · rintro ⟨hr0, hrt, hi0, hir, his, hq0, hsq⟩
      by_cases hrs : s < p.1
      · exact Or.inl ⟨⟨hrs, hrt⟩, ⟨⟨hi0, his⟩, hq0⟩⟩
      · exact Or.inr ⟨⟨hr0, le_of_not_gt hrs⟩, ⟨hi0, hir⟩, by linarith⟩
    · rintro (⟨⟨hrs, hrt⟩, ⟨hi0, his⟩, hq0⟩ | ⟨⟨hr0, hrs⟩, ⟨hi0, hir⟩, hq⟩)
      · exact ⟨by linarith, hrt, hi0, his.trans_lt hrs |>.le, his, hq0, by linarith⟩
      · have hq0 : 0 ≤ p.2.2 := by linarith [sub_nonneg.mpr hrs]
        exact ⟨hr0, hrs.trans hst, hi0, hir, hir.trans hrs, hq0, by linarith⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    exact (not_lt_of_ge hp₂.1.2 hp₁.1.1).elim
  have hm₁ : MeasurableSet S₁ :=
    measurableSet_Ioc.prod (measurableSet_Icc.prod measurableSet_Ici)
  have hm₂ : MeasurableSet S₂ := by
    dsimp [S₂]
    measurability
  have hm : MeasurableSet S := hS ▸ hm₁.union hm₂
  have h₁ : E S₁ = ENNReal.ofReal ((1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t))) := by
    dsimp [E, S₁]
    rw [Measure.prod_prod, Measure.prod_prod,
      expMeasure_Ioc_of_nonneg zero_lt_one hs hst,
      expMeasure_Icc_zero_of_nonneg hlam hs, expMeasure_Ici_zero zero_lt_one, mul_one]
    simp only [one_mul]
    rw [← ENNReal.ofReal_mul (by
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hst)))]
    congr 1
    ring
  have h₂ : E S₂ = ENNReal.ofReal (Real.exp (-s) *
      (s - (1 - Real.exp (-(lam * s))) / lam)) := by
    dsimp [E, S₂]
    rw [Measure.prod_apply hm₂]
    have hsec (r : ℝ) : ((expMeasure lam).prod (expMeasure (1 : ℝ)))
        (Prod.mk r ⁻¹' {p | p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧
          p.2.2 ∈ Ioi (s - p.1)}) =
        (Icc 0 s).indicator (fun r => ENNReal.ofReal
          ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r)))) r := by
      by_cases hr : r ∈ Icc 0 s
      · rw [Set.indicator_of_mem hr]
        have hpre : Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) |
            p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)} =
            Icc 0 r ×ˢ Ioi (s - r) := by
          ext ⟨i, q⟩
          simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_Icc, mem_Ioi]
          constructor
          · exact fun h => ⟨h.2.1, h.2.2⟩
          · exact fun h => ⟨hr, h.1, h.2⟩
        rw [hpre, Measure.prod_prod,
          expMeasure_Icc_zero_of_nonneg hlam hr.1,
          BGW.Probability.expMeasure_Ioi_of_nonneg zero_lt_one (sub_nonneg.mpr hr.2),
          ← ENNReal.ofReal_mul (by
            exact sub_nonneg.mpr
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hr.1))))]
        simp only [one_mul]
      · rw [Set.indicator_of_notMem hr]
        have hempty : Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) |
            p.1 ∈ Icc 0 s ∧ p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)} = ∅ := by
          ext ⟨i, q⟩
          simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => hr h.1
        rw [hempty, measure_empty]
    rw [show (fun r : ℝ => ((expMeasure lam).prod (expMeasure (1 : ℝ)))
        (Prod.mk r ⁻¹' {p : ℝ × (ℝ × ℝ) | p.1 ∈ Icc 0 s ∧
          p.2.1 ∈ Icc 0 p.1 ∧ p.2.2 ∈ Ioi (s - p.1)})) =
        (Icc 0 s).indicator (fun r => ENNReal.ofReal
          ((1 - Real.exp (-(lam * r))) * Real.exp (-(s - r)))) from funext hsec]
    rw [lintegral_indicator measurableSet_Icc]
    exact oneChild_truncated_lintegral lam s hlam hs
  have hfirst : 0 ≤ (1 - Real.exp (-(lam * s))) *
      (Real.exp (-s) - Real.exp (-t)) := by
    exact mul_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hs))))
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hst)))
  have hsecond : 0 ≤ Real.exp (-s) * (s - (1 - Real.exp (-(lam * s))) / lam) := by
    apply mul_nonneg (Real.exp_pos _).le
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hlam).2
    have hle := Real.add_one_le_exp (-(lam * s))
    nlinarith
  change E S = _
  rw [hS, measure_union hdisj hm₂, h₁, h₂, ENNReal.ofReal_add hfirst hsecond]
private theorem oneChild_threeClock_law (lam : ℝ) (hlam : 0 < lam) :
    (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
      (fun c => ((c []).1, ((c [1]).2, (c [1]).1))) =
        (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ))) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  have hpair : (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
      (fun c => (c [], c [1])) = ((expMeasure (1 : ℝ)).prod (expMeasure lam)).prod
        ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    Measure.infinitePi_map_eval_prod (by decide)
  have he : (fun c : Address → ℝ × ℝ => ((c []).1, ((c [1]).2, (c [1]).1))) =
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.swap)) ∘
        (fun c : Address → ℝ × ℝ => (c [], c [1])) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), hpair,
    show (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.1, z.2.swap)) =
      Prod.map Prod.fst Prod.swap by rfl,
    ← Measure.map_prod_map _ _ measurable_fst measurable_swap,
    Measure.map_fst_prod, measure_univ, one_smul, Measure.prod_swap]

private theorem oneChild_threeClock_nonneg (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
      0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  have hfirst (u : Address) :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).1) = expMeasure (1 : ℝ) := by
    change Measure.map (Prod.fst ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  have hsecond (u : Address) :
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)).map
        (fun c => (c u).2) = expMeasure lam := by
    change Measure.map (Prod.snd ∘ fun c : Address → ℝ × ℝ => c u)
      (Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply u),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  have hnnfst (u : Address) :
      ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
        0 ≤ (c u).1 := by
    apply (ae_map_iff (measurable_pi_apply u).fst.aemeasurable measurableSet_Ici).1
    rw [hfirst u]
    exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one
  have hnnsnd (u : Address) :
      ∀ᵐ c ∂Measure.infinitePi (fun _ : Address => (expMeasure 1).prod (expMeasure lam)),
        0 ≤ (c u).2 := by
    apply (ae_map_iff (measurable_pi_apply u).snd.aemeasurable measurableSet_Ici).1
    rw [hsecond u]
    exact BGW.Probability.expMeasure_ae_nonneg hlam
  filter_upwards [hnnfst [], hnnfst [1], hnnsnd [1]] with c hr hcR hcI
  exact ⟨hr, hcI, hcR⟩
private theorem oneChild_infectionTime_nil (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime {[]} c [] = 0 := by
  simp [chaseEscapeInfectionTime]

private theorem oneChild_infectionTime_one (c : Address → ℝ × ℝ) :
    chaseEscapeInfectionTime {[]} c [1] = (c [1]).2 := by
  let F : Address → ℕ → ℝ → ℝ := fun v j ih =>
    if v ++ [j] ∈ ({[]} : Finset Address) then 0 else ih + (c (v ++ [j])).2
  have hrec : List.reverseRecOn (([] : Address) ++ [1]) 0 F =
      F [] 1 (List.reverseRecOn [] 0 F) := List.reverseRecOn_concat 1 [] 0 F
  change List.reverseRecOn [1] 0 F = (c [1]).2
  calc
    _ = F [] 1 (List.reverseRecOn [] 0 F) := hrec
    _ = (c [1]).2 := by simp [F]

private theorem oneChild_recoveryTime_nil (c : Address → ℝ × ℝ) :
    chaseEscapeRecoveryTime 0 c [] = (c []).1 := by
  simp [chaseEscapeRecoveryTime]

private theorem oneChild_recoveryTime_one (c : Address → ℝ × ℝ) :
    chaseEscapeRecoveryTime 0 c [1] = (c []).1 + (c [1]).1 := by
  simp [chaseEscapeRecoveryTime, Fin.sum_univ_two]

private theorem oneChild_survives_nil (c : Address → ℝ × ℝ) :
    chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [] := by
  refine ⟨trivial, fun k hk => ?_⟩
  simp [chaseEscapeSurvivalGate]

private theorem oneChild_gate_one (c : Address → ℝ × ℝ) :
    chaseEscapeSurvivalGate {[]} 0 c [1] ↔ (c [1]).2 ≤ (c []).1 := by
  rw [chaseEscapeSurvivalGate]
  simp only [Finset.mem_singleton, List.cons_ne_nil, oneChild_infectionTime_one,
    List.length_singleton, Fin.sum_univ_one, Fin.val_zero, List.take_zero, zero_add]
  simp

private theorem oneChild_survives_one (c : Address → ℝ × ℝ) :
    chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [1] ↔ (c [1]).2 ≤ (c []).1 := by
  constructor
  · intro h
    exact (oneChild_gate_one c).1 (h.2 1 (by simp))
  · intro hg
    refine ⟨by simp [chaseEscapeOneChildTree, Present, degree_prune], ?_⟩
    intro k hk
    have hk' : k = 0 ∨ k = 1 := by
      simp only [List.length_singleton, Finset.mem_range] at hk
      omega
    rcases hk' with rfl | rfl
    · simp [chaseEscapeSurvivalGate]
    · exact (oneChild_gate_one c).2 hg
private theorem chaseEscapeStatus_sum {α : Type*} [AddCommMonoid α] (f : ChaseEscapeStatus → α)
    : (∑ x : ChaseEscapeStatus, f x) = f .S + (f .I + (f .R + 0)) := by
  rfl
private theorem chaseEscape_oneChild_totalRate_initial (lam : ℝ) (hlam : 0 < lam) :
    chaseEscapeTotalRate chaseEscapeOneChildTree lam chaseEscapeOneChildVertices
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) = 1 + lam := by
  classical
  rw [chaseEscapeTotalRate, Fintype.sum_sigma]
  simp_rw [chaseEscapeStatus_sum]
  rw [finite_pair_sum]
  norm_num [hlam, Finset.sum_attach, chaseEscapeTransitionRate_eq, chaseEscapeInfectionRate,
    chaseEscapeRecoveryRate, chaseEscapeInfectedNeighbours, chaseEscapeRecoveredNeighbours,
    chaseEscapeRestrictConfig, chaseEscapeInitialConfig, chaseEscapeOneChildTree,
    chaseEscapeOneChildVertices, prune, pruneRaw, Present, child, degree]
private theorem chaseEscape_oneChild_holding_law (lam : ℝ) (hlam : 0 < lam) :
    ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
    (chaseEscapeRestrictConfig chaseEscapeOneChildVertices (chaseEscapeInitialConfig
    chaseEscapeOneChildTree {[]}))).map Prod.fst = expMeasure (1 + lam) := by
  rw [chaseEscapeExitKernel_map_fst, chaseEscape_oneChild_totalRate_initial lam hlam]
  simp only [ite_eq_right (by positivity : 1 + lam ≠ 0)]
private theorem chaseEscape_oneChild_infectionFirst_probability (lam : ℝ) (hlam : 0 < lam) :
    ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
    (chaseEscapeRestrictConfig chaseEscapeOneChildVertices (chaseEscapeInitialConfig
    chaseEscapeOneChildTree {[]}))) {p | p.2 ⟨[1], by simp [chaseEscapeOneChildVertices]⟩ = .I}
    = ENNReal.ofReal (lam / (1 + lam)) := by
  have hne : (⟨[1], by simp [chaseEscapeOneChildVertices]⟩ :
      ↥chaseEscapeOneChildVertices) ≠ ⟨[], by simp [chaseEscapeOneChildVertices]⟩ := by
    intro h
    have hv := congrArg Subtype.val h
    simp at hv
  let u₁ : ↥chaseEscapeOneChildVertices :=
    ⟨[1], by simp [chaseEscapeOneChildVertices]⟩
  have hm : MeasurableSet {c : ChaseEscapeFiniteConfig chaseEscapeOneChildVertices |
      c u₁ = ChaseEscapeStatus.I} := measurableSet_eq_fun (by fun_prop) measurable_const
  have H := congrArg (fun m : Measure (ChaseEscapeFiniteConfig chaseEscapeOneChildVertices) =>
    m {c | c u₁ = ChaseEscapeStatus.I}) (chaseEscapeExitKernel_map_snd
      chaseEscapeOneChildTree lam chaseEscapeOneChildVertices
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})))
  rw [Measure.map_apply measurable_snd hm] at H
  change ((chaseEscapeExitKernel chaseEscapeOneChildTree lam chaseEscapeOneChildVertices)
      (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
        (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})))
    (Prod.snd ⁻¹' {c | c u₁ = ChaseEscapeStatus.I}) = _
  rw [H, chaseEscape_oneChild_totalRate_initial lam hlam]
  simp only [ite_eq_right (by positivity : 1 + lam ≠ 0)]
  rw [Measure.smul_apply]
  have hsum : (∑ q : ChaseEscapeTransition chaseEscapeOneChildVertices,
      ENNReal.ofReal (chaseEscapeTransitionRate chaseEscapeOneChildTree lam
        chaseEscapeOneChildVertices (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
          (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) q) •
        Measure.dirac (chaseEscapeApplyTransition
          (chaseEscapeRestrictConfig chaseEscapeOneChildVertices
            (chaseEscapeInitialConfig chaseEscapeOneChildTree {[]})) q))
      {c | c u₁ = ChaseEscapeStatus.I} = ENNReal.ofReal lam := by
    rw [Fintype.sum_sigma]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp only [chaseEscapeStatus_sum]
    rw [finite_pair_sum (β := ℝ≥0∞)]
    norm_num [hlam, hne, Set.indicator_apply, Function.update, degree,
      chaseEscapeApplyTransition, chaseEscapeTransitionRate_eq,
      chaseEscapeInfectionRate, chaseEscapeRecoveryRate, chaseEscapeInfectedNeighbours,
      chaseEscapeRecoveredNeighbours, chaseEscapeRestrictConfig, chaseEscapeInitialConfig,
      chaseEscapeOneChildTree, chaseEscapeOneChildVertices, prune, pruneRaw, Present, child, u₁]
  rw [hsum, smul_eq_mul, ENNReal.ofReal_div_of_pos (by positivity : 0 < 1 + lam)]
  simp only [div_eq_mul_inv, mul_comm]
private theorem chaseEscape_oneChild_timedCylinder (lam : ℝ) (hlam : 0 < lam) (μ : Measure
    ChaseEscapePath) (hμ : ChaseEscapeRateLaw chaseEscapeOneChildTree lam {[]} μ) {s t : ℝ≥0}
    (hst : s ≤ t) : μ {X | X s [1] = .I ∧ X t [] = .R} = ENNReal.ofReal ((1 - Real.exp (-(lam *
    (s : ℝ)))) * (Real.exp (-(s : ℝ)) - Real.exp (-(t : ℝ))) +
      Real.exp (-(s : ℝ)) * ((s : ℝ) - (1 - Real.exp (-(lam * (s : ℝ)))) / lam)) := by
  rw [chaseEscapeCTMC_eq_clockCoupling chaseEscapeOneChildTree lam hlam μ hμ]
  have hm : MeasurableSet {X : ChaseEscapePath | X s [1] = .I ∧ X t [] = .R} := by measurability
  rw [chaseEscapeClockPathLaw, Measure.map_apply
    (measurable_chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0) hm]
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : Address, IsProbabilityMeasure ((expMeasure (1 : ℝ)).prod (expMeasure lam)) :=
    fun _ => inferInstance
  let g : (Address → ℝ × ℝ) → ℝ × (ℝ × ℝ) :=
    fun c => ((c []).1, ((c [1]).2, (c [1]).1))
  have hg : Measurable g := by fun_prop
  have hglaw : (chaseEscapeClockFieldLaw lam).map g =
      (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure (1 : ℝ))) := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    exact oneChild_threeClock_law lam hlam
  have hgood : ∀ᵐ c ∂chaseEscapeClockFieldLaw lam,
      0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1 := by
    rw [chaseEscapeClockFieldLaw, dite_eq_left hlam]
    exact oneChild_threeClock_nonneg lam hlam
  have hchild (c : Address → ℝ × ℝ) :
      chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ↔
      (c [1]).2 ≤ (c []).1 ∧ (c [1]).2 ≤ (s : ℝ) ∧
        (s : ℝ) < (c []).1 + (c [1]).1 := by
    rw [chaseEscapeClockPath]
    by_cases hg : (c [1]).2 ≤ (c []).1
    · have hs := (oneChild_survives_one c).2 hg
      rw [ite_eq_left hs, oneChild_recoveryTime_one,
      oneChild_infectionTime_one]
      split_ifs <;> simp_all
    · have hs : ¬chaseEscapeSurvives chaseEscapeOneChildTree {[]} 0 c [1] :=
        fun h => hg ((oneChild_survives_one c).1 h)
      rw [ite_eq_right hs]
      simp_all
  have hroot (c : Address → ℝ × ℝ) :
      chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R ↔
      (c []).1 ≤ (t : ℝ) := by
    rw [chaseEscapeClockPath, ite_eq_left (oneChild_survives_nil c),
    oneChild_recoveryTime_nil,
    oneChild_infectionTime_nil]
    split_ifs <;> simp_all
  let S : Set (ℝ × (ℝ × ℝ)) := {p | 0 ≤ p.1 ∧ p.1 ≤ (t : ℝ) ∧ 0 ≤ p.2.1 ∧
    p.2.1 ≤ p.1 ∧ p.2.1 ≤ (s : ℝ) ∧ 0 ≤ p.2.2 ∧ (s : ℝ) < p.1 + p.2.2}
  have hset : {c | chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ∧
        chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R} ∩
      {c | 0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1} = g ⁻¹' S := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hchild, hroot, Set.mem_preimage, S, g]
    aesop
  calc
    _ = (chaseEscapeClockFieldLaw lam)
        ({c | chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c s [1] = .I ∧
          chaseEscapeClockPath chaseEscapeOneChildTree {[]} 0 c t [] = .R} ∩
        {c | 0 ≤ (c []).1 ∧ 0 ≤ (c [1]).2 ∧ 0 ≤ (c [1]).1}) := by
      apply measure_congr
      filter_upwards [hgood] with c hc
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      exact propext ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩
    _ = (chaseEscapeClockFieldLaw lam) (g ⁻¹' S) := congrArg _ hset
    _ = ((chaseEscapeClockFieldLaw lam).map g) S :=
      (Measure.map_apply hg (by dsimp [S]; measurability)).symm
    _ = _ := by
      rw [hglaw]
      exact oneChild_clock_cylinder_formula hlam s.coe_nonneg hst

/-- The corrected equal-time cylinder, for every duration including strictly positive ones. -/
private theorem chaseEscape_oneChild_timedCylinder_sameTime (lam : ℝ) (hlam : 0 < lam)
    (μ : Measure ChaseEscapePath) (hμ : ChaseEscapeRateLaw chaseEscapeOneChildTree lam {[]} μ)
    (s : ℝ≥0) : μ {X | X s [1] = .I ∧ X s [] = .R} = ENNReal.ofReal
      ((1 - Real.exp (-(lam * (s : ℝ)))) * (Real.exp (-(s : ℝ)) - Real.exp (-(s : ℝ))) +
        Real.exp (-(s : ℝ)) * ((s : ℝ) - (1 - Real.exp (-(lam * (s : ℝ)))) / lam)) :=
  chaseEscape_oneChild_timedCylinder lam hlam μ hμ le_rfl

example (T : Tree) (lam : ℝ) (U : Finset Address) (c : ChaseEscapeFiniteConfig U)
    (q : ChaseEscapeTransition U) := chaseEscapeTransitionRate_eq T lam U c q

example (T : Tree) (lam : ℝ) (U : Finset Address) (c : ChaseEscapeFiniteConfig U) :=
  chaseEscapeExitKernel_map_fst T lam U c

example (T : Tree) (lam : ℝ) (U : Finset Address) (c : ChaseEscapeFiniteConfig U) :=
  chaseEscapeExitKernel_map_snd T lam U c

example (U : Finset Address) : Measurable (chaseEscapeRestrictPath U) :=
  measurable_chaseEscapeRestrictPath U

example {U V : Finset Address} (hUV : U ⊆ V) :
    Measurable (chaseEscapeFiniteRestrictPath hUV) :=
  measurable_chaseEscapeFiniteRestrictPath hUV

example : Measurable chaseEscapeEverInfected := measurable_chaseEscapeEverInfected

example (n : ℕ) : Measurable (fun X => chaseEscapeGenerationCount X n) :=
  measurable_chaseEscapeGenerationCount n

example : Measurable chaseEscapeEverInfectedCount :=
  measurable_chaseEscapeEverInfectedCount

example (T : Tree) (lam : ℝ) (A : Finset Address) (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw T lam A μ) (t : ℝ≥0) (u : Address) (hu : ¬Present T u) :
    ∀ᵐ X ∂μ, X t u = ChaseEscapeStatus.S := hμ.2.2 t u hu

example (T : Tree) (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw T lam {[]} μ) :
    μ = chaseEscapeClockPathLaw T lam {[]} 0 :=
  chaseEscapeCTMC_eq_clockCoupling T lam hlam μ hμ

example (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw leaf lam {[]} μ) :
    μ {X | X 0 [] = ChaseEscapeStatus.I} = 1 := by
  rw [chaseEscape_leaf_infected_probability lam hlam μ hμ 0]
  simp

example (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} μ) :
    μ {X | (1 : ℝ≥0∞) < chaseEscapeEverInfectedCount X} =
      ENNReal.ofReal (2 * sharedShiftCriticalRate 2 /
        (1 + 2 * sharedShiftCriticalRate 2)) :=
  chaseEscape_binary_root_count_gt_one μ hμ

example :
    (chaseEscapeClockPathLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} 0)
        {X | (1 : ℝ≥0∞) < chaseEscapeEverInfectedCount X} =
      ENNReal.ofReal (2 * sharedShiftCriticalRate 2 /
        (1 + 2 * sharedShiftCriticalRate 2)) := by
  apply chaseEscape_binary_root_count_gt_one
  apply chaseEscapeClockPathLaw_rateLaw _ _ (sharedShiftCriticalRate_pos (by norm_num))
  simp [IsChaseEscapeSubtree]

example :
    (chaseEscapeBoundary {[], [1]}).image List.length = {1, 2} ∧
      ((chaseEscapeBoundary {[], [1]}).filter fun u => u.length = 2).card = 2 :=
  chaseEscape_boundary_depths_fixture

example (c : Address → ℝ) :
    chaseEscapeBoundaryRecoveryTime [1, 1] c = chaseEscapeBoundaryRecoveryTime [1, 2] c :=
  chaseEscape_shared_boundaryRecovery_fixture c

example :
    chaseEscapeClockFieldLaw (sharedShiftCriticalRate 2) = chaseEscapeClockLaw :=
  chaseEscapeClockFieldLaw_critical

example (lam : ℝ) (hlam : 0 < lam) (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree lam {[]} μ) (n : ℕ) :=
  chaseEscapeCTMC_generationCount_eq lam hlam μ hμ n

example (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[]} μ) :=
  chaseEscapeCTMC_totalCount_eq μ hμ

example (A : Finset Address) (hA : IsChaseEscapeInitialSet A) (μ : Measure ChaseEscapePath)
    (hμ : ChaseEscapeRateLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) A μ) (n : ℕ) :=
  chaseEscapeFiniteSetCTMCTail_eq_clock A hA μ hμ n

example (n : ℕ) :
    chaseEscapeFiniteSetCTMCTail
        (chaseEscapeClockPathLaw chaseEscapeBinaryTree (sharedShiftCriticalRate 2) {[], [1]} 0) n =
      chaseEscapeFiniteSetTail {[], [1]} n := by
  have hA : IsChaseEscapeInitialSet {[], [1]} := by
    norm_num [IsChaseEscapeInitialSet, IsBinaryAddress]
  apply chaseEscapeFiniteSetCTMCTail_eq_clock _ hA
  apply chaseEscapeClockPathLaw_rateLaw _ _ (sharedShiftCriticalRate_pos (by norm_num))
  exact ⟨hA.1, fun u hu => (present_chaseEscapeBinaryTree u).2 (hA.2.1 u hu), hA.2.2⟩

end BGW.BranchingRandomWalk
