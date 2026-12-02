/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Scalar.WalkMinimumTail
import BGW.StableTrees.Attraction.DomainCriterion
import BGW.StableTrees.Attraction.LaplaceExpansion
import BGW.StableTrees.SurvivalExpansion
import BGW.StableTrees.Attraction.CanonicalAttraction
import BGW.StableTrees.Attraction.Norming
import BGW.Analysis.RegularVariation.MonotoneDensity

/-!
# Auxiliary normalizer and truncated-moment comparisons

The stable normalizer is compared with the truncated second moment of the step law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.OffSpineAux

open BGW BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Scalar
open BGW.Analysis.RegularVariation
open BGW.StableTrees.Attraction.LaplaceExpansion
open BGW.StableTrees.Attraction.MonotoneDensity
open BGW.StableTrees.Attraction.CanonicalAttraction

private theorem normalizer_moment_tendsto_of_tail {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hα : α < 2)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    ∃ v : ℝ, 0 < v ∧ Tendsto
      (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepLaw μ) (a n) / (a n) ^ 2)
      atTop (𝓝 v) := by
  let ν := stepLaw μ
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  have hatt : IsStableAttracted ν α (Probability.RandomWalk.mean ν) a := by
    dsimp [ν]
    rw [mean_stepLaw h.critical]
    exact stableDomain_isStableAttracted h
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw h.critical
  have hT : IsRegVaryAtTop T (-α) := by
    exact DomainCriterion.rightTail_regularlyVarying hatt (stepLaw_lt_neg_one μ)
      hint hsq hα
  have hA : Tendsto a atTop atTop := Scalar.tendsto_atTop h
  have hG : 0 < -Real.Gamma (1 - α) := (negGamma_eq h.alpha_mem.1 hα).2.2
  have hr : Tendsto (fun n : ℕ =>
      (centeredLaplace ν (1 / a n) - 1) / T (a n)) atTop (𝓝 (-Real.Gamma (1 - α))) := by
    exact (centeredLaplace_tail_ratio ν (stepLaw_lt_neg_one μ) hint
      h.alpha_mem.1 hα hT).comp hA
  have hn : Tendsto (fun n : ℕ => (n : ℝ) *
      (centeredLaplace ν (1 / a n) - 1)) atTop (𝓝 1) := by
    simpa only [one_div, Real.one_rpow] using
      Survival.tendsto_centeredLaplace_stableDomain h (lam := 1) one_pos
  have hnt0 := hn.div hr hG.ne'
  have hnt : Tendsto (fun n : ℕ => (n : ℝ) * T (a n)) atTop
      (𝓝 (1 / (-Real.Gamma (1 - α)))) := by
    apply hnt0.congr'
    filter_upwards [hr.eventually (isOpen_ne.mem_nhds hG.ne')] with n hnz
    have hnz' : (centeredLaplace ν (1 / a n) - 1) / T (a n) ≠ 0 := by
      simpa only [one_div] using hnz
    have hd : centeredLaplace ν (1 / a n) - 1 ≠ 0 := by
      intro hz
      apply hnz'
      exact div_eq_zero_iff.mpr (Or.inl (by simpa only [one_div] using hz))
    have ht : T (a n) ≠ 0 := by
      intro hz
      apply hnz'
      exact div_eq_zero_iff.mpr (Or.inr hz)
    change ((n : ℝ) * (centeredLaplace ν (1 / a n) - 1)) /
      ((centeredLaplace ν (1 / a n) - 1) / T (a n)) = (n : ℝ) * T (a n)
    field_simp
  have hk0 := (truncSecondMoment_div_tendsto ν (stepLaw_lt_neg_one μ)
    h.alpha_mem.1 hα hT).comp hA
  have hprod := hnt.mul hk0
  refine ⟨α / ((2 - α) * (-Real.Gamma (1 - α))),
    div_pos (by linarith [h.alpha_mem.1]) (mul_pos (by linarith) hG), ?_⟩
  have heq : (1 / (-Real.Gamma (1 - α))) * (α / (2 - α)) =
      α / ((2 - α) * (-Real.Gamma (1 - α))) := by
    field_simp [hG.ne', show 2 - α ≠ 0 by linarith]

  rw [heq] at hprod
  apply hprod.congr'
  filter_upwards [hr.eventually (isOpen_ne.mem_nhds hG.ne')] with n hnz
  have hnz' : (centeredLaplace ν (1 / a n) - 1) / T (a n) ≠ 0 := by
    simpa only [one_div] using hnz
  have ht : T (a n) ≠ 0 := by
    intro hz
    apply hnz'
    exact div_eq_zero_iff.mpr (Or.inr hz)
  change (n : ℝ) * T (a n) * (truncSecondMoment ν (a n) / ((a n) ^ 2 * T (a n))) =
    (n : ℝ) * truncSecondMoment ν (a n) / (a n) ^ 2
  field_simp


private theorem normalizer_moment_tendsto_gaussian {μ : PMF ℕ} {a : ℕ → ℝ}
    (h : StableDomain μ 2 a)
    (hsq : ¬ Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepLaw μ) (a n) / (a n) ^ 2)
      atTop (𝓝 2) := by
  let ν := stepLaw μ
  have hatt : IsStableAttracted ν 2 (Probability.RandomWalk.mean ν) a := by
    dsimp [ν]
    rw [mean_stepLaw h.critical]
    exact stableDomain_isStableAttracted h
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw h.critical
  have hK := DomainCriterion.truncSecondMoment_slowlyVarying_unbounded hatt hint hsq
  have hA : Tendsto a atTop atTop := Scalar.tendsto_atTop h
  have hr : Tendsto (fun n : ℕ => (centeredLaplace ν (1 / a n) - 1) /
      (truncSecondMoment ν (a n) / (a n) ^ 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
    exact (gaussian_centeredLaplace_ratio (stepLaw_lt_neg_one μ) hint hK.1 hK.2).comp hA
  have hn : Tendsto (fun n : ℕ => (n : ℝ) *
      (centeredLaplace ν (1 / a n) - 1)) atTop (𝓝 1) := by
    simpa only [one_div, Real.one_rpow] using
      Survival.tendsto_centeredLaplace_stableDomain h (lam := 1) one_pos
  have hlim := hn.div hr (by norm_num : (1 / 2 : ℝ) ≠ 0)
  norm_num only [one_div, inv_inv] at hlim
  apply hlim.congr'
  filter_upwards [hr.eventually (isOpen_ne.mem_nhds (by norm_num : (1 / 2 : ℝ) ≠ 0))]
    with n hnz
  have hnz' : (centeredLaplace ν (1 / a n) - 1) /
      (truncSecondMoment ν (a n) / (a n) ^ 2) ≠ 0 := by
    simpa only [one_div] using hnz
  have hd : centeredLaplace ν (1 / a n) - 1 ≠ 0 := by
    intro hz
    apply hnz'
    exact div_eq_zero_iff.mpr (Or.inl (by simpa only [one_div] using hz))
  have hk : truncSecondMoment ν (a n) / (a n) ^ 2 ≠ 0 := by
    intro hz
    apply hnz'
    exact div_eq_zero_iff.mpr (Or.inr hz)
  dsimp only [ν]
  have hd' : centeredLaplace (stepLaw μ) (1 / a n) - 1 ≠ 0 := by
    simpa only [ν] using hd
  simp only [Pi.div_apply]
  field_simp [hd, hk]


private theorem truncSecondMoment_tendsto_integral_of_integrable_sq {ν : Measure ℤ}
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    Tendsto (truncSecondMoment ν) atTop (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
  have hlim : Tendsto (fun x : ℝ => ∫ z : ℤ,
      {z : ℤ | |(z : ℝ)| ≤ x}.indicator (fun z : ℤ => (z : ℝ) ^ 2) z ∂ν) atTop
      (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z : ℤ => (z : ℝ) ^ 2)
    · exact Eventually.of_forall fun x => (measurable_of_countable _).aestronglyMeasurable
    · filter_upwards [] with x
      filter_upwards [] with z
      by_cases hz : z ∈ {z : ℤ | |(z : ℝ)| ≤ x}
      · simp [Set.indicator_of_mem hz]
      · simp only [Set.indicator_of_notMem hz, norm_zero]
        positivity
    · exact hsq
    · filter_upwards [] with z
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop |(z : ℝ)|] with x hx
      exact (Set.indicator_of_mem (s := {z : ℤ | |(z : ℝ)| ≤ x}) hx
        (fun z : ℤ => (z : ℝ) ^ 2)).symm
  apply hlim.congr'
  filter_upwards [] with x
  rw [integral_indicator MeasurableSet.of_discrete]
  rfl

private theorem normalizer_moment_tendsto_finite {μ : PMF ℕ} {a : ℕ → ℝ}
    (h : StableDomain μ 2 a)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepLaw μ) (a n) / (a n) ^ 2)
      atTop (𝓝 2) := by
  let ν := stepLaw μ
  let V : ℝ := BGW.Probability.RandomWalk.variance ν
  have hatt : IsStableAttracted ν 2 (Probability.RandomWalk.mean ν) a := by
    dsimp [ν]
    rw [mean_stepLaw h.critical]
    exact stableDomain_isStableAttracted h
  have hint : Integrable (fun z : ℤ => (z : ℝ)) ν := integrable_stepLaw h.critical
  have hV : 0 < V := DomainCriterion.variance_pos_of_integrable_sq hatt hint hsq
  have hK : Tendsto (fun n : ℕ => truncSecondMoment ν (a n)) atTop
      (𝓝 (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν)) :=
    (truncSecondMoment_tendsto_integral_of_integrable_sq hsq).comp (Scalar.tendsto_atTop h)
  have hVeq : (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) = V := by
    change (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ) =
      BGW.Probability.RandomWalk.variance (stepLaw μ)
    rw [BGW.Probability.RandomWalk.variance, mean_stepLaw h.critical]
    simp
  rw [hVeq] at hK
  let Q : ℕ → ℝ := fun n => norming ν 2 n / a n
  have hQ : Tendsto Q atTop (𝓝 1) := by
    exact Norming.norming_isEquivalent ν (stepLaw_lt_neg_one μ) hint hatt
  have hlim := (hK.const_mul (2 / V)).mul (hQ.pow 2)
  have hv : 2 / V * V * (1 : ℝ) ^ 2 = 2 := by field_simp
  rw [hv] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ha : a n ≠ 0 := (h.pos n hn).ne'
  have hsqrtV : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV.le
  have hsqrtN : (Real.sqrt ((n : ℝ) / 2)) ^ 2 = (n : ℝ) / 2 :=
    Real.sq_sqrt (by positivity)
  have hnorm : norming ν 2 n = Real.sqrt V * Real.sqrt ((n : ℝ) / 2) :=
    norming_of_integrable_sq hsq 2 n
  dsimp only [Q]
  rw [hnorm, div_pow, mul_pow, hsqrtV, hsqrtN]
  field_simp
  ring


private theorem normalizer_moment_tendsto {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ v : ℝ, 0 < v ∧ Tendsto
      (fun n : ℕ => (n : ℝ) * truncSecondMoment (stepLaw μ) (a n) / (a n) ^ 2)
      atTop (𝓝 v) := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · have hα : α = 2 := DomainCriterion.index_eq_two_of_integrable_sq
      (stableDomain_isStableAttracted h) (integrable_stepLaw h.critical) hsq
    subst α
    exact ⟨2, by norm_num, normalizer_moment_tendsto_finite h hsq⟩
  · rcases lt_or_eq_of_le h.alpha_mem.2 with hα | hα
    · exact normalizer_moment_tendsto_of_tail h hα hsq
    · subst α
      exact ⟨2, by norm_num, normalizer_moment_tendsto_gaussian h hsq⟩

private theorem exists_normalizer_moment_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * (a n) ^ 2 / n ≤ truncSecondMoment (stepLaw μ) (a n) ∧
        truncSecondMoment (stepLaw μ) (a n) ≤ C * (a n) ^ 2 / n := by
  obtain ⟨v, hv, hlim⟩ := normalizer_moment_tendsto h
  refine ⟨v / 2, 2 * v, half_pos hv, by positivity, ?_⟩
  filter_upwards [hlim.eventually (Ioo_mem_nhds (half_lt_self hv)
      (show v < 2 * v by linarith)), eventually_ge_atTop 1] with n hn hn1
  have ha : 0 < (a n) ^ 2 := sq_pos_of_pos (h.pos n hn1)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlo := (lt_div_iff₀ ha).mp hn.1
  have hhi := (div_lt_iff₀ ha).mp hn.2
  constructor
  · apply (div_le_iff₀ hnR).2
    nlinarith
  · apply (le_div_iff₀ hnR).2
    nlinarith


private theorem moment_regularlyVarying {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    BGW.Analysis.RegularVariation.KaramataTransforms.RegularlyVarying
      (truncSecondMoment (stepLaw μ)) (2 - α) := by
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepLaw μ)
  · have hα : α = 2 := DomainCriterion.index_eq_two_of_integrable_sq
      (stableDomain_isStableAttracted h) (integrable_stepLaw h.critical) hsq
    subst α
    let ν := stepLaw μ
    let V : ℝ := BGW.Probability.RandomWalk.variance ν
    have hatt : IsStableAttracted ν 2 (Probability.RandomWalk.mean ν) a := by
      dsimp [ν]
      rw [mean_stepLaw h.critical]
      exact stableDomain_isStableAttracted h
    have hV : 0 < V := DomainCriterion.variance_pos_of_integrable_sq hatt
      (integrable_stepLaw h.critical) hsq
    have hVeq : (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) = V := by
      change (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw μ) =
        BGW.Probability.RandomWalk.variance (stepLaw μ)
      rw [BGW.Probability.RandomWalk.variance, mean_stepLaw h.critical]
      simp
    have hlim : Tendsto (truncSecondMoment ν) atTop (𝓝 V) := by
      rw [← hVeq]
      exact truncSecondMoment_tendsto_integral_of_integrable_sq hsq
    refine ⟨hlim.eventually (Ioi_mem_nhds hV), fun c hc => ?_⟩
    have hcx : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have hlim' := (hlim.comp hcx).div hlim hV.ne'
    rw [div_self hV.ne'] at hlim'
    simp only [sub_self, Real.rpow_zero]
    exact hlim'.congr (fun _ => rfl)
  · rcases lt_or_eq_of_le h.alpha_mem.2 with hα | hα
    · have hatt : IsStableAttracted (stepLaw μ) α
          (Probability.RandomWalk.mean (stepLaw μ)) a := by
        rw [mean_stepLaw h.critical]
        exact stableDomain_isStableAttracted h
      have hT := DomainCriterion.rightTail_regularlyVarying hatt (stepLaw_lt_neg_one μ)
        (integrable_stepLaw h.critical) hsq hα
      exact truncatedMoment_regularlyVarying (stepLaw_lt_neg_one μ)
        h.alpha_mem.1 hα hT
    · subst α
      have hatt : IsStableAttracted (stepLaw μ) 2
          (Probability.RandomWalk.mean (stepLaw μ)) a := by
        rw [mean_stepLaw h.critical]
        exact stableDomain_isStableAttracted h
      have hK := DomainCriterion.truncSecondMoment_slowlyVarying_unbounded
        hatt (integrable_stepLaw h.critical) hsq
      rw [sub_self]
      apply BGW.Analysis.RegularVariation.KaramataTransforms.regularlyVarying_zero_iff.mpr
      exact ⟨hK.2.eventually_gt_atTop 0, hK.1⟩

private theorem moment_slowlyVarying_factor {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    BGW.Analysis.RegularVariation.SlowlyVarying
      (fun x : ℝ => truncSecondMoment (stepLaw μ) x / x ^ (2 - α)) := by
  intro c hc
  have hK := (moment_regularlyVarying h).2 c hc
  have hcρ : c ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hlim := hK.div_const (c ^ (2 - α))
  rw [div_self hcρ] at hlim
  apply hlim.congr'
  filter_upwards [(moment_regularlyVarying h).1, eventually_gt_atTop (0 : ℝ)] with x hKx hx
  have hxρ : x ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [Real.mul_rpow hc.le hx.le]
  field_simp


private theorem exists_moment_potter_upper_direct {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {ε : ℝ} (hε : 0 < ε) :
    ∃ C A : ℝ, 0 < C ∧ ∀ x r : ℝ, A ≤ x → 1 ≤ r →
      C * r ^ (-ε) * (x ^ (2 - α) / (x * r) ^ (2 - α)) *
          truncSecondMoment (stepLaw μ) (x * r) ≤
        truncSecondMoment (stepLaw μ) x := by
  let L : ℝ → ℝ := fun x => truncSecondMoment (stepLaw μ) x / x ^ (2 - α)
  have hρ : 0 ≤ 2 - α := by linarith [h.alpha_mem.2]
  have hmono : Monotone (truncSecondMoment (stepLaw μ)) :=
    GaussianBranch.truncSecondMoment_mono
  have hmeas : Measurable L := hmono.measurable.div
    (Real.continuous_rpow_const hρ).measurable
  have hnn : ∀ x : ℝ, 0 < x → 0 ≤ L x := by
    intro x hx
    exact div_nonneg (GaussianBranch.truncSecondMoment_nonneg' x)
      (Real.rpow_nonneg hx.le _)
  obtain ⟨T, hT0, hp, hT⟩ := BGW.Analysis.RegularVariation.SlowVariation.slow_log_potter
    hmeas hnn (moment_slowlyVarying_factor h) hε
  refine ⟨Real.exp (-ε), Real.exp T, Real.exp_pos _, fun x r hx hr => ?_⟩
  have hxpos : 0 < x := (Real.exp_pos T).trans_le hx
  have hrpos : 0 < r := lt_of_lt_of_le one_pos hr
  have hxrpos : 0 < x * r := mul_pos hxpos hrpos
  have hlogx : T ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 hx
  have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hpx : 0 < L x := by simpa only [Real.exp_log hxpos] using hp (Real.log x) hlogx
  have hpxr : 0 < L (x * r) := by
    simpa only [Real.exp_add, Real.exp_log hxpos, Real.exp_log hrpos] using
      hp (Real.log x + Real.log r) (by linarith)
  have hh := hT (Real.log x) hlogx (Real.log r) hlogr
  have hxr : x * r = Real.exp (Real.log x + Real.log r) := by
    rw [Real.exp_add, Real.exp_log hxpos, Real.exp_log hrpos]
  rw [← hxr, Real.exp_log hxpos] at hh
  have heq : L (x * r) / L x = Real.exp (Real.log (L (x * r)) - Real.log (L x)) := by
    rw [Real.exp_sub, Real.exp_log hpxr, Real.exp_log hpx]
  have hratio : L (x * r) / L x ≤ Real.exp ε * r ^ ε := by
    rw [heq]
    have hhigh := Real.exp_le_exp.2 (abs_le.1 hh).2
    convert hhigh using 1
    rw [Real.rpow_def_of_pos hrpos, ← Real.exp_add]
    congr 1
    ring
  have hmul := (div_le_iff₀ hpx).mp hratio
  dsimp [L] at hmul
  have hmul' : truncSecondMoment (stepLaw μ) (x * r) ≤
      Real.exp ε * r ^ ε * ((x * r) ^ (2 - α) / x ^ (2 - α)) *
        truncSecondMoment (stepLaw μ) x := by
    have hm := (div_le_iff₀ (Real.rpow_pos_of_pos hxrpos _)).mp hmul
    convert hm using 1 ; ring
  calc
    Real.exp (-ε) * r ^ (-ε) * (x ^ (2 - α) / (x * r) ^ (2 - α)) *
        truncSecondMoment (stepLaw μ) (x * r) ≤
      Real.exp (-ε) * r ^ (-ε) * (x ^ (2 - α) / (x * r) ^ (2 - α)) *
        (Real.exp ε * r ^ ε * ((x * r) ^ (2 - α) / x ^ (2 - α)) *
          truncSecondMoment (stepLaw μ) x) := by gcongr
    _ = truncSecondMoment (stepLaw μ) x := by
      rw [Real.rpow_neg hrpos.le]
      field_simp
      rw [← Real.exp_add]
      simp

end BGW.Spine.OffSpineAux
