/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.ArmendarizLoulakis
public import BGW.LocallyFinite.MaximumDeletion
public import BGW.LocallyFinite.SurvivalBridges

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Narrow consumer for the index-one Cauchy adapters -/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter ProbabilityTheory BGW.Analysis.RegularVariation BGW.StableTrees.Attraction
open scoped BigOperators Topology

noncomputable section

/-- The mean identity `E[ξ - 1] = m - 1 = -(1 - m)` for the increment law of an integrable
offspring law. -/
private theorem integral_incrementLaw_eq_neg {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) μ) {m : ℝ} (hm : (∫ k, (k : ℝ) ∂μ) = m) :
    (∫ z, (z : ℝ) ∂BGW.Probability.WordStatistics.incrementLaw μ) = -(1 - m) := by
  rw [BGW.Probability.WordStatistics.incrementLaw, integral_map
    (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hint (integrable_const _), hm]
  simp

/-- The completed scale, maximum-tail, and summability interfaces compose with their hypotheses. -/
theorem cauchyAdapters_completed_interfaces
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop) (γ : ℝ) :
    Summable (fun k : ℕ => L k / (k : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < cauchyALScale L a n) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (ε * (n : ℝ)) / cauchyALScale L a n)
        atTop atTop) ∧
      (∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → Tendsto (fun n : ℕ => (n : ℝ) *
        (translatedStepLaw ν γ).real
          (Set.Ioi (ε * (n : ℝ) - A * cauchyALScale L a n))) atTop (𝓝 0)) := by
  have hsum := hν.summable_localModel hpos hlocal
  exact ⟨hsum, cauchyALScale_pos hpos hsum a, fun _ => cauchyAL_hℓc hpos hsum haTop,
    fun _ hε => cauchyAL_hmax hν hpos hsum haTop γ hε⟩

/-- Translation after forming the increment law is the corresponding real pushforward. -/
theorem translatedStepLaw_stepLaw (μ : PMF ℕ) (γ : ℝ) :
    translatedStepLaw (stepLaw μ) γ =
      μ.toMeasure.map (fun k : ℕ => (k : ℝ) + γ - 1) := by
  unfold translatedStepLaw stepLaw
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  congr 1
  funext k
  simp only [Function.comp_apply]
  push_cast
  ring

/-- The translation identity and mean identity specialize to a translated increment law. -/
theorem cauchyAdapters_stepLaw_limit
    {μ : PMF ℕ} (hμ : IsIndexOneStepLaw (stepLaw μ))
    (hint : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure) {m : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ.toMeasure) = m)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => (stepLaw μ).real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      (stepLaw μ).real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (f : BoundedContinuousFunction ℝ ℝ) :
    let γ := 1 - m
    translatedStepLaw (stepLaw μ) γ = μ.toMeasure.map (fun k : ℕ => (k : ℝ) + γ - 1) ∧
      (∫ z, (z : ℝ) ∂stepLaw μ) = -γ ∧
      Tendsto (fun n : ℕ => ∫ x, f x ∂
        ((Measure.pi fun _ : Fin n => translatedStepLaw (stepLaw μ) γ).map
          (fun x : Fin n → ℝ => (∑ i, x i) / cauchyALScale L a n)))
        atTop (𝓝 (f (-1))) := by
  dsimp only
  have hmean : (∫ z, (z : ℝ) ∂stepLaw μ) = -(1 - m) :=
    integral_incrementLaw_eq_neg (μ := μ.toMeasure) hint hm
  exact ⟨translatedStepLaw_stepLaw μ (1 - m), hmean,
    cauchyAL_tendsto_normalized_sum hμ hpos hLmeas hLsv hlocal ha hmean f⟩

/-- The retained `h26` premise composes with all five AL-facing Cauchy adapters. -/
theorem cauchyAdapters_al_composition
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ)
    {ε : ℝ} (hε : 0 < ε)
    (h26 : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      |((Measure.pi fun _ : Fin n => translatedStepLaw ν γ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).toReal /
          ((n : ℝ) * ((translatedStepLaw ν γ) (Set.Ioc x (x + 1))).toReal) - 1| ≤ τ) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      MeasureTheory.tvDist
        (((Measure.pi (fun _ : Fin n => translatedStepLaw ν γ))[|{y |
          ∑ i, y i ∈ Set.Ioc x (x + 1)}]).map
            (BGW.Probability.OneLargeJump.ArmendarizLoulakis.alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => translatedStepLaw ν γ) ≤ τ := by
  have hsum := hν.summable_localModel hpos hlocal
  have hAL := BGW.Probability.OneLargeJump.ArmendarizLoulakis.al_criterion
    (translatedStepLaw ν γ) (fun n => ε * (n : ℝ)) (fun n => ε * (n : ℝ))
    (cauchyALScale L a) (cauchyALScale_pos hpos hsum a)
    (cauchyAL_hℓc hpos hsum (hν.tendsto_scale_atTop ha) hε) h26
    (fun A hA τ hτ => cauchyAL_h32 hν hpos hLmeas hLsv hlocal ha γ ε hε A hA τ hτ)
    (cauchyAL_htight hν hpos hLmeas hLsv hlocal ha hmean)
    (fun A hA => cauchyAL_hmax hν hpos hsum (hν.tendsto_scale_atTop ha) γ hε A hA)
  simpa only [max_self] using hAL

private theorem indexOneLogScale_pos' {x : ℝ} (hx : 0 < x) : 0 < indexOneLogScale x := by
  have hlog : 0 < Real.log (x + Real.exp 1) := by
    apply Real.log_pos
    have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  exact div_pos zero_lt_one (sq_pos_of_pos hlog)

private theorem indexOneLogScale_measurable' : Measurable indexOneLogScale := by
  unfold indexOneLogScale
  fun_prop

private theorem indexOneLogScale_slowlyVarying' : SlowlyVarying indexOneLogScale := by
  intro a ha
  have hlog := (tendsto_log_mul_add_div_log_add_atTop ha (Real.exp 1) (Real.exp 1)).inv₀
    one_ne_zero
  have hpow := hlog.pow 2
  have heq : (fun x : ℝ => indexOneLogScale (a * x) / indexOneLogScale x) =ᶠ[atTop]
      (fun x : ℝ => (Real.log (a * x + Real.exp 1) /
        Real.log (x + Real.exp 1))⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h₁ := indexOneLogScale_pos' (mul_pos ha hx)
    have h₂ := indexOneLogScale_pos' hx
    dsimp only [indexOneLogScale, Pi.inv_apply, Pi.pow_apply]
    field_simp [h₁.ne', h₂.ne']
  simpa only [inv_one, one_pow] using hpow.congr' heq.symm


/-- The auxiliary rapidly decaying model `x ↦ (x+1)⁻²`. -/
noncomputable def cauchyAuxModel (x : ℝ) : ℝ := (x + 1)⁻¹ ^ 2

private theorem cauchyAuxModel_summable :
    Summable (fun k : ℕ => cauchyAuxModel k / (k : ℝ)) := by
  apply Summable.of_nonneg_of_le (g := fun k : ℕ => cauchyAuxModel k / (k : ℝ))
    (f := fun k : ℕ => 1 / (k : ℝ) ^ 2)
  · intro k
    exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · intro k
    by_cases hk : k = 0
    · simp [hk, cauchyAuxModel]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    rw [div_le_iff₀ hkR]
    dsimp [cauchyAuxModel]
    field_simp [hkR.ne']
    nlinarith [sq_nonneg ((k : ℝ) + 1 - k)]
  · exact Real.summable_one_div_nat_pow.mpr (by norm_num)

/-- The auxiliary non-slowly-varying model supports the scale, `hℓc`, and `hmax` interfaces. -/
theorem cauchyAdapters_auxiliary_witness :
    Summable (fun k : ℕ => cauchyAuxModel k / (k : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < cauchyALScale cauchyAuxModel
        (tailQuantile (stepLaw indexOneWitness)) n) ∧
      Tendsto (fun n : ℕ => (1 * (n : ℝ)) /
        cauchyALScale cauchyAuxModel (tailQuantile (stepLaw indexOneWitness)) n) atTop atTop ∧
      Tendsto (fun n : ℕ => (n : ℝ) *
        (translatedStepLaw (stepLaw indexOneWitness) 0).real
          (Set.Ioi (1 * (n : ℝ) - 1 * cauchyALScale cauchyAuxModel
            (tailQuantile (stepLaw indexOneWitness)) n))) atTop (𝓝 0) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have haTop := hν.tendsto_scale_atTop ha
  have hpos : ∀ x : ℝ, 0 < x → 0 < cauchyAuxModel x := by
    intro x hx
    exact sq_pos_of_pos (inv_pos.mpr (by linarith))
  exact ⟨cauchyAuxModel_summable, cauchyALScale_pos hpos cauchyAuxModel_summable _,
    cauchyAL_hℓc hpos cauchyAuxModel_summable haTop zero_lt_one,
    cauchyAL_hmax hν hpos cauchyAuxModel_summable haTop 0 zero_lt_one 1 zero_lt_one⟩

private theorem stepLaw_real_nat_atom (μ : PMF ℕ) (n : ℕ) :
    (stepLaw μ).real {z : ℤ | z = (n : ℤ)} = (μ (n + 1)).toReal := by
  change ((stepLaw μ) _).toReal = _
  unfold stepLaw
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hset : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | z = (n : ℤ)} = {n + 1} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  rw [hset, PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]

private theorem indexOneWitness_stepLaw_atom (n : ℕ) :
    (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} =
      indexOneTail (n + 1) - indexOneTail (n + 2) := by
  rw [stepLaw_real_nat_atom]
  have hset : Set.Ici (n + 1) \ Set.Ici (n + 2) = {n + 1} := by
    ext k
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]
    omega
  have hdiff := measureReal_sdiff (μ := indexOneWitness.toMeasure)
    (s₁ := Set.Ici (n + 1)) (s₂ := Set.Ici (n + 2))
    (fun k hk => Set.Ici_subset_Ici.mpr (by omega : n + 1 ≤ n + 2) hk)
    MeasurableSet.of_discrete
  rw [hset] at hdiff
  simp only [measureReal_def] at hdiff
  rw [indexOneWitness_tail (by omega : 1 ≤ n + 1),
    indexOneWitness_tail (by omega : 1 ≤ n + 2)] at hdiff
  simpa only [
    PMF.toMeasure_apply_singleton indexOneWitness _ (measurableSet_singleton _)] using hdiff


private theorem nat_add_div_self_tendsto_one (j : ℕ) :
    Tendsto (fun n : ℕ => ((n + j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ => (j : ℝ) * (1 / (n : ℝ))) atTop (𝓝 ((j : ℝ) * 0)) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (j : ℝ)
  have ht0 : Tendsto (fun n : ℕ => (j : ℝ) / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using hdiv
  have ht : Tendsto (fun n : ℕ => 1 + (j : ℝ) / n) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add ht0
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  push_cast
  field_simp [hn]

private theorem indexOneLogScale_shift_ratio (j : ℕ) :
    Tendsto (fun n : ℕ => indexOneLogScale (n + j) / indexOneLogScale n) atTop (𝓝 1) := by
  have hr := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
    indexOneLogScale_measurable' (fun _ hx => (indexOneLogScale_pos' hx).le)
    indexOneLogScale_slowlyVarying' one_pos tendsto_natCast_atTop_atTop
    (nat_add_div_self_tendsto_one j)
  apply hr.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]
  simp only [Nat.cast_add]

private theorem indexOneLogRatio_shift (j : ℕ) :
    Tendsto (fun n : ℕ => Real.log ((n + j : ℕ) + Real.exp 1) /
      Real.log (n + Real.exp 1)) atTop (𝓝 1) := by
  have h := (tendsto_log_mul_add_div_log_add_atTop one_pos
    ((j : ℝ) + Real.exp 1) (Real.exp 1)).comp tendsto_natCast_atTop_atTop
  simpa only [one_mul, Nat.cast_add, add_assoc, Function.comp_def] using h

private theorem nat_sq_div_add_one_add_two :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 /
      (((n : ℝ) + 1) * ((n : ℝ) + 2))) atTop (𝓝 1) := by
  have h₁ := (nat_add_div_self_tendsto_one 1).inv₀ one_ne_zero
  have h₂ := (nat_add_div_self_tendsto_one 2).inv₀ one_ne_zero
  have h := h₁.mul h₂
  simp only [inv_one, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  push_cast
  field_simp [hn]

private theorem witness_local_ratio_algebra (N A B D R₁ R₂ : ℝ)
    (hN : N ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) :
    ((D * R₁)⁻¹ ^ 2 / A - (D * R₂)⁻¹ ^ 2 / B) / (D⁻¹ ^ 2 / N ^ 2) =
      N ^ 2 / (A * B) * ((B * R₂ ^ 2 - A * R₁ ^ 2) / (R₁ ^ 2 * R₂ ^ 2)) := by
  field_simp [hN, hA, hB, hD, hR₁, hR₂]

private theorem indexOneWitness_localModel :
    Tendsto (fun n : ℕ => (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
      (indexOneLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  have hR₁ := indexOneLogRatio_shift 1
  have hR₂ := indexOneLogRatio_shift 2
  have hR₁sq := hR₁.pow 2
  have hR₂sq := hR₂.pow 2
  have hcoef := nat_sq_div_add_one_add_two
  have hD : Tendsto (fun n : ℕ => Real.log (n + Real.exp 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right _ (Real.exp 1) tendsto_natCast_atTop_atTop)
  have hlogDiff : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (Real.log ((n : ℝ) + 2 + Real.exp 1) - Real.log ((n : ℝ) + 1 + Real.exp 1)) /
        Real.log (n + Real.exp 1)) atTop (𝓝 0) := by
    apply squeeze_zero'
      (Eventually.of_forall fun n => by
        apply div_nonneg
        · apply mul_nonneg (by positivity)
          exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
        · exact Real.log_nonneg (by
            have := Real.one_lt_exp_iff.mpr zero_lt_one
            linarith))
      ?_ (hD.inv_tendsto_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hA : (0 : ℝ) < (n : ℝ) + 1 + Real.exp 1 := by positivity
    have hB : (0 : ℝ) < (n : ℝ) + 2 + Real.exp 1 := by positivity
    have hlogA : 0 < Real.log ((n : ℝ) + 1 + Real.exp 1) :=
      Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
    have hle : Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1) ≤
        1 / ((n : ℝ) + 1 + Real.exp 1) := by
      rw [← Real.log_div hB.ne' hA.ne']
      calc
        Real.log (((n : ℝ) + 2 + Real.exp 1) / ((n : ℝ) + 1 + Real.exp 1)) ≤
            ((n : ℝ) + 2 + Real.exp 1) / ((n : ℝ) + 1 + Real.exp 1) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hB hA)
        _ = 1 / ((n : ℝ) + 1 + Real.exp 1) := by field_simp [hA.ne']; ring
    have hnonneg : 0 ≤ Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1) := by
      apply sub_nonneg.mpr
      apply Real.log_le_log (by positivity)
      linarith
    have hlogpos : 0 < Real.log (n + Real.exp 1) :=
      Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith)
    change ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2 + Real.exp 1) -
        Real.log ((n : ℝ) + 1 + Real.exp 1)) / Real.log (n + Real.exp 1) ≤
      (Real.log (n + Real.exp 1))⁻¹
    apply (div_le_iff₀ hlogpos).2
    rw [inv_mul_cancel₀ hlogpos.ne']
    calc
      ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 2 + Real.exp 1) -
          Real.log ((n : ℝ) + 1 + Real.exp 1)) ≤
          (n + 1) / ((n : ℝ) + 1 + Real.exp 1) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ 1 := (div_le_one (by positivity)).2 (by have := Real.exp_pos 1; linarith)
  have hRdiff : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1) -
        Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))) atTop (𝓝 0) := by
    apply hlogDiff.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hlog : Real.log (n + Real.exp 1) ≠ 0 := by
      apply Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) |>.ne'
    push_cast
    field_simp [hlog]
  have hterm : Tendsto (fun n : ℕ => ((n : ℝ) + 1) *
      ((Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2 -
        (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2))
      atTop (𝓝 0) := by
    have hadd := hR₂.add hR₁
    have hmul := hRdiff.mul hadd
    rw [zero_mul] at hmul
    apply hmul.congr'
    filter_upwards [] with n
    ring
  have hbracket : Tendsto (fun n : ℕ =>
      (((n : ℝ) + 2) * (Real.log ((n + 2 : ℕ) + Real.exp 1) /
        Real.log (n + Real.exp 1)) ^ 2 -
       ((n : ℝ) + 1) * (Real.log ((n + 1 : ℕ) + Real.exp 1) /
        Real.log (n + Real.exp 1)) ^ 2)) atTop (𝓝 1) := by
    have h := hR₂sq.add hterm
    simp only [one_pow, add_zero] at h
    apply h.congr'
    filter_upwards [] with n
    ring
  have hden : Tendsto (fun n : ℕ =>
      (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2 *
      (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)) ^ 2)
      atTop (𝓝 1) := by simpa only [one_pow, mul_one] using hR₁sq.mul hR₂sq
  have hfinal := (hcoef.mul hbracket).div hden one_ne_zero
  simp only [one_mul, div_one] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [indexOneWitness_stepLaw_atom]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : Real.log (n + Real.exp 1) ≠ 0 :=
    Real.log_pos (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) |>.ne'
  have hA : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hB : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hR₁0 := indexOneLogScale_pos' (show (0 : ℝ) < n + 1 by positivity)
  have hR₂0 := indexOneLogScale_pos' (show (0 : ℝ) < n + 2 by positivity)
  have hLn0 := indexOneLogScale_pos' hnR
  have htail₁ : indexOneTail (n + 1) =
      (Real.log (n + Real.exp 1) *
        (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)))⁻¹ ^ 2 /
        ((n : ℝ) + 1) := by
    rw [indexOneTail, ite_eq_right (by omega : n + 1 ≠ 0)]
    push_cast
    field_simp [hD]
  have htail₂ : indexOneTail (n + 2) =
      (Real.log (n + Real.exp 1) *
        (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1)))⁻¹ ^ 2 /
        ((n : ℝ) + 2) := by
    rw [indexOneTail, ite_eq_right (by omega : n + 2 ≠ 0)]
    push_cast
    field_simp [hD]
  have hLn : indexOneLogScale n = (Real.log (n + Real.exp 1))⁻¹ ^ 2 := by
    unfold indexOneLogScale
    ring
  rw [htail₁, htail₂, hLn]
  simpa only [Pi.div_apply, mul_div_assoc] using
    (witness_local_ratio_algebra (n : ℝ) ((n : ℝ) + 1) ((n : ℝ) + 2)
    (Real.log (n + Real.exp 1))
    (Real.log ((n + 1 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))
    (Real.log ((n + 2 : ℕ) + Real.exp 1) / Real.log (n + Real.exp 1))
    hnR.ne' hA hB hD
    (div_ne_zero (Real.log_pos (by
      have := Real.one_lt_exp_iff.mpr zero_lt_one
      have he := Real.exp_pos 1
      push_cast
      linarith)).ne' hD)
    (div_ne_zero (Real.log_pos (by
      have := Real.one_lt_exp_iff.mpr zero_lt_one
      have he := Real.exp_pos 1
      push_cast
      linarith)).ne' hD)).symm


/-- Every heavy adapter and the normalized-sum theorem specialize to the explicit index-one
witness, its tail quantile, its logarithmic local model, and its negative mean translation. -/
theorem cauchyAdapters_full_witness (f : BoundedContinuousFunction ℝ ℝ) :
    (∀ᶠ n : ℕ in atTop, 0 < cauchyALScale indexOneLogScale
      (tailQuantile (stepLaw indexOneWitness)) n) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => (ε * (n : ℝ)) /
      cauchyALScale indexOneLogScale (tailQuantile (stepLaw indexOneWitness)) n)
      atTop atTop) ∧
    (∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, ε * (n : ℝ) ≤ x →
        |y| ≤ A * cauchyALScale indexOneLogScale (tailQuantile (stepLaw indexOneWitness)) n →
          1 - (translatedStepLaw (stepLaw indexOneWitness)
            (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness))).real
              (Set.Ioc (x - y) (x - y + 1)) /
            (translatedStepLaw (stepLaw indexOneWitness)
              (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness))).real
                (Set.Ioc x (x + 1)) ≤ τ) ∧
    (∀ τ : ℝ, 0 < τ → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => translatedStepLaw (stepLaw indexOneWitness)
        (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness))).real
          {y | A * cauchyALScale indexOneLogScale (tailQuantile (stepLaw indexOneWitness)) n <
            |∑ i, y i|} ≤ τ) ∧
    (∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → Tendsto (fun n : ℕ => (n : ℝ) *
      (translatedStepLaw (stepLaw indexOneWitness)
        (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness))).real
          (Set.Ioi (ε * (n : ℝ) - A * cauchyALScale indexOneLogScale
            (tailQuantile (stepLaw indexOneWitness)) n))) atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => ∫ x, f x ∂
      ((Measure.pi fun _ : Fin n => translatedStepLaw (stepLaw indexOneWitness)
        (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness))).map
          (fun x : Fin n → ℝ => (∑ i, x i) / cauchyALScale indexOneLogScale
            (tailQuantile (stepLaw indexOneWitness)) n))) atTop (𝓝 (f (-1))) := by
  have hν := indexOneWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw indexOneWitness) hν
  have hpos : ∀ x : ℝ, 0 < x → 0 < indexOneLogScale x := fun _ => indexOneLogScale_pos'
  have hmean : (∫ z, (z : ℝ) ∂stepLaw indexOneWitness) =
      - (-(∫ z, (z : ℝ) ∂stepLaw indexOneWitness)) := by simp
  have hsum := hν.summable_localModel hpos indexOneWitness_localModel
  exact ⟨cauchyALScale_pos hpos hsum _, fun _ => cauchyAL_hℓc hpos hsum
      (hν.tendsto_scale_atTop ha),
    fun ε hε A hA τ hτ => cauchyAL_h32 hν hpos indexOneLogScale_measurable'
      indexOneLogScale_slowlyVarying' indexOneWitness_localModel ha _ ε hε A hA τ hτ,
    cauchyAL_htight hν hpos indexOneLogScale_measurable' indexOneLogScale_slowlyVarying'
      indexOneWitness_localModel ha hmean,
    fun _ hε => cauchyAL_hmax hν hpos hsum (hν.tendsto_scale_atTop ha) _ hε,
    cauchyAL_tendsto_normalized_sum hν hpos indexOneLogScale_measurable'
      indexOneLogScale_slowlyVarying' indexOneWitness_localModel ha hmean f⟩


/-- If `0 < ε < γ`, the linear window `εn` eventually lies below `γn - 2`. -/
theorem cauchyAdapters_eventually_linear_sep {ε γ : ℝ} (hεγ : ε < γ) :
    ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ γ * (n : ℝ) - 2 := by
  have ht : Tendsto (fun n : ℕ => (γ - ε) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  filter_upwards [ht.eventually_ge_atTop 2] with n hn
  nlinarith

/-! ## Test item 1: the actual increment law of [KortchemskiVetter2025] -/

open BGW.LocallyFinite (centeredIncrementLaw offspringMean offspringMean_toMeasure)
open BGW.Probability.WordStatistics (incrementLaw)
open scoped ENNReal

/-- The increment law `ξ - 1` of [KortchemskiVetter2025], translated by `γ`, is the
centered increment law of [KortchemskiVetter2025]. -/
theorem translatedStepLaw_incrementLaw (μ : Measure ℕ) (γ : ℝ) :
    translatedStepLaw (incrementLaw μ) γ = centeredIncrementLaw μ γ := by
  unfold translatedStepLaw incrementLaw centeredIncrementLaw
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext k
  simp only [Function.comp_apply]
  push_cast
  ring

/-- A finite offspring mean gives integrability and the real mean identity `E[ξ] = m`. -/
private theorem integrable_and_integral_natCast {μ : Measure ℕ} (hfin : offspringMean μ ≠ ⊤) :
    Integrable (fun k : ℕ => (k : ℝ)) μ ∧ (∫ k, (k : ℝ) ∂μ) = (offspringMean μ).toReal := by
  have hmeas : AEMeasurable (fun k : ℕ => (k : ℝ≥0∞)) μ :=
    (measurable_of_countable _).aemeasurable
  have hlin : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) ≠ ⊤ := hfin
  refine ⟨?_, ?_⟩
  · simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hmeas hlin
  · rw [offspringMean, ← integral_toReal hmeas
      (Eventually.of_forall fun k => ENNReal.natCast_lt_top k)]
    simp only [ENNReal.toReal_natCast]

/-- The mean identity of [KortchemskiVetter2025] for a subcritical law: `E[ξ - 1] = m - 1 = -(1 -
m)`. -/
theorem integral_incrementLaw_of_subcritical {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsub : offspringMean μ < 1) :
    (∫ z, (z : ℝ) ∂incrementLaw μ) = -(1 - (offspringMean μ).toReal) := by
  obtain ⟨hint, hm⟩ := integrable_and_integral_natCast hsub.ne_top
  exact integral_incrementLaw_eq_neg hint hm

/-- Test item 1. For a subcritical offspring law whose increment law satisfies the local
index-one hypotheses, the normalized-sum adapter at `γ = 1 - m` is a statement about the
`centeredIncrementLaw` of [KortchemskiVetter2025], and its test-function limit is `f(-1)`. -/
theorem cauchyAL_normalized_sum
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsub : offspringMean μ < 1)
    (hν : IsIndexOneStepLaw (incrementLaw μ))
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => (incrementLaw μ).real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      (incrementLaw μ).real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {γ : ℝ} (hγ : γ = 1 - (offspringMean μ).toReal)
    (f : BoundedContinuousFunction ℝ ℝ) :
    translatedStepLaw (incrementLaw μ) γ = centeredIncrementLaw μ γ ∧
      (∫ z, (z : ℝ) ∂incrementLaw μ) = -γ ∧
      Tendsto (fun n : ℕ => ∫ x, f x ∂
        ((Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ).map
          (fun x : Fin n → ℝ => (∑ i, x i) / cauchyALScale L a n)))
        atTop (𝓝 (f (-1))) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hmean : (∫ z, (z : ℝ) ∂incrementLaw μ) = -γ := by
    rw [hγ]
    exact integral_incrementLaw_of_subcritical hsub
  have heq := translatedStepLaw_incrementLaw μ γ
  have hlim := cauchyAL_tendsto_normalized_sum hν hpos hLmeas hLsv hlocal ha hmean f
  rw [heq] at hlim
  exact ⟨heq, hmean, hlim⟩

/-- [KortchemskiVetter2025] composition at `γ = 1 - m`: with `d = ℓ = εn`, `c = cauchyALScale L a`,
the Cauchy
adapters and an arbitrary retained `h26`, the ordered first-erasure residual of the conditioned
bridge is eventually `τ`-close in total variation to the iid increment law. -/
theorem cauchyAL_orderedDeleted
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hsub : offspringMean μ < 1)
    (hν : IsIndexOneStepLaw (incrementLaw μ))
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => (incrementLaw μ).real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      (incrementLaw μ).real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    {γ : ℝ} (hγ : γ = 1 - (offspringMean μ).toReal) {ε : ℝ} (hε : 0 < ε) (hεγ : ε < γ)
    (h26 : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * (n : ℝ) ≤ x →
      |((Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ)
            {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).toReal /
          ((n : ℝ) * (centeredIncrementLaw μ γ (Set.Ioc x (x + 1))).toReal) - 1| ≤ τ) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop,
      MeasureTheory.tvDist ((BGW.LocallyFinite.bridgeCountsLaw μ n).map
          (BGW.LocallyFinite.deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) ≤ τ := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hmean : (∫ z, (z : ℝ) ∂incrementLaw μ) = -γ := by
    rw [hγ]
    exact integral_incrementLaw_of_subcritical hsub
  have heq := translatedStepLaw_incrementLaw μ γ
  have hsum := hν.summable_localModel hpos hlocal
  have haTop := hν.tendsto_scale_atTop ha
  have h32 := cauchyAL_h32 hν hpos hLmeas hLsv hlocal ha γ
  have htight := cauchyAL_htight hν hpos hLmeas hLsv hlocal ha hmean
  have hmax := cauchyAL_hmax hν hpos hsum haTop γ hε
  rw [heq] at h32 htight hmax
  intro τ hτ
  filter_upwards [BGW.LocallyFinite.orderedDeleted_tvDist_le_of_al_criterion μ γ
    (fun n => ε * (n : ℝ)) (fun n => ε * (n : ℝ)) (cauchyALScale L a)
    (cauchyALScale_pos hpos hsum a) (cauchyAL_hℓc hpos hsum haTop hε) h26
    (fun A hA τ' hτ' => h32 ε hε A hA τ' hτ') htight (fun A hA => hmax A hA) τ hτ,
    cauchyAdapters_eventually_linear_sep hεγ, eventually_ne_atTop 0] with n hn hsep hn0
  exact hn hn0 (by simpa only [max_self] using hsep)

/-! ## Test item 2: the witness diluted by `δ₀` is a subcritical [KortchemskiVetter2025] instance -/

private theorem indexOneWitness_offspringMean_ne_top :
    offspringMean indexOneWitness.toMeasure ≠ ⊤ := by
  rw [offspringMean_toMeasure]
  exact indexOneWitness_mean_ne_top

/-- The mixture weight `q = (m_w + 1)⁻¹`, where `m_w` is the witness's offspring mean. -/
noncomputable def dilutionWeight : ℝ≥0∞ :=
  (offspringMean indexOneWitness.toMeasure + 1)⁻¹

private theorem dilutionWeight_ne_zero : dilutionWeight ≠ 0 :=
  ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr
    ⟨indexOneWitness_offspringMean_ne_top, ENNReal.one_ne_top⟩)

private theorem dilutionWeight_le_one : dilutionWeight ≤ 1 :=
  ENNReal.inv_le_one.mpr le_add_self

private theorem dilutionWeight_ne_top : dilutionWeight ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top dilutionWeight_le_one

private theorem dilutionWeight_toReal_pos : 0 < dilutionWeight.toReal :=
  ENNReal.toReal_pos dilutionWeight_ne_zero dilutionWeight_ne_top

/-- The offspring witness diluted by `δ₀`: `q • w + (1 - q) • δ₀`. -/
noncomputable def dilutedWitnessMeasure : Measure ℕ :=
  dilutionWeight • indexOneWitness.toMeasure + (1 - dilutionWeight) • Measure.dirac 0

instance isProbabilityMeasure_dilutedWitnessMeasure :
    IsProbabilityMeasure dilutedWitnessMeasure := by
  constructor
  simp only [dilutedWitnessMeasure, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le dilutionWeight_le_one

/-- The diluted offspring law as a PMF. -/
noncomputable def dilutedWitness : PMF ℕ :=
  dilutedWitnessMeasure.toPMF

private theorem dilutedWitness_toMeasure : dilutedWitness.toMeasure = dilutedWitnessMeasure :=
  Measure.toPMF_toMeasure _

private theorem offspringMean_dilutedWitnessMeasure :
    offspringMean dilutedWitnessMeasure =
      dilutionWeight * offspringMean indexOneWitness.toMeasure := by
  rw [offspringMean, offspringMean, dilutedWitnessMeasure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac]
  simp only [Nat.cast_zero, smul_eq_mul, mul_zero, add_zero]

/-- The diluted law is subcritical: its mean is `q m_w = m_w / (m_w + 1) < 1`. -/
theorem dilutedWitness_subcritical : offspringMean dilutedWitness.toMeasure < 1 := by
  rw [dilutedWitness_toMeasure, offspringMean_dilutedWitnessMeasure]
  have hm := indexOneWitness_offspringMean_ne_top
  have hne : offspringMean indexOneWitness.toMeasure + 1 ≠ 0 := by positivity
  have hnt : offspringMean indexOneWitness.toMeasure + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hm, ENNReal.one_ne_top⟩
  calc dilutionWeight * offspringMean indexOneWitness.toMeasure
      < dilutionWeight * (offspringMean indexOneWitness.toMeasure + 1) :=
        (ENNReal.mul_lt_mul_iff_right dilutionWeight_ne_zero dilutionWeight_ne_top).mpr
          (ENNReal.lt_add_right hm one_ne_zero)
    _ = 1 := ENNReal.inv_mul_cancel hne hnt

private theorem stepLaw_dilutedWitness :
    stepLaw dilutedWitness = dilutionWeight • stepLaw indexOneWitness +
      (1 - dilutionWeight) • Measure.dirac (-1 : ℤ) := by
  rw [stepLaw, dilutedWitness_toMeasure, dilutedWitnessMeasure,
    Measure.map_add _ _ (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _)]
  norm_num [stepLaw]

private theorem stepLaw_dilutedWitness_real {s : Set ℤ} (hs : (-1 : ℤ) ∉ s) :
    (stepLaw dilutedWitness).real s =
      dilutionWeight.toReal * (stepLaw indexOneWitness).real s := by
  simp only [measureReal_def, stepLaw_dilutedWitness, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, Set.indicator_of_notMem hs, smul_eq_mul, mul_zero, add_zero,
    ENNReal.toReal_mul]

private theorem dilutedWitness_tail :
    IsRegVaryAtTop (fun x : ℝ => (stepLaw dilutedWitness).real {z : ℤ | x < (z : ℝ)}) (-1) := by
  intro c hc
  have hmem : ∀ y : ℝ, 0 ≤ y → (-1 : ℤ) ∉ {z : ℤ | y < (z : ℝ)} := by
    intro y hy h
    simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_one] at h
    linarith
  apply (indexOneWitness_isIndexOneStepLaw.tail c hc).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  show (stepLaw indexOneWitness).real {z : ℤ | c * x < (z : ℝ)} /
      (stepLaw indexOneWitness).real {z : ℤ | x < (z : ℝ)} =
    (stepLaw dilutedWitness).real {z : ℤ | c * x < (z : ℝ)} /
      (stepLaw dilutedWitness).real {z : ℤ | x < (z : ℝ)}
  rw [stepLaw_dilutedWitness_real (hmem _ (mul_nonneg hc.le hx)),
    stepLaw_dilutedWitness_real (hmem x hx), mul_div_mul_left _ _ dilutionWeight_toReal_pos.ne']

/-- The diluted increment law satisfies the index-one hypotheses. -/
theorem dilutedWitness_isIndexOneStepLaw : IsIndexOneStepLaw (stepLaw dilutedWitness) := by
  refine isIndexOneStepLaw_stepLaw ?_ dilutedWitness_tail
  rw [← offspringMean_toMeasure]
  exact dilutedWitness_subcritical.ne_top

/-- The witness's local model, scaled by the same mixture weight `q`. -/
noncomputable def dilutedLogScale (x : ℝ) : ℝ :=
  dilutionWeight.toReal * indexOneLogScale x

private theorem dilutedLogScale_pos {x : ℝ} (hx : 0 < x) : 0 < dilutedLogScale x :=
  mul_pos dilutionWeight_toReal_pos (indexOneLogScale_pos' hx)

private theorem dilutedLogScale_measurable : Measurable dilutedLogScale := by
  unfold dilutedLogScale
  exact measurable_const.mul indexOneLogScale_measurable'

private theorem dilutedLogScale_slowlyVarying : SlowlyVarying dilutedLogScale := by
  intro c hc
  apply (indexOneLogScale_slowlyVarying' c hc).congr'
  filter_upwards with x
  show indexOneLogScale (c * x) / indexOneLogScale x =
    dilutionWeight.toReal * indexOneLogScale (c * x) /
      (dilutionWeight.toReal * indexOneLogScale x)
  rw [mul_div_mul_left _ _ dilutionWeight_toReal_pos.ne']

private theorem scaled_local_ratio {q w l d : ℝ} (hq : q ≠ 0) :
    q * w / (q * l / d) = w / (l / d) := by
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_assoc, mul_div_mul_left _ _ hq]

private theorem dilutedWitness_localModel :
    Tendsto (fun n : ℕ => (stepLaw dilutedWitness).real {z : ℤ | z = (n : ℤ)} /
      (dilutedLogScale n / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
  apply indexOneWitness_localModel.congr'
  filter_upwards with n
  have hmem : (-1 : ℤ) ∉ {z : ℤ | z = (n : ℤ)} := by
    simp only [Set.mem_ofPred_eq]
    omega
  show (stepLaw indexOneWitness).real {z : ℤ | z = (n : ℤ)} /
      (indexOneLogScale n / (n : ℝ) ^ 2) =
    (stepLaw dilutedWitness).real {z : ℤ | z = (n : ℤ)} /
      (dilutedLogScale n / (n : ℝ) ^ 2)
  rw [stepLaw_dilutedWitness_real hmem, dilutedLogScale,
    scaled_local_ratio dilutionWeight_toReal_pos.ne']

/-- The translation `γ = 1 - m` of [KortchemskiVetter2025] for the diluted law. -/
noncomputable def dilutedGamma : ℝ :=
  1 - (offspringMean dilutedWitness.toMeasure).toReal

/-- The diluted translation is positive, since the diluted law is subcritical. -/
theorem dilutedGamma_pos : 0 < dilutedGamma := by
  have h := (ENNReal.toReal_lt_toReal dilutedWitness_subcritical.ne_top
    ENNReal.one_ne_top).mpr dilutedWitness_subcritical
  rw [ENNReal.toReal_one] at h
  unfold dilutedGamma
  linarith

private theorem incrementLaw_toMeasure (p : PMF ℕ) : incrementLaw p.toMeasure = stepLaw p := by
  rw [incrementLaw, stepLaw]

/-- Test item 2, diluted part. The witness diluted by `δ₀`, with its local model scaled by
the same weight, is an actual subcritical [KortchemskiVetter2025] instance: item 1 applies at `γ = 1
- m > 0`, and
every `0 < ε < γ` gives `εn ≤ γn - 2` eventually. -/
theorem cauchyAdapters_diluted_subcritical (f : BoundedContinuousFunction ℝ ℝ) :
    offspringMean dilutedWitness.toMeasure < 1 ∧ 0 < dilutedGamma ∧
    (∀ ε : ℝ, 0 < ε → ε < dilutedGamma →
      ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ dilutedGamma * (n : ℝ) - 2) ∧
    translatedStepLaw (incrementLaw dilutedWitness.toMeasure) dilutedGamma =
      centeredIncrementLaw dilutedWitness.toMeasure dilutedGamma ∧
    (∫ z, (z : ℝ) ∂incrementLaw dilutedWitness.toMeasure) = -dilutedGamma ∧
    Tendsto (fun n : ℕ => ∫ x, f x ∂
      ((Measure.pi fun _ : Fin n => centeredIncrementLaw dilutedWitness.toMeasure
        dilutedGamma).map (fun x : Fin n → ℝ => (∑ i, x i) /
          cauchyALScale dilutedLogScale (tailQuantile (stepLaw dilutedWitness)) n)))
      atTop (𝓝 (f (-1))) := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  have hCauchy := cauchyAL_normalized_sum (μ := dilutedWitness.toMeasure)
    (a := tailQuantile (stepLaw dilutedWitness)) dilutedWitness_subcritical
    (by rw [incrementLaw_toMeasure]; exact hν) (fun _ hx => dilutedLogScale_pos hx)
    dilutedLogScale_measurable dilutedLogScale_slowlyVarying
    (by rw [incrementLaw_toMeasure]; exact dilutedWitness_localModel)
    (by rw [incrementLaw_toMeasure]; exact ha) rfl f
  exact ⟨dilutedWitness_subcritical, dilutedGamma_pos,
    fun _ _ hεγ => cauchyAdapters_eventually_linear_sep hεγ, hCauchy⟩

/-- The diluted [KortchemskiVetter2025] test-function limit is exactly `f(-1)`: any claimed limit,
for instance one
carrying the stable translation `1-γ_E`, must coincide with it. -/
example (f : BoundedContinuousFunction ℝ ℝ) (v : ℝ)
    (hv : Tendsto (fun n : ℕ => ∫ x, f x ∂
      ((Measure.pi fun _ : Fin n => centeredIncrementLaw dilutedWitness.toMeasure
        dilutedGamma).map (fun x : Fin n → ℝ => (∑ i, x i) /
          cauchyALScale dilutedLogScale (tailQuantile (stepLaw dilutedWitness)) n)))
      atTop (𝓝 v)) :
    v = f (-1) :=
  tendsto_nhds_unique hv (cauchyAdapters_diluted_subcritical f).2.2.2.2.2

/-- The [KortchemskiVetter2025] ordered-deletion composition applies to the diluted instance at `ε =
γ/2`, for an
arbitrary retained `h26`. -/
theorem cauchyAdapters_diluted_orderedDeleted
    (h26 : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, dilutedGamma / 2 * (n : ℝ) ≤ x →
      |((Measure.pi fun _ : Fin n => centeredIncrementLaw dilutedWitness.toMeasure
          dilutedGamma) {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).toReal /
        ((n : ℝ) * (centeredIncrementLaw dilutedWitness.toMeasure dilutedGamma
          (Set.Ioc x (x + 1))).toReal) - 1| ≤ τ) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop,
      MeasureTheory.tvDist ((BGW.LocallyFinite.bridgeCountsLaw dilutedWitness.toMeasure n).map
          (BGW.LocallyFinite.deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw dilutedWitness.toMeasure) ≤ τ := by
  have hν := dilutedWitness_isIndexOneStepLaw
  have ha := tendsto_mul_tail_tailQuantile (stepLaw dilutedWitness) hν
  exact cauchyAL_orderedDeleted (μ := dilutedWitness.toMeasure)
    (a := tailQuantile (stepLaw dilutedWitness)) dilutedWitness_subcritical
    (by rw [incrementLaw_toMeasure]; exact hν) (fun _ hx => dilutedLogScale_pos hx)
    dilutedLogScale_measurable dilutedLogScale_slowlyVarying
    (by rw [incrementLaw_toMeasure]; exact dilutedWitness_localModel)
    (by rw [incrementLaw_toMeasure]; exact ha) rfl (half_pos dilutedGamma_pos)
    (half_lt_self dilutedGamma_pos) h26

end
end BGW.StableTrees.IndexOne

/-! ## Axioms of the test theorems -/

#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_completed_interfaces
#print axioms BGW.StableTrees.IndexOne.translatedStepLaw_stepLaw
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_stepLaw_limit
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_al_composition
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_auxiliary_witness
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_full_witness
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_eventually_linear_sep
#print axioms BGW.StableTrees.IndexOne.translatedStepLaw_incrementLaw
#print axioms BGW.StableTrees.IndexOne.integral_incrementLaw_of_subcritical
#print axioms BGW.StableTrees.IndexOne.cauchyAL_normalized_sum
#print axioms BGW.StableTrees.IndexOne.cauchyAL_orderedDeleted
#print axioms BGW.StableTrees.IndexOne.dilutedWitness_subcritical
#print axioms BGW.StableTrees.IndexOne.dilutedWitness_isIndexOneStepLaw
#print axioms BGW.StableTrees.IndexOne.dilutedGamma_pos
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_diluted_subcritical
#print axioms BGW.StableTrees.IndexOne.cauchyAdapters_diluted_orderedDeleted
