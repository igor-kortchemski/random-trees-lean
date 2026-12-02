/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLower
import all BGW.BranchingRandomWalk.ExponentialMoments
import BGW.Probability.ExponentialResidual

/-!
# A joint sibling moment from the shared exponential clock
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

local notation "R" => sharedShiftCriticalBinaryLawAux

/-- A weight controlling both a jump to a child and that child's sibling term. -/
private def jumpWeight (d : ℝ) : ℝ := (1 + a * |d|) * Real.exp (ρ * max d 0)

private theorem one_le_jumpWeight (d : ℝ) : 1 ≤ jumpWeight d := by
  unfold jumpWeight
  have ha := a_pos
  have hr := rho_pos
  calc
    1 = 1 * 1 := (one_mul 1).symm
    _ ≤ _ := mul_le_mul (by linarith [mul_nonneg ha.le (abs_nonneg d)])
      (Real.one_le_exp (mul_nonneg hr.le (le_max_right _ _))) zero_le_one (by positivity)

private theorem exp_le_jumpWeight (d : ℝ) : Real.exp (ρ * d) ≤ jumpWeight d := by
  have ha := a_pos
  unfold jumpWeight
  calc
    _ ≤ Real.exp (ρ * max d 0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) rho_pos.le)
    _ ≤ _ := by
      have h : 1 ≤ 1 + a * |d| := by linarith [mul_nonneg ha.le (abs_nonneg d)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)

private theorem measurable_jumpWeight : Measurable jumpWeight := by unfold jumpWeight; fun_prop

private theorem affine_le_exp_mul {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) :
    1 + a * s ≤ (1 + a / t) * Real.exp (t * s) := by
  have ha := a_pos
  calc
    1 + a * s ≤ (1 + a / t) * (1 + t * s) := by
      rw [show (1 + a / t) * (1 + t * s) = (1 + a * s) + (a / t + t * s) by
        field_simp; ring]
      exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [add_comm] using Real.add_one_le_exp (t * s)) (by positivity)

private theorem jumpWeight_le_clock {t e y : ℝ} (ht : 0 < t) (he : 0 ≤ e) (hy : 0 ≤ y) :
    jumpWeight (e - y) ≤ (1 + a / t) * Real.exp ((ρ + t) * e + t * y) := by
  unfold jumpWeight
  have ha := a_pos
  have hw : |e - y| ≤ e + y := abs_le.mpr ⟨by linarith, by linarith⟩
  have hM : max (e - y) 0 ≤ e := max_le (by linarith) he
  have h₁ : 1 + a * |e - y| ≤ 1 + a * (e + y) := by gcongr
  have h₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM rho_pos.le)
  calc
    _ ≤ ((1 + a / t) * Real.exp (t * (e + y))) * Real.exp (ρ * e) :=
      mul_le_mul (h₁.trans (affine_le_exp_mul ht (add_nonneg he hy))) h₂
        (Real.exp_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem lintegral_root_clocks
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f (r.2 0, r.2 1) ∂R) =
      ∫⁻ p, f (p.1 - p.2.1, p.1 - p.2.2)
        ∂(expMeasure (1 : ℝ)).prod
          ((expMeasure (sharedShiftCriticalRate 2)).prod
            (expMeasure (sharedShiftCriticalRate 2))) := by
  let lam := sharedShiftCriticalRate 2
  let : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure (expMeasure lam) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  let E := expMeasure (1 : ℝ)
  let I := expMeasure lam
  let J := Measure.infinitePi (fun _ : ℕ => I)
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  let M : ((ℕ × ℝ) × (ℕ → ℝ)) → (ℝ × (ℝ × ℝ)) :=
    fun p => (p.1.2, p.2 0, p.2 1)
  have hm : Measurable M := by fun_prop
  have hJ : J.map (fun y : ℕ → ℝ => (y 0, y 1)) = I.prod I := by
    let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    change J.map (e ∘ fun y i => y (i : ℕ)) = _
    rw [← Measure.map_map e.measurable (by fun_prop), infinitePi_map_two_aux,
      (measurePreserving_piFinTwo (fun _ : Fin 2 => I)).map_eq]
  have hM : (((Measure.dirac (2 : ℕ)).prod E).prod J).map M = E.prod (I.prod I) := by
    change Measure.map (Prod.map Prod.snd (fun y : ℕ → ℝ => (y 0, y 1))) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd (by fun_prop),
      Measure.map_snd_prod, measure_univ, one_smul, hJ]
  have h₁ : Measurable (fun r : Reproduction => f (r.2 0, r.2 1)) :=
    hf.comp (by fun_prop)
  have h₂ : Measurable (fun p : ℝ × (ℝ × ℝ) =>
      f (p.1 - p.2.1, p.1 - p.2.2)) := hf.comp (by fun_prop)
  change (∫⁻ r, _ ∂(((Measure.dirac (2 : ℕ)).prod E).prod J).map T) = _
  rw [lintegral_map h₁ (by fun_prop : Measurable T), ← hM, lintegral_map h₂ hm]

private theorem exists_sibling_weight_bound :
    ∃ K : ℝ, 0 < K ∧ (∫⁻ r, ENNReal.ofReal
      (jumpWeight (r.2 0) * jumpWeight (r.2 1)) ∂R) ≤ ENNReal.ofReal K := by
  let lam := sharedShiftCriticalRate 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let t := min ((1 - 2 * ρ) / 4) (lam / 2)
  have ht : 0 < t := lt_min (by linarith [rho_lt_half]) (by positivity)
  have htlam : t < lam := (min_le_right _ _).trans_lt (by linarith)
  have htE : 2 * (ρ + t) < 1 := by linarith [min_le_left ((1 - 2 * ρ) / 4) (lam / 2),
    rho_lt_half]
  have hEden := sub_pos.mpr htE
  have hIden := sub_pos.mpr htlam
  let : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have ha := a_pos
  let K := (1 + a / t) ^ 2 * (1 / (1 - 2 * (ρ + t))) * (lam / (lam - t)) ^ 2
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  let f := fun p : ℝ × ℝ => ENNReal.ofReal (jumpWeight p.1 * jumpWeight p.2)
  have hf : Measurable f :=
    ((measurable_jumpWeight.comp measurable_fst).mul
      (measurable_jumpWeight.comp measurable_snd)).ennreal_ofReal
  change (∫⁻ r, f (r.2 0, r.2 1) ∂R) ≤ _
  rw [lintegral_root_clocks hf]
  let M := (expMeasure (1 : ℝ)).prod ((expMeasure lam).prod (expMeasure lam))
  let W := fun p : ℝ × (ℝ × ℝ) =>
    ENNReal.ofReal (Real.exp (2 * (ρ + t) * p.1)) *
      (ENNReal.ofReal (Real.exp (t * p.2.1)) * ENNReal.ofReal (Real.exp (t * p.2.2)))
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hbound : (∫⁻ p, ENNReal.ofReal
      (jumpWeight (p.1 - p.2.1) * jumpWeight (p.1 - p.2.2)) ∂M) ≤
        ∫⁻ p, ENNReal.ofReal ((1 + a / t) ^ 2) * W p ∂M := by
    apply lintegral_mono_ae
    have hE : ∀ᵐ p ∂M, 0 ≤ p.1 := Measure.quasiMeasurePreserving_fst.ae
      (BGW.Probability.expMeasure_ae_nonneg zero_lt_one)
    have hI₀ : ∀ᵐ p ∂((expMeasure lam).prod (expMeasure lam)), 0 ≤ p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (BGW.Probability.expMeasure_ae_nonneg hlam)
    have hI₁ : ∀ᵐ p ∂((expMeasure lam).prod (expMeasure lam)), 0 ≤ p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (BGW.Probability.expMeasure_ae_nonneg hlam)
    have hI : ∀ᵐ p ∂M, 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 :=
      Measure.quasiMeasurePreserving_snd.ae (hI₀.and hI₁)
    filter_upwards [hE, hI] with p he hy
    have h₀ := jumpWeight_le_clock ht he hy.1
    have h₁ := jumpWeight_le_clock ht he hy.2
    have hmul := mul_le_mul h₀ h₁ (le_trans zero_le_one (one_le_jumpWeight _))
      (by positivity : 0 ≤ (1 + a / t) * Real.exp ((ρ + t) * p.1 + t * p.2.1))
    apply (ENNReal.ofReal_le_ofReal hmul).trans_eq
    simp only [W, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, sq]
    congr 2
    ring
  refine hbound.trans_eq ?_
  rw [lintegral_const_mul _ hW]
  unfold M W
  have hE : AEMeasurable (fun e : ℝ => ENNReal.ofReal (Real.exp (2 * (ρ + t) * e)))
      (expMeasure 1) := by fun_prop
  have hI : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (t * y)))
      (expMeasure lam) := by fun_prop
  have hpair : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (t * p.1)) *
      ENNReal.ofReal (Real.exp (t * p.2))) ((expMeasure lam).prod (expMeasure lam)) := by
    fun_prop
  rw [lintegral_prod_mul hE hpair, lintegral_prod_mul hI hI,
    lintegral_expMeasure_exp zero_lt_one htE, lintegral_expMeasure_exp hlam htlam]
  simp only [K, sq]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤
      (1 + a / t) * (1 + a / t) * (1 / (1 - 2 * (ρ + t)))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (1 + a / t) * (1 + a / t)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ lam / (lam - t))]
  ac_rfl

end BGW.BranchingRandomWalk.CriticalProgenyMoments
