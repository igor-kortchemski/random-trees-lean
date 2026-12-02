/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxMoments

/-!
# Uniform moment bounds obtained from the interval comparison
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

local notation "R" => sharedShiftCriticalBinaryLawAux
local notation "leftExit" => Iio (0 : ℝ)

private def weightedProfile (F : ℝ → ℝ≥0∞) (A z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * z)) * (ENNReal.ofReal A * F z)

private theorem measurable_weightedProfile {F : ℝ → ℝ≥0∞} (hm : Measurable F) (A : ℝ) :
    Measurable (weightedProfile F A) := by
  unfold weightedProfile
  fun_prop

private theorem weightedProfile_step {F : ℝ → ℝ≥0∞} (hm : Measurable F)
    {A L x : ℝ} (hA : 0 ≤ A)
    (hF : ENNReal.ofReal (reward L x) + (∫⁻ u, F (x + u) ∂Q) ≤ F x) :
    (∫⁻ u, weightedProfile F A (x + u) ∂intensity R) +
        ENNReal.ofReal (A * Real.exp (ρ * x) * reward L x) ≤ weightedProfile F A x := by
  have h₀ : Measurable (fun u => F (x + u)) := hm.comp (measurable_const.add measurable_id)
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (x + u))) * (ENNReal.ofReal A * F (x + u))
        ∂intensity R) + _ ≤ _
  have hz : Measurable (fun u => ENNReal.ofReal A * F (x + u)) :=
    measurable_const.mul h₀
  have hcost : ENNReal.ofReal (A * Real.exp (ρ * x) * reward L x) =
      ENNReal.ofReal (Real.exp (ρ * x)) * (ENNReal.ofReal A * ENNReal.ofReal (reward L x)) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hA (Real.exp_nonneg _)), ENNReal.ofReal_mul hA]
    ac_rfl
  rw [lintegral_tilted_step x hz, lintegral_const_mul _ h₀, hcost, ← mul_add, ← mul_add,
    weightedProfile]
  exact mul_le_mul_right (mul_le_mul_right (by rwa [add_comm]) _) _

private theorem weightedProfile_le {F : ℝ → ℝ≥0∞} {C L x : ℝ} (hC : 0 ≤ C)
    (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L) (hF : F x ≤ ENNReal.ofReal (C * upperProfile L x))
    {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (m : ℕ) :
    weightedProfile F (K * B / (2 + a * L) ^ m) x ≤
      ENNReal.ofReal (K * C * (a / ρ) * (1 + ρ * x) * Real.exp (ρ * x) * B /
        (ρ * L) ^ (m + 1)) := by
  have hL := hx.1.trans hx.2
  have hρ := rho_pos
  have ha := a_pos
  have haρ := rho_lt_a.le
  have hD : 0 < 2 + a * L := by positivity
  have hA : 0 ≤ K * B / (2 + a * L) ^ m := by positivity
  unfold weightedProfile
  refine (mul_le_mul_right (mul_le_mul_right hF _) _).trans ?_
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold upperProfile
  have he : Real.exp (ρ * x) * (K * B / (2 + a * L) ^ m *
      (C * ((1 + a * x) / (2 + a * L)))) =
      K * C * (1 + a * x) * Real.exp (ρ * x) * B / (2 + a * L) ^ (m + 1) := by
    rw [pow_succ, ← div_div]
    ring
  rw [he]
  have hnum : 1 + a * x ≤ a / ρ * (1 + ρ * x) := by
    have hn : 1 ≤ a / ρ := (le_div_iff₀ hρ).2 (by simpa using haρ)
    calc
      _ ≤ a / ρ + a * x := by gcongr
      _ = _ := by field_simp [hρ.ne']
  have hden : ρ * L ≤ 2 + a * L := by
    linarith [mul_le_mul_of_nonneg_right haρ hL]
  rw [show K * C * (a / ρ) * (1 + ρ * x) * Real.exp (ρ * x) * B =
    K * C * (a / ρ * (1 + ρ * x)) * Real.exp (ρ * x) * B by ring]
  have hn : K * C * (1 + a * x) * Real.exp (ρ * x) * B ≤
      K * C * (a / ρ * (1 + ρ * x)) * Real.exp (ρ * x) * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum (mul_nonneg hK hC)) (Real.exp_nonneg _)) hB
  have hx₀ := hx.1
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  exact (div_le_div_of_nonneg_right hn (pow_nonneg hD.le _)).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos hℓ _)
      (pow_le_pow_left₀ hℓ.le hden _))

/-- Joint measurability of the truncated lower-exit counts. -/
private abbrev LowerCountsMeasurable (L : ℝ) : Prop :=
  ∀ n, Measurable (fun p : ℝ × ReproductionField =>
    exitCount (Icc 0 L) leftExit (fun _ _ _ => True) n p.1 p.2)

private theorem lowerMean {L : ℝ} (hm : LowerCountsMeasurable L) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitCount (Icc 0 L) leftExit (fun _ _ _ => True) n x ω ∂P) ≤ lowerMeanBound L x :=
  lintegral_exitCount_unmarked_le
    (disjoint_left.mpr fun _ hx hn => not_lt_of_ge hx.1 hn) hm
    (measurable_lowerMeanBound L) (fun _ hx => (lowerMeanBound_of_neg hx).symm.le)
    (fun _ hx => (lintegral_lowerMeanBound hx).le) n x

private theorem bad_exit_bound
    (hm : ∀ L, LowerCountsMeasurable L)
    (hb : ∀ L n, Measurable (fun p : ℝ × ReproductionField =>
      badExitCount (Icc 0 L) leftExit (goodEdge L) n p.1 p.2))
    (hE : ∀ L x j, MeasurableSet {r | goodEdge L x r j}) :
    ∃ C : ℝ, 0 < C ∧ ∀ L x, 1 ≤ ρ * L → x ∈ (Icc 0 L) →
      (∫⁻ ω, ∑' n, ((testedGeneration ω
        (BadExitAt (Icc 0 L) leftExit (goodEdge L) x ω) n).card : ℝ≥0∞) ∂P) ≤
        ENNReal.ofReal (C * (1 + ρ * x) * Real.exp (ρ * x) / (ρ * L) ^ 2) := by
  obtain ⟨C, hC, hC'⟩ := exists_occupation_bound
  obtain ⟨K, hK, hK'⟩ := exists_sibling_weight_bound
  have ha := a_pos
  have hρ := rho_pos
  have ho := overshootFactor_pos
  let κ := 8 * overshootFactor * K * (1 + a / (ρ / 4))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨κ * C * (a / ρ), by positivity, fun L x hLρ hx => ?_⟩
  have hL := hx.1.trans hx.2
  obtain ⟨F, hFm, _, hF⟩ := hC' L hL
  let A := κ / (2 + a * L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hstep (z : ℝ) (hz : z ∈ Icc 0 L) :
      (∫⁻ u, weightedProfile F A (z + u) ∂intensity R) +
        (∫⁻ r, ∑ i : Fin 2, if goodEdge L z r (i.val + 1) then 0
          else lowerMeanBound L (z + r.2 i.val) ∂R) ≤ weightedProfile F A z := by
    have hcost : (∫⁻ r, ∑ i : Fin 2, if goodEdge L z r (i.val + 1) then 0
          else lowerMeanBound L (z + r.2 i.val) ∂R) ≤
        ENNReal.ofReal (A * Real.exp (ρ * z) * reward L z) := cost_bad_bound hz hK hK'
    exact (add_le_add_right hcost _).trans (weightedProfile_step hFm hA (hF z hz).1)
  refine le_trans (lintegral_tsum_bad_le (box := Icc 0 L) (exit := Iio 0)
    (edge := goodEdge L) x (b := weightedProfile F A x) ?_ ?_) ?_
  · intro n
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    change Measurable (fun ω : ReproductionField =>
      badExitCount (Icc 0 L) (Iio 0) (goodEdge L) n x ω)
    simpa only [Function.comp_def] using (hb L n).comp hmx
  · intro n
    exact lintegral_badExitCount_le (box := Icc 0 L) (exit := Iio 0) (edge := goodEdge L)
      (hm L) (hb L) (hE L) (measurable_weightedProfile hFm A) (lowerMean (hm L)) hstep n x
  · simpa only [A, mul_one, pow_one] using
      weightedProfile_le hC.le hx hLρ (hF x hx).2 hκ.le (show 0 ≤ (1 : ℝ) by norm_num) 1

private theorem lowerMeanBound_diag_le {L x : ℝ} (hx : x ∈ Icc 0 L) (hLρ : 1 ≤ ρ * L) :
    lowerMeanBound L x ≤ ENNReal.ofReal
      (27 * overshootFactor * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3) := by
  have ha := a_pos
  have hρ := rho_pos
  have ho := overshootFactor_pos
  have hL := hx.1.trans hx.2
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  rw [lowerMeanBound_of_mem hx, Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  have hp : upperProfile L (L - x) ≤ 1 := by
    unfold upperProfile
    rw [div_le_iff₀ (by positivity), one_mul]
    nlinarith [mul_nonneg ha.le hx.1]
  have he := Real.add_one_le_exp (ρ * L / 3)
  have h := pow_le_pow_left₀ (show 0 ≤ ρ * L / 3 by positivity)
    (show ρ * L / 3 ≤ Real.exp (ρ * L / 3) by linarith) 3
  rw [← Real.exp_nat_mul] at h
  have hpoly : (ρ * L) ^ 3 ≤ 27 * Real.exp (ρ * L) := by
    push_cast at h
    rw [show (3 : ℝ) * (ρ * L / 3) = ρ * L by ring] at h
    nlinarith
  calc
    _ ≤ Real.exp (ρ * x) * overshootFactor := by
      unfold lowerProfile
      simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left hp
        (show 0 ≤ Real.exp (ρ * x) * overshootFactor by positivity)
    _ = Real.exp (ρ * x) * overshootFactor * 1 := (mul_one _).symm
    _ ≤ Real.exp (ρ * x) * overshootFactor *
        (27 * Real.exp (ρ * L) / (ρ * L) ^ 3) := by
      gcongr
      exact (le_div_iff₀ (by positivity)).2 (by simpa only [one_mul] using hpoly)
    _ ≤ _ := by
      have h₁ : 1 ≤ 1 + ρ * x := le_add_of_nonneg_right (mul_nonneg hρ.le hx.1)
      rw [show 27 * overshootFactor * (1 + ρ * x) * (Real.exp (ρ * x) * Real.exp (ρ * L)) /
        (ρ * L) ^ 3 = Real.exp (ρ * x) * overshootFactor *
          (27 * Real.exp (ρ * L) / (ρ * L) ^ 3) * (1 + ρ * x) by ring]
      exact le_mul_of_one_le_right (by positivity) h₁

private theorem lower_exit_sq_bound (hm : ∀ L, LowerCountsMeasurable L) :
    ∃ C : ℝ, 0 < C ∧ ∀ L x, 1 ≤ ρ * L → x ∈ (Icc 0 L) →
      (∫⁻ ω, (∑' n, ((testedGeneration ω
        (ExitAt (Icc 0 L) leftExit (fun _ _ _ => True) x ω) n).card : ℝ≥0∞)) ^ 2 ∂P) ≤
        ENNReal.ofReal (C * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3) := by
  obtain ⟨C, hC, hC'⟩ := exists_occupation_bound
  obtain ⟨K, hK, hK'⟩ := exists_sibling_weight_bound
  have ha := a_pos
  have hρ := rho_pos
  have ho := overshootFactor_pos
  let κ := 8 * overshootFactor ^ 2 * K * (1 + a / (ρ / 4)) ^ 2
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨27 * overshootFactor + κ * C * (a / ρ), by positivity, fun L x hLρ hx => ?_⟩
  have hL := hx.1.trans hx.2
  obtain ⟨F, hFm, _, hF⟩ := hC' L hL
  let A := κ * Real.exp (ρ * L) / (2 + a * L) ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let G (z : ℝ) := lowerMeanBound L z + weightedProfile F A z
  have hG : Measurable G := (measurable_lowerMeanBound L).add
    (measurable_weightedProfile hFm A)
  have hterm (z : ℝ) (hz : z ∈ leftExit) : 1 ≤ G z := by
    dsimp [G]
    rw [lowerMeanBound_of_neg hz]
    simp
  have hstep (z : ℝ) (hz : z ∈ Icc 0 L) :
      (∫⁻ u, G (z + u) ∂intensity R) +
        2 * (∫⁻ r, lowerMeanBound L (z + r.2 0) * lowerMeanBound L (z + r.2 1) ∂R) ≤ G z := by
    have h₀ : Measurable (fun u => lowerMeanBound L (z + u)) :=
      (measurable_lowerMeanBound L).comp (measurable_const.add measurable_id)
    dsimp [G]
    rw [lintegral_add_left h₀, lintegral_lowerMeanBound hz, add_assoc]
    exact add_le_add_right ((add_le_add_right (cost_sq_bound hz hK hK') _).trans
      (weightedProfile_step hFm hA (hF z hz).1)) _
  refine le_trans (lintegral_tsum_exit_sq_le (Icc 0 L) (Iio 0) x (b := G x) ?_ ?_) ?_
  · intro n
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    change Measurable (fun ω : ReproductionField =>
      exitCount (Icc 0 L) (Iio 0) (fun _ _ _ => True) n x ω)
    simpa only [Function.comp_def] using (hm L n).comp hmx
  · intro n
    have hd : Disjoint (Icc 0 L) (Iio 0) :=
      disjoint_left.mpr fun _ hz hn => not_lt_of_ge hz.1 hn
    exact lintegral_exitCount_sq_le hd (hm L) (measurable_lowerMeanBound L) hG
      (lowerMean (hm L)) hterm hstep n x
  dsimp [G]
  have hdiag := lowerMeanBound_diag_le hx hLρ
  have hoff := weightedProfile_le hC.le hx hLρ (hF x hx).2 hκ.le (Real.exp_nonneg (ρ * L)) 2
  refine (add_le_add hdiag hoff).trans_eq ?_
  have hℓ : 0 < ρ * L := lt_of_lt_of_le zero_lt_one hLρ
  have hx' := hx.1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.exp_add]
  congr 1
  ring

end BGW.BranchingRandomWalk.CriticalProgenyMoments
