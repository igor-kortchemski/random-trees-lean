/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitMoments
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxMarkedExit
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxUniform
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitHarmonic
import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxMarkedSum
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitTop

/-!
# The marked exit sum at a fixed threshold

Implementation helpers for the subcritical fixed-start AHZ asymptotic. The exit weight has mean at
most `exp (ρ₊ (x - L))`, and at a fixed large threshold `t` the marked exit sum satisfies
`t^{ρ₊/ρ₋} exp (ρ₊ L) P(F_L > t) ≈ H exp (ρ₊ x) g(x)` for all large `L`, `H` Liu's constant
([AidekonHuZindy2013], Lemma 22 in the finite-barrier form, with the Lemma 16(ii)): the
mixture identity writes `P(F_L > t)` as an average over the configuration law `ν_L`, the uniform
mixture limit applies with the scale `exp (ρ₊ (x - L))` (mean weight and the moment of order
`k > ρ₊ / ρ₋`, AHZ Lemma 19(iii)), and `exp (ρ₊ L) E_{ν_L} Σ_u y_u^{ρ₊/ρ₋} → exp (ρ₊ x) g(x)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite BGW.Probability.OneLargeJump

/-- The exit weight has mean at most `exp (ρ₊ (x - L))`. -/
theorem lintegral_subExitWeight_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * (x - L))) :=
  lintegral_subExitWeight_le' d hd lam hlam hsub L x

private theorem ofReal_tsum_subExitConfig {r L x : ℝ} {ω : ReproductionField}
    (hω : (Function.support (subExitConfig r L x ω)).Finite) :
    ENNReal.ofReal (∑' u, subExitConfig r L x ω u) = subExitWeight r L x ω :=
  ENNReal.ofReal_tsum_of_nonneg (subExitConfig_nonneg r L x ω) (summable_of_hasFiniteSupport hω)

/-- The mean `p`-th power weight of the configuration law is `exp (-ρ₊ L)` times the mean of
`Σ_{u ∈ H(L)} exp (ρ₊ V(u))`. -/
private theorem integral_map_tsum_rpow (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∫ y, ∑' u, y u ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam)
        ∂(fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
          (subExitConfig (sharedShiftRhoMinus d lam) L x) =
      Real.exp (-(sharedShiftRhoPlus d lam * L)) *
        (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
          (fun ω => ENNReal.ofReal (Real.exp (sharedShiftRhoPlus d lam * position x ω u))) ω
          ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).toReal := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set r := sharedShiftRhoMinus d lam
  set s := sharedShiftRhoPlus d lam
  have hp0 : 0 < s / r := div_pos (hr0.trans hrs) hr0
  have hpow (ω : ReproductionField) (u : Address) : subExitConfig r L x ω u ^ (s / r) =
      (upperExitEvent L x u).indicator (fun ω =>
        Real.exp (-(s * L)) * Real.exp (s * position x ω u)) ω := by
    by_cases hu : ω ∈ upperExitEvent L x u
    · rw [subExitConfig_of_mem hu, Set.indicator_of_mem hu, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      field_simp
      ring
    · rw [subExitConfig_of_not_mem hu, Set.indicator_of_notMem hu, Real.zero_rpow hp0.ne']
  have hmeas : Measurable fun y : Address → ℝ => ∑' u, y u ^ (s / r) :=
    Measurable.tsum fun u => (measurable_pi_apply u).pow_const _
  rw [integral_map (measurable_subExitConfig r L x).aemeasurable hmeas.aestronglyMeasurable]
  have hnn : 0 ≤ᵐ[P] fun ω => ∑' u, subExitConfig r L x ω u ^ (s / r) :=
    ae_of_all _ fun ω => tsum_nonneg fun u => Real.rpow_nonneg (subExitConfig_nonneg r L x ω u) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn
    (hmeas.comp (measurable_subExitConfig r L x)).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (Real.exp_nonneg (-(s * L))), ← ENNReal.toReal_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub L x] with ω hω
  have hfin : (Function.support fun u => subExitConfig r L x ω u ^ (s / r)).Finite := by
    refine hω.subset fun u hu => ?_
    simp only [Function.mem_support] at hu ⊢
    intro h0
    exact hu (by rw [h0, Real.zero_rpow hp0.ne'])
  rw [ENNReal.ofReal_tsum_of_nonneg (fun u => Real.rpow_nonneg (subExitConfig_nonneg r L x ω u) _)
    (summable_of_hasFiniteSupport hfin), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [hpow ω u]
  by_cases hu : ω ∈ upperExitEvent L x u
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, ENNReal.ofReal_zero, mul_zero]

/-- The tail of the marked exit sum at a fixed large threshold, uniformly for large barriers. -/
theorem markedExitTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ᶠ L : ℝ in atTop,
      |t ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          Real.exp (sharedShiftRhoPlus d lam * L) *
          (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
            {ω | ENNReal.ofReal t < subMarkedExitSum d lam L x ω}).toReal -
        subcriticalLiuConstant d hd lam hlam hsub * Real.exp (sharedShiftRhoPlus d lam * x) *
          subcriticalExitHarmonic d lam x| ≤ ε := by
  obtain ⟨hr0, hrs, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) with hP
  set r := sharedShiftRhoMinus d lam with hr
  set s := sharedShiftRhoPlus d lam with hs
  set H := subcriticalLiuConstant d hd lam hlam hsub with hH
  set γ := P.map (subcriticalLiuLimit d lam) with hγ
  have hp : 1 < s / r := by rw [lt_div_iff₀ hr0]; linarith
  have hH0 : 0 < H := subcriticalLiuConstant_pos d hd lam hlam hsub
  have htail := tendsto_rpow_mul_map_subcriticalLiuLimit_Ioi d hd lam hlam hsub
  obtain ⟨k, hk, C, hC, hmom⟩ := exists_lintegral_subExitWeight_pow_le d hd lam hlam hsub
  -- the family of configuration laws
  let ν : {L : ℝ // x ≤ L} → Measure (Address → ℝ) := fun j => P.map (subExitConfig r j.1 x)
  let σ : {L : ℝ // x ≤ L} → ℝ := fun j => Real.exp (s * (x - j.1))
  have hS : Measurable fun y : Address → ℝ => ∑' u, y u :=
    Measurable.tsum fun u => measurable_pi_apply u
  have hadm (j : {L : ℝ // x ≤ L}) : ∀ᵐ y ∂ν j, UnitWeights y := by
    change ∀ᵐ y ∂(P.map (subExitConfig r j.1 x)), UnitWeights y
    rw [ae_map_iff (p := UnitWeights) (measurable_subExitConfig r j.1 x).aemeasurable
      (measurableSet_setOf_finite_support_one_le : MeasurableSet {y : Address → ℝ | UnitWeights y})]
    exact ae_unitWeights_subExitConfig d hd lam hlam hsub j.1 x
  have hmass (j : {L : ℝ // x ≤ L}) :
      ∫⁻ y, ENNReal.ofReal (∑' u, y u) ∂ν j ≤ ENNReal.ofReal (σ j) := by
    rw [lintegral_map hS.ennreal_ofReal (measurable_subExitConfig r j.1 x)]
    refine (lintegral_mono_ae ?_).trans (lintegral_subExitWeight_le' d hd lam hlam hsub j.1 x)
    filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub j.1 x] with ω hω
    exact (ofReal_tsum_subExitConfig hω).le
  have hui : ∀ δ > 0, ∃ M, ∀ j : {L : ℝ // x ≤ L},
      ∫⁻ y in {y | M < ∑' u, y u}, ENNReal.ofReal ((∑' u, y u) ^ (s / r)) ∂ν j ≤
        ENNReal.ofReal (δ * σ j) := by
    intro δ hδ
    have hkp : 0 < (k : ℝ) - s / r := by linarith
    obtain ⟨M, hM1, hMC⟩ : ∃ M : ℝ, 1 ≤ M ∧ C * M ^ (s / r - k) ≤ δ := by
      have hlim : Tendsto (fun M : ℝ => C * M ^ (s / r - k)) atTop (𝓝 (C * 0)) :=
        (tendsto_rpow_neg_atTop hkp).const_mul C |>.congr fun M => by
          rw [show s / r - (k : ℝ) = -((k : ℝ) - s / r) by ring]
      rw [mul_zero] at hlim
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
      exact ⟨max M 1, le_max_right _ _, (hM _ (le_max_left _ _)).le⟩
    refine ⟨M, fun j => ?_⟩
    have hset : MeasurableSet {y : Address → ℝ | M < ∑' u, y u} :=
      measurableSet_lt measurable_const hS
    rw [setLIntegral_map hset (hS.pow_const _).ennreal_ofReal
      (measurable_subExitConfig r j.1 x)]
    have hMk : 0 ≤ M ^ (s / r - k) := Real.rpow_nonneg (by linarith) _
    calc ∫⁻ ω in subExitConfig r j.1 x ⁻¹' {y | M < ∑' u, y u},
          ENNReal.ofReal ((∑' u, subExitConfig r j.1 x ω u) ^ (s / r)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (M ^ (s / r - k)) *
            subExitWeight r j.1 x ω ^ k ∂P := by
          refine (setLIntegral_mono_ae (((measurable_subExitWeight r j.1 x).pow_const k).const_mul
            _).aemeasurable ?_).trans (setLIntegral_le_lintegral _ _)
          filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub j.1 x] with ω hω hmem
          have hSM : M < ∑' u, subExitConfig r j.1 x ω u := hmem
          rw [← ofReal_tsum_subExitConfig hω]
          set S := ∑' u, subExitConfig r j.1 x ω u
          have hS0 : 0 ≤ S := tsum_nonneg (subExitConfig_nonneg r j.1 x ω)
          rw [← ENNReal.ofReal_pow hS0, ← ENNReal.ofReal_mul hMk]
          refine ENNReal.ofReal_le_ofReal ?_
          have hSp : S ^ (s / r) = S ^ (k : ℝ) * S ^ (s / r - k) := by
            rw [← Real.rpow_add (by linarith)]
            ring_nf
          have h1 : S ^ (s / r - k) ≤ M ^ (s / r - k) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hSM.le (by linarith)
          rw [hSp, Real.rpow_natCast]
          nlinarith [pow_nonneg hS0 k]
      _ = ENNReal.ofReal (M ^ (s / r - k)) * ∫⁻ ω, subExitWeight r j.1 x ω ^ k ∂P :=
          lintegral_const_mul _ ((measurable_subExitWeight r j.1 x).pow_const k)
      _ ≤ ENNReal.ofReal (M ^ (s / r - k)) * ENNReal.ofReal (C * σ j) :=
          mul_le_mul_right (hmom j.1 x hx j.2) _
      _ ≤ ENNReal.ofReal (δ * σ j) := by
          rw [← ENNReal.ofReal_mul hMk]
          refine ENNReal.ofReal_le_ofReal ?_
          have hσ : 0 ≤ σ j := (Real.exp_pos _).le
          nlinarith
  -- the uniform mixture limit
  have hσ0 (j : {L : ℝ // x ≤ L}) : 0 ≤ σ j := (Real.exp_pos _).le
  have hunif := eventually_abs_rpow_mul_integral_weightedMarkTail_sub_le γ hp htail ν σ hσ0
    hadm hmass hui (ε := ε / (2 * Real.exp (s * x))) (by positivity)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hunif
  refine ⟨t₀, fun t ht => ?_⟩
  have hmean := (tendsto_lintegral_tsum_upperExit_exp_rhoPlus d hd lam hlam hsub hx).const_mul H
  filter_upwards [eventually_ge_atTop x,
    hmean.eventually (Metric.closedBall_mem_nhds _ (show (0 : ℝ) < ε / 2 by positivity))]
    with L hxL hclose
  have h1 := ht₀ t ht ⟨L, hxL⟩
  have hI := integral_map_tsum_rpow d hd lam hlam hsub L x
  rw [measureReal_lt_subMarkedExitSum_eq_integral d hd lam hlam hsub L x t]
  set E := (∫⁻ ω, ∑' u : Address, (upperExitEvent L x u).indicator
    (fun ω => ENNReal.ofReal (Real.exp (s * position x ω u))) ω ∂P).toReal with hE
  set I := ∫ y, weightedMarkTail γ y t ∂P.map (subExitConfig r L x) with hIdef
  set J := ∫ y, ∑' u, y u ^ (s / r) ∂P.map (subExitConfig r L x) with hJdef
  change |t ^ (s / r) * I - H * J| ≤ ε / (2 * Real.exp (s * x)) * Real.exp (s * (x - L)) at h1
  rw [Real.dist_eq] at hclose
  have hee : Real.exp (s * L) * Real.exp (-(s * L)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have key : t ^ (s / r) * Real.exp (s * L) * I - H * Real.exp (s * x) *
      subcriticalExitHarmonic d lam x = Real.exp (s * L) * (t ^ (s / r) * I - H * J) +
        (H * E - H * (Real.exp (s * x) * subcriticalExitHarmonic d lam x)) := by
    rw [hI]
    linear_combination (H * E) * hee
  have hsxL : Real.exp (s * L) * (ε / (2 * Real.exp (s * x)) * Real.exp (s * (x - L))) =
      ε / 2 := by
    have : Real.exp (s * L) * Real.exp (s * (x - L)) = Real.exp (s * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hE0 : Real.exp (s * x) ≠ 0 := (Real.exp_pos (s * x)).ne'
    calc Real.exp (s * L) * (ε / (2 * Real.exp (s * x)) * Real.exp (s * (x - L)))
        = ε / (2 * Real.exp (s * x)) * (Real.exp (s * L) * Real.exp (s * (x - L))) := by ring
      _ = ε / (2 * Real.exp (s * x)) * Real.exp (s * x) := by rw [this]
      _ = ε / 2 := by field_simp
  rw [key]
  calc |Real.exp (s * L) * (t ^ (s / r) * I - H * J) +
        (H * E - H * (Real.exp (s * x) * subcriticalExitHarmonic d lam x))| ≤
      |Real.exp (s * L) * (t ^ (s / r) * I - H * J)| +
        |H * E - H * (Real.exp (s * x) * subcriticalExitHarmonic d lam x)| := abs_add_le _ _
    _ ≤ Real.exp (s * L) * (ε / (2 * Real.exp (s * x)) * Real.exp (s * (x - L))) + ε / 2 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hclose
    _ = ε := by rw [hsxL]; ring

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
