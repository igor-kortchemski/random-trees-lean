/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxHighMarked
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLeaves
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The high-start statistic in probability

Implementation helpers for the subcritical fixed-start AHZ asymptotic: [AidekonHuZindy2013],
Lemma 21 in probability, for the subcritical d-ary law. From the start `t`, the first strict
lower exits `u ∈ 𝓛[0]` carry the Liu limits `R_u` of their descendant fields, and
`Σ_u e^{ρ₋ V(u)} R_u = e^{ρ₋ t} R` almost surely: the marked sum is at most `e^{ρ₋ t} R` by the
smoothing identity at every vertex, and both sides have mean `e^{ρ₋ t}` (the `ρ₋`-exponential is
harmonic, and the line mass is not lost since the `ρ₋`-tilted walk drifts to `-∞`). Hence
`#𝓛[0] - c* e^{ρ₋ t} R = Σ_u (1 - c* e^{ρ₋ V(u)} R_u)`. The undershoot identity
`I(u < -y) = c* E[e^{ρ₋ (y + u)}; u < -y]` for `y ≥ 0` (the downward displacement is exponential
with rate `λ`, memoryless) makes the truncated marks `1 - c* e^{ρ₋ z} ψ_K` mean zero after one
step, so the truncated sum has second moment `O(e^{θ' t})` with `θ' < 2 ρ₋`; the truncation error
is small in mean. This replaces the Nerman ratio argument of AHZ by a second-moment argument.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

set_option hygiene false in
/-- The subcritical d-ary field law (local shorthand). -/
local notation "𝐏" => fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)

set_option hygiene false in
/-- The Liu limit (local shorthand). -/
local notation "𝐖" => subcriticalLiuLimit d lam

/-! ## The `ρ₋`-tilted intensity and the undershoot identity -/

private theorem lintegral_intensity_exp_rhoMinus_mul (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {G : ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ∫⁻ y, ENNReal.ofReal (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
        (lam + sharedShiftRhoMinus d lam) y) * G y := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hE := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoMinus d lam) (Or.inl rfl)
  have hν : tiltedStepLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      (sharedShiftRhoMinus d lam) = volume.withDensity (fun u => ENNReal.ofReal
        (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
          (lam + sharedShiftRhoMinus d lam) u)) :=
    tiltedStepLaw_sharedShiftLaw_eq (Measure.dirac d) hlam ⟨by linarith, by linarith⟩ hE
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _ hE, weightedIntensity] at hν
  have hm1 : Measurable fun y : ℝ =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) := by fun_prop
  have hm2 : Measurable fun y : ℝ => ENNReal.ofReal (twoSidedExpDensity
      (1 - sharedShiftRhoMinus d lam) (lam + sharedShiftRhoMinus d lam) y) := by
    unfold twoSidedExpDensity
    exact (measurable_const.mul (Measurable.ite measurableSet_Ici (by fun_prop)
      (by fun_prop))).ennreal_ofReal
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) * G y
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
      = ∫⁻ y, G y ∂(intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).withDensity
          (fun y => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y))) :=
        (lintegral_withDensity_eq_lintegral_mul _ hm1 hG).symm
    _ = ∫⁻ y, G y ∂volume.withDensity (fun u => ENNReal.ofReal
          (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
            (lam + sharedShiftRhoMinus d lam) u)) := by rw [hν]
    _ = _ := lintegral_withDensity_eq_lintegral_mul _ hm2 hG

private theorem lintegral_Iio_exp {κ a : ℝ} (hκ : 0 ≤ κ) (ha : 0 < a) (b : ℝ) :
    ∫⁻ u in Iio b, ENNReal.ofReal (κ * Real.exp (a * u)) =
      ENNReal.ofReal (κ * (Real.exp (a * b) / a)) := by
  have hint : IntegrableOn (fun u => κ * Real.exp (a * u)) (Iic b) :=
    Integrable.const_mul (integrableOn_exp_mul_Iic ha b) κ
  rw [setLIntegral_congr Iio_ae_eq_Iic, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => mul_nonneg hκ (Real.exp_pos _).le), integral_const_mul,
    integral_exp_mul_Iic ha b]

private theorem twoSidedExpDensity_of_neg' {a b u : ℝ} (hu : u < 0) :
    twoSidedExpDensity a b u = a * b / (a + b) * Real.exp (b * u) := by
  unfold twoSidedExpDensity
  rw [ite_eq_right (not_le.mpr hu)]

/-- The undershoot identity: from a nonnegative start `y`, the intensity of the children below
zero is `c*` times the `ρ₋`-exponential intensity below zero. -/
private theorem undershoot_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ u, ENNReal.ofReal ((Iio (0 : ℝ)).indicator 1 (y + u))
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (subcriticalHighStartConstant d lam) *
        ∫⁻ u, ENNReal.ofReal ((Iio (0 : ℝ)).indicator
          (fun z => Real.exp (sharedShiftRhoMinus d lam * z)) (y + u))
          ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  set κ := (1 - sharedShiftRhoMinus d lam) * (lam + sharedShiftRhoMinus d lam) /
    ((1 - sharedShiftRhoMinus d lam) + (lam + sharedShiftRhoMinus d lam)) with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hmem (u : ℝ) : y + u ∈ Iio (0 : ℝ) ↔ u ∈ Iio (-y) := by
    simp only [Set.mem_Iio]
    constructor <;> intro h <;> linarith
  -- the left side
  have hL : ∫⁻ u, ENNReal.ofReal ((Iio (0 : ℝ)).indicator 1 (y + u))
      ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (κ * (Real.exp (lam * (-y)) / lam)) := by
    have hpt (u : ℝ) : ENNReal.ofReal ((Iio (0 : ℝ)).indicator 1 (y + u)) =
        ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * u)) *
          (Iio (-y)).indicator
            (fun u => ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u)))) u := by
      by_cases hu : u ∈ Iio (-y)
      · rw [Set.indicator_of_mem ((hmem u).mpr hu), Set.indicator_of_mem hu, Pi.one_apply,
          ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
      · rw [Set.indicator_of_notMem (fun h => hu ((hmem u).mp h)),
          Set.indicator_of_notMem hu, ENNReal.ofReal_zero, mul_zero]
    have hGm : Measurable ((Iio (-y)).indicator
        (fun u => ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u))))) :=
      (by fun_prop : Measurable fun u : ℝ =>
        ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u)))).indicator
        measurableSet_Iio
    simp_rw [hpt]
    rw [lintegral_intensity_exp_rhoMinus_mul d hd lam hlam hsub hGm]
    have hind : (fun u => ENNReal.ofReal (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
        (lam + sharedShiftRhoMinus d lam) u) * (Iio (-y)).indicator
          (fun u => ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u)))) u) =
        (Iio (-y)).indicator (fun u => ENNReal.ofReal (twoSidedExpDensity
          (1 - sharedShiftRhoMinus d lam) (lam + sharedShiftRhoMinus d lam) u) *
          ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u)))) := by
      funext u
      by_cases hu : u ∈ Iio (-y)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
    rw [hind, lintegral_indicator measurableSet_Iio]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun u => ENNReal.ofReal
      (κ * Real.exp (lam * u))) (fun u hu => ?_)]
    · exact lintegral_Iio_exp hκ0 hlam (-y)
    have hu0 : u < 0 := lt_of_lt_of_le hu (by linarith)
    show ENNReal.ofReal (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
        (lam + sharedShiftRhoMinus d lam) u) *
        ENNReal.ofReal (Real.exp (-(sharedShiftRhoMinus d lam * u))) =
      ENNReal.ofReal (κ * Real.exp (lam * u))
    rw [twoSidedExpDensity_of_neg' hu0, ← hκ,
      ← ENNReal.ofReal_mul (mul_nonneg hκ0 (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  -- the right side
  have hR : ∫⁻ u, ENNReal.ofReal ((Iio (0 : ℝ)).indicator
      (fun z => Real.exp (sharedShiftRhoMinus d lam * z)) (y + u))
      ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y) * κ *
        (Real.exp ((lam + sharedShiftRhoMinus d lam) * (-y)) /
          (lam + sharedShiftRhoMinus d lam))) := by
    have hpt (u : ℝ) : ENNReal.ofReal ((Iio (0 : ℝ)).indicator
        (fun z => Real.exp (sharedShiftRhoMinus d lam * z)) (y + u)) =
        ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * u)) * (Iio (-y)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y))) u := by
      by_cases hu : u ∈ Iio (-y)
      · rw [Set.indicator_of_mem ((hmem u).mpr hu), Set.indicator_of_mem hu,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      · rw [Set.indicator_of_notMem (fun h => hu ((hmem u).mp h)),
          Set.indicator_of_notMem hu, ENNReal.ofReal_zero, mul_zero]
    have hGm : Measurable ((Iio (-y)).indicator
        (fun _ : ℝ => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)))) :=
      measurable_const.indicator measurableSet_Iio
    simp_rw [hpt]
    rw [lintegral_intensity_exp_rhoMinus_mul d hd lam hlam hsub hGm]
    have hind : (fun u => ENNReal.ofReal (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
        (lam + sharedShiftRhoMinus d lam) u) * (Iio (-y)).indicator
          (fun _ => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y))) u) =
        (Iio (-y)).indicator (fun u => ENNReal.ofReal (twoSidedExpDensity
          (1 - sharedShiftRhoMinus d lam) (lam + sharedShiftRhoMinus d lam) u) *
          ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y))) := by
      funext u
      by_cases hu : u ∈ Iio (-y)
      · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu, mul_zero]
    rw [hind, lintegral_indicator measurableSet_Iio]
    rw [setLIntegral_congr_fun measurableSet_Iio (g := fun u => ENNReal.ofReal
      (Real.exp (sharedShiftRhoMinus d lam * y) * κ *
        Real.exp ((lam + sharedShiftRhoMinus d lam) * u))) (fun u hu => ?_)]
    · exact lintegral_Iio_exp (mul_nonneg (Real.exp_pos _).le hκ0) (by linarith) (-y)
    have hu0 : u < 0 := lt_of_lt_of_le hu (by linarith)
    show ENNReal.ofReal (twoSidedExpDensity (1 - sharedShiftRhoMinus d lam)
        (lam + sharedShiftRhoMinus d lam) u) *
        ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y) * κ *
        Real.exp ((lam + sharedShiftRhoMinus d lam) * u))
    rw [twoSidedExpDensity_of_neg' hu0, ← hκ,
      ← ENNReal.ofReal_mul (mul_nonneg hκ0 (Real.exp_pos _).le)]
    congr 1
    ring
  rw [hL, hR, ← ENNReal.ofReal_mul (subcriticalHighStartConstant_pos d hd hlam hsub).le]
  congr 1
  have hexp : Real.exp (lam * (-y)) = Real.exp (sharedShiftRhoMinus d lam * y) *
      Real.exp ((lam + sharedShiftRhoMinus d lam) * (-y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hl : lam ≠ 0 := hlam.ne'
  have hlr : lam + sharedShiftRhoMinus d lam ≠ 0 := by linarith
  unfold subcriticalHighStartConstant
  rw [hexp]
  field_simp

/-- The undershoot identity in mean-zero form over the root children. -/
private theorem integral_line_mean_zero (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {y : ℝ} (hy : 0 ≤ y) :
    ∫ ρ, ∑ i : Fin d, (Iio (0 : ℝ)).indicator (fun z => 1 - subcriticalHighStartConstant d lam *
      Real.exp (sharedShiftRhoMinus d lam * min z 0)) (y + ρ.2 i.val)
      ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub = 0 := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  set c := subcriticalHighStartConstant d lam with hc
  set r := sharedShiftRhoMinus d lam with hr
  set A : ℝ → ℝ := (Iio (0 : ℝ)).indicator 1 with hA
  set B : ℝ → ℝ := (Iio (0 : ℝ)).indicator (fun z => Real.exp (r * z)) with hB
  have hAm : Measurable A := measurable_one.indicator measurableSet_Iio
  have hBm : Measurable B := (by fun_prop : Measurable fun z : ℝ => Real.exp (r * z)).indicator
    measurableSet_Iio
  have hA0 (z : ℝ) : 0 ≤ A z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
  have hB0 (z : ℝ) : 0 ≤ B z := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z
  have hA1 (z : ℝ) : A z ≤ 1 := by
    rw [hA]
    by_cases hz : z ∈ Iio (0 : ℝ)
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
    · rw [Set.indicator_of_notMem hz]
      exact zero_le_one
  have hB1 (z : ℝ) : B z ≤ 1 := by
    rw [hB]
    by_cases hz : z ∈ Iio (0 : ℝ)
    · rw [Set.indicator_of_mem hz]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Iio.mp hz])
    · rw [Set.indicator_of_notMem hz]
      exact zero_le_one
  have hpt (ρ : Reproduction) : ∑ i : Fin d, (Iio (0 : ℝ)).indicator
      (fun z => 1 - c * Real.exp (r * min z 0)) (y + ρ.2 i.val) =
      ∑ i : Fin d, A (y + ρ.2 i.val) - c * ∑ i : Fin d, B (y + ρ.2 i.val) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hz : y + ρ.2 i.val ∈ Iio (0 : ℝ)
    · rw [hA, hB, Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        Pi.one_apply, min_eq_left (Set.mem_Iio.mp hz).le]
    · rw [hA, hB, Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
        Set.indicator_of_notMem hz, mul_zero, sub_zero]
  have hmA : Measurable (fun ρ : Reproduction => ∑ i : Fin d, A (y + ρ.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hAm.comp (by fun_prop)
  have hmB : Measurable (fun ρ : Reproduction => ∑ i : Fin d, B (y + ρ.2 i.val)) :=
    Finset.measurable_fun_sum _ fun i _ => hBm.comp (by fun_prop)
  have hbA (ρ : Reproduction) : ‖∑ i : Fin d, A (y + ρ.2 i.val)‖ ≤ d := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => hA0 _)]
    calc ∑ i : Fin d, A (y + ρ.2 i.val) ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hA1 _
      _ = d := by simp
  have hbB (ρ : Reproduction) : ‖∑ i : Fin d, B (y + ρ.2 i.val)‖ ≤ d := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => hB0 _)]
    calc ∑ i : Fin d, B (y + ρ.2 i.val) ≤ ∑ _i : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hB1 _
      _ = d := by simp
  have hiA := Integrable.of_bound (μ := sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
    hmA.aestronglyMeasurable d (Eventually.of_forall hbA)
  have hiB := Integrable.of_bound (μ := sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
    hmB.aestronglyMeasurable d (Eventually.of_forall hbB)
  have hlA : ∫ ρ, ∑ i : Fin d, A (y + ρ.2 i.val) ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub =
      (∫⁻ u, ENNReal.ofReal (A (y + u))
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ρ =>
      Finset.sum_nonneg fun i _ => hA0 _) hmA.aestronglyMeasurable,
      ← lintegral_root_sum hR y (g := fun z => ENNReal.ofReal (A z)) hAm.ennreal_ofReal]
    congr 1
    refine lintegral_congr fun ρ => ?_
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => hA0 _
  have hlB : ∫ ρ, ∑ i : Fin d, B (y + ρ.2 i.val) ∂sharedShiftSubcriticalDaryLaw d hd lam hlam hsub =
      (∫⁻ u, ENNReal.ofReal (B (y + u))
        ∂intensity (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ρ =>
      Finset.sum_nonneg fun i _ => hB0 _) hmB.aestronglyMeasurable,
      ← lintegral_root_sum hR y (g := fun z => ENNReal.ofReal (B z)) hBm.ennreal_ofReal]
    congr 1
    refine lintegral_congr fun ρ => ?_
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => hB0 _
  have hU := undershoot_eq d hd lam hlam hsub hy
  rw [← hc, ← hr, ← hA, ← hB] at hU
  have hc0 : 0 ≤ c := (subcriticalHighStartConstant_pos d hd hlam hsub).le
  simp_rw [hpt]
  rw [integral_sub hiA (hiB.const_mul c), integral_const_mul, hlA, hlB, hU,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, sub_self]

/-! ## The line mass -/

private theorem lintegral_exp_intensity (R : Measure Reproduction) [IsProbabilityMeasure R]
    (θ y : ℝ) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y + u))) ∂intensity R =
      ENNReal.ofReal (Real.exp (θ * y)) * exponentialIntensity R θ := by
  rw [exponentialIntensity, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

private theorem lintegral_exp_intensity_const (R : Measure Reproduction) [IsProbabilityMeasure R]
    {C : ℝ} (hC : 0 ≤ C) {θ y : ℝ} :
    ENNReal.ofReal (C * Real.exp (θ * y)) * exponentialIntensity R θ =
      ∫⁻ u, ENNReal.ofReal (C * Real.exp (θ * (y + u))) ∂intensity R := by
  rw [exponentialIntensity, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, mul_add]

private theorem measurable_wExitSum_apply {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) (x : ℝ) :
    Measurable (fun ω => wExitSum box exit w n x ω) := by
  have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
    measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (measurable_wExitSum hbox hexit hw n).comp hmx

private theorem measurable_markedExitSum_apply {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) {φ : ℝ → ReproductionField → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (n : ℕ) (x : ℝ) :
    Measurable (fun ω => markedExitSum box exit φ n x ω) := by
  have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
    measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using
    (measurable_markedExitSum (β := ℝ≥0∞) hbox hexit hφ n).comp hmx

/-- The mean line mass `E Σ_{u ∈ 𝓛[0]} e^{ρ₋ V(u)}` from the start `t` is `e^{ρ₋ t}`. -/
private theorem lintegral_lineMass (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (t : ℝ) :
    ∫⁻ ω, (⨆ n, wExitSum (Ici 0) (Iio 0)
      (fun z => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z))) n t ω)
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  set R := sharedShiftSubcriticalDaryLaw d hd lam hlam hsub with hRdef
  have hEr : exponentialIntensity R (sharedShiftRhoMinus d lam) = 1 :=
    exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub (Or.inl rfl)
  set θ := (sharedShiftRhoMinus d lam + sharedShiftRhoPlus d lam) / 2 with hθ
  have hEθ : exponentialIntensity R θ < 1 :=
    expIntensity_lt_one d hd lam hlam hsub (by rw [hθ]; linarith) (by rw [hθ]; linarith)
  set w : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z))
    with hw
  have hwm : Measurable w := by
    rw [hw]
    fun_prop
  have hm (n : ℕ) : Measurable (fun ω => wExitSum (Ici 0) (Iio 0) w n t ω) :=
    measurable_wExitSum_apply measurableSet_Ici measurableSet_Iio hwm n t
  rw [lintegral_iSup hm (fun n m h ω => wExitSum_mono _ _ _ t ω h)]
  refine le_antisymm (iSup_le fun n => ?_) ?_
  · refine lintegral_wExitSum_le hR measurableSet_Ici measurableSet_Iio hwm
      (fun y _ => le_rfl) (fun y _ => ?_) (fun y hy hy' => absurd hy (not_le.mpr hy')) n t
    show ∫⁻ u, ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (y + u))) ∂intensity R ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y))
    rw [lintegral_exp_intensity R, hEr, mul_one]
  · set E := ⨆ n, ∫⁻ ω, wExitSum (Ici 0) (Iio 0) w n t ω ∂fieldLaw R
    have hn (n : ℕ) : w t ≤ E + exponentialIntensity R θ ^ n *
        ENNReal.ofReal (Real.exp (θ * t)) := by
      refine (le_lintegral_wExitSum_add (box := Ici 0) (exit := Iio 0) hR measurableSet_Ici
        measurableSet_Iio hwm
        (ne_top_of_lt hEθ) (F := w) (B := fun z => ENNReal.ofReal (Real.exp (θ * z)))
        (fun y _ => le_rfl) (fun y hy hy' => absurd (not_le.mp hy) hy') (fun y _ => ?_)
        (fun y hy => ?_) (fun y => ?_) n t).trans ?_
      · show ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) ≤
          ∫⁻ u, ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * (y + u))) ∂intensity R
        rw [lintegral_exp_intensity R, hEr, mul_one]
      · show ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) ≤
          ENNReal.ofReal (Real.exp (θ * y))
        have hy0 : 0 ≤ y := hy
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by rw [hθ]; linarith) hy0))
      · show ∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y + u))) ∂intensity R ≤
          exponentialIntensity R θ * ENNReal.ofReal (Real.exp (θ * y))
        rw [lintegral_exp_intensity R, mul_comm]
      · exact add_le_add (le_iSup (fun n => ∫⁻ ω, wExitSum (Ici 0) (Iio 0) w n t ω
          ∂fieldLaw R) n) le_rfl
    have hlim : Tendsto (fun n : ℕ => E + exponentialIntensity R θ ^ n *
        ENNReal.ofReal (Real.exp (θ * t))) atTop
        (𝓝 (E + 0 * ENNReal.ofReal (Real.exp (θ * t)))) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hEθ) (Or.inr ENNReal.ofReal_ne_top))
    rw [zero_mul, add_zero] at hlim
    exact ge_of_tendsto' hlim hn

/-! ## The Liu-marked line sum -/

/-- A field is Liu-good at its root: `d` root children, the smoothing identity and nonnegative
child limits. -/
private def LiuGood (d : ℕ) (lam : ℝ) (ω : ReproductionField) : Prop :=
  (ω []).1 = d ∧ subcriticalLiuLimit d lam ω = ∑ j ∈ Finset.range d,
      Real.exp (sharedShiftRhoMinus d lam * (ω []).2 j) *
        subcriticalLiuLimit d lam (subfield ω (j + 1)) ∧
    ∀ j : ℕ, 0 ≤ subcriticalLiuLimit d lam (subfield ω j)

private theorem ae_forall_liuGood (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      ∀ v : Address, LiuGood d lam (criticalDescendantField ω v) := by
  have hgood : ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      LiuGood d lam ω := by
    filter_upwards [ae_subcriticalDary_count d hd lam hlam hsub,
      ae_subcriticalLiuLimit_eq_sum d hd lam hlam hsub,
      ae_subcriticalLiuLimit_subfield_nonneg d hd lam hlam hsub] with ω h1 h2 h3
    exact ⟨h1 [], h2, h3⟩
  rw [ae_all_iff]
  intro v
  have hmap := fieldLaw_map_criticalDescendantField
    (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) v
  exact ae_of_ae_map (measurable_criticalDescendantField v).aemeasurable
    (by rw [hmap]; exact hgood)

private theorem markedExitSum_liu_le (d : ℕ) (lam : ℝ) {ω : ReproductionField}
    (hω : ∀ v, LiuGood d lam (criticalDescendantField ω v)) (n : ℕ) (y : ℝ) :
    markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n y ω ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * y)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω) := by
  induction n generalizing y ω with
  | zero =>
    rw [markedExitSum_zero]
    split_ifs
    · exact le_rfl
    · exact zero_le
  | succ n ih =>
    have hg := hω []
    simp only [criticalDescendantField_nil] at hg
    rw [markedExitSum_succ_of_count hg.1]
    by_cases hy : y ∈ Iio (0 : ℝ)
    · have hy' : y ∉ Ici (0 : ℝ) := fun h => (not_le.mpr hy) h
      rw [ite_eq_left hy, ite_eq_right hy', add_zero]
    · have hy' : y ∈ Ici (0 : ℝ) := not_lt.mp hy
      rw [ite_eq_right hy, ite_eq_left hy', zero_add]
      have hsub' (i : Fin d) : ∀ v, LiuGood d lam
          (criticalDescendantField (subfield ω (i.val + 1)) v) := fun v => by
        have h := hω ((i.val + 1) :: v)
        rwa [criticalDescendantField_cons] at h
      calc ∑ i : Fin d, markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
            ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
              ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n (y + (ω []).2 i.val)
                (subfield ω (i.val + 1)) ≤
          ∑ i : Fin d, ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam *
            (y + (ω []).2 i.val))) *
              ENNReal.ofReal (subcriticalLiuLimit d lam (subfield ω (i.val + 1))) :=
            Finset.sum_le_sum fun i _ => ih (hsub' i) _
        _ = _ := by
            rw [hg.2.1, ← Fin.sum_univ_eq_sum_range (fun j => Real.exp
              (sharedShiftRhoMinus d lam * (ω []).2 j) *
                subcriticalLiuLimit d lam (subfield ω (j + 1))),
              ENNReal.ofReal_sum_of_nonneg (fun i _ =>
                mul_nonneg (Real.exp_pos _).le (hg.2.2 _)), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, mul_add]

/-- The Liu-marked line sum is almost surely `e^{ρ₋ t} R`. -/
private theorem ae_liuLineSum_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (t : ℝ) :
    (fun ω => ⨆ n, markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n t ω)
      =ᵐ[fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)]
    fun ω => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) *
      ENNReal.ofReal (subcriticalLiuLimit d lam ω) := by
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  have hWm : Measurable fun ω' => ENNReal.ofReal (subcriticalLiuLimit d lam ω') :=
    (measurable_additiveMartingaleLimit _).ennreal_ofReal
  have hwm : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) :=
    by fun_prop
  have hφ : Measurable (Function.uncurry fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) :=
    (hwm.comp measurable_fst).mul (hWm.comp measurable_snd)
  have hm (n : ℕ) : Measurable (fun ω => markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n t ω) :=
    measurable_markedExitSum_apply measurableSet_Ici measurableSet_Iio hφ n t
  have hle : (fun ω => ⨆ n, markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n t ω) ≤ᵐ[𝐏]
      fun ω => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω) := by
    filter_upwards [ae_forall_liuGood d hd lam hlam hsub] with ω hω
    exact iSup_le fun n => markedExitSum_liu_le d lam hω n t
  have hmean : ∫⁻ ω, (⨆ n, markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω')) n t ω) ∂𝐏 =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) := by
    rw [lintegral_iSup hm (fun n m h ω => markedExitSum_mono _ _ _ t ω h)]
    simp_rw [lintegral_markedExitSum_mul hR measurableSet_Ici measurableSet_Iio hwm hWm]
    rw [lintegral_subcriticalLiuLimit d hd lam hlam hsub, ← ENNReal.iSup_mul, mul_one,
      ← lintegral_iSup (fun n => measurable_wExitSum_apply measurableSet_Ici measurableSet_Iio
        hwm n t) (fun n m h ω => wExitSum_mono _ _ _ t ω h)]
    exact lintegral_lineMass d hd lam hlam hsub t
  refine ae_eq_of_ae_le_of_lintegral_le hle (by rw [hmean]; exact ENNReal.ofReal_ne_top)
    (hWm.const_mul _).aemeasurable ?_
  rw [hmean, lintegral_const_mul _ hWm, lintegral_subcriticalLiuLimit d hd lam hlam hsub, mul_one]

/-! ## The second moment of the truncated line sums -/

/-- For a bounded nonnegative mark `ψ` of unit mean, the marked line sums of
`1 - c* e^{ρ₋ min z 0} ψ` from a nonnegative start have second moment at most `C e^{θ' t}` with
`θ' < 2 ρ₋`. -/
private theorem exists_lintegral_sq_line_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {ψ : ReproductionField → ℝ} (hψm : Measurable ψ)
    {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψK : ∀ ω, ψ ω ≤ K₁)
    (hψ1 : ∫ ω, ψ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) = 1) :
    ∃ C θ' : ℝ, θ' < 2 * sharedShiftRhoMinus d lam ∧ ∀ t, 0 ≤ t → ∀ n : ℕ,
      ∫⁻ ω, ENNReal.ofReal (markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
        1 - subcriticalHighStartConstant d lam * Real.exp (sharedShiftRhoMinus d lam * min z 0) *
          ψ ω') n t ω ^ 2) ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
        ENNReal.ofReal (C * Real.exp (θ' * t)) := by
  obtain ⟨hr0, hrs, hs1, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  set R := sharedShiftSubcriticalDaryLaw d hd lam hlam hsub with hRdef
  set c := subcriticalHighStartConstant d lam with hc
  have hc0 : 0 < c := subcriticalHighStartConstant_pos d hd hlam hsub
  set r := sharedShiftRhoMinus d lam with hr
  set Φ := 1 + c * K₁ with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hφb (z : ℝ) (ω : ReproductionField) : |1 - c * Real.exp (r * min z 0) * ψ ω| ≤ Φ := by
    have he : Real.exp (r * min z 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr0.le (min_le_right _ _))
    have h1 : 0 ≤ c * Real.exp (r * min z 0) * ψ ω := by
      have := hψ0 ω
      positivity
    have h2 : c * Real.exp (r * min z 0) * ψ ω ≤ c * K₁ := by
      calc c * Real.exp (r * min z 0) * ψ ω ≤ c * 1 * K₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left he hc0.le) (hψK ω) (hψ0 ω) (by positivity)
        _ = c * K₁ := by ring
    rw [abs_le]
    constructor <;> linarith
  have hφm : Measurable (Function.uncurry fun z ω' =>
      1 - c * Real.exp (r * min z 0) * ψ ω') := by
    change Measurable fun p : ℝ × ReproductionField =>
      1 - c * Real.exp (r * min p.1 0) * ψ p.2
    exact measurable_const.sub ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_fst.min measurable_const)))).mul (hψm.comp measurable_snd))
  -- the exponent
  set θ' := r + min (sharedShiftRhoPlus d lam - r) r / 2 with hθ'
  have hm0 : 0 < min (sharedShiftRhoPlus d lam - r) r := lt_min (by linarith) hr0
  have hm1 : min (sharedShiftRhoPlus d lam - r) r ≤ sharedShiftRhoPlus d lam - r :=
    min_le_left _ _
  have hm2 : min (sharedShiftRhoPlus d lam - r) r ≤ r := min_le_right _ _
  have hθ'1 : r < θ' := by rw [hθ']; linarith
  have hθ'2 : θ' < sharedShiftRhoPlus d lam := by rw [hθ']; linarith
  have hθ'3 : θ' < 2 * r := by rw [hθ']; linarith
  have hEθ := expIntensity_lt_one d hd lam hlam hsub hθ'1 hθ'2
  have hEθfin : exponentialIntensity R θ' ≠ ⊤ := (hEθ.trans ENNReal.one_lt_top).ne
  set e' := (exponentialIntensity R θ').toReal with he'
  have he'0 : 0 ≤ e' := ENNReal.toReal_nonneg
  have he'1 : e' < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top hEθ
    rw [ENNReal.toReal_one] at h
    exact h
  have hEθeq : exponentialIntensity R θ' = ENNReal.ofReal e' := (ENNReal.ofReal_toReal hEθfin).symm
  set C := (Φ ^ 2 * d + (d : ℝ) ^ 2 * Φ ^ 2) / (1 - e') + Φ ^ 2 with hC
  have hC0 : 0 ≤ C := by
    have : 0 < 1 - e' := by linarith
    positivity
  have hCe : Φ ^ 2 * d + (d : ℝ) ^ 2 * Φ ^ 2 ≤ C * (1 - e') := by
    have h1 : 0 < 1 - e' := by linarith
    rw [hC, add_mul, div_mul_cancel₀ _ h1.ne']
    have : 0 ≤ Φ ^ 2 * (1 - e') := by positivity
    linarith
  set G : ℝ → ℝ≥0∞ := fun y => if y < 0 then ENNReal.ofReal (Φ ^ 2) else
    ENNReal.ofReal (C * Real.exp (θ' * y)) with hG
  have hGm : Measurable G := Measurable.ite measurableSet_Iio measurable_const (by fun_prop)
  have hIuniv : intensity R univ = d := by
    rw [intensity_univ, hR]
    simp [offspringMean]
  have hGstep (y : ℝ) (hy : 0 ≤ y) :
      (∫⁻ u, G (y + u) ∂intensity R) + ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) ≤ G y := by
    have hpt (u : ℝ) : G (y + u) ≤ ENNReal.ofReal (Φ ^ 2) +
        ENNReal.ofReal (C * Real.exp (θ' * (y + u))) := by
      simp only [hG]
      split_ifs
      · exact le_self_add
      · exact le_add_self
    have hint : (∫⁻ u, G (y + u) ∂intensity R) ≤
        ENNReal.ofReal (Φ ^ 2 * d) + ENNReal.ofReal (C * Real.exp (θ' * y) * e') := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, hIuniv]
      have h2 : (∫⁻ u, ENNReal.ofReal (C * Real.exp (θ' * (y + u))) ∂intensity R) =
          ENNReal.ofReal (C * Real.exp (θ' * y) * e') := by
        rw [← lintegral_exp_intensity_const R hC0, hEθeq, ← ENNReal.ofReal_mul (by positivity)]
      rw [h2, ENNReal.ofReal_mul (sq_nonneg Φ), ENNReal.ofReal_natCast]
    have hey : 1 ≤ Real.exp (θ' * y) := Real.one_le_exp (by nlinarith)
    have hGy : G y = ENNReal.ofReal (C * Real.exp (θ' * y)) := by
      simp only [hG, show ¬ y < 0 from not_lt.mpr hy, ↓reduceIte]
    rw [hGy]
    calc (∫⁻ u, G (y + u) ∂intensity R) + ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) ≤
        ENNReal.ofReal (Φ ^ 2 * d) + ENNReal.ofReal (C * Real.exp (θ' * y) * e') +
          ENNReal.ofReal ((d : ℝ) ^ 2 * Φ ^ 2) := add_le_add hint le_rfl
      _ = ENNReal.ofReal (Φ ^ 2 * d + C * Real.exp (θ' * y) * e' + (d : ℝ) ^ 2 * Φ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (C * Real.exp (θ' * y)) := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : (Φ ^ 2 * d + (d : ℝ) ^ 2 * Φ ^ 2) * 1 ≤
            C * (1 - e') * Real.exp (θ' * y) :=
          mul_le_mul hCe hey zero_le_one (by
            have : 0 < 1 - e' := by linarith
            positivity)
        nlinarith
  have hmean (y : ℝ) (hy : 0 ≤ y) : ∫ ρ, ∑ i : Fin d, (Iio (0 : ℝ)).indicator
      (fun z => ∫ ω, (1 - c * Real.exp (r * min z 0) * ψ ω) ∂fieldLaw R) (y + ρ.2 i.val) ∂R =
      0 := by
    have hbar (z : ℝ) : ∫ ω, (1 - c * Real.exp (r * min z 0) * ψ ω) ∂fieldLaw R =
        1 - c * Real.exp (r * min z 0) := by
      rw [integral_sub (integrable_const 1) ((Integrable.of_bound hψm.aestronglyMeasurable K₁
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 ω)]
          exact hψK ω)).const_mul _), integral_const_mul, hψ1]
      simp
    simp_rw [hbar]
    exact integral_line_mean_zero d hd lam hlam hsub hy
  refine ⟨C, θ', hθ'3, fun t ht n => ?_⟩
  have h := lintegral_sq_markedExitSum_le hR hφm hΦ0 hφb hmean hGm
    (fun y hy => le_of_eq (by simp only [hG, hy, ↓reduceIte])) hGstep n t
  simpa only [hG, show ¬ t < 0 from not_lt.mpr ht, ↓reduceIte] using h

/-! ## Truncation of the Liu limit -/

private theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- The truncated means `E[min (R⁺, K)]` approach one. -/
private theorem exists_liuTrunc (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ 1 - η ≤ ∫ ω, min (max (subcriticalLiuLimit d lam ω) 0) K
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
  have hWm : Measurable (subcriticalLiuLimit d lam) := measurable_additiveMartingaleLimit _
  have hfm (n : ℕ) : Measurable fun ω => ENNReal.ofReal (min (max (𝐖 ω) 0) n) :=
    ((hWm.max measurable_const).min measurable_const).ennreal_ofReal
  have hmono : Monotone fun (n : ℕ) ω => ENNReal.ofReal (min (max (𝐖 ω) 0) n) :=
    fun n m h ω => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))
  have hsup (ω : ReproductionField) :
      (⨆ n : ℕ, ENNReal.ofReal (min (max (𝐖 ω) 0) n)) = ENNReal.ofReal (𝐖 ω) := by
    rw [← ofReal_max_zero]
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (𝐖 ω) 0)
    exact le_iSup_of_le n (le_of_eq (by rw [min_eq_left hn]))
  have hlim : (⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (max (𝐖 ω) 0) n) ∂𝐏) = 1 := by
    rw [← lintegral_iSup hfm hmono]
    simp_rw [hsup]
    exact lintegral_subcriticalLiuLimit d hd lam hlam hsub
  have hlt : ENNReal.ofReal (1 - η) < ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (min (max (𝐖 ω) 0) n) ∂𝐏 := by
    rw [hlim]
    rcases le_or_gt (1 - η) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h]
      exact zero_lt_one
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  have hint : Integrable (fun ω => min (max (𝐖 ω) 0) (n : ℝ)) 𝐏 :=
    Integrable.of_bound ((hWm.max measurable_const).min measurable_const).aestronglyMeasurable
      n (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) (Nat.cast_nonneg n))]
        exact min_le_right _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω =>
    le_min (le_max_right _ _) (Nat.cast_nonneg n))] at hn
  by_contra hcon
  push Not at hcon
  have := (ENNReal.ofReal_le_ofReal hcon.le)
  exact absurd hn (not_lt.mpr this)

/-- Elementary facts on the truncated mark `ψ = min (R⁺, K) + (1 - E[min (R⁺, K)])`. -/
private theorem liuTrunc_facts (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {K Wb : ℝ} (hK : 0 ≤ K)
    (hWb : Wb = ∫ ω, min (max (subcriticalLiuLimit d lam ω) 0) K
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)) :
    0 ≤ Wb ∧ Wb ≤ 1 ∧
      ∫ ω, (min (max (subcriticalLiuLimit d lam ω) 0) K + (1 - Wb))
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) = 1 ∧
      ∫⁻ ω, ENNReal.ofReal |min (max (subcriticalLiuLimit d lam ω) 0) K + (1 - Wb) -
          max (subcriticalLiuLimit d lam ω) 0|
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
        ENNReal.ofReal (1 - Wb) + ENNReal.ofReal (1 - Wb) := by
  have hWm : Measurable (subcriticalLiuLimit d lam) := measurable_additiveMartingaleLimit _
  have hmm : Measurable fun ω => min (max (𝐖 ω) 0) K :=
    (hWm.max measurable_const).min measurable_const
  have hm0 (ω : ReproductionField) : 0 ≤ min (max (𝐖 ω) 0) K := le_min (le_max_right _ _) hK
  have hint : Integrable (fun ω => min (max (𝐖 ω) 0) K) 𝐏 :=
    Integrable.of_bound hmm.aestronglyMeasurable K (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hm0 ω)]
      exact min_le_right _ _)
  have hofReal : ENNReal.ofReal Wb = ∫⁻ ω, ENNReal.ofReal (min (max (𝐖 ω) 0) K) ∂𝐏 := by
    rw [hWb, ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hm0)]
  have hle1 : ∫⁻ ω, ENNReal.ofReal (min (max (𝐖 ω) 0) K) ∂𝐏 ≤ 1 := by
    rw [← lintegral_subcriticalLiuLimit d hd lam hlam hsub]
    refine lintegral_mono fun ω => ?_
    rw [← ofReal_max_zero (𝐖 ω)]
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hWb0 : 0 ≤ Wb := by
    rw [hWb]
    exact integral_nonneg hm0
  have hWb1 : Wb ≤ 1 := by
    have h := hofReal.symm ▸ hle1
    rw [← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h
  refine ⟨hWb0, hWb1, ?_, ?_⟩
  · rw [integral_add hint (integrable_const _), ← hWb]
    simp
  · have hpt (ω : ReproductionField) :
        ENNReal.ofReal |min (max (𝐖 ω) 0) K + (1 - Wb) - max (𝐖 ω) 0| ≤
          ENNReal.ofReal (max (𝐖 ω) 0 - min (max (𝐖 ω) 0) K) + ENNReal.ofReal (1 - Wb) := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (min_le_left _ _)) (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]
      constructor
      · have := min_le_left (max (𝐖 ω) 0) K
        linarith
      · have := min_le_left (max (𝐖 ω) 0) K
        linarith
    have hsub' : ∫⁻ ω, ENNReal.ofReal (max (𝐖 ω) 0 - min (max (𝐖 ω) 0) K) ∂𝐏 =
        1 - ENNReal.ofReal Wb := by
      have h1 (ω : ReproductionField) : ENNReal.ofReal (max (𝐖 ω) 0 - min (max (𝐖 ω) 0) K) =
          ENNReal.ofReal (max (𝐖 ω) 0) - ENNReal.ofReal (min (max (𝐖 ω) 0) K) :=
        ENNReal.ofReal_sub _ (hm0 ω)
      simp_rw [h1]
      rw [lintegral_sub hmm.ennreal_ofReal (hle1.trans_lt ENNReal.one_lt_top).ne
        (Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)), ← hofReal]
      simp_rw [ofReal_max_zero]
      rw [lintegral_subcriticalLiuLimit d hd lam hlam hsub]
    calc ∫⁻ ω, ENNReal.ofReal |min (max (𝐖 ω) 0) K + (1 - Wb) - max (𝐖 ω) 0| ∂𝐏 ≤
        ∫⁻ ω, (ENNReal.ofReal (max (𝐖 ω) 0 - min (max (𝐖 ω) 0) K) + ENNReal.ofReal (1 - Wb))
          ∂𝐏 := lintegral_mono hpt
      _ = (1 - ENNReal.ofReal Wb) + ENNReal.ofReal (1 - Wb) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, hsub']
      _ = _ := by
        rw [ENNReal.ofReal_sub 1 hWb0, ENNReal.ofReal_one]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
