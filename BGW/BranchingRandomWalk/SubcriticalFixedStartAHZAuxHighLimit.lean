/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxHighStart
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxHighMarked
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLeaves

/-!
# AHZ Lemma 21 in probability

Implementation helpers for the subcritical fixed-start AHZ asymptotic ([AidekonHuZindy2013],
Lemma 21, in probability). From the start `t`, write `N` for the number of first strict lower
exits, `S_K = Σ_u e^{ρ₋ V(u)} ψ_K(desc_u)` and `S = Σ_u e^{ρ₋ V(u)} R_u` for the truncated and
Liu-marked line sums, and `Q` for the line sum of the marks `e^{ρ₋ V(u)} |ψ_K - R_u⁺|`. Almost
surely `S = e^{ρ₋ t} R`, `|S_K - S| ≤ Q`, and `X = N - c* S_K` is the limit of the truncated marked
exit sums of `SubcriticalFixedStartAHZAuxHighStart`, so `E X² ≤ C e^{θ' t}` with `θ' < 2 ρ₋`
(Fatou) and `E Q ≤ 2 e^{ρ₋ t} (1 - E[min (R⁺, K)])`. Off a null set, a deviation larger than `θ`
of `e^{-ρ₋ t} N` from `c* R` forces `|X|` or `c* Q` above `θ e^{ρ₋ t} / 2`, and the
Chebyshev and Markov bounds give the claim.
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

/-! ## Line sums -/

/-- The full marked line sum from `t`. -/
private def lineSum (f : ℝ → ReproductionField → ℝ≥0∞) (t : ℝ) (ω : ReproductionField) :
    ℝ≥0∞ :=
  ⨆ n, markedExitSum (Ici 0) (Iio 0) f n t ω

private theorem measurable_mES_low {f : ℝ → ReproductionField → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => markedExitSum (Ici 0) (Iio 0) f n t ω) :=
  measurable_markedExitSum_apply measurableSet_Ici measurableSet_Iio hf n t

private theorem measurable_wES_low {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => wExitSum (Ici 0) (Iio 0) w n t ω) :=
  measurable_wExitSum_apply measurableSet_Ici measurableSet_Iio hw n t

private theorem measurable_lineSum {f : ℝ → ReproductionField → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (t : ℝ) : Measurable (lineSum f t) := by
  unfold lineSum
  exact Measurable.iSup fun n => measurable_mES_low hf n t

private theorem lineSum_eventually (t : ℝ) {ω : ReproductionField}
    (hω : firstNegativeProgeny t ω ≠ ⊤) :
    ∃ n₀ : ℕ, (∀ f : ℝ → ReproductionField → ℝ, ∀ n, n₀ ≤ n →
      markedExitSum (Ici 0) (Iio 0) f n t ω = markedExitSum (Ici 0) (Iio 0) f n₀ t ω) ∧
      ∀ f : ℝ → ReproductionField → ℝ≥0∞,
        lineSum f t ω = markedExitSum (Ici 0) (Iio 0) f n₀ t ω := by
  obtain ⟨n₀, hn₀⟩ := exists_testedGeneration_empty hω
  exact ⟨n₀, fun f n hn => markedExitSum_eq_of_empty hn₀ hn,
    fun f => iSup_eq_of_eventually_const (markedExitSum_mono _ _ f t ω)
      fun n hn => markedExitSum_eq_of_empty hn₀ hn⟩

private theorem lineSum_le_add {f g k : ℝ → ReproductionField → ℝ≥0∞}
    (h : ∀ z ω', f z ω' ≤ g z ω' + k z ω') (t : ℝ) (ω : ReproductionField) :
    lineSum f t ω ≤ lineSum g t ω + lineSum k t ω := by
  unfold lineSum
  rw [ENNReal.iSup_add_iSup_of_monotone (markedExitSum_mono _ _ g t ω)
    (markedExitSum_mono _ _ k t ω)]
  refine iSup_mono fun n => ?_
  rw [← markedExitSum_add_ennreal]
  exact markedExitSum_le_of_le h n t ω

private theorem lineSum_ne_top {t : ℝ} {ω : ReproductionField}
    (hω : firstNegativeProgeny t ω ≠ ⊤) {f : ℝ → ReproductionField → ℝ≥0∞}
    (hf : ∀ z ω', f z ω' ≠ ⊤) : lineSum f t ω ≠ ⊤ := by
  obtain ⟨n₀, -, hsup⟩ := lineSum_eventually t hω
  rw [hsup f]
  exact markedExitSum_ne_top hf _ _ _

/-- The mean of a line sum with a product mark `e^{ρ₋ z} χ(ω')` is `e^{ρ₋ t} E χ`. -/
private theorem lintegral_lineSum_exp_mul (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {χ : ReproductionField → ℝ≥0∞}
    (hχ : Measurable χ) (t : ℝ) :
    ∫⁻ ω, lineSum (fun z ω' => ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
      χ ω') t ω ∂𝐏 =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) * ∫⁻ ω, χ ω ∂𝐏 := by
  have hR := sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub
  have hwm : Measurable fun z : ℝ =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) := by fun_prop
  have hφ : Measurable (Function.uncurry fun z ω' =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) * χ ω') :=
    (hwm.comp measurable_fst).mul (hχ.comp measurable_snd)
  unfold lineSum
  rw [lintegral_iSup (fun n => measurable_mES_low hφ n t)
    (fun n m h ω => markedExitSum_mono _ _ _ t ω h)]
  simp_rw [lintegral_markedExitSum_mul hR measurableSet_Ici measurableSet_Iio hwm hχ]
  rw [← ENNReal.iSup_mul, ← lintegral_iSup (fun n => measurable_wES_low hwm n t)
    (fun n m h ω => wExitSum_mono _ _ _ t ω h), lintegral_lineMass d hd lam hlam hsub t]

/-- Fatou's lemma for second moments. -/
private theorem lintegral_sq_le_of_tendsto {μ : Measure ReproductionField}
    {Y : ℕ → ReproductionField → ℝ} {X : ReproductionField → ℝ} (hY : ∀ n, Measurable (Y n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ ≤ B := by
  calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂μ =
      ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae (hlim.mono fun ω hω => ?_)
        exact (((ENNReal.continuous_ofReal.tendsto _).comp
          (((continuous_pow 2).tendsto _).comp hω)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Y n ω ^ 2) ∂μ) atTop :=
        lintegral_liminf_le fun n => ((hY n).pow_const 2).ennreal_ofReal
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)

/-- A real dichotomy: a deviation larger than `θ` forces one of the two error terms above
`θ E / 2`. -/
private theorem far_dichotomy {θ E c W n sK s q : ℝ} (hE : 0 < E) (hc : 0 < c)
    (hs : s = E * W) (h1 : s ≤ sK + q) (h2 : sK ≤ s + q) (hfar : θ < |E⁻¹ * n - c * W|) :
    θ * E / 2 ≤ |n - c * sK| ∨ θ * E / 2 ≤ c * q := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hX, hQ⟩ := hnot
  have hkey : E⁻¹ * n - c * W = E⁻¹ * ((n - c * sK) + c * (sK - s)) := by
    rw [hs]
    field_simp
    ring
  have habs : |(n - c * sK) + c * (sK - s)| ≤ |n - c * sK| + c * q := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_pos hc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    rw [abs_le]
    constructor <;> linarith
  rw [hkey, abs_mul, abs_of_pos (inv_pos.mpr hE)] at hfar
  have h3 := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hE).le
  have h4 : E⁻¹ * (|n - c * sK| + c * q) < θ := by
    rw [inv_mul_lt_iff₀ hE]
    linarith
  linarith

/-! ## The bound at a fixed start -/

/-- The truncated mark `e^{ρ₋ z} ψ(ω')` of the line sums. -/
private def markK (d : ℕ) (lam : ℝ) (ψ : ReproductionField → ℝ) (z : ℝ)
    (ω' : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) * ENNReal.ofReal (ψ ω')

/-- The Liu mark `e^{ρ₋ z} R(ω')` of the line sums. -/
private def markS (d : ℕ) (lam : ℝ) (z : ℝ) (ω' : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
    ENNReal.ofReal (subcriticalLiuLimit d lam ω')

/-- The truncation-error mark `e^{ρ₋ z} |ψ(ω') - R(ω')⁺|` of the line sums. -/
private def markQ (d : ℕ) (lam : ℝ) (ψ : ReproductionField → ℝ) (z : ℝ)
    (ω' : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) *
    ENNReal.ofReal |ψ ω' - max (subcriticalLiuLimit d lam ω') 0|

/-- The truncated line statistic `X = N - c* S_K` from `t`. -/
private def lineX (d : ℕ) (lam : ℝ) (ψ : ReproductionField → ℝ) (t : ℝ)
    (ω : ReproductionField) : ℝ :=
  (firstNegativeProgeny t ω).toReal -
    subcriticalHighStartConstant d lam * (lineSum (markK d lam ψ) t ω).toReal

private theorem markK_ne_top (d : ℕ) (lam : ℝ) (ψ : ReproductionField → ℝ) (z : ℝ)
    (ω' : ReproductionField) : markK d lam ψ z ω' ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem markQ_ne_top (d : ℕ) (lam : ℝ) (ψ : ReproductionField → ℝ) (z : ℝ)
    (ω' : ReproductionField) : markQ d lam ψ z ω' ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

private theorem measurable_markK (d : ℕ) (lam : ℝ) {ψ : ReproductionField → ℝ}
    (hψm : Measurable ψ) : Measurable (Function.uncurry (markK d lam ψ)) := by
  have hwm : Measurable fun z : ℝ =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) := by fun_prop
  exact (hwm.comp measurable_fst).mul (hψm.ennreal_ofReal.comp measurable_snd)

private theorem measurable_markQ (d : ℕ) (lam : ℝ) {ψ : ReproductionField → ℝ}
    (hψm : Measurable ψ) : Measurable (Function.uncurry (markQ d lam ψ)) := by
  have hwm : Measurable fun z : ℝ =>
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * z)) := by fun_prop
  have hχm : Measurable fun ω' : ReproductionField =>
      ENNReal.ofReal |ψ ω' - max (subcriticalLiuLimit d lam ω') 0| :=
    (continuous_abs.measurable.comp (hψm.sub
      ((measurable_additiveMartingaleLimit _).max measurable_const))).ennreal_ofReal
  exact (hwm.comp measurable_fst).mul (hχm.comp measurable_snd)

private theorem measurable_lineX (d : ℕ) (lam : ℝ) {ψ : ReproductionField → ℝ}
    (hψm : Measurable ψ) (t : ℝ) : Measurable (lineX d lam ψ t) := by
  have hmx : Measurable (fun ω : ReproductionField => (t, ω)) :=
    measurable_const.prodMk measurable_id
  have hNm : Measurable fun ω => firstNegativeProgeny t ω := by
    simpa only [Function.comp_def] using measurable_firstNegativeProgeny.comp hmx
  unfold lineX
  exact hNm.ennreal_toReal.sub
    (measurable_const.mul (measurable_lineSum (measurable_markK d lam hψm) t).ennreal_toReal)

private theorem ae_firstNegativeProgeny_ne_top (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (t : ℝ) :
    ∀ᵐ ω ∂𝐏, firstNegativeProgeny t ω ≠ ⊤ := by
  filter_upwards [ae_firstNegativeProgeny_eq_one_add_mul d hd lam hlam hsub t,
    ae_subcriticalDaryTotalSurvivingProgeny_ne_top d hd lam hlam hsub t] with ω h1 h2
  rw [h1]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    ENNReal.mul_ne_top (ENNReal.sub_ne_top (ENNReal.natCast_ne_top d)) h2⟩

/-- On a finite line, the truncated marked exit sums are eventually `X`. -/
private theorem tendsto_markedExitSum_lineX (d : ℕ) (lam : ℝ) {ψ : ReproductionField → ℝ}
    (hψ0 : ∀ ω, 0 ≤ ψ ω) {t : ℝ} {ω : ReproductionField}
    (hω : firstNegativeProgeny t ω ≠ ⊤) :
    Tendsto (fun n => markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n t ω) atTop
      (𝓝 (lineX d lam ψ t ω)) := by
  obtain ⟨n₀, hn₀, hsup⟩ := lineSum_eventually t hω
  have hb : markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n₀ t ω =
      (markedExitSum (Ici 0) (Iio 0) (fun _ _ => (1 : ℝ≥0∞)) n₀ t ω).toReal -
        subcriticalHighStartConstant d lam *
          (markedExitSum (Ici 0) (Iio 0) (markK d lam ψ) n₀ t ω).toReal := by
    rw [markedExitSum_toReal (fun _ _ => ENNReal.one_ne_top),
      markedExitSum_toReal (markK_ne_top d lam ψ), ← markedExitSum_const_mul,
      ← markedExitSum_sub]
    refine markedExitSum_congr_exit (fun z hz ω' => ?_) n₀ t ω
    have hz' : z < 0 := hz
    simp only [markK, ENNReal.toReal_one, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (hψ0 ω'),
      min_eq_left hz'.le]
    ring
  have hN1 : firstNegativeProgeny t ω =
      markedExitSum (Ici 0) (Iio 0) (fun _ _ => (1 : ℝ≥0∞)) n₀ t ω := by
    rw [firstNegativeProgeny_eq_iSup]
    exact hsup _
  have hval : markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n₀ t ω = lineX d lam ψ t ω := by
    rw [hb, lineX, hN1, hsup]
  exact tendsto_atTop_of_eventually_const fun n hn => (hn₀ _ n hn).trans hval

/-- The second moment of `X` is bounded by the second moments of the truncated sums. -/
private theorem lintegral_sq_lineX_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {ψ : ReproductionField → ℝ} (hψm : Measurable ψ)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) {t : ℝ} {B₂ : ℝ≥0∞}
    (hC : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n t ω ^ 2) ∂𝐏 ≤ B₂) :
    ∫⁻ ω, ENNReal.ofReal (lineX d lam ψ t ω ^ 2) ∂𝐏 ≤ B₂ := by
  have hφm : Measurable (Function.uncurry fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') := by
    change Measurable fun p : ℝ × ReproductionField =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min p.1 0) * ψ p.2
    exact measurable_const.sub ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_fst.min measurable_const)))).mul
      (hψm.comp measurable_snd))
  have hY (n : ℕ) : Measurable fun ω => markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n t ω := by
    have hmx : Measurable (fun ω : ReproductionField => (t, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_markedExitSum (β := ℝ) measurableSet_Ici measurableSet_Iio hφm n).comp hmx
  refine lintegral_sq_le_of_tendsto hY ?_ hC
  filter_upwards [ae_firstNegativeProgeny_ne_top d hd lam hlam hsub t] with ω hω
  exact tendsto_markedExitSum_lineX d lam hψ0 hω

/-- Off a null set, a deviation larger than `θ` forces `|X|` or `c* Q` above
`θ e^{ρ₋ t} / 2`. -/
private theorem far_ae_subset (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : 0 < θ)
    {ψ : ReproductionField → ℝ} (hψ0 : ∀ ω, 0 ≤ ψ ω) (t : ℝ) :
    subHighStartFar d lam θ t ≤ᵐ[𝐏]
      {ω | ENNReal.ofReal ((θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ^ 2) ≤
          ENNReal.ofReal (lineX d lam ψ t ω ^ 2)} ∪
        {ω | ENNReal.ofReal (θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ≤
          ENNReal.ofReal (subcriticalHighStartConstant d lam) *
            lineSum (markQ d lam ψ) t ω} := by
  have hc0 : 0 < subcriticalHighStartConstant d lam :=
    subcriticalHighStartConstant_pos d hd hlam hsub
  have hE0 : 0 < Real.exp (sharedShiftRhoMinus d lam * t) := Real.exp_pos _
  have hSeq := ae_liuLineSum_eq d hd lam hlam hsub t
  filter_upwards [ae_firstNegativeProgeny_ne_top d hd lam hlam hsub t, hSeq,
    ae_subcriticalLiuLimit_nonneg d hd lam hlam hsub] with ω hN hSω hWω hfar
  have hfar' : θ < |subHighStartStat d lam t ω - subcriticalHighStartConstant d lam *
      subcriticalLiuLimit d lam ω| := by
    rcases hfar with h | h
    · exact absurd h hN
    · exact h
  have hKfin : lineSum (markK d lam ψ) t ω ≠ ⊤ := lineSum_ne_top hN (markK_ne_top d lam ψ)
  have hQfin : lineSum (markQ d lam ψ) t ω ≠ ⊤ := lineSum_ne_top hN (markQ_ne_top d lam ψ)
  have hSω' : lineSum (markS d lam) t ω =
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) *
        ENNReal.ofReal (subcriticalLiuLimit d lam ω) := hSω
  have hSfin : lineSum (markS d lam) t ω ≠ ⊤ := by
    rw [hSω']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hStoReal : (lineSum (markS d lam) t ω).toReal =
      Real.exp (sharedShiftRhoMinus d lam * t) * subcriticalLiuLimit d lam ω := by
    rw [hSω', ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal hWω]
  have hmark1 (z : ℝ) (ω' : ReproductionField) :
      markS d lam z ω' ≤ markK d lam ψ z ω' + markQ d lam ψ z ω' := by
    simp only [markS, markK, markQ]
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_max_zero (subcriticalLiuLimit d lam ω'),
      ← ENNReal.ofReal_add (hψ0 ω') (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := le_abs_self (max (subcriticalLiuLimit d lam ω') 0 - ψ ω')
    rw [abs_sub_comm] at h
    linarith
  have hmark2 (z : ℝ) (ω' : ReproductionField) :
      markK d lam ψ z ω' ≤ markS d lam z ω' + markQ d lam ψ z ω' := by
    simp only [markS, markK, markQ]
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [← ofReal_max_zero (subcriticalLiuLimit d lam ω'),
      ← ENNReal.ofReal_add (le_max_right _ _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h := le_abs_self (ψ ω' - max (subcriticalLiuLimit d lam ω') 0)
    linarith
  have h1 : (lineSum (markS d lam) t ω).toReal ≤
      (lineSum (markK d lam ψ) t ω).toReal + (lineSum (markQ d lam ψ) t ω).toReal := by
    rw [← ENNReal.toReal_add hKfin hQfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKfin, hQfin⟩)
      (lineSum_le_add hmark1 t ω)
  have h2 : (lineSum (markK d lam ψ) t ω).toReal ≤
      (lineSum (markS d lam) t ω).toReal + (lineSum (markQ d lam ψ) t ω).toReal := by
    rw [← ENNReal.toReal_add hSfin hQfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSfin, hQfin⟩)
      (lineSum_le_add hmark2 t ω)
  have hstat : subHighStartStat d lam t ω = (Real.exp (sharedShiftRhoMinus d lam * t))⁻¹ *
      (firstNegativeProgeny t ω).toReal := by
    unfold subHighStartStat
    rw [Real.exp_neg]
  rw [hstat] at hfar'
  have ha0 : 0 ≤ θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2 := by positivity
  rcases far_dichotomy hE0 hc0 hStoReal h1 h2 hfar' with hXa | hQa
  · left
    show ENNReal.ofReal ((θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ^ 2) ≤
      ENNReal.ofReal (lineX d lam ψ t ω ^ 2)
    apply ENNReal.ofReal_le_ofReal
    rw [lineX, ← sq_abs (_ - _)]
    exact pow_le_pow_left₀ ha0 hXa 2
  · right
    show ENNReal.ofReal (θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ≤
      ENNReal.ofReal (subcriticalHighStartConstant d lam) * lineSum (markQ d lam ψ) t ω
    rw [← ENNReal.ofReal_toReal hQfin, ← ENNReal.ofReal_mul hc0.le]
    exact ENNReal.ofReal_le_ofReal hQa

/-- At a fixed start `t`, the far set has probability at most the Chebyshev bound of the
truncated sums plus the Markov bound of the truncation error. -/
private theorem measure_far_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : 0 < θ)
    {ψ : ReproductionField → ℝ} (hψm : Measurable ψ) (hψ0 : ∀ ω, 0 ≤ ψ ω) {t : ℝ}
    {B₂ M₁ : ℝ≥0∞}
    (hC : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (markedExitSum (Ici 0) (Iio 0) (fun z ω' =>
      1 - subcriticalHighStartConstant d lam *
        Real.exp (sharedShiftRhoMinus d lam * min z 0) * ψ ω') n t ω ^ 2) ∂𝐏 ≤ B₂)
    (hψW : ∫⁻ ω, ENNReal.ofReal |ψ ω - max (subcriticalLiuLimit d lam ω) 0| ∂𝐏 ≤ M₁) :
    𝐏 (subHighStartFar d lam θ t) ≤
      B₂ / ENNReal.ofReal ((θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ^ 2) +
        ENNReal.ofReal (subcriticalHighStartConstant d lam) *
          (ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) * M₁) /
          ENNReal.ofReal (θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) := by
  have ha0 : 0 < θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2 := by positivity
  have hχm : Measurable fun ω' : ReproductionField =>
      ENNReal.ofReal |ψ ω' - max (subcriticalLiuLimit d lam ω') 0| :=
    (continuous_abs.measurable.comp (hψm.sub
      ((measurable_additiveMartingaleLimit _).max measurable_const))).ennreal_ofReal
  have hQm : Measurable (lineSum (markQ d lam ψ) t) :=
    measurable_lineSum (measurable_markQ d lam hψm) t
  have hQmean : ∫⁻ ω, lineSum (markQ d lam ψ) t ω ∂𝐏 ≤
      ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) * M₁ := by
    have h : ∫⁻ ω, lineSum (markQ d lam ψ) t ω ∂𝐏 =
        ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) *
          ∫⁻ ω, ENNReal.ofReal |ψ ω - max (subcriticalLiuLimit d lam ω) 0| ∂𝐏 :=
      lintegral_lineSum_exp_mul d hd lam hlam hsub hχm t
    rw [h]
    exact mul_le_mul_right hψW _
  have hPA := meas_ge_le_lintegral_div
    ((measurable_lineX d lam hψm t).pow_const 2).ennreal_ofReal.aemeasurable
    (ENNReal.ofReal_pos.mpr (pow_pos ha0 2)).ne' ENNReal.ofReal_ne_top (μ := 𝐏)
  have hPB := meas_ge_le_lintegral_div (hQm.const_mul
    (ENNReal.ofReal (subcriticalHighStartConstant d lam))).aemeasurable
    (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top (μ := 𝐏)
  rw [lintegral_const_mul _ hQm] at hPB
  calc 𝐏 (subHighStartFar d lam θ t) ≤ 𝐏 ({ω | ENNReal.ofReal
        ((θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ^ 2) ≤
          ENNReal.ofReal (lineX d lam ψ t ω ^ 2)} ∪
        {ω | ENNReal.ofReal (θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ≤
          ENNReal.ofReal (subcriticalHighStartConstant d lam) *
            lineSum (markQ d lam ψ) t ω}) :=
        measure_mono_ae (far_ae_subset d hd lam hlam hsub hθ hψ0 t)
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (hPA.trans (ENNReal.div_le_div_right
          (lintegral_sq_lineX_le d hd lam hlam hsub hψm hψ0 hC) _))
        (hPB.trans (ENNReal.div_le_div_right (mul_le_mul_right hQmean _) _))

/-! ## The limit -/

private theorem exists_time_threshold {C θ' r θ ε₀ : ℝ} (hθ : 0 < θ) (hε₀ : 0 < ε₀)
    (hθ' : θ' < 2 * r) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, C * Real.exp (θ' * t) / (θ * Real.exp (r * t) / 2) ^ 2 ≤ ε₀ / 2 := by
  have hlim : Tendsto (fun t : ℝ => 4 * C / θ ^ 2 * Real.exp ((θ' - 2 * r) * t)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (θ' - 2 * r) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (4 * C / θ ^ 2)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (ge_mem_nhds (half_pos hε₀)))
  refine ⟨T₀, fun t ht => ?_⟩
  have hE : Real.exp ((θ' - 2 * r) * t) * Real.exp (r * t) ^ 2 = Real.exp (θ' * t) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have heq : C * Real.exp (θ' * t) / (θ * Real.exp (r * t) / 2) ^ 2 =
      4 * C / θ ^ 2 * Real.exp ((θ' - 2 * r) * t) := by
    rw [← hE]
    field_simp
    ring
  rw [heq]
  exact hT₀ t ht

/-- AHZ Lemma 21 in probability: for every `θ > 0`, the probability that the high-start statistic
from `t` is farther than `θ` from `c*` times the Liu limit tends to zero as `t → ∞`. -/
theorem eventually_measure_subHighStartFar_le_aux (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) {θ : ℝ} (hθ : 0 < θ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T,
      fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        (subHighStartFar d lam θ t) ≤ ε := by
  have hc0 : 0 < subcriticalHighStartConstant d lam :=
    subcriticalHighStartConstant_pos d hd hlam hsub
  have hWm : Measurable (subcriticalLiuLimit d lam) := measurable_additiveMartingaleLimit _
  -- The target accuracy.
  obtain ⟨ε₀, hε₀0, hε₀ε⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ENNReal.ofReal ε₀ ≤ ε := by
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    exact ⟨q, ENNReal.ofReal_pos.mp hq1, hq2.le⟩
  -- The truncation.
  obtain ⟨K, hK0, hKW⟩ := exists_liuTrunc d hd lam hlam hsub
    (η := ε₀ * θ / (8 * subcriticalHighStartConstant d lam)) (by positivity)
  obtain ⟨Wb, hWb⟩ : ∃ Wb : ℝ, Wb = ∫ ω, min (max (subcriticalLiuLimit d lam ω) 0) K ∂𝐏 :=
    ⟨_, rfl⟩
  obtain ⟨hWb0, hWb1, hψ1, hψW⟩ := liuTrunc_facts d hd lam hlam hsub hK0 hWb
  rw [← hWb] at hKW
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ReproductionField → ℝ,
      ψ = fun ω => min (max (subcriticalLiuLimit d lam ω) 0) K + (1 - Wb) := ⟨_, rfl⟩
  have hψm : Measurable ψ := by
    rw [hψ]
    exact ((hWm.max measurable_const).min measurable_const).add measurable_const
  have hψ0 (ω : ReproductionField) : 0 ≤ ψ ω := by
    rw [hψ]
    exact add_nonneg (le_min (le_max_right _ _) hK0) (by linarith)
  have hψK (ω : ReproductionField) : ψ ω ≤ K + 1 := by
    rw [hψ]
    have := min_le_right (max (subcriticalLiuLimit d lam ω) 0) K
    show min (max (subcriticalLiuLimit d lam ω) 0) K + (1 - Wb) ≤ K + 1
    linarith
  have hψ1' : ∫ ω, ψ ω ∂𝐏 = 1 := by
    rw [hψ]
    exact hψ1
  have hψW' : ∫⁻ ω, ENNReal.ofReal |ψ ω - max (subcriticalLiuLimit d lam ω) 0| ∂𝐏 ≤
      ENNReal.ofReal (1 - Wb) + ENNReal.ofReal (1 - Wb) := by
    rw [hψ]
    exact hψW
  -- The second moment of the truncated sums, and the time threshold.
  obtain ⟨C, θ', hθ', hC⟩ := exists_lintegral_sq_line_le d hd lam hlam hsub hψm
    (by linarith : (0 : ℝ) ≤ K + 1) hψ0 hψK hψ1'
  obtain ⟨T₀, hT₀⟩ := exists_time_threshold (C := C) hθ hε₀0 hθ'
  refine ⟨max T₀ 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  have htT : T₀ ≤ t := le_trans (le_max_left _ _) ht
  have hE0 : 0 < Real.exp (sharedShiftRhoMinus d lam * t) := Real.exp_pos _
  have ha0 : 0 < θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2 := by positivity
  refine (measure_far_le d hd lam hlam hsub hθ hψm hψ0 (hC t ht0) hψW').trans ?_
  have hA : ENNReal.ofReal (C * Real.exp (θ' * t)) /
      ENNReal.ofReal ((θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ^ 2) ≤
      ENNReal.ofReal (ε₀ / 2) := by
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hT₀ t htT)
  have hB : ENNReal.ofReal (subcriticalHighStartConstant d lam) *
      (ENNReal.ofReal (Real.exp (sharedShiftRhoMinus d lam * t)) *
        (ENNReal.ofReal (1 - Wb) + ENNReal.ofReal (1 - Wb))) /
      ENNReal.ofReal (θ * Real.exp (sharedShiftRhoMinus d lam * t) / 2) ≤
      ENNReal.ofReal (ε₀ / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc0.le,
      ← ENNReal.ofReal_div_of_pos ha0]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ ha0]
    have h1 : 1 - Wb ≤ ε₀ * θ / (8 * subcriticalHighStartConstant d lam) := by linarith
    have h2 : subcriticalHighStartConstant d lam * (1 - Wb) ≤ ε₀ * θ / 8 := by
      calc subcriticalHighStartConstant d lam * (1 - Wb) ≤
          subcriticalHighStartConstant d lam *
            (ε₀ * θ / (8 * subcriticalHighStartConstant d lam)) :=
            mul_le_mul_of_nonneg_left h1 hc0.le
        _ = ε₀ * θ / 8 := by
            rw [mul_div_assoc', mul_comm (8 : ℝ) _, mul_div_mul_left _ _ hc0.ne']
    nlinarith [mul_le_mul_of_nonneg_left h2 hE0.le]
  calc _ ≤ ENNReal.ofReal (ε₀ / 2) + ENNReal.ofReal (ε₀ / 2) := add_le_add hA hB
    _ = ENNReal.ofReal ε₀ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1
        ring
    _ ≤ ε := hε₀ε

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
