/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.OneLargeJump.ArmendarizLoulakis
import BGW.Probability.OneLargeJump.FukNagaev

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# First-moment input for the linear one-large-jump regime

An integrable real step law has negligibly few jumps above any positive linear threshold,
when weighted by the number of steps. The `L¹` strong law also supplies an explicit tight scale
with sublinear growth, and translations and threshold sequences are handled by bridge lemmas.
-/

namespace BGW.Probability.OneLargeJump

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal

noncomputable section

/-- For an integrable real probability law `ρ` and `ε > 0`, `n * ρ(εn, ∞)` tends to zero.
This is the linear-threshold instance of the shifted-maximum input in the AL criterion. -/
private theorem tendsto_nat_mul_measureReal_Ioi (ρ : Measure ℝ)
    (hρ : Integrable (fun x : ℝ => x) ρ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * ρ.real (Set.Ioi (ε * n))) atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun n => (Set.Ioi (ε * n)).indicator (fun x => |x|)
  have hscale : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have hint : Tendsto (fun n : ℕ => ∫ x, f n x ∂ρ) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_Ioi_zero (μ := ρ) (f := fun x => |x|) hscale
    simpa only [f, integral_indicator measurableSet_Ioi] using h
  have hbound : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ρ.real (Set.Ioi (ε * n)) ≤
      ε⁻¹ * ∫ x, f n x ∂ρ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hr : 0 < ε * (n : ℝ) := mul_pos hε hnR
    have hfint : Integrable (f n) ρ := hρ.norm.indicator measurableSet_Ioi
    have hfnonneg : 0 ≤ᵐ[ρ] f n := by
      filter_upwards [] with x
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hfnonneg hfint (ε * (n : ℝ))
    have hevent : {x : ℝ | ε * (n : ℝ) ≤ f n x} = Set.Ioi (ε * (n : ℝ)) := by
      ext x
      change (ε * (n : ℝ) ≤ f n x) ↔ x ∈ Set.Ioi (ε * (n : ℝ))
      by_cases hx : x ∈ Set.Ioi (ε * (n : ℝ))
      · rw [show f n x = |x| from Set.indicator_of_mem hx _]
        exact ⟨fun _ => hx, fun _ => (lt_of_lt_of_le hx (le_abs_self x)).le⟩
      · rw [show f n x = 0 from Set.indicator_of_notMem hx _]
        exact ⟨fun h => ((not_le_of_gt hr) h).elim, fun h => (hx h).elim⟩
    rw [hevent] at hmarkov
    calc
      (n : ℝ) * ρ.real (Set.Ioi (ε * n)) =
          ε⁻¹ * ((ε * n) * ρ.real (Set.Ioi (ε * n))) := by
        field_simp
      _ ≤ ε⁻¹ * ∫ x, f n x ∂ρ :=
        mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hε.le)
  apply squeeze_zero' (Filter.Eventually.of_forall
    (fun n => mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)) hbound
  simpa using hint.const_mul ε⁻¹

/-- The real translate of an integrable integer probability law is integrable. -/
private theorem integrable_translatedStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hνint : Integrable (fun z : ℤ => (z : ℝ)) ν) (γ : ℝ) :
    Integrable (fun x : ℝ => x) (ν.map (fun z : ℤ => (z : ℝ) + γ)) := by
  apply (integrable_map_measure stronglyMeasurable_id.aestronglyMeasurable
    (by fun_prop : Measurable (fun z : ℤ => (z : ℝ) + γ)).aemeasurable).2
  change Integrable (fun z : ℤ => (z : ℝ) + γ) ν
  exact integrable_add_const_iff.mpr hνint

/-- If `γ` is minus the integer-law mean, the translated real law has integral zero. -/
private theorem integral_translatedStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hνint : Integrable (fun z : ℤ => (z : ℝ)) ν) {γ : ℝ}
    (hmean : ∫ z, (z : ℝ) ∂ν = -γ) :
    ∫ x, x ∂(ν.map (fun z : ℤ => (z : ℝ) + γ)) = 0 := by
  have hmap := integral_map (μ := ν) (φ := fun z : ℤ => (z : ℝ) + γ) (f := id)
    (by fun_prop : Measurable (fun z : ℤ => (z : ℝ) + γ)).aemeasurable
    stronglyMeasurable_id.aestronglyMeasurable
  calc
    (∫ x, x ∂(ν.map (fun z : ℤ => (z : ℝ) + γ))) = ∫ z : ℤ, (z : ℝ) + γ ∂ν := by
      simpa only [id_eq] using hmap
    _ = (∫ z, (z : ℝ) ∂ν) + γ := by
      rw [integral_add hνint (integrable_const γ), integral_const]
      simp
    _ = 0 := by rw [hmean]; ring

/-- Translation preserves the linear first-moment tail estimate for an integrable integer law. -/
private theorem tendsto_nat_mul_translated_measureReal_Ioi (ν : Measure ℤ)
    [IsProbabilityMeasure ν]
    (hνint : Integrable (fun z : ℤ => (z : ℝ)) ν) (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * (ν.map (fun z : ℤ => (z : ℝ) + γ)).real
      (Set.Ioi (ε * n))) atTop (𝓝 0) := by
  let ρ := ν.map (fun z : ℤ => (z : ℝ) + γ)
  have hρ : Integrable (fun x : ℝ => x) ρ := integrable_translatedStepLaw ν hνint γ
  exact tendsto_nat_mul_measureReal_Ioi ρ hρ hε

private theorem measurePreserving_finRestriction (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (n : ℕ) :
    MeasurePreserving (fun (ω : ℕ → ℝ) (i : Fin n) => ω i)
      (Measure.infinitePi fun _ : ℕ => ρ) (Measure.pi fun _ : Fin n => ρ) := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  let X : Fin n → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hX : iIndepFun X μ := by
    exact (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => id)
      (fun _ => measurable_id)).precomp (g := Fin.val) Fin.val_injective
  have hmap : μ.map (fun ω i => X i ω) = Measure.pi fun _ : Fin n => ρ := by
    calc
      μ.map (fun ω i => X i ω) = Measure.pi (fun i => μ.map (X i)) :=
        iIndepFun.map_fun_eq_pi_map (f := X) (μ := μ)
          (fun i => by
            simpa only [X] using
              (measurable_pi_apply (X := fun _ : ℕ => ℝ) (i : ℕ)).aemeasurable) hX
      _ = Measure.pi fun _ : Fin n => ρ := by
        congr 1
        funext i
        exact Measure.infinitePi_map_eval (fun _ : ℕ => ρ) i
  exact ⟨by fun_prop, hmap⟩

/-- The finite-dimensional weak law for a real probability law with finite zero mean:
`P(|S_n| ≥ ηn)` tends to zero for each `η > 0`. -/
private theorem weak_law_sum_div (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => ρ).real
      {y | η * n ≤ |∑ i, y i|}) atTop (𝓝 0) := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  have hint : Integrable (X 0) μ := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) 0
    have h := hmp.integrable_comp_of_integrable (g := id) hρ
    change Integrable (id ∘ fun ω : ℕ → ℝ => ω 0) (Measure.infinitePi fun _ : ℕ => ρ)
    exact h
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    dsimp [X]
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmeanX : ∫ ω, X 0 ω ∂μ = 0 := by
    change (∫ ω : ℕ → ℝ, ω 0 ∂(Measure.infinitePi fun _ : ℕ => ρ)) = 0
    have hmap := integral_map (μ := Measure.infinitePi fun _ : ℕ => ρ)
      (φ := fun ω : ℕ → ℝ => ω 0) (f := id)
      (measurable_pi_apply (0 : ℕ)).aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hmap
    calc
      _ = ∫ x : ℝ, x ∂ρ := by simpa only [id_eq] using hmap.symm
      _ = 0 := hmean
  have hae := ProbabilityTheory.strong_law_ae_real X hint
    (fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => id)
      (fun _ => measurable_id)).indepFun hij) hident
  rw [hmeanX] at hae
  let F : ℕ → (ℕ → ℝ) → ℝ := fun n ω => (∑ i ∈ Finset.range n, X i ω) / n
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    apply AEMeasurable.aestronglyMeasurable
    exact (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).div_const _ |>.aemeasurable
  have hIn : TendstoInMeasure μ F atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae hFmeas (by simpa only [F] using hae)
  have hnorm := (tendstoInMeasure_iff_measureReal_norm (μ := μ) (f := F)
    (g := fun _ => 0)).1 hIn η hη
  apply Tendsto.congr' _ hnorm
  filter_upwards [eventually_gt_atTop 0] with n hn
  symm
  let G : (ℕ → ℝ) → (Fin n → ℝ) := fun ω i => ω i
  have hpre : G ⁻¹' {y : Fin n → ℝ | η * n ≤ |∑ i, y i|} =
      {ω | η ≤ ‖F n ω - 0‖} := by
    ext ω
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, sub_zero, Real.norm_eq_abs,
      G, abs_div, abs_of_pos hnR, Fin.sum_univ_eq_sum_range]
    exact (le_div_iff₀ hnR).symm
  rw [← hpre]
  have hsum : Measurable (fun y : Fin n → ℝ => ∑ i, y i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hm : MeasurableSet {y : Fin n → ℝ | η * n ≤ |∑ i, y i|} :=
    measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using hsum.norm)
  exact congrArg ENNReal.toReal ((measurePreserving_finRestriction ρ n).measure_preimage
    hm.nullMeasurableSet).symm

/-- Every integrable centred real law admits a positive divergent scale `c` with `c n = o(n)`
at which its finite iid sums are tight. The construction uses the `L¹` strong law and
`c n = n * (√e n + n ^ (-1 / 4))`, where `e n = E|S_n / n|`. -/
private theorem exists_weakLaw_tight_scale (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun x : ℝ => x) ρ) (hmean : ∫ x, x ∂ρ = 0) :
    ∃ c : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 < c n) ∧ Tendsto c atTop atTop ∧
      Tendsto (fun n : ℕ => c n / n) atTop (𝓝 0) ∧
      ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
        (Measure.pi fun _ : Fin n => ρ).real {y | A * c n < |∑ i, y i|} ≤ τ := by
  let μ := Measure.infinitePi fun _ : ℕ => ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let F : ℕ → (ℕ → ℝ) → ℝ := fun n ω =>
    (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω
  have hint : Integrable (X 0) μ := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) 0
    have h := hmp.integrable_comp_of_integrable (g := id) hρ
    change Integrable (id ∘ fun ω : ℕ → ℝ => ω 0) (Measure.infinitePi fun _ : ℕ => ρ)
    exact h
  have hident : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    dsimp [X]
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hmeanX : ∫ ω, X 0 ω ∂μ = 0 := by
    change (∫ ω : ℕ → ℝ, ω 0 ∂(Measure.infinitePi fun _ : ℕ => ρ)) = 0
    have hmap := integral_map (μ := Measure.infinitePi fun _ : ℕ => ρ)
      (φ := fun ω : ℕ → ℝ => ω 0) (f := id)
      (measurable_pi_apply (0 : ℕ)).aemeasurable stronglyMeasurable_id.aestronglyMeasurable
    rw [Measure.infinitePi_map_eval] at hmap
    calc
      _ = ∫ x : ℝ, x ∂ρ := by simpa only [id_eq] using hmap.symm
      _ = 0 := hmean
  have hXi (i : ℕ) : Integrable (X i) μ := by
    have he := measurePreserving_eval_infinitePi (fun _ : ℕ => ρ) i
    have h := he.integrable_comp_of_integrable (g := id) hρ
    change Integrable (id ∘ fun ω : ℕ → ℝ => ω i) (Measure.infinitePi fun _ : ℕ => ρ)
    exact h
  have hFint (n : ℕ) : Integrable (F n) μ := by
    exact (integrable_finsetSum _ fun i _ => hXi i).smul ((n : ℝ)⁻¹)
  have hLp := ProbabilityTheory.strong_law_Lp (p := 1) le_rfl ENNReal.one_ne_top X
    (memLp_one_iff_integrable.mpr hint)
    (fun i j hij => (iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ => id)
      (fun _ => measurable_id)).indepFun hij) hident
  let e : ℕ → ℝ := fun n => (eLpNorm (F n) 1 μ).toReal
  have he0 : Tendsto e atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff
      (fun n => (memLp_one_iff_integrable.mpr (hFint n)).eLpNorm_ne_top)).2
    simpa only [e, F, hmeanX, sub_zero] using hLp
  have heint (n : ℕ) : (∫ ω, ‖F n ω‖ ∂μ) = e n := by
    change (∫ ω, ‖F n ω‖ ∂μ) = (eLpNorm (F n) 1 μ).toReal
    rw [eLpNorm_one_eq_lintegral_enorm (hFint n).aestronglyMeasurable]
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hFint n).aestronglyMeasurable.norm]
    simp only [ofReal_norm]
  have he_nonneg (n : ℕ) : 0 ≤ e n := ENNReal.toReal_nonneg
  let r : ℕ → ℝ := fun n => √(e n) + (n : ℝ) ^ (-(1 / 4 : ℝ))
  let c : ℕ → ℝ := fun n => (n : ℝ) * r n
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n => √(e n)) atTop (𝓝 0) := by simpa using he0.sqrt
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop
    simpa only [r, add_zero] using hsqrt.add hpow
  have hrpos (n : ℕ) (hn : 0 < n) : 0 < r n := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.rpow_pos_of_pos hnR _)
  have hcn : Tendsto (fun n : ℕ => c n / n) atTop (𝓝 0) := by
    apply Tendsto.congr' _ hr0
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp [c]
    field_simp
  have hcBase : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop atTop := by
    have hid (n : ℕ) : (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
        (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) =
            (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (3 / 4 : ℝ) := by
          exact (Real.rpow_of_add_eq (Nat.cast_nonneg n) (by norm_num : (3 / 4 : ℝ) ≠ 0)
            (by norm_num : (1 : ℝ) + -(1 / 4 : ℝ) = 3 / 4)).symm
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, hid] using hpow
  have hcTop : Tendsto c atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun n : ℕ =>
      (n : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) _ hcBase
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) ≤ n := by positivity
    apply mul_le_mul_of_nonneg_left _ hnR
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hcpos : ∀ᶠ n : ℕ in atTop, 0 < c n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) (hrpos n hn)
  refine ⟨c, hcpos, hcTop, hcn, ?_⟩
  intro τ hτ
  refine ⟨1, ?_⟩
  have hsqrt : Tendsto (fun n => √(e n)) atTop (𝓝 0) := by simpa using he0.sqrt
  filter_upwards [hsqrt.eventually (Iio_mem_nhds hτ), eventually_gt_atTop 0] with n hnerr hn
  let P := Measure.pi fun _ : Fin n => ρ
  let G : (ℕ → ℝ) → (Fin n → ℝ) := fun ω i => ω i
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : Measurable (fun y : Fin n → ℝ => ∑ i, y i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have htransfer : (∫ y, |∑ i, y i| ∂P) =
      ∫ ω, |∑ i ∈ Finset.range n, X i ω| ∂μ := by
    calc
      (∫ y, |∑ i, y i| ∂P) = ∫ y, |∑ i, y i| ∂(μ.map G) := by
        rw [(measurePreserving_finRestriction ρ n).map_eq]
      _ = ∫ ω, |∑ i, (G ω) i| ∂μ :=
        integral_map (by fun_prop)
          (by simpa only [Real.norm_eq_abs] using hsum.norm.aestronglyMeasurable)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun i => ω i) n
  have habsF (ω : ℕ → ℝ) : ‖F n ω‖ =
      (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, X i ω| := by
    dsimp [F]
    rw [abs_mul, abs_inv, abs_of_pos hnR]
  have heq : (∫ y, |∑ i, y i| ∂P) = (n : ℝ) * e n := by
    rw [htransfer]
    have hi : (∫ ω, ‖F n ω‖ ∂μ) =
        (n : ℝ)⁻¹ * ∫ ω, |∑ i ∈ Finset.range n, X i ω| ∂μ := by
      simp_rw [habsF]
      rw [integral_const_mul]
    rw [← heint, hi]
    field_simp
  have heval (i : Fin n) : Integrable (fun y : Fin n → ℝ => y i) P := by
    have h := (measurePreserving_eval (fun _ : Fin n => ρ) i).integrable_comp_of_integrable
      (g := id) hρ
    change Integrable (id ∘ fun y : Fin n → ℝ => y i) P
    exact h
  have hgint : Integrable (fun y : Fin n → ℝ => |∑ i, y i|) P :=
    (integrable_finsetSum _ fun i _ => heval i).abs
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y : Fin n → ℝ => abs_nonneg _) hgint (c n)
  have hstep : r n * P.real {y | c n ≤ |∑ i, y i|} ≤ e n := by
    apply le_of_mul_le_mul_left _ hnR
    calc
      (n : ℝ) * (r n * P.real {y | c n ≤ |∑ i, y i|}) =
          c n * P.real {y | c n ≤ |∑ i, y i|} := by dsimp [c]; ring
      _ ≤ ∫ y, |∑ i, y i| ∂P := hmarkov
      _ = (n : ℝ) * e n := heq
  have hsr : √(e n) ≤ r n := by
    exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsqrt_sq : √(e n) ^ 2 = e n := Real.sq_sqrt (he_nonneg n)
  have hposr := hrpos n hn
  calc
    P.real {y | 1 * c n < |∑ i, y i|} ≤ P.real {y | c n ≤ |∑ i, y i|} := by
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro y hy
      simp only [Set.mem_ofPred_eq, one_mul] at hy ⊢
      exact hy.le
    _ ≤ √(e n) := by
      apply le_of_mul_le_mul_left _ hposr
      calc
        r n * P.real {y | c n ≤ |∑ i, y i|} ≤ e n := hstep
        _ = √(e n) * √(e n) := by nlinarith
        _ ≤ r n * √(e n) := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg _)
    _ ≤ τ := hnerr.le

/-- A uniform unit-window sum estimate at every positive linear threshold upgrades to any
threshold sequence eventually bounded below by a positive linear function. -/
private theorem window_sum_ratio_linear_mono (ρ : Measure ℝ)
    {d : ℕ → ℝ}
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ d n)
    (hlinear : ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      |(Measure.pi fun _ : Fin n => ρ).real {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ τ) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ρ).real {y | ∑ i, y i ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  obtain ⟨ε, hε, hdε⟩ := hd
  intro τ hτ
  filter_upwards [hlinear ε hε τ hτ, hdε] with n hn hdn
  intro x hx
  exact hn x (hdn.trans hx)

/-- A linear swap-and-drop estimate at every positive linear threshold upgrades to any
threshold sequence eventually bounded below by a positive linear function. -/
private theorem tvDist_swapDrop_linear_mono (ρ : Measure ℝ)
    {d : ℕ → ℝ}
    (hd : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ε * (n : ℝ) ≤ d n)
    (hlinear : ∀ ε > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map
          (ArmendarizLoulakis.alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ρ) ≤ τ) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
          {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).map
          (ArmendarizLoulakis.alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ρ) ≤ τ := by
  obtain ⟨ε, hε, hdε⟩ := hd
  intro τ hτ
  filter_upwards [hlinear ε hε τ hτ, hdε] with n hn hdn
  intro x hx
  exact hn x (hdn.trans hx)

/-- A finite moment of order between one and two gives a power envelope for truncation. -/
private theorem truncated_envelope (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hmom : Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hskip : ν {z : ℤ | z < -1} = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      let m := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
      m ≤ (∫ z : ℤ, (z : ℝ) ∂ν) ∧
        (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) + 1 + (m + 1) ^ 2 ≤
          C * (y + 1) ^ (2 - p) := by
  let M := ∫ z : ℤ, (max (z : ℝ) 0) ^ p ∂ν
  have hM : 0 ≤ M := integral_nonneg (fun z => Real.rpow_nonneg (le_max_right (z : ℝ) 0) _)
  let b : ℝ := |∫ z : ℤ, (z : ℝ) ∂ν| + 1
  have hb : 0 ≤ b := by dsimp [b]; positivity
  refine ⟨4 * M + (2 + b ^ 2), by positivity, ?_⟩
  intro y hy m
  let B := (y + 1) ^ (2 - p)
  have hB : 1 ≤ B := Real.one_le_rpow (by linarith) (by linarith)
  have hmInt : Integrable (fun z : ℤ => if (z : ℝ) ≤ y then (z : ℝ) else 0) ν := by
    apply hint.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [] with z
    change ‖(if (z : ℝ) ≤ y then (z : ℝ) else 0)‖ ≤ ‖(z : ℝ)‖
    split_ifs <;> simp
  have hlower : -1 ≤ m := by
    simpa [m] using integral_mono_ae (integrable_const (-1 : ℝ)) hmInt (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
      have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
      split_ifs <;> linarith)
  have hupper : m ≤ (∫ z : ℤ, (z : ℝ) ∂ν) :=
    integral_mono hmInt hint (fun z => by split_ifs <;> linarith)
  refine ⟨hupper, ?_⟩
  have htr : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      ∫ z : ℤ, (4 * B) * (max (z : ℝ) 0) ^ p + 1 ∂ν := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun z => by split_ifs <;> positivity))
      ((hmom.const_mul _).add (integrable_const _))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
    have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
    change (if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0) ≤
      4 * B * (max (z : ℝ) 0) ^ p + 1
    split_ifs with hzy
    · by_cases hz0 : (z : ℝ) ≤ 0
      · have := Real.rpow_nonneg (le_max_right (z : ℝ) 0) p
        nlinarith [mul_nonneg (show 0 ≤ 4 * B by linarith) this]
      · have hzpos : (0 : ℤ) < z := by exact_mod_cast lt_of_not_ge hz0
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hzpos
        rw [max_eq_left (le_of_lt (lt_of_not_ge hz0))]
        have hpw : (z : ℝ) ^ (2 - p) ≤ B :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hsq : ((z : ℝ) + 1) ^ 2 ≤ 4 * (z : ℝ) ^ 2 := by nlinarith
        have he : (z : ℝ) ^ (2 : ℕ) = (z : ℝ) ^ (2 - p) * (z : ℝ) ^ p := by
          rw [← Real.rpow_add (by linarith : 0 < (z : ℝ)), sub_add_cancel, Real.rpow_two]
        rw [he] at hsq
        exact hsq.trans (by
          have := mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg (zero_le_one.trans hz1) p)
          linarith)
    · have := Real.rpow_nonneg (le_max_right (z : ℝ) 0) p
      nlinarith [mul_nonneg (show 0 ≤ 4 * B by linarith) this]
  rw [integral_add (hmom.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at htr
  have hmb : m + 1 ≤ b := by dsimp [b]; linarith [le_abs_self (∫ z : ℤ, (z : ℝ) ∂ν)]
  have hbound : (m + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hmb 2
  change _ ≤ (4 * M + (2 + b ^ 2)) * B
  nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hB)]


/-- At linear thresholds a finite moment of order greater than one permits an arbitrarily
large power saving by choosing a sufficiently small fixed fraction for the cutoff. -/
private theorem linear_small_max_power (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ν {z | z < -1} = 0)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) {γ p ε q : ℝ}
    (hmean : ∫ z, (z : ℝ) ∂ν = -γ) (hp : 1 < p) (hp2 : p < 2)
    (hmom : Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν)
    (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x →
      (Measure.pi fun _ : Fin n => ν.map (fun z : ℤ => (z : ℝ) + γ)).real
          {y | (∑ i, y i ∈ Set.Ioc x (x + 1)) ∧ ∀ i, y i ≤ δ * x} ≤ x ^ (-q) := by
  obtain ⟨C, hC, hCenv⟩ := truncated_envelope ν hp hp2 hmom hint hskip
  let a := (q + 1) / (p - 1)
  have ha : 0 < a := div_pos (by linarith) (sub_pos.mpr hp)
  let d := 1 / a
  have hd : 0 < d := one_div_pos.mpr ha
  let K := ε / C * d ^ (p - 1)
  have hK : 0 < K := mul_pos (div_pos hε hC) (Real.rpow_pos_of_pos hd _)
  let B := max 2 (max (2 * (1 + |γ|)) (d * (Real.exp a * K ^ (-a))))
  have htop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have he := htop.eventually_ge_atTop (B / d)
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), he] with n hn hlarge
  intro x hx
  have hdx : B ≤ d * x := by
    have := (div_le_iff₀ hd).mp (hlarge.trans hx)
    simpa only [mul_comm] using this
  have h2 : 2 ≤ d * x := (le_max_left _ _).trans hdx
  have hxpos : 0 < x := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  have hlargeγ : 2 * (1 + |γ|) ≤ d * x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hdx)
  have hlargeK : Real.exp a * K ^ (-a) ≤ x := by
    refine le_of_mul_le_mul_left ?_ hd
    exact (le_max_right _ _).trans ((le_max_right _ _).trans hdx)
  let y := d * x - 1
  have hy : 1 ≤ y := by dsimp [y]; linarith
  let β := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
  obtain ⟨hβ, hV⟩ := hCenv y hy
  rw [hmean] at hβ
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let f : ℤ → ℝ := fun z => (z : ℝ) + γ
  let F : (Fin n → ℤ) → (Fin n → ℝ) := fun z i => f (z i)
  let E : Set (Fin n → ℝ) :=
    {z | (∑ i, z i ∈ Set.Ioc x (x + 1)) ∧ ∀ i, z i ≤ (d / 2) * x}
  have hE : MeasurableSet E := by
    apply MeasurableSet.inter
    · exact measurableSet_Ioc.preimage
        (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
    · exact (MeasurableSet.iInter fun i : Fin n =>
          measurableSet_le (measurable_pi_apply i) (measurable_const (a := (d / 2) * x))).congr
        (by ext z; simp only [Set.mem_iInter]; rfl)
  have hmap : (Measure.pi fun _ : Fin n => ν).map F =
      Measure.pi fun _ : Fin n => ν.map f :=
    Measure.pi_map_pi (fun _ => (measurable_of_countable f).aemeasurable)
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable f).comp (measurable_pi_apply i)
  change (Measure.pi fun _ : Fin n => ν.map f).real E ≤ _
  rw [← hmap, measureReal_def, Measure.map_apply hF hE, ← measureReal_def]
  have hsub : F ⁻¹' E ⊆
      {z : Fin n → ℤ |
        x ≤ (∑ i, (z i : ℝ)) - (n : ℝ) * β ∧ ∀ i, (z i : ℝ) ≤ y} := by
    intro z hz
    change (∑ i, ((z i : ℝ) + γ)) ∈ Set.Ioc x (x + 1) ∧
      ∀ i, (z i : ℝ) + γ ≤ (d / 2) * x at hz
    refine ⟨?_, fun i => ?_⟩
    · have hs := hz.1.1
      rw [Finset.sum_add_distrib] at hs
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      linarith [mul_le_mul_of_nonneg_left hβ hnpos.le]
    · dsimp [y]
      linarith [hz.2 i, neg_abs_le γ]
  have hb : y + 1 = d * x := by dsimp [y]; ring
  have hbpos : 0 < y + 1 := by linarith
  have haeq : x / (y + 1) = a := by rw [hb]; dsimp [d]; field_simp
  refine (measureReal_mono hsub).trans ((fukNagaev_truncated_le ν hskip
    y x (C * (y + 1) ^ (2 - p)) β n n hy hxpos hn le_rfl (by positivity) rfl hV).trans ?_)
  rw [haeq]
  have hR : K * x ^ (p - 1) ≤ x * (y + 1) / ((n : ℝ) * (C * (y + 1) ^ (2 - p))) := by
    have hpow : K * x ^ (p - 1) = ε / C * (y + 1) ^ (p - 1) := by
      rw [hb, Real.mul_rpow hd.le hxpos.le]
      dsimp [K]
      ring
    rw [hpow, le_div_iff₀ (by positivity)]
    calc
      _ = ε * (n : ℝ) * ((y + 1) ^ (p - 1) * (y + 1) ^ (2 - p)) := by
        field_simp
      _ = ε * (n : ℝ) * (y + 1) := by
        rw [← Real.rpow_add hbpos, show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
      _ ≤ x * (y + 1) := mul_le_mul_of_nonneg_right hx hbpos.le
  have hpower : (p - 1) * (-a) = -(q + 1) := by dsimp [a]; field_simp
  calc
    _ ≤ Real.exp a * (K * x ^ (p - 1)) ^ (-a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = (Real.exp a * K ^ (-a)) * x ^ (-(q + 1)) := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hxpos.le, hpower, mul_assoc]
    _ ≤ x * x ^ (-(q + 1)) :=
      mul_le_mul_of_nonneg_right hlargeK (Real.rpow_nonneg hxpos.le _)
    _ = x ^ (-q) := by
      calc
        x * x ^ (-(q + 1)) = x ^ (1 : ℝ) * x ^ (-(q + 1)) := by rw [Real.rpow_one]
        _ = x ^ (-q) := by rw [← Real.rpow_add hxpos]; congr 1; ring

/-- The union bound for the event that any coordinate exceeds a common threshold. -/
private theorem real_pi_exists_gt_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (m : ℕ) (b : ℝ) :
    (Measure.pi fun _ : Fin m => ρ).real {z | ∃ i, b < z i} ≤
      (m : ℝ) * ρ.real (Set.Ioi b) := by
  have heq : {z : Fin m → ℝ | ∃ i, b < z i} =
      ⋃ i : Fin m, (Function.eval i) ⁻¹' Set.Ioi b := by
    ext z
    simp [Function.eval]
  rw [heq]
  refine (measureReal_iUnion_fintype_le _).trans_eq ?_
  have hcoord (i : Fin m) :
      (Measure.pi fun _ : Fin m => ρ).real ((Function.eval i) ⁻¹' Set.Ioi b) =
        ρ.real (Set.Ioi b) :=
    congrArg ENNReal.toReal
      ((measurePreserving_eval (μ := fun _ : Fin m => ρ) i).measure_preimage
        measurableSet_Ioi.nullMeasurableSet)
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private def endpointSection {m : ℕ} (G : Set (Fin m → ℝ)) (D : Set ℝ) (x : ℝ) :
    Set (ℝ × (Fin m → ℝ)) :=
  {p | p.2 ∈ G ∧ p.1 ∈ D ∧ p.1 + ∑ i, p.2 i ∈ Set.Ioc x (x + 1)}

private theorem measurableSet_endpointSection {m : ℕ} {G : Set (Fin m → ℝ)} {D : Set ℝ}
    (hG : MeasurableSet G) (hD : MeasurableSet D) (x : ℝ) :
    MeasurableSet (endpointSection G D x) :=
  (hG.preimage measurable_snd).inter ((hD.preimage measurable_fst).inter
    (measurableSet_Ioc.preimage (measurable_fst.add
      (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd))))

private def endpointSectionMass (ρ : Measure ℝ) {m : ℕ} (G : Set (Fin m → ℝ)) (D : Set ℝ)
    (x : ℝ) (r : Fin m → ℝ) : ℝ :=
  ρ.real ((fun a : ℝ => (a, r)) ⁻¹' endpointSection G D x)

private theorem endpointSectionMass_eq (ρ : Measure ℝ) {m : ℕ} {G : Set (Fin m → ℝ)}
    (D : Set ℝ) (x : ℝ) {r : Fin m → ℝ} (hr : r ∈ G) :
    endpointSectionMass ρ G D x r =
      ρ.real (D ∩ Set.Ioc (x - ∑ i, r i) (x - ∑ i, r i + 1)) := by
  unfold endpointSectionMass
  congr 1
  ext a
  simp only [Set.mem_preimage, endpointSection, Set.mem_ofPred_eq, hr, true_and,
    Set.mem_inter_iff, Set.mem_Ioc]
  constructor <;> rintro ⟨hD, hlo, hhi⟩ <;> exact ⟨hD, by linarith, by linarith⟩

private theorem integrable_endpointSectionMass (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {m : ℕ} {G : Set (Fin m → ℝ)} {D : Set ℝ} (hG : MeasurableSet G)
    (hD : MeasurableSet D) (x : ℝ) :
    Integrable (endpointSectionMass ρ G D x) (Measure.pi fun _ : Fin m => ρ) := by
  refine Integrable.of_bound (f := endpointSectionMass ρ G D x) ?_ 1 ?_
  · exact (measurable_measure_prodMk_right (μ := ρ)
      (measurableSet_endpointSection hG hD x)).ennreal_toReal.aestronglyMeasurable
  · exact Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg (show 0 ≤ endpointSectionMass ρ G D x r from measureReal_nonneg)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Integration over the last coordinate gives the endpoint probability for any measurable
restriction on the residual and on the last coordinate. -/
private theorem integral_last_window (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m : ℕ}
    {G : Set (Fin m → ℝ)} {D : Set ℝ} (hG : MeasurableSet G) (hD : MeasurableSet D)
    (x : ℝ) :
    (Measure.pi fun _ : Fin (m + 1) => ρ).real
        {z | (fun i : Fin m => z i.castSucc) ∈ G ∧ z (Fin.last m) ∈ D ∧
          (∑ i, z i) ∈ Set.Ioc x (x + 1)} =
      ∫ r : Fin m → ℝ, endpointSectionMass ρ G D x r
        ∂(Measure.pi fun _ : Fin m => ρ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
  have hS := measurableSet_endpointSection hG hD x
  have hpre : e ⁻¹' endpointSection G D x =
      {z | (fun i : Fin m => z i.castSucc) ∈ G ∧ z (Fin.last m) ∈ D ∧
        (∑ i, z i) ∈ Set.Ioc x (x + 1)} := by
    ext z
    change ((fun i => z ((Fin.last m).succAbove i)) ∈ G ∧ z (Fin.last m) ∈ D ∧
      (z (Fin.last m) + ∑ i, z ((Fin.last m).succAbove i)) ∈ Set.Ioc x (x + 1)) ↔ _
    rw [Fin.succAbove_last]
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_castSucc, add_comm (z (Fin.last m))]
  rw [← hpre, measureReal_def,
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) (Fin.last m)).measure_preimage
      hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  exact (integral_toReal (measurable_measure_prodMk_right hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm

/-- At a fixed endpoint, split the sum event by the cutoff for the largest step.
The lower bound uses disjoint strict-maximum cells. For the upper bound, the
cost of the exceptional residual is its probability times the window comparison. -/
private theorem window_sum_bounds (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {m : ℕ}
    (x b t η K : ℝ) (hbt : b + t ≤ x) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hK : 0 ≤ K)
    (hnear : ∀ s : ℝ, |s| ≤ t →
      |ρ.real (Set.Ioc (x - s) (x - s + 1)) / ρ.real (Set.Ioc x (x + 1)) - 1| ≤ η)
    (hfar : ∀ u : ℝ, b - 1 ≤ u →
      ρ.real (Set.Ioc u (u + 1)) ≤ K * ρ.real (Set.Ioc x (x + 1)))
    (htight : (Measure.pi fun _ : Fin m => ρ).real {r | t < |∑ i, r i|} ≤ η)
    (hmax : (m : ℝ) * ρ.real (Set.Ioi b) ≤ η)
    (hwin : 0 < ρ.real (Set.Ioc x (x + 1)))
    (hsmall : (Measure.pi fun _ : Fin (m + 1) => ρ).real
      {z | (∑ i, z i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, z i ≤ b} ≤
        η * (((m + 1 : ℕ) : ℝ) * ρ.real (Set.Ioc x (x + 1)))) :
    |(Measure.pi fun _ : Fin (m + 1) => ρ).real {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)} /
      (((m + 1 : ℕ) : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ (3 + K) * η := by
  classical
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ρ
  let R : Measure (Fin m → ℝ) := Measure.pi fun _ => ρ
  let H : Set (Fin m → ℝ) := {r | t < |∑ i, r i|}
  let G : Set (Fin m → ℝ) := {r | |∑ i, r i| ≤ t ∧ ∀ i, r i ≤ b}
  let w := ρ.real (Set.Ioc x (x + 1))
  let N : ℝ := (m + 1 : ℕ)
  let E : Set (Fin (m + 1) → ℝ) := {z | (∑ i, z i) ∈ Set.Ioc x (x + 1)}
  let J : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun i => {z | z ∈ E ∧ b < z i}
  have hw : 0 < w := hwin
  have hN : 0 < N := by positivity
  have hsum₀ : Measurable (fun r : Fin m → ℝ => ∑ i, r i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hsum : Measurable (fun r : Fin m → ℝ => |∑ i, r i|) := by
    simpa only [Real.norm_eq_abs] using hsum₀.norm
  have hH : MeasurableSet H := measurableSet_lt measurable_const hsum
  have hG : MeasurableSet G := (measurableSet_le hsum measurable_const).inter
    ((MeasurableSet.iInter fun i : Fin m =>
      measurableSet_le (measurable_pi_apply i) (measurable_const (a := b))).congr
      (by ext r; simp only [Set.mem_iInter]; rfl))
  have hGc : R.real Gᶜ ≤ 2 * η := by
    have hsub : Gᶜ ⊆ H ∪ {r | ∃ i, b < r i} := by
      intro r hr
      by_cases h : |∑ i, r i| ≤ t
      · apply Or.inr
        by_contra! hh
        exact hr ⟨h, fun i => le_of_not_gt (fun hi => hh ⟨i, hi⟩)⟩
      · exact Or.inl (lt_of_not_ge h)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      linarith [real_pi_exists_gt_le ρ m b, htight]))
  have hGmass : 1 - 2 * η ≤ R.real G := by
    rw [measureReal_compl hG, probReal_univ] at hGc
    linarith
  have hnear' (s : ℝ) (hs : |s| ≤ t) :
      (1 - η) * w ≤ ρ.real (Set.Ioc (x - s) (x - s + 1)) ∧
      ρ.real (Set.Ioc (x - s) (x - s + 1)) ≤ (1 + η) * w := by
    have he := abs_le.mp (hnear s hs)
    exact ⟨(le_div_iff₀ hw).mp (by linarith [he.1]),
      (div_le_iff₀ hw).mp (by linarith [he.2])⟩
  have hlower : (1 - 3 * η) * (N * w) ≤ P.real E := by
    have hstrict : ∀ r ∈ Set.univ ∩ G, ∀ a : ℝ, a + ∑ i, r i ∈ Set.Ioc x (x + 1) →
        ∀ j : Fin m, r j < a := by
      intro r hr a ha j
      have h₁ := hr.2.2 j
      have h₂ := (le_abs_self (∑ i, r i)).trans hr.2.1
      exact lt_of_le_of_lt h₁ (by linarith [ha.1])
    have hcell := ArmendarizLoulakis.al_cells_le_map_event ρ MeasurableSet.univ hG x
    rw [ArmendarizLoulakis.al_cell_last_eq_endSet _ _ _ hstrict] at hcell
    let f := endpointSectionMass ρ G Set.univ x
    have hbound : (1 - η) * w * R.real G ≤ ∫ r, f r ∂R := by
      rw [mul_comm ((1 - η) * w), ← smul_eq_mul, ← integral_indicator_const _ hG]
      apply integral_mono ((integrable_const _).indicator hG)
        (integrable_endpointSectionMass ρ hG MeasurableSet.univ x)
      intro r
      by_cases hr : r ∈ G
      · rw [Set.indicator_of_mem hr]
        simpa [f, endpointSectionMass_eq ρ Set.univ x hr] using (hnear' _ hr.1).1
      · rw [Set.indicator_of_notMem hr]
        exact measureReal_nonneg
    have hcell' : N * (∫ r, f r ∂R) ≤ P.real E := by
      rw [show (∫ r, f r ∂R) = _ from
        (integral_last_window ρ hG MeasurableSet.univ x).symm]
      simpa [P, E, N, ArmendarizLoulakis.alEndSet,
        ArmendarizLoulakis.al_residual_last, measureReal_def] using hcell
    calc
      _ ≤ N * ((1 - η) * w * R.real G) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hGmass (mul_nonneg (sub_nonneg.mpr hη1) hw.le)) hN.le)
        have he : 1 - 3 * η ≤ (1 - η) * (1 - 2 * η) := by nlinarith
        convert mul_le_mul_of_nonneg_right he (mul_nonneg hN.le hw.le) using 1
        ring
      _ ≤ N * (∫ r, f r ∂R) := mul_le_mul_of_nonneg_left hbound hN.le
      _ ≤ _ := hcell'
  have hlast : P.real (J (Fin.last m)) ≤ (1 + η) * w + K * w * η := by
    have hmass := integral_last_window ρ (MeasurableSet.univ (α := Fin m → ℝ))
      (measurableSet_Ioi (a := b)) x
    simp only [Set.mem_univ, true_and] at hmass
    change P.real {z | z ∈ E ∧ b < z (Fin.last m)} ≤ _
    rw [show {z | z ∈ E ∧ b < z (Fin.last m)} =
      {z | z (Fin.last m) ∈ Set.Ioi b ∧ (∑ i, z i) ∈ Set.Ioc x (x + 1)} from
        Set.ext fun _ => and_comm]
    change (Measure.pi fun _ : Fin (m + 1) => ρ).real _ ≤ _
    rw [hmass]
    refine (integral_mono
      (integrable_endpointSectionMass ρ MeasurableSet.univ measurableSet_Ioi x)
      ((integrable_const ((1 + η) * w)).add ((integrable_const (K * w)).indicator hH))
      ?_).trans ?_
    · intro r
      let u := x - ∑ i, r i
      rw [endpointSectionMass_eq ρ _ _ (Set.mem_univ r)]
      change ρ.real (Set.Ioi b ∩ Set.Ioc u (u + 1)) ≤
        (1 + η) * w + H.indicator (fun _ => K * w) r
      by_cases hr : r ∈ H
      · rw [Set.indicator_of_mem hr]
        have hbound : ρ.real (Set.Ioi b ∩ Set.Ioc u (u + 1)) ≤ K * w := by
          by_cases hu : b - 1 ≤ u
          · exact (measureReal_mono Set.inter_subset_right).trans (hfar u hu)
          · rw [show Set.Ioi b ∩ Set.Ioc u (u + 1) = ∅ by
                  apply Set.eq_empty_iff_forall_notMem.mpr
                  rintro a ⟨ha, ha'⟩
                  linarith [Set.mem_Ioi.mp ha, ha'.2], measureReal_empty]
            positivity
        linarith [mul_nonneg (show 0 ≤ 1 + η by linarith) hw.le]
      · rw [Set.indicator_of_notMem hr, add_zero]
        exact (measureReal_mono Set.inter_subset_right).trans
          (hnear' _ (le_of_not_gt hr)).2
    · change (∫ r, (1 + η) * w + H.indicator (fun _ => K * w) r ∂R) ≤ _
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hH),
        integral_const, probReal_univ, one_smul, integral_indicator_const _ hH, smul_eq_mul]
      rw [mul_comm (R.real H)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left htight (mul_nonneg hK hw.le))
  have heq (i : Fin (m + 1)) : P.real (J i) = P.real (J (Fin.last m)) := by
    let e := Equiv.swap i (Fin.last m)
    have hpre : (fun z : Fin (m + 1) → ℝ => z ∘ e) ⁻¹' J (Fin.last m) = J i := by
      ext z
      change ((∑ j, z (e j)) ∈ Set.Ioc x (x + 1) ∧ b < z (e (Fin.last m))) ↔ _
      rw [Equiv.sum_comp e z]
      simp [J, E, e]
    have hmeas : MeasurableSet (J (Fin.last m)) :=
      (measurableSet_Ioc.preimage
        (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)).inter
        (measurableSet_lt measurable_const (measurable_pi_apply _))
    rw [← hpre]
    exact congrArg ENNReal.toReal
      ((ArmendarizLoulakis.al_measurePreserving_pi_perm ρ e).measure_preimage
        hmeas.nullMeasurableSet)
  have hu : P.real E ≤ η * (N * w) + N * ((1 + η) * w + K * w * η) := by
    let E₀ : Set (Fin (m + 1) → ℝ) := {z | z ∈ E ∧ ∀ i, z i ≤ b}
    have hcover : E ⊆ E₀ ∪ ⋃ i, J i := by
      intro z hz
      by_cases hb : ∀ i, z i ≤ b
      · exact Or.inl ⟨hz, hb⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hb
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hz, lt_of_not_ge hi⟩)
    have hJ := measureReal_iUnion_fintype_le (μ := P) J
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hJ
    exact (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans
      (add_le_add hsmall (hJ.trans (mul_le_mul_of_nonneg_left hlast hN.le))))
  change |P.real E / (N * w) - 1| ≤ _
  have hden : 0 < N * w := mul_pos hN hw
  rw [abs_le]
  constructor
  · have hl := (le_div_iff₀ hden).mpr hlower
    linarith [mul_nonneg hK hη]
  · have hu' : P.real E ≤ (1 + (2 + K) * η) * (N * w) := hu.trans_eq (by ring)
    have hr := (div_le_iff₀ hden).mpr hu'
    linarith


/-- The fixed-endpoint decomposition gives a uniform ratio when its tail and window
estimates hold over all endpoints above a divergent threshold. -/
private theorem window_ratio_from_small_max (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {d c : ℕ → ℝ} (hd : Tendsto d atTop atTop) (hc : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (hcd : Tendsto (fun n => c n / d n) atTop (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hwin : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x → 0 < ρ.real (Set.Ioc x (x + 1)))
    (hnear : ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
      d n ≤ x → |y| ≤ A * c n →
      |ρ.real (Set.Ioc (x - y) (x - y + 1)) / ρ.real (Set.Ioc x (x + 1)) - 1| ≤ τ)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {r | A * c n < |∑ i, r i|} ≤ τ)
    (htail : Tendsto (fun n : ℕ => (n : ℝ) * ρ.real (Set.Ioi (δ * d n))) atTop (𝓝 0))
    (hfar : ∃ K > 0, ∀ᶠ x : ℝ in atTop, ∀ u : ℝ, δ * x - 1 ≤ u →
      ρ.real (Set.Ioc u (u + 1)) ≤ K * ρ.real (Set.Ioc x (x + 1)))
    (hsmall : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      (Measure.pi fun _ : Fin n => ρ).real
        {z | (∑ i, z i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, z i ≤ δ * x} ≤
          τ * ((n : ℝ) * ρ.real (Set.Ioc x (x + 1)))) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ρ).real {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ τ := by
  intro τ hτ
  obtain ⟨K, hK, hfar⟩ := hfar
  obtain ⟨X, hX⟩ := eventually_atTop.mp hfar
  let η := min 1 (τ / (3 + K))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hητ : (3 + K) * η ≤ τ := by
    have he : η ≤ τ / (3 + K) := min_le_right _ _
    simpa only [mul_comm] using (le_div_iff₀ (by positivity : 0 < 3 + K)).mp he
  obtain ⟨A, hA⟩ := htight η hη
  have hn := hnear (max A 1) (by positivity) η hη
  have hsc : ∀ᶠ n : ℕ in atTop, (max A 1) * c n ≤ d n / 2 := by
    have hlim : Tendsto (fun n => max A 1 * (c n / d n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hcd.const_mul (max A 1)
    have hlim' := hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hlim', hd.eventually_gt_atTop 0] with n hn hd'
    exact (div_le_iff₀ hd').mp (by simpa only [mul_div_assoc] using hn) |>.trans_eq (by ring)
  filter_upwards [hsc, hA, hn, hd.eventually_ge_atTop (max 1 X), hc,
    htail.eventually_le_const hη, hwin, hsmall η hη, eventually_gt_atTop (0 : ℕ)] with
    n hsc hA hn hXn hcn htail hwin hsm hnpos
  intro x hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  let t := max A 1 * c (m + 1)
  have hx0 : 0 ≤ x := (zero_le_one.trans ((le_max_left _ _).trans hXn)).trans hx
  have hbt : δ * x + t ≤ x := by
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_right hδ2 hx0]
  have htn : (Measure.pi fun _ : Fin m => ρ).real {r | t < |∑ i, r i|} ≤ η := by
    refine (measureReal_mono fun r hr => ?_).trans hA
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hcn.le) hr
  have hmax : (m : ℝ) * ρ.real (Set.Ioi (δ * x)) ≤ η := by
    refine (mul_le_mul (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      (measureReal_mono (Set.Ioi_subset_Ioi (mul_le_mul_of_nonneg_left hx hδ.le)))
      measureReal_nonneg (by positivity)).trans htail
  exact (window_sum_bounds ρ x (δ * x) t η K hbt hη.le hη1 hK.le
    (fun y hy => hn x y hx hy) (hX x (((le_max_right _ _).trans hXn).trans hx))
    htn hmax (hwin x hx) (hsm x hx)).trans hητ

private theorem relative_small_max_of_power (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) {q δ δ₀ : ℝ} (hδ : δ ≤ δ₀)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      (Measure.pi fun _ : Fin n => ρ).real
        {z | (∑ i, z i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, z i ≤ δ₀ * x} ≤ x ^ (-q))
    (hpower : ∀ B : ℝ, ∀ᶠ x : ℝ in atTop,
      B ≤ x ^ q * ρ.real (Set.Ioc x (x + 1))) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      (Measure.pi fun _ : Fin n => ρ).real
        {z | (∑ i, z i) ∈ Set.Ioc x (x + 1) ∧ ∀ i, z i ≤ δ * x} ≤
          τ * ((n : ℝ) * ρ.real (Set.Ioc x (x + 1))) := by
  intro τ hτ
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (hpower τ⁻¹)
  filter_upwards [hsmall, hd.eventually_ge_atTop (max 1 Y), eventually_gt_atTop (0 : ℕ)]
    with n hs hlarge hn x hx
  have hx0 : 0 < x := zero_lt_one.trans_le (((le_max_left _ _).trans hlarge).trans hx)
  have hpow : x ^ (-q) ≤ τ * ρ.real (Set.Ioc x (x + 1)) := by
    rw [Real.rpow_neg hx0.le, inv_eq_one_div]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hx0 q)).mpr
    have hy := hY x (((le_max_right _ _).trans hlarge).trans hx)
    have he := mul_le_mul_of_nonneg_left hy hτ.le
    rw [mul_inv_cancel₀ hτ.ne', ← mul_assoc, mul_comm τ, mul_assoc] at he
    simpa only [mul_comm (x ^ q)] using he
  refine (measureReal_mono (fun z hz => ?_)).trans ((hs x hx).trans (hpow.trans ?_))
  · exact ⟨hz.1, fun i => (hz.2 i).trans (mul_le_mul_of_nonneg_right hδ hx0.le)⟩
  · exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast Nat.succ_le_of_lt hn)) hτ.le

private theorem window_tv_from_estimates (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    {d c : ℕ → ℝ} (hc : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (hdc : Tendsto (fun n : ℕ => d n / c n) atTop atTop)
    (h26 : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |(Measure.pi fun _ : Fin n => ρ).real {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)} /
        ((n : ℝ) * ρ.real (Set.Ioc x (x + 1))) - 1| ≤ τ)
    (hnear : ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
      d n ≤ x → |y| ≤ A * c n →
      |ρ.real (Set.Ioc (x - y) (x - y + 1)) / ρ.real (Set.Ioc x (x + 1)) - 1| ≤ τ)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => ρ).real {r | A * c n < |∑ i, r i|} ≤ τ)
    (hmax : ∀ A > 0,
      Tendsto (fun n : ℕ => (n : ℝ) * ρ.real (Set.Ioi (d n - A * c n))) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      tvDist ((ProbabilityTheory.cond (Measure.pi fun _ : Fin n => ρ)
          {r | (∑ i, r i) ∈ Set.Ioc x (x + 1)}).map (ArmendarizLoulakis.alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => ρ) ≤ τ := by
  have h32 : ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ,
      d n ≤ x → |y| ≤ A * c n →
      1 - ρ.real (Set.Ioc (x - y) (x - y + 1)) / ρ.real (Set.Ioc x (x + 1)) ≤ τ := by
    intro A hA τ hτ
    filter_upwards [hnear A hA τ hτ] with n hn x y hx hy
    linarith [(abs_le.mp (hn x y hx hy)).1]
  intro τ hτ
  filter_upwards [ArmendarizLoulakis.al_criterion ρ d d c hc hdc h26 h32 htight hmax τ hτ]
    with n hn x hx
  exact hn x (by simpa only [max_self] using hx)

end

end BGW.Probability.OneLargeJump
