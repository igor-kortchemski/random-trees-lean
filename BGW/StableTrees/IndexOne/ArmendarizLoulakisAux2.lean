/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Limit
public import BGW.Analysis.RegularVariation.SlowVariation

import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary convergence arguments for the index-one Cauchy adapters

Provides a common-probability-space version of Slutsky's theorem for deterministic affine
rescalings of random variables.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne.ArmendarizLoulakisAux2

open MeasureTheory Filter BGW.StableTrees.IndexOne
open BGW.Analysis.RegularVariation BGW.Analysis.RegularVariation.SlowVariation
noncomputable section
open scoped Topology

private theorem tendstoInMeasure_const_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {r : ℕ → ℝ} {u : ℝ}
    (hr : Tendsto r atTop (𝓝 u)) :
    TendstoInMeasure μ (fun n _ => r n) atTop (fun _ => u) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  apply tendsto_const_nhds.congr'
  have hnorm : Tendsto (fun n => ‖r n - u‖) atTop (𝓝 0) := by
    simpa using (hr.sub_const u).norm
  filter_upwards [hnorm.eventually (Iio_mem_nhds hε)] with n hn
  have he : {ω | ε ≤ ‖r n - u‖} = (∅ : Set Ω) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le.mpr hn
  rw [he]
  simp

/-- Deterministic affine rescalings by ratios tending to `0` and `-1` send distributional
convergence to convergence of every bounded continuous expectation at `-1`. -/
theorem tendsto_affine_of_distribution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (Z : ℝ → ℝ)
    (hX : ∀ n, AEMeasurable (X n) μ) (hZ : AEMeasurable Z stableLawOne)
    (hlim : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ ω, g (X n ω) ∂μ) atTop
        (𝓝 (∫ y, g (Z y) ∂(stableLawOne : Measure ℝ))))
    (r d : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 (-1)))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ ω, f (r n * X n ω + d n) ∂μ) atTop (𝓝 (f (-1))) := by
  have hdist : TendstoInDistribution X atTop Z (fun _ => μ) stableLawOne :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX hZ).2 hlim
  have hrM := tendstoInMeasure_const_of_tendsto μ hr
  have hdM := tendstoInMeasure_const_of_tendsto μ hd
  have hscaled := hdist.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ => p.2 * p.1) (by fun_prop) hrM (fun n => by fun_prop)
  have hshifted := hscaled.add_of_tendstoInMeasure_const hdM (fun n => by fun_prop)
  have hf := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n => by fun_prop) (by fun_prop)).1 hshifted f
  simpa using hf

private noncomputable def tightCutoff : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min 1 (max 0 (|x + 1| - 1))) (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _)

/-- Convergence in bounded-continuous expectation to the point mass at `-1` gives a uniform
eventually small normalized tail at the fixed threshold `3`. -/
theorem exists_normalized_tail_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (hlim : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ z, f (Y n z) ∂P) atTop (𝓝 (f (-1)))) :
    ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      P.real {z | A < |Y n z|} ≤ τ := by
  intro τ hτ
  have hg0 : Tendsto (fun n => ∫ z, tightCutoff (Y n z) ∂P) atTop (𝓝 0) := by
    simpa [tightCutoff] using hlim tightCutoff
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [hg0.eventually (Iio_mem_nhds hτ)] with n hn
  let E : Set Ω := {z | 3 < |Y n z|}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY n))
  have hgInt : Integrable (fun z => tightCutoff (Y n z)) P :=
    Integrable.of_bound (tightCutoff.continuous.measurable.comp (hY n)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _)
  have hpoint : ∀ z, E.indicator (fun _ => (1 : ℝ)) z ≤ tightCutoff (Y n z) := by
    intro z
    by_cases hz : z ∈ E
    · have hz' : 3 < |Y n z| := hz
      have htri : |Y n z| - |(-1 : ℝ)| ≤ |Y n z - (-1)| :=
        (abs_sub_abs_le_abs_sub _ _)
      have hm : 1 ≤ max 0 (|Y n z + 1| - 1) := by
        apply le_max_of_le_right
        norm_num at htri
        linarith
      rw [Set.indicator_of_mem hz]
      simp [tightCutoff, min_eq_left hm]
    · rw [Set.indicator_of_notMem hz]
      exact le_min zero_le_one (le_max_left _ _)
  calc
    P.real E = ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂P :=
      (integral_indicator_one hE).symm
    _ ≤ ∫ z, tightCutoff (Y n z) ∂P := by
      apply integral_mono_of_nonneg _ hgInt (Eventually.of_forall hpoint)
      exact Eventually.of_forall fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    _ ≤ τ := hn.le

/-- The real absolute-value tails of a fixed probability law tend to zero. -/
theorem tendsto_measureReal_norm_gt (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (fun R : ℝ => ρ.real {x | R < |x|}) atTop (𝓝 0) := by
  have h := tendsto_measure_norm_gt_of_isTightMeasureSet
    (S := ({ρ} : Set (Measure ℝ))) isTightMeasureSet_singleton
  have h' : Tendsto (fun R : ℝ => ρ {x | R < ‖x‖}) atTop (𝓝 0) := by
    simpa using h
  change Tendsto (fun R : ℝ => (ρ {x | R < ‖x‖}).toReal) atTop (𝓝 0)
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h'

private theorem near_one_ratio_cube (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      |(1 + δ) ^ 2 / (1 - δ) ^ 3 - 1| < τ ∧
      |(1 - δ) ^ 2 / (1 + δ) ^ 3 - 1| < τ := by
  let Q : ℝ → ℝ := fun x => (1 + x) ^ 2 / (1 - x) ^ 3
  let q : ℝ → ℝ := fun x => (1 - x) ^ 2 / (1 + x) ^ 3
  have hQ : Tendsto Q (𝓝 0) (𝓝 1) := by
    simpa [Q] using (show ContinuousAt (fun x : ℝ => (1 + x) ^ 2 / (1 - x) ^ 3) 0 by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num).tendsto
  have hq : Tendsto q (𝓝 0) (𝓝 1) := by
    simpa [q] using (show ContinuousAt (fun x : ℝ => (1 - x) ^ 2 / (1 + x) ^ 3) 0 by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num).tendsto
  have hhalf : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 / 2 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hgood : ∀ᶠ x in 𝓝[>] 0,
      |Q x - 1| < τ ∧ |q x - 1| < τ ∧ x < 1 / 2 := by
    have hQ0 : Tendsto (fun x => |Q x - 1|) (𝓝 0) (𝓝 0) := by
      simpa using (hQ.sub_const 1).abs
    have hq0 : Tendsto (fun x => |q x - 1|) (𝓝 0) (𝓝 0) := by
      simpa using (hq.sub_const 1).abs
    filter_upwards [hQ0.eventually (Iio_mem_nhds hτ) |>.filter_mono nhdsWithin_le_nhds,
      hq0.eventually (Iio_mem_nhds hτ) |>.filter_mono nhdsWithin_le_nhds,
      hhalf] with x hQx hqx hx
    exact ⟨hQx, hqx, hx⟩
  obtain ⟨δ, hgoodδ, hδ⟩ := (hgood.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, hgoodδ.2.2, hgoodδ.1, hgoodδ.2.1⟩


private theorem mass_ratio_identity (U V A B M K : ℝ)
    (hV : V ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) (hK : K ≠ 0) :
    (U * (A / M ^ 2)) / (V * (B / K ^ 2)) =
      (U / V) * (A / B) * (K / M) ^ 2 := by
  field_simp [hV, hB, hM, hK]


private theorem ratio_product_bounds {δ A B K M : ℝ} (hδ : 0 < δ) (hδhalf : δ < 1 / 2)
    (hAupper : A ≤ (1 + δ) / (1 - δ)) (hAlower : (1 - δ) / (1 + δ) ≤ A)
    (hBupper : B ≤ 1 + δ) (hBlower : 1 - δ < B)
    (hCupper : K / M ≤ 1 / (1 - δ)) (hClower : 1 / (1 + δ) ≤ K / M)
    (hA0 : 0 < A) (hB0 : 0 < B) (hK0 : 0 < K) (hM0 : 0 < M) :
    (1 - δ) ^ 2 / (1 + δ) ^ 3 ≤ A * B * (K / M) ^ 2 ∧
      A * B * (K / M) ^ 2 ≤ (1 + δ) ^ 2 / (1 - δ) ^ 3 := by
  have hCpos : 0 < K / M := div_pos hK0 hM0
  have hCsqUpper : (K / M) ^ 2 ≤ (1 / (1 - δ)) ^ 2 := by
    have hh := mul_le_mul hCupper hCupper hCpos.le
      (div_nonneg (by linarith : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ 1 - δ))
    nlinarith
  have hCsqLower : (1 / (1 + δ)) ^ 2 ≤ (K / M) ^ 2 := by
    have hh := mul_le_mul hClower hClower
      (div_nonneg (by linarith : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ 1 + δ)) hCpos.le
    nlinarith
  have hQpos : 0 < (1 + δ) / (1 - δ) := div_pos (by linarith) (by linarith)
  have hAB := mul_le_mul hAupper hBupper hB0.le hQpos.le
  have hABC := mul_le_mul hAB hCsqUpper (sq_nonneg _)
    (mul_nonneg hQpos.le (by linarith : (0 : ℝ) ≤ 1 + δ))
  have hAB' := mul_le_mul hAlower hBlower.le (by linarith : (0 : ℝ) ≤ 1 - δ) hA0.le
  have hABC' := mul_le_mul hAB' hCsqLower (sq_nonneg _)
    (mul_nonneg hA0.le hB0.le)
  constructor
  · calc
      (1 - δ) ^ 2 / (1 + δ) ^ 3 =
          ((1 - δ) / (1 + δ)) * (1 - δ) * (1 / (1 + δ)) ^ 2 := by
        field_simp [(by linarith : (1 + δ : ℝ) ≠ 0)]
      _ ≤ A * B * (K / M) ^ 2 := hABC'
  · calc
      A * B * (K / M) ^ 2 ≤
          ((1 + δ) / (1 - δ)) * (1 + δ) * (1 / (1 - δ)) ^ 2 := hABC
      _ = (1 + δ) ^ 2 / (1 - δ) ^ 3 := by
        field_simp [(by linarith : (1 - δ : ℝ) ≠ 0)]

private theorem local_mass_ratio_bound {ν : Measure ℤ}
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) (τ : ℝ) (hτ : 0 < τ) :
    ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ m k : ℕ, N ≤ m → N ≤ k → (m : ℝ) / k ∈ Set.Icc (1 - δ) (1 + δ) →
        |ν.real {z : ℤ | z = (m : ℤ)} / ν.real {z : ℤ | z = (k : ℤ)} - 1| < τ := by
  obtain ⟨δ, hδ, hδhalf, hQgood, hqgood⟩ := near_one_ratio_cube τ hτ
  let p : ℕ → ℝ := fun n => ν.real {z : ℤ | z = (n : ℤ)}
  let u : ℕ → ℝ := fun n => p n / (L n / (n : ℝ) ^ 2)
  have hu0 : Tendsto (fun n => |u n - 1|) atTop (𝓝 0) := by
    simpa [u, p] using (hlocal.sub_const 1).abs
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu0.eventually (Iio_mem_nhds hδ))
  obtain ⟨X, hX⟩ := slow_uniform_convergence hLmeas (fun x hx => (hpos x hx).le) hLsv
    (a := 1 - δ) (b := 1 + δ) (by linarith) (by linarith) hδ
  let N := max N₀ ⌈X⌉₊
  refine ⟨N, δ, hδ, hδhalf, ?_⟩
  intro m k hm hk hr
  have hmN : N₀ ≤ m := (le_max_left _ _).trans hm
  have hkN : N₀ ≤ k := (le_max_left _ _).trans hk
  have hmpos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    have hr0 := hN₀ m hmN
    norm_num [hm0, u, p] at hr0
    linarith
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos h
    have hr0 := hN₀ k hkN
    norm_num [hk0, u, p] at hr0
    linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hmL : 0 < L m := hpos _ hmR
  have hkL : 0 < L k := hpos _ hkR
  have hum := hN₀ m hmN
  have huk := hN₀ k hkN
  change |u m - 1| < δ at hum
  change |u k - 1| < δ at huk
  have hu_m : 1 - δ < u m ∧ u m < 1 + δ := by
    have hh := abs_lt.mp hum
    constructor <;> linarith
  have hu_k : 1 - δ < u k ∧ u k < 1 + δ := by
    have hh := abs_lt.mp huk
    constructor <;> linarith
  have hukpos : 0 < u k := by linarith
  have humpos : 0 < u m := by linarith
  have hkX : X ≤ (k : ℝ) := by
    exact (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right N₀ ⌈X⌉₊).trans hk)
  have hB0 := hX k hkX ((m : ℝ) / k) hr
  have hscale : ((m : ℝ) / k) * k = m := by field_simp [hkR.ne']
  rw [hscale] at hB0
  have hB : 1 - δ < L m / L k ∧ L m / L k < 1 + δ := by
    have hh := abs_lt.mp hB0
    constructor <;> linarith
  have hAupper : u m / u k ≤ (1 + δ) / (1 - δ) := by
    apply (div_le_iff₀ hukpos).2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 - δ)]
    nlinarith [mul_le_mul_of_nonneg_left hu_k.1.le (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_le_mul_of_nonneg_right hu_m.2.le (by linarith : (0 : ℝ) ≤ 1 - δ)]
  have hAlower : (1 - δ) / (1 + δ) ≤ u m / u k := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ) hukpos]
    nlinarith [mul_le_mul_of_nonneg_left hu_m.1.le (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_le_mul_of_nonneg_right hu_k.2.le (by linarith : (0 : ℝ) ≤ 1 - δ)]
  have hr_lower : (1 - δ) * k ≤ m := (le_div_iff₀ hkR).1 hr.1
  have hr_upper : m ≤ (1 + δ) * k := (div_le_iff₀ hkR).1 hr.2
  have hCupper : (k : ℝ) / m ≤ 1 / (1 - δ) := by
    apply (div_le_div_iff₀ hmR (by linarith : (0 : ℝ) < 1 - δ)).2
    nlinarith
  have hClower : 1 / (1 + δ) ≤ (k : ℝ) / m := by
    apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 + δ) hmR).2
    nlinarith
  have hprod := ratio_product_bounds hδ hδhalf hAupper hAlower hB.2.le hB.1
    hCupper hClower (div_pos humpos hukpos) (div_pos hmL hkL) hkR hmR
  have hprodLower := hprod.1
  have hprodUpper := hprod.2
  have hp (j : ℕ) (hj : 0 < j) : p j = u j * (L j / (j : ℝ) ^ 2) := by
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hLj : 0 < L j := hpos _ hjR
    dsimp [u]
    field_simp [hLj.ne', (sq_pos_of_pos hjR).ne']
  have hpM : 0 < p m := by
    rw [hp m hmpos]
    exact mul_pos humpos (div_pos hmL (sq_pos_of_pos hmR))
  have hpK : 0 < p k := by
    rw [hp k hkpos]
    exact mul_pos hukpos (div_pos hkL (sq_pos_of_pos hkR))
  have heq : p m / p k = (u m / u k) * (L m / L k) * ((k : ℝ) / m) ^ 2 := by
    rw [hp m hmpos, hp k hkpos]
    exact mass_ratio_identity _ _ _ _ _ _ hukpos.ne' hkL.ne' hmR.ne' hkR.ne'
  rw [show ν.real {z : ℤ | z = (m : ℤ)} = p m from rfl,
    show ν.real {z : ℤ | z = (k : ℤ)} = p k from rfl, heq]
  have hQg := abs_lt.mp hQgood
  have hqg := abs_lt.mp hqgood
  rw [abs_lt]
  constructor <;> linarith


/-- The local-mass and uniform slow-variation hypotheses give the one-sided uniform window-ratio
estimate `h32` of the Armendáriz–Loulakis criterion for a translated integer law at a scale
negligible compared with `n`. -/
theorem cauchyAL_h32_of_local {ν : Measure ℤ}
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {c : ℕ → ℝ} (hcpos : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (hcdiv : Tendsto (fun n : ℕ => c n / (n : ℝ)) atTop (𝓝 0)) (γ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, ε * (n : ℝ) ≤ x →
        |y| ≤ A * c n →
          1 - (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc (x - y) (x - y + 1)) /
            (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) ≤ τ := by
  intro ε hε A hA τ hτ
  obtain ⟨N, δ, hδ, hδhalf, hbound⟩ := local_mass_ratio_bound hpos hLmeas hLsv hlocal τ hτ
  have hscale : Tendsto (fun n : ℕ => A * c n / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_div_assoc] using hcdiv.const_mul A
  have htopε : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hε
  have htopδ : Tendsto (fun n : ℕ => (δ * ε) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)
  have hsmallε := hscale.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  have hsmallδ := hscale.eventually
    (Iio_mem_nhds (show (0 : ℝ) < (δ * ε) / 8 by positivity))
  filter_upwards [hcpos, hsmallε, hsmallδ, htopε.eventually_ge_atTop (4 * |γ|),
    htopε.eventually_ge_atTop (4 * N), htopδ.eventually_ge_atTop 8,
    eventually_gt_atTop 0] with n hc hsε hsδ hγ hN h8 hn
  intro x y hx hy
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsε' : A * c n < (ε / 4) * n := (div_lt_iff₀ hnR).1 hsε
  have hsδ' : A * c n < ((δ * ε) / 8) * n := (div_lt_iff₀ hnR).1 hsδ
  have hγ' : |γ| ≤ ε * (n : ℝ) / 4 := by linarith
  have hg : -ε * (n : ℝ) / 4 ≤ γ ∧ γ ≤ ε * (n : ℝ) / 4 := by
    have hh := abs_le.mp hγ'
    constructor <;> linarith
  have hN' : (4 : ℝ) * N ≤ ε * (n : ℝ) := hN
  have ht0 : 0 < x - γ := by
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε hnR
    linarith
  have hs0 : 0 < x - y - γ := by
    have hy' := abs_le.mp hy
    have hεn : 0 < ε * (n : ℝ) := mul_pos hε hnR
    linarith
  have htN : (N : ℝ) ≤ x - γ := by linarith
  have hsN : (N : ℝ) ≤ x - y - γ := by
    have hy' := abs_le.mp hy
    linarith
  let k := ⌊x - γ⌋₊ + 1
  let m := ⌊x - y - γ⌋₊ + 1
  have hfk : ⌊x - γ⌋₊ ≤ k := by dsimp [k]; omega
  have hfm : ⌊x - y - γ⌋₊ ≤ m := by dsimp [m]; omega
  have hkN : N ≤ k := (Nat.le_floor htN).trans hfk
  have hmN : N ≤ m := (Nat.le_floor hsN).trans hfm
  have hkR : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_pos ⌊x - γ⌋₊)
  have hk_low : x - γ < (k : ℝ) := by
    dsimp [k]
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x - γ)
  have hk_up : (k : ℝ) ≤ x - γ + 1 := by
    have hh := Nat.floor_le ht0.le
    dsimp [k]
    push_cast
    linarith
  have hm_low : x - y - γ < (m : ℝ) := by
    dsimp [m]
    simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x - y - γ)
  have hm_up : (m : ℝ) ≤ x - y - γ + 1 := by
    have hh := Nat.floor_le hs0.le
    dsimp [m]
    push_cast
    linarith
  have hdiff : |(m : ℝ) - (k : ℝ)| ≤ |y| + 2 := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le y, le_abs_self y]
  have hkbig : ε * (n : ℝ) / 2 < (k : ℝ) := by
    linarith
  have htwo : (2 : ℝ) ≤ ((δ * ε) / 4) * n := by
    have hh := (div_le_div_of_nonneg_right h8 (by norm_num : (0 : ℝ) ≤ 4))
    convert hh using 1 <;> ring
  have hy2 : |y| + 2 < δ * (k : ℝ) := by
    have hy' := abs_le.mp hy
    nlinarith
  have hrnear : |(m : ℝ) / k - 1| < δ := by
    rw [show (m : ℝ) / k - 1 = ((m : ℝ) - k) / k by field_simp [hkR.ne']]
    rw [abs_div, abs_of_pos hkR, div_lt_iff₀ hkR]
    exact hdiff.trans_lt hy2
  have hrmem : (m : ℝ) / k ∈ Set.Icc (1 - δ) (1 + δ) := by
    have hh := abs_lt.mp hrnear
    exact Set.mem_Icc.mpr ⟨by linarith, by linarith⟩
  have hmratio := hbound m k hmN hkN hrmem
  have hwin (t : ℝ) (ht : 0 ≤ t) :
      (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc (t + γ) (t + γ + 1)) =
        ν.real {z : ℤ | z = ((⌊t⌋₊ + 1 : ℕ) : ℤ)} := by
    change ((ν.map _) _).toReal = (ν _).toReal
    rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioc]
    have hset : (fun z : ℤ => (z : ℝ) + γ) ⁻¹' Set.Ioc (t + γ) (t + γ + 1) =
        {z : ℤ | z = ((⌊t⌋₊ + 1 : ℕ) : ℤ)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_ofPred_eq]
      change t + γ < (z : ℝ) + γ ∧ (z : ℝ) + γ ≤ t + γ + 1 ↔
        z = ((⌊t⌋₊ + 1 : ℕ) : ℤ)
      constructor
      · rintro ⟨hzl, hzu⟩
        have hzfi : ⌊t⌋ < z := Int.floor_lt.2 (by linarith [hzl])
        have hzNat : ((⌊t⌋₊ : ℕ) : ℤ) < z := by
          rwa [Int.natCast_floor_eq_floor ht]
        have hzle : z ≤ ⌊t⌋ + 1 := by
          have hh : z ≤ ⌊t + 1⌋ := Int.le_floor.2 (by linarith [hzu])
          rwa [Int.floor_add_one] at hh
        have hfloorint : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor ht
        omega
      · intro hz
        subst z
        constructor
        · have hh := Nat.lt_floor_add_one t
          push_cast at hh ⊢
          linarith
        · have hh := Nat.floor_le ht
          push_cast
          linarith
    exact congrArg (fun s : Set ℤ => (ν s).toReal) hset
  have hb : (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc x (x + 1)) =
      ν.real {z : ℤ | z = (k : ℤ)} := by
    have hh := hwin (x - γ) ht0.le
    simpa only [sub_add_cancel] using hh
  have hm : (ν.map (fun z : ℤ => (z : ℝ) + γ)).real (Set.Ioc (x - y) (x - y + 1)) =
      ν.real {z : ℤ | z = (m : ℤ)} := by
    have hh := hwin (x - y - γ) hs0.le
    simpa only [sub_add_cancel] using hh
  rw [hb, hm]
  have hh := abs_lt.mp hmratio
  linarith

end

end BGW.StableTrees.IndexOne.ArmendarizLoulakisAux2
