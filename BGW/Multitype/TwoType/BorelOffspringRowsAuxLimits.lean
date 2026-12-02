/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Private ratio and divergence lemmas for the [FerayKortchemski2018] scale limits.
-/

@[expose] public section

open Filter
open BGW
open scoped Topology NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

/-- The two colour-count ratios from the white proportion, excluding the vacuous
empty-index filter through the retained `[Nonempty ι]` premise. -/
@[nolint unusedArguments]
private theorem tendsto_countRatios {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (m K : ι → ℕ) (hKm : ∀ j, K j < m j)
    (hm : Tendsto m atTop atTop) {γ : ℝ}
    (hr : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ)) :
    Tendsto (fun j => (((m j - K j : ℕ) : ℝ) / m j)) atTop (𝓝 (1 - γ)) ∧
    Tendsto (fun j => (((K j + 1 : ℕ) : ℝ) / m j)) atTop (𝓝 γ) := by
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  refine ⟨(tendsto_const_nhds.sub hr).congr fun j => ?_, ?_⟩
  · have hm0 : (m j : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt (hKm j)).ne'
    rw [Nat.cast_sub (hKm j).le, sub_div, div_self hm0]
  · simp only [Nat.cast_succ, add_div]
    simpa using hr.add (tendsto_const_nhds.div_atTop hmR :
      Tendsto (fun j => (1 : ℝ) / m j) atTop (𝓝 0))


private theorem tendsto_count_of_ratio {Q m : ℕ → ℕ} {q : ℝ} (hq : 0 < q)
    (hm : Tendsto m atTop atTop)
    (hQ : Tendsto (fun j => (Q j : ℝ) / m j) atTop (𝓝 q)) : Tendsto Q atTop atTop := by
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hlow : ∀ᶠ j in atTop, q / 2 ≤ (Q j : ℝ) / m j :=
    hQ.eventually_const_le (by linarith)
  apply tendsto_atTop.2
  intro k
  have htop := hmR.const_mul_atTop (half_pos hq)
  filter_upwards [hlow, htop.eventually_ge_atTop (k : ℝ), hmR.eventually_gt_atTop 0]
    with j hj hj' hmj
  exact_mod_cast hj'.trans ((le_div_iff₀ hmj).mp hj)


private theorem eventually_K_lt (m K : ℕ → ℕ) {γ : ℝ}
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) (hγ1 : γ < 1) :
    ∀ᶠ n in atTop, K n < m n := by
  have hmR : Tendsto (fun n => (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  filter_upwards [hratio.eventually_lt_const hγ1, hmR.eventually_gt_atTop 0]
    with n hr hm0
  exact_mod_cast (div_lt_one hm0).mp hr


private theorem tendsto_parameter_aux {ι : Type*} [Nonempty ι] [SemilatticeSup ι]
    (m K : ι → ℕ) (hKm : ∀ j, K j < m j)
    (hm : Tendsto m atTop atTop) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ)) (c : VertexType) :
    Tendsto (fun j => match c with
      | .even => ((K j + 1 : ℕ) : ℝ≥0) / (m j - K j + (K j + 1) : ℕ)
      | .odd => ((m j - K j : ℕ) : ℝ≥0) / (m j - K j + (K j + 1) : ℕ)) atTop
      (𝓝 (match c with
        | .even => Real.toNNReal γ
        | .odd => Real.toNNReal (1 - γ))) := by
  obtain ⟨hN, hA⟩ := tendsto_countRatios m K hKm hm hr
  have hsum := hN.add hA
  rw [sub_add_cancel] at hsum
  have h (P : ι → ℕ) (x : ℝ)
      (hP : Tendsto (fun j => (P j : ℝ) / m j) atTop (𝓝 x)) :
      Tendsto (fun j => (P j : ℝ) / (((m j - K j : ℕ) : ℝ) + ((K j + 1 : ℕ) : ℝ)))
        atTop (𝓝 x) := by
    refine (by simpa only [div_one] using hP.div hsum one_ne_zero :
      Tendsto _ atTop (𝓝 x)).congr fun j => ?_
    simp only [Pi.div_apply]
    rw [← add_div, div_div_div_cancel_right₀ (by
      exact_mod_cast (Nat.zero_lt_of_lt (hKm j)).ne')]
  apply NNReal.tendsto_coe.mp
  cases c
  · simpa only [ Real.coe_toNNReal _ hγ0.le,
      NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add] using h _ _ hA
  · simpa only [ Real.coe_toNNReal _ (sub_nonneg.mpr hγ1.le),
      NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, Nat.cast_add] using h _ _ hN


end BGW.Multitype.TwoType.LongCycleFactorization
