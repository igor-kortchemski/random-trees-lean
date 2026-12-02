/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Ordinary-to-shifted normalizer ratio in the bulk regime

The ordinary cell normalizer is the one-tree case of the forest count identity, and the shifted
normalizer is a finite sum over the white root degree. After multiplying both by `m²`, the
scalar local limits apply factor by factor; the shifted sum converges by dominated convergence
under the exponential envelope and the uniform black local bound. The Gaussian constants cancel
and the size-biased mean `1 + γ / (1 - γ)` leaves the ratio `γ`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem sum_Icc_one_eq_sum_range (G : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 n, G a = ∑ k ∈ Finset.range n, G (k + 1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' G 0 n 1]
  congr 1

private theorem ratio_alg_num (x N n0 n1 : ℝ) :
    (x * x) * (x * x) * (1 / N * n0 * n1) = (N / (x * x))⁻¹ * (x * n0) * (x * n1) := by
  rw [inv_div]
  ring

private theorem ratio_alg_den (x A wk k1 n1 n0 : ℝ) :
    (x * x) * (x * x) * (wk * (k1 / A) * n1 * n0) =
      (x * n1) * (A / (x * x))⁻¹ * (wk * k1 * (x * n0)) := by
  rw [inv_div]
  ring

/-- A term of the shifted sum, rescaled by one square-root factor and truncated at the white
total. -/
private noncomputable def shiftedTerm (w : ℕ → VertexType → ℕ → ℝ≥0) (m K : ℕ → ℕ)
    (j k : ℕ) : ℝ :=
  if k < K j + 1 then
    (w j .even k : ℝ) * ((k : ℝ) + 1) *
      (Real.sqrt (m j) * BGW.Probability.WeightedBridge.normalizer (w j .even)
        (m j - K j - 1) (K j + 1 - (k + 1)))
  else 0

private theorem tsum_shiftedTerm (w : ℕ → VertexType → ℕ → ℝ≥0) (m K : ℕ → ℕ) (j : ℕ) :
    ∑' k, shiftedTerm w m K j k = ∑ k ∈ Finset.range (K j + 1),
      (w j .even k : ℝ) * ((k : ℝ) + 1) * (Real.sqrt (m j) *
        BGW.Probability.WeightedBridge.normalizer (w j .even)
          (m j - K j - 1) (K j + 1 - (k + 1))) := by
  rw [tsum_eq_sum (s := Finset.range (K j + 1)) (fun k hk => by
    rw [shiftedTerm, ite_eq_right (by simpa using hk)])]
  exact Finset.sum_congr rfl fun k hk => by
    rw [shiftedTerm, ite_eq_left (Finset.mem_range.mp hk)]

private theorem tendsto_tsum_shiftedTerm (w : ℕ → VertexType → ℕ → ℝ≥0) (wlim : ℕ → ℝ≥0)
    (m K : ℕ → ℕ) (hKtop : Tendsto K atTop atTop)
    (hw : ∀ k, Tendsto (fun j => w j .even k) atTop (𝓝 (wlim k))) (Lb : ℝ)
    (hB : ∀ t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
      BGW.Probability.WeightedBridge.normalizer (w j .even)
        (m j - K j - 1) (K j + 1 - t)) atTop (𝓝 Lb))
    (Mloc Menv r : ℝ) (hMenv : 0 < Menv) (hr : 0 < r)
    (hloc : ∀ᶠ j in atTop, ∀ k : ℕ, Real.sqrt (m j) *
      BGW.Probability.WeightedBridge.normalizer (w j .even) (m j - K j - 1) k ≤ Mloc)
    (henv : ∀ᶠ j in atTop, ∀ k : ℕ, (w j .even k : ℝ) ≤ Menv * Real.exp (-r * k)) :
    Tendsto (fun j => ∑' k, shiftedTerm w m K j k) atTop
      (𝓝 (∑' k : ℕ, (wlim k : ℝ) * ((k : ℝ) + 1) * Lb)) := by
  have hsum : Summable fun k : ℕ =>
      Menv * max Mloc 0 * (((k : ℝ) + 1) * Real.exp (-r * k)) := by
    refine Summable.mul_left _ ?_
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 1 hr).add
      (Real.summable_pow_mul_exp_neg_nat_mul 0 hr)).congr fun k => ?_
    simp only [pow_one, pow_zero, one_mul]
    ring
  refine tendsto_tsum_of_dominated_convergence hsum (fun k => ?_) ?_
  · have hlim := ((NNReal.tendsto_coe.mpr (hw k)).mul
      (tendsto_const_nhds (x := (k : ℝ) + 1))).mul (hB (k + 1))
    refine hlim.congr' ?_
    filter_upwards [hKtop.eventually_ge_atTop k] with j hj
    rw [shiftedTerm, ite_eq_left (by omega)]
  · filter_upwards [henv, hloc] with j hje hjl
    intro k
    unfold shiftedTerm
    split_ifs with hk
    · rw [Real.norm_of_nonneg (by positivity)]
      calc (w j .even k : ℝ) * ((k : ℝ) + 1) * (Real.sqrt (m j) *
            BGW.Probability.WeightedBridge.normalizer (w j .even)
              (m j - K j - 1) (K j + 1 - (k + 1)))
          ≤ (Menv * Real.exp (-r * k)) * ((k : ℝ) + 1) * max Mloc 0 := by
            gcongr
            · exact hje k
            · exact (hjl _).trans (le_max_left _ _)
        _ = Menv * max Mloc 0 * (((k : ℝ) + 1) * Real.exp (-r * k)) := by ring
    · rw [norm_zero]
      positivity

/-- The two scalar LLTs for fixed offsets, the uniform black local bound, and the exponential
envelope for the black atoms are all four premises of the normalizer ratio used in the bulk
tightness proof. The common Gaussian constants cancel, and the envelope supplies summable
domination in the shifted sum. Here `hprob` is an `ENNReal` tsum, while `hmean` is a real tsum. -/
theorem countNormalizer_div_shifted_tendsto
    (w : ℕ → VertexType → ℕ → ℝ≥0) (wlim : ℕ → ℝ≥0)
    (m K : ℕ → ℕ) (γ : ℝ)
    (hm : Tendsto m atTop atTop) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hratio : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ))
    (hw : ∀ k, Tendsto (fun j => w j .even k) atTop (𝓝 (wlim k)))
    (hprob : (∑' k : ℕ, (wlim k : ℝ≥0∞)) = 1)
    (hmean : (∑' k : ℕ, (k : ℝ) * wlim k) = γ / (1 - γ))
    (hLLT : ∃ Lblack Lwhite : ℝ, 0 < Lblack ∧ 0 < Lwhite ∧
      (∀ s t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
        BGW.Probability.WeightedBridge.normalizer (w j .even)
          (m j - K j - s) (K j + 1 - t)) atTop (𝓝 Lblack)) ∧
      (∀ s t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
        BGW.Probability.WeightedBridge.normalizer (w j .odd)
          (K j + 1 - s) (m j - K j - t)) atTop (𝓝 Lwhite)))
    (hlocal : ∃ M : ℝ, ∀ᶠ j in atTop, ∀ k : ℕ, Real.sqrt (m j) *
      BGW.Probability.WeightedBridge.normalizer (w j .even) (m j - K j - 1) k ≤ M)
    (henvelope : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ᶠ j in atTop, ∀ k : ℕ, (w j .even k : ℝ) ≤ M * Real.exp (-r * k))
    (a U V : ℕ) :
    Tendsto (fun j =>
      (countNormalizer (w j) .even (m j - K j - 1 - V) (K j + 1 - a - U) : ℝ) /
        rootCountNormalizer (Function.update (w j) .even (degreeShift (w j .even)))
          (w j) .even (m j - K j) (K j + 1)) atTop (𝓝 γ) := by
  obtain ⟨Lb, Lw, hLb, hLw, hB, hW⟩ := hLLT
  obtain ⟨Mloc, hloc⟩ := hlocal
  obtain ⟨Menv, r, hMenv, hr, henv⟩ := henvelope
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  -- asymptotics of the counts
  have hmR : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hm_pos : ∀ᶠ j in atTop, (0 : ℝ) < m j := hmR.eventually_gt_atTop 0
  have hcm : ∀ c : ℝ, Tendsto (fun j => c / (m j : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop hmR
  have hKc : ∀ c : ℕ, ∀ᶠ j in atTop, K j + c < m j := by
    intro c
    have h1 : Tendsto (fun j => ((K j : ℝ) + c) / m j) atTop (𝓝 γ) := by
      have := hratio.add (hcm (c : ℝ))
      rw [add_zero] at this
      exact this.congr' (Eventually.of_forall fun j => by simp only [add_div])
    filter_upwards [h1.eventually (gt_mem_nhds hγ1), hm_pos] with j hj hmj
    rw [div_lt_one hmj] at hj
    exact_mod_cast hj
  have hfrac : ∀ c : ℕ, Tendsto (fun j => ((m j - K j - c : ℕ) : ℝ) / m j) atTop
      (𝓝 (1 - γ)) := by
    intro c
    have h1 : Tendsto (fun j => 1 - (K j : ℝ) / m j - (c : ℝ) / m j) atTop (𝓝 (1 - γ)) := by
      have := (tendsto_const_nhds (x := (1 : ℝ)).sub hratio).sub (hcm (c : ℝ))
      rwa [sub_zero] at this
    refine h1.congr' ?_
    filter_upwards [hKc c, hm_pos] with j hj hmj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), sub_div, sub_div,
      div_self hmj.ne']
  have hfracA : Tendsto (fun j => ((K j + 1 : ℕ) : ℝ) / m j) atTop (𝓝 γ) := by
    have := hratio.add (hcm 1)
    rw [add_zero] at this
    exact this.congr' (Eventually.of_forall fun j => by push_cast; rw [add_div])
  have hKtop : Tendsto K atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hratio.pos_mul_atTop hγ0 hmR).congr' ?_
    filter_upwards [hm_pos] with j hmj
    exact div_mul_cancel₀ _ hmj.ne'
  -- the limiting mean of the size-biased black atoms
  have hsw : Summable fun k => (wlim k : ℝ) := by
    rw [NNReal.summable_coe]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hprob]; exact ENNReal.one_ne_top)
  have hsw1 : ∑' k, (wlim k : ℝ) = 1 := by
    have h1 : ((∑' k, wlim k : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [ENNReal.coe_tsum (NNReal.summable_coe.mp hsw)]
      exact hprob
    have h2 : (∑' k, wlim k : ℝ≥0) = 1 := by exact_mod_cast h1
    rw [← NNReal.coe_tsum, h2, NNReal.coe_one]
  have hkw : Summable fun k : ℕ => (k : ℝ) * wlim k := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at hmean
    have : 0 < γ / (1 - γ) := div_pos hγ0 h1g
    linarith
  have hSlim : ∑' k : ℕ, (wlim k : ℝ) * ((k : ℝ) + 1) * Lb = Lb * (1 - γ)⁻¹ := by
    have hfun : (fun k : ℕ => (wlim k : ℝ) * ((k : ℝ) + 1) * Lb) =
        fun k : ℕ => ((k : ℝ) * wlim k + wlim k) * Lb := by
      funext k
      ring
    rw [hfun, tsum_mul_right, hkw.tsum_add hsw, hmean, hsw1, div_add_one h1g.ne',
      show γ + (1 - γ) = 1 by ring, one_div, mul_comm]
  -- the rescaled numerator and denominator
  have hnum_eq : ∀ᶠ j in atTop,
      (m j : ℝ) * m j * (countNormalizer (w j) .even (m j - K j - 1 - V) (K j + 1 - a - U) : ℝ) =
        (((m j - K j - (1 + V) : ℕ) : ℝ) / m j)⁻¹ *
          (Real.sqrt (m j) * BGW.Probability.WeightedBridge.normalizer (w j .even)
            (m j - K j - (1 + V)) (K j + 1 - (a + U))) *
          (Real.sqrt (m j) * BGW.Probability.WeightedBridge.normalizer (w j .odd)
            (K j + 1 - (a + U)) (m j - K j - (2 + V))) := by
    filter_upwards [hKc (2 + V)] with j hj
    have hpos : 0 < m j - K j - 1 - V := by omega
    have e1 : m j - K j - 1 - V = m j - K j - (1 + V) := by omega
    have e2 : K j + 1 - a - U = K j + 1 - (a + U) := by omega
    have e3 : m j - K j - (1 + V) - 1 = m j - K j - (2 + V) := by omega
    rw [countNormalizer_even_eq _ _ _ hpos, e1, e2, e3]
    have hs : Real.sqrt (m j) * Real.sqrt (m j) = m j :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have key := ratio_alg_num (Real.sqrt (m j)) ((m j - K j - (1 + V) : ℕ) : ℝ)
      (BGW.Probability.WeightedBridge.normalizer (w j .even)
        (m j - K j - (1 + V)) (K j + 1 - (a + U)))
      (BGW.Probability.WeightedBridge.normalizer (w j .odd)
        (K j + 1 - (a + U)) (m j - K j - (2 + V)))
    rw [hs] at key
    exact key
  have hden_eq : ∀ᶠ j in atTop,
      (m j : ℝ) * m j * (rootCountNormalizer
        (Function.update (w j) .even (degreeShift (w j .even))) (w j) .even
          (m j - K j) (K j + 1) : ℝ) =
        (Real.sqrt (m j) * BGW.Probability.WeightedBridge.normalizer (w j .odd)
          (K j + 1) (m j - K j - 1)) * (((K j + 1 : ℕ) : ℝ) / m j)⁻¹ *
          ∑' k, shiftedTerm w m K j k := by
    filter_upwards [hKc 1] with j hj
    rw [shiftedRootCountNormalizer_eq (w j) (m j - K j) (K j + 1) (by omega),
      sum_Icc_one_eq_sum_range, Finset.mul_sum, tsum_shiftedTerm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [degreeShift_succ]
    have hs : Real.sqrt (m j) * Real.sqrt (m j) = m j :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    have key := ratio_alg_den (Real.sqrt (m j)) ((K j + 1 : ℕ) : ℝ) (w j .even k)
      ((k + 1 : ℕ) : ℝ)
      (BGW.Probability.WeightedBridge.normalizer (w j .odd) (K j + 1) (m j - K j - 1))
      (BGW.Probability.WeightedBridge.normalizer (w j .even)
        (m j - K j - 1) (K j + 1 - (k + 1)))
    rw [hs] at key
    push_cast at key ⊢
    exact key
  -- limits
  have hP := (((hfrac (1 + V)).inv₀ h1g.ne').mul (hB (1 + V) (a + U))).mul
    (hW (a + U) (2 + V))
  have hW1 : Tendsto (fun j => Real.sqrt (m j) *
      BGW.Probability.WeightedBridge.normalizer (w j .odd) (K j + 1) (m j - K j - 1))
      atTop (𝓝 Lw) := by
    simpa only [Nat.sub_zero] using hW 0 1
  have hS := tendsto_tsum_shiftedTerm w wlim m K hKtop hw Lb (fun t => hB 1 t) Mloc Menv r
    hMenv hr hloc henv
  rw [hSlim] at hS
  have hQ := (hW1.mul (hfracA.inv₀ hγ0.ne')).mul hS
  have hQne : Lw * γ⁻¹ * (Lb * (1 - γ)⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hLw.ne' (inv_ne_zero hγ0.ne'))
      (mul_ne_zero hLb.ne' (inv_ne_zero h1g.ne'))
  have hlim := hP.div hQ hQne
  have hval : (1 - γ)⁻¹ * Lb * Lw / (Lw * γ⁻¹ * (Lb * (1 - γ)⁻¹)) = γ := by
    rw [div_eq_iff hQne, show γ * (Lw * γ⁻¹ * (Lb * (1 - γ)⁻¹)) =
      (γ * γ⁻¹) * ((1 - γ)⁻¹ * Lb * Lw) by ring, mul_inv_cancel₀ hγ0.ne', one_mul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hnum_eq, hden_eq, hm_pos] with j h1 h2 hmj
  rw [Pi.div_apply, ← h1, ← h2, mul_div_mul_left _ _ (mul_pos hmj hmj).ne']

end BGW.Multitype.TwoType
