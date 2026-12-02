/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRecurrence

/-!
# Post-cap crossings from a small state

A crossing from a small state to a large state has small probability when the absorption
moment has a uniform upper bound and the lifetime tail from the large state has a uniform
positive lower bound.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Analysis.RegularVariation AbsorbedConvergenceAux

local notation "ChainFiltration" => Filtration.piLE (X := fun _ : ℕ => ℕ)

private theorem measureReal_restart_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {σ : (ℕ → ℕ) → WithTop ℕ} (hσ : IsStoppingTime ChainFiltration σ)
    (i : ℕ) {S : Set ℕ} {B : Set (ℕ → ℕ)} (hB : MeasurableSet B)
    {b : ℝ} (hb : 0 ≤ b) (htail : ∀ j ∈ S, (canonicalChainMeasure P j).real B ≤ b) :
    (canonicalChainMeasure P i).real {x | ∃ k : ℕ, σ x = k ∧ x k ∈ S ∧
      (fun l => x (k + l)) ∈ B} ≤ b := by
  classical
  let μ := canonicalChainMeasure P i
  let A (v : ℕ × ℕ) : Set (ℕ → ℕ) := if v.2 ∈ S then {x | σ x = v.1 ∧ x v.1 = v.2} else ∅
  let R (v : ℕ × ℕ) := A v ∩ (fun (x : ℕ → ℕ) l => x (v.1 + l)) ⁻¹' B
  have hA (v : ℕ × ℕ) : MeasurableSet[ChainFiltration v.1] (A v) := by
    dsimp [A]
    split_ifs
    · exact (hσ.measurableSet_eq v.1).inter
        ((stronglyAdapted_chain v.1).measurable (measurableSet_singleton v.2))
    · exact @MeasurableSet.empty _ (ChainFiltration v.1)
  have hmem {v : ℕ × ℕ} {x : ℕ → ℕ} (hx : x ∈ A v) :
      σ x = v.1 ∧ x v.1 = v.2 :=
    ((mem_ite_empty_right (v.2 ∈ S) _ x).mp hx).2
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro v w hvw
    apply disjoint_left.mpr
    intro x hxv hxw
    have he := WithTop.coe_injective ((hmem hxv).1.symm.trans (hmem hxw).1)
    exact hvw (Prod.ext he ((hmem hxv).2.symm.trans ((congrArg x he).trans (hmem hxw).2)))
  have hsub : {x | ∃ k : ℕ, σ x = k ∧ x k ∈ S ∧ (fun l => x (k + l)) ∈ B} ⊆ ⋃ v, R v := by
    rintro x ⟨k, hk, hS, hR⟩
    refine mem_iUnion.mpr ⟨(k, x k), ?_, hR⟩
    exact (mem_ite_empty_right (x k ∈ S) _ x).mpr ⟨hS, hk, rfl⟩
  have hbound (v : ℕ × ℕ) : μ (R v) ≤ μ (A v) * ENNReal.ofReal b := by
    change μ (A v ∩ _) ≤ _
    rw [canonicalChain_shift_inter i v.1 v.2 (hA v) (fun _ hx => (hmem hx).2) hB]
    by_cases hv : v.2 ∈ S
    · apply mul_le_mul_right
      have ht := ENNReal.ofReal_le_ofReal (htail v.2 hv)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
    · rw [show A v = ∅ from ite_eq_right hv, measure_empty, zero_mul, zero_mul]
  have hμ : μ (⋃ v, R v) ≤ ENNReal.ofReal b := calc
    _ ≤ ∑' v, μ (R v) := measure_iUnion_le _
    _ ≤ ∑' v, μ (A v) * ENNReal.ofReal b := ENNReal.tsum_le_tsum hbound
    _ = μ (⋃ v, A v) * ENNReal.ofReal b := by
      rw [ENNReal.tsum_mul_right, measure_iUnion hdisj (fun v => Filtration.le _ _ _ (hA v))]
    _ ≤ ENNReal.ofReal b := by
      simpa only [one_mul] using
        mul_le_mul_left (prob_le_one (μ := μ) (s := ⋃ v, A v)) (ENNReal.ofReal b)
  exact (measureReal_mono (μ := μ) hsub).trans (by
    simpa only [measureReal_def, ENNReal.toReal_ofReal hb] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ)

private theorem eventually_highBeforeLow_small {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {β C₂ γ δ : ℝ} (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ x, chainAbsorption M x ^ β ∂canonicalChainMeasure P i) ≤
        ENNReal.ofReal (C₂ * a i ^ β))
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hδ : 0 < δ) (hδγ : δ < γ)
    {t d : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hsurv : ∀ᶠ j in atTop, d ≤ (canonicalChainMeasure P j).real
      {x | ENNReal.ofReal (t * a j / 2) < chainAbsorption M x})
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ j, M < j → (j : ℝ) ≤ η * n →
      (canonicalChainMeasure P j).real {x | highBeforeLow chainCoord M (chainHighLevel ε n) x}
        ≤ b := by
  obtain ⟨D, hD, htail⟩ :=
    smallStart_absorptionTime_tail_bound (P := P) hβ hC₂ hmoment hrv hmono hpos hδ hδγ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsurv
  let e := β * (γ - δ)
  have he : 0 < e := mul_pos hβ (sub_pos.mpr hδγ)
  have hlim : Tendsto (fun θ : ℝ => D * t ^ (-β) * θ ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.const_mul
      (D * t ^ (-β))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow he.ne', mul_zero] using h
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := ((hlim.eventually_lt_const (mul_pos hb hd)).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨θ * ε, mul_pos hθ₀ hε, ?_⟩
  have hlevel (n : ℕ) : ε * n ≤ (chainHighLevel ε n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (ε * n)))
  have hN : Tendsto (chainHighLevel ε) atTop atTop := tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono hlevel (tendsto_natCast_atTop_atTop.const_mul_atTop hε))
  filter_upwards [hN.eventually_ge_atTop N₀] with n hn j hj hsmall
  let N := chainHighLevel ε n
  have hNpos : 1 ≤ N := le_max_left _ _
  have hs : (j : ℝ) ≤ θ * N := by
    have h := mul_le_mul_of_nonneg_left (hlevel n) hθ₀.le
    nlinarith
  let R := ENNReal.ofReal (t * a N / 2)
  have htail' := htail t θ N j ht hθ₀ hθ₁.le hNpos hj hs
  have hbound := measure_high_mul_le_absorption_tail (P := P) j M N R (ENNReal.ofReal d) (by
    intro l hl
    have hl' := hN₀ l (hn.trans hl)
    have hsub := measureReal_mono (μ := canonicalChainMeasure P l)
      (s₁ := {x | ENNReal.ofReal (t * a l / 2) < chainAbsorption M x})
      (s₂ := {x | R < chainAbsorption M x}) (fun x hx =>
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmono hl) ht.le) (by norm_num))).trans_lt hx)
    have hh := ENNReal.ofReal_le_ofReal (hl'.trans hsub)
    rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh)
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd.le] at hh
  change (canonicalChainMeasure P j).real
    {x | highBeforeLow chainCoord M N x} * d ≤ _ at hh
  exact le_of_lt ((mul_lt_mul_iff_of_pos_right hd).mp ((hh.trans htail').trans_lt hθ))

end BGW.Probability.TimeChange.Lamperti
