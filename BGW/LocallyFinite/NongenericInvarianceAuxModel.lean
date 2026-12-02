/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MaximumDeletion
public import BGW.Probability.OneLargeJump.LocalBigJump
public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Analysis.RegularVariation.Defs
import BGW.Analysis.RegularVariation.SlowVariation
import BGW.Skorokhod.MeasurableCylinders
import BGW.Skorokhod.ProductPaths
import BGW.Skorokhod.Postcomp

/-!
# Offspring-to-step adapter for non-generic invariance

The local regularly varying step model attached to a non-generic offspring law.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter
open scoped Topology BigOperators ENNReal
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)
open BGW.Probability.BridgeConvergence (driftPath)
open BGW.Skorokhod

noncomputable section

/-- **Assumption `(H_θ)`** ([Kortchemski2015NongenericTrees], non-generic subcritical
offspring law): `θ > 1`; the mean `m = ∫ k ∂μ` satisfies `0 < m < 1`; and
`μ{k} = L(k) / k ^ (1 + θ)` for every `k ≥ 1`, with `L` nonnegative on `[0,∞)`,
measurable, slowly varying and eventually positive.
Integrability is implied by `0 < m` (a non-integrable law has Bochner mean `0`). Theorems take
`[IsProbabilityMeasure μ]`. -/
structure IsNongenericLaw (μ : Measure ℕ) (θ : ℝ) (L : ℝ → ℝ) : Prop where
  /-- The index exceeds one. -/
  one_lt : 1 < θ
  /-- The slowly varying function is measurable. -/
  measurable : Measurable L
  /-- `L` is slowly varying at infinity. -/
  slowlyVarying : SlowlyVarying L
  /-- `L` is nonnegative on nonnegative arguments. -/
  nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ L x
  /-- `L` is positive for large arguments. -/
  eventually_pos : ∀ᶠ x : ℝ in atTop, 0 < L x
  /-- Exact atoms `μ{k} = L(k) / k ^ (1 + θ)` for `k ≥ 1`. -/
  atom : ∀ k : ℕ, 1 ≤ k → μ.real {k} = L k / (k : ℝ) ^ (1 + θ)
  /-- The mean is positive. -/
  mean_pos : 0 < ∫ k, (k : ℝ) ∂μ
  /-- The mean is less than one (subcriticality). -/
  mean_lt_one : ∫ k, (k : ℝ) ∂μ < 1

namespace IsNongenericLaw

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}

/-- Under `(H_θ)` the step law `k ↦ k - 1` is locally regularly varying of index `1 + θ`
(index shift `k ↦ k + 1` and uniform convergence of `L`). The slowly varying model is
existential since `L` is only eventually positive. -/
theorem exists_isLocalRegVaryStepLaw (h : IsNongenericLaw μ θ L) :
    ∃ L' : ℝ → ℝ, IsLocalRegVaryStepLaw (incrementLaw μ) θ L' := by
  let L' : ℝ → ℝ := fun x => if 0 < L x then L x else 1
  have hmeas : Measurable L' := by
    exact Measurable.ite (measurableSet_lt measurable_const h.measurable) h.measurable
      measurable_const
  have hpos (x : ℝ) : 0 < L' x := by
    dsimp [L']
    split_ifs with hx
    · exact hx
    · exact zero_lt_one
  have hslow : SlowlyVarying L' := by
    intro a ha
    apply (h.slowlyVarying a ha).congr'
    have haTop : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      tendsto_id.const_mul_atTop ha
    filter_upwards [h.eventually_pos, haTop.eventually h.eventually_pos] with x hx hax
    simp [L', hx, hax]
  have hskip : incrementLaw μ {z : ℤ | z < -1} = 0 := by
    rw [incrementLaw, Measure.map_apply (measurable_of_countable _)
      (MeasurableSet.of_discrete)]
    have hpre : (fun k : ℕ => (k : ℤ) - 1) ⁻¹' {z : ℤ | z < -1} = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hpre, measure_empty]
  have hatom (k : ℕ) :
      (incrementLaw μ).real {(k : ℤ)} =
        L ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ (1 + θ) := by
    change ((μ.map (fun n : ℕ => (n : ℤ) - 1)) {(k : ℤ)}).toReal = _
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun n : ℕ => (n : ℤ) - 1) ⁻¹' {(k : ℤ)} = {k + 1} := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      omega
    rw [hpre]
    change μ.real {k + 1} = _
    have ha := h.atom (k + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one] using ha
  have hLratio : Tendsto (fun k : ℕ => L ((k : ℝ) + 1) / L k) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨X, hX⟩ := SlowVariation.slow_uniform_convergence h.measurable
      (fun x hx => h.nonneg x hx.le) h.slowlyVarying
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num) hε
    obtain ⟨N, hN⟩ := exists_nat_ge (max X 1)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hkR : (N : ℝ) ≤ k := by exact_mod_cast hk
    have hkX : X ≤ (k : ℝ) := (le_max_left _ _).trans (hN.trans hkR)
    have hk1 : (1 : ℝ) ≤ k := (le_max_right _ _).trans (hN.trans hkR)
    have hk0 : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one hk1
    let r : ℝ := ((k : ℝ) + 1) / k
    have hr : r ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      constructor
      · dsimp [r]
        rw [le_div_iff₀ hk0]
        linarith
      · dsimp [r]
        rw [div_le_iff₀ hk0]
        linarith
    have hmul : r * (k : ℝ) = (k : ℝ) + 1 := by
      dsimp [r]
      field_simp
    simpa only [Real.dist_eq, hmul, sub_zero] using hX k hkX r hr
  have hpow : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ (1 + θ))
      atTop (𝓝 1) := by
    have hb : Tendsto (fun k : ℕ => (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_natCast_div_add_atTop (1 : ℝ)
    simpa using hb.rpow_const (x := (1 : ℝ)) (p := 1 + θ) (Or.inl one_ne_zero)
  refine ⟨L', h.one_lt, hskip, (fun x _ => hpos x), hmeas, hslow, ?_⟩
  have hnat : ∀ᶠ k : ℕ in atTop, 0 < L (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h.eventually_pos
  have hnat1 : ∀ᶠ k : ℕ in atTop, 0 < L ((k : ℝ) + 1) := by
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)).eventually
        h.eventually_pos
  have hlim : Tendsto (fun k : ℕ => L ((k : ℝ) + 1) / L k *
    ((k : ℝ) / ((k : ℝ) + 1)) ^ (1 + θ)) atTop (𝓝 1) := by
      simpa only [one_mul] using hLratio.mul hpow
  apply hlim.congr'
  filter_upwards [hnat, hnat1, eventually_ge_atTop 1] with k hk hk1 hkpos
  rw [hatom]
  have hL' : L' (k : ℝ) = L (k : ℝ) := ite_eq_left hk
  rw [hL']
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkp : (0 : ℝ) < (k : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hk0 _
  have hk1p : (0 : ℝ) < ((k : ℝ) + 1) ^ (1 + θ) :=
    Real.rpow_pos_of_pos (by positivity) _
  field_simp [hk.ne', hkp.ne', hk1p.ne']
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp


end IsNongenericLaw

end

end BGW.LocallyFinite
