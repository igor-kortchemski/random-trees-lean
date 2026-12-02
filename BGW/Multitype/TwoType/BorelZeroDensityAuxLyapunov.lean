/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.TriangularDonsker
import all BGW.ContinuumTrees.BridgeConvergence.TriangularCLTAux
import all BGW.Multitype.TwoType.BorelZeroDensityAuxBlack
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Step paths with varying row lengths and an aggregate Lyapunov condition. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal
open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem zeroDensity_complex_power_limit {L : ℕ → ℕ} {u : ℕ → ℂ} {c : ℂ}
    (hL : Tendsto L atTop atTop) (hu : Tendsto (fun n => (L n : ℂ) * u n) atTop (𝓝 c)) :
    Tendsto (fun n => (1 + u n) ^ L n) atTop (𝓝 (Complex.exp c)) := by
  classical
  apply Filter.tendsto_of_subseq_tendsto
  intro j hj
  obtain ⟨i, hi, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hL.comp hj)
  let s := L ∘ j ∘ i
  let v := Function.extend s (u ∘ j ∘ i) (fun n => c / (n : ℂ))
  have hv : Tendsto (fun (n : ℕ) => (n : ℂ) * v n) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    refine zeroDensity_extend_eventually hmono _ _ (fun n w => dist ((n : ℂ) * w) c < ε)
      (Metric.tendsto_nhds.mp (hu.comp (hj.comp hi.tendsto_atTop)) ε hε) ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [mul_div_cancel₀ _ (by exact_mod_cast hn : (n : ℂ) ≠ 0), dist_self]
    exact hε
  refine ⟨i, ((Complex.tendsto_one_add_pow_exp_of_tendsto hv).comp
    hmono.tendsto_atTop).congr fun n => ?_⟩
  change (1 + v (s n)) ^ s n = _
  rw [show v (s n) = u (j (i n)) from hmono.injective.extend_apply _ _ _]
  rfl

private noncomputable def zeroDensity_sqrtNorm (n : ℕ) : ℝ :=
  Real.sqrt (n : ℝ) / Real.sqrt 2

private theorem zeroDensity_lyapunov_block (ρ : ℕ → ProbabilityMeasure ℝ) (L k : ℕ → ℕ)
    (hL : Tendsto L atTop atTop)
    (h3 : ∀ n, MemLp id 3 (ρ n : Measure ℝ))
    (hmean : ∀ n, ∫ x, x ∂(ρ n : Measure ℝ) = 0)
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 1))
    (hLyap : Tendsto (fun n => (∫ x, |x| ^ 3 ∂(ρ n : Measure ℝ)) / Real.sqrt (L n))
      atTop (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 c)) :
    Tendsto (fun n => (sumLaw (ρ n) (k n)).map (fun x => x / zeroDensity_sqrtNorm (L n)))
      atTop (𝓝 (stableLawAt 2 c)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  let v n := u / zeroDensity_sqrtNorm (L n)
  let C n := charFun (ρ n : Measure ℝ) (v n) - 1
  let S n := ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)
  have hCL : Tendsto (fun n => (L n : ℂ) * C n) atTop (𝓝 (-(u : ℂ) ^ 2)) := by
    have hS : Tendsto (fun n => (S n : ℂ) * (-(u : ℂ) ^ 2)) atTop
        (𝓝 (-(u : ℂ) ^ 2)) := by
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).comp hvar).mul_const (-(u : ℂ) ^ 2)
    have hErr : Tendsto (fun n => (L n : ℂ) * C n - (S n : ℂ) * (-(u : ℂ) ^ 2))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound := hLyap.const_mul (4 * |u * Real.sqrt 2| ^ 3)
      rw [mul_zero] at hbound
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
      filter_upwards [hL.eventually_gt_atTop 0] with n hn
      have hLn : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hn
      have hs : 0 < Real.sqrt (L n : ℝ) := Real.sqrt_pos.mpr hLn
      have hs2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
      have hvr : v n = u * Real.sqrt 2 / Real.sqrt (L n) := by
        dsimp [v, zeroDensity_sqrtNorm]
        field_simp
      have hv2 : (L n : ℝ) * v n ^ 2 = 2 * u ^ 2 := by
        rw [hvr, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt hLn.le]
        field_simp
      have hv2c : (L n : ℂ) * (v n : ℂ) ^ 2 = 2 * (u : ℂ) ^ 2 := by exact_mod_cast hv2
      have heq : (L n : ℂ) * C n - (S n : ℂ) * (-(u : ℂ) ^ 2) =
          (L n : ℂ) * (charFun (ρ n : Measure ℝ) (v n) -
            (1 - (S n : ℂ) * (v n : ℂ) ^ 2 / 2)) := by
        dsimp [C]
        have hz : (L n : ℂ) * ((S n : ℂ) * (v n : ℂ) ^ 2 / 2) =
            (S n : ℂ) * (u : ℂ) ^ 2 := by
          rw [show (L n : ℂ) * ((S n : ℂ) * (v n : ℂ) ^ 2 / 2) =
            ((S n : ℂ) / 2) * ((L n : ℂ) * (v n : ℂ) ^ 2) by ring, hv2c]
          ring
        simp only [mul_sub, hz]
        ring
      rw [heq, norm_mul, Complex.norm_natCast]
      calc
        _ ≤ (L n : ℝ) * (4 * |v n| ^ 3 * ∫ x, |x| ^ 3 ∂(ρ n : Measure ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_charFun_sub_secondTaylor_le (h3 n) (hmean n) _)
            hLn.le
        _ = _ := by
          rw [hvr, abs_div, abs_of_pos hs, div_pow,
            show Real.sqrt (L n : ℝ) ^ 3 = (L n : ℝ) * Real.sqrt (L n : ℝ) by
              rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Real.sq_sqrt hLn.le]]
          field_simp
    simpa only [sub_add_cancel, zero_add] using hErr.add hS
  have hkC : Tendsto (fun n => (k n : ℂ) / (L n : ℂ)) atTop (𝓝 (c : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto c).comp hk
  have hC : Tendsto (fun n => (k n : ℂ) * C n) atTop (𝓝 (-(c : ℂ) * (u : ℂ) ^ 2)) := by
    have h := hkC.mul hCL
    rw [mul_neg, ← neg_mul] at h
    apply h.congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    field_simp [show (L n : ℂ) ≠ 0 by exact_mod_cast hn.ne']
  have hktop : Tendsto k atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    apply ((tendsto_natCast_atTop_atTop.comp hL).atTop_mul_pos hc hk).congr'
    filter_upwards [hL.eventually_gt_atTop 0] with n hn
    change (L n : ℝ) * ((k n : ℝ) / L n) = (k n : ℝ)
    exact mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have hlim : charFun (stableLawAt 2 c : Measure ℝ) u = Complex.exp (-(c : ℂ) * u ^ 2) := by
    rw [stableLawAt_two_eq hc, charFun_gaussianReal]
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ hc.le]
    push_cast
    ring
  rw [hlim]
  apply (zeroDensity_complex_power_limit hktop hC).congr
  intro n
  rw [ProbabilityMeasure.toMeasure_map, charFun_map_div, charFun_sumLaw]
  dsimp [C, v]
  rw [show 1 + (charFun (ρ n : Measure ℝ) (u / zeroDensity_sqrtNorm (L n)) - 1) =
    charFun (ρ n : Measure ℝ) (u / zeroDensity_sqrtNorm (L n)) by ring]

private theorem zeroDensity_lyapunov_paths (ρ : ℕ → ProbabilityMeasure ℝ) (L : ℕ → ℕ)
    (hL : Tendsto L atTop atTop) (h2 : TriangularSecondMomentBound ρ 1)
    (h3 : ∀ n, MemLp id 3 (ρ n : Measure ℝ))
    (hvar : Tendsto (fun n => ∫ x, x ^ 2 ∂(ρ n : Measure ℝ)) atTop (𝓝 1))
    (hLyap : Tendsto (fun n => (∫ x, |x| ^ 3 ∂(ρ n : Measure ℝ)) / Real.sqrt (L n))
      atTop (𝓝 0)) :
    Tendsto (fun n => stepPathLaw (ρ n) 1 zeroDensity_sqrtNorm (L n)) atTop
      (𝓝 (wienerD (NNReal.sqrt 2) 1)) := by
  classical
  let Q n := stepPathLaw (ρ n) 1 zeroDensity_sqrtNorm (L n)
  have hinc {k : ℕ} (t : Fin (k + 1) → Icc (0 : ℝ) 1) (ht : StrictMono t) :
      Tendsto (fun n => (Q n).map (incrementsMap t)) atTop
        (𝓝 (incrementVectorLaw 2 (fun i => (t i : ℝ)))) := by
    let k' n (i : Fin k) := ⌊(L n : ℝ) * (t i.succ : ℝ)⌋₊ -
      ⌊(L n : ℝ) * (t i.castSucc : ℝ)⌋₊
    let P n (i : Fin k) := (sumLaw (ρ n) (k' n i)).map
      (fun x => x / zeroDensity_sqrtNorm (L n))
    have hP : Tendsto P atTop (𝓝 (fun i : Fin k =>
        stableLawAt 2 ((t i.succ : ℝ) - (t i.castSucc : ℝ)))) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hlt : (t i.castSucc : ℝ) < (t i.succ : ℝ) := ht Fin.castSucc_lt_succ
      exact zeroDensity_lyapunov_block ρ L (fun n => k' n i) hL h3 (fun n => (h2 n).2.1)
        hvar hLyap (sub_pos.mpr hlt)
        ((tendsto_floor_sub_div (t i.castSucc).2.1 hlt.le).comp hL)
    apply (ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp hP).congr
    intro n
    apply Subtype.ext
    exact (map_stepPathLaw_incrementsMap _ _ _ _ _ ht.monotone).symm
  rw [← stableProcessLaw_two zero_lt_one]
  apply Filter.tendsto_of_subseq_tendsto
  intro q hq
  obtain ⟨r, hr, hmono⟩ := strictMono_subseq_of_tendsto_atTop (hL.comp hq)
  let j := q ∘ r
  let s := L ∘ j
  have hs : StrictMono s := hmono
  let row := Function.extend s (ρ ∘ j) (ρ ∘ j ∘ (fun _ => 0))
  have hrow n : row (s n) = ρ (j n) := hs.injective.extend_apply _ _ _
  have hrow2 : TriangularSecondMomentBound row 1 := by
    intro n
    by_cases h : ∃ m, s m = n
    · obtain ⟨m, rfl⟩ := h
      rw [hrow]
      exact h2 _
    · rw [show row n = ρ (j 0) from Function.extend_apply' _ _ _ h]
      exact h2 _
  let F (n : ℕ) := stepPathLaw (row n) 1 zeroDensity_sqrtNorm n
  have htight : IsTightMeasureSet (Set.range fun n => (F n : Measure (D 1 ℝ))) := by
    have h := isTightMeasureSet_triangularStepPathLaw zero_le_one
      (by positivity : 0 < (Real.sqrt 2)⁻¹) hrow2
    have hnorm : zeroDensity_sqrtNorm =
        fun (n : ℕ) => (Real.sqrt 2)⁻¹ * Real.sqrt (n : ℝ) := by
      funext n
      simp only [zeroDensity_sqrtNorm, div_eq_mul_inv, mul_comm]
    simpa only [F, hnorm] using h
  have hcompact : IsCompact (closure (Set.range F)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext x
    simp
  obtain ⟨P, _, g, hg, hlim⟩ := hcompact.tendsto_subseq
    (x := F ∘ s) (fun n => subset_closure (Set.mem_range_self (s n)))
  have hlim' : Tendsto (fun n => Q (j (g n))) atTop (𝓝 P) := by
    apply hlim.congr
    intro n
    change stepPathLaw (row (s (g n))) 1 zeroDensity_sqrtNorm (s (g n)) = _
    rw [hrow]
    rfl
  have hstable : IsStableLevyLaw 2 1 P := by
    refine ⟨fun _ => ae_start_of_tendsto (ρ := row) (q := s ∘ g) hlim, ?_⟩
    intro k t ht _
    exact congrArg ProbabilityMeasure.toMeasure
      (map_increments_of_tendsto' (fun v hv => hinc v hv)
        (hq.comp (hr.comp hg).tendsto_atTop) hlim' t ht)
  exact ⟨r ∘ g, ((eq_stableProcessLaw_iff (by norm_num) zero_lt_one).mpr hstable) ▸ hlim'⟩

end BGW.Multitype.TwoType.LongCycleFactorization
