/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompetingClocksAuxLaw
import BGW.Probability.ExponentialSums
import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction
import BGW.Probability.TimeChange.FosterLifetime
import all BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.JumpHold
import all BGW.Probability.JumpHoldAuxChain

/-!
# Lattice trajectories of the [BertoinKortchemski2016] minimal process

At positive lattice states the interpolation fraction vanishes. The canonical jump chain
therefore has the logarithmic trajectory law of the discrete chain.
-/

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange.LogJumpApproximationOrbit

private noncomputable def encode (n j : ℕ) : WithTop ℝ :=
  (Real.log j - Real.log n : ℝ)

private theorem jumpMeasure_encode (data : LogJumpGeneratorData) {n j : ℕ}
    (hn : 0 < n) (hj : 0 < j) :
    cemeteryJumpMeasure data n (encode n j) =
      ENNReal.ofReal (data.a j) • (data.P j).map (encode n) := by
  have hexp : (n : ℝ) * Real.exp (Real.log j - Real.log n) = j := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hj),
      Real.exp_log (by exact_mod_cast hn)]
    field_simp
  have hf : interpFloor n (Real.log j - Real.log n) = j := by
    simp [interpFloor, hexp]
  have hfrac := interpFraction_of_integer n _ ⟨j, hexp⟩
  have hF : Measurable (fun y : ℝ =>
      ((Real.log j - Real.log n + y : ℝ) : WithTop ℝ)) := by fun_prop
  have hG : Measurable (fun k : ℕ => Real.log k - Real.log j) :=
    measurable_of_countable _
  change (interpJumpMeasure data n (Real.log j - Real.log n)).map _ = _
  rw [interpJumpMeasure, hf, hfrac]
  simp only [sub_zero, one_mul, zero_mul, ENNReal.ofReal_zero, zero_smul, add_zero]
  rw [Measure.map_smul _ hF.aemeasurable, logRatioJumpLaw, ite_eq_right hj.ne',
    Measure.map_map hF hG]
  congr 2
  funext k
  change ((Real.log j - Real.log n + (Real.log k - Real.log j) : ℝ) : WithTop ℝ) =
    ((Real.log k - Real.log n : ℝ) : WithTop ℝ)
  congr 1
  ring

private theorem rate_encode (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    cemeteryRate data n (encode n j) = ENNReal.ofReal (data.a j) := by
  rw [cemeteryRate, jumpMeasure_encode data hn hj, Measure.smul_apply,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

private theorem ae_positive_chain (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) {i : ℕ} (hi : 0 < i) :
    ∀ᵐ z ∂canonicalChainMeasure data.P i, ∀ k, 0 < z k := by
  unfold canonicalChainMeasure
  apply BGW.Probability.JumpHold.ae_all_chainStates data.P i measurableSet_Ioi hi
  intro j hj
  apply mem_ae_iff.mpr
  change data.P j (Ioi 0)ᶜ = 0
  rw [show (Ioi (0 : ℕ))ᶜ = {0} by ext k; simp]
  exact hdata.2.1 j hj

set_option maxHeartbeats 800000 in
-- The history pair law elaborates dependent trajectory kernels and product maps.
private theorem map_chain (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) (hpos : ∀ j, 1 ≤ j → 0 < data.a j)
    {i : ℕ} (hi : 0 < i) (Q : MinimalCemeteryProcess data i 0) :
    (canonicalChainMeasure data.P i).map (fun z k => encode i (z k)) =
      canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (0 : ℝ) := by
  let μ := canonicalChainMeasure data.P i
  let Y (z : ℕ → ℕ) k := encode i (z k)
  let f := encode i
  have hf : Measurable f := measurable_of_countable _
  let _ := Q.jumpKernel_markov
  have hrow (j : ℕ) (hj : 0 < j) : (data.P j).map f = Q.jumpKernel (f j) := by
    rw [Q.jumpKernel_apply, rate_encode data hi hj, jumpMeasure_encode data hi hj]
    have hq0 := ENNReal.ofReal_ne_zero_iff.mpr (hpos j (by omega))
    rw [ite_eq_right hq0, smul_smul, ENNReal.inv_mul_cancel hq0 ENNReal.ofReal_ne_top, one_smul]
  change μ.map Y = _
  unfold canonicalCemeteryChainLaw
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    μ Y (Measurable.of_eval fun k => hf.comp (measurable_pi_apply k))
  · filter_upwards [ae_apply_zero_canonicalChainMeasure data.P i] with z hz
    simp [Y, hz, encode]
  · intro k
    let hist : (Finset.Iic k → ℕ) → Finset.Iic k → WithTop ℝ := fun u l => f (u l)
    let pair (z : ℕ → ℕ) := (frestrictLe k z, z (k + 1))
    let F (u : (Finset.Iic k → ℕ) × ℕ) := (hist u.1, f u.2)
    have hh : Measurable hist :=
      Measurable.of_eval fun l => hf.comp (measurable_pi_apply l)
    have hF : Measurable F := (hh.comp measurable_fst).prodMk (hf.comp measurable_snd)
    have hpair : Measurable pair := (measurable_frestrictLe k).prodMk (measurable_pi_apply _)
    let K := canonicalChainKernel data.P k
    let L := Q.jumpKernel.comap (fun u : Finset.Iic k → WithTop ℝ => u ⟨k, by simp⟩)
      (measurable_pi_apply _)
    have hraw : μ.map pair = μ.map (frestrictLe k) ⊗ₘ K := by
      change (canonicalChainMeasure data.P i).map (fun z => (frestrictLe k z, z (k + 1))) =
        (canonicalChainMeasure data.P i).map (frestrictLe k) ⊗ₘ canonicalChainKernel data.P k
      unfold canonicalChainMeasure
      exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℕ) (a := k) (μ₀ := Measure.dirac i)
        (κ := canonicalChainKernel data.P)).symm
    have hlast : ∀ᵐ u ∂μ.map (frestrictLe k), 0 < u ⟨k, by simp⟩ :=
      (ae_map_iff (measurable_frestrictLe k).aemeasurable
        ((measurable_pi_apply _) measurableSet_Ioi)).mpr
        ((ae_positive_chain data hdata hi).mono fun z hz => hz k)
    change μ.map (F ∘ pair) = μ.map (hist ∘ frestrictLe k) ⊗ₘ L
    rw [← Measure.map_map hF hpair, hraw, ← Measure.map_map hh (measurable_frestrictLe k)]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (κ := L) hs) hh]
    apply lintegral_congr_ae
    filter_upwards [hlast] with u hu
    have hs' : MeasurableSet (Prod.mk (hist u) ⁻¹' s) := measurable_prodMk_left hs
    change data.P (u ⟨k, by simp⟩) (f ⁻¹' (Prod.mk (hist u) ⁻¹' s)) =
      Q.jumpKernel (f (u ⟨k, by simp⟩)) (Prod.mk (hist u) ⁻¹' s)
    rw [← Measure.map_apply hf hs', hrow _ hu]

private theorem ae_finite_holding_sum (q : ℕ → ℝ) (hq : ∀ k, 0 < q k)
    (hs : Summable fun k => (q k)⁻¹) :
    ∀ᵐ h ∂iidUnitExponentialLaw,
      (∑' k, ENNReal.ofReal (h k) / ENNReal.ofReal (q k)) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmeas (k : ℕ) :
      Measurable (fun h : ℕ → ℝ => ENNReal.ofReal (h k) / ENNReal.ofReal (q k)) :=
    (measurable_pi_apply k).ennreal_ofReal.div_const _
  have hE : (∫⁻ t, ENNReal.ofReal t ∂expMeasure 1) ≤ ENNReal.ofReal 4 := by
    calc
      _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * t))
          ∂expMeasure 1 := by
        apply lintegral_mono
        intro t
        dsimp only
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * t)]
      _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop),
          BGW.Probability.lintegral_exp_mul_expMeasure one_pos
            (by norm_num : (1 / 2 : ℝ) < 1),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  apply (ae_lt_top (Measurable.tsum hmeas) ?_).mono fun _ h => h.ne
  rw [lintegral_tsum fun k => (hmeas k).aemeasurable]
  have hbound (k : ℕ) :
      (∫⁻ h : ℕ → ℝ, ENNReal.ofReal (h k) / ENNReal.ofReal (q k)
        ∂iidUnitExponentialLaw) ≤
        ENNReal.ofReal (4 * (q k)⁻¹) := by
    have hm : (iidUnitExponentialLaw.map (fun h => h k)) = expMeasure 1 :=
      Measure.infinitePi_map_eval _ _
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (by fun_prop), ← lintegral_map
      (by fun_prop : Measurable ENNReal.ofReal) (measurable_pi_apply k), hm,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_inv_of_pos (hq k)]
    gcongr
  exact ne_top_of_le_ne_top ((hs.mul_left 4).tsum_ofReal_ne_top)
    (ENNReal.tsum_le_tsum hbound)

private theorem nonsummable_of_avoidance (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) (hpos : ∀ j, 1 ≤ j → 0 < data.a j) (M i : ℕ)
    (Q : MinimalCemeteryProcess data i 0)
    (havoid : ∀ T : ℝ≥0, ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))),
      ∀ t, p.1 t ≠ ⊤) :
    ∀ᵐ z ∂canonicalChainMeasure data.P i,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M z = ⊤ →
      ¬ Summable (fun k => (data.a (z k))⁻¹) := by
  by_cases hi : 0 < i
  · let μ := canonicalChainMeasure data.P i
    let F (z : ℕ → ℕ) := fun k => encode i (z k)
    have hF : Measurable F :=
      Measurable.of_eval fun k => (measurable_of_countable (encode i)).comp (measurable_pi_apply k)
    let ν := iidUnitExponentialLaw
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let _ : IsProbabilityMeasure ν :=
      BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
    let G (w : (ℕ → ℕ) × (ℕ → ℝ)) := (F w.1, w.2)
    have hG : Measurable G := (hF.comp measurable_fst).prodMk measurable_snd
    let J (w : (ℕ → ℕ) × (ℕ → ℝ)) k :=
      cemeteryJumpTime (F w.1) (cemeteryRate data i) w.2 (k + 1)
    have hmap : (μ.prod ν).map G =
        (canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (0 : ℝ)).prod ν := by
      change (μ.prod ν).map (Prod.map F id) = _
      rw [← Measure.map_prod_map μ ν hF measurable_id,
        Measure.map_id, map_chain data hdata hpos hi Q]
    have hcross (b : ℕ) : ∀ᵐ w ∂μ.prod ν, ∃ k, (b : ℝ≥0∞) < J w k := by
      let T : ℝ≥0 := b
      let t : Icc (0 : ℝ) (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
      have ht := (havoid T).mono fun p hp => hp t
      rw [Q.law_eq T, ← hmap] at ht
      have heval := Q.path_eval T
      rw [← hmap] at heval
      have ht' := ae_of_ae_map hG.aemeasurable
        (ae_of_ae_map (Q.measurable_path T).aemeasurable ht)
      filter_upwards [ht', ae_of_ae_map hG.aemeasurable heval] with w hw he
      by_contra h
      apply hw
      rw [he t]
      have h' : ¬ ∃ k, ENNReal.ofReal (T : ℝ) < J w k := by simpa [T] using h
      exact dite_eq_right h'
    have hJ (k : ℕ) : Measurable (fun w => J w k) :=
      Finset.measurable_fun_sum _ fun l _ =>
        ((measurable_pi_apply l).comp measurable_snd).ennreal_ofReal.div
          ((LogJumpApproximation.measurable_cemeteryRate data i).comp
            ((measurable_pi_apply l).comp (hF.comp measurable_fst)))
    have hm : MeasurableSet {w | ∀ b : ℕ, ∃ k, (b : ℝ≥0∞) < J w k} := by
      rw [show {w | ∀ b : ℕ, ∃ k, (b : ℝ≥0∞) < J w k} =
        ⋂ b : ℕ, ⋃ k : ℕ, {w | (b : ℝ≥0∞) < J w k} by
          ext w
          simp]
      exact MeasurableSet.iInter fun b => MeasurableSet.iUnion fun k =>
        measurableSet_lt measurable_const (hJ k)
    have hcross' := (Measure.ae_prod_iff_ae_ae hm).mp (ae_all_iff.mpr hcross)
    filter_upwards [hcross', ae_positive_chain data hdata hi] with z hz hpositive
    intro _ hs
    have hfinite := ae_finite_holding_sum (fun k => data.a (z k))
      (fun k => hpos _ (hpositive k)) hs
    have hcontra : ∀ᵐ h ∂ν, False := by
      filter_upwards [hz, hfinite] with h hh hf
      obtain ⟨b, hb⟩ := ENNReal.exists_nat_gt hf
      obtain ⟨k, hk⟩ := hh b
      apply (not_lt_of_ge hb.le) (hk.trans_le ?_)
      change (∑ l ∈ Finset.range (k + 1),
        ENNReal.ofReal (h l) / cemeteryRate data i (encode i (z l))) ≤ _
      have hrate (l : ℕ) := rate_encode data hi (hpositive l)
      simp_rw [hrate]
      exact ENNReal.sum_le_tsum _
    obtain ⟨_, hfalse⟩ := hcontra.exists
    exact hfalse.elim
  · have hi₀ : i = 0 := by omega
    filter_upwards [ae_apply_zero_canonicalChainMeasure data.P i] with z hz ha
    exact False.elim (by simpa [hz, hi₀] using (extendedAbsorptionTime_eq_top_iff.mp ha) 0)

end BGW.Probability.TimeChange.LogJumpApproximationOrbit
