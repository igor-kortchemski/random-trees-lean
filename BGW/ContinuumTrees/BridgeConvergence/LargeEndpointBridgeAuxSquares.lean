/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
import all BGW.Probability.BridgeConvergence.TiltedA2
import BGW.Probability.BridgeConvergence.TiltedA2Aux
import BGW.Probability.BridgeConvergence.LargeEndpointLLT
import all BGW.Probability.BridgeConvergence.LargeEndpointLLTAuxFourier
import Mathlib.Probability.Moments.Variance

/-!
# Squared increments of large-endpoint bridges

Chebyshev bounds for two independent blocks transfer through the residual endpoint
densities for the two projections of the conditioned product.
The file also exports the general block-event transfer for a weighted bridge.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Asymptotics Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Analysis.Complex

private noncomputable abbrev largeProduct (ν : PMF ℕ) (k : ℕ) : Measure (Fin k → ℕ) :=
  Measure.pi fun _ : Fin k => ν.toMeasure

private noncomputable def largeBlockSum {k : ℕ} (f : ℕ → ℝ) (u : Fin k → ℕ) : ℝ :=
  ∑ i, f (u i)

private def largeBlockEndpoint {k : ℕ} (u : Fin k → ℕ) : ℤ :=
  ∑ i, (u i : ℤ)

private theorem largeBlockSum_tail (ν : PMF ℕ) (f : ℕ → ℝ)
    (hf : MemLp f 2 ν.toMeasure) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    largeProduct ν k {u | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ≤
      ENNReal.ofReal ((k : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  have hcoord (i : Fin k) :
      MemLp (fun u : Fin k → ℕ => f (u i)) 2 (largeProduct ν k) :=
    hf.comp_measurePreserving (measurePreserving_eval _ i)
  have hs : MemLp (largeBlockSum (k := k) f) 2 (largeProduct ν k) :=
    memLp_finsetSum _ (fun _ _ => hcoord _)
  have hmean : (∫ u, largeBlockSum f u ∂largeProduct ν k) =
      k * (∫ j, f j ∂ν.toMeasure) := by
    unfold largeBlockSum
    rw [integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    have hi (i : Fin k) : (∫ u, f (u i) ∂largeProduct ν k) = ∫ j, f j ∂ν.toMeasure :=
      calc
        _ = ∫ j, f j ∂((largeProduct ν k).map (fun u => u i)) :=
          (integral_map (measurable_of_countable (fun u : Fin k → ℕ => u i)).aemeasurable
            (measurable_of_countable f).aestronglyMeasurable).symm
        _ = _ := by rw [(measurePreserving_eval (fun _ : Fin k => ν.toMeasure) i).map_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hv : variance (largeBlockSum (k := k) f) (largeProduct ν k) ≤
      k * (∫ j, (f j) ^ 2 ∂ν.toMeasure) := by
    rw [show largeBlockSum (k := k) f = ∑ i : Fin k, fun u : Fin k → ℕ => f (u i) by
      funext u
      simp [largeBlockSum, Finset.sum_apply]]
    rw [variance_sum_pi (X := fun _ : Fin k => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (variance_le_expectation_sq hf.aestronglyMeasurable) (Nat.cast_nonneg _)
  have hC := meas_ge_le_variance_div_sq hs hε
  rw [hmean] at hC
  have hsub : {u : Fin k → ℕ | ε < |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} ⊆
      {u : Fin k → ℕ | ε ≤ |largeBlockSum f u - k * (∫ j, f j ∂ν.toMeasure)|} :=
    by
      intro u hu
      change ε < _ at hu
      change ε ≤ _
      exact hu.le
  exact (measure_mono hsub).trans
    (hC.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg _))))

private theorem largeBlockSum_append {k r n : ℕ} (hkr : k + r = n)
    (f : ℕ → ℝ) (p : Fin n → ℕ) :
    largeBlockSum f p =
      largeBlockSum f (a2SplitLeft hkr p) + largeBlockSum f (a2SplitRight hkr p) := by
  unfold largeBlockSum
  calc
    _ = ∑ i : Fin (k + r), f (p (Fin.cast hkr i)) :=
      Fintype.sum_equiv (finCongr hkr.symm) _ _ (by intro i; simp)
    _ = _ := by rw [Fin.sum_univ_add]; rfl

private theorem largeBlockEndpoint_split {k r n : ℕ} (hkr : k + r = n)
    (p : Fin n → ℕ) :
    largeBlockEndpoint p =
      largeBlockEndpoint (a2SplitLeft hkr p) + largeBlockEndpoint (a2SplitRight hkr p) := by
  have hs := sum_a2SplitJoin hkr (a2SplitLeft hkr p) (a2SplitRight hkr p)
  rw [a2SplitJoin_split] at hs
  unfold largeBlockEndpoint
  exact_mod_cast hs

private theorem largeProduct_endpoint (ν : PMF ℕ) (n : ℕ) (z : ℤ) :
    (largeProduct ν n) {p | largeBlockEndpoint p = z} = sumMeasureZ ν n {z} := by
  rw [sumMeasureZ_eq_map_sum, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton z)]
  rfl

private def largeTotalEvent {k r : ℕ} (z : ℤ) : Set ((Fin k → ℕ) × (Fin r → ℕ)) :=
  {p | largeBlockEndpoint p.1 + largeBlockEndpoint p.2 = z}

private theorem largeTotalEvent_preimage {k r n : ℕ} (hkr : k + r = n) (z : ℤ) :
    a2SplitEquiv hkr ⁻¹' (largeTotalEvent (k := k) (r := r) z) =
      {p | largeBlockEndpoint p = z} := by
  ext p
  change largeBlockEndpoint (a2SplitLeft hkr p) + largeBlockEndpoint (a2SplitRight hkr p) = z
    ↔ largeBlockEndpoint p = z
  rw [← largeBlockEndpoint_split]

private theorem largeTotalEvent_mass {k r n : ℕ} (hkr : k + r = n) (ν : PMF ℕ) (z : ℤ) :
    ((largeProduct ν k).prod (largeProduct ν r)) (largeTotalEvent z) = sumMeasureZ ν n {z} := by
  rw [← map_a2SplitEquiv hkr ν, Measure.map_apply (a2SplitEquiv hkr).measurable
    (Set.to_countable _).measurableSet, largeTotalEvent_preimage, largeProduct_endpoint]

private theorem large_conditioned_block_le {k r n : ℕ} (hkr : k + r = n)
    (ν : PMF ℕ) (m : ℕ) (hpos : sumMeasureZ ν n {(m : ℤ)} ≠ 0)
    {C : ℝ} (hC : ∀ z : ℤ,
      (sumMeasureZ ν r {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    (A : Set (Fin k → ℕ)) :
    ((largeProduct ν k).prod (largeProduct ν r))[|largeTotalEvent (m : ℤ)]
      (Prod.fst ⁻¹' A) ≤ ENNReal.ofReal C * largeProduct ν k A := by
  let P := largeProduct ν k
  let Q := largeProduct ν r
  have h0 : (P.prod Q) (largeTotalEvent (m : ℤ)) ≠ 0 := by
    change ((largeProduct ν k).prod (largeProduct ν r)) (largeTotalEvent (m : ℤ)) ≠ 0
    rwa [largeTotalEvent_mass hkr]
  have haux := map_conditioned_sum_withDensity_aux P Q id largeBlockEndpoint
    largeBlockEndpoint measurable_id (measurable_of_countable _) (measurable_of_countable _)
    (m := (m : ℤ)) h0
  have hmT : (Measure.map (fun z : (Fin k → ℕ) × (Fin r → ℕ) =>
      largeBlockEndpoint z.1 + largeBlockEndpoint z.2) (P.prod Q)) {(m : ℤ)} =
        sumMeasureZ ν n {(m : ℤ)} := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    exact largeTotalEvent_mass hkr ν _
  have hmQ : Measure.map (largeBlockEndpoint (k := r)) Q = sumMeasureZ ν r :=
    (sumMeasureZ_eq_map_sum ν r).symm
  simp only [id_eq, Measure.map_id, hmQ, hmT] at haux
  have hdom :
      P.withDensity (fun x => ENNReal.ofReal
        ((sumMeasureZ ν r {(m : ℤ) - largeBlockEndpoint x}).toReal /
          (sumMeasureZ ν n {(m : ℤ)}).toReal)) ≤ P.withDensity (fun _ => ENNReal.ofReal C) :=
    withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hC _))
  rw [withDensity_const, ← haux, Measure.le_iff] at hdom
  have hA := (Set.to_countable A).measurableSet
  have hdomA := hdom A hA
  rw [Measure.map_apply measurable_fst hA, Measure.smul_apply, smul_eq_mul] at hdomA
  exact hdomA

private theorem large_bridge_increment_law (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal))
    (n m : ℕ) (hm : 0 < WeightedBridge.normalizer (stepWeights μ) n m) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    ((WeightedBridge.law (stepWeights μ) n m hm).toMeasure.map
      (fun p : WeightedBridge.Bridge n m => p.val)) =
      (largeProduct (tiltedStepLaw μ θ hθ) n)[|{p | largeBlockEndpoint p = (m : ℤ)}] := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  change Measure.map (fun p : WeightedBridge.Bridge n m => p.val)
    (WeightedBridge.law (stepWeights μ) n m hm).toMeasure = _
  have hmap := PMF.toMeasure_map (fun p : WeightedBridge.Bridge n m => p.val)
    (WeightedBridge.law (stepWeights μ) n m hm) measurable_from_top
  refine hmap.trans ?_
  rw [WeightedBridge.map_val_law_toMeasure_eq_conditionedIidMeasure_tilt (stepWeights μ)
    (by simp) (Real.exp_pos θ)
    (exponentialWeights_totalMass_ne_zero μ θ hθ)
    (exponentialWeights_totalMass_ne_top μ θ hθ) n m hm]
  change (largeProduct (tiltedStepLaw μ θ hθ) n)[|WeightedBridge.sumEvent n m] = _
  congr 1
  ext p
  change (∑ i, p i) = m ↔ (∑ i, (p i : ℤ)) = (m : ℤ)
  exact_mod_cast Iff.rfl

private theorem large_bridge_sq_tail_le (μ : PMF ℕ) (θ : ℝ)
    (hθ : Summable (fun j : ℕ => Real.exp (θ * (j : ℝ)) * (μ j).toReal))
    {k r n : ℕ} (hkr : k + r = n) (m : ℕ)
    (hm : 0 < WeightedBridge.normalizer (stepWeights μ) n m)
    (f : ℕ → ℝ) (ν : PMF ℕ) (hν : ν = tiltedStepLaw μ θ hθ)
    (hf : MemLp f 2 ν.toMeasure)
    (hden : sumMeasureZ ν n {(m : ℤ)} ≠ 0)
    {C : ℝ} (hCk : ∀ z : ℤ,
      (sumMeasureZ ν k {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    (hCr : ∀ z : ℤ,
      (sumMeasureZ ν r {z}).toReal / (sumMeasureZ ν n {(m : ℤ)}).toReal ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
      {p | 2 * ε < |largeBlockSum f p.val - n * (∫ j, f j ∂ν.toMeasure)|} ≤
      2 * ENNReal.ofReal C *
        ENNReal.ofReal ((n : ℝ) * (∫ j, (f j) ^ 2 ∂ν.toMeasure) / ε ^ 2) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  let P := largeProduct ν k
  let Q := largeProduct ν r
  let M := (P.prod Q)[|largeTotalEvent (m : ℤ)]
  let e := a2SplitEquiv hkr
  let W := (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
  let mean := ∫ j, f j ∂ν.toMeasure
  let A : Set (Fin k → ℕ) := {p | ε < |largeBlockSum f p - k * mean|}
  let D : Set (Fin r → ℕ) := {p | ε < |largeBlockSum f p - r * mean|}
  have hval : W.map (fun p : WeightedBridge.Bridge n m => p.val) =
      (largeProduct ν n)[|{p | largeBlockEndpoint p = (m : ℤ)}] := by
    rw [hν]
    exact large_bridge_increment_law μ θ hθ n m hm
  have hmap : W.map (fun p : WeightedBridge.Bridge n m => e p.val) = M := by
    let val : WeightedBridge.Bridge n m → Fin n → ℕ := fun p => p.val
    change W.map (e ∘ val) = M
    rw [← Measure.map_map e.measurable (measurable_from_top : Measurable val)]
    change (W.map (fun p : WeightedBridge.Bridge n m => p.val)).map e = M
    rw [hval, map_cond_measurableEquiv_aux e _ _ (Set.to_countable _).measurableSet]
    dsimp only [e, M, P, Q]
    rw [map_a2SplitEquiv]
    congr 1
    rw [← largeTotalEvent_preimage hkr (m : ℤ), Set.image_preimage_eq _ e.surjective]
  have hA := large_conditioned_block_le hkr ν m hden hCr A
  let swap : ((Fin k → ℕ) × (Fin r → ℕ)) ≃ᵐ _ := MeasurableEquiv.prodComm
  have hswap : M.map swap = (Q.prod P)[|largeTotalEvent (m : ℤ)] := by
    dsimp only [M]
    rw [map_cond_measurableEquiv_aux swap _ _ (Set.to_countable _).measurableSet]
    change (Measure.map Prod.swap (P.prod Q))[|swap '' largeTotalEvent (m : ℤ)] = _
    rw [Measure.prod_swap]
    congr 1
    ext p
    rw [swap.image_eq_preimage_symm]
    change largeBlockEndpoint p.2 + largeBlockEndpoint p.1 = _ ↔ _
    simp [largeTotalEvent, add_comm]
  have hD := large_conditioned_block_le (Nat.add_comm r k |>.trans hkr) ν m hden hCk D
  rw [← hswap, Measure.map_apply swap.measurable
    (measurable_fst (Set.to_countable D).measurableSet)] at hD
  have hsub :
      {p : WeightedBridge.Bridge n m | 2 * ε < |largeBlockSum f p.val - n * mean|} ⊆
        (fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D) := by
    intro p hp
    change 2 * ε < |largeBlockSum f p.val - n * mean| at hp
    have hcast : (n : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hkr.symm
    rw [largeBlockSum_append hkr, hcast, add_mul, add_sub_add_comm] at hp
    by_contra hn
    change ¬(ε < |largeBlockSum f (a2SplitLeft hkr p.val) - k * mean| ∨
      ε < |largeBlockSum f (a2SplitRight hkr p.val) - r * mean|) at hn
    push Not at hn
    have htri := abs_add_le (largeBlockSum f (a2SplitLeft hkr p.val) - k * mean)
      (largeBlockSum f (a2SplitRight hkr p.val) - r * mean)
    linarith
  have hm₄ : 0 ≤ ∫ j, f j ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => sq_nonneg _
  have hb (l : ℕ) (hl : l ≤ n) :
      largeProduct ν l {u | ε < |largeBlockSum f u - l * mean|} ≤
        ENNReal.ofReal ((n : ℝ) * (∫ j, f j ^ 2 ∂ν.toMeasure) / ε ^ 2) :=
    (largeBlockSum_tail ν f hf l hε).trans
      (ENNReal.ofReal_le_ofReal (by gcongr))
  calc
    _ ≤ W ((fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D)) :=
      measure_mono hsub
    _ = M (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' D) := by
      rw [← hmap]
      exact (Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet).symm
    _ ≤ M (Prod.fst ⁻¹' A) + M (Prod.snd ⁻¹' D) := measure_union_le _ _
    _ ≤ ENNReal.ofReal C * largeProduct ν k A + ENNReal.ofReal C * largeProduct ν r D :=
      add_le_add hA hD
    _ ≤ _ := by
      rw [two_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hb k (by omega)) (by positivity))
        (mul_le_mul_of_nonneg_left (hb r (by omega)) (by positivity))


private theorem large_scaled_squares_moments
    (μ : PMF ℕ) (G : ℂ → ℂ) (ρ c α : ℝ) (b : ℕ → ℝ) (hc : 0 < c) (hα : 0 < α)
    (hθ : ∀ n, Summable (fun j : ℕ => Real.exp (Real.log (b n) * (j : ℝ)) * (μ j).toReal))
    (x : ℕ → ℕ)
    (hΔ : DeltaAnalyticAtRadius G ρ) (hG : AlgebraicSingularityAtRadius G ρ c α)
    (hPGF : ∀ w : ℂ, ‖w‖ < ρ → G w = complexStepPGF μ w)
    (hb : ∀ᶠ n in atTop, 0 < b n ∧ b n < ρ)
    (hmatch : ∀ᶠ n in atTop, stepMean (tiltRow μ b hθ n) = (x n : ℝ) / (n : ℝ))
    (hx : Tendsto (fun n => (x n : ℝ) / (n : ℝ)) atTop atTop)
    (hB : ∀ᶠ n in atTop, 0 < largeEndpointNorm α x n) :
    let ν := tiltRow μ b hθ
    let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / (largeEndpointNorm α x n) ^ 2
    (∀ᶠ n in atTop, MemLp (f n) 2 (ν n).toMeasure) ∧
      Tendsto (fun n => n * (∫ j, f n j ∂(ν n).toMeasure)) atTop (𝓝 (α + 1)) ∧
      Tendsto (fun n => n * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure)) atTop (𝓝 0) := by
  let ν := tiltRow μ b hθ
  let B := largeEndpointNorm α x
  let v := fun n => stepVariance (ν n)
  let σ := tiltSigma μ b hθ
  let δ := largeEndpointDelta ρ b
  let f := fun (n j : ℕ) => (j : ℝ) ^ 2 / B n ^ 2
  have hF := (complexStepPGF_radius μ G ρ c α hc hα hΔ hG hPGF).1
  have hσ := largeEndpointSigma_asymptotic μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx
  obtain ⟨hbρ, _⟩ := tilt_limits_of μ G hΔ.1 hθ hF hb hmatch hx hσ
  have hσtop : Tendsto σ atTop atTop :=
    tendsto_sigma_atTop hα hσ (tendsto_delta_nhdsGT hΔ.1 hb hbρ)
  have hvpos : ∀ᶠ n in atTop, 0 < v n :=
    (hσtop.eventually_gt_atTop 0).mono fun _ hp => Real.sqrt_pos.mp hp
  have hr := (Asymptotics.isEquivalent_iff_tendsto_one (hB.mono fun _ h => h.ne')).mp
    (largeEndpointNorm_isEquivalent μ G ρ c α b hc hα hθ x hΔ hG hPGF hb hmatch hx).symm
  change Tendsto (fun n : ℕ => σ n * Real.sqrt (n : ℝ) / B n) atTop (𝓝 1) at hr
  have hVar : Tendsto (fun n : ℕ => (n : ℝ) * v n / B n ^ 2) atTop (𝓝 1) := by
    refine (show Tendsto (fun n => (σ n * Real.sqrt (n : ℝ) / B n) ^ 2)
      atTop (𝓝 1) by simpa only [one_pow] using hr.pow 2).congr' ?_
    filter_upwards [hvpos] with n hn
    dsimp only [σ, tiltSigma]
    rw [div_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  have hm2 := largeEndpointRawMoment_two_div_variance μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx
  have hm4 := largeEndpointRawMoment_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx 4
  have hv := largeEndpointVariance_asymptotic μ G ρ c α b hc hα hθ x
    hΔ hG hPGF hb hmatch hx
  let A := (ascPochhammer ℝ 4).eval α / α ^ 2
  have hM4 : Tendsto (fun n => stepRawMoment (ν n) 4 / v n ^ 2) atTop (𝓝 A) := by
    have he := hm4.div (hv.pow 2)
    refine (he.congr_right ?_).tendsto_const
    filter_upwards [hb] with n hn
    have hδ : δ n ≠ 0 := (sub_pos.mpr ((div_lt_iff₀ hΔ.1).mpr (by simpa using hn.2))).ne'
    change (ascPochhammer ℝ 4).eval α * δ n ^ (-(4 : ℤ)) /
      (α * δ n ^ (-(2 : ℤ))) ^ 2 = A
    norm_num [zpow_neg, zpow_natCast]
    dsimp only [A]
    field_simp [hδ, hα.ne']
  have hi : ∀ᶠ n in atTop, Integrable (fun j : ℕ => (j : ℝ) ^ 2) (ν n).toMeasure ∧
      Integrable (fun j : ℕ => (j : ℝ) ^ 4) (ν n).toMeasure := hb.mono fun n hn =>
    ⟨integrable_tilt_pow μ G hF hn.1 hn.2 (hθ n) 2,
      integrable_tilt_pow μ G hF hn.1 hn.2 (hθ n) 4⟩
  have hf4 (n j : ℕ) : (f n j) ^ 2 = (j : ℝ) ^ 4 / B n ^ 4 := by
    dsimp [f]
    rw [div_pow]
    ring
  have hIntegral (n p : ℕ) (hp : Integrable (fun j : ℕ => (j : ℝ) ^ p) (ν n).toMeasure) :
      (∫ j, (j : ℝ) ^ p ∂(ν n).toMeasure) = stepRawMoment (ν n) p := by
    rw [PMF.integral_eq_tsum _ _ hp]
    simp [stepRawMoment, mul_comm]
  refine ⟨hi.mono ?_, ?_, ?_⟩
  · intro n hn
    apply (memLp_two_iff_integrable_sq (measurable_of_countable (f n)).aestronglyMeasurable).2
    simp_rw [hf4]
    exact hn.2.div_const _
  · have h := hm2.mul hVar
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hi, hvpos] with n hn hnv
    change stepRawMoment (ν n) 2 / v n * ((n : ℝ) * v n / B n ^ 2) =
      n * (∫ j, f n j ∂(ν n).toMeasure)
    simp only [f, integral_div, hIntegral n 2 hn.1]
    field_simp [hnv.ne']
  · have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := (hM4.mul (hVar.pow 2)).mul hinv
    rw [one_pow, mul_one, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hi, hvpos, hB, eventually_ge_atTop 1] with n hn hnv hBn hn1
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    change (stepRawMoment (ν n) 4 / v n ^ 2 * ((n : ℝ) * v n / B n ^ 2) ^ 2) *
      (n : ℝ)⁻¹ = n * (∫ j, (f n j) ^ 2 ∂(ν n).toMeasure)
    simp only [hf4, integral_div, hIntegral n 4 hn.2]
    field_simp [hnv.ne', hBn.ne', hn0]

@[expose] public section

/-- **Block-event transfer.** Split a weighted bridge of length `n = k + r` ending at `m` into
its first `k` and last `r` increments. If both residual ratios
`P(S_j = z) / P(S_n = m)`, `j ∈ {k, r}`, are bounded by `C`, then the bridge probability that the
prefix lies in `A` or the suffix lies in `B` is at most `C (μ^{⊗k}(A) + μ^{⊗r}(B))`.
The weights here are `stepWeights μ`; for arbitrary weights `w`, first rewrite with
`weightedLaw_normalizedTilt`. The positive normalizer makes the common endpoint denominator
positive; a zero-length block has the empty-product Dirac law. -/
theorem weightedBridgeLaw_splitBlock_le (μ : PMF ℕ) {k r n : ℕ} (hkr : k + r = n) (m : ℕ)
    (hm : 0 < WeightedBridge.normalizer (stepWeights μ) n m) {C : ℝ}
    (hCk : ∀ z : ℤ, (sumMeasureZ μ k {z}).toReal / (sumMeasureZ μ n {(m : ℤ)}).toReal ≤ C)
    (hCr : ∀ z : ℤ, (sumMeasureZ μ r {z}).toReal / (sumMeasureZ μ n {(m : ℤ)}).toReal ≤ C)
    (A : Set (Fin k → ℕ)) (B : Set (Fin r → ℕ)) :
    let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
    (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
        {p | (fun i : Fin k => p.val (Fin.cast hkr (Fin.castAdd r i))) ∈ A ∨
          (fun j : Fin r => p.val (Fin.cast hkr (Fin.natAdd k j))) ∈ B} ≤
      ENNReal.ofReal C * ((Measure.pi fun _ : Fin k => μ.toMeasure) A +
        (Measure.pi fun _ : Fin r => μ.toMeasure) B) := by
  let _ : MeasurableSpace (WeightedBridge.Bridge n m) := ⊤
  have h0sum : Summable (fun j : ℕ => Real.exp (0 * (j : ℝ)) * (μ j).toReal) := by
    simpa using ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ)
  let P := largeProduct μ k
  let Q := largeProduct μ r
  let M := (P.prod Q)[|largeTotalEvent (m : ℤ)]
  let e := a2SplitEquiv hkr
  let W := (WeightedBridge.law (stepWeights μ) n m hm).toMeasure
  have hden : sumMeasureZ μ n {(m : ℤ)} ≠ 0 := by
    intro hzero
    have hval : W.map (fun p : WeightedBridge.Bridge n m => p.val) =
        (largeProduct μ n)[|{p | largeBlockEndpoint p = (m : ℤ)}] := by
      rw [← tiltedStepLaw_zero μ h0sum]
      exact large_bridge_increment_law μ 0 h0sum n m hm
    have hevent : largeProduct μ n {p | largeBlockEndpoint p = (m : ℤ)} = 0 := by
      rw [largeProduct_endpoint, hzero]
    have hcond : (largeProduct μ n)[|{p | largeBlockEndpoint p = (m : ℤ)}] = 0 := by
      exact cond_eq_zero_of_meas_eq_zero hevent
    have huniv := congrArg (fun N : Measure (Fin n → ℕ) => N Set.univ) hval
    simp [hcond, W] at huniv
  have hval : W.map (fun p : WeightedBridge.Bridge n m => p.val) =
      (largeProduct μ n)[|{p | largeBlockEndpoint p = (m : ℤ)}] := by
    rw [← tiltedStepLaw_zero μ h0sum]
    exact large_bridge_increment_law μ 0 h0sum n m hm
  have hmap : W.map (fun p : WeightedBridge.Bridge n m => e p.val) = M := by
    let val : WeightedBridge.Bridge n m → Fin n → ℕ := fun p => p.val
    change W.map (e ∘ val) = M
    rw [← Measure.map_map e.measurable (measurable_from_top : Measurable val)]
    change (W.map (fun p : WeightedBridge.Bridge n m => p.val)).map e = M
    rw [hval, map_cond_measurableEquiv_aux e _ _ (Set.to_countable _).measurableSet]
    dsimp only [e, M, P, Q]
    rw [map_a2SplitEquiv]
    congr 1
    rw [← largeTotalEvent_preimage hkr (m : ℤ), Set.image_preimage_eq _ e.surjective]
  have hA := large_conditioned_block_le hkr μ m hden hCr A
  let swap : ((Fin k → ℕ) × (Fin r → ℕ)) ≃ᵐ _ := MeasurableEquiv.prodComm
  have hswap : M.map swap = (Q.prod P)[|largeTotalEvent (m : ℤ)] := by
    dsimp only [M]
    rw [map_cond_measurableEquiv_aux swap _ _ (Set.to_countable _).measurableSet]
    change (Measure.map Prod.swap (P.prod Q))[|swap '' largeTotalEvent (m : ℤ)] = _
    rw [Measure.prod_swap]
    congr 1
    ext p
    rw [swap.image_eq_preimage_symm]
    change largeBlockEndpoint p.2 + largeBlockEndpoint p.1 = _ ↔ _
    simp [largeTotalEvent, add_comm]
  have hB := large_conditioned_block_le (Nat.add_comm r k |>.trans hkr) μ m hden hCk B
  rw [← hswap, Measure.map_apply swap.measurable
    (measurable_fst (Set.to_countable B).measurableSet)] at hB
  have hsub :
      {p : WeightedBridge.Bridge n m |
        (fun i : Fin k => p.val (Fin.cast hkr (Fin.castAdd r i))) ∈ A ∨
          (fun j : Fin r => p.val (Fin.cast hkr (Fin.natAdd k j))) ∈ B} ⊆
        (fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) := by
    intro p hp
    exact hp
  calc
    _ ≤ W ((fun p => e p.val) ⁻¹' (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B)) :=
      measure_mono hsub
    _ = M (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) := by
      rw [← hmap]
      exact (Measure.map_apply measurable_from_top (Set.to_countable _).measurableSet).symm
    _ ≤ M (Prod.fst ⁻¹' A) + M (Prod.snd ⁻¹' B) := measure_union_le _ _
    _ ≤ ENNReal.ofReal C * largeProduct μ k A + ENNReal.ofReal C * largeProduct μ r B :=
      add_le_add hA hB
    _ = _ := by rw [mul_add]

end

end BGW.Probability.BridgeConvergence
