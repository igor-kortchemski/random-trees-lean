/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxWalk
import all BGW.Multitype.TwoType.JointBridgeLimitCoreAux

/-!
Private critical joint-bridge assembly for [FerayKortchemski2018] rows, including residual
scale transport from
an exactly critical retuned white row to the original moving variance scale.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Skorokhod BGW.ContinuumTrees.BrownianD
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private noncomputable def pairedPathC
    (p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) :
    BGW.Skorokhod.D 1 (ℝ × ℝ) :=
  ofContinuous (ContinuousMap.prodMk p.1 p.2)

private theorem continuous_pairedMapC :
    Continuous (fun p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) =>
      ContinuousMap.prodMk p.1 p.2) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  rw [ContinuousMap.dist_eq_iSup]
  apply ciSup_le
  intro t
  simp only [Prod.dist_eq]
  exact max_le ((ContinuousMap.dist_apply_le_dist t).trans (le_max_left _ _))
    ((ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _))

private theorem pairedPathC_range_measurable :
    MeasurableSet (Set.range pairedPathC) := by
  apply MeasureTheory.measurableSet_range_of_continuous_injective
  · exact lipschitzWith_one_ofContinuous.continuous.comp continuous_pairedMapC
  · intro f g h
    apply Prod.ext
    · apply ContinuousMap.ext
      intro t
      exact congrArg Prod.fst (congrArg (fun u : BGW.Skorokhod.D 1 (ℝ × ℝ) => u t) h)
    · apply ContinuousMap.ext
      intro t
      exact congrArg Prod.snd (congrArg (fun u : BGW.Skorokhod.D 1 (ℝ × ℝ) => u t) h)

private def extendBridgePairs {N A B : ℕ} (p : TwoCoordinateBridge N A B) : ℕ → ℕ × ℕ :=
  fun i => (extendIncrements (fun k => (p.val k).1) i, extendIncrements (fun k => (p.val k).2) i)

private noncomputable def residualScale (c : ℝ) (f : BGW.Skorokhod.D 1 (ℝ × ℝ)) :
    BGW.Skorokhod.D 1 (ℝ × ℝ) :=
  D.postcomp ⟨fun p => (p.1, c * p.2), by fun_prop⟩ f

private theorem residualScale_measurable (c : ℝ) : Measurable (residualScale c) := by
  apply D.measurable_postcomp

private theorem residualScale_continuous (c : ℝ) : Continuous (residualScale c) := by
  apply D.continuous_postcomp

private theorem residualScale_one (f : BGW.Skorokhod.D 1 (ℝ × ℝ)) : residualScale 1 f = f := by
  apply BGW.Skorokhod.ext
  intro t
  change ((f t).1, (1 : ℝ) * (f t).2) = f t
  simp

private theorem residualScale_pairedPath (c : ℝ) (f g : BGW.Skorokhod.D 1 ℝ) :
    residualScale c (pairedPath f g) = pairedPath f (mulPath c g) := rfl

private theorem residualScale_eq_pair (c : ℝ) (f : BGW.Skorokhod.D 1 (ℝ × ℝ)) :
    residualScale c f = pairedPath (pairFst f) (mulPath c (pairSnd f)) := rfl

private theorem residualScale_map_tendsto
    {P : ℕ → ProbabilityMeasure (BGW.Skorokhod.D 1 (ℝ × ℝ))}
    {Q : ProbabilityMeasure (BGW.Skorokhod.D 1 (ℝ × ℝ))} (hP : Tendsto P atTop (𝓝 Q))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1))
    (hQ : ∀ᵐ f ∂(Q : Measure (BGW.Skorokhod.D 1 (ℝ × ℝ))), f ∈ Set.range pairedPathC) :
    Tendsto (fun n => (P n).map (residualScale (c n))) atTop (𝓝 Q) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hP
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hYrange : ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω ∈ Set.range pairedPathC := by
    rw [← hYlaw] at hQ
    exact (ae_map_iff hYm.aemeasurable pairedPathC_range_measurable).mp hQ
  have ht := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun n ω => residualScale (c n) (X n ω)) (f := fun ω => Y ω)
    (fun n => (residualScale_measurable (c n)).comp (hXm n))
    hYm (by
      filter_upwards [hXY, hYrange] with ω hω hY
      obtain ⟨⟨f, g⟩, hf⟩ := hY
      rw [← hf] at hω ⊢
      have hfst := (D.continuous_postcomp
        (g := (⟨Prod.fst, continuous_fst⟩ : C(ℝ × ℝ, ℝ)))
        |>.continuousAt.tendsto.comp hω)
      change Tendsto _ atTop (𝓝 (ofContinuous f)) at hfst
      have hsnd := (D.continuous_postcomp
        (g := (⟨Prod.snd, continuous_snd⟩ : C(ℝ × ℝ, ℝ)))
        |>.continuousAt.tendsto.comp hω)
      change Tendsto _ atTop (𝓝 (ofContinuous g)) at hsnd
      change Tendsto (fun n => residualScale (c n) (X n ω)) atTop
        (𝓝 (pairedPath (ofContinuous f) (ofContinuous g)))
      have hp : ContinuousAt (fun p : BGW.Skorokhod.D 1 ℝ × BGW.Skorokhod.D 1 ℝ =>
          pairedPath p.1 p.2) (ofContinuous f, ofContinuous g) :=
        continuousAt_pairedPath f.continuous g.continuous
      have hlim := hp.tendsto.comp (hfst.prodMk_nhds
        (tendsto_mulPath_one zero_le_one hsnd hc))
      apply hlim.congr'
      filter_upwards with n
      exact (residualScale_eq_pair (c n) (X n ω)).symm)
  have hleft (n : ℕ) : V.map (fun ω => residualScale (c n) (X n ω)) =
      (P n).map (residualScale (c n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw n, Measure.map_map (residualScale_measurable _) (hXm n)]
    rfl
  have hright : V.map Y = Q := ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map, ← hYlaw]
    rfl)
  simpa only [hleft, hright, residualScale_one] using ht

private theorem pairedBridge_range :
    ∀ᵐ f ∂((((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2) :
      ProbabilityMeasure (BGW.Skorokhod.D 1 (ℝ × ℝ))) : Measure _),
      f ∈ Set.range pairedPathC := by
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  apply (ae_map_iff (measurable_pairedPath (T := (1 : ℝ))).aemeasurable
    pairedPathC_range_measurable).mpr
  apply (Measure.ae_prod_iff_ae_ae (pairedPathC_range_measurable.preimage
    (measurable_pairedPath (T := (1 : ℝ))))).mpr
  filter_upwards [ae_mem_range_ofContinuous_bridgeD 1] with f hf
  filter_upwards [ae_mem_range_ofContinuous_bridgeD 1] with g hg
  obtain ⟨f, rfl⟩ := hf
  obtain ⟨g, rfl⟩ := hg
  exact ⟨(f, g), rfl⟩

private theorem critical_jointBridge (pe po re : ℕ → ℝ≥0) (qe qo : ℝ≥0)
    (hpe0 : ∀ n, 0 < pe n) (hpe1 : ∀ n, pe n < 1)
    (hpo0 : ∀ n, 0 < po n) (hpo1 : ∀ n, po n < 1)
    (hre0 : ∀ n, 0 < re n) (hre1 : ∀ n, re n < 1)
    (hqe0 : 0 < qe) (hqe1 : qe < 1) (hqo0 : 0 < qo) (hqo1 : qo < 1)
    (hpe : Tendsto pe atTop (𝓝 qe)) (hpo : Tendsto po atTop (𝓝 qo))
    (hre : Tendsto re atTop (𝓝 qe))
    (N A K : ℕ → ℕ) (Db Dc Dc₀ : ℕ → ℝ)
    (hN : ∀ n, 0 < N n) (hNtop : Tendsto N atTop atTop)
    (hAtop : Tendsto A atTop atTop) (hKtop : Tendsto K atTop atTop)
    (hAK : ∀ᶠ n in atTop, A n = K n + 1)
    (hmeanB : ∀ n, stepMean (rowPMF (pe n)) = (A n : ℝ) / N n)
    (hmeanW : ∀ n, stepMean (rowPMF (po n)) = (N n : ℝ) / A n)
    (hDb : ∀ᶠ n in atTop, 0 < Db n) (hDctop : Tendsto Dc₀ atTop atTop)
    (hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0))
    (hmeshB : Tendsto (fun n => (A n : ℝ) / (N n * Db n)) atTop (𝓝 0))
    (hpos : ∀ n, 0 < twoCoordinateNormalizer
      (fun c => row (match c with | .even => pe n | .odd => po n))
      (N n) (A n) (N n - 1))
    (hDc₀ : ∀ n, Dc₀ n = Real.sqrt (variance (po n) * (K n : ℝ)))
    (hDcRatio : Tendsto (fun n => Dc₀ n / Dc n) atTop (𝓝 1))
    (hDbDef : ∀ n, Db n = Real.sqrt (variance (re n) * (N n : ℝ)))
    (hKAratio : Tendsto (fun n => (K n : ℝ) / A n) atTop (𝓝 1)) :
    let w : ℕ → VertexType → ℕ → ℝ≥0 := fun n c =>
      row (match c with | .even => pe n | .odd => po n)
    Tendsto (fun n => jointBridgeLaw w N A Db Dc n (hN n) (by
      exact_mod_cast hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  let σe := Real.sqrt (variance qe)
  let σo := Real.sqrt (variance qo)
  have hσe : 0 < σe := Real.sqrt_pos.mpr (variance_pos hqe0 hqe1)
  have hσo : 0 < σo := Real.sqrt_pos.mpr (variance_pos hqo0 hqo1)
  have hvare : stepVariance (rowPMF qe) = σe ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hqe0 hqe1).le).symm
  have hvaro : stepVariance (rowPMF qo) = σo ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hqo0 hqo1).le).symm
  have hendB : Tendsto (fun n => ((A n : ℝ) - (N n : ℝ) *
      stepMean (rowPMF (pe n))) / Real.sqrt (N n)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards with n
    rw [hmeanB]
    have hn : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    field_simp
    ring
  have hApos : ∀ᶠ n in atTop, 0 < A n := hAtop.eventually_gt_atTop 0
  have hendW : Tendsto (fun n => (((N n - 1 : ℕ) : ℝ) - (A n : ℝ) *
      stepMean (rowPMF (po n))) / Real.sqrt (A n)) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hAtop))
    have hlim : Tendsto (fun n => (((N n - 1 : ℕ) : ℝ) - (A n : ℝ) *
        stepMean (rowPMF (po n))) / Real.sqrt (A n)) atTop (𝓝 (-0)) := by
      apply hi.neg.congr'
      filter_upwards [hApos, hNtop.eventually_ge_atTop 1] with n hn hnN
      have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
      rw [hmeanW, Nat.cast_sub hnN]
      dsimp only [Function.comp_apply]
      field_simp
      ring
    simpa only [neg_zero] using hlim
  have hscaleB : Tendsto (fun n => bulkNorm σe (N n) / Db n) atTop (𝓝 1) := by
    simpa only [hDbDef] using row_scale_ratio re qe hre0 hre1 hqe0 hqe1 hre N hNtop hσe hvare
  have hscaleW : Tendsto (fun n => bulkNorm σo (A n) / Dc₀ n) atTop (𝓝 1) := by
    have hscaleK := row_scale_ratio po qo hpo0 hpo1 hqo0 hqo1 hpo K hKtop hσo hvaro
    have hsA : Tendsto (fun n => Real.sqrt ((A n : ℝ) / K n)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one, Real.sqrt_one] using (hKAratio.inv₀ one_ne_zero).sqrt
    have hb : Tendsto (fun n => (Real.sqrt ((A n : ℝ) / K n)) *
      (bulkNorm σo (K n) / Dc₀ n)) atTop (𝓝 1) := by
      simpa only [hDc₀, one_mul] using hsA.mul hscaleK
    apply hb.congr'
    filter_upwards [hAtop.eventually_gt_atTop 0, hKtop.eventually_gt_atTop 0] with n hnA hnK
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hnA
    have hKr : (0 : ℝ) < K n := by exact_mod_cast hnK
    rw [hDc₀, bulkNorm_eq_mul_sqrt hσo, bulkNorm_eq_mul_sqrt hσo, Real.sqrt_div hAr.le,
      Real.sqrt_mul (variance_pos (hpo0 n) (hpo1 n)).le]
    field_simp [hAr.ne', hKr.ne']
  have hcellB (n : ℕ) : 0 < normalizer (stepWeights (rowPMF (pe n))) (N n) (A n) := by
    have hp := hpos n
    rw [twoCoordinateNormalizer_eq_mul, ← stepWeights_row (pe n) (hpe1 n),
      ← stepWeights_row (po n) (hpo1 n)] at hp
    have hne : normalizer (stepWeights (rowPMF (pe n))) (N n) (A n) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hp
      simp at hp
    exact pos_iff_ne_zero.mpr hne
  have hcellW (n : ℕ) : 0 < normalizer (stepWeights (rowPMF (po n))) (A n) (N n - 1) := by
    have hp := hpos n
    rw [twoCoordinateNormalizer_eq_mul, ← stepWeights_row (pe n) (hpe1 n),
      ← stepWeights_row (po n) (hpo1 n)] at hp
    have hne : normalizer (stepWeights (rowPMF (po n))) (A n) (N n - 1) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hp
      simp at hp
    exact pos_iff_ne_zero.mpr hne
  have hscaleBR : Tendsto (fun n => bulkNorm σe (N n) /
      (Real.sqrt (variance (re n)) * Real.sqrt (N n))) atTop (𝓝 1) := by
    apply hscaleB.congr'
    filter_upwards with n
    rw [hDbDef, Real.sqrt_mul (variance_pos (hre0 n) (hre1 n)).le]
  have hWB := row_movingWalk_zero pe qe hpe0 hpe1 hqe0 hqe1 hpe A N hNtop hendB σe hσe hvare
    (fun n => Real.sqrt (variance (re n) * (N n : ℝ))) (c := 1) one_pos
    (by simpa only [one_mul, Real.sqrt_mul (variance_pos (hre0 _) (hre1 _)).le] using hscaleBR)
  have hWW := row_whiteWalk po po qo hpo0 hpo1 hpo0 hpo1 hqo0 hqo1 hpo hpo N A hAtop hmeanW
  have ha : Tendsto (fun n => Real.sqrt (variance (po n) * (A n : ℝ)) / Dc₀ n)
      atTop (𝓝 1) := by
    have hsA : Tendsto (fun n => Real.sqrt ((A n : ℝ) / K n)) atTop (𝓝 1) := by
      simpa only [inv_div, inv_one, Real.sqrt_one] using (hKAratio.inv₀ one_ne_zero).sqrt
    apply hsA.congr'
    filter_upwards [hApos, hKtop.eventually_gt_atTop 0] with n hnA hnK
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hnA
    have hKr : (0 : ℝ) < K n := by exact_mod_cast hnK
    rw [hDc₀, Real.sqrt_div hAr.le, Real.sqrt_mul (variance_pos (hpo0 n) (hpo1 n)).le,
      Real.sqrt_mul (variance_pos (hpo0 n) (hpo1 n)).le]
    field_simp [(Real.sqrt_pos.mpr (variance_pos (hpo0 n) (hpo1 n))).ne']
  have hm := tendsto_map_mulPath_of_tendsto (by norm_num : (0 : ℝ) ≤ 2) hWW ha
  have hWW' : Tendsto (fun n => (natIidLaw (rowPMF (po n))).map
      (fun ω => realStepPath 2 (A n) (Dc₀ n)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (po n))))) atTop (𝓝 (wienerD 1 2)) := by
    apply hm.congr'
    filter_upwards [hApos, hDctop.eventually_ge_atTop 1] with n hnA hnD
    have hB : Real.sqrt (variance (po n) * (A n : ℝ)) ≠ 0 := by
      have hv := variance_pos (hpo0 n) (hpo1 n)
      have hAr : (0 : ℝ) < A n := by exact_mod_cast hnA
      positivity
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hctr : Measurable (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) -
        stepMean (rowPMF (po n))) := Measurable.of_eval fun i =>
      (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (rowPMF (po n)))).comp
        (measurable_pi_apply i)
    change Measure.map (mulPath _) (Measure.map
      (realStepPath 2 (A n) (Real.sqrt (variance (po n) * (A n : ℝ))) ∘
        (fun (ω : ℕ → ℕ) (i : ℕ) => (ω i : ℝ) - stepMean (rowPMF (po n)))) _) =
      Measure.map (fun ω : ℕ → ℕ => realStepPath 2 (A n) (Dc₀ n)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (po n)))) _
    rw [Measure.map_map (measurable_mulPath_T _)
      ((measurable_realStepPath 2 (A n) _).comp hctr)]
    apply Measure.map_congr
    filter_upwards with ω
    exact realStepPath_mulPath_div (A n) _ _ hB (ne_of_gt (lt_of_lt_of_le zero_lt_one hnD)) _
  have hwid : (wienerD 1 1).map (mulPath (1 : ℝ)) = wienerD 1 1 := by
    simpa using wienerD_map_mulPath 1 1
  have hWB' : Tendsto (fun n => (natIidLaw (rowPMF (pe n))).map
      (movingWalkPath (A n) (Db n) (N n))) atTop (𝓝 (wienerD 1 1)) := by
    apply (by simpa only [hwid] using hWB : Tendsto
      (fun n => (natIidLaw (rowPMF (pe n))).map (movingWalkPath (A n)
        (Real.sqrt (variance (re n) * (N n : ℝ))) (N n))) atTop (𝓝 (wienerD 1 1))).congr'
    filter_upwards with n
    rw [hDbDef]
  have hwalk := jointWalkLaw_tendsto
    (fun n => rowPMF (pe n)) (fun n => rowPMF (po n)) N A K Db Dc₀
    hAK hDb hDctop hDbA (by simpa only [hmeanW] using Eventually.of_forall hmeanW)
    (Eventually.of_forall fun n => by
      rw [hDc₀ n, Real.sq_sqrt (mul_nonneg (variance_pos (hpo0 n) (hpo1 n)).le
        (Nat.cast_nonneg _)), variance_old])
    (by
      have hlaw : (wienerD 1 1).map (mulPath (1 : ℝ)) = wienerD 1 1 := by
        simpa using wienerD_map_mulPath 1 1
      simpa only [hlaw] using hWB') hWW' 
  have hlltB : UniformRowNormalizerGaussianLLT (fun n => rowPMF (pe n)) N
      (fun n => (A n : ℝ) / N n) Db := by
    have h := row_uniformLLT_variance pe re qe hpe0 hpe1 hre0 hre1 hqe0 hqe1 hpe hre N N
      (fun n => (A n : ℝ) / N n) hmeanB hNtop hNtop
      (by
        apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).congr'
        filter_upwards [hNtop.eventually_ge_atTop 1] with n hn
        have hn0 : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
        exact (div_self hn0).symm)
    rw [show Db = (fun n => Real.sqrt (variance (re n) * (N n : ℝ))) from funext hDbDef]
    exact h
  have hlltW : UniformRowNormalizerGaussianLLT (fun n => rowPMF (po n)) A
      (fun n => (N n : ℝ) / A n) Dc₀ := by
    rw [show Dc₀ = (fun n => Real.sqrt (variance (po n) * (K n : ℝ))) from funext hDc₀]
    exact row_uniformLLT_variance po po qo hpo0 hpo1 hpo0 hpo1 hqo0 hqo1
      hpo hpo A K (fun n => (N n : ℝ) / A n) hmeanW hAtop hKtop hKAratio
  have htermB {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (movingBridgeLaw (rowPMF (pe n)) (fun _ => A n)
          (fun _ => Real.sqrt (variance (re n) * (N n : ℝ))) (N n) (hcellB n) :
          Measure (BGW.Skorokhod.D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η :=
    row_movingBridge_terminal pe qe hpe0 hpe1 hqe0 hqe1 hpe A N hNtop σe hσe hvare
      (fun n => Real.sqrt (variance (re n) * (N n : ℝ)))
      (by
        apply hscaleB.congr'
        filter_upwards with n
        rw [hDbDef, Real.sqrt_mul (variance_pos (hre0 n) (hre1 n)).le])
      hendB hcellB hε hη
  have htermW {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (movingBridgeLaw (rowPMF (po n)) (fun _ => N n - 1) (fun _ => Dc₀ n)
          (A n) (hcellW n) : Measure (BGW.Skorokhod.D 1 ℝ)) (windowExceed (1 - δ) ε) <
          ENNReal.ofReal η :=
    row_movingBridge_terminal po qo hpo0 hpo1 hqo0 hqo1 hpo (fun n => N n - 1)
      A hAtop σo hσo hvaro Dc₀ hscaleW hendW hcellW hε hη
  have hterm {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :=
    jointBridgeLaw_terminalWindow (fun n => rowPMF (pe n))
    (fun n => rowPMF (po n))
    (fun n c => row (match c with | .even => pe n | .odd => po n)) N A Db Dc₀ hN
    (fun n => by exact_mod_cast hpos n)
    (fun n => ⟨(stepWeights_row (pe n) (hpe1 n)).symm, (stepWeights_row (po n) (hpo1 n)).symm⟩)
    hApos hDb hDctop hDbA
    (fun hε hη => by simpa only [hDbDef] using htermB hε hη) htermW hε hη
  have hbridge := jointBridgeLaw_tendsto (fun n => rowPMF (pe n))
    (fun n => rowPMF (po n))
    (fun n c => row (match c with | .even => pe n | .odd => po n)) N A Db Dc₀ hN
    (fun n => by exact_mod_cast hpos n)
    (fun n => ⟨(stepWeights_row (pe n) (hpe1 n)).symm, (stepWeights_row (po n) (hpo1 n)).symm⟩)
    hNtop hApos hDb hDctop hDbA
    hmeshB hwalk hlltB hlltW
    (fun {ε η} hε hη => let ⟨δ, hδ, h⟩ := hterm hε hη
    ⟨δ, hδ, h.mono fun _ hj => hj.1⟩)
    (fun {ε η} hε hη => let ⟨δ, hδ, h⟩ := hterm hε hη
    ⟨δ, hδ, h.mono fun _ hj => hj.2⟩)
  have hm := residualScale_map_tendsto hbridge hDcRatio pairedBridge_range
  apply hm.congr'
  filter_upwards [hDctop.eventually_ge_atTop 1,
    hDcRatio.eventually_const_lt (by norm_num : (0 : ℝ) < 1)] with n hn hr
  have h0 : Dc₀ n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hn)
  have hc : Dc₀ n / Dc n ≠ 0 := ne_of_gt hr
  have hd : Dc n ≠ 0 := by
    intro h
    simp [h] at hc
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, jointBridgeLaw_eq_map]
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  change Measure.map (residualScale (Dc₀ n / Dc n))
      (Measure.map (jointCenteredPath (N n) (A n) (Db n) (Dc₀ n) ∘ extendBridgePairs) _) = _
  rw [Measure.map_map (residualScale_measurable _)
    ((measurable_jointCenteredPath _ _ _ _).comp measurable_from_top)]
  rw [jointBridgeLaw_eq_map]
  apply Measure.map_congr
  filter_upwards with x
  apply BGW.Skorokhod.ext
  intro t
  change (hiddenCenteredPath (N n) (A n) (Db n) (extendBridgePairs x) t,
    (Dc₀ n / Dc n) * residualCenteredPath (N n) (A n) (Db n) (Dc₀ n) (extendBridgePairs x) t) =
      (hiddenCenteredPath (N n) (A n) (Db n) (extendBridgePairs x) t,
        residualCenteredPath (N n) (A n) (Db n) (Dc n) (extendBridgePairs x) t)
  congr 1
  unfold residualCenteredPath ordinaryResidualPath
  simp only [realStepPath_apply, coe_mk]
  field_simp [h0, hc, hd]

/-- The eight positivity/subcriticality premises and the row-identity premise are retained
as redundant binders. The proof uses the tilt identity and the two positive normalizers. -/
private theorem jointBridgeLaw_row_tilt (pe re po ro : ℝ≥0)
    (_hpe : 0 < pe) (_hpe1 : pe < 1) (_hre : 0 < re) (_hre1 : re < 1)
    (_hpo : 0 < po) (_hpo1 : po < 1) (_hro : 0 < ro) (_hro1 : ro < 1)
    (N A : ℕ) (Db Dc : ℝ) (hN : 0 < N)
    (w : VertexType → ℕ → ℝ≥0) (v : VertexType → ℕ → ℝ≥0)
    (hw : w = twoTypeTilt v (fun c => rowTiltA
      (match c with | .even => re | .odd => ro) (match c with | .even => pe | .odd => po))
      (fun c => rowTiltB
      (match c with | .even => re | .odd => ro) (match c with | .even => pe | .odd => po)))
    (_hv : v .even = row pe ∧ v .odd = row po)
    (hpos : 0 < twoCoordinateNormalizer w N A (N - 1))
    (hpos' : 0 < twoCoordinateNormalizer v N A (N - 1)) :
    jointBridgeLaw (fun _ c k => w c k) (fun _ => N) (fun _ => A) (fun _ => Db) (fun _ => Dc) 0
      hN hpos =
      jointBridgeLaw (fun _ c k => v c k) (fun _ => N) (fun _ => A) (fun _ => Db) (fun _ => Dc)
        0 hN hpos' := by
  have hlaw := twoCoordinateLaw_tilt v
    (fun c => rowTiltA (match c with | .even => re | .odd => ro)
      (match c with | .even => pe | .odd => po))
    (fun c => rowTiltB (match c with | .even => re | .odd => ro)
      (match c with | .even => pe | .odd => po)) N A (N - 1) hpos'
    (by simpa only [← hw] using hpos)
  subst w
  apply ProbabilityMeasure.toMeasure_injective
  rw [jointBridgeLaw_eq_map, jointBridgeLaw_eq_map, hlaw]

private theorem jointBridgeLaw_congr_at
    (w₁ w₂ : ℕ → VertexType → ℕ → ℝ≥0) (N₁ N₂ A₁ A₂ : ℕ → ℕ)
    (Db₁ Db₂ Dc₁ Dc₂ : ℕ → ℝ) (j₁ j₂ : ℕ)
    (hN₁ : 0 < N₁ j₁) (hN₂ : 0 < N₂ j₂)
    (hp₁ : (0 : ℝ≥0) < twoCoordinateNormalizer (w₁ j₁) (N₁ j₁) (A₁ j₁)
      (N₁ j₁ - 1))
    (hp₂ : (0 : ℝ≥0) < twoCoordinateNormalizer (w₂ j₂) (N₂ j₂) (A₂ j₂)
      (N₂ j₂ - 1))
    (hw : w₁ j₁ = w₂ j₂) (hN : N₁ j₁ = N₂ j₂) (hA : A₁ j₁ = A₂ j₂)
    (hDb : Db₁ j₁ = Db₂ j₂) (hDc : Dc₁ j₁ = Dc₂ j₂) :
    jointBridgeLaw w₁ N₁ A₁ Db₁ Dc₁ j₁ hN₁ hp₁ =
      jointBridgeLaw w₂ N₂ A₂ Db₂ Dc₂ j₂ hN₂ hp₂ := by
  unfold jointBridgeLaw
  simp only [hw, hDb, hDc]
  let μ : ∀ n a : ℕ, 0 < twoCoordinateNormalizer (w₂ j₂) n a (n - 1) →
      ProbabilityMeasure (D 1 (ℝ × ℝ)) := fun n a h =>
    let _ : MeasurableSpace (TwoCoordinateBridge n a (n - 1)) := ⊤
    ⟨Measure.map (fun p => jointCenteredPath n a (Db₂ j₂) (Dc₂ j₂)
      (extendTwoCoordinateIncrements p)) (twoCoordinateLaw (w₂ j₂) n a (n - 1) h).toMeasure,
      inferInstance⟩
  change μ (N₁ j₁) (A₁ j₁) _ = μ (N₂ j₂) (A₂ j₂) _
  simp only [hN, hA]


private theorem atTop_of_ratio_one {ι : Type*} [Preorder ι] {F G : ι → ℝ}
    (hF : Tendsto F atTop atTop)
    (hFG : Tendsto (fun n => G n / F n) atTop (𝓝 1)) :
    Tendsto G atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hF.eventually_ge_atTop (2 * |b|),
    hFG.eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with n hn hr
  have hF0 : 0 ≤ F n := (show 0 ≤ 2 * |b| by positivity).trans hn
  have hne : F n ≠ 0 := by
    intro hz
    norm_num [hz] at hr
  have hGF : G n = (G n / F n) * F n := by field_simp
  calc
    b ≤ |b| := le_abs_self b
    _ = (1 / 2 : ℝ) * (2 * |b|) := by ring
    _ ≤ (G n / F n) * F n := mul_le_mul hr hn (by positivity) (by linarith : 0 ≤ G n / F n)
    _ = G n := hGF.symm

end BGW.Multitype.TwoType.LongCycleFactorization
