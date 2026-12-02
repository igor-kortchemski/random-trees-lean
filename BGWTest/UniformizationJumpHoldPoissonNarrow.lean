/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/

module

import BGW.Probability.Feller.UniformizationJumpHold
import BGW.Probability.ExponentialRace
import BGW.Probability.ExponentialSums
import BGW.Skorokhod.MeasurableCylinders
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Poisson-clock calculation for jump-and-hold uniformization

The rate-four two-state chain has transition probabilities one half from zero to one and
three quarters from one to zero. The time-one Poisson average checks the rate conversion.
-/

open Filter Function MeasureTheory ProbabilityTheory Preorder Set Topology
open scoped ENNReal NNReal
open BGW.Probability.Feller BGW.Skorokhod
open BGW.Probability (expMeasure_Ioi_of_nonneg measurable_exponentialPDF)
open BGW.Probability.JumpHold

private theorem twoStateTickRecurrence (p : ℕ → ℝ) (h₀ : p 0 = 0)
    (hs : ∀ n, p (n + 1) = (1 - p n) / 2 + p n / 4) (n : ℕ) :
    p n = 2 / 5 * (1 - (-1 / 4) ^ n) := by
  induction n with
  | zero => norm_num [h₀]
  | succ n ih =>
      rw [hs, ih, pow_succ]; ring
private theorem asymmetric_poisson_sum :
    HasSum (fun n : ℕ => (Real.exp (-4) * (4 : ℝ) ^ n / n.factorial) *
      (2 / 5 * (1 - (-1 / 4) ^ n))) (2 / 5 * (1 - Real.exp (-5))) := by
  have h₄ : HasSum (fun n : ℕ => (4 : ℝ) ^ n / n.factorial) (Real.exp 4) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h₁ : HasSum (fun n : ℕ => (-1 : ℝ) ^ n / n.factorial) (Real.exp (-1)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h := (h₄.sub h₁).mul_left ((2 / 5 : ℝ) * Real.exp (-4)); convert h using 1
  · funext n
    have hp : ((4 : ℝ) ^ n) * ((-1 / 4 : ℝ) ^ n) = (-1 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    rw [← hp]; ring
  · have hsum : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    have hdiff : Real.exp (-4) * Real.exp (-1) = Real.exp (-5) := by
      rw [← Real.exp_add]; norm_num
    rw [mul_assoc, mul_sub (Real.exp (-4)), hsum, hdiff, mul_sub]
private def clip (a : ℝ) (z : WithTop ℝ) : ℝ := min 1 (max 0 (z.untopD (a + 1) - a))
private theorem continuous_clip (a : ℝ) : Continuous (clip a) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = ⊤
  · subst z
    apply (continuousAt_const (y := (1 : ℝ))).congr
    filter_upwards
      [Ioi_mem_nhds (show ((a + 1 : ℝ) : WithTop ℝ) < ⊤ from WithTop.coe_lt_top _)] with w hw
    induction w using WithTop.recTopCoe with
    | top => norm_num [clip]
    | coe y =>
      have h : 1 ≤ y - a := by linarith [(WithTop.coe_lt_coe.mp hw).le]
      exact (min_eq_left (h.trans (le_max_right _ _))).symm
  · exact continuousAt_const.min
      (continuousAt_const.max ((WithTop.tendsto_untopD (a + 1) hz).sub continuousAt_const))
private def composePath {T : ℝ} (f : WithTop ℝ → ℝ) (hf : Continuous f)
    (p : AbsorbedPath T) : D T ℝ :=
  ⟨fun t => f (p.1 t), p.2.1.continuous_comp hf⟩
private theorem measurable_composePath {T : ℝ} (hT : 0 ≤ T) (f : WithTop ℝ → ℝ)
    (hf : Continuous f) : Measurable (composePath (T := T) f hf) := by
  have hm := measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ)
    (S := univ) dense_univ hT (mem_univ _)
  rw [measurable_iff_comap_le]; change MeasurableSpace.comap (composePath (T := T) f hf)
    (inferInstance : MeasurableSpace (D T ℝ)) ≤
      (inferInstance : MeasurableSpace (AbsorbedPath T))
  rw [hm]; rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t; rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro _
  rw [MeasurableSpace.comap_comp]; exact (hf.measurable.comp ((measurable_pi_apply t).comp
    measurable_subtype_coe)).comap_le
private def clippedPath {T : ℝ} (a : ℝ) (p : AbsorbedPath T) : D T ℝ :=
  composePath (clip a) (continuous_clip a) p
private theorem measurable_clippedPath {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    Measurable (clippedPath (T := T) a) :=
  measurable_composePath hT _ (continuous_clip a)
private theorem clippedPath_eval {T : ℝ} (p : AbsorbedPath T)
    (hp : ∀ t, p.1 t = 0 ∨ p.1 t = 1) :
    ∀ t, clippedPath 0 p t = (p.1 t).recTopCoe 0 id := by
  intro t; change clip 0 (p.1 t) = (p.1 t).recTopCoe 0 id
  rcases hp t with h | h
  · rw [h]
    change clip 0 ((0 : ℝ) : WithTop ℝ) = 0; norm_num [clip]
  · rw [h]
    change clip 0 ((1 : ℝ) : WithTop ℝ) = 1; norm_num [clip]
private theorem coe_eq_of_clip_midpoint (x : ℝ) (z : WithTop ℝ)
    (h : clip (x - 1 / 2) z = 1 / 2) : z = (x : WithTop ℝ) := by
  induction z using WithTop.recTopCoe with
  | top => norm_num [clip] at h
  | coe y =>
    change min 1 (max 0 (y - (x - 1 / 2))) = 1 / 2 at h
    have hlt : min 1 (max 0 (y - (x - 1 / 2))) < 1 := by rw [h]; norm_num
    rw [min_eq_right (by
      by_contra hn
      rw [min_eq_left (le_of_not_ge hn)] at hlt
      exact (lt_irrefl _) hlt)] at h
    have hy : 0 ≤ y - (x - 1 / 2) := by
      by_contra hn
      rw [max_eq_left (le_of_not_ge hn)] at h
      norm_num at h
    rw [max_eq_right hy] at h
    exact congrArg (fun y : ℝ => (y : WithTop ℝ)) (by linarith)

private theorem ae_canonicalChain_initial (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκ : IsMarkovKernel κ) (x : WithTop ℝ) :
    ∀ᵐ z ∂canonicalChainLaw κ hκ x, z 0 = x := by
  let _ := hκ; let e (z : Finset.Iic 0 → WithTop ℝ) := z ⟨0, by simp⟩
  have he : Measurable e := measurable_pi_apply _
  have hm : (canonicalChainLaw κ hκ x).map (fun z => z 0) = Measure.dirac x := by
    change (canonicalChainLaw κ hκ x).map (e ∘ Preorder.frestrictLe 0) = _
    rw [← Measure.map_map he (measurable_frestrictLe 0)]
    unfold canonicalChainLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self]
    simp only [Kernel.id, Measure.deterministic_comp_eq_map, Measure.map_id]
    rw [Measure.map_map he (MeasurableEquiv.piUnique _).symm.measurable,
      Measure.map_dirac' (he.comp (MeasurableEquiv.piUnique _).symm.measurable)]
    rfl
  have hsingle : MeasurableSet {z : WithTop ℝ | z = x} := measurableSet_singleton x
  have hev : Measurable (fun z : ℕ → WithTop ℝ => z 0) := measurable_pi_apply 0
  apply (ae_map_iff hev.aemeasurable hsingle).mp
  rw [hm, ae_dirac_eq]; simp
private noncomputable def twoStateRateKernel (a b : Measure ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_singleton 0) (Kernel.const ℝ a)
    (Kernel.piecewise (measurableSet_singleton 1) (Kernel.const ℝ b) 0)
private theorem twoStateRateKernel_apply (a b : Measure ℝ) (x : ℝ) :
    twoStateRateKernel a b x = if x = 0 then a else if x = 1 then b else 0 := by
  simp [twoStateRateKernel, Kernel.piecewise_apply]
private noncomputable def asymmetricRateKernel : Kernel ℝ ℝ :=
  twoStateRateKernel ((2 : ℝ≥0∞) • Measure.dirac 1) ((3 : ℝ≥0∞) • Measure.dirac 0)
private theorem normalized_real_avoids_top (J : Kernel ℝ ℝ) (y : ℝ) :
    normalizedJumpHoldKernel J (y : WithTop ℝ) {⊤} = 0 := by
  change (if J y univ = 0 then Measure.dirac (y : WithTop ℝ)
    else (J y univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))) {⊤} = 0
  split_ifs
  · simp
  · rw [Measure.smul_apply, Measure.map_apply WithTop.measurable_coe (measurableSet_singleton _)]
    simp [show (fun r : ℝ => (r : WithTop ℝ)) ⁻¹' {⊤} = ∅ by ext r; simp]

private theorem measurable_jumpHoldRate (J : Kernel ℝ ℝ) : Measurable (jumpHoldRate J) := by
  have he : jumpHoldRate J = ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => 0)
      (fun y => J (y.untopD 0) univ) := by
    funext y
    induction y using WithTop.recTopCoe with
    | top => simp [jumpHoldRate]
    | coe y => simp [jumpHoldRate]
  rw [he]; exact measurable_const.piecewise (measurableSet_singleton _)
    ((Kernel.measurable_coe J MeasurableSet.univ).comp (WithTop.measurable_untopD _))
private theorem ae_chain_occupied (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκ : IsMarkovKernel κ) {S : Set (WithTop ℝ)} (hS : MeasurableSet S)
    (hx : (0 : WithTop ℝ) ∈ S) (hs : ∀ y ∈ S, ∀ᵐ z ∂κ y, z ∈ S) :
    ∀ᵐ z ∂canonicalChainLaw κ hκ 0, ∀ n, z n ∈ S := by
  let _ := hκ; let Q := canonicalChainLaw κ hκ 0
  let η (n : ℕ) := κ.comap (fun u : Finset.Iic n → WithTop ℝ => u ⟨n, by simp⟩)
    (measurable_pi_apply _)
  let : ∀ n, IsMarkovKernel (η n) := fun n => by dsimp [η]; infer_instance
  let _ := isProbabilityMeasure_canonicalChainLaw κ hκ 0; apply ae_all_iff.mpr
  intro n; induction n with
  | zero => filter_upwards [ae_canonicalChain_initial κ hκ 0] with z hz using hz ▸ hx
  | succ n ih =>
    let p (z : ℕ → WithTop ℝ) := (frestrictLe n z, z (n + 1))
    have hp : Measurable p := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    have hmap : Q.map p = Q.map (frestrictLe n) ⊗ₘ η n :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    apply (ae_map_iff hp.aemeasurable (hS.preimage measurable_snd)).mp
    rw [hmap]; apply Measure.ae_compProd_of_ae_ae (hS.preimage measurable_snd)
    have hlast : ∀ᵐ u ∂Q.map (frestrictLe n), u ⟨n, by simp⟩ ∈ S :=
      (ae_map_iff (measurable_frestrictLe _).aemeasurable
        (hS.preimage (measurable_pi_apply _))).mpr ih
    filter_upwards [hlast] with u hu; exact hs _ hu
private theorem normalized_twoState_occupied (J : Kernel ℝ ℝ)
    (hs : ∀ y, J y ({0, 1} : Set ℝ)ᶜ = 0) (y : WithTop ℝ)
    (hy : y ∈ ({0, 1} : Set (WithTop ℝ))) :
    ∀ᵐ z ∂normalizedJumpHoldKernel J y, z ∈ ({0, 1} : Set (WithTop ℝ)) := by
  have hy' : ∃ r : ℝ, y = (r : WithTop ℝ) := by
    rcases (show y = 0 ∨ y = 1 by simpa using hy) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨r, rfl⟩ := hy'; rw [ae_iff]
  let S : Set (WithTop ℝ) := {0, 1}
  have hS : MeasurableSet S := ((Set.finite_singleton (1 : WithTop ℝ)).insert 0).measurableSet
  change (if J r univ = 0 then Measure.dirac (r : WithTop ℝ)
    else (J r univ)⁻¹ • (J r).map (fun v : ℝ => (v : WithTop ℝ))) Sᶜ = 0
  split_ifs
  · rw [Measure.dirac_apply' _ hS.compl, Set.indicator_of_notMem (not_not_intro hy)]
  · rw [Measure.smul_apply, Measure.map_apply WithTop.measurable_coe hS.compl]
    have he : (fun v : ℝ => (v : WithTop ℝ)) ⁻¹' Sᶜ = ({0, 1} : Set ℝ)ᶜ := by
      ext v
      simp [S, ← WithTop.coe_zero, ← WithTop.coe_one]
    simp [he, hs]
private theorem ae_unitClocks_unbounded : ∀ᵐ c ∂unitExponentialLaw,
    (∀ i, 0 < c i) ∧ Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, c i) atTop atTop := by
  let ν : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  change ∀ᵐ c ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)), _
  have hm (i : ℕ) : Measurable (fun c : ℕ → ℝ => c i) := measurable_pi_apply _
  filter_upwards [BGW.Probability.ae_forall_pos_of_exponential _ _ (fun _ => 1) hm
    (BGW.Probability.RealWalk.map_coord ν),
    BGW.Probability.ae_tendsto_sum_atTop_of_iIndepFun_exponential _ _ (fun _ => 1) hm
      (BGW.Probability.RealWalk.iIndepFun_coord ν) (BGW.Probability.RealWalk.map_coord ν)
      (fun _ => one_pos) (by simp [summable_const_iff])] with c h h'
  exact ⟨h, h'⟩

private theorem twoState_transport (J : Kernel ℝ ℝ) (hbound : ∀ y, J y univ ≤ 4)
    (hs : ∀ y, J y ({0, 1} : Set ℝ)ᶜ = 0) (T : ℝ≥0) :
    let κ := normalizedJumpHoldKernel J
    let hκ := isMarkovKernel_normalizedJumpHoldKernel J
      (fun y => ne_top_of_le_ne_top (by simp) (hbound y))
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ 0, ∀ t,
        (F w).1 t = minimalPathValue w.1 (jumpHoldRate J) w.2 t.1) ∧
      (∀ᵐ p ∂pathLaw κ hκ 0 F, ∀ t, p.1 t ∈ ({0, 1} : Set (WithTop ℝ))) ∧
      ∀ᵐ p ∂pathLaw κ hκ 0 F, ∀ t, clippedPath 0 p t = (p.1 t).recTopCoe 0 id := by
  let κ := normalizedJumpHoldKernel J; let hκ := isMarkovKernel_normalizedJumpHoldKernel J
    (fun y => ne_top_of_le_ne_top (by simp) (hbound y))
  let _ := hκ; obtain ⟨F, hF, hFeval⟩ := exists_regularized_jumpHold κ (jumpHoldRate J)
    (measurable_jumpHoldRate J) (normalized_real_avoids_top J)
    (fun _ => ⟨4, fun y _ => hbound y⟩) 0 T
  refine ⟨F, hF, hFeval, ?_⟩
  let S : Set (WithTop ℝ) := {0, 1}
  have hS : MeasurableSet S := ((Set.finite_singleton (1 : WithTop ℝ)).insert 0).measurableSet
  let _ := isProbabilityMeasure_unitExponentialLaw
  have hz := (Measure.quasiMeasurePreserving_fst (ν := unitExponentialLaw)).ae
    (ae_chain_occupied κ hκ hS (by simp [S]) (normalized_twoState_occupied J hs))
  have hc := (Measure.quasiMeasurePreserving_snd
    (μ := canonicalChainLaw κ hκ (0 : WithTop ℝ))).ae ae_unitClocks_unbounded
  have hOcc : ∀ᵐ p ∂pathLaw κ hκ 0 F, ∀ t, p.1 t ∈ S := by
    let d (z : WithTop ℝ) := min |clip (-1 / 2) z - 1 / 2| |clip (1 / 2) z - 1 / 2|
    have hd : Continuous d :=
      (((continuous_clip _).sub continuous_const).abs).min
        (((continuous_clip _).sub continuous_const).abs)
    have hzero (z : WithTop ℝ) : d z = 0 ↔ z ∈ S := by
      constructor
      · intro hz
        rcases min_choice |clip (-1 / 2) z - 1 / 2| |clip (1 / 2) z - 1 / 2| with h | h
        · have hx : clip (-1 / 2) z = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp (h.symm.trans hz))
          have he := coe_eq_of_clip_midpoint 0 z (by
            convert hx using 2
            norm_num)
          simp [S, he]
        · have hx : clip (1 / 2) z = 1 / 2 := sub_eq_zero.mp (abs_eq_zero.mp (h.symm.trans hz))
          have he := coe_eq_of_clip_midpoint 1 z (by
            convert hx using 2
            norm_num)
          simp [S, he]
      · intro hz
        rcases (show z = 0 ∨ z = 1 by simpa [S] using hz) with rfl | rfl <;>
          norm_num [d, clip, ← WithTop.coe_zero, ← WithTop.coe_one]
    have hm : MeasurableSet {p : AbsorbedPath (T : ℝ) | ∀ t, p.1 t ∈ S} := by
      rw [show {p : AbsorbedPath (T : ℝ) | ∀ t, p.1 t ∈ S} =
          {p | composePath d hd p = uniformizedConstantPath T 0} by
        ext p
        constructor
        · intro h
          apply BGW.Skorokhod.ext
          intro t; exact (hzero (p.1 t)).2 (h t)
        · intro h t
          exact (hzero (p.1 t)).1 (congrArg (fun z : D (T : ℝ) ℝ => z t) h)]
      exact measurableSet_eq_fun (measurable_composePath T.coe_nonneg _ hd) measurable_const
    change ∀ᵐ p ∂(sourceLaw κ hκ 0).map F, _; apply (ae_map_iff hF.aemeasurable hm).mpr
    filter_upwards [hFeval, hz, hc] with w hw hz hc t; rw [hw t]
    have hrate (z : WithTop ℝ) : jumpHoldRate J z ≤ 4 := by
      induction z using WithTop.recTopCoe with
      | top => simp [jumpHoldRate]
      | coe z => exact hbound z
    obtain ⟨k, hk⟩ := (eventually_atTop.1 ((tendsto_atTop.1 hc.2) ((T : ℝ) * 4 + 1)))
    have hsum : ENNReal.ofReal (∑ i ∈ Finset.range (k + 1), w.2 i) =
        ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal (w.2 i) :=
      ENNReal.ofReal_sum_of_nonneg (fun i _ => (hc.1 i).le)
    have hblock : ENNReal.ofReal (t : ℝ) < jumpTime w.1 (jumpHoldRate J) w.2 (k + 1) := by
      calc
        _ < ENNReal.ofReal ((∑ i ∈ Finset.range (k + 1), w.2 i) / 4) := by
          apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2.1).2
          have hk' := hk (k + 1) k.le_succ; linarith [t.2.2]
        _ = ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal (w.2 i) / 4 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), hsum, ENNReal.sum_div]; norm_num
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _; exact ENNReal.div_le_div_left (hrate (w.1 i)) _
    classical
    rw [minimalPathValue, dite_eq_left ⟨k, hblock⟩]; exact hz _
  refine ⟨hOcc, ?_⟩
  filter_upwards [hOcc] with p hp; exact clippedPath_eval p (fun t => by simpa [S] using hp t)
private theorem asymmetric_rate_bound (y : ℝ) : asymmetricRateKernel y univ ≤ 4 := by
  by_cases h₀ : y = 0 <;> by_cases h₁ : y = 1 <;>
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply, h₀, h₁, Measure.smul_apply]
private theorem asymmetric_rate_support (y : ℝ) :
    asymmetricRateKernel y ({0, 1} : Set ℝ)ᶜ = 0 := by
  by_cases h₀ : y = 0 <;> by_cases h₁ : y = 1 <;>
    simp [asymmetricRateKernel, twoStateRateKernel_apply, h₀, h₁, Measure.smul_apply]
private theorem measurable_sample_real_consumer {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {τ : Ω → Icc (0 : ℝ) T} (hτ : Measurable τ)
    {X : Icc (0 : ℝ) T → Ω → ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    Measurable (fun ω => X (τ ω) ω) := by
  let σ (n : ℕ) (ω : Ω) := BGW.Skorokhod.dyadicRightTime hT n (τ ω)
  apply measurable_of_tendsto_metrizable (f := fun n ω => X (σ n ω) ω)
  · intro n
    let S := range (BGW.Skorokhod.dyadicRightTime hT n)
    let _ : Countable S := BGW.Skorokhod.countable_range_dyadicRightTime hT n
    have hσ := (BGW.Skorokhod.measurable_dyadicRightTime hT n).comp hτ; intro U hU
    have he : (fun ω => X (σ n ω) ω) ⁻¹' U =
        ⋃ s : S, {ω | σ n ω = s.1} ∩ X s.1 ⁻¹' U := by
      ext ω
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨⟨σ n ω, ⟨τ ω, rfl⟩⟩, rfl, h⟩
      · intro h
        obtain ⟨s, hs, hX⟩ := mem_iUnion.mp h; change X (σ n ω) ω ∈ U
        rw [show σ n ω = s.1 from hs]; exact hX
    rw [he]
    exact MeasurableSet.iUnion fun s => (hσ (measurableSet_singleton s.1)).inter (hm s.1 hU)
  · apply tendsto_pi_nhds.mpr
    intro ω; apply (continuousWithinAt_Ioi_iff_Ici.mp (hr ω (τ ω))).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨BGW.Skorokhod.tendsto_dyadicRightTime hT _,
      Filter.Eventually.of_forall fun n => BGW.Skorokhod.le_dyadicRightTime hT n _⟩
private theorem measurable_sample_withTop_consumer {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {τ : Ω → Icc (0 : ℝ) T} (hτ : Measurable τ)
    {X : Icc (0 : ℝ) T → Ω → WithTop ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    Measurable (fun ω => X (τ ω) ω) := by
  apply measurable_of_Ioi
  intro b; induction b with
  | top => simp
  | coe b =>
    let clip (z : WithTop ℝ) := (min z ((b + 1 : ℝ) : WithTop ℝ)).untopD 0
    have hc : Continuous clip := by
      apply (WithTop.continuousOn_untopD 0).comp_continuous
        (continuous_id.min continuous_const)
      intro z; exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right z _)
    have he (z : WithTop ℝ) : (b : WithTop ℝ) < z ↔ b < clip z := by
      induction z with
      | top =>
        simp only [WithTop.coe_lt_top, clip, min_eq_right le_top, WithTop.untopD_coe, true_iff]
        linarith
      | coe x =>
        dsimp only [clip]
        rw [← WithTop.coe_min, WithTop.untopD_coe, lt_min_iff, WithTop.coe_lt_coe]
        exact (and_iff_left (by linarith : b < b + 1)).symm
    have hclip := measurable_sample_real_consumer hT hτ
      (fun t => hc.measurable.comp (hm t))
      (fun ω => (hr ω).continuous_comp hc)
    have hs : (fun ω => X (τ ω) ω) ⁻¹' Ioi (b : WithTop ℝ) =
        (fun ω => clip (X (τ ω) ω)) ⁻¹' Ioi b := by
      ext ω
      exact he (X (τ ω) ω)
    rw [hs]; exact hclip measurableSet_Ioi
private noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x - 1|)
private theorem tent_test : IsCompensatedTest tent := by
  apply IsCompensatedTest.of_continuous (by unfold tent; fun_prop)
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) ?_
  intro x hx; have h : 1 ≤ |x - 1| := by
    rcases lt_or_ge x 0 with h | h
    · have hh : x - 1 ≤ 0 := by linarith
      rw [abs_of_nonpos hh]; linarith
    · have hh : 2 < x := lt_of_not_ge fun hx' => hx ⟨h, hx'⟩
      rw [abs_of_nonneg (by linarith)]; linarith
  exact max_eq_left (sub_nonpos.mpr h)
private theorem asymmetric_generator_zero :
    generator (normalizedJumpHoldKernel asymmetricRateKernel)
      (jumpHoldRate asymmetricRateKernel) tent ((0 : ℝ) : WithTop ℝ) = 2 := by
  have hq : jumpHoldRate asymmetricRateKernel ((0 : ℝ) : WithTop ℝ) = 2 := by
    change asymmetricRateKernel 0 univ = 2
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
  have hrow : normalizedJumpHoldKernel asymmetricRateKernel ((0 : ℝ) : WithTop ℝ) =
      Measure.dirac ((1 : ℝ) : WithTop ℝ) := by
    change (if asymmetricRateKernel 0 univ = 0 then Measure.dirac ((0 : ℝ) : WithTop ℝ)
      else (asymmetricRateKernel 0 univ)⁻¹ •
        (asymmetricRateKernel 0).map (fun r : ℝ => (r : WithTop ℝ))) = _
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
    rw [Measure.map_smul, Measure.map_dirac' WithTop.measurable_coe, ← smul_assoc]
    · change ((2 : ℝ≥0∞)⁻¹ * 2) • Measure.dirac ((1 : ℝ) : WithTop ℝ) = _
      change ((2 : ℝ≥0∞)⁻¹ * 2) • Measure.dirac ((1 : ℝ) : WithTop ℝ) =
        Measure.dirac ((1 : ℝ) : WithTop ℝ)
      rw [ENNReal.inv_mul_cancel (a := 2) (by norm_num) (by simp), one_smul]
    · exact WithTop.measurable_coe.aemeasurable
  change (jumpHoldRate asymmetricRateKernel ((0 : ℝ) : WithTop ℝ)).toReal *
    ((∫ y, BGW.Probability.JumpHold.extend tent y ∂normalizedJumpHoldKernel asymmetricRateKernel
      ((0 : ℝ) : WithTop ℝ)) - tent 0) = 2
  rw [hq, hrow, integral_dirac]; change 2 * (tent 1 - tent 0) = 2
  norm_num [tent]
private theorem asymmetric_generator_one :
    generator (normalizedJumpHoldKernel asymmetricRateKernel)
      (jumpHoldRate asymmetricRateKernel) tent ((1 : ℝ) : WithTop ℝ) = -3 := by
  have hq : jumpHoldRate asymmetricRateKernel ((1 : ℝ) : WithTop ℝ) = 3 := by
    change asymmetricRateKernel 1 univ = 3
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
  have hrow : normalizedJumpHoldKernel asymmetricRateKernel ((1 : ℝ) : WithTop ℝ) =
      Measure.dirac ((0 : ℝ) : WithTop ℝ) := by
    change (if asymmetricRateKernel 1 univ = 0 then Measure.dirac ((1 : ℝ) : WithTop ℝ)
      else (asymmetricRateKernel 1 univ)⁻¹ •
        (asymmetricRateKernel 1).map (fun r : ℝ => (r : WithTop ℝ))) = _
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
    rw [Measure.map_smul, Measure.map_dirac' WithTop.measurable_coe, ← smul_assoc]
    · change ((3 : ℝ≥0∞)⁻¹ * 3) • Measure.dirac ((0 : ℝ) : WithTop ℝ) = _
      change ((3 : ℝ≥0∞)⁻¹ * 3) • Measure.dirac ((0 : ℝ) : WithTop ℝ) =
        Measure.dirac ((0 : ℝ) : WithTop ℝ)
      rw [ENNReal.inv_mul_cancel (a := 3) (by norm_num) (by simp), one_smul]
    · exact WithTop.measurable_coe.aemeasurable
  change (jumpHoldRate asymmetricRateKernel ((1 : ℝ) : WithTop ℝ)).toReal *
    ((∫ y, BGW.Probability.JumpHold.extend tent y ∂normalizedJumpHoldKernel asymmetricRateKernel
      ((1 : ℝ) : WithTop ℝ)) - tent 1) = -3
  rw [hq, hrow, integral_dirac]; change 3 * (tent 0 - tent 1) = -3
  norm_num [tent]
open BGW.Probability.RealWalk
private noncomputable def clockDistribution : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local instance : IsProbabilityMeasure uniformizedClockLaw :=
  isProbabilityMeasure_uniformizedClockLaw
private theorem clockLaw_ae_pos : ∀ᵐ c ∂uniformizedClockLaw, ∀ i, 0 < c i :=
  ae_unitClocks_unbounded.mono fun _ h => h.1
private theorem clockLaw_head_tail :
    uniformizedClockLaw.map (fun z => (z 0, shift 1 z)) =
      (expMeasure 1).prod uniformizedClockLaw := by
  have h : IndepFun (fun z => z 0) (shift 1) uniformizedClockLaw :=
    (indepFun_prefix_shift clockDistribution 1).comp (measurable_pi_apply (0 : Fin 1))
      measurable_id
  rw [h.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_shift _).aemeasurable]
  change ((iidLaw clockDistribution : Measure (ℕ → ℝ)).map (fun f => f 0)).prod
    ((iidLaw clockDistribution : Measure (ℕ → ℝ)).map (shift 1)) = _
  rw [map_coord clockDistribution, iidLaw_map_shift]; rfl
-- The scalar clock calculation also appears in UniformizationAuxCylinderClock.
private theorem first_count_mass (q : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x in Iic a, ENNReal.ofReal (Real.exp (-(a - x)))
      ∂uniformizedClockLaw.map (fun z => partialSum z q)) =
      poissonMeasure a.toNNReal {q} := by
  classical
  let F (q : ℕ) (t : ℝ) :=
    ∫⁻ z, (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
      (partialSum z q) ∂uniformizedClockLaw
  have hF (q : ℕ) (t : ℝ) :
      (∫⁻ x in Iic t, ENNReal.ofReal (Real.exp (-(t - x)))
        ∂uniformizedClockLaw.map (fun z => partialSum z q)) = F q t := by
    rw [← lintegral_indicator measurableSet_Iic,
      lintegral_map (Measurable.indicator (by fun_prop) measurableSet_Iic)
        (measurable_partialSum _)]
  rw [hF]; have hnonneg (q : ℕ) : ∀ᵐ z ∂uniformizedClockLaw, 0 ≤ partialSum z q := by
    filter_upwards [clockLaw_ae_pos] with z hz; exact Finset.sum_nonneg fun i _ => (hz i).le
  have hzero (q : ℕ) {t : ℝ} (ht : t < 0) : F q t = 0 := by
    have hfun : (fun z : ℕ → ℝ =>
        (Iic t).indicator (fun s => ENNReal.ofReal (Real.exp (-(t - s))))
          (partialSum z q)) =ᵐ[uniformizedClockLaw] (fun _ => 0) := by
      filter_upwards [hnonneg q] with z hz
      exact indicator_of_notMem (s := Iic t) (not_le.mpr (ht.trans_le hz)) _
    exact (lintegral_congr_ae hfun).trans (by simp)
  induction q generalizing a with
  | zero =>
      simp [F, partialSum, ha, poissonMeasure_singleton]
  | succ q ih =>
      have hm (z : ℕ → ℝ) : partialSum z (q + 1) = z 0 + partialSum (shift 1 z) q := by
        rw [Nat.add_comm q 1, partialSum_add]; simp [partialSum, blockSum_eq_partialSum_shift]
      let f (p : ℝ × (ℕ → ℝ)) :=
        (Iic a).indicator (fun s => ENNReal.ofReal (Real.exp (-(a - s))))
          (p.1 + partialSum p.2 q)
      have hf : Measurable f := by
        exact ((show Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(a - s)))) by
          fun_prop).indicator measurableSet_Iic).comp
          (measurable_fst.add ((measurable_partialSum _).comp measurable_snd))
      have hp : Measurable (fun z => (z 0, shift 1 z)) :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun i => measurable_pi_apply (1 + i))
      have hdecomp : F (q + 1) a = ∫⁻ x, F q (a - x) ∂expMeasure 1 := by
        simp only [F, hm]; change ∫⁻ z, f (z 0, shift 1 z) ∂uniformizedClockLaw = _
        rw [← lintegral_map hf hp, clockLaw_head_tail, lintegral_prod f hf.aemeasurable]
        apply lintegral_congr
        intro x; apply lintegral_congr
        intro z; change (Iic a).indicator _ (x + partialSum z q) =
          (Iic (a - x)).indicator _ (partialSum z q)
        simp only [Set.indicator, mem_Iic]
        have hc : x + partialSum z q ≤ a ↔ partialSum z q ≤ a - x := by
          constructor <;> intro h <;> linarith
        have he : a - (x + partialSum z q) = (a - x) - partialSum z q := by ring
        simp only [hc, he]
      rw [hdecomp]; have hmeas : Measurable (fun x => F q (a - x)) := by
        let h (p : ℝ × (ℕ → ℝ)) :=
          (if partialSum p.2 q ≤ a - p.1 then
            ENNReal.ofReal (Real.exp (-((a - p.1) - partialSum p.2 q))) else 0)
        have hmeas : Measurable h :=
          Measurable.ite
            (measurableSet_le ((measurable_partialSum _).comp measurable_snd)
              (measurable_const.sub measurable_fst))
            (Real.measurable_exp.comp (((measurable_const.sub measurable_fst).sub
              ((measurable_partialSum _).comp measurable_snd)).neg)).ennreal_ofReal
            measurable_const
        exact hmeas.lintegral_prod_right'
      change (∫⁻ x, F q (a - x) ∂volume.withDensity (exponentialPDF 1)) = _
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_exponentialPDF 1) hmeas]
      have heq : (fun x : ℝ => exponentialPDF 1 x * F q (a - x)) =
          (Icc 0 a).indicator (fun x =>
            ENNReal.ofReal (Real.exp (-a) / q.factorial * (a - x) ^ q)) := by
        funext x
        by_cases hx : 0 ≤ x
        · by_cases hxa : x ≤ a
          · have hax : 0 ≤ a - x := sub_nonneg.mpr hxa
            rw [ih hax, indicator_of_mem (show x ∈ Icc 0 a from ⟨hx, hxa⟩),
              exponentialPDF_of_nonneg hx,
              poissonMeasure_singleton, Real.coe_toNNReal _ hax, one_mul, one_mul,
              ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
            congr 1
            rw [show Real.exp (-x) * (Real.exp (-(a - x)) * (a - x) ^ q / q.factorial) =
                (Real.exp (-x) * Real.exp (-(a - x))) / q.factorial * (a - x) ^ q by ring,
              ← Real.exp_add]
            ring_nf
          · rw [hzero q (sub_neg.mpr (lt_of_not_ge hxa)), mul_zero,
              indicator_of_notMem (fun h => hxa h.2)]
        · rw [exponentialPDF_of_neg (lt_of_not_ge hx), zero_mul,
            indicator_of_notMem (fun h => hx h.1)]
      rw [show (exponentialPDF 1 * fun x => F q (a - x)) =
          (fun x => exponentialPDF 1 x * F q (a - x)) from rfl, heq,
        lintegral_indicator measurableSet_Icc]
      have hc : Continuous (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q) :=
        by fun_prop
      have hI : IntegrableOn (fun x : ℝ => Real.exp (-a) / q.factorial * (a - x) ^ q)
          (Icc 0 a) := hc.integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hI]
      · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
          intervalIntegral.integral_const_mul,
          show (∫ x in (0 : ℝ)..a, (a - x) ^ q) =
              a ^ (q + 1) / ((q : ℝ) + 1) by
            rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ q) a,
              sub_self, sub_zero, integral_pow, zero_pow (by omega), sub_zero],
          poissonMeasure_singleton, Real.coe_toNNReal _ ha, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_succ]
        congr 1
        field_simp
      · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := a))]
          with x hx
        exact
          mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hx.2) _)
private theorem map_partialSum_coord (n : ℕ) :
    uniformizedClockLaw.map (fun c => (partialSum c n, c n)) =
      (uniformizedClockLaw.map (fun c => partialSum c n)).prod (expMeasure 1) := by
  have h : IndepFun (fun c => partialSum c n) (fun c => c n) uniformizedClockLaw := by
    change IndepFun _ _ (iidLaw clockDistribution : Measure (ℕ → ℝ))
    have hind := (indepFun_blockSum clockDistribution n 1)
    simpa only [← partialSum_eq_blockSum, show (fun c => blockSum c n 1) =
      (fun c => c n) by funext c; simp [blockSum]] using hind
  rw [h.map_prod_eq_prod_map_map (measurable_partialSum _).aemeasurable
    (measurable_pi_apply _).aemeasurable]
  exact congrArg _ (map_coord clockDistribution n)
private def countInterval (n : ℕ) : Set (ℕ → ℝ) :=
  {c | uniformizedJumpTime c n ≤ 4 ∧ 4 < uniformizedJumpTime c (n + 1)}
private theorem measurable_countInterval (n : ℕ) : MeasurableSet (countInterval n) := by
  have h (k : ℕ) : Measurable (fun c => uniformizedJumpTime c k) := by
    unfold uniformizedJumpTime
    exact ((measurable_partialSum _).comp
      (Measurable.of_eval fun i => measurable_const.max (measurable_pi_apply i))).ennreal_ofReal
  exact (measurableSet_le (h n) measurable_const).inter (measurableSet_lt measurable_const (h _))
private theorem jumpTime_eq_partialSum {c : ℕ → ℝ} (hc : ∀ i, 0 < c i) (k : ℕ) :
    uniformizedJumpTime c k = ENNReal.ofReal (partialSum c k) := by
  have he : (fun i => max 0 (c i)) = c := funext fun i => max_eq_right (hc i).le
  rw [uniformizedJumpTime, he]
private theorem countInterval_mass (n : ℕ) :
    uniformizedClockLaw (countInterval n) = poissonMeasure 4 {n} := by
  let E : Set (ℝ × ℝ) := {p | p.1 ≤ 4 ∧ 4 - p.1 < p.2}
  have hE : MeasurableSet E := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  have hm : Measurable (fun c : ℕ → ℝ => (partialSum c n, c n)) :=
    (measurable_partialSum _).prodMk (measurable_pi_apply _)
  have hEq : countInterval n =ᵐ[uniformizedClockLaw]
      (fun c => (partialSum c n, c n)) ⁻¹' E := by
    filter_upwards [clockLaw_ae_pos] with c hc
    have hs : partialSum c (n + 1) = partialSum c n + c n := by
      exact Finset.sum_range_succ c n
    have h₄ : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
    apply propext
    simp only [countInterval, E, mem_ofPred_eq, mem_preimage, jumpTime_eq_partialSum hc, h₄, hs,
      ENNReal.ofReal_le_ofReal_iff (by norm_num : 0 ≤ (4 : ℝ)),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
    apply and_congr_right
    intro _; constructor <;> intro h <;> linarith
  rw [measure_congr hEq, ← Measure.map_apply hm hE, map_partialSum_coord, Measure.prod_apply hE]
  convert first_count_mass n (a := 4) (by norm_num) using 1
  · rw [← lintegral_indicator measurableSet_Iic]
    apply lintegral_congr
    intro s; by_cases hs : s ≤ 4
    · have hp : Prod.mk s ⁻¹' E = Ioi (4 - s) := by ext u; simp [E, hs]
      rw [hp, expMeasure_Ioi_of_nonneg one_pos (sub_nonneg.mpr hs),
        Set.indicator_of_mem (show s ∈ Iic (4 : ℝ) from hs), one_mul]
    · have hp : Prod.mk s ⁻¹' E = ∅ := by ext u; simp [E, hs]
      rw [hp, measure_empty, Set.indicator_of_notMem (show s ∉ Iic (4 : ℝ) from hs)]
  · norm_num
private theorem monotone_uniformized_ticks (c : ℕ → ℝ) :
    Monotone (uniformizedJumpTime c) := by
  apply monotone_nat_of_le_succ
  intro n; unfold uniformizedJumpTime
  apply ENNReal.ofReal_le_ofReal
  rw [partialSum, partialSum, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (le_max_left _ _)
private theorem ae_has_countInterval :
    ∀ᵐ c ∂uniformizedClockLaw, ∃ n, c ∈ countInterval n := by
  classical
  filter_upwards [show ∀ᵐ c ∂uniformizedClockLaw, _ from ae_unitClocks_unbounded] with c hc
  obtain ⟨k, hk⟩ := eventually_atTop.1 (tendsto_atTop.1 hc.2 (5 : ℝ))
  have h₄ : (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) := by norm_num
  have ex : ∃ n, (4 : ℝ≥0∞) < uniformizedJumpTime c (n + 1) := by
    refine ⟨k, ?_⟩
    rw [jumpTime_eq_partialSum hc.1, h₄]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).2
      ((show (4 : ℝ) < 5 by norm_num).trans_le (hk _ k.le_succ))
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simp [uniformizedJumpTime, partialSum]
  | succ n => exact le_of_not_gt (Nat.find_min ex (by rw [h]; exact n.lt_succ_self))
local instance : IsMarkovKernel (jumpHoldPaddedKernel asymmetricRateKernel 4) :=
  isMarkovKernel_jumpHoldPaddedKernel asymmetricRateKernel (by norm_num) (by simp)
    asymmetric_rate_bound
private noncomputable def asymmetricPadded := jumpHoldPaddedKernel asymmetricRateKernel 4
local instance : IsMarkovKernel asymmetricPadded := by unfold asymmetricPadded; infer_instance
private theorem padded_coeff (a : ℝ) (ha : 0 ≤ a) :
    (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal a = ENNReal.ofReal (a / 4) ∧
      1 - (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal a = ENNReal.ofReal (1 - a / 4) := by
  have h : (4 : ℝ≥0∞)⁻¹ * ENNReal.ofReal a = ENNReal.ofReal (a / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, mul_comm]; norm_num
  refine ⟨h, ?_⟩
  rw [h, ENNReal.ofReal_sub 1 (div_nonneg ha (by norm_num))]; norm_num
private theorem asymmetricPadded_zero : asymmetricPadded 0 =
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  change ((1 - (4 : ℝ≥0∞)⁻¹ * asymmetricRateKernel 0 univ) • Measure.dirac 0 +
    (4 : ℝ≥0∞)⁻¹ • asymmetricRateKernel 0) = _
  have hJ : asymmetricRateKernel 0 = (2 : ℝ≥0∞) • Measure.dirac 1 := by
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
  rw [hJ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    (padded_coeff 2 (by norm_num)).2, (padded_coeff 2 (by norm_num)).1]
  norm_num [ENNReal.ofReal_div_of_pos, add_comm]
private theorem asymmetricPadded_one : asymmetricPadded 1 =
    (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 := by
  change ((1 - (4 : ℝ≥0∞)⁻¹ * asymmetricRateKernel 1 univ) • Measure.dirac 1 +
    (4 : ℝ≥0∞)⁻¹ • asymmetricRateKernel 1) = _
  have hJ : asymmetricRateKernel 1 = (3 : ℝ≥0∞) • Measure.dirac 0 := by
    norm_num [asymmetricRateKernel, twoStateRateKernel_apply]
  rw [hJ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul]
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
    (padded_coeff 3 (by norm_num)).2, (padded_coeff 3 (by norm_num)).1]
  norm_num [ENNReal.ofReal_div_of_pos, add_comm]
private theorem uniformized_chain_step (K : Kernel ℝ ℝ) [IsMarkovKernel K] (n : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (uniformizedChainLaw K 0).map (fun z => z (n + 1)) B =
    ∫⁻ y, K y B ∂(uniformizedChainLaw K 0).map (fun z => z n) := by
  let Q := uniformizedChainLaw K 0; let _ := isProbabilityMeasure_uniformizedChainLaw K 0
  let κ (n : ℕ) := K.comap (fun u : Finset.Iic n → ℝ => u ⟨n, by simp⟩)
    (measurable_pi_apply _)
  let : ∀ n, IsMarkovKernel (κ n) := fun n => by dsimp [κ]; infer_instance
  let p (z : ℕ → ℝ) := (frestrictLe n z, z (n + 1))
  have hp : Measurable p := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  have he : Q.map p = Q.map (frestrictLe n) ⊗ₘ κ n :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  calc
    _ = Q.map p (univ ×ˢ B) := by
      have hm : Measurable (fun z : ℕ → ℝ => z (n + 1)) := measurable_pi_apply _
      rw [Measure.map_apply hm hB,
        Measure.map_apply hp (MeasurableSet.univ.prod hB)]
      congr 1
      ext z
      simp [p]
    _ = _ := by
      rw [he, Measure.compProd_apply_prod MeasurableSet.univ hB, Measure.restrict_univ]
      have hf : Measurable (fun u => κ n u B) := Kernel.measurable_coe _ hB
      have hm : Measurable (fun z : ℕ → ℝ => z n) := measurable_pi_apply _
      rw [lintegral_map hf (measurable_frestrictLe _),
        lintegral_map (Kernel.measurable_coe K hB) hm]
      rfl
private noncomputable def asymmetricTickProbability : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - asymmetricTickProbability n) / 2 + asymmetricTickProbability n / 4
private theorem asymmetricTickProbability_bounds (n : ℕ) :
    0 ≤ asymmetricTickProbability n ∧ asymmetricTickProbability n ≤ 1 := by
  induction n with
  | zero => norm_num [asymmetricTickProbability]
  | succ n ih => rw [asymmetricTickProbability]; constructor <;> linarith [ih.1, ih.2]
private theorem asymmetricTickLaw (n : ℕ) :
    (uniformizedChainLaw asymmetricPadded 0).map (fun z => z n) =
      ENNReal.ofReal (1 - asymmetricTickProbability n) • Measure.dirac 0 +
      ENNReal.ofReal (asymmetricTickProbability n) • Measure.dirac 1 := by
  induction n with
  | zero => rw [uniformizedChainLaw_map_zero]; simp [asymmetricTickProbability]
  | succ n ih =>
    let p := asymmetricTickProbability n; obtain ⟨hp, hp'⟩ := asymmetricTickProbability_bounds n
    change 0 ≤ p at hp; change p ≤ 1 at hp'
    ext B hB
    rw [uniformized_chain_step asymmetricPadded n hB, ih, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ hB),
      lintegral_dirac' _ (Kernel.measurable_coe _ hB), asymmetricPadded_zero, asymmetricPadded_one]
    have h₂ : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have h₃ : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    have h₄ : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
      norm_num [ENNReal.ofReal_div_of_pos]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, asymmetricTickProbability,
      Measure.dirac_apply' _ hB, h₂, h₃, h₄]
    change _ = ENNReal.ofReal (1 - ((1 - p) / 2 + p / 4)) * B.indicator 1 0 +
      ENNReal.ofReal ((1 - p) / 2 + p / 4) * B.indicator 1 1
    have hcombine (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
        ENNReal.ofReal (1 - p) * ENNReal.ofReal a + ENNReal.ofReal p * ENNReal.ofReal b =
          ENNReal.ofReal ((1 - p) * a + p * b) := by
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hp'), ← ENNReal.ofReal_mul hp,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp') ha) (mul_nonneg hp hb)]
    have ha := hcombine (1 / 2) (3 / 4) (by norm_num) (by norm_num)
    have hb := hcombine (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    rw [show 1 - ((1 - p) / 2 + p / 4) = (1 - p) * (1 / 2) + p * (3 / 4) by ring,
      show (1 - p) / 2 + p / 4 = (1 - p) * (1 / 2) + p * (1 / 4) by ring, ← ha, ← hb]
    ring
private theorem asymmetricTick_mass (n : ℕ) :
    (uniformizedChainLaw asymmetricPadded 0) {z | z n = 1} =
      ENNReal.ofReal (2 / 5 * (1 - (-1 / 4) ^ n)) := by
  rw [show {z : ℕ → ℝ | z n = 1} = (fun z => z n) ⁻¹' {1} from rfl,
    ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton 1), asymmetricTickLaw]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply,
    Set.indicator_of_notMem (show (0 : ℝ) ∉ ({1} : Set ℝ) by simp),
    Set.indicator_of_mem (mem_singleton (1 : ℝ)), Pi.one_apply, smul_eq_mul, mul_zero, mul_one,
    zero_add]
  rw [twoStateTickRecurrence asymmetricTickProbability rfl (fun _ => rfl) n]
private theorem asymmetric_uniformized_eval :
    uniformizedPathLaw asymmetricPadded 4 1 0 {p | p ⟨1, by norm_num⟩ = 1} =
      ENNReal.ofReal (2 / 5 * (1 - Real.exp (-5))) := by
  let Q := uniformizedChainLaw asymmetricPadded 0
  let _ := isProbabilityMeasure_uniformizedChainLaw asymmetricPadded 0
  let t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1, by norm_num⟩
  let F (w : (ℕ → ℝ) × (ℕ → ℝ)) := uniformizedPath 1 w.1 w.2 4
  let S : Set (D ((1 : ℝ≥0) : ℝ) ℝ) := {p | p t = 1}
  let R (n : ℕ) : Set ((ℕ → ℝ) × (ℕ → ℝ)) := {z | z n = 1} ×ˢ countInterval n
  have hS : MeasurableSet S := (measurableSet_singleton _).preimage (measurable_eval t)
  have hR (n : ℕ) : MeasurableSet (R n) :=
    ((measurableSet_singleton _).preimage (measurable_pi_apply n)).prod
      (measurable_countInterval n)
  have hdis : Pairwise (Disjoint on R) := by
    intro j k h; apply Set.disjoint_left.mpr
    rintro ⟨z, c⟩ hj hk
    have hj' := (show c ∈ countInterval j from hj.2)
    have hk' := (show c ∈ countInterval k from hk.2); rcases lt_or_gt_of_ne h with h | h
    · exact not_lt_of_ge ((monotone_uniformized_ticks c h).trans hk'.1) hj'.2
    · exact not_lt_of_ge ((monotone_uniformized_ticks c h).trans hj'.1) hk'.2
  have he : F ⁻¹' S =ᵐ[Q.prod uniformizedClockLaw] ⋃ n, R n := by
    filter_upwards [ae_uniformizedPath_eval asymmetricPadded 4 1 0,
      (Measure.quasiMeasurePreserving_snd (μ := Q)).ae ae_has_countInterval] with w hw hex
    have he (n : ℕ) (hn : w.2 ∈ countInterval n) : F w t = w.1 n := by
      rw [show F w t = uniformizedRawValue w.1 w.2 4 t.1 from hw t]
      apply uniformizedRawValue_eq_chain _ _ _ _ n
      · simpa [t] using hn.1
      · simpa [t] using hn.2
    apply propext
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := hex; exact mem_iUnion.mpr ⟨n, ⟨(he n hn).symm.trans hp, hn⟩⟩
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp; exact (he n hn.2).trans hn.1
  change (Q.prod uniformizedClockLaw).map F S = _
  have hm : Measurable F := measurable_uniformizedPath 1 4
  rw [Measure.map_apply hm hS, measure_congr he,
    measure_iUnion hdis hR]
  have hterm (n : ℕ) : (Q.prod uniformizedClockLaw) (R n) =
      ENNReal.ofReal ((Real.exp (-4) * (4 : ℝ) ^ n / n.factorial) *
        (2 / 5 * (1 - (-1 / 4) ^ n))) := by
    change (Q.prod uniformizedClockLaw) ({z : ℕ → ℝ | z n = 1} ×ˢ countInterval n) = _
    rw [Measure.prod_prod, asymmetricTick_mass, countInterval_mass, poissonMeasure_singleton]
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]; rfl
  simp_rw [hterm]
  have hf := asymmetric_poisson_sum
  rw [← ENNReal.ofReal_tsum_of_nonneg _ hf.summable, hf.tsum_eq]; intro n
  rw [← twoStateTickRecurrence asymmetricTickProbability rfl (fun _ => rfl) n]
  exact mul_nonneg (by positivity) (asymmetricTickProbability_bounds n).1
private theorem asymmetric_jumpHold_eval :
    let κ := normalizedJumpHoldKernel asymmetricRateKernel
    let hκ := isMarkovKernel_normalizedJumpHoldKernel asymmetricRateKernel
      (fun y => ne_top_of_le_ne_top (by simp) (asymmetric_rate_bound y))
    let t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1, by norm_num⟩
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((1 : ℝ≥0) : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ 0, ∀ t,
        (F w).1 t = minimalPathValue w.1 (jumpHoldRate asymmetricRateKernel) w.2 t.1) ∧
      ((pathLaw (T := 1) κ hκ 0 F).map (clippedPath 0)) {p | p t = 1} =
        ENNReal.ofReal (2 / 5 * (1 - Real.exp (-5))) := by
  let κ := normalizedJumpHoldKernel asymmetricRateKernel
  let hκ := isMarkovKernel_normalizedJumpHoldKernel asymmetricRateKernel
    (fun y => ne_top_of_le_ne_top (by simp) (asymmetric_rate_bound y))
  let _ := hκ; obtain ⟨F, hF, hFeval, hOcc, hGeval⟩ := twoState_transport asymmetricRateKernel
    asymmetric_rate_bound asymmetric_rate_support 1
  let P := pathLaw κ hκ 0 F
  let a (r : ℝ) := ∫ p, BGW.Probability.JumpHold.extend tent (p.1 (timeClamp 1 r)) ∂P
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_pathLaw κ hκ 0 F
  have hclamp : Measurable (timeClamp (T := 1)) :=
    (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
  have hPathEval : Measurable (fun w : ℝ × AbsorbedPath ((1 : ℝ≥0) : ℝ) =>
      w.2.1 (timeClamp 1 w.1)) :=
    measurable_sample_withTop_consumer
      (X := fun s (w : ℝ × AbsorbedPath ((1 : ℝ≥0) : ℝ)) => w.2.1 s)
      (by norm_num) (hclamp.comp measurable_fst)
      (fun s => ((measurable_pi_apply s).comp measurable_subtype_coe).comp measurable_snd)
      (fun w => w.2.2.1.isRightContinuous)
  have hext : Measurable (BGW.Probability.JumpHold.extend tent) := by
    rw [show BGW.Probability.JumpHold.extend tent =
      ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => 0)
      (fun z => tent (z.untopD 0)) by
      funext z
      induction z using WithTop.recTopCoe with
      | top => simp [BGW.Probability.JumpHold.extend]
      | coe y => rfl]
    exact measurable_const.piecewise (measurableSet_singleton _)
      (tent_test.1.measurable.comp (WithTop.measurable_untopD 0))
  have ha_meas : Measurable a :=
    (hext.comp hPathEval).stronglyMeasurable.integral_prod_right'.measurable
  have htent (x : ℝ) : 0 ≤ tent x ∧ tent x ≤ 1 := by
    exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
  have heval (p : AbsorbedPath ((1 : ℝ≥0) : ℝ)) (s : Icc (0 : ℝ) (1 : ℝ)) :
      0 ≤ BGW.Probability.JumpHold.extend tent (p.1 s) ∧
        BGW.Probability.JumpHold.extend tent (p.1 s) ≤ 1 := by
    induction p.1 s using WithTop.recTopCoe with
    | top => simp [BGW.Probability.JumpHold.extend]
    | coe z => exact htent z
  have hEvalMeas (s : Icc (0 : ℝ) (1 : ℝ)) :
      Measurable (fun p : AbsorbedPath ((1 : ℝ≥0) : ℝ) =>
        BGW.Probability.JumpHold.extend tent (p.1 s)) :=
    hext.comp ((measurable_pi_apply s).comp measurable_subtype_coe)
  have hEvalInt (s : Icc (0 : ℝ) (1 : ℝ)) :
      Integrable (fun p : AbsorbedPath ((1 : ℝ≥0) : ℝ) =>
        BGW.Probability.JumpHold.extend tent (p.1 s)) P := by
    apply Integrable.of_bound (hEvalMeas s).aestronglyMeasurable 1
    exact ae_of_all _ fun p => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (heval p s).1] using (heval p s).2
  have ha_nonneg (r : ℝ) : 0 ≤ a r := integral_nonneg fun p => (heval p _).1
  have ha_le_one (r : ℝ) : a r ≤ 1 := by
    calc
      a r ≤ ∫ _ : AbsorbedPath ((1 : ℝ≥0) : ℝ), 1 ∂P :=
        integral_mono (hEvalInt _) (integrable_const _) fun p => (heval p _).2
      _ = 1 := by
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
          smul_eq_mul, mul_one]
  have hInt (u v : ℝ) : IntervalIntegrable (fun r => 2 - 5 * a r) volume u v :=
    intervalIntegrable_iff.mpr (IntegrableOn.of_bound
      (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_lt_top)
      (measurable_const.sub (measurable_const.mul ha_meas)).aestronglyMeasurable 7
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ha_nonneg r, ha_le_one r]))
  have hgen (r : ℝ) : ∀ᵐ p ∂P,
      generator κ (jumpHoldRate asymmetricRateKernel) tent (p.1 (timeClamp 1 r)) =
        2 - 5 * BGW.Probability.JumpHold.extend tent (p.1 (timeClamp 1 r)) := by
    filter_upwards [hOcc] with p hp
    rcases (show p.1 (timeClamp 1 r) = 0 ∨ p.1 (timeClamp 1 r) = 1 by
      simpa using hp (timeClamp 1 r)) with hz | hz
    · rw [hz]
      have ht : BGW.Probability.JumpHold.extend tent ((0 : ℝ) : WithTop ℝ) = 0 := by
        change tent 0 = 0; norm_num [tent]
      change generator κ (jumpHoldRate asymmetricRateKernel) tent ((0 : ℝ) : WithTop ℝ) =
        2 - 5 * BGW.Probability.JumpHold.extend tent ((0 : ℝ) : WithTop ℝ)
      rw [ht]; simpa [κ] using asymmetric_generator_zero
    · rw [hz]
      have ht : BGW.Probability.JumpHold.extend tent ((1 : ℝ) : WithTop ℝ) = 1 := by
        change tent 1 = 1; norm_num [tent]
      change generator κ (jumpHoldRate asymmetricRateKernel) tent ((1 : ℝ) : WithTop ℝ) =
        2 - 5 * BGW.Probability.JumpHold.extend tent ((1 : ℝ) : WithTop ℝ)
      rw [ht]; convert asymmetric_generator_one using 1
      norm_num [κ, ← WithTop.coe_one]
  have hinner (r : ℝ) :
      (∫ p, generator κ (jumpHoldRate asymmetricRateKernel) tent
        (p.1 (timeClamp 1 r)) ∂P) = 2 - 5 * a r := by
    rw [integral_congr_ae (hgen r)]
    rw [integral_sub (f := fun _ : AbsorbedPath ((1 : ℝ≥0) : ℝ) => (2 : ℝ))
      (g := fun p => 5 * BGW.Probability.JumpHold.extend tent (p.1 (timeClamp 1 r)))
      (integrable_const _) ((hEvalInt _).const_mul 5)]
    rw [integral_const, integral_const_mul]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]; rfl
  have hdyn (t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :
      a t.1 = ∫ r in 0..t.1, (2 - 5 * a r) := by
    have h := integral_generator κ (jumpHoldRate asymmetricRateKernel)
      (measurable_jumpHoldRate asymmetricRateKernel) (normalized_real_avoids_top _)
      (fun _ => ⟨4, fun y _ => asymmetric_rate_bound y⟩) 0 1 F hF hFeval tent tent_test t
    have ht : timeClamp (T := 1) t.1 = t := by
      apply Subtype.ext
      exact (congrArg (max 0) (min_eq_left t.2.2)).trans (max_eq_right t.2.1)
    rw [show tent 0 = 0 by norm_num [tent], sub_zero] at h
    change (∫ p, BGW.Probability.JumpHold.extend tent (p.1 (timeClamp 1 t.1)) ∂P) =
      ∫ r in 0..t.1, (2 - 5 * a r)
    rw [ht, intervalIntegral.integral_of_le t.2.1]; rw [integral_Icc_eq_integral_Ioc] at h
    simpa only [P, κ, hinner] using h
  have ha_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      a t = ∫ r in 0..t, (2 - 5 * a r) := by
    let u : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨t, ht⟩; simpa [u] using hdyn u
  have ha_cont : ContinuousOn a (Icc (0 : ℝ) 1) := by
    have hprim : Continuous (fun t => ∫ r in 0..t, (2 - 5 * a r)) :=
      intervalIntegral.continuous_primitive hInt 0
    exact hprim.continuousOn.congr fun t ht => ha_eq t ht
  have ha_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt a (2 - 5 * a t) (Icc (0 : ℝ) 1) t := by
    have hg : ContinuousOn (fun r => 2 - 5 * a r) (Icc (0 : ℝ) 1) :=
      continuousOn_const.sub (continuousOn_const.mul ha_cont)
    let : Fact (t ∈ Icc (0 : ℝ) 1) := ⟨ht⟩
    have hprim : HasDerivWithinAt (fun u => ∫ r in 0..u, (2 - 5 * a r))
        (2 - 5 * a t) (Icc (0 : ℝ) 1) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (hInt 0 t)
        (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
    exact hprim.congr_of_mem (fun u hu => ha_eq u hu) ht
  let b (t : ℝ) := 2 / 5 * (1 - Real.exp (-5 * t))
  have hb_deriv (t : ℝ) : HasDerivAt b (2 - 5 * b t) t := by
    have he : HasDerivAt (fun r : ℝ => Real.exp (-5 * r))
        (-5 * Real.exp (-5 * t)) t :=
      by
        simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using
          (Real.hasDerivAt_exp (-5 * t)).comp t ((hasDerivAt_id t).const_mul (-5))
    convert ((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (2 / 5) using 1
    dsimp [b]
    ring
  have ha0 : a 0 = 0 := by
    have hz := ha_eq 0 ⟨le_rfl, zero_le_one⟩
    simpa only [intervalIntegral.integral_same] using hz
  let d (t : ℝ) := Real.exp (5 * t) * (a t - b t)
  have hd_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt d 0 (Icc (0 : ℝ) 1) t := by
    have he : HasDerivAt (fun r : ℝ => Real.exp (5 * r))
        (5 * Real.exp (5 * t)) t :=
      by
        simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using
          (Real.hasDerivAt_exp (5 * t)).comp t ((hasDerivAt_id t).const_mul 5)
    convert he.hasDerivWithinAt.mul
      ((ha_deriv t ht).sub (hb_deriv t).hasDerivWithinAt) using 1
    dsimp [d, b]
    ring
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, d t = d 0 :=
    constant_of_derivWithin_zero (fun u hu => (hd_deriv u hu).differentiableWithinAt)
      (fun u hu => by
        have hu' : u ∈ Icc (0 : ℝ) 1 := mem_Icc_of_Ico hu
        exact (hd_deriv u hu').derivWithin (uniqueDiffOn_Icc zero_lt_one u hu'))
  have hab (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a t = b t := by
    have hz : Real.exp (5 * t) * (a t - b t) = 0 := by
      calc
        _ = d t := rfl
        _ = d 0 := hconst t ht
        _ = 0 := by simp [d, b, ha0]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Real.exp_ne_zero _))
  have hmass (t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ)) :
      (P.map (clippedPath 0)) {p | p t = 1} = ENNReal.ofReal (a t.1) := by
    have hS : MeasurableSet {p : D ((1 : ℝ≥0) : ℝ) ℝ | p t = 1} :=
      (measurableSet_singleton _).preimage (measurable_eval t)
    rw [Measure.map_apply (measurable_clippedPath (by norm_num) 0) hS]
    let S : Set (AbsorbedPath ((1 : ℝ≥0) : ℝ)) := {p | p.1 t = 1}
    have he : (clippedPath 0) ⁻¹' {p | p t = 1} =ᵐ[P] S := by
      filter_upwards [hGeval, hOcc] with p hG hp; apply propext
      change (clippedPath 0 p t = (1 : ℝ)) ↔ p.1 t = (1 : WithTop ℝ); rw [hG t]
      rcases (show p.1 t = 0 ∨ p.1 t = 1 by simpa [S] using hp t) with hz | hz
      · rw [hz]
        change (0 : ℝ) = 1 ↔ (0 : WithTop ℝ) = 1
        norm_num [← WithTop.coe_zero, ← WithTop.coe_one]
      · rw [hz]
        change (1 : ℝ) = 1 ↔ (1 : WithTop ℝ) = 1; simp [← WithTop.coe_one]
    rw [measure_congr he]; have hreal : a t.1 = P.real S := by
      have ht : timeClamp (T := 1) t.1 = t := by
        apply Subtype.ext
        exact (congrArg (max 0) (min_eq_left t.2.2)).trans (max_eq_right t.2.1)
      have hSm : MeasurableSet S :=
        (measurableSet_singleton (1 : WithTop ℝ)).preimage
          ((measurable_pi_apply t).comp measurable_subtype_coe)
      change (∫ p, BGW.Probability.JumpHold.extend tent (p.1 (timeClamp 1 t.1)) ∂P) =
        P.real S
      rw [ht, ← integral_indicator_one hSm]; apply integral_congr_ae
      filter_upwards [hOcc] with p hp
      rcases (show p.1 t = 0 ∨ p.1 t = 1 by simpa [S] using hp t) with hz | hz
      · have hpS : p ∉ S := by
          change ¬p.1 t = ((1 : ℝ) : WithTop ℝ); rw [hz]
          norm_num [← WithTop.coe_zero, ← WithTop.coe_one]
        rw [Set.indicator_of_notMem hpS, hz]; change tent 0 = 0
        norm_num [tent]
      · have hpS : p ∈ S := by exact hz
        rw [Set.indicator_of_mem hpS, hz]; change tent 1 = 1
        norm_num [tent]
    rw [hreal, ofReal_measureReal]
  refine ⟨F, hF, hFeval, ?_⟩
  let t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1, by norm_num⟩
  change (P.map (clippedPath 0)) {p | p t = 1} = _; rw [hmass t, hab 1 ⟨zero_le_one, le_rfl⟩]
  norm_num [b]
example :
    let κ := normalizedJumpHoldKernel asymmetricRateKernel
    let hκ := isMarkovKernel_normalizedJumpHoldKernel asymmetricRateKernel
      (fun y => ne_top_of_le_ne_top (by simp) (asymmetric_rate_bound y))
    let t : Icc (0 : ℝ) ((1 : ℝ≥0) : ℝ) := ⟨1, by norm_num⟩
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((1 : ℝ≥0) : ℝ),
      Measurable F ∧
      ((pathLaw (T := 1) κ hκ 0 F).map (clippedPath 0)) {p | p t = 1} =
        ENNReal.ofReal (2 / 5 * (1 - Real.exp (-5))) ∧
      uniformizedPathLaw asymmetricPadded 4 1 0 {p | p t = 1} =
        ENNReal.ofReal (2 / 5 * (1 - Real.exp (-5))) := by
  obtain ⟨F, hF, _, hLaw⟩ := asymmetric_jumpHold_eval
  exact ⟨F, hF, hLaw, asymmetric_uniformized_eval⟩
