/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.UniformizationJumpHold
import BGW.Probability.ExponentialRace
import BGW.Probability.ExponentialSums
import BGW.Probability.JumpHold
import BGW.Skorokhod.MeasurableCylinders
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Narrow calculations for jump-and-hold uniformization

The examples cover a mixed two-state kernel and degenerate zero-rate kernels.
-/

open Filter Function MeasureTheory ProbabilityTheory Preorder Set Topology
open scoped ENNReal NNReal
open BGW.Probability.Feller BGW.Skorokhod
open BGW.Probability (expMeasure_Ioi_of_nonneg measurable_exponentialPDF)
open BGW.Probability.JumpHold


private def clip (a : ℝ) (z : WithTop ℝ) : ℝ := min 1 (max 0 (z.untopD (a + 1) - a))

private theorem continuous_clip (a : ℝ) : Continuous (clip a) := by
  rw [continuous_iff_continuousAt]
  intro z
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
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (composePath (T := T) f hf)
    (inferInstance : MeasurableSpace (D T ℝ)) ≤
      (inferInstance : MeasurableSpace (AbsorbedPath T))
  rw [hm]
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro _
  rw [MeasurableSpace.comap_comp]
  exact (hf.measurable.comp ((measurable_pi_apply t).comp
    measurable_subtype_coe)).comap_le

private def clippedPath {T : ℝ} (a : ℝ) (p : AbsorbedPath T) : D T ℝ :=
  composePath (clip a) (continuous_clip a) p

private theorem measurable_clippedPath {T : ℝ} (hT : 0 ≤ T) (a : ℝ) :
    Measurable (clippedPath (T := T) a) :=
  measurable_composePath hT _ (continuous_clip a)

private theorem clippedPath_eval {T : ℝ} (p : AbsorbedPath T)
    (hp : ∀ t, p.1 t = 0 ∨ p.1 t = 1) :
    ∀ t, clippedPath 0 p t = (p.1 t).recTopCoe 0 id := by
  intro t
  change clip 0 (p.1 t) = (p.1 t).recTopCoe 0 id
  rcases hp t with h | h
  · rw [h]
    change clip 0 ((0 : ℝ) : WithTop ℝ) = 0
    norm_num [clip]
  · rw [h]
    change clip 0 ((1 : ℝ) : WithTop ℝ) = 1
    norm_num [clip]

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

example (C T : ℝ≥0) (x : ℝ) :
    uniformizedPathLaw (Kernel.id : Kernel ℝ ℝ) C T x =
      Measure.dirac (uniformizedConstantPath T x) :=
  uniformizedPathLaw_id C T x

private theorem ae_unitExponential_pos_zero :
    ∀ᵐ clock ∂unitExponentialLaw, 0 < clock 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [ae_iff]
  rw [show {h : ℕ → ℝ | ¬0 < h 0} = (fun h => h 0) ⁻¹' Iic 0 by ext h; simp]
  rw [← Measure.map_apply (measurable_pi_apply 0) measurableSet_Iic,
    unitExponentialLaw, Measure.infinitePi_map_eval, ← ofReal_cdf, cdf_expMeasure_eq one_pos]
  norm_num

private theorem ae_canonicalChain_initial (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκ : IsMarkovKernel κ) (x : WithTop ℝ) :
    ∀ᵐ z ∂canonicalChainLaw κ hκ x, z 0 = x := by
  let _ := hκ
  let e (z : Finset.Iic 0 → WithTop ℝ) := z ⟨0, by simp⟩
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
  rw [hm, ae_dirac_eq]
  simp

private theorem zeroRatePaths (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [hκ : IsMarkovKernel κ]
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (C T : ℝ≥0) (x : ℝ) :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ x,
        ∀ t, (F w).1 t = minimalPathValue w.1 (fun _ => 0) w.2 t.1) ∧
      (∀ᵐ p ∂pathLaw κ hκ x F, ∀ t : Icc (0 : ℝ) (T : ℝ),
        uniformizedConstantPath T x t = (p.1 t).recTopCoe 0 id) ∧
      (pathLaw κ hκ x F).map (fun _ => uniformizedConstantPath T x) =
        uniformizedPathLaw (Kernel.id : Kernel ℝ ℝ) C T x := by
  obtain ⟨F, hF, hFeval⟩ := exists_regularized_jumpHold κ (fun _ => 0) measurable_const
    hfinite (fun _ => ⟨0, by simp⟩) x T
  let _ := isProbabilityMeasure_unitExponentialLaw
  let _ := isProbabilityMeasure_sourceLaw κ hκ x
  have hz : ∀ᵐ w ∂sourceLaw κ hκ x, w.1 0 = (x : WithTop ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_canonicalChain_initial κ hκ x)
  have hc : ∀ᵐ w ∂sourceLaw κ hκ x, 0 < w.2 0 :=
    Measure.quasiMeasurePreserving_snd.ae ae_unitExponential_pos_zero
  have hconst : ∀ᵐ w ∂sourceLaw κ hκ x, F w = ⟨fun _ => (x : WithTop ℝ),
      continuous_const.isCadlag, fun _ _ h _ => h⟩ := by
    filter_upwards [hFeval, hz, hc] with w hw hstart hpos
    apply Subtype.ext
    funext t
    rw [hw]
    classical
    have h₀ : ENNReal.ofReal (t : ℝ) < jumpTime w.1 (fun _ => 0) w.2 (0 + 1) := by
      simp [jumpTime, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hpos)]
    unfold minimalPathValue
    let h : ∃ k, ENNReal.ofReal (t : ℝ) < jumpTime w.1 (fun _ => 0) w.2 (k + 1) :=
      ⟨0, h₀⟩
    rw [dite_eq_left h, Nat.eq_zero_of_le_zero (Nat.find_le h₀)]
    exact hstart
  have hlaw : pathLaw κ hκ x F = Measure.dirac
      (⟨fun _ => (x : WithTop ℝ), continuous_const.isCadlag, fun _ _ h _ => h⟩ :
        AbsorbedPath (T : ℝ)) := by
    rw [pathLaw, Measure.map_congr hconst, Measure.map_const, measure_univ, one_smul]
  refine ⟨F, hF, hFeval, ?_, ?_⟩
  · let H := clippedPath (T := (T : ℝ)) (x - 1 / 2)
    let c := uniformizedConstantPath T (1 / 2)
    have hm : Measurable H := measurable_clippedPath T.coe_nonneg _
    have hh : ∀ᵐ p ∂pathLaw κ hκ x F, H p = c := by
      rw [hlaw]
      apply (ae_dirac_iff (measurableSet_eq_fun hm measurable_const)).2
      apply BGW.Skorokhod.ext
      intro t
      change min 1 (max 0 (x - (x - 1 / 2))) = (1 / 2 : ℝ)
      have hx : x - (x - 1 / 2) = 1 / 2 := by ring
      rw [hx]
      norm_num
    filter_upwards [hh] with p hp t
    have ht : clip (x - 1 / 2) (p.1 t) = 1 / 2 :=
      congrArg (fun f : D (T : ℝ) ℝ => f t) hp
    rw [coe_eq_of_clip_midpoint x _ ht]
    rfl
  · rw [hlaw, Measure.map_dirac' measurable_const, uniformizedPathLaw_id]

example (C T : ℝ≥0) (x : ℝ) :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw Kernel.id inferInstance x,
        ∀ t, (F w).1 t = minimalPathValue w.1 (fun _ => 0) w.2 t.1) ∧
      (∀ᵐ p ∂pathLaw Kernel.id inferInstance x F, ∀ t : Icc (0 : ℝ) (T : ℝ),
        uniformizedConstantPath T x t = (p.1 t).recTopCoe 0 id) ∧
      (pathLaw Kernel.id inferInstance x F).map (fun _ => uniformizedConstantPath T x) =
        uniformizedPathLaw (Kernel.id : Kernel ℝ ℝ) C T x :=
  zeroRatePaths Kernel.id (fun y => by
    change Measure.dirac (y : WithTop ℝ) {⊤} = 0
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    exact fun h => WithTop.coe_ne_top (Set.mem_singleton_iff.mp h)) C T x

private noncomputable def twoStateRateKernel (a b : Measure ℝ) : Kernel ℝ ℝ :=
  Kernel.piecewise (measurableSet_singleton 0) (Kernel.const ℝ a)
    (Kernel.piecewise (measurableSet_singleton 1) (Kernel.const ℝ b) 0)

private theorem twoStateRateKernel_apply (a b : Measure ℝ) (x : ℝ) :
    twoStateRateKernel a b x = if x = 0 then a else if x = 1 then b else 0 := by
  simp [twoStateRateKernel, Kernel.piecewise_apply]

private noncomputable def mixedRateKernel : Kernel ℝ ℝ :=
  twoStateRateKernel (Measure.dirac 0 + Measure.dirac 1) 0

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
  rw [he]
  exact measurable_const.piecewise (measurableSet_singleton _)
    ((Kernel.measurable_coe J MeasurableSet.univ).comp (WithTop.measurable_untopD _))

private theorem ae_chain_occupied (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκ : IsMarkovKernel κ) {S : Set (WithTop ℝ)} (hS : MeasurableSet S)
    (hx : (0 : WithTop ℝ) ∈ S) (hs : ∀ y ∈ S, ∀ᵐ z ∂κ y, z ∈ S) :
    ∀ᵐ z ∂canonicalChainLaw κ hκ 0, ∀ n, z n ∈ S := by
  let _ := hκ
  let Q := canonicalChainLaw κ hκ 0
  let η (n : ℕ) := κ.comap (fun u : Finset.Iic n → WithTop ℝ => u ⟨n, by simp⟩)
    (measurable_pi_apply _)
  let : ∀ n, IsMarkovKernel (η n) := fun n => by dsimp [η]; infer_instance
  let _ := isProbabilityMeasure_canonicalChainLaw κ hκ 0
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => filter_upwards [ae_canonicalChain_initial κ hκ 0] with z hz using hz ▸ hx
  | succ n ih =>
    let p (z : ℕ → WithTop ℝ) := (frestrictLe n z, z (n + 1))
    have hp : Measurable p := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    have hmap : Q.map p = Q.map (frestrictLe n) ⊗ₘ η n :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    apply (ae_map_iff hp.aemeasurable (hS.preimage measurable_snd)).mp
    rw [hmap]
    apply Measure.ae_compProd_of_ae_ae (hS.preimage measurable_snd)
    have hlast : ∀ᵐ u ∂Q.map (frestrictLe n), u ⟨n, by simp⟩ ∈ S :=
      (ae_map_iff (measurable_frestrictLe _).aemeasurable
        (hS.preimage (measurable_pi_apply _))).mpr ih
    filter_upwards [hlast] with u hu
    exact hs _ hu

private theorem normalized_twoState_occupied (J : Kernel ℝ ℝ)
    (hs : ∀ y, J y ({0, 1} : Set ℝ)ᶜ = 0) (y : WithTop ℝ)
    (hy : y ∈ ({0, 1} : Set (WithTop ℝ))) :
    ∀ᵐ z ∂normalizedJumpHoldKernel J y, z ∈ ({0, 1} : Set (WithTop ℝ)) := by
  have hy' : ∃ r : ℝ, y = (r : WithTop ℝ) := by
    rcases (show y = 0 ∨ y = 1 by simpa using hy) with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  obtain ⟨r, rfl⟩ := hy'
  rw [ae_iff]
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
  let κ := normalizedJumpHoldKernel J
  let hκ := isMarkovKernel_normalizedJumpHoldKernel J
    (fun y => ne_top_of_le_ne_top (by simp) (hbound y))
  let _ := hκ
  obtain ⟨F, hF, hFeval⟩ := exists_regularized_jumpHold κ (jumpHoldRate J)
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
          intro t
          exact (hzero (p.1 t)).2 (h t)
        · intro h t
          exact (hzero (p.1 t)).1 (congrArg (fun z : D (T : ℝ) ℝ => z t) h)]
      exact measurableSet_eq_fun (measurable_composePath T.coe_nonneg _ hd) measurable_const
    change ∀ᵐ p ∂(sourceLaw κ hκ 0).map F, _
    apply (ae_map_iff hF.aemeasurable hm).mpr
    filter_upwards [hFeval, hz, hc] with w hw hz hc t
    rw [hw t]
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
          have hk' := hk (k + 1) k.le_succ
          linarith [t.2.2]
        _ = ∑ i ∈ Finset.range (k + 1), ENNReal.ofReal (w.2 i) / 4 := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), hsum, ENNReal.sum_div]
          norm_num
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i _
          exact ENNReal.div_le_div_left (hrate (w.1 i)) _
    classical
    rw [minimalPathValue, dite_eq_left ⟨k, hblock⟩]
    exact hz _
  refine ⟨hOcc, ?_⟩
  filter_upwards [hOcc] with p hp
  exact clippedPath_eval p (fun t => by simpa [S] using hp t)

private theorem mixed_rate_bound (y : ℝ) : mixedRateKernel y univ ≤ 4 := by
  by_cases h₀ : y = 0 <;> by_cases h₁ : y = 1 <;>
    norm_num [mixedRateKernel, twoStateRateKernel_apply, h₀, h₁, Measure.add_apply]

private theorem mixed_rate_support (y : ℝ) : mixedRateKernel y ({0, 1} : Set ℝ)ᶜ = 0 := by
  by_cases h₀ : y = 0 <;> by_cases h₁ : y = 1 <;>
    simp [mixedRateKernel, twoStateRateKernel_apply, h₀, h₁, Measure.add_apply]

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
    have hσ := (BGW.Skorokhod.measurable_dyadicRightTime hT n).comp hτ
    intro U hU
    have he : (fun ω => X (σ n ω) ω) ⁻¹' U =
        ⋃ s : S, {ω | σ n ω = s.1} ∩ X s.1 ⁻¹' U := by
      ext ω
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨⟨σ n ω, ⟨τ ω, rfl⟩⟩, rfl, h⟩
      · intro h
        obtain ⟨s, hs, hX⟩ := mem_iUnion.mp h
        change X (σ n ω) ω ∈ U
        rw [show σ n ω = s.1 from hs]
        exact hX
    rw [he]
    exact MeasurableSet.iUnion fun s => (hσ (measurableSet_singleton s.1)).inter (hm s.1 hU)
  · apply tendsto_pi_nhds.mpr
    intro ω
    apply (continuousWithinAt_Ioi_iff_Ici.mp (hr ω (τ ω))).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨BGW.Skorokhod.tendsto_dyadicRightTime hT _,
      Filter.Eventually.of_forall fun n => BGW.Skorokhod.le_dyadicRightTime hT n _⟩

private theorem measurable_sample_withTop_consumer {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 ≤ T) {τ : Ω → Icc (0 : ℝ) T} (hτ : Measurable τ)
    {X : Icc (0 : ℝ) T → Ω → WithTop ℝ} (hm : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) :
    Measurable (fun ω => X (τ ω) ω) := by
  apply measurable_of_Ioi
  intro b
  induction b with
  | top => simp
  | coe b =>
    let clip (z : WithTop ℝ) := (min z ((b + 1 : ℝ) : WithTop ℝ)).untopD 0
    have hc : Continuous clip := by
      apply (WithTop.continuousOn_untopD 0).comp_continuous
        (continuous_id.min continuous_const)
      intro z
      exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right z _)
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
    rw [hs]
    exact hclip measurableSet_Ioi

private noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

private theorem tent_test : IsCompensatedTest tent := by
  apply IsCompensatedTest.of_continuous (by unfold tent; fun_prop)
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) ?_
  intro x hx
  have h : 1 ≤ |x - 1| := by
    rcases lt_or_ge x 0 with h | h
    · have hh : x - 1 ≤ 0 := by linarith
      rw [abs_of_nonpos hh]
      linarith
    · have hh : 2 < x := lt_of_not_ge fun hx' => hx ⟨h, hx'⟩
      rw [abs_of_nonneg (by linarith)]
      linarith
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
  rw [hq, hrow, integral_dirac]
  change 2 * (tent 1 - tent 0) = 2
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
  rw [hq, hrow, integral_dirac]
  change 3 * (tent 0 - tent 1) = -3
  norm_num [tent]

private theorem twoState_pathLaw (J : Kernel ℝ ℝ) (hbound : ∀ y, J y univ ≤ 4)
    (hs : ∀ y, J y ({0, 1} : Set ℝ)ᶜ = 0) (T : ℝ≥0) :
    let κ := normalizedJumpHoldKernel J
    let hκ := isMarkovKernel_normalizedJumpHoldKernel J
      (fun y => ne_top_of_le_ne_top (by simp) (hbound y))
    letI := isMarkovKernel_jumpHoldPaddedKernel J (C := 4) (by norm_num) (by simp) hbound
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ 0, ∀ t,
        (F w).1 t = minimalPathValue w.1 (jumpHoldRate J) w.2 t.1) ∧
      (pathLaw κ hκ 0 F).map (clippedPath 0) =
        uniformizedPathLaw (jumpHoldPaddedKernel J 4) 4 T 0 := by
  let κ := normalizedJumpHoldKernel J
  let hκ := isMarkovKernel_normalizedJumpHoldKernel J
    (fun y => ne_top_of_le_ne_top (by simp) (hbound y))
  obtain ⟨F, hF, hFeval, _, hGeval⟩ := twoState_transport J hbound hs T
  refine ⟨F, hF, hFeval, ?_⟩
  simpa only [ENNReal.toNNReal_ofNat] using
    normalizedJumpHold_realPathLaw_eq_uniformizedPathLaw J (C := 4)
    (by norm_num) (by simp) hbound hκ 0 T F hF hFeval (clippedPath 0)
    (measurable_clippedPath T.coe_nonneg _) hGeval

example (T : ℝ≥0) :
    let κ := normalizedJumpHoldKernel mixedRateKernel
    let hκ := isMarkovKernel_normalizedJumpHoldKernel mixedRateKernel
      (fun y => ne_top_of_le_ne_top (by simp) (mixed_rate_bound y))
    letI := isMarkovKernel_jumpHoldPaddedKernel mixedRateKernel (C := 4)
      (by norm_num) (by simp) mixed_rate_bound
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ 0, ∀ t,
        (F w).1 t = minimalPathValue w.1 (jumpHoldRate mixedRateKernel) w.2 t.1) ∧
      (pathLaw κ hκ 0 F).map (clippedPath 0) =
        uniformizedPathLaw (jumpHoldPaddedKernel mixedRateKernel 4) 4 T 0 :=
  twoState_pathLaw mixedRateKernel mixed_rate_bound mixed_rate_support T

example {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (T : ℝ≥0) (x : ℝ) :
    let κ := normalizedJumpHoldKernel (0 : Kernel ℝ ℝ)
    let hκ := isMarkovKernel_normalizedJumpHoldKernel (0 : Kernel ℝ ℝ) (by simp)
    letI := isMarkovKernel_jumpHoldPaddedKernel (0 : Kernel ℝ ℝ) hC₀ hCtop (by simp)
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (pathLaw κ hκ x F).map (fun _ => uniformizedConstantPath T x) =
        uniformizedPathLaw (jumpHoldPaddedKernel 0 C) C.toNNReal T x ∧
      uniformizedPathLaw (jumpHoldPaddedKernel 0 C) C.toNNReal T x =
        Measure.dirac (uniformizedConstantPath T x) := by
  let κ := normalizedJumpHoldKernel (0 : Kernel ℝ ℝ)
  let hκ := isMarkovKernel_normalizedJumpHoldKernel (0 : Kernel ℝ ℝ) (by simp)
  let _ := hκ
  obtain ⟨F, hF, hFeval, hGeval, _⟩ := zeroRatePaths κ
    (normalized_real_avoids_top 0) C.toNNReal T x
  have hr : jumpHoldRate (0 : Kernel ℝ ℝ) = fun _ => 0 := by
    funext y
    induction y using WithTop.recTopCoe with
    | top => rfl
    | coe y => simp [jumpHoldRate]
  rw [← hr] at hFeval
  refine ⟨F, hF, normalizedJumpHold_realPathLaw_eq_uniformizedPathLaw 0 hC₀ hCtop
    (by simp) hκ x T F hF hFeval _ measurable_const hGeval, ?_⟩
  have hK : jumpHoldPaddedKernel (0 : Kernel ℝ ℝ) C = Kernel.id := by
    ext y s hs
    change ((1 - C⁻¹ * (0 : Kernel ℝ ℝ) y univ) • Measure.dirac y +
      C⁻¹ • (0 : Kernel ℝ ℝ) y) s = Measure.dirac y s
    simp
  simpa only [hK] using uniformizedPathLaw_id C.toNNReal T x
