/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxBridge
import BGW.Skorokhod.Scaling

/-!
Private unconditioned-walk inputs for the moving [FerayKortchemski2018] joint bridge. Strictly
increasing size
subsequences allow the unit-horizon triangular supplier to be used at arbitrary shifted counts.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open BGW BGW.Skorokhod BGW.ContinuumTrees.BrownianD BGW.StableTrees
open BGW.Probability.BridgeConvergence BGW.Probability.WeightedBridge
open scoped ENNReal NNReal Topology BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem continuous_mulPath_T {T : ℝ} (c : ℝ) : Continuous (mulPath (T := T) c) :=
  D.continuous_postcomp ⟨fun x => c * x, continuous_const.mul continuous_id⟩

private theorem measurable_mulPath_T {T : ℝ} (c : ℝ) : Measurable (mulPath (T := T) c) :=
  (D.continuous_postcomp ⟨fun x => c * x, continuous_const.mul continuous_id⟩).measurable

private theorem movingWalkLaw_map_mulPath_aux (ν : ℕ → PMF ℕ) (P : ℕ → ℕ)
    (B B' : ℕ → ℝ)
    (n : ℕ) (hB : B n ≠ 0) :
    (movingWalkLaw ν P B n).map (mulPath (B n / B' n)) = movingWalkLaw ν P B' n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  unfold movingWalkLaw
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_mulPath_T _) (measurable_movingWalkPath (P n) (B n) n)]
  congr 1
  funext ω
  exact (movingWalkPath_eq_mulPath (P n) (B' n) hB n ω).symm

private theorem realStepPath_mulPath_div {T : ℝ} (n : ℕ) (B D : ℝ)
    (hB : B ≠ 0) (hD : D ≠ 0) (ω : ℕ → ℝ) :
    mulPath (B / D) (realStepPath T n B ω) = realStepPath T n D ω := by
  apply BGW.Skorokhod.ext
  intro t
  change (B / D) * (BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / B) =
    BGW.Probability.RealWalk.partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / D
  field_simp

private theorem tendsto_map_mulPath_of_tendsto {T : ℝ} (hT : 0 ≤ T)
    {P : ℕ → ProbabilityMeasure (BGW.Skorokhod.D T ℝ)}
    {Q : ProbabilityMeasure (BGW.Skorokhod.D T ℝ)} (hP : Tendsto P atTop (𝓝 Q))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun n => (P n).map (mulPath (c n))) atTop (𝓝 Q) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hP
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have ht := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun n ω => mulPath (c n) (X n ω)) (f := Y)
    (fun n => (measurable_mulPath_T (c n)).comp (hXm n)) hYm (by
      filter_upwards [hXY] with ω hω
      exact tendsto_mulPath_one hT hω hc)
  have hleft (n : ℕ) : V.map (fun ω => mulPath (c n) (X n ω)) =
      (P n).map (mulPath (c n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw n, Measure.map_map (measurable_mulPath_T _) (hXm n)]
    rfl
  have hright : V.map Y = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ← hYlaw]
    rfl
  simpa only [hleft, hright] using ht

private theorem row_movingWalk_zero (p : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (hp : Tendsto p atTop (𝓝 q))
    (P J : ℕ → ℕ) (hJ : Tendsto J atTop atTop)
    (hend : Tendsto (fun n => ((P n : ℝ) - (J n : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (J n)) atTop (𝓝 0))
    (σ : ℝ) (hσ : 0 < σ) (hvar : stepVariance (rowPMF q) = σ ^ 2)
    (Δ : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hscale : Tendsto (fun n => bulkNorm σ (J n) / (c * Δ n)) atTop (𝓝 1)) :
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (movingWalkPath (P n) (Δ n) (J n))) atTop (𝓝 ((wienerD 1 1).map (mulPath c))) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨g, hg, hsize'⟩ := strictMono_subseq_of_tendsto_atTop (hJ.comp hf)
  let j := f ∘ g
  let size := J ∘ j
  have hj : Tendsto j atTop atTop := hf.comp hg.tendsto_atTop
  have hsize : StrictMono size := hsize'
  let θ := Function.extend size (fun a => logTilt (p (j a)) q) (fun _ => 0)
  let E := Function.extend size (P ∘ j)
    (fun n => ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊)
  have hθapp (a : ℕ) : θ (size a) = logTilt (p (j a)) q :=
    hsize.injective.extend_apply _ _ _
  have hEapp (a : ℕ) : E (size a) = P (j a) := hsize.injective.extend_apply _ _ _
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have hsmall := logTilt_tendsto hq0 (hp.comp hj)
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hsmall e he)
    filter_upwards [eventually_ge_atTop (size a)] with n hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact ha b (hsize.le_iff_le.mp hn')
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h, dist_self]
      exact he
  have hθsum (n : ℕ) : Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) *
      (rowPMF q k).toReal) := by
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      rw [hθapp]
      exact row_tilt_sum (hp0 _) hq0 (hp1 _) hq1
    · rw [show θ n = 0 from Function.extend_apply' _ _ _ h]
      simpa only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1,
        ENNReal.coe_toReal] using row_summable q hq1
  have hmoving (a : ℕ) : movingStepLaw (rowPMF q) θ hθsum (size a) =
      rowPMF (p (j a)) := by
    change tiltedStepLaw (rowPMF q) (θ (size a)) (hθsum (size a)) = rowPMF (p (j a))
    exact (tiltedStepLaw_congr_angle (rowPMF q) (hθapp a) (hθsum (size a))
      (row_tilt_sum (hp0 _) hq0 (hp1 _) hq1)).trans
      (rowPMF_eq_tilt (hp0 _) hq0 (hp1 _) hq1).symm
  have hzero (n : ℕ) (hn : ¬∃ a, size a = n) :
      movingStepLaw (rowPMF q) θ hθsum n = rowPMF q := by
    have hz : θ n = 0 := Function.extend_apply' _ _ _ hn
    change tiltedStepLaw (rowPMF q) (θ n) (hθsum n) = rowPMF q
    exact (tiltedStepLaw_congr_angle (rowPMF q) hz (hθsum n) (by
      simpa only [zero_mul, Real.exp_zero, one_mul, rowPMF_real q hq1] using
        row_summable q hq1)).trans (tiltedStepLaw_zero _ _)
  have hendRange : Tendsto (fun a => ((E (size a) : ℝ) - (size a : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum (size a))) / Real.sqrt (size a))
      atTop (𝓝 0) := by
    apply (hend.comp hj).congr'
    filter_upwards with a
    rw [hEapp a, hmoving a]
    rfl
  have hendOther := tendsto_floor_mean_endpoint (rowPMF q) (stepMean_nonneg _)
  have hend' : Tendsto (fun n => ((E n : ℝ) - (n : ℝ) *
      stepMean (movingStepLaw (rowPMF q) θ hθsum n)) / Real.sqrt n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro e he
    obtain ⟨a, ha⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hendRange e he)
    filter_upwards [eventually_ge_atTop (size a), Metric.tendsto_nhds.1 hendOther e he]
      with n hn hn'
    by_cases h : ∃ b, size b = n
    · obtain ⟨b, rfl⟩ := h
      exact ha b (hsize.le_iff_le.mp hn)
    · have hE : E n = ⌊(n : ℝ) * stepMean (rowPMF q)⌋₊ := Function.extend_apply' _ _ _ h
      rw [hE, hzero n h]
      exact hn'
  have hbase := movingWalkLaw_tendsto (rowPMF q) θ E (row_hasExp q hq1)
    hθ hθsum hσ hvar hend'
  have hdrift : driftPath (0 / σ) = (id : BGW.Skorokhod.D 1 ℝ → BGW.Skorokhod.D 1 ℝ) := by
    rw [zero_div]
    funext f
    apply BGW.Skorokhod.ext
    intro t
    change f t - 0 * (t : ℝ) = f t
    ring
  rw [hdrift] at hbase
  have hid : (wienerD 1 1).map id = wienerD 1 1 :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  rw [hid] at hbase
  have hcomp := hbase.comp hsize.tendsto_atTop
  have hccomp := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hcomp (continuous_mulPath_T c)
  have hscale' := hscale.comp hj
  have hmap := tendsto_map_mulPath hccomp hscale'
  refine ⟨g, ?_⟩
  apply hmap.congr'
  filter_upwards [hsize.tendsto_atTop.eventually_gt_atTop 0] with a ha
  have hB : bulkNorm σ (size a) / c ≠ 0 := by
    apply div_ne_zero _ hc.ne'
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hB0 : bulkNorm σ (size a) ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < size a := by exact_mod_cast ha
    positivity
  have hs := movingWalkLaw_map_mulPath_aux (movingStepLaw (rowPMF q) θ hθsum) E
    (bulkNorm σ) (fun n => bulkNorm σ n / c) (size a) hB0
  have hratio : bulkNorm σ (size a) / (bulkNorm σ (size a) / c) = c := by
    field_simp
  rw [hratio] at hs
  have hcs := movingWalkLaw_map_mulPath_aux (movingStepLaw (rowPMF q) θ hθsum) E
    (fun n => bulkNorm σ n / c) (fun _ => Δ (j a)) (size a) hB
  rw [← hs] at hcs
  unfold movingWalkLaw at hcs ⊢
  dsimp [Function.comp_def] at hcs ⊢
  rw [hEapp a, hmoving a] at hcs ⊢
  dsimp [Function.comp_def, j, size] at hcs ⊢
  rw [div_div] at hcs
  exact hcs

private noncomputable def halfTwoPoint (t : Set.Icc (0 : ℝ) 2) : Set.Icc (0 : ℝ) 1 :=
  ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
    (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩

private noncomputable def oneToTwoOrderIso : Set.Icc (0 : ℝ) 1 ≃o Set.Icc (0 : ℝ) 2 where
  toFun t := ⟨2 * (t : ℝ), mul_nonneg (by norm_num) t.2.1,
    by simpa using mul_le_mul_of_nonneg_left t.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
  invFun := halfTwoPoint
  left_inv t := Subtype.ext (by dsimp [halfTwoPoint]; ring)
  right_inv t := Subtype.ext (by dsimp [halfTwoPoint]; ring)
  map_rel_iff' {a b} := by
    change 2 * (a : ℝ) ≤ 2 * (b : ℝ) ↔ (a : ℝ) ≤ b
    constructor <;> intro h <;> linarith

private noncomputable def horizonTwoPath (f : BGW.Skorokhod.D 1 ℝ) : BGW.Skorokhod.D 2 ℝ :=
  timeSpaceScale 2 zero_le_one (f, 1, ⟨1 / 2, by norm_num⟩)

private noncomputable def horizonTwoTimeChange (σ : TimeChange 1) : TimeChange 2 :=
  oneToTwoOrderIso.symm.trans (σ.trans oneToTwoOrderIso)

private theorem horizonTwoPath_apply (f : BGW.Skorokhod.D 1 ℝ) (t : Set.Icc (0 : ℝ) 2) :
    horizonTwoPath f t = f (halfTwoPoint t) := by
  unfold horizonTwoPath timeSpaceScale
  change 1 * f _ = f _
  rw [one_mul]
  congr 1
  apply Subtype.ext
  simp only [min_eq_left (by linarith [t.2.2] : (1 / 2 : ℝ) * t ≤ 1), halfTwoPoint]
  ring

private theorem horizonTwoTimeChange_apply (σ : TimeChange 1) (t : Set.Icc (0 : ℝ) 2) :
    (horizonTwoTimeChange σ t : ℝ) = 2 * (σ (halfTwoPoint t) : ℝ) := by
  unfold horizonTwoTimeChange oneToTwoOrderIso halfTwoPoint
  rfl

private theorem continuous_horizonTwoPath : Continuous horizonTwoPath := by
  apply continuous_iff_continuousAt.mpr
  intro f
  obtain ⟨σ, hd, hp⟩ := (tendsto_iff_exists_timeChange (u := id) (f := id f)).mp tendsto_id
  simp only [id_eq] at hd hp
  let _ : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let _ : Nonempty (Set.Icc (0 : ℝ) 2) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let τ := fun g : BGW.Skorokhod.D 1 ℝ => horizonTwoTimeChange (σ g)
  have hτ : Tendsto (fun g => ⨆ t, |((τ g t : ℝ)) - t|) (𝓝 f) (𝓝 0) := by
    have hd2 : Tendsto (fun g => 2 * ⨆ t, |((σ g t : ℝ)) - t|) (𝓝 f) (𝓝 0) := by
      simpa only [mul_zero] using hd.const_mul 2
    apply hd2.congr'
    filter_upwards with g
    symm
    apply le_antisymm
    · apply ciSup_le
      intro t
      let s : Set.Icc (0 : ℝ) 1 := ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
        (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩
      rw [horizonTwoTimeChange_apply]
      calc
        |2 * (σ g (halfTwoPoint t) : ℝ) - (t : ℝ)| =
            |2 * (σ g s : ℝ) - 2 * s| := congrArg abs (by dsimp [s, halfTwoPoint]; ring)
        _ = 2 * |(σ g s : ℝ) - s| := by
          rw [← mul_sub, abs_mul]
          norm_num
        _ ≤ 2 * ⨆ s : Set.Icc (0 : ℝ) 1, |((σ g s : ℝ)) - s| := by
          gcongr
          exact le_ciSup (bddAbove_displacement zero_le_one (σ g)) s
    · let e := OrderIso.mulLeft₀ (2 : ℝ) (by norm_num)
      change e (⨆ t, |((σ g t : ℝ)) - t|) ≤ _
      rw [e.map_ciSup (bddAbove_displacement zero_le_one (σ g))]
      apply ciSup_le
      intro s
      let t : Set.Icc (0 : ℝ) 2 := ⟨2 * (s : ℝ), mul_nonneg (by norm_num) s.2.1,
        by simpa using mul_le_mul_of_nonneg_left s.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
      change 2 * |(σ g s : ℝ) - s| ≤ _
      have hb := le_ciSup_of_le (bddAbove_displacement (by norm_num : 0 ≤ (2 : ℝ)) (τ g)) t
        (show |(τ g t : ℝ) - t| ≤ _ from le_rfl)
      rw [horizonTwoTimeChange_apply] at hb
      dsimp [t, halfTwoPoint] at hb
      simpa [← mul_sub, abs_mul] using hb
  have hp' : Tendsto (fun g => ⨆ t : Set.Icc (0 : ℝ) 2,
      dist (horizonTwoPath g (τ g t)) (horizonTwoPath f t)) (𝓝 f) (𝓝 0) := by
    apply hp.congr'
    filter_upwards with g
    symm
    apply le_antisymm
    · apply ciSup_le
      intro t
      let s : Set.Icc (0 : ℝ) 1 := ⟨(t : ℝ) / 2, div_nonneg t.2.1 (by norm_num),
        (div_le_iff₀ (by norm_num)).2 (by simpa using t.2.2)⟩
      exact le_ciSup_of_le (by
        simpa only [dist_comm] using bddAbove_range_dist f g (σ g)) s (by
        rw [horizonTwoPath_apply, horizonTwoPath_apply]
        have hs : s = halfTwoPoint t := by apply Subtype.ext; rfl
        have ht : halfTwoPoint (τ g t) = σ g s := by
          apply Subtype.ext
          change ((τ g t : ℝ)) / 2 = (σ g s : ℝ)
          rw [horizonTwoTimeChange_apply, ← hs]
          ring
        rw [ht, hs])
    · apply ciSup_le
      intro s
      let t : Set.Icc (0 : ℝ) 2 := ⟨2 * (s : ℝ), mul_nonneg (by norm_num) s.2.1,
        by simpa using mul_le_mul_of_nonneg_left s.2.2 (by norm_num : (0 : ℝ) ≤ 2)⟩
      exact le_ciSup_of_le (by
        simpa only [dist_comm] using
          bddAbove_range_dist (horizonTwoPath f) (horizonTwoPath g) (τ g)) t (by
        rw [horizonTwoPath_apply, horizonTwoPath_apply]
        have hs : s = halfTwoPoint t := by
          apply Subtype.ext
          change (s : ℝ) = (t : ℝ) / 2
          dsimp [t]
          ring
        have ht : halfTwoPoint (τ g t) = σ g s := by
          apply Subtype.ext
          change ((τ g t : ℝ)) / 2 = (σ g s : ℝ)
          rw [horizonTwoTimeChange_apply, ← hs]
          ring
        rw [ht, hs])
  exact (tendsto_iff_exists_timeChange (l := 𝓝 f)
    (u := horizonTwoPath) (f := horizonTwoPath f)).mpr ⟨τ, hτ, hp'⟩

private theorem measurable_horizonTwoPath : Measurable horizonTwoPath :=
  continuous_horizonTwoPath.measurable

private theorem measurable_brownianPath_smul (c : ℝ≥0) (T : ℝ) :
    Measurable (fun ω => (c : ℝ) • brownianPath T ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (fun ω : ℝ≥0 → ℝ => brownian ⟨(t : ℝ), t.property.1⟩ ω -
      brownian 0 ω) := by fun_prop
  change Measurable (fun ω => (c : ℝ) * brownianPath T ω t)
  simpa [brownianPath] using hτ.const_mul (c : ℝ)

private theorem wienerD_map_mulPath (c : ℝ≥0) (T : ℝ) :
    (wienerD 1 T).map (mulPath (c : ℝ)) = wienerD c T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [coe_wienerD, coe_wienerD]
  unfold wienerPathLaw
  change Measure.map (mulPath (c : ℝ)) (Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) gaussianLimit)) =
    Measure.map ofContinuous (Measure.map (fun ω => (c : ℝ) • brownianPath T ω) gaussianLimit)
  rw [Measure.map_map (measurable_mulPath_T _) BGW.Skorokhod.measurable_ofContinuous,
    Measure.map_map ((measurable_mulPath_T _).comp BGW.Skorokhod.measurable_ofContinuous)
      (measurable_brownianPath_smul 1 T),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_brownianPath_smul c T)]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  change (c : ℝ) * (((1 : ℝ≥0) : ℝ) * brownianPath T ω t) =
    (c : ℝ) * brownianPath T ω t
  simp

private theorem wienerD_sqrtTwo_map_inv (T : ℝ) :
    (wienerD (NNReal.sqrt 2) T).map (mulPath (Real.sqrt 2)⁻¹) = wienerD 1 T := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [coe_wienerD, coe_wienerD]
  unfold wienerPathLaw
  change Measure.map (mulPath (Real.sqrt 2)⁻¹) (Measure.map ofContinuous
      (Measure.map (fun ω => ((NNReal.sqrt 2 : ℝ≥0) : ℝ) • brownianPath T ω)
        gaussianLimit)) =
    Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) gaussianLimit)
  rw [Measure.map_map (measurable_mulPath_T _) BGW.Skorokhod.measurable_ofContinuous,
    Measure.map_map ((measurable_mulPath_T _).comp BGW.Skorokhod.measurable_ofContinuous)
      (measurable_brownianPath_smul (NNReal.sqrt 2) T),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_brownianPath_smul 1 T)]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  change (Real.sqrt 2)⁻¹ * (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * brownianPath T ω t) =
    ((1 : ℝ≥0) : ℝ) * brownianPath T ω t
  rw [Real.coe_sqrt, NNReal.coe_ofNat, NNReal.coe_one, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

private theorem half_rpow_neg : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  simp

private noncomputable def stableHorizonTwoPathFrom {T : ℝ} (hT : 0 ≤ T)
    (f : BGW.Skorokhod.D T ℝ) : BGW.Skorokhod.D 2 ℝ :=
  timeSpaceScale 2 hT (f, (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)), ⟨1 / 2, by norm_num⟩)

private noncomputable def stableHorizonTwoPath (f : BGW.Skorokhod.D 1 ℝ) :
    BGW.Skorokhod.D 2 ℝ :=
  stableHorizonTwoPathFrom zero_le_one f

private theorem stableHorizonTwoPath_wiener :
    (wienerD (NNReal.sqrt 2) 1).map stableHorizonTwoPath = wienerD (NNReal.sqrt 2) 2 := by
  have hs : IsStableLevyLaw 2 1 (wienerD (NNReal.sqrt 2) 1) := by
    rw [← stableProcessLaw_two zero_lt_one]
    exact isStableLevyLaw_stableProcessLaw (by norm_num) zero_lt_one
  have he : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have hs' : IsStableLevyLaw 2 (1 / 2 * 2) (wienerD (NNReal.sqrt 2) (1 / 2 * 2)) :=
    he.symm ▸ hs
  have hm₀ := hs'.map_timeSpaceScale (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hm := hm₀.unique (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) < 2)
    (isStableLevyLaw_stableProcessLaw (by norm_num : (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) < 2))
  rw [stableProcessLaw_two (by norm_num : (0 : ℝ) < 2)] at hm
  let Q : ℝ → Prop := fun T => ∀ hT : 0 ≤ T,
    (wienerD (NNReal.sqrt 2) T).map (stableHorizonTwoPathFrom hT) = wienerD (NNReal.sqrt 2) 2
  have hq : Q (1 / 2 * 2) := by
    intro hT
    exact hm
  have hq1 : Q 1 := he ▸ hq
  exact hq1 zero_le_one

private theorem measurable_stableHorizonTwoPath : Measurable stableHorizonTwoPath := by
  have h : stableHorizonTwoPath =
      (mulPath (T := 2) ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)))) ∘ horizonTwoPath := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    simp [stableHorizonTwoPath, stableHorizonTwoPathFrom, horizonTwoPath, timeSpaceScale, mulPath]
  rw [h]
  exact (measurable_mulPath_T _).comp measurable_horizonTwoPath

private theorem horizonTwoPath_wiener :
    (wienerD (NNReal.sqrt 2) 1).map horizonTwoPath = wienerD 1 2 := by
  have hm := congrArg (fun P : ProbabilityMeasure (BGW.Skorokhod.D 2 ℝ) =>
    P.map (mulPath (Real.sqrt 2)⁻¹)) stableHorizonTwoPath_wiener
  rw [wienerD_sqrtTwo_map_inv] at hm
  have hm' := congrArg (fun P : ProbabilityMeasure (BGW.Skorokhod.D 2 ℝ) =>
    (P : Measure (BGW.Skorokhod.D 2 ℝ))) hm
  simp only [ProbabilityMeasure.toMeasure_map] at hm'
  rw [Measure.map_map (measurable_mulPath_T _) measurable_stableHorizonTwoPath] at hm'
  apply ProbabilityMeasure.toMeasure_injective
  rw [← hm']
  apply Measure.map_congr
  filter_upwards with f
  apply BGW.Skorokhod.ext
  intro t
  symm
  change (mulPath (Real.sqrt 2)⁻¹) (stableHorizonTwoPath f) t = horizonTwoPath f t
  rw [horizonTwoPath_apply]
  simp only [mulPath, stableHorizonTwoPath]
  change (Real.sqrt 2)⁻¹ * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) *
    f ⟨min ((1 / 2 : ℝ) * (t : ℝ)) 1,
      ⟨le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one, min_le_right _ _⟩⟩) =
      f (halfTwoPoint t)
  have hc : ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) = Real.sqrt 2 := half_rpow_neg
  have harg : (⟨min ((1 / 2 : ℝ) * (t : ℝ)) 1,
      ⟨le_min (mul_nonneg (by norm_num) t.2.1) zero_le_one, min_le_right _ _⟩⟩ :
      Set.Icc (0 : ℝ) 1) = halfTwoPoint t := by
    apply Subtype.ext
    simp only [halfTwoPoint]
    have ht : (1 / 2 : ℝ) * (t : ℝ) ≤ 1 := by nlinarith [t.2.2]
    exact (min_eq_left ht).trans (by ring)
  rw [harg, hc, ← mul_assoc, inv_mul_cancel₀ (by positivity : Real.sqrt 2 ≠ 0), one_mul]

private theorem movingWalkPath_apply (m n : ℕ) (Δ : ℝ) (ω : ℕ → ℕ)
    (t : Set.Icc (0 : ℝ) 1) :
    movingWalkPath m Δ n ω t =
      BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ /
        Δ -
        (m : ℝ) / Δ * (t : ℝ) := rfl

private theorem movingDrift_apply (m n : ℕ) (Δ μ : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    movingDrift m Δ n μ t =
      BGW.Probability.RealWalk.partialSum (fun _ => μ) ⌊(n : ℝ) * (t : ℝ)⌋₊ / Δ -
        (m : ℝ) / Δ * (t : ℝ) := rfl

private theorem movingDrift_neg_uniform_zero (m J : ℕ → ℕ) (Δ μ : ℕ → ℝ)
    (hJ : Tendsto J atTop atTop) (hΔ : ∀ᶠ n in atTop, 0 < Δ n)
    {L C : ℝ} (hμ : Tendsto μ atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (J n : ℝ) * μ n) /
      Real.sqrt (J n)) atTop (𝓝 0))
    (hscale : Tendsto (fun n => Real.sqrt (J n) / Δ n) atTop (𝓝 C)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |mulPath (-1) (movingDrift (m n) (Δ n) (J n) (μ n)) t - linearPath 0 t| ≤ ε := by
  let e : ℕ → ℝ := fun n => ((m n : ℝ) - (J n : ℝ) * μ n) / Real.sqrt (J n)
  have he : Tendsto e atTop (𝓝 0) := hend
  have hInv : Tendsto (fun n : ℕ => (Real.sqrt (J n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hJ))
  have hsmall : Tendsto (fun n => |μ n| * (Real.sqrt (J n))⁻¹ + |e n|)
      atTop (𝓝 (0 + 0)) := by
    simpa only [mul_zero, abs_zero, add_zero] using (hμ.abs.mul hInv).add he.abs
  have hbound := hsmall.mul hscale
  simp only [zero_add, zero_mul] at hbound
  intro ε hε
  filter_upwards [hbound.eventually (gt_mem_nhds hε), hΔ,
    hJ.eventually_gt_atTop 0] with n hn hΔn hJn
  intro t
  have hJr : (0 : ℝ) < J n := by exact_mod_cast hJn
  have hsqrt : 0 < Real.sqrt (J n) := Real.sqrt_pos.mpr hJr
  have hm : (m n : ℝ) = (J n : ℝ) * μ n + e n * Real.sqrt (J n) := by
    dsimp [e]
    field_simp
    ring
  set K : ℕ := ⌊(J n : ℝ) * (t : ℝ)⌋₊ with hK
  have hKle : (K : ℝ) ≤ (J n : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
  have hKgt : (J n : ℝ) * (t : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hKt : |(K : ℝ) - (J n : ℝ) * (t : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hratio : 0 ≤ Real.sqrt (J n) / Δ n := div_nonneg hsqrt.le hΔn.le
  have hpoint : movingDrift (m n) (Δ n) (J n) (μ n) t =
      (((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) - e n * (t : ℝ)) *
        (Real.sqrt (J n) / Δ n) := by
    rw [movingDrift_apply, ← hK, hm]
    simp only [BGW.Probability.RealWalk.partialSum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp [hΔn.ne', hsqrt.ne']
    ring
  have hmain : |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) -
      e n * (t : ℝ)| ≤ |μ n| / Real.sqrt (J n) + |e n| := by
    calc
      _ ≤ |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n)| +
          |e n * (t : ℝ)| := abs_sub _ _
      _ = |(K : ℝ) - (J n : ℝ) * (t : ℝ)| * |μ n| / Real.sqrt (J n) +
          |e n| * |(t : ℝ)| := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hsqrt]
      _ ≤ 1 * |μ n| / Real.sqrt (J n) + |e n| * 1 := by
        apply add_le_add
        · exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hKt (abs_nonneg _)) hsqrt.le
        · exact mul_le_mul_of_nonneg_left
            (by simpa only [abs_of_nonneg t.2.1] using t.2.2) (abs_nonneg _)
      _ = |μ n| / Real.sqrt (J n) + |e n| := by ring
  change |(-1 : ℝ) * movingDrift (m n) (Δ n) (J n) (μ n) t - 0 * (t : ℝ)| ≤ ε
  rw [neg_one_mul, zero_mul, sub_zero, abs_neg, hpoint, abs_mul,
    abs_of_nonneg hratio]
  calc
    |((K : ℝ) - (J n : ℝ) * (t : ℝ)) * μ n / Real.sqrt (J n) - e n * (t : ℝ)| *
        (Real.sqrt (J n) / Δ n) ≤
        (|μ n| / Real.sqrt (J n) + |e n|) * (Real.sqrt (J n) / Δ n) :=
      mul_le_mul_of_nonneg_right hmain hratio
    _ = (|μ n| * (Real.sqrt (J n))⁻¹ + |e n|) * (Real.sqrt (J n) / Δ n) := by
      rw [div_eq_mul_inv]
    _ ≤ ε := hn.le

private theorem row_whiteWalk (p r : ℕ → ℝ≥0) (q : ℝ≥0)
    (hp0 : ∀ n, 0 < p n) (hp1 : ∀ n, p n < 1)
    (hr0 : ∀ n, 0 < r n) (hr1 : ∀ n, r n < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 q))
    (N A : ℕ → ℕ) (hA : Tendsto A atTop atTop)
    (hmean : ∀ n, stepMean (rowPMF (p n)) = (N n : ℝ) / A n) :
    let Δ : ℕ → ℝ := fun n => Real.sqrt (variance (r n) * (A n : ℝ))
    Tendsto (fun n => (natIidLaw (rowPMF (p n))).map
      (fun ω => realStepPath 2 (A n) (Δ n)
        (fun i => (ω i : ℝ) - stepMean (rowPMF (p n))))) atTop (𝓝 (wienerD 1 2)) := by
  dsimp only
  let σ := Real.sqrt (variance q)
  let Δ : ℕ → ℝ := fun n => Real.sqrt (variance (r n) * (A n : ℝ))
  have hσ : 0 < σ := Real.sqrt_pos.mpr (variance_pos hq0 hq1)
  have hvar : stepVariance (rowPMF q) = σ ^ 2 := by
    rw [variance_old]
    exact (Real.sq_sqrt (variance_pos hq0 hq1).le).symm
  have hend : Tendsto (fun n => (((2 * N n : ℕ) : ℝ) - ((2 * A n : ℕ) : ℝ) *
      stepMean (rowPMF (p n))) / Real.sqrt (2 * A n)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).congr'
    filter_upwards [hA.eventually_gt_atTop 0] with n hn
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
    rw [hmean n]
    push_cast
    field_simp
    ring
  have hscale0 := row_scale_ratio r q hr0 hr1 hq0 hq1 hr A hA hσ hvar
  have hscale : Tendsto (fun n => bulkNorm σ (2 * A n) / (Real.sqrt 2 * Δ n)) atTop (𝓝 1) := by
    apply hscale0.congr'
    filter_upwards with n
    have hb : bulkNorm σ (2 * A n) = Real.sqrt 2 * bulkNorm σ (A n) := by
      rw [bulkNorm_eq_mul_sqrt hσ, bulkNorm_eq_mul_sqrt hσ, Nat.cast_mul, Nat.cast_ofNat,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hb]
    exact (mul_div_mul_left (bulkNorm σ (A n)) (Δ n)
      (by positivity : Real.sqrt 2 ≠ 0)).symm
  have hlaw : (wienerD 1 1).map (mulPath (Real.sqrt 2)) = wienerD (NNReal.sqrt 2) 1 := by
    simpa only [Real.coe_sqrt, NNReal.coe_ofNat] using wienerD_map_mulPath (NNReal.sqrt 2) 1
  have hwalk := row_movingWalk_zero p q hp0 hp1 hq0 hq1 hp (fun n => 2 * N n)
    (fun n => 2 * A n) (tendsto_atTop_mono (fun n => by omega) hA)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hend) σ hσ hvar Δ
    (show 0 < Real.sqrt 2 by positivity) hscale
  rw [hlaw] at hwalk
  have hΔ : ∀ᶠ n in atTop, 0 < Δ n := by
    filter_upwards [hA.eventually_gt_atTop 0] with n hn
    have hv : 0 < variance (r n) := variance_pos (hr0 n) (hr1 n)
    have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
    dsimp [Δ]
    positivity
  have hμ : Tendsto (fun n => stepMean (rowPMF (p n))) atTop
      (𝓝 ((q : ℝ) / (1 - q))) := by
    have hpR : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (q : ℝ)) := NNReal.tendsto_coe.2 hp
    have hqR : (1 : ℝ) - q ≠ 0 := by
      have hq' : (q : ℝ) < 1 := by exact_mod_cast hq1
      linarith
    have h := hpR.div (tendsto_const_nhds.sub hpR) hqR
    apply h.congr'
    filter_upwards with n
    exact (rowPMF_mean (p n) (hp1 n)).symm
  have hR : Tendsto (fun n => Real.sqrt (((2 * A n : ℕ) : ℝ)) / Δ n) atTop
      (𝓝 (Real.sqrt 2 / σ)) := by
    have h := hscale.const_mul (Real.sqrt 2 / σ)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [hΔ] with n hn
    rw [bulkNorm_eq_mul_sqrt hσ]
    field_simp [hn.ne', hσ.ne', (by positivity : Real.sqrt 2 ≠ 0)]
  let g : ℕ → BGW.Skorokhod.D 1 ℝ := fun n => mulPath (-1)
    (movingDrift (2 * N n) (Δ n) (2 * A n) (stepMean (rowPMF (p n))))
  have hshift := tendsto_map_shiftScale hwalk
    (BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_wienerD _ 1) (1 : ℝ)
    (g := g) (g₀ := linearPath 0)
    (movingDrift_neg_uniform_zero (fun n => 2 * N n) (fun n => 2 * A n) Δ
      (fun n => stepMean (rowPMF (p n))) (tendsto_atTop_mono (fun n => by omega) hA)
      hΔ hμ (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hend) hR)
  have hid : shiftScale (1 : ℝ) (linearPath 0) = (id : BGW.Skorokhod.D 1 ℝ → _) := by
    funext f
    apply BGW.Skorokhod.ext
    intro t
    rw [shiftScale_apply]
    change 1 * f t + 0 * (t : ℝ) = f t
    ring
  have hidlaw : (wienerD (NNReal.sqrt 2) 1).map (shiftScale 1 (linearPath 0)) =
      wienerD (NNReal.sqrt 2) 1 := by
    rw [hid]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_id]
  rw [hidlaw] at hshift
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    hshift continuous_horizonTwoPath
  rw [horizonTwoPath_wiener] at hmap
  apply hmap.congr'
  filter_upwards [hA.eventually_gt_atTop 0] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_shiftScale _ _) (measurable_movingWalkPath _ _ _),
    Measure.map_map continuous_horizonTwoPath.measurable
      ((measurable_shiftScale _ _).comp (measurable_movingWalkPath _ _ _))]
  congr 1
  funext ω
  apply BGW.Skorokhod.ext
  intro t
  have hfloor : ⌊((2 * A n : ℕ) : ℝ) * ((t : ℝ) / 2)⌋₊ = ⌊(A n : ℝ) * t⌋₊ := by
    have he : ((2 * A n : ℕ) : ℝ) * ((t : ℝ) / 2) = (A n : ℝ) * t := by
      push_cast
      ring
    rw [he]
  change horizonTwoPath (shiftScale 1 (g n) (movingWalkPath (2 * N n) (Δ n) (2 * A n) ω)) t = _
  rw [horizonTwoPath_apply, shiftScale_apply, movingWalkPath_apply, realStepPath_apply]
  change 1 * (BGW.Probability.RealWalk.partialSum (fun i => (ω i : ℝ))
      ⌊((2 * A n : ℕ) : ℝ) * ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ / Δ n -
      ((2 * N n : ℕ) : ℝ) / Δ n * ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ)) +
      (-1 : ℝ) * movingDrift (2 * N n) (Δ n) (2 * A n) (stepMean (rowPMF (p n)))
        (halfTwoPoint t) = _
  rw [movingDrift_apply]
  rw [show ((halfTwoPoint t : Set.Icc (0 : ℝ) 1) : ℝ) = (t : ℝ) / 2 from rfl]
  rw [hfloor, hmean]
  have hAr : (0 : ℝ) < A n := by exact_mod_cast hn
  have hv : 0 < variance (r n) := variance_pos (hr0 n) (hr1 n)
  have hΔ0 : Δ n ≠ 0 := by dsimp [Δ]; positivity
  simp only [BGW.Probability.RealWalk.partialSum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  push_cast
  simp only [Δ] at hΔ0 ⊢
  field_simp [hΔ0, hAr.ne']
  ring

end BGW.Multitype.TwoType.LongCycleFactorization
