/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxPath
public import BGW.StableTrees.StableProcessAttraction
public import BGW.Probability.BridgeConvergence.TriangularGaussianLLTAuxInversion
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.StableTrees.RealWalkTightness
public import BGW.StableTrees.Scalar.AbstractLocalLimit
public import BGW.Probability.SkorokhodRepresentation

import BGW.Skorokhod.ContinuousEmbedding

/-!
# Private stable-walk adapters for critical drift

The centered integer walk is recast as a real walk whose increments have the common deterministic
centering removed. Attraction then supplies its functional limit and small-block maximum bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk BGW.Probability.RealWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction

private noncomputable def centeredAttractedRealLaw (ν : PMF ℕ) (m : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨(stepIntegerMeasure ν).map (fun z : ℤ => (z : ℝ) - m), by
    have : IsProbabilityMeasure (stepIntegerMeasure ν) := by
      unfold stepIntegerMeasure
      infer_instance
    infer_instance⟩

private theorem charFun_centeredAttractedRealLaw (ν : PMF ℕ) (m u : ℝ) :
    charFun (centeredAttractedRealLaw ν m : Measure ℝ) u =
      BGW.StableTrees.Attraction.TransformConvergence.stepCharFun (stepIntegerMeasure ν) u *
        Complex.exp ((-(u * m : ℝ) : ℂ) * Complex.I) := by
  change charFun ((stepIntegerMeasure ν).map (fun z : ℤ => (z : ℝ) - m)) u = _
  have hmap : (stepIntegerMeasure ν).map (fun z : ℤ => (z : ℝ) - m) =
      ((stepIntegerMeasure ν).map (fun z : ℤ => (z : ℝ))).map (fun x : ℝ => x + -m) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  rw [hmap, charFun_map_add_const]
  have hcast : charFun ((stepIntegerMeasure ν).map (fun z : ℤ => (z : ℝ))) u =
      BGW.StableTrees.Attraction.TransformConvergence.stepCharFun
        (stepIntegerMeasure ν) u := rfl
  rw [hcast]
  congr 1
  simp [mul_comm]

private theorem scaledSum_centeredAttractedRealLaw (ν : PMF ℕ) (m : ℝ)
    (r : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    charFun (scaledSumLaw (centeredAttractedRealLaw ν m) r n : Measure ℝ) t =
      charFun (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
        (stepIntegerMeasure ν) m (r n) n) t := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  rw [charFun_scaledSumLaw, charFun_centeredAttractedRealLaw,
    BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_charFun,
    mul_pow, ← Complex.exp_nat_mul]
  have harg : (n : ℂ) * (-(↑(t / r n * m) : ℂ) * Complex.I) =
      -(↑(t * (n : ℝ) * m / r n) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg]
  ring

private theorem isRealStableAttracted_centered {ν : PMF ℕ} {α : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r) :
    IsRealStableAttracted (centeredAttractedRealLaw ν (stepMean ν)) α r := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  refine ⟨hatt.alpha_mem, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hatt.pos
    exact (eventually_ge_atTop N).mono hN
  · rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have ht := hatt.tendsto_centeredScaledWalk_charFun_moving
      (s := fun _ : ℕ => t) (t := t) tendsto_const_nhds
    rw [charFun_stableLaw hatt.alpha_mem]
    exact ht.congr fun n => (scaledSum_centeredAttractedRealLaw ν (stepMean ν) r n t).symm

private theorem map_natIidLaw_center_constant (ν : PMF ℕ) (m : ℝ) :
    Measure.map (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) - m)
        (natIidLaw ν : Measure (ℕ → ℕ)) =
      (iidLaw (centeredAttractedRealLaw ν m) : Measure (ℕ → ℝ)) := by
  change Measure.map (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) - m)
      (Measure.infinitePi (fun _ : ℕ => ν.toMeasure)) =
    Measure.infinitePi (fun _ : ℕ =>
      Measure.map (fun z : ℤ => (z : ℝ) - m)
        (Measure.map (fun k : ℕ => (k : ℤ)) ν.toMeasure))
  simp_rw [Measure.map_map
    (show Measurable (fun z : ℤ => (z : ℝ) - m) by fun_prop)
    (measurable_of_countable (fun k : ℕ => (k : ℤ)))]
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν.toMeasure)
    (f := fun _ (k : ℕ) => (k : ℝ) - m) (fun _ => measurable_of_countable _)

private theorem centered_movingWalkLaw_eq_map_shiftScale (ν : PMF ℕ) (m : ℕ → ℕ)
    (B : ℕ → ℝ) (n : ℕ) :
    movingWalkLaw (fun _ => ν) m B n =
      (stepPathLaw (centeredAttractedRealLaw ν (stepMean ν)) 1 B n).map
        (shiftScale 1 (movingDrift (m n) (B n) n (stepMean ν))) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i => (ω i : ℝ) - stepMean ν
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean ν)).comp
      (measurable_pi_apply i)
  have hpath (ω : ℕ → ℕ) :
      movingWalkPath (m n) (B n) n ω =
        shiftScale 1 (movingDrift (m n) (B n) n (stepMean ν))
          (realStepPath 1 n (B n) (ctr ω)) := by
    ext t
    change partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B n -
        (m n : ℝ) / B n * (t : ℝ) = _
    simp only [shiftScale_apply, one_mul, movingDrift, driftPath_apply, realStepPath_apply]
    simp only [ctr, partialSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [show movingWalkPath (m n) (B n) n =
      shiftScale 1 (movingDrift (m n) (B n) n (stepMean ν)) ∘
        realStepPath 1 n (B n) ∘ ctr by
    funext ω
    exact hpath ω]
  rw [coe_stepPathLaw, ← map_natIidLaw_center_constant,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _) ((measurable_realStepPath 1 n _).comp hctr)]

private theorem movingDrift_uniform_attracted {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t,
      |movingDrift (m n) (r n) n (stepMean ν) t - linearPath (-lam) t| ≤ ε := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have htop : Tendsto r atTop atTop := by
    exact BGW.StableTrees.Attraction.TransformConvergence.tendsto_atTop
      (stepIntegerMeasure ν) hatt
  have hm : Tendsto (fun n => stepMean ν / r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have he : Tendsto (fun n : ℕ => ((n : ℝ) * stepMean ν - m n) / r n + lam)
      atTop (𝓝 0) := by
    have h := hend.neg.add_const lam
    have hfun : (fun n : ℕ => ((n : ℝ) * stepMean ν - m n) / r n + lam) =
        (fun n : ℕ => -(((m n : ℝ) - n * stepMean ν) / r n) + lam) := by
      funext n
      ring
    rw [hfun]
    simpa only [neg_add_cancel] using h
  have hbound := hm.abs.add he.abs
  simp only [abs_zero, add_zero] at hbound
  intro ε hε
  filter_upwards [hbound.eventually (gt_mem_nhds hε)] with n hn t
  set K := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hnt : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg _) t.2.1
  have hKle : (K : ℝ) ≤ n * (t : ℝ) := Nat.floor_le hnt
  have hKgt : (n : ℝ) * (t : ℝ) - 1 < K := Nat.sub_one_lt_floor _
  have hdiff : movingDrift (m n) (r n) n (stepMean ν) t - linearPath (-lam) t =
      ((K : ℝ) - n * (t : ℝ)) * (stepMean ν / r n) +
        (((n : ℝ) * stepMean ν - m n) / r n + lam) * (t : ℝ) := by
    change partialSum (fun _ => stepMean ν) K / r n - (m n : ℝ) / r n * (t : ℝ) -
      (-lam * (t : ℝ)) = _
    have hsum : partialSum (fun _ => stepMean ν) K = K * stepMean ν := by
      simp [partialSum]
    rw [hsum]
    ring
  rw [hdiff]
  have hA : |((K : ℝ) - n * (t : ℝ)) * (stepMean ν / r n)| ≤ |stepMean ν / r n| := by
    rw [abs_mul]
    have hf : |(K : ℝ) - n * (t : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc
      _ ≤ 1 * |stepMean ν / r n| :=
        mul_le_mul_of_nonneg_right hf (abs_nonneg _)
      _ = _ := one_mul _
  have hB : |(((n : ℝ) * stepMean ν - m n) / r n + lam) * (t : ℝ)| ≤
      |((n : ℝ) * stepMean ν - m n) / r n + lam| := by
    rw [abs_mul]
    have ht : |(t : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg t.2.1]
      exact t.2.2
    calc
      _ ≤ _ * 1 := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = _ := mul_one _
  calc
    _ ≤ |stepMean ν / r n| + |((n : ℝ) * stepMean ν - m n) / r n + lam| :=
      (abs_add_le _ _).trans (add_le_add hA hB)
    _ ≤ ε := hn.le

private theorem tendsto_shiftScale_of_uniform {ι : Type*} {l : Filter ι}
    {u : ι → D 1 ℝ} {f : D 1 ℝ} (hu : Tendsto u l (𝓝 f)) (κ : ℝ)
    {g : ι → D 1 ℝ} {g₀ : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hg : ∀ ε > 0, ∀ᶠ i in l, ∀ t, |g i t - g₀ t| ≤ ε) :
    Tendsto (fun i => shiftScale κ (g i) (u i)) l
      (𝓝 (shiftScale κ (ofContinuous g₀) f)) := by
  obtain ⟨σ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hu
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨σ, hdisp, ?_⟩
  have hUC : UniformContinuous g₀ := CompactSpace.uniformContinuous_of_continuous g₀.continuous
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hUC (ε / 3) (by linarith)
  have hdisp' := Metric.tendsto_nhds.mp hdisp (min δ (ε / 3)) (lt_min hδ (by linarith))
  have hpath' := Metric.tendsto_nhds.mp hpath (ε / (3 * (|κ| + 1))) (by positivity)
  filter_upwards [hdisp', hpath', hg (ε / 3) (by linarith)] with i hdi hpi hgi
  have hpoint (t : Set.Icc (0 : ℝ) 1) :
      dist (shiftScale κ (g i) (u i) (σ i t)) (shiftScale κ (ofContinuous g₀) f t) <
        |κ| * (ε / (3 * (|κ| + 1))) + (ε / 3 + ε / 3) := by
    have htime : dist (σ i t) t < δ := by
      have hle : |((σ i t : ℝ)) - t| ≤ ⨆ s, |((σ i s : ℝ)) - s| :=
        le_ciSup (bddAbove_displacement zero_le_one (σ i)) t
      rw [Subtype.dist_eq, Real.dist_eq]
      have hdi' : (⨆ s, |((σ i s : ℝ)) - s|) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (displacement_nonneg (σ i) zero_le_one)] at hdi
        exact hdi.trans_le (min_le_left _ _)
      exact hle.trans_lt hdi'
    have hu : dist (u i (σ i t)) (f t) < ε / (3 * (|κ| + 1)) := by
      have hle := le_ciSup (bddAbove_comp_dist zero_le_one (u i) f (σ i)) t
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hpi
      · exact hle.trans_lt hpi
      · exact le_ciSup_of_le (bddAbove_comp_dist zero_le_one (u i) f (σ i))
          ⟨0, by norm_num⟩ dist_nonneg
    calc
      dist (shiftScale κ (g i) (u i) (σ i t)) (shiftScale κ (ofContinuous g₀) f t) ≤
          |κ| * dist (u i (σ i t)) (f t) +
            (dist (g i (σ i t)) (g₀ (σ i t)) + dist (g₀ (σ i t)) (g₀ t)) := by
        simp only [shiftScale_apply, ofContinuous]
        rw [Real.dist_eq, Real.dist_eq]
        calc
          |κ * u i (σ i t) + g i (σ i t) - (κ * f t + g₀ t)| =
              |κ * (u i (σ i t) - f t) +
                ((g i (σ i t) - g₀ (σ i t)) + (g₀ (σ i t) - g₀ t))| := by
            congr 1
            ring
          _ ≤ |κ| * dist (u i (σ i t)) (f t) +
              (dist (g i (σ i t)) (g₀ (σ i t)) + dist (g₀ (σ i t)) (g₀ t)) := by
            calc
              _ ≤ |κ * (u i (σ i t) - f t)| +
                  |(g i (σ i t) - g₀ (σ i t)) + (g₀ (σ i t) - g₀ t)| :=
                abs_add_le _ _
              _ ≤ |κ * (u i (σ i t) - f t)| +
                  (|(g i (σ i t) - g₀ (σ i t))| + |g₀ (σ i t) - g₀ t|) :=
                add_le_add_right
                  (abs_add_le (g i (σ i t) - g₀ (σ i t)) (g₀ (σ i t) - g₀ t))
                  |κ * (u i (σ i t) - f t)|
              _ = _ := by simp only [abs_mul, Real.dist_eq]
      _ < |κ| * (ε / (3 * (|κ| + 1))) + (ε / 3 + ε / 3) := by
        have hgpt : dist (g i (σ i t)) (g₀ (σ i t)) ≤ ε / 3 := by
          rw [Real.dist_eq]
          exact hgi _
        have hk : |κ| * (ε / (3 * (|κ| + 1))) < ε / 3 := by
          have hk0 : |κ| < |κ| + 1 := by linarith [abs_nonneg κ]
          calc
            _ < (|κ| + 1) * (ε / (3 * (|κ| + 1))) := by gcongr
            _ = ε / 3 := by field_simp
        have hmul : |κ| * dist (u i (σ i t)) (f t) ≤
            |κ| * (ε / (3 * (|κ| + 1))) := by gcongr
        exact add_lt_add_of_le_of_lt hmul
          (add_lt_add_of_le_of_lt hgpt (hδg htime))
  have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
      dist (shiftScale κ (g i) (u i) (σ i t)) (shiftScale κ (ofContinuous g₀) f t)) := by
    simpa only [ofContinuous] using
      bddAbove_comp_dist zero_le_one (shiftScale κ (g i) (u i))
        (shiftScale κ (ofContinuous g₀) f) (σ i)
  have hnonneg : 0 ≤ ⨆ t : Set.Icc (0 : ℝ) 1,
      dist (shiftScale κ (g i) (u i) (σ i t)) (shiftScale κ (ofContinuous g₀) f t) :=
    le_ciSup_of_le hb ⟨0, by norm_num⟩ dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hne : (Set.range fun t : Set.Icc (0 : ℝ) 1 =>
      dist (shiftScale κ (g i) (u i) (σ i t)) (shiftScale κ (ofContinuous g₀) f t)).Nonempty :=
    ⟨_, ⟨⟨0, by norm_num⟩, rfl⟩⟩
  have hK : |κ| * (ε / (3 * (|κ| + 1))) + (ε / 3 + ε / 3) < ε := by
    have hk : |κ| * (ε / (3 * (|κ| + 1))) < ε / 3 := by
      have hk0 : |κ| < |κ| + 1 := by linarith [abs_nonneg κ]
      calc
        _ < (|κ| + 1) * (ε / (3 * (|κ| + 1))) := by gcongr
        _ = ε / 3 := by field_simp
    linarith
  refine (csSup_le hne ?_).trans_lt hK
  intro b hb
  obtain ⟨t, rfl⟩ := hb
  exact (hpoint t).le

private noncomputable def linearContinuousPath (c : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t => c * (t : ℝ), by fun_prop⟩

private theorem movingWalkLaw_tendsto_attracted {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam)) :
    Tendsto (fun n => movingWalkLaw (fun _ => ν) m r n) atTop
      (𝓝 ((stableProcessLaw α 1).map (driftPath lam))) := by
  let hreal := isRealStableAttracted_centered hatt
  have hD := hreal.tendsto_stepPathLaw one_pos
  have hpoint : Tendsto (fun n =>
      (stepPathLaw (centeredAttractedRealLaw ν (stepMean ν)) 1 r n).map
        (shiftScale 1 (movingDrift (m n) (r n) n (stepMean ν)))) atTop
      (𝓝 ((stableProcessLaw α 1).map (shiftScale 1 (linearPath (-lam))))) := by
    obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
      BGW.Probability.exists_tendsto_ae_of_tendsto hD
    let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
    have hg := movingDrift_uniform_attracted hatt hend
    have hlim := BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto V
      (g := fun n ω => shiftScale 1 (movingDrift (m n) (r n) n (stepMean ν)) (X n ω))
      (f := fun ω => shiftScale 1 (linearPath (-lam)) (Y ω))
      (fun n => (measurable_shiftScale 1 _).comp (hXm n))
      ((measurable_shiftScale 1 _).comp hYm) (by
        filter_upwards [hXY] with ω hω
        have hg' : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t,
            |movingDrift (m n) (r n) n (stepMean ν) t - linearContinuousPath (-lam) t| ≤ ε := by
          exact hg
        exact tendsto_shiftScale_of_uniform hω 1 hg')
    have hleft (n : ℕ) : V.map
        (fun ω => shiftScale 1 (movingDrift (m n) (r n) n (stepMean ν)) (X n ω)) =
        (stepPathLaw (centeredAttractedRealLaw ν (stepMean ν)) 1 r n).map
          (shiftScale 1 (movingDrift (m n) (r n) n (stepMean ν))) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [← hXlaw n, Measure.map_map (measurable_shiftScale 1 _) (hXm n)]
      rfl
    have hright : V.map (fun ω => shiftScale 1 (linearPath (-lam)) (Y ω)) =
        (stableProcessLaw α 1).map (shiftScale 1 (linearPath (-lam))) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map]
      rw [← hYlaw, Measure.map_map (measurable_shiftScale 1 _) hYm]
      rfl
    simpa only [hleft, hright] using hlim
  have hlim : shiftScale 1 (linearPath (-lam)) = driftPath lam := by
    funext f
    ext t
    simp [shiftScale_apply, driftPath_apply, linearPath, ofContinuous, sub_eq_add_neg]
  rw [← hlim]
  refine hpoint.congr' (Eventually.of_forall fun n => ?_)
  exact (centered_movingWalkLaw_eq_map_shiftScale ν m r n).symm

end BGW.Probability.BridgeConvergence
