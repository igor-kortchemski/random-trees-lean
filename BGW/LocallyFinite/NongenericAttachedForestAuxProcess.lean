/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedForestAuxPath
public import BGW.LocallyFinite.NongenericAttachedForestAuxPrefix
public import BGW.LocallyFinite.NongenericAttachedForestAuxConditioning
import BGW.LocallyFinite.NongenericAttachedForestAuxClock
import BGW.Skorokhod.Prefix
import BGW.Skorokhod.Postcomp

/-!
# Convergence on each proper attached-size prefix

The deterministic grid uses only the growing prefix. The random degree then changes
the slope, and linear centering introduces at most one grid interval of error.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators
open BGW.Probability.RealWalk
open BGW.Skorokhod
open BGW.StableTrees (stepPathLaw)
open BGW.Looptrees (finiteTreeOrLeaf measurable_finiteTreeOrLeaf)

noncomputable section

/-- Discrete measurable carrier for the finite decoder. -/
local instance processTreeMeasurableSpace :
    MeasurableSpace PlaneTree := ⊤

/-- Measurable singletons in the finite decoder carrier. -/
local instance processTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Discrete measurable carrier for optional finite slots. -/
local instance processSlotMeasurableSpace :
    MeasurableSpace (Option PlaneTree) := ⊤

/-- Measurable singletons in the optional slot carrier. -/
local instance processSlotMeasurableSingletonClass :
    MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

private def detPath (n : ℕ) (γ T b : ℝ) (t : PlaneTree) : D T ℝ :=
  finiteStepPath T ⌊γ * (n : ℝ)⌋₊ b
    (centeredSlots (1 / γ) (attachedTreePrefix t (attachedForestCutoff γ T n)))

private lemma measurable_detPath (n : ℕ) (γ T b : ℝ) :
    Measurable (fun t => detPath n γ T b (finiteTreeOrLeaf t)) :=
  (measurable_of_countable (detPath n γ T b)).comp measurable_finiteTreeOrLeaf

private lemma tendsto_detPath {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ T : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hg : 0 < γ) (hT : 0 < T) (hT1 : T < 1)
    (hn : ∀ᶠ n in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0)
    (ν : ProbabilityMeasure ℝ) (A : ℕ → ℝ)
    (hν : (finiteBienaymeTreeLaw μ).map (fun t : PlaneTree => (t.size : ℝ) - 1 / γ) =
      (ν : Measure ℝ)) {Q : ProbabilityMeasure (D T ℝ)}
    (hQ : Tendsto (fun n : ℕ => stepPathLaw ν T A ⌊γ * (n : ℝ)⌋₊) atTop (𝓝 Q)) :
    Tendsto (fun n => (conditionedProbability μ n).map (fun t =>
      detPath n γ T (A ⌊γ * (n : ℝ)⌋₊) (finiteTreeOrLeaf t))) atTop (𝓝 Q) := by
  let N : ℕ → ℕ := fun n => ⌊γ * (n : ℝ)⌋₊
  let K : ℕ → ℕ := attachedForestCutoff γ T
  let F (n : ℕ) : (Fin (K n) → Option PlaneTree) → D T ℝ :=
    finiteStepPath T (N n) (A (N n)) ∘ centeredSlots (1 / γ)
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_finiteStepPath _ _ _ _).comp (measurable_of_countable _)
  refine tendsto_of_tvDist _ (fun n => stepPathLaw ν T A (N n)) hQ ?_
  apply (tendsto_tvDist_centeredPrefixPaths (N := N) (b := A ∘ N)
    h hγ hT hT1 (1 / γ)).congr'
  filter_upwards [hn] with n hn₀
  have hleft : (↑((conditionedProbability μ n).map
      (fun t => detPath n γ T (A (N n)) (finiteTreeOrLeaf t))) : Measure (D T ℝ)) =
      (attachedTreePrefixLaw μ n (K n)).map (F n) := by
    rw [ProbabilityMeasure.toMeasure_map, conditionedProbability_coe μ hn₀,
      attachedTreePrefixLaw_eq_map]
    exact (Measure.map_map (hF n)
      ((measurable_of_countable (fun t : PlaneTree => attachedTreePrefix t (K n))).comp
        measurable_finiteTreeOrLeaf)).symm
  have hk : ⌊(N n : ℝ) * T⌋₊ ≤ K n := by
    apply Nat.floor_mono
    change (N n : ℝ) * T ≤ γ * T * (n : ℝ)
    rw [mul_right_comm γ T]
    exact mul_le_mul_of_nonneg_right
      (Nat.floor_le (mul_nonneg hg.le (Nat.cast_nonneg n))) hT.le
  have hright : (iidAttachedTreeLaw μ (K n)).map (F n) =
      (stepPathLaw ν T A (N n) : Measure (D T ℝ)) := by
    rw [show F n = finiteStepPath T (N n) (A (N n)) ∘ centeredSlots (1 / γ) from rfl,
      ← Measure.map_map (measurable_finiteStepPath _ _ _ _) (measurable_of_countable _),
      iidAttachedTreeLaw_map_centeredSlots, hν, map_finiteStepPath_pi ν T (N n) A hk]
  change tvDist ((attachedTreePrefixLaw μ n (K n)).map (F n))
    ((iidAttachedTreeLaw μ (K n)).map (F n)) = _
  rw [hleft, hright]

private lemma detPath_apply {n : ℕ} {γ T b : ℝ} (t : PlaneTree) (u : Icc (0 : ℝ) T)
    (hu : ⌊((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) * (u : ℝ)⌋₊ ≤
      attachedForestCutoff γ T n) :
    detPath n γ T b t u =
      partialSum (fun i => (attachedSize t i : ℝ) - 1 / γ)
        ⌊((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) * (u : ℝ)⌋₊ / b := by
  rw [detPath, finiteStepPath, realStepPath_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hk := (Finset.mem_range.mp hi).trans_le hu
  simp [hk, centeredSlots, attachedTreePrefix, PlaneTree.attachedChild, attachedSize]

private lemma scaled_detPath_dist {n : ℕ} {γ T a A b : ℝ} (t : PlaneTree)
    (ha : 0 < a) (haT : a < T) (hT : T ≤ 1) (hg : 0 < γ) (hA : A ≠ 0) (hb : 0 < b)
    (hN : 0 < ⌊γ * (n : ℝ)⌋₊) (hd : 0 < t.maxDegree)
    (hclip : (t.maxDegree : ℝ) / (⌊γ * (n : ℝ)⌋₊ : ℕ) * a ≤ T) :
    dist (restrict (haT.le.trans hT) (attachedSizeProcess γ b t))
      (timeSpaceScale a (ha.le.trans haT.le)
        (detPath n γ T A t, A / b, degreeSlope ⌊γ * (n : ℝ)⌋₊ t.maxDegree)) ≤
      1 / (γ * b) := by
  have : Nonempty (Icc (0 : ℝ) a) := ⟨⟨0, le_rfl, ha.le⟩⟩
  apply (dist_le_iSup_dist _ _).trans
  apply ciSup_le
  intro s
  let N : ℕ := ⌊γ * (n : ℝ)⌋₊
  let d := t.maxDegree
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hd₀ : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hSlope : 0 < (d : ℝ) / N := div_pos hd₀ hN₀
  let u : Icc (0 : ℝ) T :=
    ⟨(d : ℝ) / N * s, mul_nonneg hSlope.le s.2.1,
      (mul_le_mul_of_nonneg_left s.2.2 hSlope.le).trans hclip⟩
  have hu : (N : ℝ) * (u : ℝ) = d * (s : ℝ) := by
    dsimp only [u]
    field_simp
  have hk : ⌊(N : ℝ) * (u : ℝ)⌋₊ ≤ attachedForestCutoff γ T n := by
    apply Nat.floor_mono
    change (N : ℝ) * (u : ℝ) ≤ γ * T * n
    rw [mul_right_comm γ T]
    exact (mul_le_mul_of_nonneg_left u.2.2 hN₀.le).trans
      (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hg.le (Nat.cast_nonneg n)))
        (ha.le.trans haT.le))
  change dist
    (partialSum (fun i => (attachedSize t i : ℝ)) ⌊(d : ℝ) * (s : ℝ)⌋₊ / b -
      (d : ℝ) / (γ * b) * s)
    (A / b * detPath n γ T A t
      ⟨min (((degreeSlope N d : Ioi (0 : ℝ)) : ℝ) * s) T,
        le_min (mul_nonneg (degreeSlope N d).2.le s.2.1) (ha.le.trans haT.le),
        min_le_right _ _⟩) ≤ _
  have hscale : ((degreeSlope N d : Ioi (0 : ℝ)) : ℝ) = (d : ℝ) / N := by
    simp [degreeSlope, hSlope]
  have heval : (⟨min (((degreeSlope N d : Ioi (0 : ℝ)) : ℝ) * s) T,
      le_min (mul_nonneg (degreeSlope N d).2.le s.2.1) (ha.le.trans haT.le),
      min_le_right _ _⟩ : Icc (0 : ℝ) T) = u :=
    Subtype.ext (by
      change min ((degreeSlope N d : ℝ) * (s : ℝ)) T = (u : ℝ)
      rw [hscale, min_eq_left u.2.2])
  rw [heval, detPath_apply t u hk, hu, Real.dist_eq]
  simp only [partialSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have heq : (∑ i ∈ Finset.range ⌊(d : ℝ) * (s : ℝ)⌋₊, (attachedSize t i : ℝ)) / b -
      (d : ℝ) / (γ * b) * s - A / b *
        (((∑ i ∈ Finset.range ⌊(d : ℝ) * (s : ℝ)⌋₊, (attachedSize t i : ℝ)) -
          (⌊(d : ℝ) * (s : ℝ)⌋₊ : ℕ) * (1 / γ)) / A) =
      -((d : ℝ) * (s : ℝ) - (⌊(d : ℝ) * (s : ℝ)⌋₊ : ℕ)) / (γ * b) := by
    field_simp [hA, hb.ne', hg.ne']
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos (mul_pos hg hb)]
  exact div_le_div_of_nonneg_right
    (Nat.abs_sub_floor_le (mul_nonneg hd₀.le s.2.1)) (mul_nonneg hg.le hb.le)

/-- The attached-size path of the decoded finite tree is measurable. -/
lemma measurable_attachedSizeDecode (γ b : ℝ) :
    Measurable (fun t => attachedSizeProcess γ b (finiteTreeOrLeaf t)) :=
  (measurable_of_countable (attachedSizeProcess γ b)).comp measurable_finiteTreeOrLeaf

/-- The actual degree-clock path converges on each strictly interior time interval. -/
lemma tendsto_attachedSizePrefix {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ a T : ℝ} {L : ℝ → ℝ} {b A : ℕ → ℝ} (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hg : 0 < γ)
    (ha : 0 < a) (haT : a < T) (hT : T < 1)
    (hn : ∀ᶠ n in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0)
    (hb : Tendsto b atTop atTop) (hA : ∀ᶠ m in atTop, 0 < A m)
    (hscale : Tendsto (fun n : ℕ => A ⌊γ * (n : ℝ)⌋₊ / b n) atTop (𝓝 1))
    (ν : ProbabilityMeasure ℝ)
    (hν : (finiteBienaymeTreeLaw μ).map (fun t : PlaneTree => (t.size : ℝ) - 1 / γ) =
      (ν : Measure ℝ))
    {Q : ProbabilityMeasure (D T ℝ)}
    (hQ : Tendsto (fun n : ℕ => stepPathLaw ν T A ⌊γ * (n : ℝ)⌋₊) atTop (𝓝 Q))
    (hcont : ∀ᵐ f : D T ℝ ∂(Q : Measure (D T ℝ)), ContinuousAt f ⟨a, ha.le, haT.le⟩) :
    Tendsto (fun n => (conditionedProbability μ n).map (fun t =>
      restrict (haT.le.trans hT.le) (attachedSizeProcess γ (b n) (finiteTreeOrLeaf t))))
      atTop (𝓝 (Q.map (restrict haT.le))) := by
  let N : ℕ → ℕ := fun n => ⌊γ * (n : ℝ)⌋₊
  let P := conditionedProbability μ
  let X := fun n t => detPath n γ T (A (N n)) (finiteTreeOrLeaf t)
  let Z := fun n t => (A (N n) / b n, degreeSlope (N n) (finiteTreeOrLeaf t).maxDegree)
  let Y := fun n t => restrict (haT.le.trans hT.le)
    (attachedSizeProcess γ (b n) (finiteTreeOrLeaf t))
  let F := fun n t => timeSpaceScale a (ha.le.trans haT.le) (X n t, Z n t)
  have hX (n : ℕ) : Measurable (X n) := measurable_detPath _ _ _ _
  have hZ (n : ℕ) : Measurable (Z n) :=
    (measurable_of_countable
      (fun t : PlaneTree => (A (N n) / b n, degreeSlope (N n) t.maxDegree))).comp
      measurable_finiteTreeOrLeaf
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_of_countable (fun t : PlaneTree => restrict (haT.le.trans hT.le)
      (attachedSizeProcess γ (b n) t))).comp measurable_finiteTreeOrLeaf
  have hF (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (fun t : PlaneTree =>
      timeSpaceScale a (ha.le.trans haT.le)
        (detPath n γ T (A (N n)) t, A (N n) / b n, degreeSlope (N n) t.maxDegree))).comp
      measurable_finiteTreeOrLeaf
  have hXlim : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 Q) :=
    tendsto_detPath h hγ hg (ha.trans haT) hT hn ν A hν hQ
  have hdeg : ∀ ε > 0, Tendsto (fun n => (P n : Measure Tree).real
      {t | ε < |((finiteTreeOrLeaf t).maxDegree : ℝ) / N n - 1|}) atTop (𝓝 0) :=
    fun _ he => tendsto_degree_clock_error h hγ hg hn he
  have hZerr (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => (P n : Measure Tree).real
      {t | ε < dist (Z n t) (1, ⟨1, one_pos⟩)}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hdeg ε hε)
    filter_upwards [Metric.tendsto_nhds.mp hscale ε hε] with n hnε
    apply measureReal_mono (h₂ := measure_ne_top _ _)
    intro t ht
    change ε < dist (A (N n) / b n, degreeSlope (N n) (finiteTreeOrLeaf t).maxDegree)
      (1, ⟨1, Set.mem_Ioi.mpr one_pos⟩) at ht
    rw [Prod.dist_eq, lt_max_iff] at ht
    rcases ht with hbad | hbad
    · exact (not_lt_of_ge hnε.le hbad).elim
    · change ε < dist (((degreeSlope (N n) (finiteTreeOrLeaf t).maxDegree) :
        Ioi (0 : ℝ)) : ℝ) (1 : ℝ) at hbad
      by_cases hd : 0 < ((finiteTreeOrLeaf t).maxDegree : ℝ) / N n
      · change ε < |((finiteTreeOrLeaf t).maxDegree : ℝ) / N n - 1|
        simpa only [degreeSlope, dite_eq_left hd, Real.dist_eq] using hbad
      · simp only [degreeSlope, dite_eq_right hd, dist_self] at hbad
        exact (hε.not_gt hbad).elim
  have hFlim : Tendsto (fun n => (P n).map (F n)) atTop (𝓝 (Q.map (restrict haT.le))) :=
    tendsto_map_randomClock P ha haT hX hZ hXlim hcont hZerr
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability P hY hF ?_ hFlim
  intro ε hε
  let δ := min (1 / 2) ((T / a - 1) / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by
    have h := (lt_div_iff₀ ha).mpr (show 1 * a < T by simpa)
    linarith)
  have hN : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hg)
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hdeg δ hδ)
  filter_upwards [hN.eventually_gt_atTop 0, hN.eventually hA,
    hb.eventually_gt_atTop (1 / (γ * ε))] with n hN₀ hA₀ hb₀
  have hbpos : 0 < b n := (by positivity : 0 < 1 / (γ * ε)).trans hb₀
  have hsmall : 1 / (γ * b n) ≤ ε := by
    apply (div_le_iff₀ (mul_pos hg hbpos)).mpr
    have hbε := (div_lt_iff₀ (mul_pos hg hε)).mp hb₀
    nlinarith
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro t ht
  change ε < dist (Y n t) (F n t) at ht
  change δ < |((finiteTreeOrLeaf t).maxDegree : ℝ) / N n - 1|
  by_contra! herr
  have hlo : (1 / 2 : ℝ) ≤ ((finiteTreeOrLeaf t).maxDegree : ℝ) / N n := by
    linarith [(abs_le.mp herr).1, min_le_left (1 / 2 : ℝ) ((T / a - 1) / 2)]
  have hd : 0 < (finiteTreeOrLeaf t).maxDegree := by
    by_contra! hz
    have hz' := Nat.eq_zero_of_le_zero hz
    rw [hz', Nat.cast_zero, zero_div] at hlo
    linarith
  have hup : ((finiteTreeOrLeaf t).maxDegree : ℝ) / N n * a ≤ T := by
    apply (le_div_iff₀ ha).mp
    have hTa := (lt_div_iff₀ ha).mpr (show 1 * a < T by simpa)
    linarith [(abs_le.mp herr).2, min_le_right (1 / 2 : ℝ) ((T / a - 1) / 2)]
  exact ht.not_ge ((scaled_detPath_dist (finiteTreeOrLeaf t) ha haT hT.le hg hA₀.ne'
    hbpos hN₀ hd hup).trans hsmall)

end

end BGW.LocallyFinite.NongenericAttachedForest
