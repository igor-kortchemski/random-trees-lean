/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.FiniteTreeDecode
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.StableTrees.VervaatIto
public import BGW.StableTrees.ExactContourJoint
public import BGW.StableTrees.SurvivalScale
public import BGW.StableTrees.DiscreteBridgeBasic
public import BGW.StableTrees.DiscreteForestTreeLaws
public import BGW.Tree.LocallyFinite
public import BGW.Tree.Height
public import BGW.Skorokhod.VervaatStep
public import BGW.Tree.ObservationLift
public import BGW.MetricMeasure.WeakPerturbation
public import BGW.Looptrees.StableCoding
public import BGW.Looptrees.CodingConvergence
public import BGW.MetricMeasure.ScaledGHDist

/-!
# Vertex-conditioned inputs for stable looptree convergence

Finite decoding of exact-size locally finite BGW trees, their Łukasiewicz path limit,
and the normalized-height estimates needed by the stable looptree convergence theorem.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical NNReal ENNReal
open BGW.Skorokhod BGW.StableTrees

attribute [local instance] planeTreeMeasurableSpace

namespace BGW.Looptrees
open BGW.PlaneTree BGW.StableTrees.DiscreteForest

private theorem admissible_pos {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) : 0 < n := by
  by_contra hn0
  have hz : n = 0 := by omega
  exact hn (by simp [hz, LocallyFinite.sizeEvent_zero])

/-- Height tightness adapter producing EXACTLY hypothesis (ii) of the continuity theorem:
H/B = (BH/n)(n/B²), with n/B²→0 for θ<2. No height bound is assumed.
[CurienKortchemski2014] thm:continuity l. 997, cor:discretencstable l. 1162. -/
theorem tendsto_exactTree_height_div_norming {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hθ : θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (exactTreeLaw μ (q k) : Measure LocallyFinite.Tree).real
        {τ | ε < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B (q k)}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, htail⟩ := exactTree_normalized_height_tight h hqtop hq (η / 2)
    (half_pos hη)
  have hratio : Tendsto (fun k => (q k : ℝ) / (B (q k)) ^ 2) atTop (𝓝 0) :=
    (BGW.StableTrees.Survival.tendsto_natCast_div_norming_sq_of_index_lt h hθ).comp hqtop
  have hsmall : ∀ᶠ k in atTop, (q k : ℝ) / (B (q k)) ^ 2 < ε / M :=
    hratio.eventually_lt_const (div_pos hε hM)
  filter_upwards [htail, hsmall] with k hk hkc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {τ | ε < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B (q k)} ⊆
      {τ | M < B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) / (q k : ℝ)} := by
    intro τ hbad
    by_contra hnot
    have hle : B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) /
        (q k : ℝ) ≤ M := le_of_not_gt hnot
    have hB := norming_pos_of_admissible h (hq k)
    have hn : (0 : ℝ) < q k := by exact_mod_cast admissible_pos (hq k)
    have hid : ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B (q k) =
        (B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) / (q k : ℝ)) *
          ((q k : ℝ) / (B (q k)) ^ 2) := by
      field_simp [hB.ne', hn.ne']
    have hX : 0 ≤ B (q k) * ((finiteTreeOrLeaf τ).treeHeight : ℝ) /
        (q k : ℝ) := by positivity
    have hc : 0 ≤ (q k : ℝ) / (B (q k)) ^ 2 := by positivity
    have hprod := (mul_le_mul_of_nonneg_right hle hc).trans_lt
      (mul_lt_mul_of_pos_left hkc hM)
    have hMe : M * (ε / M) = ε := by field_simp [hM.ne']
    rw [hMe] at hprod
    change ε < ((finiteTreeOrLeaf τ).treeHeight : ℝ) / B (q k) at hbad
    rw [hid] at hbad
    exact (not_lt_of_ge hprod.le) hbad
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (hk.trans (half_lt_self hη))

end BGW.Looptrees

namespace BGW.Looptrees

open BGW.PlaneTree

/-- Observation measurability with the local discrete tree structure;
[CurienKortchemski2014] thm:continuity l. 993–998,1033. This helper adds no premise to
the continuity theorem. -/
theorem measurable_scaledTreeObservation :
    Measurable BGW.Probability.scaledTreeObservation := by
  exact BGW.Probability.measurable_treeObservation_maps.1

/-- Slutsky on varying laws: marginal path convergence and height-error
convergence in probability give the exact joint-law hypothesis. Strict tails use
`Measure.real`, matching `WeakPerturbation`; no independence or common sample space.
The error is nonnegative, so `ε < height / b` equals `ε < |height / b|` for `ε > 0`.
[CurienKortchemski2014] thm:continuity (i)+(ii), l. 993–998, proof l. 1033. -/
theorem tendsto_scaledTreeObservation_of_path_height
    (P : ℕ → ProbabilityMeasure (PlaneTree × Ioi (0 : ℝ)))
    (Q : ProbabilityMeasure (D 1 ℝ))
    (hpath : Tendsto (fun n => (P n).map
      (fun z => stepPath z.1.increments z.2)) atTop (𝓝 Q))
    (hheight : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (PlaneTree × Ioi (0 : ℝ))).real
        {z | ε < (z.1.treeHeight : ℝ) / z.2}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map BGW.Probability.scaledTreeObservation) atTop
      (𝓝 (Q.map BGW.Probability.treeLimitObservation)) := by
  let F : ℕ → (PlaneTree × Ioi (0 : ℝ)) → BGW.Probability.TreeObservation :=
    fun _ => BGW.Probability.scaledTreeObservation
  let G : ℕ → (PlaneTree × Ioi (0 : ℝ)) → BGW.Probability.TreeObservation :=
    fun _ z => (stepPath z.1.increments z.2, 0)
  have hF : ∀ n, Measurable (F n) := fun _ => measurable_scaledTreeObservation
  have hG : ∀ n, Measurable (G n) := fun _ =>
    measurable_scaledTreeObservation.fst.prodMk measurable_const
  have hdist (n : ℕ) (z : PlaneTree × Ioi (0 : ℝ)) :
      dist (F n z) (G n z) = (z.1.treeHeight : ℝ) / z.2 := by
    dsimp only [F, G, BGW.Probability.scaledTreeObservation]
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
    exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) z.2.2.le)
  have herr : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (PlaneTree × Ioi (0 : ℝ))).real
        {z | ε < dist (F n z) (G n z)}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [hdist] using hheight ε hε
  have hcomp (n : ℕ) :
      ((P n).map (fun z => stepPath z.1.increments z.2)).map
        BGW.Probability.treeLimitObservation = (P n).map (G n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    dsimp only [G]
    have hstep : Measurable (fun z : PlaneTree × Ioi (0 : ℝ) =>
        stepPath z.1.increments z.2) := measurable_scaledTreeObservation.fst
    rw [Measure.map_map BGW.Probability.measurable_treeObservation_maps.2.2.2
      hstep]
    rfl
  have hlim : Tendsto (fun n => (P n).map (G n)) atTop
      (𝓝 (Q.map BGW.Probability.treeLimitObservation)) := by
    have hc : Continuous BGW.Probability.treeLimitObservation := by
      exact continuous_id.prodMk continuous_const
    have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpath
      hc
    simpa only [hcomp] using hm
  simpa only [F] using BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    P hF hG herr hlim

end BGW.Looptrees

namespace BGW.Looptrees

open GromovHausdorff

attribute [local instance] ghMeasurableSpace ghBorelSpace

/-- Stable looptree probability law, with GH Borel structure. Defined for
every θ; the stable looptree interpretation here uses 1<θ<2, while levyExcLaw remains
genuine at θ = 2. [CurienKortchemski2014] thm:continuity l. 999–1000,
cor:discretencstable l. 1156–1163. -/
def looptreeLaw (θ : ℝ) : ProbabilityMeasure GHSpace :=
  (levyExcLaw θ).map looptreeGH

end BGW.Looptrees

namespace BGW.Looptrees

open BGW.PlaneTree BGW.MetricMeasure GromovHausdorff
open BGW.StableTrees.DiscreteForest

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- Random-scale LoopPrime GH observation, using reciprocalScale rather than
an untyped scaling notation. [CurienKortchemski2014] thm:continuity,
l. 993–1000,1040–1044. -/
def scaledLoopPrimeGH (z : PlaneTree × Ioi (0 : ℝ)) : GHSpace :=
  toGHSpace (ScaledMetric (reciprocalScale z.2 z.2.2) (LoopPrimePoint z.1))

/-- Random-scale Loop GH observation; [CurienKortchemski2014] thm:continuity,
l. 999–1000. -/
def scaledLoopGH (z : PlaneTree × Ioi (0 : ℝ)) : GHSpace :=
  toGHSpace (ScaledMetric (reciprocalScale z.2 z.2.2) (LoopPoint z.1))

/-- Measurability of discrete GH observations, needed for genuine pushforwards;
[CurienKortchemski2014] thm:continuity l. 999–1000,1033–1044. -/
theorem measurable_scaledLoopGH_maps :
    Measurable scaledLoopPrimeGH ∧ Measurable scaledLoopGH := by
  have hc (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X] :
      Continuous (fun b : Ioi (0 : ℝ) =>
        toGHSpace (ScaledMetric (reciprocalScale b b.2) X)) := by
    rw [continuous_iff_continuousAt]
    intro b
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hr : Tendsto (fun c : Ioi (0 : ℝ) =>
        |1 / (c : ℝ) - 1 / (b : ℝ)| * Metric.diam (univ : Set X))
        (𝓝 b) (𝓝 0) := by
      have hdiv := (continuous_const (y := (1 : ℝ))).div continuous_subtype_val
        (fun c : Ioi (0 : ℝ) => ne_of_gt c.2)
      simpa using ((hdiv.tendsto b).sub (tendsto_const_nhds (x := 1 / (b : ℝ)))).abs.mul_const
        (Metric.diam (univ : Set X))
    apply squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) hr
    exact BGW.MetricMeasure.ghDist_scaledMetric_scaledMetric_le
      (reciprocalScale c c.2) (reciprocalScale b b.2)
  constructor
  · exact measurable_from_prod_countable_right fun τ => (hc (LoopPrimePoint τ)).measurable
  · exact measurable_from_prod_countable_right fun τ => (hc (LoopPoint τ)).measurable


/-- Random positive scales: both source hypotheses imply convergence of LoopPrime
and Loop laws, retaining their original joint tree/scale law.
[CurienKortchemski2014] thm:continuity l. 993–1000,1033–1119, generalized additively. -/
theorem tendsto_scaledLoop_laws
    {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (P : ℕ → ProbabilityMeasure (PlaneTree × Ioi (0 : ℝ)))
    (hpath : Tendsto (fun n => (P n).map
      (fun z => stepPath z.1.increments z.2)) atTop (𝓝 (levyExcLaw θ)))
    (hheight : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (PlaneTree × Ioi (0 : ℝ))).real
        {z | ε < (z.1.treeHeight : ℝ) / z.2}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map scaledLoopPrimeGH) atTop (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun n => (P n).map scaledLoopGH) atTop (𝓝 (looptreeLaw θ)) := by
  have hjoint := tendsto_scaledTreeObservation_of_path_height P (levyExcLaw θ) hpath hheight
  obtain ⟨T, X, Y, hT, hX, hY, _, hJ, _, hYlaw, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_scaledTree_lift P (levyExcLaw θ) hjoint
  let Z := fun n ω => (T n ω, BGW.Probability.recoveredTreeScale (X n ω))
  have hZ (n : ℕ) : Measurable (Z n) :=
    (hT n).prodMk (BGW.Probability.measurable_recoveredTreeScale.comp (hX n))
  have hZlaw (n : ℕ) : Measure.map (Z n) (volume : Measure unitInterval) =
      (P n : Measure (PlaneTree × Ioi (0 : ℝ))) := by
    have hj := congrArg (Measure.map Prod.fst) (hJ n)
    rw [Measure.map_map measurable_fst
      ((hZ n).prodMk (hX n)), Measure.map_map measurable_fst
      BGW.Probability.measurable_treeObservation_maps.2.2.1] at hj
    change Measure.map (Z n) (volume : Measure unitInterval) =
      Measure.map id (P n : Measure _) at hj
    simpa only [Measure.map_id] using hj
  have hgood : ∀ᵐ ω ∂(volume : Measure unitInterval), Y ω ∈ goodLoopExcursions := by
    apply ae_of_ae_map hY.aemeasurable
    rw [hYlaw]
    exact (mem_ae_iff_prob_eq_one measurableSet_goodLoopExcursions).mpr
      (levyExcLaw_goodLoopExcursions hθ)
  have hconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => scaledLoopPrimeGH (Z n ω)) atTop (𝓝 (looptreeGH (Y ω))) ∧
      Tendsto (fun n => scaledLoopGH (Z n ω)) atTop (𝓝 (looptreeGH (Y ω))) := by
    filter_upwards [hae, hgood] with ω hω hg
    have hp : Tendsto (fun n => stepPath (T n ω).increments
        (BGW.Probability.scaleFromObservation (X n ω))) atTop (𝓝 (Y ω)) :=
      hω.2.2.1.congr' (Eventually.of_forall fun n => (hω.1 n).2.1)
    have hh : Tendsto (fun n => ((T n ω).treeHeight : ℝ) /
        BGW.Probability.scaleFromObservation (X n ω)) atTop (𝓝 0) :=
      hω.2.2.2.congr' (Eventually.of_forall fun n => (hω.1 n).2.2)
    have heq : looptreeGH (Y ω) = toGHSpace (CodedLooptree ⟨Y ω, hg.1⟩) :=
      dite_eq_left hg.1
    rw [heq]
    exact ⟨toGHSpace_loopPrime_tendsto (fun n => T n ω)
      (fun n => BGW.Probability.scaleFromObservation (X n ω))
      (fun n => (hω.1 n).1) ⟨Y ω, hg.1⟩ hp hh hg.2,
      toGHSpace_loop_tendsto (fun n => T n ω)
      (fun n => BGW.Probability.scaleFromObservation (X n ω))
      (fun n => (hω.1 n).1) ⟨Y ω, hg.1⟩ hp hh hg.2⟩
  have transfer (f : PlaneTree × Ioi (0 : ℝ) → GHSpace) (hf : Measurable f)
      (hc : ∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => f (Z n ω)) atTop (𝓝 (looptreeGH (Y ω)))) :
      Tendsto (fun n => (P n).map f) atTop (𝓝 (looptreeLaw θ)) := by
    have hd := tendstoInDistribution_of_ae_tendsto
      (fun n => (hf.comp (hZ n)).aemeasurable)
      (measurable_looptreeGH.comp hY).aemeasurable hc
    have hn (n : ℕ) : Measure.map (fun ω => f (Z n ω))
        (volume : Measure unitInterval) = Measure.map f (P n : Measure _) := by
      rw [← hZlaw n, Measure.map_map hf (hZ n)]
      rfl
    have hl : Measure.map (fun ω => looptreeGH (Y ω))
        (volume : Measure unitInterval) = (looptreeLaw θ : Measure GHSpace) := by
      change _ = Measure.map looptreeGH (levyExcLaw θ : Measure (D 1 ℝ))
      rw [← hYlaw, Measure.map_map measurable_looptreeGH hY]
      rfl
    have hn' (n : ℕ) :
        (Measure.map (fun ω => f (Z n ω)) (volume : Measure unitInterval)).toProbabilityMeasure =
          (P n).map f := ProbabilityMeasure.toMeasure_injective (hn n)
    have hl' :
        (Measure.map (fun ω => looptreeGH (Y ω))
          (volume : Measure unitInterval)).toProbabilityMeasure = looptreeLaw θ :=
      ProbabilityMeasure.toMeasure_injective hl
    have ht := hd.tendsto
    change Tendsto (fun n => (Measure.map (fun ω => f (Z n ω))
      (volume : Measure unitInterval)).toProbabilityMeasure) atTop
      (𝓝 ((Measure.map (fun ω => looptreeGH (Y ω))
        (volume : Measure unitInterval)).toProbabilityMeasure)) at ht
    rw [hl'] at ht
    exact ht.congr' (Eventually.of_forall hn')
  exact ⟨transfer _ measurable_scaledLoopGH_maps.1 (hconv.mono fun _ h => h.1),
    transfer _ measurable_scaledLoopGH_maps.2 (hconv.mono fun _ h => h.2)⟩


/-- Named deterministic-scale specialization, retaining hypotheses (i) and (ii).
No separate divergence hypothesis on `b` is needed; [CurienKortchemski2014]
thm:continuity l. 993–1000. -/
theorem tendsto_scaledLoop_laws_deterministic
    {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (P : ℕ → ProbabilityMeasure PlaneTree) (b : ℕ → Ioi (0 : ℝ))
    (hpath : Tendsto (fun n => (P n).map
      (fun τ => stepPath τ.increments (b n))) atTop (𝓝 (levyExcLaw θ)))
    (hheight : ∀ ε > 0, Tendsto (fun n => (P n : Measure PlaneTree).real
      {τ | ε < (τ.treeHeight : ℝ) / (b n : ℝ)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (fun τ => scaledLoopPrimeGH (τ, b n))) atTop
      (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun n => (P n).map (fun τ => scaledLoopGH (τ, b n))) atTop
      (𝓝 (looptreeLaw θ)) := by
  let R := fun n => (P n).map (fun τ => (τ, b n))
  have hm (n : ℕ) : Measurable (fun τ : PlaneTree => (τ, b n)) :=
    measurable_id.prodMk measurable_const
  have hmap {E : Type} [MeasurableSpace E] (n : ℕ)
      (f : PlaneTree × Ioi (0 : ℝ) → E) (hf : Measurable f) :
      (R n).map f = (P n).map (fun τ => f (τ, b n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hf (hm n)
  have hp : Tendsto (fun n => (R n).map
      (fun z => stepPath z.1.increments z.2)) atTop (𝓝 (levyExcLaw θ)) := by
    apply hpath.congr'
    filter_upwards with n
    exact (hmap n (fun z => stepPath z.1.increments z.2)
      measurable_scaledTreeObservation.fst).symm
  have hh : ∀ ε > 0, Tendsto (fun n =>
      (R n : Measure (PlaneTree × Ioi (0 : ℝ))).real
        {z | ε < (z.1.treeHeight : ℝ) / z.2}) atTop (𝓝 0) := by
    intro ε hε
    have hs : MeasurableSet {z : PlaneTree × Ioi (0 : ℝ) |
        ε < (z.1.treeHeight : ℝ) / z.2} :=
      measurableSet_lt measurable_const measurable_scaledTreeObservation.snd
    simpa only [R, ProbabilityMeasure.toMeasure_map, map_measureReal_apply
      (hm _) hs, Set.preimage_ofPred_eq] using hheight ε hε
  have hc := tendsto_scaledLoop_laws hθ R hp hh
  exact ⟨hc.1.congr' (Eventually.of_forall fun n =>
    hmap n scaledLoopPrimeGH measurable_scaledLoopGH_maps.1),
    hc.2.congr' (Eventually.of_forall fun n =>
      hmap n scaledLoopGH measurable_scaledLoopGH_maps.2)⟩


/-- Vertex conditioning for the actual `exactTreeLaw` on locally finite trees:
Loop AND LoopPrime at scale 1/B(q k) converge to the same stable looptree law.
Only StableDomain, θ<2 and unbounded admissible sizes are assumed; in particular
there is no aperiodicity premise. [CurienKortchemski2014] thm:continuity
l. 993–1000 and its vertex application, cor:discretencstable l. 1156–1163 for the
height argument. -/
theorem tendsto_exactTree_loop_laws {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      toGHSpace (ScaledMetric
        (reciprocalScale (B (q k)) (norming_pos_of_admissible h (hq k)))
        (LoopPoint (finiteTreeOrLeaf τ))))) atTop (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (exactTreeLaw μ (q k)).map (fun τ =>
      toGHSpace (ScaledMetric
        (reciprocalScale (B (q k)) (norming_pos_of_admissible h (hq k)))
        (LoopPrimePoint (finiteTreeOrLeaf τ))))) atTop (𝓝 (looptreeLaw θ)) := by
  let b : ℕ → Ioi (0 : ℝ) :=
    fun k => ⟨B (q k), norming_pos_of_admissible h (hq k)⟩
  have hp : Tendsto (fun k => (exactPlaneTreeLaw μ (q k)).map
      (fun τ => stepPath τ.increments (b k))) atTop (𝓝 (levyExcLaw θ)) :=
    tendsto_exactPlaneTree_stepPath h hqtop hq
  have hh : ∀ ε > 0, Tendsto (fun k => (exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
      {τ | ε < (τ.treeHeight : ℝ) / (b k : ℝ)}) atTop (𝓝 0) := by
    intro ε hε
    have hs (k : ℕ) : MeasurableSet {τ : PlaneTree |
        ε < (τ.treeHeight : ℝ) / (b k : ℝ)} := MeasurableSet.of_discrete
    simpa only [exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply measurable_finiteTreeOrLeaf (hs _),
      Set.preimage_ofPred_eq, b] using
      tendsto_exactTree_height_div_norming h hθ.2 hqtop hq ε hε
  have hc := tendsto_scaledLoop_laws_deterministic hθ
    (fun k => exactPlaneTreeLaw μ (q k)) b hp hh
  have hm (k : ℕ) (f : PlaneTree → GHSpace) (hf : Measurable f) :
      (exactPlaneTreeLaw μ (q k)).map f =
        (exactTreeLaw μ (q k)).map (fun τ => f (finiteTreeOrLeaf τ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hf measurable_finiteTreeOrLeaf
  have hpmeas (k : ℕ) : Measurable (fun τ => scaledLoopPrimeGH (τ, b k)) :=
    measurable_scaledLoopGH_maps.1.comp (measurable_id.prodMk measurable_const)
  have hlmeas (k : ℕ) : Measurable (fun τ => scaledLoopGH (τ, b k)) :=
    measurable_scaledLoopGH_maps.2.comp (measurable_id.prodMk measurable_const)
  have hl := hc.2.congr' (Eventually.of_forall fun k =>
    hm k (fun τ => scaledLoopGH (τ, b k)) (hlmeas k))
  have hp' := hc.1.congr' (Eventually.of_forall fun k =>
    hm k (fun τ => scaledLoopPrimeGH (τ, b k)) (hpmeas k))
  exact ⟨hl, hp'⟩


end BGW.Looptrees
