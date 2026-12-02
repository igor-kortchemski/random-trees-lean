/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.NoncrossingTreeCoding
public import BGW.Laminations.UniformStableTriangulation
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
import all BGW.Laminations.UniformlyEmbeddedTreeAuxJumps
import all BGW.Laminations.UniformlyEmbeddedTreeAuxCoupling
import BGW.Probability.SkorokhodLift
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Independence.InfinitePi

/-!
# Uniformly embedded plane trees

The uniform law on the embedded-tree fibre of a plane tree, its independent
left-corner description and its stable-triangulation limit for size-conditioned
critical Bienaymé trees.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

open scoped BGW.Laminations

/- The discrete plane-tree structure of the vertex-conditioned supplier. -/
attribute [local instance] planeTreeMeasurableSpace

attribute [local instance] noncrossingTreeMeasurableSpace noncrossingTreeDiscreteMeasurableSpace

/-- The image of a uniform embedding in the compact subsets of the disk. When `n = 0` or
`t.size ≠ n`, no uniform embedding of `t` with `n` boundary labels exists, and the value is the
Dirac mass at `codedCompactsOfRelation ∅`, the compact coded by the empty chord relation, so that
every value is a probability measure; only the values with `0 < n` and `t.size = n` are used. -/
def uniformEmbeddingCompacts (n : ℕ) (t : PlaneTree) : Measure (NonemptyCompacts ClosedDisk) :=
  if h : 0 < n ∧ t.size = n then (uniformEmbeddingLaw h.1 t).map noncrossingTreeCompacts
  else Measure.dirac (codedCompactsOfRelation ∅)

/-- Every value of `uniformEmbeddingCompacts` is a probability measure. -/
instance isProbabilityMeasure_uniformEmbeddingCompacts (n : ℕ) (t : PlaneTree) :
    IsProbabilityMeasure (uniformEmbeddingCompacts n t) := by
  classical
  by_cases h : 0 < n ∧ t.size = n
  · simp only [uniformEmbeddingCompacts, h]
    let _ := isProbabilityMeasure_uniformEmbeddingLaw h.1 h.2
    infer_instance
  · simp only [uniformEmbeddingCompacts, h]
    change IsProbabilityMeasure (Measure.dirac (codedCompactsOfRelation ∅))
    infer_instance

private theorem quantileCorners_mem_choices (t : PlaneTree) {n : ℕ}
    (u : Fin n → unitInterval) : quantileCorners t u ∈ leftCornerChoices t n := by
  apply mem_leftCornerChoices_iff.mpr
  refine ⟨fun i => ?_, fun h => by simp [quantileCorners]⟩
  by_cases hi : i.1 = 0
  · simp [quantileCorners, hi]
  · simp only [quantileCorners, ite_eq_right hi, quantileCorner]
    exact min_le_left _ _

private def treeCornerCompacts {n : ℕ} (hn : 0 < n)
    (p : PlaneTree × (Fin n → ℕ)) : NonemptyCompacts ClosedDisk :=
  if h : p.1.size = n ∧ p.2 ∈ leftCornerChoices p.1 n then
    noncrossingTreeCompacts (leftCornerInverse hn
      ⟨⟨p.1, h.1⟩, ⟨p.2, mem_leftCornerChoices_iff.mp h.2⟩⟩)
  else codedCompactsOfRelation ∅

private theorem measurable_treeCornerCompacts {n : ℕ} (hn : 0 < n) :
    Measurable (treeCornerCompacts hn) := by
  let _ : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
  exact measurable_of_countable _

private theorem map_treeCornerCompacts_uniformLeftCornerLaw {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) (ht : t.size = n) :
    (uniformLeftCornerLaw t n).map (fun c => treeCornerCompacts hn (t, c)) =
      uniformEmbeddingCompacts n t := by
  classical
  have hm : Measurable (fun c => treeCornerCompacts hn (t, c)) :=
    (measurable_treeCornerCompacts hn).comp measurable_prodMk_left
  rw [← map_leftCorners_uniformEmbeddingLaw hn ht, Measure.map_map hm measurable_from_top,
    uniformEmbeddingCompacts, dite_eq_left ⟨hn, ht⟩]
  apply Measure.map_congr
  have ha : ∀ᵐ θ ∂uniformEmbeddingLaw hn t, θ ∈ shapeFiber hn t := by
    change (uniformEmbeddingLaw hn t) {θ | θ ∉ shapeFiber hn t} = 0
    rw [uniformEmbeddingLaw, Measure.uniformOfFinset_apply]
    have hempty : (shapeFiber hn t).filter (fun θ => θ ∉ shapeFiber hn t) = ∅ := by
      ext θ
      simp
    simp [hempty]
  filter_upwards [ha] with θ hθ
  have hshape : shape hn θ = t := by simpa [shapeFiber] using hθ
  have hsz := size_shape hn θ
  change treeCornerCompacts hn (t, (leftCorners hn θ).1) = noncrossingTreeCompacts θ
  subst t
  have hc : (leftCorners hn θ).1 ∈ leftCornerChoices (shape hn θ) n :=
    mem_leftCornerChoices_iff.mpr (leftCorners hn θ).2
  rw [treeCornerCompacts, dite_eq_left ⟨hsz, hc⟩]
  exact congrArg noncrossingTreeCompacts (leftCornerInverse_noncrossingTreeEquiv hn θ)

/-- At an admissible size, the decoded exact-size law is supported on plane trees of that size.
This is the decoded corollary of the supplier's finite-tree support theorem. -/
private theorem ae_size_exactPlaneTreeLaw {μ : PMF ℕ} {n : ℕ} (hn : Admissible μ n) :
    ∀ᵐ τ ∂(BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree), τ.size = n := by
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    MeasureTheory.ae_map_iff BGW.Looptrees.measurable_finiteTreeOrLeaf.aemeasurable
      MeasurableSet.of_discrete]
  filter_upwards [BGW.Looptrees.ae_exactTreeLaw_finite_size hn] with τ hτ
  exact hτ.2

/-- The compact-valued kernel is measurable because its plane-tree source has the top
measurable structure. -/
private theorem measurable_uniformEmbeddingCompacts (n : ℕ) :
    Measurable (uniformEmbeddingCompacts n) := by
  exact measurable_from_top

/-- Mixing the uniform-embedding laws over a size-conditioned tree gives a probability
measure. -/
private theorem isProbabilityMeasure_bind_uniformEmbeddingCompacts (μ : PMF ℕ) (n : ℕ) :
    IsProbabilityMeasure ((BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree).bind
      (uniformEmbeddingCompacts n)) := by
  exact isProbabilityMeasure_bind (measurable_uniformEmbeddingCompacts n).aemeasurable
    (Filter.Eventually.of_forall fun _ => inferInstance)

/-- The law of `Θ^U(τ_n)` for a Bienaymé tree `τ_n` with offspring law `μ` conditioned on `n`
vertices. It is meaningful at admissible sizes. Otherwise the supplier's leaf fallback and the
wrong-size fibre fallback give the Dirac mass at the zero-chord/root-point compact. -/
@[no_expose] def uniformlyEmbeddedTreeLaw (μ : PMF ℕ) (n : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨(BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree).bind (uniformEmbeddingCompacts n),
    isProbabilityMeasure_bind_uniformEmbeddingCompacts μ n⟩

/-- The public coercion to a measure recovers the exact-size tree law bound to the uniform
embedding kernel, without exposing the private probability proof. -/
@[simp] theorem coe_uniformlyEmbeddedTreeLaw (μ : PMF ℕ) (n : ℕ) :
    (uniformlyEmbeddedTreeLaw μ n : Measure (NonemptyCompacts ClosedDisk)) =
      (BGW.Looptrees.exactPlaneTreeLaw μ n : Measure PlaneTree).bind
        (uniformEmbeddingCompacts n) := by
  rfl

/-- The height divided by size vanishes in probability under the decoded exact-size laws. -/
private theorem exactPlaneTree_height_sublinear {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    ∀ ε > 0, Tendsto (fun k =>
      (BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree).real
        {τ | ε < (τ.treeHeight : ℝ) / q k}) atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM, htight⟩ :=
    BGW.Looptrees.exactTree_normalized_height_tight h hqtop hq δ hδ
  filter_upwards [htight,
    ((BGW.StableTrees.Scalar.tendsto_atTop h).comp hqtop).eventually_ge_atTop (M / ε)]
    with k hk hBk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hm : MeasurableSet {τ : PlaneTree | ε < (τ.treeHeight : ℝ) / q k} :=
    MeasurableSet.of_discrete
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply BGW.Looptrees.measurable_finiteTreeOrLeaf hm]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans_lt hk
  intro τ hτ
  change ε < ((BGW.Looptrees.finiteTreeOrLeaf τ).treeHeight : ℝ) / q k at hτ
  have hpos := BGW.Looptrees.norming_pos_of_admissible h (hq k)
  have hM' := (div_le_iff₀ hε).mp hBk
  change M < B (q k) * ((BGW.Looptrees.finiteTreeOrLeaf τ).treeHeight : ℝ) / q k
  rw [mul_div_assoc]
  exact hM'.trans_lt (mul_lt_mul_of_pos_left hτ hpos)

/-- Lift the joint observation of the walk and normalized height while retaining every
size-conditioned plane-tree marginal. -/
private theorem exists_coupled_walk_height {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, Admissible μ (q k)) :
    ∃ (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ k, Measurable (T k)) ∧ Measurable Z ∧
      (∀ k, (volume : Measure unitInterval).map (T k) =
        (BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree)) ∧
      (volume : Measure unitInterval).map Z = (levyExcLaw α : Measure (D 1 ℝ)) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ k, (T k ω).size = q k) ∧
        Tendsto (fun k => stepPath (T k ω).increments (B (q k))) atTop (𝓝 (Z ω)) ∧
        Tendsto (fun k => ((T k ω).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
  let _ : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
  let P := fun k => BGW.Looptrees.exactPlaneTreeLaw μ (q k)
  let w (k : ℕ) (τ : PlaneTree) := stepPath τ.increments (B (q k))
  let F (k : ℕ) (τ : PlaneTree) := (w k τ, (τ.treeHeight : ℝ) / q k)
  let G (k : ℕ) (τ : PlaneTree) := (w k τ, (0 : ℝ))
  let g : D 1 ℝ → D 1 ℝ × ℝ := fun z => (z, 0)
  let Q := (levyExcLaw α).map g
  have hF (k : ℕ) : Measurable (F k) := measurable_from_top
  have hG (k : ℕ) : Measurable (G k) := measurable_from_top
  have hg : Continuous g := continuous_id.prodMk continuous_const
  have hcomp (k : ℕ) : ((P k).map (w k)).map g = (P k).map (G k) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hg.measurable measurable_from_top
  have hGlim : Tendsto (fun k => (P k).map (G k)) atTop (𝓝 Q) := by
    have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (BGW.Looptrees.tendsto_exactPlaneTree_stepPath h hqtop hq) hg
    simpa only [P, w, hcomp] using hlim
  have hdist (k : ℕ) (τ : PlaneTree) :
      dist (F k τ) (G k τ) = (τ.treeHeight : ℝ) / q k := by
    dsimp only [F, G]
    have hpos : 0 ≤ (τ.treeHeight : ℝ) / q k := by positivity
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hpos, max_eq_right hpos]
  have herr : ∀ ε > 0,
      Tendsto (fun k => (P k : Measure PlaneTree).real {τ | ε < dist (F k τ) (G k τ)})
        atTop (𝓝 0) := by
    intro ε hε
    simpa only [hdist] using exactPlaneTree_height_sublinear h hqtop hq ε hε
  have hlim := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    P hF hG herr hGlim
  obtain ⟨T, X, Y, hT, hX, hY, hJ, hYL, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P F hF Q hlim
  have hTL (k : ℕ) : (volume : Measure unitInterval).map (T k) = (P k : Measure PlaneTree) := by
    have h := congrArg (Measure.map Prod.fst) (hJ k)
    have hgraph : Measurable (fun c : PlaneTree => (c, F k c)) :=
      measurable_id.prodMk (hF k)
    rw [Measure.map_map measurable_fst ((hT k).prodMk (hX k)),
      Measure.map_map measurable_fst hgraph] at h
    change (volume : Measure unitInterval).map (T k) = (P k : Measure PlaneTree).map id at h
    rwa [Measure.map_id] at h
  have hsize : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k, (T k ω).size = q k := by
    apply ae_all_iff.mpr
    intro k
    apply ae_of_ae_map (hT k).aemeasurable (p := fun t => t.size = q k)
    rw [hTL k]
    exact ae_size_exactPlaneTreeLaw (hq k)
  have hYzero : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y ω).2 = 0 := by
    apply ae_of_ae_map hY.aemeasurable (p := fun x => x.2 = (0 : ℝ))
    rw [hYL]
    change ∀ᵐ x ∂((levyExcLaw α : Measure (D 1 ℝ)).map g), x.2 = 0
    exact (MeasureTheory.ae_map_iff hg.measurable.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr
        (Eventually.of_forall fun _ => rfl)
  have hZL : (volume : Measure unitInterval).map (fun ω => (Y ω).1) =
      (levyExcLaw α : Measure (D 1 ℝ)) := by
    change (volume : Measure unitInterval).map (Prod.fst ∘ Y) = _
    rw [← Measure.map_map measurable_fst hY, hYL]
    change ((levyExcLaw α : Measure (D 1 ℝ)).map g).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg.measurable]
    exact Measure.map_id
  refine ⟨T, fun ω => (Y ω).1, hT, hY.fst, hTL, hZL, ?_⟩
  filter_upwards [hae, hsize, hYzero] with ω hω hs hz
  have hobs : Tendsto (fun k => F k (T k ω)) atTop (𝓝 (Y ω)) :=
    hω.2.congr (fun k => hω.1 k)
  have hp := (continuous_fst.tendsto (Y ω)).comp hobs
  change Tendsto (fun k => stepPath (T k ω).increments (B (q k))) atTop (𝓝 (Y ω).1) at hp
  refine ⟨hs, hp, ?_⟩
  have hh := (continuous_snd.tendsto (Y ω)).comp hobs
  change Tendsto (fun k => ((T k ω).treeHeight : ℝ) / q k) atTop (𝓝 (Y ω).2) at hh
  rw [hz] at hh
  exact hh

private theorem measurableSet_pointwise_tendsto {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : ℕ → Ω → E} {G : Ω → E} (hF : ∀ k, Measurable (F k)) (hG : Measurable G) :
    MeasurableSet {p | Tendsto (fun k => F k p) atTop (𝓝 (G p))} := by
  let rad (m : ℕ) := (1 : ℝ) / (m + 1)
  have heq : {p | Tendsto (fun k => F k p) atTop (𝓝 (G p))} =
      ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, {p | N ≤ k → dist (F k p) (G p) < rad m} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.tendsto_atTop]
    constructor
    · intro h m
      exact h (rad m) (by dsimp [rad]; positivity)
    · intro h δ hδ
      obtain ⟨m, hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hδ)).exists
      obtain ⟨N, hN⟩ := h m
      exact ⟨N, fun k hk => (hN k hk).trans hm⟩
  rw [heq]
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro k
  by_cases hk : N ≤ k
  · simpa only [hk, true_implies] using measurableSet_lt ((hF k).dist hG)
      (measurable_const (a := rad m))
  · simp [hk]

/-- [KortchemskiMarzouk2015], Theorem `thm:convergence_plongement_uniforme`: for a critical
offspring law in the domain of attraction of an `α`-stable law with `1 < α < 2`, the uniformly
embedded size-conditioned tree converges in distribution, for the Hausdorff distance, to the
uniform stable triangulation. -/
theorem tendsto_uniformlyEmbeddedTreeLaw {μ : PMF ℕ} {α : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ α B) (hα : α < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, Admissible μ (q k)) :
    Tendsto (fun k => uniformlyEmbeddedTreeLaw μ (q k)) atTop
      (𝓝 (uniformStableTriangulationLaw α)) := by
  obtain ⟨T, Z, hT, hZ, hTL, hZL, hconv⟩ := exists_coupled_walk_height h hqtop hq
  classical
  let Ω := D 1 ℝ × (ℕ → PlaneTree)
  let U := (ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)
  let P₀ : unitInterval → Ω := fun ω => (Z ω, fun k => T k ω)
  let P : Measure Ω := (volume : Measure unitInterval).map P₀
  let ν := matchedJumpUniformLaw q
  let μ₀ := P.prod ν
  let b := fun k => B (q k)
  let w (p : Ω) (k : ℕ) := stepPath (p.2 k).increments (b k)
  let M (p : Ω) := matchedJumpSelection (q := q) (p.1, w p)
  let times (k : ℕ) (p : Ω × U) :=
    matchedCornerTimes (M p.1) p.2.1 p.2.2 k
  let C (k : ℕ) (p : Ω × U) := quantileCorners (p.1.2 k) (times k p)
  let ξ (k : ℕ) (p : Ω × U) := (p.1.2 k, C k p)
  let proj : Ω × U → D 1 ℝ × (ℕ → unitInterval) := Prod.map Prod.fst Prod.fst
  let ℓ (p : Ω × U) := seqJumpLabelling p.1.1 p.2.1
  have hqpos (k : ℕ) : 0 < q k := by
    by_contra hk
    have hz : q k = 0 := by omega
    exact hq k (by simp [hz, LocallyFinite.sizeEvent_zero])
  let K (k : ℕ) (p : Ω × U) := treeCornerCompacts (hqpos k) (ξ k p)
  let Klim (p : Ω × U) := triangulatedCompacts p.1.1 (ℓ p)
  have hα' : 1 < α ∧ α < 2 := ⟨h.alpha_mem.1, hα⟩
  have hb (k : ℕ) : 0 < b k := BGW.Looptrees.norming_pos_of_admissible h (hq k)
  have hbtop : Tendsto b atTop atTop := (BGW.StableTrees.Scalar.tendsto_atTop h).comp hqtop
  have hP₀ : Measurable P₀ := hZ.prodMk (measurable_pi_iff.mpr hT)
  let _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let _ : IsProbabilityMeasure ν := by dsimp [ν, matchedJumpUniformLaw]; infer_instance
  have hproj : Measurable proj :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hPZ : P.map Prod.fst = (levyExcLaw α : Measure (D 1 ℝ)) := by
    rw [show P = (volume : Measure unitInterval).map P₀ from rfl,
      Measure.map_map measurable_fst hP₀]
    exact hZL
  have hPT (k : ℕ) : P.map (fun p => p.2 k) =
      (BGW.Looptrees.exactPlaneTreeLaw μ (q k) : Measure PlaneTree) := by
    have heval : Measurable (fun p : Ω => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    rw [show P = (volume : Measure unitInterval).map P₀ from rfl,
      Measure.map_map heval hP₀]
    exact hTL k
  have hprojLaw : μ₀.map proj = (levyExcLaw α : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)) := by
    change (P.prod ν).map (Prod.map Prod.fst Prod.fst) = _
    rw [← Measure.map_prod_map P ν measurable_fst measurable_fst, hPZ]
    simp [ν, matchedJumpUniformLaw]
  have hKlim : AEMeasurable Klim μ₀ := by
    have hm := aemeasurable_triangulatedCompacts_levyExcLaw hα'
    rw [← hprojLaw] at hm
    exact hm.comp_measurable hproj
  have hξ (k : ℕ) := map_matchedCornerTimes_quantileCorners (q := q)
    (id : PlaneTree → PlaneTree) P b k
  have hK (k : ℕ) : Measurable (K k) :=
    (measurable_treeCornerCompacts _).comp (hξ k).1
  have hLaw (k : ℕ) : μ₀.map (K k) =
      (uniformlyEmbeddedTreeLaw μ (q k) : Measure (NonemptyCompacts ClosedDisk)) := by
    let G (t : PlaneTree) := (uniformLeftCornerLaw t (q k)).map (fun c => (t, c))
    have hG : Measurable G := measurable_from_top
    have hxiLaw : μ₀.map (ξ k) = (P.map (fun p => p.2 k)).bind G := (hξ k).2
    have hxiMeas : Measurable (ξ k) := (hξ k).1
    change μ₀.map (treeCornerCompacts (hqpos k) ∘ ξ k) = _
    rw [← Measure.map_map (measurable_treeCornerCompacts _) hxiMeas, hxiLaw,
      Measure.map_bind hG.aemeasurable (measurable_treeCornerCompacts _).aemeasurable,
      hPT, coe_uniformlyEmbeddedTreeLaw]
    apply Measure.bind_congr_right
    filter_upwards [ae_size_exactPlaneTreeLaw (hq k)] with t ht
    rw [show G t = (uniformLeftCornerLaw t (q k)).map (fun c => (t, c)) from rfl,
      Measure.map_map (measurable_treeCornerCompacts _) measurable_prodMk_left]
    exact map_treeCornerCompacts_uniformLeftCornerLaw _ t ht
  have hLawLim : μ₀.map Klim = (uniformStableTriangulationLaw α :
      Measure (NonemptyCompacts ClosedDisk)) := by
    let f := fun p : D 1 ℝ × (ℕ → unitInterval) =>
      triangulatedCompacts p.1 (seqJumpLabelling p.1 p.2)
    have hm := aemeasurable_triangulatedCompacts_levyExcLaw hα'
    rw [← hprojLaw] at hm
    change μ₀.map (f ∘ proj) = _
    rw [← hm.map_map_of_aemeasurable hproj.aemeasurable, hprojLaw]
    rfl
  have hTrees : ∀ᵐ p ∂P, (∀ k, (p.2 k).size = q k) ∧
      Tendsto (w p) atTop (𝓝 p.1) ∧
      Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
    have hEval (k : ℕ) : Measurable (fun p : Ω => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    have hSize : MeasurableSet {p : Ω | ∀ k, (p.2 k).size = q k} := by
      rw [show {p : Ω | ∀ k, (p.2 k).size = q k} =
          ⋂ k, {p : Ω | (p.2 k).size = q k} by ext p; simp]
      exact MeasurableSet.iInter fun k => measurableSet_eq_fun
        ((show Measurable PlaneTree.size from measurable_from_top).comp (hEval k))
        measurable_const
    have hWalk : MeasurableSet {p : Ω | Tendsto (w p) atTop (𝓝 p.1)} :=
      measurableSet_pointwise_tendsto (fun k =>
        (show Measurable (fun t : PlaneTree => stepPath t.increments (b k))
          from measurable_from_top).comp (hEval k)) measurable_fst
    have hHeight : MeasurableSet {p : Ω |
        Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0)} :=
      measurableSet_pointwise_tendsto (fun k =>
        (show Measurable (fun t : PlaneTree => (t.treeHeight : ℝ) / q k)
          from measurable_from_top).comp (hEval k)) measurable_const
    exact (MeasureTheory.ae_map_iff hP₀.aemeasurable
      (hSize.inter (hWalk.inter hHeight))).mpr hconv
  have hTrees' : ∀ᵐ p : Ω × U ∂μ₀, (∀ k, (p.1.2 k).size = q k) ∧
      Tendsto (w p.1) atTop (𝓝 p.1.1) ∧
      Tendsto (fun k => ((p.1.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0) := by
    apply ae_of_ae_map measurable_fst.aemeasurable (p := fun p : Ω =>
      (∀ k, (p.2 k).size = q k) ∧ Tendsto (w p) atTop (𝓝 p.1) ∧
        Tendsto (fun k => ((p.2 k).treeHeight : ℝ) / q k) atTop (𝓝 0))
    change ∀ᵐ p ∂(P.prod ν).map Prod.fst, _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact hTrees
  have hGeom0 := levyExcLaw_endpoints_pos ⟨hα'.1, hα'.2.le⟩
  have hJumps0 := ae_leftLim_le_levyExcLaw ⟨hα'.1, hα'.2.le⟩
  have hReg0 := ae_stableLaminationRegularity_levyExcLaw hα'
  have hfstLaw : μ₀.map (Prod.fst ∘ Prod.fst) = (levyExcLaw α : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_fst measurable_fst, show μ₀ = P.prod ν from rfl,
      Measure.map_fst_prod, measure_univ, one_smul, hPZ]
  have hGeom' := hGeom0.and (hJumps0.and hReg0)
  rw [← hfstLaw] at hGeom'
  have hGeom := ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable hGeom'
  have hLabel' := ae_stable_not_isLocalMin_jumpLabelPoint hα'
  rw [← hprojLaw] at hLabel'
  have hLabel := ae_of_ae_map hproj.aemeasurable hLabel'
  have hKconv : ∀ᵐ p ∂μ₀, Tendsto (fun k => K k p) atTop (𝓝 (Klim p)) := by
    filter_upwards [hTrees', hGeom, hLabel] with p hp hg hl
    obtain ⟨hsz, hw, hh⟩ := hp
    obtain ⟨he, hjump, hdense, hmin, hafter, hbefore, hlocal⟩ := hg
    let D (k : ℕ) : DecoratedPlaneTree (q k) :=
      ⟨⟨p.1.2 k, hsz k⟩, ⟨C k p, mem_leftCornerChoices_iff.mp
        (quantileCorners_mem_choices (p.1.2 k) (times k p))⟩⟩
    let θ (k : ℕ) := leftCornerInverse (hqpos k) (D k)
    have hshape (k : ℕ) : shape (hqpos k) (θ k) = p.1.2 k :=
      shape_leftCornerInverse _ _
    have hcorner (k : ℕ) (j : Fin (q k)) :
        leftCount (hqpos k) (θ k) j = C k p j := by
      change (noncrossingTreeEquiv_decoratedPlaneTree _ (leftCornerInverse _ (D k))).2.1 j = _
      rw [noncrossingTreeEquiv_leftCornerInverse]
    have hleft (s : unitInterval) (hs0 : 0 < s) (hs1 : s < 1)
        (j : (k : ℕ) → Fin (q k)) (c : ℝ) (hc : 0 < c)
        (hj : Tendsto (fun k => ((j k).1 : ℝ) / q k) atTop (𝓝 (s : ℝ)))
        (hchild : Tendsto (fun k =>
          (childCount (hqpos k) (θ k) (j k) : ℝ) / b k) atTop (𝓝 c)) :
        Tendsto (fun k => (leftCount (hqpos k) (θ k) (j k) : ℝ) /
          childCount (hqpos k) (θ k) (j k)) atTop (𝓝 (ℓ p s : ℝ)) := by
      let deg (k : ℕ) := (p.1.2 k).degrees.getD (j k).1 0
      have hdeg : Tendsto (fun k => (deg k : ℝ) / b k) atTop (𝓝 c) := by
        simpa only [childCount, hshape, deg] using hchild
      have hBInv : Tendsto (fun k => (1 : ℝ) / b k) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbtop
      have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hqtop
      have hQInv : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
      have hjtime : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 s) := by
        apply tendsto_subtype_rng.mpr
        simpa only [matchedVertexTime, add_div, add_zero] using hj.add hQInv
      have hjump' : Tendsto (fun k => pathJump (w p.1 k) (matchedVertexTime (j k)))
          atTop (𝓝 c) := by
        have hd := hdeg.sub hBInv
        rw [sub_zero] at hd
        apply hd.congr'
        filter_upwards [] with k
        rw [stepPath_jump_at_matchedVertexTime (p.1.2 k) (hsz k), sub_div]
      have hjlarge : ∀ᶠ k in atTop, c / 2 ≤
          |pathJump (w p.1 k) (matchedVertexTime (j k))| := by
        filter_upwards [hjump'.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
        exact hk.le.trans (le_abs_self _)
      obtain ⟨σ, hσ⟩ := exists_jumpAligned hw
      have hsne := (macroscopic_jump_eventually_matched hσ _ s _ (half_pos hc)
        hjtime hjlarge).1
      have hspos := lt_of_le_of_ne (sub_nonneg.mpr (hjump s)) hsne.symm
      obtain ⟨r, ⟨hr, hru⟩, _⟩ := existsUnique_enumeratedJump p.1.1 s hs0 hs1 hspos
      have htime := ((eventuallyMatchedJumpSelection q).2.2.2.2
        p.1.1 p.1.2 b hsz hqtop hb hbtop hw r hr).2
      have hmatch : ∀ᶠ k in atTop, M p.1 r k = some (j k) := by
        apply htime j c hc _ hdeg
        rwa [hru]
      have hlabelValue : ℓ p s = p.2.1 r := by
        let hcover : ∃ m, unitJumpTimeCover m p.1.1 = s := ⟨r, hru⟩
        have hh : Nat.find hcover = r := by
          refine le_antisymm (Nat.find_min' hcover hru) ?_
          by_contra! hlt
          exact hr.2.2.2 _ hlt ((Nat.find_spec hcover).trans hru.symm)
        change seqJumpLabellingOf unitJumpTimeCover p.1.1 p.2.1 s = _
        rw [seqJumpLabellingOf, dite_eq_left ⟨hspos, hcover⟩, hh]
      have hdegTop : Tendsto deg atTop atTop := by
        apply tendsto_atTop.mpr
        intro N
        filter_upwards [hbtop.eventually_ge_atTop ((N : ℝ) / (c / 2)),
          hdeg.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hB hD
        have hN := (div_le_iff₀ (half_pos hc)).mp hB
        have hD' := (lt_div_iff₀ (hb k)).mp hD
        exact_mod_cast (show (N : ℝ) ≤ deg k by linarith [mul_comm (b k) (c / 2)])
      rw [hlabelValue]
      apply (tendsto_quantileCorner_div hdegTop (p.2.1 r)).congr'
      filter_upwards [hmatch, hj.eventually (Ioi_mem_nhds hs0)] with k hmk hjk
      have hne : (j k).1 ≠ 0 := by
        intro heq
        simp [heq] at hjk
      have hsM : ∃ a, M p.1 a k = some (j k) := ⟨r, hmk⟩
      have heq : hsM.choose = r :=
        matchedJumpSelection_inj (p.1.1, w p.1) k _ _ _ hsM.choose_spec hmk
      simp [hcorner, childCount, hshape, C, times, matchedCornerTimes, quantileCorners,
        hsM, heq, hne, deg]
    have hlimit := tendsto_noncrossingTreeCompacts_cadlag p.1.1 (ℓ p)
      hqpos θ b hb
      (by simpa only [hshape] using hh) (by simpa only [hshape] using hw)
      hleft hl he.1 he.2.2.1 he.2.1 hjump hdense hmin hafter hbefore hlocal
    apply hlimit.congr
    intro k
    have hvalid := quantileCorners_mem_choices (p.1.2 k) (times k p)
    change noncrossingTreeCompacts (θ k) = treeCornerCompacts _ (p.1.2 k, C k p)
    rw [treeCornerCompacts, dite_eq_left ⟨hsz k, hvalid⟩]
  have hd := tendstoInDistribution_of_ae_tendsto
    (fun k => (hK k).aemeasurable) hKlim hKconv
  have hn (k : ℕ) : (⟨μ₀.map (K k), inferInstance⟩ :
      ProbabilityMeasure (NonemptyCompacts ClosedDisk)) = uniformlyEmbeddedTreeLaw μ (q k) :=
    ProbabilityMeasure.toMeasure_injective (hLaw k)
  have hlim : (⟨μ₀.map Klim, inferInstance⟩ :
      ProbabilityMeasure (NonemptyCompacts ClosedDisk)) = uniformStableTriangulationLaw α :=
    ProbabilityMeasure.toMeasure_injective hLawLim
  simpa only [hn, hlim] using hd.tendsto


end

end BGW.Laminations
