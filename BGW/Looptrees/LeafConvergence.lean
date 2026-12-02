/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.StableConvergence
public import BGW.StableTrees.LeafConditioning.LeafLimits.Amplitude
import BGW.StableTrees.LeafConditioning.LeafLimits.TreeSizeRatio
import BGW.StableTrees.LeafConditioning.Coding.Norming
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.JointLattice
public import BGW.StableTrees.RealAttractionInteger

/-!
# Leaf-conditioned looptree observations

[CurienKortchemski2014]: leaf-conditioned looptrees with aperiodic offspring laws.
Provides positive totalized amplitudes and measurable finite-tree observations.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees
open BGW.PlaneTree GromovHausdorff BGW.StableTrees.LeafConditioning
open BGW.StableTrees.Attraction (Aperiodic)

attribute [local instance] ghMeasurableSpace ghBorelSpace
attribute [local instance] BGW.Probability.planeTreeMeasurableSpace

/-- A total positive scale from a real amplitude: `x` itself
when `x > 0`, and `1` otherwise (the fallback value of `scaleFromObservation`). Needed
because `IsRealStableAttracted` gives `0 < B n` only for large `n`, while `ScaledMetric`
takes a scale in `Ioi 0`. -/
def posScaleOrOne (x : ℝ) : Ioi (0 : ℝ) :=
  if h : 0 < x then ⟨x, h⟩ else ⟨1, Set.mem_Ioi.mpr one_pos⟩

/-- On positive inputs the totalized scale is the input itself. -/
theorem posScaleOrOne_coe_of_pos {x : ℝ} (hx : 0 < x) : (posScaleOrOne x : ℝ) = x := by
  simp [posScaleOrOne, hx]

/-- The decoder `finiteTreeOrLeaf` and the leaf library's decoder
`toPlaneTree` (`Coding/Defs.lean`) are the same function: both decode finite trees by
`PlaneTree.equivFiniteVertices.symm` and send infinite trees to `node [] = PlaneTree.leaf`.
Lets the leaf interfaces (stated with `toPlaneTree`) use `finiteTreeOrLeaf`. -/
theorem finiteTreeOrLeaf_eq_toPlaneTree : finiteTreeOrLeaf = toPlaneTree := by
  funext τ
  simp only [finiteTreeOrLeaf, toPlaneTree]
  rfl

/-- Measurability of the decoded tree paired with a size-dependent positive scale,
into `PlaneTree × Ioi 0` with the local discrete tree σ-algebra; a constant `s` covers the
deterministic amplitude. Composed with `measurable_scaledLoopGH_maps`, the pushforwards in
the statements below are genuine. -/
theorem measurable_leafScaledTree (s : ℕ → Ioi (0 : ℝ)) :
    Measurable (fun τ : LocallyFinite.Tree => (finiteTreeOrLeaf τ, s (treeSize τ))) :=
  measurable_finiteTreeOrLeaf.prodMk (measurable_from_top.comp measurable_treeSize)

private theorem leaf_eventually_positive {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ᶠ k in atTop, ∀ᵐ τ ∂(leafTreeLaw μ (q k) : Measure LocallyFinite.Tree),
      LocallyFinite.FiniteVertices τ ∧ 0 < B (treeSize τ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hB.pos
  filter_upwards [hqtop.eventually (eventually_ge_atTop N)] with k hk
  filter_upwards [ae_leafTreeLaw_finite_le_treeSize (hq k)] with τ hτ
  exact ⟨hτ.1, hN _ (hk.trans hτ.2)⟩

private theorem leaf_stepPath_eq {τ : LocallyFinite.Tree}
    (hτ : LocallyFinite.FiniteVertices τ) (b : ℝ) :
    rescaledLuka (treeSize τ) b τ = stepPath (finiteTreeOrLeaf τ).increments b := by
  rw [rescaledLuka_eq_stepPath τ hτ b, finiteTreeOrLeaf_eq_toPlaneTree]
  obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ
  rw [treeIncrements_toLocallyFinite, toPlaneTree_toLocallyFinite]

/-- Leaf-conditioned looptrees, random amplitude, conditional on coding convergence: for
`1 < θ < 2`, if the coding triple of the tree conditioned to have `q k` leaves converges in law to
`excTripleLaw θ` (`hcoding`), then the GH class of `Loop(τ)` with distances divided by
`B_{ζ(τ)}` (through `posScaleOrOne`; a.s. inert for large `k`) converges in law to
`looptreeLaw θ`, and the same for `LoopPrime(τ)`. This is
`tendsto_leafTree_loop_laws_of_aperiodic` with `hap` replaced by `hcoding`. The proof follows
that result:
`tendsto_scaledLoop_laws` with the random scale, (i) from the first coordinate of
`hcoding` (`rescaledLuka_eq_stepPath`, `excLaw_map_fst`), (ii) from
`tendsto_leafTree_height_div_norming_of_coding_convergence … hθ.2 … hcoding`. -/
theorem tendsto_leafTree_loop_laws_of_coding_convergence {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    (hcoding : Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ))) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) := by
  let F := fun τ : LocallyFinite.Tree =>
    (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ)))
  have hF : Measurable F := measurable_leafScaledTree (fun n => posScaleOrOne (B n))
  let P := fun k => (leafTreeLaw μ (q k)).map F
  have hmap {E : Type} [MeasurableSpace E] (k : ℕ)
      (f : PlaneTree × Ioi (0 : ℝ) → E) (hf : Measurable f) :
      (P k).map f = (leafTreeLaw μ (q k)).map (fun τ => f (F τ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hf hF
  have hpositive := leaf_eventually_positive hB hqtop hq
  have hwalk : Tendsto (fun k => (leafTreeLaw μ (q k)).map
      (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ)) atTop
      (𝓝 (levyExcLaw θ)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      hcoding continuous_fst
    have hlim : (excTripleLaw θ).map Prod.fst = levyExcLaw θ := by
      rw [excTripleLaw, ← excLaw_map_fst θ]
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map measurable_fst (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_snd))
    rw [hlim] at ht
    apply ht.congr'
    exact Eventually.of_forall fun k => by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_map measurable_fst (measurable_codingTriple B)
  have hp : Tendsto (fun k => (P k).map
      (fun z => stepPath z.1.increments z.2)) atTop (𝓝 (levyExcLaw θ)) := by
    apply hwalk.congr'
    filter_upwards [hpositive] with k hk
    rw [hmap k (fun z => stepPath z.1.increments z.2)
      measurable_scaledTreeObservation.fst]
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.map_congr
    filter_upwards [hk] with τ hτ
    dsimp only [F]
    rw [posScaleOrOne_coe_of_pos hτ.2]
    exact leaf_stepPath_eq hτ.1 _
  have hh : ∀ ε > 0, Tendsto (fun k =>
      (P k : Measure (PlaneTree × Ioi (0 : ℝ))).real
        {z | ε < (z.1.treeHeight : ℝ) / z.2}) atTop (𝓝 0) := by
    intro ε hε
    apply (tendsto_leafTree_height_div_norming_of_coding_convergence
      hc hne hB hθ.2 hqtop hq hcoding ε hε).congr'
    filter_upwards [hpositive] with k hk
    have hs : MeasurableSet {z : PlaneTree × Ioi (0 : ℝ) |
        ε < (z.1.treeHeight : ℝ) / z.2} :=
      measurableSet_lt measurable_const measurable_scaledTreeObservation.snd
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hF hs]
    apply measureReal_congr
    filter_upwards [hk] with τ hτ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F,
      posScaleOrOne_coe_of_pos hτ.2, finiteTreeOrLeaf_eq_toPlaneTree]
  have ht := tendsto_scaledLoop_laws hθ P hp hh
  exact ⟨ht.2.congr' (Eventually.of_forall fun k =>
    hmap k scaledLoopGH measurable_scaledLoopGH_maps.2),
    ht.1.congr' (Eventually.of_forall fun k =>
      hmap k scaledLoopPrimeGH measurable_scaledLoopGH_maps.1)⟩

/-- Leaf-conditioned looptrees, random amplitude, aperiodic offspring laws
([CurienKortchemski2014], arXiv:1304.1044,
l. 1019 and l. 1158–1163 of its source): for a critical, aperiodic offspring law `μ` with
`μ 1 ≠ 1` whose step law is attracted, with real norming `B`, to the `θ`-stable law, `1 < θ < 2`,
and admissible leaf counts `q k → ∞`, let `τ` have the law of a BGW tree conditioned to have
`q k` leaves and `ζ(τ)` vertices. Then the GH class of `Loop(τ)` with distances divided by
`B_{ζ(τ)}` (through `posScaleOrOne`, i.e. by `1` if `B_{ζ(τ)} ≤ 0`, which a.s. never happens for
large `k`) converges in law to `looptreeLaw θ = (levyExcLaw θ).map looptreeGH`; the same holds
for `LoopPrime(τ)`. The proof uses `tendsto_scaledLoop_laws` with the random scale, (i) from the
first coordinate of `tendsto_leafCodingTriple_of_aperiodic` (`rescaledLuka_eq_stepPath`,
`excLaw_map_fst`), (ii) from `tendsto_leafTree_height_div_norming_of_aperiodic`. -/
theorem tendsto_leafTree_loop_laws_of_aperiodic {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hap : Aperiodic μ)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
      (𝓝 (looptreeLaw θ)) := by
  exact tendsto_leafTree_loop_laws_of_coding_convergence hc hne hB hθ hqtop hq
    (tendsto_leafCodingTriple_of_aperiodic hc hne hap hB hqtop hq)


open BGW.MetricMeasure

private theorem dist_le_twice_gh_point {X : Type} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (x y : X) :
    dist x y ≤ 2 * dist (toGHSpace X) (toGHSpace PUnit.{1}) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, heq⟩ := ghDist_eq_hausdorffDist X PUnit.{1}
  have hr : range Ψ = {Ψ PUnit.unit} := by
    ext z
    simp only [mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩; congr
    · intro h; exact ⟨PUnit.unit, h.symm⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty Φ) (range_nonempty Ψ)
    (isCompact_range hΦ.continuous).isBounded (isCompact_range hΨ.continuous).isBounded
  have hx := Metric.infDist_le_hausdorffDist_of_mem (mem_range_self x) hfin
  have hy := Metric.infDist_le_hausdorffDist_of_mem (mem_range_self y) hfin
  rw [hr, Metric.infDist_singleton] at hx hy
  change dist (toGHSpace X) (toGHSpace PUnit.{1}) = _ at heq
  rw [hr] at heq
  rw [← heq] at hx hy
  calc
    dist x y = dist (Φ x) (Φ y) := (hΦ.dist_eq x y).symm
    _ ≤ dist (Φ x) (Ψ PUnit.unit) + dist (Φ y) (Ψ PUnit.unit) :=
      dist_triangle_right _ _ _
    _ ≤ _ := by linarith

private theorem scale_change_bound {X : Type} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (b c : Ioi (0 : ℝ)) :
    dist (toGHSpace (ScaledMetric (reciprocalScale c c.2) X))
        (toGHSpace (ScaledMetric (reciprocalScale b b.2) X)) ≤
      |(b : ℝ) / c - 1| *
        (2 * dist (toGHSpace (ScaledMetric (reciprocalScale b b.2) X))
          (toGHSpace PUnit.{1})) := by
  let R := 2 * dist (toGHSpace (ScaledMetric (reciprocalScale b b.2) X))
    (toGHSpace PUnit.{1})
  have hD : Metric.diam (univ : Set X) ≤ (b : ℝ) * R := by
    apply Metric.diam_le_of_forall_dist_le
      (mul_nonneg b.2.le (mul_nonneg zero_le_two dist_nonneg))
    intro x _ y _
    have h := dist_le_twice_gh_point
      (ScaledMetric.toScaled (reciprocalScale b b.2) x)
      (ScaledMetric.toScaled (reciprocalScale b b.2) y)
    change (1 / (b : ℝ)) * dist x y ≤ R at h
    have hd : dist x y / (b : ℝ) ≤ R := by
      simpa only [one_div_mul_eq_div] using h
    simpa only [mul_comm] using (div_le_iff₀ b.2).mp hd
  have h := ghDist_scaledMetric_scaledMetric_le (X := X)
    (reciprocalScale c c.2) (reciprocalScale b b.2)
  change dist (toGHSpace (ScaledMetric (reciprocalScale c c.2) X))
    (toGHSpace (ScaledMetric (reciprocalScale b b.2) X)) ≤ _ at h
  refine h.trans ((mul_le_mul_of_nonneg_left hD (abs_nonneg _)).trans_eq ?_)
  change |1 / (c : ℝ) - 1 / (b : ℝ)| * ((b : ℝ) * R) = _
  have hid : |1 / (c : ℝ) - 1 / (b : ℝ)| * (b : ℝ) = |(b : ℝ) / c - 1| := by
    calc
      _ = |1 / (c : ℝ) - 1 / (b : ℝ)| * |(b : ℝ)| := by rw [abs_of_pos b.2]
      _ = |(1 / (c : ℝ) - 1 / (b : ℝ)) * (b : ℝ)| := (abs_mul _ _).symm
      _ = _ := by congr 1; field_simp [b.2.ne', c.2.ne']
  rw [← mul_assoc, hid]


private theorem tight_radius {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω) (G : ℕ → Ω → GHSpace)
    (hG : ∀ k, Measurable (G k)) {Q : ProbabilityMeasure GHSpace}
    (hlim : Tendsto (fun k => (P k).map (G k)) atTop (𝓝 Q)) :
    ∀ ε > 0, ∃ M > 0, ∀ k, (P k : Measure Ω).real
      {τ | M < 2 * dist (G k τ) (toGHSpace PUnit.{1})} < ε := by
  intro ε hε
  let L := fun k => (P k).map (G k)
  have hcompact : IsCompact (insert Q (range L)) := hlim.isCompact_insert_range
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert Q (range L)) (by rw [hcompact.isClosed.closure_eq]; exact hcompact)
  obtain ⟨K, hK, hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
  obtain ⟨C, hC⟩ := hK.bddAbove_image
    (f := fun z : GHSpace => 2 * dist z (toGHSpace PUnit.{1}))
    (by fun_prop)
  let M := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 0]
  refine ⟨M, hM, fun k => ?_⟩
  have hpK := hp (L k).toMeasure
    ⟨L k, mem_insert_of_mem _ (mem_range_self k), rfl⟩
  change (L k).toMeasure Kᶜ ≤ _ at hpK
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hG k)
    hK.measurableSet.compl] at hpK
  have hpKreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpK
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hpKreal
  have hsub : {τ | M < 2 * dist (G k τ) (toGHSpace PUnit.{1})} ⊆ {τ | G k τ ∉ K} := by
    intro τ hτ hmem
    exact (not_lt_of_ge ((hC ⟨G k τ, hmem, rfl⟩).trans hCM.le)) hτ
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
    (hpKreal.trans_lt (half_lt_self hε))

private theorem transfer_scale_error {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → ProbabilityMeasure Ω) (F G : ℕ → Ω → GHSpace)
    (r : ℕ → Ω → ℝ) (hF : ∀ k, Measurable (F k)) (hG : ∀ k, Measurable (G k))
    {Q : ProbabilityMeasure GHSpace}
    (hr : ∀ ε > 0, Tendsto (fun k => (P k : Measure Ω).real
      {τ | ε < |r k τ - 1|}) atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, ∀ᵐ τ ∂(P k : Measure Ω),
      dist (F k τ) (G k τ) ≤ |r k τ - 1| *
        (2 * dist (G k τ) (toGHSpace PUnit.{1})))
    (hlim : Tendsto (fun k => (P k).map (G k)) atTop (𝓝 Q)) :
    Tendsto (fun k => (P k).map (F k)) atTop (𝓝 Q) := by
  apply tendsto_probabilityMap_of_error_probability P hF hG _ hlim
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, htail⟩ := tight_radius P G hG hlim (η / 2) (half_pos hη)
  have hsmall := (hr (ε / M) (div_pos hε hM)).eventually_lt_const (half_pos hη)
  filter_upwards [hb, hsmall] with k hk hkr
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {τ | ε < dist (F k τ) (G k τ)} ≤ᵐ[(P k : Measure Ω)]
      {τ | ε / M < |r k τ - 1|} ∪
        {τ | M < 2 * dist (G k τ) (toGHSpace PUnit.{1})} := by
    filter_upwards [hk] with τ hτ hbad
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hn
    have hprod := mul_le_mul hn.1 hn.2 (by positivity)
      (by positivity : 0 ≤ ε / M)
    rw [div_mul_cancel₀ ε hM.ne'] at hprod
    exact (not_lt_of_ge (hτ.trans hprod)) hbad
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans_lt
    ((measureReal_union_le _ _).trans_lt (by linarith [htail k]))

-- `hq` is kept for parity with the public statements that call this helper.
set_option linter.unusedVariables false in
private theorem leaf_deterministic_transfer {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    (hsize : ∀ {ε : ℝ} (hε : 0 < ε), Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ 0).toReal|}) atTop (𝓝 0))
    (f : PlaneTree × Ioi (0 : ℝ) → GHSpace) (hf : Measurable f)
    (hscale : ∀ t b c, dist (f (t, c)) (f (t, b)) ≤ |(b : ℝ) / c - 1| *
      (2 * dist (f (t, b)) (toGHSpace PUnit.{1})))
    (hrandom : Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      f (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))) atTop
        (𝓝 (looptreeLaw θ))) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      f (finiteTreeOrLeaf τ, posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop
        (𝓝 (looptreeLaw θ)) := by
  let r := fun k => ⌊(q k : ℝ) / (μ 0).toReal⌋₊
  have hp : 0 < (μ 0).toReal :=
    ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (PMF.apply_ne_top μ 0)
  have hrTop : Tendsto r atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hqtop).atTop_div_const hp)
  apply transfer_scale_error (fun k => leafTreeLaw μ (q k))
    (fun k τ => f (finiteTreeOrLeaf τ, posScaleOrOne (B (r k))))
    (fun _ τ => f (finiteTreeOrLeaf τ, posScaleOrOne (B (treeSize τ))))
    (fun k τ => B (treeSize τ) / B (r k))
    (fun k => hf.comp (measurable_leafScaledTree (fun _ => posScaleOrOne (B (r k)))))
    (fun _ => hf.comp (measurable_leafScaledTree (fun n => posScaleOrOne (B n))))
    (tendsto_leafTree_norming_ratio_of_size_concentration hc hne hB hqtop hq hsize) _ hrandom
  filter_upwards [leaf_eventually_positive hB hqtop hq, hrTop.eventually hB.pos] with k hk hkr
  filter_upwards [hk] with τ hτ
  simpa only [posScaleOrOne_coe_of_pos hτ.2, posScaleOrOne_coe_of_pos hkr]
    using hscale (finiteTreeOrLeaf τ) (posScaleOrOne (B (treeSize τ)))
      (posScaleOrOne (B (r k)))

set_option linter.unusedVariables false in
/-- Leaf-conditioned looptrees, deterministic amplitude `b_k := B_{⌊q k / μ₀⌋}`
(`μ₀ = μ 0`), conditional on size concentration and coding convergence: same hypotheses as
`tendsto_leafTree_loop_laws_of_coding_convergence` plus `hsize`; the GH class of `Loop(τ)` with
distances divided by `b_k` (through `posScaleOrOne`; `b_k > 0` for large `k`) converges in law
to `looptreeLaw θ`, and the same for `LoopPrime(τ)`. This is
`tendsto_leafTree_loop_laws_deterministic_of_aperiodic` with `hap` replaced by `hsize` and
`hcoding`. The proof follows that result: the random-amplitude lemma above (`hcoding`),
`tendsto_leafTree_norming_ratio_of_size_concentration` (`hsize`), the GH scaling bound
`ghDist_scaledMetric_scaledMetric_le`, tightness of the rescaled diameter and
`tendsto_probabilityMap_of_error_probability`, through the private
`leaf_deterministic_transfer` (which takes `hsize` instead of `hap`). -/
theorem tendsto_leafTree_loop_laws_deterministic_of_size_concentration_of_coding_convergence
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k))
    (hsize : ∀ {ε : ℝ} (hε : 0 < ε), Tendsto (fun k => (leafTreeLaw μ (q k)).toMeasure.real
      {τ | ε < |(treeSize τ : ℝ) / q k - 1 / (μ 0).toReal|}) atTop (𝓝 0))
    (hcoding : Tendsto (fun k => (leafTreeLaw μ (q k)).map (codingTriple B)) atTop
      (𝓝 (excTripleLaw θ))) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) := by
  have hrandom := tendsto_leafTree_loop_laws_of_coding_convergence hc hne hB hθ hqtop hq hcoding
  constructor
  · exact leaf_deterministic_transfer hc hne hB hqtop hq hsize
      scaledLoopGH measurable_scaledLoopGH_maps.2
      (fun t b c => scale_change_bound (X := LoopPoint t) b c) hrandom.1
  · exact leaf_deterministic_transfer hc hne hB hqtop hq hsize
      scaledLoopPrimeGH measurable_scaledLoopGH_maps.1
      (fun t b c => scale_change_bound (X := LoopPrimePoint t) b c) hrandom.2

/-- Leaf-conditioned looptrees, deterministic amplitude, aperiodic offspring laws: same
hypotheses as `tendsto_leafTree_loop_laws_of_aperiodic`; with `b_k := B_{⌊q k / μ₀⌋}`,
`μ₀ = μ 0` the probability of no offspring, the GH class of `Loop(τ)` with distances
divided by `b_k` (through `posScaleOrOne`; `b_k > 0` for large `k`) converges in law to
`looptreeLaw θ`, and the same for `LoopPrime(τ)`.
The proof uses the random-amplitude theorem, `tendsto_leafTree_norming_ratio_of_aperiodic`, the GH
scaling bound `ghDist_scaledMetric_scaledMetric_le` (`ScaledGHDist.lean:61`), tightness of
the rescaled diameter, and `tendsto_probabilityMap_of_error_probability`
(`WeakPerturbation.lean:32`).
The leaf library's deterministic form `μ₀^{-1/θ} B_{q k}` (from `rem_changement`, which needs
`hnl`) is
equivalent: `IsRealStableAttracted.tendsto_norming_ratio` gives `B ⌊q k / μ₀⌋ / B (q k) → μ₀^{-1/θ}`
without `hnl`; only the floor-index form is exported. The random clock `⌊ζ t⌋`
of the coding is kept. -/
theorem tendsto_leafTree_loop_laws_deterministic_of_aperiodic {μ : PMF ℕ} {θ : ℝ}
    {B : ℕ → ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hap : Aperiodic μ)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) (hθ : 1 < θ ∧ θ < 2)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) ∧
    Tendsto (fun k => (leafTreeLaw μ (q k)).map (fun τ =>
      scaledLoopPrimeGH (finiteTreeOrLeaf τ,
        posScaleOrOne (B ⌊(q k : ℝ) / (μ 0).toReal⌋₊)))) atTop (𝓝 (looptreeLaw θ)) := by
  exact tendsto_leafTree_loop_laws_deterministic_of_size_concentration_of_coding_convergence
    hc hne hB hθ hqtop hq
    (tendsto_treeSize_div_leaf_of_aperiodic hc hne hap
      (Coding.Norming.stableDomain_of_isRealStableAttracted hc hne hB).1 hqtop hq)
    (tendsto_leafCodingTriple_of_aperiodic hc hne hap hB hqtop hq)


end BGW.Looptrees
