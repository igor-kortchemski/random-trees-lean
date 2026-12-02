/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Law
public import BGW.Laminations.ConditionedDissection

/-!
# Uniform polygon dissections and the Brownian triangulation

The source is [CurienKortchemski2014NonCrossing], Proposition `prop:unif` and Theorem
`thm:brownianlimit`(i).

`PolygonDissection n` is a dissection of the `(n+1)`-gon, so its index is the
[CurienKortchemski2014NonCrossing] leaf count.
`polygonDissectionCompact` includes all polygon sides as well as the chosen diagonals. Its
vertex clock is `k / (n+1)` under `boundaryPoint`, hence runs clockwise with points
`exp (-2π I k/(n+1))`. This has the same root set as [CurienKortchemski2014NonCrossing]'s
counterclockwise presentation;
reversing labels does not change the set of dissections or its uniform law. The geometric
pushforward is therefore compared directly with the direct clockwise conditioned realization,
without a reflection theorem.

`uniformDissectionLaw n` is the probability measure obtained by mapping
`uniformDissectionPMF n` through `polygonDissectionCompact`, using the scoped Borel structure on
`NonemptyCompacts ClosedDisk`. At small indices it uses the dissection API's totalized faces;
genuine polygon statements assume `2 ≤ n`. Singleton values are in `ℝ≥0∞` and equal the
inverse cardinal of the dissection type.

[CurienKortchemski2014NonCrossing]'s offspring law has `μ₀ = (1-2c)/(1-c)`, `μ₁ = 0`, and `μₖ =
c^(k-1)` for `k ≥ 2`.
The critical parameter is `c = 1 - 1/sqrt 2`. Criticality uses the `ℝ≥0∞` series in
`IsCritical`; finite variance is expressed by `MemLp (fun j : ℕ => (j : ℝ)) 2`.
`LeafAdmissible μ n` means that the exact `n`-leaf event has nonzero Bienaymé mass. It is
proved for every `0 < c < 1/2`, not only at criticality. The finite compact law is independent of `c`.

The proof applies the conditioned Brownian limit along `q k = k + 2` and then removes the shift;
the exported theorem is convergence along `atTop`. The limit uses the `ProbabilityMeasure`
topology associated with the Hausdorff topology on closed-disk compacts.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.StableTrees BGW.StableTrees.Attraction
open BGW.LocallyFinite hiding leafCountEvent
open BGW.StableTrees.LeafConditioning
open BGW.Combinatorics.Dissection
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

/-- The real first moment of [CurienKortchemski2014NonCrossing]'s law. -/
private theorem geometricTailRealMean {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    ∑' j : ℕ, (j : ℝ) * (geometricTailOffspring hc j).toReal =
      c * (2 - c) / (1 - c) ^ 2 := by
  let f : ℕ → ℝ := fun k => k * (geometricTailOffspring hc k).toReal
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have hcNorm : ‖c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h0 : HasSum (fun k : ℕ => c ^ k) (1 - c)⁻¹ :=
    hasSum_geometric_of_norm_lt_one hcNorm
  have h1 : HasSum (fun k : ℕ => (k : ℝ) * c ^ k) (c / (1 - c) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hcNorm
  have htail : HasSum (fun k : ℕ => f (k + 2))
      (c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹) := by
    have h := (h1.mul_left c).add (h0.mul_left (2 * c))
    apply HasSum.congr_fun h
    intro k
    simp only [f, geometricTailOffspring_add_two, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
    push_cast
    ring
  have hsum : HasSum f
      (c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹ + ∑ k ∈ Finset.range 2, f k) :=
    (hasSum_nat_add_iff 2).1 htail
  have hne : 1 - c ≠ 0 := by linarith
  rw [show ∑ k ∈ Finset.range 2, f k = 0 by
      norm_num [f, Finset.sum_range_succ, geometricTailOffspring_one], add_zero,
    show c * (c / (1 - c) ^ 2) + 2 * c * (1 - c)⁻¹ =
      c * (2 - c) / (1 - c) ^ 2 by field_simp; ring] at hsum
  exact hsum.tsum_eq

/-- [CurienKortchemski2014NonCrossing] has summable real second moment. -/
private theorem geometricTailRealSecondMoment {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    Summable (fun j : ℕ => j ^ 2 * (geometricTailOffspring hc j).toReal) := by
  let f : ℕ → ℝ := fun k => k ^ 2 * (geometricTailOffspring hc k).toReal
  have hc0 : 0 ≤ c := hc.1.le
  have hc1 : c < 1 := by linarith [hc.2]
  have hcNorm : ‖c‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * c ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hcNorm
  have h1 : Summable (fun k : ℕ => (k : ℝ) * c ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hcNorm).summable
  have h0 : Summable (fun k : ℕ => c ^ k) := summable_geometric_of_norm_lt_one hcNorm
  have htail : Summable (fun k : ℕ => f (k + 2)) := by
    have h := (h2.mul_left c).add ((h1.mul_left (4 * c)).add (h0.mul_left (4 * c)))
    apply h.congr
    intro k
    simp only [f, geometricTailOffspring_add_two, ENNReal.toReal_ofReal (pow_nonneg hc0 _)]
    push_cast
    ring
  exact htail.comp_nat_add

/-- Measures supported on one finite set agree when all their singleton masses agree. -/
private theorem measure_ext_of_finite_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} (S : Finset α)
    (hμ : μ (↑S : Set α)ᶜ = 0) (hν : ν (↑S : Set α)ᶜ = 0)
    (h : ∀ x, μ {x} = ν {x}) : μ = ν := by
  ext A hA
  have expand (ρ : Measure α) (hρ : ρ (↑S : Set α)ᶜ = 0) :
      ρ A = ∑' k : (S : Set α), ρ (A ∩ {k.1}) := by
    have hdiff : ρ (A \ (↑S : Set α)) = 0 := measure_mono_null (fun _ hx => hx.2) hρ
    have hinter : ρ A = ρ (A ∩ (↑S : Set α)) := by
      rw [← measure_inter_add_sdiff A S.measurableSet, hdiff, add_zero]
    have hunion : A ∩ (↑S : Set α) = ⋃ k : (S : Set α), A ∩ {k.1} := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iUnion.2 ⟨⟨x, hx.2⟩, hx.1, rfl⟩
      · intro hx
        obtain ⟨k, hxA, hxk⟩ := Set.mem_iUnion.1 hx
        refine ⟨hxA, ?_⟩
        have heq : x = k.1 := by simpa using hxk
        simp [heq]
    have hdisjoint : Pairwise (Function.onFun Disjoint fun k : (S : Set α) => A ∩ {k.1}) := by
      intro k l hkl
      simp only [Function.onFun, Set.disjoint_left, Set.mem_inter_iff, Set.mem_singleton_iff]
      rintro x ⟨-, hx⟩ ⟨-, hx'⟩
      exact hkl (Subtype.ext (hx.symm.trans hx'))
    rw [hinter, hunion, measure_iUnion hdisjoint
      (fun k => hA.inter (measurableSet_singleton k.1))]
  rw [expand μ hμ, expand ν hν]
  apply tsum_congr
  intro k
  by_cases hk : k.1 ∈ A <;> simp [hk, h k.1]

/-- The [CurienKortchemski2014NonCrossing] parameter whose offspring law has mean one. -/
def geometricTailCriticalParam : ℝ :=
  1 - (Real.sqrt 2)⁻¹

/-- The critical parameter lies in the source range `(0, 1/2)`. -/
theorem geometricTailCriticalParam_mem : geometricTailCriticalParam ∈ Set.Ioo 0 (1 / 2 : ℝ) := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  have hinv0 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one₀ hs0]
    exact hs1
  have hinv1 : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
    have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hs0).mpr hs2
    norm_num at h
    exact h
  exact ⟨by dsimp [geometricTailCriticalParam]; linarith, by dsimp [geometricTailCriticalParam]; linarith⟩

/-- [CurienKortchemski2014NonCrossing]'s offspring law at the critical parameter `1 - 1/sqrt 2`. -/
def geometricTailCriticalOffspring : PMF ℕ :=
  geometricTailOffspring geometricTailCriticalParam_mem

/-- The [CurienKortchemski2014NonCrossing] critical offspring law has offspring mean one. -/
theorem isCritical_geometricTailCriticalOffspring : IsCritical geometricTailCriticalOffspring := by
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hparam : 1 - geometricTailCriticalParam = (Real.sqrt 2)⁻¹ := by
    dsimp [geometricTailCriticalParam]
    ring
  have hne : 1 - geometricTailCriticalParam ≠ 0 := by
    rw [hparam]
    exact inv_ne_zero hs0.ne'
  have hreal : geometricTailCriticalParam * (2 - geometricTailCriticalParam) /
      (1 - geometricTailCriticalParam) ^ 2 = 1 := by
    apply (div_eq_one_iff_eq (pow_ne_zero _ hne)).2
    dsimp [geometricTailCriticalParam]
    nlinarith
  have htoReal : (∑' j : ℕ, (j : ℝ≥0∞) * geometricTailCriticalOffspring j).toReal = 1 := by
    change (∑' j : ℕ, (j : ℝ≥0∞) * geometricTailOffspring geometricTailCriticalParam_mem j).toReal = 1
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (by finiteness)
      ((geometricTailOffspring geometricTailCriticalParam_mem).apply_ne_top j))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    rw [geometricTailRealMean geometricTailCriticalParam_mem, hreal]
  have htop : (∑' j : ℕ, (j : ℝ≥0∞) * geometricTailCriticalOffspring j) ≠ ∞ := by
    intro h
    rw [h] at htoReal
    norm_num at htoReal
  rw [IsCritical]
  apply (ENNReal.toReal_eq_toReal_iff' htop ENNReal.one_ne_top).mp
  simpa using htoReal

/-- The [CurienKortchemski2014NonCrossing] critical offspring law has finite second moment, hence
finite variance. -/
theorem memLp_geometricTailCriticalOffspring :
    MemLp (fun j : ℕ => (j : ℝ)) 2 geometricTailCriticalOffspring.toMeasure := by
  apply (memLp_two_iff_integrable_sq
    (measurable_of_countable _).aestronglyMeasurable).2
  have hnorm (j : ℕ) : ‖(j : ℝ) ^ 2‖ = (j : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (j : ℝ))]
  have hsum : Summable (fun j : ℕ =>
      (geometricTailCriticalOffspring j).toReal * ‖(j : ℝ) ^ 2‖) := by
    simpa only [geometricTailCriticalOffspring, hnorm, mul_comm] using
      geometricTailRealSecondMoment geometricTailCriticalParam_mem
  have hi := integrable_sum_dirac (x := fun j : ℕ => j)
    (c := fun j => geometricTailCriticalOffspring j)
    (fun j => geometricTailCriticalOffspring.apply_ne_top j) hsum
  rw [← Measure.sum_smul_dirac geometricTailCriticalOffspring.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

/-- Finite variance puts the critical [CurienKortchemski2014NonCrossing] step law in the Gaussian
domain of attraction,
with the canonical BGW norming sequence. -/
theorem isRealStableAttracted_geometricTailCriticalOffspring :
    IsRealStableAttracted (realOffspringStepLaw geometricTailCriticalOffspring) 2
      (norming (stepLaw geometricTailCriticalOffspring) 2) := by
  exact (stableDomain_norming_finiteVariance isCritical_geometricTailCriticalOffspring
    (by rw [geometricTailCriticalOffspring, geometricTailOffspring_one]; exact zero_ne_one)
    memLp_geometricTailCriticalOffspring).isRealStableAttracted

/-- For every `2 ≤ n`, the [CurienKortchemski2014NonCrossing] Bienaymé law gives nonzero mass to the
event of finite trees
with exactly `n` leaves (outdegree-zero vertices). -/
theorem leafAdmissible_geometricTailOffspring {c : ℝ} (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ))
    {n : ℕ} (hn : 2 ≤ n) : LeafAdmissible (geometricTailOffspring hc) n := by
  change bienaymeLaw (geometricTailOffspring hc).toMeasure (LocallyFinite.leafCountEvent n) ≠ 0
  rw [BGW.LocallyFinite.bienaymeLaw_leafCountEvent (geometricTailOffspring hc) (geometricTailOffspring_one hc) n]
  exact ne_of_gt (leafOnlyNormalizer_geometricTailOffspring_pos hc hn)

/-- The uniform law on dissections of the `(n+1)`-gon, realized as compact subsets of the
closed disk. For `n = 0`, the unique formal value is the Dirac law at the singleton compact
`{boundaryPoint 0}`; for `n = 1`, it is the Dirac law at the diameter joining `boundaryPoint 0`
and `boundaryPoint (1 / 2)`. These are totalized one- and two-vertex conventions, not genuine
polygon statements; those assume `2 ≤ n`. -/
def uniformDissectionLaw (n : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨((uniformDissectionPMF n).map polygonDissectionCompact).toMeasure, inferInstance⟩

/-- A geometric uniform-dissection singleton has mass equal to the inverse number of
dissections. Injectivity of the compact realization makes the pushforward atom exact. The
`2 ≤ n` premise supplies injectivity; for `n ≤ 1` the dissection type is a singleton and the
same formula holds with mass `1`. -/
theorem uniformDissectionLaw_apply_polygonDissectionCompact {n : ℕ} (hn : 2 ≤ n)
    (D : PolygonDissection n) :
    (uniformDissectionLaw n : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact D} =
      (Fintype.card (PolygonDissection n) : ℝ≥0∞)⁻¹ := by
  let _ : MeasurableSpace (PolygonDissection n) := ⊤
  change ((uniformDissectionPMF n).map polygonDissectionCompact).toMeasure
    {polygonDissectionCompact D} = _
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable _)
    (measurableSet_singleton _)]
  have hpre : polygonDissectionCompact ⁻¹' {polygonDissectionCompact D} = {D} := by
    ext E
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => polygonDissectionCompact_injective hn h, fun h => by rw [h]⟩
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformDissectionPMF_apply]

/-- Proposition `prop:unif` at the geometric compact level: the pushed-forward uniform
polygon law is the direct clockwise leaf-conditioned dissection law. Equality holds for every
[CurienKortchemski2014NonCrossing] parameter, including noncritical parameters. -/
theorem uniformDissectionLaw_eq_leafConditioned {c : ℝ}
    (hc : c ∈ Set.Ioo 0 (1 / 2 : ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    uniformDissectionLaw n = leafConditionedDissectionLaw (geometricTailOffspring hc) n := by
  classical
  let μ := geometricTailOffspring hc
  let K := NonemptyCompacts ClosedDisk
  let S : Finset K := Finset.univ.image (polygonDissectionCompact (n := n))
  have hadm : LeafAdmissible μ n := leafAdmissible_geometricTailOffspring hc hn
  let _ : MeasurableSpace PlaneTree := ⊤
  let _ : MeasurableSpace (PolygonDissection n) := ⊤
  have hNoUnary : ∀ᵐ τ ∂(leafTreeLaw μ n : Measure LocallyFinite.Tree),
      0 ∉ (toPlaneTree τ).increments := by
    have h := ae_noUnary_leafTreeLaw hadm (geometricTailOffspring_one hc)
    rw [ProbabilityMeasure.toMeasure_map,
      ae_map_iff measurable_toPlaneTree.aemeasurable (by exact trivial)] at h
    exact h
  have hleaf : ∀ᵐ τ ∂(leafTreeLaw μ n : Measure LocallyFinite.Tree),
      τ ∈ LocallyFinite.leafCountEvent n := by
    rw [coe_leafTreeLaw hadm]
    exact ae_cond_mem (Vervaat.Discrete.measurableSet_leafCountEvent n)
  have hK : MeasurableSet (↑S : Set K) := S.measurableSet
  have hF : Measurable (treeDissection ∘ toPlaneTree) :=
    measurable_treeDissection_comp_toPlaneTree
  have hright : (leafConditionedDissectionLaw μ n : Measure K) (↑S : Set K)ᶜ = 0 := by
    rw [leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hF hK.compl, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hNoUnary, hleaf] with τ hnu hτ
    simp only [Set.mem_preimage, Set.mem_compl_iff, not_not]
    obtain ⟨t, rfl, ht⟩ := hτ
    rw [toPlaneTree_toLocallyFinite] at hnu
    have hmem : treeDissection t ∈
        treeDissection '' {t : PlaneTree | 0 ∉ t.increments ∧ t.degreeCount 0 = n} :=
      ⟨t, ⟨hnu, ht⟩, rfl⟩
    rw [treeDissection_range_eq_polygonDissectionCompact hn] at hmem
    obtain ⟨D, -, hD⟩ := hmem
    apply Finset.mem_image.mpr ⟨D, Finset.mem_univ _, ?_⟩
    simpa only [Function.comp_apply, toPlaneTree_toLocallyFinite] using hD
  have hleft : (uniformDissectionLaw n : Measure K) (↑S : Set K)ᶜ = 0 := by
    change ((uniformDissectionPMF n).map polygonDissectionCompact).toMeasure
      (↑S : Set K)ᶜ = 0
    rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_apply (measurable_of_countable _) hK.compl]
    have hzero : (polygonDissectionCompact (n := n)) ⁻¹' (↑S : Set K)ᶜ = ∅ := by
      ext D
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact h (Finset.mem_image.mpr ⟨D, Finset.mem_univ _, rfl⟩)
    rw [hzero]
    exact measure_empty
  have hatom (L : K) : (uniformDissectionLaw n : Measure K) {L} =
      (leafConditionedDissectionLaw μ n : Measure K) {L} := by
    by_cases hL : L ∈ (↑S : Set K)
    · obtain ⟨D, -, rfl⟩ := Finset.mem_image.mp hL
      rw [uniformDissectionLaw_apply_polygonDissectionCompact hn,
        leafConditionedDissectionLaw_apply_singleton_boltzmann hn hadm (geometricTailOffspring_one hc)]
      change _ = dissectionWeight (geometricTailOffspring hc) D /
        dissectionNormalizer (geometricTailOffspring hc) n
      rw [dissectionWeight_geometricTailOffspring hc hn, dissectionNormalizer]
      simp_rw [dissectionWeight_geometricTailOffspring hc hn]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hW0 : ENNReal.ofReal c ^ (n - 1) ≠ 0 :=
        pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hc.1)
      have hWtop : ENNReal.ofReal c ^ (n - 1) ≠ ∞ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      rw [← one_div (Fintype.card (PolygonDissection n) : ℝ≥0∞),
        ← ENNReal.mul_div_mul_right 1 _ hW0 hWtop, one_mul]
    · have hnot : {L} ⊆ (↑S : Set K)ᶜ := Set.singleton_subset_iff.mpr hL
      rw [measure_mono_null hnot hleft, measure_mono_null hnot hright]
  apply ProbabilityMeasure.toMeasure_injective
  exact measure_ext_of_finite_support S hleft hright hatom

/-- [CurienKortchemski2014NonCrossing], Theorem `thm:brownianlimit`(i): uniform dissections
of the `(n+1)`-gon converge in law, for the Hausdorff topology on compact disk subsets, to the
Brownian triangulation. Both the finite compact realizations and `brownianTriangulationLaw` use
the clockwise `boundaryPoint`; relative to a counterclockwise presentation this is the
complex-conjugate picture on both sides, so no reflection-invariance theorem is needed. -/
theorem tendsto_uniformDissectionLaw_brownianTriangulation :
    Tendsto uniformDissectionLaw atTop (𝓝 brownianTriangulationLaw) := by
  have hlim := tendsto_leafConditionedDissectionLaw_brownian
    (μ := geometricTailCriticalOffspring) (B := norming (stepLaw geometricTailCriticalOffspring) 2)
    isCritical_geometricTailCriticalOffspring (geometricTailOffspring_one geometricTailCriticalParam_mem)
    isRealStableAttracted_geometricTailCriticalOffspring (q := fun k => k + 2)
    (tendsto_add_atTop_nat 2) (fun k => leafAdmissible_geometricTailOffspring geometricTailCriticalParam_mem (by omega))
  have heq : (fun k => leafConditionedDissectionLaw geometricTailCriticalOffspring (k + 2)) =
      fun k => uniformDissectionLaw (k + 2) := by
    funext k
    exact (uniformDissectionLaw_eq_leafConditioned geometricTailCriticalParam_mem (by omega)).symm
  rw [heq] at hlim
  exact (tendsto_add_atTop_iff_nat 2).1 hlim


end

end BGW.Laminations
