/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.TreeDissection
public import BGW.Laminations.BrownianWalkApproximation
public import BGW.Laminations.ConditionedLeafClock
public import BGW.Laminations.StableExcursion
public import BGW.Laminations.Brownian
public import BGW.StableTrees.BrownianExcursion
public import BGW.LocallyFinite.Atoms
public import BGW.Probability.WeakConvergence
import BGW.Laminations.ConditionedDissectionBrownianAux
import BGW.Laminations.ConditionedDissectionStableAux

/-!
# Conditioned tree dissection laws

Finite leaf-conditioned dissection laws and the stable and Brownian limits of the compact coding.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Attraction
open BGW.LocallyFinite hiding leafCountEvent
open BGW.StableTrees.LeafConditioning
open BGW.Combinatorics.Dissection
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

/-- The dissection map used by the finite laws is measurably composable with `toPlaneTree` for the
scoped Borel structure on nonempty compact subsets of the disk. -/
theorem measurable_treeDissection_comp_toPlaneTree :
    Measurable (fun τ : LocallyFinite.Tree => treeDissection (toPlaneTree τ)) := by
  exact measurable_comp_toPlaneTree treeDissection

/-- The leaf-conditioned law of the direct compact dissection. Inadmissible leaf counts retain
`leafTreeLaw`'s one-vertex Dirac fallback, hence the diameter convention above. -/
def leafConditionedDissectionLaw (μ : PMF ℕ) (n : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (leafTreeLaw μ n).map (treeDissection ∘ toPlaneTree)

/-- Almost every leaf-conditioned finite tree has the direct-dissection/successor-
compact identification. No no-unary or admissibility premise is needed for this deterministic
identity; the statement-level discrete instance uses the same convention. -/
theorem ae_treeDissection_eq_walkCompacts_leafTreeLaw {μ : PMF ℕ} {n : ℕ} :
    letI : MeasurableSpace PlaneTree := ⊤
    ∀ᵐ t : PlaneTree ∂(((leafTreeLaw μ n).map toPlaneTree :
      ProbabilityMeasure PlaneTree) : Measure PlaneTree),
      walkCompacts t.increments = treeDissection t := by
  exact Eventually.of_forall walkCompacts_eq_treeDissection

private theorem finiteTreeEvent_eq_image (P : PlaneTree → Prop) :
    finiteTreeEvent P = PlaneTree.toLocallyFinite '' {t | P t} := by
  ext τ
  constructor
  · rintro ⟨t, rfl, ht⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, rfl, ht⟩

private theorem finiteTreeEvent_mass (μ : PMF ℕ) (P : PlaneTree → Prop) :
    bienaymeLaw μ.toMeasure (finiteTreeEvent P) =
      ∑' t : {t : PlaneTree // P t}, PlaneTree.weight (fun k => μ k) t.1 := by
  have hset : finiteTreeEvent P =
      ⋃ t : {t : PlaneTree // P t}, ({t.1.toLocallyFinite} : Set LocallyFinite.Tree) := by
    ext τ
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, rfl, t.2⟩
  rw [hset, measure_iUnion _ (fun _ => measurableSet_singleton _)]
  · refine tsum_congr fun t => ?_
    rw [bienaymeLaw_toLocallyFinite]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · intro t u htu
    exact disjoint_singleton.mpr fun h => htu (Subtype.ext (PlaneTree.toLocallyFinite_injective h))

private theorem leafTreeLaw_preimage_mass {μ : PMF ℕ} {n : ℕ}
    (hn : LeafAdmissible μ n) (P : PlaneTree → Prop) :
    (leafTreeLaw μ n : Measure LocallyFinite.Tree) (toPlaneTree ⁻¹' {t | P t}) =
      (∑' t : {t : PlaneTree // t.degreeCount 0 = n ∧ P t},
        PlaneTree.weight (fun k => μ k) t.1) /
        bienaymeLaw μ.toMeasure (leafCountEvent n) := by
  have hmeas : MeasurableSet (leafCountEvent n) := by
    rw [leafCountEvent, BGW.LocallyFinite.leafCountEvent, finiteTreeEvent_eq_image]
    exact ((Set.to_countable _).image _).measurableSet
  have hset : leafCountEvent n ∩ toPlaneTree ⁻¹' {t | P t} =
      finiteTreeEvent (fun t => t.degreeCount 0 = n ∧ P t) := by
    ext τ
    constructor
    · rintro ⟨⟨t, rfl, ht⟩, hP⟩
      exact ⟨t, rfl, ht, by simpa [toPlaneTree_toLocallyFinite] using hP⟩
    · rintro ⟨t, rfl, ht, hP⟩
      exact ⟨⟨t, rfl, ht⟩, by simpa [toPlaneTree_toLocallyFinite] using hP⟩
  rw [coe_leafTreeLaw hn, cond_apply hmeas, hset, finiteTreeEvent_mass, div_eq_mul_inv, mul_comm]

private theorem weight_zero_of_unary {μ : PMF ℕ} (hμ1 : μ 1 = 0)
    {t : PlaneTree} (ht : 0 ∈ t.increments) : PlaneTree.weight (fun k => μ k) t = 0 := by
  obtain ⟨k, hk, heq⟩ := List.mem_map.mp ht
  have hk1 : k = 1 := by omega
  exact (PlaneTree.weight_eq_zero_iff _ _).2 ⟨1, hk1 ▸ hk, hμ1⟩

private theorem tsum_nonUnary {μ : PMF ℕ} (hμ1 : μ 1 = 0) (P : PlaneTree → Prop) :
    (∑' t : {t : PlaneTree // P t}, PlaneTree.weight (fun k => μ k) t.1) =
      ∑' t : {t : PlaneTree //
        0 ∉ t.increments ∧ P t}, PlaneTree.weight (fun k => μ k) t.1 := by
  classical
  let S : Set {t : PlaneTree // P t} := {t | 0 ∉ t.1.increments}
  let e : S ≃ {t : PlaneTree // 0 ∉ t.increments ∧ P t} :=
    { toFun := fun t => ⟨t.1.1, t.2, t.1.2⟩
      invFun := fun t => ⟨⟨t.1, t.2.2⟩, t.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.tsum_eq (fun t => PlaneTree.weight (fun k => μ k) t.1)]
  change _ = ∑' t : S, PlaneTree.weight (fun k => μ k) t.1.1
  symm
  apply tsum_subtype_eq_of_support_subset (s := S)
    (f := fun t : {t : PlaneTree // P t} => PlaneTree.weight (fun k => μ k) t.1)
  intro t ht h
  exact ht (weight_zero_of_unary hμ1 h)

/-- Exact countable tree-fibre sum for the leaf-conditioned dissection law. Admissibility makes the
denominator nonzero and removes infinite-tree junk. This is a conditioned-tree fibre identity;
the geometric Boltzmann identification is stated separately below. -/
theorem leafConditionedDissectionLaw_apply_singleton {μ : PMF ℕ} {n : ℕ}
    (hn : LeafAdmissible μ n) (K : NonemptyCompacts ClosedDisk) :
    (leafConditionedDissectionLaw μ n : Measure (NonemptyCompacts ClosedDisk)) {K} =
      (∑' t : {t : PlaneTree // t.degreeCount 0 = n ∧ treeDissection t = K},
        PlaneTree.weight (fun k => μ k) t.1) /
        bienaymeLaw μ.toMeasure (leafCountEvent n) := by
  rw [leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map]
  change (Measure.map (fun τ => treeDissection (toPlaneTree τ)) (leafTreeLaw μ n)) {K} = _
  rw [Measure.map_apply measurable_treeDissection_comp_toPlaneTree (measurableSet_singleton _)]
  exact leafTreeLaw_preimage_mass hn (fun t => treeDissection t = K)

/-- Under no-unary offspring support, admissibly leaf-conditioned trees almost surely have no
unary vertex. This fixes the source domain of [Kortchemski2014] even though compact coding is more
general. -/
theorem ae_noUnary_leafTreeLaw {μ : PMF ℕ} {n : ℕ}
    (hn : LeafAdmissible μ n) (hμ1 : μ 1 = 0) :
    letI : MeasurableSpace PlaneTree := ⊤
    ∀ᵐ t : PlaneTree ∂(((leafTreeLaw μ n).map toPlaneTree :
      ProbabilityMeasure PlaneTree) : Measure PlaneTree),
      0 ∉ t.increments := by
  let _ : MeasurableSpace PlaneTree := ⊤
  change ∀ᵐ t ∂Measure.map toPlaneTree (leafTreeLaw μ n : Measure LocallyFinite.Tree),
    0 ∉ t.increments
  rw [ae_iff, Measure.map_apply measurable_toPlaneTree (by exact trivial)]
  simp only [not_not]
  rw [leafTreeLaw_preimage_mass hn (fun t => 0 ∈ t.increments)]
  have hweights (t : {t : PlaneTree // t.degreeCount 0 = n ∧ 0 ∈ t.increments}) :
      PlaneTree.weight (fun k => μ k) t.1 = 0 := weight_zero_of_unary hμ1 t.2.2
  simp only [hweights, tsum_zero, ENNReal.zero_div]

/-- The unconditioned mass of the `n`-leaf event factors into the leaf factor `μ 0 ^ n` and the
geometric dissection normalizer `Z_n`. -/
theorem bienaymeLaw_leafCountEvent_eq {μ : PMF ℕ} {n : ℕ}
    (hn2 : 2 ≤ n) (hμ1 : μ 1 = 0) :
    bienaymeLaw μ.toMeasure (leafCountEvent n) =
      μ 0 ^ n * polygonBoltzmannNormalizer μ n := by
  rw [leafCountEvent, BGW.LocallyFinite.leafCountEvent, finiteTreeEvent_mass, tsum_nonUnary hμ1,
    ← dissectionBoltzmannNormalizer_eq_polygonBoltzmannNormalizer hn2]
  let T := {t : PlaneTree // 0 ∉ t.increments ∧ t.degreeCount 0 = n}
  calc
    (∑' t : T, PlaneTree.weight (fun k => μ k) t.1) =
        μ 0 ^ n * ∑' t : T, treeFaceWeight μ t.1 := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun t => weight_eq_leafFactor_mul_treeFaceWeight t.2.2
    _ = μ 0 ^ n * dissectionBoltzmannNormalizer μ n := by
      congr 1
      rw [← ENNReal.tsum_fiberwise (fun t : T => treeFaceWeight μ t.1)
        (fun t => treeDissection t.1)]
      apply tsum_congr
      intro K
      let e : {t : T // t ∈ (fun t : T => treeDissection t.1) ⁻¹' {K}} ≃
          {t : PlaneTree // 0 ∉ t.increments ∧ t.degreeCount 0 = n ∧ treeDissection t = K} :=
        { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2, t.2⟩
          invFun := fun t => ⟨⟨t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.tsum_eq (fun t => treeFaceWeight μ t.1)

/-- Source finite Boltzmann law identity for [Kortchemski2014], Proposition 1.4 and Theorem 3.1:
an independently defined polygon dissection has conditioned mass `π(D) / Z_n`. -/
theorem leafConditionedDissectionLaw_apply_singleton_boltzmann {μ : PMF ℕ} {n : ℕ}
    (hn2 : 2 ≤ n) (hn : LeafAdmissible μ n) (hμ1 : μ 1 = 0)
    (D : PolygonDissection n) :
    (leafConditionedDissectionLaw μ n : Measure (NonemptyCompacts ClosedDisk))
        {polygonDissectionCompact D} =
      polygonBoltzmannWeight μ D / polygonBoltzmannNormalizer μ n := by
  have hμ : μ 0 ^ n ≠ 0 := by
    intro h
    apply hn
    rw [bienaymeLaw_leafCountEvent_eq hn2 hμ1, h, zero_mul]
  have hμtop : μ 0 ^ n ≠ ⊤ := ENNReal.pow_ne_top (PMF.apply_ne_top _ _)
  rw [leafConditionedDissectionLaw_apply_singleton hn, bienaymeLaw_leafCountEvent_eq hn2 hμ1,
    tsum_nonUnary hμ1]
  have hnum :
      (∑' t : {t : PlaneTree // 0 ∉ t.increments ∧
          t.degreeCount 0 = n ∧ treeDissection t = polygonDissectionCompact D},
        PlaneTree.weight (fun k => μ k) t.1) =
      μ 0 ^ n * dissectionBoltzmannWeight μ n (polygonDissectionCompact D) := by
    unfold dissectionBoltzmannWeight
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => weight_eq_leafFactor_mul_treeFaceWeight t.2.2.1
  rw [hnum, dissectionBoltzmannWeight_polygonDissectionCompact hn2,
    ENNReal.mul_div_mul_left _ _ hμ hμtop]

/-- The càdlàg-compact coding law of the normalized `θ`-stable excursion. The intended range is
`1 < θ ≤ 2`. The definition remains total: outside that range it uses the underlying excursion
totalization, and if a.e. measurability fails `Measure.map` uses Mathlib's arbitrary Dirac
fallback. -/
def stableLaminationLaw (θ : ℝ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  (levyExcLaw θ).map cadlagCompacts


open ConditionedDissection

/-- On the stable range, càdlàg-compact coding is almost-everywhere measurable for the excursion
law. This is a substantive measurability result, not an assumption bundled into the law. -/
theorem aemeasurable_cadlagCompacts_levyExcLaw {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    AEMeasurable cadlagCompacts (levyExcLaw θ : Measure (D 1 ℝ)) := by
  exact stable_coding_aemeasurable hθ

/-- For a regular continuous loop whose common endpoint value is a global minimum, continuous and
càdlàg codings give the same compact lamination. First-return chords give minimality chords, and
an interior-contact minimality chord is recovered in the closure using lower-level returns. -/
theorem cadlagCompacts_ofContinuous_of_regular
    (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f)
    (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) :
    cadlagCompacts (ofContinuous (T := 1) f) = continuousCompacts f := by
  exact continuous_coding_eq_firstReturns f hf hloop hmin


private theorem ae_brownian_coding_agrees {g : D 1 ℝ → C(unitInterval, ℝ)}
    (h : ∀ᵐ Z ∂(levyExcLaw 2 : Measure (D 1 ℝ)),
      Z = ofContinuous (T := 1) (Real.sqrt 2 • g Z) ∧
      RegularLocalMinima (Real.sqrt 2 • g Z) ∧
      (Real.sqrt 2 • g Z) 0 = (Real.sqrt 2 • g Z) 1 ∧
      ∀ t, (Real.sqrt 2 • g Z) 0 ≤ (Real.sqrt 2 • g Z) t) :
    (continuousCompacts ∘ g) =ᵐ[(levyExcLaw 2 : Measure (D 1 ℝ))] cadlagCompacts := by
  filter_upwards [h] with Z hZ
  obtain ⟨heq, hreg, hloop, hmin⟩ := hZ
  simp only [Function.comp_apply]
  conv_rhs => rw [heq]
  rw [cadlagCompacts_ofContinuous_of_regular _ hreg.1 hloop hmin,
    continuousCompacts_smul _ (by positivity)]

/-- At the Brownian endpoint, càdlàg-compact coding is almost-everywhere measurable via the
continuous Vervaat representation, almost-sure regularity, measurability of continuous coding,
and `cadlagCompacts_ofContinuous_of_regular`. -/
theorem aemeasurable_cadlagCompacts_levyExcLaw_two :
    AEMeasurable cadlagCompacts (levyExcLaw 2 : Measure (D 1 ℝ)) := by
  obtain ⟨g, hg, -, h⟩ := exists_brownian_path_section
  exact (measurable_continuousCompacts.comp hg).aemeasurable.congr
    (ae_brownian_coding_agrees h)

/-- The stable coding law at `θ = 2` is the constructed Brownian triangulation law. The Vervaat
representation of `levyExcLaw 2` supplies regular continuous excursions; the regular-loop bridge
identifies càdlàg and continuous codings, and `continuousCompacts_smul` handles `Real.sqrt 2`. -/
theorem stableLaminationLaw_two : stableLaminationLaw 2 = brownianTriangulationLaw := by
  obtain ⟨g, hg, hglaw, h⟩ := exists_brownian_path_section
  rw [stableLaminationLaw, brownianTriangulationLaw_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    ← Measure.map_congr (ae_brownian_coding_agrees h),
    ← Measure.map_map measurable_continuousCompacts hg, hglaw]


private theorem exists_leafConditioned_walkClock_marginals
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    letI : MeasurableSpace PlaneTree := ⊤
    ∃ (B' : ℕ → ℝ) (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ n, 0 < B' n) ∧ (∀ᶠ n in atTop, B n = B' n) ∧
      (∀ n, Measurable (T n)) ∧ Measurable Z ∧
      (∀ n, Measure.map (T n) (volume : Measure unitInterval) =
        (((leafTreeLaw μ (q n)).map toPlaneTree : ProbabilityMeasure PlaneTree) :
          Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) = (levyExcLaw θ : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => stepPath (T n ω).increments (B' (T n ω).size)) atTop
          (𝓝 (Z ω)) ∧ UniformLeafClock (fun n => (T n ω).increments)) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  obtain ⟨B', T, X, Z, hpos, heq, -, hT, hX, hZ, hgraph, hZlaw, hae⟩ :=
    exists_leafConditioned_walkClock hc hne hB hqtop hq
  refine ⟨B', T, Z, hpos, heq, hT, hZ, ?_, hZlaw, hae.mono fun ω h => h.2.2⟩
  intro n
  have hfst := congrArg (Measure.map (Prod.fst : PlaneTree × (D 1 ℝ × ℝ) → PlaneTree))
    (hgraph n)
  rw [Measure.map_map measurable_fst ((hT n).prodMk (hX n)),
    Measure.map_map measurable_fst (measurable_from_top : Measurable _)] at hfst
  simpa only [Function.comp_def, Measure.map_id'] using hfst

private theorem map_dissection_sample {μ : PMF ℕ} {n : ℕ}
    {T : unitInterval → PlaneTree}
    (hT : letI : MeasurableSpace PlaneTree := ⊤; Measurable T)
    (hTlaw : letI : MeasurableSpace PlaneTree := ⊤
      Measure.map T (volume : Measure unitInterval) =
        (((leafTreeLaw μ n).map toPlaneTree : ProbabilityMeasure PlaneTree) : Measure PlaneTree)) :
    Measure.map (treeDissection ∘ T) (volume : Measure unitInterval) =
      (leafConditionedDissectionLaw μ n : Measure (NonemptyCompacts ClosedDisk)) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  rw [← Measure.map_map measurable_treeDissection hT, hTlaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map measurable_treeDissection measurable_toPlaneTree,
    leafConditionedDissectionLaw, ProbabilityMeasure.toMeasure_map]

/-- The observed lift, extended by almost-sure Hausdorff convergence of the successor codings
in the stable range. The full tree and limit-path laws are retained. The statement generalizes the
private narrow version already checked at `θ = 3/2`; no no-unary conversion is needed here. -/
theorem exists_leafConditioned_walkCompacts_stable
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hθ : 1 < θ ∧ θ < 2) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    letI : MeasurableSpace PlaneTree := ⊤
    ∃ (B' : ℕ → ℝ) (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ n, 0 < B' n) ∧ (∀ᶠ n in atTop, B n = B' n) ∧
      (∀ n, Measurable (T n)) ∧ Measurable Z ∧
      (∀ n, Measure.map (T n) (volume : Measure unitInterval) =
        (((leafTreeLaw μ (q n)).map toPlaneTree : ProbabilityMeasure PlaneTree) :
          Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) = (levyExcLaw θ : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => stepPath (T n ω).increments (B' (T n ω).size)) atTop
            (𝓝 (Z ω)) ∧
        UniformLeafClock (fun n => (T n ω).increments) ∧
        Tendsto (fun n => walkCompacts (T n ω).increments) atTop
          (𝓝 (cadlagCompacts (Z ω)))) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  obtain ⟨B', T, Z, hpos, heq, hT, hZ, hTlaw, hZlaw, hae⟩ :=
    exists_leafConditioned_walkClock_marginals hc hne hB hqtop hq
  have hθ' : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hend := levyExcLaw_endpoints_pos hθ'
  have hleft := ae_leftLim_le_levyExcLaw hθ'
  have hreg := ae_stableLaminationRegularity_levyExcLaw hθ
  rw [← hZlaw] at hend hleft hreg
  refine ⟨B', T, Z, hpos, heq, hT, hZ, hTlaw, hZlaw, ?_⟩
  filter_upwards [hae, ae_of_ae_map hZ.aemeasurable hend,
    ae_of_ae_map hZ.aemeasurable hleft,
    ae_of_ae_map hZ.aemeasurable hreg] with ω hω he hj hr
  refine ⟨hω.1, hω.2, tendsto_walkCompacts (Z ω) _ (fun n => B' (T n ω).size)
    (fun n => (T n ω).isTreeExcursion_increments) (fun n => hpos _) hω.1 hω.2
    he.1 he.2.2.1 he.2.1 hj hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2⟩

/-- Stable case of [Kortchemski2014], Theorem 3.1. The source premise `μ 1 = 0` excludes unary
vertices and also supplies the nondegeneracy needed by the compact-coding proof. -/
theorem tendsto_leafConditionedDissectionLaw_stable
    {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hμ1 : μ 1 = 0)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B)
    (hθ : 1 < θ ∧ θ < 2) {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => leafConditionedDissectionLaw μ (q k)) atTop
      (𝓝 (stableLaminationLaw θ)) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  have hne : μ 1 ≠ 1 := by rw [hμ1]; exact zero_ne_one
  obtain ⟨B', T, Z, -, -, hT, hZ, hTlaw, hZlaw, h⟩ :=
    exists_leafConditioned_walkCompacts_stable hc hne hB hθ hqtop hq
  have hcompact := aemeasurable_cadlagCompacts_levyExcLaw hθ
  rw [← hZlaw] at hcompact
  apply tendsto_of_compact_sample_laws
    (Y := fun n => treeDissection ∘ T n) (V := cadlagCompacts ∘ Z)
    (fun n => (measurable_treeDissection.comp (hT n)).aemeasurable)
    (hcompact.comp_aemeasurable hZ.aemeasurable)
    (fun n => map_dissection_sample (hT n) (hTlaw n))
  · rw [← hcompact.map_map_of_aemeasurable hZ.aemeasurable, hZlaw,
      stableLaminationLaw, ProbabilityMeasure.toMeasure_map]
  · filter_upwards [h] with ω hω
    simpa only [Function.comp_apply, walkCompacts_eq_treeDissection] using hω.2.2

/-- Brownian case of [Kortchemski2014], Theorem 3.1. Continuous approximation is followed directly
by `continuousCompacts_smul` and the Brownian excursion law, reaching
`brownianTriangulationLaw` without routing through `stableLaminationLaw_two`. The source-only
no-unary premise `μ 1 = 0` also supplies the nondegeneracy needed by the coding proof. -/
theorem tendsto_leafConditionedDissectionLaw_brownian
    {μ : PMF ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hμ1 : μ 1 = 0)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) 2 B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => leafConditionedDissectionLaw μ (q k)) atTop
      (𝓝 brownianTriangulationLaw) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  have hne : μ 1 ≠ 1 := by rw [hμ1]; exact zero_ne_one
  obtain ⟨B', T, Z, hpos, -, hT, hZ, hTlaw, hZlaw, hae⟩ :=
    exists_leafConditioned_walkClock_marginals hc hne hB hqtop hq
  obtain ⟨g, hg, hglaw, hgood⟩ := exists_brownian_path_section
  rw [← hZlaw] at hgood
  apply tendsto_of_compact_sample_laws
    (Y := fun n => treeDissection ∘ T n) (V := continuousCompacts ∘ g ∘ Z)
    (fun n => (measurable_treeDissection.comp (hT n)).aemeasurable)
    ((measurable_continuousCompacts.comp (hg.comp hZ)).aemeasurable)
    (fun n => map_dissection_sample (hT n) (hTlaw n))
  · rw [← Measure.map_map measurable_continuousCompacts (hg.comp hZ),
      ← Measure.map_map hg hZ, hZlaw, hglaw,
      brownianTriangulationLaw_eq_map, ProbabilityMeasure.toMeasure_map]
  · filter_upwards [hae, ae_of_ae_map hZ.aemeasurable hgood] with ω hω he
    obtain ⟨heq, hf, hloop, hmin⟩ := he
    have h := tendsto_walkCompacts_continuous (Real.sqrt 2 • g (Z ω))
      (fun n => (T n ω).increments) (fun n => B' (T n ω).size)
      (fun n => (T n ω).isTreeExcursion_increments) (fun n => hpos _)
      (heq ▸ hω.1) hω.2 hf.1 hloop hmin
    simpa only [Function.comp_apply, walkCompacts_eq_treeDissection,
      continuousCompacts_smul _ (by positivity : 0 < Real.sqrt 2)] using h

end

end BGW.Laminations
