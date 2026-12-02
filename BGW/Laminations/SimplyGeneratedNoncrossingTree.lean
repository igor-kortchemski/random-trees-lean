/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossingTree.ShapeLaw
public import BGW.Laminations.NoncrossingTreeCoding
public import BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
public import BGW.Laminations.RootModifiedResidualWalk
import all BGW.Laminations.SimplyGeneratedNoncrossingTreeAuxBrownian
import all BGW.Laminations.RootModifiedResidualWalkAuxFirstMaximum

/-!
# Simply generated noncrossing trees

The uniform embedded noncrossing-tree law on the closed disk and its Brownian-triangulation
limit, expressed through the root-modified shape law and the uniform shape-fibre embedding.
-/

@[expose] public section

namespace BGW.Laminations

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.LocallyFinite BGW.Skorokhod BGW.StableTrees
open BGW.Combinatorics.NonCrossingTree
open scoped Classical ENNReal BigOperators Topology

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

attribute [local instance] noncrossingTreeMeasurableSpace
  noncrossingTreeDiscreteMeasurableSpace

private theorem uniform_shape_bind (n : ℕ) (hn : 0 < n) :
    (uniformNoncrossingTreePMF n hn).toMeasure =
      ((uniformNoncrossingTreePMF n hn).toMeasure.map (shape hn)).bind
        (uniformEmbeddingLaw hn) := by
  let P := (uniformNoncrossingTreePMF n hn).toMeasure
  let N := Fintype.card (NoncrossingTree n)
  have hP (θ : NoncrossingTree n) : P {θ} = (N : ℝ≥0∞)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    unfold uniformNoncrossingTreePMF simplyGeneratedNoncrossingTreePMF
      BGW.Probability.weightedFinitePMFNNReal
    rw [BGW.Probability.weightedFinitePMF_apply]
    simp [N, noncrossingTreeWeight, planeShapeWeight]
  apply Measure.ext_of_singleton
  intro θ
  let t := shape hn θ
  let E := shapeFiber hn t
  have hθ : θ ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hEt : E.Nonempty := ⟨θ, hθ⟩
  have hE0 : (E.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hEt
  have hmass : (P.map (shape hn)) {t} = (E.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton t)]
    have hpre : (shape hn) ⁻¹' {t} = (↑E : Set (NoncrossingTree n)) := by
      ext x
      simp [E, shapeFiber]
    rw [hpre, ← sum_measure_singleton]
    simp only [hP, Finset.sum_const, nsmul_eq_mul]
  let f : PlaneTree → ℝ≥0∞ := fun s => (uniformEmbeddingLaw hn s) {θ}
  have hf : f = ({t} : Set PlaneTree).indicator (fun _ => (E.card : ℝ≥0∞)⁻¹) := by
    funext s
    by_cases hs : s = t
    · subst s
      simp [f, uniformEmbeddingLaw, E, hθ]
    · have hx : θ ∉ shapeFiber hn s := by simpa [shapeFiber, t, eq_comm] using hs
      simp [f, uniformEmbeddingLaw, hx, hs]
  rw [Measure.bind_apply (measurableSet_singleton θ) measurable_from_top.aemeasurable]
  change P {θ} = ∫⁻ s, f s ∂P.map (shape hn)
  rw [hf, lintegral_indicator_const (measurableSet_singleton t), hmass, hP]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hE0 (ENNReal.natCast_ne_top _), one_mul]

private theorem ordinary_real (k : ℕ) :
    (uniformTreeOrdinaryOffspring k).toReal = (4 / 9 : ℝ) * (k + 1) * (1 / 3 : ℝ) ^ k := by
  rw [uniformTreeOrdinaryOffspring_apply, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [pow_add, div_pow]
  ring

private theorem ordinary_critical : IsCritical uniformTreeOrdinaryOffspring := by
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have hsum : HasSum (fun k : ℕ => (k : ℝ) * (uniformTreeOrdinaryOffspring k).toReal) 1 := by
    convert ((h2.add h1).mul_left (4 / 9 : ℝ)).congr_fun ?_ using 1
    · norm_num
    · intro k
      rw [ordinary_real]
      ring
  have hh := ENNReal.tsum_toReal_eq (fun k : ℕ =>
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (uniformTreeOrdinaryOffspring.apply_ne_top k))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, hsum.tsum_eq] at hh
  unfold IsCritical
  by_contra hne
  rcases (ENNReal.toReal_eq_toReal_iff _ _).mp (hh.trans ENNReal.toReal_one.symm) with hm | hm
  · exact hne hm
  · simp at hm

private theorem ordinary_one_ne_one : uniformTreeOrdinaryOffspring 1 ≠ 1 := by
  intro h
  have hz := congrArg ENNReal.toReal h
  rw [ordinary_real] at hz
  norm_num at hz

private theorem ordinary_memLp :
    MemLp (fun j : ℕ => (j : ℝ)) 2 uniformTreeOrdinaryOffspring.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hs :
      Summable (fun k : ℕ => (uniformTreeOrdinaryOffspring k).toReal * ‖(k : ℝ) ^ 2‖) := by
    refine (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr)).mul_left (4 / 9 : ℝ)).congr ?_
    intro k
    rw [ordinary_real, Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have hi := integrable_sum_dirac (x := fun k : ℕ => k)
    uniformTreeOrdinaryOffspring.apply_ne_top hs
  rw [← Measure.sum_smul_dirac uniformTreeOrdinaryOffspring.toMeasure]
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using hi

private theorem ordinary_aperiodic : Attraction.Aperiodic uniformTreeOrdinaryOffspring := by
  apply (Attraction.aperiodic_iff_latticeSpan_eq_one ordinary_critical ordinary_one_ne_one).mpr
  apply Nat.dvd_one.mp
  apply Int.natCast_dvd_natCast.mp
  apply Scalar.latticeSpan_dvd_of_ne_zero ordinary_critical ordinary_one_ne_one (i := 1)
  intro he
  have hz := congrArg ENNReal.toReal he
  rw [ordinary_real] at hz
  norm_num at hz

private theorem root_mean_finite_positive :
    offspringMean uniformTreeRootOffspring.toMeasure ≠ 0 ∧
      offspringMean uniformTreeRootOffspring.toMeasure ≠ ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  constructor
  · intro hzero
    have hle := ENNReal.le_tsum (f := fun k : ℕ =>
      (k : ℝ≥0∞) * uniformTreeRootOffspring k) 1
    rw [hzero, Nat.cast_one, one_mul, uniformTreeRootOffspring_apply] at hle
    norm_num at hle
  · have hterm (k : ℕ) : (k : ℝ≥0∞) * uniformTreeRootOffspring k =
        ENNReal.ofReal (2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      by_cases hk : k = 0
      · subst k
        simp
      · rw [uniformTreeRootOffspring_apply, ite_eq_right hk]
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by finiteness)
          (by finiteness)) ENNReal.ofReal_ne_top).mp
        rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity)]
        simp only [ENNReal.toReal_natCast, ENNReal.toReal_ofNat, div_pow, one_pow]
        ring
    simp only [hterm]
    have hsum : Summable (fun k : ℕ => 2 * ((k : ℝ) * (1 / 3 : ℝ) ^ k)) := by
      simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(1 / 3 : ℝ)‖ < 1 by norm_num [Real.norm_eq_abs])).mul_left (2 : ℝ)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_ne_top

private theorem uniform_plane_shape (n : ℕ) (hn : 0 < n) :
    (uniformNoncrossingTreePMF n hn).toMeasure.map (shape hn) =
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring n : Measure PlaneTree) := by
  let P := (uniformNoncrossingTreePMF n hn).toMeasure
  let Q : Measure PlaneTree :=
    rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring n
  let decode := BGW.Looptrees.finiteTreeOrLeaf
  have hdecode : Measurable decode := BGW.Looptrees.measurable_finiteTreeOrLeaf
  have he : (fun θ : NoncrossingTree n => decode ((shape hn θ).toLocallyFinite)) = shape hn :=
    funext fun θ => BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite (shape hn θ)
  have heq : P.map (shape hn) = (P.map (fun θ : NoncrossingTree n =>
      (shape hn θ).toLocallyFinite)).map decode := by
    rw [Measure.map_map hdecode measurable_from_top]
    exact congrArg (fun f => P.map f) he.symm
  rw [heq]
  change ((uniformNoncrossingTreePMF n hn).toMeasure.map _).map decode = Q
  rw [PMF.toMeasure_map _ _ measurable_from_top]
  by_cases h₂ : 2 ≤ n
  · have hcond := map_uniformNoncrossingTreePMF_shape h₂
    rw [hcond]
    have hpos : rootModifiedLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (sizeEvent n) ≠ 0 := by
      intro hz
      rw [rootModifiedCondSize_eq_zero _ _ hz] at hcond
      have hmass := congrArg (fun M : Measure LocallyFinite.Tree => M univ) hcond
      simp at hmass
    exact (coe_rootModifiedPlaneTreeLaw _ _ hpos).symm
  · obtain rfl : n = 1 := by omega
    rw [map_uniformNoncrossingTreePMF_shape_one, Measure.map_dirac' hdecode]
    change Measure.dirac (BGW.Looptrees.finiteTreeOrLeaf PlaneTree.leaf.toLocallyFinite) = Q
    rw [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite]
    symm
    apply rootModifiedPlaneTreeLaw_of_eq_zero
    rw [show (1 : ℕ) = 0 + 1 from rfl, rootModifiedLaw_sizeEvent_succ]
    apply ENNReal.tsum_eq_zero.mpr
    intro L
    cases L with
    | zero =>
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simp [uniformTreeRootOffspring_apply]
    | succ L => simp [forestWeight_eq_zero_of_lt _ (Nat.succ_pos L)]

private theorem uniformTree_root_atom_le (k : ℕ) :
    uniformTreeRootOffspring k ≤ 5 * uniformTreeOrdinaryOffspring k := by
  apply (ENNReal.toReal_le_toReal (uniformTreeRootOffspring.apply_ne_top k)
    (ENNReal.mul_ne_top (by finiteness) (uniformTreeOrdinaryOffspring.apply_ne_top _))).mp
  rw [ENNReal.toReal_mul, ordinary_real, uniformTreeRootOffspring_apply]
  by_cases hk : k = 0
  · subst k
    norm_num
  · rw [ite_eq_right hk, ENNReal.toReal_div, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_ofNat]
    have he : (2 : ℝ) / 3 ^ k = 2 * (1 / 3 : ℝ) ^ k := by
      simp only [div_eq_mul_inv, one_mul, inv_pow]
    rw [he]
    have h0 : 0 ≤ (1 / 3 : ℝ) ^ k := by positivity
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    norm_num [ENNReal.toReal_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h0]

private theorem root_size_subset_le (n : ℕ) (A : Set Tree) :
    rootModifiedLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring.toMeasure
        (sizeEvent n ∩ A) ≤
      5 * bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure (sizeEvent n ∩ A) := by
  let ν := uniformTreeOrdinaryOffspring.toMeasure
  let R := sizeEvent n ∩ A
  have hS : ∀ T ∈ R, FiniteVertices T := fun _ hT => hT.1.1
  change rootModifiedLaw _ ν R ≤ 5 * bienaymeLaw ν R
  rw [← rootModifiedLaw_eq_bienaymeLaw ν,
    RootModifiedResidualWalk.measure_eq_tsum_of_atoms _ (RootModifiedResidualWalk.rootWeight _ ν) (rootModifiedLaw_toLocallyFinite _ ν) R hS,
    RootModifiedResidualWalk.measure_eq_tsum_of_atoms _ (RootModifiedResidualWalk.rootWeight ν ν) (rootModifiedLaw_toLocallyFinite ν ν) R hS,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro t
  by_cases ht : t.toLocallyFinite ∈ R
  · simp only [Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ R} from ht),
      RootModifiedResidualWalk.rootWeight, ← mul_assoc]
    simp only [ν, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact mul_le_mul_left (uniformTree_root_atom_le _) _
  · simp [Set.indicator_of_notMem (show t ∉ {t | t.toLocallyFinite ∈ R} from ht)]

private theorem uniformTree_height_vanishes {B : ℕ → ℝ}
    (h : StableDomain uniformTreeOrdinaryOffspring 2 B) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring n : Measure PlaneTree).real
        {t | ε ≤ (t.treeHeight : ℝ) / n} < δ := by
  let μ := uniformTreeOrdinaryOffspring
  let μ₀ := uniformTreeRootOffspring.toMeasure
  let Z (n : ℕ) := rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n)
  let Z' (n : ℕ) := bienaymeLaw μ.toMeasure (sizeEvent n)
  let d := Scalar.stableDensity 2 0
  let a := (offspringMean μ₀).toReal * d
  let C := (d + 1) / (a / 2)
  have hd : 0 < d := Scalar.stableDensity_zero_pos h.alpha_mem
  obtain ⟨hm0, hmfin⟩ := root_mean_finite_positive
  have ha : 0 < a := mul_pos (ENNReal.toReal_pos hm0 hmfin) hd
  have hC : 0 < C := by dsimp [C]; positivity
  have hroot := tendsto_rootModified_sizeNorm (μ₀ := μ₀) μ h ordinary_aperiodic hm0 hmfin
  have hordinary := Attraction.sizeProb_asymp h ordinary_aperiodic
  have hevent : ∀ᶠ n : ℕ in atTop, Z n ≠ 0 ∧ (Z' n).toReal / (Z n).toReal ≤ C := by
    filter_upwards [hroot.eventually (lt_mem_nhds (show a / 2 < a by linarith)),
      hordinary.eventually (gt_mem_nhds (show d < d + 1 by linarith)),
      eventually_ge_atTop 1] with n hn h'n hn1
    change a / 2 < (n : ℝ) * B n * (Z n).toReal at hn
    change (n : ℝ) * B n * (Z' n).toReal < d + 1 at h'n
    have hZ : Z n ≠ 0 := by
      intro hz
      rw [hz, ENNReal.toReal_zero, mul_zero] at hn
      linarith
    refine ⟨hZ, ?_⟩
    rw [← mul_div_mul_left _ _ (show (n : ℝ) * B n ≠ 0 from
      mul_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)) (h.pos _ hn1).ne')]
    exact (div_le_div_of_nonneg_right h'n.le ((half_pos ha).le.trans hn.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (half_pos ha) hn.le)
  obtain ⟨N, hN⟩ := Attraction.sizeProb_ne_zero_eventually h ordinary_aperiodic
  have hadm (k : ℕ) : Admissible μ (k + N) := hN _ (by omega)
  obtain ⟨M, hM, hev⟩ := BGW.Looptrees.exactTree_normalized_height_tight h
    (tendsto_add_atTop_nat N) hadm (δ / (5 * C)) (by positivity)
  let S (n : ℕ) : Set Tree :=
    {T | M < B n * ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n}
  have htail : ∀ᶠ n : ℕ in atTop,
      (DiscreteForest.exactTreeLaw μ n : Measure Tree).real (S n) < δ / (5 * C) := by
    have hh : Tendsto (fun n : ℕ => n - N) atTop atTop := tendsto_sub_atTop_nat N
    filter_upwards [hh.eventually hev, eventually_ge_atTop N] with n hn hnN
    simpa only [Nat.sub_add_cancel hnN, S] using hn
  have hB := (Scalar.tendsto_atTop h).eventually_ge_atTop (M / ε + 1)
  filter_upwards [hevent, htail, hB, eventually_ge_atTop (max N 1)]
    with n hn ht hbn hnN
  obtain ⟨hnZ, hnC⟩ := hn
  have hAdm : Admissible μ n := hN _ ((le_max_left _ _).trans hnN)
  have hmass : 0 < (Z n).toReal := ENNReal.toReal_pos hnZ (measure_ne_top _ _)
  have hmass' : 0 < (Z' n).toReal := ENNReal.toReal_pos hAdm (measure_ne_top _ _)
  let R := {T : Tree | ε ≤ ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n}
  have hsub : R ⊆ S n := by
    intro T hT
    have hf : 0 < B n := h.pos _ ((le_max_right _ _).trans hnN)
    have hBε : M < B n * ε := by
      have htmp := (div_le_iff₀ hε).mp (show M / ε ≤ B n - 1 by linarith)
      nlinarith
    have hL := mul_le_mul_of_nonneg_left (show ε ≤
      ((BGW.Looptrees.finiteTreeOrLeaf T).treeHeight : ℝ) / n from hT) hf.le
    simpa [S, mul_div_assoc] using hBε.trans_le hL
  have hcomp : (rootModifiedCondSize μ₀ μ.toMeasure n).real (S n) ≤
      (5 * C) * (DiscreteForest.exactTreeLaw μ n : Measure Tree).real (S n) := by
    have hraw := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by finiteness) (measure_ne_top _ _)) (root_size_subset_le n (S n))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hraw
    rw [DiscreteForest.exactTreeLaw_toMeasure μ n hAdm]
    change (rootModifiedCondSize μ₀ μ.toMeasure n (S n)).toReal ≤
      5 * C * ((bienaymeLaw μ.toMeasure)[|sizeEvent n] (S n)).toReal
    rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _)]
    simp only [cond_apply (measurableSet_sizeEvent _),
      ENNReal.toReal_mul, ENNReal.toReal_inv]
    change (Z n).toReal⁻¹ * (rootModifiedLaw μ₀ μ.toMeasure (sizeEvent n ∩ S n)).toReal ≤
      5 * C * ((Z' n).toReal⁻¹ * (bienaymeLaw μ.toMeasure (sizeEvent n ∩ S n)).toReal)
    have ha' := (div_le_iff₀ hmass).mp hnC
    rw [inv_mul_eq_div, div_le_iff₀ hmass]
    refine hraw.trans ?_
    let b := (bienaymeLaw μ.toMeasure (sizeEvent n ∩ S n)).toReal
    have hcoef : (Z' n).toReal⁻¹ * (Z' n).toReal = 1 := inv_mul_cancel₀ hmass'.ne'
    have hstep := mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ (Z' n).toReal⁻¹ * b by positivity)
    have he : (Z' n).toReal⁻¹ * b * (Z' n).toReal = b := by
      rw [mul_right_comm, hcoef, one_mul]
    rw [he] at hstep
    calc
      5 * b ≤ 5 * ((Z' n).toReal⁻¹ * b * (C * (Z n).toReal)) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = _ := by ring
  let _ := isProbabilityMeasure_rootModifiedCondSize μ₀ μ.toMeasure hnZ
  rw [show (rootModifiedPlaneTreeLaw μ₀ μ n : Measure PlaneTree) =
      (rootModifiedCondSize μ₀ μ.toMeasure n).map BGW.Looptrees.finiteTreeOrLeaf
      from coe_rootModifiedPlaneTreeLaw μ n hnZ, measureReal_def,
    Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf MeasurableSet.of_discrete]
  exact ((measureReal_mono hsub).trans hcomp).trans_lt
    ((mul_lt_mul_of_pos_left ht (by positivity : 0 < 5 * C)).trans_eq
      (mul_div_cancel₀ _ (by positivity : 5 * C ≠ 0)))

/-- The uniform embedded noncrossing tree on `n` boundary labels, viewed in the same compact
carrier as the Brownian triangulation. -/
def uniformNoncrossingTreeCompactLaw (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨((uniformNoncrossingTreePMF n hn).map noncrossingTreeCompacts).toMeasure, inferInstance⟩

/-- The uniform shape identity followed by the uniform shape-fibre embedding realizes
the same compact law. At size one the root-modified singleton fallback agrees with the special
singleton identity; at larger sizes it is the actual root-modified law with the explicit
root and ordinary offspring laws of [CurienKortchemski2014NonCrossing]. The kernel
`(uniformEmbeddingLaw hn t).map` agrees with
`uniformEmbeddingCompacts n` almost everywhere at trees of size `n`, avoiding the heavier
`UniformlyEmbeddedTree` import. -/
theorem uniformNoncrossingTreeCompactLaw_eq_bind (n : ℕ) (hn : 0 < n) :
    (uniformNoncrossingTreeCompactLaw n hn : Measure (NonemptyCompacts ClosedDisk)) =
      (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring n : Measure PlaneTree).bind (fun t =>
          (uniformEmbeddingLaw hn t).map noncrossingTreeCompacts) := by
  let P := (uniformNoncrossingTreePMF n hn).toMeasure
  let Q : Measure PlaneTree :=
    rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure uniformTreeOrdinaryOffspring n
  let decode := BGW.Looptrees.finiteTreeOrLeaf
  have hdecode : Measurable decode := BGW.Looptrees.measurable_finiteTreeOrLeaf
  have hshape : P.map (shape hn) = Q := uniform_plane_shape n hn
  have hmeas : Measurable (noncrossingTreeCompacts (n := n)) := measurable_from_top
  change ((uniformNoncrossingTreePMF n hn).map noncrossingTreeCompacts).toMeasure = _
  rw [← PMF.toMeasure_map _ _ hmeas]
  have hmix := uniform_shape_bind n hn
  change P = _ at hmix
  rw [hshape] at hmix
  ext1 A hA
  change P.map noncrossingTreeCompacts A =
    Q.bind (fun t => (uniformEmbeddingLaw hn t).map noncrossingTreeCompacts) A
  rw [Measure.map_apply hmeas hA, hmix,
    Measure.bind_apply (hmeas hA) measurable_from_top.aemeasurable,
    Measure.bind_apply hA measurable_from_top.aemeasurable]
  congr 1
  funext t
  rw [Measure.map_apply hmeas hA]

/-- **[CurienKortchemski2014NonCrossing], Theorem `thm:brownianlimit`(ii).** Uniform embedded
noncrossing trees converge for the Hausdorff metric to the Brownian triangulation. The
shift `n ↦ n + 1` covers every positive boundary size and avoids a junk value at zero. -/
theorem tendsto_uniformNoncrossingTreeCompactLaw :
    Tendsto (fun n => uniformNoncrossingTreeCompactLaw (n + 1) (Nat.succ_pos n)) atTop
      (𝓝 brownianTriangulationLaw) := by
  obtain ⟨hm0, hmfin⟩ := root_mean_finite_positive
  let B (n : ℕ) :=
    (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformTreeOrdinaryOffspring) /
      Real.sqrt 2) * Real.sqrt n
  have hB : StableDomain uniformTreeOrdinaryOffspring 2 B :=
    Scalar.stableDomain_of_finiteVariance ordinary_critical
      ordinary_one_ne_one ordinary_memLp
  let P (n : ℕ) : ProbabilityMeasure (NoncrossingTree (n + 1)) :=
    ⟨(uniformNoncrossingTreePMF (n + 1) (Nat.succ_pos n)).toMeasure, inferInstance⟩
  have hshape (n : ℕ) :
      (P n : Measure (NoncrossingTree (n + 1))).map (shape (Nat.succ_pos n)) =
        (rootModifiedPlaneTreeLaw uniformTreeRootOffspring.toMeasure
          uniformTreeOrdinaryOffspring (n + 1) : Measure PlaneTree) :=
    uniform_plane_shape (n + 1) (Nat.succ_pos n)
  have hW : Tendsto (fun n => (P n).map (fun θ =>
      stepPath (shape (Nat.succ_pos n) θ).increments (B (n + 1)))) atTop
      (𝓝 (levyExcLaw 2)) := by
    apply ((tendsto_rootModifiedPlaneTree_stepPath uniformTreeOrdinaryOffspring hB
      ordinary_aperiodic hm0 hmfin).comp (tendsto_add_atTop_nat 1)).congr'
    filter_upwards with n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map, ← hshape n]
    rw [Measure.map_map measurable_from_top measurable_from_top]
    rfl
  have hH (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
      (P n : Measure (NoncrossingTree (n + 1))).real
        {θ | ε ≤ ((shape (Nat.succ_pos n) θ).treeHeight : ℝ) / (n + 1 : ℕ)} < δ := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      (uniformTree_height_vanishes hB hε hδ)] with n hn
    rw [← hshape n, measureReal_def,
      Measure.map_apply measurable_from_top MeasurableSet.of_discrete] at hn
    exact hn
  refine (RootModifiedResidualWalk.brownian_of_walk_height P B (fun n => hB.pos _ (Nat.succ_pos n)) hW hH).congr' ?_
  filter_upwards with n
  apply ProbabilityMeasure.toMeasure_injective
  exact PMF.toMeasure_map _ _ measurable_from_top

end

end BGW.Laminations
