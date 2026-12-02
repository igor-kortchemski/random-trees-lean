/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.SizeLocalLimitFiniteVariance
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.OffspringMean

/-!
# Narrow consumer for general size-conditioned convergence

Concrete binary and Poisson(1) examples exercise the ratio, residue, atom-limit, and
finite-variance interfaces.
-/

@[expose] public section

noncomputable section

namespace BGWTest.SizeLocalLimitGeneralNarrow

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees BGW.Spine
open BGW.StableTrees.Attraction BGW.StableTrees.Scalar
open scoped ENNReal Topology

/-- The depth-one ordered star with two children. -/
private def twoChildStar : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- The critical binary offspring law, with mass `1/2` at zero and at two. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  let p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hp : p ≤ 1 := by
    dsimp [p]
    norm_num
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 2 0)

private theorem criticalBinary_apply_zero : criticalBinaryPMF 0 = 2⁻¹ := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_apply_one : criticalBinaryPMF 1 = 0 := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_apply_two : criticalBinaryPMF 2 = 2⁻¹ := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply]

private theorem criticalBinary_eq_zero {n : ℕ} (hn0 : n ≠ 0) (hn2 : n ≠ 2) :
    criticalBinaryPMF n = 0 := by
  norm_num [criticalBinaryPMF, PMF.map_apply, PMF.ofFintype_apply, hn0, hn2]

private theorem criticalBinary_mem_support {n : ℕ} (hn : criticalBinaryPMF n ≠ 0) :
    n = 0 ∨ n = 2 := by
  by_contra h
  push Not at h
  exact hn (criticalBinary_eq_zero h.1 h.2)

/-- The critical binary offspring law is critical. -/
private theorem criticalBinary_critical : IsCritical criticalBinaryPMF := by
  rw [IsCritical, tsum_eq_sum (s := {0, 2})]
  · norm_num [criticalBinary_apply_zero, criticalBinary_apply_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rw [criticalBinary_eq_zero hb.1 hb.2, mul_zero]

private theorem criticalBinary_nondegenerate : criticalBinaryPMF 1 ≠ 1 := by
  rw [criticalBinary_apply_one]
  exact zero_ne_one

/-- The critical binary offspring law has lattice span two. -/
private theorem criticalBinary_latticeSpan :
    latticeSpan criticalBinaryPMF = 2 := by
  have h0 : criticalBinaryPMF 0 ≠ 0 := by rw [criticalBinary_apply_zero]; norm_num
  have h2 : criticalBinaryPMF 2 ≠ 0 := by rw [criticalBinary_apply_two]; norm_num
  have hd2 : (latticeSpan criticalBinaryPMF : ℤ) ∣ 2 := by
    simpa using latticeSpan_dvd criticalBinaryPMF h2 h0
  have hsub : Ideal.span (supportDiffs criticalBinaryPMF) ≤ Ideal.span {(2 : ℤ)} := by
    rw [Ideal.span_le]
    rintro x ⟨i, j, hi, hj, rfl⟩
    rcases criticalBinary_mem_support hi with rfl | rfl <;>
      rcases criticalBinary_mem_support hj with rfl | rfl <;> simp
  have hg : (2 : ℤ) ∣ Submodule.IsPrincipal.generator
      (Ideal.span (supportDiffs criticalBinaryPMF)) := by
    rw [← Ideal.mem_span_singleton]
    exact hsub (Submodule.IsPrincipal.generator_mem _)
  have h2d : (2 : ℤ) ∣ latticeSpan criticalBinaryPMF := by
    rw [latticeSpan_eq_natAbs_generator, Int.natCast_natAbs]
    exact (dvd_abs _ _).2 hg
  apply Nat.dvd_antisymm
  · exact_mod_cast hd2
  · exact_mod_cast h2d

private theorem criticalBinary_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [ae_toMeasure_ne_zero] with n hn
  rcases criticalBinary_mem_support hn with rfl | rfl <;> norm_num

/-- Finite variance and criticality make the binary ratio examples non-vacuous. -/
private theorem criticalBinary_stableDomain :
    ∃ a : ℕ → ℝ, StableDomain criticalBinaryPMF 2 a := by
  exact ⟨_, stableDomain_of_finiteVariance criticalBinary_critical criticalBinary_nondegenerate
    criticalBinary_finiteVariance⟩

private theorem criticalBinary_double_tendsto :
    Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

/-- On even residual sizes, the depth-one two-child-star ratio tends to its frontier size two. -/
private theorem criticalBinary_star_ratio :
    Tendsto (fun m : ℕ =>
      (forestWeight criticalBinaryPMF 2 (2 * m)).toReal /
        (bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (1 + 2 * m))).toReal) atTop
      (𝓝 2) := by
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  apply tendsto_forestWeight_div_sizeEvent_of_stableDomain ha 2 1 criticalBinary_double_tendsto
  · apply Filter.Eventually.of_forall
    intro m
    rw [criticalBinary_latticeSpan]
    exact ⟨(m : ℤ), by push_cast; ring⟩
  · rw [criticalBinary_latticeSpan]
    exact ⟨1, by norm_num⟩

/-- The depth-one leaf has offset one and empty frontier. Its ratio tends to zero on even
residual sizes. -/
private theorem criticalBinary_leaf_ratio :
    Tendsto (fun m : ℕ =>
      (forestWeight criticalBinaryPMF 0 (2 * m)).toReal /
        (bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (1 + 2 * m))).toReal) atTop
      (𝓝 0) := by
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  have hratio := tendsto_forestWeight_div_sizeEvent_of_stableDomain ha 0 1
    criticalBinary_double_tendsto (by
      apply Filter.Eventually.of_forall
      intro m
      rw [criticalBinary_latticeSpan]
      exact ⟨(m : ℤ), by push_cast; ring⟩) (by
      rw [criticalBinary_latticeSpan]
      exact dvd_zero _)
  simpa using hratio

/-- For `s = j = 1`, even residuals make the total size admissible but violate frontier
compatibility since the span is two and `s + j - 1 = 1`. -/
private theorem criticalBinary_incompatible_residue :
    Tendsto (fun m : ℕ =>
      (forestWeight criticalBinaryPMF 1 (2 * m)).toReal /
        (bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (1 + 2 * m))).toReal) atTop
      (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  apply Filter.Eventually.of_forall
  intro m
  change (0 : ℝ) = (forestWeight criticalBinaryPMF 1 (2 * m)).toReal /
    (bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (1 + 2 * m))).toReal
  by_cases hm : m = 0
  · subst m
    have hf : forestWeight criticalBinaryPMF 1 0 = 0 :=
      forestWeight_eq_zero_of_lt criticalBinaryPMF (by omega)
    rw [mul_zero, hf, ENNReal.toReal_zero, zero_div]
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  have hdvd : ¬(latticeSpan criticalBinaryPMF : ℤ) ∣ -(1 : ℤ) + ((2 * m : ℕ) : ℤ) := by
    rw [criticalBinary_latticeSpan]
    intro hd
    obtain ⟨c, hc⟩ := hd
    push_cast at hc
    omega
  have hw := walkProb_eq_zero_of_not_dvd ha (k := -((1 : ℕ) : ℤ)) (by exact hdvd)
  rw [Scalar.forestWeight_toReal_eq criticalBinaryPMF le_rfl (by omega : 1 ≤ 2 * m), hw]
  simp

/-- The full binary tree with `m` internal vertices. -/
private def fullBinary : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | m + 1 => PlaneTree.node [fullBinary m, PlaneTree.leaf]

private theorem fullBinary_size (m : ℕ) : (fullBinary m).size = 2 * m + 1 := by
  induction m with
  | zero => simp [fullBinary]
  | succ m ih =>
      rw [fullBinary, PlaneTree.size_node]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ih, PlaneTree.size_leaf]
      ring

private theorem fullBinary_weight_ne_zero (m : ℕ) :
    PlaneTree.weight (fun d => criticalBinaryPMF d) (fullBinary m) ≠ 0 := by
  induction m with
  | zero =>
      simp [fullBinary, criticalBinary_apply_zero]
  | succ m ih =>
      simp [fullBinary, PlaneTree.weight_node, criticalBinary_apply_zero,
        criticalBinary_apply_two, ih]

private theorem criticalBinary_admissible (m : ℕ) :
    bienaymeLaw criticalBinaryPMF.toMeasure (sizeEvent (2 * m + 1)) ≠ 0 := by
  rw [← fullBinary_size m]
  intro hz
  have hsub : ({(fullBinary m).toLocallyFinite} : Set LocallyFinite.Tree) ⊆
      sizeEvent (fullBinary m).size := by
    intro T hT
    rw [Set.mem_singleton_iff] at hT
    subst T
    exact (toLocallyFinite_mem_sizeEvent_iff _ _).mpr rfl
  have hzero := measure_mono_null hsub hz
  rw [bienaymeLaw_toLocallyFinite] at hzero
  simp only [PMF.toMeasure_apply_singleton criticalBinaryPMF _ (measurableSet_singleton _)] at hzero
  exact fullBinary_weight_ne_zero m hzero

private theorem criticalBinary_mean :
    offspringMean criticalBinaryPMF.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one criticalBinaryPMF).mp criticalBinary_critical

private theorem criticalBinary_hm0 : offspringMean criticalBinaryPMF.toMeasure ≠ 0 := by
  rw [criticalBinary_mean]
  exact one_ne_zero

private theorem criticalBinary_hmfin : offspringMean criticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [criticalBinary_mean]
  exact ENNReal.one_ne_top

private theorem criticalBinary_odd_tendsto :
    Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
  exact (tendsto_add_atTop_nat 1).comp criticalBinary_double_tendsto

private theorem truncate_zero_leaf :
    {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ := by
  ext T
  simp [truncate, PlaneTree.leaf]

private theorem criticalBinary_truncate_succ (ts : List PlaneTree) (k : ℕ) :
    bienaymeLaw criticalBinaryPMF.toMeasure
        {T : LocallyFinite.Tree | truncate (k + 1) T = PlaneTree.node ts} =
      criticalBinaryPMF.toMeasure {ts.length} *
        ∏ i, bienaymeLaw criticalBinaryPMF.toMeasure
          {T : LocallyFinite.Tree | truncate k T = ts.get i} := by
  let E : Fin ts.length → Set LocallyFinite.Tree := fun i =>
    {T | truncate k T = ts.get i}
  have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_truncate_eq k (ts.get i)
  have hset : {T : LocallyFinite.Tree | truncate (k + 1) T = PlaneTree.node ts} =
      childrenEvent ts.length E := by
    ext T
    constructor
    · intro hT
      have hd : degree T = ts.length := by
        have hh := congrArg PlaneTree.rootDegree hT
        simpa [truncate, PlaneTree.rootDegree] using hh
      refine ⟨hd, fun i => ?_⟩
      have hc := congrArg (fun u : PlaneTree => u.children[i.val]?) hT
      simpa [truncate, hd, E] using hc
    · rintro ⟨hd, hc⟩
      apply PlaneTree.ext
      simp only [truncate, PlaneTree.children_node]
      apply List.ext_getElem
      · simp [hd]
      · intro i hi hj
        have hi' : i < ts.length := by simpa [hd] using hi
        simpa [hd, E] using hc ⟨i, hi'⟩
  rw [hset, bienaymeLaw_childrenEvent criticalBinaryPMF.toMeasure ts.length E hE]

private theorem criticalBinary_star_mass :
    bienaymeLaw criticalBinaryPMF.toMeasure
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = 2⁻¹ := by
  rw [twoChildStar, criticalBinary_truncate_succ]
  simp [truncate_zero_leaf, PMF.toMeasure_apply_singleton,
    criticalBinary_apply_two]

private theorem criticalBinary_leaf_mass :
    bienaymeLaw criticalBinaryPMF.toMeasure
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = 2⁻¹ := by
  rw [PlaneTree.leaf, criticalBinary_truncate_succ]
  simp [PMF.toMeasure_apply_singleton, criticalBinary_apply_zero]

private theorem criticalBinary_unary_mass :
    bienaymeLaw criticalBinaryPMF.toMeasure
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.node [PlaneTree.leaf]} = 0 := by
  by_contra h
  have hd := dvd_size_sub_one_of_bienaymeLaw_truncate_ne_zero criticalBinary_critical
    criticalBinary_nondegenerate h
  norm_num [criticalBinary_latticeSpan, PlaneTree.size_node] at hd

private theorem criticalBinary_depth_two_mass :
    bienaymeLaw criticalBinaryPMF.toMeasure
      {T : LocallyFinite.Tree |
        truncate 2 T = PlaneTree.node [twoChildStar, twoChildStar]} = (2⁻¹) ^ 3 := by
  rw [criticalBinary_truncate_succ]
  simp [criticalBinary_star_mass, PMF.toMeasure_apply_singleton, criticalBinary_apply_two]
  ring

private theorem criticalBinary_star_treeLaw :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T : LocallyFinite.Tree | truncate 1 T = twoChildStar} = 1 := by
  rw [generation_density_critical criticalBinaryPMF.toMeasure criticalBinary_hm0
    criticalBinary_hmfin criticalBinary_mean, criticalBinary_star_mass]
  norm_num [twoChildStar, PlaneTree.generationSize_node_succ]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- At positive odd total sizes, the conditioned depth-one two-child-star cylinder has limiting
mass one. -/
private theorem criticalBinary_star_atom :
    Tendsto (fun m : ℕ =>
      (bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent (2 * m + 1)]
        {T : LocallyFinite.Tree | truncate 1 T = twoChildStar}) atTop
      (𝓝 1) := by
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  rw [← criticalBinary_star_treeLaw]
  exact tendsto_cond_sizeEvent_truncate_of_stableDomain ha criticalBinary_odd_tendsto
    criticalBinary_admissible criticalBinary_hm0 criticalBinary_hmfin 1 twoChildStar

private theorem criticalBinary_leaf_treeLaw :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = 0 := by
  rw [generation_density_critical criticalBinaryPMF.toMeasure criticalBinary_hm0
    criticalBinary_hmfin criticalBinary_mean, criticalBinary_leaf_mass]
  simp [PlaneTree.leaf, PlaneTree.generationSize_node_succ]

/-- At positive odd total sizes, the depth-one leaf cylinder has limiting mass zero. -/
private theorem criticalBinary_leaf_atom :
    Tendsto (fun m : ℕ =>
      (bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent (2 * m + 1)]
        {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf}) atTop
      (𝓝 0) := by
  rw [← criticalBinary_leaf_treeLaw]
  exact tendsto_cond_sizeEvent_truncate_of_finiteVariance criticalBinary_critical
    criticalBinary_nondegenerate criticalBinary_finiteVariance criticalBinary_odd_tendsto
    criticalBinary_admissible criticalBinary_hm0 criticalBinary_hmfin 1 PlaneTree.leaf

private theorem criticalBinary_unary_treeLaw :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.node [PlaneTree.leaf]} = 0 := by
  rw [generation_density_critical criticalBinaryPMF.toMeasure criticalBinary_hm0
    criticalBinary_hmfin criticalBinary_mean, criticalBinary_unary_mass, mul_zero]

/-- The unary depth-one cylinder has zero BGW and Kesten mass under the critical binary law. -/
private theorem criticalBinary_unary_atom :
    Tendsto (fun m : ℕ =>
      (bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent (2 * m + 1)]
        {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.node [PlaneTree.leaf]}) atTop
      (𝓝 0) := by
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  rw [← criticalBinary_unary_treeLaw]
  exact tendsto_cond_sizeEvent_truncate_of_stableDomain ha criticalBinary_odd_tendsto
    criticalBinary_admissible criticalBinary_hm0 criticalBinary_hmfin 1
    (PlaneTree.node [PlaneTree.leaf])

private theorem criticalBinary_depth_two_treeLaw :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T : LocallyFinite.Tree |
        truncate 2 T = PlaneTree.node [twoChildStar, twoChildStar]} = 1 / 2 := by
  rw [generation_density_critical criticalBinaryPMF.toMeasure criticalBinary_hm0
    criticalBinary_hmfin criticalBinary_mean, criticalBinary_depth_two_mass]
  norm_num [twoChildStar, PlaneTree.generationSize_node_succ]
  calc
    (4 : ℝ≥0∞) * 2⁻¹ ^ 3 = (2 * 2⁻¹) * (2 * 2⁻¹) * 2⁻¹ := by ring
    _ = 2⁻¹ := by
      rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      simp

/-- The complete depth-two binary cylinder has conditioned limiting mass `1/2`. -/
private theorem criticalBinary_depth_two_atom :
    Tendsto (fun m : ℕ =>
      (bienaymeLaw criticalBinaryPMF.toMeasure)[|sizeEvent (2 * m + 1)]
        {T : LocallyFinite.Tree | truncate 2 T = PlaneTree.node [twoChildStar, twoChildStar]})
      atTop (𝓝 (1 / 2)) := by
  obtain ⟨a, ha⟩ := criticalBinary_stableDomain
  rw [← criticalBinary_depth_two_treeLaw]
  exact tendsto_cond_sizeEvent_truncate_of_stableDomain ha criticalBinary_odd_tendsto
    criticalBinary_admissible criticalBinary_hm0 criticalBinary_hmfin 2
    (PlaneTree.node [twoChildStar, twoChildStar])

private theorem poissonOne_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 (poissonMeasure 1).toPMF.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    Measure.toPMF_toMeasure, integrable_poissonMeasure_iff]
  apply (summable_nat_add_iff 2).mp
  have h0 := (Real.summable_pow_div_factorial 1).mul_left (Real.exp (-1))
  have h1 := (summable_nat_add_iff 1).mpr
    ((Real.summable_pow_div_factorial 1).mul_left (Real.exp (-1)))
  convert h0.add h1 using 1
  ext n
  simp only [one_pow, Real.norm_eq_abs, Nat.cast_add, Nat.cast_ofNat]
  rw [abs_of_nonneg (by positivity)]
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem poissonOne_critical : IsCritical (poissonMeasure 1).toPMF := by
  apply (isCritical_iff_offspringMean_eq_one _).mpr
  rw [Measure.toPMF_toMeasure, offspringMean_poisson_one]

private theorem poissonOne_nondegenerate : (poissonMeasure 1).toPMF 1 ≠ 1 := by
  intro hμ
  have hm : (poissonMeasure 1) {1} = 1 := by
    rw [← Measure.toPMF_apply, hμ]
  have hr := congrArg ENNReal.toReal hm
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)] at hr
  norm_num at hr

/-- For Poisson(1) along `q n = n + 1`, the finite-variance and Poisson limits agree. -/
private theorem poisson_one_consistency (k : ℕ) (t : PlaneTree) :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)]
        {T : LocallyFinite.Tree | truncate k T = t}) atTop
      (𝓝 (treeLaw (poissonMeasure 1)
        (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])
        {T : LocallyFinite.Tree | truncate k T = t})) := by
  have hadm : ∀ n, bienaymeLaw (poissonMeasure 1).toPMF.toMeasure
      (sizeEvent (n + 1)) ≠ 0 := by
    intro n
    simpa only [Measure.toPMF_toMeasure] using
      (bienaymeLaw_poisson_one_sizeEvent_pos (by omega)).ne'
  have hm0 : offspringMean (poissonMeasure 1).toPMF.toMeasure ≠ 0 := by
    rw [Measure.toPMF_toMeasure, offspringMean_poisson_one]
    exact one_ne_zero
  have hmfin : offspringMean (poissonMeasure 1).toPMF.toMeasure ≠ ⊤ := by
    rw [Measure.toPMF_toMeasure, offspringMean_poisson_one]
    exact ENNReal.one_ne_top
  have hfac := tendsto_cond_sizeEvent_truncate_of_finiteVariance poissonOne_critical
    poissonOne_nondegenerate poissonOne_finiteVariance (tendsto_add_atTop_nat 1) hadm hm0 hmfin k t
  have hshift := (tendsto_cond_sizeEvent_truncate_poisson_one k t).comp
    (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def] at hshift
  simp only [Measure.toPMF_toMeasure] at hfac
  have heq := tendsto_nhds_unique hfac hshift
  rw [← heq]
  exact hfac

end BGWTest.SizeLocalLimitGeneralNarrow
