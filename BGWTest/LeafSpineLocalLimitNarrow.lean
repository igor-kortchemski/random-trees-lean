/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.LeafLocalLimit
import Mathlib.Probability.Distributions.Geometric

/-! # Checks for leaf-conditioned local convergence -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW
open BGW.LocallyFinite hiding leafCountEvent
open scoped ENNReal Topology BigOperators

namespace BGWTest.LeafSpineLocalLimitNarrow

open BGW.StableTrees BGW.StableTrees.LeafConditioning

/-- The Bernoulli pushforward supported at zero and `d`. For `d ≠ 0`, its masses at `0, d` are
`1 - p, p`; for `d = 0` it is `PMF.pure 0`. -/
private noncomputable def zeroDegreePMF (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b d 0)

/-- The critical finite-variance law with masses `1/2, 1/2` at `0, 2`. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  zeroDegreePMF 2 (2 : ℝ≥0∞)⁻¹ (by norm_num)

private theorem zeroDegreePMF_zero {d : ℕ} {p : ℝ≥0∞} {hp : p ≤ 1} (hd : d ≠ 0) :
    zeroDegreePMF d p hp 0 = 1 - p := by
  simp [zeroDegreePMF, PMF.map_apply, tsum_fintype]
  exact fun h => (hd h.symm).elim

private theorem zeroDegreePMF_self {d : ℕ} {p : ℝ≥0∞} {hp : p ≤ 1} (hd : d ≠ 0) :
    zeroDegreePMF d p hp d = p := by
  simp [zeroDegreePMF, hd]

private theorem zeroDegreePMF_eq_zero {d k : ℕ} {p : ℝ≥0∞} {hp : p ≤ 1}
    (hk0 : k ≠ 0) (hkd : k ≠ d) : zeroDegreePMF d p hp k = 0 := by
  simp [zeroDegreePMF, PMF.map_apply, tsum_fintype, hk0, hkd]

private theorem criticalBinary_zero : criticalBinaryPMF 0 = (2 : ℝ≥0∞)⁻¹ := by
  rw [criticalBinaryPMF, zeroDegreePMF_zero (d := 2) (p := (2 : ℝ≥0∞)⁻¹) (by norm_num)]
  norm_num

private theorem criticalBinary_two : criticalBinaryPMF 2 = (2 : ℝ≥0∞)⁻¹ := by
  exact zeroDegreePMF_self (d := 2) (p := (2 : ℝ≥0∞)⁻¹) (by norm_num)

private theorem criticalBinary_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    criticalBinaryPMF k = 0 := zeroDegreePMF_eq_zero hk0 hk2

private theorem criticalBinary_critical : IsCritical criticalBinaryPMF := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * criticalBinaryPMF k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [criticalBinary_zero, criticalBinary_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [criticalBinary_eq_zero hk0 hk2]

/-- The two-leaf depth-one star. -/
private def twoLeaves : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

/-- All hypotheses of the main local-convergence results hold for the critical binary fixture.
Eventual positivity is witnessed by positivity for every `n ≥ 1`; `n = 0` is excluded because a
tree has at least one leaf. The mean guards `hm0 hmfin` are the last two conjuncts and are derived
from criticality. The positivity proof uses `leafProb_pos_iff_mem_leafMonoid`. -/
private theorem criticalBinary_spec :
    IsCritical criticalBinaryPMF ∧ criticalBinaryPMF 1 ≠ 1 ∧
      MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryPMF.toMeasure ∧
      (∀ᶠ n in atTop, 0 < leafProb criticalBinaryPMF n) ∧
      offspringMean criticalBinaryPMF.toMeasure ≠ 0 ∧
      offspringMean criticalBinaryPMF.toMeasure ≠ ⊤ := by
  have hc := criticalBinary_critical
  have hne : criticalBinaryPMF 1 ≠ 1 := by
    rw [criticalBinary_eq_zero (by norm_num) (by norm_num)]
    exact zero_ne_one
  have hvar : MemLp (fun j : ℕ => (j : ℝ)) 2 criticalBinaryPMF.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := criticalBinaryPMF)] with k hk
    have hk2 : k ≤ 2 := by
      by_contra h
      exact hk (criticalBinary_eq_zero (by omega) (by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk2
  have hpos : ∀ᶠ n in atTop, 0 < leafProb criticalBinaryPMF n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hone : (1 : ℕ) ∈ leafMonoid criticalBinaryPMF := by
      apply AddSubmonoid.subset_closure
      change criticalBinaryPMF (1 + 1) ≠ 0
      rw [show 1 + 1 = 2 by norm_num, criticalBinary_two]
      norm_num
    have hmem : n - 1 ∈ leafMonoid criticalBinaryPMF := by
      induction n - 1 with
      | zero => exact zero_mem _
      | succ k ih =>
        simpa [Nat.succ_eq_add_one, add_comm] using add_mem ih hone
    have hp := (LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid hc hne (n - 1)).2 hmem
    simpa only [Nat.sub_add_cancel hn] using hp
  have hm : offspringMean criticalBinaryPMF.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one criticalBinaryPMF).1 hc
  exact ⟨hc, hne, hvar, hpos, by simp [hm], by simp [hm]⟩

/-- The binary fixture has arithmetic factor one. -/
private theorem criticalBinary_arithFactor : arithFactor criticalBinaryPMF {0} = 1 := by
  exact arithFactor_zero_eq_one_of_eventually_leafProb_pos
    criticalBinary_spec.1 criticalBinary_spec.2.1 criticalBinary_spec.2.2.2.1

private theorem star_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 1 T = twoLeaves} = μ {2} := by
  let E : Fin 2 → Set LocallyFinite.Tree := fun _ =>
    {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf}
  have he : {T : LocallyFinite.Tree | truncate 1 T = twoLeaves} = childrenEvent 2 E := by
    rw [show twoLeaves = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] from rfl,
      truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [he, bienaymeLaw_childrenEvent μ 2 E
    (fun i => Spine.measurableSet_truncate_eq 0 _)]
  simp only [E]
  rw [show {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ by
    ext T; simp [truncate, PlaneTree.leaf]]
  simp

private theorem leaf_depthOne_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} = μ {0} := by
  let E : Fin 0 → Set LocallyFinite.Tree := Fin.elim0
  have he : {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} =
      childrenEvent 0 E := by
    rw [show PlaneTree.leaf = PlaneTree.node [] from rfl,
      truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    exact Fin.elim0 i
  rw [he, bienaymeLaw_childrenEvent μ 0 E (fun i => Fin.elim0 i)]
  simp

private theorem deep_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    bienaymeLaw μ {T : LocallyFinite.Tree |
      truncate 2 T = PlaneTree.node [PlaneTree.leaf, twoLeaves]} =
        μ {2} * μ {0} * μ {2} := by
  let E : Fin 2 → Set LocallyFinite.Tree := fun i =>
    if i = 0 then {T | truncate 1 T = PlaneTree.leaf}
    else {T | truncate 1 T = twoLeaves}
  have he : {T : LocallyFinite.Tree |
      truncate 2 T = PlaneTree.node [PlaneTree.leaf, twoLeaves]} = childrenEvent 2 E := by
    rw [truncate_succ_eq_childrenEvent]
    congr 1
    funext i
    fin_cases i <;> simp [E, twoLeaves]
  rw [he, bienaymeLaw_childrenEvent μ 2 E (fun i => by
    dsimp [E]
    split_ifs <;> exact Spine.measurableSet_truncate_eq 1 _)]
  rw [Fin.prod_univ_two]
  dsimp [E]
  rw [leaf_depthOne_mass]
  change μ {2} * (μ {0} * bienaymeLaw μ
    {T : LocallyFinite.Tree | truncate 1 T = twoLeaves}) = μ {2} * μ {0} * μ {2}
  rw [star_mass, mul_assoc]

private theorem binary_measure_zero :
    criticalBinaryPMF.toMeasure {0} = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact criticalBinary_zero

private theorem binary_measure_two :
    criticalBinaryPMF.toMeasure {2} = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact criticalBinary_two

private theorem binary_mean : offspringMean criticalBinaryPMF.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one criticalBinaryPMF).1 criticalBinary_spec.1

private theorem twoLeaves_generation : twoLeaves.generationSize 1 = 2 := by decide

private theorem deep_generation :
    (PlaneTree.node [PlaneTree.leaf, twoLeaves]).generationSize 2 = 2 := by decide

private theorem twoLeaves_treeLaw :
    Spine.treeLaw criticalBinaryPMF.toMeasure criticalBinary_spec.2.2.2.2.1
      criticalBinary_spec.2.2.2.2.2 {T | truncate 1 T = twoLeaves} = 1 := by
  rw [Spine.generation_density_critical _ _ _ binary_mean, twoLeaves_generation,
    star_mass, binary_measure_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

private theorem leaf_treeLaw :
    Spine.treeLaw criticalBinaryPMF.toMeasure criticalBinary_spec.2.2.2.2.1
      criticalBinary_spec.2.2.2.2.2 {T | truncate 1 T = PlaneTree.leaf} = 0 := by
  rw [Spine.generation_density_critical _ _ _ binary_mean,
    show PlaneTree.leaf.generationSize 1 = 0 by decide]
  simp

private theorem depthTwo_treeLaw :
    Spine.treeLaw criticalBinaryPMF.toMeasure criticalBinary_spec.2.2.2.2.1
      criticalBinary_spec.2.2.2.2.2
        {T | truncate 2 T = PlaneTree.node [PlaneTree.leaf, twoLeaves]} = 4⁻¹ := by
  rw [Spine.generation_density_critical _ _ _ binary_mean, deep_generation, deep_mass,
    binary_measure_zero, binary_measure_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num

/-- The binary shifted ratio with forest size two and shift three has limit two. Its denominators
`psi criticalBinaryPMF (n + 3) 1 = leafProb criticalBinaryPMF (n + 3)` are positive for all `n`,
so no division junk value occurs. -/
private theorem criticalBinary_shifted_ratio :
    Tendsto (fun n : ℕ =>
      (psi criticalBinaryPMF n 2).toReal / (psi criticalBinaryPMF (n + 3) 1).toReal)
      atTop (𝓝 2) := by
  simpa using tendsto_psi_div_psi_one criticalBinary_spec.1 criticalBinary_spec.2.1
    criticalBinary_spec.2.2.1 criticalBinary_spec.2.2.2.1 2 3

/-- The conditioned binary depth-one two-leaf-star masses converge to one. -/
private theorem criticalBinary_twoLeaves_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw criticalBinaryPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 1 T = twoLeaves}) atTop (𝓝 1) := by
  simpa only [twoLeaves_treeLaw] using
    Spine.tendsto_cond_leafCount_truncate criticalBinary_spec.1 criticalBinary_spec.2.1
      criticalBinary_spec.2.2.1 criticalBinary_spec.2.2.2.1
      criticalBinary_spec.2.2.2.2.1 criticalBinary_spec.2.2.2.2.2 1 twoLeaves

/-- The binary depth-one leaf has limiting mass zero and conditioned mass zero for at least two
leaves. For `n ≥ 2` the zero is genuine: `leafProb criticalBinaryPMF n > 0`, so this is not the
conditional-on-a-null-set junk value. -/
private theorem criticalBinary_leaf_limit_and_vanishing :
    Tendsto (fun n : ℕ => (bienaymeLaw criticalBinaryPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 1 T = PlaneTree.leaf}) atTop (𝓝 0) ∧
      ∀ n : ℕ, 2 ≤ n →
        (bienaymeLaw criticalBinaryPMF.toMeasure)[|leafCountEvent n]
          {T | truncate 1 T = PlaneTree.leaf} = 0 := by
  constructor
  · simpa only [leaf_treeLaw] using
      Spine.tendsto_cond_leafCount_truncate criticalBinary_spec.1 criticalBinary_spec.2.1
        criticalBinary_spec.2.2.1 criticalBinary_spec.2.2.2.1
        criticalBinary_spec.2.2.2.2.1 criticalBinary_spec.2.2.2.2.2 1 PlaneTree.leaf
  · intro n hn
    rw [ProbabilityTheory.cond_apply (μ := bienaymeLaw criticalBinaryPMF.toMeasure)
      (s := leafCountEvent n) (t := {T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf})
      (measurableSet_finiteTreeEvent _), Set.inter_comm]
    have hzero : bienaymeLaw criticalBinaryPMF.toMeasure
        ({T : LocallyFinite.Tree | truncate 1 T = PlaneTree.leaf} ∩ leafCountEvent n) = 0 := by
      have h := bienaymeLaw_truncate_inter_leafCountEvent criticalBinaryPMF 1
        PlaneTree.leaf (n - 1)
      have hgen : PlaneTree.leaf.generationSize 1 = 0 := by decide
      have hdeg : PlaneTree.leaf.degreeCount 0 = 1 := by decide
      have harg : 1 - 0 + (n - 1) = n := by omega
      simpa only [hgen, hdeg, Nat.sub_zero, harg, psi_zero,
        ite_eq_right (show n - 1 ≠ 0 by omega), mul_zero] using h
    rw [hzero]
    simp

/-- At depth zero, leaf-conditioned binary truncation masses converge to one. Here
`truncate 0 T = PlaneTree.leaf` holds for every `T`, so the event is the whole space. The
conditional mass is `BG(L_n) / BG(L_n)` with `BG = bienaymeLaw criticalBinaryPMF.toMeasure` and
`L_n = leafCountEvent n`, which is one whenever `BG(L_n) > 0`, so for `n ≥ 1` by
`criticalBinary_spec`. -/
private theorem criticalBinary_depthZero_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw criticalBinaryPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 0 T = PlaneTree.leaf}) atTop (𝓝 1) := by
  have h := Spine.tendsto_cond_leafCount_truncate criticalBinary_spec.1 criticalBinary_spec.2.1
    criticalBinary_spec.2.2.1 criticalBinary_spec.2.2.2.1
    criticalBinary_spec.2.2.2.2.1 criticalBinary_spec.2.2.2.2.2 0 PlaneTree.leaf
  have he : {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ := by
    ext T
    simp [truncate, PlaneTree.leaf]
  rw [he] at h ⊢
  simpa using h

/-- Binary, depth two: `q = 1`, `L = 2`, fibre mass `1/8`, so the limit is `2 / 8`.
The fibre mass is `μ 2 * μ 0 * μ 2`; depth-two vertices are unconstrained. -/
private theorem criticalBinary_depthTwo_shift_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw criticalBinaryPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 2 T = PlaneTree.node [PlaneTree.leaf, twoLeaves]}) atTop (𝓝 4⁻¹) := by
  simpa only [depthTwo_treeLaw] using
    Spine.tendsto_cond_leafCount_truncate criticalBinary_spec.1 criticalBinary_spec.2.1
      criticalBinary_spec.2.2.1 criticalBinary_spec.2.2.2.1
      criticalBinary_spec.2.2.2.2.1 criticalBinary_spec.2.2.2.2.2 2
      (PlaneTree.node [PlaneTree.leaf, twoLeaves])

/-- The geometric law on `ℕ` with success parameter `1/2`, represented by Mathlib's probability
measure and its canonical `toPMF`. The parameter `⟨1 / 2, _⟩` has type `unitInterval`; the
mass at `k` is `(1 / 2) ^ (k + 1)`, with support starting at zero and mean `(1 - p) / p = 1`. -/
private noncomputable def geometricHalfPMF : PMF ℕ :=
  (geometricMeasure ⟨1 / 2, by norm_num⟩).toPMF

private theorem geometricHalf_parameter_ne_zero :
    (⟨1 / 2, by norm_num⟩ : unitInterval) ≠ 0 := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num at hv

private theorem geometricHalf_apply (k : ℕ) :
    geometricHalfPMF k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  change geometricMeasure ⟨1 / 2, by norm_num⟩ {k} = _
  rw [geometricMeasure_singleton geometricHalf_parameter_ne_zero]
  congr 1
  norm_num [pow_succ]

private theorem geometricHalf_toReal (k : ℕ) :
    (geometricHalfPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geometricHalf_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private theorem geometricHalf_mean : offspringMean geometricHalfPMF.toMeasure = 1 := by
  have hreal : (offspringMean geometricHalfPMF.toMeasure).toReal = 1 := by
    rw [offspringMean_eq_tsum]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      geometricHalf_toReal]
    calc
      _ = (1 / 2 : ℝ) * ∑' k : ℕ, (k : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro k
        norm_num [pow_succ]
        ring
      _ = 1 := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
        norm_num
  have htop : offspringMean geometricHalfPMF.toMeasure ≠ ⊤ := by
    intro h
    rw [h] at hreal
    norm_num at hreal
  exact (ENNReal.toReal_eq_toReal_iff' htop ENNReal.one_ne_top).mp hreal

private theorem geometricHalf_critical : IsCritical geometricHalfPMF :=
  (isCritical_iff_offspringMean_eq_one geometricHalfPMF).2 geometricHalf_mean

/-- The geometric fixture is critical, nondegenerate, finite-variance, eventually leaf-positive,
has the spinal mean guards derived from criticality, and has unbounded offspring support. It uses
Mathlib's `geometricMeasure` convention `μ k = (1 / 2) ^ (k + 1)` for `k : ℕ`. -/
private theorem geometricHalf_spec :
    IsCritical geometricHalfPMF ∧ geometricHalfPMF 1 ≠ 1 ∧
      MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure ∧
      (∀ᶠ n in atTop, 0 < leafProb geometricHalfPMF n) ∧
      offspringMean geometricHalfPMF.toMeasure ≠ 0 ∧
      offspringMean geometricHalfPMF.toMeasure ≠ ⊤ ∧
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ geometricHalfPMF k ≠ 0 := by
  have hc := geometricHalf_critical
  have hne : geometricHalfPMF 1 ≠ 1 := by
    rw [geometricHalf_apply]
    norm_num
  have hvar : MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure := by
    rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
      geometricHalfPMF, Measure.toPMF_toMeasure]
    apply (integrable_geometricMeasure_iff geometricHalf_parameter_ne_zero).2
    convert (summable_pow_mul_geometric_of_norm_lt_one 2
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ) using 1
    ext k
    norm_num [Real.norm_eq_abs, abs_of_nonneg, pow_succ]
    ring
  have hpos : ∀ᶠ n in atTop, 0 < leafProb geometricHalfPMF n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hone : (1 : ℕ) ∈ leafMonoid geometricHalfPMF := by
      apply AddSubmonoid.subset_closure
      change geometricHalfPMF (1 + 1) ≠ 0
      rw [geometricHalf_apply]
      norm_num
    have hmem : n - 1 ∈ leafMonoid geometricHalfPMF := by
      induction n - 1 with
      | zero => exact zero_mem _
      | succ k ih =>
        simpa [Nat.succ_eq_add_one, add_comm] using add_mem ih hone
    have hp := (LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid hc hne (n - 1)).2 hmem
    simpa only [Nat.sub_add_cancel hn] using hp
  refine ⟨hc, hne, hvar, hpos, by simp [geometricHalf_mean],
    by simp [geometricHalf_mean], fun K => ⟨K, le_rfl, ?_⟩⟩
  rw [geometricHalf_apply]
  positivity

/-- Geometric, C2 with `S = Set.univ`: no mass escapes to large degrees. -/
private theorem geometricHalf_univ_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw geometricHalfPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 1 T ∈ (Set.univ : Set PlaneTree)}) atTop (𝓝 1) := by
  simpa using Spine.tendsto_cond_leafCount_truncate_mem geometricHalf_spec.1 geometricHalf_spec.2.1
    geometricHalf_spec.2.2.1 geometricHalf_spec.2.2.2.1
    geometricHalf_spec.2.2.2.2.1 geometricHalf_spec.2.2.2.2.2.1 1 Set.univ

private def rootStar (d : ℕ) : PlaneTree := PlaneTree.node (List.replicate d PlaneTree.leaf)

private theorem rootStar_degree (d : ℕ) : (rootStar d).rootDegree = d := by
  simp [rootStar, PlaneTree.rootDegree]

private theorem rootStar_generation (d : ℕ) : (rootStar d).generationSize 1 = d := by
  rw [rootStar, PlaneTree.generationSize_node_succ]
  simp

private theorem truncate_one_eq_rootStar (T : LocallyFinite.Tree) :
    truncate 1 T = rootStar (truncate 1 T).rootDegree := by
  apply PlaneTree.ext
  simp only [rootStar, PlaneTree.children_node]
  apply List.ext_getElem (by simp [truncate, PlaneTree.rootDegree])
  intro i hi hi'
  simp [truncate]

private theorem rootStar_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) :
    bienaymeLaw μ {T : LocallyFinite.Tree | truncate 1 T = rootStar d} = μ {d} := by
  let E : Fin d → Set LocallyFinite.Tree := fun _ =>
    {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf}
  have he : {T : LocallyFinite.Tree | truncate 1 T = rootStar d} = childrenEvent d E := by
    rw [rootStar, truncate_succ_eq_childrenEvent]
    simp [childrenEvent, E, truncate, PlaneTree.leaf]
  rw [he, bienaymeLaw_childrenEvent μ d E
    (fun i => Spine.measurableSet_truncate_eq 0 _)]
  simp only [E]
  rw [show {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ by
    ext T; simp [truncate, PlaneTree.leaf]]
  simp

private def rootSet (P : ℕ → Prop) : Set PlaneTree := {t | P t.rootDegree}

open scoped Classical in
private theorem rootSet_eq_iUnion (P : ℕ → Prop) :
    {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet P} =
      ⋃ d : ℕ, if P d then {T | truncate 1 T = rootStar d} else ∅ := by
  classical
  ext T
  constructor
  · intro h
    have hd : P (truncate 1 T).rootDegree := h
    apply Set.mem_iUnion.mpr
    refine ⟨(truncate 1 T).rootDegree, ?_⟩
    simp only [hd, ite_true, Set.mem_ofPred_eq]
    exact truncate_one_eq_rootStar T
  · intro h
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp h
    by_cases hP : P d
    · simp only [hP, ite_true] at hd
      change truncate 1 T = rootStar d at hd
      change P (truncate 1 T).rootDegree
      rw [hd, rootStar_degree]
      exact hP
    · simp [hP] at hd

open scoped Classical in
private theorem rootSet_measurable (P : ℕ → Prop) :
    MeasurableSet {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet P} := by
  classical
  rw [rootSet_eq_iUnion]
  apply MeasurableSet.iUnion
  intro d
  split_ifs
  · exact Spine.measurableSet_truncate_eq 1 _
  · exact MeasurableSet.empty

open scoped Classical in
private theorem rootSet_treeLaw (P : ℕ → Prop) :
    Spine.treeLaw geometricHalfPMF.toMeasure geometricHalf_spec.2.2.2.2.1
      geometricHalf_spec.2.2.2.2.2.1 {T | truncate 1 T ∈ rootSet P} =
        ∑' d : ℕ, if P d then (d : ℝ≥0∞) * geometricHalfPMF d else 0 := by
  classical
  rw [rootSet_eq_iUnion]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun d : ℕ => if P d then
        {T : LocallyFinite.Tree | truncate 1 T = rootStar d} else ∅) := by
    intro d e hde
    change Disjoint (if P d then {T : LocallyFinite.Tree | truncate 1 T = rootStar d} else ∅)
      (if P e then {T : LocallyFinite.Tree | truncate 1 T = rootStar e} else ∅)
    by_cases hd : P d <;> by_cases he : P e
    · apply Set.disjoint_left.mpr
      intro T hTd hTe
      simp only [hd, he, ite_true, Set.mem_ofPred_eq] at hTd hTe
      apply hde
      have h := congrArg PlaneTree.rootDegree (hTd.symm.trans hTe)
      simpa only [rootStar_degree] using h
    · simp only [he, ite_false]
      exact Set.disjoint_empty _
    · simp only [hd, ite_false]
      exact Set.empty_disjoint _
    · simp only [hd, he, ite_false]
      exact Set.empty_disjoint _
  have hmeas : ∀ d : ℕ, MeasurableSet
      (if P d then {T : LocallyFinite.Tree | truncate 1 T = rootStar d} else ∅) := by
    intro d
    split_ifs
    · exact Spine.measurableSet_truncate_eq 1 _
    · exact MeasurableSet.empty
  rw [measure_iUnion hdisj hmeas]
  apply tsum_congr
  intro d
  by_cases hd : P d
  · simp only [hd, ite_true]
    rw [Spine.generation_density_critical _ _ _ geometricHalf_mean,
      rootStar_generation, rootStar_mass]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  · simp [hd]

private theorem geometricHalf_rootSet_lt_two :
    Spine.treeLaw geometricHalfPMF.toMeasure geometricHalf_spec.2.2.2.2.1
      geometricHalf_spec.2.2.2.2.2.1 {T | truncate 1 T ∈ rootSet (fun d => d < 2)} = 4⁻¹ := by
  rw [rootSet_treeLaw]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [geometricHalf_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [geometricHalf_toReal, ENNReal.toReal_ofReal]
  · intro d hd
    simp only [Finset.mem_range] at hd
    simp only [hd, ite_false]

private theorem geometricHalf_rootSet_lt_three :
    Spine.treeLaw geometricHalfPMF.toMeasure geometricHalf_spec.2.2.2.2.1
      geometricHalf_spec.2.2.2.2.2.1 {T | truncate 1 T ∈ rootSet (fun d => d < 3)} = 2⁻¹ := by
  rw [rootSet_treeLaw]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [geometricHalf_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul]
    norm_num [geometricHalf_toReal, ENNReal.toReal_ofReal]
  · intro d hd
    simp only [Finset.mem_range] at hd
    simp only [hd, ite_false]

/-- Geometric, C2 with an infinite `S`; Kesten mass
`∑ d ≥ 3, d * 2 ^ (-(d + 1) : ℤ) = 1 / 2`. -/
private theorem geometricHalf_rootDegree_tail_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw geometricHalfPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 1 T ∈ {t : PlaneTree | 3 ≤ t.rootDegree}}) atTop (𝓝 2⁻¹) := by
  have hcomp : {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => 3 ≤ d)} =
      {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => d < 3)}ᶜ := by
    ext T
    simp [rootSet, not_lt]
  have hK : Spine.treeLaw geometricHalfPMF.toMeasure geometricHalf_spec.2.2.2.2.1
      geometricHalf_spec.2.2.2.2.2.1
        {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => 3 ≤ d)} = 2⁻¹ := by
    rw [hcomp, measure_compl (rootSet_measurable (fun d => d < 3)) (measure_ne_top _ _),
      measure_univ, geometricHalf_rootSet_lt_three]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  change Tendsto (fun n : ℕ => (bienaymeLaw geometricHalfPMF.toMeasure)[|leafCountEvent n]
    {T | truncate 1 T ∈ rootSet (fun d => 3 ≤ d)}) atTop (𝓝 2⁻¹)
  simpa only [hK] using
    Spine.tendsto_cond_leafCount_truncate_mem geometricHalf_spec.1 geometricHalf_spec.2.1
      geometricHalf_spec.2.2.1 geometricHalf_spec.2.2.2.1
      geometricHalf_spec.2.2.2.2.1 geometricHalf_spec.2.2.2.2.2.1 1
      (rootSet (fun d => 3 ≤ d))

/-- Geometric, C2 with the infinite event `2 ≤ rootDegree`; its Kesten mass is `3 / 4`.
The size-biased geometric mass at root degree one is `1 / 4`. -/
private theorem geometricHalf_rootDegree_two_tail_limit :
    Tendsto (fun n : ℕ => (bienaymeLaw geometricHalfPMF.toMeasure)[|leafCountEvent n]
      {T | truncate 1 T ∈ {t : PlaneTree | 2 ≤ t.rootDegree}}) atTop (𝓝 (3 / 4)) := by
  have hcomp : {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => 2 ≤ d)} =
      {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => d < 2)}ᶜ := by
    ext T
    simp only [rootSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
    omega
  have hK : Spine.treeLaw geometricHalfPMF.toMeasure geometricHalf_spec.2.2.2.2.1
      geometricHalf_spec.2.2.2.2.2.1
        {T : LocallyFinite.Tree | truncate 1 T ∈ rootSet (fun d => 2 ≤ d)} = 3 / 4 := by
    rw [hcomp, measure_compl (rootSet_measurable (fun d => d < 2)) (measure_ne_top _ _),
      measure_univ, geometricHalf_rootSet_lt_two]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  change Tendsto (fun n : ℕ => (bienaymeLaw geometricHalfPMF.toMeasure)[|leafCountEvent n]
    {T | truncate 1 T ∈ rootSet (fun d => 2 ≤ d)}) atTop (𝓝 (3 / 4))
  simpa only [hK] using
    Spine.tendsto_cond_leafCount_truncate_mem geometricHalf_spec.1 geometricHalf_spec.2.1
      geometricHalf_spec.2.2.1 geometricHalf_spec.2.2.2.1
      geometricHalf_spec.2.2.2.2.1 geometricHalf_spec.2.2.2.2.2.1 1
      (rootSet (fun d => 2 ≤ d))

/-- The critical finite-variance law with masses `2/3, 1/3` at `0, 3`. -/
private noncomputable def periodic03PMF : PMF ℕ :=
  zeroDegreePMF 3 (3 : ℝ≥0∞)⁻¹ (by norm_num)

private theorem periodic03_zero : periodic03PMF 0 = 1 - (3 : ℝ≥0∞)⁻¹ :=
  zeroDegreePMF_zero (by norm_num)

private theorem periodic03_three : periodic03PMF 3 = (3 : ℝ≥0∞)⁻¹ :=
  zeroDegreePMF_self (by norm_num)

private theorem periodic03_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hk3 : k ≠ 3) :
    periodic03PMF k = 0 := zeroDegreePMF_eq_zero hk0 hk3

private theorem periodic03_critical : IsCritical periodic03PMF := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * periodic03PMF k = 1
  rw [tsum_eq_sum (s := ({0, 3} : Finset ℕ))]
  · norm_num [periodic03_zero, periodic03_three]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk3 : k ≠ 3 := by simpa using fun h => hk (by simp [h])
    simp [periodic03_eq_zero hk0 hk3]

/-- The periodic fixture satisfies the moment hypotheses but has arithmetic factor two and fails
eventual leaf positivity, so it is a non-vacuity check for `hpos`. -/
private theorem periodic03_spec :
    IsCritical periodic03PMF ∧ periodic03PMF 1 ≠ 1 ∧
      MemLp (fun j : ℕ => (j : ℝ)) 2 periodic03PMF.toMeasure ∧
      arithFactor periodic03PMF {0} = 2 ∧
      ¬ ∀ᶠ n in atTop, 0 < leafProb periodic03PMF n := by
  have hc := periodic03_critical
  have hne : periodic03PMF 1 ≠ 1 := by
    rw [periodic03_eq_zero (by norm_num) (by norm_num)]
    exact zero_ne_one
  have hvar : MemLp (fun j : ℕ => (j : ℝ)) 2 periodic03PMF.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 3
    filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := periodic03PMF)] with k hk
    have hk3 : k ≤ 3 := by
      by_contra h
      exact hk (periodic03_eq_zero (by omega) (by omega))
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk3
  have harith : arithFactor periodic03PMF {0} = 2 := by
    rw [LeafMass.Arithmetic.arithFactor_zero_eq_setGcd hc hne]
    apply Nat.dvd_antisymm
    · apply Nat.setGcd_dvd_of_mem
      change periodic03PMF (2 + 1) ≠ 0
      rw [periodic03_three]
      norm_num
    · rw [Nat.dvd_setGcd_iff]
      intro m hm
      have hm3 : m + 1 = 3 := by
        by_contra h
        exact hm (periodic03_eq_zero (by omega) h)
      have hm2 : m = 2 := by omega
      subst m
      exact dvd_refl 2
  refine ⟨hc, hne, hvar, harith, ?_⟩
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hp := hN (2 * N + 2) (by omega)
  have hz : leafProb periodic03PMF (2 * N + 2) = 0 := by
    have hn : ¬ arithFactor periodic03PMF {0} ∣ 2 * N + 1 := by
      rw [harith]
      omega
    have h := LeafMass.Arithmetic.leafProb_eq_zero_of_not_dvd hc hne hn
    simpa only [show 2 * N + 1 + 1 = 2 * N + 2 by omega] using h
  exact (ne_of_gt hp) hz

/-- Depth-zero instance of A1 with `k = 0` and `t = PlaneTree.leaf`, where
`degreeCount 0 = generationSize 0 = 1`, hence `q = 0`. Since
`{T | truncate 0 T = PlaneTree.leaf}` is the whole space, this reads
`BG(L_m) = BG(univ) * psi μ m 1`, which is `psi_one`. -/
private theorem branching_depthZero (μ : PMF ℕ) (m : ℕ) :
    bienaymeLaw μ.toMeasure
        ({T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} ∩
          leafCountEvent
            (PlaneTree.leaf.degreeCount 0 - PlaneTree.leaf.generationSize 0 + m)) =
      bienaymeLaw μ.toMeasure {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} *
        psi μ m 1 := by
  have h := bienaymeLaw_truncate_inter_leafCountEvent μ 0 PlaneTree.leaf m
  have he : {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.leaf} = Set.univ := by
    ext T
    simp [truncate, PlaneTree.leaf]
  rw [he, Set.univ_inter, measure_univ, one_mul] at h
  rw [he, Set.univ_inter, measure_univ, one_mul]
  simpa using h

end BGWTest.LeafSpineLocalLimitNarrow
