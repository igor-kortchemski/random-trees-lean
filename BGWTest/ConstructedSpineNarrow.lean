/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.FiniteGeneration

/-!
Narrow consumer for the constructed-spine public interface.
-/

@[expose] public section

noncomputable section

open MeasureTheory BGW
open scoped ENNReal
open scoped BigOperators

namespace BGWTest.ConstructedSpineNarrow

open BGW.LocallyFinite BGW.Spine

/-- A `{0,d}` offspring PMF with mass `p` at `d` and `1-p` at zero. Test fixture only. -/
private noncomputable def zeroTwoPMF (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b d 0)

private theorem zeroTwoPMF_apply_zero {d : ℕ} (hd : d ≠ 0) (p : ℝ≥0∞) (hp : p ≤ 1) :
    zeroTwoPMF d p hp 0 = 1 - p := by
  have hd' : (0 : ℕ) ≠ d := Ne.symm hd
  simp [zeroTwoPMF, PMF.map_apply, hd']

private theorem zeroTwoPMF_apply_self {d : ℕ} (hd : d ≠ 0) (p : ℝ≥0∞) (hp : p ≤ 1) :
    zeroTwoPMF d p hp d = p := by
  simp [zeroTwoPMF, PMF.map_apply, hd]

private theorem zeroTwoPMF_apply_of_ne {d k : ℕ} (hk : k ≠ 0) (hkd : k ≠ d)
    (p : ℝ≥0∞) (hp : p ≤ 1) : zeroTwoPMF d p hp k = 0 := by
  simp [zeroTwoPMF, PMF.map_apply, hk, hkd]

private theorem zeroTwoPMF_toMeasure_zero {d : ℕ} (hd : d ≠ 0) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (zeroTwoPMF d p hp).toMeasure {0} = 1 - p := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), zeroTwoPMF_apply_zero hd]

private theorem zeroTwoPMF_toMeasure_self {d : ℕ} (hd : d ≠ 0) (p : ℝ≥0∞) (hp : p ≤ 1) :
    (zeroTwoPMF d p hp).toMeasure {d} = p := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d), zeroTwoPMF_apply_self hd]

private theorem zeroTwoPMF_mean {d : ℕ} (hd : d ≠ 0) (p : ℝ≥0∞) (hp : p ≤ 1) :
    offspringMean (zeroTwoPMF d p hp).toMeasure = (d : ℝ≥0∞) * p := by
  rw [offspringMean_toMeasure]
  rw [tsum_eq_single d]
  · rw [zeroTwoPMF_apply_self hd]
  · intro k hkd
    by_cases hk : k = 0
    · subst k
      simp
    · rw [zeroTwoPMF_apply_of_ne hk hkd]
      simp

/-- The critical binary fixture. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  zeroTwoPMF 2 (2 : ℝ≥0∞)⁻¹ (by norm_num)

/-- The subcritical binary fixture, with mass `1/4` at two. -/
private noncomputable def subcriticalBinaryPMF : PMF ℕ :=
  zeroTwoPMF 2 (4 : ℝ≥0∞)⁻¹ (by norm_num)

/-- The supercritical ternary fixture, with mass `1/2` at three. -/
private noncomputable def supercriticalTernaryPMF : PMF ℕ :=
  zeroTwoPMF 3 (2 : ℝ≥0∞)⁻¹ (by norm_num)

/-- Mean of the critical binary fixture. -/
private theorem criticalBinary_mean : offspringMean criticalBinaryPMF.toMeasure = 1 := by
  rw [criticalBinaryPMF, zeroTwoPMF_mean (by norm_num)]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- Positive mean of the critical binary fixture. -/
private theorem criticalBinary_hm0 : offspringMean criticalBinaryPMF.toMeasure ≠ 0 := by
  rw [criticalBinary_mean]
  norm_num

/-- Finite mean of the critical binary fixture. -/
private theorem criticalBinary_hmfin : offspringMean criticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [criticalBinary_mean]
  norm_num

/-- Mean of the subcritical binary fixture. -/
private theorem subcriticalBinary_mean :
    offspringMean subcriticalBinaryPMF.toMeasure = (2 : ℝ≥0∞)⁻¹ := by
  rw [subcriticalBinaryPMF, zeroTwoPMF_mean (by norm_num)]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Positive mean of the subcritical binary fixture. -/
private theorem subcriticalBinary_hm0 : offspringMean subcriticalBinaryPMF.toMeasure ≠ 0 := by
  rw [subcriticalBinary_mean]
  norm_num

/-- Finite mean of the subcritical binary fixture. -/
private theorem subcriticalBinary_hmfin : offspringMean subcriticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [subcriticalBinary_mean]
  norm_num

/-- Mean of the supercritical ternary fixture. -/
private theorem supercriticalTernary_mean :
    offspringMean supercriticalTernaryPMF.toMeasure = (3 : ℝ≥0∞) / 2 := by
  rw [supercriticalTernaryPMF, zeroTwoPMF_mean (by norm_num)]
  norm_num [div_eq_mul_inv]

/-- Positive mean of the supercritical ternary fixture. -/
private theorem supercriticalTernary_hm0 :
    offspringMean supercriticalTernaryPMF.toMeasure ≠ 0 := by
  rw [supercriticalTernary_mean]
  norm_num

/-- Finite mean of the supercritical ternary fixture. -/
private theorem supercriticalTernary_hmfin :
    offspringMean supercriticalTernaryPMF.toMeasure ≠ ⊤ := by
  rw [supercriticalTernary_mean]
  exact ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- The two-leaf star. -/
private def twoLeaves : PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]

/-- The three-leaf star. -/
private def threeLeaves : PlaneTree :=
  BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf, BGW.PlaneTree.leaf]

/-- The generation-two left comb whose spinal path must choose the left child at the root. -/
private def leftComb : PlaneTree :=
  BGW.PlaneTree.node
    [BGW.PlaneTree.node [BGW.PlaneTree.leaf, BGW.PlaneTree.leaf], BGW.PlaneTree.leaf]

private theorem truncate_zero_leaf_fibre :
    {T : Tree | truncate 0 T = BGW.PlaneTree.leaf} = Set.univ := by
  ext T
  simp [truncate, PlaneTree.leaf]

private theorem truncate_zero_fibre_of_ne {t : PlaneTree} (ht : t ≠ BGW.PlaneTree.leaf) :
    {T : Tree | truncate 0 T = t} = ∅ := by
  ext T
  simp [truncate, Ne.symm ht]

private theorem truncate_one_star_fibre (d : ℕ) :
    {T : Tree | truncate 1 T =
      PlaneTree.node (List.replicate d PlaneTree.leaf)} = {T | degree T = d} := by
  ext T
  simp [truncate, PlaneTree.ext_iff]

private theorem treeLaw_truncate_one_star (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (d : ℕ) :
    treeLaw μ hm0 hmfin {T | truncate 1 T =
      PlaneTree.node (List.replicate d PlaneTree.leaf)} = sizeBiased μ hm0 hmfin d := by
  rw [truncate_one_star_fibre]
  have h := congrArg (fun ν : Measure ℕ => ν {d}) (treeLaw_map_degree μ hm0 hmfin)
  rw [Measure.map_apply continuous_degree.measurable (measurableSet_singleton d),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton d)] at h
  exact h

private theorem bienaymeLaw_truncate_one_star (μ : Measure ℕ) [IsProbabilityMeasure μ] (d : ℕ) :
    bienaymeLaw μ {T | truncate 1 T =
      PlaneTree.node (List.replicate d PlaneTree.leaf)} = μ {d} := by
  rw [truncate_one_star_fibre]
  have h := congrArg (fun ν : Measure ℕ => ν {d}) (bienaymeLaw_map_degree μ)
  rw [Measure.map_apply continuous_degree.measurable (measurableSet_singleton d)] at h
  exact h

private theorem bienaymeLaw_truncate_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (ts : List PlaneTree) :
    bienaymeLaw μ {T | truncate (n + 1) T = PlaneTree.node ts} =
      μ {ts.length} * ∏ i : Fin ts.length,
        bienaymeLaw μ {T | truncate n T = ts.get i} := by
  let E : Fin ts.length → Set Tree := fun i => {T | truncate n T = ts.get i}
  have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_truncate_eq n (ts.get i)
  rw [show {T : Tree | truncate (n + 1) T = PlaneTree.node ts} = childrenEvent ts.length E from ?_]
  · exact bienaymeLaw_childrenEvent μ ts.length E hE
  · ext T
    constructor
    · intro h
      have hd : degree T = ts.length := by
        have hh := congrArg PlaneTree.rootDegree h
        simpa [truncate, PlaneTree.rootDegree] using hh
      refine ⟨hd, fun i => ?_⟩
      have hc := congrArg (fun u : PlaneTree => u.children[i.val]?) h
      simpa [truncate, hd, E] using hc
    · rintro ⟨hd, hc⟩
      apply PlaneTree.ext
      simp only [truncate, PlaneTree.children_node]
      apply List.ext_getElem
      · simp [hd]
      · intro i hi hjlen
        have hi' : i < ts.length := by simpa [hd] using hi
        simpa [hd, hi', E] using hc ⟨i, hi'⟩

/-- At generation zero both laws assign mass one to the leaf fibre. -/
private theorem generation_zero_leaf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    treeLaw μ hm0 hmfin {T | truncate 0 T = BGW.PlaneTree.leaf} = 1 ∧
      bienaymeLaw μ {T | truncate 0 T = BGW.PlaneTree.leaf} = 1 := by
  rw [truncate_zero_leaf_fibre]
  simp

/-- At generation zero both laws assign zero to every non-leaf fibre. -/
private theorem generation_zero_of_ne_leaf (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {t : PlaneTree} (ht : t ≠ BGW.PlaneTree.leaf) :
    treeLaw μ hm0 hmfin {T | truncate 0 T = t} = 0 ∧
      bienaymeLaw μ {T | truncate 0 T = t} = 0 := by
  rw [truncate_zero_fibre_of_ne ht]
  simp

/-- The critical binary size-biased law is deterministic at degree two. -/
private theorem criticalBinary_sizeBiased :
    sizeBiased criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin =
      PMF.pure 2 := by
  apply PMF.ext
  intro k
  by_cases hk : k = 2
  · subst k
    rw [sizeBiased_apply, criticalBinary_mean]
    change (2 : ℝ≥0∞) * criticalBinaryPMF.toMeasure {2} / 1 = PMF.pure 2 2
    rw [criticalBinaryPMF, zeroTwoPMF_toMeasure_self (by norm_num)]
    simpa using ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
  · rw [PMF.pure_apply_of_ne _ _ hk]
    by_cases hk0 : k = 0
    · subst k
      exact sizeBiased_zero _ _ _
    · rw [sizeBiased_apply, criticalBinaryPMF,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
        zeroTwoPMF_apply_of_ne hk0 hk]
      simp

/-- Critical binary generation-one star: spinal mass `1`, BGW mass `1/2`, and `Z₁ = 2`. -/
private theorem criticalBinary_generation_one_twoLeaves :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
        {T | truncate 1 T = twoLeaves} = 1 ∧
      bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 1 T = twoLeaves} =
        (2 : ℝ≥0∞)⁻¹ ∧ twoLeaves.generationSize 1 = 2 := by
  have ht : treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T | truncate 1 T = twoLeaves} = 1 := by
    change treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T | truncate 1 T = PlaneTree.node (List.replicate 2 PlaneTree.leaf)} = 1
    rw [treeLaw_truncate_one_star, criticalBinary_sizeBiased]
    exact PMF.pure_apply_self 2
  have hb : bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 1 T = twoLeaves} =
      (2 : ℝ≥0∞)⁻¹ := by
    change bienaymeLaw criticalBinaryPMF.toMeasure
      {T | truncate 1 T = PlaneTree.node (List.replicate 2 PlaneTree.leaf)} = _
    rw [bienaymeLaw_truncate_one_star, criticalBinaryPMF,
      zeroTwoPMF_toMeasure_self (by norm_num)]
  refine ⟨ht, hb, ?_⟩
  norm_num [twoLeaves, PlaneTree.generationSize]

/-- A critical binary BGW tree truncated at generation one can be a leaf, but its size-biased
spinal version cannot; hence `0 = 0 * 1/2` in the multiplied identity. -/
private theorem criticalBinary_generation_one_leaf :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
        {T | truncate 1 T = BGW.PlaneTree.leaf} = 0 ∧
      bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 1 T = BGW.PlaneTree.leaf} =
        (2 : ℝ≥0∞)⁻¹ ∧ BGW.PlaneTree.leaf.generationSize 1 = 0 := by
  have ht : treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T | truncate 1 T = BGW.PlaneTree.leaf} = 0 := by
    change treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
      {T | truncate 1 T = PlaneTree.node (List.replicate 0 PlaneTree.leaf)} = 0
    rw [treeLaw_truncate_one_star, sizeBiased_zero]
  have hb : bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 1 T = BGW.PlaneTree.leaf} =
      (2 : ℝ≥0∞)⁻¹ := by
    change bienaymeLaw criticalBinaryPMF.toMeasure
      {T | truncate 1 T = PlaneTree.node (List.replicate 0 PlaneTree.leaf)} = _
    rw [bienaymeLaw_truncate_one_star, criticalBinaryPMF,
      zeroTwoPMF_toMeasure_zero (by norm_num)]
    norm_num
  refine ⟨ht, hb, ?_⟩
  norm_num [PlaneTree.generationSize]

/-- Critical binary generation-two left comb: spinal mass `1/4`, BGW mass `1/8`, and `Z₂ = 2`.
Thus the identity reads `1/4 = 2 * 1/8`. -/
private theorem criticalBinary_generation_two_leftComb :
    treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin
        {T | truncate 2 T = leftComb} = (4 : ℝ≥0∞)⁻¹ ∧
      bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 2 T = leftComb} =
        (8 : ℝ≥0∞)⁻¹ ∧ leftComb.generationSize 2 = 2 := by
  have hb : bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 2 T = leftComb} =
      (8 : ℝ≥0∞)⁻¹ := by
    change bienaymeLaw criticalBinaryPMF.toMeasure
      {T | truncate (1 + 1) T = PlaneTree.node [twoLeaves, PlaneTree.leaf]} = _
    rw [bienaymeLaw_truncate_succ]
    simp [Fin.prod_univ_two]
    rw [criticalBinary_generation_one_twoLeaves.2.1, criticalBinary_generation_one_leaf.2.1,
      criticalBinaryPMF, zeroTwoPMF_toMeasure_self (by norm_num)]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by simp) (by simp))) (by simp)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hz : leftComb.generationSize 2 = 2 := by
    norm_num [leftComb, PlaneTree.generationSize]
  refine ⟨?_, hb, hz⟩
  calc
    _ = (leftComb.generationSize 2 : ℝ≥0∞) *
        bienaymeLaw criticalBinaryPMF.toMeasure {T | truncate 2 T = leftComb} :=
      generation_density_critical _ _ _ criticalBinary_mean _ _
    _ = _ := by
      rw [hz, hb]
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)).mp
      norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Subcritical binary generation-one star: its two law masses are unchanged, but the density has
the essential factor `m = 1/2`, hence `1/2 = 2 * 1/4`. -/
private theorem subcriticalBinary_generation_one_twoLeaves :
    treeLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0 subcriticalBinary_hmfin
        {T | truncate 1 T = twoLeaves} = 1 ∧
      bienaymeLaw subcriticalBinaryPMF.toMeasure {T | truncate 1 T = twoLeaves} =
        (4 : ℝ≥0∞)⁻¹ ∧ twoLeaves.generationSize 1 = 2 := by
  have ht : treeLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0 subcriticalBinary_hmfin
      {T | truncate 1 T = twoLeaves} = 1 := by
    change treeLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0 subcriticalBinary_hmfin
      {T | truncate 1 T = PlaneTree.node (List.replicate 2 PlaneTree.leaf)} = 1
    rw [treeLaw_truncate_one_star, sizeBiased_apply, subcriticalBinary_mean,
      subcriticalBinaryPMF, zeroTwoPMF_toMeasure_self (by norm_num)]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)) (by simp)).mp
    norm_num [div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hb : bienaymeLaw subcriticalBinaryPMF.toMeasure {T | truncate 1 T = twoLeaves} =
      (4 : ℝ≥0∞)⁻¹ := by
    change bienaymeLaw subcriticalBinaryPMF.toMeasure
      {T | truncate 1 T = PlaneTree.node (List.replicate 2 PlaneTree.leaf)} = _
    rw [bienaymeLaw_truncate_one_star, subcriticalBinaryPMF,
      zeroTwoPMF_toMeasure_self (by norm_num)]
  exact ⟨ht, hb, criticalBinary_generation_one_twoLeaves.2.2⟩

/-- The subcritical multiplied identity with its mean evaluated explicitly. -/
private theorem subcriticalBinary_density_one_twoLeaves :
    (2 : ℝ≥0∞)⁻¹ * treeLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0
        subcriticalBinary_hmfin {T | truncate 1 T = twoLeaves} =
      (twoLeaves.generationSize 1 : ℝ≥0∞) * bienaymeLaw subcriticalBinaryPMF.toMeasure
        {T | truncate 1 T = twoLeaves} := by
  rw [subcriticalBinary_generation_one_twoLeaves.1,
    subcriticalBinary_generation_one_twoLeaves.2.1,
    criticalBinary_generation_one_twoLeaves.2.2]
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (by simp) (by simp))
    (ENNReal.mul_ne_top (by simp) (by simp))).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Supercritical ternary generation-one star: spinal mass `1`, BGW mass `1/2`, and `Z₁ = 3`.
-/
private theorem supercriticalTernary_generation_one_threeLeaves :
    treeLaw supercriticalTernaryPMF.toMeasure supercriticalTernary_hm0 supercriticalTernary_hmfin
        {T | truncate 1 T = threeLeaves} = 1 ∧
      bienaymeLaw supercriticalTernaryPMF.toMeasure {T | truncate 1 T = threeLeaves} =
        (2 : ℝ≥0∞)⁻¹ ∧ threeLeaves.generationSize 1 = 3 := by
  have ht : treeLaw supercriticalTernaryPMF.toMeasure supercriticalTernary_hm0
      supercriticalTernary_hmfin {T | truncate 1 T = threeLeaves} = 1 := by
    change treeLaw supercriticalTernaryPMF.toMeasure supercriticalTernary_hm0
      supercriticalTernary_hmfin
      {T | truncate 1 T = PlaneTree.node (List.replicate 3 PlaneTree.leaf)} = 1
    rw [treeLaw_truncate_one_star, sizeBiased_apply, supercriticalTernary_mean,
      supercriticalTernaryPMF, zeroTwoPMF_toMeasure_self (by norm_num)]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)) (by simp)).mp
    norm_num [div_eq_mul_inv, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hb : bienaymeLaw supercriticalTernaryPMF.toMeasure {T | truncate 1 T = threeLeaves} =
      (2 : ℝ≥0∞)⁻¹ := by
    change bienaymeLaw supercriticalTernaryPMF.toMeasure
      {T | truncate 1 T = PlaneTree.node (List.replicate 3 PlaneTree.leaf)} = _
    rw [bienaymeLaw_truncate_one_star, supercriticalTernaryPMF,
      zeroTwoPMF_toMeasure_self (by norm_num)]
  refine ⟨ht, hb, ?_⟩
  norm_num [threeLeaves, PlaneTree.generationSize]

/-- The supercritical multiplied identity with its mean evaluated explicitly. -/
private theorem supercriticalTernary_density_one_threeLeaves :
    ((3 : ℝ≥0∞) / 2) * treeLaw supercriticalTernaryPMF.toMeasure supercriticalTernary_hm0
        supercriticalTernary_hmfin {T | truncate 1 T = threeLeaves} =
      (threeLeaves.generationSize 1 : ℝ≥0∞) * bienaymeLaw supercriticalTernaryPMF.toMeasure
        {T | truncate 1 T = threeLeaves} := by
  rw [supercriticalTernary_generation_one_threeLeaves.1,
    supercriticalTernary_generation_one_threeLeaves.2.1,
    supercriticalTernary_generation_one_threeLeaves.2.2]
  norm_num [div_eq_mul_inv]

/-- The length-`n` unary plane tree. -/
private def unaryPath : ℕ → PlaneTree
  | 0 => BGW.PlaneTree.leaf
  | n + 1 => BGW.PlaneTree.node [unaryPath n]

/-- The deterministic unary law has mean one. -/
private theorem diracOne_mean : offspringMean (Measure.dirac 1) = 1 := by
  simp [offspringMean]

/-- Positive mean of the deterministic unary law. -/
private theorem diracOne_hm0 : offspringMean (Measure.dirac 1) ≠ 0 := by
  rw [diracOne_mean]
  norm_num

/-- Finite mean of the deterministic unary law. -/
private theorem diracOne_hmfin : offspringMean (Measure.dirac 1) ≠ ⊤ := by
  rw [diracOne_mean]
  norm_num

private theorem diracOne_bienayme_aux (n : ℕ) :
    bienaymeLaw (Measure.dirac 1) {T | truncate n T = unaryPath n} = 1 := by
  induction n with
  | zero => exact generation_zero_leaf _ diracOne_hm0 diracOne_hmfin |>.2
  | succ n ih =>
    rw [show unaryPath (n + 1) = PlaneTree.node [unaryPath n] from rfl,
      bienaymeLaw_truncate_succ]
    simp [ih]

private theorem unaryPath_generationSize (n : ℕ) : (unaryPath n).generationSize n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    change List.countP (fun u => decide (u.length = n)) (unaryPath n).vertices = 1 at ih
    simp [PlaneTree.generationSize, unaryPath, Function.comp_def]
    exact ih

/-- Under `δ₁`, the size-biased tree is the deterministic infinite unary path at every finite
truncation. No non-unary-survival premise is imposed. -/
private theorem diracOne_truncate_unaryPath (n : ℕ) :
    treeLaw (Measure.dirac 1) diracOne_hm0 diracOne_hmfin
      {T | truncate n T = unaryPath n} = 1 := by
  have h := generation_density (Measure.dirac 1) diracOne_hm0 diracOne_hmfin n (unaryPath n)
  rw [diracOne_mean, one_pow, one_mul, diracOne_bienayme_aux, unaryPath_generationSize] at h
  simpa using h

/-- Under `δ₁`, the matching unary-path fibre has BGW mass one and exactly one vertex at
generation `n`. -/
private theorem diracOne_bienayme_truncate_unaryPath (n : ℕ) :
    bienaymeLaw (Measure.dirac 1) {T | truncate n T = unaryPath n} = 1 ∧
      (unaryPath n).generationSize n = 1 := by
  exact ⟨diracOne_bienayme_aux n, unaryPath_generationSize n⟩

/-- A valid degree-two step choosing its first child. -/
private def binaryFirstStep : SpineStep := ⟨(2, 1), by norm_num⟩

/-- The distinguished binary-first-child address is present at depth three for every raw field.
-/
private theorem present_binary_spine_depth_three (f : Offspring) :
    Present (spinalTree (fun _ => binaryFirstStep) f)
      (spineAddress (fun _ => binaryFirstStep) 3) := by
  exact present_spineAddress _ _ _

/-- Positive degree-two atom of the critical binary fixture. -/
private theorem criticalBinary_two_ne_zero : criticalBinaryPMF.toMeasure {2} ≠ 0 := by
  rw [criticalBinaryPMF, zeroTwoPMF_toMeasure_self (by norm_num)]
  norm_num

/-- The root-step check of [FerayKortchemski2019], at degree two: conditional on that degree, the
first
child is selected
with probability `1/2`. -/
private theorem criticalBinary_root_firstChild_conditional :
    ((ProbabilityTheory.cond
      (spineStepLaw criticalBinaryPMF.toMeasure criticalBinary_hm0
        criticalBinary_hmfin).toMeasure {p | p.1.1 = 2}).map (fun p => p.1.2)) {1} =
      (2 : ℝ≥0∞)⁻¹ := by
  rw [spineStepLaw_cond_snd _ _ _ (by norm_num) criticalBinary_two_ne_zero]
  norm_num

end BGWTest.ConstructedSpineNarrow
