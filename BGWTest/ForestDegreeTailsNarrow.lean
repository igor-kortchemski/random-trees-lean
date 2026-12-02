/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.ForestDegreeTails
public import BGW.StableTrees.Scalar.FiniteVariance
import Mathlib.Probability.Distributions.Geometric

/-!
# Numerical checks of the uniform forest degree-tail bounds

A geometric-half stable-domain fixture instantiates both tail theorems. Exact small forest
weights check the threshold tails, uniformity in the component count, zero size masses, and
fractional size-three probabilities. The same constants are used wherever required
uniformity.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGWTest.ForestDegreeTailsNarrow

open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar
open BGW.Probability BGW.Probability.WordStatistics

attribute [local instance] Classical.propDecidable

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

private theorem geometricHalf_critical : IsCritical geometricHalfPMF := by
  change ∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j = 1
  have hreal : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j).toReal = 1 := by
    rw [ENNReal.tsum_toReal_eq (fun j => ENNReal.mul_ne_top (by finiteness)
      (geometricHalfPMF.apply_ne_top j))]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, geometricHalf_toReal]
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
  have htop : (∑' j : ℕ, (j : ℝ≥0∞) * geometricHalfPMF j) ≠ ⊤ := by
    intro h
    rw [h] at hreal
    norm_num at hreal
  exact (ENNReal.toReal_eq_toReal_iff' htop ENNReal.one_ne_top).mp hreal

private theorem geometricHalf_nondegenerate : geometricHalfPMF 1 ≠ 1 := by
  rw [geometricHalf_apply]
  norm_num

private theorem geometricHalf_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure := by
  rw [memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable,
    geometricHalfPMF, Measure.toPMF_toMeasure]
  apply (integrable_geometricMeasure_iff geometricHalf_parameter_ne_zero).2
  convert (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ) using 1
  ext k
  norm_num [Real.norm_eq_abs, abs_of_nonneg, pow_succ]
  ring

private theorem geometricHalf_mass_ne_zero (k : ℕ) : geometricHalfPMF k ≠ 0 := by
  rw [geometricHalf_apply]
  positivity

private theorem geometricHalf_latticeSpan : latticeSpan geometricHalfPMF = 1 := by
  have hd := latticeSpan_dvd geometricHalfPMF
    (geometricHalf_mass_ne_zero 0) (geometricHalf_mass_ne_zero 1)
  have hd1 : (latticeSpan geometricHalfPMF : ℤ) ∣ 1 := by simpa using hd
  have hpos : 0 < (latticeSpan geometricHalfPMF : ℤ) := by
    exact_mod_cast latticeSpan_pos geometricHalf_critical geometricHalf_nondegenerate
  exact_mod_cast Int.eq_one_of_dvd_one hpos.le hd1

private theorem geometricHalf_secondMoment :
    ∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw geometricHalfPMF = 2 := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [geometricHalfPMF, Measure.toPMF_toMeasure,
    integral_geometricMeasure geometricHalf_parameter_ne_zero]
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h0 : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_norm_lt_one hr using 1; norm_num
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one hr using 1; norm_num
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) 6 := by
    convert hasSum_pow_mul_geometric_of_norm_lt_one 2 hr using 1
    norm_num [Finset.sum_range_succ, show Nat.stirlingSecond 2 0 = 0 by decide,
      show Nat.stirlingSecond 2 1 = 1 by decide, show Nat.stirlingSecond 2 2 = 1 by decide]
  have hsum := ((h2.sub (h1.mul_left 2)).add h0).mul_left (1 / 2 : ℝ)
  calc
    _ = ∑' n : ℕ, (1 / 2 : ℝ) *
        ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n - 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
          (1 / 2 : ℝ) ^ n) := by
      apply tsum_congr
      intro n
      simp only [smul_eq_mul]
      ring
    _ = (1 / 2 : ℝ) * (6 - 2 * 2 + 2) := hsum.tsum_eq
    _ = 2 := by norm_num

private theorem geometricHalf_stableDomain :
    StableDomain geometricHalfPMF 2 (fun n : ℕ => Real.sqrt n) := by
  have h := stableDomain_of_finiteVariance geometricHalf_critical
    geometricHalf_nondegenerate geometricHalf_finiteVariance
  rw [geometricHalf_secondMoment] at h
  have hs : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  simpa [hs] using h

private theorem geometricHalf_upperTail (k : ℕ) :
    (upperTail geometricHalfPMF k).toReal = (1 / 2 : ℝ) ^ k := by
  have hset : {d : ℕ | k ≤ d} = Set.range (fun i => i + k) := by
    ext d
    constructor
    · intro hd
      change k ≤ d at hd
      exact ⟨d - k, show d - k + k = d by omega⟩
    · rintro ⟨i, rfl⟩
      simp
  unfold upperTail
  rw [PMF.toMeasure_apply_eq_tsum, hset]
  have hinj : Function.Injective (fun i : ℕ => i + k) := fun a b hab => by
    change a + k = b + k at hab
    omega
  have hrange : Function.support ((Set.range (fun i : ℕ => i + k)).indicator
      geometricHalfPMF) ⊆
      Set.range (fun i : ℕ => i + k) := by
    intro d hd
    by_contra h
    exact hd (Set.indicator_of_notMem h _)
  rw [← hinj.tsum_eq hrange]
  simp only [Set.indicator_of_mem (Set.mem_range_self _)]
  rw [ENNReal.tsum_toReal_eq (fun i => geometricHalfPMF.apply_ne_top (i + k))]
  simp only [geometricHalf_toReal]
  calc
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + k + 1)) =
        (1 / 2 : ℝ) ^ (k + 1) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro i
      rw [← pow_add]
      congr 1
      omega
    _ = (1 / 2 : ℝ) ^ k := by rw [tsum_geometric_two, pow_succ]; ring

private def chain2 : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private def chain3 : PlaneTree := PlaneTree.node [chain2]

private def star3 : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private theorem eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
      have hs : PlaneForest.size ts = 0 := by
        simpa [PlaneForest.size] using ht
      have hlen := PlaneForest.length_le_size ts
      rw [hs] at hlen
      have hts : ts = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hts]
      rfl

private theorem eq_chain2_of_size_two {t : PlaneTree} (ht : t.size = 2) : t = chain2 := by
  cases t with
  | node ts =>
      have hs : PlaneForest.size ts = 1 := by
        simp only [PlaneTree.size_node] at ht
        unfold PlaneForest.size
        omega
      have hlen := PlaneForest.length_le_size ts
      rw [hs] at hlen
      have hne : ts ≠ [] := by
        intro hnil
        rw [hnil] at hs
        simp [PlaneForest.size] at hs
      have hl : ts.length = 1 := by
        have hpos := List.length_pos_of_ne_nil hne
        omega
      obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
      have hu : u.size = 1 := by simpa [PlaneForest.size] using hs
      rw [eq_leaf_of_size_one hu]
      rfl

private theorem size_three_cases {t : PlaneTree} (ht : t.size = 3) :
    t = chain3 ∨ t = star3 := by
  cases t with
  | node ts =>
      have hs : PlaneForest.size ts = 2 := by
        simp only [PlaneTree.size_node] at ht
        unfold PlaneForest.size
        omega
      have hlen := PlaneForest.length_le_size ts
      rw [hs] at hlen
      have hne : ts ≠ [] := by
        intro hnil
        rw [hnil] at hs
        simp [PlaneForest.size] at hs
      have hl : ts.length = 1 ∨ ts.length = 2 := by
        have hpos := List.length_pos_of_ne_nil hne
        omega
      rcases hl with hl | hl
      · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hl
        have hu : u.size = 2 := by simpa [PlaneForest.size] using hs
        exact Or.inl (by rw [eq_chain2_of_size_two hu]; rfl)
      · obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hl
        have hu : u.size = 1 := by
          have hu0 := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          have hs' : u.size + v.size = 2 := by
            simpa [PlaneForest.size] using hs
          omega
        have hv : v.size = 1 := by
          have hu0 := PlaneTree.size_pos u
          have hv0 := PlaneTree.size_pos v
          have hs' : u.size + v.size = 2 := by
            simpa [PlaneForest.size] using hs
          omega
        exact Or.inr (by rw [eq_leaf_of_size_one hu, eq_leaf_of_size_one hv]; rfl)

private theorem forestWeight_eq_single {w : ℕ → ℝ≥0∞} {j n : ℕ} {ts : PlaneForest}
    (hlen : ts.length = j) (hsize : PlaneForest.size ts = n)
    (H : ∀ ss, ss.length = j → PlaneForest.size ss = n → ss = ts) :
    forestWeight w j n = (ts.map (PlaneTree.weight w)).prod := by
  unfold forestWeight
  rw [tsum_eq_single ts]
  · simp [hlen, hsize]
  · intro ss hss
    exact ite_eq_right fun hmem => hss (H ss hmem.1 hmem.2)

private theorem forestMaxDegreeWeight_eq_single {w : ℕ → ℝ≥0∞} {j n : ℕ}
    {A : Set ℕ} {ts : PlaneForest}
    (hlen : ts.length = j) (hsize : PlaneForest.size ts = n)
    (H : ∀ ss, ss.length = j → PlaneForest.size ss = n -> ss = ts) :
    forestMaxDegreeWeight w j n A =
      if forestMaxDegree ts ∈ A then (ts.map (PlaneTree.weight w)).prod else 0 := by
  classical
  unfold forestMaxDegreeWeight
  rw [tsum_eq_single ts]
  · by_cases hm : forestMaxDegree ts ∈ A <;> simp [hm, hlen, hsize]
  · intro ss hss
    apply Set.indicator_of_notMem
    intro hmem
    exact hss (H ss hmem.1 hmem.2.1)

private theorem geometricHalf_weight_ne_zero (t : PlaneTree) :
    PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) t ≠ 0 := by
  rw [PlaneTree.weight_ne_zero_iff]
  intro d hd
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
    geometricHalf_mass_ne_zero d

private theorem geometricHalf_weight_ne_top (t : PlaneTree) :
    PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) t ≠ ∞ := by
  unfold PlaneTree.weight
  induction t.degrees with
  | nil => simp
  | cons d ds ih =>
      simp only [List.map_cons, List.prod_cons]
      have hdtop : geometricHalfPMF.toMeasure {d} ≠ ∞ := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact geometricHalfPMF.apply_ne_top d
      exact ENNReal.mul_ne_top hdtop ih

private theorem geometricHalf_chain2_lower :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 2 (Set.Iic 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 2).toReal = 1 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 2 → ss = [chain2] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 2 := by simpa [PlaneForest.size] using hsize
    rw [eq_chain2_of_size_two ht]
  have hW := forestWeight_eq_single (w := w) (j := 1) (n := 2) (ts := [chain2])
    (by decide) (by simp [chain2, PlaneForest.size]) H
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 1) (n := 2)
    (A := Set.Iic 1) (by decide) (by simp [chain2, PlaneForest.size]) H
  change (forestMaxDegreeWeight w 1 2 (Set.Iic 1) / forestWeight w 1 2).toReal = 1
  rw [hW, hA]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    forestMaxDegree_singleton]
  have hm : PlaneTree.maxDegree chain2 ∈ Set.Iic (1 : ℕ) := by decide
  rw [ite_eq_left hm, ENNReal.div_self (geometricHalf_weight_ne_zero chain2)
    (geometricHalf_weight_ne_top chain2), ENNReal.toReal_one]

private theorem geometricHalf_chain2_upper :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 2 (Set.Ici 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 2).toReal = 1 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 2 → ss = [chain2] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 2 := by simpa [PlaneForest.size] using hsize
    rw [eq_chain2_of_size_two ht]
  have hW := forestWeight_eq_single (w := w) (j := 1) (n := 2) (ts := [chain2])
    (by decide) (by simp [chain2, PlaneForest.size]) H
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 1) (n := 2)
    (A := Set.Ici 1) (by decide) (by simp [chain2, PlaneForest.size]) H
  change (forestMaxDegreeWeight w 1 2 (Set.Ici 1) / forestWeight w 1 2).toReal = 1
  rw [hW, hA]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    forestMaxDegree_singleton]
  have hm : PlaneTree.maxDegree chain2 ∈ Set.Ici (1 : ℕ) := by decide
  rw [ite_eq_left hm, ENNReal.div_self (geometricHalf_weight_ne_zero chain2)
    (geometricHalf_weight_ne_top chain2), ENNReal.toReal_one]

private theorem geometricHalf_leaf_lower :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 1 (Set.Iic 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 1).toReal = 1 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 1 →
      ss = [PlaneTree.leaf] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 1 := by simpa [PlaneForest.size] using hsize
    rw [eq_leaf_of_size_one ht]
  have hW := forestWeight_eq_single (w := w) (j := 1) (n := 1) (ts := [PlaneTree.leaf])
    (by decide) (by simp [PlaneForest.size]) H
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 1) (n := 1)
    (ts := [PlaneTree.leaf]) (A := Set.Iic 1) (by decide)
    (by simp [PlaneForest.size]) H
  change (forestMaxDegreeWeight w 1 1 (Set.Iic 1) / forestWeight w 1 1).toReal = 1
  rw [hW, hA]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    forestMaxDegree_singleton]
  have hm : PlaneTree.maxDegree PlaneTree.leaf ∈ Set.Iic (1 : ℕ) := by decide
  rw [ite_eq_left hm, ENNReal.div_self (geometricHalf_weight_ne_zero PlaneTree.leaf)
    (geometricHalf_weight_ne_top PlaneTree.leaf), ENNReal.toReal_one]

private theorem geometricHalf_leaf_upper :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 1 (Set.Ici 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 1).toReal = 0 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 1 →
      ss = [PlaneTree.leaf] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 1 := by simpa [PlaneForest.size] using hsize
    rw [eq_leaf_of_size_one ht]
  have hW := forestWeight_eq_single (w := w) (j := 1) (n := 1) (ts := [PlaneTree.leaf])
    (by decide) (by simp [PlaneForest.size]) H
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 1) (n := 1)
    (ts := [PlaneTree.leaf]) (A := Set.Ici 1) (by decide)
    (by simp [PlaneForest.size]) H
  change (forestMaxDegreeWeight w 1 1 (Set.Ici 1) / forestWeight w 1 1).toReal = 0
  rw [hW, hA]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    forestMaxDegree_singleton]
  have hm : PlaneTree.maxDegree PlaneTree.leaf ∉ Set.Ici (1 : ℕ) := by decide
  simp only [hm, ↓reduceIte, ENNReal.zero_div, ENNReal.toReal_zero]

private theorem geometricHalf_twoLeaves_lower :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 2 (Set.Iic 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 2).toReal = 1 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  let ts₀ := [PlaneTree.leaf, PlaneTree.leaf]
  have H : ∀ ss : PlaneForest, ss.length = 2 → PlaneForest.size ss = 2 → ss = ts₀ := by
    intro ss hlen hsize
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hlen
    have hu : u.size = 1 := by
      have hu0 := PlaneTree.size_pos u
      have hv0 := PlaneTree.size_pos v
      simp [PlaneForest.size] at hsize
      omega
    have hv : v.size = 1 := by
      have hu0 := PlaneTree.size_pos u
      have hv0 := PlaneTree.size_pos v
      simp [PlaneForest.size] at hsize
      omega
    simp [ts₀, eq_leaf_of_size_one hu, eq_leaf_of_size_one hv]
  have hW := forestWeight_eq_single (w := w) (j := 2) (n := 2) (ts := ts₀)
    (by decide) (by simp [ts₀, PlaneForest.size]) H
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 2) (n := 2)
    (ts := ts₀) (A := Set.Iic 1) (by decide) (by simp [ts₀, PlaneForest.size]) H
  change (forestMaxDegreeWeight w 2 2 (Set.Iic 1) / forestWeight w 2 2).toReal = 1
  rw [hW, hA]
  have hleaf : PlaneTree.maxDegree PlaneTree.leaf = 0 := by
    simp [PlaneTree.maxDegree, PlaneTree.leaf, listMaxDegree]
  have hm : forestMaxDegree ts₀ ∈ Set.Iic (1 : ℕ) := by simp [ts₀, hleaf]
  simp only [hm, ↓reduceIte]
  have hW0 : (ts₀.map (PlaneTree.weight w)).prod ≠ 0 := by
    simp only [ts₀, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact mul_ne_zero (geometricHalf_weight_ne_zero PlaneTree.leaf)
      (geometricHalf_weight_ne_zero PlaneTree.leaf)
  have hWt : (ts₀.map (PlaneTree.weight w)).prod ≠ ∞ := by
    simp only [ts₀, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ENNReal.mul_ne_top (geometricHalf_weight_ne_top PlaneTree.leaf)
      (geometricHalf_weight_ne_top PlaneTree.leaf)
  rw [ENNReal.div_self hW0 hWt, ENNReal.toReal_one]

private theorem geometricHalf_twoLeaves_upper :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 2 (Set.Ici 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 2).toReal = 0 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  let ts₀ := [PlaneTree.leaf, PlaneTree.leaf]
  have H : ∀ ss : PlaneForest, ss.length = 2 → PlaneForest.size ss = 2 → ss = ts₀ := by
    intro ss hlen hsize
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hlen
    have hu : u.size = 1 := by
      have hu0 := PlaneTree.size_pos u
      have hv0 := PlaneTree.size_pos v
      simp [PlaneForest.size] at hsize
      omega
    have hv : v.size = 1 := by
      have hu0 := PlaneTree.size_pos u
      have hv0 := PlaneTree.size_pos v
      simp [PlaneForest.size] at hsize
      omega
    simp [ts₀, eq_leaf_of_size_one hu, eq_leaf_of_size_one hv]
  have hA := forestMaxDegreeWeight_eq_single (w := w) (j := 2) (n := 2)
    (ts := ts₀) (A := Set.Ici 1) (by decide) (by simp [ts₀, PlaneForest.size]) H
  change (forestMaxDegreeWeight w 2 2 (Set.Ici 1) / forestWeight w 2 2).toReal = 0
  rw [hA]
  have hleaf : PlaneTree.maxDegree PlaneTree.leaf = 0 := by
    simp [PlaneTree.maxDegree, PlaneTree.leaf, listMaxDegree]
  have hm : forestMaxDegree ts₀ ∉ Set.Ici (1 : ℕ) := by simp [ts₀, hleaf]
  rw [ite_eq_right hm, ENNReal.zero_div, ENNReal.toReal_zero]

private theorem geometricHalf_small_zero_lower :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 1 (Set.Iic 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 1).toReal = 0 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have hW : forestWeight w 2 1 = 0 := forestWeight_eq_zero_of_lt w (by decide)
  have hA : forestMaxDegreeWeight w 2 1 (Set.Iic 1) = 0 :=
    le_zero_iff.mp ((forestMaxDegreeWeight_le w 2 1 (Set.Iic 1)).trans_eq hW)
  rw [hA, hW]
  simp

private theorem geometricHalf_small_zero_upper :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 1 (Set.Ici 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 2 1).toReal = 0 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have hW : forestWeight w 2 1 = 0 := forestWeight_eq_zero_of_lt w (by decide)
  have hA : forestMaxDegreeWeight w 2 1 (Set.Ici 1) = 0 :=
    le_zero_iff.mp ((forestMaxDegreeWeight_le w 2 1 (Set.Ici 1)).trans_eq hW)
  rw [hA, hW]
  simp

private theorem chain3_ne_star3 : chain3 ≠ star3 := by
  intro h
  have hc := congrArg PlaneTree.children h
  simp only [chain3, star3, chain2, PlaneTree.children_node] at hc
  have hc' := congrArg List.length hc
  simp at hc'

private theorem chain3_weight_eq_star3 :
    PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) chain3 =
      PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) star3 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have hμ : w 1 * (w 1 * w 0) = w 2 * (w 0 * w 0) := by
    simp only [w, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      geometricHalf_apply]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  change PlaneTree.weight w chain3 = PlaneTree.weight w star3
  simp only [chain3, star3, chain2, PlaneTree.weight_node, PlaneTree.weight_leaf,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.length_cons, List.length_nil]
  rw [hμ]

private theorem forestWeight_geometricHalf_size_three :
    forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3 =
      PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) chain3 +
        PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) star3 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  change forestWeight w 1 3 = PlaneTree.weight w chain3 + PlaneTree.weight w star3
  rw [forestWeight_one]
  rw [tsum_eq_sum (s := {chain3, star3}) (f := fun t : PlaneTree =>
    if t.size = 3 then PlaneTree.weight w t else 0)]
  · have hc : chain3.size = 3 := by decide
    have hs : star3.size = 3 := by decide
    simp [chain3_ne_star3, hc, hs]
  · intro t ht
    apply ite_eq_right
    intro h3
    rcases size_three_cases h3 with rfl | rfl
    · exact ht (by simp)
    · exact ht (by simp)

private theorem forestMaxDegreeWeight_geometricHalf_size_three (A : Set ℕ) :
    forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3 A =
      (if PlaneTree.maxDegree chain3 ∈ A then
        PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) chain3 else 0) +
      (if PlaneTree.maxDegree star3 ∈ A then
        PlaneTree.weight (fun d => geometricHalfPMF.toMeasure {d}) star3 else 0) := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  change forestMaxDegreeWeight w 1 3 A =
    (if PlaneTree.maxDegree chain3 ∈ A then PlaneTree.weight w chain3 else 0) +
      (if PlaneTree.maxDegree star3 ∈ A then PlaneTree.weight w star3 else 0)
  unfold forestMaxDegreeWeight
  rw [tsum_eq_sum (s := {[chain3], [star3]}) (f := fun ts : PlaneForest =>
    Set.indicator {ss : PlaneForest | ss.length = 1 ∧ PlaneForest.size ss = 3 ∧
      forestMaxDegree ss ∈ A} (fun ss => (ss.map (PlaneTree.weight w)).prod) ts)]
  · have hc : chain3.size = 3 := by decide
    have hs : star3.size = 3 := by decide
    have hi (t : PlaneTree) (ht : t.size = 3) :
        {ss : PlaneForest | ss.length = 1 ∧ PlaneForest.size ss = 3 ∧
            forestMaxDegree ss ∈ A}.indicator
          (fun ss => (ss.map (PlaneTree.weight w)).prod) [t] =
        if PlaneTree.maxDegree t ∈ A then PlaneTree.weight w t else 0 := by
      by_cases hm : PlaneTree.maxDegree t ∈ A
      · rw [Set.indicator_of_mem]
        · simp [hm]
        · refine ⟨rfl, ?_, by simpa using hm⟩
          simpa [PlaneForest.size] using ht
      · rw [Set.indicator_of_notMem]
        · simp [hm]
        · rintro ⟨-, -, htm⟩
          exact hm (by simpa using htm)
    simp [chain3_ne_star3, hi _ hc, hi _ hs]
  · intro ts ht
    apply Set.indicator_of_notMem
    rintro ⟨hlen, hsize, -⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht3 : t.size = 3 := by simpa [PlaneForest.size] using hsize
    rcases size_three_cases ht3 with rfl | rfl
    · exact ht (by simp)
    · exact ht (by simp)

private theorem geometricHalf_size_three_lower :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3 (Set.Iic 1) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3).toReal = 1 / 2 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have hchain : PlaneTree.maxDegree chain3 ∈ Set.Iic (1 : ℕ) := by decide
  have hstar : PlaneTree.maxDegree star3 ∉ Set.Iic (1 : ℕ) := by decide
  rw [forestWeight_geometricHalf_size_three,
    forestMaxDegreeWeight_geometricHalf_size_three]
  rw [ite_eq_left hchain, ite_eq_right hstar, add_zero, ← chain3_weight_eq_star3]
  rw [ENNReal.toReal_div,
    ENNReal.toReal_add (geometricHalf_weight_ne_top chain3) (geometricHalf_weight_ne_top chain3)]
  have hq : 0 < (PlaneTree.weight w chain3).toReal :=
    ENNReal.toReal_pos (geometricHalf_weight_ne_zero chain3)
      (geometricHalf_weight_ne_top chain3)
  apply (div_eq_iff (by positivity :
    (PlaneTree.weight w chain3).toReal + (PlaneTree.weight w chain3).toReal ≠ 0)).2
  ring

private theorem geometricHalf_size_three_upper :
    (forestMaxDegreeWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3 (Set.Ici 2) /
      forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 3).toReal = 1 / 2 := by
  let w := fun d => geometricHalfPMF.toMeasure {d}
  have hchain : PlaneTree.maxDegree chain3 ∉ Set.Ici (2 : ℕ) := by decide
  have hstar : PlaneTree.maxDegree star3 ∈ Set.Ici (2 : ℕ) := by decide
  rw [forestWeight_geometricHalf_size_three,
    forestMaxDegreeWeight_geometricHalf_size_three]
  rw [ite_eq_right hchain, ite_eq_left hstar, zero_add, chain3_weight_eq_star3]
  rw [ENNReal.toReal_div,
    ENNReal.toReal_add (geometricHalf_weight_ne_top star3) (geometricHalf_weight_ne_top star3)]
  have hq : 0 < (PlaneTree.weight w star3).toReal :=
    ENNReal.toReal_pos (geometricHalf_weight_ne_zero star3)
      (geometricHalf_weight_ne_top star3)
  apply (div_eq_iff (by positivity :
    (PlaneTree.weight w star3).toReal + (PlaneTree.weight w star3).toReal ≠ 0)).2
  ring

private theorem one_le_sqrt_two : 1 ≤ Real.sqrt (2 : ℝ) := by
  rw [Real.one_le_sqrt]
  norm_num

private theorem forest_literals_size_two :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ / 2) ∧ 1 ≤ C₁ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_forestMaxDegree_tail_bounds
    geometricHalf_stableDomain geometricHalf_latticeSpan (M := 1) (by norm_num)
  have hfrontier : ((1 : ℕ) : ℝ) ≤ (1 : ℝ) * Real.sqrt (2 : ℕ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using one_le_sqrt_two
  have hlo := (hb 2 1 1 (by decide) (by decide) (by decide) hfrontier).1
  have hup := (hb 2 1 1 (by decide) (by decide) (by decide) hfrontier).2
  rw [geometricHalf_chain2_lower] at hlo
  rw [geometricHalf_chain2_upper] at hup
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · norm_num [geometricHalf_upperTail] at hlo
    convert hlo using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · norm_num [geometricHalf_upperTail] at hup
    convert hup using 1
    ring_nf

private theorem forest_literals_two_components :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ / 2) ∧ 1 ≤ C₁ ∧
      1 ≤ C₁ * Real.exp (-C₂ / 2) ∧ 0 ≤ C₁ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_forestMaxDegree_tail_bounds
    geometricHalf_stableDomain geometricHalf_latticeSpan (M := 2) (by norm_num)
  have hfrontier₁ : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.sqrt (2 : ℕ) := by
    norm_num only [Nat.cast_one, Nat.cast_ofNat]
    nlinarith [one_le_sqrt_two]
  have hfrontier₂ : ((2 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.sqrt (2 : ℕ) := by
    norm_num only [Nat.cast_ofNat]
    nlinarith [one_le_sqrt_two]
  have hb₁ := hb 2 1 1 (by decide) (by decide) (by decide) hfrontier₁
  have hb₂ := hb 2 1 2 (by decide) (by decide) (by decide) hfrontier₂
  rw [geometricHalf_chain2_lower, geometricHalf_chain2_upper] at hb₁
  rw [geometricHalf_twoLeaves_lower, geometricHalf_twoLeaves_upper] at hb₂
  norm_num [geometricHalf_upperTail] at hb₂
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_, ?_, ?_⟩
  · norm_num [geometricHalf_upperTail] at hb₁
    convert hb₁.1 using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · norm_num [geometricHalf_upperTail] at hb₁
    convert hb₁.2 using 1
    ring_nf
  · convert hb₂.1 using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · exact hb₂.2

private theorem forest_literals_small_sizes :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ / 4) ∧ 0 ≤ C₁ / 2 ∧
      0 ≤ C₁ * Real.exp (-C₂ / 4) ∧ 0 ≤ C₁ / 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_forestMaxDegree_tail_bounds
    geometricHalf_stableDomain geometricHalf_latticeSpan (M := 2) (by norm_num)
  have hfrontier₁ : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.sqrt (1 : ℕ) := by norm_num
  have hfrontier₂ : ((2 : ℕ) : ℝ) ≤ (2 : ℝ) * Real.sqrt (1 : ℕ) := by norm_num
  have hb₁ := hb 1 1 1 (by decide) (by decide) (by decide) hfrontier₁
  have hb₂ := hb 1 1 2 (by decide) (by decide) (by decide) hfrontier₂
  rw [geometricHalf_leaf_lower, geometricHalf_leaf_upper] at hb₁
  rw [geometricHalf_small_zero_lower, geometricHalf_small_zero_upper] at hb₂
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_, ?_, ?_⟩
  · norm_num [geometricHalf_upperTail] at hb₁
    convert hb₁.1 using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · simpa only [geometricHalf_upperTail, Nat.cast_one, pow_one, mul_one, div_eq_mul_inv, one_mul]
      using hb₁.2
  · norm_num [geometricHalf_upperTail] at hb₂
    convert hb₂.1 using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · simpa only [geometricHalf_upperTail, Nat.cast_one, pow_one, mul_one, div_eq_mul_inv, one_mul]
      using hb₂.2

private theorem forest_literals_size_three :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 / 2 ≤ C₁ * Real.exp (-C₂ * 3 * (1 / 4)) ∧
      1 / 2 ≤ C₁ * 3 * (1 / 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_forestMaxDegree_tail_bounds
    geometricHalf_stableDomain geometricHalf_latticeSpan (M := 1) (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt (3 : ℝ) := by
    rw [Real.one_le_sqrt]
    norm_num
  have hfrontier : ((1 : ℕ) : ℝ) ≤ (1 : ℝ) * Real.sqrt (3 : ℕ) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat, one_mul] using hsqrt
  have hlo := (hb 3 1 1 (by decide) (by decide) (by decide) hfrontier).1
  have hup := (hb 3 2 1 (by decide) (by decide) (by decide) hfrontier).2
  rw [geometricHalf_size_three_lower] at hlo
  rw [geometricHalf_size_three_upper] at hup
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_⟩
  · norm_num [geometricHalf_upperTail] at hlo
    convert hlo using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · norm_num [geometricHalf_upperTail] at hup
    exact hup

private theorem tree_chain2_lower_value :
    ((bienaymeLaw geometricHalfPMF.toMeasure)[|sizeEvent 2]).real
      (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Iic 1}) = 1 := by
  rw [measureReal_def, ← cond_forestMaxDegree_event_one]
  exact geometricHalf_chain2_lower

private theorem tree_chain2_upper_value :
    ((bienaymeLaw geometricHalfPMF.toMeasure)[|sizeEvent 2]).real
      (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Ici 1}) = 1 := by
  rw [measureReal_def, ← cond_forestMaxDegree_event_one]
  exact geometricHalf_chain2_upper

private theorem tree_size_three_lower_value :
    ((bienaymeLaw geometricHalfPMF.toMeasure)[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Iic 1}) = 1 / 2 := by
  rw [measureReal_def, ← cond_forestMaxDegree_event_one]
  exact geometricHalf_size_three_lower

private theorem tree_size_three_upper_value :
    ((bienaymeLaw geometricHalfPMF.toMeasure)[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Ici 2}) = 1 / 2 := by
  rw [measureReal_def, ← cond_forestMaxDegree_event_one]
  exact geometricHalf_size_three_upper

private theorem tree_literals :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      1 ≤ C₁ * Real.exp (-C₂ / 2) ∧ 1 ≤ C₁ ∧
      1 / 2 ≤ C₁ * Real.exp (-C₂ * 3 * (1 / 4)) ∧
      1 / 2 ≤ C₁ * 3 * (1 / 4) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_treeMaxDegree_tail_bounds
    geometricHalf_stableDomain geometricHalf_latticeSpan
  have hlo₂ := (hb 2 1 (by decide) (by decide)).1
  have hup₂ := (hb 2 1 (by decide) (by decide)).2
  have hlo₃ := (hb 3 1 (by decide) (by decide)).1
  have hup₃ := (hb 3 2 (by decide) (by decide)).2
  rw [tree_chain2_lower_value] at hlo₂
  rw [tree_chain2_upper_value] at hup₂
  rw [tree_size_three_lower_value] at hlo₃
  rw [tree_size_three_upper_value] at hup₃
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, ?_, ?_, ?_⟩
  · norm_num [geometricHalf_upperTail] at hlo₂
    convert hlo₂ using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · norm_num [geometricHalf_upperTail] at hup₂
    convert hup₂ using 1
    ring_nf
  · norm_num [geometricHalf_upperTail] at hlo₃
    convert hlo₃ using 1
    apply congrArg (fun x : ℝ => C₁ * Real.exp x)
    ring
  · norm_num [geometricHalf_upperTail] at hup₃
    exact hup₃

end BGWTest.ForestDegreeTailsNarrow
