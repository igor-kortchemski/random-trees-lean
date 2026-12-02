/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.ForestSize
import BGW.LocallyFinite.RootModified
import BGW.Spine.RootModifiedSize

/-! Narrow consumer for finite-forest, root-modified, and largest-child size laws. -/

@[expose] public section

noncomputable section

namespace BGWTest.RootModifiedNarrow

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.StableTrees BGW.StableTrees.Attraction
open scoped BGW.LocallyFinite ENNReal BigOperators Topology

open BGW.LocallyFinite

private noncomputable def zeroTwoPMF : PMF ℕ :=
  PMF.ofFinset (fun n => if n = 0 ∨ n = 2 then (1 / 2 : ℝ≥0∞) else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two) (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2])

private theorem zeroTwoPMF_apply (k : ℕ) :
    zeroTwoPMF k = if k = 0 ∨ k = 2 then 1 / 2 else 0 := by
  simp [zeroTwoPMF]

private theorem zeroTwoPMF_measure (k : ℕ) :
    zeroTwoPMF.toMeasure {k} = if k = 0 ∨ k = 2 then 1 / 2 else 0 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), zeroTwoPMF_apply]

private theorem zeroTwoPMF_critical : IsCritical zeroTwoPMF := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hb2 : b ≠ 2 := by rintro rfl; simp at hb
    simp [zeroTwoPMF_apply, hb0, hb2])]
  norm_num [zeroTwoPMF_apply]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem zeroTwoPMF_mean : offspringMean zeroTwoPMF.toMeasure = 1 :=
  offspringMean_toMeasure zeroTwoPMF |>.trans zeroTwoPMF_critical

private noncomputable def normalizedPMF (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : HasSum f 1) : PMF ℕ :=
  PMF.normalize (fun n => ENNReal.ofReal (f n))
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable, hf.tsum_eq]; norm_num)
    (by rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable, hf.tsum_eq]; norm_num)

private theorem normalizedPMF_apply (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf : HasSum f 1) (k : ℕ) : normalizedPMF f hf0 hf k = ENNReal.ofReal (f k) := by
  rw [normalizedPMF, PMF.normalize_apply,
    ← ENNReal.ofReal_tsum_of_nonneg hf0 hf.summable, hf.tsum_eq]
  norm_num

private def geometricHalfWeight (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

private theorem geometricHalfWeight_nonneg (k : ℕ) : 0 ≤ geometricHalfWeight k := by
  unfold geometricHalfWeight
  positivity

private theorem geometricHalfWeight_hasSum : HasSum geometricHalfWeight 1 := by
  have hs := (hasSum_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  convert hs using 1
  · ext k
    simp only [geometricHalfWeight, pow_succ]
  · norm_num

private noncomputable def geometricHalfPMF : PMF ℕ :=
  normalizedPMF geometricHalfWeight geometricHalfWeight_nonneg geometricHalfWeight_hasSum

private theorem geometricHalfPMF_apply (k : ℕ) :
    geometricHalfPMF k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
  normalizedPMF_apply geometricHalfWeight geometricHalfWeight_nonneg geometricHalfWeight_hasSum k

private theorem geometricHalf_measure (k : ℕ) :
    geometricHalfPMF.toMeasure {k} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), geometricHalfPMF_apply]

private theorem geometricHalf_toReal (k : ℕ) :
    (geometricHalfPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geometricHalfPMF_apply]
  exact ENNReal.toReal_ofReal (by positivity)

private theorem geometricHalf_measure_zpow (k : ℕ) :
    geometricHalfPMF.toMeasure {k} = 2 ^ (-(k + 1) : ℤ) := by
  calc
    _ = ENNReal.ofReal ((2 : ℝ) ^ (k + 1))⁻¹ := by
      rw [geometricHalf_measure]
      congr 1
      rw [div_pow, one_pow, one_div]
    _ = _ := by
      rw [show (-(k + 1) : ℤ) = Int.negSucc k by omega, zpow_negSucc,
        ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

private theorem geometricHalfPMF_zpow (k : ℕ) :
    geometricHalfPMF k = 2 ^ (-(k + 1) : ℤ) := by
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    geometricHalf_measure_zpow]

private theorem geometricHalf_measure_inv_pow (k : ℕ) :
    geometricHalfPMF.toMeasure {k} = 1 / (2 : ℝ≥0∞) ^ (k + 1) := by
  rw [geometricHalf_measure_zpow]
  change (2 : ℝ≥0∞) ^ (Int.negSucc k) = _
  rw [zpow_negSucc, one_div]

private theorem geometricHalfPMF_inv_pow (k : ℕ) :
    geometricHalfPMF k = 1 / (2 : ℝ≥0∞) ^ (k + 1) := by
  rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    geometricHalf_measure_inv_pow]

private theorem geometricHalf_firstMoment :
    HasSum (fun k : ℕ => (k : ℝ) * (geometricHalfPMF k).toReal) 1 := by
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  convert hs using 1
  · ext k
    rw [geometricHalf_toReal, pow_succ]
    ring
  · norm_num

private theorem geometricHalf_secondMoment :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * (geometricHalfPMF k).toReal) 3 := by
  have hs := (hasSum_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2)
  convert hs using 1
  · ext k
    rw [geometricHalf_toReal, pow_succ]
    ring
  · norm_num [Finset.sum_range_succ, show Nat.stirlingSecond 2 0 = 0 by decide,
      show Nat.stirlingSecond 2 1 = 1 by decide, show Nat.stirlingSecond 2 2 = 1 by decide]

private theorem integrable_pmf_of_summable' {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] (μ : PMF α) (f : α → ℝ)
    (h : Summable (fun k => (μ k).toReal * ‖f k‖)) : Integrable f μ.toMeasure := by
  have hi := integrable_sum_dirac (x := fun k : α => k) (c := fun k => μ k)
    (fun k => PMF.apply_ne_top μ k) h
  rw [← Measure.sum_smul_dirac μ.toMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact hi

private theorem geometricHalf_critical : IsCritical geometricHalfPMF := by
  rw [IsCritical, ← ENNReal.ofReal_one, ← geometricHalf_firstMoment.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) geometricHalf_firstMoment.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (geometricHalfPMF.apply_ne_top k)]

private theorem geometricHalf_nondegenerate : geometricHalfPMF 1 ≠ 1 := by
  rw [geometricHalfPMF_apply]
  norm_num

private theorem geometricHalf_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 geometricHalfPMF.toMeasure := by
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
  apply integrable_pmf_of_summable'
  have hnorm (j : ℕ) : ‖(j : ℝ) ^ 2‖ = (j : ℝ) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (j : ℝ))]
  simpa only [hnorm, mul_comm] using geometricHalf_secondMoment.summable

private theorem geometricHalf_mass_ne_zero (k : ℕ) : geometricHalfPMF k ≠ 0 := by
  rw [geometricHalfPMF_apply]
  positivity

private theorem geometricHalf_latticeSpan : Scalar.latticeSpan geometricHalfPMF = 1 := by
  have hd := Scalar.latticeSpan_dvd geometricHalfPMF
    (geometricHalf_mass_ne_zero 0) (geometricHalf_mass_ne_zero 1)
  have hd1 : (Scalar.latticeSpan geometricHalfPMF : ℤ) ∣ 1 := by simpa using hd
  exact Nat.eq_one_of_dvd_one (by exact_mod_cast hd1)

private def stableB (n : ℕ) : ℝ :=
  (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw geometricHalfPMF) / Real.sqrt 2) *
    Real.sqrt n

private theorem geometricHalf_stableDomain : StableDomain geometricHalfPMF 2 stableB :=
  Scalar.stableDomain_of_finiteVariance geometricHalf_critical geometricHalf_nondegenerate
    geometricHalf_finiteVariance

private theorem geometricHalf_aperiodic : Aperiodic geometricHalfPMF :=
  (aperiodic_iff_latticeSpan_eq_one geometricHalf_critical geometricHalf_nondegenerate).2
    geometricHalf_latticeSpan

private theorem zeroTwo_hm0 : offspringMean zeroTwoPMF.toMeasure ≠ 0 := by
  simp [zeroTwoPMF_mean]

private theorem zeroTwo_hmfin : offspringMean zeroTwoPMF.toMeasure ≠ ⊤ := by
  simp [zeroTwoPMF_mean]

private def unaryRoot : Measure ℕ := Measure.dirac 1

private def leafLaw : Measure ℕ := Measure.dirac 0

private instance : IsProbabilityMeasure unaryRoot := by
  change IsProbabilityMeasure (Measure.dirac 1)
  infer_instance

private instance : IsProbabilityMeasure leafLaw := by
  change IsProbabilityMeasure (Measure.dirac 0)
  infer_instance

private theorem unaryRoot_mean : offspringMean unaryRoot = 1 := by
  simp [unaryRoot, offspringMean]

private theorem unaryRoot_hm0 : offspringMean unaryRoot ≠ 0 := by
  simp [unaryRoot_mean]

private theorem unaryRoot_hmfin : offspringMean unaryRoot ≠ ⊤ := by
  simp [unaryRoot_mean]

private theorem unaryRoot_atom_one : unaryRoot {1} = 1 := by
  simp [unaryRoot]

private def chain2 : PlaneTree := PlaneTree.node [PlaneTree.leaf]

private def star3 : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private theorem eq_leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    have hs : PlaneForest.size ts = 0 := by simpa [PlaneForest.size] using ht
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
    have hts0 : ts ≠ [] := by
      intro h
      subst ts
      simp [PlaneForest.size] at hs
    have hlenle : ts.length ≤ 1 := by
      rw [← hs]
      exact PlaneForest.length_le_size ts
    have hlenpos : 0 < ts.length := List.length_pos_of_ne_nil hts0
    have hlen : ts.length = 1 := by omega
    obtain ⟨u, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hu : u.size = 1 := by simpa [PlaneForest.size] using hs
    rw [eq_leaf_of_size_one hu]
    rfl

private theorem forestWeight_eq_single {w : ℕ → ℝ≥0∞} {j n : ℕ} {ts : PlaneForest}
    (hlen : ts.length = j) (hsize : PlaneForest.size ts = n)
    (H : ∀ ss, ss.length = j → PlaneForest.size ss = n → ss = ts) :
    forestWeight w j n = (ts.map (PlaneTree.weight w)).prod := by
  unfold forestWeight
  rw [tsum_eq_single ts]
  · simp [hlen, hsize]
  · intro ss hss
    exact ite_eq_right fun hmem => hss (H ss hmem.1 hmem.2)

private theorem forestWeight_one_one (w : ℕ → ℝ≥0∞) : forestWeight w 1 1 = w 0 := by
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 1 →
      ss = [PlaneTree.leaf] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 1 := by simpa [PlaneForest.size] using hsize
    rw [eq_leaf_of_size_one ht]
  rw [forestWeight_eq_single (ts := [PlaneTree.leaf]) (by decide)
    (by simp [PlaneForest.size]) H]
  simp

private theorem forestWeight_two_two (w : ℕ → ℝ≥0∞) :
    forestWeight w 2 2 = w 0 * w 0 := by
  have H : ∀ ss : PlaneForest, ss.length = 2 → PlaneForest.size ss = 2 →
      ss = [PlaneTree.leaf, PlaneTree.leaf] := by
    intro ss hlen hsize
    obtain ⟨u, v, rfl⟩ := List.length_eq_two.mp hlen
    have hsum : u.size + v.size = 2 := by simpa [PlaneForest.size] using hsize
    have hupos : 0 < u.size := PlaneTree.size_pos u
    have hvpos : 0 < v.size := PlaneTree.size_pos v
    have hu : u.size = 1 := by
      generalize u.size = a at hsum hupos ⊢
      generalize v.size = b at hsum hvpos
      omega
    have hv : v.size = 1 := by have := u.size_pos; omega
    rw [eq_leaf_of_size_one hu, eq_leaf_of_size_one hv]
  rw [forestWeight_eq_single (ts := [PlaneTree.leaf, PlaneTree.leaf]) (by decide)
    (by simp [PlaneForest.size]) H]
  simp [mul_comm]

private theorem geometric_forest_one_two :
    forestWeight (fun d => geometricHalfPMF.toMeasure {d}) 1 2 = 1 / 8 := by
  have H : ∀ ss : PlaneForest, ss.length = 1 → PlaneForest.size ss = 2 → ss = [chain2] := by
    intro ss hlen hsize
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 2 := by simpa [PlaneForest.size] using hsize
    rw [eq_chain2_of_size_two ht]
  rw [forestWeight_eq_single (ts := [chain2]) (by decide)
    (by simp [chain2, PlaneForest.size, PlaneTree.size_node]) H]
  simp [chain2, PlaneTree.weight_node, geometricHalf_measure_inv_pow]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

-- Equal laws: modified atoms and rectangles, then comparison with ordinary equations.
example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    rootModifiedLaw μ μ = bienaymeLaw μ := rootModifiedLaw_eq_bienaymeLaw μ

example (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (t : PlaneTree) :
    rootModifiedLaw μ₀ μ {t.toLocallyFinite} =
      μ₀ {t.rootDegree} * (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod :=
  rootModifiedLaw_toLocallyFinite μ₀ μ t

example (μ₀ μ : Measure ℕ) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ]
    (k : ℕ) (E : Fin k → Set Tree) (hE : ∀ i, MeasurableSet (E i)) :
    rootModifiedLaw μ₀ μ (childrenEvent k E) =
      μ₀ {k} * ∏ i, bienaymeLaw μ (E i) := rootModifiedLaw_childrenEvent μ₀ μ k E hE

example : IsProbabilityMeasure
    (rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure) := inferInstance

example : IsProbabilityMeasure
    (rootModifiedFieldLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure) := inferInstance

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : PlaneTree) :
    rootModifiedLaw μ μ {t.toLocallyFinite} = bienaymeLaw μ {t.toLocallyFinite} := by
  rw [rootModifiedLaw_toLocallyFinite, bienaymeLaw_toLocallyFinite]
  cases t with
  | node ts => simp [PlaneTree.weight_node]

example (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) (E : Fin k → Set Tree)
    (hE : ∀ i, MeasurableSet (E i)) :
    rootModifiedLaw μ μ (childrenEvent k E) = bienaymeLaw μ (childrenEvent k E) := by
  rw [rootModifiedLaw_childrenEvent μ μ k E hE, bienaymeLaw_childrenEvent μ k E hE]

example (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    forestLaw μ 0 (forestSizeEvent 0 0) = 1 ∧ forestLaw μ 0 (forestSizeEvent 0 1) = 0 := by
  rw [forestLaw_forestSizeEvent, forestLaw_forestSizeEvent,
    Scalar.forestWeight_zero_left, Scalar.forestWeight_zero_left]
  simp

example : largestRootSubtreeSize PlaneTree.leaf = 0 ∧
    largestRootSubtreeSize (PlaneTree.node [chain2, PlaneTree.leaf]) = 2 := by
  rw [largestRootSubtreeSize_leaf, largestRootSubtreeSize_node]
  decide

example : 3 - 1 - largestRootSubtreeSize (PlaneTree.node [chain2]) = 0 := by
  rw [largestRootSubtreeSize_node]
  decide

example (q m : ℕ) (hm : m ≠ 0) :
    rootModifiedLaw unaryRoot geometricHalfPMF.toMeasure
      (rootDegreeLargestSubtreeComplementEvent (q + 1) 1 m) = 0 := by
  rw [rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent]
  have he : forestLargestSubtreeComplementEvent 1 q m = ∅ := by
    ext F
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨ts, hsum, rfl⟩, ss, hss, hmax⟩
    have hts : ts = ss := by
      funext i
      exact PlaneTree.toLocallyFinite_injective (congrFun hss i)
    subst hts
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
    simp [List.ofFn_succ, hsum] at hmax
    omega
  rw [he, measure_empty, mul_zero]

example : rootModifiedLaw unaryRoot leafLaw {chain2.toLocallyFinite} = 1 ∧
    bienaymeLaw leafLaw {chain2.toLocallyFinite} = 0 := by
  constructor
  · simpa [chain2, unaryRoot, leafLaw, PlaneTree.weight_node] using
      rootModifiedLaw_toLocallyFinite unaryRoot leafLaw chain2
  · simpa [chain2, leafLaw, PlaneTree.weight_node] using
      bienaymeLaw_toLocallyFinite leafLaw chain2

example : rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure (sizeEvent 0) = 0 :=
  rootModifiedLaw_sizeEvent_zero _ _

example : rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure
    (sizeEvent 1) = 1 / 2 := by
  rw [rootModifiedLaw_sizeEvent_succ _ _ 0,
    tsum_eq_sum (s := {0, 2}) (fun b hb => by
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      have hb2 : b ≠ 2 := by rintro rfl; simp at hb
      simp [zeroTwoPMF_measure, hb0, hb2])]
  norm_num [zeroTwoPMF_measure, Scalar.forestWeight_zero_left, forestWeight_eq_zero_of_lt]

private theorem geometric_Z2 :
    rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure (sizeEvent 2) = 0 := by
  rw [rootModifiedLaw_sizeEvent_succ _ _ 1,
    tsum_eq_sum (s := {0, 2}) (fun b hb => by
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      have hb2 : b ≠ 2 := by rintro rfl; simp at hb
      simp [zeroTwoPMF_measure, hb0, hb2])]
  norm_num [zeroTwoPMF_measure, Scalar.forestWeight_zero_left,
    forestWeight_eq_zero_of_lt]

private theorem geometric_Z3 :
    rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure (sizeEvent 3) = 1 / 8 := by
  rw [rootModifiedLaw_sizeEvent_succ _ _ 2,
    tsum_eq_sum (s := {0, 2}) (fun b hb => by
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      have hb2 : b ≠ 2 := by rintro rfl; simp at hb
      simp [zeroTwoPMF_measure, hb0, hb2])]
  norm_num [zeroTwoPMF_measure, Scalar.forestWeight_zero_left, forestWeight_two_two,
    geometricHalf_measure_inv_pow]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num),
    ← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

example : rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure 2 = 0 :=
  rootModifiedCondSize_eq_zero _ _ geometric_Z2

example : rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure 3
    {star3.toLocallyFinite} = 1 := by
  rw [rootModifiedCondSize_toLocallyFinite, ite_eq_left (by decide), geometric_Z3]
  norm_num [star3, zeroTwoPMF_measure, geometricHalf_measure_inv_pow,
    PlaneTree.weight_node]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num),
    ← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num
  exact ENNReal.div_self (a := (8 : ℝ≥0∞)⁻¹) (by simp) (by simp)

-- Every asymptotic interface uses the finite-variance geometric stable domain.
example : Tendsto
    (fun n : ℕ => (n : ℝ) * stableB n *
      (rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure (sizeEvent n)).toReal)
    atTop (𝓝 ((offspringMean zeroTwoPMF.toMeasure).toReal * Scalar.stableDensity 2 0)) :=
  tendsto_rootModified_sizeNorm geometricHalfPMF geometricHalf_stableDomain
    geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin

example : ∀ᶠ n : ℕ in atTop,
    rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure (sizeEvent n) ≠ 0 :=
  rootModifiedLaw_sizeEvent_ne_zero_eventually geometricHalfPMF geometricHalf_stableDomain
    geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin

example (L : ℕ) : Tendsto
    (fun n : ℕ => rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure n
      {T | degree T = L}) atTop
    (𝓝 (Spine.sizeBiased zeroTwoPMF.toMeasure zeroTwo_hm0 zeroTwo_hmfin L)) :=
  tendsto_rootModified_rootDegree geometricHalfPMF geometricHalf_stableDomain
    geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin L

example : Tendsto
    (fun n : ℕ => rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure n
      {T | degree T = 2}) atTop (𝓝 1) := by
  have h := tendsto_rootModified_rootDegree geometricHalfPMF geometricHalf_stableDomain
    geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin 2
  convert h using 2
  rw [Spine.sizeBiased_apply, zeroTwoPMF_mean, zeroTwoPMF_measure]
  norm_num
  exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm

example (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ L : ℕ,
    |(rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure n
      {T | degree T = L}).toReal -
      (Spine.sizeBiased zeroTwoPMF.toMeasure zeroTwo_hm0 zeroTwo_hmfin L).toReal| ≤ ε :=
  tendsto_rootModified_rootDegree_uniform geometricHalfPMF geometricHalf_stableDomain
    geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin ε hε

example : Tendsto
    (fun q : ℕ => (forestLaw geometricHalfPMF.toMeasure 1)[|forestSizeEvent 1 q]
      (forestLargestSubtreeComplementEvent 1 q 0)) atTop (𝓝 1) := by
  have h := tendsto_condForest_largestSubtreeComplement geometricHalfPMF
    geometricHalf_stableDomain geometricHalf_aperiodic (L := 1) (by omega) 0
  simpa [Scalar.forestWeight_zero_left] using h

example : Tendsto
    (fun n : ℕ => rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure n
      (rootDegreeLargestSubtreeComplementEvent n 2 1)) atTop (𝓝 (1 / 2 : ℝ≥0∞)) := by
  have h := tendsto_rootModified_largestSubtreeComplement geometricHalfPMF
    geometricHalf_stableDomain geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin
    (L := 2) (by omega) 1
  convert h using 1
  norm_num [zeroTwoPMF_mean, zeroTwoPMF_measure, forestWeight_one_one,
    geometricHalfPMF_inv_pow]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

example : Tendsto
    (fun n : ℕ => rootModifiedCondSize unaryRoot geometricHalfPMF.toMeasure n
      (rootDegreeLargestSubtreeComplementEvent n 1 0)) atTop (𝓝 1) := by
  have h := tendsto_rootModified_largestSubtreeComplement geometricHalfPMF
    geometricHalf_stableDomain geometricHalf_aperiodic unaryRoot_hm0 unaryRoot_hmfin
    (L := 1) (by omega) 0
  simpa [unaryRoot_mean, unaryRoot_atom_one, Scalar.forestWeight_zero_left] using h

-- Null root atoms vanish in both the exact bridge and the joint limit.
example (q m : ℕ) : rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure
    (rootDegreeLargestSubtreeComplementEvent (q + 1) 1 m) = 0 := by
  rw [rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent]
  simp [zeroTwoPMF_measure]

example : Tendsto
    (fun n : ℕ => rootModifiedCondSize zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure n
      (rootDegreeLargestSubtreeComplementEvent n 1 0)) atTop (𝓝 0) := by
  have h := tendsto_rootModified_largestSubtreeComplement geometricHalfPMF
    geometricHalf_stableDomain geometricHalf_aperiodic zeroTwo_hm0 zeroTwo_hmfin
    (L := 1) (by omega) 0
  simpa [zeroTwoPMF_measure] using h

private theorem forest_fixture : forestLaw geometricHalfPMF.toMeasure 2
    (forestLargestSubtreeComplementEvent 2 3 1) = 1 / 8 := by
  rw [forestLaw_forestLargestSubtreeComplementEvent _ (by omega)]
  rw [geometric_forest_one_two, forestWeight_one_one, geometricHalf_measure_inv_pow]
  norm_num only [Nat.cast_ofNat, Nat.zero_add, pow_one, one_div]
  calc
    (2 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ * 2⁻¹ = (2 * 2⁻¹) * 8⁻¹ := by ring
    _ = 8⁻¹ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

example : rootModifiedLaw zeroTwoPMF.toMeasure geometricHalfPMF.toMeasure
    (rootDegreeLargestSubtreeComplementEvent 4 2 1) = 1 / 16 := by
  rw [rootModifiedLaw_rootDegreeLargestSubtreeComplementEvent, forest_fixture]
  norm_num [zeroTwoPMF_measure]
  rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
  norm_num

-- The locally normalized weights of [CurienKortchemski2014NonCrossing] and their exact
-- modified size-two mass.
private def nuZeroWeight (k : ℕ) : ℝ := if 1 ≤ k then 2 * (1 / 3) ^ k else 0

private theorem nuZeroWeight_nonneg (k : ℕ) : 0 ≤ nuZeroWeight k := by
  unfold nuZeroWeight
  split_ifs <;> positivity

private theorem nuZeroWeight_hasSum : HasSum nuZeroWeight 1 := by
  have hg := (hasSum_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)).mul_left (2 / 3)
  have hs : HasSum (fun k : ℕ => nuZeroWeight (k + 1)) 1 := by
    convert hg using 1
    · ext k
      simp only [nuZeroWeight, Nat.le_add_left, ite_true, pow_succ]
      ring
    · norm_num
  simpa [nuZeroWeight] using (hasSum_nat_add_iff 1).mp hs

private noncomputable def nuZeroPMF : PMF ℕ :=
  normalizedPMF nuZeroWeight nuZeroWeight_nonneg nuZeroWeight_hasSum

private theorem nuZeroPMF_apply (k : ℕ) :
    nuZeroPMF k = ENNReal.ofReal (if 1 ≤ k then 2 * (1 / 3 : ℝ) ^ k else 0) :=
  normalizedPMF_apply nuZeroWeight nuZeroWeight_nonneg nuZeroWeight_hasSum k

private def nuWeight (k : ℕ) : ℝ := 4 * (k + 1) * (1 / 3) ^ (k + 2)

private theorem nuWeight_nonneg (k : ℕ) : 0 ≤ nuWeight k := by
  unfold nuWeight
  positivity

private theorem nuWeight_hasSum : HasSum nuWeight 1 := by
  have h0 := hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)
  have hs := (h1.add h0).mul_left (4 / 9 : ℝ)
  convert hs using 1
  · ext k
    simp only [nuWeight, pow_add]
    ring
  · norm_num

private noncomputable def nuPMF : PMF ℕ := normalizedPMF nuWeight nuWeight_nonneg nuWeight_hasSum

private theorem nuPMF_apply (k : ℕ) :
    nuPMF k = ENNReal.ofReal (4 * (k + 1) * (1 / 3 : ℝ) ^ (k + 2)) :=
  normalizedPMF_apply nuWeight nuWeight_nonneg nuWeight_hasSum k

example : rootModifiedLaw nuZeroPMF.toMeasure nuPMF.toMeasure (sizeEvent 2) = 8 / 27 := by
  rw [show 2 = 1 + 1 by omega, rootModifiedLaw_sizeEvent_succ, tsum_eq_single 1]
  · simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      nuZeroPMF_apply, nuPMF_apply, forestWeight_one_one]
    norm_num [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ENNReal.ofReal_div_of_pos, div_eq_mul_inv, ← ENNReal.mul_inv]
    calc
      (2 : ℝ≥0∞) * 3⁻¹ * (4 * 9⁻¹) = (2 * 4) * (3 * 9)⁻¹ := by
        rw [ENNReal.mul_inv (by norm_num) (by norm_num)]
        ring
      _ = 8 * 27⁻¹ := by norm_num
  · intro b hb
    by_cases hb0 : b = 0
    · subst b
      rw [Scalar.forestWeight_zero_left]
      simp
    · have hb2 : 2 ≤ b := by omega
      rw [forestWeight_eq_zero_of_lt _ (show 1 < b by omega)]
      simp

end BGWTest.RootModifiedNarrow
