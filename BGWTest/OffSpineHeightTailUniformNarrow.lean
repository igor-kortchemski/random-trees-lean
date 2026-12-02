/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.OffSpineMoments
import BGW.Spine.HeightTail
import BGW.Tree.Width
import BGW.Spine.GenerationSizeBias
import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Attraction.StableDomainTail
import BGW.StableTrees.Attraction.MonotoneDensity
import BGW.LocallyFinite.SubcriticalSurvivalCriterion
import BGW.Probability.RandomWalk.NegativeDriftPathLimit
import Mathlib.Probability.Distributions.Binomial

/-!
# Uniform narrow consumer for off-spine moments and height tails

Concrete instances of the spine law, Laplace comparison, and exact-size tree tail interfaces.
-/

noncomputable section

namespace BGWTest.OffSpineHeightTailUniformNarrow

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

open BGW BGW.LocallyFinite BGW.PlaneTree BGW.Spine BGW.StableTrees
open BGW.StableTrees.Scalar BGW.StableTrees.Attraction BGW.StableTrees.Survival

local instance : DecidableEq PlaneTree := fun t u =>
  decidable_of_iff (t.degrees = u.degrees)
    ⟨fun h => PlaneTree.degrees_injective h, congrArg PlaneTree.degrees⟩

private theorem inverseNorming_sqrt {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hcross : x ≤ Real.sqrt ((inverseNorming (fun n : ℕ => Real.sqrt ((n : ℝ) / d)) x : ℝ) /
      d)) :
    inverseNorming (fun n : ℕ => Real.sqrt ((n : ℝ) / d)) x = max 1 ⌈d * x ^ 2⌉₊ := by
  apply le_antisymm
  · apply inverseNorming_le (le_max_left _ _)
    apply (Real.le_sqrt hx (by positivity)).2
    apply (le_div_iff₀ hd).2
    simpa only [mul_comm] using Nat.ceil_le.1
      (le_max_right 1 ⌈d * x ^ 2⌉₊)
  · apply max_le (one_le_inverseNorming _ _)
    apply Nat.ceil_le.2
    have hb := (Real.le_sqrt hx (by positivity)).1 hcross
    simpa only [mul_comm] using (le_div_iff₀ hd).1 hb

private theorem uniform_eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
          exact PlaneTree.size_pos s)
    have hz : ts.length = 0 := by
      have := congrArg (fun n => n - 1) ht
      omega
    exact congrArg node (List.length_eq_zero_iff.mp hz)

private def acceptanceCherry : PlaneTree := node [leaf, leaf]

private theorem uniformCore_sqrtTwo : (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt 2 := by
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private def oneCherry : PlaneTree := node [leaf]

private def uniformOffspring : PMF ℕ :=
  (PMF.ofFintype (fun _ : Fin 3 => (3 : ℝ≥0∞)⁻¹) (by
    simpa using ENNReal.mul_inv_cancel (a := 3) (by norm_num) (by norm_num))).map Fin.val

private theorem uniformOffspring_apply (k : ℕ) :
    uniformOffspring k = if k < 3 then (3 : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hk : k < 3
  · simp only [uniformOffspring, PMF.map_apply, ite_eq_left hk, PMF.ofFintype_apply]
    rw [tsum_eq_single (⟨k, hk⟩ : Fin 3)]
    · simp
    · intro l hl
      have hn : l.val ≠ k := fun h => hl (Fin.ext h)
      simp [Ne.symm hn]
  · simp only [uniformOffspring, PMF.map_apply, ite_eq_right hk, PMF.ofFintype_apply]
    have hn (i : Fin 3) : i.val ≠ k := fun h => hk (h ▸ i.isLt)
    simp [fun i : Fin 3 => Ne.symm (hn i)]

private theorem uniformOffspring_critical : IsCritical uniformOffspring := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * uniformOffspring k = 1
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [uniformOffspring_apply]
    calc
      (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = (1 + 2) * 3⁻¹ := by rw [add_mul, one_mul]
      _ = 1 := by norm_num [ENNReal.mul_inv_cancel]
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp [uniformOffspring_apply, hk]

private theorem uniformOffspring_nondegenerate : uniformOffspring 1 ≠ 1 := by
  norm_num [uniformOffspring_apply]

private theorem uniformOffspring_variance :
    (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformOffspring) = 2 / 3 := by
  rw [stepLaw, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  have hint : Integrable (fun k : ℕ => ((((k : ℤ) - 1 : ℤ) : ℝ) ^ 2))
      uniformOffspring.toMeasure := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 4
    filter_upwards [ae_toMeasure_ne_zero] with k hk
    have hk' : k < 3 := by
      by_contra! hn
      exact hk (by simp [uniformOffspring_apply, not_lt.mpr hn])
    interval_cases k <;> norm_num
  rw [integral_countable hint]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · norm_num [Finset.sum_range_succ, measureReal_def, PMF.toMeasure_apply_singleton,
      uniformOffspring_apply, ENNReal.toReal_inv]
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp [measureReal_def, PMF.toMeasure_apply_singleton, uniformOffspring_apply, hk]

private noncomputable def uniformNorming (n : ℕ) := Real.sqrt ((n : ℝ) / 3)

private theorem uniformOffspring_stableDomain : StableDomain uniformOffspring 2 uniformNorming := by
  have hLp : MemLp (fun j : ℕ => (j : ℝ)) 2 uniformOffspring.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    filter_upwards [ae_toMeasure_ne_zero] with n hn
    have hn' : n < 3 := by
      by_contra! hb
      exact hn (by simp [uniformOffspring_apply, not_lt.mpr hb])
    have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hn'
    simpa only [Real.norm_natCast] using hn2
  have hh := stableDomain_of_finiteVariance uniformOffspring_critical
    uniformOffspring_nondegenerate hLp
  rw [uniformOffspring_variance] at hh
  convert hh using 1
  funext n
  dsimp [uniformNorming]
  rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (2 / 3 : ℝ) / 2)]
  congr 1
  ring

private theorem uniform_inverse {x : ℝ} (hx : 0 ≤ x) :
    inverseNorming uniformNorming x = max 1 ⌈3 * x ^ 2⌉₊ :=
  inverseNorming_sqrt (by norm_num) hx
    (le_norming_inverseNorming_of_stableDomain uniformOffspring_stableDomain x)

private def uniformP : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by norm_num⟩

private noncomputable def uniformSizeBiased : PMF ℕ :=
  let hm := (isCritical_iff_offspringMean_eq_one _).mp uniformOffspring_critical
  sizeBiased uniformOffspring.toMeasure (by rw [hm]; exact one_ne_zero)
    (by rw [hm]; exact ENNReal.one_ne_top)

private theorem uniformSizeBiased_measure :
    uniformSizeBiased.toMeasure =
      ENNReal.ofReal (1 / 3) • Measure.dirac 1 + ENNReal.ofReal (2 / 3) • Measure.dirac 2 := by
  have hm := (isCritical_iff_offspringMean_eq_one _).mp uniformOffspring_critical
  have h3 : ENNReal.ofReal (1 / 3) = (3 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have h2 : ENNReal.ofReal (2 / 3) = (2 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat,
      div_eq_mul_inv]
  apply Measure.ext_of_singleton
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp only [uniformSizeBiased, sizeBiased_apply, hm, div_one, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _), h3, h2]
  rw [uniformOffspring.toMeasure_apply_singleton k (measurableSet_singleton k)]
  rcases k with _ | _ | _ | k <;> simp [uniformOffspring_apply]

private theorem uniformSpineLaw (g : ℕ) :
    spineBranchingLaw uniformOffspring uniformOffspring_critical g =
      (ProbabilityTheory.setBernoulli (Set.univ : Set (Fin g)) uniformP).map Set.ncard := by
  classical
  let ν := uniformSizeBiased.toMeasure
  let f := fun k : ℕ => k = 2
  let a := fun x : Fin g → ℕ => {i | f (x i)}
  let ρ := Measure.pi (fun _ : Fin g => ν)
  have hf : Measurable f := measurable_of_countable _
  have hmap : ν.map f = ProbabilityTheory.bernoulliMeasure True False uniformP := by
    rw [show ν = uniformSizeBiased.toMeasure from rfl, uniformSizeBiased_measure,
      Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
      Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf,
      ProbabilityTheory.bernoulliMeasure_def]
    have h1 : (unitInterval.toNNReal uniformP : ℝ≥0∞) = ENNReal.ofReal (2 / 3) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      apply Subtype.ext
      change (2 / 3 : ℝ) = ((2 / 3 : ℝ).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by norm_num)]
    have h2 : (unitInterval.toNNReal (unitInterval.symm uniformP) : ℝ≥0∞) =
        ENNReal.ofReal (1 / 3) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj]
      apply Subtype.ext
      change 1 - (2 / 3 : ℝ) = ((1 / 3 : ℝ).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (by norm_num)]
      norm_num
    change ENNReal.ofReal (1 / 3) • Measure.dirac (f 1) +
        ENNReal.ofReal (2 / 3) • Measure.dirac (f 2) =
      (unitInterval.toNNReal uniformP : ℝ≥0∞) • Measure.dirac True +
        (unitInterval.toNNReal (unitInterval.symm uniformP) : ℝ≥0∞) • Measure.dirac False
    rw [h1, h2, add_comm]
    norm_num [f]
  have hprod : ρ.map a = ProbabilityTheory.setBernoulli (Set.univ : Set (Fin g)) uniformP := by
    rw [ProbabilityTheory.setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [Set.mem_univ]
    let b : (Fin g → ℕ) → (Fin g → Prop) := fun x i => f (x i)
    have hb : Measurable b := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
    change ρ.map ((fun p : Fin g → Prop => {i | p i}) ∘ b) = _
    rw [← Measure.map_map (measurable_of_countable _) hb]
    have hπ : ρ.map b = Measure.pi (fun _ : Fin g => ν.map f) :=
      Measure.pi_map_pi (fun _ => hf.aemeasurable)
    simp only [hπ, hmap]
  have hν : ∀ᵐ x ∂ν, x = 1 ∨ x = 2 := by
    rw [show ν = uniformSizeBiased.toMeasure from rfl, uniformSizeBiased_measure,
      ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;> simp
  have hρ : ∀ᵐ x ∂ρ, ∀ i, x i = 1 ∨ x i = 2 := by
    apply eventually_all.2
    intro i
    exact (measurePreserving_eval (fun _ : Fin g => ν) i).quasiMeasurePreserving.ae hν
  have heq : ∀ᵐ x ∂ρ, (∑ i, (x i - 1)) = (a x).ncard := by
    filter_upwards [hρ] with x hx
    change (∑ i, (x i - 1)) = {i | f (x i)}.ncard
    have hcard : {i | f (x i)}.ncard = (Finset.univ.filter fun i => f (x i)).card := by
      rw [Set.ncard_eq_toFinset_card]
      apply congrArg Finset.card
      ext i
      simp
    rw [hcard, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    rcases hx i with hi | hi <;> simp [f, hi]
  change ρ.map (fun x => ∑ i, (x i - 1)) = _
  rw [Measure.map_congr heq]
  change ρ.map (Set.ncard ∘ a) = _
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hprod]

private theorem uniformSpineLaw_mass (m : ℕ) :
    (spineBranchingLaw uniformOffspring uniformOffspring_critical 6).real {m} =
      ((6 : ℕ).choose m : ℝ) * (2 / 3 : ℝ) ^ m * (1 / 3 : ℝ) ^ (6 - m) := by
  rw [uniformSpineLaw, ProbabilityTheory.map_ncard_setBernoulli_real_singleton (Set.toFinite _)]
  norm_num [uniformP]

private theorem uniformCore_a : uniformNorming 12 = 2 := by
  change Real.sqrt ((12 : ℝ) / 3) = 2
  rw [show (12 : ℝ) / 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem uniformCore_window :
    (1 / 6 : ℝ) * 2 * (12 : ℕ) / uniformNorming 12 ≤
      2 ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12 := by
  rw [uniformCore_a, uniformCore_sqrtTwo]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  norm_num

private theorem uniformCore_interval :
    (inverseNorming uniformNorming (2 ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12) : ℝ) /
      (inverseNorming uniformNorming ((1 / 6 : ℝ) * 2 * (12 : ℕ) / uniformNorming 12) : ℝ) =
      2 := by
  rw [uniformCore_a, uniformCore_sqrtTwo, uniform_inverse (by positivity),
    uniform_inverse (by norm_num)]
  rw [show (3 : ℝ) * (Real.sqrt 2 * 2) ^ 2 = 24 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  norm_num

private theorem nat_le_of_real_bounds {x : ℝ} (h₂ : 2 ≤ x) (h₃ : x < 3) (k : ℕ) :
    (k : ℝ) ≤ x ↔ k ≤ 2 := by
  constructor
  · intro hk
    have hh : (k : ℝ) < 3 := hk.trans_lt h₃
    have hh' : k < 3 := by exact_mod_cast hh
    omega
  · intro hk
    exact (show (k : ℝ) ≤ 2 by exact_mod_cast hk).trans h₂

private theorem uniformCore_threshold (k : ℕ) :
    (k : ℝ) ≤ 2 ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12 / 2 ^ (1 / 3 : ℝ) ↔ k ≤ 2 := by
  rw [uniformCore_a, uniformCore_sqrtTwo]
  have hr : 1 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hr0 : 0 < (2 : ℝ) ^ (1 / 3 : ℝ) := zero_lt_one.trans_le hr
  have hpow : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  apply nat_le_of_real_bounds _ _ k
  · exact (le_div_iff₀ hr0).2 (by linarith)
  · apply (div_lt_iff₀ hr0).2
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    nlinarith

private theorem uniformCore_mass :
    (spineBranchingLaw uniformOffspring uniformOffspring_critical 6).real
      {k | (k : ℝ) ≤ 2 ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12 / 2 ^ (1 / 3 : ℝ)} =
        73 / 729 := by
  simp_rw [uniformCore_threshold]
  rw [show {k : ℕ | k ≤ 2} = ⋃ k ∈ Finset.range 3, ({k} : Set ℕ) by
    ext k
    simp [Finset.mem_range]
    omega, measureReal_biUnion_finset (by simp) (by simp)]
  simp only [uniformSpineLaw_mass, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.choose]

example : ∃ γ C d : ℝ, 0 < γ ∧ 0 < C ∧ 0 < d ∧
    0 < (73 / 729 : ℝ) ∧ (73 / 729 : ℝ) < 1 ∧
    73 / 729 ≤ C * Real.exp (-d * (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ γ) := by
  obtain ⟨γ, C, d, hγ, hC, hd, hball⟩ := exists_offSpineCount_smallBall_bound
    uniformOffspring_stableDomain (δ := 3 / 2) (c₀ := 1 / 6) (C₀ := 1) (α₁ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := hball 12 6 2 2 (by norm_num) le_rfl uniformCore_a.ge
    (by norm_num [uniformCore_a]) uniformCore_window (by norm_num)
    (by rw [uniformCore_interval])
  simp only [one_mul, uniformCore_mass] at hb
  exact ⟨γ, C, d, hγ, hC, hd, by norm_num, by norm_num, hb⟩

private theorem uniformCore_reciprocal :
    (12 : ℝ≥0∞) * (∫⁻ k : ℕ,
      (if (k : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12 then
        ENNReal.ofReal (1 / (inverseNorming uniformNorming (k : ℝ) : ℝ)) else 0)
      ∂spineBranchingLaw uniformOffspring uniformOffspring_critical 6) =
      ENNReal.ofReal (40 / 243) := by
  let ν := spineBranchingLaw uniformOffspring uniformOffspring_critical 6
  have hs (k : ℕ) : (k : ℝ) ≤ 2 ^ ((3 : ℝ) / 2 - 1) * uniformNorming 12 ↔ k ≤ 2 := by
    rw [uniformCore_sqrtTwo, uniformCore_a]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    exact nat_le_of_real_bounds (by nlinarith) (by nlinarith) k
  simp_rw [hs, lintegral_countable']
  rw [tsum_eq_sum (s := Finset.range 3)]
  · have h3 (k : ℕ) : ν {k} = ENNReal.ofReal
        (((6 : ℕ).choose k : ℝ) * (2 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ (6 - k)) := by
      rw [← ofReal_measureReal (measure_ne_top ν _), uniformSpineLaw_mass]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [show ν = spineBranchingLaw uniformOffspring uniformOffspring_critical 6 from rfl] at h3
    simp only [h3, uniform_inverse (by positivity : (0 : ℝ) ≤ (0 : ℕ)),
      uniform_inverse (by positivity : (0 : ℝ) ≤ (1 : ℕ)),
      uniform_inverse (by positivity : (0 : ℝ) ≤ (2 : ℕ))]
    norm_num [Nat.choose, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp [show ¬ k ≤ 2 by omega]

example : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ENNReal.ofReal (40 / 243) ≤
      ENNReal.ofReal (C * Real.exp (-d * (2 : ℝ) ^ (3 / 2 : ℝ))) := by
  obtain ⟨C, d, hC, hd, hi⟩ := exists_offSpine_inverseNorming_bound
    uniformOffspring_stableDomain (δ := 3 / 2) (by norm_num) (by norm_num)
  have hh := hi 12 6 2 (by norm_num) le_rfl uniformCore_a.ge
    (by norm_num [uniformCore_a])
  have hnum : ((12 : ℕ) : ℝ≥0∞) = 12 := by norm_num
  rw [hnum, uniformCore_reciprocal] at hh
  exact ⟨C, d, hC, hd, hh⟩

private def uniformThreeChain : PlaneTree := node [oneCherry]

private theorem uniformThree_shapes {t : PlaneTree} (hs : t.size = 3) :
    t = uniformThreeChain ∨ t = acceptanceCherry := by
  cases t with
  | node cs =>
    rw [PlaneTree.size_node] at hs
    cases cs with
    | nil => simp at hs
    | cons x xs =>
      cases xs with
      | nil =>
        left
        have hx : x.size = 2 := by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
          omega
        cases x with
        | node ys =>
          rw [PlaneTree.size_node] at hx
          cases ys with
          | nil => simp at hx
          | cons y ys =>
            have hy := PlaneTree.size_pos y
            cases ys with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx
              rw [uniform_eq_leaf_of_size_eq_one (by omega : y.size = 1)]
              rfl
            | cons z zs =>
              have hz := PlaneTree.size_pos z
              simp only [List.map_cons, List.sum_cons] at hx
              omega
      | cons y ys =>
        have hx := PlaneTree.size_pos x
        have hy := PlaneTree.size_pos y
        cases ys with
        | nil =>
          right
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
          rw [uniform_eq_leaf_of_size_eq_one (by omega : x.size = 1),
            uniform_eq_leaf_of_size_eq_one (by omega : y.size = 1)]
          rfl
        | cons z zs =>
          have hz := PlaneTree.size_pos z
          simp only [List.map_cons, List.sum_cons] at hs
          omega

private theorem uniformThree_law :
    bienaymeLaw uniformOffspring.toMeasure (sizeEvent 3) = ENNReal.ofReal (2 / 27) := by
  rw [bienaymeLaw_sizeEvent]
  rw [tsum_eq_sum (s := ({uniformThreeChain, acceptanceCherry} : Finset PlaneTree))]
  · simp [uniformThreeChain, oneCherry, acceptanceCherry, PlaneTree.size_node,
      weight, PlaneTree.degrees, PlaneTree.leaf, PMF.toMeasure_apply_singleton,
      uniformOffspring_apply]
    have h : (3 : ℝ≥0∞)⁻¹ * (3⁻¹ * 3⁻¹) = 27⁻¹ := by
      calc
        _ = ((3 : ℝ≥0∞)⁻¹) ^ 3 := by ring
        _ = _ := by rw [← ENNReal.inv_pow]; norm_num
    rw [h, ← two_mul, ENNReal.ofReal_div_of_pos (by norm_num : 0 < (27 : ℝ)), div_eq_mul_inv]
    norm_num
  · intro t ht
    by_cases hs : t.size = 3
    · exfalso
      rcases uniformThree_shapes hs with rfl | rfl <;> simp at ht
    · simp [hs]

private theorem uniformThree_height_mass :
    ((bienaymeLaw uniformOffspring.toMeasure)[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite '' {t | (2 : ℝ) ≤ t.treeHeight}) = 1 / 2 := by
  have hed : sizeEvent 3 ∩ PlaneTree.toLocallyFinite '' {t | (2 : ℝ) ≤ t.treeHeight} =
      {uniformThreeChain.toLocallyFinite} := by
    ext T
    constructor
    · rintro ⟨hT, t, ht, rfl⟩
      rcases uniformThree_shapes ((toLocallyFinite_mem_sizeEvent_iff t 3).mp hT) with rfl | rfl
      · simp
      · have hh : acceptanceCherry.treeHeight = 1 := by decide
        have ht' : (2 : ℝ) ≤ acceptanceCherry.treeHeight := ht
        norm_num [hh] at ht'
    · rintro rfl
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff uniformThreeChain 3).mpr (by decide),
        ⟨uniformThreeChain, by
          have hh : uniformThreeChain.treeHeight = 2 := by decide
          simp [hh], rfl⟩⟩
  rw [measureReal_def, cond_apply (measurableSet_sizeEvent 3), hed, uniformThree_law,
    bienaymeLaw_toLocallyFinite, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp [uniformThreeChain, oneCherry, weight, PlaneTree.degrees, PlaneTree.leaf,
    PMF.toMeasure_apply_singleton, uniformOffspring_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv]
  norm_num

private theorem uniformThree_admissible :
    bienaymeLaw uniformOffspring.toMeasure (sizeEvent 3) ≠ 0 := by
  rw [uniformThree_law]
  exact (ENNReal.ofReal_pos.2 (by norm_num : (0 : ℝ) < 2 / 27)).ne'

example : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    1 / 2 ≤ C * Real.exp (-d * (2 * uniformNorming 3 / 3) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, d, hC, hd, ht⟩ := exists_exactSizeHeight_tail_bounds
    uniformOffspring_stableDomain (δ := 3 / 2) (by norm_num) (by norm_num)
  have ha : 0 < uniformNorming 3 := uniformOffspring_stableDomain.pos _ (by norm_num)
  have hh := ht 3 (2 * uniformNorming 3 / 3) uniformThree_admissible (by positivity)
  norm_num only [Nat.cast_ofNat] at hh
  rw [show 2 * uniformNorming 3 / 3 * 3 / uniformNorming 3 = 2 by field_simp,
    uniformThree_height_mass] at hh
  exact ⟨C, d, hC, hd, hh⟩

example : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ((bienaymeLaw uniformOffspring.toMeasure)[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite '' {t | (t.treeHeight : ℝ) ≤ 3 / uniformNorming 3}) ≤
      C * Real.exp (-d) := by
  obtain ⟨C, d, hC, hd, ht⟩ := exists_exactSizeHeight_lowerTail_bounds
    uniformOffspring_stableDomain (γ := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C, d, hC, hd, ?_⟩
  simpa using ht 3 1 (by norm_num) uniformThree_admissible zero_lt_one

example : ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ((bienaymeLaw uniformOffspring.toMeasure)[|sizeEvent 3]).real
      (PlaneTree.toLocallyFinite '' {t | (t.treeWidth : ℝ) ≤ uniformNorming 3}) ≤
      C * Real.exp (-d) := by
  obtain ⟨C, d, hC, hd, ht⟩ := exists_exactSizeWidth_lowerTail_bounds
    uniformOffspring_stableDomain (δ := 3 / 2) (by norm_num) (by norm_num)
  refine ⟨C, d, hC, hd, ?_⟩
  simpa using ht 3 1 uniformThree_admissible zero_lt_one

end BGWTest.OffSpineHeightTailUniformNarrow
