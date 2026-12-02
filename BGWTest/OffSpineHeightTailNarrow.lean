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
# Narrow consumer for off-spine moments and height tails

Concrete instances of the spine law, Laplace comparison, and exact-size tree tail interfaces.
-/

noncomputable section

namespace BGWTest.OffSpineHeightTailNarrow

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

open BGW BGW.LocallyFinite BGW.PlaneTree BGW.Spine BGW.StableTrees
open BGW.StableTrees.Scalar BGW.StableTrees.Attraction BGW.StableTrees.Survival

local instance : DecidableEq PlaneTree := fun t u =>
  decidable_of_iff (t.degrees = u.degrees)
    ⟨fun h => PlaneTree.degrees_injective h, congrArg PlaneTree.degrees⟩

example : (1 : ℕ) ≤ 1 + PlaneTree.leaf.treeHeight * PlaneTree.leaf.treeWidth := by
  exact PlaneTree.size_le_one_add_treeHeight_mul_treeWidth PlaneTree.leaf

example (μ : PMF ℕ) (hμ : IsCritical μ) :
    spineBranchingLaw μ hμ 0 = Measure.dirac 0 := by
  exact spineBranchingLaw_zero μ hμ

private noncomputable def acceptanceBinaryPMF : PMF ℕ :=
  let p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hp : p ≤ 1 := by
    dsimp [p]
    norm_num
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 2 0)
private theorem acceptanceBinaryPMF_zero : acceptanceBinaryPMF 0 = (2 : ℝ≥0∞)⁻¹ := by
  simp [acceptanceBinaryPMF, PMF.map_apply, tsum_fintype]
private theorem acceptanceBinaryPMF_two : acceptanceBinaryPMF 2 = (2 : ℝ≥0∞)⁻¹ := by
  simp [acceptanceBinaryPMF, PMF.map_apply, tsum_fintype]
private theorem acceptanceBinaryPMF_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) :
    acceptanceBinaryPMF k = 0 := by
  simp [acceptanceBinaryPMF, PMF.map_apply, tsum_fintype, hk0, hk2]
private theorem acceptanceBinaryPMF_isCritical : IsCritical acceptanceBinaryPMF := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryPMF k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [acceptanceBinaryPMF_eq_zero hk0 hk2]

private theorem acceptance_eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using
        List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
          intro m hm; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm; exact PlaneTree.size_pos s)
    have hz : ts.length = 0 := by
      have := congrArg (fun n => n - 1) ht
      omega
    exact congrArg node (List.length_eq_zero_iff.mp hz)

private def acceptanceCherry : PlaneTree := node [leaf, leaf]
private def acceptanceFiveLeft : PlaneTree := node [acceptanceCherry, leaf]
private def acceptanceFiveRight : PlaneTree := node [leaf, acceptanceCherry]
private def acceptanceSeven : PlaneTree := node [acceptanceCherry, acceptanceCherry]
private def acceptanceSevenLL : PlaneTree := node [acceptanceFiveLeft, leaf]
private def acceptanceSevenLR : PlaneTree := node [acceptanceFiveRight, leaf]
private def acceptanceSevenRL : PlaneTree := node [leaf, acceptanceFiveLeft]
private def acceptanceSevenRR : PlaneTree := node [leaf, acceptanceFiveRight]
private theorem acceptance_root_pair {t : PlaneTree} (ht : t.size ≠ 1)
    (hw : weight acceptanceBinaryPMF t ≠ 0) : ∃ a b : PlaneTree, t = node [a, b] ∧
      weight acceptanceBinaryPMF a ≠ 0 ∧ weight acceptanceBinaryPMF b ≠ 0 := by
  cases t with
  | node ts =>
    rw [weight_node] at hw
    have hlen : ts.length = 2 := by
      have hμ : acceptanceBinaryPMF ts.length ≠ 0 := by
        intro h; exact hw (by rw [h, zero_mul])
      have hn0 : ts.length ≠ 0 := by
        intro h; apply ht; simp [PlaneTree.size_node, List.length_eq_zero_iff.mp h]
      by_contra hn2; exact hμ (acceptanceBinaryPMF_eq_zero hn0 hn2)
    obtain ⟨a, b, hts⟩ := List.length_eq_two.mp hlen; refine ⟨a, b, by rw [hts], ?_, ?_⟩ <;>
      · intro hz
        apply hw; rw [hts]; simp [hz]
private theorem acceptance_size_mod_two (t : PlaneTree) :
    weight acceptanceBinaryPMF t ≠ 0 → t.size % 2 = 1 := by
  induction t with
  | node ts ih =>
    intro hw
    by_cases ht : (node ts).size = 1
    · rw [ht]
    · obtain ⟨a, b, htree, hwa, hwb⟩ := acceptance_root_pair ht hw
      have hts : ts = [a, b] := PlaneTree.node_inj.mp htree
      subst ts
      have ha := ih a (by simp) hwa
      have hb := ih b (by simp) hwb
      simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
private theorem acceptance_size_ne_two {t : PlaneTree}
    (hw : weight acceptanceBinaryPMF t ≠ 0) : t.size ≠ 2 := by
  have ho := acceptance_size_mod_two t hw
  omega
private theorem acceptance_size_eq_three {t : PlaneTree} (ht : t.size = 3)
    (hw : weight acceptanceBinaryPMF t ≠ 0) : t = acceptanceCherry := by
  obtain ⟨a, b, rfl, hwa, hwb⟩ := acceptance_root_pair (by omega) hw
  have hsa : a.size = 1 := by
    have ha := PlaneTree.size_pos a
    have hb := PlaneTree.size_pos b
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
    omega
  have hsb : b.size = 1 := by
    have ha := PlaneTree.size_pos a
    have hb := PlaneTree.size_pos b
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
    omega
  rw [acceptance_eq_leaf_of_size_eq_one hsa, acceptance_eq_leaf_of_size_eq_one hsb]
  rfl
private theorem acceptance_mem_sizeFive {t : PlaneTree} (ht : t.size = 5)
    (hw : weight acceptanceBinaryPMF t ≠ 0) :
    t = acceptanceFiveLeft ∨ t = acceptanceFiveRight := by
  obtain ⟨a, b, rfl, hwa, hwb⟩ := acceptance_root_pair (by omega) hw
  have haodd := acceptance_size_mod_two a hwa
  have hbodd := acceptance_size_mod_two b hwb
  have ha := PlaneTree.size_pos a
  have hb := PlaneTree.size_pos b
  simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  have hab : (a.size = 1 ∧ b.size = 3) ∨ (a.size = 3 ∧ b.size = 1) := by omega
  rcases hab with ⟨ha1, hb3⟩ | ⟨ha3, hb1⟩
  · exact Or.inr (by
      rw [acceptance_eq_leaf_of_size_eq_one ha1, acceptance_size_eq_three hb3 hwb]
      rfl)
  · exact Or.inl (by
      rw [acceptance_size_eq_three ha3 hwa, acceptance_eq_leaf_of_size_eq_one hb1]
      rfl)
private theorem acceptance_mem_sizeSeven {t : PlaneTree} (ht : t.size = 7)
    (hw : weight acceptanceBinaryPMF t ≠ 0) :
    t = acceptanceSeven ∨ t = acceptanceSevenLL ∨ t = acceptanceSevenLR ∨
      t = acceptanceSevenRL ∨ t = acceptanceSevenRR := by
  obtain ⟨a, b, rfl, hwa, hwb⟩ := acceptance_root_pair (by omega) hw
  have haodd := acceptance_size_mod_two a hwa
  have hbodd := acceptance_size_mod_two b hwb
  have ha := PlaneTree.size_pos a
  have hb := PlaneTree.size_pos b
  simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  have hab : (a.size = 1 ∧ b.size = 5) ∨ (a.size = 3 ∧ b.size = 3) ∨
      (a.size = 5 ∧ b.size = 1) := by omega
  rcases hab with ⟨ha1, hb5⟩ | ⟨ha3, hb3⟩ | ⟨ha5, hb1⟩
  · rw [acceptance_eq_leaf_of_size_eq_one ha1]
    rcases acceptance_mem_sizeFive hb5 hwb with hb | hb <;> rw [hb]
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rw [acceptance_size_eq_three ha3 hwa, acceptance_size_eq_three hb3 hwb]
    exact Or.inl rfl
  · rw [acceptance_eq_leaf_of_size_eq_one hb1]
    rcases acceptance_mem_sizeFive ha5 hwa with ha | ha <;> rw [ha]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
private theorem acceptance_tsum_weight_event (A : Set PlaneTree) :
    (∑' t : PlaneTree, A.indicator (weight acceptanceBinaryPMF) t) =
      bienaymeLaw acceptanceBinaryPMF.toMeasure (PlaneTree.toLocallyFinite '' A) := by classical
  have hcount : (PlaneTree.toLocallyFinite '' A).Countable := (Set.to_countable A).image _
  have hA : MeasurableSet (PlaneTree.toLocallyFinite '' A) := hcount.measurableSet
  have hmem (t : PlaneTree) : t.toLocallyFinite ∈ PlaneTree.toLocallyFinite '' A ↔ t ∈ A := by
    constructor
    · rintro ⟨u, hu, hut⟩
      simpa only [PlaneTree.toLocallyFinite_injective hut] using hu
    · exact fun ht => ⟨t, ht, rfl⟩
  have hrestrict : bienaymeLaw acceptanceBinaryPMF.toMeasure (PlaneTree.toLocallyFinite '' A) =
      (bienaymeLaw acceptanceBinaryPMF.toMeasure).restrict {T | FiniteVertices T}
        (PlaneTree.toLocallyFinite '' A) := by
    rw [Measure.restrict_apply hA]; exact congrArg (bienaymeLaw acceptanceBinaryPMF.toMeasure)
      (Set.inter_eq_left.mpr (by
        rintro T ⟨t, ht, rfl⟩
        exact t.finiteVertices_toLocallyFinite)).symm
  rw [hrestrict, bienaymeLaw_restrict_finiteVertices, Measure.sum_apply _ hA]; apply tsum_congr
  intro t; rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases ht : t ∈ A <;>
    simp [Set.indicator, hmem t, ht, PMF.toMeasure_apply_singleton]
private theorem acceptance_cond_apply (n : ℕ) (A : Set PlaneTree) :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent n])
      (PlaneTree.toLocallyFinite '' A) =
      (∑' t : PlaneTree, {t : PlaneTree | t.size = n ∧ t ∈ A}.indicator
        (weight acceptanceBinaryPMF) t) /
        bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent n) := by classical
  rw [cond_apply (measurableSet_sizeEvent n)]
  have hsets : sizeEvent n ∩ PlaneTree.toLocallyFinite '' A =
      PlaneTree.toLocallyFinite '' {t : PlaneTree | t.size = n ∧ t ∈ A} := by
    ext T
    constructor
    · rintro ⟨hT, t, ht, rfl⟩
      exact ⟨t, ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mp hT, ht⟩, rfl⟩
    · rintro ⟨t, ⟨hs, ht⟩, rfl⟩
      exact ⟨(toLocallyFinite_mem_sizeEvent_iff t n).mpr hs, t, ht, rfl⟩
  rw [hsets, ← acceptance_tsum_weight_event]; rw [ENNReal.div_eq_inv_mul]

private theorem acceptanceBinaryPMF_mem_support {n : ℕ} (hn : acceptanceBinaryPMF n ≠ 0) :
    n = 0 ∨ n = 2 := by
  by_contra h; push Not at h; exact hn (acceptanceBinaryPMF_eq_zero h.1 h.2)
private theorem acceptanceBinary_latticeSpan : latticeSpan acceptanceBinaryPMF = 2 := by
  unfold latticeSpan; apply IsGreatest.csSup_eq; constructor
  · intro i j hi hj
    rcases acceptanceBinaryPMF_mem_support hi with rfl | rfl <;>
      rcases acceptanceBinaryPMF_mem_support hj with rfl | rfl <;> norm_num
  · intro D hD
    have hzero : acceptanceBinaryPMF 0 ≠ 0 := by simp [acceptanceBinaryPMF_zero]
    have htwo : acceptanceBinaryPMF 2 ≠ 0 := by simp [acceptanceBinaryPMF_two]
    have hd : (D : ℤ) ∣ (2 : ℤ) := by
      simpa using hD 2 0 htwo hzero
    have hd' : D ∣ 2 := by exact_mod_cast hd
    exact Nat.le_of_dvd (by norm_num) hd'
private theorem acceptanceBinaryPMF_nondegenerate : acceptanceBinaryPMF 1 ≠ 1 := by
  rw [acceptanceBinaryPMF_eq_zero (by omega) (by omega)]; exact zero_ne_one
private theorem acceptanceBinaryPMF_finiteVariance :
    MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryPMF.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [ae_toMeasure_ne_zero] with n hn
  rcases acceptanceBinaryPMF_mem_support hn with rfl | rfl <;> norm_num
private theorem acceptanceBinaryPMF_toMeasure : acceptanceBinaryPMF.toMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2 := by
  apply Measure.ext_of_singleton; intro j
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [acceptanceBinaryPMF_zero]
  rcases eq_or_ne j 2 with rfl | h2
  · simp [acceptanceBinaryPMF_two]
  simp [acceptanceBinaryPMF_eq_zero h0 h2, Ne.symm h0, Ne.symm h2]
private theorem acceptanceBinary_stepLaw : stepLaw acceptanceBinaryPMF =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 := by
  let f := fun j : ℕ => (j : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  rw [stepLaw, acceptanceBinaryPMF_toMeasure, Measure.map_add _ _ hf]
  simp only [Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf]
  rfl
private theorem integral_acceptanceBinary_stepLaw (f : ℤ → ℝ) :
    (∫ z, f z ∂stepLaw acceptanceBinaryPMF) = f (-1) / 2 + f 1 / 2 := by
  rw [acceptanceBinary_stepLaw, integral_add_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul]
    ring
  all_goals
    apply (integrable_dirac (by finiteness)).smul_measure
    finiteness
private noncomputable def acceptanceNorming (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) / 2)
private theorem acceptanceBinary_stableDomain :
    StableDomain acceptanceBinaryPMF 2 acceptanceNorming := by
  have hm := stableDomain_of_finiteVariance acceptanceBinaryPMF_isCritical
    acceptanceBinaryPMF_nondegenerate acceptanceBinaryPMF_finiteVariance
  have hsecond : (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw acceptanceBinaryPMF) = 1 := by
    rw [integral_acceptanceBinary_stepLaw]; norm_num
  rw [hsecond, Real.sqrt_one] at hm; convert hm using 1; funext n; dsimp [acceptanceNorming]
  rw [Real.sqrt_div (by positivity : 0 ≤ (n : ℝ))]; ring
private theorem acceptance_spineLaw_atom (g m : ℕ) :
    spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical g {m} =
      (Measure.dirac g : Measure ℕ) {m} := by
  have hm : offspringMean acceptanceBinaryPMF.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one _).mp acceptanceBinaryPMF_isCritical
  unfold spineBranchingLaw; dsimp only
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  rw [← Measure.tsum_indicator_apply_singleton _ _ ((Set.to_countable _).measurableSet)]
  simp only [Measure.pi_singleton]; rw [tsum_eq_single (fun _ : Fin g => 2)]
  · by_cases hgm : m = g
    · subst m
      simp [sizeBiased_apply, hm, acceptanceBinaryPMF_two, Measure.dirac_apply',
        PMF.toMeasure_apply_singleton]
      norm_num [ENNReal.mul_inv_cancel]
    · have hm' : g ≠ m := Ne.symm hgm
      simp [hm', Measure.dirac_apply']
  · intro x hx
    have hne : ∃ i, x i ≠ 2 := by
      by_contra hn; push Not at hn; exact hx (funext hn)
    obtain ⟨i, hi⟩ := hne
    have hzero : (x i : ℝ≥0∞) * acceptanceBinaryPMF (x i) = 0 := by
      by_cases hi0 : x i = 0
      · simp [hi0]
      · rw [acceptanceBinaryPMF_eq_zero hi0 hi, mul_zero]
    have hp : ∏ j, ((x j : ℝ≥0∞) * acceptanceBinaryPMF (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hzero
    simp [sizeBiased_apply, hm, PMF.toMeasure_apply_singleton, hp]
private theorem acceptance_spineBranchingLaw (g : ℕ) :
    spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical g = Measure.dirac g := by
  apply Measure.ext_of_singleton; exact acceptance_spineLaw_atom g

private theorem acceptance_weight_toMeasure (t : PlaneTree) :
    weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = weight acceptanceBinaryPMF t := by
  congr 1
  funext d; exact acceptanceBinaryPMF.toMeasure_apply_singleton d (measurableSet_singleton d)

private theorem acceptance_sizeSeven_mass :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 7) = 5 / 128 := by
  have hden : bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 7) =
      5 * weight acceptanceBinaryPMF acceptanceSeven := by classical
    rw [bienaymeLaw_sizeEvent]
    let S : Finset PlaneTree := {acceptanceSeven, acceptanceSevenLL, acceptanceSevenLR,
      acceptanceSevenRL, acceptanceSevenRR}
    rw [tsum_eq_sum (s := S)]
    · simp [S, weight, acceptanceSeven, acceptanceSevenLL,
        acceptanceSevenLR, acceptanceSevenRL, acceptanceSevenRR, acceptanceFiveLeft,
        acceptanceFiveRight, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
        acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two, PMF.toMeasure_apply_singleton]
      ring_nf
    · intro t ht
      by_cases hs : t.size = 7
      · by_cases hw : weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = 0
        · simp [hs, hw]
        · have hw' : weight acceptanceBinaryPMF t ≠ 0 := by
            rwa [acceptance_weight_toMeasure] at hw
          rcases acceptance_mem_sizeSeven hs hw' with rfl | rfl | rfl | rfl | rfl <;>
            simp [S] at ht
      · simp [hs]
  rw [hden]
  calc
    5 * weight acceptanceBinaryPMF acceptanceSeven = 5 * (2 : ℝ≥0∞)⁻¹ ^ 7 := by
      simp [weight, acceptanceSeven, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
        acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
      ring
    _ = 5 / 128 := by
      rw [← ENNReal.inv_pow, ENNReal.div_eq_inv_mul]; norm_num [mul_comm]
private theorem acceptance_sizeSeven_mass_ne_zero :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 7) ≠ 0 := by
  rw [acceptance_sizeSeven_mass]; norm_num


example : spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2 =
    Measure.dirac 2 :=
  acceptance_spineBranchingLaw 2

example :
    (spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2).real {2} = 1 ∧
      (spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2).real {1} = 0 := by
  rw [acceptance_spineBranchingLaw]
  simp [measureReal_def, Measure.dirac_apply']

private theorem acceptance_realGF (s : ℝ) :
    realGF acceptanceBinaryPMF s = 1 / 2 + s ^ 2 / 2 := by
  unfold realGF
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two, ENNReal.toReal_inv]
    ring
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [acceptanceBinaryPMF_eq_zero hk.1 hk.2]

example : (∑' p : LeafPointedAtHeight 2, pointedWeight acceptanceBinaryPMF p.1.1 p.1.2 /
      (p.1.1.generationSize 2 : ℝ≥0∞)) = 3 / 8 := by
  have hm : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂acceptanceBinaryPMF.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one _).mp acceptanceBinaryPMF_isCritical
  have hne : acceptanceBinaryPMF.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton 1)] using
      acceptanceBinaryPMF_nondegenerate
  have hfin := bienaymeLaw_finiteVertices_eq_one acceptanceBinaryPMF.toMeasure hm.le hne
  rw [tsum_pointedWeight_inv_generationSize acceptanceBinaryPMF hfin]
  change ENNReal.ofReal (survivalProb acceptanceBinaryPMF (0 + 1 + 1)) = _
  rw [survivalProb_succ, survivalProb_succ, survivalProb_zero, acceptance_realGF,
    acceptance_realGF]
  norm_num [ENNReal.ofReal_div_of_pos]

example : (∑' p : LeafPointedAtHeight 2, if p.1.1.size = 5 then
      pointedWeight acceptanceBinaryPMF p.1.1 p.1.2 else 0) =
    forestWeight acceptanceBinaryPMF 2 2 := by
  have hh := tsum_pointedWeight_size_eq acceptanceBinaryPMF acceptanceBinaryPMF_isCritical
    2 2 (fun _ => 1)
  have hsum : (∑' m : ℕ, (Measure.dirac 2 : Measure ℕ) {m} *
      forestWeight acceptanceBinaryPMF m 2 * 1) = forestWeight acceptanceBinaryPMF 2 2 := by
    rw [tsum_eq_single 2]
    · simp [Measure.dirac_apply']
    · intro m hm
      simp [Measure.dirac_apply', Ne.symm hm]
  rw [acceptance_spineBranchingLaw, hsum] at hh
  simpa using hh

private theorem acceptanceBinary_sizeBiased :
    let hm : offspringMean acceptanceBinaryPMF.toMeasure = 1 :=
      (isCritical_iff_offspringMean_eq_one _).mp acceptanceBinaryPMF_isCritical
    sizeBiased acceptanceBinaryPMF.toMeasure (by rw [hm]; exact one_ne_zero)
      (by rw [hm]; exact ENNReal.one_ne_top) = PMF.pure 2 := by
  dsimp only
  ext k
  have hm : offspringMean acceptanceBinaryPMF.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one _).mp acceptanceBinaryPMF_isCritical
  rcases eq_or_ne k 2 with rfl | hk
  · simp [sizeBiased_apply, hm, PMF.toMeasure_apply_singleton, acceptanceBinaryPMF_two,
      ENNReal.mul_inv_cancel]
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [sizeBiased_apply]
    · simp [sizeBiased_apply, hm, PMF.toMeasure_apply_singleton, hk,
        acceptanceBinaryPMF_eq_zero hk0 hk]

private theorem acceptanceBinary_truncSecondMoment {x : ℝ} (hx : 1 ≤ x) :
    truncSecondMoment (stepLaw acceptanceBinaryPMF) x = 1 := by
  unfold truncSecondMoment
  have heq : ∀ᵐ z : ℤ ∂stepLaw acceptanceBinaryPMF, |(z : ℝ)| ≤ x := by
    rw [acceptanceBinary_stepLaw, ae_add_measure_iff]
    constructor <;> apply Measure.ae_smul_measure <;>
      rw [ae_dirac_iff MeasurableSet.of_discrete] <;> simpa using hx
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero
    (s := {z : ℤ | |(z : ℝ)| ≤ x}) (heq.mono fun _ hz hn => (hn hz).elim),
    integral_acceptanceBinary_stepLaw]
  norm_num

example : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) / s) (𝓝[>] 0) (𝓝 (Real.Gamma 1)) := by
  have hh := sizeBiasedLaplace_sub_one_comparison acceptanceBinary_stableDomain
  rw [acceptanceBinary_sizeBiased, PMF.toMeasure_pure] at hh
  norm_num at hh
  rw [Real.Gamma_one]
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hsmall
  have hs0 : 0 < s := hs
  have hK := acceptanceBinary_truncSecondMoment ((one_le_div hs0).2 hsmall.le)
  have hK' : truncSecondMoment (stepLaw acceptanceBinaryPMF) s⁻¹ = 1 := by
    simpa only [one_div] using hK
  rw [hK', mul_one]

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

private theorem acceptanceBinary_inverse {x : ℝ} (hx : 0 ≤ x) :
    inverseNorming acceptanceNorming x = max 1 ⌈2 * x ^ 2⌉₊ :=
  inverseNorming_sqrt (by norm_num) hx
    (le_norming_inverseNorming_of_stableDomain acceptanceBinary_stableDomain x)

private def oneCherry : PlaneTree := node [leaf]
private def sixCherry : PlaneTree := node [leaf, leaf, leaf, leaf, leaf, leaf]

example : (leaf.size, leaf.treeHeight, leaf.treeWidth) = (1, 0, 1) := by decide
example : (oneCherry.size, oneCherry.treeHeight, oneCherry.treeWidth) = (2, 1, 1) := by decide
example : (sixCherry.size, sixCherry.treeHeight, sixCherry.treeWidth) = (7, 1, 6) := by decide

example : oneCherry.size ≤ 1 + oneCherry.treeHeight * oneCherry.treeWidth :=
  size_le_one_add_treeHeight_mul_treeWidth oneCherry

example : sixCherry.size ≤ 1 + sixCherry.treeHeight * sixCherry.treeWidth :=
  size_le_one_add_treeHeight_mul_treeWidth sixCherry

private theorem acceptanceSeven_width : acceptanceSeven.treeWidth = 4 := by
  have h2 : acceptanceSeven.generationSize 2 = 4 := by decide
  have hl : 4 ≤ acceptanceSeven.treeWidth := h2 ▸ generationSize_le_treeWidth acceptanceSeven 2
  refine le_antisymm ?_ hl
  have hh : acceptanceSeven.treeHeight = 2 := by decide
  unfold treeWidth
  rw [hh]
  apply Finset.sup_le
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
    simp only [Finset.mem_range] at hj
    omega
  rcases hj' with rfl | rfl | rfl <;> decide

example : acceptanceSeven.size ≤ 1 + acceptanceSeven.treeHeight * acceptanceSeven.treeWidth ∧
    0 < acceptanceSeven.treeWidth :=
  ⟨size_le_one_add_treeHeight_mul_treeWidth _, one_le_treeWidth acceptanceSeven⟩


private theorem binaryCore_norming : acceptanceNorming 8 = 2 := by
  change Real.sqrt ((8 : ℝ) / 2) = 2
  rw [show (8 : ℝ) / 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem binaryCore_sqrtTwo : (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt 2 := by
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

private theorem binaryCore_window :
    (1 / 8 : ℝ) * 2 * (8 : ℕ) / acceptanceNorming 8 ≤
      2 ^ ((3 : ℝ) / 2 - 1) * acceptanceNorming 8 := by
  rw [binaryCore_norming, binaryCore_sqrtTwo]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  norm_num
  nlinarith

private theorem binaryCore_tInterval :
    (inverseNorming acceptanceNorming (2 ^ ((3 : ℝ) / 2 - 1) * acceptanceNorming 8) : ℝ) /
      (inverseNorming acceptanceNorming ((1 / 8 : ℝ) * 2 * (8 : ℕ) /
        acceptanceNorming 8) : ℝ) = 8 := by
  rw [binaryCore_norming, binaryCore_sqrtTwo, acceptanceBinary_inverse (by positivity),
    acceptanceBinary_inverse (by norm_num)]
  rw [show (2 : ℝ) * (Real.sqrt 2 * 2) ^ 2 = 16 by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  norm_num

private theorem binaryCore_mass_one :
    (spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 4).real
      {k | (k : ℝ) ≤ 2 * 2 ^ ((3 : ℝ) / 2 - 1) * acceptanceNorming 8 / 1 ^ (1 / 3 : ℝ)} =
      1 := by
  rw [acceptance_spineBranchingLaw, binaryCore_norming, binaryCore_sqrtTwo, Real.one_rpow, div_one]
  have h : (4 : ℕ) ∈ {k : ℕ | (k : ℝ) ≤ 2 * Real.sqrt 2 * 2} := by
    change (4 : ℝ) ≤ 2 * Real.sqrt 2 * 2
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  simp [measureReal_def, Measure.dirac_apply', h]

private theorem binaryCore_mass_eight :
    (spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 4).real
      {k | (k : ℝ) ≤ 2 * 2 ^ ((3 : ℝ) / 2 - 1) * acceptanceNorming 8 / 8 ^ (1 / 3 : ℝ)} =
      0 := by
  have hroot : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by rw [Real.rpow_ofNat]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [acceptance_spineBranchingLaw, binaryCore_norming, binaryCore_sqrtTwo, hroot]
  have h : (4 : ℕ) ∉ {k : ℕ | (k : ℝ) ≤ 2 * Real.sqrt 2 * 2 / 2} := by
    change ¬ (4 : ℝ) ≤ 2 * Real.sqrt 2 * 2 / 2
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_notMem h, ENNReal.toReal_zero]

example : ∃ γ C c : ℝ, 0 < γ ∧ 0 < C ∧ 0 < c ∧
    1 ≤ C * Real.exp (-c * (2 : ℝ) ^ (3 / 2 : ℝ) * (1 : ℝ) ^ γ) ∧
    0 ≤ C * Real.exp (-c * (2 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ γ) := by
  obtain ⟨γ, C, c, hγ, hC, hc, hball⟩ := exists_offSpineCount_smallBall_bound
    acceptanceBinary_stableDomain (δ := 3 / 2) (c₀ := 1 / 8) (C₀ := 2) (α₁ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha : (2 : ℝ) ≤ acceptanceNorming 8 := binaryCore_norming.ge
  have hg : (2 * (4 : ℕ) : ℝ) * acceptanceNorming 8 = (2 : ℝ) * (8 : ℕ) := by
    rw [binaryCore_norming]
    norm_num
  have h1 := hball 8 4 2 1 (by norm_num) le_rfl ha hg binaryCore_window le_rfl
    (by rw [binaryCore_tInterval]; norm_num)
  have h8 := hball 8 4 2 8 (by norm_num) le_rfl ha hg binaryCore_window (by norm_num)
    (by rw [binaryCore_tInterval])
  rw [binaryCore_mass_one] at h1
  rw [binaryCore_mass_eight] at h8
  exact ⟨γ, C, c, hγ, hC, hc, h1, h8⟩

private def binarySevenTrees : Finset PlaneTree := {acceptanceSeven, acceptanceSevenLL,
  acceptanceSevenLR, acceptanceSevenRL, acceptanceSevenRR}

private theorem binarySeven_event (A : Set PlaneTree) [DecidablePred (· ∈ A)] :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' A) =
        ((binarySevenTrees.filter (· ∈ A)).card : ℝ) / 5 := by
  classical
  have hsize (t : PlaneTree) (ht : t ∈ binarySevenTrees) : t.size = 7 := by
    simp only [binarySevenTrees, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
  have hweight (t : PlaneTree) (ht : t ∈ binarySevenTrees) :
      weight acceptanceBinaryPMF t = (128 : ℝ≥0∞)⁻¹ := by
    have hpow : weight acceptanceBinaryPMF t = ((2 : ℝ≥0∞)⁻¹) ^ 7 := by
      simp only [binarySevenTrees, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
        simp [weight, PlaneTree.degrees, PlaneTree.leaf, acceptanceSeven, acceptanceSevenLL,
          acceptanceSevenLR, acceptanceSevenRL, acceptanceSevenRR, acceptanceFiveLeft,
          acceptanceFiveRight, acceptanceCherry, acceptanceBinaryPMF_zero,
          acceptanceBinaryPMF_two] <;> ring
    rw [hpow, ← ENNReal.inv_pow]
    norm_num
  rw [measureReal_def, acceptance_cond_apply, acceptance_sizeSeven_mass]
  rw [tsum_eq_sum (s := binarySevenTrees.filter (· ∈ A))]
  · rw [show (∑ t ∈ binarySevenTrees.filter (· ∈ A),
        {t : PlaneTree | t.size = 7 ∧ t ∈ A}.indicator (weight acceptanceBinaryPMF) t) =
        ((binarySevenTrees.filter (· ∈ A)).card : ℝ≥0∞) * (128 : ℝ≥0∞)⁻¹ by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro t ht
      have hh := Finset.mem_filter.mp ht
      have htA : t ∈ {t : PlaneTree | t.size = 7 ∧ t ∈ A} := ⟨hsize _ hh.1, hh.2⟩
      rw [Set.indicator_of_mem htA, hweight _ hh.1]]
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num
    ring
  · intro t ht
    by_cases hA : t ∈ {t : PlaneTree | t.size = 7 ∧ t ∈ A}
    · rw [Set.indicator_of_mem hA]
      by_contra hw
      rcases acceptance_mem_sizeSeven hA.1 hw with rfl | rfl | rfl | rfl | rfl <;>
        exact ht (Finset.mem_filter.mpr ⟨by simp [binarySevenTrees], hA.2⟩)
    · exact Set.indicator_of_notMem hA _

private theorem binarySeven_width_masses :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' {t | (t.treeWidth : ℝ) ≤ 7 / 2}) = 4 / 5 ∧
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' {t | (t.treeWidth : ℝ) ≤ 4}) = 1 := by
  have hw (t : PlaneTree) : (t.treeWidth : ℝ) ≤ 7 / 2 ↔ t.treeWidth ≤ 3 := by
    rw [← Nat.lt_succ_iff]
    constructor
    · intro hh
      have hh' : (t.treeWidth : ℝ) < 4 := by linarith
      exact_mod_cast hh'
    · intro hh
      have hh' : (t.treeWidth : ℝ) < 4 := by exact_mod_cast hh
      have h3 : t.treeWidth ≤ 3 := by omega
      have h3' : (t.treeWidth : ℝ) ≤ 3 := by exact_mod_cast h3
      linarith
  have hw4 (t : PlaneTree) : (t.treeWidth : ℝ) ≤ 4 ↔ t.treeWidth ≤ 4 := by norm_cast
  simp_rw [hw, hw4]
  constructor <;> rw [binarySeven_event]
  · change ((binarySevenTrees.filter fun t => t.treeWidth ≤ 3).card : ℝ) / 5 = 4 / 5
    rw [show (binarySevenTrees.filter fun t => t.treeWidth ≤ 3).card = 4 by decide]
    norm_num
  · change ((binarySevenTrees.filter fun t => t.treeWidth ≤ 4).card : ℝ) / 5 = 1
    rw [show (binarySevenTrees.filter fun t => t.treeWidth ≤ 4).card = 5 by decide]
    norm_num

private theorem binarySeven_height_masses :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' {t | (2 : ℝ) ≤ t.treeHeight}) = 1 ∧
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' {t | (3 : ℝ) ≤ t.treeHeight}) = 4 / 5 ∧
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7]).real
      (PlaneTree.toLocallyFinite '' {t | (t.treeHeight : ℝ) ≤ 2}) = 1 / 5 := by
  have h2 (t : PlaneTree) : (2 : ℝ) ≤ t.treeHeight ↔ 2 ≤ t.treeHeight := by norm_cast
  have h3 (t : PlaneTree) : (3 : ℝ) ≤ t.treeHeight ↔ 3 ≤ t.treeHeight := by norm_cast
  have h2' (t : PlaneTree) : (t.treeHeight : ℝ) ≤ 2 ↔ t.treeHeight ≤ 2 := by norm_cast
  simp_rw [h2, h3, h2']
  refine ⟨?_, ?_, ?_⟩ <;> rw [binarySeven_event]
  · change ((binarySevenTrees.filter fun t => 2 ≤ t.treeHeight).card : ℝ) / 5 = 1
    rw [show (binarySevenTrees.filter fun t => 2 ≤ t.treeHeight).card = 5 by decide]
    norm_num
  · change ((binarySevenTrees.filter fun t => 3 ≤ t.treeHeight).card : ℝ) / 5 = 4 / 5
    rw [show (binarySevenTrees.filter fun t => 3 ≤ t.treeHeight).card = 4 by decide]
    norm_num
  · change ((binarySevenTrees.filter fun t => t.treeHeight ≤ 2).card : ℝ) / 5 = 1 / 5
    rw [show (binarySevenTrees.filter fun t => t.treeHeight ≤ 2).card = 1 by decide]
    norm_num

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    1 ≤ C * Real.exp (-c * (2 * acceptanceNorming 7 / 7) ^ (3 / 2 : ℝ)) ∧
    4 / 5 ≤ C * Real.exp (-c * (3 * acceptanceNorming 7 / 7) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeHeight_tail_bounds
    acceptanceBinary_stableDomain (δ := 3 / 2) (by norm_num) (by norm_num)
  have ha : 0 < acceptanceNorming 7 := acceptanceBinary_stableDomain.pos _ (by norm_num)
  have h2 := htail 7 (2 * acceptanceNorming 7 / 7) acceptance_sizeSeven_mass_ne_zero (by positivity)
  have h3 := htail 7 (3 * acceptanceNorming 7 / 7) acceptance_sizeSeven_mass_ne_zero (by positivity)
  norm_num only [Nat.cast_ofNat] at h2 h3
  rw [show 2 * acceptanceNorming 7 / 7 * 7 / acceptanceNorming 7 = 2 by field_simp,
    binarySeven_height_masses.1] at h2
  rw [show 3 * acceptanceNorming 7 / 7 * 7 / acceptanceNorming 7 = 3 by field_simp,
    binarySeven_height_masses.2.1] at h3
  exact ⟨C, c, hC, hc, h2, h3⟩

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    1 / 5 ≤ C * Real.exp (-c * (7 / (2 * acceptanceNorming 7)) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeHeight_lowerTail_bounds
    acceptanceBinary_stableDomain (γ := 3 / 2) (by norm_num) (by norm_num)
  have ha : 0 < acceptanceNorming 7 := acceptanceBinary_stableDomain.pos _ (by norm_num)
  have hp := htail 7 (7 / (2 * acceptanceNorming 7)) (by norm_num)
    acceptance_sizeSeven_mass_ne_zero (by positivity)
  norm_num only [Nat.cast_ofNat] at hp
  rw [show 7 / (7 / (2 * acceptanceNorming 7) * acceptanceNorming 7) = 2 by field_simp,
    binarySeven_height_masses.2.2] at hp
  exact ⟨C, c, hC, hc, hp⟩

example : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    4 / 5 ≤ C * Real.exp (-c * (2 * acceptanceNorming 7 / 7) ^ (3 / 2 : ℝ)) ∧
    1 ≤ C * Real.exp (-c * (acceptanceNorming 7 / 4) ^ (3 / 2 : ℝ)) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeWidth_lowerTail_bounds
    acceptanceBinary_stableDomain (δ := 3 / 2) (by norm_num) (by norm_num)
  have ha : 0 < acceptanceNorming 7 := acceptanceBinary_stableDomain.pos _ (by norm_num)
  have h1 := htail 7 (2 * acceptanceNorming 7 / 7) acceptance_sizeSeven_mass_ne_zero (by positivity)
  have h2 := htail 7 (acceptanceNorming 7 / 4) acceptance_sizeSeven_mass_ne_zero (by positivity)
  rw [show acceptanceNorming 7 / (2 * acceptanceNorming 7 / 7) = 7 / 2 by field_simp,
    binarySeven_width_masses.1] at h1
  rw [show acceptanceNorming 7 / (acceptanceNorming 7 / 4) = 4 by field_simp,
    binarySeven_width_masses.2] at h2
  exact ⟨C, c, hC, hc, h1, h2⟩

end BGWTest.OffSpineHeightTailNarrow
