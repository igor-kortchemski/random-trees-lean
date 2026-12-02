/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.LeafCountCut
import BGW.StableTrees.LeafConditioning.ForestLeafTail

/-!
# Narrow leaf-count spine and forest-tail consumer

Depth-zero cutting checks, concrete critical full-binary and periodic laws, and applications of
one extracted pair of constants per law at every requested endpoint, including all diagonals.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators
open BGW BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees
open BGW.StableTrees.LeafConditioning

namespace BGWTest.LeafSpineForestNarrow

open BGW.Spine

private def pointZero : LeafPointedAtHeight 0 :=
  ⟨(PlaneTree.leaf, []), by simp, by simp⟩

private local instance pointZero_subsingleton : Subsingleton (LeafPointedAtHeight 0) := by
  constructor
  intro p q
  apply Subtype.ext
  have hpv : p.1.2 = [] := List.length_eq_zero_iff.mp p.2.2
  have hqv : q.1.2 = [] := List.length_eq_zero_iff.mp q.2.2
  apply Prod.ext
  · have hp := p.2.1
    have hq := q.2.1
    rw [hpv, isLeaf_nil_iff] at hp
    rw [hqv, isLeaf_nil_iff] at hq
    exact hp.trans hq.symm
  · exact hpv.trans hqv.symm

private theorem zero_cut_left (μ : PMF ℕ) (r : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' p : LeafPointedAtHeight 0,
      if p.1.1.degreeCount 0 = r + 1 then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) =
      if r = 0 then f 0 else 0 := by
  rw [tsum_eq_single pointZero]
  · have hleaf : PlaneTree.leaf.degreeCount 0 = 1 := by decide
    by_cases hr : r = 0
    · subst r
      simp [pointZero, pointedWeight, branchingOff, hleaf]
    · have hr' : 1 ≠ r + 1 := by omega
      simp [pointZero, hleaf, hr]
  · intro p hp
    exact (hp (Subsingleton.elim p pointZero)).elim

private theorem zero_cut_right (μ : PMF ℕ) (hμ : IsCritical μ) (r : ℕ)
    (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, spineBranchingLaw μ hμ 0 {j} * psi μ r j * f j) =
      psi μ r 0 * f 0 := by
  rw [spineBranchingLaw_zero]
  rw [tsum_eq_single 0]
  · simp
  · intro j hj
    by_cases hj0 : j = 0
    · exact (hj hj0).elim
    · simp [Measure.dirac_apply', hj0]

private theorem empty_psi_eq (μ : PMF ℕ) (hμ : IsCritical μ) (r : ℕ) :
    psi μ r 0 = if r = 0 then 1 else 0 := by
  have h := tsum_pointedWeight_leafCount_eq μ hμ 0 r (fun j => if j = 0 then 1 else 0)
  rw [tsum_eq_single pointZero] at h
  · rw [spineBranchingLaw_zero, tsum_eq_single 0] at h
    · have hleaf : PlaneTree.leaf.degreeCount 0 = 1 := by decide
      simp [pointZero, pointedWeight, branchingOff, hleaf] at h
      by_cases hr : r = 0
      · subst r
        simpa using h.symm
      · have hr' : 1 ≠ r + 1 := by omega
        simpa [hr, hr'] using h.symm
    · intro j hj
      by_cases hj0 : j = 0
      · exact (hj hj0).elim
      · simp [Measure.dirac_apply', hj0]
  · intro p hp
    exact (hp (Subsingleton.elim p pointZero)).elim

example (μ : PMF ℕ) (hμ : IsCritical μ) (f : ℕ → ℝ≥0∞) :
    (∑' p : LeafPointedAtHeight 0,
      if p.1.1.degreeCount 0 = 1 then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) = f 0 ∧
    (∑' j : ℕ, spineBranchingLaw μ hμ 0 {j} * psi μ 0 j * f j) = f 0 := by
  constructor
  · simpa using zero_cut_left μ 0 f
  · have h := zero_cut_right μ hμ 0 f
    rw [empty_psi_eq μ hμ] at h
    simpa using h

example (μ : PMF ℕ) (hμ : IsCritical μ) :
    (∑' p : LeafPointedAtHeight 0,
      if p.1.1.degreeCount 0 = 1 then pointedWeight μ p.1.1 p.1.2 else 0) = 1 ∧
    (∑' j : ℕ, spineBranchingLaw μ hμ 0 {j} * psi μ 0 j) = 1 := by
  constructor
  · simpa using zero_cut_left μ 0 (fun _ => 1)
  · have h := zero_cut_right μ hμ 0 (fun _ => 1)
    rw [empty_psi_eq μ hμ] at h
    simpa using h

example (μ : PMF ℕ) (hμ : IsCritical μ) :
    (∑' p : LeafPointedAtHeight 0,
      if p.1.1.degreeCount 0 = 1 then pointedWeight μ p.1.1 p.1.2 * 0 else 0) = 0 ∧
    (∑' j : ℕ, spineBranchingLaw μ hμ 0 {j} * psi μ 0 j * 0) = 0 := by
  constructor
  · simp
  · simp

example (μ : PMF ℕ) (hμ : IsCritical μ) {r : ℕ} (hr : 0 < r) :
    (∑' p : LeafPointedAtHeight 0,
      if p.1.1.degreeCount 0 = r + 1 then
        pointedWeight μ p.1.1 p.1.2 * 1 else 0) = 0 ∧
    (∑' j : ℕ, spineBranchingLaw μ hμ 0 {j} * psi μ r j) = 0 := by
  have hr0 : r ≠ 0 := by omega
  constructor
  · simpa [hr0] using zero_cut_left μ r (fun _ => 1)
  · have h := zero_cut_right μ hμ r (fun _ => 1)
    rw [empty_psi_eq μ hμ] at h
    simpa [hr0] using h


private noncomputable def binaryPMF : PMF ℕ :=
  PMF.ofFinset (fun k => if k = 0 ∨ k = 2 then 1 / 2 else 0) {0, 2}
    (by
      norm_num
      exact ENNReal.inv_two_add_inv_two)
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

private noncomputable def periodicPMF : PMF ℕ :=
  PMF.ofFinset (fun k => if k = 0 then 2 / 3 else if k = 3 then 1 / 3 else 0) {0, 3}
    (by
      norm_num
      calc
        (2 / 3 : ℝ≥0∞) + (3 : ℝ≥0∞)⁻¹ = 3 * (3 : ℝ≥0∞)⁻¹ := by
          simp only [div_eq_mul_inv]
          ring
        _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

private theorem binary_apply (k : ℕ) :
    binaryPMF k = if k = 0 ∨ k = 2 then 1 / 2 else 0 := rfl

private theorem periodic_apply (k : ℕ) :
    periodicPMF k = if k = 0 then 2 / 3 else if k = 3 then 1 / 3 else 0 := rfl

private theorem binary_critical : IsCritical binaryPMF := by
  unfold IsCritical
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [binary_apply]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [binary_apply, hk.1, hk.2]

private theorem periodic_critical : IsCritical periodicPMF := by
  unfold IsCritical
  rw [tsum_eq_sum (s := ({0, 3} : Finset ℕ))]
  · norm_num [periodic_apply]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [periodic_apply, hk.1, hk.2]

private theorem binary_mean : offspringMean binaryPMF.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one binaryPMF).mp binary_critical

private theorem periodic_mean : offspringMean periodicPMF.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one periodicPMF).mp periodic_critical

private theorem any_integrable_binary (f : ℕ → ℝ) : Integrable f binaryPMF.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · exact ENNReal.sum_lt_top.2 fun k _ =>
      ENNReal.mul_lt_top (by finiteness) (binaryPMF.apply_ne_top k).lt_top
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [binary_apply, hk.1, hk.2]

private theorem any_integrable_periodic (f : ℕ → ℝ) : Integrable f periodicPMF.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := ({0, 3} : Finset ℕ))]
  · exact ENNReal.sum_lt_top.2 fun k _ =>
      ENNReal.mul_lt_top (by finiteness) (periodicPMF.apply_ne_top k).lt_top
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [periodic_apply, hk.1, hk.2]

private theorem binary_exp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun k : ℕ => Real.exp (t * k)) binaryPMF.toMeasure :=
  ⟨1, zero_lt_one, any_integrable_binary _⟩

private theorem periodic_exp : ∃ t : ℝ, 0 < t ∧
    Integrable (fun k : ℕ => Real.exp (t * k)) periodicPMF.toMeasure :=
  ⟨1, zero_lt_one, any_integrable_periodic _⟩

private noncomputable def binaryConstants : ℝ × ℝ :=
  let h := psi_le_exp_neg_div_sqrt binaryPMF binary_mean (by rfl) binary_exp
  ⟨h.choose, h.choose_spec.choose⟩

private theorem binaryConstants_spec : 0 < binaryConstants.1 ∧ 0 < binaryConstants.2 ∧
    ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → (psi binaryPMF r j).toReal ≤
      binaryConstants.1 * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-binaryConstants.2 * j / Real.sqrt r) :=
  (psi_le_exp_neg_div_sqrt binaryPMF binary_mean (by rfl) binary_exp).choose_spec.choose_spec

private noncomputable def periodicConstants : ℝ × ℝ :=
  let h := psi_le_exp_neg_div_sqrt periodicPMF periodic_mean (by rfl) periodic_exp
  ⟨h.choose, h.choose_spec.choose⟩

private theorem periodicConstants_spec : 0 < periodicConstants.1 ∧ 0 < periodicConstants.2 ∧
    ∀ r j : ℕ, 1 ≤ r → 1 ≤ j → (psi periodicPMF r j).toReal ≤
      periodicConstants.1 * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
        Real.exp (-periodicConstants.2 * j / Real.sqrt r) :=
  (psi_le_exp_neg_div_sqrt periodicPMF periodic_mean (by rfl) periodic_exp).choose_spec.choose_spec

example (r j : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) : (psi binaryPMF r j).toReal ≤
    binaryConstants.1 * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 * j / Real.sqrt r) :=
  binaryConstants_spec.2.2 r j hr hj

example (r : ℕ) (hr : 1 ≤ r) : (psi binaryPMF r r).toReal ≤
    binaryConstants.1 * r * (r : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 * r / Real.sqrt r) :=
  binaryConstants_spec.2.2 r r hr hr

example : (psi binaryPMF 1 2).toReal ≤
    binaryConstants.1 * 2 * (1 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 * 2 / Real.sqrt 1) := by
  simpa using binaryConstants_spec.2.2 1 2 le_rfl (by norm_num)

example (r j : ℕ) (hr : 1 ≤ r) (hj : 1 ≤ j) : (psi periodicPMF r j).toReal ≤
    periodicConstants.1 * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 * j / Real.sqrt r) :=
  periodicConstants_spec.2.2 r j hr hj

example (r : ℕ) (hr : 1 ≤ r) : (psi periodicPMF r r).toReal ≤
    periodicConstants.1 * r * (r : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 * r / Real.sqrt r) :=
  periodicConstants_spec.2.2 r r hr hr

example : (psi periodicPMF 3 1).toReal ≤
    periodicConstants.1 * (3 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 / Real.sqrt 3) := by
  simpa using periodicConstants_spec.2.2 3 1 (by norm_num) le_rfl

example : (psi periodicPMF 1 2).toReal ≤
    periodicConstants.1 * 2 * (1 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 * 2 / Real.sqrt 1) := by
  simpa using periodicConstants_spec.2.2 1 2 le_rfl (by norm_num)


private theorem degreeCount_node_list (ts : List PlaneTree) :
    (PlaneTree.node ts).degreeCount 0 = (if ts.length = 0 then 1 else 0) +
      (ts.map fun t => t.degreeCount 0).sum := by
  have hc (us : List PlaneTree) : List.count 0 (List.map PlaneTree.degrees us).flatten =
      (us.map fun t => List.count 0 t.degrees).sum := by
    induction us with
    | nil => simp
    | cons u us ih => simp [List.count_append, ih]
  simp only [PlaneTree.degreeCount, PlaneTree.degrees_node, List.count_cons, hc]
  by_cases hlen : ts.length = 0
  · have hts : ts = [] := List.length_eq_zero_iff.mp hlen
    subst ts
    simp
  · simp [hlen]

private theorem degreeCount_pos (t : PlaneTree) : 0 < t.degreeCount 0 := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => simp [degreeCount_node_list]
    | cons s ss =>
      rw [degreeCount_node_list]
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.map_cons,
        List.sum_cons]
      have hs := ih s (by simp)
      omega

private theorem tree_eq_leaf_of_one_leaf_weight (μ : PMF ℕ) (hμ1 : μ 1 = 0) (t : PlaneTree)
    (hc : t.degreeCount 0 = 1) (hw : weight μ t ≠ 0) : t = PlaneTree.leaf := by
  have hu : t.degreeCount 1 = 0 := by
    by_contra hn
    have hmem : 1 ∈ t.degrees := List.count_pos_iff.mp (Nat.pos_of_ne_zero hn)
    exact hw ((weight_eq_zero_iff μ t).2 ⟨1, hmem, hμ1⟩)
  have hs := size_add_one_le_two_mul_degreeCount_zero t hu
  rw [hc] at hs
  have hsz : t.size = 1 := by have := size_pos t; omega
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons u us =>
      rw [size_node] at hsz
      simp only [List.map_cons, List.sum_cons] at hsz
      have := size_pos u
      omega

private lemma root_data (μ : PMF ℕ) (t : PlaneTree) (n : ℕ) (hn : n ≠ 1)
    (hc : t.degreeCount 0 = n) (hw : weight μ t ≠ 0) :
    ∃ ts : List PlaneTree, t = PlaneTree.node ts ∧ ts.length ≠ 0 ∧ μ ts.length ≠ 0 ∧
      (∀ u ∈ ts, weight μ u ≠ 0) ∧ (ts.map fun u => u.degreeCount 0).sum = n := by
  cases t with
  | node ts =>
    have hts : ts.length ≠ 0 := by
      intro hlen
      have hnil : ts = [] := List.length_eq_zero_iff.mp hlen
      subst ts
      simp only [degreeCount_node_list, List.length_nil, ite_true, List.map_nil, List.sum_nil,
        add_zero] at hc
      exact hn hc.symm
    have hroot : μ ts.length ≠ 0 := by
      intro hz
      apply hw
      simp [weight_node, hz]
    have hchild : ∀ u ∈ ts, weight μ u ≠ 0 := by
      intro u hu hz
      apply hw
      simp only [weight_node, mul_eq_zero]
      right
      rw [List.prod_eq_zero_iff]
      exact List.mem_map.mpr ⟨u, hu, hz⟩
    refine ⟨ts, rfl, hts, hroot, hchild, ?_⟩
    rw [degreeCount_node_list, ite_eq_right hts, zero_add] at hc
    simpa using hc

private theorem eq_cherry_of_binary_two (t : PlaneTree) (hc : t.degreeCount 0 = 2)
    (hw : weight binaryPMF t ≠ 0) : t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf] := by
  obtain ⟨ts, ht, hlen, hroot, hchild, hsum⟩ := root_data binaryPMF t 2 (by decide) hc hw
  have hallowed : ts.length = 0 ∨ ts.length = 2 := by
    by_cases h0 : ts.length = 0
    · exact Or.inl h0
    by_cases h2 : ts.length = 2
    · exact Or.inr h2
    exfalso
    apply hroot
    simp [binary_apply, h0, h2]
  have hlen2 : ts.length = 2 := hallowed.resolve_left hlen
  obtain ⟨u, v, hts⟩ := List.length_eq_two.mp hlen2
  subst ts
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have hu := degreeCount_pos u
  have hv := degreeCount_pos v
  have hu1 : u.degreeCount 0 = 1 := by omega
  have hv1 : v.degreeCount 0 = 1 := by omega
  have hu0 := hchild u (by simp)
  have hv0 := hchild v (by simp)
  rw [tree_eq_leaf_of_one_leaf_weight binaryPMF (by rfl) u hu1 hu0,
    tree_eq_leaf_of_one_leaf_weight binaryPMF (by rfl) v hv1 hv0] at ht
  exact ht

private theorem not_periodic_two (t : PlaneTree) (hc : t.degreeCount 0 = 2) :
    weight periodicPMF t = 0 := by
  by_contra hw
  obtain ⟨ts, ht, hlen, hroot, hchild, hsum⟩ := root_data periodicPMF t 2 (by decide) hc hw
  have hallowed : ts.length = 0 ∨ ts.length = 3 := by
    by_cases h0 : ts.length = 0
    · exact Or.inl h0
    by_cases h3 : ts.length = 3
    · exact Or.inr h3
    exfalso
    apply hroot
    simp [periodic_apply, h0, h3]
  have hlen3 : ts.length = 3 := hallowed.resolve_left hlen
  have hpos : ∀ u ∈ ts, 0 < u.degreeCount 0 := fun u _ => degreeCount_pos u
  have hle : (ts.map fun u => u.degreeCount 0).length ≤
      (ts.map fun u => u.degreeCount 0).sum := by
    apply List.length_le_sum_of_one_le
    intro m hm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
    exact hpos u hu
  simp only [List.length_map] at hle
  rw [hlen3, hsum] at hle
  omega

private theorem eq_ternary_of_periodic_three (t : PlaneTree) (hc : t.degreeCount 0 = 3)
    (hw : weight periodicPMF t ≠ 0) :
    t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf] := by
  obtain ⟨ts, ht, hlen, hroot, hchild, hsum⟩ := root_data periodicPMF t 3 (by decide) hc hw
  have hallowed : ts.length = 0 ∨ ts.length = 3 := by
    by_cases h0 : ts.length = 0
    · exact Or.inl h0
    by_cases h3 : ts.length = 3
    · exact Or.inr h3
    exfalso
    apply hroot
    simp [periodic_apply, h0, h3]
  have hlen3 : ts.length = 3 := hallowed.resolve_left hlen
  obtain ⟨u, v, w, hts⟩ := List.length_eq_three.mp hlen3
  subst ts
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  have hu := degreeCount_pos u
  have hv := degreeCount_pos v
  have hw' := degreeCount_pos w
  have hu1 : u.degreeCount 0 = 1 := by omega
  have hv1 : v.degreeCount 0 = 1 := by omega
  have hw1 : w.degreeCount 0 = 1 := by omega
  have hu0 := hchild u (by simp)
  have hv0 := hchild v (by simp)
  have hw0 := hchild w (by simp)
  rw [tree_eq_leaf_of_one_leaf_weight periodicPMF (by rfl) u hu1 hu0,
    tree_eq_leaf_of_one_leaf_weight periodicPMF (by rfl) v hv1 hv0,
    tree_eq_leaf_of_one_leaf_weight periodicPMF (by rfl) w hw1 hw0] at ht
  exact ht

private lemma forestEvent_weight (μ : PMF ℕ) (j p n : ℕ) :
    forestLaw μ j (forestEvent j p n) = ∑' ts : Fin j → PlaneTree,
      if (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n) then
        ∏ i, weight μ (ts i) else 0 := by
  let toLF : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
    fun ts i => (ts i).toLocallyFinite
  have hinj : Function.Injective toLF := by
    intro ts us h
    funext i
    exact PlaneTree.toLocallyFinite_injective (congrFun h i)
  let good : Set (Fin j → PlaneTree) :=
    {ts | (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n)}
  have hevent : forestEvent j p n =
      ⋃ ts : good, ({toLF ts.1} : Set (Fin j → LocallyFinite.Tree)) := by
    ext F
    constructor
    · rintro ⟨ts, hp, hn, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨ts, hp, hn⟩, rfl⟩
    · intro hF
      obtain ⟨⟨ts, hp, hn⟩, rfl⟩ := Set.mem_iUnion.mp hF
      exact ⟨ts, hp, hn, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun ts : good =>
      ({toLF ts.1} : Set (Fin j → LocallyFinite.Tree))) := by
    intro ts us hne
    apply Set.disjoint_singleton.mpr
    intro heq
    apply hne
    apply Subtype.ext
    exact hinj heq
  calc
    forestLaw μ j (forestEvent j p n) = ∑' ts : good, forestLaw μ j {toLF ts.1} := by
      rw [hevent, measure_iUnion hdisj (fun _ => measurableSet_singleton _)]
    _ = ∑' ts : good, ∏ i, weight μ (ts.1 i) := by
      apply tsum_congr
      intro ts
      rw [Measure.pi_singleton]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _), toLF] using
        LocallyFinite.bienaymeLaw_toLocallyFinite μ.toMeasure (ts.1 i)
    _ = ∑' ts : Fin j → PlaneTree,
        if (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n) then
          ∏ i, weight μ (ts i) else 0 := by
      rw [tsum_subtype good (fun ts => ∏ i, weight μ (ts i))]
      apply tsum_congr
      intro ts
      by_cases h : (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n) <;>
        simp [Set.indicator, good, h]


private lemma psi_vector_weight (μ : PMF ℕ) (j n : ℕ) :
    psi μ n j = ∑' ts : Fin j → PlaneTree,
      if ∑ i, (ts i).degreeCount 0 = n then ∏ i, weight μ (ts i) else 0 := by
  have hm (p : ℕ) : MeasurableSet (forestEvent j p n) := by
    let lift : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
      fun ts i => (ts i).toLocallyFinite
    have he : forestEvent j p n = lift ''
        {ts | (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n)} := by
      ext F
      constructor
      · rintro ⟨ts, hp, hn, rfl⟩
        exact ⟨ts, ⟨hp, hn⟩, rfl⟩
      · rintro ⟨ts, ⟨hp, hn⟩, rfl⟩
        exact ⟨ts, hp, hn, rfl⟩
    rw [he]
    exact (Set.to_countable _).image _ |>.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun p => forestEvent j p n) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro F hp hq
    obtain ⟨ts, hps, -, hF⟩ := hp
    obtain ⟨us, hqs, -, hG⟩ := hq
    have htu : ts = us := by
      funext i
      exact PlaneTree.toLocallyFinite_injective (congrFun (hF.symm.trans hG) i)
    subst us
    exact hpq (hps.symm.trans hqs)
  unfold psi forestLeafCountEvent
  rw [measure_iUnion hdisj hm]
  simp_rw [forestEvent_weight]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro ts
  by_cases hn : ∑ i, (ts i).degreeCount 0 = n
  · subst n
    rw [tsum_eq_single (∑ i, (ts i).size)]
    · simp
    · intro p hp
      have hne : (∑ i, (ts i).size) ≠ p := Ne.symm hp
      simp [hne]
  · simp only [hn, ite_false]
    apply ENNReal.tsum_eq_zero.mpr
    intro p
    simp only [and_false, ite_false]


private lemma psi_one_tree_sum (μ : PMF ℕ) (n : ℕ) :
    psi μ n 1 = ∑' t : PlaneTree, if t.degreeCount 0 = n then weight μ t else 0 := by
  rw [psi_vector_weight]
  let e := Equiv.funUnique (Fin 1) PlaneTree
  rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  simp [e]

private lemma psi_of_no_unary_impossible_below (μ : PMF ℕ) (r j : ℕ) (hrj : r < j) :
    psi μ r j = 0 := by
  rw [psi_vector_weight]
  apply ENNReal.tsum_eq_zero.mpr
  intro ts
  by_cases hs : ∑ i, (ts i).degreeCount 0 = r
  · exfalso
    have hle : (∑ _i : Fin j, 1) ≤ ∑ i, (ts i).degreeCount 0 := by
      apply Finset.sum_le_sum
      intro i _
      exact degreeCount_pos (ts i)
    have hj : j ≤ r := by
      calc
        j = ∑ _i : Fin j, 1 := by simp
        _ ≤ ∑ i, (ts i).degreeCount 0 := hle
        _ = r := hs
    exact (Nat.not_le_of_lt hrj) hj
  · simp [hs]

private lemma psi_binary_one_two : psi binaryPMF 1 2 = 0 :=
  psi_of_no_unary_impossible_below binaryPMF 1 2 (by decide)

private lemma eq_one_of_sum_eq_card {r : ℕ} {x : Fin r → ℕ}
    (hx : ∀ i, 1 ≤ x i) (hsum : ∑ i, x i = r) : ∀ i, x i = 1 := by
  have hz : ∑ j, (x j - 1) = 0 := by
    rw [Finset.sum_tsub_distrib _ (fun j _ => hx j)]
    simp [hsum]
  intro i
  have hi : x i - 1 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (Finset.mem_univ i)
  have hle : x i ≤ 1 := Nat.sub_eq_zero_iff_le.mp hi
  exact Nat.le_antisymm hle (hx i)

private theorem psi_of_no_unary_diagonal (μ : PMF ℕ) (hμ1 : μ 1 = 0) (r : ℕ) :
    psi μ r r = (μ 0) ^ r := by
  rw [psi_vector_weight]
  rw [tsum_eq_single (fun _ : Fin r => PlaneTree.leaf)]
  · have hleaf : PlaneTree.leaf.degreeCount 0 = 1 := by decide
    simp [hleaf]
  · intro ts hts
    by_cases hs : ∑ i, (ts i).degreeCount 0 = r
    · simp only [hs, ite_true]
      by_contra hw
      have hprod : ∏ i, weight μ (ts i) ≠ 0 := hw
      have hweight (i : Fin r) : weight μ (ts i) ≠ 0 := by
        intro hz
        exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      have hle (i : Fin r) : ts i = PlaneTree.leaf := by
        apply tree_eq_leaf_of_one_leaf_weight μ hμ1 _ _ (hweight i)
        exact eq_one_of_sum_eq_card (fun i => degreeCount_pos (ts i)) hs i
      exact hts (funext hle)
    · simp [hs]

private lemma inverse_mul_general (a b : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ :=
  ENNReal.mul_inv (Or.inl ha) (Or.inl hat)

private lemma inverse_mul_two (b : ℝ≥0∞) : ((2 : ℝ≥0∞) * b)⁻¹ = (2 : ℝ≥0∞)⁻¹ * b⁻¹ :=
  inverse_mul_general 2 b (by positivity) (by finiteness)

private lemma inverse_mul_three (b : ℝ≥0∞) : ((3 : ℝ≥0∞) * b)⁻¹ = (3 : ℝ≥0∞)⁻¹ * b⁻¹ :=
  inverse_mul_general 3 b (by positivity) (by finiteness)

private lemma inverse_two_two : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
  calc
    (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = (2 * 2)⁻¹ :=
      (inverse_mul_two 2).symm
    _ = 4⁻¹ := by norm_num

private lemma inverse_two_cube : (2 : ℝ≥0∞)⁻¹ * (2⁻¹ * 2⁻¹) = 8⁻¹ := by
  calc
    (2 : ℝ≥0∞)⁻¹ * (2⁻¹ * 2⁻¹) = (2 * (2 * 2))⁻¹ := by
      rw [inverse_mul_two (2 * 2), inverse_mul_two 2]
    _ = 8⁻¹ := by norm_num

private lemma inverse_three_three : (3 : ℝ≥0∞)⁻¹ * 3⁻¹ = 9⁻¹ := by
  calc
    (3 : ℝ≥0∞)⁻¹ * 3⁻¹ = (3 * 3)⁻¹ :=
      (inverse_mul_three 3).symm
    _ = 9⁻¹ := by norm_num

private lemma inverse_three_four :
    (81 : ℝ≥0∞)⁻¹ = 3⁻¹ * (3⁻¹ * (3⁻¹ * 3⁻¹)) := by
  calc
    (81 : ℝ≥0∞)⁻¹ = (3 * (3 * (3 * 3)))⁻¹ := by norm_num
    _ = _ := by
      rw [inverse_mul_three (3 * (3 * 3)), inverse_mul_three (3 * 3),
        inverse_mul_three 3]

private lemma psi_binary_one_one : psi binaryPMF 1 1 = 1 / 2 := by
  rw [psi_one_tree_sum, tsum_eq_single PlaneTree.leaf]
  · rw [ite_eq_left (by decide)]
    simp [binary_apply]
  · intro t ht
    by_cases hc : t.degreeCount 0 = 1
    · rw [ite_eq_left hc]
      by_contra hw
      exact ht (tree_eq_leaf_of_one_leaf_weight binaryPMF (by rfl) t hc hw)
    · simp [hc]

private lemma psi_binary_two_one : psi binaryPMF 2 1 = 1 / 8 := by
  rw [psi_one_tree_sum, tsum_eq_single (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf])]
  · rw [ite_eq_left (by decide)]
    norm_num [weight_node, binary_apply]
    exact inverse_two_cube
  · intro t ht
    by_cases hc : t.degreeCount 0 = 2
    · by_cases he : t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]
      · exact (ht he).elim
      · rw [ite_eq_left hc]
        by_contra hw
        exact he (eq_cherry_of_binary_two t hc hw)
    · simp [hc]


private lemma psi_periodic_two_one : psi periodicPMF 2 1 = 0 := by
  rw [psi_one_tree_sum]
  apply ENNReal.tsum_eq_zero.mpr
  intro t
  by_cases hc : t.degreeCount 0 = 2
  · simp [hc, not_periodic_two t hc]
  · simp [hc]

private lemma psi_periodic_three_one : psi periodicPMF 3 1 = 8 / 81 := by
  rw [psi_one_tree_sum]
  rw [tsum_eq_single (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf])]
  · rw [ite_eq_left (by decide)]
    norm_num [weight_node, periodic_apply, div_eq_mul_inv]
    rw [inverse_three_four]
    ring
  · intro t ht
    by_cases hc : t.degreeCount 0 = 3
    · by_cases he : t = PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]
      · exact (ht he).elim
      · rw [ite_eq_left hc]
        by_contra hw
        exact he (eq_ternary_of_periodic_three t hc hw)
    · simp [hc]

private lemma psi_periodic_diagonal (r : ℕ) : psi periodicPMF r r = (2 / 3) ^ r := by
  simpa [periodic_apply] using
    (psi_of_no_unary_diagonal periodicPMF (by rfl) r)

private lemma psi_periodic_two_two : psi periodicPMF 2 2 = 4 / 9 := by
  rw [psi_periodic_diagonal]
  norm_num [div_eq_mul_inv, pow_two]
  calc
    2 * (3 : ℝ≥0∞)⁻¹ * (2 * 3⁻¹) = 4 * (3⁻¹ * 3⁻¹) := by ring
    _ = 4 * 9⁻¹ := by rw [inverse_three_three]

private lemma psi_binary_diagonal (r : ℕ) : psi binaryPMF r r = (1 / 2) ^ r := by
  simpa [binary_apply] using
    (psi_of_no_unary_diagonal binaryPMF (by rfl) r)

private lemma psi_binary_two_two : psi binaryPMF 2 2 = 1 / 4 := by
  rw [psi_binary_diagonal]
  norm_num [div_eq_mul_inv, pow_two]
  exact inverse_two_two

example : psi binaryPMF 1 1 = 1 / 2 := psi_binary_one_one
example : psi binaryPMF 2 1 = 1 / 8 := psi_binary_two_one
example : psi binaryPMF 2 2 = 1 / 4 := psi_binary_two_two
example : psi binaryPMF 1 2 = 0 := psi_binary_one_two
example : psi periodicPMF 2 1 = 0 := psi_periodic_two_one
example : psi periodicPMF 3 1 = 8 / 81 := psi_periodic_three_one
example : psi periodicPMF 2 2 = 4 / 9 := psi_periodic_two_two
example (r : ℕ) : psi periodicPMF r r = (2 / 3) ^ r := psi_periodic_diagonal r

example : (1 / 2 : ℝ) ≤
    binaryConstants.1 * (1 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 / Real.sqrt 1) := by
  have h := binaryConstants_spec.2.2 1 1 le_rfl le_rfl
  rw [psi_binary_one_one] at h
  norm_num at h ⊢
  exact h

example : (1 / 8 : ℝ) ≤
    binaryConstants.1 * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 / Real.sqrt 2) := by
  have h := binaryConstants_spec.2.2 2 1 (by norm_num) le_rfl
  rw [psi_binary_two_one] at h
  norm_num at h ⊢
  exact h

example : (1 / 4 : ℝ) ≤
    binaryConstants.1 * 2 * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-binaryConstants.2 * 2 / Real.sqrt 2) := by
  have h := binaryConstants_spec.2.2 2 2 (by norm_num) (by norm_num)
  rw [psi_binary_two_two] at h
  norm_num at h ⊢
  exact h

example : (2 / 3 : ℝ) ≤
    periodicConstants.1 * (1 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 / Real.sqrt 1) := by
  have h := periodicConstants_spec.2.2 1 1 le_rfl le_rfl
  rw [psi_periodic_diagonal] at h
  norm_num at h ⊢
  exact h

example : (0 : ℝ) ≤
    periodicConstants.1 * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 / Real.sqrt 2) := by
  have h := periodicConstants_spec.2.2 2 1 (by norm_num) le_rfl
  rw [psi_periodic_two_one] at h
  norm_num at h ⊢
  exact h

example : (4 / 9 : ℝ) ≤
    periodicConstants.1 * 2 * (2 : ℝ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-periodicConstants.2 * 2 / Real.sqrt 2) := by
  have h := periodicConstants_spec.2.2 2 2 (by norm_num) (by norm_num)
  rw [psi_periodic_two_two] at h
  norm_num at h ⊢
  exact h

private noncomputable def leftCherryPoint : LeafPointedAtHeight 1 :=
  ⟨(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], [0]), by simp [IsLeaf, fringe?], by decide⟩

private noncomputable def rightCherryPoint : LeafPointedAtHeight 1 :=
  ⟨(PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], [1]), by simp [IsLeaf, fringe?], by decide⟩

private lemma pointed_binary_cherry (p : LeafPointedAtHeight 1)
    (hc : p.1.1.degreeCount 0 = 2) (hw : pointedWeight binaryPMF p.1.1 p.1.2 ≠ 0) :
    p.1 = (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], [0]) ∨
      p.1 = (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf], [1]) := by
  have hv : p.1.1.IsLeaf p.1.2 := p.2.1
  have hfull : weight binaryPMF p.1.1 ≠ 0 := by
    have h := weight_graft_eq binaryPMF hv (s := PlaneTree.leaf)
    rw [graft_fringe hv] at h
    rw [h]
    exact mul_ne_zero hw (by simp [binary_apply])
  have ht := eq_cherry_of_binary_two p.1.1 hc hfull
  obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp p.2.2
  have hvi : p.1.1.IsLeaf [i] := by simpa [hi] using hv
  rw [ht] at hvi
  cases hl : ([PlaneTree.leaf, PlaneTree.leaf] : List PlaneTree)[i]? with
  | none => simp [IsLeaf, fringe?, hl] at hvi
  | some t =>
    have hi2 := (List.getElem?_eq_some_iff.mp hl).1
    have hil : i < 2 := by simpa using hi2
    by_cases h0 : i = 0
    · left
      apply Prod.ext
      · exact ht
      · simp [hi, h0]
    by_cases h1 : i = 1
    · right
      apply Prod.ext
      · exact ht
      · simp [hi, h1]
    omega

private lemma binary_cherry_cases (p : LeafPointedAtHeight 1)
    (h : (if p.1.1.degreeCount 0 = 2 then
      pointedWeight binaryPMF p.1.1 p.1.2 *
        (if branchingOff p.1.1 p.1.2 = 1 then 1 else 0) else 0) ≠ 0) :
    p = leftCherryPoint ∨ p = rightCherryPoint := by
  have hc : p.1.1.degreeCount 0 = 2 := by
    by_contra hn
    exact h (by simp [hn])
  have hw : pointedWeight binaryPMF p.1.1 p.1.2 ≠ 0 := by
    by_contra hn
    exact h (by simp [hn])
  rcases pointed_binary_cherry p hc hw with hp | hp
  · exact Or.inl (Subtype.ext hp)
  · exact Or.inr (Subtype.ext hp)

private lemma binary_cut_one_left :
    (∑' p : LeafPointedAtHeight 1,
      if p.1.1.degreeCount 0 = 2 then
        pointedWeight binaryPMF p.1.1 p.1.2 *
          (if branchingOff p.1.1 p.1.2 = 1 then 1 else 0) else 0) = 1 / 2 := by
  classical
  rw [tsum_eq_sum (s := ({leftCherryPoint, rightCherryPoint} :
    Finset (LeafPointedAtHeight 1)))]
  · norm_num [leftCherryPoint, rightCherryPoint, pointedWeight, binary_apply,
      PlaneTree.degreeCount, PlaneTree.degrees_node, branchingOff, degreeAt, rootDegree]
    have hleaf : List.count 0 PlaneTree.leaf.degrees = 1 := by decide
    simp only [hleaf, ite_true]
    rw [← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  · intro p hp
    by_contra hn
    rcases binary_cherry_cases p hn with hp' | hp'
    · subst p
      simp at hp
    · subst p
      simp at hp

private lemma binary_spineLaw_one : spineBranchingLaw binaryPMF binary_critical 1 {1} = 1 := by
  have hmean : offspringMean binaryPMF.toMeasure = 1 := binary_mean
  unfold spineBranchingLaw
  dsimp only
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 1)]
  rw [← Measure.tsum_indicator_apply_singleton _ _ ((Set.to_countable _).measurableSet)]
  simp only [Measure.pi_singleton]
  rw [tsum_eq_single (fun _ : Fin 1 => 2)]
  · simp [Set.indicator, sizeBiased_apply, hmean, PMF.toMeasure_apply_singleton,
      binary_apply]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro x hx
    by_cases hx1 : ∑ i, (x i - 1) = 1
    · have hx2 : x = fun _ : Fin 1 => 2 := by
        funext i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        simpa using hx1
      exact (hx hx2).elim
    · simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
      rw [ite_eq_right hx1]

private lemma binary_cut_one_right :
    (∑' j : ℕ, spineBranchingLaw binaryPMF binary_critical 1 {j} *
      psi binaryPMF 1 j * (if j = 1 then 1 else 0)) = 1 / 2 := by
  rw [tsum_eq_single 1]
  · rw [binary_spineLaw_one, psi_binary_one_one]
    norm_num
  · intro j hj
    simp [hj]

example :
    (∑' p : LeafPointedAtHeight 1,
      if p.1.1.degreeCount 0 = 2 then
        pointedWeight binaryPMF p.1.1 p.1.2 *
          (if branchingOff p.1.1 p.1.2 = 1 then 1 else 0) else 0) = 1 / 2 ∧
    (∑' j : ℕ, spineBranchingLaw binaryPMF binary_critical 1 {j} *
      psi binaryPMF 1 j * (if j = 1 then 1 else 0)) = 1 / 2 :=
  ⟨binary_cut_one_left, binary_cut_one_right⟩

end BGWTest.LeafSpineForestNarrow
