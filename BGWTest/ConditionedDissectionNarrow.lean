/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.TreeDissection
import BGW.Laminations.BrownianWalkApproximation
import BGW.Laminations.ConditionedDissection

/-! # Narrow checks for conditioned dissection coding and laws -/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Attraction
open BGW.LocallyFinite hiding leafCountEvent
open BGW.StableTrees.LeafConditioning
open BGW.Combinatorics.Dissection
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations

noncomputable section

private local instance : MeasurableSpace PlaneTree := ⊤

/-- One half on the clockwise boundary clock. -/
private def acceptanceHalf : unitInterval := ⟨1 / 2, by norm_num⟩

/-- One third on the clockwise boundary clock. -/
private def acceptanceThird : unitInterval := ⟨1 / 3, by norm_num⟩

/-- Two thirds on the clockwise boundary clock. -/
private def acceptanceTwoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

/-- The two-leaf full binary tree dual to the empty triangle dissection. -/
private def acceptanceTriangle : PlaneTree :=
  PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]


private theorem chord_reverse (a b : unitInterval) : chord b a = chord a b := by
  simp only [chord, segment_symm ℝ (boundaryPoint b : ℂ) (boundaryPoint a : ℂ)]

private theorem zero_chord_subset (a : unitInterval) : chord 0 0 ⊆ chord 0 a := by
  intro z hz
  have hz' : z = boundaryPoint 0 := Subtype.ext (by simpa [chord] using hz)
  rw [hz']
  exact left_mem_segment ℝ _ _

private theorem leaf_walk_relation :
    walkChordRelation [-1] = {(0, acceptanceHalf), (acceptanceHalf, 0)} := by
  have h0 : excursionLeafTime [-1] 0 = 0 := by
    apply Subtype.ext
    norm_num [coe_excursionLeafTime, excursionLeafCount]
  have h1 : excursionLeafTime [-1] 1 = acceptanceHalf := by
    apply Subtype.ext
    norm_num [coe_excursionLeafTime, excursionLeafCount, acceptanceHalf]
  ext p
  constructor
  · rintro ⟨l, m, hlm, hm, -, hp⟩
    have hl : l = 0 := by change m ≤ 1 at hm; omega
    have hm' : m = 1 := by change m ≤ 1 at hm; omega
    subst l
    subst m
    simpa [h0, h1] using hp
  · intro hp
    refine ⟨0, 1, by decide, by decide, ?_, ?_⟩
    · refine ⟨by decide, by decide, fun j _ hj => ?_⟩
      have : j = 0 := by omega
      subst j
      decide
    · simpa [h0, h1] using hp

/-- Diameter fallback test. -/
private theorem acceptance_leaf_diameter :
    (treeDissection PlaneTree.leaf : Set ClosedDisk) = chord 0 acceptanceHalf := by
  rw [treeDissection_leaf, coe_walkCompacts, leaf_walk_relation]
  ext z
  simp only [codedSet, mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact zero_chord_subset _ hz
    · rcases hp with rfl | rfl
      · exact hz
      · rwa [chord_reverse] at hz
  · intro hz
    exact Or.inr ⟨_, Or.inl rfl, hz⟩


private theorem triangle_walk_relation :
    walkChordRelation [1, -1, -1] =
      {(0, acceptanceTwoThirds), (acceptanceTwoThirds, 0), (0, acceptanceThird),
        (acceptanceThird, 0), (acceptanceThird, acceptanceTwoThirds),
        (acceptanceTwoThirds, acceptanceThird)} := by
  let w : List ℤ := [1, -1, -1]
  have h0 : excursionLeafTime w 0 = 0 := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount]
  have h1 : excursionLeafTime w 1 = 0 := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount]
  have h2 : excursionLeafTime w 2 = acceptanceThird := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount, acceptanceThird]
  have h3 : excursionLeafTime w 3 = acceptanceTwoThirds := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount, acceptanceTwoThirds]
  have h03 : IsLevelSuccessor w 0 3 := by
    refine ⟨by decide, by decide, fun j _ hj => ?_⟩
    interval_cases j <;> decide
  have h12 : IsLevelSuccessor w 1 2 := by
    refine ⟨by decide, by decide, fun j hj hj' => ?_⟩
    interval_cases j
    decide
  have h23 : IsLevelSuccessor w 2 3 := by
    refine ⟨by decide, by decide, fun j hj hj' => ?_⟩
    interval_cases j
    decide
  change walkChordRelation w = _
  ext p
  constructor
  · rintro ⟨l, m, hlm, hm, h, hp⟩
    change m ≤ 3 at hm
    have hpref := h.2.1
    interval_cases m <;> interval_cases l <;>
      norm_num [w] at hpref <;> simp_all [mem_insert_iff] <;> tauto
  · intro hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h | h
    · exact ⟨0, 3, by decide, by decide, h03, Or.inl (by simpa [h0, h3] using h)⟩
    · exact ⟨0, 3, by decide, by decide, h03, Or.inr (by simpa [h0, h3] using h)⟩
    · exact ⟨1, 2, by decide, by decide, h12, Or.inl (by simpa [h1, h2] using h)⟩
    · exact ⟨1, 2, by decide, by decide, h12, Or.inr (by simpa [h1, h2] using h)⟩
    · exact ⟨2, 3, by decide, by decide, h23, Or.inl (by simpa [h2, h3] using h)⟩
    · exact ⟨2, 3, by decide, by decide, h23, Or.inr (by simpa [h2, h3] using h)⟩

/-- Two-leaf triangle test, with clockwise denominator three. -/
private theorem acceptance_triangle :
    (treeDissection acceptanceTriangle : Set ClosedDisk) =
      chord 0 acceptanceThird ∪ chord acceptanceThird acceptanceTwoThirds ∪
        chord acceptanceTwoThirds 0 := by
  rw [← walkCompacts_eq_treeDissection, coe_walkCompacts,
    show acceptanceTriangle.increments = [1, -1, -1] by decide, triangle_walk_relation]
  ext z
  simp only [codedSet, mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl (Or.inl (zero_chord_subset _ hz))
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (by rwa [chord_reverse acceptanceTwoThirds 0] at hz)
    · exact Or.inr hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inl (Or.inl (by rwa [chord_reverse] at hz))
    · exact Or.inl (Or.inr hz)
    · exact Or.inl (Or.inr (by rwa [chord_reverse] at hz))
  · rintro ((hz | hz) | hz)
    · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inl rfl)), hz⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hz⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl rfl), hz⟩

/-- The unary tree genuinely participates in compact coding: its word contains zero and its
successor compact still agrees with its direct dissection. -/
private theorem acceptance_unary_word :
    0 ∈ (PlaneTree.node [PlaneTree.leaf]).increments ∧
      walkCompacts (PlaneTree.node [PlaneTree.leaf]).increments =
        treeDissection (PlaneTree.node [PlaneTree.leaf]) := by
  exact ⟨by decide, walkCompacts_eq_treeDissection _⟩

private theorem unary_walk_relation :
    walkChordRelation [0, -1] = {(0, acceptanceHalf), (acceptanceHalf, 0)} := by
  let w : List ℤ := [0, -1]
  have h0 : excursionLeafTime w 0 = 0 := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount]
  have h1 : excursionLeafTime w 1 = 0 := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount]
  have h2 : excursionLeafTime w 2 = acceptanceHalf := by
    apply Subtype.ext
    norm_num [w, coe_excursionLeafTime, excursionLeafCount, acceptanceHalf]
  have h02 : IsLevelSuccessor w 0 2 := by
    refine ⟨by decide, by decide, fun j _ hj => ?_⟩
    interval_cases j <;> decide
  have h12 : IsLevelSuccessor w 1 2 := by
    refine ⟨by decide, by decide, fun j _ hj => ?_⟩
    interval_cases j
    decide
  change walkChordRelation w = _
  ext p
  constructor
  · rintro ⟨l, m, hlm, hm, h, hp⟩
    change m ≤ 2 at hm
    have hpref := h.2.1
    interval_cases m <;> interval_cases l <;>
      norm_num [w] at hpref <;> simp_all [mem_insert_iff]
  · intro hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with h | h
    · exact ⟨0, 2, by decide, by decide, h02, Or.inl (by simpa [h0, h2] using h)⟩
    · exact ⟨0, 2, by decide, by decide, h02, Or.inr (by simpa [h0, h2] using h)⟩

/-- The one-leaf unary tree also codes the diameter, through its `[0, -1]` successor relation. -/
private theorem acceptance_unary_diameter :
    (treeDissection (PlaneTree.node [PlaneTree.leaf]) : Set ClosedDisk) =
      chord 0 acceptanceHalf := by
  rw [← walkCompacts_eq_treeDissection, coe_walkCompacts,
    show (PlaneTree.node [PlaneTree.leaf]).increments = [0, -1] by decide,
    unary_walk_relation]
  ext z
  simp only [codedSet, mem_union, mem_iUnion, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact zero_chord_subset _ hz
    · rcases hp with rfl | rfl
      · exact hz
      · rwa [chord_reverse] at hz
  · intro hz
    exact Or.inr ⟨_, Or.inl rfl, hz⟩

/-- Fair binary offspring law supported on zero and two. -/
private def acceptanceBinaryLaw : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

private theorem acceptanceBinary_mass (j : ℕ) : acceptanceBinaryLaw j =
    if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
  cases j with
  | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
  | succ j =>
    cases j with
    | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
      | succ j => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]

/-- Fair binary criticality, proved by the finite-support expectation computation. -/
private theorem acceptanceBinary_critical : IsCritical acceptanceBinaryLaw := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryLaw k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [acceptanceBinary_mass]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [acceptanceBinary_mass, hk0, hk2]

/-- The fair binary law is nondegenerate as an offspring law. -/
private theorem acceptanceBinary_nondegenerate : acceptanceBinaryLaw 1 ≠ 1 := by
  simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]

/-- There are no unary vertices under fair binary offspring. -/
private theorem acceptanceBinary_noUnary : acceptanceBinaryLaw 1 = 0 := by
  simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]

/-- The offspring variance is one, whereas the normalized Gaussian limit has variance two. The
attraction premise follows from the finite-variance stable-domain recipe after checking
`MemLp (fun j => (j : ℝ)) 2`. -/
private theorem acceptanceBinary_realAttraction :
    IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryLaw) 2
      (norming (stepLaw acceptanceBinaryLaw) 2) := by
  have hmem : MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryLaw.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := acceptanceBinaryLaw)] with k hk
    have hk2 : k ≤ 2 := by
      by_contra h
      apply hk
      simp [acceptanceBinary_mass, show k ≠ 0 by omega, show k ≠ 2 by omega]
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk2
  exact (Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
    acceptanceBinary_nondegenerate hmem).isRealStableAttracted


private def binaryComb : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [PlaneTree.leaf, binaryComb k]

private theorem binaryComb_leaves (k : ℕ) : (binaryComb k).degreeCount 0 = k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (PlaneTree.node [PlaneTree.leaf, binaryComb k]).degrees.count 0 = k + 1 + 1
    change (binaryComb k).degrees.count 0 = k + 1 at ih
    simp [PlaneTree.degrees_node, PlaneTree.leaf, ih, Nat.add_comm]

private theorem binaryComb_weight_ne_zero (k : ℕ) :
    PlaneTree.weight (fun n => acceptanceBinaryLaw n) (binaryComb k) ≠ 0 := by
  have hleaf : acceptanceBinaryLaw 0 ≠ 0 := by
    simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
  have htwo : acceptanceBinaryLaw 2 ≠ 0 := by
    simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
  induction k with
  | zero => simpa [binaryComb] using hleaf
  | succ k ih => simpa [binaryComb, PlaneTree.weight_node, htwo, hleaf] using ih

/-- Every positive leaf count is admissible for fair binary offspring. -/
private theorem acceptanceBinary_leafAdmissible (k : ℕ) :
    LeafAdmissible acceptanceBinaryLaw (k + 1) := by
  intro hzero
  have hsub : {(binaryComb k).toLocallyFinite} ⊆ leafCountEvent (k + 1) :=
    singleton_subset_iff.mpr ⟨binaryComb k, rfl, binaryComb_leaves k⟩
  have h := measure_mono (μ := bienaymeLaw acceptanceBinaryLaw.toMeasure) hsub
  rw [hzero, bienaymeLaw_toLocallyFinite] at h
  exact binaryComb_weight_ne_zero k (by
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using
      le_antisymm h bot_le)

/-- Fair binary Brownian probability-law test with `q k = k + 1`. -/
private theorem acceptance_fairBinary_brownian :
    Tendsto (fun k => leafConditionedDissectionLaw acceptanceBinaryLaw (k + 1)) atTop
      (𝓝 brownianTriangulationLaw) := by
  exact tendsto_leafConditionedDissectionLaw_brownian acceptanceBinary_critical
    acceptanceBinary_noUnary acceptanceBinary_realAttraction
    (tendsto_add_atTop_nat 1) acceptanceBinary_leafAdmissible


private theorem triangle_no_diagonal (e : Sym2 (Fin (2 + 1))) : ¬ IsDiagonal e := by
  induction e using Sym2.ind with
  | h a b =>
    fin_cases a <;> fin_cases b <;> rintro ⟨hdiag, hboundary⟩
    all_goals first
      | exact hdiag (Sym2.mk_isDiag_iff.mpr rfl)
      | exact hboundary ⟨0, by rw [boundarySide, Sym2.eq_iff]; decide⟩
      | exact hboundary ⟨1, by rw [boundarySide, Sym2.eq_iff]; decide⟩
      | exact hboundary ⟨2, by rw [boundarySide, Sym2.eq_iff]; decide⟩

private local instance : Subsingleton (PolygonDissection 2) where
  allEq D E := by
    apply PolygonDissection.ext
    ext e
    exact iff_of_false (fun h => triangle_no_diagonal e (D.isDiagonal e h))
      (fun h => triangle_no_diagonal e (E.isDiagonal e h))

/-- The fair-binary two-leaf fibre consists only of the full binary triangle, so its singleton
conditioned mass is one. This exercises both the geometric Boltzmann formula and non-vacuity. -/
private theorem acceptance_fairBinary_triangle_singleton :
    (leafConditionedDissectionLaw acceptanceBinaryLaw 2 :
      Measure (NonemptyCompacts ClosedDisk)) {treeDissection acceptanceTriangle} = 1 := by
  have hadm : LeafAdmissible acceptanceBinaryLaw 2 := acceptanceBinary_leafAdmissible 1
  obtain ⟨D, hD, _⟩ := treeDissection_exists_polygonDissection (by decide : 2 ≤ 2)
    (t := acceptanceTriangle) (by decide) (by decide)
  rw [← hD, leafConditionedDissectionLaw_apply_singleton_boltzmann
    (by decide) hadm acceptanceBinary_noUnary]
  have hZ : polygonBoltzmannNormalizer acceptanceBinaryLaw 2 =
      polygonBoltzmannWeight acceptanceBinaryLaw D := by
    unfold polygonBoltzmannNormalizer
    classical
    exact Fintype.sum_eq_single D (fun E h => (h (Subsingleton.elim E D)).elim)
  rw [← hZ]
  have hmass := bienaymeLaw_leafCountEvent_eq (by decide : 2 ≤ 2) acceptanceBinary_noUnary
  have hnz : polygonBoltzmannNormalizer acceptanceBinaryLaw 2 ≠ 0 := fun h => hadm
    (by rw [hmass, h, mul_zero])
  have htop : polygonBoltzmannNormalizer acceptanceBinaryLaw 2 ≠ ⊤ := by
    intro h
    have hleaf : acceptanceBinaryLaw 0 ^ 2 ≠ 0 := fun h => hadm
      (by rw [hmass, h, zero_mul])
    exact measure_ne_top (bienaymeLaw acceptanceBinaryLaw.toMeasure) (leafCountEvent 2)
      (by rw [hmass, h, ENNReal.mul_top hleaf])
  exact ENNReal.div_self hnz htop

/-- Retained observed stable test at `θ = 3/2`. This generic consumer does not construct a
concrete stable-attraction witness. -/
private theorem acceptance_observed_threeHalves
    {μ : PMF ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) (3 / 2) B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    letI : MeasurableSpace PlaneTree := ⊤
    ∃ (B' : ℕ → ℝ) (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ n, 0 < B' n) ∧ (∀ᶠ n in atTop, B n = B' n) ∧
      (∀ n, Measurable (T n)) ∧ Measurable Z ∧
      (∀ n, Measure.map (T n) (volume : Measure unitInterval) =
        (((leafTreeLaw μ (q n)).map toPlaneTree : ProbabilityMeasure PlaneTree) :
          Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) =
        (levyExcLaw (3 / 2) : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => walkCompacts (T n ω).increments) atTop
          (𝓝 (cadlagCompacts (Z ω)))) := by
  let _ : MeasurableSpace PlaneTree := ⊤
  obtain ⟨B', T, Z, hpos, heq, hT, hZ, hTlaw, hZlaw, hae⟩ :=
    exists_leafConditioned_walkCompacts_stable hc hne hB (by norm_num) hqtop hq
  exact ⟨B', T, Z, hpos, heq, hT, hZ, hTlaw, hZlaw, hae.mono fun _ h => h.2.2⟩

/-- Genuine probability-measure convergence at `θ = 3/2`, not merely pathwise convergence. The
no-unary premise implies nondegeneracy; this remains a generic rather than concrete consumer. -/
private theorem acceptance_law_threeHalves
    {μ : PMF ℕ} {B : ℕ → ℝ}
    (hc : IsCritical μ) (hμ1 : μ 1 = 0)
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) (3 / 2) B)
    {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, LeafAdmissible μ (q k)) :
    Tendsto (fun k => leafConditionedDissectionLaw μ (q k)) atTop
      (𝓝 (stableLaminationLaw (3 / 2))) := by
  exact tendsto_leafConditionedDissectionLaw_stable hc hμ1 hB (by norm_num) hqtop hq

end

end BGW.Laminations
