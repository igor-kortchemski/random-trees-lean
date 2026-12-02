/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.StableTrees.Scalar.HeightTailCutting
public import BGW.StableTrees.Scalar.FiniteVariance
/-! # Narrow consumer tests for generation size-biasing and height-tail cutting -/
namespace BGWTest.HeightTailCuttingNarrow
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology
open BGW BGW.PlaneTree BGW.Spine BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar
open BGW.StableTrees.Survival
noncomputable section
example (μ : PMF ℕ) (hμ : IsCritical μ) (g : ℕ) :
    IsProbabilityMeasure (spineBranchingLaw μ hμ g) := by
  infer_instance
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
private theorem acceptance_inv_two_mul_two : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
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
private theorem acceptance_spineLaw_two_atom (m : ℕ) :
    spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2 {m} =
      ∑' x : Fin 2 → ℕ, if ∑ i, (x i - 1) = m then
        ∏ i, ((x i : ℝ≥0∞) * acceptanceBinaryPMF (x i)) else 0 := by classical
  have hm : offspringMean acceptanceBinaryPMF.toMeasure = 1 :=
    (isCritical_iff_offspringMean_eq_one acceptanceBinaryPMF).mp
      acceptanceBinaryPMF_isCritical
  unfold spineBranchingLaw; dsimp only
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m)]
  rw [← Measure.tsum_indicator_apply_singleton _ _ ((Set.to_countable _).measurableSet)]
  simp only [Measure.pi_singleton]; apply tsum_congr; intro x
  by_cases hx : ∑ i, (x i - 1) = m
  · have hxs : x ∈ (fun x : Fin 2 → ℕ => ∑ i, (x i - 1)) ⁻¹' {m} := hx
    rw [Set.indicator_of_mem hxs, ite_eq_left hx]
    simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      sizeBiased_apply, hm, div_one]
  · have hxs : x ∉ (fun x : Fin 2 → ℕ => ∑ i, (x i - 1)) ⁻¹' {m} := hx
    rw [Set.indicator_of_notMem hxs, ite_eq_right hx]
private theorem acceptance_spineBranchingLaw_zero_two :
    spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 0 =
        Measure.dirac 0 ∧ spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2 =
        Measure.dirac 2 := by
  refine ⟨spineBranchingLaw_zero _ _, ?_⟩; apply Measure.ext_of_singleton; intro m
  rw [acceptance_spineLaw_two_atom]; rw [tsum_eq_single (fun _ : Fin 2 => 2)]
  · by_cases hm : m = 2
    · subst m
      simp [acceptanceBinaryPMF_two, Measure.dirac_apply']; norm_num [ENNReal.mul_inv_cancel]
    · have hm' : 2 ≠ m := Ne.symm hm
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
    simp [hp]
private theorem acceptance_generationTwo_pointedWeight : (∑' p : LeafPointedAtHeight 2,
      if p.1.1.size = 1 + 2 + 2 then
        pointedWeight acceptanceBinaryPMF p.1.1 p.1.2 else 0) = 1 / 4 ∧
      forestWeight acceptanceBinaryPMF 2 2 = 1 / 4 := by
  have hforest : forestWeight acceptanceBinaryPMF 2 2 = 1 / 4 := by
    unfold forestWeight; rw [tsum_eq_single ([PlaneTree.leaf, PlaneTree.leaf] : PlaneForest)]
    · simp [PlaneForest.size, weight, PlaneTree.degrees, PlaneTree.leaf, acceptanceBinaryPMF_zero]
      exact acceptance_inv_two_mul_two
    · intro ts hts
      rw [ite_eq_right]; intro hsize; obtain ⟨t, s, rfl⟩ := List.length_eq_two.mp hsize.1
      have hsum : t.size + s.size = 2 := by
        simpa [PlaneForest.size] using hsize.2
      have ht : t.size = 1 := by
        have ht' := PlaneTree.size_pos t
        have hs := PlaneTree.size_pos s
        omega
      have hs : s.size = 1 := by
        have hs' := PlaneTree.size_pos s
        have ht' := PlaneTree.size_pos t
        omega
      rw [acceptance_eq_leaf_of_size_eq_one ht, acceptance_eq_leaf_of_size_eq_one hs] at hts
      exact (hts rfl).elim
  refine ⟨?_, hforest⟩
  have hmain := tsum_pointedWeight_size_eq acceptanceBinaryPMF
    acceptanceBinaryPMF_isCritical 2 2 (fun _ => 1)
  rw [acceptance_spineBranchingLaw_zero_two.2] at hmain
  have hmass : (∑' m : ℕ,
      (Measure.dirac 2 : Measure ℕ) {m} * forestWeight acceptanceBinaryPMF m 2 * 1) = 1 / 4 := by
    rw [tsum_eq_single 2]
    · simp [hforest]
    · intro m hm
      simp [Measure.dirac_apply', hm]
  rw [hmass] at hmain; simpa using hmain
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
    (hw : weight acceptanceBinaryPMF t ≠ 0) : t = acceptanceFiveLeft ∨ t = acceptanceFiveRight := by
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
private theorem acceptance_event_of_sizeFive {t : PlaneTree} (ht : t.size = 5)
    (hw : weight acceptanceBinaryPMF t ≠ 0) :
    2 + 0 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 2 := by
  rcases acceptance_mem_sizeFive ht hw with rfl | rfl <;> decide
private theorem acceptance_event_values : (1 + 1 ≤ acceptanceSeven.treeHeight ∧
        ∀ v ∈ acceptanceSeven.vertices, branchingOff acceptanceSeven v ≤ 2) ∧
      ¬(1 + 1 ≤ acceptanceSevenLL.treeHeight ∧
        ∀ v ∈ acceptanceSevenLL.vertices, branchingOff acceptanceSevenLL v ≤ 2) ∧
      ¬(1 + 1 ≤ acceptanceSevenLR.treeHeight ∧
        ∀ v ∈ acceptanceSevenLR.vertices, branchingOff acceptanceSevenLR v ≤ 2) ∧
      ¬(1 + 1 ≤ acceptanceSevenRL.treeHeight ∧
        ∀ v ∈ acceptanceSevenRL.vertices, branchingOff acceptanceSevenRL v ≤ 2) ∧
      ¬(1 + 1 ≤ acceptanceSevenRR.treeHeight ∧
        ∀ v ∈ acceptanceSevenRR.vertices, branchingOff acceptanceSevenRR v ≤ 2) := by
  repeat' constructor <;> decide
private theorem acceptance_event_iff_sizeSeven {t : PlaneTree} (ht : t.size = 7)
    (hw : weight acceptanceBinaryPMF t ≠ 0) :
    (1 + 1 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 2) ↔
      t = acceptanceSeven := by
  rcases acceptance_mem_sizeSeven ht hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => acceptance_event_values.1⟩
  · have hn : acceptanceSevenLL ≠ acceptanceSeven := by
      intro h
      have hev := acceptance_event_values
      rw [h] at hev; exact hev.2.1 hev.1
    exact ⟨fun h => (acceptance_event_values.2.1 h).elim, fun h => (hn h).elim⟩
  · have hn : acceptanceSevenLR ≠ acceptanceSeven := by
      intro h
      have hev := acceptance_event_values
      rw [h] at hev; exact hev.2.2.1 hev.1
    exact ⟨fun h => (acceptance_event_values.2.2.1 h).elim, fun h => (hn h).elim⟩
  · have hn : acceptanceSevenRL ≠ acceptanceSeven := by
      intro h
      have hev := acceptance_event_values
      rw [h] at hev; exact hev.2.2.2.1 hev.1
    exact ⟨fun h => (acceptance_event_values.2.2.2.1 h).elim, fun h => (hn h).elim⟩
  · have hn : acceptanceSevenRR ≠ acceptanceSeven := by
      intro h
      have hev := acceptance_event_values
      rw [h] at hev; exact hev.2.2.2.2 hev.1
    exact ⟨fun h => (acceptance_event_values.2.2.2.2 h).elim, fun h => (hn h).elim⟩
/-- Both size-five fair-binary trees realize the size-five cutting fixture. -/
private theorem acceptance_sizeFive_cutting :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 5])
        (PlaneTree.toLocallyFinite ''
          {t | 2 + 0 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 2}) = 1 := by
  rw [acceptance_cond_apply]
  have hnum : (∑' t : PlaneTree,
      {t : PlaneTree | t.size = 5 ∧ t ∈ {t : PlaneTree | 2 + 0 ≤ t.treeHeight ∧
        ∀ v ∈ t.vertices, branchingOff t v ≤ 2}}.indicator
          (weight acceptanceBinaryPMF) t) =
      bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 5) := by
    rw [bienaymeLaw_sizeEvent]; apply tsum_congr; intro t
    by_cases ht : t.size = 5
    · by_cases hw : weight acceptanceBinaryPMF t = 0
      · simp [Set.indicator, ht, hw, PMF.toMeasure_apply_singleton]
      · have he := acceptance_event_of_sizeFive ht hw
        rw [Set.indicator_of_mem (show t ∈ {t : PlaneTree | t.size = 5 ∧ t ∈
          {t : PlaneTree | 2 + 0 ≤ t.treeHeight ∧
            ∀ v ∈ t.vertices, branchingOff t v ≤ 2}} from ⟨ht, he⟩)]
        simp [ht, PMF.toMeasure_apply_singleton]
    · simp [Set.indicator, ht]
  rw [hnum]; apply ENNReal.div_self _ (measure_ne_top _ _); rw [bienaymeLaw_sizeEvent]; intro hz
  have hle := ENNReal.le_tsum (f := fun t : PlaneTree =>
    if t.size = 5 then weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t else 0)
    acceptanceFiveLeft
  rw [hz] at hle
  have hpos : 0 < weight (fun d => acceptanceBinaryPMF.toMeasure {d}) acceptanceFiveLeft := by
    simp [weight, acceptanceFiveLeft, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
      PMF.toMeasure_apply_singleton, acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
  exact (not_le_of_gt hpos) (by simpa [acceptanceFiveLeft, acceptanceCherry] using hle)
private theorem acceptance_weight_toMeasure (t : PlaneTree) :
    weight (fun d => acceptanceBinaryPMF.toMeasure {d}) t = weight acceptanceBinaryPMF t := by
  congr 1
  funext d; exact acceptanceBinaryPMF.toMeasure_apply_singleton d (measurableSet_singleton d)
/-- Exactly one of the five size-seven fair-binary trees realizes the cutting fixture. -/
private theorem acceptance_sizeSeven_cutting :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7])
        (PlaneTree.toLocallyFinite ''
          {t | 1 + 1 ≤ t.treeHeight ∧
            ∀ v ∈ t.vertices, branchingOff t v ≤ 2}) = 1 / 5 := by classical
  rw [acceptance_cond_apply]
  have hnum : (∑' t : PlaneTree,
      {t : PlaneTree | t.size = 7 ∧ t ∈ {t : PlaneTree | 1 + 1 ≤ t.treeHeight ∧
        ∀ v ∈ t.vertices, branchingOff t v ≤ 2}}.indicator
          (weight acceptanceBinaryPMF) t) = weight acceptanceBinaryPMF acceptanceSeven := by
    rw [tsum_eq_single acceptanceSeven]
    · rw [Set.indicator_of_mem (show acceptanceSeven ∈
        {t : PlaneTree | t.size = 7 ∧ t ∈ {t : PlaneTree | 1 + 1 ≤ t.treeHeight ∧
          ∀ v ∈ t.vertices, branchingOff t v ≤ 2}} from
            ⟨by decide, acceptance_event_values.1⟩)]
    · intro t ht
      by_cases hs : t.size = 7
      · by_cases hw : weight acceptanceBinaryPMF t = 0
        · simp [Set.indicator, hs, hw]
        · have hiff := acceptance_event_iff_sizeSeven hs hw
          have hfalse : ¬(1 + 1 ≤ t.treeHeight ∧
              ∀ v ∈ t.vertices, branchingOff t v ≤ 2) := fun he => ht (hiff.mp he)
          simp [Set.indicator, hs, hfalse]
      · simp [Set.indicator, hs]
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
  rw [hnum, hden]
  have hw : weight acceptanceBinaryPMF acceptanceSeven ≠ 0 := by
    simp [weight, acceptanceSeven, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
      acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
  have hwtop : weight acceptanceBinaryPMF acceptanceSeven ≠ ∞ := by
    simp [weight, acceptanceSeven, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
      acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
    norm_num [ENNReal.mul_eq_top]
  calc
    weight acceptanceBinaryPMF acceptanceSeven /
        (5 * weight acceptanceBinaryPMF acceptanceSeven) =
        (weight acceptanceBinaryPMF acceptanceSeven)⁻¹ *
          weight acceptanceBinaryPMF acceptanceSeven * (5 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hwtop) (Or.inl (by norm_num))]; ac_rfl
    _ = (5 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_mul_cancel hw hwtop, one_mul]
    _ = 1 / 5 := by norm_num
/-- The asymmetric reverse-lex witness represents address `[0]` by index two and address `[1]`.
Its reverse-walk value is zero, rather than merely colliding with another walk value. -/
private theorem acceptance_asymmetric_reverseLex :
    let t : PlaneTree := node [node [leaf, leaf], leaf]
    t.vertices[1]? = some [0] ∧ ∃ j : Fin t.size, j.val = 2 ∧ t.mirror.vertices[j.val]? = some [1] ∧
        t.reverseLexWalk j = 0 := by
  simp only
  let t : PlaneTree := node [node [leaf, leaf], leaf]
  have hi : t.vertices[1]? = some [0] := by decide
  refine ⟨hi, ?_⟩
  let i : Fin t.size := ⟨1, by decide⟩
  obtain ⟨j, hj, hwalk⟩ := exists_reverseLexWalk_eq_leftBranching t i
  have hj' : t.mirror.vertices[j.val]? = some [1] := by
    simpa [i, t, degreeAt, PlaneTree.degrees, PlaneTree.leaf] using hj
  have hjval : j.val = 2 := by
    fin_cases j <;> revert hj' <;> decide
  refine ⟨j, hjval, hj', ?_⟩; simpa [i, t, leftBranchingOff] using hwalk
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
private theorem acceptance_sizeFive_mass_ne_zero :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 5) ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]; refine ⟨acceptanceFiveLeft, by decide, ?_⟩
  simp [weight, acceptanceFiveLeft, acceptanceCherry, PlaneTree.degrees, PlaneTree.leaf,
    PMF.toMeasure_apply_singleton, acceptanceBinaryPMF_zero, acceptanceBinaryPMF_two]
private theorem acceptance_sizeFive_cutting_rhs_pos :
    0 < (bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 5))⁻¹ *
      ENNReal.ofReal (survivalProb acceptanceBinaryPMF 0) *
      ∫⁻ k : ℕ, (if k ≤ 2 then 1 else 0)
        ∂spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2 := by
  have hcut := exactSizeHeight_branchingOff_le_cutting acceptanceBinary_stableDomain
    (fun _ => 1) (fun ℓ q => forestWeight_le_one _ _ _) 5 2 0 2
      acceptance_sizeFive_mass_ne_zero
  rw [acceptance_sizeFive_cutting] at hcut
  have heval : (bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 5))⁻¹ *
        ENNReal.ofReal (survivalProb acceptanceBinaryPMF 0) *
        ∫⁻ k : ℕ, (if k ≤ 2 then 1 else 0)
          ∂spineBranchingLaw acceptanceBinaryPMF acceptanceBinaryPMF_isCritical 2 =
        (bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 5))⁻¹ := by
    rw [acceptance_spineBranchingLaw]; simp [survivalProb_zero]
  rw [heval] at hcut ⊢
  have hpos : (0 : ℝ≥0∞) < 1 := by norm_num
  exact hpos.trans_le hcut
private theorem acceptance_inverseNorming_eq {x : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hx : x ≤ acceptanceNorming k)
    (hmin : ∀ j : ℕ, 1 ≤ j → x ≤ acceptanceNorming j → k ≤ j) :
    inverseNorming acceptanceNorming x = k := by
  apply le_antisymm (inverseNorming_le hk hx); exact hmin _ (one_le_inverseNorming _ _)
    (le_norming_inverseNorming_of_stableDomain acceptanceBinary_stableDomain x)
private theorem acceptance_inverseNorming_zero_one_three_five :
    inverseNorming acceptanceNorming 0 = 1 ∧ inverseNorming acceptanceNorming 1 = 2 ∧
      inverseNorming acceptanceNorming 3 = 18 ∧ inverseNorming acceptanceNorming 5 = 50 := by
  have hsqrt (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x < y ^ 2) :
      Real.sqrt x < y := (Real.sqrt_lt hx hy).2 h
  refine ⟨inverseNorming_zero acceptanceBinary_stableDomain, ?_, ?_, ?_⟩
  · apply acceptance_inverseNorming_eq (by omega)
    · norm_num [acceptanceNorming]
    · intro j hj hx
      by_contra hlt
      have hj1 : j = 1 := by omega
      subst j
      have : Real.sqrt ((1 : ℝ) / 2) < 1 := hsqrt _ _ (by positivity) zero_le_one (by norm_num)
      exact (not_le_of_gt this) (by simpa [acceptanceNorming] using hx)
  · apply acceptance_inverseNorming_eq (by omega)
    · dsimp [acceptanceNorming]
      norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · intro j hj hx
      by_contra hlt
      have hj17 : j ≤ 17 := by omega
      have hle : acceptanceNorming j ≤ acceptanceNorming 17 :=
        acceptanceBinary_stableDomain.monotone hj17
      have h17 : acceptanceNorming 17 < 3 := by
        apply hsqrt _ _ (by positivity) (by norm_num : (0 : ℝ) ≤ 3); norm_num
      exact (not_le_of_gt (hle.trans_lt h17)) hx
  · apply acceptance_inverseNorming_eq (by omega)
    · dsimp [acceptanceNorming]
      norm_num; rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · intro j hj hx
      by_contra hlt
      have hj49 : j ≤ 49 := by omega
      have hle : acceptanceNorming j ≤ acceptanceNorming 49 :=
        acceptanceBinary_stableDomain.monotone hj49
      have h49 : acceptanceNorming 49 < 5 := by
        apply hsqrt _ _ (by positivity) (by norm_num : (0 : ℝ) ≤ 5); norm_num
      exact (not_le_of_gt (hle.trans_lt h49)) hx
private theorem acceptance_inverseNorming_comparisons : ∃ c : ℝ, 0 < c ∧
      c * 1 ≤ (inverseNorming acceptanceNorming (acceptanceNorming 1) : ℝ) ∧
      inverseNorming acceptanceNorming (acceptanceNorming 1) ≤ 1 ∧
      c * 2 ≤ (inverseNorming acceptanceNorming (acceptanceNorming 2) : ℝ) ∧
      inverseNorming acceptanceNorming (acceptanceNorming 2) ≤ 2 ∧
      c * 3 ≤ (inverseNorming acceptanceNorming (acceptanceNorming 3) : ℝ) ∧
      inverseNorming acceptanceNorming (acceptanceNorming 3) ≤ 3 := by
  obtain ⟨c, hc, hlower⟩ := exists_le_inverseNorming_norming acceptanceBinary_stableDomain
  exact ⟨c, hc, by simpa using hlower 1 le_rfl, inverseNorming_norming_le _ le_rfl,
    by simpa using hlower 2 (by omega), inverseNorming_norming_le _ (by omega),
    by simpa using hlower 3 (by omega), inverseNorming_norming_le _ (by omega)⟩
private inductive AcceptanceFullBinary : PlaneTree → Prop
  | leaf : AcceptanceFullBinary leaf
  | node {a b : PlaneTree} : AcceptanceFullBinary a → AcceptanceFullBinary b →
      AcceptanceFullBinary (node [a, b])
private theorem acceptance_fullBinary_of_weight_ne_zero {t : PlaneTree}
    (ht : weight acceptanceBinaryPMF t ≠ 0) : AcceptanceFullBinary t := by
  induction t with
  | node ts ih =>
    rw [weight_node] at ht
    have hlen : ts.length = 0 ∨ ts.length = 2 := by
      by_contra h; push Not at h; exact ht (by rw [acceptanceBinaryPMF_eq_zero h.1 h.2, zero_mul])
    rcases hlen with h0 | h2
    · rw [List.length_eq_zero_iff.mp h0]
      exact AcceptanceFullBinary.leaf
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2
      have ha : weight acceptanceBinaryPMF a ≠ 0 := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mul_ne_zero_iff] at ht
        exact ht.2.1
      have hb : weight acceptanceBinaryPMF b ≠ 0 := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
          mul_ne_zero_iff] at ht
        exact ht.2.2
      exact AcceptanceFullBinary.node (ih a (by simp) ha) (ih b (by simp) hb)
private theorem acceptance_fullBinary_branchingOff {t : PlaneTree}
    (ht : AcceptanceFullBinary t) {v : List ℕ} (hv : t.IsVertex v) :
    branchingOff t v = v.length := by
  induction ht generalizing v with
  | leaf =>
    cases v with
    | nil => rfl
    | cons i w =>
      simp [PlaneTree.IsVertex] at hv
  | @node a b ha hb iha ihb =>
    cases v with
    | nil => rfl
    | cons i w =>
      have hi : i < 2 := by
        have hp : (node [a, b]).IsVertex [i] :=
          IsVertex.prefix (u := [i]) (v := w) (by simpa using hv)
        simpa using hp
      interval_cases i
      · have hw : a.IsVertex w := by
          have := hv
          simpa [PlaneTree.IsVertex, PlaneTree.fringe?] using this
        rw [show 0 :: w = [0] ++ w by rfl, branchingOff_append (t := node [a, b])
          (s := a) (u := [0]) (by rfl), iha hw]
        simp [branchingOff, degreeAt, Nat.add_comm]
      · have hw : b.IsVertex w := by
          have := hv
          simpa [PlaneTree.IsVertex, PlaneTree.fringe?] using this
        rw [show 1 :: w = [1] ++ w by rfl, branchingOff_append (t := node [a, b])
          (s := b) (u := [1]) (by rfl), ihb hw]
        simp [branchingOff, degreeAt, Nat.add_comm]
private theorem acceptance_forest_one_one : forestWeight acceptanceBinaryPMF 1 1 = 2⁻¹ := by
  unfold forestWeight; rw [tsum_eq_single ([PlaneTree.leaf] : PlaneForest)]
  · simp [PlaneForest.size, weight, PlaneTree.degrees, PlaneTree.leaf, acceptanceBinaryPMF_zero]
  · intro ts hts
    rw [ite_eq_right]; intro hsize; obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hsize.1
    have ht : t.size = 1 := by simpa [PlaneForest.size] using hsize.2
    rw [acceptance_eq_leaf_of_size_eq_one ht] at hts; exact (hts rfl).elim
private theorem acceptance_forest_leaves (ℓ : ℕ) :
    forestWeight acceptanceBinaryPMF ℓ ℓ = (2 : ℝ≥0∞)⁻¹ ^ ℓ := by
  induction ℓ with
  | zero => simp [forestWeight_zero]
  | succ ℓ ih =>
    rw [show ℓ + 1 = 1 + ℓ by omega, forestWeight_append, tsum_eq_single ((1, ℓ) : ℕ × ℕ)]
    · simp only [acceptance_forest_one_one, ih]
      rw [show 1 + ℓ = ℓ + 1 by omega, pow_succ]; ac_rfl
    · intro mn hmn
      by_cases hsum : mn.1 + mn.2 = 1 + ℓ
      · rw [ite_eq_left hsum]
        by_cases h1 : mn.1 < 1
        · have hz := forestWeight_eq_zero_of_lt acceptanceBinaryPMF h1
          rw [hz, zero_mul]
        by_cases h2 : mn.2 < ℓ
        · have hz := forestWeight_eq_zero_of_lt acceptanceBinaryPMF h2
          rw [hz, mul_zero]
        have he1 : mn.1 = 1 := by omega
        have he2 : mn.2 = ℓ := by omega
        exact (hmn (Prod.ext he1 he2)).elim
      · simp [hsum]
private theorem acceptance_forest_bound_lower_constants :
    ∃ C : ℝ, 1 ≤ C ∧ 9 / 4 ≤ C ∧ 25 / 16 ≤ C ∧ ∀ ℓ q : ℕ, forestWeight acceptanceBinaryPMF ℓ q ≤
        ENNReal.ofReal (C / (inverseNorming acceptanceNorming (ℓ : ℝ) : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_forestWeight_le_inverseNorming acceptanceBinary_stableDomain
  refine ⟨C, hC, ?_, ?_, hb⟩
  · have h := hb 3 3
    norm_num only [Nat.cast_ofNat] at h
    rw [acceptance_forest_leaves, acceptance_inverseNorming_zero_one_three_five.2.2.1] at h
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    norm_num [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ C / 18)] at hr
    nlinarith
  · have h := hb 5 5
    norm_num only [Nat.cast_ofNat] at h
    rw [acceptance_forest_leaves, acceptance_inverseNorming_zero_one_three_five.2.2.2] at h
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    norm_num [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity : 0 ≤ C / 50)] at hr
    nlinarith
private theorem acceptance_forest_zero_zero : forestWeight acceptanceBinaryPMF 0 0 = 1 := by
  simp [forestWeight_zero]
private theorem acceptance_balancedSeven_coding :
    (∀ v ∈ acceptanceSeven.vertices, branchingOff acceptanceSeven v ≤ 2) ∧
      (Finset.range (acceptanceSeven.size + 1)).sup
        (fun i => (acceptanceSeven.lukasiewicz i).toNat) = 2 ∧
      (Finset.range (acceptanceSeven.size + 1)).sup
        (fun i => (acceptanceSeven.reverseLexWalk i).toNat) = 2 ∧
      branchingOff acceptanceSeven [0, 0] = 2 ∧ branchingOff acceptanceSeven ([0] ++ [0]) =
        branchingOff acceptanceSeven [0] + branchingOff acceptanceCherry [0] := by
  decide
private theorem acceptance_realGF_zero : realGF acceptanceBinaryPMF 0 = 1 / 2 := by
  unfold realGF; rw [tsum_eq_single 0]
  · norm_num [acceptanceBinaryPMF_zero]
  · intro k hk
    simp [pow_eq_zero_iff (by omega : k ≠ 0)]
private theorem acceptance_survival_one : survivalProb acceptanceBinaryPMF 1 = 1 / 2 := by
  rw [survivalProb_succ acceptanceBinaryPMF 0, survivalProb_zero]; norm_num only [sub_self]
  rw [acceptance_realGF_zero]; norm_num
private theorem acceptance_heightOne_reciprocalGeneration : (∑' p : LeafPointedAtHeight 1,
      pointedWeight acceptanceBinaryPMF p.1.1 p.1.2 /
        (p.1.1.generationSize 1 : ℝ≥0∞)) = 1 / 2 := by
  have hm : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂acceptanceBinaryPMF.toMeasure = 1 := by
    rw [← LocallyFinite.offspringMean]
    exact (isCritical_iff_offspringMean_eq_one _).mp acceptanceBinaryPMF_isCritical
  have hne : acceptanceBinaryPMF.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton _ 1 (measurableSet_singleton 1)] using
      acceptanceBinaryPMF_nondegenerate
  have hfin := LocallyFinite.bienaymeLaw_finiteVertices_eq_one
    acceptanceBinaryPMF.toMeasure hm.le hne
  rw [tsum_pointedWeight_inv_generationSize acceptanceBinaryPMF hfin, acceptance_survival_one]
  norm_num [ENNReal.ofReal_div_of_pos]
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
private theorem acceptance_sizeSeven_cutting_numeric :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7])
        (PlaneTree.toLocallyFinite ''
          {t | 1 + 1 ≤ t.treeHeight ∧
            ∀ v ∈ t.vertices, branchingOff t v ≤ 2}) ≤ (128 / 5) * (1 / 2) * 1 := by
  have hcut := exactSizeHeight_branchingOff_le_cutting acceptanceBinary_stableDomain
    (fun _ => 1) (fun ℓ q => forestWeight_le_one _ _ _) 7 1 1 2
      acceptance_sizeSeven_mass_ne_zero
  rw [acceptance_sizeSeven_mass, acceptance_survival_one, acceptance_spineBranchingLaw] at hcut
  simpa [lintegral_dirac', ENNReal.ofReal_div_of_pos, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv, mul_comm, mul_left_comm, mul_assoc] using hcut
private theorem acceptance_sizeSeven_zero_cap :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 7])
        (PlaneTree.toLocallyFinite ''
          {t | 1 + 1 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 0}) = 0 := by
  have hcut := exactSizeHeight_branchingOff_le_cutting acceptanceBinary_stableDomain
    (fun _ => 1) (fun ℓ q => forestWeight_le_one _ _ _) 7 1 1 0
      acceptance_sizeSeven_mass_ne_zero
  apply nonpos_iff_eq_zero.mp; refine hcut.trans ?_; rw [acceptance_spineBranchingLaw]; simp
private def acceptanceComb : ℕ → PlaneTree
  | 0 => leaf
  | n + 1 => node [acceptanceComb n, leaf]
private def acceptancePositiveTree : PlaneTree := node [acceptanceComb 35, acceptanceComb 4]
private theorem acceptanceComb_full (n : ℕ) : AcceptanceFullBinary (acceptanceComb n) := by
  induction n with
  | zero => exact AcceptanceFullBinary.leaf
  | succ n ih => exact AcceptanceFullBinary.node ih AcceptanceFullBinary.leaf
private theorem acceptanceComb_size (n : ℕ) : (acceptanceComb n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [acceptanceComb, PlaneTree.size_node, ih]; omega
private theorem acceptance_fullBinary_weight_ne_zero {t : PlaneTree}
    (ht : AcceptanceFullBinary t) : weight acceptanceBinaryPMF t ≠ 0 := by
  induction ht with
  | leaf => simp [weight, PlaneTree.degrees, PlaneTree.leaf, acceptanceBinaryPMF_zero]
  | node ha hb iha ihb =>
    rw [weight_node]; simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact mul_ne_zero (by simp [acceptanceBinaryPMF_two]) (mul_ne_zero iha ihb)
private theorem acceptancePositiveTree_data :
    acceptancePositiveTree.size = 81 ∧ acceptancePositiveTree.treeHeight = 36 ∧
      weight acceptanceBinaryPMF acceptancePositiveTree ≠ 0 ∧
      ∀ v ∈ acceptancePositiveTree.vertices, branchingOff acceptancePositiveTree v ≤ 36 := by
  have hfull : AcceptanceFullBinary acceptancePositiveTree :=
    AcceptanceFullBinary.node (acceptanceComb_full 35) (acceptanceComb_full 4)
  have hsize : acceptancePositiveTree.size = 81 := by
    simp [acceptancePositiveTree, PlaneTree.size_node, acceptanceComb_size]
  have hheight : acceptancePositiveTree.treeHeight = 36 := by
    set_option maxRecDepth 10000 in
      rfl
  refine ⟨hsize, hheight, acceptance_fullBinary_weight_ne_zero hfull, ?_⟩; intro v hv
  have hv' := (mem_vertices_iff acceptancePositiveTree v).mp hv
  rw [acceptance_fullBinary_branchingOff hfull hv']
  exact (vertex_length_le_treeHeight hv').trans_eq hheight
private theorem acceptance_size81_admissible :
    bienaymeLaw acceptanceBinaryPMF.toMeasure (sizeEvent 81) ≠ 0 := by
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  exact ⟨acceptancePositiveTree, acceptancePositiveTree_data.1, by
    rw [acceptance_weight_toMeasure]; exact acceptancePositiveTree_data.2.2.1⟩
private theorem acceptance_size81_cap36_pos :
    0 < ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 81])
        (PlaneTree.toLocallyFinite ''
          {t | 18 + 18 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 36}) := by
  rw [acceptance_cond_apply]; apply ENNReal.div_pos _ (measure_ne_top _ _)
  have hmem : acceptancePositiveTree ∈ {t : PlaneTree | 18 + 18 ≤ t.treeHeight ∧
      ∀ v ∈ t.vertices, branchingOff t v ≤ 36} := by
    exact ⟨by rw [acceptancePositiveTree_data.2.1], acceptancePositiveTree_data.2.2.2⟩
  have hle := ENNReal.le_tsum (f := fun t : PlaneTree =>
    {t : PlaneTree | t.size = 81 ∧ t ∈ {t : PlaneTree | 18 + 18 ≤ t.treeHeight ∧
      ∀ v ∈ t.vertices, branchingOff t v ≤ 36}}.indicator (weight acceptanceBinaryPMF) t)
      acceptancePositiveTree
  have hposmem : acceptancePositiveTree ∈ {t : PlaneTree | t.size = 81 ∧ t ∈
      {t : PlaneTree | 18 + 18 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 36}} :=
    ⟨acceptancePositiveTree_data.1, hmem⟩
  rw [Set.indicator_of_mem hposmem] at hle
  exact (lt_of_lt_of_le (pos_iff_ne_zero.mpr acceptancePositiveTree_data.2.2.1) hle).ne'
private theorem acceptance_size81_cap10_zero :
    ((bienaymeLaw acceptanceBinaryPMF.toMeasure)[|sizeEvent 81])
        (PlaneTree.toLocallyFinite ''
          {t | 18 + 18 ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ 10}) = 0 := by
  obtain ⟨C, hC, hcut⟩ :=
    exists_exactSizeHeight_branchingOff_le_inverseNorming_cutting acceptanceBinary_stableDomain
  have hbound := hcut 81 18 18 10 acceptance_size81_admissible
  apply nonpos_iff_eq_zero.mp; refine hbound.trans ?_; rw [acceptance_spineBranchingLaw]; simp
private theorem acceptance_norming81 : acceptanceNorming 81 = 9 / Real.sqrt 2 := by
  have hsquare : (9 / Real.sqrt 2) ^ 2 = (81 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  dsimp [acceptanceNorming]; rw [← hsquare]; exact Real.sqrt_sq (by positivity)
private theorem acceptance_size81_real_height_cap : let u : ℝ := 2 * Real.sqrt 2
    u * 81 / acceptanceNorming 81 = 36 ∧
      u ^ (1 / 2 : ℝ) * acceptanceNorming 81 = 9 * 2 ^ (1 / 4 : ℝ) ∧
      (∀ m : ℕ, m ≤ 10 ↔ (m : ℝ) ≤ 9 * 2 ^ (1 / 4 : ℝ)) ∧ ∀ t : PlaneTree, 18 + 18 ≤ t.treeHeight ↔
        u * 81 / acceptanceNorming 81 ≤ (t.treeHeight : ℝ) := by
  let u : ℝ := 2 * Real.sqrt 2
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hheight : u * 81 / acceptanceNorming 81 = 36 := by
    rw [acceptance_norming81]
    have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [u]; field_simp
    nlinarith
  have hu : u = 2 ^ (3 / 2 : ℝ) := by
    calc
      u = 2 ^ (1 : ℝ) * 2 ^ (1 / 2 : ℝ) := by
        dsimp [u]; rw [Real.rpow_one, ← Real.sqrt_eq_rpow]
      _ = 2 ^ (1 + 1 / 2 : ℝ) := by rw [Real.rpow_add htwo]
      _ = _ := by norm_num
  have hsqrt : u ^ (1 / 2 : ℝ) = 2 ^ (3 / 4 : ℝ) := by
    rw [hu, ← Real.rpow_mul htwo.le]; norm_num
  have hcap : u ^ (1 / 2 : ℝ) * acceptanceNorming 81 =
      9 * 2 ^ (1 / 4 : ℝ) := by
    rw [hsqrt, acceptance_norming81, Real.sqrt_eq_rpow]
    calc
      (2 : ℝ) ^ (3 / 4 : ℝ) * (9 / (2 : ℝ) ^ (1 / 2 : ℝ)) =
          9 * ((2 : ℝ) ^ (3 / 4 : ℝ) / (2 : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 9 * (2 : ℝ) ^ (3 / 4 - 1 / 2 : ℝ) := by rw [← Real.rpow_sub htwo]
      _ = 9 * (2 : ℝ) ^ (1 / 4 : ℝ) := by norm_num
  have hroot_lower : 10 / 9 < (2 : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ (10 / 9) ^ 4)
      (by norm_num : (10 / 9 : ℝ) ^ 4 < 2) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10 / 9)] at h; norm_num at h
    exact h
  have hroot_upper : (2 : ℝ) ^ (1 / 4 : ℝ) < 11 / 9 := by
    have h := Real.rpow_lt_rpow (by positivity : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) < (11 / 9) ^ 4) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 11 / 9)] at h; norm_num at h
    exact h
  refine ⟨hheight, hcap, fun m => ?_, fun t => ?_⟩
  · constructor
    · intro hm
      exact (by exact_mod_cast hm : (m : ℝ) ≤ 10).trans (by nlinarith)
    · intro hm
      by_contra hnot
      have hm11 : 11 ≤ m := by omega
      have hm11' : (11 : ℝ) ≤ m := by exact_mod_cast hm11
      nlinarith
  · rw [hheight]
    norm_num only [Nat.cast_add, Nat.cast_ofNat]
    exact_mod_cast Iff.rfl
namespace BGW.StableTrees.Scalar.HeightTailCutJoint

open BGW BGW.PlaneTree BGW.Spine BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Scalar

/-- The fair-binary offspring law used by this concrete test fixture. -/
private noncomputable def binaryPMF : PMF ℕ :=
  let p : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hp : p ≤ 1 := by dsimp [p]; norm_num
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 2 0)

private theorem binaryPMF_zero : binaryPMF 0 = (2 : ℝ≥0∞)⁻¹ := by
  simp [binaryPMF, PMF.map_apply, tsum_fintype]

private theorem binaryPMF_two : binaryPMF 2 = (2 : ℝ≥0∞)⁻¹ := by
  simp [binaryPMF, PMF.map_apply, tsum_fintype]

private theorem binaryPMF_eq_zero {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2) : binaryPMF k = 0 := by
  simp [binaryPMF, PMF.map_apply, tsum_fintype, hk0, hk2]

private def cherry : PlaneTree := node [PlaneTree.leaf, PlaneTree.leaf]

private theorem leaf_of_size_one {t : PlaneTree} (ht : t.size = 1) : t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    rw [PlaneTree.size_node] at ht
    have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
      simpa only [List.length_map] using List.length_le_sum_of_one_le
        (ts.map PlaneTree.size) (by
          intro m hm; obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm; exact PlaneTree.size_pos s)
    have hz : ts.length = 0 := by
      have := congrArg (fun n => n - 1) ht
      simp at this; omega
    exact congrArg node (List.length_eq_zero_iff.mp hz)

private theorem root_pair {t : PlaneTree} (ht : t.size ≠ 1)
    (hw : weight binaryPMF t ≠ 0) : ∃ a b : PlaneTree, t = node [a, b] ∧
      weight binaryPMF a ≠ 0 ∧ weight binaryPMF b ≠ 0 := by
  cases t with
  | node ts =>
    rw [weight_node] at hw
    have hlen : ts.length = 2 := by
      have hμ : binaryPMF ts.length ≠ 0 := by
        intro h; exact hw (by rw [h, zero_mul])
      have h0 : ts.length ≠ 0 := by
        intro h; apply ht; simp [PlaneTree.size_node, List.length_eq_zero_iff.mp h]
      by_contra hn2; exact hμ (binaryPMF_eq_zero h0 hn2)
    obtain ⟨a, b, hts⟩ := List.length_eq_two.mp hlen; refine ⟨a, b, by rw [hts], ?_, ?_⟩ <;>
      · intro hz
        apply hw; rw [hts]; simp [hz]

private theorem eq_cherry_of_size_three {t : PlaneTree} (ht : t.size = 3)
    (hw : weight binaryPMF t ≠ 0) : t = cherry := by
  obtain ⟨a, b, rfl, hwa, hwb⟩ := root_pair (by omega) hw
  have hsa : a.size = 1 := by
    have ha := PlaneTree.size_pos a
    have hb := PlaneTree.size_pos b
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at ht
    omega
  have hsb : b.size = 1 := by
    have ha := PlaneTree.size_pos a
    simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at ht
    omega
  rw [leaf_of_size_one hsa, leaf_of_size_one hsb]
  rfl

/-- The joint observable selecting the original total size three. -/
private def jointSize (t : PlaneTree) (v : List ℕ) (s : PlaneTree) : ℝ≥0∞ :=
  if (t.graft v s).size = 3 then 1 else 0

/-- Left side of the joint identity at height one. -/
private noncomputable def jointCutLeft : ℝ≥0∞ :=
  ∑' τ : PlaneTree, weight binaryPMF τ *
    ∑ v ∈ τ.vertices.toFinset.filter (fun v => v.length = 1),
      jointSize (τ.cut v) v ((τ.fringe? v).getD PlaneTree.leaf)

/-- Right side of the joint identity at height one. -/
private noncomputable def jointCutRight : ℝ≥0∞ :=
  ∑' p : LeafPointedAtHeight 1, pointedWeight binaryPMF p.1.1 p.1.2 *
    ∑' s : PlaneTree, weight binaryPMF s * jointSize p.1.1 p.1.2 s

private theorem joint_left : jointCutLeft = 1 / 4 := by
  unfold jointCutLeft; rw [tsum_eq_single cherry]
  · have hv : cherry.vertices.toFinset.filter (fun v => v.length = 1) = {[0], [1]} := by decide
    rw [hv]; norm_num [weight, cherry, jointSize, PlaneTree.degrees, PlaneTree.leaf,
      PlaneTree.cut, PlaneTree.fringe?, PlaneTree.fringe?_nil, PlaneTree.fringe?_node_cons,
      PlaneTree.graft, List.modify, binaryPMF_zero, binaryPMF_two]
    calc
      (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) * 2 =
          2⁻¹ * (2⁻¹ * (2⁻¹ * 2)) := by ac_rfl
      _ = ((2 : ℝ≥0∞) * 2)⁻¹ := by
        rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]; simp only [mul_one]
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      _ = (4 : ℝ≥0∞)⁻¹ := by norm_num
  · intro t ht
    by_cases ht3 : t.size = 3
    · by_cases hw : weight binaryPMF t = 0
      · simp [hw]
      · exact (ht (eq_cherry_of_size_three ht3 hw)).elim
    · have hz : (∑ v ∈ t.vertices.toFinset.filter (fun v => v.length = 1),
          jointSize (t.cut v) v ((t.fringe? v).getD PlaneTree.leaf)) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        obtain ⟨r, hr⟩ := (mem_vertices_iff t v).mp (List.mem_toFinset.mp
          (Finset.mem_filter.mp hv).1)
        rw [show (t.fringe? v).getD PlaneTree.leaf = r by simp [hr]]
        simp [jointSize, graft_cut hr, ht3]
      simp [hz]

/-- Both sides of the joint cut, address and fringe identity evaluate to `1/4`. -/
private theorem jointCut_sizeThree : jointCutLeft = 1 / 4 ∧ jointCutRight = 1 / 4 := by
  refine ⟨joint_left, ?_⟩
  have hj := tsum_weight_sum_generation_eq binaryPMF 1 jointSize
  change jointCutLeft = jointCutRight at hj; rw [← hj, joint_left]

private theorem acceptance_jointCut_sizeThree :
    jointCutLeft = 1 / 4 ∧ jointCutRight = 1 / 4 := jointCut_sizeThree
end BGW.StableTrees.Scalar.HeightTailCutJoint
end
end BGWTest.HeightTailCuttingNarrow
