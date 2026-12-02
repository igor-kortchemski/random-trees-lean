/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossingTree.Basic
public import BGW.LocallyFinite.FiniteTreeDecode
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform embeddings and their corner laws

The shape fibre is finite. Its uniform measure transports to a product of uniform
nonroot corner laws, each realized by a quantile of a uniform time.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

/-- The discrete measurable structure on the finite type of embedded noncrossing trees; a
local instance, avoiding a competing global instance on the embedded-tree carrier. -/
local instance noncrossingTreeMeasurableSpace (n : ℕ) : MeasurableSpace (NoncrossingTree n) := ⊤

/-- Every set of embedded trees is measurable. -/
local instance noncrossingTreeDiscreteMeasurableSpace (n : ℕ) :
    DiscreteMeasurableSpace (NoncrossingTree n) :=
  ⟨fun _ => trivial⟩

private theorem isProbabilityMeasure_uniformOfFinset_of_nonempty {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Finset α) (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr hs))
    (ENNReal.natCast_ne_top s.card)

open scoped Classical in
/-- The embedded noncrossing trees with a given shape. -/
def shapeFiber {n : ℕ} (hn : 0 < n) (t : PlaneTree) : Finset (NoncrossingTree n) :=
  Finset.univ.filter fun θ => shape hn θ = t

/-- Every plane tree of size `n` is the shape of some embedded tree, namely its all-zero
left-corner inverse. -/
theorem shapeFiber_nonempty {n : ℕ} (hn : 0 < n) {t : PlaneTree} (ht : t.size = n) :
    (shapeFiber hn t).Nonempty := by
  classical
  let D : DecoratedPlaneTree n := ⟨⟨t, ht⟩, ⟨0, fun _ => Nat.zero_le _, fun _ => rfl⟩⟩
  refine ⟨leftCornerInverse hn D, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shape_leftCornerInverse hn D⟩

/-- The uniform embedding `Θ^U(t)`: the uniform law on the shape fibre of `t`. It is the zero
measure when `t.size ≠ n` (empty fibre); see `isProbabilityMeasure_uniformEmbeddingLaw`. -/
def uniformEmbeddingLaw {n : ℕ} (hn : 0 < n) (t : PlaneTree) : Measure (NoncrossingTree n) :=
  Measure.uniformOfFinset (shapeFiber hn t)

/-- At the correct size the uniform embedding is a probability measure. -/
theorem isProbabilityMeasure_uniformEmbeddingLaw {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) : IsProbabilityMeasure (uniformEmbeddingLaw hn t) := by
  exact isProbabilityMeasure_uniformOfFinset_of_nonempty _ (shapeFiber_nonempty hn ht)

/-- The admissible left-corner vectors of a plane tree: `0` at the root and `{0, …, k_i}` at a
nonroot depth-first vertex with `k_i` children. A coordinate `i` beyond the vertices of `t` (when
`n > t.size`) reads degree `0` through `getD`, so it admits only `0`. -/
def leftCornerChoices (t : PlaneTree) (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i =>
    if i.1 = 0 then {0} else Finset.range (t.degrees.getD i.1 0 + 1)

/-- Membership in the admissible corners is the `LeftCornerLabels` predicate. -/
theorem mem_leftCornerChoices_iff {t : PlaneTree} {n : ℕ} {c : Fin n → ℕ} :
    c ∈ leftCornerChoices t n ↔
      (∀ i, c i ≤ t.degrees.getD i.1 0) ∧ ∀ h : 0 < n, c ⟨0, h⟩ = 0 := by
  classical
  simp only [leftCornerChoices, Fintype.mem_piFinset]
  constructor
  · intro hc
    refine ⟨fun i => ?_, fun h => ?_⟩
    · have hm := hc i
      by_cases hi : i.1 = 0
      · have hc0 : c i = 0 := by simpa [hi] using hm
        omega
      · have hlt : c i < t.degrees.getD i.1 0 + 1 := by simpa [hi] using hm
        omega
    · have hm := hc ⟨0, h⟩
      simpa using hm
  · rintro ⟨hc, hroot⟩ i
    by_cases hi : i.1 = 0
    · have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
      have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      subst i
      simp [hroot hn]
    · simp only [hi, ite_false, Finset.mem_range, Nat.lt_succ_iff]
      exact hc i

/-- The law of the left-corner vector: uniform on the admissible corners (never empty: the
zero vector is admissible). -/
def uniformLeftCornerLaw (t : PlaneTree) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.uniformOfFinset (leftCornerChoices t n)

/-- The uniform corner law is a probability measure. -/
instance isProbabilityMeasure_uniformLeftCornerLaw (t : PlaneTree) (n : ℕ) :
    IsProbabilityMeasure (uniformLeftCornerLaw t n) := by
  apply isProbabilityMeasure_uniformOfFinset_of_nonempty
  refine ⟨0, mem_leftCornerChoices_iff.mpr ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩⟩

/-- The factor of the uniform corner law at one depth-first vertex: the Dirac mass at `0` at
the root and the uniform law on `{0, …, k_i}` elsewhere. -/
def leftCornerFactor (t : PlaneTree) {n : ℕ} (i : Fin n) : Measure ℕ :=
  if i.1 = 0 then Measure.dirac 0
  else Measure.uniformOfFinset (Finset.range (t.degrees.getD i.1 0 + 1))

/-- Every corner factor is a probability measure: a root Dirac or a uniform law on a nonempty
finite range. -/
instance isProbabilityMeasure_leftCornerFactor (t : PlaneTree) {n : ℕ} (i : Fin n) :
    IsProbabilityMeasure (leftCornerFactor t i) := by
  classical
  by_cases hi : i.1 = 0
  · simp only [leftCornerFactor, ite_eq_left, hi]
    infer_instance
  · simp only [leftCornerFactor, hi]
    exact isProbabilityMeasure_uniformOfFinset_of_nonempty _
      ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- The uniform corner law is the product measure of its independent corner factors. -/
theorem uniformLeftCornerLaw_eq_pi (t : PlaneTree) (n : ℕ) :
    uniformLeftCornerLaw t n = Measure.pi (fun i : Fin n => leftCornerFactor t i) := by
  classical
  apply Measure.ext_of_singleton
  intro c
  have hset : ({c} : Set (Fin n → ℕ)) = Set.univ.pi (fun i => {c i}) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_singleton_iff]
    exact ⟨fun h i => h ▸ rfl, funext⟩
  rw [uniformLeftCornerLaw, Measure.uniformOfFinset_apply_singleton, hset, Measure.pi_pi]
  by_cases hc : c ∈ leftCornerChoices t n
  · simp only [hc, ite_true]
    have hcard : (leftCornerChoices t n).card =
        ∏ i : Fin n, if i.1 = 0 then 1 else t.degrees.getD i.1 0 + 1 := by
      rw [leftCornerChoices, Fintype.card_piFinset]
      apply Finset.prod_congr rfl
      intro i _
      split_ifs <;> simp
    rw [hcard]
    push_cast
    rw [ENNReal.prod_inv_distrib (s := Finset.univ) (f := fun x : Fin n =>
      if x.1 = 0 then (1 : ℝ≥0∞) else (t.degrees.getD x.1 0 : ℝ≥0∞) + 1)
      (by
        intro i hi j hj hij
        exact Or.inr (by split_ifs <;> simp))]
    apply Finset.prod_congr rfl
    intro i _
    have hb := (mem_leftCornerChoices_iff.mp hc).1 i
    split_ifs with hi
    · have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
      have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
      have hc0 : c i = 0 := by rw [hi0]; exact (mem_leftCornerChoices_iff.mp hc).2 hn
      simp [leftCornerFactor, hi, hc0]
    · simp [leftCornerFactor, hi]
      change c i ≤ t.degrees.getD i.1 0
      exact hb
  · simp only [hc, ite_false]
    symm
    apply Finset.prod_eq_zero (i := Classical.choose (not_forall.mp (show ¬∀ i,
      c i ∈ (if i.1 = 0 then {0} else Finset.range (t.degrees.getD i.1 0 + 1)) from by
        simpa only [leftCornerChoices, Fintype.mem_piFinset] using hc))) (Finset.mem_univ _)
    let i := Classical.choose (not_forall.mp (show ¬∀ i,
      c i ∈ (if i.1 = 0 then {0} else Finset.range (t.degrees.getD i.1 0 + 1)) from by
        simpa only [leftCornerChoices, Fintype.mem_piFinset] using hc))
    have hi : ¬c i ∈ (if i.1 = 0 then {0} else Finset.range (t.degrees.getD i.1 0 + 1)) :=
      Classical.choose_spec (not_forall.mp (show ¬∀ i,
        c i ∈ (if i.1 = 0 then {0} else Finset.range (t.degrees.getD i.1 0 + 1)) from by
          simpa only [leftCornerChoices, Fintype.mem_piFinset] using hc))
    change leftCornerFactor t i {c i} = 0
    by_cases hi0 : i.1 = 0
    · have hc0 : c i ≠ 0 := by simpa [hi0] using hi
      simp only [leftCornerFactor, hi0, ite_true, Measure.dirac_apply]
      rw [Set.indicator_of_notMem (by simpa using (Ne.symm hc0))]
    · simp only [leftCornerFactor, hi0, ite_false]
      apply Measure.uniformOfFinset_apply_singleton_of_notMem
      have hbig : t.degrees.getD i.1 0 < c i := by simpa [hi0] using hi
      simp only [Finset.mem_range]
      omega

/-- The singleton masses of the uniform corner law are the products of the factor masses. -/
theorem uniformLeftCornerLaw_singleton (t : PlaneTree) (n : ℕ) (c : Fin n → ℕ) :
    uniformLeftCornerLaw t n {c} = ∏ i, leftCornerFactor t i {c i} := by
  classical
  rw [uniformLeftCornerLaw_eq_pi]
  have hset : ({c} : Set (Fin n → ℕ)) = Set.univ.pi (fun i => {c i}) := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_singleton_iff]
    exact ⟨fun h i => h ▸ rfl, funext⟩
  rw [hset, Measure.pi_pi]

/-- At a nonroot vertex the corner is uniform on `{0, …, k_i}`. -/
theorem map_uniformLeftCornerLaw_eval (t : PlaneTree) {n : ℕ} (i : Fin n) (hi : i.1 ≠ 0) :
    (uniformLeftCornerLaw t n).map (fun c => c i) =
      Measure.uniformOfFinset (Finset.range (t.degrees.getD i.1 0 + 1)) := by
  rw [uniformLeftCornerLaw_eq_pi, Measure.pi_map_eval]
  have hfactor : ∀ j : Fin n, leftCornerFactor t j Set.univ = 1 := fun j => measure_univ
  simp_rw [hfactor]
  simp [leftCornerFactor, hi]

/-- The shape fibre has `∏_{i ≠ 0} (k_i + 1)` elements. -/
private theorem leftCorners_fiber_inj {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    {θ θ' : NoncrossingTree n} (hθ : θ ∈ shapeFiber hn t) (hθ' : θ' ∈ shapeFiber hn t)
    (heq : (leftCorners hn θ).1 = (leftCorners hn θ').1) : θ = θ' := by
  classical
  have hθt : shape hn θ = t := (Finset.mem_filter.mp hθ).2
  have hθ't : shape hn θ' = t := (Finset.mem_filter.mp hθ').2
  have hfirst : (noncrossingTreeEquiv_decoratedPlaneTree hn θ).1 =
      (noncrossingTreeEquiv_decoratedPlaneTree hn θ').1 := by
    apply Subtype.ext
    exact hθt.trans hθ't.symm
  apply (noncrossingTreeEquiv_decoratedPlaneTree hn).injective
  exact Sigma.subtype_ext hfirst heq

private theorem card_shapeFiber_eq_choices {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) : (shapeFiber hn t).card = (leftCornerChoices t n).card := by
  classical
  apply Finset.card_bij (fun θ _ => (leftCorners hn θ).1)
  · intro θ hθ
    rw [shapeFiber, Finset.mem_filter] at hθ
    rw [← hθ.2]
    exact mem_leftCornerChoices_iff.mpr (leftCorners hn θ).2
  · intro θ hθ θ' hθ' heq
    exact leftCorners_fiber_inj hn hθ hθ' heq
  · intro c hc
    let D : DecoratedPlaneTree n := ⟨⟨t, ht⟩, ⟨c, mem_leftCornerChoices_iff.mp hc⟩⟩
    refine ⟨leftCornerInverse hn D, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shape_leftCornerInverse hn D⟩
    · change (noncrossingTreeEquiv_decoratedPlaneTree hn (leftCornerInverse hn D)).2.1 = c
      rw [noncrossingTreeEquiv_leftCornerInverse]

/-- The shape fibre has `∏_{i ≠ 0} (k_i + 1)` elements. -/
theorem card_shapeFiber {n : ℕ} (hn : 0 < n) {t : PlaneTree} (ht : t.size = n) :
    (shapeFiber hn t).card = ∏ i : Fin n, if i.1 = 0 then 1 else t.degrees.getD i.1 0 + 1 := by
  classical
  rw [card_shapeFiber_eq_choices hn ht, leftCornerChoices, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

/-- A uniform embedding has the prescribed shape. -/
theorem map_shape_uniformEmbeddingLaw {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) :
    (uniformEmbeddingLaw hn t).map (shape hn) = Measure.dirac t := by
  classical
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton x), uniformEmbeddingLaw,
    Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hxt : x = t
  · subst x
    have hpre : (shapeFiber hn t).filter (fun θ => shape hn θ = t) =
        shapeFiber hn t := by
      apply Finset.filter_true_of_mem
      intro θ hθ
      exact (Finset.mem_filter.mp hθ).2
    rw [hpre]
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [Set.indicator_of_mem (Set.mem_singleton t)]
    exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr
      (shapeFiber_nonempty hn ht))) (ENNReal.natCast_ne_top _)
  · have hpre : (shapeFiber hn t).filter (fun θ => shape hn θ = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      have hshape := (Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1).2
      have hxmem := (Finset.mem_filter.mp hθ).2
      exact hxt (hshape.symm.trans hxmem).symm
    simp only [hpre, Finset.card_empty, Nat.cast_zero,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    have htx : ¬t = x := Ne.symm hxt
    rw [Set.indicator_of_notMem (by simpa using htx)]
    exact ENNReal.zero_div

/-- Conditionally on the shape, the left corners of a uniform embedding are independent and
uniform: their law is `uniformLeftCornerLaw`. The proof transports the uniform law through the
left-corner round trips. -/
theorem map_leftCorners_uniformEmbeddingLaw {n : ℕ} (hn : 0 < n) {t : PlaneTree}
    (ht : t.size = n) :
    (uniformEmbeddingLaw hn t).map (fun θ => (leftCorners hn θ).1) =
      uniformLeftCornerLaw t n := by
  classical
  apply Measure.ext_of_singleton
  intro c
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton c), uniformEmbeddingLaw,
    Measure.uniformOfFinset_apply, uniformLeftCornerLaw,
    Measure.uniformOfFinset_apply_singleton]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  by_cases hc : c ∈ leftCornerChoices t n
  · let D : DecoratedPlaneTree n := ⟨⟨t, ht⟩, ⟨c, mem_leftCornerChoices_iff.mp hc⟩⟩
    let θ₀ := leftCornerInverse hn D
    have hθ₀ : θ₀ ∈ shapeFiber hn t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, shape_leftCornerInverse hn D⟩
    have hc₀ : (leftCorners hn θ₀).1 = c := by
      change (noncrossingTreeEquiv_decoratedPlaneTree hn (leftCornerInverse hn D)).2.1 = c
      rw [noncrossingTreeEquiv_leftCornerInverse]
    have hpre : (shapeFiber hn t).filter (fun θ =>
        (leftCorners hn θ).1 = c) = {θ₀} := by
      ext θ
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hθ, heq⟩
        exact leftCorners_fiber_inj hn hθ hθ₀ (heq.trans hc₀.symm)
      · rintro rfl
        exact ⟨hθ₀, hc₀⟩
    simp only [hpre, hc, ite_true, card_shapeFiber_eq_choices hn ht,
      Finset.card_singleton, Nat.cast_one, one_div]
  · have hpre : (shapeFiber hn t).filter (fun θ =>
        (leftCorners hn θ).1 = c) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro θ hθ
      have hshape : shape hn θ = t := (Finset.mem_filter.mp (Finset.mem_filter.mp hθ).1).2
      have heq : (leftCorners hn θ).1 = c := (Finset.mem_filter.mp hθ).2
      apply hc
      rw [← heq, ← hshape]
      exact mem_leftCornerChoices_iff.mpr (leftCorners hn θ).2
    simp [hpre, hc]

/-- Quantile realization of a uniform corner in `{0, …, k}` from a time in `[0,1]`. -/
def quantileCorner (k : ℕ) (u : unitInterval) : ℕ :=
  min k ⌊(u : ℝ) * (k + 1)⌋₊

/-- Lebesgue measure on `[0,1]` is pushed by `quantileCorner k` to the uniform law on
`{0, …, k}`. -/
private noncomputable def cornerTime (k j : ℕ) (hj : j ≤ k + 1) : unitInterval :=
  ⟨(j : ℝ) / (k + 1), by
    have hk : (0 : ℝ) < k + 1 := by positivity
    exact ⟨div_nonneg (by positivity) hk.le, (div_le_one hk).2 (by exact_mod_cast hj)⟩⟩

private theorem quantileCorner_fiber_Ico {k j : ℕ} (hj : j < k) :
    {u : unitInterval | quantileCorner k u = j} =
      Set.Ico (cornerTime k j (by omega)) (cornerTime k (j + 1) (by omega)) := by
  ext u
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hx0 : 0 ≤ (u : ℝ) * (k + 1) := mul_nonneg u.2.1 (by positivity)
  have hm : quantileCorner k u = j ↔ ⌊(u : ℝ) * (k + 1)⌋₊ = j := by
    dsimp only [quantileCorner]
    omega
  change quantileCorner k u = j ↔
    (j : ℝ) / (k + 1) ≤ (u : ℝ) ∧ (u : ℝ) < ((j + 1 : ℕ) : ℝ) / (k + 1)
  rw [hm, Nat.floor_eq_iff hx0, div_le_iff₀ hk, lt_div_iff₀ hk]
  simp only [Nat.cast_add, Nat.cast_one]

private theorem quantileCorner_fiber_last (k : ℕ) :
    {u : unitInterval | quantileCorner k u = k} =
      Set.Icc (cornerTime k k (by omega)) 1 := by
  ext u
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hx0 : 0 ≤ (u : ℝ) * (k + 1) := mul_nonneg u.2.1 (by positivity)
  change quantileCorner k u = k ↔
    (k : ℝ) / (k + 1) ≤ (u : ℝ) ∧ (u : ℝ) ≤ 1
  rw [quantileCorner, min_eq_left_iff, Nat.le_floor_iff hx0, div_le_iff₀ hk]
  exact ⟨fun h => ⟨by simpa only [mul_comm] using h, u.2.2⟩,
    fun h => by simpa only [mul_comm] using h.1⟩

private theorem measurable_quantileCorner (k : ℕ) : Measurable (quantileCorner k) := by
  have h : Measurable (fun u : unitInterval => (u : ℝ) * (k + 1)) :=
    (continuous_subtype_val.mul continuous_const).measurable
  exact measurable_const.min h.nat_floor

/-- Lebesgue measure on `[0,1]` is pushed by `quantileCorner k` to the uniform law on
`{0, …, k}`. -/
theorem map_quantileCorner_volume (k : ℕ) :
    (volume : Measure unitInterval).map (quantileCorner k) =
      Measure.uniformOfFinset (Finset.range (k + 1)) := by
  classical
  apply Measure.ext_of_singleton
  intro j
  rw [Measure.map_apply (measurable_quantileCorner k) (measurableSet_singleton j)]
  change volume {u : unitInterval | quantileCorner k u = j} = _
  have hk : (0 : ℝ) < k + 1 := by positivity
  by_cases hj : j < k + 1
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_range.mpr hj)]
    simp only [Finset.card_range]
    by_cases hlast : j = k
    · subst j
      rw [quantileCorner_fiber_last, unitInterval.volume_Icc]
      change ENNReal.ofReal (1 - (k : ℝ) / (k + 1)) = _
      have hlen : 1 - (k : ℝ) / (k + 1) = 1 / (k + 1) := by field_simp; ring
      rw [hlen, ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_one, one_div]
      norm_cast
    · have hj' : j < k := by omega
      rw [quantileCorner_fiber_Ico hj', unitInterval.volume_Ico]
      change ENNReal.ofReal (((j + 1 : ℕ) : ℝ) / (k + 1) - (j : ℝ) / (k + 1)) = _
      have hlen : ((j + 1 : ℕ) : ℝ) / (k + 1) - (j : ℝ) / (k + 1) = 1 / (k + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hlen, ENNReal.ofReal_div_of_pos hk, ENNReal.ofReal_one, one_div]
      norm_cast
  · have hj' : j ∉ Finset.range (k + 1) := by simp only [Finset.mem_range]; omega
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem hj']
    have hpre : {u : unitInterval | quantileCorner k u = j} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hle : quantileCorner k u ≤ k := min_le_left _ _
      have hjk : k < j := by omega
      exact (ne_of_lt (hle.trans_lt hjk)) hu
    rw [hpre, measure_empty]

/-- The normalized quantile corner converges to its time when the child count diverges. -/
theorem tendsto_quantileCorner_div {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (u : unitInterval) :
    Tendsto (fun m => (quantileCorner (k m) u : ℝ) / k m) atTop (𝓝 (u : ℝ)) := by
  by_cases hu0 : (u : ℝ) = 0
  · simp [quantileCorner, hu0]
  by_cases hu1 : (u : ℝ) = 1
  · apply tendsto_const_nhds.congr'
    filter_upwards [hk.eventually_ge_atTop 1] with m hm
    have hk0 : (k m : ℝ) ≠ 0 := by exact_mod_cast (by omega : k m ≠ 0)
    have hfloor : ⌊(1 : ℝ) * ((k m : ℝ) + 1)⌋₊ = k m + 1 := by
      rw [one_mul, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
    rw [quantileCorner, hu1, hfloor, min_eq_left (by omega), div_self hk0]
  have hu0' : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
  have hu1' : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
  have hkR : Tendsto (fun m => (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hfloor := (tendsto_nat_floor_mul_div_atTop (R := ℝ) u.2.1).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) hkR)
  have hmin : ∀ᶠ m in atTop, ⌊(u : ℝ) * ((k m : ℝ) + 1)⌋₊ ≤ k m := by
    have hδ : 0 < 1 / (1 - (u : ℝ)) := div_pos zero_lt_one (sub_pos.mpr hu1')
    filter_upwards [hkR.eventually_gt_atTop (1 / (1 - (u : ℝ)))] with m hm
    apply Nat.floor_le_of_le
    have hm' : 1 < (k m : ℝ) * (1 - (u : ℝ)) :=
      (div_lt_iff₀ (sub_pos.mpr hu1')).mp hm
    nlinarith [u.2.1]
  have hq : Tendsto (fun m => (quantileCorner (k m) u : ℝ) / ((k m : ℝ) + 1)) atTop
      (𝓝 (u : ℝ)) := by
    apply hfloor.congr'
    filter_upwards [hmin] with m hm
    change (⌊(u : ℝ) * ((k m : ℝ) + 1)⌋₊ : ℝ) / ((k m : ℝ) + 1) =
      (quantileCorner (k m) u : ℝ) / ((k m : ℝ) + 1)
    rw [quantileCorner, min_eq_right hm]
  have hdiv : Tendsto (fun m => ((k m : ℝ) + 1) / k m) atTop (𝓝 1) := by
    have hinv : Tendsto (fun m => (k m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hkR
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hk.eventually_ge_atTop 1] with m hm
    have hk0 : (k m : ℝ) ≠ 0 := by exact_mod_cast (by omega : k m ≠ 0)
    field_simp
  have hp := hq.mul hdiv
  simp only [mul_one] at hp
  apply hp.congr'
  filter_upwards [hk.eventually_ge_atTop 1] with m hm
  have hk0 : (k m : ℝ) ≠ 0 := by exact_mod_cast (by omega : k m ≠ 0)
  field_simp

/-- Quantile corners of a plane tree from one time per depth-first vertex; zero at the
root. -/
def quantileCorners (t : PlaneTree) {n : ℕ} (u : Fin n → unitInterval) : Fin n → ℕ :=
  fun i => if i.1 = 0 then 0 else quantileCorner (t.degrees.getD i.1 0) (u i)

/-- Independent uniform times give the uniform corner law. -/
theorem map_quantileCorners_volume (t : PlaneTree) (n : ℕ) :
    (Measure.pi fun _ : Fin n => (volume : Measure unitInterval)).map (quantileCorners t) =
      uniformLeftCornerLaw t n := by
  classical
  rw [uniformLeftCornerLaw_eq_pi]
  let f : (i : Fin n) → unitInterval → ℕ := fun i v =>
    if i.1 = 0 then 0 else quantileCorner (t.degrees.getD i.1 0) v
  have hf : ∀ i, AEMeasurable (f i) (volume : Measure unitInterval) := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · exact measurable_const.aemeasurable
    · exact (measurable_quantileCorner _).aemeasurable
  change (Measure.pi fun _ : Fin n => (volume : Measure unitInterval)).map
    (fun u i => f i (u i)) = _
  rw [Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure unitInterval))
    (f := f) (fun i => hf i)]
  congr 1
  funext i
  by_cases hi : i.1 = 0
  · simp [leftCornerFactor, f, hi]
  · simp [leftCornerFactor, f, hi, map_quantileCorner_volume]

end

end BGW.Laminations
