/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.FiniteTreeDecode

/-!
# Conditioning and the maximum-degree clock

The conditioned probability law agrees with the source measure at admissible sizes. Its clock
can be compared either to the unrounded linear scale or to the deterministic integer grid.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

noncomputable section

/-- The actual conditional probability on the size class when it is nonnull. At a null size class
the totalized fallback is the Dirac measure at the leaf tree. -/
def conditionedProbability (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure Tree :=
  if hn : bienaymeLaw μ (sizeEvent n) ≠ 0 then
    ⟨(bienaymeLaw μ)[|sizeEvent n], isProbabilityMeasure_cond_sizeEvent μ hn⟩
  else ⟨Measure.dirac PlaneTree.leaf.toLocallyFinite, inferInstance⟩

/-- Agreement of the conditional measure with its probability representative. -/
lemma conditionedProbability_coe (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) :
    (conditionedProbability μ n : Measure Tree) = (bienaymeLaw μ)[|sizeEvent n] := by
  simp [conditionedProbability, hn]

/-- Finite-tree decoding transports a predicate to its finite-tree event under conditioning. -/
lemma conditionedProbability_decode_real (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) (Q : PlaneTree → Prop) :
    (conditionedProbability μ n : Measure Tree).real
      {T | Q (BGW.Looptrees.finiteTreeOrLeaf T)} =
      ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent Q) := by
  have hset : sizeEvent n ∩ {T | Q (BGW.Looptrees.finiteTreeOrLeaf T)} =
      sizeEvent n ∩ finiteTreeEvent Q := by
    ext T
    constructor
    · rintro ⟨hsize, hQ⟩
      obtain ⟨t, rfl⟩ : T ∈ Set.range PlaneTree.toLocallyFinite := by
        rw [range_toLocallyFinite]
        exact hsize.1
      exact ⟨hsize, t, rfl, by simpa [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hQ⟩
    · rintro ⟨hsize, t, rfl, ht⟩
      exact ⟨hsize, by simpa [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using ht⟩
  rw [conditionedProbability_coe μ hn, Measure.real, Measure.real,
    cond_apply (measurableSet_sizeEvent n), cond_apply (measurableSet_sizeEvent n), hset]

/-- The random slope on the deterministic floor grid, totalized to one off the positive branch. -/
def degreeSlope (N d : ℕ) : Set.Ioi (0 : ℝ) :=
  if h : 0 < (d : ℝ) / N then ⟨(d : ℝ) / N, h⟩ else ⟨1, one_pos⟩

/-- Condensation controls the degree clock relative to the floor grid. -/
lemma tendsto_degree_clock_error {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hg : 0 < γ)
    (hn : ∀ᶠ n in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (conditionedProbability μ n : Measure Tree).real
      {T | ε < |((BGW.Looptrees.finiteTreeOrLeaf T).maxDegree : ℝ) /
        (⌊γ * (n : ℝ)⌋₊ : ℕ) - 1|}) atTop (𝓝 0) := by
  have hbase := nongeneric_maxDegree_div_tendsto h hγ (show 0 < ε / 4 by positivity)
  have hf0 := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hg)
  have hf : ∀ᶠ n : ℕ in atTop,
      max (1 / 2) (1 - ε / 4) < ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (γ * n) :=
    (tendsto_order.1 hf0).1 _ (max_lt (by norm_num) (by linarith))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hbase
  filter_upwards [hn, hf] with n hn0 hfn
  rw [conditionedProbability_decode_real μ hn0 (fun t =>
    ε < |(t.maxDegree : ℝ) / (⌊γ * (n : ℝ)⌋₊ : ℕ) - 1|)]
  let _ := isProbabilityMeasure_cond_sizeEvent μ hn0
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  rintro T ⟨t, rfl, ht⟩
  refine ⟨t, rfl, ?_⟩
  contrapose! ht
  let u := (t.maxDegree : ℝ) / (γ * (n : ℝ))
  let v := ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (γ * n)
  have hv₀ : (1 / 2 : ℝ) < v := (le_max_left _ _).trans_lt hfn
  have hvε : 1 - ε / 4 < v := (le_max_right _ _).trans_lt hfn
  have hvpos : 0 < v := by linarith
  have hdiv₀ : 0 < γ * (n : ℝ) := by
    have hnpos : 0 < n := by
      by_contra! hz
      have hzn : n = 0 := by omega
      simp [v, hzn] at hvpos
    exact mul_pos hg (Nat.cast_pos.mpr hnpos)
  have hv₁ : v ≤ 1 := (div_le_one hdiv₀).mpr (Nat.floor_le hdiv₀.le)
  have hrel : (t.maxDegree : ℝ) / (⌊γ * (n : ℝ)⌋₊ : ℕ) - 1 = (u - v) / v := by
    have hvne : ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) ≠ 0 := by
      intro hz
      simp [v, hz] at hvpos
    dsimp only [u, v]
    have hnne : (n : ℝ) ≠ 0 := right_ne_zero_of_mul hdiv₀.ne'
    field_simp [hg.ne', hnne, hvne]
  have hdiff : |u - v| ≤ ε / 2 := by
    have heq : u - v = (u - 1) + (1 - v) := by ring
    have habs := abs_add_le (u - 1) (1 - v)
    rw [abs_of_nonneg (sub_nonneg.mpr hv₁)] at habs
    rw [heq]
    change |u - 1| ≤ ε / 4 at ht
    linarith
  rw [hrel, abs_div, abs_of_pos hvpos]
  exact (div_le_iff₀ hvpos).mpr (hdiff.trans (by nlinarith))

end

end BGW.LocallyFinite.NongenericAttachedForest
