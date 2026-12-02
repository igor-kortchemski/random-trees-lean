/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension
public import BGW.ContinuumTrees.Dimension
public import BGW.Looptrees.Dimension

/-!
# Narrow checks of the dimension interfaces

These examples exercise raw finite covering, explicit Hölder coding, and the conditional coded-
looptree bound without adding them to the maintained public API.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace BGWTest.DimensionNarrow

open BGW.Geometry.Dimension
open Filter

/-- The coding function `t ↦ t`, used only by the explicit narrow test example. -/
private def linearCoding : C(unitInterval, ℝ) where
  toFun t := (t : ℝ)
  continuous_toFun := continuous_subtype_val

/-- The constant one-cell singleton covers at exponent zero have vanishing mesh and finite cost,
so the finite-cover interface yields `dimH {0} ≤ 0`. -/
example : dimH ({0} : Set ℝ) ≤ (0 : ℝ≥0∞) := by
  let r : ℕ → ℝ≥0∞ := fun _ => 0
  let t : ℕ → Fin 1 → Set ℝ := fun _ _ => {0}
  apply dimH_le_of_finite_covering_liminf_ne_top (l := Filter.atTop) (r := r) (t := t) (d := 0)
    tendsto_const_nhds
  · exact Filter.Eventually.of_forall fun _ _ => by simp [t, r]
  · exact Filter.Eventually.of_forall fun _ => by simp [t]
  · simp [t, Filter.liminf_const]

/-- For each positive `n`, cover `[0,1]` by the `n` closed intervals
`Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)`, indexed by `i : Fin n`. Each has length and diameter
`1 / n`, so at exponent `d = 1` the finite covering cost is `n * (1 / n) = 1`. The finite-cover
interface therefore yields `dimH [0,1] ≤ 1`. -/
example : dimH (Set.Icc (0 : ℝ) 1) ≤ (1 : ℝ≥0∞) := by
  let r : ℕ → ℝ≥0∞ := fun n => 1 / n
  let t : ∀ n : ℕ, Fin n → Set ℝ := fun n i =>
    Set.Icc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
  apply dimH_le_of_finite_covering_liminf_ne_top (l := atTop) (r := r) (t := t) (d := 1)
  · simp only [r, one_div]
    exact ENNReal.tendsto_inv_nat_nhds_zero
  · refine eventually_atTop.2 ⟨1, fun n hn i => ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [t, r, Real.ediam_Icc, add_div, ENNReal.ofReal_div_of_pos hnpos,
      add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.ofReal_natCast, le_refl]
  · refine eventually_atTop.2 ⟨1, fun n hn x hx => ?_⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    by_cases hx1 : x = 1
    · subst x
      refine Set.mem_iUnion.2 ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_⟩
      simp only [t, Set.mem_Icc]
      constructor
      · apply (div_le_iff₀ hnpos).2
        have hle : ((n - 1 : ℕ) : ℝ) ≤ n := by
          exact_mod_cast Nat.sub_le n 1
        simpa only [one_mul] using hle
      · have hcast : ((n - 1 : ℕ) : ℝ) + 1 = n := by
          rw [Nat.cast_sub hn, Nat.cast_one]
          ring
        rw [hcast, div_self hnpos.ne']
    · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hxnonneg : 0 ≤ x * n := mul_nonneg hx.1 hnpos.le
      have hprod : x * (n : ℝ) < n := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hxlt hnpos
      have hifin : ⌊x * (n : ℝ)⌋₊ < n := (Nat.floor_lt hxnonneg).2 hprod
      refine Set.mem_iUnion.2 ⟨⟨⌊x * (n : ℝ)⌋₊, hifin⟩, ?_⟩
      simp only [t, Set.mem_Icc]
      constructor
      · exact (div_le_iff₀ hnpos).2 (Nat.floor_le hxnonneg)
      · exact (le_div_iff₀ hnpos).2 (Nat.lt_floor_add_one _).le
  · have hev : (fun n => ∑ i : Fin n, Metric.ediam (t n i) ^ (1 : ℝ)) =ᶠ[atTop]
        (fun _ => (1 : ℝ≥0∞)) := by
      refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hdiam (i : Fin n) : Metric.ediam (t n i) = 1 / (n : ℝ≥0∞) := by
        simp only [t, Real.ediam_Icc, add_div, ENNReal.ofReal_div_of_pos hnpos,
          add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.ofReal_natCast]
      simp only [hdiam, ENNReal.rpow_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, one_div]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
        (ENNReal.natCast_ne_top n)
    have hlim : Tendsto (fun n => ∑ i : Fin n, Metric.ediam (t n i) ^ (1 : ℝ)) atTop
        (𝓝 1) := tendsto_const_nhds.congr' hev.symm
    simp only [NNReal.coe_one]
    rw [hlim.liminf_eq]
    exact ENNReal.one_ne_top

/-- For linear coding, the input Hölder constant and exponent are both one, the quotient projection
has constant two and exponent one, and the resulting whole-space dimension bound is at most one.
The intended proof applies `Coding.holderWith_projection` and `Coding.dimH_univ_le_of_holder`
directly. -/
example :
    HolderWith 1 1 linearCoding ∧
      HolderWith 2 1 (BGW.ContinuumTrees.Coding.projection linearCoding) ∧
      dimH (Set.univ : Set (BGW.ContinuumTrees.Coding.Space linearCoding)) ≤ 1 := by
  have hg : HolderWith 1 1 linearCoding := by
    rw [holderWith_one]
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp [linearCoding, Subtype.dist_eq]
  refine ⟨hg, ?_, ?_⟩
  · simpa using BGW.ContinuumTrees.Coding.holderWith_projection hg
  · simpa using BGW.ContinuumTrees.Coding.dimH_univ_le_of_holder hg zero_lt_one

/-- Supplying an explicit exponent-one Hölder premise for a fixed looptree projection gives the
conditional bound `dimH ≤ 1`; no unconditional or stochastic conclusion is included. The intended
proof is a direct application of `dimH_codedLooptree_univ_le_of_holder_projection`. -/
example {e : BGW.Looptrees.LoopExcursion} {C : ℝ≥0}
    (hf : HolderWith C 1 (BGW.Looptrees.looptreeProjection e)) :
    dimH (Set.univ : Set (BGW.Looptrees.CodedLooptree e)) ≤ 1 := by
  simpa using BGW.Looptrees.dimH_codedLooptree_univ_le_of_holder_projection hf zero_lt_one

end BGWTest.DimensionNarrow
