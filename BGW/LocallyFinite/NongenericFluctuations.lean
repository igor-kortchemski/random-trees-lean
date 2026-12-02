/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Defs
public import BGW.LocallyFinite.MaximumDeletion
public import BGW.Tree.DegreeStatistics
public import BGW.LocallyFinite.FiniteTreeEvent
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.StableLaw
public import BGW.LocallyFinite.NongenericInvariance
public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.StableMaxJumpCDF
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import all BGW.LocallyFinite.NongenericFluctuationsAuxNorming
import all BGW.LocallyFinite.NongenericFluctuationsAuxTransfer
import all BGW.LocallyFinite.NongenericFluctuationsAuxSecond
import Mathlib.Probability.CDF

/-!
# Fluctuations of the two largest degrees in a non-generic Bienaymé tree

This module proves the maximum and multiplicity-preserving second-maximum fluctuation
limits for a non-generic subcritical offspring law, together with their canonical normings.
-/

@[expose] public section



namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.StableTrees (stableLaw stableProcessLaw)
open BGW.StableTrees.Attraction (IsStableAttracted norming)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.Skorokhod (D maxJump)

noncomputable section

/-! ### The Fréchet limit of the second maximum -/

/-- Lévy-tail form: for `1 < θ < 2` and `u > 0`, `stableMaxJumpCDF θ u = exp(-ν(u,∞))` with
`ν(u,∞) = u^(-θ) / (θ Γ(-θ))`, the tail of the Lévy measure `dx / (Γ(-θ) x^(1+θ))`.
The retained `_h2` fences the valid Lévy-measure domain. -/
@[nolint unusedArguments]
theorem stableMaxJumpCDF_eq_levyTail {θ u : ℝ} (h1 : 1 < θ) (_h2 : θ < 2) (hu : 0 < u) :
    stableMaxJumpCDF θ u = Real.exp (-(u ^ (-θ) / (θ * Real.Gamma (-θ)))) := by
  rw [stableMaxJumpCDF_of_pos hu]
  have hGpos := BGW.Analysis.StableKernel.Gamma_neg_pos h1 _h2
  have hG : Real.Gamma (1 - θ) = -θ * Real.Gamma (-θ) := by
    have h := Real.Gamma_add_one (s := -θ) (by linarith)
    convert h using 1
    ring
  congr 1
  rw [hG]
  field_simp [ne_of_gt (show 0 < θ by linarith), ne_of_gt hGpos]

/-! ### Norming -/

namespace IsNongenericLaw

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

/-- A finite second moment forces `θ ≥ 2` under `(H_θ)`: for `θ < 2` the atoms
`L(k) k^(-1-θ)` give `Σ k^(1-θ) L(k) = ∞`. -/
theorem two_le_of_memLp_two (h : IsNongenericLaw μ θ L)
    (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) : 2 ≤ θ := by
  exact NongenericFluctuations.direct_two_le_of_memLp h hvar

/-- For `θ > 2`, `(H_θ)` gives a finite second moment. -/
theorem memLp_two_of_two_lt (h : IsNongenericLaw μ θ L)
    (hθ : 2 < θ) : MemLp (fun k : ℕ => (k : ℝ)) 2 μ := by
  exact NongenericFluctuations.direct_memLp_of_two_lt h hθ

/-- **Existence of the norming** ([Kortchemski2015NongenericTrees], 617). Under `(H_θ)` with
`γ = 1 - ∫ k ∂μ`, the centred walk `W_n + γn` with steps `incrementLaw μ` is
attracted, with the canonical norming `Attraction.norming`, to the spectrally positive
`(θ ∧ 2)`-stable law with Laplace exponent `λ^(θ ∧ 2)`. All three branches of `norming`
occur: finite variance (`θ ≥ 2`), `θ < 2`, and infinite variance at `θ = 2`. -/
theorem isStableAttracted_norming [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    IsStableAttracted (incrementLaw μ) (min θ 2) (-γ)
      (norming (incrementLaw μ) (min θ 2)) := by
  exact NongenericFluctuations.canonical h hγ

/-- **Source form of the norming** ([Kortchemski2015NongenericTrees], `thmintro:1`): the
canonical norming is `L'(n) n^(1/(2 ∧ θ))` for every `n ≥ 1`, with `L'` slowly varying. -/
theorem exists_slowlyVarying_norming [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) :
    ∃ L' : ℝ → ℝ, Measurable L' ∧ SlowlyVarying L' ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ L' x) ∧ (∀ᶠ x : ℝ in atTop, 0 < L' x) ∧
      ∀ n : ℕ, 1 ≤ n → norming (incrementLaw μ) (min θ 2) n =
        L' n * (n : ℝ) ^ (1 / min θ 2) := by
  exact NongenericFluctuations.floor_extension h

/-- **Finite-variance norming** ([Kortchemski2015NongenericTrees], 268). If `μ` has finite
variance `σ²`, then `B_n = σ √(n/2)` is a norming of index `2 = θ ∧ 2`. -/
theorem isStableAttracted_finiteVariance [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) :
    IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) (fun n : ℕ =>
      Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ) *
        Real.sqrt ((n : ℝ) / 2)) := by
  exact NongenericFluctuations.finite h hγ hvar

end IsNongenericLaw

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ} {B : ℕ → ℝ}

/-! ### Fluctuations of the maximum -/

/-- The CDF of `-Y_1`, `Y_1` of law `stableLaw α` with `1 < α ≤ 2`, is continuous (the law has a
density), so CDF convergence at every real point is convergence in distribution to `-Y_1`. -/
theorem continuous_real_Iic_map_neg_stableLaw {α : ℝ} (hα : 1 < α ∧ α ≤ 2) :
    Continuous (fun x : ℝ =>
      ((stableLaw α : Measure ℝ).map (fun y => -y)).real (Set.Iic x)) := by
  let ν : Measure ℝ := (stableLaw α : Measure ℝ).map (fun y => -y)
  have hsingle (x : ℝ) : ν {x} = 0 := by
    dsimp [ν]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    have hpre : (fun y : ℝ => -y) ⁻¹' {x} = {-x} := by ext y; simp
    rw [hpre, BGW.StableTrees.stableLaw_eq_withDensity hα,
      withDensity_apply _ (measurableSet_singleton _)]
    simp
  have hleft (x : ℝ) : Function.leftLim (ProbabilityTheory.cdf ν) x = cdf ν x := by
    have hm := StieltjesFunction.measure_singleton (cdf ν) x
    rw [ProbabilityTheory.measure_cdf, hsingle] at hm
    have hle : Function.leftLim (cdf ν) x ≤ cdf ν x := (cdf ν).mono.leftLim_le le_rfl
    exact le_antisymm hle (by simpa using hm)
  have hc : Continuous (cdf ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · have hs : Set.Iic x = insert x (Set.Iio x) := by
        ext y
        simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_Iio]
        constructor
        · intro hy
          rcases eq_or_lt_of_le hy with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | hy)
          · exact le_rfl
          · exact hy.le
      change Tendsto (cdf ν) (𝓝[Set.Iic x] x) (𝓝 (cdf ν x))
      rw [hs, nhdsWithin_insert]
      exact Filter.Tendsto.sup (by simpa using (tendsto_pure_nhds (cdf ν) x))
        ((Monotone.continuousWithinAt_Iio_iff_leftLim_eq (monotone_cdf ν)).2 (hleft x))
    · exact (cdf ν).right_continuous x
  exact hc.congr (fun x => ProbabilityTheory.cdf_eq_real ν x)

/-- **Bridge form of [Kortchemski2015NongenericTrees], `thmintro:1`(iii).** Under `(H_θ)`, for
every norming `B` of the walk centred by `-γ`, the maximum count of the size-`n` bridge, centred
by `γn` and divided by `B n`, converges in distribution to `-Y_1`. The proof transports the
attracted residual walk supplied by `hB` through this affine normalization and compares it with the
bridge in total variation. -/
theorem nongeneric_bridgeMaxDegree_centered_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, f (((listMaxDegree (List.ofFn ω) : ℝ) - γ * n) / B n)
        ∂(bridgeCountsLaw μ n)) atTop
      (𝓝 (∫ y, f (-y) ∂(stableLaw (min θ 2) : Measure ℝ))) := by
  exact NongenericFluctuations.bridge_integral h hB f

/-- **[Kortchemski2015NongenericTrees], `thmintro:1`(iii).** Under `(H_θ)`, for every norming
`B` of the walk centred by `-γ` and every real `x`,
`P((Δ(τ_n) - γn) / B n ≤ x) → P(-Y_1 ≤ x)`, where `Y_1` has law
`stableLaw (θ ∧ 2)`. The proof uses the centering supplied by `hB`, transports the attracted
residual walk affinely, and transfers it to the conditioned tree. The limit CDF is continuous, so
this is `(Δ(τ_n) - γn) / B n ⇒ -Y_1`. -/
theorem nongeneric_maxDegree_centered_tendsto [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B)
    (x : ℝ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree =>
        ((PlaneTree.maxDegree t : ℝ) - γ * n) / B n ≤ x)) atTop
      (𝓝 (((stableLaw (min θ 2) : Measure ℝ).map (fun y => -y)).real (Set.Iic x))) := by
  apply NongenericFluctuations.tree_tendsto h hB x
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  have hpre : (fun y : ℝ => -y) ⁻¹' {x} = {-x} := by ext y; simp
  rw [hpre, BGW.StableTrees.stableLaw_eq_withDensity hB.alpha_mem,
    withDensity_apply _ (measurableSet_singleton _)]
  simp

/-! ### Fluctuations of the second maximum -/

/-- **[Kortchemski2015NongenericTrees], `thmintro:1`(ii), `1 < θ < 2`.** Under `(H_θ)`, for every
norming `B` and every real `u`, the probability that the multiplicity-preserving second largest
outdegree is at most `u B n` tends to `stableMaxJumpCDF θ u`: the source Fréchet CDF
`exp(u^(-θ) / Γ(1 - θ))` for `u > 0`, and its continuous extension `0` for `u ≤ 0`. -/
theorem nongeneric_secondMaxDegree_frechet [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hθ : θ < 2)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) (u : ℝ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u))
      atTop (𝓝 (stableMaxJumpCDF θ u)) := by
  have hpos (v : ℝ) (hv : 0 < v) : Tendsto (fun n : ℕ =>
      ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ v))
      atTop (𝓝 (stableMaxJumpCDF θ v)) := by
    have hh := NongenericFluctuations.secondMax_frechet h hθ hB hv
    rw [stableMaxJumpCDF_eq_levyTail h.one_lt hθ hv]
    convert hh using 1
    simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    congr 2
    simp only [BGW.Probability.Stable.levyConst]
    ring
  by_cases hu : 0 < u
  · exact hpos u hu
  · rw [stableMaxJumpCDF_of_nonpos (le_of_not_gt hu)]
    refine Metric.tendsto_atTop.2 ?_
    intro η hη
    obtain ⟨δ, hδη, hδpos⟩ := (((tendsto_stableMaxJumpCDF_zero h.one_lt hθ).eventually
      (gt_mem_nhds hη)).and self_mem_nhdsWithin).exists
    apply Filter.eventually_atTop.1
    filter_upwards [(hpos δ hδpos).eventually (gt_mem_nhds hδη)] with n hn
    have hle : ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ u) ≤
        ((bienaymeLaw μ)[|sizeEvent n]).real
          (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ δ) := by
      let _ : IsZeroOrProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) := inferInstance
      apply measureReal_mono ?_ (by simp)
      intro T hT
      obtain ⟨t, rfl, ht⟩ := hT
      exact BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _ |>.2
        (ht.trans ((le_of_not_gt hu).trans hδpos.le))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact hle.trans_lt hn

/-- **[Kortchemski2015NongenericTrees], `thmintro:1`(ii), `θ ≥ 2`.**
Under `(H_θ)` with `θ ≥ 2`, for every norming `B`, the second largest outdegree divided by `B n`
tends to zero in probability. At `θ = 2` this covers both finite and infinite variance. -/
theorem nongeneric_secondMaxDegree_tendsto_zero [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hθ : 2 ≤ θ)
    (hB : IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) B) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => ε < (PlaneTree.secondMaxDegree t : ℝ) / B n))
      atTop (𝓝 0) := by
  have hh := NongenericFluctuations.secondMax_gaussian h hθ hB hε
  have ht : Tendsto (fun n : ℕ => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ ε))
      atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub hh using 1
    simp
  apply ht.congr'
  filter_upwards [nongeneric_eventually_sizeEvent_ne_zero h] with n hn
  let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
    isProbabilityMeasure_cond_sizeEvent μ hn
  have hsets : ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => ε < (PlaneTree.secondMaxDegree t : ℝ) / B n) =
      ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => (PlaneTree.secondMaxDegree t : ℝ) / B n ≤ ε)ᶜ := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_cond_mem (measurableSet_sizeEvent n)] with T hT
    obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
    simp only [Set.mem_compl_iff, not_le,
      BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]
  rw [hsets, measureReal_compl
    (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _), probReal_univ]

/-- **Finite-variance second maximum** ([Kortchemski2015NongenericTrees], 268 and
`thmintro:1`(ii)). If `μ` has finite variance `σ²`, the second largest outdegree divided by
`σ √(n/2)` tends to zero in probability; no hypothesis on `θ` is needed since `θ ≥ 2` is
forced. -/
theorem nongeneric_secondMaxDegree_tendsto_zero_finiteVariance [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => ε < (PlaneTree.secondMaxDegree t : ℝ) /
        (Real.sqrt (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ) *
          Real.sqrt ((n : ℝ) / 2))))
      atTop (𝓝 0) := by
  let γ₀ : ℝ := 1 - ∫ k, (k : ℝ) ∂μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ₀ := by dsimp [γ₀]; ring
  have hB := h.isStableAttracted_finiteVariance hγ hvar
  exact nongeneric_secondMaxDegree_tendsto_zero h
    (h.two_le_of_memLp_two hvar) hB hε

