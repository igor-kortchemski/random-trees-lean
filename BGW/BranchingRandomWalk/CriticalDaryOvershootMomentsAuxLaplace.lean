/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations
import all BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations

/-!
# Private Laplace characterizations

This proof-only `import all` edge exposes only proved equations and measurability facts to the
`d`-ary construction.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk.CriticalDaryOvershootMoments

open BGW.LocallyFinite

/-- The measure-level mass hidden in the binary owner's Laplace evaluator. -/
theorem highBarrierLaplaceMass_eq_lintegral (L x : ℝ) (f : ℝ → ℝ)
    (ω : ReproductionField) :
    highBarrierLaplaceMass L x f ω =
      ∫⁻ z, ENNReal.ofReal (f z) ∂highBarrierOvershootMeasure L x ω := by
  rfl

/-- Pointwise formula for the arbitrary-test Laplace evaluator. -/
theorem highBarrierLaplaceValue_eq (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) :
    highBarrierLaplaceValue L x f ω =
      if highBarrierLaplaceMass L x f ω = ⊤ then 0
      else Real.exp (-(highBarrierLaplaceMass L x f ω).toReal) := by
  rfl

theorem ofReal_highBarrierLaplaceValue_eq (L x : ℝ) (f : ℝ → ℝ)
    (ω : ReproductionField) :
    ENNReal.ofReal (highBarrierLaplaceValue L x f ω) =
      if highBarrierLaplaceMass L x f ω = ⊤ then 0
      else ENNReal.ofReal (Real.exp (-(highBarrierLaplaceMass L x f ω).toReal)) := by
  rw [highBarrierLaplaceValue_eq]
  split_ifs <;> simp

/-- Extended restricted-lintegral characterization used by the `d`-ary joint transform. -/
theorem jointLaplaceENNReal_eq (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (f : ℝ → ℝ) :
    (∫⁻ ω in highBarrierHitEvent L x,
      ENNReal.ofReal (highBarrierLaplaceValue L x f ω) ∂fieldLaw R) =
    ∫⁻ ω in highBarrierHitEvent L x,
      if highBarrierLaplaceMass L x f ω = ⊤ then 0
      else ENNReal.ofReal (Real.exp (-(highBarrierLaplaceMass L x f ω).toReal))
      ∂fieldLaw R := by
  apply lintegral_congr
  intro ω
  exact ofReal_highBarrierLaplaceValue_eq L x f ω

/-- Real `.toReal` form of the extended joint-transform characterization. -/
theorem jointLaplace_eq_toReal (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (f : ℝ → ℝ) :
    (∫⁻ ω in highBarrierHitEvent L x,
      ENNReal.ofReal (highBarrierLaplaceValue L x f ω) ∂fieldLaw R).toReal =
    (∫⁻ ω in highBarrierHitEvent L x,
      if highBarrierLaplaceMass L x f ω = ⊤ then 0
      else ENNReal.ofReal (Real.exp (-(highBarrierLaplaceMass L x f ω).toReal))
      ∂fieldLaw R).toReal := by
  exact congrArg ENNReal.toReal (jointLaplaceENNReal_eq R L x f)

private theorem measurable_tsum_sum {β ι : Type*} [MeasurableSpace β]
    [Countable ι] (s : ℕ → β → Finset ι) (F : β → ι → ℝ≥0∞)
    (hmem : ∀ n u, MeasurableSet {b | u ∈ s n b})
    (hF : ∀ u, Measurable fun b => F b u) :
    Measurable (fun b => ∑' n, ∑ u ∈ s n b, F b u) := by
  classical
  have heq (b : β) (n : ℕ) : (∑ u ∈ s n b, F b u) =
      ∑' u : ι, if u ∈ s n b then F b u else 0 := by
    symm
    calc
      _ = ∑ u ∈ s n b, if u ∈ s n b then F b u else 0 :=
        tsum_eq_sum (by intro u hu; exact ite_eq_right hu)
      _ = _ := by simp
  simp_rw [heq]
  exact Measurable.tsum fun n => Measurable.tsum fun u =>
    Measurable.ite (hmem n u) (hF u) measurable_const

/-- Measurability of the overshoot mass for any measurable real test. -/
theorem measurable_highBarrierLaplaceMass (L x : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    Measurable (highBarrierLaplaceMass L x f) := by
  classical
  unfold highBarrierLaplaceMass laplaceMassOfMeasure
  simp only [highBarrierOvershootMeasure, lintegral_sum_measure,
    lintegral_finsetSum_measure, lintegral_dirac]
  apply measurable_tsum_sum
  · intro n u
    have hgen : MeasurableSet {ω : ReproductionField | u ∈ generation (tree ω) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
    have hpath : MeasurableSet {ω : ReproductionField |
        ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} := by
      rw [show {ω : ReproductionField |
          ∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L} =
          ⋂ k : Fin u.length, {ω | position x ω (u.take k.val) ∈ Set.Icc 0 L} by
        ext ω
        simp [Fin.forall_iff]]
      exact MeasurableSet.iInter fun k =>
        measurableSet_Icc.preimage (measurable_position x (u.take k.val))
    have hhit : MeasurableSet {ω : ReproductionField | L < position x ω u} :=
      measurableSet_lt measurable_const (measurable_position x u)
    simpa only [Set.ofPred_mem_eq, Finset.mem_filter, Set.ofPred_and] using
      hgen.inter (hpath.inter hhit)
  · intro u
    exact ENNReal.measurable_ofReal.comp
      (hf.comp ((measurable_position x u).sub measurable_const))

end BGW.BranchingRandomWalk.CriticalDaryOvershootMoments
