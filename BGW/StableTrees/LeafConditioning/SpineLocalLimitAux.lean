/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Conditioning.Basics
public import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
public import BGW.StableTrees.LeafConditioning.LocalEstimates.Defs
public import BGW.StableTrees.OffspringMean
import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.LocalLattice
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedSpan
import BGW.StableTrees.LeafConditioning.LeafMass.YLaw
import BGW.StableTrees.Attraction.TransformConvergence

/-!
# Analytic adapters for leaf-conditioned spinal local limits

The marked block-walk lattice local limit theorem gives a limit for the normalized exact
leaf mass of a fixed nonempty forest at index two and arithmetic factor one.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction
open scoped ENNReal Topology

namespace BGW.StableTrees.LeafConditioning

/-- The normalized leaf mass of a fixed nonempty forest converges to the forest size
times the index-two stable density at zero when the arithmetic factor is one. -/
theorem tendsto_normed_psi {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ 2 a) (hg : arithFactor μ {0} = 1) (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => (n : ℝ) * normB μ 2 ((n : ℝ) / (μ 0).toReal) *
      (psi μ n j).toReal) atTop (𝓝 ((j : ℝ) * Scalar.stableDensity 2 0)) := by
  have hA : μ.toMeasure ({0} : Set ℕ) ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      hc.apply_zero_ne_zero hne
  obtain ⟨hprob, hi, hm⟩ := GeneralAInf.BlockStable.blockStep_firstMoment hc hA
  let ν := blockStep μ {0}
  let B : ℕ → ℝ := fun n => normB μ 2 ((n : ℝ) / (μ 0).toReal)
  let : IsProbabilityMeasure ν := hprob
  change mean ν = 0 at hm
  have hattr : IsStableAttracted ν 2 (mean ν) B := by
    rw [hm]
    simpa only [ν, B, normB,
      PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      GeneralAInf.BlockStable.blockStep_isStableAttracted hc hne hDA hA
  have hmono : Monotone B := by
    simpa only [B, normB, PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      GeneralAInf.BlockStable.monotone_norming_floor hc hne hDA hA
  obtain ⟨hs, hr⟩ := GeneralA.MarkedSpan.blockLaw_span hc hne hA
  have htop : Tendsto B atTop atTop := Attraction.TransformConvergence.tendsto_atTop ν hattr
  have herr : Tendsto (fun n => B n * intWalkProb ν n (-(j : ℤ)) -
      Scalar.stableDensity 2 ((-(j : ℝ)) / B n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := LeafMass.YLaw.llt_lattice_abstract ν hi hs (-1) hr hmono hattr
      (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN n hn (-(j : ℤ))
    have hres : (-(j : ℤ)) - (n : ℤ) * (-1) = (n : ℤ) - j := by ring
    simp only [hm, mul_zero, sub_zero, hres, Int.cast_neg, Int.cast_natCast] at h
    simp [hg] at h
    rw [Real.dist_eq, sub_zero]
    exact h.trans_lt (half_lt_self hε)
  have harg : Tendsto (fun n => (-(j : ℝ)) / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hd : ContinuousAt (Scalar.stableDensity 2) 0 :=
    (Scalar.continuous_stableDensity (α := (2 : ℝ)) (by norm_num)).continuousAt
  have hp : Tendsto (fun n => Scalar.stableDensity 2 ((-(j : ℝ)) / B n)) atTop
      (𝓝 (Scalar.stableDensity 2 0)) := by
    change Tendsto ((Scalar.stableDensity 2) ∘ fun n => (-(j : ℝ)) / B n) atTop
      (𝓝 (Scalar.stableDensity 2 0))
    exact hd.tendsto.comp harg
  have hwalk := herr.add hp
  simp only [sub_add_cancel, zero_add] at hwalk
  have heq : (fun n : ℕ => (n : ℝ) * B n * (psi μ n j).toReal) =ᶠ[atTop]
      (fun n => (j : ℝ) * (B n * intWalkProb ν n (-(j : ℤ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [LeafLimitsGeneral.LocalLattice.psi_eq_blockWalk hc hne hn hj]
    simp only [intWalkProb, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change (n : ℝ) * B n * _ = _
    field_simp
    simp only [Measure.real, ν]
  exact (hwalk.const_mul (j : ℝ)).congr' heq.symm

end BGW.StableTrees.LeafConditioning
