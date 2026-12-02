/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.RealAttraction
public import BGW.StableTrees.Attraction.Defs
public import BGW.StableTrees.Scalar.FiniteVariance

/-!
# Integer and offspring real stable attraction

This module casts integer step laws to real laws and transports centered integer stable attraction
and offspring stable-domain witnesses to the real-walk formulation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology

namespace BGW.StableTrees
open BGW.Probability.RandomWalk

open BGW.Probability.RealWalk

/-! ### Bridge from the integer predicate -/

/-- The cast pushforward of an integer step law to `ℝ`. -/
noncomputable def castLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] : ProbabilityMeasure ℝ :=
  ⟨ν.map (fun z : ℤ => (z : ℝ)), inferInstance⟩

private theorem map_intWalk_cast_succ (ν : Measure ℤ) (n : ℕ) :
    ((BGW.Probability.RandomWalk.intWalk ν (n + 1)).map (fun z : ℤ => (z : ℝ))) =
      ((BGW.Probability.RandomWalk.intWalk ν n).map (fun z : ℤ => (z : ℝ))) ∗
        (ν.map (fun z : ℤ => (z : ℝ))) := by
  simpa only [BGW.Probability.RandomWalk.intWalk, Int.coe_castAddHom] using
    (Measure.map_conv_addMonoidHom (Int.castAddHom ℝ) (by fun_prop) :
      ((BGW.Probability.RandomWalk.intWalk ν n ∗ ν).map (fun z : ℤ => (z : ℝ))) =
        ((BGW.Probability.RandomWalk.intWalk ν n).map (fun z : ℤ => (z : ℝ))) ∗
          (ν.map (fun z : ℤ => (z : ℝ))))

/-- The real sum law of cast integer steps is the cast of the integer walk law. -/
theorem sumLaw_castLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (sumLaw (castLaw ν) n : Measure ℝ) =
      (BGW.Probability.RandomWalk.intWalk ν n).map (fun z : ℤ => (z : ℝ)) := by
  induction n with
  | zero =>
      rw [sumLaw_zero]
      simp [BGW.Probability.RandomWalk.intWalk]
  | succ n ih =>
      rw [sumLaw_succ, map_intWalk_cast_succ, ih]
      change Measure.map (fun z : ℤ => (z : ℝ)) (BGW.Probability.RandomWalk.intWalk ν n) ∗
          (ν.map (fun z : ℤ => (z : ℝ))) =
        Measure.map (fun z : ℤ => (z : ℝ)) (BGW.Probability.RandomWalk.intWalk ν n) ∗
          (ν.map (fun z : ℤ => (z : ℝ)))
      rfl

/-- (b) The existing integer attraction predicate (`Attraction/Defs.lean`, centering `0`)
implies the real one for the cast step law, with the same normalizer; uses
`eq_stableLaw_of_laplace` to identify the limit. -/
theorem Attraction.IsStableAttracted.isRealStableAttracted {ν : Measure ℤ}
    [IsProbabilityMeasure ν] {θ : ℝ} {B : ℕ → ℝ}
    (h : Attraction.IsStableAttracted ν θ 0 B) :
    IsRealStableAttracted (castLaw ν) θ B := by
  obtain ⟨X, hX, hL, hconv⟩ := h.converges
  have hXeq : X = (stableLaw θ : Measure ℝ) :=
    eq_stableLaw_of_laplace h.alpha_mem hL
  have hpos : ∀ᶠ n in atTop, 0 < B n := by
    obtain ⟨N, hN⟩ := h.pos
    exact (eventually_ge_atTop N).mono hN
  refine ⟨h.alpha_mem, hpos, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hconv' : Tendsto
      (fun n => ∫ x, f x ∂(scaledSumLaw (castLaw ν) B n : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂X)) := by
    refine (hconv f).congr' ?_
    filter_upwards [] with n
    have hmap : (scaledSumLaw (castLaw ν) B n : Measure ℝ) =
        (BGW.Probability.RandomWalk.intWalk ν n).map (fun z : ℤ => (z : ℝ) / B n) := by
      change Measure.map (fun x : ℝ => x / B n) (sumLaw (castLaw ν) n : Measure ℝ) = _
      rw [sumLaw_castLaw]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hmap]
    have hfun : (fun z : ℤ => ((z : ℝ) - (n : ℝ) * 0) / B n) =
        (fun z : ℤ => (z : ℝ) / B n) := by
      funext z
      simp
    rw [hfun]
  simpa [hXeq] using hconv'

/-- The real offspring step law `K - 1`, as a cast of `stepLaw μ`. -/
noncomputable def realOffspringStepLaw (μ : PMF ℕ) : ProbabilityMeasure ℝ :=
  castLaw (stepLaw μ)

/-- (c) Offspring bridge, through `stableDomain_isStableAttracted` and (b). -/
theorem StableDomain.isRealStableAttracted {μ : PMF ℕ} {θ : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ θ a) :
    IsRealStableAttracted (realOffspringStepLaw μ) θ a := by
  exact Attraction.IsStableAttracted.isRealStableAttracted
    (Attraction.stableDomain_isStableAttracted h)


end BGW.StableTrees
