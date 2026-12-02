/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxUniformized
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCutoff
import BGW.Probability.TimeChange.LogJumpGeneratorAuxDensity

/-!
# Identification of the selected cutoff Feller law

Every truncated Feller model agrees with the explicit uniformization. This follows from applying
generator convergence to a constant sequence of approximants.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace BGW.Probability.TimeChange.LogJumpApproximationCutoffLaw

open BGW.Skorokhod BGW.Probability.Feller LogJumpApproximation LogJumpApproximationCutoff

private theorem truncatedLaw_eq_uniformized (data : LogJumpGeneratorData) (hdata : data.Valid)
    [IsMarkovKernel data.P] (n : ℕ) (T : ℝ≥0) (x : ℝ)
    (Q : TruncatedFellerModel data n T)
    (hconvergence : ∀ (S : C0FellerSemigroup ℝ)
      (A : C₀(ℝ, ℝ) → C₀(ℝ, ℝ))
      (P : HasFellerPathLaw S (T := (T : ℝ))), IsGeneratorCoreOn S A smoothCompactSupportCore →
      (∀ f, f ∈ smoothCompactSupportCore →
        Tendsto (fun _ : ℕ => ‖Q.generator f - A f‖) atTop (𝓝 0)) →
      Tendsto (fun _ : ℕ => Q.path.pathLaw x) atTop (𝓝 (P.pathLaw x)))
    {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ y, truncatedJumpKernel data n y univ ≤ C) :
    letI := isMarkovKernel_paddedJumpKernel data n hC₀ hCtop hq
    (Q.path.pathLaw x : Measure (D (T : ℝ) ℝ)) =
      uniformizedPathLaw (paddedJumpKernel data n C) C.toNNReal T x := by
  let _ := isMarkovKernel_paddedJumpKernel data n hC₀ hCtop hq
  obtain ⟨S, A, hgen, hA, hpaths⟩ := exists_uniformized_feller_model
    (paddedJumpKernel data n C) C.toNNReal (paddedKernel_preservesC0 data hdata n hC₀ hCtop hq)
  obtain ⟨P, hP⟩ := hpaths T
  have hcore : IsGeneratorCoreOn S A smoothCompactSupportCore := by
    refine ⟨fun f _ => hgen.semigroup_derivative f Submodule.mem_top, ?_⟩
    intro f g hg
    have he : A f = g := tendsto_nhds_unique_of_eventuallyEq
      (hgen.semigroup_derivative f Submodule.mem_top) hg (EventuallyEq.rfl)
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (dense_smoothCompactSupportCore_aux f)
    exact ⟨u, hu, hlim, he ▸ (A.continuous.continuousAt.tendsto.comp hlim)⟩
  have hAeq (f : C₀(ℝ, ℝ)) (hf : f ∈ smoothCompactSupportCore) : Q.generator f = A f := by
    ext y
    rw [Q.generator_eq f hf y, hA]
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      (paddedGenerator_formula data hdata n hC₀ hCtop hq f y).symm
  have hlim := hconvergence S A P hcore (fun f hf => by simp [hAeq f hf])
  rw [tendsto_nhds_unique tendsto_const_nhds hlim]
  exact hP x

private theorem jumpMeasure_eq_cutoff_of_le_log (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (hx : x ≤ Real.log n) :
    cemeteryJumpMeasure data n (x : WithTop ℝ) =
      cemeteryJumpMeasure (cutoffData data n) n (x : WithTop ℝ) := by
  change (interpJumpMeasure data n x).map _ =
    (interpJumpMeasure (cutoffData data n) n x).map _
  congr 1
  by_cases hn : n = 0
  · subst n
    simp [interpJumpMeasure, cutoffData, interpFraction, interpFloor]
  · have hcast : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hx' : (n : ℝ) * Real.exp x ≤ (n : ℝ) ^ 2 := by
      calc
        _ ≤ (n : ℝ) * Real.exp (Real.log n) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hcast.le
        _ = _ := by rw [Real.exp_log hcast, pow_two]
    have hfloor : interpFloor n x ≤ n ^ 2 := by
      unfold interpFloor
      calc
        _ ≤ ⌊(n : ℝ) ^ 2⌋₊ := Nat.floor_mono hx'
        _ = _ := by rw [← Nat.cast_pow, Nat.floor_natCast]
    by_cases hnext : interpFloor n x + 1 ≤ n ^ 2
    · exact interpJumpMeasure_eq_cutoffData data n x hnext
    · have hboundary : interpFloor n x = n ^ 2 := by omega
      have hge : (n : ℝ) ^ 2 ≤ (n : ℝ) * Real.exp x := by
        have h := Nat.floor_le (show 0 ≤ (n : ℝ) * Real.exp x by positivity)
        change ((interpFloor n x : ℕ) : ℝ) ≤ _ at h
        rw [hboundary, Nat.cast_pow] at h
        exact h
      have hfrac : interpFraction n x = 0 :=
        interpFraction_of_integer n x ⟨n ^ 2, by simpa using hx'.antisymm hge⟩
      simp [interpJumpMeasure, cutoffData, hfloor, hfrac]

private theorem normalizedKernel_eq_cutoff_of_le_log (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) {x y : ℝ} (Q : MinimalCemeteryProcess data n x)
    (hy : y ≤ Real.log n) :
    Q.jumpKernel (y : WithTop ℝ) =
      (cutoffMinimalProcess data hdata n x).jumpKernel (y : WithTop ℝ) := by
  have hj := jumpMeasure_eq_cutoff_of_le_log data n y hy
  have hq : cemeteryRate data n (y : WithTop ℝ) =
      cemeteryRate (cutoffData data n) n (y : WithTop ℝ) :=
    congrArg (fun m : Measure (WithTop ℝ) => m univ) hj
  rw [Q.jumpKernel_apply, (cutoffMinimalProcess data hdata n x).jumpKernel_apply, hq, hj]

end BGW.Probability.TimeChange.LogJumpApproximationCutoffLaw
