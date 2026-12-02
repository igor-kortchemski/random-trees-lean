/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.StableExcursion
public import BGWTest.CadlagFixture

/-!
# Checks for stable-excursion regularity

Narrow consumer of `BGW.Laminations.StableExcursion` (Proposition 2.10 of [Kortchemski2014]): at
`θ = 3/2` the combined theorem supplies the five regularity predicates H0–H4 and the
nonnegative-jump wrapper, and a control path from `BGWTest.CadlagFixture` exercises each
predicate concretely (the identically zero path fails H0).
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Laminations

noncomputable section

/-! ## Narrow consumer: law projection and deterministic-client assembly

This test exercises the two main uses of `BGW.Laminations.StableExcursion` at `θ = 3/2`: the
projections of the simultaneous regularity theorem onto H0–H4, and the application of
`tendsto_walkCompacts` to almost every excursion path. -/

/-- Test at `θ = 3/2`: the combined public theorem supplies all five predicates directly.
The narrow test also checks the five projections separately, in the same order. -/
private theorem acceptance_threeHalves_regular :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)),
      DenseJumpTimes Z ∧ DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
        DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z := by
  exact ae_stableLaminationRegularity_levyExcLaw ⟨by norm_num, by norm_num⟩

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DenseJumpTimes Z :=
  acceptance_threeHalves_regular.mono fun _ h => h.1

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DistinctIntervalMinima Z :=
  acceptance_threeHalves_regular.mono fun _ h => h.2.1

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DropsAfterPositiveJump Z :=
  acceptance_threeHalves_regular.mono fun _ h => h.2.2.1

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DropsBeforePositiveJump Z :=
  acceptance_threeHalves_regular.mono fun _ h => h.2.2.2.1

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), JumpsBeforeLocalMinimum Z :=
  acceptance_threeHalves_regular.mono fun _ h => h.2.2.2.2

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DenseJumpTimes Z :=
  ae_denseJumpTimes_levyExcLaw ⟨by norm_num, by norm_num⟩

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DistinctIntervalMinima Z :=
  ae_distinctIntervalMinima_levyExcLaw ⟨by norm_num, by norm_num⟩

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DropsAfterPositiveJump Z :=
  ae_dropsAfterPositiveJump_levyExcLaw ⟨by norm_num, by norm_num⟩

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), DropsBeforePositiveJump Z :=
  ae_dropsBeforePositiveJump_levyExcLaw ⟨by norm_num, by norm_num⟩

example :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)), JumpsBeforeLocalMinimum Z :=
  ae_jumpsBeforeLocalMinimum_levyExcLaw ⟨by norm_num, by norm_num⟩

/-- Test at `θ = 3/2`: after intersecting the combined theorem, the nonnegative-jump
wrapper and `levyExcLaw_endpoints_pos`, every path argument of `tendsto_walkCompacts` is filled
by a public law-level theorem. Only the stochastic path and leaf-clock inputs remain. -/
private theorem acceptance_tendsto_walkCompacts_threeHalves :
    ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2) : Measure (D 1 ℝ)),
      ∀ (x : ℕ → List ℤ) (B : ℕ → ℝ),
        (∀ n, IsTreeExcursion (x n)) → (∀ n, 0 < B n) →
        Tendsto (fun n => stepPath (x n) (B n)) atTop (𝓝 Z) →
        UniformLeafClock x →
        Tendsto (fun n => walkCompacts (x n)) atTop (𝓝 (cadlagCompacts Z)) := by
  filter_upwards [ae_stableLaminationRegularity_levyExcLaw
      (θ := 3 / 2) ⟨by norm_num, by norm_num⟩,
    ae_leftLim_le_levyExcLaw (θ := 3 / 2) ⟨by norm_num, by norm_num⟩,
    levyExcLaw_endpoints_pos (θ := 3 / 2) ⟨by norm_num, by norm_num⟩]
    with Z hreg hjump hend
  intro x B hx hB hlim hclock
  exact tendsto_walkCompacts Z x B hx hB hlim hclock hend.1 hend.2.2.1 hend.2.1 hjump
    hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.1 hreg.2.2.2.2

/-- Test control: the identically zero càdlàg path has no nonzero jump and therefore fails
H0, showing that H0 is not trivially true. This is separate from the two-jump H1--H4 fixture. -/
private theorem acceptance_zeroPath_fails_h0 :
    ¬ DenseJumpTimes (⟨fun _ => 0, IsCadlag.const⟩ : D 1 ℝ) := by
  intro h
  change Dense {s | pathJump (⟨fun _ => 0, IsCadlag.const⟩ : D 1 ℝ) s ≠ 0} at h
  obtain ⟨s, hs⟩ := h.nonempty
  change (0 : ℝ) - Function.leftLim (fun _ : unitInterval => (0 : ℝ)) s ≠ 0 at hs
  have hl : Function.leftLim (fun _ : unitInterval => (0 : ℝ)) s = 0 :=
    continuous_const.continuousAt.continuousWithinAt.leftLim_eq
  exact hs (by rw [hl, sub_zero])

example : DistinctIntervalMinima acceptanceCadlag :=
  distinctIntervalMinima_acceptanceCadlag

example : DropsAfterPositiveJump acceptanceCadlag :=
  dropsAfterPositiveJump_acceptanceCadlag

example : DropsBeforePositiveJump acceptanceCadlag :=
  dropsBeforePositiveJump_acceptanceCadlag

example : JumpsBeforeLocalMinimum acceptanceCadlag :=
  jumpsBeforeLocalMinimum_acceptanceCadlag

example : IsFirstReturn acceptanceCadlag acceptanceOneFifth acceptanceFortySevenFiftieths :=
  isFirstReturn_acceptanceCadlag_oneFifth

example : IsFirstReturn acceptanceCadlag acceptanceSevenTenths acceptanceFortyOneFiftieths :=
  isFirstReturn_acceptanceCadlag_sevenTenths

example : ∃ Z, DenseJumpTimes Z := by
  have h := ae_denseJumpTimes_levyExcLaw (θ := 3 / 2) ⟨by norm_num, by norm_num⟩
  exact h.exists

end

end BGW.Laminations

