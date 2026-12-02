/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.DecoratedFaces
import BGWTest.CadlagFixture
import BGW.Laminations.ChordCrossing

/-!
# Narrow test tests for maximal decorated faces

These tests check closedness, the raw chord union, and maximality on the càdlàg fixture at
labels zero and one. A crossing chord tests the compatibility premise. The endpoint and fan
membership checks are in `BGWTest/DecoratedFacesNarrow.lean`.
-/

open Lean Elab Command in
run_cmd do
  for m in (← getEnv).allImportedModuleNames do
    if (`BGW.StableTrees.LeafConditioning).isPrefixOf m ||
        (`BrownianMotion).isPrefixOf m || (`KolmogorovExtension4).isPrefixOf m then
      throwError "Unexpected import in the decorated-face consumer: {m}"

open Set
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The boundary time `22/25` in the second arc of the `1/5` face. -/
private noncomputable def facesTwentyTwoTwentyFifths : unitInterval :=
  acceptanceTime (22 / 25) (by norm_num)

/-- At the all-zero labelling, `(1/2,47/50)` is incompatible with the decorated raw relation:
the fan chord `(1/5,22/25)` has strictly alternating endpoints with it. -/
private theorem oneHalf_fortySevenFiftieths_not_compatible_triangulated_zero :
    ¬ ∀ q ∈ triangulatedChordRelation acceptanceCadlag (fun _ => 0),
      NonCrossingPair (acceptanceOneHalf, acceptanceFortySevenFiftieths) q := by
  intro hcompat
  have hu : 0 < acceptanceCadlag acceptanceOneFifth -
      Function.leftLim acceptanceCadlag acceptanceOneFifth := by
    rw [jump_acceptanceCadlag_oneFifth]
    norm_num
  have hv : jumpLabelPoint acceptanceCadlag acceptanceOneFifth 1 =
      acceptanceFortySevenFiftieths := by
    have h := isFirstReturn_jumpLabelPoint_one acceptanceCadlag acceptanceCadlag_one
      acceptanceCadlag_pos hu
    exact Subtype.ext (h.2.trans isFirstReturn_acceptanceCadlag_oneFifth.2.symm)
  have hur : acceptanceOneFifth ≤ facesTwentyTwoTwentyFifths := by
    norm_num [acceptanceOneFifth, facesTwentyTwoTwentyFifths, acceptanceTime]
  have hr : facesTwentyTwoTwentyFifths ∈ faceBoundary acceptanceCadlag acceptanceOneFifth := by
    refine ⟨hur, ?_, ?_⟩
    · rw [hv]
      norm_num [facesTwentyTwoTwentyFifths, acceptanceFortySevenFiftieths, acceptanceTime]
    · apply le_antisymm ?_ (cadlagWindowInf_le acceptanceCadlag
        (t := facesTwentyTwoTwentyFifths) ⟨hur, le_rfl⟩)
      apply le_cadlagWindowInf acceptanceCadlag ⟨acceptanceOneFifth, le_rfl, hur⟩
      intro t ht
      have ht₁ : (1 : ℝ) / 5 ≤ t := ht.1
      have ht₂ : (t : ℝ) ≤ 22 / 25 := ht.2
      have hval : acceptanceCadlag facesTwentyTwoTwentyFifths = 1 := by
        norm_num [acceptanceCadlag, acceptancePath, facesTwentyTwoTwentyFifths, acceptanceTime]
      rw [hval]
      simp only [acceptanceCadlag, coe_mk, acceptancePath]
      split_ifs <;> norm_num at ht₁ ht₂ ⊢ <;> linarith
  have hfan : (acceptanceOneFifth, facesTwentyTwoTwentyFifths) ∈
      triangulatedChordRelation acceptanceCadlag (fun _ => 0) :=
    Or.inr ⟨acceptanceOneFifth, hu, facesTwentyTwoTwentyFifths, hr,
      Or.inl (by rw [jumpLabelPoint_zero])⟩
  have h₁ : acceptanceOneFifth < acceptanceOneHalf := by
    norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime]
  have h₂ : acceptanceOneHalf < facesTwentyTwoTwentyFifths := by
    norm_num [acceptanceOneHalf, facesTwentyTwoTwentyFifths, acceptanceTime]
  have h₃ : facesTwentyTwoTwentyFifths < acceptanceFortySevenFiftieths := by
    norm_num [facesTwentyTwoTwentyFifths, acceptanceFortySevenFiftieths, acceptanceTime]
  have h₄ : (acceptanceFortySevenFiftieths : ℝ) - acceptanceOneFifth < 1 := by
    norm_num [acceptanceOneFifth, acceptanceFortySevenFiftieths, acceptanceTime]
  exact BrownianAux.not_nonCrossingPair_of_alternating h₁ h₂ h₃ h₄
    (NonCrossingPair.symm (hcompat _ hfan))

/-- Raw closedness on the fixture at the all-zero leftmost and all-one labellings. -/
private theorem isClosed_triangulatedChordRelation_acceptance_zero_one :
    IsClosed (triangulatedChordRelation acceptanceCadlag (fun _ => 0)) ∧
      IsClosed (triangulatedChordRelation acceptanceCadlag (fun _ => 1)) := by
  constructor <;>
    exact isClosed_triangulatedChordRelation acceptanceCadlag acceptanceCadlag_zero
      acceptanceCadlag_one acceptanceCadlag_pos leftLim_le_acceptanceCadlag
      distinctIntervalMinima_acceptanceCadlag dropsAfterPositiveJump_acceptanceCadlag
      dropsBeforePositiveJump_acceptanceCadlag jumpsBeforeLocalMinimum_acceptanceCadlag _


/-- Raw-union equality on the fixture at the all-zero leftmost and all-one labellings. -/
private theorem coe_triangulatedCompacts_acceptance_zero_one :
    (triangulatedCompacts acceptanceCadlag (fun _ => 0) : Set ClosedDisk) =
        codedSet (triangulatedChordRelation acceptanceCadlag (fun _ => 0)) ∧
      (triangulatedCompacts acceptanceCadlag (fun _ => 1) : Set ClosedDisk) =
        codedSet (triangulatedChordRelation acceptanceCadlag (fun _ => 1)) := by
  constructor <;>
    exact coe_triangulatedCompacts acceptanceCadlag acceptanceCadlag_zero
      acceptanceCadlag_one acceptanceCadlag_pos leftLim_le_acceptanceCadlag
      distinctIntervalMinima_acceptanceCadlag dropsAfterPositiveJump_acceptanceCadlag
      dropsBeforePositiveJump_acceptanceCadlag jumpsBeforeLocalMinimum_acceptanceCadlag _


/-- Chord-adjoining maximality on the fixture at the all-zero leftmost and all-one labellings;
every basic and H1--H4 premise is supplied by `BGWTest.CadlagFixture`. -/
private theorem triangulatedCompacts_maximal_acceptance_zero_one :
    (∀ p : unitInterval × unitInterval,
      (∀ q ∈ triangulatedChordRelation acceptanceCadlag (fun _ => 0), NonCrossingPair p q) →
        chord p.1 p.2 ⊆
          (triangulatedCompacts acceptanceCadlag (fun _ => 0) : Set ClosedDisk)) ∧
    (∀ p : unitInterval × unitInterval,
      (∀ q ∈ triangulatedChordRelation acceptanceCadlag (fun _ => 1), NonCrossingPair p q) →
        chord p.1 p.2 ⊆
          (triangulatedCompacts acceptanceCadlag (fun _ => 1) : Set ClosedDisk)) := by
  constructor <;>
    exact triangulatedCompacts_maximal acceptanceCadlag acceptanceCadlag_zero
      acceptanceCadlag_one acceptanceCadlag_pos leftLim_le_acceptanceCadlag
      distinctIntervalMinima_acceptanceCadlag dropsAfterPositiveJump_acceptanceCadlag
      dropsBeforePositiveJump_acceptanceCadlag jumpsBeforeLocalMinimum_acceptanceCadlag _

end

end BGW.Laminations
