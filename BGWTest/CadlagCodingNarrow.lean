/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGWTest.CadlagFixture

/-!
# Concrete càdlàg chord-coding example

A piecewise affine path with two upward jumps verifies the deterministic chord-coding hypotheses.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- Symmetry gives the reversed chord `(47/50,1/5)`. -/
private theorem reversed_oneFifth_mem_cadlagChordRelation_acceptanceCadlag :
    (acceptanceFortySevenFiftieths, acceptanceOneFifth) ∈
      cadlagChordRelation acceptanceCadlag := by
  exact (cadlagChordRelation_symm acceptanceCadlag).mp
    (Or.inr (Or.inl isFirstReturn_acceptanceCadlag_oneFifth))

/-- The full test chord family is noncrossing, instantiating the maintained theorem. -/
private theorem nonCrossingFamily_cadlagChordRelation_acceptanceCadlag :
    NonCrossingFamily (cadlagChordRelation acceptanceCadlag) := by
  exact nonCrossingFamily_cadlagChordRelation acceptanceCadlag leftLim_le_acceptanceCadlag

/-- The two nested nondegenerate chords `(1/5,47/50)` and `(7/10,41/50)` are noncrossing. -/
private theorem nonCrossingPair_acceptanceCadlag_nested :
    NonCrossingPair (acceptanceOneFifth, acceptanceFortySevenFiftieths)
      (acceptanceSevenTenths, acceptanceFortyOneFiftieths) := by
  exact nonCrossingFamily_cadlagChordRelation_acceptanceCadlag
    (acceptanceOneFifth, acceptanceFortySevenFiftieths)
    (Or.inr (Or.inl isFirstReturn_acceptanceCadlag_oneFifth))
    (acceptanceSevenTenths, acceptanceFortyOneFiftieths)
    (Or.inr (Or.inl isFirstReturn_acceptanceCadlag_sevenTenths))

/-- The test path instantiates graph closedness with all basic path hypotheses and H1–H4
nonvacuously. -/
private theorem isClosed_cadlagChordRelation_acceptanceCadlag :
    IsClosed (cadlagChordRelation acceptanceCadlag) := by
  exact isClosed_cadlagChordRelation acceptanceCadlag acceptanceCadlag_zero acceptanceCadlag_one
    acceptanceCadlag_pos leftLim_le_acceptanceCadlag distinctIntervalMinima_acceptanceCadlag
    dropsAfterPositiveJump_acceptanceCadlag dropsBeforePositiveJump_acceptanceCadlag
    jumpsBeforeLocalMinimum_acceptanceCadlag

/-- The test path instantiates exact equality with the unclosed raw coded set. -/
private theorem coe_cadlagCompacts_acceptanceCadlag :
    (cadlagCompacts acceptanceCadlag : Set ClosedDisk) =
      codedSet (cadlagChordRelation acceptanceCadlag) := by
  exact coe_cadlagCompacts acceptanceCadlag acceptanceCadlag_zero acceptanceCadlag_one
    acceptanceCadlag_pos leftLim_le_acceptanceCadlag distinctIntervalMinima_acceptanceCadlag
    dropsAfterPositiveJump_acceptanceCadlag dropsBeforePositiveJump_acceptanceCadlag
    jumpsBeforeLocalMinimum_acceptanceCadlag

/-- The concrete nested-jump example codes a geodesic lamination. -/
private theorem isGeodesicLamination_cadlagCompacts_acceptanceCadlag :
    IsGeodesicLamination (cadlagCompacts acceptanceCadlag) := by
  exact isGeodesicLamination_cadlagCompacts acceptanceCadlag leftLim_le_acceptanceCadlag

end

end BGW.Laminations
