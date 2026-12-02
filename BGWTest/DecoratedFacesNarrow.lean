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
# Narrow test tests for decorated faces

Concrete endpoint, intermediate-label, face-boundary and noncrossing checks on
the càdlàg fixture.
-/

open Lean Elab Command in
run_cmd do
  for m in (← getEnv).allImportedModuleNames do
    if (`BGW.StableTrees.LeafConditioning).isPrefixOf m ||
        (`BrownianMotion).isPrefixOf m || (`KolmogorovExtension4).isPrefixOf m then
      throwError "Unexpected import in the decorated-face consumer: {m}"

open Set Filter Topology
open TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The right endpoint of a first return from a fixed start is unique. -/
private theorem isFirstReturn_right_unique (Z : D 1 ℝ) {s t u : unitInterval}
    (ht : IsFirstReturn Z s t) (hu : IsFirstReturn Z s u) : t = u := by
  exact Subtype.ext (ht.2.trans hu.2.symm)

/-- The time `7/20`, the label-`1/3` special vertex of the `1/5` jump. -/
private noncomputable def facesSevenTwentieths : unitInterval :=
  acceptanceTime (7 / 20) (by norm_num)

/-- The time `22/25`, the first return of `1/2` and the left end of the second boundary arc of the
`1/5` face. -/
private noncomputable def facesTwentyTwoTwentyFifths : unitInterval :=
  acceptanceTime (22 / 25) (by norm_num)

/-- The time `9/10`, inside the second boundary arc of the `1/5` face. -/
private noncomputable def facesNineTenths : unitInterval :=
  acceptanceTime (9 / 10) (by norm_num)

/-- The time `91/100`, the label-`5/6` special vertex of the `1/5` jump. -/
private noncomputable def facesNinetyOneHundredths : unitInterval :=
  acceptanceTime (91 / 100) (by norm_num)

/-- The label `1/3`. -/
private noncomputable def facesOneThird : unitInterval :=
  acceptanceTime (1 / 3) (by norm_num)

/-- The label `2/3`. -/
private noncomputable def facesTwoThirds : unitInterval :=
  acceptanceTime (2 / 3) (by norm_num)

/-- The label `5/6`. -/
private noncomputable def facesFiveSixths : unitInterval :=
  acceptanceTime (5 / 6) (by norm_num)

/-- The labelling with label `1/3` at the jump `1/5` and `0` elsewhere. -/
private noncomputable def facesThirdLabelling (t : unitInterval) : unitInterval :=
  if t = acceptanceOneFifth then facesOneThird else 0

/-- A labelling equal to the all-zero labelling at both positive jumps but not at `1/2`. -/
private noncomputable def facesOffJumpLabelling (t : unitInterval) : unitInterval :=
  if t = acceptanceOneHalf then 1 else 0

/-- Label-zero endpoint fan apex at the jump `1/5`. -/
private theorem jumpLabelPoint_acceptance_oneFifth_zero :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth 0 = acceptanceOneFifth := by
  exact jumpLabelPoint_zero acceptanceCadlag acceptanceOneFifth

/-- Label-one endpoint fan apex at the jump `1/5` is its first return `47/50`. -/
private theorem jumpLabelPoint_acceptance_oneFifth_one :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth 1 = acceptanceFortySevenFiftieths := by
  apply isFirstReturn_right_unique acceptanceCadlag
  · apply isFirstReturn_jumpLabelPoint_one acceptanceCadlag acceptanceCadlag_one
      acceptanceCadlag_pos
    rw [jump_acceptanceCadlag_oneFifth]
    norm_num
  · exact isFirstReturn_acceptanceCadlag_oneFifth

/-- Both endpoint apexes at the second jump `7/10`: itself and its first return `41/50`. -/
private theorem jumpLabelPoint_acceptance_sevenTenths :
    jumpLabelPoint acceptanceCadlag acceptanceSevenTenths 0 = acceptanceSevenTenths ∧
      jumpLabelPoint acceptanceCadlag acceptanceSevenTenths 1 = acceptanceFortyOneFiftieths := by
  refine ⟨jumpLabelPoint_zero _ _, ?_⟩
  apply isFirstReturn_right_unique acceptanceCadlag
  · apply isFirstReturn_jumpLabelPoint_one acceptanceCadlag acceptanceCadlag_one
      acceptanceCadlag_pos
    rw [leftLim_acceptanceCadlag_sevenTenths]
    norm_num [acceptanceCadlag, acceptancePath, acceptanceSevenTenths, acceptanceTime]
  · exact isFirstReturn_acceptanceCadlag_sevenTenths

/-- Intermediate labels at the jump `1/5`: `p(1/3) = 7/20`, `p(2/3) = 1/2`, `p(5/6) = 91/100`. -/
private theorem jumpLabelPoint_acceptance_oneFifth_eq (x r : unitInterval)
    (hur : acceptanceOneFifth ≤ r)
    (hZr : acceptanceCadlag r = acceptanceCadlag acceptanceOneFifth -
      (acceptanceCadlag acceptanceOneFifth - Function.leftLim acceptanceCadlag acceptanceOneFifth) *
        (x : ℝ))
    (hmin : ∀ s, acceptanceOneFifth ≤ s →
      acceptanceCadlag s = acceptanceCadlag acceptanceOneFifth -
        (acceptanceCadlag acceptanceOneFifth -
          Function.leftLim acceptanceCadlag acceptanceOneFifth) * (x : ℝ) → r ≤ s) :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth x = r := by
  rw [jumpLabelPoint_eq_sInf_level acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
    leftLim_le_acceptanceCadlag]
  exact le_antisymm (sInf_le ⟨hur, hZr⟩)
    (le_sInf fun s hs => hmin s hs.1 hs.2)

local macro "faces_path_num" : tactic =>
  `(tactic| simp only [acceptanceCadlag, coe_mk, acceptancePath] <;>
    (try split_ifs) <;> norm_num <;> first | (exfalso; order) | linarith)

private theorem jumpLabelPoint_acceptance_oneFifth_intermediate :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth facesOneThird = facesSevenTwentieths ∧
      jumpLabelPoint acceptanceCadlag acceptanceOneFifth facesTwoThirds = acceptanceOneHalf ∧
      jumpLabelPoint acceptanceCadlag acceptanceOneFifth facesFiveSixths =
        facesNinetyOneHundredths := by
  refine ⟨?_, ?_, ?_⟩
  · apply jumpLabelPoint_acceptance_oneFifth_eq
    · norm_num [acceptanceOneFifth, facesSevenTwentieths, acceptanceTime]
    · rw [leftLim_acceptanceCadlag_oneFifth]
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, facesSevenTwentieths,
        facesOneThird, acceptanceTime]
    · intro s hs hZs
      rw [leftLim_acceptanceCadlag_oneFifth] at hZs
      by_contra h
      have hsr : s < facesSevenTwentieths := lt_of_not_ge h
      have hs1 : (1 : ℝ) / 5 ≤ s := hs
      have hs2 : (s : ℝ) < 7 / 20 := hsr
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, facesOneThird,
        acceptanceTime] at hZs
      split_ifs at hZs <;> linarith
  · apply jumpLabelPoint_acceptance_oneFifth_eq
    · norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime]
    · rw [leftLim_acceptanceCadlag_oneFifth]
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, acceptanceOneHalf,
        facesTwoThirds, acceptanceOneHalf, acceptanceTime]
    · intro s hs hZs
      rw [leftLim_acceptanceCadlag_oneFifth] at hZs
      by_contra h
      have hsr : s < acceptanceOneHalf := lt_of_not_ge h
      have hs1 : (1 : ℝ) / 5 ≤ s := hs
      have hs2 : (s : ℝ) < 1 / 2 := hsr
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, facesTwoThirds,
        acceptanceTime] at hZs
      split_ifs at hZs <;> norm_num at hZs <;> linarith
  · apply jumpLabelPoint_acceptance_oneFifth_eq
    · norm_num [acceptanceOneFifth, facesNinetyOneHundredths, acceptanceTime]
    · rw [leftLim_acceptanceCadlag_oneFifth]
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth,
        facesNinetyOneHundredths, facesFiveSixths, acceptanceTime]
    · intro s hs hZs
      rw [leftLim_acceptanceCadlag_oneFifth] at hZs
      by_contra h
      have hsr : s < facesNinetyOneHundredths := lt_of_not_ge h
      have hs1 : (1 : ℝ) / 5 ≤ s := hs
      have hs2 : (s : ℝ) < 91 / 100 := hsr
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, facesFiveSixths,
        acceptanceTime] at hZs
      split_ifs at hZs <;> linarith

/-- The exact-level identity at the jump `1/5` and label `5/6`: the path equals `3/4` at the
special vertex. -/
private theorem acceptanceCadlag_jumpLabelPoint_fiveSixths :
    acceptanceCadlag (jumpLabelPoint acceptanceCadlag acceptanceOneFifth facesFiveSixths) =
      3 / 4 := by
  calc
    acceptanceCadlag (jumpLabelPoint acceptanceCadlag acceptanceOneFifth facesFiveSixths) =
        acceptanceCadlag facesNinetyOneHundredths := by
      rw [jumpLabelPoint_acceptance_oneFifth_intermediate.2.2]
    _ = 3 / 4 := by
      norm_num [acceptanceCadlag, acceptancePath, facesNinetyOneHundredths, acceptanceTime]

/-- The two boundary arcs of the `1/5` face share the level `1` at `1/2` and `22/25`. -/
private theorem acceptanceCadlag_oneHalf_eq_twentyTwoTwentyFifths :
    acceptanceCadlag acceptanceOneHalf = 1 ∧ acceptanceCadlag facesTwentyTwoTwentyFifths = 1 := by
  constructor <;>
    norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf, facesTwentyTwoTwentyFifths,
      acceptanceOneHalf, acceptanceTime]

/-- The face boundary of the jump `1/5` is the union of the two arcs `[1/5,1/2]` and
`[22/25,47/50]`. -/
private theorem faceBoundary_acceptance_oneFifth :
    faceBoundary acceptanceCadlag acceptanceOneFifth =
      {r : unitInterval | (r : ℝ) ∈ Set.Icc (1 / 5) (1 / 2) ∨
        (r : ℝ) ∈ Set.Icc (22 / 25) (47 / 50)} := by
  have hmem : ∀ r : unitInterval, r ∈ faceBoundary acceptanceCadlag acceptanceOneFifth ↔
      acceptanceOneFifth ≤ r ∧ r ≤ jumpLabelPoint acceptanceCadlag acceptanceOneFifth 1 ∧
      ∀ t, acceptanceOneFifth ≤ t → t ≤ r → acceptanceCadlag r ≤ acceptanceCadlag t := by
    intro r
    constructor
    · intro hr
      refine ⟨hr.1, hr.2.1, ?_⟩
      intro t hut htr
      rw [hr.2.2]
      exact cadlagWindowInf_le acceptanceCadlag (t := t) ⟨hut, htr⟩
    · rintro ⟨hur, hrv, hmin⟩
      refine ⟨hur, hrv, le_antisymm ?_ (cadlagWindowInf_le acceptanceCadlag
        (t := r) ⟨hur, le_rfl⟩)⟩
      apply le_cadlagWindowInf acceptanceCadlag ⟨acceptanceOneFifth, le_rfl, hur⟩
      intro t ht
      exact hmin t ht.1 ht.2
  ext r
  rw [hmem r, jumpLabelPoint_acceptance_oneFifth_one]
  constructor
  · rintro ⟨hur, hrv, hmin⟩
    by_cases hr12 : (r : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨(by exact_mod_cast hur), hr12⟩
    by_cases hr88 : 22 / 25 ≤ (r : ℝ)
    · exact Or.inr ⟨hr88, by exact_mod_cast hrv⟩
    exfalso
    have hle := hmin acceptanceOneHalf
      (by norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime])
      (by exact_mod_cast (show (1 : ℝ) / 2 ≤ r by linarith))
    have hhalf : acceptanceCadlag acceptanceOneHalf = 1 := by
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf, acceptanceTime]
    rw [hhalf] at hle
    have hrgt : 1 < acceptanceCadlag r := by
      simp only [acceptanceCadlag, coe_mk, acceptancePath]
      split_ifs <;> norm_num at hr12 hr88 ⊢ <;> linarith
    exact (not_le_of_gt hrgt) hle
  · rintro (⟨hur, hrv⟩ | ⟨hur, hrv⟩)
    · refine ⟨by exact_mod_cast hur, ?_, ?_⟩
      · have hle : (r : ℝ) ≤ 47 / 50 := hrv.trans (by norm_num)
        exact_mod_cast hle
      · intro t hut htr
        have ht1 : (1 : ℝ) / 5 ≤ t := hut
        have ht2 : (t : ℝ) ≤ r := htr
        have hr2 : (r : ℝ) ≤ 1 / 2 := hrv
        faces_path_num
    · refine ⟨by exact_mod_cast (show (1 : ℝ) / 5 ≤ r by linarith), ?_, ?_⟩
      · exact_mod_cast hrv
      · intro t hut htr
        have ht1 : (1 : ℝ) / 5 ≤ t := hut
        have ht2 : (t : ℝ) ≤ r := htr
        faces_path_num

/-- The face boundary of the jump `7/10` is the arc `[7/10,41/50]`. -/
private theorem faceBoundary_acceptance_sevenTenths :
    faceBoundary acceptanceCadlag acceptanceSevenTenths =
      {r : unitInterval | (r : ℝ) ∈ Set.Icc (7 / 10) (41 / 50)} := by
  rw [faceBoundary, jumpLabelPoint_acceptance_sevenTenths.2]
  ext r
  constructor
  · rintro ⟨hur, hrv, -⟩
    exact ⟨by exact_mod_cast hur, by exact_mod_cast hrv⟩
  · intro hr
    have hur : acceptanceSevenTenths ≤ r := by exact_mod_cast hr.1
    have hrv : r ≤ acceptanceFortyOneFiftieths := by exact_mod_cast hr.2
    refine ⟨hur, hrv, le_antisymm ?_ (cadlagWindowInf_le acceptanceCadlag
      (t := r) ⟨hur, le_rfl⟩)⟩
    apply le_cadlagWindowInf acceptanceCadlag ⟨acceptanceSevenTenths, le_rfl, hur⟩
    intro t ht
    have ht1 : (7 : ℝ) / 10 ≤ t := ht.1
    have ht2 : (t : ℝ) ≤ r := ht.2
    have hr1 : (7 : ℝ) / 10 ≤ r := hr.1
    have hr2 : (r : ℝ) ≤ 41 / 50 := hr.2
    faces_path_num

/-- The boundary point `22/25` of the `1/5` face is not a special vertex: the face boundary is not
the range of `jumpLabelPoint`. -/
private theorem twentyTwoTwentyFifths_mem_faceBoundary_not_mem_range :
    facesTwentyTwoTwentyFifths ∈ faceBoundary acceptanceCadlag acceptanceOneFifth ∧
      facesTwentyTwoTwentyFifths ∉
        Set.range (jumpLabelPoint acceptanceCadlag acceptanceOneFifth) := by
  constructor
  · rw [faceBoundary_acceptance_oneFifth]
    exact Or.inr ⟨by norm_num [facesTwentyTwoTwentyFifths, acceptanceTime],
      by norm_num [facesTwentyTwoTwentyFifths, acceptanceTime]⟩
  · rintro ⟨x, hx⟩
    have hhit := jumpLabelPoint_hit acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
      leftLim_le_acceptanceCadlag acceptanceOneFifth x
    rw [hx, leftLim_acceptanceCadlag_oneFifth] at hhit
    have hval : acceptanceCadlag facesTwentyTwoTwentyFifths = 1 := by
      norm_num [acceptanceCadlag, acceptancePath, facesTwentyTwoTwentyFifths, acceptanceTime]
    have hjumpval : acceptanceCadlag acceptanceOneFifth = 2 := by
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, acceptanceTime]
    rw [hval, hjumpval] at hhit
    have hxR : (x : ℝ) = 2 / 3 := by nlinarith
    have hx' : x = facesTwoThirds := by
      apply Subtype.ext
      simpa [facesTwoThirds, acceptanceTime] using hxR
    rw [hx', jumpLabelPoint_acceptance_oneFifth_intermediate.2.1] at hx
    norm_num [acceptanceOneHalf, facesTwentyTwoTwentyFifths, acceptanceTime] at hx


/-- The `L(Z)` chord `(1/2, 22/25)` separating the two arcs of the `1/5` face is a first
return. -/
private theorem isFirstReturn_acceptanceCadlag_oneHalf :
    IsFirstReturn acceptanceCadlag acceptanceOneHalf facesTwentyTwoTwentyFifths := by
  apply (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mpr
  have hleft : Function.leftLim acceptanceCadlag acceptanceOneHalf = 1 := by
    rw [acceptancePath_leftLim]
    norm_num [acceptanceOneHalf, acceptanceTime, acceptanceCadlag, acceptancePath]
  refine ⟨by norm_num [acceptanceOneHalf, facesTwentyTwoTwentyFifths, acceptanceOneHalf,
    acceptanceTime], ?_, ?_⟩
  · rw [hleft]
    norm_num [acceptanceCadlag, acceptancePath, facesTwentyTwoTwentyFifths, acceptanceTime]
  · intro r hr
    rw [hleft]
    have hr1 : (1 : ℝ) / 2 < r := hr.1
    have hr2 : (r : ℝ) < 22 / 25 := hr.2
    simp only [acceptanceCadlag, coe_mk, acceptancePath]
    split_ifs <;> norm_num at hr1 hr2 ⊢ <;> nlinarith

/-- The face boundary of the jump `1/5` is closed, with H3 supplied by the fixture. -/
private theorem isClosed_faceBoundary_acceptance_oneFifth :
    IsClosed (faceBoundary acceptanceCadlag acceptanceOneFifth) := by
  exact isClosed_faceBoundary acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
    dropsBeforePositiveJump_acceptanceCadlag acceptanceOneFifth

/-- Label zero: the leftmost fan chord `(1/5, 9/10)` is in the all-zero relation and not in the
all-one relation. -/
private theorem oneFifth_nineTenths_mem_triangulated_zero_not_one :
    (acceptanceOneFifth, facesNineTenths) ∈
        triangulatedChordRelation acceptanceCadlag (fun _ => 0) ∧
      (acceptanceOneFifth, facesNineTenths) ∉
        triangulatedChordRelation acceptanceCadlag (fun _ => 1) := by
  have hu : 0 < acceptanceCadlag acceptanceOneFifth -
      Function.leftLim acceptanceCadlag acceptanceOneFifth := by
    rw [jump_acceptanceCadlag_oneFifth]
    norm_num
  have hr : facesNineTenths ∈ faceBoundary acceptanceCadlag acceptanceOneFifth := by
    rw [faceBoundary_acceptance_oneFifth]
    exact Or.inr ⟨by norm_num [facesNineTenths, acceptanceTime],
      by norm_num [facesNineTenths, acceptanceTime]⟩
  constructor
  · exact Or.inr ⟨acceptanceOneFifth, hu, facesNineTenths, hr,
      Or.inl (by rw [jumpLabelPoint_zero])⟩
  · rintro (h | h)
    · rcases h with h | h | h
      · norm_num [acceptanceOneFifth, facesNineTenths, acceptanceTime] at h
      · have heq := isFirstReturn_right_unique acceptanceCadlag h
          isFirstReturn_acceptanceCadlag_oneFifth
        norm_num [facesNineTenths, acceptanceFortySevenFiftieths, acceptanceTime] at heq
      · exact (not_lt_of_ge h.1.le) (by norm_num [acceptanceOneFifth, facesNineTenths,
          acceptanceTime])
    · rcases h with ⟨u, hu, r, -, hp | hp⟩ <;> rw [positiveJump_acceptanceCadlag_iff] at hu
      all_goals rcases hu with rfl | rfl
      · rw [jumpLabelPoint_acceptance_oneFifth_one] at hp
        norm_num [acceptanceOneFifth, facesNineTenths, acceptanceFortySevenFiftieths,
          acceptanceTime] at hp
      · rw [jumpLabelPoint_acceptance_sevenTenths.2] at hp
        norm_num [acceptanceOneFifth, acceptanceSevenTenths, facesNineTenths,
          acceptanceFortyOneFiftieths, acceptanceTime] at hp
      · rw [jumpLabelPoint_acceptance_oneFifth_one] at hp
        norm_num [acceptanceOneFifth, facesNineTenths, acceptanceFortySevenFiftieths,
          acceptanceTime] at hp
      · rw [jumpLabelPoint_acceptance_sevenTenths.2] at hp
        norm_num [acceptanceOneFifth, acceptanceSevenTenths, facesNineTenths,
          acceptanceFortyOneFiftieths, acceptanceTime] at hp

/-- Label one: the fan chord `(47/50, 1/2)` from the first return is in the all-one relation and
not in the all-zero relation. -/
private theorem fortySevenFiftieths_oneHalf_mem_triangulated_one_not_zero :
    (acceptanceFortySevenFiftieths, acceptanceOneHalf) ∈
        triangulatedChordRelation acceptanceCadlag (fun _ => 1) ∧
      (acceptanceFortySevenFiftieths, acceptanceOneHalf) ∉
        triangulatedChordRelation acceptanceCadlag (fun _ => 0) := by
  have hu : 0 < acceptanceCadlag acceptanceOneFifth -
      Function.leftLim acceptanceCadlag acceptanceOneFifth := by
    rw [jump_acceptanceCadlag_oneFifth]
    norm_num
  have hr : acceptanceOneHalf ∈ faceBoundary acceptanceCadlag acceptanceOneFifth := by
    rw [faceBoundary_acceptance_oneFifth]
    exact Or.inl ⟨by norm_num [acceptanceOneFifth, acceptanceOneHalf,
      acceptanceTime], by norm_num [acceptanceOneHalf, acceptanceTime]⟩
  constructor
  · exact Or.inr ⟨acceptanceOneFifth, hu, acceptanceOneHalf, hr,
      Or.inl (by rw [jumpLabelPoint_acceptance_oneFifth_one])⟩
  · rintro (h | h)
    · rcases h with h | h | h
      · norm_num [acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceTime] at h
      · exact (not_lt_of_ge h.1.le) (by norm_num [acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceOneHalf, acceptanceTime])
      · have heq := isFirstReturn_right_unique acceptanceCadlag h
          isFirstReturn_acceptanceCadlag_oneHalf
        norm_num [acceptanceFortySevenFiftieths, facesTwentyTwoTwentyFifths,
          acceptanceTime] at heq
    · rcases h with ⟨u, hu, r, -, hp | hp⟩ <;> rw [positiveJump_acceptanceCadlag_iff] at hu
      all_goals rcases hu with rfl | rfl
      · rw [jumpLabelPoint_zero] at hp
        norm_num [acceptanceOneFifth, acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceOneHalf, acceptanceTime] at hp
      · rw [jumpLabelPoint_acceptance_sevenTenths.1] at hp
        norm_num [acceptanceSevenTenths, acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceOneHalf, acceptanceTime] at hp
      · rw [jumpLabelPoint_zero] at hp
        norm_num [acceptanceOneFifth, acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceOneHalf, acceptanceTime] at hp
      · rw [jumpLabelPoint_acceptance_sevenTenths.1] at hp
        norm_num [acceptanceSevenTenths, acceptanceFortySevenFiftieths, acceptanceOneHalf,
          acceptanceOneHalf, acceptanceTime] at hp

private theorem sevenTwentieths_nineTenths_mem_third_not_zero :
    (facesSevenTwentieths, facesNineTenths) ∈
        triangulatedChordRelation acceptanceCadlag facesThirdLabelling ∧
      (facesSevenTwentieths, facesNineTenths) ∉
        triangulatedChordRelation acceptanceCadlag (fun _ => 0) := by
  have hu : 0 < acceptanceCadlag acceptanceOneFifth -
      Function.leftLim acceptanceCadlag acceptanceOneFifth := by
    rw [jump_acceptanceCadlag_oneFifth]
    norm_num
  have hr : facesNineTenths ∈ faceBoundary acceptanceCadlag acceptanceOneFifth := by
    rw [faceBoundary_acceptance_oneFifth]
    exact Or.inr ⟨by norm_num [facesNineTenths, acceptanceTime],
      by norm_num [facesNineTenths, acceptanceTime]⟩
  constructor
  · exact Or.inr ⟨acceptanceOneFifth, hu, facesNineTenths, hr, Or.inl (by
      simp only [facesThirdLabelling, ↓reduceIte]
      rw [jumpLabelPoint_acceptance_oneFifth_intermediate.1])⟩
  · rintro (h | h)
    · rcases h with h | h | h
      · norm_num [facesSevenTwentieths, facesNineTenths, acceptanceTime] at h
      · have hleft : Function.leftLim acceptanceCadlag facesSevenTwentieths = 3 / 2 := by
          rw [acceptancePath_leftLim]
          norm_num [facesSevenTwentieths, acceptanceTime, acceptanceCadlag, acceptancePath]
        have hfr' := (isFirstReturn_iff acceptanceCadlag leftLim_le_acceptanceCadlag).mp h
        have hlt := hfr'.2.2 acceptanceOneHalf ⟨by
          norm_num [facesSevenTwentieths, acceptanceOneHalf, acceptanceTime], by
          norm_num [facesNineTenths, acceptanceOneHalf, acceptanceTime]⟩
        rw [hleft] at hlt
        norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf,
          acceptanceTime] at hlt
      · exact (not_lt_of_ge h.1.le) (by norm_num [facesSevenTwentieths, facesNineTenths,
          acceptanceTime])
    · rcases h with ⟨u, hu, r, -, hp | hp⟩ <;> rw [positiveJump_acceptanceCadlag_iff] at hu
      all_goals rcases hu with rfl | rfl
      all_goals rw [jumpLabelPoint_zero] at *
      all_goals norm_num [acceptanceOneFifth, acceptanceSevenTenths, facesSevenTwentieths,
        facesNineTenths, acceptanceTime] at *

/-- Fans of different labellings may cross: the all-zero fan chord `(1/5, 1/2)` and the
`ℓ(1/5) = 1/3` fan chord `(7/20, 9/10)` alternate. -/
private theorem not_nonCrossingPair_acceptance_mixed_fans :
    ¬ NonCrossingPair (acceptanceOneFifth, acceptanceOneHalf)
      (facesSevenTwentieths, facesNineTenths) := by
  apply BrownianAux.not_nonCrossingPair_of_alternating
  all_goals norm_num [acceptanceOneFifth, acceptanceOneHalf, facesSevenTwentieths,
    facesNineTenths, acceptanceOneHalf, acceptanceTime]

/-- Noncrossing for the `ℓ(1/5) = 1/3` labelling, every premise discharged by the fixture. -/
private theorem nonCrossingFamily_triangulated_acceptance_third :
    NonCrossingFamily (triangulatedChordRelation acceptanceCadlag facesThirdLabelling) := by
  exact nonCrossingFamily_triangulatedChordRelation acceptanceCadlag acceptanceCadlag_one
    acceptanceCadlag_pos leftLim_le_acceptanceCadlag facesThirdLabelling

/-- The all-zero (leftmost) and all-one decorated codings of the fixture are geodesic
laminations. -/
private theorem isGeodesicLamination_triangulated_acceptance_zero_one :
    IsGeodesicLamination (triangulatedCompacts acceptanceCadlag (fun _ => 0)) ∧
      IsGeodesicLamination (triangulatedCompacts acceptanceCadlag (fun _ => 1)) := by
  constructor <;>
    exact isGeodesicLamination_triangulatedCompacts acceptanceCadlag acceptanceCadlag_one
      acceptanceCadlag_pos leftLim_le_acceptanceCadlag _

/-- A labelling changed only at the non-jump time `1/2` has the same coding as the all-zero
labelling. -/
private theorem triangulatedCompacts_acceptance_offJump :
    triangulatedCompacts acceptanceCadlag facesOffJumpLabelling =
      triangulatedCompacts acceptanceCadlag (fun _ => 0) := by
  apply triangulatedCompacts_congr
  intro t ht
  rw [positiveJump_acceptanceCadlag_iff] at ht
  rcases ht with rfl | rfl <;>
    simp [facesOffJumpLabelling, acceptanceOneHalf, acceptanceOneFifth,
      acceptanceSevenTenths, acceptanceTime] ;
    all_goals norm_num [acceptanceTime]

end

end BGW.Laminations
