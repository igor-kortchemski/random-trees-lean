/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.UniformStableTriangulation
import BGWTest.CadlagFixture
public import BGW.Laminations.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Sets.Compacts

/-!
Narrow consumer for uniform labels on the jumps of a càdlàg path. An alternating repeated cover
of the two jumps has the same law as its first transposition and as the cover. Their joint
cylinder has mass `1/4`, an off-jump coordinate has deterministic zero, and the exceptional label
`2/3` reaches the local minimum at `1/2`. The cover is checked at its actual first index,
and generic avoidance is specialized to the fixture and to the stable index `3/2`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Skorokhod BGW.StableTrees
open scoped Classical

namespace BGW.Laminations

noncomputable section

/-- Upper endpoint of the two-jump cylinder, namely `acceptanceOneHalf` in the narrow consumer. -/
private noncomputable def acceptanceCylinderUpper : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Exceptional label, defined by `acceptanceTime (2 / 3) (by norm_num)` in the narrow consumer. -/
private noncomputable def acceptanceExceptionalLabel : unitInterval :=
  ⟨2 / 3, by norm_num⟩

example : acceptanceCylinderUpper = acceptanceOneHalf := rfl

private noncomputable def exceptionalLabel : unitInterval :=
  acceptanceTime (2 / 3) (by norm_num)

example : acceptanceExceptionalLabel = exceptionalLabel := rfl

private noncomputable def repeatedCover (n : ℕ) (_ : D 1 ℝ) : unitInterval :=
  if n % 2 = 0 then acceptanceOneFifth else acceptanceSevenTenths

private noncomputable def testLabels (n : ℕ) : unitInterval :=
  if n = 0 then exceptionalLabel else 0

private noncomputable def sequenceUniform : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

private noncomputable def repeatedLaw : Measure (unitInterval → unitInterval) :=
  sequenceUniform.map (seqJumpLabellingOf repeatedCover acceptanceCadlag)

private noncomputable def swappedLaw : Measure (unitInterval → unitInterval) :=
  sequenceUniform.map
    (seqJumpLabellingOf (fun n => repeatedCover (Equiv.swap 0 1 n)) acceptanceCadlag)

private noncomputable def sealedLaw : Measure (unitInterval → unitInterval) :=
  sequenceUniform.map (seqJumpLabelling acceptanceCadlag)

private theorem oneFifth_pos : 0 < pathJump acceptanceCadlag acceptanceOneFifth := by
  rw [pathJump, positiveJump_acceptanceCadlag_iff]
  exact Or.inl rfl

private theorem sevenTenths_pos : 0 < pathJump acceptanceCadlag acceptanceSevenTenths := by
  rw [pathJump, positiveJump_acceptanceCadlag_iff]
  exact Or.inr rfl

private theorem oneHalf_not_pos : ¬ 0 < pathJump acceptanceCadlag acceptanceOneHalf := by
  rw [pathJump, positiveJump_acceptanceCadlag_iff]
  push Not
  constructor <;> intro h
  · have hv := congrArg Subtype.val h
    norm_num [acceptanceOneHalf, acceptanceOneFifth, acceptanceTime] at hv
  · have hv := congrArg Subtype.val h
    norm_num [acceptanceOneHalf, acceptanceSevenTenths, acceptanceTime] at hv

private theorem oneFifth_ne_sevenTenths : acceptanceOneFifth ≠ acceptanceSevenTenths := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [acceptanceOneFifth, acceptanceSevenTenths, acceptanceTime] at hv

private theorem repeatedCover_covers (u : unitInterval) (hu : 0 < pathJump acceptanceCadlag u) :
    ∃ n, repeatedCover n acceptanceCadlag = u := by
  rw [pathJump, positiveJump_acceptanceCadlag_iff] at hu
  rcases hu with rfl | rfl
  · exact ⟨0, by simp [repeatedCover]⟩
  · exact ⟨1, by simp [repeatedCover]⟩

private theorem sealedCover_covers (u : unitInterval) (hu : 0 < pathJump acceptanceCadlag u) :
    ∃ n, unitJumpTimeCover n acceptanceCadlag = u := by
  apply unitJumpTimeCover_spec.2
  intro h
  have hz : pathJump acceptanceCadlag u = 0 := by simp [pathJump, h]
  linarith

private theorem repeatedLaw_eq : repeatedLaw = jumpLabelMeasure acceptanceCadlag := by
  exact map_seqJumpLabellingOf_eq repeatedCover acceptanceCadlag repeatedCover_covers

private theorem swappedLaw_eq : swappedLaw = jumpLabelMeasure acceptanceCadlag := by
  exact map_seqJumpLabellingOf_eq_comp_perm repeatedCover acceptanceCadlag repeatedCover_covers
    (Equiv.swap 0 1)

private theorem sealedLaw_eq : sealedLaw = jumpLabelMeasure acceptanceCadlag := by
  exact map_seqJumpLabellingOf_eq unitJumpTimeCover acceptanceCadlag sealedCover_covers

private theorem jumpCylinder_mass_generic :
    jumpLabelMeasure acceptanceCadlag
      (Set.pi ({acceptanceOneFifth, acceptanceSevenTenths} : Finset unitInterval)
        (fun _ => Set.Icc 0 acceptanceOneHalf)) = 1 / 4 := by
  rw [jumpLabelMeasure_pi _ (by intros; measurability)]
  simp [oneFifth_pos, sevenTenths_pos, oneFifth_ne_sevenTenths,
    unitInterval.volume_Icc, acceptanceOneHalf, acceptanceTime]
  norm_num [← ENNReal.mul_inv]

private theorem offJumpCylinder_mass_generic :
    jumpLabelMeasure acceptanceCadlag
      (Set.pi ({acceptanceOneHalf} : Finset unitInterval) (fun _ => {0})) = 1 := by
  rw [jumpLabelMeasure_pi _ (by intros; measurability)]
  simp [oneHalf_not_pos]

example : repeatedLaw (Set.pi ({acceptanceOneFifth, acceptanceSevenTenths} : Finset unitInterval)
    (fun _ => Set.Icc 0 acceptanceOneHalf)) = 1 / 4 := by
  rw [repeatedLaw_eq, jumpCylinder_mass_generic]

example : swappedLaw (Set.pi ({acceptanceOneFifth, acceptanceSevenTenths} : Finset unitInterval)
    (fun _ => Set.Icc 0 acceptanceOneHalf)) = 1 / 4 := by
  rw [swappedLaw_eq, jumpCylinder_mass_generic]

example : sealedLaw (Set.pi ({acceptanceOneFifth, acceptanceSevenTenths} : Finset unitInterval)
    (fun _ => Set.Icc 0 acceptanceOneHalf)) = 1 / 4 := by
  rw [sealedLaw_eq, jumpCylinder_mass_generic]

example : repeatedLaw (Set.pi ({acceptanceOneHalf} : Finset unitInterval) (fun _ => {0})) = 1 := by
  rw [repeatedLaw_eq, offJumpCylinder_mass_generic]

example : swappedLaw (Set.pi ({acceptanceOneHalf} : Finset unitInterval) (fun _ => {0})) = 1 := by
  rw [swappedLaw_eq, offJumpCylinder_mass_generic]

example : sealedLaw (Set.pi ({acceptanceOneHalf} : Finset unitInterval) (fun _ => {0})) = 1 := by
  rw [sealedLaw_eq, offJumpCylinder_mass_generic]

private theorem find_repeated_oneFifth (h : ∃ n, repeatedCover n acceptanceCadlag =
    acceptanceOneFifth) : Nat.find h = 0 := by
  apply (Nat.find_eq_zero h).mpr
  simp [repeatedCover]

private theorem find_repeated_sevenTenths (h : ∃ n, repeatedCover n acceptanceCadlag =
    acceptanceSevenTenths) : Nat.find h = 1 := by
  apply (Nat.find_eq_iff h).mpr
  constructor
  · simp [repeatedCover]
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simpa [repeatedCover] using oneFifth_ne_sevenTenths

example : seqJumpLabellingOf repeatedCover acceptanceCadlag testLabels acceptanceOneFifth =
    exceptionalLabel := by
  have hex : ∃ n, repeatedCover n acceptanceCadlag = acceptanceOneFifth := ⟨0, by simp
    [repeatedCover]⟩
  rw [seqJumpLabellingOf, dite_eq_left ⟨oneFifth_pos, hex⟩, find_repeated_oneFifth]
  simp [testLabels]

example : seqJumpLabellingOf repeatedCover acceptanceCadlag testLabels
    acceptanceSevenTenths = 0 := by
  have hex : ∃ n, repeatedCover n acceptanceCadlag = acceptanceSevenTenths := ⟨1, by simp
    [repeatedCover]⟩
  rw [seqJumpLabellingOf, dite_eq_left ⟨sevenTenths_pos, hex⟩, find_repeated_sevenTenths]
  simp [testLabels]

example : repeatedCover 2 acceptanceCadlag = acceptanceOneFifth := by
  simp [repeatedCover]

example : seqJumpLabellingOf repeatedCover acceptanceCadlag testLabels acceptanceOneHalf = 0 := by
  simp [seqJumpLabellingOf, oneHalf_not_pos]

private theorem find_swapped_oneFifth
    (h : ∃ n, repeatedCover (Equiv.swap 0 1 n) acceptanceCadlag = acceptanceOneFifth) :
    Nat.find h = 1 := by
  apply (Nat.find_eq_iff h).mpr
  constructor
  · simp [repeatedCover]
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    simp only [Equiv.swap_apply_left]
    simpa [repeatedCover] using oneFifth_ne_sevenTenths.symm

private theorem find_swapped_sevenTenths
    (h : ∃ n, repeatedCover (Equiv.swap 0 1 n) acceptanceCadlag = acceptanceSevenTenths) :
    Nat.find h = 0 := by
  apply (Nat.find_eq_zero h).mpr
  simp [repeatedCover]

example : seqJumpLabellingOf (fun n => repeatedCover (Equiv.swap 0 1 n)) acceptanceCadlag
    testLabels acceptanceOneFifth = 0 := by
  have hex : ∃ n, repeatedCover (Equiv.swap 0 1 n) acceptanceCadlag = acceptanceOneFifth :=
    ⟨1, by simp [repeatedCover]⟩
  rw [seqJumpLabellingOf, dite_eq_left ⟨oneFifth_pos, hex⟩, find_swapped_oneFifth]
  simp [testLabels]

example : seqJumpLabellingOf (fun n => repeatedCover (Equiv.swap 0 1 n)) acceptanceCadlag
    testLabels acceptanceSevenTenths = exceptionalLabel := by
  have hex : ∃ n, repeatedCover (Equiv.swap 0 1 n) acceptanceCadlag = acceptanceSevenTenths :=
    ⟨0, by simp [repeatedCover]⟩
  rw [seqJumpLabellingOf, dite_eq_left ⟨sevenTenths_pos, hex⟩, find_swapped_sevenTenths]
  simp [testLabels]

private theorem testLabels_zero_ne_one : testLabels 0 ≠ testLabels 1 := by
  change exceptionalLabel ≠ 0
  intro h
  have hv := congrArg Subtype.val h
  norm_num [exceptionalLabel, acceptanceTime] at hv

example : seqJumpLabellingOf repeatedCover acceptanceCadlag testLabels ≠
    seqJumpLabellingOf (fun n => repeatedCover (Equiv.swap 0 1 n)) acceptanceCadlag testLabels := by
  intro h
  have hpt := congrFun h acceptanceOneFifth
  have hleft : seqJumpLabellingOf repeatedCover acceptanceCadlag testLabels acceptanceOneFifth =
      exceptionalLabel := by
    have hex : ∃ n, repeatedCover n acceptanceCadlag = acceptanceOneFifth := ⟨0, by simp
      [repeatedCover]⟩
    rw [seqJumpLabellingOf, dite_eq_left ⟨oneFifth_pos, hex⟩, find_repeated_oneFifth]
    simp [testLabels]
  have hright : seqJumpLabellingOf (fun n => repeatedCover (Equiv.swap 0 1 n)) acceptanceCadlag
      testLabels acceptanceOneFifth = 0 := by
    have hex : ∃ n, repeatedCover (Equiv.swap 0 1 n) acceptanceCadlag = acceptanceOneFifth :=
      ⟨1, by simp [repeatedCover]⟩
    rw [seqJumpLabellingOf, dite_eq_left ⟨oneFifth_pos, hex⟩, find_swapped_oneFifth]
    simp [testLabels]
  rw [hleft, hright] at hpt
  exact testLabels_zero_ne_one (by simpa [testLabels] using hpt)

example : Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) =>
    seqJumpLabelling p.1 p.2 (0 : unitInterval)) := by
  exact measurable_seqJumpLabelling_apply unitJumpTimeCover_spec.1
    (s := fun _ => 0) measurable_const

example : Measurable (fun Z : D 1 ℝ => cadlagWindowInf Z 1 0) :=
  measurable_cadlagWindowInf 1 0

example (Z : D 1 ℝ) : cadlagWindowInf Z 1 0 = 0 := by
  have hempty : {t : unitInterval | (t : ℝ) ∈ Set.Icc (1 : ℝ) 0} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.notMem_empty, iff_false]
    intro ht
    have : (1 : ℝ) ≤ 0 := ht.1.trans ht.2
    norm_num at this
  change sInf (Z '' {t : unitInterval | (t : ℝ) ∈ Set.Icc (1 : ℝ) 0}) = 0
  rw [hempty]
  simp

private theorem exceptional_hit :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth exceptionalLabel = acceptanceOneHalf := by
  have hlevel : acceptanceCadlag acceptanceOneFifth -
      (acceptanceCadlag acceptanceOneFifth -
        Function.leftLim acceptanceCadlag acceptanceOneFifth) * (exceptionalLabel : ℝ) = 1 := by
    rw [leftLim_acceptanceCadlag_oneFifth]
    norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, exceptionalLabel,
      acceptanceTime]
  rw [jumpLabelPoint_eq_sInf_level acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
    leftLim_le_acceptanceCadlag]
  apply le_antisymm
  · apply sInf_le
    refine ⟨?_, ?_⟩
    · norm_num [acceptanceOneFifth, acceptanceOneHalf, acceptanceTime]
    · rw [hlevel]
      norm_num [acceptanceCadlag, acceptancePath, acceptanceOneHalf, acceptanceTime]
  · apply le_sInf
    intro r hr
    apply le_of_not_gt
    intro hrhalf
    have htime5 : (1 : ℝ) / 5 ≤ r := hr.1
    have htime2 : (r : ℝ) < 1 / 2 := by
      exact_mod_cast hrhalf
    have hZle : acceptanceCadlag r ≤ 1 := hr.2.le.trans_eq hlevel
    have hZgt : 1 < acceptanceCadlag r := by
      change 1 < acceptancePath r
      unfold acceptancePath
      rw [ite_eq_right (by linarith), ite_eq_left htime2.le]
      linarith
    linarith

private theorem localMin_oneHalf : IsLocalMin acceptanceCadlag acceptanceOneHalf := by
  filter_upwards [Ioo_mem_nhds (a := acceptanceTime (1 / 4) (by norm_num))
    (b := acceptanceTime (3 / 4) (by norm_num)) (by norm_num [acceptanceOneHalf, acceptanceTime])
    (by norm_num [acceptanceOneHalf, acceptanceTime])] with x hx
  rw [acceptanceCadlag_oneHalf]
  have hx1 : (1 : ℝ) / 4 < x := hx.1
  have hx2 : (x : ℝ) < 3 / 4 := hx.2
  change 1 ≤ acceptancePath x
  unfold acceptancePath
  split_ifs <;> norm_num at * <;> linarith

example : ∃ ω : ℕ → unitInterval,
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth
      (seqJumpLabelling acceptanceCadlag ω acceptanceOneFifth) = acceptanceOneHalf := by
  have hnonzero : acceptanceCadlag acceptanceOneFifth ≠
      Function.leftLim acceptanceCadlag acceptanceOneFifth := by
    intro h
    have hz : pathJump acceptanceCadlag acceptanceOneFifth = 0 := by simp [pathJump, h]
    linarith [oneFifth_pos]
  have hex : ∃ n, unitJumpTimeCover n acceptanceCadlag = acceptanceOneFifth :=
    unitJumpTimeCover_spec.2 acceptanceCadlag acceptanceOneFifth hnonzero
  let n := Nat.find hex
  let ω : ℕ → unitInterval := fun k => if k = n then exceptionalLabel else 0
  refine ⟨ω, ?_⟩
  have hlabel : seqJumpLabelling acceptanceCadlag ω acceptanceOneFifth = exceptionalLabel := by
    have h : 0 < pathJump acceptanceCadlag acceptanceOneFifth ∧
        ∃ k, unitJumpTimeCover k acceptanceCadlag = acceptanceOneFifth := ⟨oneFifth_pos, hex⟩
    simp [seqJumpLabelling, seqJumpLabellingOf, h, n, ω]
  rw [hlabel, exceptional_hit]

example : IsLocalMin acceptanceCadlag
    (jumpLabelPoint acceptanceCadlag acceptanceOneFifth exceptionalLabel) := by
  rw [exceptional_hit]
  exact localMin_oneHalf

example : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂
    (Measure.dirac acceptanceCadlag).prod sequenceUniform,
    ∀ u, 0 < pathJump p.1 u →
      ¬ IsLocalMin p.1 (jumpLabelPoint p.1 u (seqJumpLabelling p.1 p.2 u)) := by
  apply ae_not_isLocalMin_jumpLabelPoint
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨acceptanceCadlag_one, acceptanceCadlag_pos, leftLim_le_acceptanceCadlag⟩

example (Z : D 1 ℝ) : IsProbabilityMeasure (jumpLabelMeasure Z) := inferInstance

example : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂
    (levyExcLaw (3 / 2 : ℝ) : Measure (D 1 ℝ)).prod sequenceUniform,
    ∀ u, 0 < pathJump p.1 u →
      ¬ IsLocalMin p.1 (jumpLabelPoint p.1 u (seqJumpLabelling p.1 p.2 u)) := by
  exact ae_stable_not_isLocalMin_jumpLabelPoint (by norm_num)

end

end BGW.Laminations

namespace BGW.Laminations

noncomputable section

private noncomputable def omittedBoundaryTime : unitInterval :=
  acceptanceTime (22 / 25) (by norm_num)

private noncomputable def specialThirdLabel : unitInterval := acceptanceTime (1 / 3) (by norm_num)

private noncomputable def specialThirdTime : unitInterval := acceptanceTime (7 / 20) (by norm_num)

private theorem label_one_acceptance_oneFifth :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth 1 = acceptanceFortySevenFiftieths := by
  apply Subtype.ext
  exact (isFirstReturn_acceptanceCadlag_oneFifth.2.trans
    (isFirstReturn_jumpLabelPoint_one acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
      oneFifth_pos).2.symm).symm

example : jumpLabelPoint acceptanceCadlag acceptanceOneFifth 0 = acceptanceOneFifth := by
  exact jumpLabelPoint_zero _ _

example : jumpLabelPoint acceptanceCadlag acceptanceOneFifth 1 = acceptanceFortySevenFiftieths := by
  exact label_one_acceptance_oneFifth

private theorem omittedBoundaryTime_mem_faceBoundary :
    omittedBoundaryTime ∈ faceBoundary acceptanceCadlag acceptanceOneFifth := by
  have hvalue : acceptanceCadlag omittedBoundaryTime = 1 := by
    norm_num [acceptanceCadlag, acceptancePath, omittedBoundaryTime, acceptanceTime]
  refine ⟨by norm_num [omittedBoundaryTime, acceptanceOneFifth, acceptanceTime], ?_, ?_⟩
  · rw [label_one_acceptance_oneFifth]
    norm_num [omittedBoundaryTime, acceptanceFortySevenFiftieths, acceptanceTime]
  · rw [hvalue]
    apply le_antisymm
    · apply le_cadlagWindowInf acceptanceCadlag
        ⟨acceptanceOneFifth, by norm_num [acceptanceOneFifth, omittedBoundaryTime,
          acceptanceTime]⟩
      intro t ht
      have ht1 : (1 : ℝ) / 5 ≤ t := ht.1
      have ht2 : (t : ℝ) ≤ 22 / 25 := ht.2
      change 1 ≤ acceptancePath t
      unfold acceptancePath
      split_ifs at * <;> norm_num at * <;> linarith
    · rw [← hvalue]
      apply cadlagWindowInf_le acceptanceCadlag
      exact ⟨by norm_num [acceptanceOneFifth, omittedBoundaryTime, acceptanceTime],
        by norm_num [omittedBoundaryTime,
        acceptanceTime]⟩

example : omittedBoundaryTime ∈ closure (range fun q : ℚ =>
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth
      (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
  apply faceBoundary_subset_closure_range_jumpLabelPoint_rat acceptanceCadlag
    acceptanceCadlag_one acceptanceCadlag_pos leftLim_le_acceptanceCadlag
    distinctIntervalMinima_acceptanceCadlag dropsAfterPositiveJump_acceptanceCadlag
    dropsBeforePositiveJump_acceptanceCadlag oneFifth_pos
  exact omittedBoundaryTime_mem_faceBoundary

example : omittedBoundaryTime ∉ range (fun q : ℚ =>
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth
      (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
  rintro ⟨q, hq⟩
  have hhit := jumpLabelPoint_hit acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
    leftLim_le_acceptanceCadlag acceptanceOneFifth
    (Set.projIcc 0 1 zero_le_one (q : ℝ))
  change jumpLabelPoint acceptanceCadlag acceptanceOneFifth
    (Set.projIcc 0 1 zero_le_one (q : ℝ)) = omittedBoundaryTime at hq
  rw [hq] at hhit
  have hvalue : acceptanceCadlag omittedBoundaryTime = 1 := by
    norm_num [acceptanceCadlag, acceptancePath, omittedBoundaryTime, acceptanceTime]
  rw [hvalue, leftLim_acceptanceCadlag_oneFifth] at hhit
  have heq : Set.projIcc 0 1 zero_le_one (q : ℝ) = exceptionalLabel := by
    apply Subtype.ext
    norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, exceptionalLabel,
      acceptanceTime] at hhit ⊢
    linarith
  rw [heq, exceptional_hit] at hq
  have hv := congrArg Subtype.val hq
  norm_num [acceptanceOneHalf, omittedBoundaryTime, acceptanceTime] at hv

private theorem specialThird_hit :
    jumpLabelPoint acceptanceCadlag acceptanceOneFifth specialThirdLabel = specialThirdTime := by
  have hlevel : acceptanceCadlag acceptanceOneFifth -
      (acceptanceCadlag acceptanceOneFifth -
        Function.leftLim acceptanceCadlag acceptanceOneFifth) * (specialThirdLabel : ℝ) =
      3 / 2 := by
    rw [leftLim_acceptanceCadlag_oneFifth]
    norm_num [acceptanceCadlag, acceptancePath, acceptanceOneFifth, specialThirdLabel,
      acceptanceTime]
  rw [jumpLabelPoint_eq_sInf_level acceptanceCadlag acceptanceCadlag_one acceptanceCadlag_pos
    leftLim_le_acceptanceCadlag]
  apply le_antisymm
  · apply sInf_le
    refine ⟨?_, ?_⟩
    · norm_num [acceptanceOneFifth, specialThirdTime, acceptanceTime]
    · rw [hlevel]
      norm_num [acceptanceCadlag, acceptancePath, specialThirdTime, acceptanceTime]
  · apply le_sInf
    intro r hr
    apply le_of_not_gt
    intro hrt
    have htime5 : (1 : ℝ) / 5 ≤ r := hr.1
    have htime : (r : ℝ) < 7 / 20 := by exact_mod_cast hrt
    have hZle : acceptanceCadlag r ≤ 3 / 2 := hr.2.le.trans_eq hlevel
    have hZgt : 3 / 2 < acceptanceCadlag r := by
      change 3 / 2 < acceptancePath r
      unfold acceptancePath
      split_ifs at * <;> norm_num at * <;> linarith
    linarith

example : ∃ n : ℕ,
    uniformJumpChordFamily acceptanceCadlag (fun _ => specialThirdLabel)
      (Sum.inr (Sum.inr (n, 2 / 3, false))) = (specialThirdTime, acceptanceOneHalf) := by
  obtain ⟨n, hn⟩ := sealedCover_covers acceptanceOneFifth oneFifth_pos
  refine ⟨n, ?_⟩
  have htwo : Set.projIcc 0 1 zero_le_one ((2 / 3 : ℚ) : ℝ) = exceptionalLabel := by
    apply Subtype.ext
    norm_num [Set.projIcc, exceptionalLabel, acceptanceTime]
  change (jumpLabelPoint acceptanceCadlag (unitJumpTimeCover n acceptanceCadlag)
      specialThirdLabel,
    jumpLabelPoint acceptanceCadlag (unitJumpTimeCover n acceptanceCadlag)
      (Set.projIcc 0 1 zero_le_one (((2 / 3 : ℚ) : ℝ)))) = _
  rw [hn, htwo, specialThird_hit, exceptional_hit]

example : ∃ n : ℕ,
    uniformJumpChordFamily acceptanceCadlag (fun _ => specialThirdLabel)
      (Sum.inr (Sum.inr (n, 2 / 3, true))) = (acceptanceOneHalf, specialThirdTime) := by
  obtain ⟨n, hn⟩ := sealedCover_covers acceptanceOneFifth oneFifth_pos
  refine ⟨n, ?_⟩
  have htwo : Set.projIcc 0 1 zero_le_one ((2 / 3 : ℚ) : ℝ) = exceptionalLabel := by
    apply Subtype.ext
    norm_num [Set.projIcc, exceptionalLabel, acceptanceTime]
  change (jumpLabelPoint acceptanceCadlag (unitJumpTimeCover n acceptanceCadlag)
      (Set.projIcc 0 1 zero_le_one (((2 / 3 : ℚ) : ℝ))),
    jumpLabelPoint acceptanceCadlag (unitJumpTimeCover n acceptanceCadlag) specialThirdLabel) = _
  rw [hn, htwo, specialThird_hit, exceptional_hit]

local instance narrowCompactsMeasurableSpace : MeasurableSpace (NonemptyCompacts ClosedDisk) :=
  borel _

local instance narrowCompactsBorelSpace : BorelSpace (NonemptyCompacts ClosedDisk) := ⟨rfl⟩

example : ∃ Z : D 1 ℝ,
    (∀ ℓ, triangulatedCompacts Z ℓ =
      codedCompactsOfRelation (range (uniformJumpChordFamily Z ℓ))) ∧
    @Measurable (ℕ → unitInterval) (NonemptyCompacts ClosedDisk) _ (borel _)
      (fun ω => triangulatedCompacts Z (seqJumpLabelling Z ω)) := by
  obtain ⟨Z, he, hj, hr⟩ := ((levyExcLaw_endpoints_pos (θ := (3 / 2 : ℝ))
    (by norm_num))).and ((ae_leftLim_le_levyExcLaw (θ := (3 / 2 : ℝ))
      (by norm_num)).and (ae_stableLaminationRegularity_levyExcLaw (θ := (3 / 2 : ℝ))
        (by norm_num))) |>.exists
  exact ⟨Z, triangulatedCompacts_eq_codedRange_uniformJumpChordFamily Z he.1 he.2.2.1
    he.2.1 hj hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2,
    measurable_triangulatedCompacts_seqJumpLabelling Z he.1 he.2.2.1 he.2.1 hj
      hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2⟩

example : ∃ (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval),
    IsGeodesicLamination (triangulatedCompacts Z ℓ) ∧
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ triangulatedChordRelation Z ℓ, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (triangulatedCompacts Z ℓ : Set ClosedDisk) := by
  obtain ⟨K, Z, ℓ, hK, hgeo, hmax⟩ :=
    (ae_uniformStableTriangulationLaw_maximal (θ := (3 / 2 : ℝ)) (by norm_num)).exists
  rw [hK] at hgeo hmax
  exact ⟨Z, ℓ, hgeo, hmax⟩

example (θ : ℝ) : (uniformStableTriangulationLaw θ : Measure (NonemptyCompacts ClosedDisk)) =
    ((levyExcLaw θ : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
      (fun p => triangulatedCompacts p.1 (seqJumpLabellingOf unitJumpTimeCover p.1 p.2)) := rfl

example : (uniformStableTriangulationLaw (3 / 2 : ℝ) : Measure (NonemptyCompacts ClosedDisk)) =
    ((levyExcLaw (3 / 2 : ℝ) : Measure (D 1 ℝ)).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
      (fun p => triangulatedCompacts p.1 (seqJumpLabelling p.1 p.2)) := rfl

private theorem measurable_natFind_apply_default {α : Type*} [MeasurableSpace α]
    {F : ℕ → D 1 ℝ → α}
    {P : ℕ → D 1 ℝ → Prop} [∀ n, DecidablePred (P n)]
    (hF : ∀ n, Measurable (F n)) (hP : ∀ n, MeasurableSet {Z | P n Z}) :
    Measurable fun Z => F (if h : ∃ n, P n Z then Nat.find h else 0) Z := by
  classical
  have hA : MeasurableSet {Z | ∃ n, P n Z} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hP
  have hd : Measurable (fun Z => if h : ∃ n, P n Z then F (Nat.find h) Z else F 0 Z) := by
    apply Measurable.dite (s := {Z | ∃ n, P n Z})
      (f := fun z : {Z | ∃ n, P n Z} => F (Nat.find z.property) z.1)
      (g := fun z : ({Z | ∃ n, P n Z}ᶜ : Set (D 1 ℝ)) => F 0 z.1) ?_ (by fun_prop) hA
    apply Measurable.find (fun n => (hF n).comp measurable_subtype_coe)
    intro n
    exact (hP n).preimage measurable_subtype_coe
  have heq : (fun Z => F (if h : ∃ n, P n Z then Nat.find h else 0) Z) =
      (fun Z => if h : ∃ n, P n Z then F (Nat.find h) Z else F 0 Z) := by
    funext Z
    by_cases h : ∃ n, P n Z <;> simp [h]
  rw [heq]
  exact hd

private noncomputable def stableFirstPositiveIndex (Z : D 1 ℝ) : ℕ :=
  if h : ∃ n, 0 < pathJump Z (unitJumpTimeCover n Z) then Nat.find h else 0

private theorem measurable_pathJump_unitCover (n : ℕ) :
    MeasurableSet {Z : D 1 ℝ | 0 < pathJump Z (unitJumpTimeCover n Z)} := by
  have hval : Measurable (fun Z : D 1 ℝ => Z (unitJumpTimeCover n Z)) :=
    measurable_eval₂.comp (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))
  have hleft : Measurable (fun Z : D 1 ℝ => Function.leftLim Z (unitJumpTimeCover n Z)) :=
    measurable_unitLeftLim.comp (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))
  exact measurableSet_lt measurable_const (hval.sub hleft)

private theorem measurable_stableFirstPositiveIndex : Measurable stableFirstPositiveIndex := by
  exact measurable_natFind_apply_default (F := fun n _ => n)
    (fun _ => measurable_const) measurable_pathJump_unitCover

private theorem measurable_unitCover_stableFirstPositiveIndex :
    Measurable (fun Z => unitJumpTimeCover (stableFirstPositiveIndex Z) Z) := by
  exact measurable_natFind_apply_default (fun n => unitJumpTimeCover_spec.1 n)
    measurable_pathJump_unitCover

private noncomputable def stableNextPositiveIndex (Z : D 1 ℝ) : ℕ :=
  if h : ∃ n, stableFirstPositiveIndex Z < n ∧
    0 < pathJump Z (unitJumpTimeCover n Z) ∧
    unitJumpTimeCover n Z ≠ unitJumpTimeCover (stableFirstPositiveIndex Z) Z then
  Nat.find h else 0

private theorem measurable_stableNextPositiveIndex : Measurable stableNextPositiveIndex := by
  apply measurable_natFind_apply_default (F := fun n _ => n) (fun _ => measurable_const)
  intro n
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_stableFirstPositiveIndex measurable_const
  · apply MeasurableSet.inter (measurable_pathJump_unitCover n)
    exact (measurableSet_eq_fun (unitJumpTimeCover_spec.1 n)
      measurable_unitCover_stableFirstPositiveIndex).compl

private theorem measurable_unitCover_stableNextPositiveIndex :
    Measurable (fun Z => unitJumpTimeCover (stableNextPositiveIndex Z) Z) := by
  apply measurable_natFind_apply_default (fun n => unitJumpTimeCover_spec.1 n)
  intro n
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_stableFirstPositiveIndex measurable_const
  · apply MeasurableSet.inter (measurable_pathJump_unitCover n)
    exact (measurableSet_eq_fun (unitJumpTimeCover_spec.1 n)
      measurable_unitCover_stableFirstPositiveIndex).compl

private noncomputable def stableRepeatedCover (n : ℕ) (Z : D 1 ℝ) : unitInterval :=
  if n = 0 then unitJumpTimeCover (stableFirstPositiveIndex Z) Z
  else if n = 1 then unitJumpTimeCover (stableNextPositiveIndex Z) Z
  else if n = 2 then unitJumpTimeCover (stableFirstPositiveIndex Z) Z
  else if n = 3 then unitJumpTimeCover (stableNextPositiveIndex Z) Z
  else unitJumpTimeCover (n - 4) Z

private theorem measurable_stableRepeatedCover (n : ℕ) : Measurable (stableRepeatedCover n) := by
  unfold stableRepeatedCover
  apply Measurable.ite (by measurability) measurable_unitCover_stableFirstPositiveIndex
  apply Measurable.ite (by measurability) measurable_unitCover_stableNextPositiveIndex
  apply Measurable.ite (by measurability) measurable_unitCover_stableFirstPositiveIndex
  apply Measurable.ite (by measurability) measurable_unitCover_stableNextPositiveIndex
  exact unitJumpTimeCover_spec.1 (n - 4)

private theorem stableRepeatedCover_covers (Z : D 1 ℝ) (u : unitInterval)
    (hu : 0 < pathJump Z u) : ∃ n, stableRepeatedCover n Z = u := by
  obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z u (sub_ne_zero.mp (ne_of_gt hu))
  exact ⟨n + 4, by simp [stableRepeatedCover, hn]⟩

example : uniformStableTriangulationLawOf (3 / 2 : ℝ) stableRepeatedCover =
    uniformStableTriangulationLawOf (3 / 2 : ℝ)
      (fun n => stableRepeatedCover (Equiv.swap 0 1 n)) := by
  have hleft := uniformStableTriangulationLawOf_eq (θ := (3 / 2 : ℝ)) (by norm_num)
    stableRepeatedCover measurable_stableRepeatedCover stableRepeatedCover_covers
  have hright := uniformStableTriangulationLawOf_eq (θ := (3 / 2 : ℝ)) (by norm_num)
    (fun n => stableRepeatedCover (Equiv.swap 0 1 n))
    (fun n => measurable_stableRepeatedCover (Equiv.swap 0 1 n))
    (fun Z u hu => by
      obtain ⟨n, hn⟩ := stableRepeatedCover_covers Z u hu
      exact ⟨Equiv.swap 0 1 n, by simpa using hn⟩)
  exact hleft.trans hright.symm

private noncomputable def stableSelectedTime (Z : D 1 ℝ) : unitInterval :=
  unitJumpTimeCover (stableFirstPositiveIndex Z) Z

private theorem exists_positive_cover_index (Z : D 1 ℝ) (hdense : DenseJumpTimes Z)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    ∃ t : unitInterval,
      ∃ n, unitJumpTimeCover n Z = t ∧ 0 < pathJump Z t := by
  obtain ⟨t, ht, ht01⟩ := hdense.exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  have htpos : 0 < pathJump Z t := by
    exact lt_of_le_of_ne (sub_nonneg.mpr (hjump t)) (Ne.symm ht)
  obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z t (sub_ne_zero.mp ht)
  exact ⟨t, n, hn, htpos⟩

private theorem stableFirstPositive_spec (Z : D 1 ℝ) (hdense : DenseJumpTimes Z)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    0 < pathJump Z (stableSelectedTime Z) := by
  obtain ⟨t, n, hn, ht⟩ := exists_positive_cover_index Z hdense hjump
  have hex : ∃ n, 0 < pathJump Z (unitJumpTimeCover n Z) := ⟨n, by simpa [hn] using ht⟩
  rw [stableSelectedTime, stableFirstPositiveIndex, dite_eq_left hex]
  exact Nat.find_spec hex

private theorem exists_two_positive_cover_indices (Z : D 1 ℝ) (hdense : DenseJumpTimes Z)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    ∃ s t : unitInterval, ∃ n₁ n₂ : ℕ,
      unitJumpTimeCover n₁ Z = s ∧ unitJumpTimeCover n₂ Z = t ∧ s ≠ t ∧
      0 < pathJump Z s ∧ 0 < pathJump Z t := by
  obtain ⟨s, hs, hs01⟩ := hdense.exists_between (show (0 : unitInterval) < 1 from zero_lt_one)
  obtain ⟨t, ht, ht0s⟩ := hdense.exists_between hs01.1
  have hspos : 0 < pathJump Z s := lt_of_le_of_ne (sub_nonneg.mpr (hjump s)) (Ne.symm hs)
  have htpos : 0 < pathJump Z t := lt_of_le_of_ne (sub_nonneg.mpr (hjump t)) (Ne.symm ht)
  obtain ⟨n₁, hn₁⟩ := unitJumpTimeCover_spec.2 Z s (sub_ne_zero.mp hs)
  obtain ⟨n₂, hn₂⟩ := unitJumpTimeCover_spec.2 Z t (sub_ne_zero.mp ht)
  exact ⟨s, t, n₁, n₂, hn₁, hn₂, ne_of_gt ht0s.2, hspos, htpos⟩

private theorem stableNextPositive_spec (Z : D 1 ℝ) (hdense : DenseJumpTimes Z)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) :
    stableFirstPositiveIndex Z < stableNextPositiveIndex Z ∧
      0 < pathJump Z (unitJumpTimeCover (stableNextPositiveIndex Z) Z) ∧
      unitJumpTimeCover (stableNextPositiveIndex Z) Z ≠ stableSelectedTime Z := by
  obtain ⟨s, t, n₁, n₂, hn₁, hn₂, hst, hs, ht⟩ :=
    exists_two_positive_cover_indices Z hdense hjump
  have hex₁ : ∃ n, 0 < pathJump Z (unitJumpTimeCover n Z) :=
    ⟨n₁, by simpa [hn₁] using hs⟩
  have hex₂ : ∃ n, 0 < pathJump Z (unitJumpTimeCover n Z) :=
    ⟨n₂, by simpa [hn₂] using ht⟩
  have ha₁ : stableFirstPositiveIndex Z ≤ n₁ := by
    rw [stableFirstPositiveIndex, dite_eq_left hex₁]
    exact Nat.find_min' hex₁ (by simpa [hn₁] using hs)
  have ha₂ : stableFirstPositiveIndex Z ≤ n₂ := by
    rw [stableFirstPositiveIndex, dite_eq_left hex₂]
    exact Nat.find_min' hex₂ (by simpa [hn₂] using ht)
  have hind : n₁ ≠ n₂ := by
    intro he
    subst n₂
    exact hst (hn₁.symm.trans hn₂)
  have hex : ∃ n, stableFirstPositiveIndex Z < n ∧
      0 < pathJump Z (unitJumpTimeCover n Z) ∧
      unitJumpTimeCover n Z ≠ stableSelectedTime Z := by
    by_cases h₁ : stableFirstPositiveIndex Z = n₁
    · refine ⟨n₂, lt_of_le_of_ne ha₂ (fun he => hind (h₁.symm.trans he)), ?_, ?_⟩
      · simpa [hn₂] using ht
      · rw [stableSelectedTime, h₁, hn₁, hn₂]
        exact hst.symm
    by_cases h₂ : stableFirstPositiveIndex Z = n₂
    · refine ⟨n₁, lt_of_le_of_ne ha₁ (fun he => hind (he.symm.trans h₂)), ?_, ?_⟩
      · simpa [hn₁] using hs
      · rw [stableSelectedTime, h₂, hn₂, hn₁]
        exact hst
    by_cases hsel : stableSelectedTime Z = s
    · refine ⟨n₂, lt_of_le_of_ne ha₂ h₂, by simpa [hn₂] using ht, ?_⟩
      rw [hsel, hn₂]
      exact hst.symm
    · refine ⟨n₁, lt_of_le_of_ne ha₁ h₁, by simpa [hn₁] using hs, ?_⟩
      rw [hn₁]
      exact Ne.symm hsel
  have hex' : ∃ n, stableFirstPositiveIndex Z < n ∧
      0 < pathJump Z (unitJumpTimeCover n Z) ∧
      unitJumpTimeCover n Z ≠ unitJumpTimeCover (stableFirstPositiveIndex Z) Z := by
    simpa only [stableSelectedTime] using hex
  rw [stableNextPositiveIndex, dite_eq_left hex']
  simpa only [stableSelectedTime] using Nat.find_spec hex' 

example : ∀ᵐ Z : D 1 ℝ ∂(levyExcLaw (3 / 2 : ℝ) : Measure (D 1 ℝ)),
    0 < pathJump Z (stableSelectedTime Z) ∧
      stableFirstPositiveIndex Z < stableNextPositiveIndex Z ∧
      0 < pathJump Z (unitJumpTimeCover (stableNextPositiveIndex Z) Z) ∧
      unitJumpTimeCover (stableNextPositiveIndex Z) Z ≠ stableSelectedTime Z := by
  filter_upwards [ae_denseJumpTimes_levyExcLaw (θ := (3 / 2 : ℝ)) (by norm_num),
    ae_leftLim_le_levyExcLaw (θ := (3 / 2 : ℝ)) (by norm_num)] with Z hd hj
  exact ⟨stableFirstPositive_spec Z hd hj, stableNextPositive_spec Z hd hj⟩

end

end BGW.Laminations
