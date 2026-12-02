/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransfer
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferConstructionAux
import BGW.Multitype.TwoType.FactorizationBrownianRegime
import all BGW.Multitype.TwoType.BorelOffspringRows
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxEnvelopes
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLimits
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxLLT
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxOrdinary
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxRegime

/-!
# Finite fixtures for exceptional-root transfer

The fixtures give exact root summaries, conditional graft laws, black right-corner counts,
and residual jump and clock values on small two-colour trees. The rerooted law is compared
with the ordinary white-rooted law on a positive cell. On mean-one geometric rows the two
bridge scales have asymptotic ratio one, and the combined bridge has scale `√2`.
The moving [FerayKortchemski2018] rows supply a bulk corner estimate for the ordinary and shifted
laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BGW.Multitype.TwoType ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private def twoWhiteStar : CountCell .even 1 2 :=
  ⟨⟨.node [.leaf, .leaf], .even⟩, rfl, rfl, rfl⟩

example : twoWhiteStar.1.tree = .node [.leaf, .leaf] := rfl

example : (evenDepthAddresses twoWhiteStar.1.tree).length = 1 :=
  length_evenDepthAddresses twoWhiteStar

example : rootGraftData twoWhiteStar.1.tree = ⟨[0, 0], []⟩ := rfl

example : blackRootWhiteResidualIncrements twoWhiteStar.1.tree = [-1, -1] := by
  rfl

example : whiteRootResidualIncrements (rerootFirstWhiteCorner twoWhiteStar.1.tree) = [0, -1] := by
  rfl

example : unrerootFirstWhiteCorner (rerootFirstWhiteCorner twoWhiteStar.1.tree) =
    twoWhiteStar.1.tree :=
  unreroot_rerootFirstWhiteCorner _

example : twoWhiteStar.1.tree.rootDegree ≤
    lukasiewiczMaximum (reducedWhiteSubtree twoWhiteStar.1.tree) + 2 :=
  blackRootDegree_le_reducedMaximum_add_two _

#check @ordinaryGraftBox_eventually_pos
#check @whiteResidualPath_reroot
#check @selectedGraftForestWeight

/-- One white block carrying two tied black leaf grafts. -/
private def tiedCell : CountCell .even 3 1 :=
  ⟨⟨.node [.node [.leaf, .leaf]], .even⟩, rfl, rfl, rfl⟩

example : rootGraftData tiedCell.1.tree = ⟨[2], [⟨.leaf, .even⟩, ⟨.leaf, .even⟩]⟩ := rfl

/-- The first graft has counts `(2,1)`, and the second has counts `(1,2)`. -/
private def crossedCell : CountCell .even 4 5 :=
  ⟨⟨.node [.node [.node [.node [.leaf]]], .node [.node [.leaf, .leaf]]], .even⟩,
    rfl, rfl, rfl⟩

example : rootGraftData crossedCell.1.tree =
    ⟨[1, 1], [⟨.node [.node [.leaf]], .even⟩, ⟨.node [.leaf, .leaf], .even⟩]⟩ := rfl

private theorem select_of_strict_key (d : RootGraftData) (j : Fin d.grafts.length)
    (h : ∀ i, i ≠ j →
      (toLex ((nonDominantCountsAt_BW d j).2, (nonDominantCountsAt_BW d j).1) : ℕ ×ₗ ℕ) <
        toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1)) :
    dominantGraft d = some j := by
  cases he : dominantGraft d with
  | none =>
    have hz : d.grafts.length = 0 := congrArg List.length ((dominantGraft_eq_none_iff d).mp he)
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt hz)).elim
  | some i =>
    by_contra! hi
    exact (not_lt_of_ge (dominantGraft_minimizer d he j)) (h i (by simpa using hi))

private theorem crossed_selected :
    dominantGraft (rootGraftData crossedCell.1.tree) = some ⟨1, by decide⟩ := by
  apply select_of_strict_key
  intro i hi
  fin_cases i
  · change (toLex (1, 2) : ℕ ×ₗ ℕ) < toLex (2, 1)
    decide
  · exact (hi rfl).elim

example : (dominantGraft (rootGraftData crossedCell.1.tree)).map Fin.val = some 1 ∧
    nonDominantCounts (rootGraftData crossedCell.1.tree) = (1, 2) := by
  rw [crossed_selected, nonDominantCounts, nonDominantGrafts, crossed_selected]
  exact ⟨rfl, rfl⟩

example : (rootGraftData twoWhiteStar.1.tree).graftCount = 0 := rfl

example : dominantGraft (rootGraftData twoWhiteStar.1.tree) = none :=
  (dominantGraft_eq_none_iff _).2 rfl

private theorem tied_selected :
    dominantGraft (rootGraftData tiedCell.1.tree) = some ⟨0, by decide⟩ := by
  let d := rootGraftData tiedCell.1.tree
  let j : Fin d.grafts.length := ⟨0, by decide⟩
  change dominantGraft d = some j
  cases he : dominantGraft d with
  | none =>
    have hz : d.grafts.length = 0 := congrArg List.length ((dominantGraft_eq_none_iff d).mp he)
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt hz)).elim
  | some i =>
    fin_cases i
    · rfl
    · exact (dominantGraft_first_minimizer d he j (by decide) rfl).elim

private def unitWeights : VertexType → ℕ → ℝ≥0 := fun _ _ => 1

private abbrev shiftedUnitWeights : VertexType → ℕ → ℝ≥0 :=
  Function.update unitWeights .even (degreeShift (unitWeights .even))

private theorem unitCount_pos {root : VertexType} {N A : ℕ} (t : CountCell root N A) :
    0 < countNormalizer unitWeights root N A := by
  unfold countNormalizer
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨t, Finset.mem_univ _, ?_⟩
  rw [← rootTwoTypeWeight_eq_twoTypeWeight]
  unfold rootTwoTypeWeight
  cases t.1.rootType <;> simp [-List.map_tail, unitWeights]

private theorem shiftedUnitWeight_pos {N A : ℕ} (t : CountCell .even N A)
    (hd : 0 < t.1.tree.rootDegree) : 0 < rootTwoTypeWeight shiftedUnitWeights unitWeights t := by
  unfold rootTwoTypeWeight
  rw [t.2.1]
  cases hg : t.1.tree.rootDegree with
  | zero => omega
  | succ k => simp [-List.map_tail, shiftedUnitWeights, unitWeights, degreeShift]

private theorem shiftedUnitCount_pos {N A : ℕ} (t : CountCell .even N A)
    (hd : 0 < t.1.tree.rootDegree) :
    0 < rootCountNormalizer shiftedUnitWeights unitWeights .even N A := by
  unfold rootCountNormalizer
  exact Finset.sum_pos' (fun _ _ => zero_le) ⟨t, Finset.mem_univ _, shiftedUnitWeight_pos t hd⟩

private def blackLeafCell : CountCell .even 1 0 := ⟨⟨.leaf, .even⟩, rfl, rfl, rfl⟩

private def tiedForest : OrderedBlackForest 2 2 0 :=
  ⟨fun _ => ⟨1, 0, blackLeafCell⟩, by decide, by decide⟩

private theorem tiedForestNormalizer_pos : 0 < orderedBlackForestNormalizer unitWeights 2 2 0 := by
  unfold orderedBlackForestNormalizer
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨tiedForest, Finset.mem_univ _, ?_⟩
  have h : twoTypeWeight unitWeights blackLeafCell.1 = 1 := by
    simp [blackLeafCell, twoTypeWeight, unitWeights, BGW.PlaneTree.leaf, parityWeights_even_node]
  simp [orderedBlackForestWeight, tiedForest, h]

private theorem tiedShiftedNormalizer_pos :
    0 < rootCountNormalizer shiftedUnitWeights unitWeights .even 3 1 :=
  shiftedUnitCount_pos tiedCell (by decide)

private theorem tiedSummary_pos :
    0 < ((shiftedRootCountLaw unitWeights 3 1 tiedShiftedNormalizer_pos).map
      fun t => rootConditioningSummary (rootGraftData t.1.tree)) ((1, 2), (0, 1)) := by
  rw [PMF.map_apply]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum tiedCell)
  have hs : rootConditioningSummary (rootGraftData tiedCell.1.tree) = ((1, 2), (0, 1)) := by
    unfold rootConditioningSummary nonDominantCounts nonDominantGrafts
    rw [tied_selected]
    rfl
  rw [ite_eq_left hs.symm]
  change 0 < rootCountPMF shiftedUnitWeights unitWeights .even 3 1 tiedShiftedNormalizer_pos
    tiedCell
  rw [rootCountPMF_apply]
  exact ENNReal.div_pos (ENNReal.coe_ne_zero.mpr (shiftedUnitWeight_pos tiedCell (by decide)).ne')
    ENNReal.coe_ne_top

example := rootGrafts_condLaw unitWeights 3 1 1 2
  tiedShiftedNormalizer_pos tiedForestNormalizer_pos tiedForest

example := dominantGraft_condLaw unitWeights 3 1 1 2 0 1 (by decide)
  tiedShiftedNormalizer_pos tiedSummary_pos (unitCount_pos blackLeafCell)
  blackLeafCell

example := rootConditioningSummaryLaw_apply_factor unitWeights 3 1 1 2 0 1
  tiedShiftedNormalizer_pos (by decide) (by decide) (by decide)

private def rerootedStar : CountCell .odd 1 2 :=
  ⟨⟨rerootFirstWhiteCorner twoWhiteStar.1.tree, .odd⟩, rfl, rfl, rfl⟩

example := rerootedWhiteRootNormalizer_eq unitWeights 1 2 (by decide) (by decide)

example (B : ℝ) := ordinaryRerootedWhitePathLaw_eq unitWeights 1 2
  (by decide) (by decide) (unitCount_pos twoWhiteStar) B

example := rerootedWhiteRootPMF_le_countPMF_of_succ_bounds unitWeights 1 2 1 (fun _ => 1)
  (rerootedWhiteRootNormalizer_pos unitWeights 1 2 (by decide) (by decide)
    (unitCount_pos twoWhiteStar)) (unitCount_pos rerootedStar) (by decide)
  (fun _ => one_pos) (fun _ _ => by simp [unitWeights]) rerootedStar

private theorem starShiftedNormalizer_pos :
    0 < rootCountNormalizer shiftedUnitWeights unitWeights .even 1 2 :=
  shiftedUnitCount_pos twoWhiteStar (by decide)

/-- The star has mass one even though the selected forest sum over `Fin 0` vanishes. -/
example : rootConditioningSummaryLaw unitWeights 1 2
      starShiftedNormalizer_pos ((2, 0), (0, 0)) = 1 ∧
    selectedGraftForestWeight unitWeights 1 2 2 0 0 0 = 0 := by
  constructor
  · rw [rootConditioningSummaryLaw_apply_empty]
    simp
  · simp [selectedGraftForestWeight]

private def twoBlackChain : CountCell .even 2 1 :=
  ⟨⟨.node [.node [.leaf]], .even⟩, rfl, rfl, rfl⟩

private theorem invalidSummaryForestWeight_pos :
    0 < selectedGraftForestWeight unitWeights 2 1 2 1 0 0 := by
  let f : OrderedBlackForest 0 0 0 := ⟨Fin.elim0, by simp, by simp⟩
  let d : RootGraftData := ⟨[], [blackLeafCell.1]⟩
  have hselect : dominantGraft d = some ⟨0, by decide⟩ := by
    apply select_of_strict_key
    intro i hi
    have hi' : i.val < 1 := i.isLt
    exact (hi (Fin.ext (show i.val = 0 by omega))).elim
  unfold selectedGraftForestWeight
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨0, Finset.mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨blackLeafCell, Finset.mem_univ _, ?_⟩
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨f, Finset.mem_univ _, ?_⟩
  have h : (dominantGraft ⟨[], f.toList.insertIdx 0 blackLeafCell.1⟩).map Fin.val = some 0 := by
    change (dominantGraft d).map Fin.val = some 0
    rw [hselect]
    rfl
  simp only [Fin.val_zero, h, ite_true]
  simp [orderedBlackForestWeight, blackLeafCell, twoTypeWeight, unitWeights,
    BGW.PlaneTree.leaf, parityWeights_even_node]

private theorem invalidSummaryWhiteWeight_pos :
    0 < BGW.Probability.WeightedBridge.normalizer (unitWeights .odd) 2 1 := by
  let p : BGW.Probability.WeightedBridge.Bridge 2 1 :=
    ⟨fun i => if i.val = 0 then 1 else 0, by decide⟩
  unfold BGW.Probability.WeightedBridge.normalizer
  exact Finset.sum_pos' (fun _ _ => zero_le)
    ⟨p, Finset.mem_univ _, by simp [BGW.Probability.WeightedBridge.weight, unitWeights]⟩

private theorem chainShiftedNormalizer_pos :
    0 < rootCountNormalizer shiftedUnitWeights unitWeights .even 2 1 :=
  shiftedUnitCount_pos twoBlackChain (by decide)

/-- The impossible summary has zero mass even though the unguarded product is positive. -/
example : rootConditioningSummaryLaw unitWeights 2 1 chainShiftedNormalizer_pos ((2, 1), (0, 0)) =
      0 ∧
    0 < ((degreeShift (unitWeights .even) 2 *
      BGW.Probability.WeightedBridge.normalizer (unitWeights .odd) 2 1 *
      selectedGraftForestWeight unitWeights 2 1 2 1 0 0 : ℝ≥0) : ℝ≥0∞) /
        (rootCountNormalizer shiftedUnitWeights unitWeights .even 2 1 : ℝ≥0∞) := by
  refine ⟨rootConditioningSummaryLaw_apply_invalid unitWeights 2 1 2 1 0 0
    chainShiftedNormalizer_pos (Or.inr (by decide)), ?_⟩
  apply ENNReal.div_pos _ ENNReal.coe_ne_top
  apply ENNReal.coe_ne_zero.mpr
  exact (mul_pos (mul_pos one_pos invalidSummaryWhiteWeight_pos)
    invalidSummaryForestWeight_pos).ne'

example (C : ℕ) : ∃ n₀ : ℕ, ∀ (n : Set.Ici n₀) (a U V : ℕ),
    a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer unitWeights .even (n - 1 - V) (n - a - U) :=
  ordinaryGraftBox_eventually_pos (fun _ => unitWeights) id id tendsto_id tendsto_id
    (Eventually.of_forall fun _ _ _ => one_pos) C

example : ¬ ∃ n₀ : ℕ, ∀ (n : Set.Ici n₀) (C a U V : ℕ),
    a ≤ C → U ≤ C → V ≤ C →
      0 < countNormalizer unitWeights .even (n - 1 - V) (n - a - U) := by
  rintro ⟨n₀, h⟩
  have hp := h ⟨n₀, Set.mem_Ici.mpr le_rfl⟩ n₀ 0 0 n₀ (Nat.zero_le _) (Nat.zero_le _) le_rfl
  have hz : n₀ - 1 - n₀ = 0 := by omega
  change 0 < countNormalizer unitWeights .even (n₀ - 1 - n₀) n₀ at hp
  rw [hz] at hp
  let := isEmpty_countCell_even_zero n₀
  simp [countNormalizer] at hp

example := dominantGraft_clockError_le tiedCell (by decide)

private def interiorGraft : BGW.PlaneTree := .node [.node [.leaf, .leaf]]

private def interiorJumpCell : CountCell .even 5 2 :=
  ⟨⟨.node [.node [.leaf, interiorGraft]], .even⟩, rfl, rfl, rfl⟩

private theorem interiorGraft_selected :
    dominantGraft (rootGraftData interiorJumpCell.1.tree) = some ⟨1, by decide⟩ := by
  apply select_of_strict_key
  intro i hi
  fin_cases i
  · change (toLex (0, 1) : ℕ ×ₗ ℕ) < toLex (1, 3)
    decide
  · exact (hi rfl).elim

example : blackIncrements interiorJumpCell.1.tree = [1, -1, 1, -1, -1] ∧
    blackIncrements (dominantGraftTreeOrLeaf (rootGraftData interiorJumpCell.1.tree)).tree =
      [1, -1, -1] := by
  refine ⟨rfl, ?_⟩
  rw [dominantGraftTreeOrLeaf, dominantGraftTree, interiorGraft_selected]
  rfl

example : ∃ (σ : BGW.Skorokhod.TimeChange 1) (s : Set.Icc (0 : ℝ) 1),
    (s : ℝ) = 3 / 5 ∧ (σ s : ℝ) = 1 / 3 := by
  obtain ⟨σ, hσ, _, _, _⟩ := dominantGraft_comparison interiorJumpCell 1 one_pos
  have hM : dominantGraftCounts (rootGraftData interiorJumpCell.1.tree) = (3, 1) := by
    rw [dominantGraftCounts, dominantGraftTree, interiorGraft_selected]
    rfl
  obtain ⟨s, hs, hs'⟩ := hσ 1 (by decide) (by rw [hM]; decide)
  refine ⟨σ, s, ?_, ?_⟩
  · rw [interiorGraft_selected] at hs
    exact hs
  · rw [hM] at hs'
    simpa using hs'

example :
    let spoke := BGW.PlaneTree.node [.leaf]
    let t := BGW.PlaneTree.node
      [.node [.node [spoke, spoke]], .leaf, .node [.leaf, .node [spoke], .node [.leaf]], .leaf]
    blackCornersRightOf t [0, 0, 0] = 6 ∧ blackCornersRightOf t [2, 1, 0] = 3 := by
  decide

private def sixWhiteStar : BGW.PlaneTree := .node (List.replicate 6 .leaf)

private def terminalClockCell : CountCell .even 3 7 :=
  ⟨⟨.node [.node [sixWhiteStar, .leaf]], .even⟩, rfl, rfl, rfl⟩

private theorem terminalClock_selected :
    dominantGraft (rootGraftData terminalClockCell.1.tree) = some ⟨0, by decide⟩ := by
  apply select_of_strict_key
  intro i hi
  fin_cases i
  · exact (hi rfl).elim
  · change (toLex (0, 1) : ℕ ×ₗ ℕ) < toLex (6, 1)
    decide

example : (dominantGraft (rootGraftData terminalClockCell.1.tree)).map Fin.val = some 0 := by
  rw [terminalClock_selected]
  rfl

example : whiteChildPrefixClock terminalClockCell.1.tree 7
      ⟨2 / 3, by constructor <;> norm_num⟩ = 1 := by
  change ((([1, 6, 0] : List ℤ).take ⌊3 * (2 / 3 : ℝ)⌋₊).sum : ℝ) / 7 = 1
  rw [show (3 : ℝ) * (2 / 3) = (2 : ℕ) by norm_num, Nat.floor_natCast]
  norm_num

private theorem sixWhiteStar_clock_apply (A : ℕ) (s : Set.Icc (0 : ℝ) 1) :
    whiteChildPrefixClock sixWhiteStar A s = ((([6] : List ℤ).take ⌊(s : ℝ)⌋₊).sum : ℝ) / A := by
  change ((([6] : List ℤ).take ⌊((1 : ℕ) : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / (A : ℝ) = _
  rw [Nat.cast_one, one_mul]

private theorem sixWhiteStar_clock_before_one (A : ℕ) (s : Set.Icc (0 : ℝ) 1)
    (hs : (s : ℝ) < 1) : whiteChildPrefixClock sixWhiteStar A s = 0 := by
  rw [sixWhiteStar_clock_apply, Nat.floor_eq_zero.mpr hs]
  simp

example (s : Set.Icc (0 : ℝ) 1) (hs : (s : ℝ) < 1) :
    whiteChildPrefixClock sixWhiteStar 7 s = 0 :=
  sixWhiteStar_clock_before_one 7 s hs

example : whiteChildPrefixClock sixWhiteStar 7 ⟨1, zero_le_one, le_rfl⟩ = 6 / 7 := by
  rw [sixWhiteStar_clock_apply]
  norm_num

example : whiteChildPrefixClockError sixWhiteStar 6 = 1 := by
  let deviation (s : Set.Icc (0 : ℝ) 1) := |whiteChildPrefixClock sixWhiteStar 6 s - (s : ℝ)|
  change (⨆ s, deviation s) = 1
  have hbound (s : Set.Icc (0 : ℝ) 1) : deviation s ≤ 1 := by
    rcases lt_or_eq_of_le s.2.2 with hs | hs
    · dsimp only [deviation]
      rw [sixWhiteStar_clock_before_one 6 s hs, zero_sub, abs_neg, abs_of_nonneg s.2.1]
      exact hs.le
    · obtain rfl : s = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hs
      dsimp only [deviation]
      rw [sixWhiteStar_clock_apply]
      norm_num
  have hbdd : BddAbove (Set.range deviation) := ⟨1, Set.forall_mem_range.mpr hbound⟩
  refine le_antisymm (ciSup_le hbound) (le_of_forall_lt fun x hx => ?_)
  have hmax : max x 0 < 1 := max_lt hx zero_lt_one
  have hzero : 0 ≤ max x 0 := le_max_right _ _
  let s : Set.Icc (0 : ℝ) 1 := ⟨(max x 0 + 1) / 2, by constructor <;> linarith⟩
  have hs : (s : ℝ) < 1 := by dsimp [s]; linarith
  have hxs : x < (s : ℝ) := by dsimp [s]; linarith [le_max_left x 0]
  apply hxs.trans_le (le_ciSup_of_le hbdd s ?_)
  dsimp only [deviation]
  rw [sixWhiteStar_clock_before_one 6 s hs, zero_sub, abs_neg, abs_of_nonneg s.2.1]

example : (BGW.PlaneTree.node [.node [.leaf]]).height ⟨2, by decide⟩ = 2 := by decide

example : (BGW.PlaneTree.node [.leaf, .leaf]).height ⟨2, by decide⟩ = 1 := by decide

example : (BGW.PlaneTree.node [.leaf, .leaf]).height ⟨0, by decide⟩ = 0 := by decide

#check @rootConditioningSummaryLaw_tendsto_apply
#check @rootSummaryLimitMass_sum
#check @shiftedRootData_tight
#check @dominantGraft_counts

/-! ### Forest counts, the shifted normalizer and the dominant-graft J1 bound -/

/-- The two-colour forest count identity on two components with three black vertices. -/
example (w : VertexType → ℕ → ℝ≥0) :=
  orderedBlackForestNormalizer_eq w 2 3 1 (by decide) (by decide)

/-- The shifted normalizer on the tied cell, through the colour-exchanged white forest. -/
example (w : VertexType → ℕ → ℝ≥0) :=
  shiftedRootCountNormalizer_eq w 3 1 (by decide)

/-- The J1 comparison with the dominant graft on the tied fixture at unit spatial scale. -/
example := dominantGraft_j1Dist_le tiedCell 1 one_pos

#check @countNormalizer_div_shifted_tendsto

/-- The complete dominant-graft comparison, including the corner bound, on the tied fixture. -/
example := dominantGraft_comparison tiedCell 1 one_pos

#check @shifted_blackRightCornerMax_div_tendsto

/-- Calibration on the mean-one geometric rows: the factor `sqrt((K+1)/K)` tends to one. -/
private theorem geometricScaleRatio_tendsto :
    Tendsto (fun K : ℕ => Real.sqrt (((K : ℝ) + 1) / K)) atTop (𝓝 1) := by
  have h : Tendsto (fun K : ℕ => ((K : ℝ) + 1) / K) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    rw [add_div, div_self hK0]
  have h2 := (Real.continuous_sqrt.tendsto 1).comp h
  rw [Real.sqrt_one] at h2
  exact h2

/-- The two independent unit-variance bridges combine with scale `√(1 + α²)`. -/
example : Tendsto (fun K : ℕ => Real.sqrt (1 + Real.sqrt (((K : ℝ) + 1) / K) ^ 2))
    atTop (𝓝 (Real.sqrt 2)) := by
  have h := (Real.continuous_sqrt.tendsto (1 + (1 : ℝ) ^ 2)).comp
    (tendsto_const_nhds.add (geometricScaleRatio_tendsto.pow 2))
  simpa only [Function.comp_def, one_pow, one_add_one_eq_two] using h

/-- Calibration: with `m = 2K+1` and `N = K+1`, the ratio `2N/(2m)` tends to `1/2`. -/
example : Tendsto (fun K : ℕ => 2 * ((K : ℝ) + 1) / (2 * (2 * K + 1))) atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun K : ℕ => (1 : ℝ) / (2 * K + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
      ((tendsto_natCast_atTop_atTop).const_mul_atTop two_pos))
  have h2 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add h1)
  rw [add_zero, mul_one] at h2
  refine h2.congr' (Eventually.of_forall fun K => ?_)
  have hK : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Transfer the path law and the strict clock tail at a fixed positive threshold. -/
example (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (B : ℕ → ℝ)
    (h : ∀ n, 0 < rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even)))
        (w n) .even (N n) (A n))
    (limit : ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ))
    (hN : Tendsto N atTop atTop) (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop)
    (hordinary : ∀ C : ℕ, ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        Tendsto (fun n : Set.Ici n₀ => ordinaryResidualPathLaw (w n)
          (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV) (B n)) atTop (𝓝 limit) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n : Set.Ici n₀ =>
          ENNReal.toReal (PMF.toOuterMeasure
            (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV))
            {s | ε ≤ whiteChildPrefixClockError s.1.tree (A n - a - U)})) atTop (𝓝 0))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal ε ≤ (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
          (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C}) :
    Tendsto (fun n => shiftedResidualPathLaw (w n) (N n) (A n) (h n) (B n)) atTop (𝓝 limit) ∧
    Tendsto (fun n => ((shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {s | 1 / 10 < whiteChildPrefixClockError s.1.tree (A n)}).toReal) atTop (𝓝 0) := by
  obtain ⟨hpath, hclock⟩ := dominantGraft_transfer w N A B h limit hN hA hB hordinary htight
  refine ⟨hpath, squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
    (hclock (1 / 10) (by norm_num))⟩
  have hle : (shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {s | 1 / 10 < whiteChildPrefixClockError s.1.tree (A n)} ≤
      (shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {s | 1 / 10 ≤ whiteChildPrefixClockError s.1.tree (A n)} :=
    measure_mono (by
      intro s hs
      change (1 / 10 : ℝ) < whiteChildPrefixClockError s.1.tree (A n) at hs
      change (1 / 10 : ℝ) ≤ whiteChildPrefixClockError s.1.tree (A n)
      exact hs.le)
  let : MeasurableSpace (CountCell .even (N n) (A n)) := ⊤
  exact ENNReal.toReal_mono (by
    rw [← PMF.toMeasure_apply_eq_toOuterMeasure]
    exact measure_ne_top _ _) hle

namespace LongCycleFactorization

open BGW.Probability.BridgeConvergence

/-- The parametrization used below gives the [FerayKortchemski2018] offspring formula, including
atom zero. -/
example (p : ℝ≥0) (k : ℕ) :
    (row p k : ℝ) = Real.exp (-(p : ℝ)) * ((p : ℝ) * Real.exp (-(p : ℝ))) ^ k *
      ((((k : ℝ) + 1) ^ ((k : ℤ) - 1)) / k.factorial) := by
  rw [coe_row]
  congr 1
  rw [zpow_natCast_sub_one₀ (by positivity), Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ]
  field_simp

/-- [FerayKortchemski2018] in the bulk regime at corner scale `m`. The ordinary full cell and all
bounded residual cells retain the same moving rows as the shifted full cell. -/
example (m K : ℕ → ℕ) (hKm : ∀ j, K j < m j) (hm : Tendsto m atTop atTop)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hr : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ))
    (δ : ℝ) (hδ : 0 < δ) :
    let N := fun j => m j - K j
    let A := fun j => K j + 1
    let w := fun j => rows (N j) (A j)
    let hN : ∀ j, 0 < N j := fun j => Nat.sub_pos_of_lt (hKm j)
    let hA : ∀ j, 0 < A j := fun j => Nat.succ_pos (K j)
    let hb j := countNormalizer_pos_of_pos (w j) (N j) (A j) (hN j) (hA j)
      (weights_pos (hN j) (hA j))
    let hs j := rootCountNormalizer_pos (hKm j)
    Tendsto (fun j => ((countPMF (w j) .even (N j) (A j) (hb j)).toOuterMeasure
      {x | δ ≤ (countCellBlackRightCornerMax x : ℝ) / m j}).toReal) atTop (𝓝 0) ∧
    Tendsto (fun j => ((BGW.Multitype.TwoType.shiftedRootCountLaw (w j) (N j) (A j) (hs j)).toOuterMeasure
      {x | δ ≤ (countCellBlackRightCornerMax x : ℝ) / m j}).toReal) atTop (𝓝 0) := by
  dsimp only
  let N := fun j => m j - K j
  let A := fun j => K j + 1
  let w := fun j => rows (N j) (A j)
  let v := fun c => row (limitingParameter γ c)
  have hN (j : ℕ) : 0 < N j := Nat.sub_pos_of_lt (hKm j)
  have hA (j : ℕ) : 0 < A j := Nat.succ_pos _
  have hAm (j : ℕ) : A j ≤ m j := hKm j
  have hhs j := rootCountNormalizer_pos (hKm j)
  have hp0 (c : VertexType) (j : ℕ) := parameter_pos (hN j) (hA j) c
  have hp1 (c : VertexType) (j : ℕ) := parameter_lt_one (hN j) (hA j) c
  have hq0 (c : VertexType) := limitingParameter_pos hγ0 hγ1 c
  have hq1 (c : VertexType) := limitingParameter_lt_one hγ0 hγ1 c
  have hp (c : VertexType) := parameter_tendsto_actual m K hKm hm hγ0 hγ1 hr c
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hw (c : VertexType) (k : ℕ) :
      Tendsto (fun j => w j c k) atTop (𝓝 (v c k)) :=
    ((continuous_row k).tendsto (limitingParameter γ c)).comp (hp c)
  have hv (c : VertexType) (k : ℕ) : 0 < v c k := row_pos (hq0 c) k
  have hprob (c : VertexType) : (∑' k, (v c k : ℝ≥0∞)) = 1 := row_prob _ (hq1 c)
  have hblack : (∑' k : ℕ, (k : ℝ) * v .even k) = γ / (1 - γ) := by
    simpa only [v, limitingParameter, Real.coe_toNNReal _ hγ0.le] using row_mean _ (hq1 .even)
  have hwhite : (∑' k : ℕ, (k : ℝ) * v .odd k) = (1 - γ) / γ := by
    have he : 1 - (1 - γ) = γ := by ring
    simpa only [v, limitingParameter, Real.coe_toNNReal _ h1γ.le, he] using row_mean _ (hq1 .odd)
  obtain ⟨hNr, hAr⟩ := tendsto_countRatios m K hKm hm hr
  have hNtop : Tendsto N atTop atTop := tendsto_count_of_ratio h1γ hm hNr
  have hAtop : Tendsto A atTop atTop := tendsto_count_of_ratio hγ0 hm hAr
  obtain ⟨⟨Lb, hLb, hB⟩, hlocal⟩ :=
    rowScalarLLT (fun j => parameter (N j) (A j) .even) (limitingParameter γ .even)
      (hp0 .even) (hp1 .even) (hq0 .even) (hq1 .even) (hp .even) m N A hm
      h1γ hγ0 hNr hAr (fun j => (rowPMF_parameter_mean (hN j) (hA j)).1)
  obtain ⟨⟨Lw, hLw, hW⟩, _⟩ :=
    rowScalarLLT (fun j => parameter (N j) (A j) .odd) (limitingParameter γ .odd)
      (hp0 .odd) (hp1 .odd) (hq0 .odd) (hq1 .odd) (hp .odd) m A N hm
      hγ0 h1γ hAr hNr (fun j => (rowPMF_parameter_mean (hN j) (hA j)).2)
  obtain ⟨rb, hrb, hEb⟩ := row_envelope (hp1 .even) (hq1 .even) (hp .even)
  obtain ⟨rw, hrw, hEw⟩ := row_envelope (hp1 .odd) (hq1 .odd) (hp .odd)
  have henvelope : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ j c k, (w j c k : ℝ) ≤ M * Real.exp (-r * k) := by
    refine ⟨Real.exp 1, min rb rw, Real.exp_pos _, lt_min hrb hrw, fun j c k => ?_⟩
    cases c
    · exact (hEb j k).trans (by gcongr; exact min_le_left _ _)
    · exact (hEw j k).trans (by gcongr; exact min_le_right _ _)
  have hratio := countNormalizer_div_shifted_tendsto w (v .even) m K γ hm hγ0 hγ1 hr
    (hw .even) (hprob .even) hblack ⟨Lb, Lw, hLb, hLw, hB, hW⟩ hlocal
    ⟨Real.exp 1, rb, Real.exp_pos _, hrb, Eventually.of_forall hEb⟩
  have htight (ε : ℝ) (hε : 0 < ε) :=
    BGW.Multitype.TwoType.shiftedRootData_tight w v m K γ hm hγ0 hγ1 hr hhs hw hv hprob hblack hwhite hratio hε
  have hlower := whiteNormalizer_lower w m N A hm hAtop hAm hLb hLw hB hW
  have hfull := ordinary_corner_on_tail m N A hN hA hm hAm v (hv .odd 0) hw henvelope
    0 0 0 (fun j => by simpa only [Nat.sub_zero] using hN j)
    (fun j => by simpa only [Nat.sub_zero] using hA j) (hlower 0 0)
    (fun j => by
      simpa only [Nat.sub_zero] using
        countNormalizer_pos_of_pos (w j) (N j) (A j) (hN j) (hA j) (weights_pos (hN j) (hA j)))
    δ hδ
  have hindex : Tendsto (fun j : ℕ => (⟨j, Nat.zero_le j⟩ : Set.Ici 0)) atTop atTop :=
    tendsto_Ici_atTop.mpr tendsto_id
  refine ⟨by simpa only [Function.comp_def, Nat.sub_zero] using hfull.comp hindex, ?_⟩
  apply shifted_blackRightCornerMax_div_tendsto w N A hhs (fun j => (m j : ℝ))
    (tendsto_natCast_atTop_atTop.comp hm) ?_ htight hδ
  intro C
  obtain ⟨j₀, hbox⟩ := ((hNtop.eventually_gt_atTop (C + 1)).and
    (hAtop.eventually_gt_atTop (2 * C))).exists_forall_of_atTop
  have hN' (j : Set.Ici j₀) (V : ℕ) (hV : V ≤ C) : 0 < N j - (1 + V) := by
    have hj := (hbox j j.2).1
    omega
  have hA' (j : Set.Ici j₀) (a U : ℕ) (ha : a ≤ C) (hU : U ≤ C) :
      0 < A j - (a + U) := by
    have hj := (hbox j j.2).2
    omega
  have hc (j : Set.Ici j₀) (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C) :
      0 < countNormalizer (w j) .even (N j - 1 - V) (A j - a - U) := by
    simp only [Nat.sub_sub]
    exact countNormalizer_pos_of_pos _ _ _ (hN' j V hV) (hA' j a U ha hU)
      (weights_pos (hN j) (hA j))
  refine ⟨j₀, hc, fun a U V ha hU hV ε hε => ?_⟩
  have ht := ordinary_corner_on_tail m N A hN hA hm hAm v (hv .odd 0) hw henvelope
    (1 + V) (a + U) j₀ (fun j => hN' j V hV) (fun j => hA' j a U ha hU)
    (hlower (1 + V) (a + U)) (fun j => by simpa only [Nat.sub_sub] using hc j a U V ha hU hV)
    ε hε
  let tail (B W : Set.Ici j₀ → ℕ) : Prop :=
    ∀ hcell : ∀ j : Set.Ici j₀, 0 < countNormalizer (w j) .even (B j) (W j),
      Tendsto (fun j : Set.Ici j₀ => (PMF.toOuterMeasure
        (countPMF (w j) .even (B j) (W j) (hcell j))
        {x | ε ≤ (countCellBlackRightCornerMax x : ℝ) / m j}).toReal)
        atTop (𝓝 0)
  have hB' : (fun j : Set.Ici j₀ => N j - (1 + V)) =
      (fun j : Set.Ici j₀ => N j - 1 - V) :=
    funext fun j => (Nat.sub_sub (N j) 1 V).symm
  have hW' : (fun j : Set.Ici j₀ => A j - (a + U)) =
      (fun j : Set.Ici j₀ => A j - a - U) :=
    funext fun j => (Nat.sub_sub (A j) a U).symm
  have ht' : tail (fun j => N j - (1 + V)) (fun j => A j - (a + U)) := fun _ => ht
  rw [hB', hW'] at ht'
  exact ht' (fun j => hc j a U V ha hU hV)

end LongCycleFactorization

end BGW.Multitype.TwoType
