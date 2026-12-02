/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.FiniteCuts

/-!
Narrow deterministic consumer for finite cuts. On `[0,2]`, offset `1` cuts at the midpoint
and yields two survivor blocks, the empty family yields one, both endpoints are excluded, and
offset `1/2` realizes to `3/2`. On `[0,2,1]`, the second stick has length zero, the newest
sample is removed, restriction preserves the old cut and old-pair connectivity, and the
projection characterizations hold. Reflexivity is tested on survivors and fails at the cut,
including when the cut sample is repeated.

On `[0,1,2]`, offset `1` is rejected on the first stick. On `[0,2,4]`, restriction discards
the newest-stick cut at `3` and preserves old-pair connectivity. The three-arm star checks both
projection characterizations at its centre, three leaf blocks, two after restriction, and
root survival. The four-arm star checks four leaf blocks and removal of two samples at the centre
by the same old cut. The remaining cases check a single sample with no sticks and one survivor,
and the avoidance and survival loci for valid and invalid finite offset families.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.Fragmentation.FiniteCuts

open BGW.ContinuumTrees.RealTree
open BGW.MetricMeasure

private theorem fourPoint_real : FourPoint ℝ := by
  intro x y z w
  simp only [Real.dist_eq]
  rw [le_max_iff]
  rcases abs_cases (x - y) with ⟨hxy, hxy0⟩ | ⟨hxy, hxy0⟩ <;>
    rcases abs_cases (z - w) with ⟨hzw, hzw0⟩ | ⟨hzw, hzw0⟩ <;>
    rcases abs_cases (x - z) with ⟨hxz, hxz0⟩ | ⟨hxz, hxz0⟩ <;>
    rcases abs_cases (y - w) with ⟨hyw, hyw0⟩ | ⟨hyw, hyw0⟩ <;>
    rcases abs_cases (x - w) with ⟨hxw, hxw0⟩ | ⟨hxw, hxw0⟩ <;>
    rcases abs_cases (y - z) with ⟨hyz, hyz0⟩ | ⟨hyz, hyz0⟩ <;>
    rw [hxy, hzw, hxz, hyw, hxw, hyz] <;>
    first | (right; linarith) | (left; linarith)

private theorem exists_isSegment_real (a b : ℝ) :
    ∃ γ : ℝ → ℝ, IsSegment a b γ := by
  refine ⟨fun t ↦ if a ≤ b then a + t else a - t, ?_, ?_, ?_⟩
  · split_ifs <;> ring
  · simp only [Real.dist_eq]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  · intro u hu v hv
    split_ifs <;> simp only [Real.dist_eq] <;> ring_nf
    rw [show -u + v = -(u - v) by ring, abs_neg]

private theorem span_prefix_initial {X : Type*} [MetricSpace X] {n : ℕ}
    (x : Fin (n + 2) → X) : span (prefixSample x 0) = ({x 0} : Set X) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    apply iUnion_subset
    intro j
    fin_cases i
    fin_cases j
    intro y hy
    rw [mem_segment_iff, dist_self] at hy
    change dist (x 0) y + dist y (x 0) = 0 at hy
    have hd : dist y (x 0) = 0 := by
      linarith [dist_nonneg (x := x 0) (y := y), dist_nonneg (x := y) (y := x 0)]
    exact dist_eq_zero.mp hd
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    exact sample_mem_span _ 0

private theorem projection_initial {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 2) → X) (z : X) :
    spanProjection h4 hseg (prefixSample x 0) z = x 0 := by
  symm
  apply eq_spanProjection h4 hseg _ z (x 0) (span_prefix_initial x ▸ mem_singleton (x 0))
  intro q hq
  rw [span_prefix_initial] at hq
  rw [mem_singleton_iff.mp hq]

private noncomputable def quotientFinEquiv {X : Type*} [MetricSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (hs : ∀ i, SampleSurvives C i)
    (hr : ∀ i j, SegmentAvoids C i j ↔ i = j) :
    Quotient (cutSetoid h4 hseg x C) ≃ Fin (n + 1) where
  toFun q := Quotient.lift (fun a : Survivor C ↦ a.1) (fun {a b} hab ↦ (hr a b).mp hab) q
  invFun i := Quotient.mk _ ⟨i, hs i⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ a => exact Quotient.sound ((hr a.1 a.1).mpr rfl)
  right_inv _ := rfl

private theorem card_quotient_fin {X : Type*} [MetricSpace X] {n : ℕ} (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (hs : ∀ i, SampleSurvives C i)
    (hr : ∀ i j, SegmentAvoids C i j ↔ i = j) :
    Nat.card (Quotient (cutSetoid h4 hseg x C)) = n + 1 := by
  rw [Nat.card_congr (quotientFinEquiv h4 hseg x C hs hr), Nat.card_fin]


private theorem avoids_iff_eq_of_pairwise {X : Type*} [MetricSpace X] {n : ℕ}
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : Fin (n + 1) → X)
    (C : CutFamily (distanceMatrix (n + 1) x)) (hs : ∀ i, SampleSurvives C i)
    (hn : ∀ i j, i ≠ j → ¬ SegmentAvoids C i j) (i j : Fin (n + 1)) :
    SegmentAvoids C i j ↔ i = j := by
  by_cases hij : i = j
  · subst j
    exact iff_of_true ((segmentAvoids_equivalence h4 hseg x C).refl ⟨i, hs i⟩) rfl
  · exact iff_of_false (hn i j hij) hij

private def lineTwo : Fin 2 → ℝ := ![0, 2]
private abbrev DTwo := distanceMatrix 2 lineTwo

private theorem stickLength_two : stickLength DTwo 0 = 2 := by
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [lineTwo, prefixSample, Real.dist_eq]

private def cTwo : StickCut DTwo 0 where
  offset := 1
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_two]; norm_num

private noncomputable def CTwo : CutFamily DTwo :=
  cutFamilyOfOffsets DTwo (fun _ ↦ {1})

private theorem cutPoint_two : cutPoint fourPoint_real exists_isSegment_real lineTwo cTwo = 1 := by
  rw [cutPoint_eq_affine, projection_initial]
  norm_num [lineTwo, cTwo, Real.dist_eq]

private noncomputable def cTwoHalf : StickCut DTwo 0 where
  offset := 1 / 2
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_two]; norm_num

example : cutPoint fourPoint_real exists_isSegment_real lineTwo cTwoHalf = 3 / 2 := by
  rw [cutPoint_eq_affine, projection_initial]
  norm_num [lineTwo, cTwoHalf, Real.dist_eq]

example (c : StickCut DTwo 0) : c.offset ≠ 0 ∧ c.offset ≠ 2 := by
  exact ⟨ne_of_gt c.offset_pos, (c.offset_lt_length.trans_eq stickLength_two).ne⟩

example : ¬ SegmentAvoids CTwo 0 1 := by
  intro h
  have hc := h 0 cTwo (by simp [CTwo, cTwo])
  norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
    rawCutHeight, rootGromovProduct, DTwo, lineTwo, cTwo, distanceMatrix, Real.dist_eq] at hc

example : SegmentAvoids (emptyCutFamily DTwo) 0 1 := segmentAvoids_empty DTwo 0 1

example : Nat.card
    (Quotient (cutSetoid fourPoint_real exists_isSegment_real lineTwo CTwo)) = 2 := by
  have hs : ∀ i, SampleSurvives CTwo i := by
    intro i k c hc
    have ho : c.offset = 1 := by simpa [CTwo] using hc
    fin_cases i <;> norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight,
      rootGromovProduct, DTwo, lineTwo, distanceMatrix, ho, Real.dist_eq]
  apply card_quotient_fin fourPoint_real exists_isSegment_real lineTwo CTwo hs
  apply avoids_iff_eq_of_pairwise fourPoint_real exists_isSegment_real lineTwo CTwo hs
  intro i j hij h
  have hc := h 0 cTwo (by simp [CTwo, cTwo])
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
      rawCutHeight, rootGromovProduct, DTwo, lineTwo, cTwo, distanceMatrix, Real.dist_eq] at hc

example : Nat.card (Quotient
    (cutSetoid fourPoint_real exists_isSegment_real lineTwo (emptyCutFamily DTwo))) = 1 := by
  have ho : Subsingleton (Quotient
      (cutSetoid fourPoint_real exists_isSegment_real lineTwo (emptyCutFamily DTwo))) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    apply Quotient.sound
    exact segmentAvoids_empty DTwo _ _
  let _ : Nonempty (Quotient
      (cutSetoid fourPoint_real exists_isSegment_real lineTwo (emptyCutFamily DTwo))) :=
    ⟨Quotient.mk _ ⟨0, sampleSurvives_empty DTwo 0⟩⟩
  exact Nat.card_unique

private def lineThree : Fin 3 → ℝ := ![0, 2, 1]
private abbrev DThree := distanceMatrix 3 lineThree

private theorem stickLength_three_zero : stickLength DThree 0 = 2 := by
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [lineThree, prefixSample, Real.dist_eq]

private theorem stickLength_three_last : stickLength DThree 1 = 0 := by
  apply le_antisymm ?_ (stickLength_distanceMatrix_nonneg lineThree 1)
  rw [stickLength]
  exact (Finset.inf'_le (f := fun p : Fin 2 × Fin 2 ↦
    (DThree (1 : Fin 2).succ (Fin.castLE (by omega) p.1) +
      DThree (1 : Fin 2).succ (Fin.castLE (by omega) p.2) -
      DThree (Fin.castLE (by omega) p.1) (Fin.castLE (by omega) p.2)) / 2)
    (Finset.mem_univ (0, 1))).trans_eq (by
      norm_num [DThree, lineThree, distanceMatrix, Real.dist_eq])

private def cThree : StickCut DThree 0 where
  offset := 1
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_three_zero]; norm_num

private noncomputable def CThree : CutFamily DThree :=
  cutFamilyOfOffsets DThree (fun k ↦ if k = 0 then {1} else ∅)

private theorem cutPoint_three :
    cutPoint fourPoint_real exists_isSegment_real lineThree cThree = 1 := by
  rw [cutPoint_eq_affine, projection_initial]
  norm_num [lineThree, cThree, Real.dist_eq]

example : IsEmpty (StickCut DThree 1) :=
  isEmpty_stickCut_of_stickLength_nonpos stickLength_three_last.le

example : ¬ SampleSurvives CThree 2 := by
  intro h
  have hc := h 0 cThree (by simp [CThree, cThree])
  norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
    DThree, lineThree, cThree, distanceMatrix, Real.dist_eq] at hc

example : cutPoint fourPoint_real exists_isSegment_real (Fin.init lineThree)
    (restrictStickCut (D := DThree) (i := 0) cThree) =
    cutPoint fourPoint_real exists_isSegment_real lineThree cThree := by
  rw [cutPoint_restrictStickCut, cutPoint_three]

example : spanProjection fourPoint_real exists_isSegment_real (Fin.init lineThree)
    (lineThree (Fin.last 2)) = cutPoint fourPoint_real exists_isSegment_real lineThree cThree := by
  apply (spanProjection_eq_cutPoint_iff fourPoint_real exists_isSegment_real
    lineThree (i := 0) cThree).mpr
  have hd : cutDistanceToSample cThree (Fin.last 2) = 0 := by
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DThree, lineThree, cThree, distanceMatrix, Real.dist_eq]
  rw [hd]
  change 0 = stickLength DThree 1
  exact stickLength_three_last.symm

example : spanProjection fourPoint_real exists_isSegment_real (Fin.init lineThree)
    (lineThree (Fin.last 2)) = cutPoint fourPoint_real exists_isSegment_real lineThree cThree := by
  apply (spanProjection_eq_cutPoint_iff_mem_segment fourPoint_real exists_isSegment_real
    lineThree (i := 0) cThree).mpr
  constructor
  · rw [cutPoint_three, mem_segment_iff]
    norm_num [lineThree, Fin.last, Real.dist_eq]
  · change cutHeight cThree = dist (lineThree 0) (lineThree (Fin.last 2)) - stickLength DThree 1
    rw [stickLength_three_last]
    norm_num [cutHeight, rawCutHeight, DThree, lineThree, cThree, distanceMatrix,
      Fin.last, Real.dist_eq]

example : SegmentAvoids (restrictCutFamily CThree) 0 1 ↔
    SegmentAvoids CThree (0 : Fin 2).castSucc (1 : Fin 2).castSucc :=
  segmentAvoids_restrictCutFamily_iff fourPoint_real exists_isSegment_real lineThree CThree 0 1

private def lineThreeRepeat : Fin 4 → ℝ := ![0, 2, 1, 1]
private abbrev DThreeRepeat := distanceMatrix 4 lineThreeRepeat
private theorem stickLength_repeat_zero : stickLength DThreeRepeat 0 = 2 := by
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [lineThreeRepeat, prefixSample, Real.dist_eq]

private def cThreeRepeat : StickCut DThreeRepeat 0 where
  offset := 1
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_repeat_zero]; norm_num
private noncomputable def CThreeRepeat : CutFamily DThreeRepeat :=
  cutFamilyOfOffsets DThreeRepeat (fun k ↦ if k = 0 then {1} else ∅)

example (j : Fin 4) (hj : j = 2 ∨ j = 3) : ¬ SampleSurvives CThreeRepeat j := by
  intro h
  have hc := h 0 cThreeRepeat (by simp [CThreeRepeat, cThreeRepeat])
  rcases hj with rfl | rfl <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DThreeRepeat, lineThreeRepeat, cThreeRepeat, distanceMatrix, Real.dist_eq] at hc

example : SampleSurvives CThreeRepeat 0 := sampleSurvives_root lineThreeRepeat CThreeRepeat

private def lineReversed : Fin 3 → ℝ := ![0, 1, 2]
private abbrev DReversed := distanceMatrix 3 lineReversed

private theorem stickLength_reversed_zero : stickLength DReversed 0 = 1 := by
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [lineReversed, prefixSample, Real.dist_eq]

example (c : StickCut DReversed 0) : c.offset ≠ 1 := by
  have hc := c.offset_lt_length
  rw [stickLength_reversed_zero] at hc
  exact ne_of_lt hc

private def lineLong : Fin 3 → ℝ := ![0, 2, 4]
private abbrev DLong := distanceMatrix 3 lineLong
private theorem stickLength_long_last : stickLength DLong 1 = 2 := by
  apply le_antisymm
  · rw [stickLength]
    exact (Finset.inf'_le (f := fun p : Fin 2 × Fin 2 ↦
      (DLong (1 : Fin 2).succ (Fin.castLE (by omega) p.1) +
        DLong (1 : Fin 2).succ (Fin.castLE (by omega) p.2) -
        DLong (Fin.castLE (by omega) p.1) (Fin.castLE (by omega) p.2)) / 2)
      (Finset.mem_univ (0, 1))).trans_eq (by
        norm_num [DLong, lineLong, distanceMatrix, Real.dist_eq, Fin.castLE])
  · rw [stickLength]
    apply Finset.le_inf'
    rintro ⟨a, b⟩ hp
    fin_cases a <;> fin_cases b <;>
      norm_num [DLong, lineLong, distanceMatrix, Real.dist_eq, Fin.castLE]

private def cLong : StickCut DLong 1 where
  offset := 1
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_long_last]; norm_num
private noncomputable def CLong : CutFamily DLong :=
  cutFamilyOfOffsets DLong (fun k ↦ if k = 0 then ∅ else {1})

example : cLong ∈ CLong 1 := by simp [CLong, cLong]

example : cutPoint fourPoint_real exists_isSegment_real lineLong cLong = 3 := by
  have hnew := dist_newSample_cutPoint fourPoint_real exists_isSegment_real lineLong cLong
  change dist 4 (cutPoint fourPoint_real exists_isSegment_real lineLong cLong) = 1 at hnew
  have hroot := cutHeight_eq_dist_root fourPoint_real exists_isSegment_real lineLong cLong
  change dist (0 : ℝ) 4 - 1 =
    dist 0 (cutPoint fourPoint_real exists_isSegment_real lineLong cLong) at hroot
  rw [show dist (0 : ℝ) 4 = 4 by norm_num [Real.dist_eq]] at hroot
  rw [Real.dist_eq] at hnew hroot
  rcases abs_cases (4 - cutPoint fourPoint_real exists_isSegment_real lineLong cLong) with
    ⟨hnew', _⟩ | ⟨hnew', _⟩ <;>
    rcases abs_cases (0 - cutPoint fourPoint_real exists_isSegment_real lineLong cLong) with
      ⟨hroot', _⟩ | ⟨hroot', _⟩ <;>
    rw [hnew'] at hnew <;> rw [hroot'] at hroot <;> linarith

example (i : Fin 1) : restrictCutFamily CLong i = ∅ := by
  have hi : i = 0 := by fin_cases i; rfl
  subst i
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨d, hd, rfl⟩ := (mem_restrictCutFamily CLong c).mp hc
  simp [CLong] at hd

example (i j : Fin 2) : SegmentAvoids CLong i.castSucc j.castSucc := by
  rw [← segmentAvoids_restrictCutFamily_iff fourPoint_real exists_isSegment_real lineLong CLong]
  fin_cases i <;> fin_cases j <;> simp [SegmentAvoids, restrictCutFamily, CLong]


example (x : Fin 1 → ℝ) (C : CutFamily (distanceMatrix 1 x)) (j : Fin 1) : SampleSurvives C j := by
  intro i
  exact i.elim0


example : ¬ SegmentAvoids CThree 2 2 := by
  intro h
  have hc := h 0 cThree (by simp [CThree, cThree])
  norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
    rawCutHeight, rootGromovProduct, DThree, lineThree, cThree, distanceMatrix, Real.dist_eq] at hc

private noncomputable def UHalf : Fin 2 → Finset ℝ := fun _ ↦ {1 / 2}

example : ¬ RawFamilyAvoids DThree UHalf 0 1 := by
  intro h
  have hc := h 1 (1 / 2) (by simp [UHalf])
  rw [stickLength_three_last] at hc
  norm_num at hc

example : ¬ RawFamilySurvives DThree UHalf 0 := by
  intro h
  have hc := h 1 (1 / 2) (by simp [UHalf])
  rw [stickLength_three_last] at hc
  norm_num at hc

example (x : Fin 1 → ℝ) : Nat.card (Quotient
    (cutSetoid fourPoint_real exists_isSegment_real x
      (emptyCutFamily (distanceMatrix 1 x)))) = 1 := by
  have hs : Subsingleton (Quotient
      (cutSetoid fourPoint_real exists_isSegment_real x
        (emptyCutFamily (distanceMatrix 1 x)))) := by
    constructor
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (segmentAvoids_empty (distanceMatrix 1 x) _ _)
  let _ := hs
  let _ : Nonempty (Quotient
      (cutSetoid fourPoint_real exists_isSegment_real x (emptyCutFamily (distanceMatrix 1 x)))) :=
    ⟨Quotient.mk _ ⟨0, sampleSurvives_empty (distanceMatrix 1 x) 0⟩⟩
  exact Nat.card_unique

private def UThree : Fin 2 → Finset ℝ := fun k ↦ if k = 0 then {1} else ∅

example : ¬ RawFamilyAvoids DThree UThree 0 1 := by
  intro h
  have hc := h 0 1 (by simp [UThree])
  rw [stickLength_three_zero] at hc
  norm_num [RawAvoidsCut, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
    DThree, lineThree, distanceMatrix, Real.dist_eq] at hc

example : RawFamilySurvives DThree UThree 0 := by
  intro k u hu
  fin_cases k
  · simp [UThree] at hu
    subst u
    change 0 < (1 : ℝ) ∧ 1 < stickLength DThree 0 ∧ rawCutDistanceToSample DThree 0 1 0 ≠ 0
    rw [stickLength_three_zero]
    norm_num [rawCutDistanceToSample, rawCutHeight, rootGromovProduct, DThree, lineThree,
      distanceMatrix, Real.dist_eq]
  · simp [UThree] at hu

example : ¬ RawFamilySurvives DThree UThree 2 := by
  intro h
  have hc := h 0 1 (by simp [UThree])
  rw [stickLength_three_zero] at hc
  norm_num [rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
    DThree, lineThree, distanceMatrix, Real.dist_eq] at hc


/-- A finite star embedded in `ℓ¹`; every vector has at most one nonzero coordinate. -/
private def starSet {m : ℕ} : Set (PiLp 1 fun _ : Fin m ↦ ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∀ i j, p i ≠ 0 → p j ≠ 0 → i = j}

private abbrev Star (m : ℕ) := ↥(starSet (m := m))

private def starArm {m : ℕ} (i : Fin m) (r : ℝ) (hr : 0 ≤ r) : Star m :=
  ⟨WithLp.toLp 1 (Pi.single i r : Fin m → ℝ), by
    refine ⟨fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> simp_all, ?_⟩
    intro j k hj hk
    by_contra hjk
    simp only [Pi.single_apply] at hj hk
    split_ifs at hj <;> split_ifs at hk <;> simp_all⟩

private theorem dist_starArm {m : ℕ} (i j : Fin m) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (starArm i r hr) (starArm j s hs) = if i = j then |r - s| else r + s := by
  classical
  change dist (WithLp.toLp 1 (Pi.single i r : Fin m → ℝ))
    (WithLp.toLp 1 (Pi.single j s : Fin m → ℝ)) = _
  rw [PiLp.dist_eq_of_L1]
  by_cases hij : i = j
  · subst j
    calc
      _ = ∑ x, if x = i then |r - s| else 0 := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Pi.single_apply]
        split_ifs <;> simp [Real.dist_eq]
      _ = _ := by simp
  · calc
      _ = ∑ x, ((if x = i then r else 0) + (if x = j then s else 0)) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp only [Pi.single_apply]
        split_ifs with h₁ h₂ <;> simp_all [Real.dist_eq]
      _ = r + s := by rw [Finset.sum_add_distrib]; simp
      _ = if i = j then |r - s| else r + s := by simp [hij]

private theorem starArm_eq {m : ℕ} [NeZero m] (x : Star m) :
    ∃ i r, ∃ hr : 0 ≤ r, x = starArm i r hr := by
  by_cases hzero : ∀ i, x.val i = 0
  · refine ⟨0, 0, le_rfl, ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    funext i
    simp [starArm, hzero]
  · push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    refine ⟨i, x.val i, x.property.1 i, ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    funext j
    by_cases hji : i = j
    · subst j
      simp [starArm]
    · have hxj : x.val j = 0 := by
        by_contra hj
        exact hji (x.property.2 i j hi hj)
      simp [starArm, hji, hxj]

private theorem fourPoint_star {m : ℕ} [NeZero m] : FourPoint (Star m) := by
  intro x y z w
  rcases starArm_eq x with ⟨i, r, hr, rfl⟩
  rcases starArm_eq y with ⟨j, s, hs, rfl⟩
  rcases starArm_eq z with ⟨k, t, ht, rfl⟩
  rcases starArm_eq w with ⟨l, u, hu, rfl⟩
  have hr0 := hr
  have hs0 := hs
  have ht0 := ht
  have hu0 := hu
  rw [le_max_iff]
  simp only [dist_starArm]
  split_ifs <;> try simp_all
  all_goals
    rcases abs_cases (r - s) with ⟨hrs, hrs0⟩ | ⟨hrs, hrs0⟩ <;>
      rcases abs_cases (t - u) with ⟨htu, htu0⟩ | ⟨htu, htu0⟩
  all_goals
    try rw [hrs]
    try rw [htu]
  all_goals
    first
    | (right; linarith [le_abs_self (r - t), neg_le_abs (r - t),
        le_abs_self (s - u), neg_le_abs (s - u), le_abs_self (r - u),
        neg_le_abs (r - u), le_abs_self (s - t), neg_le_abs (s - t)])
    | (left; linarith [le_abs_self (r - t), neg_le_abs (r - t),
        le_abs_self (s - u), neg_le_abs (s - u), le_abs_self (r - u),
        neg_le_abs (r - u), le_abs_self (s - t), neg_le_abs (s - t)])

private noncomputable def starClamp (t : ℝ) : ℝ := max 0 t

private theorem starClamp_of_mem {t : ℝ} (ht : 0 ≤ t) : starClamp t = t := max_eq_right ht
private theorem starClamp_mem (t : ℝ) : 0 ≤ starClamp t := le_max_left _ _

private theorem starArm_zero {m : ℕ} (i j : Fin m) :
    starArm i 0 (le_refl 0) = starArm j 0 (le_refl 0) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  funext k
  simp [starArm]

private noncomputable def starSamePath {m : ℕ} (i : Fin m) (r s : ℝ)
    (t : ℝ) : Star m :=
  starArm i (starClamp (if r ≤ s then r + t else r - t)) (starClamp_mem _)

private theorem isSegment_star_same {m : ℕ} (i : Fin m) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    IsSegment (starArm i r hr) (starArm i s hs) (starSamePath i r s) := by
  let γ := starSamePath i r s
  change IsSegment (starArm i r hr) (starArm i s hs) γ
  have hd : dist (starArm i r hr) (starArm i s hs) = |r - s| := by
    simpa using dist_starArm i i r s hr hs
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 |r - s|) :
      0 ≤ if r ≤ s then r + t else r - t := by
    split_ifs with hrs
    · linarith [ht.1, hr]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hrs))] at ht
      linarith [ht.2, hs]
  refine ⟨?_, ?_, ?_⟩
  · have hzero : starClamp (if r ≤ s then r + 0 else r - 0) = r := by
      split_ifs <;> simp [starClamp, hr]
    simp only [γ, starSamePath, hzero]
  · rw [hd]
    have hend : starClamp (if r ≤ s then r + |r - s| else r - |r - s|) = s := by
      split_ifs with hrs
      · rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
        have heq : r + -(r - s) = s := by ring
        rw [heq, starClamp_of_mem hs]
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hrs))]
        have heq : r - (r - s) = s := by ring
        rw [heq, starClamp_of_mem hs]
    simp only [γ, starSamePath, hend]
  · intro a ha b hb
    rw [hd] at ha hb
    change dist (starArm i (starClamp (if r ≤ s then r + a else r - a))
      (starClamp_mem _)) (starArm i (starClamp (if r ≤ s then r + b else r - b))
      (starClamp_mem _)) = |a - b|
    rw [dist_starArm]
    simp only [ite_true, starClamp_of_mem (hnonneg a ha), starClamp_of_mem (hnonneg b hb)]
    split_ifs with hrs
    · congr 1
      ring
    · rw [show (r - a) - (r - b) = b - a by ring, abs_sub_comm]

private theorem isSegment_star_cross {m : ℕ} (i j : Fin m) (hij : i ≠ j) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ∃ γ : ℝ → Star m, IsSegment (starArm i r hr) (starArm j s hs) γ := by
  let γ : ℝ → Star m := fun t ↦ if t < r then starArm i (starClamp (r - t))
    (starClamp_mem _) else starArm j (starClamp (t - r)) (starClamp_mem _)
  have hd : dist (starArm i r hr) (starArm j s hs) = r + s := by
    simpa [hij] using dist_starArm i j r s hr hs
  refine ⟨γ, ?_, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst r
      simp only [γ, lt_irrefl, ↓reduceIte, sub_zero, starClamp_of_mem hr]
      exact starArm_zero j i
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      simp [γ, hrpos, starClamp_of_mem hr]
  · rw [hd]
    have hnot : ¬ r + s < r := by linarith [hs]
    simp [γ, hnot, starClamp_of_mem hs]
  · intro a ha b hb
    rw [hd] at ha hb
    by_cases har : a < r <;> by_cases hbr : b < r
    · have ha0 : 0 ≤ r - a := by linarith
      have hb0 : 0 ≤ r - b := by linarith
      simp only [γ, har, hbr, ↓reduceIte]
      rw [dist_starArm]
      simp only [ite_true, starClamp_of_mem ha0, starClamp_of_mem hb0]
      rw [show (r - a) - (r - b) = b - a by ring, abs_sub_comm]
    · have ha0 : 0 ≤ r - a := by linarith
      have hb0 : 0 ≤ b - r := by linarith
      have hab : a ≤ b := by linarith
      simp only [γ, har, hbr, ↓reduceIte]
      rw [dist_starArm]
      simp only [hij, ↓reduceIte, starClamp_of_mem ha0, starClamp_of_mem hb0]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have ha0 : 0 ≤ a - r := by linarith
      have hb0 : 0 ≤ r - b := by linarith
      have hba : b ≤ a := by linarith
      simp only [γ, har, hbr, ↓reduceIte]
      rw [dist_starArm]
      simp only [Ne.symm hij, ↓reduceIte, starClamp_of_mem ha0, starClamp_of_mem hb0]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
    · have ha0 : 0 ≤ a - r := by linarith
      have hb0 : 0 ≤ b - r := by linarith
      simp only [γ, har, hbr, ↓reduceIte]
      rw [dist_starArm]
      simp only [ite_true, starClamp_of_mem ha0, starClamp_of_mem hb0]
      congr 1
      ring

private theorem exists_isSegment_star {m : ℕ} [NeZero m] (x y : Star m) :
    ∃ γ : ℝ → Star m, IsSegment x y γ := by
  rcases starArm_eq x with ⟨i, r, hr, rfl⟩
  rcases starArm_eq y with ⟨j, s, hs, rfl⟩
  by_cases hij : i = j
  · subst j
    exact ⟨starSamePath i r s, isSegment_star_same i r s hr hs⟩
  · exact isSegment_star_cross i j hij r s hr hs

private noncomputable def starLeaves {m : ℕ} [NeZero m] : Fin m → Star m :=
  fun i ↦ starArm i 2 (by norm_num)
private noncomputable abbrev DStarThree := distanceMatrix 3 (starLeaves (m := 3))
private noncomputable abbrev DStarFour := distanceMatrix 4 (starLeaves (m := 4))

private theorem stickLength_star_three_zero : stickLength DStarThree 0 = 4 := by
  rw [stickLength_distanceMatrix fourPoint_star exists_isSegment_star]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [starLeaves, dist_starArm]

private theorem stickLength_star_four_zero : stickLength DStarFour 0 = 4 := by
  rw [stickLength_distanceMatrix fourPoint_star exists_isSegment_star]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [starLeaves, dist_starArm]

private theorem stickLength_star_three_last : stickLength DStarThree 1 = 2 := by
  apply le_antisymm
  · rw [stickLength]
    let f : Fin 2 × Fin 2 → ℝ := fun p ↦
      (DStarThree (1 : Fin 2).succ (Fin.castLE (by omega) p.1) +
        DStarThree (1 : Fin 2).succ (Fin.castLE (by omega) p.2) -
        DStarThree (Fin.castLE (by omega) p.1) (Fin.castLE (by omega) p.2)) / 2
    have hle := Finset.inf'_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := f)
      (Finset.mem_univ (0, 1))
    refine hle.trans_eq ?_
    norm_num [f, DStarThree, starLeaves, distanceMatrix, dist_starArm, Fin.castLE]
  · rw [stickLength]
    apply Finset.le_inf'
    rintro ⟨a, b⟩ hp
    fin_cases a <;> fin_cases b <;>
      norm_num [DStarThree, starLeaves, distanceMatrix, dist_starArm, Fin.castLE]

private def cStarThree : StickCut DStarThree 0 where
  offset := 2
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_star_three_zero]; norm_num

private noncomputable def CStarThree : CutFamily DStarThree :=
  cutFamilyOfOffsets DStarThree (fun k ↦ if k = 0 then {2} else ∅)

example : spanProjection fourPoint_star exists_isSegment_star (Fin.init (starLeaves (m := 3)))
    (starLeaves (m := 3) (Fin.last 2)) = cutPoint fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) cStarThree := by
  apply (spanProjection_eq_cutPoint_iff fourPoint_star exists_isSegment_star _
    (i := 0) cStarThree).mpr
  have hd : cutDistanceToSample cStarThree (Fin.last 2) = 2 := by
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStarThree, cStarThree, distanceMatrix, starLeaves, dist_starArm, Fin.last]
  rw [hd]
  change 2 = stickLength DStarThree 1
  exact stickLength_star_three_last.symm

example : spanProjection fourPoint_star exists_isSegment_star (Fin.init (starLeaves (m := 3)))
    (starLeaves (m := 3) (Fin.last 2)) = cutPoint fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) cStarThree := by
  apply (spanProjection_eq_cutPoint_iff_mem_segment fourPoint_star exists_isSegment_star _
    (i := 0) cStarThree).mpr
  constructor
  · rw [mem_segment_iff, dist_comm (starLeaves (m := 3) 0)
      (cutPoint fourPoint_star exists_isSegment_star (starLeaves (m := 3)) cStarThree),
      ← cutDistanceToSample_distanceMatrix fourPoint_star exists_isSegment_star _ cStarThree,
      ← cutDistanceToSample_distanceMatrix fourPoint_star exists_isSegment_star _ cStarThree]
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStarThree, cStarThree, distanceMatrix, starLeaves, dist_starArm, Fin.last]
  · have hdroot : dist (starLeaves (m := 3) 0) (starLeaves (m := 3) (Fin.last 2)) = 4 := by
      norm_num [starLeaves, dist_starArm]
    rw [hdroot]
    change cutHeight cStarThree = 4 - stickLength DStarThree 1
    rw [stickLength_star_three_last]
    norm_num [cutHeight, rawCutHeight, DStarThree, cStarThree, distanceMatrix, starLeaves,
      dist_starArm]

private theorem starThree_survives : ∀ i, SampleSurvives CStarThree i := by
  intro i k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [CStarThree, hk] at hc
  subst k
  have ho : c.offset = 2 := by simpa [CStarThree] using hc
  fin_cases i <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStarThree, distanceMatrix, starLeaves, dist_starArm, ho]

private theorem starThree_nonrelation (i j : Fin 3) (hij : i ≠ j) :
    ¬ SegmentAvoids CStarThree i j := by
  intro h
  have hc := h 0 cStarThree (by simp [CStarThree, cStarThree])
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
      rawCutHeight, rootGromovProduct, DStarThree, cStarThree, distanceMatrix,
      starLeaves, dist_starArm] at hc

example : Nat.card (Quotient
    (cutSetoid fourPoint_star exists_isSegment_star (starLeaves (m := 3)) CStarThree)) = 3 := by
  exact card_quotient_fin fourPoint_star exists_isSegment_star (starLeaves (m := 3)) CStarThree
    starThree_survives (avoids_iff_eq_of_pairwise fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) CStarThree starThree_survives starThree_nonrelation)

example : SampleSurvives CStarThree 0 := sampleSurvives_root (starLeaves (m := 3)) CStarThree

private theorem restrictStarThree_survives :
    ∀ i, SampleSurvives (restrictCutFamily CStarThree) i := by
  intro i
  rw [sampleSurvives_restrictCutFamily_iff (starLeaves (m := 3)) CStarThree]
  exact starThree_survives i.castSucc

example : Nat.card (Quotient (cutSetoid fourPoint_star exists_isSegment_star
    (Fin.init (starLeaves (m := 3))) (restrictCutFamily CStarThree))) = 2 := by
  apply card_quotient_fin fourPoint_star exists_isSegment_star _ _ restrictStarThree_survives
  apply avoids_iff_eq_of_pairwise fourPoint_star exists_isSegment_star
    _ _ restrictStarThree_survives
  intro i j hij h
  have hc := (segmentAvoids_restrictCutFamily_iff (X := Star 3) fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) CStarThree i j).mp h
  exact starThree_nonrelation i.castSucc j.castSucc (fun he ↦ hij (Fin.castSucc_injective _ he)) hc

private noncomputable def starFourArmZero : Star 4 := starArm 0 0 (le_refl 0)

private noncomputable def starRepeatedCentre : Fin 6 → Star 4 :=
  Fin.snoc (Fin.snoc (starLeaves (m := 4)) starFourArmZero) starFourArmZero

private def cStarFour : StickCut DStarFour 0 where
  offset := 2
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_star_four_zero]; norm_num

private noncomputable def CStarFour : CutFamily DStarFour :=
  cutFamilyOfOffsets DStarFour (fun k ↦ if k = 0 then {2} else ∅)

private theorem starFour_survives : ∀ i, SampleSurvives CStarFour i := by
  intro i k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [CStarFour, hk] at hc
  subst k
  have ho : c.offset = 2 := by simpa [CStarFour] using hc
  fin_cases i <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStarFour, distanceMatrix, starLeaves, dist_starArm, ho]

private theorem starFour_nonrelation (i j : Fin 4) (hij : i ≠ j) :
    ¬ SegmentAvoids CStarFour i j := by
  intro h
  have hc := h 0 cStarFour (by simp [CStarFour, cStarFour])
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
      rawCutHeight, rootGromovProduct, DStarFour, cStarFour, distanceMatrix,
      starLeaves, dist_starArm] at hc

example : Nat.card (Quotient
    (cutSetoid fourPoint_star exists_isSegment_star (starLeaves (m := 4)) CStarFour)) = 4 := by
  exact card_quotient_fin fourPoint_star exists_isSegment_star (starLeaves (m := 4)) CStarFour
    starFour_survives (avoids_iff_eq_of_pairwise fourPoint_star exists_isSegment_star
      (starLeaves (m := 4)) CStarFour starFour_survives starFour_nonrelation)


private noncomputable abbrev DStarRepeated := distanceMatrix 6 starRepeatedCentre

private theorem stickLength_starRepeated_zero : stickLength DStarRepeated 0 = 4 := by
  rw [stickLength_distanceMatrix fourPoint_star exists_isSegment_star]
  rw [span_prefix_initial, infDist_singleton]
  change dist (starLeaves (m := 4) 1) (starLeaves (m := 4) 0) = 4
  norm_num [starLeaves, dist_starArm]

private def cStarRepeated : StickCut DStarRepeated 0 where
  offset := 2
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_starRepeated_zero]; norm_num

private noncomputable def CStarRepeated : CutFamily DStarRepeated :=
  cutFamilyOfOffsets DStarRepeated (fun k ↦ if k = 0 then {2} else ∅)

example (j : Fin 6) (hj : j = 4 ∨ j = 5) : ¬ SampleSurvives CStarRepeated j := by
  intro h
  have hc := h 0 cStarRepeated (by simp [CStarRepeated, cStarRepeated])
  apply hc
  rcases hj with rfl | rfl <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStarRepeated, starRepeatedCentre, starLeaves, starFourArmZero, cStarRepeated,
      distanceMatrix, dist_starArm, Fin.snoc]

example : SampleSurvives CStarRepeated 0 := sampleSurvives_root starRepeatedCentre CStarRepeated

end BGW.Fragmentation.FiniteCuts
