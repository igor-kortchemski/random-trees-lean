/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CutComponents

/-!
Narrow consumer for finite-prefix cut components. The sampled span is a radius-two three-arm
star carrying two successive cuts on its first stick at offsets one and two, a normalized
six-Dirac probability measure, and the concrete Borel structure. The tests evaluate the component
masses, ranked entries, dust and removed mass, verify the fragmentation maps and containments,
and check the empty-family singleton.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Topology Metric
open scoped Classical ENNReal NNReal
namespace BGW.Fragmentation.CutComponentsNarrow
open BGW.ContinuumTrees.RealTree
open BGW.Fragmentation
open BGW.Fragmentation.FiniteCuts
open BGW.MetricMeasure
open BGW.Probability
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
private theorem isSegment_star_same {m : ℕ} (i : Fin m) (r s : ℝ) (hr : 0 ≤ r)
    (hs : 0 ≤ s) :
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
private noncomputable abbrev DStar := distanceMatrix 3 (starLeaves (m := 3))
private theorem stickLength_star_zero : stickLength DStar 0 = 4 := by
  rw [stickLength_distanceMatrix fourPoint_star exists_isSegment_star]
  rw [span_prefix_initial, infDist_singleton]
  norm_num [starLeaves, dist_starArm]
private def cutOne : StickCut DStar 0 where
  offset := 1
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_star_zero]; norm_num
private def cutTwo : StickCut DStar 0 where
  offset := 2
  offset_pos := by norm_num
  offset_lt_length := by rw [stickLength_star_zero]; norm_num
private noncomputable def familyOne : CutFamily DStar :=
  cutFamilyOfOffsets DStar (fun k ↦ if k = 0 then {1} else ∅)
private noncomputable def familyTwo : CutFamily DStar :=
  cutFamilyOfOffsets DStar (fun k ↦ if k = 0 then {1, 2} else ∅)
private theorem cutOne_mem_one : cutOne ∈ familyOne 0 := by simp [familyOne, cutOne]
private theorem cutOne_mem_two : cutOne ∈ familyTwo 0 := by simp [familyTwo, cutOne]
private theorem cutTwo_mem_two : cutTwo ∈ familyTwo 0 := by simp [familyTwo, cutTwo]
private theorem refines_one_two : CutRefines familyOne familyTwo := by
  intro k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [familyOne, hk] at hc
  subst k
  have ho : c.offset = 1 := by simpa [familyOne] using hc
  simp [familyTwo, ho]
example : CutRefines familyOne familyOne := CutRefines.refl familyOne
example : CutRefines familyOne familyTwo :=
  (CutRefines.refl familyOne).trans refines_one_two
private theorem survives_one (i : Fin 3) : SampleSurvives familyOne i := by
  intro k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [familyOne, hk] at hc
  subst k
  have ho : c.offset = 1 := by simpa [familyOne] using hc
  fin_cases i <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStar, distanceMatrix, starLeaves, dist_starArm, ho]
private theorem survives_two (i : Fin 3) : SampleSurvives familyTwo i := by
  intro k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [familyTwo, hk] at hc
  subst k
  have ho : c.offset = 1 ∨ c.offset = 2 := by simpa [familyTwo] using hc
  fin_cases i <;> rcases ho with ho | ho <;>
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      DStar, distanceMatrix, starLeaves, dist_starArm, ho]
private noncomputable local instance : MeasurableSpace (Star 3) := borel (Star 3)
private local instance : BorelSpace (Star 3) := ⟨rfl⟩
private noncomputable abbrev pointA : Star 3 := starArm 0 2 (by norm_num)
private noncomputable abbrev pointB : Star 3 := starArm 1 2 (by norm_num)
private noncomputable abbrev pointC : Star 3 := starArm 2 2 (by norm_num)
private noncomputable abbrev pointP : Star 3 := starArm 1 1 (by norm_num)
private noncomputable abbrev pointQ : Star 3 := starArm 0 0 (by norm_num)
private noncomputable abbrev pointR : Star 3 := starArm 1 (1 / 2) (by norm_num)
private noncomputable def atoms : Fin 6 → Star 3 :=
  ![pointA, pointB, pointC, pointP, pointQ, pointR]
private noncomputable def starMu : Measure (Star 3) :=
  (1 / 6 : ℝ≥0∞) • Measure.sum (fun i : Fin 6 ↦ Measure.dirac (atoms i))
private noncomputable local instance : IsProbabilityMeasure starMu := ⟨by
  simp only [starMu]
  simp
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
private theorem starMu_real (s : Set (Star 3)) (hs : MeasurableSet s) :
    starMu.real s = (1 / 6 : ℝ) * ∑ i : Fin 6, if atoms i ∈ s then 1 else 0 := by
  classical
  simp [starMu, Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hs,
    Set.indicator_apply]
private theorem eq_of_mem_segment_dist_right {a b z w : Star 3}
    (hz : z ∈ segment a b) (hw : w ∈ segment a b)
    (hzdist : dist b z = dist b w) : z = w := by
  obtain ⟨γ, hγ⟩ := exists_isSegment_star a b
  calc
    z = γ (dist a z) := (eq_of_dist_add_dist fourPoint_star hγ (mem_segment_iff.mp hz)).symm
    _ = γ (dist a w) := by
      congr 1
      have hz' := mem_segment_iff.mp hz
      have hw' := mem_segment_iff.mp hw
      rw [dist_comm z b, hzdist, dist_comm b w] at hz'
      linarith
    _ = w := eq_of_dist_add_dist fourPoint_star hγ (mem_segment_iff.mp hw)
private theorem cutPoint_one :
    cutPoint fourPoint_star exists_isSegment_star (starLeaves (m := 3)) cutOne = pointP := by
  apply eq_of_mem_segment_dist_right (a := starLeaves (m := 3) 0)
    (b := starLeaves (m := 3) 1)
  · have h := cutPoint_mem_segment fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) cutOne
    rwa [projection_initial] at h
  · rw [mem_segment_iff]
    norm_num [pointA, pointB, pointP, starLeaves, dist_starArm]
  · rw [show dist (starLeaves (m := 3) 1)
        (cutPoint fourPoint_star exists_isSegment_star (starLeaves (m := 3)) cutOne) = 1 by
      simpa only [cutOne, Fin.succ_zero_eq_one'] using
        dist_newSample_cutPoint fourPoint_star exists_isSegment_star
          (starLeaves (m := 3)) cutOne]
    norm_num [pointP, starLeaves, dist_starArm]
private theorem cutPoint_two :
    cutPoint fourPoint_star exists_isSegment_star (starLeaves (m := 3)) cutTwo = pointQ := by
  apply eq_of_mem_segment_dist_right (a := starLeaves (m := 3) 0)
    (b := starLeaves (m := 3) 1)
  · have h := cutPoint_mem_segment fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) cutTwo
    rwa [projection_initial] at h
  · rw [mem_segment_iff]
    norm_num [pointA, pointB, pointQ, starLeaves, dist_starArm]
  · rw [show dist (starLeaves (m := 3) 1)
        (cutPoint fourPoint_star exists_isSegment_star (starLeaves (m := 3)) cutTwo) = 2 by
      simpa only [cutTwo, Fin.succ_zero_eq_one'] using
        dist_newSample_cutPoint fourPoint_star exists_isSegment_star
          (starLeaves (m := 3)) cutTwo]
    norm_num [pointQ, starLeaves, dist_starArm]
private theorem cutSet_one :
    cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne = {pointP} := by
  ext z
  constructor
  · rintro ⟨k, c, hc, rfl⟩
    have hk : k = 0 := by
      by_contra hk
      simp [familyOne, hk] at hc
    subst k
    have ho : c.offset = 1 := by simpa [familyOne] using hc
    have hc' : c = cutOne := by
      apply StickCut.ext
      exact ho
    subst c
    rw [mem_singleton_iff, cutPoint_one]
  · intro hz
    rw [mem_singleton_iff.mp hz]
    exact ⟨0, cutOne, cutOne_mem_one, cutPoint_one.symm⟩
private theorem cutSet_two :
    cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo =
    {pointP, pointQ} := by
  ext z
  constructor
  · rintro ⟨k, c, hc, rfl⟩
    have hk : k = 0 := by
      by_contra hk
      simp [familyTwo, hk] at hc
    subst k
    have ho : c.offset = 1 ∨ c.offset = 2 := by simpa [familyTwo] using hc
    rcases ho with ho | ho
    · have hc' : c = cutOne := by apply StickCut.ext; exact ho
      subst c
      rw [mem_insert_iff, mem_singleton_iff]
      exact Or.inl cutPoint_one
    · have hc' : c = cutTwo := by apply StickCut.ext; exact ho
      subst c
      rw [mem_insert_iff, mem_singleton_iff]
      exact Or.inr cutPoint_two
  · intro hz
    rcases hz with rfl | hz
    · exact ⟨0, cutOne, cutOne_mem_two, cutPoint_one.symm⟩
    · rw [mem_singleton_iff.mp hz]
      exact ⟨0, cutTwo, cutTwo_mem_two, cutPoint_two.symm⟩
private abbrev hFamilyOne := isComponentFamily_cutComponent fourPoint_star
  exists_isSegment_star (starLeaves (m := 3)) familyOne
private abbrev hFamilyTwo := isComponentFamily_cutComponent fourPoint_star
  exists_isSegment_star (starLeaves (m := 3)) familyTwo
example : MeasurableSet (cutSet fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne) :=
  measurableSet_cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
example : MeasurableSet (cutSpan fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo) :=
  measurableSet_cutSpan fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo
example (i : Survivor familyOne) : MeasurableSet (sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne i) :=
  measurableSet_sampleCutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne i
example (q : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo) :
    MeasurableSet (cutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo q) :=
  measurableSet_cutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo q
private noncomputable abbrev survivorOne (i : Fin 3) : Survivor familyOne := ⟨i, survives_one i⟩
private noncomputable abbrev survivorTwo (i : Fin 3) : Survivor familyTwo := ⟨i, survives_two i⟩
private noncomputable abbrev componentOneAC : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne := Quotient.mk _ (survivorOne 0)
private noncomputable abbrev componentOneB : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne := Quotient.mk _ (survivorOne 1)
private theorem avoids_one_AC : SegmentAvoids familyOne 0 2 := by
  intro k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [familyOne, hk] at hc
  subst k
  have ho : c.offset = 1 := by simpa [familyOne] using hc
  norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
    rawCutHeight, rootGromovProduct, DStar, distanceMatrix, starLeaves, dist_starArm, ho]
private theorem not_avoids_one_of_one_ne {i j : Fin 3} (hi : i = 1) (hj : j ≠ 1) :
    ¬ SegmentAvoids familyOne i j := by
  subst i
  have hj' : j = 0 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl <;> intro h <;> have hc := h 0 cutOne cutOne_mem_one <;>
    norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
      rawCutHeight, rootGromovProduct, DStar, cutOne, distanceMatrix, starLeaves,
      dist_starArm] at hc
private theorem avoids_one_CA : SegmentAvoids familyOne 2 0 := by
  intro k c hc
  have hk : k = 0 := by
    by_contra hk
    simp [familyOne, hk] at hc
  subst k
  have ho : c.offset = 1 := by simpa [familyOne] using hc
  norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
    rawCutHeight, rootGromovProduct, DStar, distanceMatrix, starLeaves, dist_starArm, ho]
private theorem avoids_one_zero_of_ne {i : Fin 3} (hi : i ≠ 1) : SegmentAvoids familyOne i 0 := by
  have hi' : i = 0 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl
  · exact (segmentAvoids_equivalence fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne).refl (survivorOne 0)
  · exact avoids_one_CA
private theorem not_avoids_one_of_ne_one {i j : Fin 3} (hi : i ≠ 1) (hj : j = 1) :
    ¬ SegmentAvoids familyOne i j := by
  subst j
  have hi' : i = 0 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl <;> intro h <;> have hc := h 0 cutOne cutOne_mem_one <;>
    norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
      rawCutHeight, rootGromovProduct, DStar, cutOne, distanceMatrix, starLeaves,
      dist_starArm] at hc
private theorem avoids_two_iff (i j : Fin 3) : SegmentAvoids familyTwo i j ↔ i = j := by
  by_cases hij : i = j
  · subst j
    exact iff_of_true ((segmentAvoids_equivalence fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo).refl (survivorTwo i)) rfl
  · apply iff_of_false ?_ hij
    intro h
    have hc := h 0 cutTwo cutTwo_mem_two
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      norm_num [AvoidsCut, RawAvoidsCut, cutDistanceToSample, rawCutDistanceToSample,
        rawCutHeight, rootGromovProduct, DStar, cutTwo, distanceMatrix, starLeaves,
        dist_starArm] at hc
private theorem mem_component_of_joinedIn {F : Set (Star 3)} {a b : Star 3}
    (h : JoinedIn F a b) : b ∈ connectedComponentIn F a := by
  let p := h.somePath
  have hpre : IsPreconnected (p.extend '' Icc 0 1) :=
    isPreconnected_Icc.image p.extend p.continuous_extend.continuousOn
  have hsub : p.extend '' Icc 0 1 ⊆ F := by
    rintro _ ⟨t, ht, rfl⟩
    rw [p.extend_extends' ⟨t, ht⟩]
    exact h.somePath_mem ⟨t, ht⟩
  exact hpre.subset_connectedComponentIn
    ⟨0, left_mem_Icc.mpr zero_le_one, p.extend_zero⟩ hsub
    ⟨1, right_mem_Icc.mpr zero_le_one, p.extend_one⟩
private theorem mem_sampleComponent_of_segment (C : CutFamily DStar) (i : Survivor C) (z : Star 3)
    (hz : z ∈ span (starLeaves (m := 3)))
    (hc : ∀ w ∈ cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) C,
      w ∉ segment (starLeaves (m := 3) i.1) z) :
    z ∈ sampleCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) C
      i := by
  apply mem_component_of_joinedIn
  obtain ⟨γ, hγ⟩ := exists_isSegment_star (starLeaves (m := 3) i.1) z
  apply JoinedIn.ofLine (f := fun t ↦ γ (dist (starLeaves (m := 3) i.1) z * t))
  · exact hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn (by
      intro t ht
      exact ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩)
  · simpa using hγ.1
  · simpa using hγ.2.1
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : dist (starLeaves (m := 3) i.1) z * t ∈
        Icc 0 (dist (starLeaves (m := 3) i.1) z) :=
      ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩
    have hmem : γ (dist (starLeaves (m := 3) i.1) z * t) ∈
        segment (starLeaves (m := 3) i.1) z := by
      rw [segment_eq_image fourPoint_star hγ]
      exact ⟨_, ht', rfl⟩
    exact ⟨segment_subset_span fourPoint_star exists_isSegment_star _
      (sample_mem_span _ i.1) hz hmem, fun hw ↦ hc _ hw hmem⟩
private theorem not_mem_component_diff {X : Type*} [MetricSpace X] {S T : Set X} {a b z : X}
    (h4 : FourPoint X) (hz : z ∈ segment a b) (hzT : z ∈ T)
    (hb : b ∈ connectedComponentIn (S \ T) a) : False := by
  have hbF := connectedComponentIn_subset (S \ T) a hb
  have haF := connectedComponentIn_nonempty_iff.mp ⟨b, hb⟩
  have hsub : S \ T ⊆ ({z} : Set X)ᶜ := by
    intro p hp hpe
    subst p
    exact hp.2 hzT
  have hb' := connectedComponentIn_mono a hsub hb
  have ha' := connectedComponentIn_nonempty_iff.mp ⟨b, hb'⟩
  have hane : a ≠ z := fun h ↦ haF.2 (h ▸ hzT)
  have hbne : b ≠ z := fun h ↦ hbF.2 (h ▸ hzT)
  let O₁ : Set X := {p | 0 < Metric.gromovProduct z a p}
  let O₂ : Set X := {p | p ≠ z ∧ Metric.gromovProduct z a p = 0}
  have hO₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_gromovProduct z a)
  have hO₂ : IsOpen O₂ := isOpen_gromovProduct_eq_zero h4 z a
  have hcover : connectedComponentIn ({z} : Set X)ᶜ a ⊆ O₁ ∪ O₂ := by
    intro p hp
    by_cases hg : Metric.gromovProduct z a p = 0
    · exact Or.inr ⟨connectedComponentIn_subset _ _ hp, hg⟩
    · exact Or.inl (lt_of_le_of_ne (Metric.gromovProduct_nonneg z a p) (Ne.symm hg))
  have ha : a ∈ connectedComponentIn ({z} : Set X)ᶜ a ∩ O₁ := by
    refine ⟨mem_connectedComponentIn ha', ?_⟩
    change 0 < Metric.gromovProduct z a a
    rw [Metric.gromovProduct_self]
    exact dist_pos.mpr (Ne.symm hane)
  have hb'' : b ∈ connectedComponentIn ({z} : Set X)ᶜ a ∩ O₂ := by
    exact ⟨hb', hbne, mem_segment_iff_gromovProduct_eq_zero.mp hz⟩
  obtain ⟨p, -, hp₁, hp₂⟩ :=
    isPreconnected_connectedComponentIn O₁ O₂ hO₁ hO₂ hcover ⟨a, ha⟩ ⟨b, hb''⟩
  change 0 < Metric.gromovProduct z a p at hp₁
  change p ≠ z ∧ Metric.gromovProduct z a p = 0 at hp₂
  rw [hp₂.2] at hp₁
  exact lt_irrefl _ hp₁
private theorem not_mem_sampleComponent_of_segment (C : CutFamily DStar) (i : Fin 3)
    (z w : Star 3) (hwseg : w ∈
      segment (starLeaves (m := 3) i) z)
    (hw : w ∈ cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) C)
    (hi : SampleSurvives C i) :
    z ∉ sampleCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) C
      ⟨i, hi⟩ := by
  intro hz
  exact not_mem_component_diff fourPoint_star hwseg hw hz
private theorem pointP_not_mem {C : CutFamily DStar}
    (hw : pointP ∈ cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) C)
    (i : Fin 3) (hi : SampleSurvives C i) :
    pointP ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) C ⟨i, hi⟩ := by
  intro h
  exact (connectedComponentIn_subset _ _ h).2 hw
private theorem pointQ_not_mem_two (i : Fin 3) :
    pointQ ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo ⟨i, survives_two i⟩ := by
  intro h
  have hw : pointQ ∈ cutSet fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo := by rw [cutSet_two]; simp
  exact (connectedComponentIn_subset _ _ h).2 hw
private theorem pointQ_mem_one : pointQ ∈ sampleCutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne (survivorOne 0) := by
  apply mem_sampleComponent_of_segment familyOne (survivorOne 0) pointQ
  · exact segment_subset_span fourPoint_star exists_isSegment_star _
      (sample_mem_span _ 0) (sample_mem_span _ 1) (by
        rw [mem_segment_iff]
        norm_num [pointA, pointB, pointQ, starLeaves, dist_starArm])
  · rw [cutSet_one]
    intro w hw
    rw [mem_singleton_iff] at hw
    subst w
    rw [mem_segment_iff]
    norm_num [pointA, pointP, pointQ, starLeaves, dist_starArm]
private theorem pointR_mem_one : pointR ∈ sampleCutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne (survivorOne 0) := by
  apply mem_sampleComponent_of_segment familyOne (survivorOne 0) pointR
  · exact segment_subset_span fourPoint_star exists_isSegment_star _
      (sample_mem_span _ 0) (sample_mem_span _ 1) (by
        rw [mem_segment_iff]
        norm_num [pointA, pointB, pointR, starLeaves, dist_starArm])
  · rw [cutSet_one]
    intro w hw
    rw [mem_singleton_iff] at hw
    subst w
    rw [mem_segment_iff]
    norm_num [pointA, pointP, pointR, starLeaves, dist_starArm]
private theorem pointQ_not_mem_one_B : pointQ ∉ sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne (survivorOne 1) := by
  apply not_mem_sampleComponent_of_segment familyOne 1 pointQ pointP
  · simp only [mem_segment_iff]
    norm_num [pointB, pointP, pointQ, starLeaves, dist_starArm]
  · rw [cutSet_one]
    simp
private theorem pointR_not_mem_one_B : pointR ∉ sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne (survivorOne 1) := by
  apply not_mem_sampleComponent_of_segment familyOne 1 pointR pointP
  · simp only [mem_segment_iff]
    norm_num [pointB, pointP, pointR, starLeaves, dist_starArm]
  · rw [cutSet_one]
    simp
private theorem atoms_injective : Function.Injective atoms := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  all_goals have hd := congrArg (fun z : Star 3 ↦ dist pointA z) hij
  all_goals norm_num [atoms, pointA, pointB, pointC, pointP, pointQ, pointR,
    dist_starArm] at hd
  all_goals have hd := congrArg (fun z : Star 3 ↦ dist pointB z) hij
  all_goals norm_num [atoms, pointA, pointB, pointC, dist_starArm] at hd
private theorem pointR_mem_span_two : pointR ∈ cutSpan fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo := by
  have hR_one : pointR ∈ cutSpan fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne := connectedComponentIn_subset _ _ pointR_mem_one
  refine ⟨hR_one.1, ?_⟩
  have hP : pointR ≠ pointP := by
    change atoms 5 ≠ atoms 3
    norm_num [atoms_injective.eq_iff]
  have hQ : pointR ≠ pointQ := by
    change atoms 5 ≠ atoms 4
    norm_num [atoms_injective.eq_iff]
  rw [cutSet_two]
  simp [hP, hQ]
private theorem pointR_not_mem_two (i : Fin 3) : pointR ∉ sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyTwo ⟨i, survives_two i⟩ := by
  apply not_mem_sampleComponent_of_segment familyTwo i pointR
    (if i = 1 then pointP else pointQ)
  · fin_cases i
    · rw [mem_segment_iff]
      norm_num [pointA, pointQ, pointR, starLeaves, dist_starArm]
    · rw [mem_segment_iff]
      norm_num [pointB, pointP, pointR, starLeaves, dist_starArm]
    · rw [mem_segment_iff]
      norm_num [pointC, pointQ, pointR, starLeaves, dist_starArm]
  · rw [cutSet_two]
    fin_cases i <;> simp
private theorem mass_one_AC :
    (componentMass starMu (sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne) (survivorOne 0) : ℝ) = 4 / 6 := by
  have hA : pointA ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) := by
    simp only [pointA]
    exact x_mem_sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0)
  have hB : pointB ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) := by
    simp only [pointB]
    intro h
    exact not_avoids_one_of_ne_one (i := 0) (j := 1) (by decide) rfl
      ((mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
        (starLeaves (m := 3)) familyOne (survivorOne 0) (survivorOne 1)).mp h)
  have hC : pointC ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) := by
    simp only [pointC]
    exact (mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) (survivorOne 2)).mpr avoids_one_AC
  have hP : pointP ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) := by
    apply pointP_not_mem _ 0 (survives_one 0)
    rw [cutSet_one]
    simp
  rw [componentMass_coe, starMu_real _ (measurableSet_sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne (survivorOne 0))]
  rw [Fin.sum_univ_six]
  norm_num [atoms, hA, hB, hC, hP, pointQ_mem_one, pointR_mem_one]
private theorem mass_one_B :
    (componentMass starMu (sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne) (survivorOne 1) : ℝ) = 1 / 6 := by
  have hA : pointA ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 1) := by
    simp only [pointA]
    intro h
    exact not_avoids_one_of_one_ne (i := 1) (j := 0) rfl (by decide)
      ((mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
        (starLeaves (m := 3)) familyOne (survivorOne 1) (survivorOne 0)).mp h)
  have hB : pointB ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 1) := by
    simp only [pointB]
    exact x_mem_sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 1)
  have hC : pointC ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 1) := by
    simp only [pointC]
    intro h
    exact not_avoids_one_of_one_ne (i := 1) (j := 2) rfl (by decide)
      ((mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
        (starLeaves (m := 3)) familyOne (survivorOne 1) (survivorOne 2)).mp h)
  have hP : pointP ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 1) := by
    apply pointP_not_mem _ 1 (survives_one 1)
    rw [cutSet_one]
    simp
  rw [componentMass_coe, starMu_real _ (measurableSet_sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne (survivorOne 1))]
  rw [Fin.sum_univ_six]
  norm_num [atoms, hA, hB, hC, hP, pointQ_not_mem_one_B, pointR_not_mem_one_B]
private theorem mass_two (i : Fin 3) :
    (componentMass starMu (sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo) (survivorTwo i) : ℝ) = 1 / 6 := by
  have hA (j : Fin 3) : pointA ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) ↔ j = 0 := by
    change starLeaves (m := 3) 0 ∈ _ ↔ _
    rw [mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) (survivorTwo 0)]
    exact avoids_two_iff j 0
  have hB (j : Fin 3) : pointB ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) ↔ j = 1 := by
    change starLeaves (m := 3) 1 ∈ _ ↔ _
    rw [mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) (survivorTwo 1)]
    exact avoids_two_iff j 1
  have hC (j : Fin 3) : pointC ∈ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) ↔ j = 2 := by
    change starLeaves (m := 3) 2 ∈ _ ↔ _
    rw [mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) (survivorTwo 2)]
    exact avoids_two_iff j 2
  have hP (j : Fin 3) : pointP ∉ sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo (survivorTwo j) := by
    apply pointP_not_mem _ j (survives_two j)
    rw [cutSet_two]
    simp
  have hR : pointR ∈ cutSpan fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo ∧ pointR ∉ sampleCutComponent fourPoint_star
        exists_isSegment_star (starLeaves (m := 3)) familyTwo (survivorTwo i) :=
    ⟨pointR_mem_span_two, pointR_not_mem_two i⟩
  rw [componentMass_coe, starMu_real _ (measurableSet_sampleCutComponent fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyTwo (survivorTwo i)), Fin.sum_univ_six]
  fin_cases i <;>
    norm_num [atoms, hA, hB, hC, hP, pointQ_not_mem_two, pointR_not_mem_two, hR]

private theorem removed_one : removedMass starMu
    (cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne) = 1 / 6 := by
  rw [removedMass, cutSet_one, show ({pointP} : Set (Star 3)) = {atoms 3} by rfl,
    starMu_real _ (measurableSet_singleton _)]
  rw [Fin.sum_univ_six]
  norm_num [Set.mem_singleton_iff, atoms_injective.eq_iff]
private theorem removed_two : removedMass starMu
    (cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo) =
      2 / 6 := by
  rw [removedMass, cutSet_two, show ({pointP, pointQ} : Set (Star 3)) = {atoms 3, atoms 4} by rfl,
    starMu_real _ ((measurableSet_singleton _).insert _)]
  rw [Fin.sum_univ_six]
  norm_num [Set.mem_insert_iff, Set.mem_singleton_iff, atoms_injective.eq_iff]
example : Finite (CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo) := inferInstance
example : pointC ∈ sampleCutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne (survivorOne 0) := by
  simp only [pointC]
  exact (mem_sampleCutComponent_iff fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne (survivorOne 0) (survivorOne 2)).mpr avoids_one_AC
example : cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
    (Quotient.mk _ (survivorOne 0)) = sampleCutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne (survivorOne 0) := cutComponent_mk _ _ _ _ _
example : (cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
    componentOneAC).Nonempty := cutComponent_nonempty _ _ _ _ _
example : cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
      componentOneAC = cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
        familyOne componentOneB ∨
    Disjoint (cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
      componentOneAC) (cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
        familyOne componentOneB) := cutComponent_eq_or_disjoint _ _ _ _ _ _
example : refineCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two (Quotient.mk _ (survivorTwo 0)) = componentOneAC := by
  rw [refineCutComponent_mk]
  rfl
example : refineCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two (Quotient.mk _ (survivorTwo 2)) = componentOneAC := by
  rw [refineCutComponent_mk]
  apply Quotient.sound
  exact avoids_one_zero_of_ne (by decide : (2 : Fin 3) ≠ 1)
example : refineCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two (Quotient.mk _ (survivorTwo 1)) = componentOneB := by
  rw [refineCutComponent_mk]
  rfl
example : sampleCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo
      (survivorTwo 0) ⊆ sampleCutComponent fourPoint_star exists_isSegment_star
        (starLeaves (m := 3)) familyOne (refineSurvivor refines_one_two (survivorTwo 0)) :=
  sampleCutComponent_refines_subset fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two (survivorTwo 0)
example (q : CutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo) :
    cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo q ⊆
      cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne
        (refineCutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
          refines_one_two q) :=
  cutComponent_refines_subset fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two q
example : cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne ⊆
    cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo :=
  cutSet_mono_of_cutRefines fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two
example : cutSpan fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyTwo ⊆
    cutSpan fourPoint_star exists_isSegment_star (starLeaves (m := 3)) familyOne :=
  cutSpan_anti_of_cutRefines fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    refines_one_two
example (i : Fin 3) : SampleSurvives (emptyCutFamily DStar) i :=
  sampleSurvives_empty DStar i
example : Nat.card (CutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    (emptyCutFamily DStar)) = 1 := by
  let _ := subsingleton_cutComponent_empty fourPoint_star exists_isSegment_star
    (starLeaves (m := 3))
  let _ : Nonempty (CutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
      (emptyCutFamily DStar)) :=
    ⟨Quotient.mk _ ⟨0, sampleSurvives_empty DStar 0⟩⟩
  exact Nat.card_unique
private theorem exceedance_comp_equiv {α β : Type*} (e : α ≃ β) (m : α → ℝ≥0)
    (r : ℝ≥0) : exceedance (m ∘ e.symm) r = exceedance m r := by
  let S : Set α := {i | r < m i}
  change {j | r < m (e.symm j)}.encard = S.encard
  rw [show {j | r < m (e.symm j)} = e '' S by ext j; simp [S]]
  exact e.injective.encard_image S

private theorem rank_comp_equiv {α β : Type*} (e : α ≃ β) (m : α → ℝ≥0) (k : ℕ) :
    rankedMasses (m ∘ e.symm) k = rankedMasses m k := by
  unfold rankedMasses
  simp_rw [exceedance_comp_equiv e]

private theorem avoids_one_zero_right {i : Fin 3} (hi : i ≠ 1) :
    SegmentAvoids familyOne 0 i := by
  have hi' : i = 0 ∨ i = 2 := by omega
  rcases hi' with rfl | rfl
  · exact (segmentAvoids_equivalence fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne).refl (survivorOne 0)
  · exact avoids_one_AC

private noncomputable def componentEquivOne : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne ≃ Fin 2 where
  toFun := Quotient.lift (fun i : Survivor familyOne ↦ if i.1 = 1 then 0 else 1) (by
    intro a b hab
    change SegmentAvoids familyOne a.1 b.1 at hab
    by_cases ha : a.1 = 1 <;> by_cases hb : b.1 = 1
    · simp [ha, hb]
    · exact (not_avoids_one_of_one_ne ha hb hab).elim
    · exact (not_avoids_one_of_ne_one ha hb hab).elim
    · simp [ha, hb])
  invFun i := Quotient.mk _ (survivorOne (if i = 0 then 1 else 0))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ i =>
      apply Quotient.sound
      change SegmentAvoids familyOne
        (if (if i.1 = 1 then 0 else 1) = 0 then 1 else 0) i.1
      by_cases hi : i.1 = 1
      · have h : i = survivorOne 1 := Subtype.ext hi
        subst i
        exact (segmentAvoids_equivalence fourPoint_star exists_isSegment_star
          (starLeaves (m := 3)) familyOne).refl (survivorOne 1)
      · simp only [hi, ↓reduceIte]
        exact avoids_one_zero_right hi
  right_inv i := by fin_cases i <;> rfl

private noncomputable def componentEquivTwo : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo ≃ Fin 3 where
  toFun := Quotient.lift (fun i : Survivor familyTwo ↦ i.1) (fun {_ _} h ↦
    (avoids_two_iff _ _).mp h)
  invFun i := Quotient.mk _ (survivorTwo i)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ i => exact Quotient.sound ((segmentAvoids_equivalence fourPoint_star
      exists_isSegment_star (starLeaves (m := 3)) familyTwo).refl i)
  right_inv _ := rfl

private noncomputable def massOneFin : Fin 2 → ℝ≥0 := ![1 / 6, 4 / 6]
private noncomputable def massTwoFin : Fin 3 → ℝ≥0 := ![1 / 6, 1 / 6, 1 / 6]

private theorem sort_one : Tuple.sort massOneFin = Equiv.refl _ := by
  apply (Tuple.sort_eq_refl_iff_monotone).mpr
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [massOneFin]
  rw [show (6 : ℝ≥0) * (4 / 6) = 4 by field_simp]
  norm_num

private theorem massTwoFin_apply (i : Fin 3) : massTwoFin i = 1 / 6 := by
  fin_cases i <;> rfl
private theorem sort_two : Tuple.sort massTwoFin = Equiv.refl _ := by
  apply (Tuple.sort_eq_refl_iff_monotone).mpr
  intro i j _
  fin_cases i <;> fin_cases j <;> rfl

private theorem mass_one_quotient (q : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne) :
    (componentMass starMu (cutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne) q : ℝ) = (massOneFin (componentEquivOne q) : ℝ) := by
  induction q using Quotient.inductionOn with
  | _ i =>
    rw [componentMass_coe, cutComponent_mk]
    rw [show componentEquivOne (Quotient.mk _ i) = (if i.1 = 1 then 0 else 1) from rfl]
    by_cases hi : i.1 = 1
    · have h : i = survivorOne 1 := Subtype.ext hi
      subst i
      simpa [massOneFin, hi] using mass_one_B
    · have heq := connectedComponentIn_eq ((mem_sampleCutComponent_iff fourPoint_star
        exists_isSegment_star (starLeaves (m := 3)) familyOne i (survivorOne 0)).mpr
        (avoids_one_zero_of_ne hi))
      simp only [hi, ↓reduceIte, massOneFin]
      change starMu.real (connectedComponentIn (cutSpan fourPoint_star exists_isSegment_star
        (starLeaves (m := 3)) familyOne) (starLeaves (m := 3) i.1)) = 4 / 6
      rw [heq]
      exact mass_one_AC

private theorem mass_two_quotient (q : CutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo) :
    (componentMass starMu (cutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo) q : ℝ) = (massTwoFin (componentEquivTwo q) : ℝ) := by
  induction q using Quotient.inductionOn with
  | _ i =>
    rw [componentMass_coe, cutComponent_mk]
    rw [show componentEquivTwo (Quotient.mk _ i) = i.1 from rfl]
    rw [massTwoFin_apply]; exact mass_two i.1

private theorem rank_one (k : ℕ) : (rankedCutComponentMasses fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne starMu hFamilyOne).1 k =
      (rankedMasses massOneFin k : ℝ) := by
  rw [rankedCutComponentMasses_apply]
  have hm : componentMass starMu (cutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne) = massOneFin ∘ componentEquivOne := by
    funext q
    apply NNReal.coe_injective
    exact mass_one_quotient q
  rw [hm]
  simpa using congrArg ((↑) : ℝ≥0 → ℝ)
    (rank_comp_equiv componentEquivOne.symm massOneFin k)

private theorem rank_two (k : ℕ) : (rankedCutComponentMasses fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo starMu hFamilyTwo).1 k =
      (rankedMasses massTwoFin k : ℝ) := by
  rw [rankedCutComponentMasses_apply]
  have hm : componentMass starMu (cutComponent fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo) = massTwoFin ∘ componentEquivTwo := by
    funext q
    apply NNReal.coe_injective
    exact mass_two_quotient q
  rw [hm]
  simpa using congrArg ((↑) : ℝ≥0 → ℝ)
    (rank_comp_equiv componentEquivTwo.symm massTwoFin k)

private theorem total_one : MassPartition.totalMass (rankedCutComponentMasses fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyOne starMu hFamilyOne) = 5 / 6 := by
  rw [rankedCutComponentMasses, totalMass_rankedComponentMasses]
  calc
    _ = ∑' q, ((massOneFin (componentEquivOne q) : ℝ≥0) : ℝ) :=
      tsum_congr mass_one_quotient
    _ = ∑' j : Fin 2, (massOneFin j : ℝ) :=
      componentEquivOne.tsum_eq (fun j ↦ (massOneFin j : ℝ))
    _ = 5 / 6 := by norm_num [tsum_fintype, massOneFin]

private theorem total_two : MassPartition.totalMass (rankedCutComponentMasses fourPoint_star
    exists_isSegment_star (starLeaves (m := 3)) familyTwo starMu hFamilyTwo) = 3 / 6 := by
  rw [rankedCutComponentMasses, totalMass_rankedComponentMasses]
  calc
    _ = ∑' q, ((massTwoFin (componentEquivTwo q) : ℝ≥0) : ℝ) :=
      tsum_congr mass_two_quotient
    _ = ∑' j : Fin 3, (massTwoFin j : ℝ) :=
      componentEquivTwo.tsum_eq (fun j ↦ (massTwoFin j : ℝ))
    _ = 3 / 6 := by norm_num [tsum_fintype, massTwoFin_apply]

private theorem dust_one : dustMass starMu (cutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne) hFamilyOne = 0 := by
  have h := sum_rankedCutComponents_add_dust_add_removed fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyOne starMu hFamilyOne
  rw [total_one, removed_one] at h
  linarith

private theorem dust_two : dustMass starMu (cutComponent fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo) hFamilyTwo = 1 / 6 := by
  have h := sum_rankedCutComponents_add_dust_add_removed fourPoint_star exists_isSegment_star
    (starLeaves (m := 3)) familyTwo starMu hFamilyTwo
  rw [total_two, removed_two] at h
  linarith

example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyOne starMu hFamilyOne).1 0 = 4 / 6 := by
  rw [rank_one, rankedMasses_fin, sort_one]; norm_num [massOneFin]
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyOne starMu hFamilyOne).1 1 = 1 / 6 := by
  rw [rank_one, rankedMasses_fin, sort_one]; norm_num [massOneFin]
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyOne starMu hFamilyOne).1 2 = 0 := by
  rw [rank_one, rankedMasses_fin]; norm_num
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyTwo starMu hFamilyTwo).1 0 = 1 / 6 := by
  rw [rank_two, rankedMasses_fin, sort_two]; norm_num [massTwoFin]
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyTwo starMu hFamilyTwo).1 1 = 1 / 6 := by
  rw [rank_two, rankedMasses_fin, sort_two]; norm_num [massTwoFin]
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyTwo starMu hFamilyTwo).1 2 = 1 / 6 := by
  rw [rank_two, rankedMasses_fin, sort_two]; norm_num [massTwoFin]
example : (rankedCutComponentMasses fourPoint_star exists_isSegment_star (starLeaves (m := 3))
    familyTwo starMu hFamilyTwo).1 3 = 0 := by
  rw [rank_two, rankedMasses_fin]; norm_num
example : MassPartition.totalMass (rankedCutComponentMasses fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyOne starMu hFamilyOne) +
    dustMass starMu (cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
      familyOne) hFamilyOne +
    removedMass starMu (cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3))
      familyOne) = 1 := by
  rw [total_one, dust_one, removed_one]
  norm_num
example : MassPartition.totalMass (rankedCutComponentMasses fourPoint_star exists_isSegment_star
      (starLeaves (m := 3)) familyTwo starMu hFamilyTwo) +
    dustMass starMu (cutComponent fourPoint_star exists_isSegment_star (starLeaves (m := 3))
      familyTwo) hFamilyTwo +
    removedMass starMu (cutSet fourPoint_star exists_isSegment_star (starLeaves (m := 3))
      familyTwo) = 1 := by
  rw [total_two, dust_two, removed_two]
  norm_num
end BGW.Fragmentation.CutComponentsNarrow
