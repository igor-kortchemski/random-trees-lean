/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.LengthMeasure

/-!
Narrow deterministic consumer checks for skeletal length measure.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.ContinuumTrees.RealTree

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
    first
    | (right; linarith)
    | (left; linarith)

private theorem exists_isSegment_real (a b : ℝ) :
    ∃ γ : ℝ → ℝ, IsSegment a b γ := by
  refine ⟨fun t ↦ if a ≤ b then a + t else a - t, ?_, ?_, ?_⟩
  · split_ifs <;> ring
  · simp only [Real.dist_eq]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
      ring
  · intro u hu v hv
    split_ifs <;> simp only [Real.dist_eq] <;> ring_nf
    rw [show -u + v = -(u - v) by ring, abs_neg]


private def tripodSet : Set (PiLp 1 fun _ : Fin 3 ↦ ℝ) :=
   {p | (∀ i, 0 ≤ p i) ∧ (∀ i, p i ≤ 2) ∧ ∀ i j, p i ≠ 0 → p j ≠ 0 → i = j}

private abbrev Tripod := ↥tripodSet

private def tripodArm (i : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) : Tripod :=
  ⟨WithLp.toLp 1 (Pi.single i r : Fin 3 → ℝ), by
    refine ⟨fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> simp_all,
    fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> simp_all, fun j k hj hk ↦ ?_⟩
    by_contra hjk
    simp only [Pi.single_apply] at hj hk
    split_ifs at hj with hji <;> split_ifs at hk with hki <;> simp_all⟩

private theorem tripodArm_apply (i : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) (j : Fin 3) :
    (tripodArm i r hr).val j = if i = j then r else 0 := by
  simp only [tripodArm, Pi.single_apply]
  split_ifs <;> simp_all


private theorem dist_tripodArm (i j : Fin 3) (r s : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2) :
    dist (tripodArm i r hr) (tripodArm j s hs) =
      if i = j then |r - s| else r + s := by
  change dist (WithLp.toLp 1 (Pi.single i r : Fin 3 → ℝ))
    (WithLp.toLp 1 (Pi.single j s : Fin 3 → ℝ)) = _
  rw [PiLp.dist_eq_of_L1]
  simp only [Fin.sum_univ_three, Real.dist_eq]
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp
  · simp only [Pi.single_apply, hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;>
      simp_all [abs_of_nonneg hr.1, abs_of_nonneg hs.1, add_comm]

private theorem tripod_eq_arm (x : Tripod) :
    ∃ i r, ∃ hr : r ∈ Icc (0 : ℝ) 2, x = tripodArm i r hr := by
  by_cases hzero : ∀ i, x.val i = 0
  · refine ⟨0, 0, (by norm_num : (0 : ℝ) ∈ Icc 0 2), ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    funext i
    simpa [tripodArm_apply] using hzero i
  · push Not at hzero
    obtain ⟨i, hi⟩ := hzero
    have hr : 0 ≤ x.val i := x.property.1 i
    refine ⟨i, x.val i, ⟨hr, x.property.2.1 i⟩, ?_⟩
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    funext j
    by_cases hji : i = j
    · subst j
      erw [tripodArm_apply]
      simp
    · have hxj : x.val j = 0 := by
        by_contra hj
        exact hji (x.property.2.2 i j hi hj)
      erw [tripodArm_apply]
      simp [hji, hxj]

private theorem fourPoint_tripod : FourPoint Tripod := by
  intro x y z w
  rcases tripod_eq_arm x with ⟨i, r, hr, rfl⟩
  rcases tripod_eq_arm y with ⟨j, s, hs, rfl⟩
  rcases tripod_eq_arm z with ⟨k, t, ht, rfl⟩
  rcases tripod_eq_arm w with ⟨l, u, hu, rfl⟩
  have hr0 := hr.1
  have hs0 := hs.1
  have ht0 := ht.1
  have hu0 := hu.1
  rw [le_max_iff]
  simp only [dist_tripodArm]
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

private noncomputable def tripodClamp (t : ℝ) : ℝ := max 0 (min 2 t)

private theorem tripodClamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    tripodClamp t = t := by
  rw [tripodClamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem tripodClamp_mem (t : ℝ) : tripodClamp t ∈ Icc (0 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private noncomputable def tripodSamePath (i : Fin 3) (r s t : ℝ) : Tripod :=
  tripodArm i (tripodClamp (if r ≤ s then r + t else r - t))
    (tripodClamp_mem _)

private theorem isSegment_tripod_same (i : Fin 3) (r s : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2) :
    IsSegment (tripodArm i r hr) (tripodArm i s hs) (tripodSamePath i r s) := by
  let γ := tripodSamePath i r s
  change IsSegment (tripodArm i r hr) (tripodArm i s hs) γ
  have hd : dist (tripodArm i r hr) (tripodArm i s hs) = |r - s| := by
    simpa using dist_tripodArm i i r s hr hs
  have hnonneg (t : ℝ) (ht : t ∈ Icc 0 |r - s|) :
      0 ≤ if r ≤ s then r + t else r - t := by
    split_ifs with hrs
    · linarith [ht.1, hr.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hrs))] at ht
      linarith [ht.2, hs.1]
  have hle_two (t : ℝ) (ht : t ∈ Icc 0 |r - s|) :
      (if r ≤ s then r + t else r - t) ≤ 2 := by
    split_ifs with hrs
    · rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at ht
      linarith [ht.2, hs.2]
    · linarith [ht.1, hr.2]
  refine ⟨?_, ?_, ?_⟩
  · have hzero : tripodClamp (if r ≤ s then r + 0 else r - 0) = r := by
      split_ifs <;> simp [tripodClamp, hr.1, hr.2]
    simp only [γ, tripodSamePath, hzero]
  · rw [hd]
    have hend : tripodClamp (if r ≤ s then r + |r - s| else r - |r - s|) = s := by
      split_ifs with hrs
      · rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
        have heq : r + -(r - s) = s := by ring
        rw [heq, tripodClamp_of_mem hs]
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hrs))]
        have heq : r - (r - s) = s := by ring
        rw [heq, tripodClamp_of_mem hs]
    simp only [γ, tripodSamePath, hend]
  · intro a ha b hb
    rw [hd] at ha hb
    rw [show dist (γ a) (γ b) =
      if i = i then
        |tripodClamp (if r ≤ s then r + a else r - a) -
          tripodClamp (if r ≤ s then r + b else r - b)|
      else (tripodClamp (if r ≤ s then r + a else r - a)) +
        (tripodClamp (if r ≤ s then r + b else r - b)) from dist_tripodArm _ _ _ _ _ _]
    simp only [ite_true, tripodClamp_of_mem
      ⟨hnonneg a ha, hle_two a ha⟩, tripodClamp_of_mem ⟨hnonneg b hb, hle_two b hb⟩]
    split_ifs with hrs
    · congr 1
      ring
    · rw [show (r - a) - (r - b) = b - a by ring, abs_sub_comm]

private theorem tripodArm_zero (i j : Fin 3) :
    tripodArm i 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) =
      tripodArm j 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 1
  funext k
  simp [tripodArm_apply]

private theorem isSegment_tripod_cross (i j : Fin 3) (hij : i ≠ j)
    (r s : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2) :
    ∃ γ : ℝ → Tripod, IsSegment (tripodArm i r hr) (tripodArm j s hs) γ := by
  let γ : ℝ → Tripod := fun t ↦ if t < r then
    tripodArm i (tripodClamp (r - t))
      (tripodClamp_mem _) else
    tripodArm j (tripodClamp (t - r))
      (tripodClamp_mem _)
  have hd : dist (tripodArm i r hr) (tripodArm j s hs) = r + s := by
    simpa [hij] using dist_tripodArm i j r s hr hs
  refine ⟨γ, ?_, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst r
      simp only [γ, lt_irrefl, ↓reduceIte, sub_zero, tripodClamp_of_mem hr]
      exact tripodArm_zero j i
    · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      simp [γ, hrpos, tripodClamp_of_mem hr]
  · rw [hd]
    have hnot : ¬r + s < r := by linarith [hs.1]
    simp [γ, hnot, tripodClamp_of_mem hs]
  · intro a ha b hb
    rw [hd] at ha hb
    by_cases har : a < r <;> by_cases hbr : b < r
    · have ha0 : 0 ≤ r - a := by linarith
      have hb0 : 0 ≤ r - b := by linarith
      have ha2 : r - a ≤ 2 := by linarith [hr.2, ha.1]
      have hb2 : r - b ≤ 2 := by linarith [hr.2, hb.1]
      simp only [γ, har, hbr, ↓reduceIte]
      erw [dist_tripodArm]
      simp only [ite_true, tripodClamp_of_mem ⟨ha0, ha2⟩,
        tripodClamp_of_mem ⟨hb0, hb2⟩]
      rw [show (r - a) - (r - b) = b - a by ring, abs_sub_comm]
    · have ha0 : 0 ≤ r - a := by linarith
      have hb0 : 0 ≤ b - r := by linarith
      have hab : a ≤ b := by linarith
      have ha2 : r - a ≤ 2 := by linarith [hr.2, ha.1]
      have hb2 : b - r ≤ 2 := by linarith [hb.2, hs.2]
      simp only [γ, har, hbr, ↓reduceIte]
      erw [dist_tripodArm]
      simp only [hij, ↓reduceIte, tripodClamp_of_mem ⟨ha0, ha2⟩,
        tripodClamp_of_mem ⟨hb0, hb2⟩]
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have ha0 : 0 ≤ a - r := by linarith
      have hb0 : 0 ≤ r - b := by linarith
      have hba : b ≤ a := by linarith
      have ha2 : a - r ≤ 2 := by linarith [ha.2, hs.2]
      have hb2 : r - b ≤ 2 := by linarith [hr.2, hb.1]
      simp only [γ, har, hbr, ↓reduceIte]
      erw [dist_tripodArm]
      simp only [Ne.symm hij, ↓reduceIte, tripodClamp_of_mem ⟨ha0, ha2⟩,
        tripodClamp_of_mem ⟨hb0, hb2⟩]
      rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
    · have ha0 : 0 ≤ a - r := by linarith
      have hb0 : 0 ≤ b - r := by linarith
      have ha2 : a - r ≤ 2 := by linarith [ha.2, hs.2]
      have hb2 : b - r ≤ 2 := by linarith [hb.2, hs.2]
      simp only [γ, har, hbr, ↓reduceIte]
      erw [dist_tripodArm]
      simp only [ite_true, tripodClamp_of_mem ⟨ha0, ha2⟩,
        tripodClamp_of_mem ⟨hb0, hb2⟩]
      congr 1
      ring

private theorem exists_isSegment_tripod (x y : Tripod) :
    ∃ γ : ℝ → Tripod, IsSegment x y γ := by
  rcases tripod_eq_arm x with ⟨i, r, hr, rfl⟩
  rcases tripod_eq_arm y with ⟨j, s, hs, rfl⟩
  by_cases hij : i = j
  · subst j
    exact ⟨tripodSamePath i r s, isSegment_tripod_same i r s hr hs⟩
  · exact isSegment_tripod_cross i j hij r s hr hs


private theorem isLeaf_tripodArm_two (i : Fin 3) :
    IsLeaf (tripodArm i 2 (by norm_num)) := by
  intro a b hab
  rw [mem_segment_iff] at hab
  rcases tripod_eq_arm a with ⟨j, r, hr, rfl⟩
  rcases tripod_eq_arm b with ⟨k, s, hs, rfl⟩
  by_cases hji : j = i
  · subst j
    by_cases hki : k = i
    · subst k
      simp only [dist_tripodArm, ite_true] at hab
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2),
        abs_of_nonneg (sub_nonneg.mpr hs.2)] at hab
      by_cases hrs : r ≤ s
      · rw [abs_of_nonpos (sub_nonpos.mpr hrs)] at hab
        have hs2 : s = 2 := le_antisymm hs.2 (by linarith)
        exact Or.inr (by subst s; rfl)
      · have hsr : s ≤ r := le_of_not_ge hrs
        rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hab
        have hr2 : r = 2 := le_antisymm hr.2 (by linarith)
        exact Or.inl (by subst r; rfl)
    · have hik : i ≠ k := Ne.symm hki
      simp only [dist_tripodArm, hik, ↓reduceIte] at hab
      rw [abs_of_nonpos (sub_nonpos.mpr hr.2)] at hab
      have hr2 : r = 2 := le_antisymm hr.2 (by linarith)
      exact Or.inl (by subst r; rfl)
  · by_cases hki : k = i
    · subst k
      have hij : i ≠ j := Ne.symm hji
      simp only [dist_tripodArm, hji, ↓reduceIte] at hab
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)] at hab
      have hs2 : s = 2 := le_antisymm hs.2 (by linarith)
      exact Or.inr (by subst s; rfl)
    · have hij : i ≠ j := Ne.symm hji
      have hik : i ≠ k := Ne.symm hki
      by_cases hjk : j = k
      · simp only [dist_tripodArm, hki, hik, hjk, ↓reduceIte] at hab
        rcases abs_cases (r - s) with ⟨hrs, hrs0⟩ | ⟨hrs, hrs0⟩ <;>
          rw [hrs] at hab <;> linarith [hr.1, hs.1]
      · simp only [dist_tripodArm, hji, hik, hjk, ↓reduceIte] at hab
        linarith [hr.1, hs.1]


private theorem segment_real {a b : ℝ} (hab : a ≤ b) : segment a b = Icc a b := by
  ext x
  rw [mem_segment_iff]
  simp only [mem_Icc, Real.dist_eq]
  rcases le_total a x with hax | hxa
  · rw [abs_of_nonpos (sub_nonpos.mpr hax), abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total x b with hxb | hbx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxb)]
      constructor
      · exact fun _ ↦ ⟨hax, hxb⟩
      · intro _
        ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hbx)]
      constructor
      · intro h
        constructor <;> linarith
      · intro h
        have hx : x = b := le_antisymm h.2 hbx
        subst x
        ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hxa), abs_of_nonpos (sub_nonpos.mpr hab)]
    rcases le_total x b with hxb | hbx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxb)]
      constructor
      · intro h
        constructor <;> linarith
      · intro h
        have hx : x = a := le_antisymm hxa h.1
        subst x
        ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hbx)]
      constructor
      · intro h
        constructor <;> linarith
      · intro h
        have hx : x = a := le_antisymm hxa h.1
        subst x
        have hb : a = b := le_antisymm hab hbx
        subst b
        ring


private theorem skeleton_real : skeleton ℝ = univ := by
  rw [skeleton_eq_iUnion_openSegment fourPoint_real Rat.denseRange_cast]
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨q, hq, hqx⟩ := exists_rat_btwn (show x - 1 < x by linarith)
  obtain ⟨r, hxr, hr⟩ := exists_rat_btwn (show x < x + 1 by linarith)
  have hqr : (q : ℝ) ≤ r := (hqx.trans hxr).le
  refine mem_iUnion_of_mem (q : ℝ) (mem_iUnion_of_mem ⟨q, rfl⟩ ?_)
  refine mem_iUnion_of_mem (r : ℝ) (mem_iUnion_of_mem ⟨r, rfl⟩ ?_)
  rw [mem_openSegment_iff, segment_real hqr]
  exact ⟨⟨hqx.le, hxr.le⟩, ne_of_gt hqx, ne_of_lt hxr⟩



example : lengthMeasure ℝ (segment 0 1) = 1 := by
  rw [lengthMeasure_segment fourPoint_real (exists_isSegment_real 0 1)]
  norm_num

example : lengthMeasure ℝ (Icc (0 : ℝ) 1) = (volume : Measure ℝ) (Icc 0 1) := by
  rw [Real.volume_Icc, ← segment_real zero_le_one,
    lengthMeasure_segment fourPoint_real (exists_isSegment_real 0 1)]
  norm_num

example : lengthMeasure ℝ (openSegment 0 1) = 1 := by
  rw [lengthMeasure_openSegment fourPoint_real (exists_isSegment_real 0 1)]
  norm_num

example : lengthMeasure ℝ (segment 0 0) = 0 := by
  rw [lengthMeasure_segment fourPoint_real (exists_isSegment_real 0 0)]
  simp

example : lengthMeasure ℝ (openSegment 0 0) = 0 := by
  rw [lengthMeasure_openSegment fourPoint_real (exists_isSegment_real 0 0)]
  simp

section TripodLengthChecks

private noncomputable local instance : MeasurableSpace Tripod := borel Tripod

private local instance : BorelSpace Tripod := ⟨rfl⟩

private noncomputable def tripodCentre : Tripod := tripodArm 0 0 (by norm_num)

private noncomputable def tripodEnd (i : Fin 3) : Tripod := tripodArm i 2 (by norm_num)

example : lengthMeasure Tripod (segment tripodCentre (tripodEnd 0)) = 2 := by
  rw [lengthMeasure_segment fourPoint_tripod (exists_isSegment_tripod _ _)]
  norm_num [tripodCentre, tripodEnd, dist_tripodArm]

example : tripodEnd 0 ∉ skeleton Tripod := by
  rw [mem_skeleton_iff]
  exact not_not_intro (isLeaf_tripodArm_two 0)

example : lengthMeasure Tripod (segment tripodCentre (tripodEnd 0)) =
    μH[1] (segment tripodCentre (tripodEnd 0) ∩ skeleton Tripod) :=
  lengthMeasure_apply (measurableSet_segment _ _)

example : SigmaFinite (lengthMeasure ℝ) :=
  sigmaFinite_lengthMeasure fourPoint_real exists_isSegment_real

example : ¬IsFiniteMeasure (lengthMeasure ℝ) := by
  intro h
  let _ : IsFiniteMeasure (lengthMeasure ℝ) := h
  have htop := measure_lt_top (lengthMeasure ℝ) univ
  rw [lengthMeasure_of_skeleton_eq_univ skeleton_real, hausdorffMeasure_real] at htop
  simp at htop

example : ∃ s : Set Tripod, tripodEnd 0 ∈ s ∧ MeasurableSet s ∧
    lengthMeasure Tripod s < ∞ := by
  let _ : SigmaFinite (lengthMeasure Tripod) :=
    sigmaFinite_lengthMeasure fourPoint_tripod exists_isSegment_tripod
  let n := spanningSetsIndex (lengthMeasure Tripod) (tripodEnd 0)
  exact ⟨spanningSets (lengthMeasure Tripod) n, mem_spanningSetsIndex _ _,
    measurableSet_spanningSets _ _, measure_spanningSets_lt_top _ _⟩

example (x : Fin 0 → Tripod) : lengthMeasure Tripod (span x) = 0 := by
  simp

example : lengthMeasure ℝ (span ![0]) = 0 := by
  rw [lengthMeasure_span fourPoint_real exists_isSegment_real]
  simp

private theorem stickCoordinates_distanceMatrix_zero_real {n : ℕ} (x : Fin (n + 2) → ℝ) :
    stickCoordinates (distanceMatrix (n + 2) x) 0 = dist (x 1) (x 0) := by
  change stickLength (distanceMatrix (n + 2) x) 0 = _
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  have hs : span (prefixSample x 0) = ({x 0} : Set ℝ) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply iUnion_subset
      intro j
      fin_cases i
      fin_cases j
      simp [prefixSample, segment_real le_rfl]
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact sample_mem_span _ 0
  rw [hs, infDist_singleton, Fin.succ_zero_eq_one']

example : lengthMeasure ℝ (span ![0, 1]) = 1 := by
  rw [lengthMeasure_span fourPoint_real exists_isSegment_real, Fin.sum_univ_succ,
    stickCoordinates_distanceMatrix_zero_real]
  norm_num [Real.dist_eq]

example : lengthMeasure ℝ (span ![0, 1, 0]) = 1 := by
  have hrepeat : stickCoordinates (distanceMatrix 3 (![0, 1, 0] : Fin 3 → ℝ))
      (Fin.succ 0) = 0 := by
    change stickLength (distanceMatrix 3 (![0, 1, 0] : Fin 3 → ℝ)) 1 = 0
    apply stickLength_distanceMatrix_eq_zero_of_eq _ _ 0
    rfl
  rw [lengthMeasure_span fourPoint_real exists_isSegment_real, Fin.sum_univ_succ,
    Fin.sum_univ_succ, stickCoordinates_distanceMatrix_zero_real, hrepeat]
  norm_num [Real.dist_eq]

example : lengthMeasure ℝ (span ![0, 2, 1]) = 2 := by
  have hzero : stickCoordinates (distanceMatrix 3 (![0, 2, 1] : Fin 3 → ℝ))
      (Fin.succ 0) = 0 := by
    change stickLength (distanceMatrix 3 (![0, 2, 1] : Fin 3 → ℝ)) 1 = 0
    rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
    apply le_antisymm ?_ infDist_nonneg
    have hmem : (1 : ℝ) ∈ span (prefixSample ![0, 2, 1] 1) := by
      refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
      change (1 : ℝ) ∈ segment (0 : ℝ) 2
      rw [segment_real (by norm_num : (0 : ℝ) ≤ 2)]
      exact ⟨by norm_num, by norm_num⟩
    change infDist (1 : ℝ) (span (prefixSample ![0, 2, 1] 1)) ≤ 0
    rw [infDist_zero_of_mem hmem]
  rw [lengthMeasure_span fourPoint_real exists_isSegment_real, Fin.sum_univ_succ,
    Fin.sum_univ_succ, stickCoordinates_distanceMatrix_zero_real, hzero]
  norm_num [Real.dist_eq]

private theorem stickCoordinates_distanceMatrix_zero_tripod {n : ℕ} (x : Fin (n + 2) → Tripod) :
    stickCoordinates (distanceMatrix (n + 2) x) 0 = dist (x 1) (x 0) := by
  change stickLength (distanceMatrix (n + 2) x) 0 = _
  rw [stickLength_distanceMatrix fourPoint_tripod exists_isSegment_tripod]
  have hs : span (prefixSample x 0) = ({x 0} : Set Tripod) := by
    apply Subset.antisymm
    · intro q hq
      simp only [span, mem_iUnion] at hq
      obtain ⟨i, j, hq⟩ := hq
      fin_cases i
      fin_cases j
      change dist (x 0) q + dist q (x 0) = dist (x 0) (x 0) at hq
      rw [dist_self] at hq
      have h₁ := dist_nonneg (x := x 0) (y := q)
      have h₂ := dist_nonneg (x := q) (y := x 0)
      exact mem_singleton_iff.mpr (dist_eq_zero.mp (by linarith))
    · intro q hq
      rw [mem_singleton_iff.mp hq]
      exact sample_mem_span _ 0
  rw [hs, infDist_singleton, Fin.succ_zero_eq_one']

private noncomputable def tripodSamples : Fin 4 → Tripod :=
  ![tripodCentre, tripodEnd 0, tripodEnd 1, tripodEnd 2]

private theorem stickCoordinates_tripodSamples_one :
    stickCoordinates (distanceMatrix 4 tripodSamples) (Fin.succ 0) = 2 := by
  change stickLength (distanceMatrix 4 tripodSamples) 1 = 2
  rw [stickLength_distanceMatrix fourPoint_tripod exists_isSegment_tripod]
  apply le_antisymm
  · calc
      infDist (tripodSamples 2) (span (prefixSample tripodSamples 1)) ≤
          dist (tripodSamples 2) tripodCentre :=
        infDist_le_dist_of_mem (sample_mem_span _ 0)
      _ = 2 := by norm_num [tripodSamples, tripodCentre, tripodEnd, dist_tripodArm]
  · apply (le_infDist (span_nonempty _)).mpr
    intro q hq
    change 2 ≤ dist (tripodEnd 1) q
    rcases tripod_eq_arm q with ⟨k, r, hr, rfl⟩
    by_cases hk : k = 1
    · subst k
      simp only [span, mem_iUnion] at hq
      obtain ⟨i, j, hq⟩ := hq
      rw [mem_segment_iff] at hq
      have hr0 : r = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp [prefixSample, tripodSamples, tripodCentre, tripodEnd, dist_tripodArm] at hq <;>
        linarith [hr.1]
      subst r
      norm_num [tripodEnd, dist_tripodArm]
    · have hk' : (1 : Fin 3) ≠ k := Ne.symm hk
      rw [tripodEnd, dist_tripodArm]
      simp only [hk', ↓reduceIte]
      linarith [hr.1]

private theorem stickCoordinates_tripodSamples_two :
    stickCoordinates (distanceMatrix 4 tripodSamples) (Fin.succ (Fin.succ 0)) = 2 := by
  change stickLength (distanceMatrix 4 tripodSamples) 2 = 2
  rw [stickLength_distanceMatrix fourPoint_tripod exists_isSegment_tripod]
  apply le_antisymm
  · calc
      infDist (tripodSamples 3) (span (prefixSample tripodSamples 2)) ≤
          dist (tripodSamples 3) tripodCentre :=
        infDist_le_dist_of_mem (sample_mem_span _ 0)
      _ = 2 := by norm_num [tripodSamples, tripodCentre, tripodEnd, dist_tripodArm]
  · apply (le_infDist (span_nonempty _)).mpr
    intro q hq
    change 2 ≤ dist (tripodEnd 2) q
    rcases tripod_eq_arm q with ⟨k, r, hr, rfl⟩
    by_cases hk : k = 2
    · subst k
      simp only [span, mem_iUnion] at hq
      obtain ⟨i, j, hq⟩ := hq
      rw [mem_segment_iff] at hq
      have hr0 : r = 0 := by
        fin_cases i <;> fin_cases j <;>
          simp [prefixSample, tripodSamples, tripodCentre, tripodEnd, dist_tripodArm] at hq <;>
          linarith [hr.1]
      subst r
      norm_num [tripodEnd, dist_tripodArm]
    · have hk' : (2 : Fin 3) ≠ k := Ne.symm hk
      rw [tripodEnd, dist_tripodArm]
      simp only [hk', ↓reduceIte]
      linarith [hr.1]

example : lengthMeasure Tripod (span tripodSamples) = 6 := by
  have hfirst : stickCoordinates (distanceMatrix 4 tripodSamples) 0 = 2 := by
    rw [stickCoordinates_distanceMatrix_zero_tripod]
    norm_num [tripodSamples, tripodCentre, tripodEnd, dist_tripodArm]
  rw [lengthMeasure_span fourPoint_tripod exists_isSegment_tripod, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, hfirst, stickCoordinates_tripodSamples_one,
    stickCoordinates_tripodSamples_two]
  norm_num

end TripodLengthChecks
end BGW.ContinuumTrees.RealTree
