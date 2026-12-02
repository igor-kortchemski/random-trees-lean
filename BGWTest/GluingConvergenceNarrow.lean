/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.Gluing

/-!
# Marked gluing convergence through the narrow public import

The examples use a compact interval, tripods with a shortened third arm, and two distinct
limit trees on a two-point space.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology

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
    split_ifs with h
    · change |a + u - (a + v)| = |u - v|
      congr 1
      ring
    · change |a - u - (a - v)| = |u - v|
      rw [show a - u - (a - v) = -(u - v) by ring, abs_neg]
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
private noncomputable def tripodSamePath (i : Fin 3) (r s : ℝ) (t : ℝ) : Tripod :=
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
private abbrev UnitInterval01 := Set.Icc (0 : ℝ) 1
private theorem fourPoint_unit : FourPoint UnitInterval01 := by
  intro x y z w
  exact fourPoint_real x y z w
private theorem exists_isSegment_unit (a b : UnitInterval01) :
    ∃ γ : ℝ → UnitInterval01, IsSegment a b γ := by
  let γ : ℝ → UnitInterval01 := fun t ↦
    if (a : ℝ) ≤ b then
      ⟨max 0 (min 1 ((a : ℝ) + t)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    else
      ⟨max 0 (min 1 ((a : ℝ) - t)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  refine ⟨γ, ?_, ?_, ?_⟩
  · by_cases h : (a : ℝ) ≤ b <;> simp [γ, h, a.2.1, a.2.2]
  · by_cases h : (a : ℝ) ≤ b
    · have hd : dist a b = (b : ℝ) - a := by
        change |(a : ℝ) - b| = (b : ℝ) - a
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      simp [γ, h, hd, b.2.1, b.2.2]
    · have hba : (b : ℝ) ≤ a := le_of_not_ge h
      have hd : dist a b = (a : ℝ) - b := by
        change |(a : ℝ) - b| = (a : ℝ) - b
        rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      simp [γ, h, hd, b.2.1, b.2.2]
  · intro u hu v hv
    by_cases h : (a : ℝ) ≤ b
    · have hd : dist a b = (b : ℝ) - a := by
        change |(a : ℝ) - b| = (b : ℝ) - a
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      rw [hd] at hu hv
      have hu0 : 0 ≤ (a : ℝ) + u := by linarith [a.2.1, hu.1]
      have hv0 : 0 ≤ (a : ℝ) + v := by linarith [a.2.1, hv.1]
      have hu1 : (a : ℝ) + u ≤ 1 := by linarith [b.2.2, hu.2]
      have hv1 : (a : ℝ) + v ≤ 1 := by linarith [b.2.2, hv.2]
      simp only [γ, h, ↓reduceIte, max_eq_right hu0, max_eq_right hv0,
        min_eq_right hu1, min_eq_right hv1]
      change |(a : ℝ) + u - ((a : ℝ) + v)| = |u - v|
      congr 1
      ring
    · have hba : (b : ℝ) ≤ a := le_of_not_ge h
      have hd : dist a b = (a : ℝ) - b := by
        change |(a : ℝ) - b| = (a : ℝ) - b
        rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      rw [hd] at hu hv
      have hu0 : 0 ≤ (a : ℝ) - u := by linarith [b.2.1, hu.2]
      have hv0 : 0 ≤ (a : ℝ) - v := by linarith [b.2.1, hv.2]
      have hu1 : (a : ℝ) - u ≤ 1 := by linarith [a.2.2, hu.1]
      have hv1 : (a : ℝ) - v ≤ 1 := by linarith [a.2.2, hv.1]
      simp only [γ, h, ↓reduceIte, max_eq_right hu0, max_eq_right hv0,
        min_eq_right hu1, min_eq_right hv1]
      change |(a : ℝ) - u - ((a : ℝ) - v)| = |u - v|
      rw [show (a : ℝ) - u - ((a : ℝ) - v) = -(u - v) by ring, abs_neg]
private theorem isCompact_tripodSet : IsCompact tripodSet := by
  let arm : Fin 3 → Set.Icc (0 : ℝ) 2 → (PiLp 1 fun _ : Fin 3 ↦ ℝ) :=
    fun i r ↦ (tripodArm i r r.2).1
  have heq : tripodSet = ⋃ i, Set.range (arm i) := by
    ext z; constructor
    · intro hz
      obtain ⟨i, r, hr, heq⟩ := tripod_eq_arm ⟨z, hz⟩
      have heq' : z = (tripodArm i r hr).1 :=
        congrArg (fun z : Tripod ↦ z.1) heq
      rw [heq']
      exact Set.mem_iUnion.2 ⟨i, ⟨⟨r, hr⟩, rfl⟩⟩
    · intro hz
      obtain ⟨i, r, rfl⟩ := Set.mem_iUnion.1 hz
      exact (tripodArm i r.1 r.2).2
  rw [heq]; apply isCompact_iUnion; intro i
  apply isCompact_range
  change Continuous (fun r : Set.Icc (0 : ℝ) 2 ↦
    WithLp.toLp 1 (Pi.single i (r : ℝ) : Fin 3 → ℝ))
  apply (PiLp.continuous_toLp 1 (fun _ : Fin 3 ↦ ℝ)).comp
  apply continuous_pi; intro j
  by_cases hij : i = j
  · subst j; simpa using
      (continuous_subtype_val : Continuous fun r : Set.Icc (0 : ℝ) 2 ↦ (r : ℝ))
  · simpa [Pi.single_apply, hij] using
      (continuous_const : Continuous fun _ : Set.Icc (0 : ℝ) 2 ↦ (0 : ℝ))

private instance : CompactSpace Tripod := isCompact_iff_compactSpace.mp isCompact_tripodSet

private noncomputable def identityCoupling (E : Type) [MetricSpace E] : GHPCoupling E E :=
  ⟨E, inferInstance, id, id, Isometry.of_dist_eq (fun _ _ ↦ rfl),
    Isometry.of_dist_eq (fun _ _ ↦ rfl)⟩

private theorem identityHausdorff (E : Type) [MetricSpace E] :
    hausdorffDist (range (identityCoupling E).left) (range (identityCoupling E).right) = 0 :=
  hausdorffDist_self_zero

private theorem identityCost (E : Type) [MetricSpace E] [CompactSpace E]
    (k : ℕ) (x : ℕ → E) : markedCouplingCost k (identityCoupling E) x x = 0 := by
  refine le_antisymm ((markedCouplingCost_le_iff k _ x x).mpr ?_)
    (markedCouplingCost_nonneg k _ x x)
  refine ⟨(identityHausdorff E).le, fun i ↦ ?_⟩
  change dist (x i) (x i) ≤ 0
  rw [dist_self]

private noncomputable def unitZero : UnitInterval01 := ⟨0, by norm_num⟩
private noncomputable def unitOne : UnitInterval01 := ⟨1, by norm_num⟩

private example :
    markedCouplingCost 0 (identityCoupling UnitInterval01) (fun _ ↦ unitZero)
      (fun _ ↦ unitZero) = 0 :=
  identityCost _ _ _

private example (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    markedCouplingCost 0 (identityCoupling UnitInterval01) (fun _ ↦ unitZero)
      (fun _ ↦ ⟨δ, hδ⟩) = max 0 δ := by
  let C := identityCoupling UnitInterval01
  let y : ℕ → UnitInterval01 := fun _ ↦ ⟨δ, hδ⟩
  have hd : dist (C.left unitZero) (C.right (y 0)) = δ := by
    change |(0 : ℝ) - δ| = δ
    rw [zero_sub, abs_neg, abs_of_nonneg hδ.1]
  apply le_antisymm
  · apply (markedCouplingCost_le_iff 0 C _ y).2
    exact ⟨(identityHausdorff _).le.trans (le_max_left _ _),
      fun _ ↦ hd.le.trans (le_max_right _ _)⟩
  · rw [max_eq_right hδ.1]
    exact hd.symm.le.trans (dist_marked_le_markedCouplingCost 0 C (fun _ ↦ unitZero) y 0)

private example (η : ℝ) (hη : 0 < η) :
    markedGHDist 0 (fun _ ↦ unitZero) (fun _ ↦ unitZero) = 0 ∧
      ∃ C : GHPCoupling UnitInterval01 UnitInterval01,
        markedCouplingCost 0 C (fun _ ↦ unitZero) (fun _ ↦ unitZero) <
          markedGHDist 0 (fun _ ↦ unitZero) (fun _ ↦ unitZero) + η := by
  refine ⟨le_antisymm ?_ (markedGHDist_nonneg 0 _ _),
    exists_markedCouplingCost_lt_markedGHDist_add 0 _ _ hη⟩
  exact (markedGHDist_le 0 (identityCoupling _) _ _).trans_eq (identityCost _ _ _)

private noncomputable def unitNet (v : UnitInterval01) (j : ℕ) : UnitInterval01 :=
  if j = 0 then unitZero else v

private example (δ : ℝ) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    netRadius (fun j : Fin 2 ↦
      unitNet ⟨1 - δ, by constructor <;> linarith [hδ.1, hδ.2]⟩ j) ≤
        netRadius (fun j : Fin 2 ↦ unitNet unitOne j) + 2 * δ := by
  let x := unitNet ⟨1 - δ, by constructor <;> linarith [hδ.1, hδ.2]⟩
  let y := unitNet unitOne
  let C := identityCoupling UnitInterval01
  have hc : markedCouplingCost 1 C x y ≤ δ := by
    refine (markedCouplingCost_le_iff 1 C x y).2 ⟨?_, ?_⟩
    · exact (identityHausdorff _).le.trans hδ.1
    · intro i
      fin_cases i
      · change dist unitZero unitZero ≤ δ
        rw [dist_self]
        exact hδ.1
      · change |1 - δ - 1| ≤ δ
        rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_nonneg hδ.1]
  exact (netRadius_le_of_coupling 1 C x y).trans (by linarith)

private abbrev CappedTripod (L : ℝ) := {p : Tripod // p.val 2 ≤ L}

private instance (L : ℝ) : CompactSpace (CappedTripod L) := by
  change CompactSpace {p : Tripod // p.val 2 ≤ L}
  apply isCompact_iff_compactSpace.mp
  exact (isClosed_le ((PiLp.continuous_apply 1 _ (2 : Fin 3)).comp continuous_subtype_val)
    continuous_const).isCompact

private def armLength (L : ℝ) (i : Fin 3) : ℝ := if i = 2 then L else 2

private theorem armLength_mem {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i : Fin 3) :
    armLength L i ∈ Icc (0 : ℝ) 2 := by
  unfold armLength
  split_ifs <;> norm_num [hL]

private def capArm {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i : Fin 3) (r : ℝ)
    (hr : r ∈ Icc 0 (armLength L i)) : CappedTripod L :=
  ⟨tripodArm i r ⟨hr.1, hr.2.trans (armLength_mem hL i).2⟩, by
    have h := tripodArm_apply i r ⟨hr.1, hr.2.trans (armLength_mem hL i).2⟩ 2
    refine h.le.trans ?_
    split_ifs with hi
    · simpa [armLength, hi] using hr.2
    · exact hL.1⟩

private theorem cap_coord {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i : Fin 3) (r : ℝ)
    (hr : r ∈ Icc 0 (armLength L i)) (j : Fin 3) :
    (capArm hL i r hr).val.val j = if i = j then r else 0 :=
  tripodArm_apply i r ⟨hr.1, hr.2.trans (armLength_mem hL i).2⟩ j

private theorem cap_eq_arm {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (p : CappedTripod L) :
    ∃ i r, ∃ hr : r ∈ Icc 0 (armLength L i), p = capArm hL i r hr := by
  obtain ⟨i, r, hr, hp⟩ := tripod_eq_arm p.val
  have hr' : r ≤ armLength L i := by
    by_cases hi : i = 2
    · have ht := p.property
      rw [hp, tripodArm_apply, ite_eq_left hi] at ht
      simpa [armLength, hi] using ht
    · simpa [armLength, hi] using hr.2
  exact ⟨i, r, ⟨hr.1, hr'⟩, Subtype.ext hp⟩

private theorem ambient_cap_dist {L M : ℝ} (hL : L ∈ Icc (0 : ℝ) 2)
    (hM : M ∈ Icc (0 : ℝ) 2) (i j : Fin 3) (r s : ℝ)
    (hr : r ∈ Icc 0 (armLength L i)) (hs : s ∈ Icc 0 (armLength M j)) :
    dist (capArm hL i r hr).val (capArm hM j s hs).val =
      if i = j then |r - s| else r + s :=
  dist_tripodArm i j r s ⟨hr.1, hr.2.trans (armLength_mem hL i).2⟩
    ⟨hs.1, hs.2.trans (armLength_mem hM j).2⟩

private theorem cap_dist {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i j : Fin 3)
    (r s : ℝ) (hr : r ∈ Icc 0 (armLength L i)) (hs : s ∈ Icc 0 (armLength L j)) :
    dist (capArm hL i r hr) (capArm hL j s hs) = if i = j then |r - s| else r + s :=
  ambient_cap_dist hL hL i j r s hr hs

private theorem dist_coord_sum (x y : Tripod) :
    dist x y = ∑ i : Fin 3, |x.val i - y.val i| :=
  PiLp.dist_eq_of_L1 _ _

private theorem fourPoint_cap (L : ℝ) : FourPoint (CappedTripod L) :=
  fun a b c d ↦ fourPoint_tripod a.val b.val c.val d.val

private theorem exists_isSegment_cap (L : ℝ) (a b : CappedTripod L) :
    ∃ γ : ℝ → CappedTripod L, IsSegment a b γ := by
  classical
  obtain ⟨γ, hγ⟩ := exists_isSegment_tripod a.val b.val
  have cap (t : ℝ) (ht : t ∈ Icc 0 (dist a b)) : (γ t).val 2 ≤ L := by
    have heq : dist a.val (γ t) + dist (γ t) b.val = dist a.val b.val := by
      rw [hγ.dist_left ht, hγ.dist_right ht]
      ring
    have hsum : (∑ i : Fin 3, (|a.val.val i - (γ t).val i| + |(γ t).val i - b.val.val i| -
        |a.val.val i - b.val.val i|)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      exact sub_eq_zero.mpr (by simpa only [dist_coord_sum] using heq)
    have hc (i : Fin 3) :
        0 ≤ |a.val.val i - (γ t).val i| + |(γ t).val i - b.val.val i| -
          |a.val.val i - b.val.val i| := by
      have h := abs_add_le (a.val.val i - (γ t).val i) ((γ t).val i - b.val.val i)
      rw [show a.val.val i - (γ t).val i + ((γ t).val i - b.val.val i) =
        a.val.val i - b.val.val i by ring] at h
      exact sub_nonneg.mpr h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hc i)).mp hsum 2 (by simp)
    by_contra! hn
    have ha := a.property
    have hb := b.property
    rw [abs_of_nonpos (by linarith : a.val.val 2 - (γ t).val 2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ (γ t).val 2 - b.val.val 2)] at h2
    rcases abs_cases (a.val.val 2 - b.val.val 2) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] at h2 <;> linarith
  let γ' (t : ℝ) : CappedTripod L :=
    if ht : t ∈ Icc 0 (dist a b) then ⟨γ t, cap t ht⟩ else a
  refine ⟨γ', ?_, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc 0 (dist a b) := ⟨le_rfl, dist_nonneg⟩
    simp only [γ', dite_eq_left h0]
    exact Subtype.ext hγ.1
  · have hend : dist a b ∈ Icc 0 (dist a b) := ⟨dist_nonneg, le_rfl⟩
    simp only [γ', dite_eq_left hend]
    exact Subtype.ext hγ.2.1
  · intro s hs t ht
    simp only [γ', dite_eq_left hs, dite_eq_left ht]
    exact hγ.2.2 s hs t ht

private noncomputable def capCenter {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) : CappedTripod L :=
  capArm hL 0 0 (by norm_num [armLength])

private noncomputable def capEnd {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i : Fin 3) :
    CappedTripod L :=
  capArm hL i (armLength L i) ⟨(armLength_mem hL i).1, le_rfl⟩

private noncomputable def labels {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) : ℕ → CappedTripod L
  | 0 => capEnd hL 0
  | 1 => capEnd hL 1
  | 2 => capEnd hL 2
  | _ + 3 => capCenter hL

private theorem cap_attach_one {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) :
    attachmentPoint (fourPoint_cap L) (exists_isSegment_cap L) (labels hL) 1 = capCenter hL := by
  unfold attachmentPoint
  symm
  apply eq_spanProjection
  · refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
    rw [mem_segment_iff]
    norm_num [labels, capCenter, capEnd, cap_dist, armLength]
  · intro q hq
    change dist (capEnd hL 2) (capCenter hL) ≤ dist (capEnd hL 2) q
    obtain ⟨i, r, hr, rfl⟩ := cap_eq_arm hL q
    have hr0 := hr.1
    fin_cases i
    · norm_num [capEnd, capCenter, cap_dist, armLength]
      linarith
    · norm_num [capEnd, capCenter, cap_dist, armLength]
      linarith
    · unfold span at hq
      obtain ⟨j, hj⟩ := mem_iUnion.mp hq
      obtain ⟨l, hjl⟩ := mem_iUnion.mp hj
      rw [mem_segment_iff] at hjl
      fin_cases j <;> fin_cases l <;>
        norm_num [labels, capEnd, capCenter, cap_dist, armLength] at hjl ⊢
      all_goals have hrz : r = 0 := by linarith
      all_goals simp [hrz, abs_of_nonneg hL.1]

private theorem full : (2 : ℝ) ∈ Icc 0 2 := by norm_num

private noncomputable def error (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private noncomputable def stage (n : ℕ) : ℝ := 2 - error n

private theorem error_pos (n : ℕ) : 0 < error n := by unfold error; positivity

private theorem stage_mem (n : ℕ) : stage n ∈ Icc (0 : ℝ) 2 := by
  have h : error n ≤ 1 := by
    unfold error
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨by unfold stage; linarith, by unfold stage; linarith [error_pos n]⟩

private instance (n : ℕ) : Nonempty (CappedTripod (stage n)) := ⟨capCenter (stage_mem n)⟩

private instance : Nonempty (CappedTripod 2) := ⟨capCenter full⟩

private noncomputable def stageCoupling (n : ℕ) : GHPCoupling (CappedTripod (stage n))
    (CappedTripod 2) :=
  ⟨Tripod, inferInstance, Subtype.val, Subtype.val,
    Isometry.of_dist_eq (fun _ _ ↦ rfl), Isometry.of_dist_eq (fun _ _ ↦ rfl)⟩

private theorem stage_hausdorff_le (n : ℕ) :
    hausdorffDist (range (stageCoupling n).left) (range (stageCoupling n).right) ≤ error n := by
  apply hausdorffDist_le_of_mem_dist (error_pos n).le
  · rintro z ⟨a, rfl⟩
    refine ⟨a.val, ⟨⟨a.val, a.val.property.2.1 2⟩, rfl⟩, ?_⟩
    change dist a.val a.val ≤ error n
    rw [dist_self]
    exact (error_pos n).le
  · rintro z ⟨a, rfl⟩
    obtain ⟨i, r, hr, rfl⟩ := cap_eq_arm full a
    by_cases hi : i = 2
    · subst i
      let s := min r (stage n)
      have hs : s ∈ Icc 0 (armLength (stage n) 2) :=
        ⟨le_min hr.1 (stage_mem n).1, by simp [s, armLength]⟩
      refine ⟨_, mem_range_self (capArm (stage_mem n) 2 s hs), ?_⟩
      change dist (capArm full 2 r hr).val (capArm (stage_mem n) 2 s hs).val ≤ _
      rw [ambient_cap_dist, ite_eq_left rfl, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      have hr2 : r ≤ 2 := by simpa [armLength] using hr.2
      have h : r - error n ≤ s := le_min (by linarith [error_pos n])
        (by unfold stage; linarith)
      linarith
    · have hs : r ∈ Icc 0 (armLength (stage n) i) := by
        simpa [armLength, hi] using hr
      refine ⟨_, mem_range_self (capArm (stage_mem n) i r hs), ?_⟩
      change dist (capArm full i r hr).val (capArm (stage_mem n) i r hs).val ≤ _
      rw [ambient_cap_dist, ite_eq_left rfl, sub_self, abs_zero]
      exact (error_pos n).le

private theorem stage_hausdorff (n : ℕ) :
    hausdorffDist (range (stageCoupling n).left) (range (stageCoupling n).right) =
      error n := by
  apply le_antisymm (stage_hausdorff_le n)
  let C := stageCoupling n
  let z : Tripod := C.right (capEnd full 2)
  have hX := isCompact_range C.left_isometry.continuous
  have hY := isCompact_range C.right_isometry.continuous
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hX.exists_infDist_eq_dist (range_nonempty C.left) z
  have hd := infDist_le_hausdorffDist_of_mem (mem_range_self (capEnd full 2))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty C.right)
      (range_nonempty C.left) hY.isBounded hX.isBounded)
  have hd' : dist z (C.left x) ≤ hausdorffDist (range C.left) (range C.right) :=
    hx.symm.le.trans (hd.trans_eq hausdorffDist_comm)
  have hc : |z.val 2 - x.val.val 2| ≤ dist z (C.left x) := by
    change _ ≤ dist z x.val
    rw [dist_coord_sum]
    exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (z.val i - x.val.val i))
      (Finset.mem_univ 2)
  have hz : z.val 2 = 2 := by
    change (capEnd full 2).val.val 2 = 2
    simp [capEnd, cap_coord, armLength]
  rw [hz] at hc
  have hcap := x.property
  unfold stage at hcap
  linarith [hd', le_abs_self ((2 : ℝ) - x.val.val 2)]

private theorem stage_mark_cost (n : ℕ) :
    markedCouplingCost 2 (stageCoupling n) (labels (stage_mem n)) (labels full) = error n := by
  let C := stageCoupling n
  let x := labels (stage_mem n)
  let y := labels full
  have hEnds (i : Fin 3) :
      dist (C.left (capEnd (stage_mem n) i)) (C.right (capEnd full i)) =
        |armLength (stage n) i - armLength 2 i| := by
    change dist (capEnd (stage_mem n) i).val (capEnd full i).val = _
    unfold capEnd
    erw [ambient_cap_dist, ite_eq_left rfl]
  have hmark : dist (C.left (x 2)) (C.right (y 2)) = error n := by
    change dist (C.left (capEnd (stage_mem n) 2)) (C.right (capEnd full 2)) = _
    rw [hEnds]
    simp [armLength]
    rw [show stage n - 2 = -error n by unfold stage; ring, abs_neg,
      abs_of_nonneg (error_pos n).le]
  refine le_antisymm
    ((markedCouplingCost_le_iff 2 C x y).2 ⟨(stage_hausdorff n).le, ?_⟩) ?_
  · intro i
    fin_cases i
    · change dist (C.left (capEnd (stage_mem n) 0)) (C.right (capEnd full 0)) ≤ _
      simpa [hEnds, armLength] using (error_pos n).le
    · change dist (C.left (capEnd (stage_mem n) 1)) (C.right (capEnd full 1)) ≤ _
      simpa [hEnds, armLength] using (error_pos n).le
    · exact hmark.le
  · rw [← hmark]
    exact dist_marked_le_markedCouplingCost 2 C x y 2

private example (n : ℕ) :
    GromovHausdorff.ghDist
      (IdentificationQuotient.Space ((fun i : Fin 0 ↦ i.elim0) : Fin 0 → CappedTripod (stage n))
        (fun i : Fin 0 ↦ i.elim0))
      (IdentificationQuotient.Space ((fun i : Fin 0 ↦ i.elim0) : Fin 0 → CappedTripod 2)
        (fun i : Fin 0 ↦ i.elim0)) ≤ 16 * error n := by
  let C := stageCoupling n
  have h := IdentificationQuotient.ghDist_le_of_coupling C.left C.right
    C.left_isometry C.right_isometry
    (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0)
    (fun i : Fin 0 ↦ i.elim0) (fun i : Fin 0 ↦ i.elim0)
    (stage_hausdorff_le n) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  simpa using h

private theorem stage_error_tendsto : Tendsto error atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem stage_cost_tendsto : Tendsto
    (fun n ↦ markedCouplingCost 2 (stageCoupling n) (labels (stage_mem n)) (labels full))
    atTop (𝓝 0) := by
  simpa only [stage_mark_cost] using stage_error_tendsto

private theorem stage_marked_tendsto : Tendsto
    (fun n ↦ markedGHDist 2 (labels (stage_mem n)) (labels full)) atTop (𝓝 0) :=
  (tendsto_markedGHDist_iff_exists_coupling 2 (fun n ↦ labels (stage_mem n))
    (fun _ ↦ labels full)).2 ⟨stageCoupling, stage_cost_tendsto⟩

private abbrev Glued {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) :=
  Glu (fourPoint_cap L) (exists_isSegment_cap L) (labels hL) 3

private example : Tendsto (fun n ↦ GromovHausdorff.ghDist (Glued (stage_mem n)) (Glued full))
    atTop (𝓝 0) :=
  tendsto_ghDist_glu_of_coupling 2 stageCoupling
    (fun n ↦ fourPoint_cap (stage n)) (fun n ↦ exists_isSegment_cap (stage n))
    (fun _ ↦ fourPoint_cap 2) (fun _ ↦ exists_isSegment_cap 2) _ _ stage_cost_tendsto

private example : Tendsto (fun n ↦ GromovHausdorff.ghDist (Glued (stage_mem n)) (Glued full))
    atTop (𝓝 0) :=
  tendsto_ghDist_glu_of_markedGHDist 2
    (fun n ↦ fourPoint_cap (stage n)) (fun n ↦ exists_isSegment_cap (stage n))
    (fun _ ↦ fourPoint_cap 2) (fun _ ↦ exists_isSegment_cap 2) _ _ stage_marked_tendsto

private example (n : ℕ) : (0 : ℝ) ≤ 12 / ((n : ℝ) + 1) := by
  have h := dist_attachmentPoint_le_of_coupling 2 (stageCoupling n)
    (fourPoint_cap (stage n)) (exists_isSegment_cap (stage n))
    (fourPoint_cap 2) (exists_isSegment_cap 2) (labels (stage_mem n)) (labels full) 1
  change dist ((stageCoupling n).left (attachmentPoint (fourPoint_cap (stage n))
      (exists_isSegment_cap (stage n)) (labels (stage_mem n)) 1))
    ((stageCoupling n).right (attachmentPoint (fourPoint_cap 2)
      (exists_isSegment_cap 2) (labels full) 1)) ≤ _ at h
  rw [cap_attach_one, cap_attach_one, stage_mark_cost] at h
  let centre : Tripod := (capCenter full).val
  change dist centre centre ≤ 12 * error n at h
  rw [dist_self] at h
  convert h using 1
  unfold error
  ring

private example (n : ℕ) : GromovHausdorff.ghDist (Glued (stage_mem n)) (Glued full) ≤
    576 / ((n : ℝ) + 1) := by
  have h := ghDist_glu_le_of_coupling 2 (stageCoupling n)
    (fourPoint_cap (stage n)) (exists_isSegment_cap (stage n))
    (fourPoint_cap 2) (exists_isSegment_cap 2) (labels (stage_mem n)) (labels full)
  have hcut : ((2 : ℕ) + 1 : ℕ∞) = 3 := by norm_num
  rw [hcut, stage_mark_cost] at h
  change GromovHausdorff.ghDist (Glued (stage_mem n)) (Glued full) ≤ _ at h
  convert h using 1
  norm_num [error, div_eq_mul_inv]

private noncomputable def gluedProj {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2)
    (x : CappedTripod L) : Glued hL :=
  gluProj (fourPoint_cap L) (exists_isSegment_cap L) (labels hL) 3 x

private theorem glued_end01 {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) :
    gluedProj hL (capEnd hL 0) = gluedProj hL (capEnd hL 1) := by
  have h := gluProj_label_eq (fourPoint_cap L) (exists_isSegment_cap L) (labels hL)
    (⟨0, by norm_num⟩ : GluIndex 3)
  rw [attachmentPoint_zero] at h
  exact h.symm

private theorem glued_end2 {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) :
    gluedProj hL (capEnd hL 2) = gluedProj hL (capCenter hL) := by
  have h := gluProj_label_eq (fourPoint_cap L) (exists_isSegment_cap L) (labels hL)
    (⟨1, by norm_num⟩ : GluIndex 3)
  rw [cap_attach_one] at h
  exact h

private theorem glued_contracts {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2)
    (x y : CappedTripod L) : dist (gluedProj hL x) (gluedProj hL y) ≤ dist x y :=
  IdentificationQuotient.dist_proj_le _ _ _ _

-- The two long arms form one loop, and the short arm has both ends at the common centre.
private theorem glued_diameter_upper {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2)
    (x y : CappedTripod L) : dist (gluedProj hL x) (gluedProj hL y) ≤ 2 + L / 2 := by
  have hL0 := hL.1
  have hL2 := hL.2
  obtain ⟨i, r, hr, rfl⟩ := cap_eq_arm hL x
  obtain ⟨j, s, hs, rfl⟩ := cap_eq_arm hL y
  have hr0 := hr.1
  have hs0 := hs.1
  have hr2 := hr.2.trans (armLength_mem hL i).2
  have hs2 := hs.2.trans (armLength_mem hL j).2
  by_cases hij : i = j
  · subst j
    refine (glued_contracts hL _ _).trans ?_
    rw [cap_dist, ite_eq_left rfl, abs_le]
    constructor <;> linarith
  let p := gluedProj hL (capArm hL i r hr)
  let q := gluedProj hL (capArm hL j s hs)
  let c := gluedProj hL (capCenter hL)
  have hc (k : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 (armLength L k)) :
      dist (gluedProj hL (capArm hL k t ht)) c ≤ t := by
    refine (glued_contracts hL _ _).trans ?_
    change dist (capArm hL k t ht) (capArm hL 0 0 _) ≤ t
    rw [cap_dist]
    split_ifs <;> simp [abs_of_nonneg ht.1]
  have he (k : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 (armLength L k)) :
      dist (gluedProj hL (capArm hL k t ht)) (gluedProj hL (capEnd hL k)) ≤
        armLength L k - t := by
    refine (glued_contracts hL _ _).trans ?_
    unfold capEnd
    erw [cap_dist, ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith
  have hvia := dist_triangle p c q
  rw [dist_comm c q] at hvia
  have hp := hc i r hr
  have hq := hc j s hs
  change dist p q ≤ _
  by_cases hi : i = 2
  · have hp' : dist p c ≤ L - r := by
      simpa [p, c, hi, glued_end2, armLength] using he i r hr
    linarith
  by_cases hj : j = 2
  · have hq' : dist q c ≤ L - s := by
      simpa [q, c, hj, glued_end2, armLength] using he j s hs
    linarith
  have hEnds : gluedProj hL (capEnd hL i) = gluedProj hL (capEnd hL j) := by
    fin_cases i <;> fin_cases j <;> simp_all
    · exact glued_end01 hL
    · exact (glued_end01 hL).symm
  have hp' : dist p (gluedProj hL (capEnd hL j)) ≤ 2 - r := by
    simpa only [hEnds, armLength, ite_eq_right hi] using he i r hr
  have hq' : dist (gluedProj hL (capEnd hL j)) q ≤ 2 - s := by
    rw [dist_comm]
    simpa only [armLength, ite_eq_right hj] using he j s hs
  linarith [dist_triangle p (gluedProj hL (capEnd hL j)) q]

private noncomputable def diameterWitness {L : ℝ} (z : CappedTripod L) : ℝ :=
  z.val.val 0 + z.val.val 1 - min (z.val.val 2) (L - z.val.val 2)

private theorem diameterWitness_arm {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) (i : Fin 3)
    (r : ℝ) (hr : r ∈ Icc 0 (armLength L i)) :
    diameterWitness (capArm hL i r hr) = if i = 2 then -min r (L - r) else r := by
  unfold diameterWitness
  rw [cap_coord, cap_coord, cap_coord]
  fin_cases i <;> norm_num [min_eq_left hL.1]

private theorem diameterWitness_lip (L : ℝ) : LipschitzWith 1 (@diameterWitness L) := by
  let tent : ℝ → ℝ := fun t ↦ min t (L - t)
  have hsub : LipschitzWith 1 (fun t : ℝ ↦ L - t) := LipschitzWith.mk_one fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show L - x - (L - y) = y - x by ring, abs_sub_comm]
  have htent : LipschitzWith 1 tent := by simpa using LipschitzWith.id.min hsub
  apply LipschitzWith.mk_one
  intro x y
  change dist (diameterWitness x) (diameterWitness y) ≤ dist x.val y.val
  rw [dist_coord_sum, Fin.sum_univ_three, Real.dist_eq]
  have ht := htent.dist_le_mul (x.val.val 2) (y.val.val 2)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at ht
  change |x.val.val 0 + x.val.val 1 - tent (x.val.val 2) -
    (y.val.val 0 + y.val.val 1 - tent (y.val.val 2))| ≤ _
  rw [show x.val.val 0 + x.val.val 1 - tent (x.val.val 2) -
      (y.val.val 0 + y.val.val 1 - tent (y.val.val 2)) =
    (x.val.val 0 - y.val.val 0) + (x.val.val 1 - y.val.val 1) +
      (tent (y.val.val 2) - tent (x.val.val 2)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_sub_comm (tent (y.val.val 2))]
  exact add_le_add (abs_add_le _ _) ht

private theorem glued_diameter {L : ℝ} (hL : L ∈ Icc (0 : ℝ) 2) :
    diam (univ : Set (Glued hL)) = 2 + L / 2 := by
  have hL0 := hL.1
  apply le_antisymm
  · apply diam_le_of_forall_dist_le (by linarith)
    intro x _ y _
    obtain ⟨a, rfl⟩ := IdentificationQuotient.proj_surjective _ _ x
    obtain ⟨b, rfl⟩ := IdentificationQuotient.proj_surjective _ _ y
    exact glued_diameter_upper hL a b
  · let mid := capArm hL 2 (L / 2) (by
      change 0 ≤ L / 2 ∧ L / 2 ≤ armLength L 2
      rw [show armLength L 2 = L by simp [armLength]]
      constructor <;> linarith)
    have hf : ∀ i : GluIndex 3,
        dist (diameterWitness (gluLeft (labels hL) 3 i))
          (diameterWitness (gluRight (fourPoint_cap L) (exists_isSegment_cap L)
            (labels hL) 3 i)) = 0 := by
      rintro ⟨_ | _ | n, hn⟩
      · change dist (diameterWitness (capEnd hL 1))
          (diameterWitness (attachmentPoint (fourPoint_cap L) (exists_isSegment_cap L)
            (labels hL) 0)) = 0
        rw [attachmentPoint_zero]
        change dist (diameterWitness (capEnd hL 1)) (diameterWitness (capEnd hL 0)) = 0
        simp [capEnd, diameterWitness_arm, armLength]
      · change dist (diameterWitness (capEnd hL 2))
          (diameterWitness (attachmentPoint (fourPoint_cap L) (exists_isSegment_cap L)
            (labels hL) 1)) = 0
        rw [cap_attach_one]
        simp [capEnd, capCenter, diameterWitness_arm, armLength, min_eq_right hL0]
      · have hh : n + 3 < 3 := by exact_mod_cast hn
        omega
    have hw := IdentificationQuotient.le_dist_proj _ _ diameterWitness
      (diameterWitness_lip L) hf (capEnd hL 0) mid
    have hmid : L - L / 2 = L / 2 := by ring
    have heq : dist (diameterWitness (capEnd hL 0)) (diameterWitness mid) = 2 + L / 2 := by
      have hEnd : diameterWitness (capEnd hL 0) = 2 := by
        simp [capEnd, diameterWitness_arm, armLength]
      have hMid : diameterWitness mid = -(L / 2) := by
        dsimp only [mid]
        rw [diameterWitness_arm, ite_eq_left rfl, hmid, min_self]
      rw [hEnd, hMid, Real.dist_eq, abs_of_nonneg (by linarith)]
      ring
    rw [heq] at hw
    exact hw.trans (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))

private example (n : ℕ) : diam (univ : Set (Glued (stage_mem n))) <
    diam (univ : Set (Glued full)) := by
  rw [glued_diameter, glued_diameter]
  unfold stage
  linarith [error_pos n]

private example (n : ℕ) : ¬ Nonempty (Glued (stage_mem n) ≃ᵢ Glued full) := by
  rintro ⟨e⟩
  have he := e.diam_univ
  change diam (univ : Set (Glued (stage_mem n))) = diam (univ : Set (Glued full)) at he
  rw [glued_diameter, glued_diameter] at he
  unfold stage at he
  linarith [error_pos n]

private noncomputable def randomStage : Bool → ℕ → Type
  | false, _ => UnitInterval01
  | true, n => CappedTripod (stage n)

private def randomLimit : Bool → Type
  | false => UnitInterval01
  | true => CappedTripod 2

private noncomputable instance (b : Bool) (n : ℕ) : MetricSpace (randomStage b n) := by
  cases b
  · exact inferInstanceAs (MetricSpace UnitInterval01)
  · exact inferInstanceAs (MetricSpace (CappedTripod (stage n)))

private noncomputable instance (b : Bool) (n : ℕ) : CompactSpace (randomStage b n) := by
  cases b
  · exact inferInstanceAs (CompactSpace UnitInterval01)
  · exact inferInstanceAs (CompactSpace (CappedTripod (stage n)))

private noncomputable instance (b : Bool) : MetricSpace (randomLimit b) := by
  cases b
  · exact inferInstanceAs (MetricSpace UnitInterval01)
  · exact inferInstanceAs (MetricSpace (CappedTripod 2))

private noncomputable instance (b : Bool) : CompactSpace (randomLimit b) := by
  cases b
  · exact inferInstanceAs (CompactSpace UnitInterval01)
  · exact inferInstanceAs (CompactSpace (CappedTripod 2))

private theorem randomStage_fourPoint (b : Bool) (n : ℕ) : FourPoint (randomStage b n) := by
  cases b
  · exact fourPoint_unit
  · exact fourPoint_cap (stage n)

private theorem randomLimit_fourPoint (b : Bool) : FourPoint (randomLimit b) := by
  cases b
  · exact fourPoint_unit
  · exact fourPoint_cap 2

private theorem randomStage_segment (b : Bool) (n : ℕ) (a c : randomStage b n) :
    ∃ γ, IsSegment a c γ := by
  cases b
  · exact exists_isSegment_unit a c
  · exact exists_isSegment_cap (stage n) a c

private theorem randomLimit_segment (b : Bool) (a c : randomLimit b) :
    ∃ γ, IsSegment a c γ := by
  cases b
  · exact exists_isSegment_unit a c
  · exact exists_isSegment_cap 2 a c

private noncomputable def randomStageLabels : (b : Bool) → (n : ℕ) → ℕ → randomStage b n
  | false, _ => fun _ ↦ unitZero
  | true, n => labels (stage_mem n)

private noncomputable def randomLimitLabels : (b : Bool) → ℕ → randomLimit b
  | false => fun _ ↦ unitZero
  | true => labels full

private example :
    letI : MeasurableSpace Bool := ⊤
    ∀ᵐ b ∂(Measure.dirac false + Measure.dirac true),
      Tendsto (fun n ↦ GromovHausdorff.ghDist
        (Glu (randomStage_fourPoint b n) (randomStage_segment b n) (randomStageLabels b n) 3)
        (Glu (randomLimit_fourPoint b) (randomLimit_segment b) (randomLimitLabels b) 3))
        atTop (𝓝 0) := by
  let : MeasurableSpace Bool := ⊤
  apply tendsto_ghDist_glu_ae (Measure.dirac false + Measure.dirac true)
    2 randomStage_fourPoint randomStage_segment
    randomLimit_fourPoint randomLimit_segment randomStageLabels randomLimitLabels
  apply ae_of_all
  intro b
  cases b
  · have heq : markedGHDist 2 (fun _ ↦ unitZero) (fun _ ↦ unitZero) = 0 :=
      le_antisymm ((markedGHDist_le 2 (identityCoupling _) _ _).trans_eq (identityCost _ _ _))
        (markedGHDist_nonneg 2 _ _)
    change Tendsto (fun _ : ℕ ↦ markedGHDist 2 (fun _ ↦ unitZero) (fun _ ↦ unitZero))
      atTop (𝓝 0)
    simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  · exact stage_marked_tendsto

end BGW.ContinuumTrees.RealTree
