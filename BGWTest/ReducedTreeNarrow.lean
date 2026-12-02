/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ReducedTree

/-!
Narrow deterministic consumer checks for finite real-tree reductions.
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

private noncomputable def tripodSamePath (i : Fin 3) (r s : ℝ)
    (_hr : r ∈ Icc (0 : ℝ) 2) (_hs : s ∈ Icc (0 : ℝ) 2)
    (t : ℝ) : Tripod :=
  tripodArm i (tripodClamp (if r ≤ s then r + t else r - t))
    (tripodClamp_mem _)

private theorem isSegment_tripod_same (i : Fin 3) (r s : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 2) (hs : s ∈ Icc (0 : ℝ) 2) :
    IsSegment (tripodArm i r hr) (tripodArm i s hs) (tripodSamePath i r s hr hs) := by
  let γ := tripodSamePath i r s hr hs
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
    exact ⟨tripodSamePath i r s hr hs, isSegment_tripod_same i r s hr hs⟩
  · exact isSegment_tripod_cross i j hij r s hr hs


private def tripodRadiusSamples : Fin 3 → Tripod :=
  fun i ↦ tripodArm i 1 (by norm_num)

private theorem radius_le_one_of_mem_tripodSpan (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2)
    (hq : tripodArm 0 r hr ∈ span tripodRadiusSamples) : r ≤ 1 := by
  simp only [span, mem_iUnion] at hq
  obtain ⟨i, j, hq⟩ := hq
  rw [mem_segment_iff] at hq
  fin_cases i <;> fin_cases j <;>
    simp only [tripodRadiusSamples, dist_tripodArm] at hq <;>
    norm_num at hq <;>
    linarith [hr.1, le_abs_self (1 - r), neg_le_abs (1 - r),
      le_abs_self (r - 1), neg_le_abs (r - 1)]

private theorem junction_mem_tripodSpan :
    tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) ∈ span tripodRadiusSamples := by
  refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
  rw [mem_segment_iff]
  norm_num [tripodRadiusSamples, dist_tripodArm]

private theorem spanProjection_tripod :
    spanProjection fourPoint_tripod exists_isSegment_tripod tripodRadiusSamples
      (tripodArm 0 2 (by norm_num)) = tripodArm 0 1 (by norm_num) := by
  symm
  apply eq_spanProjection
  · exact sample_mem_span tripodRadiusSamples 0
  · intro q hq
    have hd : dist (tripodArm 0 2 (by norm_num)) (tripodArm 0 1 (by norm_num)) = 1 := by
      rw [dist_tripodArm]
      norm_num
    rw [hd]
    rcases tripod_eq_arm q with ⟨k, r, hr, rfl⟩
    by_cases hk : k = 0
    · subst k
      have hr1 := radius_le_one_of_mem_tripodSpan r hr hq
      rw [dist_tripodArm]
      norm_num only [↓reduceIte]
      rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]
      linarith
    · have h0k : (0 : Fin 3) ≠ k := Ne.symm hk
      rw [dist_tripodArm]
      simp only [h0k, ↓reduceIte]
      linarith [hr.1]


private theorem segment_real' {a b : ℝ} (hab : a ≤ b) : segment a b = Icc a b := by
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

section GenericChecks

variable {X : Type*} [MetricSpace X]

example (x : Fin 1 → X) : x 0 ∈ span x := sample_mem_span x 0

example (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (x : Fin 1 → X) : IsCompact (span x) := isCompact_span h4 hseg x

example (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (x : Fin 1 → X) : IsRealTree ↥(span x) := isRealTree_span h4 hseg x

example (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (x : Fin 1 → X) (z : X) : spanProjection h4 hseg x z = x 0 := by
  symm
  apply eq_spanProjection h4 hseg x z (x 0) (sample_mem_span x 0)
  intro q hq
  have hqeq : q = x 0 := by
    simp only [span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    fin_cases i
    fin_cases j
    rw [mem_segment_iff] at hq
    change dist (x 0) q + dist q (x 0) = dist (x 0) (x 0) at hq
    have hd : dist q (x 0) = 0 := by
      rw [dist_self, dist_comm q (x 0)] at hq
      have hcomm := dist_comm q (x 0)
      linarith [dist_nonneg (x := x 0) (y := q), dist_nonneg (x := q) (y := x 0)]
    exact dist_eq_zero.mp hd
  subst q
  simp

example (x : Fin 0 → X) : span x = ∅ := span_fin_zero x

example (x : Fin 1 → X) : stickCoordinates (distanceMatrix 1 x) = (fun i ↦ i.elim0) := by
  funext i
  exact i.elim0

example (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ : ℝ → X, IsSegment a b γ)
    (x : Fin 2 → X) (z p : X) (hp : p ∈ span x)
    (hmin : ∀ q ∈ span x, dist z p ≤ dist z q) :
    p = spanProjection h4 hseg x z := eq_spanProjection h4 hseg x z p hp hmin

example (x : Fin 3 → X) (i : Fin 2) :
    span (prefixSample x i) ⊆ span x := span_prefix_subset_span x i

example {n : ℕ} (i : Fin n) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ => stickLength D i) :=
  continuous_stickLength i

example (n : ℕ) :
    Continuous (fun D : Fin (n + 1) → Fin (n + 1) → ℝ => stickCoordinates D) :=
  continuous_stickCoordinates n

example (x : Fin 3 → X) (i : Fin 2) :
    0 ≤ stickLength (distanceMatrix 3 x) i := stickLength_distanceMatrix_nonneg x i

end GenericChecks

private def realTwo : Fin 2 → ℝ := ![0, 1]

private theorem span_realTwo : span realTwo = Icc 0 1 := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    apply iUnion_subset
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [realTwo, segment_comm, segment_real']
  · intro z hz
    refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
    rw [segment_real' (by norm_num [realTwo] : realTwo 0 ≤ realTwo 1)]
    exact hz

section RealProjectionChecks

example : dist 2 (spanProjection fourPoint_real exists_isSegment_real realTwo 2) =
    infDist 2 (span realTwo) :=
  dist_spanProjection fourPoint_real exists_isSegment_real realTwo 2

example (z : ℝ) :
    spanProjection fourPoint_real exists_isSegment_real realTwo z = max 0 (min 1 z) := by
  rcases le_total z 0 with hz | hz
  · rw [min_eq_right (by linarith : z ≤ (1 : ℝ)), max_eq_left hz]
    symm
    apply eq_spanProjection
    · rw [span_realTwo]
      exact ⟨le_rfl, zero_le_one⟩
    · intro q hq
      rw [span_realTwo] at hq
      simp only [Real.dist_eq, sub_zero]
      have hzq : z - q ≤ 0 := sub_nonpos.mpr (hz.trans hq.1)
      rw [abs_of_nonpos hz, abs_of_nonpos hzq]
      linarith [hq.1]
  · rcases le_total z 1 with hz1 | hz1
    · rw [min_eq_right hz1, max_eq_right hz]
      apply spanProjection_of_mem
      rw [span_realTwo]
      exact ⟨hz, hz1⟩
    · rw [min_eq_left hz1, max_eq_right (by linarith : (0 : ℝ) ≤ 1)]
      symm
      apply eq_spanProjection
      · rw [span_realTwo]
        exact ⟨zero_le_one, le_rfl⟩
      · intro q hq
        rw [span_realTwo] at hq
        simp only [Real.dist_eq]
        rw [abs_of_nonneg (sub_nonneg.mpr hz1),
          abs_of_nonneg (sub_nonneg.mpr (hq.2.trans hz1))]
        exact sub_le_sub_left hq.2 z

example : stickLength (distanceMatrix 2 realTwo) 0 = 1 := by
  rw [stickLength_distanceMatrix fourPoint_real exists_isSegment_real]
  have hs : span (prefixSample realTwo 0) = ({0} : Set ℝ) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply iUnion_subset
      intro j
      fin_cases i; fin_cases j; simp [prefixSample, realTwo, segment_real']
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact sample_mem_span _ 0
  rw [hs, infDist_singleton]
  norm_num [prefixSample, realTwo, Real.dist_eq]

end RealProjectionChecks

example : stickLength (distanceMatrix 3 ![0, 1, 1]) 1 = 0 := by
  apply stickLength_distanceMatrix_eq_zero_of_eq _ _ 1
  rfl

example :
    stickLength (distanceMatrix (2 + 1) (![0, 2, 1] : Fin 3 → ℝ)) 0 = 2 := by
  refine (stickLength_distanceMatrix (n := 2) fourPoint_real exists_isSegment_real
    (![0, 2, 1] : Fin 3 → ℝ) 0).trans ?_
  have hs : span (prefixSample ![0, 2, 1] 0) = ({0} : Set ℝ) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      apply iUnion_subset
      intro j
      fin_cases i; fin_cases j; simp [prefixSample, segment_real']
    · intro z hz
      rw [mem_singleton_iff.mp hz]
      exact sample_mem_span _ 0
  rw [hs, infDist_singleton]
  norm_num [prefixSample, Real.dist_eq]

example :
    stickLength (distanceMatrix (2 + 1) (![0, 2, 1] : Fin 3 → ℝ)) 1 = 0 := by
  refine (stickLength_distanceMatrix (n := 2) fourPoint_real exists_isSegment_real
    (![0, 2, 1] : Fin 3 → ℝ) 1).trans ?_
  apply le_antisymm ?_ infDist_nonneg
  have hmem : (1 : ℝ) ∈ span (prefixSample ![0, 2, 1] 1) := by
    refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
    change (1 : ℝ) ∈ segment (0 : ℝ) 2
    rw [segment_real' (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨by norm_num, by norm_num⟩
  change infDist (1 : ℝ) (span (prefixSample ![0, 2, 1] 1)) ≤ 0
  rw [infDist_zero_of_mem hmem]


private noncomputable def unitHalf : Fin 2 → ↥(Icc (0 : ℝ) 1) :=
  ![⟨0, ⟨le_rfl, zero_le_one⟩⟩, ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩]

private theorem isNet_unitHalf_iff {ε : ℝ} : IsNet unitHalf ε ↔ 1 / 2 < ε := by
  constructor
  · intro hnet
    obtain ⟨i, hi⟩ := hnet ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    fin_cases i
    · change |(1 : ℝ) - 0| < ε at hi
      norm_num at hi
      linarith
    · change |(1 : ℝ) - 1 / 2| < ε at hi
      norm_num at hi
      exact hi
  · intro hε y
    by_cases hy : y.val ≤ 1 / 2
    · refine ⟨0, ?_⟩
      change |y.val - 0| < ε
      rw [sub_zero, abs_of_nonneg y.property.1]
      linarith
    · refine ⟨1, ?_⟩
      change |y.val - 1 / 2| < ε
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
      linarith [y.property.2]

example : netRadius unitHalf = 1 / 2 := by
  rw [netRadius]
  have hset : {ε : ℝ | 0 < ε ∧ IsNet unitHalf ε} = Ioi (1 / 2) := by
    ext ε
    simp only [mem_ofPred_eq, mem_Ioi, isNet_unitHalf_iff]
    constructor
    · exact fun h ↦ h.2
    · exact fun h ↦ ⟨by linarith, h⟩
  rw [hset]
  exact csInf_Ioi

example {ε : ℝ} (hnet : IsNet unitHalf ε) :
    hausdorffDist (univ : Set ↥(Icc (0 : ℝ) 1)) (span unitHalf) ≤ ε :=
  hausdorffDist_univ_span_le_of_isNet unitHalf hnet

private theorem mem_span_unitHalf_le {q : ↥(Icc (0 : ℝ) 1)} (hq : q ∈ span unitHalf) :
    q.val ≤ 1 / 2 := by
  simp only [span, mem_iUnion] at hq
  obtain ⟨i, j, hq⟩ := hq
  fin_cases i <;> fin_cases j
  · change q.val ∈ segment (0 : ℝ) 0 at hq
    rw [segment_real' le_rfl] at hq
    exact hq.2.trans (by norm_num)
  · change q.val ∈ segment (0 : ℝ) (1 / 2) at hq
    rw [segment_real' (by norm_num)] at hq
    exact hq.2
  · change q.val ∈ segment (1 / 2 : ℝ) 0 at hq
    rw [segment_comm, segment_real' (by norm_num)] at hq
    exact hq.2
  · change q.val ∈ segment (1 / 2 : ℝ) (1 / 2) at hq
    rw [segment_real' le_rfl] at hq
    exact hq.2

private theorem infDist_one_span_unitHalf :
    infDist ⟨1, ⟨zero_le_one, le_rfl⟩⟩ (span unitHalf) = 1 / 2 := by
  have hclosed : IsClosed (span unitHalf) := by
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    exact isClosed_segment _ _
  have hcompact : IsCompact (span unitHalf) :=
    isCompact_of_isClosed_isBounded hclosed isBounded_of_compactSpace
  apply le_antisymm
  · calc
      infDist ⟨1, ⟨zero_le_one, le_rfl⟩⟩ (span unitHalf) ≤
          dist ⟨1, ⟨zero_le_one, le_rfl⟩⟩ (unitHalf 1) :=
        infDist_le_dist_of_mem (sample_mem_span unitHalf 1)
      _ = 1 / 2 := by norm_num [unitHalf, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg]
  · obtain ⟨q, hq, hqeq⟩ := hcompact.exists_infDist_eq_dist (span_nonempty unitHalf)
      ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    rw [hqeq]
    have hqle := mem_span_unitHalf_le hq
    change 1 / 2 ≤ |1 - q.val|
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - q.val)]
    linarith

example : hausdorffDist (univ : Set ↥(Icc (0 : ℝ) 1)) (span unitHalf) = 1 / 2 := by
  apply le_antisymm
  · calc
      hausdorffDist (univ : Set ↥(Icc (0 : ℝ) 1)) (span unitHalf) ≤ netRadius unitHalf :=
        hausdorffDist_univ_span_le_netRadius unitHalf isBounded_of_compactSpace
      _ = 1 / 2 := by rw [show netRadius unitHalf = 1 / 2 from by
        rw [netRadius]
        have hset : {ε : ℝ | 0 < ε ∧ IsNet unitHalf ε} = Ioi (1 / 2) := by
          ext ε
          simp only [mem_ofPred_eq, mem_Ioi, isNet_unitHalf_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
        rw [hset]
        exact csInf_Ioi]
  · have hfin : hausdorffEDist (univ : Set ↥(Icc (0 : ℝ) 1)) (span unitHalf) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded Set.univ_nonempty (span_nonempty unitHalf)
        isBounded_of_compactSpace isBounded_of_compactSpace
    have hle := infDist_le_hausdorffDist_of_mem
      (x := (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : ↥(Icc (0 : ℝ) 1)))
      (s := (univ : Set ↥(Icc (0 : ℝ) 1))) (t := span unitHalf) (mem_univ _) hfin
    rw [infDist_one_span_unitHalf] at hle
    exact hle

end BGW.ContinuumTrees.RealTree
