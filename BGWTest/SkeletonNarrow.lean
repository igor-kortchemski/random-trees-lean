/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton

/-!
Narrow deterministic consumer checks for metric skeletons.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.ContinuumTrees.RealTree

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

private theorem tripodArm_two_ne_zero (i : Fin 3) :
    tripodArm i 2 (by norm_num) ≠
      tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) := by
  intro h
  have hv := congrArg (fun z : Tripod ↦ z.val i) h
  simp [tripodArm_apply] at hv

private theorem degree_tripodArm_two (i : Fin 3) :
    degree (tripodArm i 2 (by norm_num)) = 1 := by
  let _ : Nontrivial Tripod :=
    ⟨⟨tripodArm 0 0 (by norm_num), tripodArm i 2 (by norm_num),
      (tripodArm_two_ne_zero i).symm⟩⟩
  exact (isLeaf_iff_degree_eq_one fourPoint_tripod exists_isSegment_tripod _).mp
    (isLeaf_tripodArm_two i)

private abbrev TripodPunctured :=
  ↥({tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2)}ᶜ : Set Tripod)

private theorem punctured_exists_ne_zero (x : TripodPunctured) : ∃ i, x.val.val i ≠ 0 := by
  by_contra h
  push Not at h
  have hzero : x.val = tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 1
    funext i
    simpa [tripodArm_apply] using h i
  exact x.property (by simpa using hzero)

private noncomputable def puncturedLabel (x : TripodPunctured) : Fin 3 :=
  Classical.choose (punctured_exists_ne_zero x)

private theorem puncturedLabel_spec (x : TripodPunctured) :
    x.val.val (puncturedLabel x) ≠ 0 :=
  Classical.choose_spec (punctured_exists_ne_zero x)

private theorem puncturedLabel_eq (x : TripodPunctured) (i : Fin 3) :
    puncturedLabel x = i ↔ x.val.val i ≠ 0 := by
  constructor
  · rintro rfl
    exact puncturedLabel_spec x
  · intro hi
    exact x.val.property.2.2 _ _ (puncturedLabel_spec x) hi

private theorem continuous_puncturedLabel : Continuous puncturedLabel := by
  rw [continuous_discrete_rng]
  intro i
  have hfiber : puncturedLabel ⁻¹' {i} = {x | x.val.val i ≠ 0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, puncturedLabel_eq]
  rw [hfiber]
  have hval : Continuous (fun x : TripodPunctured ↦ x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact isOpen_ne_fun ((PiLp.continuous_apply 1 (fun _ : Fin 3 ↦ ℝ) i).comp hval)
    continuous_const

private def puncturedArmOne (i : Fin 3) : TripodPunctured :=
  ⟨tripodArm i 1 (by norm_num), by
    simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    have hv := congrArg (fun z : Tripod ↦ z.val i) h
    simp [tripodArm_apply] at hv⟩

private theorem samePath_ne_junction (i : Fin 3) (r : ℝ)
    (hr : r ∈ Icc (0 : ℝ) 2) (hrpos : 0 < r) (t : ℝ) (ht : t ∈ Icc 0 |r - 1|) :
    tripodSamePath i r 1 hr (by norm_num) t ≠
      tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2) := by
  have hnonneg : 0 ≤ if r ≤ 1 then r + t else r - t := by
    split_ifs with hr1
    · linarith [ht.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hr1))] at ht
      linarith [ht.2]
  have hpos : 0 < if r ≤ 1 then r + t else r - t := by
    split_ifs with hr1
    · linarith [ht.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hr1))] at ht
      linarith [ht.2]
  have hle : (if r ≤ 1 then r + t else r - t) ≤ 2 := by
    split_ifs with hr1
    · rw [abs_of_nonpos (sub_nonpos.mpr hr1)] at ht
      linarith [ht.2]
    · linarith [ht.1, hr.2]
  intro h
  have hv := congrArg (fun z : Tripod ↦ z.val i) h
  simp [tripodSamePath, tripodArm_apply, tripodClamp_of_mem ⟨hnonneg, hle⟩] at hv
  exact hpos.ne' hv

private theorem joined_puncturedArmOne (x : TripodPunctured) :
    Joined x (puncturedArmOne (puncturedLabel x)) := by
  let i := puncturedLabel x
  rcases tripod_eq_arm x.val with ⟨k, r, hr, hxr⟩
  have hrne : r ≠ 0 := by
    intro hr0
    apply x.property
    rw [hxr]
    subst r
    exact tripodArm_zero k 0
  have hxk : x.val.val k ≠ 0 := by
    rw [hxr]
    simp [tripodArm_apply, hrne]
  have hki : k = i := by
    change k = puncturedLabel x
    symm
    rw [puncturedLabel_eq]
    exact hxk
  obtain rfl := hki
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hrne)
  let F : Set Tripod := {tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2)}ᶜ
  have hjoined : JoinedIn F x.val (tripodArm i 1 (by norm_num)) := by
    rw [hxr]
    let γ := tripodSamePath i r 1 hr (by norm_num)
    let d := |r - 1|
    have hγ : IsSegment (tripodArm i r hr) (tripodArm i 1 (by norm_num)) γ :=
      isSegment_tripod_same i r 1 hr (by norm_num)
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, d * t ∈ Icc 0 (dist (tripodArm i r hr)
        (tripodArm i 1 (by norm_num))) := by
      intro t ht
      have htab : d * t ∈ Icc 0 |r - 1| :=
        ⟨mul_nonneg (abs_nonneg _) ht.1, mul_le_of_le_one_right (abs_nonneg _) ht.2⟩
      simpa only [d, dist_tripodArm, ite_true] using htab
    refine JoinedIn.ofLine (f := fun t ↦ γ (d * t))
      (hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmem) ?_ ?_ ?_
    · simpa [γ, d] using hγ.1
    · simp only [d, mul_one]
      rw [show |r - 1| = dist (tripodArm i r hr) (tripodArm i 1 (by norm_num)) by
        simp [dist_tripodArm]]
      exact hγ.2.1
    · rintro _ ⟨t, ht, rfl⟩
      exact samePath_ne_junction i r hr hrpos (d * t) (by
        have ht' : d * t ∈ Icc 0 |r - 1| :=
          ⟨mul_nonneg (abs_nonneg _) ht.1, mul_le_of_le_one_right (abs_nonneg _) ht.2⟩
        exact ht')
  have hj := hjoined.joined_subtype
  exact hj

private theorem components_eq_puncturedArmOne (x : TripodPunctured) :
    ConnectedComponents.mk x = ConnectedComponents.mk (puncturedArmOne (puncturedLabel x)) := by
  rw [ConnectedComponents.coe_eq_coe]
  have hj := joined_puncturedArmOne x
  have hmem : puncturedArmOne (puncturedLabel x) ∈ pathComponent x :=
    mem_pathComponent_iff.mpr hj
  exact connectedComponent_eq (pathComponent_subset_component x hmem)

private noncomputable def puncturedComponentsEquiv :
    ConnectedComponents TripodPunctured ≃ Fin 3 where
  toFun := continuous_puncturedLabel.connectedComponentsLift
  invFun i := ConnectedComponents.mk (puncturedArmOne i)
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact (components_eq_puncturedArmOne x).symm
  right_inv i := by
    change puncturedLabel (puncturedArmOne i) = i
    rw [puncturedLabel_eq]
    simp [puncturedArmOne, tripodArm_apply]

private theorem degree_tripodJunction :
    degree (tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2)) = 3 := by
  rw [degree, ENat.card_congr puncturedComponentsEquiv]
  simp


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

example : segment (0 : ℝ) 1 = Icc 0 1 := by
  exact segment_real zero_le_one

example : openSegment (0 : ℝ) 1 = Ioo 0 1 := by
  ext x
  rw [mem_openSegment_iff, segment_real zero_le_one]
  simp only [mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨h0, h1⟩, hx0, hx1⟩
    exact ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0.le, h1.le⟩, ne_of_gt h0, ne_of_lt h1⟩

example : (0 : ℝ) ∈ segment 0 1 ∧ (1 : ℝ) ∈ segment 0 1 :=
  ⟨left_mem_segment 0 1, right_mem_segment 0 1⟩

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

example : lengthMeasure ℝ = volume := by
  rw [lengthMeasure_of_skeleton_eq_univ skeleton_real, hausdorffMeasure_real]

example : lengthMeasure ℝ univ = μH[1] (skeleton ℝ) := lengthMeasure_univ

example : lengthMeasure ℝ univ = (volume : Measure ℝ) univ := by
  rw [lengthMeasure_of_skeleton_eq_univ skeleton_real, hausdorffMeasure_real]

section SubsingletonChecks

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Subsingleton X]

example (x : X) : degree x = 0 := degree_eq_zero_of_subsingleton x
example (x : X) : IsLeaf x := isLeaf_of_subsingleton x
example : skeleton X = ∅ := skeleton_eq_empty_of_subsingleton
example : lengthMeasure X = 0 := lengthMeasure_eq_zero_of_subsingleton

end SubsingletonChecks

example (i : Fin 3) : degree (tripodArm i 2 (by norm_num)) = 1 :=
  degree_tripodArm_two i

example : degree (tripodArm 0 0 (by norm_num : (0 : ℝ) ∈ Icc 0 2)) = 3 :=
  degree_tripodJunction

example : MeasurableSet (skeleton ℝ) := measurableSet_skeleton fourPoint_real

example : lengthMeasure ℝ (Icc 0 1) = μH[1] (Icc 0 1 ∩ skeleton ℝ) :=
  lengthMeasure_apply measurableSet_Icc

end BGW.ContinuumTrees.RealTree
