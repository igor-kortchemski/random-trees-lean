/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.MetricMeasure.IdentificationQuotient
public import BGW.ContinuumTrees.Gluing
public import BGW.Looptrees.CircleMetric
/-!
Narrow deterministic consumer checks for identification quotients and labelled-tree gluing.
-/
@[expose] public section
open scoped ENNReal NNReal Topology
namespace BGW.ContinuumTrees.RealTree
open Set Filter Topology Metric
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
private noncomputable def unitLabels : ℕ → UnitInterval01
  | 0 => ⟨0, by norm_num⟩
  | 1 => ⟨1, by norm_num⟩
  | _ + 2 => ⟨1 / 2, by norm_num⟩
private theorem unitLabels_mem_span {i : ℕ} :
    unitLabels (i + 2) ∈ span (fun j : Fin (i + 2) ↦ unitLabels j) := by
  refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
  rw [mem_segment_iff]
  change dist (0 : ℝ) (1 / 2) + dist (1 / 2 : ℝ) 1 = dist (0 : ℝ) 1
  norm_num [Real.dist_eq]
private theorem attachmentPoint_unit (i : ℕ) :
    attachmentPoint fourPoint_unit exists_isSegment_unit unitLabels i =
      if i = 0 then unitLabels 0 else unitLabels (i + 1) := by
  cases i with
  | zero => simp [attachmentPoint_zero]
  | succ i =>
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      apply attachmentPoint_of_mem_span
      simpa only [Nat.succ_eq_add_one] using unitLabels_mem_span (i := i)
private noncomputable def unitCircle (u : UnitInterval01) : AddCircle (1 : ℝ) := (u : ℝ)
private theorem lipschitz_unitCircle : LipschitzWith 1 unitCircle := by
  apply LipschitzWith.mk_one
  intro u v
  change dist ((u : ℝ) : AddCircle (1 : ℝ)) ((v : ℝ) : AddCircle (1 : ℝ)) ≤
    |(u : ℝ) - v|
  rw [← BGW.Looptrees.loopCircleDist_eq_addCircle_dist 1 zero_lt_one _ _ u.2 v.2]
  exact (BGW.Looptrees.loopCircleDist_laws 1 zero_le_one _ _ _ u.2 v.2 v.2).2.2.2.2
private theorem dist_gluProj_unit (u v : UnitInterval01) :
    dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u)
      (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ v) =
        dist (unitCircle u) (unitCircle v) := by
  let P := fun u : UnitInterval01 ↦ gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u
  have hpairs : ∀ i : GluIndex ⊤,
      dist (unitCircle (gluLeft unitLabels ⊤ i))
        (unitCircle (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤ i)) = 0 := by
    rintro ⟨_ | n, hi⟩
    · simp only [gluLeft, gluRight, unitLabels, attachmentPoint_zero]
      change dist ((1 : ℝ) : AddCircle (1 : ℝ)) ((0 : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [← BGW.Looptrees.loopCircleDist_eq_addCircle_dist 1 zero_lt_one _ _ (by norm_num)
        (by norm_num)]
      norm_num [BGW.Looptrees.loopCircleDist]
    · change dist (unitCircle (unitLabels (n + 2)))
        (unitCircle (attachmentPoint fourPoint_unit exists_isSegment_unit unitLabels (n + 1))) = 0
      rw [attachmentPoint_unit, ite_eq_right (by omega : n + 1 ≠ 0), dist_self]
  have hdown := IdentificationQuotient.le_dist_proj (gluLeft unitLabels ⊤)
    (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤) unitCircle
    lipschitz_unitCircle hpairs u v
  have h01 : P 0 = P 1 := by
    have h := gluProj_label_eq fourPoint_unit exists_isSegment_unit unitLabels
      (⟨0, by simp⟩ : GluIndex ⊤)
    rw [attachmentPoint_zero] at h
    exact h.symm
  have hwrap : ∀ {u v : UnitInterval01}, (u : ℝ) ≤ v →
      dist (P u) (P v) ≤ 1 - |(u : ℝ) - v| := by
    intro u v huv
    have hu0 := IdentificationQuotient.dist_proj_le (gluLeft unitLabels ⊤)
      (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤) u 0
    have h1v := IdentificationQuotient.dist_proj_le (gluLeft unitLabels ⊤)
      (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤) 1 v
    have htri := dist_triangle4 (P u) (P 0) (P 1) (P v)
    rw [h01, dist_self, add_zero] at htri
    rw [abs_of_nonpos (sub_nonpos.mpr huv)]
    have hu0' : dist (P u) (P 0) ≤ (u : ℝ) := by
      refine hu0.trans_eq ?_
      change |(u : ℝ) - 0| = (u : ℝ)
      rw [sub_zero, abs_of_nonneg u.2.1]
    have h1v' : dist (P 1) (P v) ≤ 1 - (v : ℝ) := by
      refine h1v.trans_eq ?_
      change |(1 : ℝ) - v| = 1 - (v : ℝ)
      exact abs_of_nonneg (by linarith [v.2.2])
    rw [h01] at hu0'
    linarith [hu0', h1v']
  apply le_antisymm _ hdown
  change dist (P u) (P v) ≤
    dist ((u : ℝ) : AddCircle (1 : ℝ)) ((v : ℝ) : AddCircle (1 : ℝ))
  rw [← BGW.Looptrees.loopCircleDist_eq_addCircle_dist 1 zero_lt_one _ _ u.2 v.2]
  rw [BGW.Looptrees.loopCircleDist]
  by_cases hshort : |(u : ℝ) - v| ≤ 1 - |(u : ℝ) - v|
  · rw [min_eq_left hshort]
    exact IdentificationQuotient.dist_proj_le _ _ _ _
  · rw [min_eq_right (le_of_not_ge hshort)]
    rcases le_total (u : ℝ) v with huv | hvu
    · exact hwrap huv
    · rw [dist_comm]
      rw [abs_sub_comm]
      exact hwrap hvu
private theorem exists_gluIsometryEquiv_unit :
    ∃ e : Glu fourPoint_unit exists_isSegment_unit unitLabels ⊤ ≃ᵢ AddCircle (1 : ℝ),
      ∀ u, e (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u) = unitCircle u := by
  let Gcore : IdentificationQuotient.Point (gluLeft unitLabels ⊤)
      (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤) → AddCircle (1 : ℝ) :=
    fun q ↦ unitCircle q.toX
  have hGcore : ∀ p q : IdentificationQuotient.Point (gluLeft unitLabels ⊤)
      (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤),
      Inseparable p q → Gcore p = Gcore q := by
    intro p q hpq
    rw [← dist_eq_zero]
    apply le_antisymm _ dist_nonneg
    rw [← dist_gluProj_unit]
    change dist p q ≤ 0
    exact (Metric.inseparable_iff.1 hpq).le
  let G : Glu fourPoint_unit exists_isSegment_unit unitLabels ⊤ → AddCircle (1 : ℝ) :=
    SeparationQuotient.lift Gcore hGcore
  have hG (u : UnitInterval01) :
      G (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u) = unitCircle u := rfl
  have hsurj : Function.Surjective G := by
    intro z
    have hz : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc 0 1 := by
      have himage : ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (0 : ℝ) (0 + 1) =
          Set.univ := AddCircle.coe_image_Icc_eq (p := (1 : ℝ)) (a := (0 : ℝ))
      have hz' : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Icc (0 : ℝ) (0 + 1) :=
        himage.symm ▸ Set.mem_univ z
      simpa only [zero_add] using hz'
    obtain ⟨r, hr, rfl⟩ := hz
    exact ⟨gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ ⟨r, hr⟩, hG _⟩
  have hinj : Function.Injective G := by
    intro z w hzw
    rw [← dist_eq_zero]
    obtain ⟨u, rfl⟩ := IdentificationQuotient.proj_surjective _ _ z
    obtain ⟨v, rfl⟩ := IdentificationQuotient.proj_surjective _ _ w
    change dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u)
      (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ v) = 0
    change G (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u) =
      G (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ v) at hzw
    rw [dist_gluProj_unit]
    have huv : unitCircle u = unitCircle v := by simpa only [hG] using hzw
    rw [huv, dist_self]
  let e : Glu fourPoint_unit exists_isSegment_unit unitLabels ⊤ ≃ᵢ AddCircle (1 : ℝ) :=
    { toEquiv := Equiv.ofBijective G ⟨hinj, hsurj⟩
      isometry_toFun := by
        intro z w
        obtain ⟨u, rfl⟩ := IdentificationQuotient.proj_surjective _ _ z
        obtain ⟨v, rfl⟩ := IdentificationQuotient.proj_surjective _ _ w
        change edist (G (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u))
          (G (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ v)) = _
        rw [edist_dist, edist_dist, hG, hG]
        exact congrArg ENNReal.ofReal (dist_gluProj_unit u v).symm }
  exact ⟨e, hG⟩
private theorem dist_gluProj_of_le_one {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    {N : ℕ∞} (hN : N ≤ 1) (u v : X) :
    dist (gluProj h4 hseg x N u) (gluProj h4 hseg x N v) = dist u v := by
  have : IsEmpty (GluIndex N) := by
    refine ⟨fun i ↦ ?_⟩
    have hi : (i.1 + 1 : ℕ∞) < 1 := lt_of_lt_of_le i.2 hN
    have hi' : i.1 + 1 < 1 := by exact_mod_cast hi
    omega
  apply le_antisymm (IdentificationQuotient.dist_proj_le _ _ _ _)
  exact IdentificationQuotient.le_dist_proj _ _ id LipschitzWith.id
    (fun i ↦ isEmptyElim i) u v
private example : dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤
    ⟨1 / 10, by norm_num⟩) (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤
    ⟨9 / 10, by norm_num⟩) = 1 / 5 := by
  rw [dist_gluProj_unit]
  change dist ((1 / 10 : ℝ) : AddCircle (1 : ℝ)) ((9 / 10 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [← BGW.Looptrees.loopCircleDist_eq_addCircle_dist 1 zero_lt_one _ _ (by norm_num)
    (by norm_num)]
  norm_num [BGW.Looptrees.loopCircleDist]
private example : dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels 1
    ⟨1 / 10, by norm_num⟩) (gluProj fourPoint_unit exists_isSegment_unit unitLabels 1
    ⟨9 / 10, by norm_num⟩) = 4 / 5 := by
  rw [dist_gluProj_of_le_one _ _ _ (by simp)]
  change |(1 / 10 : ℝ) - 9 / 10| = 4 / 5
  norm_num
private noncomputable def collisionLabels : ℕ → UnitInterval01
  | 0 => ⟨0, by norm_num⟩
  | 1 => ⟨1, by norm_num⟩
  | _ + 2 => ⟨0, by norm_num⟩
private example : attachmentPoint fourPoint_unit exists_isSegment_unit collisionLabels 1 =
    collisionLabels 2 := by
  apply attachmentPoint_of_mem_span
  simpa only [collisionLabels] using
    (sample_mem_span (fun j : Fin 2 ↦ collisionLabels j) (0 : Fin 2))
private theorem dist_unit_three_top (u v : UnitInterval01) :
    dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels 3 u)
      (gluProj fourPoint_unit exists_isSegment_unit unitLabels 3 v) =
    dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ u)
      (gluProj fourPoint_unit exists_isSegment_unit unitLabels ⊤ v) := by
  have hf : ∀ i : GluIndex 3,
      IdentificationQuotient.IsPrescribedPair (gluLeft unitLabels ⊤)
        (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤)
        (gluLeft unitLabels 3 i) (gluRight fourPoint_unit exists_isSegment_unit unitLabels 3 i) ∨
        gluLeft unitLabels 3 i = gluRight fourPoint_unit exists_isSegment_unit unitLabels 3 i := by
    intro i
    exact Or.inl ⟨⟨i.1, lt_of_lt_of_le i.2 le_top⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hb : ∀ i : GluIndex ⊤,
      IdentificationQuotient.IsPrescribedPair (gluLeft unitLabels 3)
        (gluRight fourPoint_unit exists_isSegment_unit unitLabels 3)
        (gluLeft unitLabels ⊤ i)
          (gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤ i) ∨
        gluLeft unitLabels ⊤ i =
          gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤ i := by
    rintro ⟨_ | _ | n, hi⟩
    · exact Or.inl ⟨⟨0, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨⟨1, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩
    · apply Or.inr
      change unitLabels (n + 2 + 1) = attachmentPoint fourPoint_unit exists_isSegment_unit
        unitLabels (n + 2)
      rw [attachmentPoint_unit, ite_eq_right (by omega)]
  have hu := IdentificationQuotient.dist_proj_map_le (a := gluLeft unitLabels 3)
    (b := gluRight fourPoint_unit exists_isSegment_unit unitLabels 3) id LipschitzWith.id hf u v
  have hd := IdentificationQuotient.dist_proj_map_le (a := gluLeft unitLabels ⊤)
    (b := gluRight fourPoint_unit exists_isSegment_unit unitLabels ⊤)
    (a' := gluLeft unitLabels 3)
    (b' := gluRight fourPoint_unit exists_isSegment_unit unitLabels 3) id LipschitzWith.id hb u v
  exact le_antisymm hd hu
private theorem dist_collision_unit_three (u v : UnitInterval01) :
    dist (gluProj fourPoint_unit exists_isSegment_unit collisionLabels 3 u)
      (gluProj fourPoint_unit exists_isSegment_unit collisionLabels 3 v) =
    dist (gluProj fourPoint_unit exists_isSegment_unit unitLabels 3 u)
      (gluProj fourPoint_unit exists_isSegment_unit unitLabels 3 v) := by
  have hf : ∀ i : GluIndex 3,
      IdentificationQuotient.IsPrescribedPair (gluLeft unitLabels 3)
        (gluRight fourPoint_unit exists_isSegment_unit unitLabels 3)
        (gluLeft collisionLabels 3 i)
        (gluRight fourPoint_unit exists_isSegment_unit collisionLabels 3 i) ∨
        gluLeft collisionLabels 3 i =
          gluRight fourPoint_unit exists_isSegment_unit collisionLabels 3 i := by
    rintro ⟨_ | _ | n, hi⟩
    · apply Or.inl
      refine ⟨⟨0, by norm_num⟩, Or.inl ⟨?_, ?_⟩⟩
      · change unitLabels 1 = collisionLabels 1
        rfl
      · simp only [gluRight, attachmentPoint_zero, unitLabels, collisionLabels]
    · apply Or.inr
      change collisionLabels 2 = attachmentPoint fourPoint_unit exists_isSegment_unit
        collisionLabels 1
      symm
      apply attachmentPoint_of_mem_span
      simpa only [collisionLabels] using
        (sample_mem_span (fun j : Fin 2 ↦ collisionLabels j) (0 : Fin 2))
    · have : n + 3 < 3 := by exact_mod_cast hi
      omega
  have hb : ∀ i : GluIndex 3,
      IdentificationQuotient.IsPrescribedPair (gluLeft collisionLabels 3)
        (gluRight fourPoint_unit exists_isSegment_unit collisionLabels 3)
        (gluLeft unitLabels 3 i) (gluRight fourPoint_unit exists_isSegment_unit unitLabels 3 i) ∨
        gluLeft unitLabels 3 i = gluRight fourPoint_unit exists_isSegment_unit unitLabels 3 i := by
    rintro ⟨_ | _ | n, hi⟩
    · apply Or.inl
      refine ⟨⟨0, by norm_num⟩, Or.inl ⟨?_, ?_⟩⟩
      · change unitLabels 1 = collisionLabels 1
        rfl
      · simp only [gluRight, attachmentPoint_zero, unitLabels, collisionLabels]
    · apply Or.inr
      change unitLabels 2 = attachmentPoint fourPoint_unit exists_isSegment_unit unitLabels 1
      symm
      apply attachmentPoint_of_mem_span
      exact unitLabels_mem_span
    · have : n + 3 < 3 := by exact_mod_cast hi
      omega
  have hu := IdentificationQuotient.dist_proj_map_le (a := gluLeft collisionLabels 3)
    (b := gluRight fourPoint_unit exists_isSegment_unit collisionLabels 3) id LipschitzWith.id
      hf u v
  have hd := IdentificationQuotient.dist_proj_map_le (a := gluLeft unitLabels 3)
    (b := gluRight fourPoint_unit exists_isSegment_unit unitLabels 3)
    (a' := gluLeft collisionLabels 3)
    (b' := gluRight fourPoint_unit exists_isSegment_unit collisionLabels 3) id LipschitzWith.id
      hb u v
  exact le_antisymm hd hu
private example : dist (gluProj fourPoint_unit exists_isSegment_unit collisionLabels 3
    ⟨1 / 10, by norm_num⟩) (gluProj fourPoint_unit exists_isSegment_unit collisionLabels 3
    ⟨9 / 10, by norm_num⟩) = 1 / 5 := by
  rw [dist_collision_unit_three, dist_unit_three_top]
  rw [dist_gluProj_unit]
  change dist ((1 / 10 : ℝ) : AddCircle (1 : ℝ)) ((9 / 10 : ℝ) : AddCircle (1 : ℝ)) = _
  rw [← BGW.Looptrees.loopCircleDist_eq_addCircle_dist 1 zero_lt_one _ _ (by norm_num)
    (by norm_num)]
  norm_num [BGW.Looptrees.loopCircleDist]
private noncomputable def interiorLabels : ℕ → UnitInterval01
  | 0 => ⟨0, by norm_num⟩
  | 1 => ⟨1, by norm_num⟩
  | 2 => ⟨1 / 3, by norm_num⟩
  | _ => ⟨0, by norm_num⟩
private example : interiorLabels 2 ≠ interiorLabels 0 ∧
    interiorLabels 2 ≠ interiorLabels 1 ∧
    attachmentPoint fourPoint_unit exists_isSegment_unit interiorLabels 1 = interiorLabels 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have hv := congrArg (fun u : UnitInterval01 ↦ (u : ℝ)) h
    norm_num [interiorLabels] at hv
  · intro h; have hv := congrArg (fun u : UnitInterval01 ↦ (u : ℝ)) h
    norm_num [interiorLabels] at hv
  apply attachmentPoint_of_mem_span; refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
  rw [mem_segment_iff]
  change dist (0 : ℝ) (1 / 3) + dist (1 / 3 : ℝ) 1 = dist (0 : ℝ) 1
  norm_num [Real.dist_eq]
private theorem dimH_unit_univ : dimH (Set.univ : Set UnitInterval01) = 1 := by
  have h := (isometry_subtype_coe : Isometry (fun x : UnitInterval01 ↦ (x : ℝ))).dimH_image
    (Set.univ : Set UnitInterval01)
  have himage : (fun x : UnitInterval01 ↦ (x : ℝ)) '' Set.univ = Set.Icc 0 1 := by
    ext x
    exact ⟨by rintro ⟨y, _, rfl⟩; exact y.2,
      fun hx ↦ ⟨⟨x, hx⟩, Set.mem_univ _, rfl⟩⟩
  rw [himage] at h
  rw [← h]
  simpa only [segment_eq_Icc (zero_le_one : (0 : ℝ) ≤ 1)] using
    (Real.dimH_segment (x := (0 : ℝ)) (y := 1) (by norm_num))
private example : dimH (Set.univ : Set (Glu fourPoint_unit exists_isSegment_unit
    unitLabels ⊤)) ≤ 1 := by
  apply (dimH_univ_glu_le fourPoint_unit exists_isSegment_unit unitLabels ⊤).trans_eq
  exact dimH_unit_univ
private def extendUnitTuple (y : Fin 3 → UnitInterval01) (z : UnitInterval01) : ℕ →
  UnitInterval01 :=
  fun i ↦ if h : i < 3 then y ⟨i, h⟩ else z
private example (y : Fin 3 → UnitInterval01) (z w : UnitInterval01) :
    ∃ e : Glu fourPoint_unit exists_isSegment_unit (extendUnitTuple y z) 3 ≃ᵢ
      Glu fourPoint_unit exists_isSegment_unit (extendUnitTuple y w) 3,
      ∀ u, e (gluProj fourPoint_unit exists_isSegment_unit (extendUnitTuple y z) 3 u) =
        gluProj fourPoint_unit exists_isSegment_unit (extendUnitTuple y w) 3 u := by
  apply exists_gluIsometryEquiv_of_eq
  intro i hi
  have hi' : i < 3 := by exact_mod_cast hi
  simp [extendUnitTuple, hi']
private def tripodCenter : Tripod := tripodArm 0 0 (by norm_num)
private def tripodEnd (i : Fin 3) : Tripod := tripodArm i 2 (by norm_num)
private noncomputable def tripodMid (i : Fin 3) : Tripod := tripodArm i (3 / 2) (by norm_num)
private noncomputable def tripodLabels : ℕ → Tripod
  | 0 => tripodEnd 0
  | 1 => tripodEnd 1
  | 2 => tripodEnd 2
  | _ => tripodCenter
private theorem center_mem_tripodLabelSpan (i : ℕ) :
    tripodCenter ∈ span (fun j : Fin (i + 2) ↦ tripodLabels j) := by
  refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
  rw [mem_segment_iff]
  norm_num [tripodCenter, tripodEnd, tripodLabels, dist_tripodArm, tripodArm_zero]
private theorem attachmentPoint_tripod_zero :
    attachmentPoint fourPoint_tripod exists_isSegment_tripod tripodLabels 0 = tripodEnd 0 := by
  unfold attachmentPoint
  symm
  apply eq_spanProjection fourPoint_tripod exists_isSegment_tripod
    (fun j : Fin 1 ↦ tripodLabels j) (tripodLabels 1) (tripodEnd 0) (sample_mem_span _ 0)
  intro q hq
  have hqeq : q = tripodEnd 0 := by
    simp only [span, mem_iUnion] at hq
    obtain ⟨i, j, hq⟩ := hq
    fin_cases i
    fin_cases j
    rw [mem_segment_iff] at hq
    change dist (tripodEnd 0) q + dist q (tripodEnd 0) = dist (tripodEnd 0) (tripodEnd 0) at hq
    rw [dist_self] at hq
    have hd : dist q (tripodEnd 0) = 0 := by
      have hq' : dist q (tripodEnd 0) + dist q (tripodEnd 0) = 0 := by
        simpa [dist_comm] using hq
      linarith [dist_nonneg (x := q) (y := tripodEnd 0)]
    exact dist_eq_zero.mp hd
  subst q
  simp
private theorem attachmentPoint_tripod_one :
    attachmentPoint fourPoint_tripod exists_isSegment_tripod tripodLabels 1 = tripodCenter := by
  unfold attachmentPoint
  symm
  apply eq_spanProjection fourPoint_tripod exists_isSegment_tripod
    (fun j : Fin 2 ↦ tripodLabels j) (tripodLabels 2) tripodCenter
    (center_mem_tripodLabelSpan 0)
  intro q hq
  change dist (tripodEnd 2) tripodCenter ≤ dist (tripodEnd 2) q
  rw [show dist (tripodEnd 2) tripodCenter = 2 by
    norm_num [tripodEnd, tripodCenter, dist_tripodArm, tripodArm_zero]]
  rcases tripod_eq_arm q with ⟨i, r, hr, rfl⟩
  fin_cases i
  · norm_num [tripodEnd, dist_tripodArm]
    linarith [hr.1]
  · norm_num [tripodEnd, dist_tripodArm, tripodArm_zero]
    linarith [hr.1]
  · simp only [span, mem_iUnion] at hq
    obtain ⟨j, k, hq⟩ := hq
    rw [mem_segment_iff] at hq
    fin_cases j <;> fin_cases k <;>
      norm_num [tripodLabels, tripodEnd, dist_tripodArm, tripodArm_zero] at hq ⊢
    all_goals have hr0 : r = 0 := by linarith [hr.1, hr.2]
    all_goals simp [hr0]
private def tripodTent (i : Fin 3) (z : Tripod) : ℝ := min (z.val i) (2 - z.val i)
private theorem tripodTent_arm (i j : Fin 3) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 2) :
    tripodTent i (tripodArm j r hr) = if i = j then min r (2 - r) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [tripodTent, tripodArm_apply]
  · simp [tripodTent, tripodArm_apply, hij, Ne.symm hij]
private theorem lipschitz_tripodTent (i : Fin 3) : LipschitzWith 1 (tripodTent i) := by
  apply LipschitzWith.mk_one; intro z w
  rcases tripod_eq_arm z with ⟨j, r, hr, rfl⟩
  rcases tripod_eq_arm w with ⟨k, s, hs, rfl⟩
  rcases abs_cases (r - s) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [tripodTent_arm, Real.dist_eq, dist_tripodArm, min_def, habs] <;>
    (try split_ifs) <;> (try rw [abs_le]) <;> (try constructor) <;>
      linarith [hr.1, hr.2, hs.1, hs.2]
private theorem tripodTent_center (i : Fin 3) : tripodTent i tripodCenter = 0 := by
  simp [tripodTent, tripodCenter, tripodArm_apply]
private theorem tripodTent_end (i j : Fin 3) : tripodTent i (tripodEnd j) = 0 := by
  by_cases hij : i = j
  · subst j; simp [tripodTent, tripodEnd, tripodArm_apply]
  · simp [tripodTent, tripodEnd, tripodArm_apply, Ne.symm hij]
private noncomputable def tripodTentDiff (z : Tripod) : ℝ := tripodTent 0 z - tripodTent 1 z
private theorem lipschitz_tripodTentDiff : LipschitzWith 1 tripodTentDiff := by
  apply LipschitzWith.mk_one; intro z w
  rcases tripod_eq_arm z with ⟨i, r, hr, rfl⟩
  rcases tripod_eq_arm w with ⟨j, s, hs, rfl⟩
  rcases abs_cases (r - s) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    fin_cases i <;> fin_cases j <;>
    simp [tripodTentDiff, tripodTent_arm, Real.dist_eq, dist_tripodArm, min_def, habs] <;>
    (try split_ifs) <;> (try rw [abs_le]) <;> (try constructor) <;>
      linarith [hr.1, hr.2, hs.1, hs.2]
private theorem dist_tripod_arm_midpoints (N : ℕ∞) (hN : (2 : ℕ∞) ≤ N) :
    dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 0))
      (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 1)) = 1 := by
  have hpairs : ∀ i : GluIndex N,
      dist (tripodTentDiff (gluLeft tripodLabels N i))
        (tripodTentDiff (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels N i)) =
          0 := by
    simp only [gluLeft, gluRight]
    rintro ⟨_ | _ | n, hi⟩
    · rw [attachmentPoint_tripod_zero]
      simp [tripodLabels, tripodTentDiff, tripodTent_end]
    · rw [attachmentPoint_tripod_one]
      simp [tripodLabels, tripodTentDiff, tripodTent_end, tripodTent_center]
    · have ha : attachmentPoint fourPoint_tripod exists_isSegment_tripod tripodLabels (n + 2) =
          tripodCenter := by
        apply attachmentPoint_of_mem_span
        simpa only [tripodLabels, Nat.add_assoc] using center_mem_tripodLabelSpan (n + 1)
      rw [ha]
      change dist (tripodTentDiff tripodCenter) (tripodTentDiff tripodCenter) = 0
      exact dist_self _
  have hlow := IdentificationQuotient.le_dist_proj (gluLeft tripodLabels N)
    (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels N) tripodTentDiff
    lipschitz_tripodTentDiff hpairs (tripodMid 0) (tripodMid 1)
  have hlow' : 1 ≤ dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N
      (tripodMid 0)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N
      (tripodMid 1)) := by
    convert hlow using 1
    · norm_num [tripodTentDiff, tripodMid, tripodTent_arm, Real.dist_eq]
    · rfl
  apply le_antisymm _ hlow'
  have heq : gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 0) =
      gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 1) := by
    have h := gluProj_label_eq fourPoint_tripod exists_isSegment_tripod tripodLabels
      (⟨0, lt_of_lt_of_le (by norm_num) hN⟩ : GluIndex N)
    simp only [tripodLabels] at h
    rw [attachmentPoint_tripod_zero] at h
    exact h.symm
  calc
    dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 0))
        (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 1)) ≤
        dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 0))
          (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 0)) +
        dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 0))
          (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 1)) +
        dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodEnd 1))
          (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels N (tripodMid 1)) :=
      dist_triangle4 _ _ _ _
    _ ≤ 1 := by
      rw [heq, dist_self, add_zero]
      simp only [gluProj]
      simp only [gluProj] at heq
      have h₁ := IdentificationQuotient.dist_proj_le (gluLeft tripodLabels N)
        (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels N) (tripodMid 0)
          (tripodEnd 0)
      have h₂ := IdentificationQuotient.dist_proj_le (gluLeft tripodLabels N)
        (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels N) (tripodEnd 1)
          (tripodMid 1)
      rw [heq] at h₁
      norm_num [tripodMid, tripodEnd, dist_tripodArm] at h₁ h₂ ⊢
      linarith
private example : dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
    (tripodMid 0)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
    (tripodMid 1)) = 1 ∧ dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 2
    (tripodMid 0)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 2
    (tripodMid 1)) = 1 := by
  have hmid0 : tripodMid 0 ∈ span (fun j : Fin 2 ↦ tripodLabels j) := by
    refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
    rw [mem_segment_iff]
    norm_num [tripodMid, tripodEnd, tripodLabels, dist_tripodArm]
  have hmid1 : tripodMid 1 ∈ span (fun j : Fin 2 ↦ tripodLabels j) := by
    refine mem_iUnion_of_mem 0 (mem_iUnion_of_mem 1 ?_)
    rw [mem_segment_iff]
    norm_num [tripodMid, tripodEnd, tripodLabels, dist_tripodArm]
  have hprefix := dist_gluProj_prefix_eq fourPoint_tripod exists_isSegment_tripod tripodLabels
    (k := 1) (N := 3) (by norm_num) hmid0 hmid1
  exact ⟨hprefix.symm.trans (dist_tripod_arm_midpoints 2 (by norm_num)),
    dist_tripod_arm_midpoints 2 (by norm_num)⟩
private example : dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
    (tripodMid 2)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
    tripodCenter) = 1 / 2 := by
  have hpairs : ∀ i : GluIndex 3,
      dist (tripodTent 2 (gluLeft tripodLabels 3 i))
        (tripodTent 2 (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 3 i)) = 0
          := by
    simp only [gluLeft, gluRight]
    rintro ⟨_ | _ | n, hi⟩
    · rw [attachmentPoint_tripod_zero]
      simp [tripodLabels, tripodTent_end]
    · rw [attachmentPoint_tripod_one]
      simp [tripodLabels, tripodTent_end, tripodTent_center]
    · have : n + 3 < 3 := by exact_mod_cast hi
      omega
  have hlow := IdentificationQuotient.le_dist_proj (gluLeft tripodLabels 3)
    (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 3) (tripodTent 2)
    (lipschitz_tripodTent 2) hpairs (tripodMid 2) tripodCenter
  have hlow' : 1 / 2 ≤ dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
      (tripodMid 2)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3
      tripodCenter) := by
    convert hlow using 1
    · norm_num [tripodMid, tripodTent_arm, tripodTent_center, Real.dist_eq]
    · rfl
  apply le_antisymm _ hlow'
  have heq : gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 (tripodEnd 2) =
      gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 tripodCenter := by
    have h := gluProj_label_eq fourPoint_tripod exists_isSegment_tripod tripodLabels
      (⟨1, by norm_num⟩ : GluIndex 3)
    simp only [tripodLabels] at h
    rw [attachmentPoint_tripod_one] at h
    exact h
  calc
    dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 (tripodMid 2))
        (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 tripodCenter) ≤
        dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 (tripodMid 2))
          (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 (tripodEnd 2)) +
        dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 (tripodEnd 2))
          (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 3 tripodCenter) :=
      dist_triangle _ _ _
    _ ≤ 1 / 2 := by
      rw [heq, dist_self, add_zero]
      simp only [gluProj]
      have h := IdentificationQuotient.dist_proj_le (gluLeft tripodLabels 3)
        (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 3) (tripodMid 2)
          (tripodEnd 2)
      simp only [gluProj] at heq
      rw [heq] at h
      norm_num [tripodMid, tripodEnd, dist_tripodArm] at h ⊢
      exact h
private example : dist (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 2
    (tripodMid 2)) (gluProj fourPoint_tripod exists_isSegment_tripod tripodLabels 2
    tripodCenter) = 3 / 2 := by
  have hpairs : ∀ i : GluIndex 2,
      dist (dist (gluLeft tripodLabels 2 i) tripodCenter)
        (dist (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2 i)
          tripodCenter) = 0 := by
    simp only [gluLeft, gluRight]
    rintro ⟨_ | n, hi⟩
    · rw [attachmentPoint_tripod_zero]
      norm_num [tripodLabels, tripodEnd, tripodCenter, dist_tripodArm, Real.dist_eq]
    · have : n + 2 < 2 := by exact_mod_cast hi
      omega
  have hlow := IdentificationQuotient.le_dist_proj (gluLeft tripodLabels 2)
    (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2)
    (fun z ↦ dist z tripodCenter) (LipschitzWith.dist_left tripodCenter) hpairs
    (tripodMid 2) tripodCenter
  change dist (IdentificationQuotient.proj (gluLeft tripodLabels 2)
    (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2) (tripodMid 2))
    (IdentificationQuotient.proj (gluLeft tripodLabels 2)
      (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2) tripodCenter) = 3 / 2
  have hup : dist (IdentificationQuotient.proj (gluLeft tripodLabels 2)
      (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2) (tripodMid 2))
      (IdentificationQuotient.proj (gluLeft tripodLabels 2)
        (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2) tripodCenter) ≤
      3 / 2 := by
    convert IdentificationQuotient.dist_proj_le (gluLeft tripodLabels 2)
      (gluRight fourPoint_tripod exists_isSegment_tripod tripodLabels 2) (tripodMid 2)
        tripodCenter using 1;
      norm_num [tripodMid, tripodCenter, dist_tripodArm]
  exact le_antisymm hup (by simpa [tripodMid, tripodCenter, dist_tripodArm] using hlow)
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
private def tripodTwo : Fin 2 → Tripod := ![tripodEnd 0, tripodEnd 1]
private theorem netRadius_tripodTwo : netRadius tripodTwo = 4 := by
  have hnet : ∀ ε : ℝ, 4 < ε → IsNet tripodTwo ε := by
    intro ε hε z
    rcases tripod_eq_arm z with ⟨i, r, hr, rfl⟩
    fin_cases i
    · refine ⟨0, ?_⟩
      change dist (tripodArm 0 r hr) (tripodTwo 0) < ε
      rw [show dist (tripodArm 0 r hr) (tripodTwo 0) = 2 - r by
        norm_num [tripodTwo, tripodEnd, dist_tripodArm, abs_of_nonpos (sub_nonpos.mpr hr.2)]]
      exact (sub_le_self 2 hr.1).trans_lt (lt_of_le_of_lt (by norm_num : (2 : ℝ) ≤ 4) hε)
    · refine ⟨1, ?_⟩
      change dist (tripodArm 1 r hr) (tripodTwo 1) < ε
      rw [show dist (tripodArm 1 r hr) (tripodTwo 1) = 2 - r by
        norm_num [tripodTwo, tripodEnd, dist_tripodArm, abs_of_nonpos (sub_nonpos.mpr hr.2)]]
      exact (sub_le_self 2 hr.1).trans_lt (lt_of_le_of_lt (by norm_num : (2 : ℝ) ≤ 4) hε)
    · refine ⟨0, ?_⟩
      change dist (tripodArm 2 r hr) (tripodTwo 0) < ε
      rw [show dist (tripodArm 2 r hr) (tripodTwo 0) = r + 2 by
        norm_num [tripodTwo, tripodEnd, dist_tripodArm, tripodArm_zero]]
      exact lt_of_le_of_lt (by linarith [hr.2] : r + 2 ≤ 4) hε
  apply le_antisymm
  · apply le_of_forall_pos_le_add; intro δ hδ
    have hbdd : BddBelow {ε : ℝ | 0 < ε ∧ IsNet tripodTwo ε} :=
      ⟨0, by rintro ε ⟨hε, _⟩; exact hε.le⟩
    exact csInf_le hbdd ⟨by linarith, hnet (4 + δ) (by linarith)⟩
  · apply le_csInf (s := {ε : ℝ | 0 < ε ∧ IsNet tripodTwo ε})
      ⟨5, ⟨by norm_num, hnet 5 (by norm_num)⟩⟩
    rintro ε ⟨hε, hn⟩
    obtain ⟨i, hi⟩ := hn (tripodEnd 2); fin_cases i
    all_goals norm_num [tripodTwo, tripodEnd, dist_tripodArm, abs_of_nonneg] at hi
    all_goals exact hi.le
end BGW.ContinuumTrees.RealTree

private example : Filter.Tendsto (fun k : ℕ ↦ GromovHausdorff.ghDist
    (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_unit
      BGW.ContinuumTrees.RealTree.exists_isSegment_unit
      (TopologicalSpace.denseSeq BGW.ContinuumTrees.RealTree.UnitInterval01) (k + 1 : ℕ∞))
    (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_unit
      BGW.ContinuumTrees.RealTree.exists_isSegment_unit
      (TopologicalSpace.denseSeq BGW.ContinuumTrees.RealTree.UnitInterval01) ⊤))
    Filter.atTop (𝓝 0) := by
  exact BGW.ContinuumTrees.RealTree.tendsto_ghDist_glu_prefix
    BGW.ContinuumTrees.RealTree.fourPoint_unit BGW.ContinuumTrees.RealTree.exists_isSegment_unit _
    (TopologicalSpace.denseRange_denseSeq BGW.ContinuumTrees.RealTree.UnitInterval01)

private example {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {ι : Type*} (a b : ι → X) :
    GromovHausdorff.ghDist (BGW.MetricMeasure.IdentificationQuotient.Space a b)
      (BGW.MetricMeasure.IdentificationQuotient.Space a b) ≤ 0 := by
  simp [GromovHausdorff.ghDist]

private example {X : Type*} [MetricSpace X] (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment a b γ)
    (x : ℕ → X) (N : ℕ∞) :
    Nonempty (BGW.ContinuumTrees.RealTree.Glu h4 hseg x N) := inferInstance

private example :
    letI : CompactSpace BGW.ContinuumTrees.RealTree.Tripod :=
      isCompact_iff_compactSpace.mp BGW.ContinuumTrees.RealTree.isCompact_tripodSet
    GromovHausdorff.ghDist
    (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_tripod
      BGW.ContinuumTrees.RealTree.exists_isSegment_tripod
      BGW.ContinuumTrees.RealTree.tripodLabels 2)
    (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_tripod
      BGW.ContinuumTrees.RealTree.exists_isSegment_tripod
      BGW.ContinuumTrees.RealTree.tripodLabels 3) ≤ 8 :=
  letI : CompactSpace BGW.ContinuumTrees.RealTree.Tripod :=
    isCompact_iff_compactSpace.mp BGW.ContinuumTrees.RealTree.isCompact_tripodSet
  by
    calc
      GromovHausdorff.ghDist
          (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_tripod
            BGW.ContinuumTrees.RealTree.exists_isSegment_tripod
            BGW.ContinuumTrees.RealTree.tripodLabels 2)
          (BGW.ContinuumTrees.RealTree.Glu BGW.ContinuumTrees.RealTree.fourPoint_tripod
            BGW.ContinuumTrees.RealTree.exists_isSegment_tripod
            BGW.ContinuumTrees.RealTree.tripodLabels 3) ≤
          2 * BGW.ContinuumTrees.RealTree.netRadius
            (fun j : Fin (1 + 1) ↦ BGW.ContinuumTrees.RealTree.tripodLabels j) :=
        BGW.ContinuumTrees.RealTree.ghDist_glu_prefix_le
          BGW.ContinuumTrees.RealTree.fourPoint_tripod
          BGW.ContinuumTrees.RealTree.exists_isSegment_tripod
          BGW.ContinuumTrees.RealTree.tripodLabels (by norm_num)
      _ = 8 := by
        have heq : (fun j : Fin (1 + 1) ↦ BGW.ContinuumTrees.RealTree.tripodLabels j) =
            BGW.ContinuumTrees.RealTree.tripodTwo := by
          funext j
          fin_cases j <;> rfl
        rw [heq, BGW.ContinuumTrees.RealTree.netRadius_tripodTwo]
        norm_num
