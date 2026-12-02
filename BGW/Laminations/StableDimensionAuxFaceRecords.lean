/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.DecoratedFaces

/-!
# First returns between face records

Consecutive boundary times of a jump face satisfy the first-return criterion between face records.
-/

open Set Filter Topology TopologicalSpace BGW.Skorokhod

namespace BGW.Laminations.StableLaminationDimension

private theorem faceBoundary_record {Z : D 1 ℝ} {u a : unitInterval}
    (ha : a ∈ faceBoundary Z u) (r : unitInterval) (hr : r ∈ Icc u a) : Z a ≤ Z r := by
  rw [ha.2.2]
  exact cadlagWindowInf_le Z hr

/-- Two consecutive circle-boundary times of a jump face give a first return. -/
public theorem firstReturn_of_faceBoundary_gap (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hafter : DropsAfterPositiveJump Z) (hbefore : DropsBeforePositiveJump Z)
    {u a b : unitInterval} (hu : 0 < Z u - Function.leftLim Z u) (hab : a < b)
    (ha : a ∈ faceBoundary Z u) (hb : b ∈ faceBoundary Z u)
    (hgap : Disjoint (Ioo a b) (faceBoundary Z u)) : IsFirstReturn Z a b := by
  let v := jumpLabelPoint Z u 1
  have huv : u < v := (isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu).1
  have hu0 : 0 < u := by
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have e0 : u = (0 : unitInterval) := e
    rw [e0, leftLim_eq_of_isBot (f := Z) (a := (0 : unitInterval)) isBot_bot, sub_self] at hu
    exact (lt_irrefl _) hu
  have hv : Z v = Function.leftLim Z u := by
    simpa [v] using jumpLabelPoint_hit Z hZ1 hZpos hjump u 1
  have hba := faceBoundary_record hb a ⟨ha.1, hab.le⟩
  have hbl : Function.leftLim Z u ≤ Z b := by
    rcases hb.2.1.eq_or_lt with he | hlt
    · rw [he, hv]
    · exact ((isFirstReturn_iff Z hjump).mp
        (isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu)).2.2 b
          ⟨ha.1.trans_lt hab, hlt⟩ |>.le
  have heq : Z b = Z a := by
    apply hba.eq_of_not_lt
    intro hlt
    obtain ⟨q, hbq, hqa⟩ := exists_between hlt
    let x : unitInterval := ⟨(Z u - q) / (Z u - Function.leftLim Z u),
      div_nonneg (sub_nonneg.mpr (hqa.le.trans
        (faceBoundary_record ha u ⟨le_rfl, ha.1⟩))) hu.le,
      (div_le_one hu).mpr (sub_le_sub_left (hbl.trans hbq.le) _)⟩
    let r := jumpLabelPoint Z u x
    have hrq : Z r = q := by
      rw [jumpLabelPoint_hit Z hZ1 hZpos hjump]
      change Z u - (Z u - Function.leftLim Z u) *
        ((Z u - q) / (Z u - Function.leftLim Z u)) = q
      field_simp
      ring
    have hr := jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u x
    have har : a < r := lt_of_not_ge fun h =>
      hqa.not_ge (hrq ▸ faceBoundary_record ha r ⟨hr.1, h⟩)
    have hrb : r < b := by
      refine lt_of_le_of_ne ?_ (fun he => hbq.ne ((congrArg Z he).symm.trans hrq))
      exact sInf_le ⟨hb.1, by
        have he := jumpLabelPoint_hit Z hZ1 hZpos hjump u x
        rw [show Z (jumpLabelPoint Z u x) = q from hrq] at he
        exact hbq.le.trans_eq he⟩
    exact Set.disjoint_left.mp hgap ⟨har, hrb⟩ hr
  have hua : u < a := by
    apply lt_of_le_of_ne ha.1
    intro e
    have h := hafter u hu0 (huv.trans_le le_top) hu ((b : ℝ) - u)
      (sub_pos.mpr (e.trans_lt hab)) (sub_le_sub_right b.2.2 _)
    rw [show (u : ℝ) + ((b : ℝ) - u) = b by ring, ← hb.2.2, heq, ← e] at h
    exact (lt_irrefl _) h
  have hleft : Function.leftLim Z a = Z a := by
    apply le_antisymm (hjump a)
    by_contra! h
    have hl := hbefore a (hu0.trans hua) (hab.trans_le le_top) (sub_pos.mpr h)
      ((a : ℝ) - u) (sub_pos.mpr hua) (sub_le_self _ u.2.1)
    rw [show (a : ℝ) - ((a : ℝ) - u) = u by ring, ← ha.2.2] at hl
    exact h.not_ge hl.le
  apply (isFirstReturn_iff Z hjump).mpr
  refine ⟨hab, heq.trans hleft.symm, fun r hr => ?_⟩
  rw [hleft, ← heq]
  have hlow := faceBoundary_record hb r ⟨ha.1.trans hr.1.le, hr.2.le⟩
  apply lt_of_le_of_ne hlow
  intro h
  have hru : u ≤ r := ha.1.trans hr.1.le
  apply Set.disjoint_left.mp hgap hr
  refine ⟨hru, hr.2.le.trans hb.2.1, le_antisymm ?_ ?_⟩
  · apply le_cadlagWindowInf Z ⟨r, hru, le_rfl⟩
    intro w hw
    exact h.symm.le.trans (faceBoundary_record hb w ⟨hw.1, hw.2.trans hr.2.le⟩)
  · exact cadlagWindowInf_le Z (t := r) ⟨hru, le_rfl⟩

end BGW.Laminations.StableLaminationDimension
