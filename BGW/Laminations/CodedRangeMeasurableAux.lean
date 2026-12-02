/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.DecoratedFaces
public import BGW.Skorokhod.JumpMatching
import all BGW.Laminations.DecoratedFacesAux
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational approximation on decorated face boundaries

This proof-only module approximates a face-boundary point from both sides by special vertices
with rational labels. The two limits are separated by H1; right continuity identifies their common
running-minimum level.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

open DecoratedFaces

namespace CodedRangeMeasurable

private noncomputable def closureChordPoint
    (x : (unitInterval × unitInterval) × unitInterval) : ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

private theorem continuous_closureChordPoint : Continuous closureChordPoint := by
  unfold closureChordPoint
  fun_prop

private theorem eq_closureChordPoint {p : unitInterval × unitInterval} {z : ClosedDisk}
    (hz : z ∈ chord p.1 p.2) : ∃ u : unitInterval, z = closureChordPoint (p, u) := by
  change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
  rw [segment_eq_image] at hz
  obtain ⟨u, hu, hzu⟩ := hz
  exact ⟨⟨u, hu.1, hu.2⟩, Subtype.ext hzu.symm⟩

private theorem closureChordPoint_mem {E : Set (unitInterval × unitInterval)}
    {p : unitInterval × unitInterval} (hp : p ∈ E) (u : unitInterval) :
    closureChordPoint (p, u) ∈ codedSet E := by
  apply Or.inr
  exact Set.mem_iUnion₂.mpr ⟨p, hp, ⟨1 - (u : ℝ), (u : ℝ),
    sub_nonneg.mpr u.2.2, u.2.1, sub_add_cancel _ _, rfl⟩⟩

/-- Compact coded ranges depend only on the closure of the chord relation. -/
private theorem codedCompactsOfRelation_closure_aux (E : Set (unitInterval × unitInterval)) :
    codedCompactsOfRelation (closure E) = codedCompactsOfRelation E := by
  apply NonemptyCompacts.ext
  change closure (codedSet (closure E)) = closure (codedSet E)
  rw [(isCompact_codedSet_of_isClosed isClosed_closure).isClosed.closure_eq]
  apply le_antisymm
  · rintro z (hz | hz)
    · exact subset_closure (Or.inl hz)
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨u, rfl⟩ := eq_closureChordPoint hz
      obtain ⟨ps, hps, hlim⟩ := mem_closure_iff_seq_limit.mp hp
      apply isClosed_closure.mem_of_tendsto
        (continuous_closureChordPoint.continuousAt.tendsto.comp
          (hlim.prodMk_nhds tendsto_const_nhds))
      exact Eventually.of_forall fun n => subset_closure (closureChordPoint_mem (hps n) u)
  · rw [← (isCompact_codedSet_of_isClosed isClosed_closure).isClosed.closure_eq]
    apply closure_mono (s := codedSet E) (t := codedSet (closure E))
    rintro z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, subset_closure hp, hz⟩)

/-- Rational special vertices are dense in a positive-jump face boundary. -/
private theorem faceBoundary_subset_closure_range_jumpLabelPoint_rat_aux (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) {u : unitInterval} (hu : 0 < pathJump Z u) :
    faceBoundary Z u ⊆ closure (range fun q : ℚ =>
      jumpLabelPoint Z u (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
  let Δ : ℝ := Z u - Function.leftLim Z u
  have hΔ : 0 < Δ := hu
  have hfr : IsFirstReturn Z u (jumpLabelPoint Z u 1) :=
    isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
  have hfr' := (isFirstReturn_iff Z hjump).mp hfr
  have hu0 : 0 < u := pos_of_positive_jump Z hu
  have hu1 : u < 1 := hfr.1.trans_le le_top
  let c : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  intro r hr
  by_cases hru : r = u
  · apply subset_closure
    refine ⟨0, ?_⟩
    simp [hru]
  have hur : u < r := lt_of_le_of_ne hr.1 (Ne.symm hru)
  by_cases hrv : r = jumpLabelPoint Z u 1
  · apply subset_closure
    refine ⟨1, ?_⟩
    simp [hrv]
  have hrv' : r < jumpLabelPoint Z u 1 := lt_of_le_of_ne hr.2.1 hrv
  have hm_low : Function.leftLim Z u < Z r := by
    exact hfr'.2.2 r ⟨hur, hrv'⟩
  have hm_high : Z r < Z u := by
    have hdrop := hafter u hu0 hu1 hu ((r : ℝ) - u) (sub_pos.mpr hur)
      (sub_le_sub_right r.2.2 (u : ℝ))
    have htime : (u : ℝ) + ((r : ℝ) - u) = r := by ring
    rw [htime, ← hr.2.2] at hdrop
    exact hdrop
  let x : ℝ := (Z u - Z r) / Δ
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hm_high.le) hΔ.le
  have hx1 : x ≤ 1 := by
    apply (div_le_one hΔ).mpr
    dsimp [Δ]
    linarith
  have hx01 : 0 < x ∧ x < 1 := by
    constructor
    · exact lt_of_lt_of_le (div_pos (sub_pos.mpr hm_high) hΔ) (le_refl x)
    · exact (div_lt_one hΔ).mpr (by dsimp [Δ]; linarith)
  have hlevel : Z u - Δ * x = Z r := by
    dsimp [x]
    rw [mul_div_cancel₀ _ (ne_of_gt hΔ)]
    ring
  have hcx : (c x : ℝ) = x := by
    change ((Set.projIcc 0 1 zero_le_one x : unitInterval) : ℝ) = x
    rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩]
  have hcx0 : c 0 = 0 := by simp [c]
  have hcx1 : c 1 = 1 := by simp [c]
  have hcont : Continuous c := continuous_projIcc
  obtain ⟨qL, hqLmono, hqLlt, hqLlim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  obtain ⟨qR, hqRanti, hqRgt, hqRlim⟩ := Real.exists_seq_rat_strictAnti_tendsto x
  let L : ℕ → unitInterval := fun n => jumpLabelPoint Z u (c (qL n : ℝ))
  let R : ℕ → unitInterval := fun n => jumpLabelPoint Z u (c (qR n : ℝ))
  have hcL : Tendsto (fun n => c (qL n : ℝ)) atTop (𝓝 (c x)) :=
    hcont.continuousAt.tendsto.comp hqLlim
  have hcR : Tendsto (fun n => c (qR n : ℝ)) atTop (𝓝 (c x)) :=
    hcont.continuousAt.tendsto.comp hqRlim
  have hlevel_cont : Continuous (fun y : unitInterval => Z u - Δ * (y : ℝ)) := by
    fun_prop
  have hlevelL : Tendsto (fun n => Z u - Δ * (c (qL n : ℝ) : ℝ)) atTop (𝓝 (Z r)) := by
    simpa only [Function.comp_def, hcx, hlevel] using
      hlevel_cont.continuousAt.tendsto.comp hcL
  have hlevelR : Tendsto (fun n => Z u - Δ * (c (qR n : ℝ) : ℝ)) atTop (𝓝 (Z r)) := by
    simpa only [Function.comp_def, hcx, hlevel] using
      hlevel_cont.continuousAt.tendsto.comp hcR
  have hLmono : Monotone L := by
    intro m n hmn
    apply monotone_jumpLabelPoint Z (hjump u)
    exact monotone_projIcc zero_le_one (by exact_mod_cast hqLmono.monotone hmn)
  have hRanti : Antitone R := by
    intro m n hmn
    apply monotone_jumpLabelPoint Z (hjump u)
    exact monotone_projIcc zero_le_one (by exact_mod_cast hqRanti.antitone hmn)
  let a : unitInterval := ⨆ n, L n
  let b : unitInterval := ⨅ n, R n
  have hLa : Tendsto L atTop (𝓝 a) := tendsto_atTop_ciSup hLmono (OrderTop.bddAbove _)
  have hRb : Tendsto R atTop (𝓝 b) := tendsto_atTop_ciInf hRanti (OrderBot.bddBelow _)
  have hLface (n : ℕ) : L n ∈ faceBoundary Z u :=
    jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (c (qL n : ℝ))
  have hRface (n : ℕ) : R n ∈ faceBoundary Z u :=
    jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u (c (qR n : ℝ))
  have haface : a ∈ faceBoundary Z u :=
    (isClosed_faceBoundary Z hZ1 hZpos hbefore u).mem_of_tendsto hLa
      (Eventually.of_forall hLface)
  have hbface : b ∈ faceBoundary Z u :=
    (isClosed_faceBoundary Z hZ1 hZpos hbefore u).mem_of_tendsto hRb
      (Eventually.of_forall hRface)
  have hLn_a (n : ℕ) : L n ≤ a := le_ciSup (OrderTop.bddAbove _) n
  have hb_Rn (n : ℕ) : b ≤ R n := ciInf_le (OrderBot.bddBelow _) n
  have hL_xt (n : ℕ) : L n ≤ jumpLabelPoint Z u (c x) := by
    apply monotone_jumpLabelPoint Z (hjump u)
    exact monotone_projIcc zero_le_one (hqLlt n).le
  have hpxr : jumpLabelPoint Z u (c x) ≤ r := by
    apply sInf_le
    refine ⟨hr.1, ?_⟩
    change Z r ≤ Z u - Δ * (c x : ℝ)
    rw [hcx, hlevel]
  have ha_xt : a ≤ jumpLabelPoint Z u (c x) :=
    le_of_tendsto hLa (Eventually.of_forall hL_xt)
  have haZ : Z a ≤ Z r := by
    apply ge_of_tendsto hlevelL
    filter_upwards with n
    rw [haface.2.2]
    exact (cadlagWindowInf_le Z (t := L n) ⟨(hLface n).1, hLn_a n⟩).trans_eq
      (jumpLabelPoint_hit Z hZ1 hZpos hjump u (c (qL n : ℝ)))
  have hxa : jumpLabelPoint Z u (c x) ≤ a := by
    apply sInf_le
    exact ⟨haface.1, by rw [hcx, hlevel]; exact haZ⟩
  have hax : a = jumpLabelPoint Z u (c x) := le_antisymm ha_xt hxa
  have haZeq : Z a = Z r := by
    rw [hax, jumpLabelPoint_hit Z hZ1 hZpos hjump, hcx, hlevel]
  have hua : u < a := by
    apply lt_of_le_of_ne haface.1
    intro hua
    have : Z u = Z r := by rw [← haZeq, hua]
    linarith
  have hRraw : ∀ᶠ n in atTop, (qR n : ℝ) < 1 :=
    hqRlim.eventually (Iio_mem_nhds hx01.2)
  have hrR : ∀ᶠ n in atTop, r < R n := by
    filter_upwards [hRraw] with n hn
    apply lt_of_not_ge
    intro hRn
    have hcoe : (c (qR n : ℝ) : ℝ) = (qR n : ℝ) := by
      change ((Set.projIcc 0 1 zero_le_one (qR n : ℝ) : unitInterval) : ℝ) = (qR n : ℝ)
      rw [Set.projIcc_of_mem zero_le_one ⟨hx0.trans (hqRgt n).le, hn.le⟩]
    have hmul : Δ * x < Δ * (qR n : ℝ) :=
      mul_lt_mul_of_pos_left (hqRgt n) hΔ
    have hlt : Z u - Δ * (c (qR n : ℝ) : ℝ) < Z r := by
      rw [hcoe]
      nlinarith
    have hle : Z r ≤ Z (R n) := by
      rw [hr.2.2]
      exact cadlagWindowInf_le Z (t := R n) ⟨le_jumpLabelPoint Z u _, hRn⟩
    rw [jumpLabelPoint_hit Z hZ1 hZpos hjump] at hle
    exact hlt.not_ge hle
  have hrb : r ≤ b := ge_of_tendsto hRb (hrR.mono fun _ h => h.le)
  have hwithin : Tendsto R atTop (𝓝[Ici b] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hRb, Eventually.of_forall hb_Rn⟩
  have hZlim : Tendsto (fun n => Z (R n)) atTop (𝓝 (Z b)) :=
    (rightContinuousWithinAt_Ici_aux Z b).tendsto.comp hwithin
  have hZvalues : Tendsto (fun n => Z (R n)) atTop (𝓝 (Z r)) := by
    convert hlevelR using 1
    ext n
    exact jumpLabelPoint_hit Z hZ1 hZpos hjump u (c (qR n : ℝ))
  have hbZ : Z b = Z r := tendsto_nhds_unique hZlim hZvalues
  by_cases har : a = r
  · rw [← har]
    exact isClosed_closure.mem_of_tendsto hLa
      (Eventually.of_forall fun n => subset_closure ⟨qL n, rfl⟩)
  have hbr : b = r := by
    apply le_antisymm
    · by_contra! hrb'
      have hub : u < b := hur.trans hrb'
      have hwindow : cadlagWindowInf Z (u : ℝ) (b : ℝ) = Z r := by
        rw [← hbZ]
        exact hbface.2.2.symm
      have haIoo : a ∈ Ioo u b := ⟨hua, (le_of_tendsto hLa
        (Eventually.of_forall fun n => (hL_xt n).trans hpxr)).trans_lt hrb'⟩
      have hrIoo : r ∈ Ioo u b := ⟨hur, hrb'⟩
      exact har (hmin u b hub haIoo (haZeq.trans hwindow.symm) hrIoo hwindow.symm)
    · exact hrb
  rw [← hbr]
  exact isClosed_closure.mem_of_tendsto hRb
    (Eventually.of_forall fun n => subset_closure ⟨qR n, rfl⟩)

end CodedRangeMeasurable

end

end BGW.Laminations
