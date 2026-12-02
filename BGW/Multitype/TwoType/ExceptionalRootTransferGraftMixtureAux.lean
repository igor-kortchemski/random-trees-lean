/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.ExceptionalRootTransferShiftedCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedCornerAux

/-!
# Finite mixtures over dominant-graft summaries

Retaining the summary weights in the exact conditional law gives a single bound for an
event that may depend on the selected count cell.
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem weighted_summary_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (a b U V : ℕ) (hb : 0 < b)
    (hcell : 0 < countNormalizer w .even (N - 1 - V) (A - a - U)) (Ev : TwoTypeTree → Prop) :
    (shiftedRootCountLaw w N A h).toOuterMeasure
      {t | rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
        ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} ≤
      ((shiftedRootCountLaw w N A h).map fun t =>
        rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) *
      (countPMF w .even (N - 1 - V) (A - a - U) hcell).toOuterMeasure {c | Ev c.1} := by
  classical
  set p := shiftedRootCountLaw w N A h with hp
  let F : CountCell .even N A → ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun t =>
    (rootConditioningSummary (rootGraftData t.1.tree), dominantGraftTree (rootGraftData t.1.tree))
  let S : Set (((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree) :=
    {x | x.1 = ((a, b), (U, V)) ∧ ∃ g, x.2 = some g ∧ Ev g}
  have hpre : {t : CountCell .even N A |
      rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} = F ⁻¹' S := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let κ : CountCell .even (N - 1 - V) (A - a - U) →
      ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun c => (((a, b), (U, V)), some c.1)
  have hκ : Function.Injective κ := by
    intro c c' hcc
    apply Subtype.ext
    simpa [κ] using hcc
  have hsupp : Function.support (S.indicator (p.map F)) ⊆ Set.range κ := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    have hxp : x ∈ (p.map F).support := by
      intro h0
      exact hx (by rw [Set.indicator_of_mem hxS]; exact h0)
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxp
    obtain ⟨hs, g, hg, -⟩ := hxS
    simp only [F, rootConditioningSummary, Prod.mk.injEq] at hs hg
    obtain ⟨⟨ha, hbb⟩, hUV⟩ := hs
    have hb' : 0 < (rootGraftData t.1.tree).graftCount := by rw [hbb]; exact hb
    have hdc := dominantGraftCounts_eq t hb'
    simp only [hUV] at hdc
    obtain ⟨-, -, hcounts⟩ := hdc
    have hcg : dominantGraftCounts (rootGraftData t.1.tree) = (count g .even, count g .odd) := by
      simp [dominantGraftCounts, hg]
    rw [hcg, ha, Prod.mk.injEq] at hcounts
    have hroot : g.rootType = .even := by
      have hmem : g ∈ (rootGraftData t.1.tree).grafts := by
        simp only [dominantGraftTree, Option.map_eq_some_iff] at hg
        obtain ⟨k, -, rfl⟩ := hg
        exact List.get_mem _ _
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hmem
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      rfl
    refine ⟨⟨g, hroot, hcounts.1, hcounts.2⟩, ?_⟩
    simp only [κ, F, rootConditioningSummary, ha, hbb, hUV, hg]
  rw [← hκ.tsum_eq hsupp]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hc : Ev c.1
  · rw [Set.indicator_of_mem (show κ c ∈ S from ⟨rfl, c.1, rfl, hc⟩),
      Set.indicator_of_mem (show c ∈ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]
    by_cases hs0 : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree))
        ((a, b), (U, V)) = 0
    · have hle : (p.map F) (κ c) ≤
          (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) := by
        have hcomp : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) =
            (p.map F).map Prod.fst := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, PMF.map_apply]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (κ c))
        simp [κ]
      rw [hs0] at hle
      simpa only [hs0, zero_mul] using hle
    · exact le_of_eq (dominantGraft_condLaw w N A a b U V hb h
        (pos_iff_ne_zero.mpr hs0) hcell c)
  · rw [Set.indicator_of_notMem (show κ c ∉ S from fun h' => by
        obtain ⟨-, g, hg, hEg⟩ := h'
        simp only [κ, Option.some.injEq] at hg
        exact hc (hg ▸ hEg)),
      Set.indicator_of_notMem (show c ∉ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]
    simp only [mul_zero, le_refl]

private abbrev BoxIndex (C : ℕ) :=
  Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1)

private def boxSummary {C : ℕ} (x : BoxIndex C) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((x.1, x.2.1), (x.2.2.1, x.2.2.2))

private theorem boxSummary_injective (C : ℕ) : Function.Injective (@boxSummary C) := by
  rintro ⟨a, b, U, V⟩ ⟨a', b', U', V'⟩ h
  simp only [boxSummary, Prod.mk.injEq, Fin.val_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

private theorem sum_boxSummary_le_one {C : ℕ} (p : PMF ((ℕ × ℕ) × (ℕ × ℕ))) :
    ∑ x : BoxIndex C, p (boxSummary x) ≤ 1 := by
  let f : BoxIndex C ↪ (ℕ × ℕ) × (ℕ × ℕ) := ⟨boxSummary, boxSummary_injective C⟩
  calc
    _ = ∑ x ∈ Finset.univ.map f, p x := (Finset.sum_map _ f p).symm
    _ ≤ ∑' x, p x := ENNReal.sum_le_tsum _
    _ = 1 := p.tsum_coe

private theorem shifted_box_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) (C : ℕ)
    (hcell : ∀ a U V : Fin (C + 1),
      0 < countNormalizer w .even (N - 1 - (V : ℕ)) (A - (a : ℕ) - (U : ℕ)))
    (E : CountCell .even N A → Prop) (Ev : ℕ → ℕ → ℕ → TwoTypeTree → Prop)
    (hE : ∀ t, InBox C (rootGraftData t.1.tree) → E t →
      let d := rootGraftData t.1.tree
      ∃ g, dominantGraftTree d = some g ∧
        Ev d.whiteDegree (nonDominantCounts d).1 (nonDominantCounts d).2 g)
    (q : ℝ≥0∞) (hq : ∀ x : BoxIndex C,
      (countPMF w .even (N - 1 - (x.2.2.2 : ℕ)) (A - (x.1 : ℕ) - (x.2.2.1 : ℕ))
        (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure
          {c | Ev x.1 x.2.2.1 x.2.2.2 c.1} ≤ q) :
    (shiftedRootCountLaw w N A h).toOuterMeasure {t | E t} ≤
      (shiftedRootDataLaw w N A h).toOuterMeasure {d | ¬ InBox C d} + q := by
  classical
  let p := (shiftedRootCountLaw w N A h).map fun t =>
    rootConditioningSummary (rootGraftData t.1.tree)
  let G : BoxIndex C → Set (CountCell .even N A) := fun x =>
    {t | rootConditioningSummary (rootGraftData t.1.tree) = boxSummary x ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev x.1 x.2.2.1 x.2.2.2 g}
  have hcover : {t | E t} ⊆ {t : CountCell .even N A | ¬ InBox C (rootGraftData t.1.tree)} ∪
      ⋃ x ∈ (Finset.univ : Finset (BoxIndex C)), G x := by
    intro t ht
    by_cases hbox : InBox C (rootGraftData t.1.tree)
    · right
      obtain ⟨hb, ha, hbC, hU, hV⟩ := hbox
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      refine ⟨(⟨_, Nat.lt_succ_of_le ha⟩, ⟨_, Nat.lt_succ_of_le hbC⟩,
        ⟨_, Nat.lt_succ_of_le hU⟩, ⟨_, Nat.lt_succ_of_le hV⟩), rfl,
        hE t ⟨hb, ha, hbC, hU, hV⟩ ht⟩
    · exact Or.inl hbox
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · rw [shiftedRootDataLaw, PMF.toOuterMeasure_map_apply]
    rfl
  · refine (measure_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ x : BoxIndex C, p (boxSummary x) * q := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases Nat.eq_zero_or_pos (x.2.1 : ℕ) with hb0 | hb
        · have hempty : G x = ∅ := by
            ext t
            simp only [G, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            intro hs
            simp only [rootConditioningSummary, boxSummary, Prod.mk.injEq] at hs
            have hg : (rootGraftData t.1.tree).grafts = [] := by
              rw [← List.length_eq_zero_iff]
              exact hs.1.2.trans hb0
            have hnone := (dominantGraft_eq_none_iff _).mpr hg
            simp [dominantGraftTree, hnone]
          rw [hempty, measure_empty]
          exact zero_le
        · exact (weighted_summary_event_le w N A h x.1 x.2.1 x.2.2.1 x.2.2.2 hb _
            (Ev x.1 x.2.2.1 x.2.2.2)).trans (mul_le_mul_right (hq x) _)
      _ ≤ q := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_left (sum_boxSummary_le_one p) q).trans_eq (one_mul q)

end BGW.Multitype.TwoType
