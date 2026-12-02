/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Process.Filtration

/-!
# First lower exits and the field observed before the line

At a first strict lower exit only the strict ancestors' litters are observed.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

open BGW.LocallyFinite

private def lowerLine (t : ℝ) (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧
    (∀ k < u.length, -t ≤ position 0 ω (u.take k)) ∧ position 0 ω u < -t}

private def lowerInterior (t : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  Present (tree ω) u ∧ SurvivesAt t ω u

private theorem position_translate (t : ℝ) (ω : ReproductionField) (u : Address) :
    position t ω u = t + position 0 ω u := by
  simp only [position_eq_add_sum_increments, zero_add]

private theorem lowerInterior_iff (t : ℝ) (ω : ReproductionField) (u : Address) :
    lowerInterior t ω u ↔
      Present (tree ω) u ∧ ∀ k ≤ u.length, -t ≤ position 0 ω (u.take k) := by
  unfold lowerInterior SurvivesAt
  simp_rw [position_translate t]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h k hk
    have hp := h ⟨k, Nat.lt_succ_of_le hk⟩
    change 0 ≤ t + position 0 ω (u.take k) at hp
    linarith
  · intro h k
    have hp := h k.val (Nat.le_of_lt_succ k.isLt)
    linarith

private theorem lowerInterior_mono {s t : ℝ} (hst : s ≤ t) {ω : ReproductionField}
    {u : Address} (hu : lowerInterior s ω u) : lowerInterior t ω u := by
  rw [lowerInterior_iff] at hu ⊢
  exact ⟨hu.1, fun k hk => (neg_le_neg hst).trans (hu.2 k hk)⟩

private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
    cases u with
    | nil => simp
    | cons j u =>
      change Present T (j :: u.take k)
      rw [present_cons] at hu ⊢
      exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

private theorem lowerInterior_take {t : ℝ} {ω : ReproductionField} {u : Address}
    (hu : lowerInterior t ω u) (k : ℕ) : lowerInterior t ω (u.take k) := by
  rw [lowerInterior_iff] at hu ⊢
  refine ⟨present_take hu.1 k, fun j hj => ?_⟩
  rw [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (hj.trans (Nat.min_le_left _ _))]
  exact hu.2 _ (hj.trans (Nat.min_le_right _ _))

private theorem lowerLine_prefix {s t : ℝ} (hst : s ≤ t) {ω : ReproductionField}
    {u : Address} (hu : u ∈ lowerLine t ω) :
    ∃ k ≤ u.length, u.take k ∈ lowerLine s ω := by
  change Present (tree ω) u ∧ _ ∧ _ at hu
  let A : Set ℕ := {k | k ≤ u.length ∧ position 0 ω (u.take k) < -s}
  have hA : A.Nonempty := ⟨u.length, le_rfl, by
    rw [List.take_length]
    exact hu.2.2.trans_le (neg_le_neg hst)⟩
  let k := sInf A
  have hk : k ∈ A := Nat.sInf_mem hA
  obtain ⟨hku, hpos⟩ := hk
  refine ⟨k, hku, present_take hu.1 k, ?_, by simpa using hpos⟩
  intro j hj
  rw [List.length_take_of_le hku] at hj
  rw [List.take_take, Nat.min_eq_left hj.le]
  exact le_of_not_gt fun h => Nat.notMem_of_lt_sInf hj
    (show j ∈ A from ⟨hj.le.trans hku, h⟩)

private theorem lowerLine_eq_right_of_finite (t : ℝ) (ω : ReproductionField)
    (hf : (lowerLine t ω).Finite) :
    ∃ b > t, ∀ s ∈ Set.Ico t b, lowerLine s ω = lowerLine t ω := by
  have hs (u : Address) (hu : u ∈ hf.toFinset) : t < -position 0 ω u :=
    lt_neg.mpr ((hf.mem_toFinset.mp hu).2.2)
  obtain ⟨b, hb, hbelow⟩ : ∃ b > t, ∀ u ∈ hf.toFinset, b ≤ -position 0 ω u := by
    by_cases hne : hf.toFinset.Nonempty
    · refine ⟨hf.toFinset.inf' hne (fun u => -position 0 ω u),
        (Finset.lt_inf'_iff hne).2 hs, fun u hu => Finset.inf'_le _ hu⟩
    · refine ⟨t + 1, by linarith, fun u hu => (hne ⟨u, hu⟩).elim⟩
  refine ⟨b, hb, fun s hs' => Set.Subset.antisymm (fun u hu => ?_) (fun u hu => ?_)⟩
  · obtain ⟨k, hk, hline⟩ := lowerLine_prefix hs'.1 hu
    have hks : position 0 ω (u.take k) < -s :=
      lt_neg.mpr (hs'.2.trans_le (hbelow _ (hf.mem_toFinset.mpr hline)))
    have hlen : k = u.length := le_antisymm hk (le_of_not_gt
      (fun hlt => (not_lt_of_ge (hu.2.1 k hlt)) hks))
    simpa only [hlen, List.take_length] using hline
  · exact ⟨hu.1, fun k hk => (neg_le_neg hs'.1).trans (hu.2.1 k hk),
      lt_neg.mpr (hs'.2.trans_le (hbelow _ (hf.mem_toFinset.mpr hu)))⟩

private theorem tendsto_lowerLine_sum_of_rat (ω : ReproductionField) (w : Address → ℝ)
    (hf : ∀ t : ℝ, (lowerLine t ω).Finite) {Y : ℝ}
    (h : Tendsto (fun q : ℚ => ∑' u, (lowerLine q ω).indicator w u) atTop (𝓝 Y)) :
    Tendsto (fun t : ℝ => ∑' u, (lowerLine t ω).indicator w u) atTop (𝓝 Y) := by
  refine tendsto_def.2 fun U hU => ?_
  obtain ⟨q, hq⟩ := eventually_atTop.1 (tendsto_def.1 h U hU)
  refine eventually_atTop.2 ⟨(q : ℝ), fun t ht => ?_⟩
  obtain ⟨b, hb, he⟩ := lowerLine_eq_right_of_finite t ω (hf t)
  obtain ⟨r, htr, hrb⟩ := exists_rat_btwn hb
  have hqr : q ≤ r := by exact_mod_cast ht.trans htr.le
  simpa only [he r ⟨htr.le, hrb⟩] using hq r hqr

private theorem lowerInterior_finite {t : ℝ} {ω : ReproductionField}
    (hf : totalSurvivingProgeny t ω ≠ ⊤) :
    {u | lowerInterior t ω u}.Finite := by
  let f (u : Address) : ℝ≥0∞ := if lowerInterior t ω u then 1 else 0
  have hsum : (∑' u, f u) = totalSurvivingProgeny t ω := by
    rw [← ENNReal.tsum_fiberwise f List.length]
    unfold totalSurvivingProgeny
    apply tsum_congr
    intro n
    rw [tsum_subtype, tsum_eq_sum (s := survivingGeneration t ω n)]
    · have he (u : Address) (hu : u ∈ survivingGeneration t ω n) :
          u ∈ List.length ⁻¹' {n} ∧ lowerInterior t ω u := by
        obtain ⟨hg, hs⟩ := (mem_survivingGeneration _ _ _ _).mp hu
        obtain ⟨hp, hl⟩ := (mem_generation _ _ _).mp hg
        exact ⟨hl, hp, hs⟩
      calc
        _ = ∑ _u ∈ survivingGeneration t ω n, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Set.indicator_of_mem (he u hu).1]
          exact ite_eq_left (he u hu).2
        _ = _ := by simp
    · intro u hu
      by_cases hl : u ∈ List.length ⁻¹' {n}
      · rw [Set.indicator_of_mem hl]
        exact ite_eq_right (fun hi => hu ((mem_survivingGeneration _ _ _ _).mpr
          ⟨(mem_generation _ _ _).mpr ⟨hi.1, hl⟩, hi.2⟩))
      · exact Set.indicator_of_notMem hl _
  exact (ENNReal.finite_const_le_of_tsum_ne_top (hsum ▸ hf) one_ne_zero).subset
    (fun u hu => by simp [f, show lowerInterior t ω u from hu])

private theorem strictAncestor_congr {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) :
    (Present (tree ω) u ↔ Present (tree η) u) ∧ ∀ x, position x ω u = position x η u := by
  induction u generalizing ω η with
  | nil => simp
  | cons j u ih =>
    have hroot : ω [] = η [] := h 0 (by simp)
    have hsub := ih (ω := subfield ω j) (η := subfield η j)
      (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
    constructor
    · simp only [present_cons, degree_tree, hroot]
      by_cases hj : 1 ≤ j ∧ j ≤ (η []).1
      · have hj' : 1 ≤ j ∧ j ≤ (ω []).1 := hroot ▸ hj
        rw [child_tree_eq _ hj, child_tree_eq _ hj']
        exact and_congr_right fun _ => and_congr_right fun _ => hsub.1
      · tauto
    · intro x
      simp only [position_cons, hroot]
      exact hsub.2 _

private theorem prefix_position_congr {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) (k : ℕ) :
    position 0 ω (u.take k) = position 0 η (u.take k) := by
  apply (strictAncestor_congr _ ?_).2
  intro j hj
  rw [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (hj.le.trans (Nat.min_le_left _ _))]
  exact h j (hj.trans_le (Nat.min_le_right _ _))

private theorem interior_congr {t : ℝ} {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) :
    lowerInterior t ω u ↔ lowerInterior t η u := by
  simp only [lowerInterior_iff, (strictAncestor_congr u h).1, prefix_position_congr u h]

private def observe (t : ℝ) (ω : ReproductionField) : ReproductionField :=
  fun u => if lowerInterior t ω u then ω u else (0, fun _ => 0)

private theorem measurable_observe (t : ℝ) : Measurable (observe t) := by
  apply Measurable.of_eval
  intro u
  exact Measurable.ite ((measurableSet_present u |>.preimage measurable_tree).inter
    (measurableSet_survivesAt t u)) (measurable_pi_apply u) measurable_const

private theorem strictAncestor_degree_pos {ω : ReproductionField} {u : Address}
    (hu : Present (tree ω) u) {k : ℕ} (hk : k < u.length) :
    0 < (ω (u.take k)).1 := by
  induction u generalizing ω k with
  | nil => simp at hk
  | cons j u ih =>
    rw [present_cons, degree_tree] at hu
    obtain ⟨hj, hj', hp⟩ := hu
    cases k with
    | zero => exact lt_of_lt_of_le (Nat.zero_lt_of_lt hj) hj'
    | succ k =>
      rw [child_tree_eq _ ⟨hj, hj'⟩] at hp
      exact ih hp (Nat.lt_of_succ_lt_succ hk)

private theorem observe_agrees_on_ancestors {t : ℝ} {ω : ReproductionField} {u : Address}
    (hu : Present (tree (observe t ω)) u) :
    ∀ k < u.length, observe t ω (u.take k) = ω (u.take k) := by
  intro k hk
  apply ite_eq_left
  by_contra hi
  have hpos := strictAncestor_degree_pos hu hk
  simp only [observe, ite_eq_right hi] at hpos
  exact (lt_irrefl 0) hpos

private theorem observe_interior_iff {s t : ℝ} (hst : s ≤ t) (ω : ReproductionField)
    (u : Address) : lowerInterior s (observe t ω) u ↔ lowerInterior s ω u := by
  constructor
  · intro hu
    exact (interior_congr u (observe_agrees_on_ancestors hu.1)).mp hu
  · intro hu
    refine (interior_congr u (fun k _ => ?_)).mpr hu
    exact ite_eq_left (lowerInterior_mono hst (lowerInterior_take hu k))

private theorem observe_comp {s t : ℝ} (hst : s ≤ t) :
    observe s ∘ observe t = observe s := by
  funext ω u
  change (if lowerInterior s (observe t ω) u then observe t ω u else (0, fun _ => 0)) =
    if lowerInterior s ω u then ω u else (0, fun _ => 0)
  rw [observe_interior_iff hst]
  split
  · rename_i hu
    exact ite_eq_left (lowerInterior_mono hst hu)
  · rfl

private def lowerFiltration : Filtration ℝ (inferInstance : MeasurableSpace ReproductionField) where
  seq t := MeasurableSpace.comap (observe t) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (observe s) _ ≤ MeasurableSpace.comap (observe t) _
    rw [← observe_comp hst, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_observe s).comap_le
  le' t := (measurable_observe t).comap_le

private theorem eventually_observe_path (ω : ReproductionField) (u : Address)
    (hu : Present (tree ω) u) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ u.length, observe n ω (u.take k) = ω (u.take k) := by
  have hb (j : ℕ) : ∀ᶠ n : ℕ in atTop, -(n : ℝ) ≤ position 0 ω (u.take j) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (-position 0 ω (u.take j))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := (eventually_all_finset (Finset.range (u.length + 1))).2 (fun j _ => hb j)
  filter_upwards [h] with n hn k hk
  apply ite_eq_left
  rw [lowerInterior_iff]
  refine ⟨present_take hu k, fun j hj => ?_⟩
  rw [List.length_take_of_le hk] at hj
  rw [List.take_take, Nat.min_eq_left hj]
  exact hn j (Finset.mem_range.2 (Nat.lt_succ_of_le (hj.trans hk)))

private theorem eventually_observe_generation (n : ℕ) (ω : ReproductionField)
    (u : Address) : ∀ᶠ t : ℕ in atTop,
    criticalGenerationRestriction n (observe t ω) u = criticalGenerationRestriction n ω u := by
  by_cases hu : Present (tree ω) u
  · filter_upwards [eventually_observe_path ω u hu] with t ht
    have hpaths := strictAncestor_congr u (fun k hk => ht k hk.le)
    have hval : observe t ω u = ω u := by
      simpa only [List.take_length] using ht u.length le_rfl
    simp only [criticalGenerationRestriction, hpaths.1, hval]
  · have hnot (t : ℕ) : ¬ Present (tree (observe t ω)) u := fun h =>
      hu ((strictAncestor_congr u (observe_agrees_on_ancestors h)).1.mp h)
    exact Eventually.of_forall fun t => by simp [criticalGenerationRestriction, hu, hnot t]

private theorem generation_le_iSup_lowerFiltration (n : ℕ) :
    criticalGenerationMeasurableSpace n ≤ ⨆ t : ℕ, lowerFiltration (t : ℝ) := by
  have hgen : Measurable (criticalGenerationRestriction n) :=
    Measurable.of_comap_le (criticalGenerationMeasurableSpace_le n)
  have hobs (t : ℕ) : Measurable[lowerFiltration (t : ℝ)] (observe t) :=
    comap_measurable (observe t)
  have hcoord (t : ℕ) (u : Address) : Measurable[lowerFiltration (t : ℝ)]
      (fun ω => criticalGenerationRestriction n (observe t ω) u) :=
    (hgen.eval (a := u)).comp (hobs t)
  let m : MeasurableSpace ReproductionField := ⨆ t : ℕ, lowerFiltration (t : ℝ)
  have hproj (t : ℕ) (u : Address) : Measurable[m]
      (fun ω => criticalGenerationRestriction n (observe t ω) u) :=
    (hcoord t u).mono (le_iSup (fun s : ℕ => lowerFiltration (s : ℝ)) t) le_rfl
  suffices hm : Measurable[m] (criticalGenerationRestriction n) from hm.comap_le
  apply Measurable.of_eval
  intro u A hA
  have he :
      (fun ω => criticalGenerationRestriction n ω u) ⁻¹' A =
        ⋃ t : ℕ, ⋂ s : ℕ, ⋂ (_ : t ≤ s),
          (fun ω => criticalGenerationRestriction n (observe s ω) u) ⁻¹' A := by
    ext ω
    obtain ⟨t, ht⟩ := eventually_atTop.1 (eventually_observe_generation n ω u)
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · exact fun h => ⟨t, fun s hs => (ht s hs).symm ▸ h⟩
    · rintro ⟨s, hs⟩
      simpa only [ht (max t s) (le_max_left _ _)] using hs (max t s) (le_max_right _ _)
  rw [he]
  exact MeasurableSet.iUnion fun t => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun _ => hproj s u hA

end BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
