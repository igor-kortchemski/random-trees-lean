/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitBase

/-!
# Decomposition of the first lower exits at a high barrier

For a barrier `L ≥ 0`, every first strict lower exit either has all its strict ancestors in
`[0, L]`, or descends from a unique first strict upper exit. Hence
`#𝓛[0] = Z[0, L] + M_L` pointwise, the decomposition used in the proof of Theorem 2(i) of
[AidekonHuZindy2013].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem fixedStart_position_append (x : ℝ) (ω : ReproductionField) (w v : Address) :
    position x ω (w ++ v) =
      position (position x ω w) (criticalDescendantField ω w) v := by
  induction w generalizing x ω with
  | nil => simp
  | cons j w ih => simp only [List.cons_append, position_cons, criticalDescendantField_cons, ih]

private theorem fixedStart_present_append (ω : ReproductionField) (w v : Address) :
    Present (tree ω) (w ++ v) ↔
      Present (tree ω) w ∧ Present (tree (criticalDescendantField ω w)) v := by
  induction w generalizing ω with
  | nil => simp
  | cons j w ih =>
    simp only [List.cons_append, present_cons, degree_tree, criticalDescendantField_cons]
    constructor
    · rintro ⟨hj1, hj2, h⟩
      rw [child_tree_eq ω ⟨hj1, hj2⟩, ih] at h
      exact ⟨⟨hj1, hj2, by rw [child_tree_eq ω ⟨hj1, hj2⟩]; exact h.1⟩, h.2⟩
    · rintro ⟨⟨hj1, hj2, h⟩, h'⟩
      refine ⟨hj1, hj2, ?_⟩
      rw [child_tree_eq ω ⟨hj1, hj2⟩] at h ⊢
      exact (ih _).2 ⟨h, h'⟩

open scoped Classical in
/-- A generation-wise weighted sum over a filtered tree equals the sum over all present
addresses. -/
theorem tsum_sum_filter_generation_eq_tsum_present (T : Tree) (p : Address → Prop)
    [DecidablePred p] (g : Address → ℝ≥0∞) :
    (∑' n : ℕ, ∑ u ∈ (generation T n).filter p, g u) =
      ∑' u : Address, if Present T u ∧ p u then g u else 0 := by
  calc (∑' n : ℕ, ∑ u ∈ (generation T n).filter p, g u)
      = ∑' n : ℕ, ∑' u : Address,
          (((generation T n).filter p : Finset Address) : Set Address).indicator g u := by
        congr 1
        funext n
        exact sum_eq_tsum_indicator g _
    _ = ∑' u : Address, ∑' n : ℕ,
          (((generation T n).filter p : Finset Address) : Set Address).indicator g u :=
        ENNReal.tsum_comm
    _ = _ := by
        congr 1
        funext u
        rw [tsum_eq_single u.length]
        · split_ifs with h
          · rw [Set.indicator_of_mem]
            simp [mem_generation, h.1, h.2]
          · rw [Set.indicator_of_notMem]
            simp only [Finset.coe_filter, mem_generation, Set.mem_ofPred_eq]
            tauto
        · intro n hn
          rw [Set.indicator_of_notMem]
          simp only [Finset.coe_filter, mem_generation, Set.mem_ofPred_eq]
          rintro ⟨⟨-, h⟩, -⟩
          exact hn h.symm

open scoped Classical in
/-- A generation-wise count of a filtered tree equals the sum over all present addresses. -/
theorem tsum_card_filter_generation_eq_tsum_present (T : Tree) (p : Address → Prop)
    [DecidablePred p] :
    (∑' n : ℕ, (((generation T n).filter p).card : ℝ≥0∞)) =
      ∑' u : Address, if Present T u ∧ p u then 1 else 0 := by
  rw [← tsum_sum_filter_generation_eq_tsum_present T p (fun _ => 1)]
  congr 1
  funext n
  rw [Finset.cast_card]

open scoped Classical in
/-- Every exit `(w, v)` of a first strict upper exit `w` and a first strict lower exit `v` of its
descendant field is a first strict lower exit of the whole field with a strict ancestor above
`L`; the first such ancestor recovers `w`. -/
private theorem fixedStart_tsum_high_eq {L : ℝ} (hL : 0 ≤ L) (x : ℝ) (ω : ReproductionField) :
    (∑' u : Address, if Present (tree ω) u ∧ (((∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧
        position x ω u < 0) ∧ ∃ k < u.length, L < position x ω (u.take k)) then
        (1 : ℝ≥0∞) else 0) =
      ∑' p : Address × Address, if (Present (tree ω) p.1 ∧
        ((∀ k < p.1.length, position x ω (p.1.take k) ∈ Set.Icc 0 L) ∧
          L < position x ω p.1)) ∧
        (Present (tree (criticalDescendantField ω p.1)) p.2 ∧
          ((∀ k < p.2.length, 0 ≤ position (position x ω p.1)
            (criticalDescendantField ω p.1) (p.2.take k)) ∧
          position (position x ω p.1) (criticalDescendantField ω p.1) p.2 < 0)) then
        (1 : ℝ≥0∞) else 0 := by
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => p.1.1 ++ p.1.2) ?_ ?_ ?_
  · -- injectivity on the support
    rintro ⟨⟨w, v⟩, hp⟩ ⟨⟨w', v'⟩, hp'⟩ hEq
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hp hp'
    simp only at hEq
    have key : ∀ {w v w' v' : Address}, w ++ v = w' ++ v' →
        (∀ k < w'.length, position x ω (w'.take k) ∈ Set.Icc 0 L) →
        L < position x ω w → ¬ w.length < w'.length := by
      intro w v w' v' h hw' hw hlt
      have hpre : w'.take w.length = w := by
        have := congrArg (List.take w.length) h
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hlt.le] at this
        exact this.symm
      have := (hw' w.length hlt).2
      rw [hpre] at this
      exact absurd hw (not_lt.mpr this)
    have hlen : w.length = w'.length := by
      rcases lt_trichotomy w.length w'.length with h | h | h
      · exact absurd h (key hEq hp'.1.2.1 hp.1.2.2)
      · exact h
      · exact absurd h (key hEq.symm hp.1.2.1 hp'.1.2.2)
    obtain ⟨rfl, rfl⟩ := List.append_inj hEq hlen
    rfl
  · -- the support is covered
    intro u hu
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hu
    obtain ⟨hpres, ⟨hanc, hneg⟩, hex⟩ := hu
    let k₀ := Nat.find hex
    have hk₀ : k₀ < u.length ∧ L < position x ω (u.take k₀) := Nat.find_spec hex
    have hmin : ∀ k < k₀, ¬(k < u.length ∧ L < position x ω (u.take k)) :=
      fun k hk => Nat.find_min hex hk
    set w := u.take k₀ with hw
    set v := u.drop k₀ with hv
    have hu : u = w ++ v := (List.take_append_drop k₀ u).symm
    have hwlen : w.length = k₀ := by rw [hw, List.length_take]; omega
    have hpres' := (fixedStart_present_append ω w v).1 (hu ▸ hpres)
    refine ⟨⟨⟨w, v⟩, ?_⟩, hu.symm⟩
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]
    refine ⟨⟨hpres'.1, fun k hk => ?_, hk₀.2⟩, hpres'.2, fun j hj => ?_, ?_⟩
    · rw [hwlen] at hk
      have htake : w.take k = u.take k := by
        rw [hw, List.take_take, min_eq_left hk.le]
      rw [htake]
      refine ⟨hanc k (by omega), ?_⟩
      by_contra hgt
      exact hmin k hk ⟨by omega, lt_of_not_ge hgt⟩
    · rw [← fixedStart_position_append, ← List.take_length_add_append, ← hu, hwlen]
      exact hanc _ (by
        have : (w ++ v).length = k₀ + v.length := by simp [hwlen]
        rw [← hu] at this
        omega)
    · rw [← fixedStart_position_append, ← hu]
      exact hneg
  · -- values agree on the support
    rintro ⟨⟨w, v⟩, hp⟩
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hp
    obtain ⟨⟨hpw, hwbox, hwL⟩, hpv, hvanc, hvneg⟩ := hp
    have hv0 : v ≠ [] := by
      rintro rfl
      simp only [position_nil] at hvneg
      linarith
    have hvlen : 0 < v.length := List.length_pos_iff.mpr hv0
    have hwlt : w.length < (w ++ v).length := by
      rw [List.length_append]
      omega
    have hwtake : position x ω ((w ++ v).take w.length) = position x ω w := by
      rw [List.take_append_of_le_length le_rfl, List.take_length]
    simp only
    rw [ite_eq_left, ite_eq_left]
    · exact ⟨⟨hpw, hwbox, hwL⟩, hpv, hvanc, hvneg⟩
    · refine ⟨(fixedStart_present_append ω w v).2 ⟨hpw, hpv⟩, ⟨fun k hk => ?_, ?_⟩,
        ⟨w.length, hwlt, hwtake ▸ hwL⟩⟩
      · rcases lt_or_ge k w.length with hkw | hkw
        · rw [List.take_append_of_le_length hkw.le]
          exact (hwbox k hkw).1
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkw
          rw [List.take_length_add_append, fixedStart_position_append]
          exact hvanc j (by simp at hk; omega)
      · rw [fixedStart_position_append]
        exact hvneg

open scoped Classical in
/-- For a barrier `L ≥ 0`, the first strict lower exits split into those whose strict ancestors
all lie in `[0, L]` and those descending from a first strict upper exit:
`#𝓛[0] = Z[0, L] + M_L` for every field ([AidekonHuZindy2013], proof of Theorem 2(i)). -/
theorem firstNegativeProgeny_eq_lowerExitProgeny_add_exitSubtreeProgeny {L : ℝ} (hL : 0 ≤ L)
    (x : ℝ) (ω : ReproductionField) :
    firstNegativeProgeny x ω = lowerExitProgeny L x ω + exitSubtreeProgeny L x ω := by
  have hN : firstNegativeProgeny x ω = ∑' u : Address,
      if Present (tree ω) u ∧ ((∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧
        position x ω u < 0) then (1 : ℝ≥0∞) else 0 := by
    unfold firstNegativeProgeny
    exact tsum_card_filter_generation_eq_tsum_present _ _
  have hZ : lowerExitProgeny L x ω = ∑' u : Address,
      if Present (tree ω) u ∧ ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        position x ω u < 0) then (1 : ℝ≥0∞) else 0 := by
    unfold lowerExitProgeny
    exact tsum_card_filter_generation_eq_tsum_present _ _
  have hM : exitSubtreeProgeny L x ω = ∑' p : Address × Address, if (Present (tree ω) p.1 ∧
        ((∀ k < p.1.length, position x ω (p.1.take k) ∈ Set.Icc 0 L) ∧
          L < position x ω p.1)) ∧
        (Present (tree (criticalDescendantField ω p.1)) p.2 ∧
          ((∀ k < p.2.length, 0 ≤ position (position x ω p.1)
            (criticalDescendantField ω p.1) (p.2.take k)) ∧
          position (position x ω p.1) (criticalDescendantField ω p.1) p.2 < 0)) then
        (1 : ℝ≥0∞) else 0 := by
    unfold exitSubtreeProgeny
    rw [tsum_sum_filter_generation_eq_tsum_present, ENNReal.tsum_prod']
    congr 1
    funext w
    dsimp only
    split_ifs with hw
    · unfold firstNegativeProgeny
      rw [tsum_card_filter_generation_eq_tsum_present]
      congr 1
      funext v
      simp only [and_iff_right hw]
    · simp only [hw, false_and, ↓reduceIte, tsum_zero]
  rw [hN, hZ, hM, ← fixedStart_tsum_high_eq hL, ← ENNReal.tsum_add]
  congr 1
  funext u
  by_cases hleaf : Present (tree ω) u ∧ ((∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧
      position x ω u < 0)
  · by_cases hex : ∃ k < u.length, L < position x ω (u.take k)
    · have hlow : ¬(Present (tree ω) u ∧ ((∀ k < u.length,
          position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0)) := by
        rintro ⟨-, hbox, -⟩
        obtain ⟨k, hk, hkL⟩ := hex
        exact absurd (hbox k hk).2 (not_le.mpr hkL)
      rw [ite_eq_left hleaf, ite_eq_right hlow, ite_eq_left ⟨hleaf.1, hleaf.2, hex⟩, zero_add]
    · have hlow : Present (tree ω) u ∧ ((∀ k < u.length,
          position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) := by
        refine ⟨hleaf.1, fun k hk => ⟨hleaf.2.1 k hk, ?_⟩, hleaf.2.2⟩
        by_contra hgt
        exact hex ⟨k, hk, lt_of_not_ge hgt⟩
      rw [ite_eq_left hleaf, ite_eq_left hlow, ite_eq_right (fun h => hex h.2.2), add_zero]
  · have hlow : ¬(Present (tree ω) u ∧ ((∀ k < u.length,
        position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0)) := by
      rintro ⟨hp, hbox, hneg⟩
      exact hleaf ⟨hp, fun k hk => (hbox k hk).1, hneg⟩
    rw [ite_eq_right hleaf, ite_eq_right hlow, ite_eq_right (fun h => hleaf ⟨h.1, h.2.1⟩), add_zero]

end BGW.BranchingRandomWalk
