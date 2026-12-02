/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments

/-!
# Narrow consumer of critical progeny moments

Checks critical parameters, boundary cases, interval moments, and random-start measurability.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

#check @sharedShiftCriticalBinaryLaw
#check @sharedShiftCriticalBinaryLaw_probability
#check @sharedShiftCriticalBinaryLaw_map_fst
#check @totalSurvivingProgeny
#check @firstNegativeProgeny
#check @absorbedAtLevel
#check @lowerExitProgeny
#check @GoodSiblingPath
#check @goodLowerExitProgeny
#check @badLowerExitProgeny
#check @measurable_totalSurvivingProgeny
#check @measurable_firstNegativeProgeny
#check @measurable_absorbedAtLevel
#check @measurable_lowerExitProgeny
#check @measurable_goodLowerExitProgeny
#check @measurable_badLowerExitProgeny
#check @totalSurvivingProgeny_eq_zero_of_neg
#check @firstNegativeProgeny_eq_one_of_neg
#check @lowerExitProgeny_eq_good_add_bad
#check @firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit
#check @firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary
#check @absorbedAtLevel_expectation_le
#check @badLowerExitProgeny_expectation_le
#check @goodLowerExitProgeny_sq_expectation_le
#check @ae_totalSurvivingProgeny_ne_top
#check @critical_binary_progeny_tail_le
#check @critical_binary_progeny_tail_one

example {x : ℝ} (hx : 0 ≤ x) :
    fieldLaw sharedShiftCriticalBinaryLaw {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny x ω} =
      ENNReal.ofReal (1 - Real.exp (-(2 * sharedShiftCriticalRate 2 * x)) /
        (1 + 2 * sharedShiftCriticalRate 2)) :=
  critical_binary_progeny_tail_one hx

example (n : ℕ) : Measurable (fun x : ℝ =>
    fieldLaw sharedShiftCriticalBinaryLaw
      {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}) := by
  change Measurable (fun x : ℝ => fieldLaw sharedShiftCriticalBinaryLaw
    (Prod.mk x ⁻¹' {p : ℝ × ReproductionField |
      (n : ℝ≥0∞) < totalSurvivingProgeny p.1 p.2}))
  apply measurable_measure_prodMk_left
  exact measurableSet_lt measurable_const measurable_totalSurvivingProgeny

private theorem binary_rate : sharedShiftCriticalRate 2 = 3 - 2 * √2 := by
  norm_num [sharedShiftCriticalRate]

private theorem binary_tilt : sharedShiftCriticalTilt 2 = √2 - 1 := by
  rw [sharedShiftCriticalTilt_eq, binary_rate]
  ring

example : (1 + sharedShiftCriticalRate 2) / 2 = 2 - √2 := by
  rw [binary_rate]
  ring

example : IsProbabilityMeasure (fieldLaw sharedShiftCriticalBinaryLaw) := inferInstance

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, (ω []).1 = 2 := by
  let P := fieldLaw sharedShiftCriticalBinaryLaw
  have hroot : P.map (fun ω => ω []) = sharedShiftCriticalBinaryLaw :=
    fieldLaw_map_root _
  have hmap : (P.map (fun ω => (ω []).1)) = Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω []).1) = Prod.fst ∘ (fun ω => ω []) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply []), hroot]
    exact sharedShiftCriticalBinaryLaw_map_fst
  have hm : Measurable (fun ω : ReproductionField => (ω []).1) :=
    measurable_fst.comp (measurable_pi_apply [])
  have hset : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  change ∀ᵐ ω ∂P, (ω []).1 = 2
  rw [← ae_map_iff hm.aemeasurable hset, hmap, ae_dirac_iff hset]

private def binaryFixture (a b c : ℝ) : ReproductionField :=
  fun u => (2, fun i => if u = [] then if i = 0 then a else b else c)

private theorem binaryFixture_generation_one (a b c : ℝ) :
    generation (tree (binaryFixture a b c)) 1 = {[1], [2]} := by
  simp [generation, degree_tree, binaryFixture, Finset.range_add_one, Finset.biUnion_insert]
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact or_comm

private theorem binaryFixture_generation_two (a b c : ℝ) :
    generation (tree (binaryFixture a b c)) 2 = {[1, 1], [1, 2], [2, 1], [2, 2]} := by
  have h₁ := child_tree_eq (binaryFixture a b c) (j := 1) (by norm_num [binaryFixture])
  have h₂ := child_tree_eq (binaryFixture a b c) (j := 2) (by norm_num [binaryFixture])
  simp [generation, degree_tree, Finset.range_add_one, Finset.biUnion_insert, h₁, h₂,
    subfield, binaryFixture]
  ext u
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem tilt_bounds : (2 : ℝ) / 5 < sharedShiftCriticalTilt 2 ∧
    sharedShiftCriticalTilt 2 < (1 : ℝ) / 2 := by
  rw [binary_tilt]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private def siblingFixture := binaryFixture (-1) (-100) (-1)

private theorem siblingFixture_good :
    GoodSiblingPath (sharedShiftCriticalTilt 2) 1 0 siblingFixture [1] := by
  have hsmall : Real.exp (sharedShiftCriticalTilt 2 * -100) ≤ 1 / 5 := by
    rw [show sharedShiftCriticalTilt 2 * -100 = -(100 * sharedShiftCriticalTilt 2) by ring,
      Real.exp_neg]
    apply (inv_le_comm₀ (Real.exp_pos _) (by norm_num : 0 < (1 : ℝ) / 5)).mpr
    norm_num
    linarith [Real.add_one_le_exp (100 * sharedShiftCriticalTilt 2), tilt_bounds.1]
  have hlarge := Real.add_one_le_exp (sharedShiftCriticalTilt 2 / 2)
  intro k
  have hk : k = 0 := Fin.eq_zero k
  subst k
  change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1),
    (1 + Real.exp (sharedShiftCriticalTilt 2 * (if (i : ℕ) = 0 then -1 else -100)))) ≤
    Real.exp (sharedShiftCriticalTilt 2 * (1 - 0) / 2)
  rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 1) = {1} by decide]
  norm_num
  rw [show sharedShiftCriticalTilt 2 * -100 = -(sharedShiftCriticalTilt 2 * 100) by ring]
    at hsmall
  linarith [tilt_bounds.1]

private theorem siblingFixture_bad :
    ¬ GoodSiblingPath (sharedShiftCriticalTilt 2) 1 0 siblingFixture [2] := by
  have hsmall : Real.exp (sharedShiftCriticalTilt 2 / 2) ≤ 4 / 3 :=
    (Real.exp_bound_div_one_sub_of_interval (by linarith [tilt_bounds.1])
      (by linarith [tilt_bounds.2])).trans
      (by apply (div_le_iff₀ (by linarith [tilt_bounds.2])).mpr; linarith [tilt_bounds.2])
  have hlarge := Real.add_one_le_exp (-sharedShiftCriticalTilt 2)
  intro h
  have h₀ := h 0
  change (∑ i ∈ Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 2),
    (1 + Real.exp (sharedShiftCriticalTilt 2 * (if (i : ℕ) = 0 then -1 else -100)))) ≤
    Real.exp (sharedShiftCriticalTilt 2 * (1 - 0) / 2) at h₀
  rw [show Finset.univ.filter (fun i : Fin 2 => (i : ℕ) + 1 ≠ 2) = {0} by decide] at h₀
  norm_num at h₀
  linarith [tilt_bounds.2]

private theorem siblingFixture_neg_at_length_one {u : Address} (hlen : u.length = 1) :
    position 0 siblingFixture u < 0 := by
  cases u with
  | nil => simp at hlen
  | cons i u =>
    have hu : u = [] := by simpa using hlen
    subst u
    by_cases hi : i - 1 = 0 <;> norm_num [siblingFixture, binaryFixture, hi]

private theorem siblingFixture_too_deep {u : Address} (hlen : 1 < u.length) :
    ¬ (∀ k < u.length, 0 ≤ position 0 siblingFixture (u.take k)) := by
  intro h
  exact (not_le_of_gt (siblingFixture_neg_at_length_one (by simp [hlen.le]))) (h 1 hlen)

private theorem siblingFixture_total : totalSurvivingProgeny 0 siblingFixture = 1 := by
  unfold totalSurvivingProgeny
  rw [tsum_eq_single 0]
  · simp [survivingGeneration_zero]
  · intro n hn
    have h : survivingGeneration 0 siblingFixture n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hg, hs⟩ := (mem_survivingGeneration _ _ _ _).mp hu
      have hlen := ((mem_generation _ _ _).mp hg).2
      have hpos : 0 ≤ position 0 siblingFixture (u.take 1) :=
        hs ⟨1, by omega⟩
      exact (not_le_of_gt (siblingFixture_neg_at_length_one (by simp; omega))) hpos
    simp [h]

private theorem siblingFixture_absorbed : absorbedAtLevel 1 0 siblingFixture = 0 := by
  classical
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  suffices (generation (tree siblingFixture) n).filter (fun u =>
      (∀ k < u.length, position 0 siblingFixture (u.take k) ∈ Set.Icc 0 1) ∧
        1 < position 0 siblingFixture u) = ∅ by simpa [absorbedAtLevel, this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨hg, hbox, hpos⟩ := Finset.mem_filter.mp hu
  have hlen := ((mem_generation _ _ _).mp hg).2
  rcases n with _ | _ | n
  · have : u = [] := List.length_eq_zero_iff.mp hlen
    subst u
    norm_num at hpos
  · linarith [siblingFixture_neg_at_length_one hlen]
  · exact siblingFixture_too_deep (by omega) (fun k hk => (hbox k hk).1)

private theorem siblingFixture_lower : lowerExitProgeny 1 0 siblingFixture = 2 := by
  have hid := firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary
    (ω := siblingFixture) (x := 0) (fun _ => rfl) (by rw [siblingFixture_total]; simp)
  rw [← firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit siblingFixture_absorbed,
    hid, siblingFixture_total]
  norm_num

private theorem siblingFixture_goodCount :
    goodLowerExitProgeny (sharedShiftCriticalTilt 2) 1 0 siblingFixture = 1 := by
  classical
  unfold goodLowerExitProgeny
  rw [tsum_eq_single 1]
  · let test (u : Address) :=
        ((∀ k < u.length, position 0 siblingFixture (u.take k) ∈ Set.Icc 0 1) ∧
          position 0 siblingFixture u < 0) ∧ GoodSiblingPath (sharedShiftCriticalTilt 2)
            1 0 siblingFixture u
    have h₁ : test [1] := by
      refine ⟨⟨fun k hk => ?_, siblingFixture_neg_at_length_one rfl⟩, siblingFixture_good⟩
      have hk0 : k = 0 := by simpa using hk
      subst k
      norm_num
    have h₂ : ¬ test [2] := fun h => siblingFixture_bad h.2
    change ((generation (tree siblingFixture) 1).filter test).card = (1 : ℝ≥0∞)
    rw [show generation (tree siblingFixture) 1 = {[1], [2]} from
      binaryFixture_generation_one .., Finset.filter_insert, ite_eq_left h₁,
      Finset.filter_singleton, ite_eq_right h₂]
    simp
  · intro n hn
    suffices (generation (tree siblingFixture) n).filter (fun u =>
        ((∀ k < u.length, position 0 siblingFixture (u.take k) ∈ Set.Icc 0 1) ∧
          position 0 siblingFixture u < 0) ∧
            GoodSiblingPath (sharedShiftCriticalTilt 2) 1 0 siblingFixture u) = ∅ by
      simp only [this, Finset.card_empty, Nat.cast_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hg, ⟨hbox, hneg⟩, _⟩ := Finset.mem_filter.mp hu
    have hlen := ((mem_generation _ _ _).mp hg).2
    by_cases hz : n = 0
    · have : u = [] := List.length_eq_zero_iff.mp (hlen.trans hz)
      subst u
      norm_num at hneg
    · exact siblingFixture_too_deep (by omega) (fun k hk => (hbox k hk).1)

example : badLowerExitProgeny (sharedShiftCriticalTilt 2) 1 0 siblingFixture = 1 := by
  have h := lowerExitProgeny_eq_good_add_bad (sharedShiftCriticalTilt 2) 1 0 siblingFixture
  rw [siblingFixture_goodCount, siblingFixture_lower] at h
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.symm.trans (by norm_num))

example : firstNegativeProgeny 0 siblingFixture = 2 := by
  rw [firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit siblingFixture_absorbed,
    siblingFixture_lower]

example (ω : ReproductionField) : totalSurvivingProgeny (-1) ω = 0 :=
  totalSurvivingProgeny_eq_zero_of_neg (by norm_num)

example (ω : ReproductionField) : firstNegativeProgeny (-1) ω = 1 :=
  firstNegativeProgeny_eq_one_of_neg (by norm_num)

private theorem negativeRoot_good (ω : ReproductionField) :
    goodLowerExitProgeny (sharedShiftCriticalTilt 2) 1 (-1) ω = 1 := by
  classical
  unfold goodLowerExitProgeny
  rw [tsum_eq_single 0]
  · simp [generation, Finset.filter_singleton, GoodSiblingPath]
  · intro n hn
    suffices (generation (tree ω) n).filter (fun u =>
        ((∀ k < u.length, position (-1) ω (u.take k) ∈ Set.Icc 0 1) ∧
          position (-1) ω u < 0) ∧ GoodSiblingPath (sharedShiftCriticalTilt 2) 1 (-1) ω u) =
          ∅ by simp only [this, Finset.card_empty, Nat.cast_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hz := ((mem_generation _ _ _).mp (Finset.mem_filter.mp hu).1).2
    have h := ((Finset.mem_filter.mp hu).2.1.1 0 (by omega)).1
    norm_num at h

example (ω : ReproductionField) : badLowerExitProgeny (sharedShiftCriticalTilt 2) 1 (-1) ω = 0 := by
  classical
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  suffices (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position (-1) ω (u.take k) ∈ Set.Icc 0 1) ∧ position (-1) ω u < 0) ∧
        ¬GoodSiblingPath (sharedShiftCriticalTilt 2) 1 (-1) ω u) = ∅ by
    simp only [Finset.card_empty, Nat.cast_zero, this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨_, ⟨hbox, _⟩, hbad⟩ := Finset.mem_filter.mp hu
  cases u with
  | nil => simp [GoodSiblingPath] at hbad
  | cons j u =>
    have h := (hbox 0 (by simp)).1
    norm_num at h

example {x : ℝ} (hx : 0 ≤ x) :
    fieldLaw sharedShiftCriticalBinaryLaw {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny x ω} =
      ENNReal.ofReal (1 - Real.exp (-(2 * sharedShiftCriticalRate 2 * x)) / (7 - 4 * √2)) := by
  rw [critical_binary_progeny_tail_one hx,
    show 1 + 2 * sharedShiftCriticalRate 2 = 7 - 4 * √2 by rw [binary_rate]; ring]

example : fieldLaw sharedShiftCriticalBinaryLaw {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny 0 ω} =
    ENNReal.ofReal ((6 - 4 * √2) / (7 - 4 * √2)) := by
  rw [critical_binary_progeny_tail_one (by norm_num), binary_rate]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have h : (7 : ℝ) - 4 * √2 ≠ 0 := by linarith [tilt_bounds.2, binary_tilt]
  congr 1
  rw [show 1 + 2 * (3 - 2 * √2) = 7 - 4 * √2 by ring]
  field_simp [h]
  ring

private def levelFixture := binaryFixture 1 (-1) (-5)

private theorem position_constantFixture (c x : ℝ) (u : Address) :
    position x (fun _ => (2, fun _ => c)) u = x + c * u.length := by
  induction u generalizing x with
  | nil => simp
  | cons j u ih =>
    change position (x + c) (fun _ => (2, fun _ => c)) u = _
    rw [ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem position_levelFixture_deep {u : Address} (h : 2 ≤ u.length) :
    position 0 levelFixture u < 0 := by
  cases u with
  | nil => simp at h
  | cons j u =>
    change position (0 + (if j - 1 = 0 then 1 else -1))
      (fun _ => (2, fun _ => (-5 : ℝ))) u < 0
    rw [position_constantFixture]
    have hlen : 1 ≤ (u.length : ℝ) := by exact_mod_cast (show 1 ≤ u.length by simpa using h)
    split <;> linarith

private theorem levelFixture_absorbed {L : ℝ} (hL : 0 ≤ L) :
    absorbedAtLevel L 0 levelFixture = if L < 1 then 1 else 0 := by
  classical
  unfold absorbedAtLevel
  rw [tsum_eq_single 1]
  · rw [show generation (tree levelFixture) 1 = {[1], [2]} from
      binaryFixture_generation_one ..]
    by_cases h : L < 1 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, levelFixture, binaryFixture,
        Set.mem_Icc, hL, h, show ¬L < -1 by linarith]
  · intro n hn
    suffices (generation (tree levelFixture) n).filter (fun u =>
        (∀ k < u.length, position 0 levelFixture (u.take k) ∈ Set.Icc 0 L) ∧
          L < position 0 levelFixture u) = ∅ by
      simp only [this, Finset.card_empty, Nat.cast_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨hgen, _, hp⟩ := Finset.mem_filter.mp hu
    have hlen := ((mem_generation _ _ _).mp hgen).2
    cases u with
    | nil => exact (not_lt_of_ge hL) hp
    | cons j v =>
      have hv : 2 ≤ (j :: v).length := by simp at hlen ⊢; omega
      exact (not_lt_of_ge (position_levelFixture_deep hv).le) (hL.trans_lt hp)

private theorem forall_le_one (p : ℕ → Prop) :
    (∀ k ≤ 1, p k) ↔ p 0 ∧ p 1 := by
  refine ⟨fun h => ⟨h 0 (by decide), h 1 le_rfl⟩, ?_⟩
  intro h k hk
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · exact h.1
  · exact h.2

private theorem levelFixture_lower {L : ℝ} (hL : 0 ≤ L) :
    lowerExitProgeny L 0 levelFixture = if 1 ≤ L then 3 else 1 := by
  classical
  unfold lowerExitProgeny
  rw [tsum_eq_sum (s := Finset.range 3)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      show generation (tree levelFixture) 1 = {[1], [2]} from
        binaryFixture_generation_one ..,
      show generation (tree levelFixture) 2 = {[1, 1], [1, 2], [2, 1], [2, 2]} from
        binaryFixture_generation_two ..]
    by_cases h : 1 ≤ L <;>
      norm_num [generation, Finset.filter_insert, Finset.filter_singleton, levelFixture,
        binaryFixture, subfield, forall_le_one, Set.mem_Icc, hL, h]
  · intro n hn
    have hn3 : 3 ≤ n := Nat.le_of_not_gt (by simpa using hn)
    have he : (generation (tree levelFixture) n).filter (fun u =>
        (∀ k < u.length, position 0 levelFixture (u.take k) ∈ Set.Icc 0 L) ∧
          position 0 levelFixture u < 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hgen, hbox, _⟩ := Finset.mem_filter.mp hu
      have hlen := (mem_generation _ _ _).mp hgen |>.2
      exact (not_le_of_gt (position_levelFixture_deep (by simp; omega)))
        (hbox 2 (by omega)).1
    simp only [he, Finset.card_empty, Nat.cast_zero]

private theorem levelFixture_first : firstNegativeProgeny 0 levelFixture = 3 := by
  have h : absorbedAtLevel 1 0 levelFixture = 0 := by
    rw [levelFixture_absorbed (by norm_num)]
    simp
  rw [firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit h,
    levelFixture_lower (by norm_num)]
  simp

example : absorbedAtLevel (1 / 2) 0 levelFixture = 1 ∧
    lowerExitProgeny (1 / 2) 0 levelFixture = 1 ∧
    lowerExitProgeny (1 / 2) 0 levelFixture ≠ firstNegativeProgeny 0 levelFixture := by
  rw [levelFixture_absorbed (by norm_num), levelFixture_lower (by norm_num), levelFixture_first]
  norm_num

private def zeroFixture : ReproductionField := fun _ => (2, fun _ => 0)

private theorem position_zeroFixture (u : Address) : position 0 zeroFixture u = 0 := by
  change position 0 (fun _ => (2, fun _ => 0)) u = 0
  rw [position_constantFixture]
  simp

private theorem zeroFixture_total : totalSurvivingProgeny 0 zeroFixture = ⊤ := by
  have hp (n : ℕ) : Present (tree zeroFixture) (List.replicate n 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, present_cons, child_tree_eq zeroFixture (j := 1) (by decide)]
      exact ⟨by decide, by decide, ih⟩
  have hgen (n : ℕ) : List.replicate n 1 ∈ survivingGeneration 0 zeroFixture n :=
    (mem_survivingGeneration _ _ _ _).mpr
      ⟨(mem_generation _ _ _).mpr ⟨hp n, by simp⟩, fun _ => (position_zeroFixture _).symm.le⟩
  unfold totalSurvivingProgeny
  apply top_unique
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (show (1 : ℝ≥0∞) ≠ 0 by simp)]
  exact ENNReal.tsum_le_tsum fun n => by
    exact_mod_cast (Finset.card_pos.mpr ⟨_, hgen n⟩)

example : firstNegativeProgeny 0 zeroFixture = 0 ∧ absorbedAtLevel 1 0 zeroFixture = 0 ∧
    lowerExitProgeny 1 0 zeroFixture = 0 := by
  classical
  simp [firstNegativeProgeny, absorbedAtLevel, lowerExitProgeny, position_zeroFixture]

example : firstNegativeProgeny 0 zeroFixture ≠ totalSurvivingProgeny 0 zeroFixture + 1 := by
  classical
  simp [firstNegativeProgeny, position_zeroFixture, zeroFixture_total]

private def unitBarrier : ℝ := 1 / (√2 - 1)

private theorem unitBarrier_mul : sharedShiftCriticalTilt 2 * unitBarrier = 1 := by
  unfold unitBarrier
  rw [← binary_tilt]
  field_simp [show sharedShiftCriticalTilt 2 ≠ 0 by linarith [tilt_bounds.1]]

private theorem unitBarrier_nonneg : 0 ≤ unitBarrier := by
  unfold unitBarrier
  rw [← binary_tilt]
  exact div_nonneg zero_le_one (by linarith [tilt_bounds.1])

example :
    ∃ C₁ C₂ C₃ c : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ 0 < c ∧
      ∀ x ∈ ({0, unitBarrier} : Set ℝ),
        (∫⁻ ω, absorbedAtLevel unitBarrier x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
          ENNReal.ofReal (C₁ * (1 + (√2 - 1) * x) * Real.exp ((√2 - 1) * (x - unitBarrier))) ∧
        (∫⁻ ω, badLowerExitProgeny (√2 - 1) unitBarrier x ω
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
          ENNReal.ofReal (C₂ * ((1 + (√2 - 1) * x) * Real.exp ((√2 - 1) * x) +
            Real.exp ((√2 - 1) * x - c))) ∧
        (∫⁻ ω, goodLowerExitProgeny (√2 - 1) unitBarrier x ω ^ 2
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
          ENNReal.ofReal (C₃ * (1 + (√2 - 1) * x) * Real.exp ((√2 - 1) * x + 1)) := by
  obtain ⟨C₁, h₁, H⟩ := absorbedAtLevel_expectation_le
  obtain ⟨C₂, c, h₂, hc, B⟩ := badLowerExitProgeny_expectation_le
  obtain ⟨C₃, h₃, G⟩ := goodLowerExitProgeny_sq_expectation_le
  refine ⟨C₁, C₂, C₃, c, h₁, h₂, h₃, hc, fun x hx => ?_⟩
  have hbox : x ∈ Set.Icc 0 unitBarrier := by
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact ⟨le_rfl, unitBarrier_nonneg⟩
    · rw [Set.mem_singleton_iff.mp hx']
      exact ⟨unitBarrier_nonneg, le_rfl⟩
  have hL : 1 ≤ sharedShiftCriticalTilt 2 * unitBarrier := unitBarrier_mul.ge
  have hunit : (√2 - 1) * unitBarrier = 1 := by rw [← binary_tilt, unitBarrier_mul]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [binary_tilt, hunit, div_one] using H _ _ hL hbox.1 hbox.2
  · simpa only [binary_tilt, hunit, one_pow, div_one, mul_one] using
      B _ _ hL hbox.1 hbox.2
  · simpa only [binary_tilt, hunit, one_pow, div_one] using G _ _ hL hbox.1 hbox.2

example (x : ℝ) :
    fieldLaw sharedShiftCriticalBinaryLaw {ω | 1 ≤ absorbedAtLevel unitBarrier x ω} ≤
      ∫⁻ ω, absorbedAtLevel unitBarrier x ω ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  have hm : Measurable (fun ω : ReproductionField => absorbedAtLevel unitBarrier x ω) := by
    have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_absorbedAtLevel unitBarrier).comp hp
  simpa only [one_mul] using mul_meas_ge_le_lintegral hm 1

example :
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 0 ≤ x →
        fieldLaw sharedShiftCriticalBinaryLaw {ω | (2 : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
          ENNReal.ofReal (C * (x + 1) * Real.exp ((√2 - 1) * x) / (2 * Real.log 2 ^ 2))) ∧
      ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
        fieldLaw sharedShiftCriticalBinaryLaw {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
          ENNReal.ofReal (C * (x + 1) * Real.exp ((√2 - 1) * x) / (n * Real.log n ^ 2)) := by
  obtain ⟨C, hC, h⟩ := critical_binary_progeny_tail_le
  refine ⟨C, hC, fun x hx => ?_, fun x hx n hn => ?_⟩
  · simpa [binary_tilt] using h x hx 2 (by decide)
  · simpa only [binary_tilt] using h x hx n hn

example : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, totalSurvivingProgeny 0 ω ≠ ⊤ :=
  ae_totalSurvivingProgeny_ne_top 0

end BGW.BranchingRandomWalk
