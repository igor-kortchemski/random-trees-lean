/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.Probability.ExponentialResidual

/-!
# Auxiliary computations for the critical binary progeny tail

This module computes the root-generation probability for the exact `n = 1` tail of the critical
binary shared-shift model.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Auxiliary reducible copy of the critical binary shared-shift law. -/
private abbrev sharedShiftCriticalBinaryLawAux : Measure Reproduction :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure (sharedShiftCriticalRate 2))

/-- Auxiliary reducible copy of total surviving progeny. -/
private abbrev totalSurvivingProgenyAux (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, ((survivingGeneration x ω n).card : ℝ≥0∞)

/-- The auxiliary total surviving progeny is measurable for each fixed start. -/
private theorem measurable_totalSurvivingProgenyAux (x : ℝ) :
    Measurable (fun ω : ReproductionField => totalSurvivingProgenyAux x ω) := by
  apply Measurable.tsum
  intro n
  exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
    (measurable_survivingGeneration x n)

/-- A nonnegative starting point already contributes the root to the surviving progeny. -/
private theorem one_le_totalSurvivingProgenyAux_aux {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) :
    1 ≤ totalSurvivingProgenyAux x ω := by
  have h0 : (1 : ℝ≥0∞) ≤ ((survivingGeneration x ω 0).card : ℝ≥0∞) := by
    simp [survivingGeneration_zero, hx]
  change 1 ≤ ∑' n : ℕ, ((survivingGeneration x ω n).card : ℝ≥0∞)
  exact h0.trans (ENNReal.le_tsum
    (f := fun n : ℕ => ((survivingGeneration x ω n).card : ℝ≥0∞)) 0)

/-- A negative start has no surviving vertex. -/
private theorem totalSurvivingProgenyAux_eq_zero_of_neg_aux {x : ℝ} {ω : ReproductionField}
    (hx : x < 0) : totalSurvivingProgenyAux x ω = 0 := by
  classical
  unfold totalSurvivingProgenyAux
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  have hgen : survivingGeneration x ω n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hs := ((mem_survivingGeneration x ω n u).mp hu).2
    have h0 := hs ⟨0, by simp⟩
    exact (not_le_of_gt hx) (by simpa using h0)
  simp only [hgen, Finset.card_empty, Nat.cast_zero]

/-- Positivity of total surviving progeny is exactly nonnegativity of the start. -/
private theorem totalSurvivingProgenyAux_pos_iff_aux (x : ℝ) (ω : ReproductionField) :
    0 < totalSurvivingProgenyAux x ω ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra hx
    have hxneg : x < 0 := lt_of_not_ge hx
    rw [totalSurvivingProgenyAux_eq_zero_of_neg_aux hxneg] at h
    exact (lt_irrefl 0 h)
  · exact fun hx => zero_lt_one.trans_le (one_le_totalSurvivingProgenyAux_aux hx)

/-- A binary nonnegative root splits total surviving progeny into one plus its two subfields. -/
private theorem totalSurvivingProgenyAux_eq_two_children_aux {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) (hbin : (ω []).1 = 2) :
    totalSurvivingProgenyAux x ω =
      1 + totalSurvivingProgenyAux (x + (ω []).2 0) (subfield ω 1) +
        totalSurvivingProgenyAux (x + (ω []).2 1) (subfield ω 2) := by
  classical
  unfold totalSurvivingProgenyAux
  let f : ℕ → ℝ≥0∞ := fun n => ((survivingGeneration x ω n).card : ℝ≥0∞)
  let g : ℕ → ℕ → ℝ≥0∞ := fun j n =>
    ((survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).card : ℝ≥0∞)
  have hgen (n : ℕ) : survivingGeneration x ω (n + 1) =
      (Finset.range 2).biUnion fun j =>
        (survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
          (List.cons (j + 1)) := by
    ext w
    cases w with
    | nil =>
      constructor
      · intro h
        have hlen := ((mem_generation (tree ω) (n + 1) []).mp
          ((mem_survivingGeneration x ω (n + 1) []).mp h).1).2
        simp at hlen
      · intro h
        obtain ⟨j, hj, himage⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp himage
        simp at heq
    | cons j v =>
      constructor
      · intro h
        have hg := ((mem_survivingGeneration x ω (n + 1) (j :: v)).mp h).1
        have hs := ((mem_survivingGeneration x ω (n + 1) (j :: v)).mp h).2
        have hgc : (1 ≤ j ∧ j ≤ (ω []).1) ∧
            v ∈ generation (tree (subfield ω j)) n := by
          rw [mem_generation] at hg
          rw [mem_generation]
          obtain ⟨⟨hj1, hjdeg, hp⟩, hlen⟩ := hg
          have hchild : child (tree ω) j = tree (subfield ω j) :=
            child_tree_eq ω ⟨hj1, by simpa only [degree_tree] using hjdeg⟩
          exact ⟨⟨hj1, by simpa only [degree_tree] using hjdeg⟩,
            ⟨by rwa [← hchild], by simpa using hlen⟩⟩
        have hsc : 0 ≤ x ∧
            SurvivesAt (x + (ω []).2 (j - 1)) (subfield ω j) v := by
          constructor
          · exact hs ⟨0, by simp⟩
          · intro k
            have hk := hs ⟨k.val + 1, by simp only [List.length_cons]; omega⟩
            simpa only [List.take_succ_cons, position_cons] using hk
        have hj : j = 1 ∨ j = 2 := by
          rw [hbin] at hgc
          omega
        rcases hj with rfl | rfl
        · refine Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_image.mpr ?_⟩
          exact ⟨v, (mem_survivingGeneration _ _ _ _).mpr ⟨hgc.2, hsc.2⟩, rfl⟩
        · refine Finset.mem_biUnion.mpr ⟨1, by simp, Finset.mem_image.mpr ?_⟩
          exact ⟨v, (mem_survivingGeneration _ _ _ _).mpr ⟨hgc.2, hsc.2⟩, rfl⟩
      · intro h
        obtain ⟨k, hk, himage⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp himage
        obtain ⟨rfl, rfl⟩ := List.cons.inj heq
        have hv := (mem_survivingGeneration _ _ _ _).mp hv'
        apply (mem_survivingGeneration _ _ _ _).mpr
        have hgenmem : (k + 1) :: v' ∈ generation (tree ω) (n + 1) := by
          rw [mem_generation]
          have hvalid : 1 ≤ k + 1 ∧ k + 1 ≤ (ω []).1 := by
            rw [hbin]
            exact ⟨by omega, Finset.mem_range.mp hk⟩
          have hchild : child (tree ω) (k + 1) = tree (subfield ω (k + 1)) :=
            child_tree_eq ω hvalid
          have hvgen := (mem_generation _ _ _).mp hv.1
          exact ⟨⟨hvalid.1, hvalid.2, hchild.symm ▸ hvgen.1⟩, by simpa using hvgen.2⟩
        refine ⟨hgenmem, fun i => ?_⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hx
        · simpa only [Fin.val_succ, List.take_succ_cons, position_cons,
          Nat.add_sub_cancel] using hv.2 i
  calc
    _ = f 0 + ∑' n : ℕ, f (n + 1) := by
      have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
      simpa only [Finset.sum_range_one, Nat.zero_add] using h
    _ = 1 + ∑' n : ℕ, (g 0 n + g 1 n) := by
      congr 1
      · simp [f, survivingGeneration_zero, hx]
      · apply tsum_congr
        intro n
        simp only [f, g]
        have hcard (s : ℕ → Finset Address) :
            ((Finset.range 2).biUnion fun j =>
              (s j).image (List.cons (j + 1))).card = (s 0).card + (s 1).card := by
          rw [Finset.card_biUnion]
          · have himage (j : ℕ) : ((s j).image (List.cons (j + 1))).card = (s j).card :=
              Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
            simp [Finset.sum_range_succ, himage]
          · intro i hi j hj hij
            apply Finset.disjoint_left.mpr
            intro u hu hv
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
            exact hij (by simpa using (List.cons.inj he).1.symm)
        rw [hgen, hcard, Nat.cast_add]
    _ = 1 + ((∑' n : ℕ, g 0 n) + ∑' n : ℕ, g 1 n) := by rw [ENNReal.tsum_add]
    _ = _ := by simp only [g, add_assoc]

/-- The first two coordinates of an infinite independent product have the finite product law. -/
private theorem infinitePi_map_two_aux (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.map (fun y : ℕ → ℝ => fun i : Fin 2 => y (i : ℕ))
      (Measure.infinitePi fun _ : ℕ => ν) = Measure.pi (fun _ : Fin 2 => ν) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin 2 => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

/-- Conditional on a nonnegative shared clock and start, both sibling clocks exceed their sum
with the expected exponential probability. -/
private theorem bad_clock_section_aux (lam x E : ℝ) (hlam : 0 < lam) (hxE : 0 ≤ x + E) :
    (Measure.infinitePi fun _ : ℕ => expMeasure lam) {y | x + E < y 0 ∧ x + E < y 1} =
      ENNReal.ofReal (Real.exp (-(2 * lam * (x + E)))) := by
  let A : Set (Fin 2 → ℝ) := {y | ∀ i, x + E < y i}
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hA : MeasurableSet A := by
    have hset : A = ⋂ i : Fin 2, {y : Fin 2 → ℝ | x + E < y i} := by
      ext y
      simp [A, Fin.forall_fin_two]
    rw [hset]
    exact MeasurableSet.iInter fun i : Fin 2 =>
      measurableSet_lt (measurable_const : Measurable (fun _ : Fin 2 → ℝ => x + E))
        (measurable_pi_apply i : Measurable (fun y : Fin 2 → ℝ => y i))
  have hpre : (fun y : ℕ → ℝ => fun i : Fin 2 => y (i : ℕ)) ⁻¹' A =
      {y | x + E < y 0 ∧ x + E < y 1} := by
    ext y
    simp [A, Fin.forall_fin_two]
  rw [← hpre, ← Measure.map_apply
    (f := fun y : ℕ → ℝ => fun i : Fin 2 => y (i : ℕ)) (by fun_prop) hA,
    infinitePi_map_two_aux,
    BGW.Probability.independent_exponential_all_later (fun _ : Fin 2 => lam)
      (fun _ => hlam) (x + E) hxE]
  congr 2
  simp only [Fin.sum_univ_two]
  ring

/-- Under the critical binary root law, both children are negative with the explicit mass used
for the exact `n = 1` tail. -/
private theorem criticalBinary_bad_root_aux {x : ℝ} (hx : 0 ≤ x) :
    sharedShiftCriticalBinaryLawAux {r : Reproduction | x + r.2 0 < 0 ∧ x + r.2 1 < 0} =
      ENNReal.ofReal (Real.exp (-(2 * sharedShiftCriticalRate 2 * x)) /
        (1 + 2 * sharedShiftCriticalRate 2)) := by
  let lam := sharedShiftCriticalRate 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let M : ((ℕ × ℝ) × (ℕ → ℝ)) → ℝ × (ℕ → ℝ) := fun p => (p.1.2, p.2)
  let A : Set (ℝ × (ℕ → ℝ)) := {p | x + p.1 < p.2 0 ∧ x + p.1 < p.2 1}
  have hM : Measurable M := by fun_prop
  have hA : MeasurableSet A := by
    have hf : Measurable (fun p : ℝ × (ℕ → ℝ) => x + p.1) :=
      measurable_const.add measurable_fst
    have hg0 : Measurable (fun p : ℝ × (ℕ → ℝ) => p.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have hg1 : Measurable (fun p : ℝ × (ℕ → ℝ) => p.2 1) :=
      (measurable_pi_apply 1).comp measurable_snd
    dsimp [A]
    exact (measurableSet_lt hf hg0).inter (measurableSet_lt hf hg1)
  have hmap : Measure.map M
      (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure lam)) =
      (expMeasure (1 : ℝ)).prod (Measure.infinitePi fun _ : ℕ => expMeasure lam) := by
    change Measure.map (Prod.map Prod.snd id) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
  have hR : MeasurableSet {r : Reproduction | x + r.2 0 < 0 ∧ x + r.2 1 < 0} :=
    (measurableSet_lt (measurable_const.add ((measurable_pi_apply 0).comp measurable_snd))
      measurable_const).inter
      (measurableSet_lt (measurable_const.add ((measurable_pi_apply 1).comp measurable_snd))
      measurable_const)
  unfold sharedShiftCriticalBinaryLawAux sharedShiftLaw
  rw [Measure.map_apply (by fun_prop) hR]
  have hpre : (fun p : (ℕ × ℝ) × (ℕ → ℝ) =>
      (p.1.1, fun i => p.1.2 - p.2 i)) ⁻¹'
      {r : Reproduction | x + r.2 0 < 0 ∧ x + r.2 1 < 0} = M ⁻¹' A := by
    ext p
    simp only [M, A, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre]
  rw [← Measure.map_apply hM hA, hmap, Measure.prod_apply hA]
  let _ : IsProbabilityMeasure (expMeasure (2 * lam)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by norm_num) hlam)
  have htailmeas : Measurable (fun E : ℝ => expMeasure (2 * lam) (Set.Ioi E)) :=
    measurable_measure_prodMk_left (measurableSet_lt measurable_fst measurable_snd)
  calc
    _ = ∫⁻ E, ENNReal.ofReal (Real.exp (-(2 * lam * (x + E)))) ∂expMeasure (1 : ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg zero_lt_one] with E hE
      exact bad_clock_section_aux lam x E hlam (add_nonneg hx hE)
    _ = ∫⁻ E, ENNReal.ofReal (Real.exp (-(2 * lam * x))) *
        expMeasure (2 * lam) (Set.Ioi E) ∂expMeasure (1 : ℝ) := by
      apply lintegral_congr_ae
      filter_upwards [BGW.Probability.expMeasure_ae_nonneg zero_lt_one] with E hE
      rw [BGW.Probability.expMeasure_Ioi_of_nonneg (mul_pos (by norm_num) hlam) hE,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [show -(2 * lam * (x + E)) = -(2 * lam * x) + -((2 * lam) * E) by ring,
        Real.exp_add]
    _ = ENNReal.ofReal (Real.exp (-(2 * lam * x))) *
        ∫⁻ E, expMeasure (2 * lam) (Set.Ioi E) ∂expMeasure (1 : ℝ) := by
      rw [lintegral_const_mul _ htailmeas]
    _ = _ := by
      rw [BGW.Probability.lintegral_exponential_tail zero_lt_one (mul_pos (by norm_num) hlam),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring

/-- One plus two extended-nonnegative counts exceeds one exactly when at least one is positive. -/
private theorem one_lt_one_add_add_aux (a b : ℝ≥0∞) : 1 < 1 + a + b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have ha : a = 0 := nonpos_iff_eq_zero.mp hn.1
    have hb : b = 0 := nonpos_iff_eq_zero.mp hn.2
    simp [ha, hb] at h
  · rintro (ha | hb)
    · exact (ENNReal.lt_add_right ENNReal.one_ne_top ha.ne').trans_le (by simp)
    · calc
        1 < 1 + b := ENNReal.lt_add_right ENNReal.one_ne_top hb.ne'
        _ ≤ (1 + b) + a := by simp
        _ = 1 + a + b := by ac_rfl

/-- The critical binary count marginal is the point mass at two. -/
private theorem criticalBinary_count_map_aux :
    sharedShiftCriticalBinaryLawAux.map Prod.fst = Measure.dirac 2 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 2)))).map Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 2))) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-- The exact `n = 1` critical binary tail, computed from the two root sibling clocks. -/
private theorem critical_binary_progeny_tail_one_aux {x : ℝ} (hx : 0 ≤ x) :
    fieldLaw sharedShiftCriticalBinaryLawAux
      {ω | (1 : ℝ≥0∞) < totalSurvivingProgenyAux x ω} =
      ENNReal.ofReal (1 - Real.exp (-(2 * sharedShiftCriticalRate 2 * x)) /
        (1 + 2 * sharedShiftCriticalRate 2)) := by
  let μ := fieldLaw sharedShiftCriticalBinaryLawAux
  let T : Set ReproductionField := {ω | (1 : ℝ≥0∞) < totalSurvivingProgenyAux x ω}
  let B : Set ReproductionField := {ω | x + (ω []).2 0 < 0 ∧ x + (ω []).2 1 < 0}
  have hT : MeasurableSet T := by
    dsimp [T]
    exact measurableSet_lt measurable_const (measurable_totalSurvivingProgenyAux x)
  have hd0 : Measurable (fun ω : ReproductionField => (ω []).2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp (measurable_pi_apply []))
  have hd1 : Measurable (fun ω : ReproductionField => (ω []).2 1) :=
    (measurable_pi_apply 1).comp (measurable_snd.comp (measurable_pi_apply []))
  have hB : MeasurableSet B := by
    dsimp [B]
    exact (measurableSet_lt (measurable_const.add hd0) measurable_const).inter
      (measurableSet_lt (measurable_const.add hd1) measurable_const)
  have hL : ∀ᵐ r ∂sharedShiftCriticalBinaryLawAux, r.1 = 2 := by
    apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton 2)).mp
    rw [criticalBinary_count_map_aux]
    exact (ae_dirac_iff (measurableSet_singleton 2)).mpr rfl
  have hroot : ∀ᵐ ω ∂μ, (ω []).1 = 2 := by
    apply (ae_map_iff (measurable_pi_apply []).aemeasurable
      ((measurableSet_singleton 2).preimage measurable_fst)).mp
    change ∀ᵐ r ∂(fieldLaw sharedShiftCriticalBinaryLawAux).map (fun ω => ω []), r.1 = 2
    rw [fieldLaw_map_root]
    exact hL
  have hiff (ω : ReproductionField) (hω : (ω []).1 = 2) :
      (1 : ℝ≥0∞) < totalSurvivingProgenyAux x ω ↔
        0 ≤ x + (ω []).2 0 ∨ 0 ≤ x + (ω []).2 1 := by
    rw [totalSurvivingProgenyAux_eq_two_children_aux hx hω,
      ← totalSurvivingProgenyAux_pos_iff_aux, ← totalSurvivingProgenyAux_pos_iff_aux]
    exact one_lt_one_add_add_aux _ _
  have hcompl : Tᶜ =ᵐ[μ] B := by
    filter_upwards [hroot] with ω hω
    apply propext
    change (¬(1 : ℝ≥0∞) < totalSurvivingProgenyAux x ω) ↔
      (x + (ω []).2 0 < 0 ∧ x + (ω []).2 1 < 0)
    rw [hiff ω hω]
    simp only [not_or, not_le]
  have hgood : Bᶜ =ᵐ[μ] T := by
    filter_upwards [hcompl] with ω hω
    have hωiff : (¬ω ∈ T) ↔ ω ∈ B := by
      simpa only [Set.mem_compl_iff] using eq_iff_iff.mp hω
    apply propext
    change (¬ω ∈ B) ↔ ω ∈ T
    constructor
    · intro hnB
      by_contra hnT
      exact hnB (hωiff.mp hnT)
    · intro hTω hBω
      exact (hωiff.mpr hBω) hTω
  have hmeasure : μ T = μ Set.univ - μ B := by
    rw [measure_congr hgood.symm, measure_compl hB (measure_ne_top _ _), measure_univ]
  have hBmeasure : μ B = sharedShiftCriticalBinaryLawAux
      {r : Reproduction | x + r.2 0 < 0 ∧ x + r.2 1 < 0} := by
    change μ ((fun ω => ω []) ⁻¹'
      {r : Reproduction | x + r.2 0 < 0 ∧ x + r.2 1 < 0}) = _
    rw [← Measure.map_apply (measurable_pi_apply [])
      ((measurableSet_lt (measurable_const.add
        ((measurable_pi_apply 0).comp measurable_snd)) measurable_const).inter
      (measurableSet_lt (measurable_const.add
        ((measurable_pi_apply 1).comp measurable_snd)) measurable_const)), fieldLaw_map_root]
  rw [show fieldLaw sharedShiftCriticalBinaryLawAux
    {ω | (1 : ℝ≥0∞) < totalSurvivingProgenyAux x ω} = μ T from rfl,
    hmeasure, hBmeasure, criticalBinary_bad_root_aux hx, measure_univ]
  have hden : 0 < 1 + 2 * sharedShiftCriticalRate 2 := by
    have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
    positivity
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1
    (div_nonneg (Real.exp_pos _).le hden.le)]

end BGW.BranchingRandomWalk
