/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExitFiniteness
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowMeasurability
import BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-!
# Good-family exhaustion on an infinite reverse spine

An exit is good at level `c` when the thresholds on its birth edge, marked suffix and
descendant path are all at most `c`. Boundedness on the marked edges and finiteness
on each individual descendant path give setwise exhaustion of the full measure.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

private abbrev ReverseSpineAtom := Option ((ℕ × ℕ) × Address)

private def reverseSpineSiblingStart (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (kj : ℕ × ℕ) : ℝ :=
  1 - (S (kj.1 + 1) - T) + (marks kj.1).1.2 (kj.2 - 1)

private def reverseSpineSiblingActive (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (marks : ℕ → Reproduction × ℕ)
    (kj : ℕ × ℕ) : Prop :=
  1 ≤ kj.2 ∧ kj.2 ≤ (marks kj.1).1.1 ∧ kj.2 ≠ (marks kj.1).2

private def reverseSpineExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ) (marks : ℕ →
  Reproduction
  × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) : ReverseSpineAtom → Prop
  | none => True
  | some (kj, u) =>
    reverseSpineSiblingActive _d₀ _hd₀ marks kj ∧ Present (tree (fields kj)) u ∧
      nonkilledExitAt _d₀ _hd₀ (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) (fields kj) u

private def reverseSpineOvershoot (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ) (marks : ℕ →
  Reproduction × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) : ReverseSpineAtom → ℝ
  | none => T
  | some (kj, u) => position (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) (fields kj) u - 1

private def reverseSpineThreshold (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (k j : ℕ) : ℝ :=
  windowSiblingWeight _d₀ _hd₀ (marks k).1 j * Real.exp (sharedShiftCriticalTilt _d₀ * (T - S (k +
    1))
    / 2)

private def reverseSpineGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ) (marks : ℕ →
  Reproduction
  × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) (c : ℝ) : ReverseSpineAtom → Prop
  | none => ∀ k, reverseSpineThreshold _d₀ _hd₀ T S marks k (marks k).2 ≤ c
  | some (kj, u) =>
    reverseSpineThreshold _d₀ _hd₀ T S marks kj.1 kj.2 ≤ c ∧
    (∀ k > kj.1, reverseSpineThreshold _d₀ _hd₀ T S marks k (marks k).2 ≤ c) ∧
    ∀ k : Fin u.length,
      windowSiblingWeight _d₀ _hd₀ (fields kj (u.take k)) (u.get k) *
        Real.exp (sharedShiftCriticalTilt _d₀ *
          (position (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) (fields kj) (u.take k) - 1) /
            2)
        ≤ c

private theorem reverseSpineGood_mono (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    {c c' : ℝ} (hc : c ≤ c') (u : ReverseSpineAtom) :
    reverseSpineGood _d₀ _hd₀ T S marks fields c u → reverseSpineGood _d₀ _hd₀ T S marks fields c'
      u :=
      by
  cases u with
  | none => exact fun h k => (h k).trans hc
  | some a =>
    obtain ⟨kj, u⟩ := a
    exact fun h => ⟨h.1.trans hc, fun k hk => (h.2.1 k hk).trans hc,
      fun k => (h.2.2 k).trans hc⟩

private theorem eventually_reverseSpineGood (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    (hB : BddAbove (Set.range fun k => reverseSpineThreshold _d₀ _hd₀ T S marks k (marks k).2))
    (u : ReverseSpineAtom) :
    ∀ᶠ c in atTop, reverseSpineGood _d₀ _hd₀ T S marks fields c u := by
  obtain ⟨B, hB⟩ := hB
  cases u with
  | none =>
    filter_upwards [eventually_ge_atTop B] with c hc
    exact fun k => (hB ⟨k, rfl⟩).trans hc
  | some a =>
    obtain ⟨kj, u⟩ := a
    have hinternal : ∀ᶠ c : ℝ in atTop, ∀ k : Fin u.length,
        windowSiblingWeight _d₀ _hd₀ (fields kj (u.take k)) (u.get k) *
          Real.exp (sharedShiftCriticalTilt _d₀ *
            (position (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) (fields kj) (u.take k) - 1) /
              2)
          ≤ c := by
      rw [Filter.eventually_all]
      exact fun k => eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop B,
      eventually_ge_atTop (reverseSpineThreshold _d₀ _hd₀ T S marks kj.1 kj.2), hinternal]
      with c hc hj hi
    exact ⟨hj, fun k _ => (hB ⟨k, rfl⟩).trans hc, hi⟩

private def reverseSpineMeasure (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ) (marks : ℕ →
  Reproduction × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) (κ : Option ℝ) : Measure ℝ :=
  Measure.sum fun u : ReverseSpineAtom =>
    if reverseSpineExit _d₀ _hd₀ T S marks fields u ∧
        (∀ c, κ = some c → reverseSpineGood _d₀ _hd₀ T S marks fields c u) then
      Measure.dirac (reverseSpineOvershoot _d₀ _hd₀ T S marks fields u)
    else 0

private theorem reverseSpineMeasure_mono (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    {c c' : ℝ} (hc : c ≤ c') :
    reverseSpineMeasure _d₀ _hd₀ T S marks fields (some c) ≤
      reverseSpineMeasure _d₀ _hd₀ T S marks fields (some c') := by
  apply Measure.le_iff.mpr
  intro A hA
  simp only [reverseSpineMeasure, Measure.sum_apply _ hA]
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs with h h'
  · exact le_rfl
  · exact (h' ⟨h.1, fun b hb => by
      obtain rfl := Option.some.inj hb
      exact reverseSpineGood_mono _d₀ _hd₀ T S marks fields hc u (h.2 c rfl)⟩).elim
  · exact bot_le
  · exact le_rfl

private theorem reverseSpineMeasure_good_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) (c : ℝ) :
    reverseSpineMeasure _d₀ _hd₀ T S marks fields (some c) ≤
      reverseSpineMeasure _d₀ _hd₀ T S marks fields none := by
  apply Measure.le_iff.mpr
  intro A hA
  simp only [reverseSpineMeasure, Measure.sum_apply _ hA]
  apply ENNReal.tsum_le_tsum
  intro u
  split_ifs with h h'
  · exact le_rfl
  · exact (h' ⟨h.1, by simp⟩).elim
  · exact bot_le
  · exact le_rfl

private theorem tendsto_reverseSpineMeasure_good (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    (hB : BddAbove (Set.range fun k => reverseSpineThreshold _d₀ _hd₀ T S marks k (marks k).2))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Tendsto (fun c : ℝ => reverseSpineMeasure _d₀ _hd₀ T S marks fields (some c) A) atTop
      (𝓝 (reverseSpineMeasure _d₀ _hd₀ T S marks fields none A)) := by
  let μ := reverseSpineMeasure _d₀ _hd₀ T S marks fields
  have heq : (⨆ c : ℝ, μ (some c) A) = μ none A := by
    apply le_antisymm
    · exact iSup_le fun c => reverseSpineMeasure_good_le _d₀ _hd₀ T S marks fields c A
    let F := fun u : ReverseSpineAtom =>
      if reverseSpineExit _d₀ _hd₀ T S marks fields u then
        Measure.dirac (reverseSpineOvershoot _d₀ _hd₀ T S marks fields u) A else 0
    have hμ : μ none A = ∑' u, F u := by
      rw [show μ none = reverseSpineMeasure _d₀ _hd₀ T S marks fields none by rfl,
        reverseSpineMeasure, Measure.sum_apply _ hA]
      congr 1
      funext u
      by_cases h : reverseSpineExit _d₀ _hd₀ T S marks fields u <;> simp [F, h]
    rw [hμ, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    obtain ⟨c, hc⟩ := ((Filter.eventually_all_finset s).mpr fun u _ =>
      eventually_reverseSpineGood _d₀ _hd₀ T S marks fields hB u).exists
    refine le_iSup_of_le c ?_
    rw [show μ (some c) = reverseSpineMeasure _d₀ _hd₀ T S marks fields (some c) by rfl,
      reverseSpineMeasure, Measure.sum_apply _ hA]
    refine (Finset.sum_le_sum (g := fun u => (if reverseSpineExit _d₀ _hd₀ T S marks fields u ∧
        (∀ d, some c = some d → reverseSpineGood _d₀ _hd₀ T S marks fields d u) then
      Measure.dirac (reverseSpineOvershoot _d₀ _hd₀ T S marks fields u) else 0) A)
      (fun u hu => ?_)).trans (ENNReal.sum_le_tsum _)
    have hgood : ∀ d, some c = some d → reverseSpineGood _d₀ _hd₀ T S marks fields d u :=
      fun d hd => Option.some.inj hd ▸ hc u hu
    by_cases h : reverseSpineExit _d₀ _hd₀ T S marks fields u <;> simp [F, h, hgood]
  rw [← heq]
  exact tendsto_atTop_iSup fun c c' hc => reverseSpineMeasure_mono _d₀ _hd₀ T S marks fields hc A


private def reverseSpineSiblingExpMass (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) : ℝ≥0∞ :=
  ∑' kj : ℕ × ℕ, if reverseSpineSiblingActive _d₀ _hd₀ marks kj then
    ∫⁻ y, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ * y))
      ∂nonkilledHighBarrierOvershootMeasure 1
        (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) (fields kj)
  else 0

private theorem ae_reverseSpineSiblingExpMass_ne_top (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ)
    (h : (∑' kj : ℕ × ℕ, if reverseSpineSiblingActive _d₀ _hd₀ marks kj then
      ENNReal.ofReal
        (Real.exp (sharedShiftCriticalTilt _d₀ * (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj -
          1)))
      else 0) ≠ ⊤) :
    ∀ᵐ fields ∂Measure.infinitePi (fun _ : ℕ × ℕ => fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)),
      reverseSpineSiblingExpMass _d₀ _hd₀ T S marks fields ≠ ⊤ := by
  let P := fieldLaw (sharedShiftCriticalDaryLaw _d₀ _hd₀)
  let μ := Measure.infinitePi (fun _ : ℕ × ℕ => P)
  let e := fun y : ℝ => Real.exp (sharedShiftCriticalTilt _d₀ * y)
  let G (kj : ℕ × ℕ) (ω : ReproductionField) :=
    ∫⁻ y, ENNReal.ofReal (e y)
      ∂nonkilledHighBarrierOvershootMeasure 1 (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj) ω
  have hG (kj : ℕ × ℕ) : Measurable (G kj) :=
    (measurable_nonkilled_integral _d₀ _hd₀ 1 e (by fun_prop)).comp
      (measurable_const.prodMk measurable_id)
  have hm (kj : ℕ × ℕ) : Measurable (fun fields : (ℕ × ℕ) → ReproductionField =>
      if reverseSpineSiblingActive _d₀ _hd₀ marks kj then G kj (fields kj) else 0) := by
    split_ifs
    · exact (hG kj).comp (measurable_pi_apply kj)
    · exact measurable_const
  have hbound : (∫⁻ fields, reverseSpineSiblingExpMass _d₀ _hd₀ T S marks fields ∂μ) ≤
      ∑' kj : ℕ × ℕ, if reverseSpineSiblingActive _d₀ _hd₀ marks kj then
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ *
          (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj - 1))) else 0 := by
    unfold reverseSpineSiblingExpMass
    rw [lintegral_tsum fun kj => (hm kj).aemeasurable]
    apply ENNReal.tsum_le_tsum
    intro kj
    split_ifs with hkj
    · change (∫⁻ fields, G kj (fields kj) ∂μ) ≤ _
      rw [(measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => P) kj).lintegral_comp (hG kj)]
      exact CriticalProgenyMoments.lintegral_nonkilled_exp_le _d₀ _hd₀ 1 _
    · simp
  exact (ae_lt_top (Measurable.tsum hm) (ne_top_of_le_ne_top h hbound)).mono fun _ hlt => hlt.ne


private theorem reverseSpineMeasure_count (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    (κ : Option ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (∃ n : ℕ, reverseSpineMeasure _d₀ _hd₀ T S marks fields κ A = (n : ℝ≥0∞)) ∨
      reverseSpineMeasure _d₀ _hd₀ T S marks fields κ A = ⊤ := by
  let F := fun u : ReverseSpineAtom =>
    (if reverseSpineExit _d₀ _hd₀ T S marks fields u ∧
          (∀ c, κ = some c → reverseSpineGood _d₀ _hd₀ T S marks fields c u) then
        Measure.dirac (reverseSpineOvershoot _d₀ _hd₀ T S marks fields u)
      else 0) A
  have hF (u : ReverseSpineAtom) : F u = 0 ∨ F u = 1 := by
    dsimp only [F]
    split_ifs with h
    · rw [Measure.dirac_apply' _ hA, Set.indicator_apply]
      split_ifs <;> simp
    · simp
  rw [reverseSpineMeasure, Measure.sum_apply _ hA]
  change (∃ n : ℕ, ∑' u, F u = (n : ℝ≥0∞)) ∨ (∑' u, F u) = ⊤
  by_cases ht : (∑' u, F u) = ⊤
  · exact Or.inr ht
  · let B : Set ReverseSpineAtom := {u | (1 : ℝ≥0∞) ≤ F u}
    have hB : B.Finite := ENNReal.finite_const_le_of_tsum_ne_top ht one_ne_zero
    refine Or.inl ⟨hB.toFinset.card, ?_⟩
    rw [tsum_eq_sum (s := hB.toFinset)]
    · calc
        _ = ∑ _ ∈ hB.toFinset, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro u hu
          have hle : 1 ≤ F u := hB.mem_toFinset.mp hu
          rcases hF u with h | h
          · simp [h] at hle
          · exact h
        _ = _ := by simp
    · intro u hu
      rcases hF u with h | h
      · exact h
      · exact (hu (hB.mem_toFinset.mpr (by simp [B, h]))).elim

private theorem reverseSpineMeasure_Iic_zero (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (hT : 0 < T) (S : ℕ
  →
  ℝ)
    (marks : ℕ → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField)
    (κ : Option ℝ) : reverseSpineMeasure _d₀ _hd₀ T S marks fields κ (Set.Iic 0) = 0 := by
  rw [reverseSpineMeasure, Measure.sum_apply _ measurableSet_Iic]
  apply ENNReal.tsum_eq_zero.mpr
  intro u
  split_ifs with h
  · have hp : 0 < reverseSpineOvershoot _d₀ _hd₀ T S marks fields u := by
      cases u with
      | none => exact hT
      | some a =>
        obtain ⟨kj, u⟩ := a
        exact sub_pos.mpr h.1.2.2.2
    rw [Measure.dirac_apply' _ measurableSet_Iic]
    have hnot : reverseSpineOvershoot _d₀ _hd₀ T S marks fields u ∉ Set.Iic 0 := not_le.mpr hp
    simp [Set.indicator_of_notMem hnot]
  · simp

private theorem goodSiblingPath_iff_thresholds (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {c : ℝ} (hc : 0 < c) (a :
  ℝ)
    (ω : ReproductionField) (u : Address) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) (1 + 2 * Real.log c / (sharedShiftCriticalTilt
      _d₀)) a
      ω u ↔
      ∀ k : Fin u.length,
        windowSiblingWeight _d₀ _hd₀ (ω (u.take k)) (u.get k) *
          Real.exp (sharedShiftCriticalTilt _d₀ * (position a ω (u.take k) - 1) / 2) ≤ c := by
  have hρ : 0 < sharedShiftCriticalTilt _d₀ := (criticalDaryLaw_isCriticalLaw _d₀
    _hd₀).params.rho_pos
  apply forall_congr'
  intro k
  let y := position a ω (u.take k)
  have heq : sharedShiftCriticalTilt _d₀ * (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - y)
    /
    2
    =
      Real.log c + -(sharedShiftCriticalTilt _d₀ * (y - 1) / 2) := by field_simp; ring
  change windowSiblingWeight _d₀ _hd₀ (ω (u.take k)) (u.get k) ≤
    Real.exp (sharedShiftCriticalTilt _d₀ * (1 + 2 * Real.log c / (sharedShiftCriticalTilt _d₀) - y)
      /
      2) ↔ _
  rw [heq, Real.exp_add, Real.exp_log hc, Real.exp_neg, ← div_eq_mul_inv]
  exact le_div_iff₀ (Real.exp_pos _)


private theorem ae_eventually_absent_of_window_bounds (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (bad : ℕ → Ω → Prop)
    (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ r K : ℕ, μ {p | ∃ i, r ≤ i ∧ i < K ∧ bad i p} ≤ b r) :
    ∀ᵐ p ∂μ, ∃ r : ℕ, ∀ i ≥ r, ¬bad i p := by
  let E (r : ℕ) : Set Ω := {p | ∃ i, r ≤ i ∧ bad i p}
  let F (r K : ℕ) : Set Ω := {p | ∃ i, r ≤ i ∧ i < K ∧ bad i p}
  have hE (r : ℕ) : μ (E r) ≤ b r := by
    have hu : E r = ⋃ K, F r K := by
      ext p
      constructor
      · rintro ⟨i, hi, hp⟩
        exact Set.mem_iUnion.mpr ⟨i + 1, i, hi, Nat.lt_succ_self i, hp⟩
      · intro h
        obtain ⟨K, i, hi, _, hp⟩ := Set.mem_iUnion.mp h
        exact ⟨i, hi, hp⟩
    have hmono : Monotone (F r) :=
      fun _ _ h p ⟨i, hr, hi, hbad⟩ => ⟨i, hr, hi.trans_le h, hbad⟩
    rw [hu, hmono.measure_iUnion]
    exact iSup_le fun K => hbound r K
  have hz : μ (⋂ r, E r) = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto hb
    exact Eventually.of_forall fun r => (measure_mono (Set.iInter_subset E r)).trans (hE r)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with p hp
  have hex : ∃ r, p ∉ E r := by
    simpa only [Set.mem_iInter, not_forall] using hp
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, fun i hi h => hr ⟨i, hi, h⟩⟩

private theorem bddAbove_range_of_eventually_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {a : ℕ → ℝ} (B : ℝ)
    (h : ∃ r : ℕ, ∀ i ≥ r, a i ≤ B) : BddAbove (Set.range a) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨M, hM⟩ := ((Set.finite_Iio r).image a).bddAbove
  refine ⟨max M B, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i < r
  · exact (hM ⟨i, hi, rfl⟩).trans (le_max_left _ _)
  · exact (hr i (not_lt.mp hi)).trans (le_max_right _ _)


private theorem reverseSpineSiblingStart_sum_ne_top (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (T : ℝ) (S : ℕ → ℝ)
    (marks : ℕ → Reproduction × ℕ)
    (hB : BddAbove (Set.range fun k => reverseSpineThreshold _d₀ _hd₀ T S marks k (marks k).2))
    (hocc : (∑' k : ℕ, ENNReal.ofReal
      (Real.exp (-(sharedShiftCriticalTilt _d₀ / 2) * S (k + 1)))) ≠ ⊤) :
    (∑' kj : ℕ × ℕ, if reverseSpineSiblingActive _d₀ _hd₀ marks kj then
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ *
        (reverseSpineSiblingStart _d₀ _hd₀ T S marks kj - 1))) else 0) ≠ ⊤ := by
  obtain ⟨B, hB⟩ := hB
  let C := ENNReal.ofReal (max 0 B * Real.exp (sharedShiftCriticalTilt _d₀ * T / 2))
  let G : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (Real.exp (-(sharedShiftCriticalTilt _d₀ / 2) * S (k + 1)))
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hCG : (∑' k, C * G k) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top hC hocc
  apply ne_top_of_le_ne_top hCG
  rw [ENNReal.tsum_prod']
  apply ENNReal.tsum_le_tsum
  intro k
  let r := (marks k).1
  let j := (marks k).2
  let e : Fin r.1 ↪ ℕ := ⟨fun i => i.val + 1, by
    intro i i' hi
    apply Fin.ext
    change i.val + 1 = i'.val + 1 at hi
    omega⟩
  let I := Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ j)
  have he (i : Fin r.1) (hi : i ∈ I) : reverseSpineSiblingActive _d₀ _hd₀ marks (k, e i) := by
    have hi' := i.isLt
    have hne : i.val + 1 ≠ j := (Finset.mem_filter.mp hi).2
    change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r.1 ∧ i.val + 1 ≠ j
    exact ⟨by omega, by omega, hne⟩
  rw [tsum_eq_sum (s := I.map e)]
  · rw [Finset.sum_map]
    have hsum : (∑ i ∈ I, if reverseSpineSiblingActive _d₀ _hd₀ marks (k, e i) then
          ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ *
            (reverseSpineSiblingStart _d₀ _hd₀ T S marks (k, e i) - 1))) else 0) =
        ∑ i ∈ I, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt _d₀ *
          (reverseSpineSiblingStart _d₀ _hd₀ T S marks (k, e i) - 1))) := by
      exact Finset.sum_congr rfl fun i hi => ite_eq_left (he i hi)
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    dsimp only [C, G]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let a := Real.exp (sharedShiftCriticalTilt _d₀ * (T - S (k + 1)) / 2)
    have hbound : windowSiblingWeight _d₀ _hd₀ r j * a ≤ max 0 B :=
      (hB (Set.mem_range_self k)).trans (le_max_right _ _)
    calc
      _ ≤ ∑ i ∈ I, a * a * (1 + Real.exp (sharedShiftCriticalTilt _d₀ * active r i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hs : sharedShiftCriticalTilt _d₀ * (reverseSpineSiblingStart _d₀ _hd₀ T S marks (k, e
          i)
          - 1) =
            sharedShiftCriticalTilt _d₀ * (T - S (k + 1)) / 2 +
              sharedShiftCriticalTilt _d₀ * (T - S (k + 1)) / 2 +
                sharedShiftCriticalTilt _d₀ * active r i := by
          have he' : e i - 1 = i.val := by
            change i.val + 1 - 1 = i.val
            omega
          simp only [reverseSpineSiblingStart, he', active, r]
          ring
        rw [hs, Real.exp_add, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
      _ = a * (windowSiblingWeight _d₀ _hd₀ r j * a) := by
        unfold windowSiblingWeight
        rw [← Finset.mul_sum]
        ring
      _ ≤ a * max 0 B := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg _)
      _ = _ := by
        dsimp only [a]
        nth_rw 1 [mul_comm (Real.exp (sharedShiftCriticalTilt _d₀ * (T - S (k + 1)) / 2))]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  · intro l hl
    have hnot : ¬reverseSpineSiblingActive _d₀ _hd₀ marks (k, l) := by
      rintro ⟨hl₁, hl₂, hl₃⟩
      have h₁ : 1 ≤ l := hl₁
      have h₂ : l ≤ r.1 := hl₂
      let i : Fin r.1 := ⟨l - 1, by omega⟩
      have hi : e i = l := by
        change l - 1 + 1 = l
        omega
      have hmem : i ∈ I := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change e i ≠ j
        rw [hi]; exact hl₃
      exact hl (Finset.mem_map.mpr ⟨i, hmem, hi⟩)
    exact ite_eq_right hnot

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
