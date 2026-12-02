/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinaryOvershootMoments
import BGW.Probability.ExponentialRace

/-!
# Narrow consumer for critical binary overshoot moments

Checks the root and empty-field boundary calculations and calls all fixed-start and limiting
interfaces through an ordinary public import.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The explicitly empty reproduction field: every address has zero offspring. -/
private def acceptanceEmptyReproductionField : ReproductionField :=
  fun _ => (0, fun _ => 0)

private theorem acceptanceEmptyField_generations (n : ℕ) :
    generation (tree acceptanceEmptyReproductionField) (n + 1) = ∅ := by
  induction n with
  | zero => simp [generation, degree_tree, acceptanceEmptyReproductionField]
  | succ n ih =>
    simp [generation, degree_tree, acceptanceEmptyReproductionField]

/-- On the empty field with `x ≤ L`, there is no strict upper exit. -/
private theorem acceptanceEmptyField_overshootMeasure {L x : ℝ} (hxL : x ≤ L) :
    highBarrierOvershootMeasure L x acceptanceEmptyReproductionField = 0 := by
  classical
  rw [highBarrierOvershootMeasure, Measure.sum_eq_zero]
  intro n
  cases n with
  | zero =>
    apply Finset.sum_eq_zero
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have hu0 : u = [] := by simpa [generation] using hu'.1
    subst u
    have hfinal : L < x := by simpa using hu'.2.2
    exact (not_lt_of_ge hxL hfinal).elim
  | succ n => rw [acceptanceEmptyField_generations]; simp

/-- On the empty field with `x ≤ L`, only the fieldwise exponential moment vanishes. -/
private theorem acceptanceEmptyField_exponentialMoment {ε L x : ℝ} (hxL : x ≤ L) :
    highBarrierExponentialMoment ε L x acceptanceEmptyReproductionField = 0 := by
  rw [highBarrierExponentialMoment_eq_zero_iff]
  intro hhit
  have hmeasure := acceptanceEmptyField_overshootMeasure (L := L) (x := x) hxL
  have hcount := congrArg (fun μ : Measure ℝ => μ Set.univ) hmeasure
  simp only [Measure.coe_zero, Pi.zero_apply] at hcount
  apply hhit
  rw [← hcount]
  classical
  simp [highBarrierOvershootMeasure, absorbedAtLevel, Measure.sum_apply,
    Measure.finsetSum_apply]

private theorem acceptance_root_displacement_pos :
    0 < sharedShiftCriticalBinaryLaw {r : Reproduction | 1 < r.2 0} := by
  let lam := sharedShiftCriticalRate 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let M : ((ℕ × ℝ) × (ℕ → ℝ)) → ℝ × (ℕ → ℝ) := fun p => (p.1.2, p.2)
  let A : Set (ℝ × (ℕ → ℝ)) := {p | 1 < p.1 - p.2 0}
  let S : Set ℝ := Set.Ioo 0 1
  let B : Set ((ℕ × ℝ) × (ℕ → ℝ)) :=
    ((Set.univ : Set ℕ).prod (Set.Ioi 2)).prod {y | y 0 ∈ S}
  have hM : Measurable M := by fun_prop
  have hA : MeasurableSet A := by
    exact measurableSet_lt measurable_const
      (measurable_fst.sub ((measurable_pi_apply 0).comp measurable_snd))
  have hS : MeasurableSet S := measurableSet_Ioo
  have hmap : Measure.map M
      (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure lam)) =
      (expMeasure (1 : ℝ)).prod (Measure.infinitePi fun _ : ℕ => expMeasure lam) := by
    change Measure.map (Prod.map Prod.snd id) _ = _
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.map_id]
  have hclock : (Measure.infinitePi fun _ : ℕ => expMeasure lam) {y | y 0 ∈ S} =
      ENNReal.ofReal (1 - Real.exp (-lam)) := by
    let _ : NullSingletonClass (expMeasure lam) := by
      rw [expMeasure, gammaMeasure]
      infer_instance
    rw [show {y : ℕ → ℝ | y 0 ∈ S} = (fun y : ℕ → ℝ => y 0) ⁻¹' S by rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hS, Measure.infinitePi_map_eval,
      show S = Set.Ioi (0 : ℝ) \ Set.Ici 1 by simp [S, Set.Ioi_sdiff_Ici],
      measure_sdiff (μ := expMeasure lam) (s₁ := Set.Ioi (0 : ℝ)) (s₂ := Set.Ici 1)
        (fun _ hx => zero_lt_one.trans_le hx) measurableSet_Ici.nullMeasurableSet
        (measure_ne_top _ _), ← measure_congr (μ := expMeasure lam) Ioi_ae_eq_Ici,
      BGW.Probability.expMeasure_Ioi_of_nonneg hlam (le_refl 0),
      BGW.Probability.expMeasure_Ioi_of_nonneg hlam zero_le_one,
      mul_zero, mul_one, neg_zero, Real.exp_zero,
      ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  have hinterval : 0 < 1 - Real.exp (-lam) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hlam]))
  have hB : 0 < (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure lam)) B := by
    rw [show B = ((Set.univ : Set ℕ) ×ˢ Set.Ioi 2) ×ˢ {y | y 0 ∈ S} by rfl,
      Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ (2 : ℕ)) _, Pi.one_apply, one_mul,
      BGW.Probability.expMeasure_Ioi_of_nonneg zero_lt_one (by norm_num), hclock]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr hinterval).ne'
  have hsub : B ⊆ M ⁻¹' A := by
    rintro ⟨⟨n, E⟩, y⟩ ⟨⟨hn, hE⟩, hy⟩
    change E - y 0 ∈ Set.Ioi (1 : ℝ)
    have hylo : 0 < y 0 := hy.1
    have hyhi : y 0 < 1 := hy.2
    change 2 < E at hE
    change 1 < E - y 0
    linarith
  have hsource : 0 < (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure lam)) (M ⁻¹' A) :=
    hB.trans_le (measure_mono hsub)
  have hbase : 0 < Measure.map M
      (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure lam)) A := by
    rwa [Measure.map_apply hM hA]
  have hpre : (fun p : (ℕ × ℝ) × (ℕ → ℝ) =>
      (p.1.1, fun i => p.1.2 - p.2 i)) ⁻¹' {r : Reproduction | 1 < r.2 0} = M ⁻¹' A := by
    ext p
    simp [M, A]
  unfold sharedShiftCriticalBinaryLaw sharedShiftLaw
  have hset : MeasurableSet {r : Reproduction | 1 < r.2 0} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)
  rw [Measure.map_apply (by fun_prop) hset, hpre]
  exact hsource

/-- The annealed binary moment at `L = 1`, `x = 0` is positive, not zero. -/
private theorem acceptanceBinaryMoment_zero_one_zero_pos :
    0 < criticalHighBarrierExponentialMoment 0 1 0 := by
  let A : Set ReproductionField :=
    {ω | (ω []).1 = 2 ∧ 1 < position 0 ω [1]}
  have hcount : ∀ᵐ r ∂sharedShiftCriticalBinaryLaw, r.1 = 2 := by
    have hm : ∀ᵐ n ∂sharedShiftCriticalBinaryLaw.map Prod.fst, n = 2 := by
      rw [sharedShiftCriticalBinaryLaw_map_fst]
      exact (ae_dirac_iff (measurableSet_singleton 2)).mpr rfl
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton 2)).mp hm
  have hroot : 0 < sharedShiftCriticalBinaryLaw
      ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = 2}) := by
    have hnull : sharedShiftCriticalBinaryLaw {r : Reproduction | r.1 = 2}ᶜ = 0 := by
      rw [show {r : Reproduction | r.1 = 2}ᶜ = {r | ¬r.1 = 2} by rfl]
      exact ae_iff.mp hcount
    rw [measure_inter_conull hnull]
    exact acceptance_root_displacement_pos
  have hA : MeasurableSet A :=
    ((measurableSet_singleton 2).preimage (measurable_fst.comp (measurable_pi_apply []))).inter
      (measurableSet_lt measurable_const (measurable_position 0 [1]))
  have hApre : A = (fun ω : ReproductionField => ω []) ⁻¹'
      ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = 2}) := by
    ext ω
    simp [A, position, and_comm]
  have hrootA : MeasurableSet ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = 2}) :=
    (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
      ((measurableSet_singleton 2).preimage measurable_fst)
  have hposA : 0 < fieldLaw sharedShiftCriticalBinaryLaw A := by
    rw [hApre, ← Measure.map_apply (measurable_pi_apply []) hrootA, fieldLaw_map_root]
    exact hroot
  have hhit : ∀ ω ∈ A, ω ∈ highBarrierHitEvent 1 0 := by
    classical
    intro ω hω
    change (ω []).1 = 2 ∧ 1 < position 0 ω [1] at hω
    obtain ⟨hbin, hfinal⟩ := hω
    change absorbedAtLevel 1 0 ω ≠ 0
    intro hzero
    have hgen := (ENNReal.tsum_eq_zero.mp hzero) 1
    have hcard : ((generation (tree ω) 1).filter (fun u =>
        (∀ k < u.length, position 0 ω (u.take k) ∈ Set.Icc 0 1) ∧
          1 < position 0 ω u)).card = 0 := by exact_mod_cast hgen
    have hmem : [1] ∈ (generation (tree ω) 1).filter (fun u =>
        (∀ k < u.length, position 0 ω (u.take k) ∈ Set.Icc 0 1) ∧
          1 < position 0 ω u) := by
      apply Finset.mem_filter.mpr
      refine ⟨?_, ?_, hfinal⟩
      · rw [mem_generation]
        simp [degree_tree, hbin]
      · intro k hk
        have hk' : k < 1 := by simpa using hk
        have hk0 : k = 0 := by omega
        subst k
        simp
    rw [Finset.card_eq_zero.mp hcard] at hmem
    simp at hmem
  have hposHit : 0 < fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent 1 0) :=
    hposA.trans_le (measure_mono hhit)
  have hsupport : Function.support (highBarrierExponentialMoment 0 1 0) =
      highBarrierHitEvent 1 0 := by
    ext ω
    simp [Function.support, highBarrierExponentialMoment_eq_zero_iff]
  rw [criticalHighBarrierExponentialMoment,
    lintegral_pos_iff_support (measurable_highBarrierExponentialMoment 0 1 0), hsupport]
  exact hposHit

/-- At `L = 0`, `x = 1`, the root-only fieldwise moment evaluates at the root overshoot. -/
private theorem acceptanceRoot_fieldwiseExponentialMoment (ε : ℝ) (ω : ReproductionField) :
    highBarrierExponentialMoment ε 0 1 ω =
      ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt)) := by
  simpa using highBarrierExponentialMoment_of_root_absorbed (ε := ε)
    (L := 0) (x := 1) zero_lt_one ω

/-- At `L = 0`, `x = 1`, the root-only annealed moment has the same exact value. -/
private theorem acceptanceRoot_criticalExponentialMoment (ε : ℝ) :
    criticalHighBarrierExponentialMoment ε 0 1 =
      ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt)) := by
  simpa using criticalHighBarrierExponentialMoment_of_root_absorbed (ε := ε)
    (L := 0) (x := 1) zero_lt_one

/-- The root fixture at `ε = 0` checks the first exponential weight. -/
private theorem acceptanceRoot_firstExponentialMoment :
    criticalHighBarrierExponentialMoment 0 0 1 =
      ENNReal.ofReal (Real.exp criticalBinaryTilt) := by
  simpa using acceptanceRoot_criticalExponentialMoment 0

/-- The root fixture at `ε = -1` checks total mass one. -/
private theorem acceptanceRoot_totalMass :
    criticalHighBarrierExponentialMoment (-1) 0 1 = 1 := by
  simpa using acceptanceRoot_criticalExponentialMoment (-1)

example : highBarrierOvershootMeasure 0 1 acceptanceEmptyReproductionField =
    Measure.dirac 1 := by
  simpa using highBarrierOvershootMeasure_of_root_absorbed (L := 0) (x := 1)
    zero_lt_one acceptanceEmptyReproductionField

example (ε L x : ℝ) (ω : ReproductionField) :
    highBarrierExponentialMoment ε L x ω =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * criticalBinaryTilt * z))
        ∂highBarrierOvershootMeasure L x ω := by
  exact highBarrierExponentialMoment_eq_lintegral ε L x ω

example (ε L x : ℝ) :
    criticalHighBarrierExponentialMoment ε L x =
      ∫⁻ ω, highBarrierExponentialMoment ε L x ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact criticalHighBarrierExponentialMoment_eq_lintegral ε L x

example (ε L x : ℝ) :
    criticalHighBarrierExponentialMoment ε L x =
      ∫⁻ ω in highBarrierHitEvent L x, highBarrierExponentialMoment ε L x ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  exact criticalHighBarrierExponentialMoment_eq_setLIntegral ε L x

example : criticalHighBarrierStartWeight 0 = 1 := by
  exact criticalHighBarrierStartWeight_zero

example : criticalHighBarrierStartWeight 1 =
    (1 + (1 + sharedShiftCriticalRate 2) / 2) *
      Real.exp (sharedShiftCriticalTilt 2) := by
  simpa using criticalHighBarrierStartWeight_eq (x := 1) zero_le_one

example (L x : ℝ) :
    criticalHighBarrierJointLaplace L x (0 : ℝ → ℝ) =
      criticalHighBarrierHittingProbability L x := by
  exact criticalHighBarrierJointLaplace_zero L x

example {x : ℝ} (hx : 0 ≤ x) : criticalHighBarrierStartWeight x =
    (1 + (1 + sharedShiftCriticalRate 2) * x / 2) * Real.exp (criticalBinaryTilt * x) := by
  exact criticalHighBarrierStartWeight_eq hx

example : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
    1 ≤ criticalBinaryTilt * L →
    (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
      criticalHighBarrierExponentialMoment 0 L L ≤
        C * ENNReal.ofReal ((1 + L) * Real.exp (criticalBinaryTilt * L)) := by
  obtain ⟨C, hC, hbound⟩ := criticalHighBarrierFirstExponentialMoment_le
  refine ⟨C, hC, fun L hLρ => hbound L L (by
    by_contra! hL
    exact (not_le_of_gt
      (mul_neg_of_pos_of_neg criticalBinaryTilt_pos hL)) (zero_le_one.trans hLρ)) le_rfl hLρ⟩

example : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
    1 ≤ criticalBinaryTilt * L →
    (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
      criticalHighBarrierExponentialMoment ε L 0 ≤ C := by
  exact criticalHighBarrierHigherExponentialMoment_zero_le

example {x : ℝ} (hx : 0 ≤ x) : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ᶠ L : ℝ in atTop,
      (ENNReal.ofReal (L * Real.exp (criticalBinaryTilt * L))) *
        criticalHighBarrierExponentialMoment ε L x ≤ C := by
  exact eventually_criticalHighBarrierExponentialMoment_le hx

example {x : ℝ} (hx : 0 ≤ x) : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ᶠ L : ℝ in atTop,
      (∫⁻ ω in highBarrierHitEvent L x,
        ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 2 * z))
          ∂highBarrierOvershootMeasure L x ω
        ∂fieldLaw sharedShiftCriticalBinaryLaw) /
          fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent L x) ≤ C := by
  exact eventually_criticalHighBarrierOvershootMoment_le hx

example : ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
    ∃ ε : ℝ, 0 < ε ∧
      (∫⁻ p, ∫⁻ z,
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 2 * z))
        ∂p.1.1 ∂criticalHighBarrierInverseSpineBiasedLaw Q) < ⊤ := by
  obtain ⟨Q, _, hprob, hsupportQ, _, _, _, _, _, hlimit, _, _⟩ :=
    exists_criticalHighBarrierInverseSpineLaw
  have hsupport : ∀ᵐ p ∂criticalHighBarrierInverseSpineBiasedLaw Q,
      p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 := by
    unfold criticalHighBarrierInverseSpineBiasedLaw
    filter_upwards [(withDensity_absolutelyContinuous Q _) hsupportQ.1] with p hp
    exact ⟨hp.1, hp.2.1⟩
  exact ⟨Q, criticalHighBarrierInverseSpineBiasedLaw_exponentialMoment_finite
    Q hprob hsupport (hlimit (x := 0) le_rfl)⟩

end BGW.BranchingRandomWalk
