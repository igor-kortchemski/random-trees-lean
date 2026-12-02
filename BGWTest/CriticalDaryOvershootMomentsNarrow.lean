/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryOvershootMoments

/-!
# Narrow consumer for critical `d`-ary overshoot moments

The private boundary calculations are recreated from public APIs. Every public declaration is
then exercised at `d = 3`, including a nonzero fixed start and the three biased-law interfaces.
The realized witness clause uses the existing construction directly.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open scoped BGW.BranchingRandomWalk

/- Narrow test fixtures and checks; none belongs to the maintained public API. -/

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



/-- On the empty field with `x ≤ L`, the d-ary fieldwise exponential moment vanishes. -/
private theorem acceptanceEmptyField_criticalDaryExponentialMoment
    (d : ℕ) {ε L x : ℝ} (hxL : x ≤ L) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε L x
      acceptanceEmptyReproductionField = 0 := by
  rw [criticalDaryHighBarrierFieldwiseExponentialMoment_eq_zero_iff d]
  intro hhit
  have hmeasure := acceptanceEmptyField_overshootMeasure (L := L) (x := x) hxL
  have hcount := congrArg (fun μ : Measure ℝ => μ Set.univ) hmeasure
  simp only [Measure.coe_zero, Pi.zero_apply] at hcount
  apply hhit
  rw [← hcount]
  classical
  simp [highBarrierOvershootMeasure, absorbedAtLevel, Measure.sum_apply,
    Measure.finsetSum_apply]



private theorem narrowExpMeasure_Ioi {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Set.Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have hprob := isProbabilityMeasure_expMeasure hr
  have hsub : 0 ≤ 1 - Real.exp (-(r * x)) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_one_iff.mpr
    nlinarith
  rw [← Set.compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left hx,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hsub]
  congr 1
  ring

private theorem acceptance_root_displacement_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < sharedShiftCriticalDaryLaw d hd {r : Reproduction | 1 < r.2 0} := by
  let lam := sharedShiftCriticalRate d
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega))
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
      (((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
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
      narrowExpMeasure_Ioi hlam (le_refl 0),
      narrowExpMeasure_Ioi hlam zero_le_one,
      mul_zero, mul_one, neg_zero, Real.exp_zero,
      ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le]
  have hinterval : 0 < 1 - Real.exp (-lam) := by
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hlam]))
  have hB : 0 < (((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure lam)) B := by
    rw [show B = ((Set.univ : Set ℕ) ×ˢ Set.Ioi 2) ×ˢ {y | y 0 ∈ S} by rfl,
      Measure.prod_prod, Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ d) _, Pi.one_apply, one_mul,
      narrowExpMeasure_Ioi zero_lt_one (by norm_num), hclock]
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
  have hsource : 0 < (((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure lam)) (M ⁻¹' A) :=
    hB.trans_le (measure_mono hsub)
  have hbase : 0 < Measure.map M
      (((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
        (Measure.infinitePi fun _ : ℕ => expMeasure lam)) A := by
    rwa [Measure.map_apply hM hA]
  have hpre : (fun p : (ℕ × ℝ) × (ℕ → ℝ) =>
      (p.1.1, fun i => p.1.2 - p.2 i)) ⁻¹' {r : Reproduction | 1 < r.2 0} = M ⁻¹' A := by
    ext p
    simp [M, A]
  unfold sharedShiftCriticalDaryLaw sharedShiftLaw
  have hset : MeasurableSet {r : Reproduction | 1 < r.2 0} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)
  rw [Measure.map_apply (by fun_prop) hset, hpre]
  exact hsource


/-- The annealed critical `d`-ary moment at `L = 1`, `x = 0` is positive, not zero. -/
private theorem acceptanceCriticalDaryMoment_zero_one_zero_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < criticalDaryHighBarrierExponentialMoment d hd 0 1 0 := by
  let A : Set ReproductionField :=
    {ω | (ω []).1 = d ∧ 1 < position 0 ω [1]}
  have hcount : ∀ᵐ r ∂sharedShiftCriticalDaryLaw d hd, r.1 = d := by
    have hm : ∀ᵐ n ∂(sharedShiftCriticalDaryLaw d hd).map Prod.fst, n = d := by
      rw [(criticalDaryLaw_isCriticalLaw d hd).count]
      exact (ae_dirac_iff (measurableSet_singleton d)).mpr rfl
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton d)).mp hm
  have hroot : 0 < sharedShiftCriticalDaryLaw d hd
      ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = d}) := by
    have hnull : sharedShiftCriticalDaryLaw d hd {r : Reproduction | r.1 = d}ᶜ = 0 := by
      rw [show {r : Reproduction | r.1 = d}ᶜ = {r | ¬r.1 = d} by rfl]
      exact ae_iff.mp hcount
    rw [measure_inter_conull hnull]
    exact acceptance_root_displacement_pos d hd
  have hA : MeasurableSet A :=
    ((measurableSet_singleton d).preimage (measurable_fst.comp (measurable_pi_apply []))).inter
      (measurableSet_lt measurable_const (measurable_position 0 [1]))
  have hApre : A = (fun ω : ReproductionField => ω []) ⁻¹'
      ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = d}) := by
    ext ω
    simp [A, position, and_comm]
  have hrootA : MeasurableSet ({r : Reproduction | 1 < r.2 0} ∩ {r | r.1 = d}) :=
    (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)).inter
      ((measurableSet_singleton d).preimage measurable_fst)
  have hposA : 0 < fieldLaw (sharedShiftCriticalDaryLaw d hd) A := by
    rw [hApre, ← Measure.map_apply (measurable_pi_apply []) hrootA, fieldLaw_map_root]
    exact hroot
  have hhit : ∀ ω ∈ A, ω ∈ highBarrierHitEvent 1 0 := by
    classical
    intro ω hω
    change (ω []).1 = d ∧ 1 < position 0 ω [1] at hω
    obtain ⟨hcountRoot, hfinal⟩ := hω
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
        simp [degree_tree, hcountRoot]
        omega
      · intro k hk
        have hk' : k < 1 := by simpa using hk
        have hk0 : k = 0 := by omega
        subst k
        simp
    rw [Finset.card_eq_zero.mp hcard] at hmem
    simp at hmem
  have hposHit : 0 < fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent 1 0) :=
    hposA.trans_le (measure_mono hhit)
  have hsupport : Function.support (criticalDaryHighBarrierFieldwiseExponentialMoment d 0 1 0) =
      highBarrierHitEvent 1 0 := by
    ext ω
    simp [Function.support, criticalDaryHighBarrierFieldwiseExponentialMoment_eq_zero_iff]
  rw [criticalDaryHighBarrierExponentialMoment_eq_lintegral,
    lintegral_pos_iff_support
      (measurable_criticalDaryHighBarrierFieldwiseExponentialMoment d 0 1 0), hsupport]
  exact hposHit



/-- At `L = 0`, `x = 1`, the root-only fieldwise moment evaluates at the root overshoot. -/
private theorem acceptanceRoot_fieldwiseDaryExponentialMoment
    (d : ℕ) (ε : ℝ) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment d ε 0 1 ω =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d)) := by
  simpa using criticalDaryHighBarrierFieldwiseExponentialMoment_of_root_absorbed d
    (ε := ε) (L := 0) (x := 1) zero_lt_one ω


/-- At `L = 0`, `x = 1`, the root-only annealed moment has the same exact value. -/
private theorem acceptanceRoot_criticalDaryExponentialMoment
    (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) :
    criticalDaryHighBarrierExponentialMoment d hd ε 0 1 =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt d)) := by
  simpa using criticalDaryHighBarrierExponentialMoment_of_root_absorbed d hd
    (ε := ε) (L := 0) (x := 1) zero_lt_one


/-- The root fixture at `ε = 0` checks the first exponential weight. -/
private theorem acceptanceRoot_firstDaryExponentialMoment (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierExponentialMoment d hd 0 0 1 =
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d)) := by
  simpa using acceptanceRoot_criticalDaryExponentialMoment d hd 0


/-- The root fixture at `ε = -1` checks total mass one. -/
private theorem acceptanceRoot_daryTotalMass (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierExponentialMoment d hd (-1) 0 1 = 1 := by
  simpa using acceptanceRoot_criticalDaryExponentialMoment d hd (-1)


/-! ## Public consumer checks at `d = 3` -/

open scoped BGW.BranchingRandomWalk

example (ε L x : ℝ) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x ω =
      ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * z))
        ∂highBarrierOvershootMeasure L x ω :=
  criticalDaryHighBarrierFieldwiseExponentialMoment_eq_lintegral 3 ε L x ω

example (ε L x : ℝ) :
    criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L x =
      ∫⁻ ω, criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)) :=
  criticalDaryHighBarrierExponentialMoment_eq_lintegral 3 (by omega) ε L x

example (ε L x : ℝ) :
    Measurable (criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x) :=
  measurable_criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x

example (ε L x : ℝ) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x ω = 0 ↔
      ω ∉ highBarrierHitEvent L x :=
  criticalDaryHighBarrierFieldwiseExponentialMoment_eq_zero_iff 3 ε L x ω

example (ε L x : ℝ) :
    criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L x =
      ∫⁻ ω in highBarrierHitEvent L x,
        criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega)) :=
  criticalDaryHighBarrierExponentialMoment_eq_setLIntegral 3 (by omega) ε L x

example {ε L x : ℝ} (hLx : L < x) (ω : ReproductionField) :
    criticalDaryHighBarrierFieldwiseExponentialMoment 3 ε L x ω =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * (x - L))) :=
  criticalDaryHighBarrierFieldwiseExponentialMoment_of_root_absorbed 3 hLx ω

example {ε L x : ℝ} (hLx : L < x) :
    criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L x =
      ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * (x - L))) :=
  criticalDaryHighBarrierExponentialMoment_of_root_absorbed 3 (by omega) hLx

example : highBarrierOvershootMeasure 0 1 acceptanceEmptyReproductionField =
    Measure.dirac 1 := by
  simpa using highBarrierOvershootMeasure_of_root_absorbed (L := 0) (x := 1)
    zero_lt_one acceptanceEmptyReproductionField

example (d : ℕ) (hd : 2 ≤ d) : 0 < criticalDaryHighBarrierExponentialMoment d hd 0 1 0 :=
  acceptanceCriticalDaryMoment_zero_one_zero_pos d hd

example (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierExponentialMoment d hd (-1) 0 1 = 1 :=
  acceptanceRoot_daryTotalMass d hd

example : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L x : ℝ,
    0 ≤ x → x ≤ L → 1 ≤ sharedShiftCriticalTilt 3 * L →
    (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt 3 * L))) *
      criticalDaryHighBarrierExponentialMoment 3 (by omega) 0 L x ≤
        C * ENNReal.ofReal ((1 + x) * Real.exp (sharedShiftCriticalTilt 3 * x)) :=
  criticalDaryHighBarrierFirstExponentialMoment_le 3 (by omega)

example {x : ℝ} (hx : 0 ≤ x) : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ᶠ L : ℝ in atTop,
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt 3 * L))) *
        criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L x ≤ C :=
  eventually_criticalDaryHighBarrierExponentialMoment_le 3 (by omega) hx

example : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ L : ℝ,
    1 ≤ sharedShiftCriticalTilt 3 * L →
    (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt 3 * L))) *
      criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L 0 ≤ C :=
  criticalDaryHighBarrierHigherExponentialMoment_zero_le 3 (by omega)

example {x : ℝ} (hx : 0 ≤ x) : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ᶠ L : ℝ in atTop,
      (∫⁻ ω in highBarrierHitEvent L x,
        ∫⁻ z, ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * z))
          ∂highBarrierOvershootMeasure L x ω
        ∂fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))) /
          fieldLaw (sharedShiftCriticalDaryLaw 3 (by omega))
            (highBarrierHitEvent L x) ≤ C :=
  eventually_criticalDaryHighBarrierOvershootMoment_le 3 (by omega) hx

example (Q : Measure CriticalHighBarrierInverseSpineSample)
    (hprob : IsProbabilityMeasure
      (criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q))
    (hsupport : ∀ᵐ p ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q,
      p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1)
    (hlimit : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      Tendsto (fun L : ℝ => criticalDaryHighBarrierConditionalLaplace 3 (by omega) L 0 f)
        atTop (𝓝 (∫ p, Real.exp (-∫ y, f y ∂p.1.1)
          ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q))) :
    ∃ ε : ℝ, 0 < ε ∧
      (∫⁻ p, ∫⁻ z,
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * z))
        ∂p.1.1 ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q) < ⊤ :=
  criticalDaryHighBarrierInverseSpineBiasedLaw_exponentialMoment_finite
    3 (by omega) Q hprob hsupport hlimit

-- Nonzero fixed-start call required by test.
example : ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ᶠ L : ℝ in atTop,
      (ENNReal.ofReal (L * Real.exp (sharedShiftCriticalTilt 3 * L))) *
        criticalDaryHighBarrierExponentialMoment 3 (by omega) ε L 1 ≤ C :=
  eventually_criticalDaryHighBarrierExponentialMoment_le 3 (by omega) zero_le_one

example : ∃ Q : Measure CriticalHighBarrierInverseSpineSample,
    ∃ ε : ℝ, 0 < ε ∧
      (∫⁻ p, ∫⁻ z,
        ENNReal.ofReal (Real.exp ((1 + ε) * sharedShiftCriticalTilt 3 * z))
        ∂p.1.1 ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q) < ⊤ := by
  obtain ⟨Q, _, hprob, hsupportQ, _, _, _, _, _, hlimit, _, _⟩ :=
    exists_criticalDaryHighBarrierInverseSpineLaw 3 (by omega)
  have hsupport : ∀ᵐ p ∂criticalDaryHighBarrierInverseSpineBiasedLaw 3 (by omega) Q,
      p.1.1 (Set.Iic 0) = 0 ∧ IsLocallyFiniteMeasure p.1.1 := by
    unfold criticalDaryHighBarrierInverseSpineBiasedLaw
    filter_upwards [(withDensity_absolutelyContinuous Q _) hsupportQ.1] with p hp
    exact ⟨hp.1, hp.2.1⟩
  exact ⟨Q, criticalDaryHighBarrierInverseSpineBiasedLaw_exponentialMoment_finite
    3 (by omega) Q hprob hsupport (hlimit (x := 0) le_rfl)⟩

example (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  criticalDaryHighBarrierJointLaplace 3 (by omega) L x f

example (L x : ℝ) : ℝ := criticalDaryHighBarrierHittingProbability 3 (by omega) L x

example : ℝ := criticalDaryHighBarrierCR 3

example : ℝ := criticalDaryHighBarrierInverseMassNormalizer 3 (by omega)

example : ℝ := criticalDaryHighBarrierLaplace 3 (by omega) (0 : ℝ → ℝ)

end BGW.BranchingRandomWalk
