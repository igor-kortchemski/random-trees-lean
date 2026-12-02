/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxCore
import all BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxCore
import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxTail
import BGW.BranchingRandomWalk.SubcriticalChaseEscapeAuxWeights
import BGW.Probability.ExponentialResidual

/-!
# Subcritical deterministic d-ary analytical chase--escape tails

The conditional independent gated progenies are averaged over the actual joint recovery law. The
boundary coefficient is explicit, and the root-only finite set recovers the fixed-start root
constant.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open SubcriticalChaseEscapeAux

private theorem randomStartWeight_eq (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) :
    randomStartWeight d hd lam hlam hsub R =
      subcriticalRootConstant d hd lam hlam hsub * lam /
        (2 * sharedShiftRhoPlus d lam + lam - 1) *
        (if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) -
          Real.exp (sharedShiftRhoMinus d lam * R) else 0) := by
  have hκ : 2 * sharedShiftRhoPlus d lam + lam - 1 =
      2 * sharedShiftRhoPlus d lam + lam - 1 := rfl
  rw [SubcriticalChaseEscapeAux.randomStartWeight_def]
  simp_rw [subcriticalDaryRenewalFunction, ite_mul, zero_mul]
  rw [SubcriticalChaseEscapeAux.integral_clock_renewal_exp
      (sharedShiftRhoPlus d lam) (2 * sharedShiftRhoPlus d lam + lam - 1)
      lam R hlam rfl]
  by_cases hR : 0 ≤ R
  · simp only [hR, ite_true]
    have hm : sharedShiftRhoMinus d lam = 1 - sharedShiftRhoPlus d lam - lam := by
      unfold sharedShiftRhoMinus sharedShiftRhoPlus
      ring
    rw [← hm]
    ring
  · simp [hR]

private theorem boundaryWeight_eq_integral (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (k : ℕ) :
    subcriticalDaryBoundaryStartWeight d hd lam hlam hsub k =
      ∫ R, randomStartWeight d hd lam hlam hsub R ∂gammaMeasure (k + 1) 1 := by
  rw [subcriticalDaryBoundaryStartWeight_def]
  simp_rw [SubcriticalChaseEscapeAux.randomStartWeight_def]

private theorem sharedShift_discriminant_nonneg_aux {d : ℝ≥0∞} (hd : 1 < d.toReal)
    {lam : ℝ} (hle : lam ≤ sharedShiftCriticalRate d) :
    0 ≤ lam ^ 2 - 2 * lam * (2 * d.toReal - 1) + 1 := by
  let a := d.toReal
  let s := Real.sqrt (a * (a - 1))
  have ha : 1 < a := hd
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a * (a - 1) := by
    dsimp [s]
    rw [Real.sq_sqrt]
    nlinarith
  have hle' : lam ≤ 2 * a - 1 - 2 * s := hle
  have hfirst : 0 ≤ (2 * a - 1 - 2 * s) - lam := sub_nonneg.mpr hle'
  have hsecond : 0 ≤ 2 * (2 * a - 1) - lam - (2 * a - 1 - 2 * s) := by
    nlinarith
  have hprod := mul_nonneg hfirst hsecond
  change 0 ≤ lam ^ 2 - 2 * lam * (2 * a - 1) + 1
  nlinarith [hs_sq, hprod]

/-- The explicit Gamma boundary weight at depth `k + 1` from the proof of `thm:tail2`(ii)
in [Kortchemski2013]. The first base is `ρ₋ + λ = 1 - ρ₊`; the second is `ρ₊ + λ`.
At `k = 0` this is the root constant divided by `d`, so the `d` depth-one children return the
root constant. -/
theorem subcriticalDaryBoundaryStartWeight_eq (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (k : ℕ) :
    subcriticalDaryBoundaryStartWeight d hd lam hlam hsub k =
      subcriticalRootConstant d hd lam hlam hsub * lam /
        Real.sqrt (lam ^ 2 - 2 * lam * (2 * (d : ℝ) - 1) + 1) *
        ((sharedShiftRhoMinus d lam + lam) ^ (-(k + 1) : ℤ) -
          (sharedShiftRhoPlus d lam + lam) ^ (-(k + 1) : ℤ)) := by
  have hdR : 1 < (d : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hρlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus hdR hlam hsub
  have hκ : 0 < 2 * sharedShiftRhoPlus d lam + lam - 1 := by
    have heq : 2 * sharedShiftRhoPlus d lam + lam - 1 =
        sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam := by
      unfold sharedShiftRhoMinus sharedShiftRhoPlus
      ring
    rw [heq]
    exact sub_pos.mpr hρlt
  have hsqrt : Real.sqrt (lam ^ 2 - 2 * lam * (2 * (d : ℝ) - 1) + 1) =
      2 * sharedShiftRhoPlus d lam + lam - 1 := by
    unfold sharedShiftRhoPlus
    simp only [ENNReal.toReal_natCast]
    ring
  have hm : sharedShiftRhoMinus d lam = 1 - sharedShiftRhoPlus d lam - lam := by
    unfold sharedShiftRhoMinus sharedShiftRhoPlus
    ring
  have hρ₁ : sharedShiftRhoPlus d lam < 1 :=
    sharedShiftRhoPlus_lt_one hdR hlam hsub.le
  have hρ₂ : sharedShiftRhoMinus d lam < 1 := hρlt.trans hρ₁
  simp_rw [boundaryWeight_eq_integral, randomStartWeight_eq]
  have hfun : (fun R : ℝ => subcriticalRootConstant d hd lam hlam hsub * lam /
      (2 * sharedShiftRhoPlus d lam + lam - 1) *
      (if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) -
        Real.exp (sharedShiftRhoMinus d lam * R) else 0)) =
      (fun R : ℝ => subcriticalRootConstant d hd lam hlam hsub * lam /
        (2 * sharedShiftRhoPlus d lam + lam - 1) *
        ((if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) else 0) -
          (if 0 ≤ R then Real.exp (sharedShiftRhoMinus d lam * R) else 0))) := by
    funext R
    by_cases hR : 0 ≤ R <;> simp [hR]
  rw [hfun, integral_const_mul,
    integral_sub (SubcriticalChaseEscapeAux.integrable_gamma_exp k hρ₁)
      (SubcriticalChaseEscapeAux.integrable_gamma_exp k hρ₂),
    SubcriticalChaseEscapeAux.integral_gamma_exp k hρ₁,
    SubcriticalChaseEscapeAux.integral_gamma_exp k hρ₂, hsqrt]
  rw [show 1 - sharedShiftRhoPlus d lam = sharedShiftRhoMinus d lam + lam by rw [hm]; ring,
    show 1 - sharedShiftRhoMinus d lam = sharedShiftRhoPlus d lam + lam by rw [hm]; ring]

private theorem boundary_length_pos {d : ℕ} {A : Finset Address} {u : Address}
    (hu : u ∈ criticalDaryBoundary d A) : 0 < u.length := by
  have hb := (Finset.mem_sdiff.mp hu).1
  rcases Finset.mem_biUnion.mp hb with ⟨v, _, hv⟩
  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
  simp only [List.length_append, List.length_singleton]
  omega

private theorem measurable_recoveryVector (d : ℕ) (A : Finset Address) :
    Measurable (fun (c : Address → ℝ) (u : ↥(criticalDaryBoundary d A)) =>
      chaseEscapeBoundaryRecoveryTime u.1 c) :=
  Measurable.of_eval fun u => measurable_chaseEscapeBoundaryRecoveryTime u.1

private theorem recoveryLaw_eval (d : ℕ) (A : Finset Address)
    (u : ↥(criticalDaryBoundary d A)) :
    (subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u) =
      gammaMeasure (u.1.length : ℝ) 1 := by
  unfold subcriticalDaryRecoveryVectorLaw
  rw [Measure.map_map (measurable_pi_apply u) (measurable_recoveryVector d A)]
  exact chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime (boundary_length_pos u.2)

private theorem recoveryLaw_support (d : ℕ) (A : Finset Address) :
    ∀ᵐ R ∂subcriticalDaryRecoveryVectorLaw d A, ∀ i, 0 ≤ R i := by
  unfold subcriticalDaryRecoveryVectorLaw
  have hset : MeasurableSet {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} := by
    rw [show {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} =
      ⋂ i, {R | 0 ≤ R i} by ext R; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (measurable_recoveryVector d A).aemeasurable hset).2
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hc : ∀ᵐ c ∂chaseEscapeRecoveryClockLaw, ∀ u, 0 ≤ c u := by
    apply ae_all_iff.mpr
    intro u
    apply (ae_map_iff (measurable_pi_apply u).aemeasurable measurableSet_Ici).1
    rw [chaseEscapeRecoveryClockLaw, Measure.infinitePi_map_eval]
    exact BGW.Probability.expMeasure_ae_nonneg zero_lt_one
  filter_upwards [hc] with c hc
  intro u
  exact Finset.sum_nonneg fun k _ => hc _

private theorem recoveryLaw_majorant (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (A : Finset Address) :
    Integrable (fun R => ∑ i, Real.exp (sharedShiftRhoPlus d lam * R i))
      (subcriticalDaryRecoveryVectorLaw d A) := by
  have hρ := sharedShiftRhoPlus_lt_one (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub.le
  apply integrable_finsetSum
  intro u _
  have hk : ((u.1.length : ℕ) : ℝ) = ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (boundary_length_pos u.2), Nat.cast_one]
    ring
  have hgamma : Integrable (fun R : ℝ => Real.exp (sharedShiftRhoPlus d lam * R))
      ((subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
    rw [recoveryLaw_eval d A u, hk]
    exact SubcriticalChaseEscapeAux.integrable_gamma_exp_full _ hρ
  exact hgamma.comp_measurable (measurable_pi_apply u)

private theorem measurable_randomStartWeight (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    Measurable (randomStartWeight d hd lam hlam hsub) := by
  rw [show randomStartWeight d hd lam hlam hsub = fun R =>
    subcriticalRootConstant d hd lam hlam hsub * lam /
      (2 * sharedShiftRhoPlus d lam + lam - 1) *
      (if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) -
        Real.exp (sharedShiftRhoMinus d lam * R) else 0) from
    funext (randomStartWeight_eq d hd lam hlam hsub)]
  apply Measurable.const_mul
  apply Measurable.ite measurableSet_Ici
  · exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  · exact measurable_const

/-- The deterministic d-ary subcritical connected-finite-set tail of `thm:tail2`(ii)
in [Kortchemski2013]. The initial set is rooted, d-ary and parent-closed. The limit is the sum
of the explicit Gamma weights at the external boundary depths. The explicit binder `_hA` fixes
the source domain (the connected initial sets of [Kortchemski2013]). No general d-ary
source-process identification is asserted. -/
@[nolint unusedArguments]
theorem tendsto_subcriticalDaryConnectedFiniteSetTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    (A : Finset Address) (_hA : IsCriticalDaryInitialSet d A) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub A n)
      atTop (𝓝 (∑ u : ↥(criticalDaryBoundary d A),
        subcriticalDaryBoundaryStartWeight d hd lam hlam hsub (u.1.length - 1))) := by
  let _ : IsProbabilityMeasure (subcriticalDaryRecoveryVectorLaw d A) := by
    unfold subcriticalDaryRecoveryVectorLaw
    infer_instance
  have hlim := SubcriticalChaseEscapeAux.tendsto_integralTail d hd lam hlam hsub
    (subcriticalDaryRecoveryVectorLaw d A) A.card (recoveryLaw_support d A)
    (recoveryLaw_majorant d hd lam hlam hsub A)
  have hρm := sharedShiftRhoMinus_pos (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus
    (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρ₁ := sharedShiftRhoPlus_lt_one (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub.le
  have hρ₂ : sharedShiftRhoMinus d lam < 1 := hρlt.trans hρ₁
  have hk (u : ↥(criticalDaryBoundary d A)) : ((u.1.length : ℕ) : ℝ) =
      ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (boundary_length_pos u.2), Nat.cast_one]
    ring
  have hweight (u : ↥(criticalDaryBoundary d A)) :
      Integrable (fun R => randomStartWeight d hd lam hlam hsub (R u))
        (subcriticalDaryRecoveryVectorLaw d A) := by
    have hgamma : Integrable (randomStartWeight d hd lam hlam hsub)
        ((subcriticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
      rw [recoveryLaw_eval d A u, hk u]
      rw [show randomStartWeight d hd lam hlam hsub = fun R =>
        subcriticalRootConstant d hd lam hlam hsub * lam /
          (2 * sharedShiftRhoPlus d lam + lam - 1) *
          (if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) -
            Real.exp (sharedShiftRhoMinus d lam * R) else 0) from
        funext (randomStartWeight_eq d hd lam hlam hsub)]
      rw [show (fun R : ℝ => _ ) = (fun R : ℝ =>
        subcriticalRootConstant d hd lam hlam hsub * lam /
          (2 * sharedShiftRhoPlus d lam + lam - 1) *
          ((if 0 ≤ R then Real.exp (sharedShiftRhoPlus d lam * R) else 0) -
            (if 0 ≤ R then Real.exp (sharedShiftRhoMinus d lam * R) else 0))) by
        funext R
        by_cases hR : 0 ≤ R <;> simp [hR]]
      exact ((SubcriticalChaseEscapeAux.integrable_gamma_exp _ hρ₁).sub
        (SubcriticalChaseEscapeAux.integrable_gamma_exp _ hρ₂)).const_mul _
    exact hgamma.comp_measurable (measurable_pi_apply u)
  have heval (u : ↥(criticalDaryBoundary d A)) :
      (∫ R, randomStartWeight d hd lam hlam hsub (R u)
        ∂subcriticalDaryRecoveryVectorLaw d A) =
        subcriticalDaryBoundaryStartWeight d hd lam hlam hsub (u.1.length - 1) := by
    rw [boundaryWeight_eq_integral, ← integral_map (measurable_pi_apply u).aemeasurable
      (measurable_randomStartWeight d hd lam hlam hsub).aestronglyMeasurable,
      recoveryLaw_eval d A u, hk u]
  change Tendsto _ atTop (𝓝 (∫ R, ∑ i, randomStartWeight d hd lam hlam hsub (R i)
    ∂subcriticalDaryRecoveryVectorLaw d A)) at hlim
  rw [integral_finsetSum Finset.univ (fun u _ => hweight u)] at hlim
  simp_rw [heval] at hlim
  exact hlim

/-- The root-only finite set recovers precisely N-B's zero-start root constant: the `d` depth-one
boundary terms sum to one after division by their common root-constant factor. -/
theorem tendsto_subcriticalDaryConnectedFiniteSetTail_root (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub {[]} n)
      atTop (𝓝 (subcriticalRootConstant d hd lam hlam hsub)) := by
  have hlim := tendsto_subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub {[]}
    (isCriticalDaryInitialSet_singleton_root d hd)
  have hb : criticalDaryBoundary d {[]} = (Finset.Icc 1 d).image (fun j => [j]) := by
    ext u
    constructor
    · intro hu
      have hu' := (Finset.mem_sdiff.mp hu).1
      rcases Finset.mem_biUnion.mp hu' with ⟨a, ha, hau⟩
      simp only [Finset.mem_singleton] at ha
      subst a
      simp only [List.nil_append] at hau
      simpa using hau
    · intro hu
      apply Finset.mem_sdiff.mpr
      constructor
      · apply Finset.mem_biUnion.mpr
        refine ⟨[], Finset.mem_singleton_self _, ?_⟩
        simpa using hu
      · simp only [Finset.mem_singleton]
        intro h
        subst u
        simp at hu
  have hinj : Set.InjOn (fun j : ℕ => [j]) (Finset.Icc 1 d) := by
    intro i hi j hj hij
    simpa using hij
  rw [hb, Finset.sum_coe_sort ((Finset.Icc 1 d).image (fun j => [j]))
    (fun u : Address => subcriticalDaryBoundaryStartWeight d hd lam hlam hsub (u.length - 1)),
    Finset.sum_image hinj] at hlim
  simp only [List.length_singleton, Nat.sub_self] at hlim
  simp_rw [subcriticalDaryBoundaryStartWeight_eq] at hlim
  have hcard : ((Finset.Icc 1 d).card : ℝ) = (d : ℝ) := by
    norm_num [Nat.card_Icc]
  have hprod : (sharedShiftRhoPlus d lam + lam) * (sharedShiftRhoMinus d lam + lam) =
      lam * (d : ℝ) := by
    have hdR : 1 < (d : ℝ≥0∞).toReal := by
      simp only [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)
    have hs := Real.sq_sqrt (sharedShift_discriminant_nonneg_aux hdR hsub.le)
    unfold sharedShiftRhoPlus sharedShiftRhoMinus
    simp only [ENNReal.toReal_natCast] at hs ⊢
    nlinarith [hs]
  have hκ : Real.sqrt (lam ^ 2 - 2 * lam * (2 * (d : ℝ) - 1) + 1) =
      sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam := by
    unfold sharedShiftRhoPlus sharedShiftRhoMinus
    simp only [ENNReal.toReal_natCast]
    ring
  have hρm := sharedShiftRhoMinus_pos (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρlt := sharedShiftRhoMinus_lt_sharedShiftRhoPlus
    (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub
  have hρ₁ := sharedShiftRhoPlus_lt_one (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub.le
  have hρpos := sharedShiftRhoPlus_pos (d := (d : ℝ≥0∞))
    (by simp only [ENNReal.toReal_natCast]; exact_mod_cast (show 1 < d by omega)) hlam hsub.le
  have ha : sharedShiftRhoPlus d lam + lam ≠ 0 := by positivity
  have hb0 : sharedShiftRhoMinus d lam + lam ≠ 0 := by positivity
  have hκ0 : sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hdiff : (sharedShiftRhoMinus d lam + lam) ^ (-1 : ℤ) -
      (sharedShiftRhoPlus d lam + lam) ^ (-1 : ℤ) =
      ((sharedShiftRhoPlus d lam + lam) - (sharedShiftRhoMinus d lam + lam)) /
        ((sharedShiftRhoPlus d lam + lam) * (sharedShiftRhoMinus d lam + lam)) := by
    simp only [zpow_neg_one]
    field_simp [ha, hb0]
  have hcoef : (d : ℝ) * (subcriticalRootConstant d hd lam hlam hsub * lam /
      (sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam) *
      ((sharedShiftRhoMinus d lam + lam) ^ (-1 : ℤ) -
        (sharedShiftRhoPlus d lam + lam) ^ (-1 : ℤ))) =
      subcriticalRootConstant d hd lam hlam hsub := by
    rw [hdiff, hprod]
    have hκeq : sharedShiftRhoPlus d lam - sharedShiftRhoMinus d lam =
        (sharedShiftRhoPlus d lam + lam) - (sharedShiftRhoMinus d lam + lam) := by ring
    rw [hκeq]
    field_simp [hκ0, hd0, hlam.ne']
  convert hlim using 1
  rw [Finset.sum_const, nsmul_eq_mul, hcard, hκ]
  simpa using congrArg (fun x : ℝ => 𝓝 x) hcoef.symm

end BGW.BranchingRandomWalk
