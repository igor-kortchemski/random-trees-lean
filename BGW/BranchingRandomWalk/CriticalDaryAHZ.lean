/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscape
public import BGW.BranchingRandomWalk.DaryInitialSets
public import BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimates
import BGW.BranchingRandomWalk.CriticalDaryAHZAuxWeights
import BGW.BranchingRandomWalk.CriticalDaryAHZAuxTail

/-!
# Critical deterministic d-ary shared-litter AHZ tails

For a deterministic litter size at least two, the critical shared-litter branching random walk
has an explicit fixed-start weight. The associated analytical boundary model has independent
gated descendant progenies conditional on their recovery vector, and its explicit finite-set
weight is the source boundary sum [Kortchemski2013]. No general d-ary identification with a
chase--escape source process is asserted; binary equalities compare only with the binary
analytical model.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Source form of the fixed-start weight and its fixed-start tail -/

/-- The explicit weight equals the source expression [Kortchemski2013]: reciprocal
mean-minus-one, undershoot transform minus one, stopped renewal function, and exponential start
tilt. -/
theorem criticalDaryFixedStartWeight_eq_source (d : ℕ) (hd : 2 ≤ d) {x : ℝ}
    (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d)) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        (by
          have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
            norm_num [offspringMean]
            exact_mod_cast (show 1 < d by omega)
          have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
            simp [offspringMean]
          simpa only [sharedShiftCriticalDaryLaw, hmean] using
            exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm)
    criticalDaryFixedStartWeight d x =
      ((d : ℝ) - 1)⁻¹ *
        (((∫⁻ ξ, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d *
            firstNegativeUndershoot (walkPositions 0 ξ)))
            ∂Measure.infinitePi (fun _ : ℕ =>
              tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
                (sharedShiftCriticalTilt d)))).toReal - 1) *
        (stoppedRenewal (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
          (sharedShiftCriticalTilt d)) x).toReal *
        Real.exp (sharedShiftCriticalTilt d * x) := by
  have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
    simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega)
  have hlam : 0 < sharedShiftCriticalRate d := sharedShiftCriticalRate_pos (by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega))
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      (by
        simpa only [sharedShiftCriticalDaryLaw, hmean] using
          exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac d) hm)
  have hU := lintegral_exp_sharedShiftCriticalTilt_mul_firstNegativeUndershoot
    (Measure.dirac d) hm
  have hR := stoppedRenewal_sharedShiftCritical_eq (Measure.dirac d) hm hx
  simp only [hmean] at hU hR
  rw [criticalDaryFixedStartWeight, ite_eq_left hx]
  simp only [sharedShiftCriticalDaryLaw]
  rw [hU, hR]
  have hU_nonneg : 0 ≤ (1 + sharedShiftCriticalRate d) /
      (2 * sharedShiftCriticalRate d) := by positivity
  have hR_nonneg : 0 ≤ 1 + (1 + sharedShiftCriticalRate d) * x / 2 := by positivity
  rw [ENNReal.toReal_ofReal hU_nonneg, ENNReal.toReal_ofReal hR_nonneg]
  field_simp [hlam.ne']
  ring

/-- Theorem `thm:AHZ(i)` of [Kortchemski2013] for deterministic d-ary shared litters, at every
nonnegative fixed start. Its general AHZ background is [AidekonHuZindy2013]. -/
theorem ahzCriticalDaryFixedStartTail (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => (n * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n)
      atTop (𝓝 (criticalDaryFixedStartWeight d x)) := by
  have hc : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  -- The leaf threshold `m = 1 + (d - 1) n` tends to infinity with `n`.
  have hm : Tendsto (fun n : ℕ => 1 + (d - 1) * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 1 + (d - 1) * n from
      le_add_left (Nat.le_mul_of_pos_left n (by omega))) tendsto_id
  have hleaf := (ahzCriticalDaryFirstNegativeTail d hd hx).comp hm
  have hprod := (CriticalDaryAHZAux.tendsto_criticalDary_normalization_ratio d hd).mul hleaf
  rw [inv_mul_cancel_left₀ hc.ne'] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < (d - 1) * n := Nat.mul_pos (by omega) hn
  have hM : (1 : ℝ) < ((1 + (d - 1) * n : ℕ) : ℝ) := by
    have h1 : 1 < 1 + (d - 1) * n := Nat.lt_add_of_pos_right hpos
    exact_mod_cast h1
  have hb : ((1 + (d - 1) * n : ℕ) : ℝ) * Real.log ((1 + (d - 1) * n : ℕ) : ℝ) ^ 2 ≠ 0 :=
    (mul_pos (by linarith) (pow_pos (Real.log_pos hM) 2)).ne'
  have key : ∀ a b P : ℝ, b ≠ 0 → a / b * (b * P) = a * P := by
    intro a b P hb'
    rw [div_mul_eq_mul_div, div_eq_iff hb']
    ring
  change ((n : ℝ) * Real.log n ^ 2) /
      (((1 + (d - 1) * n : ℕ) : ℝ) * Real.log ((1 + (d - 1) * n : ℕ) : ℝ) ^ 2) *
      ((((1 + (d - 1) * n : ℕ) : ℝ) * Real.log ((1 + (d - 1) * n : ℕ) : ℝ) ^ 2) *
        criticalDaryFirstNegativeTailStart d hd x (1 + (d - 1) * n)) =
    ((n : ℝ) * Real.log n ^ 2) * criticalDaryProgenyTailStart d hd x n
  rw [criticalDaryFirstNegativeTailStart_eq d hd x n]
  exact key _ _ _ hb

/-! ## Connected finite sets and their analytical boundary tail -/

/-- The fixed-start weight averaged over an independent exponential infection clock, with the
strict gate `E < R`. Nonpositive recovery times contribute zero through the support and gate. The
raw integral is totalized for every `d`; its probabilistic interpretation requires `2 ≤ d`. -/
def criticalDaryRandomStartWeight (d : ℕ) (R : ℝ) : ℝ :=
  ∫ e in Set.Iio R, criticalDaryFixedStartWeight d (R - e)
    ∂expMeasure (sharedShiftCriticalRate d)

/-- The exponential clock average has the source's closed form [Kortchemski2013], including its
zero nonpositive case. Its linear leading coefficient is the root constant times the critical clock
rate. -/
theorem criticalDaryRandomStartWeight_eq (d : ℕ) (hd : 2 ≤ d) (R : ℝ) :
    criticalDaryRandomStartWeight d R =
      (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) *
        sharedShiftCriticalRate d * max R 0 *
        Real.exp (sharedShiftCriticalTilt d * R) := by
  have hlam : 0 < sharedShiftCriticalRate d := sharedShiftCriticalRate_pos (by
    norm_num [offspringMean]
    exact_mod_cast (show 1 < d by omega))
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hlam
  unfold criticalDaryRandomStartWeight
  simp_rw [criticalDaryFixedStartWeight]
  rw [CriticalDaryAHZAux.criticalDary_clock_integral d hd]
  by_cases hR : 0 ≤ R
  · simp [hR]
  · have hR' : R ≤ 0 := le_of_not_ge hR
    simp [hR, max_eq_right hR']


/-- The mean random-start weight at a Gamma recovery time of shape `k + 1` and rate one. The raw
integral is totalized for every `d`; its probabilistic interpretation requires `2 ≤ d`. -/
def criticalDaryBoundaryStartWeight (d : ℕ) (k : ℕ) : ℝ :=
  ∫ R, criticalDaryRandomStartWeight d R ∂gammaMeasure (k + 1) 1

/-- The explicit Gamma boundary weight at depth `k + 1` from the proof of
`thm:tail2(i)` [Kortchemski2013]. At `k = 0` it is the root constant divided by `d`; `d` depth-one
children give the root constant. -/
theorem criticalDaryBoundaryStartWeight_eq (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    criticalDaryBoundaryStartWeight d k =
      (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * (k + 1) /
        ((d : ℝ) * ((d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^ k) := by
  have hρ : sharedShiftCriticalTilt d < 1 :=
    CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd
  have hLam := CriticalDaryAHZAux.criticalDary_rate_eq d hd
  have heq (R : ℝ) : criticalDaryRandomStartWeight d R =
      ((1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d) *
        (max R 0 * Real.exp (sharedShiftCriticalTilt d * R)) := by
    rw [criticalDaryRandomStartWeight_eq d hd]
    ring
  simp_rw [criticalDaryBoundaryStartWeight, heq]
  rw [integral_const_mul]
  have hform : (fun R : ℝ => max R 0 * Real.exp (sharedShiftCriticalTilt d * R)) =
      (fun R : ℝ => if 0 ≤ R then R * Real.exp (sharedShiftCriticalTilt d * R) else 0) := by
    funext R
    by_cases hR : 0 ≤ R
    · simp [hR]
    · have hR' := le_of_not_ge hR
      simp [hR, hR']
  rw [hform, CriticalDaryAHZAux.criticalDary_gamma_integral k hρ, hLam]
  have hq : 1 - sharedShiftCriticalTilt d =
      (d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := by
    simp only [sharedShiftCriticalTilt, ENNReal.toReal_natCast]
    ring
  rw [hq]
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  have hq0 : (d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) ≠ 0 := by
    rw [← hq]
    linarith [CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd]
  field_simp [hd0, pow_ne_zero _ hq0]
  ring


/-- Conditional on recovery `R`, the product-law tail of `a` plus independent gated d-ary branch
progenies. Infection clocks and reproduction fields are independent across and within branches. For
an empty index, the value is `if n < a then 1 else 0`. -/
private def criticalDaryConditionalBoundaryProgenyTail (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} [Fintype ι] (R : ι → ℝ) (a n : ℕ) : ℝ :=
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by
      norm_num
      exact_mod_cast (show 1 < d by omega)))
  (Measure.pi (fun _ : ι =>
      (expMeasure (sharedShiftCriticalRate d)).prod
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)))
    {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
      ∑ i, if (z i).1 < R i then
        totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal

/-- The unconditional analytical boundary tail obtained by integrating against an arbitrary
joint recovery law; no independence is imposed on recovery coordinates. The probability certificate
fixes the intended domain and integrability interpretation of the bounded integral. -/
@[nolint unusedArguments]
private def criticalDaryBoundaryRecoveryProgenyTail (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} [Fintype ι] (ρ : Measure (ι → ℝ)) [_hρ : IsProbabilityMeasure ρ]
    (a n : ℕ) : ℝ :=
  ∫ R, criticalDaryConditionalBoundaryProgenyTail d hd R a n ∂ρ

/-- The joint law of recovery times at the external d-ary boundary. Coordinates are generally
dependent because boundary vertices share ancestral clocks. -/
private def criticalDaryRecoveryVectorLaw (d : ℕ) (A : Finset Address) :
    Measure (↥(criticalDaryBoundary d A) → ℝ) :=
  chaseEscapeRecoveryClockLaw.map (fun c u => chaseEscapeBoundaryRecoveryTime u.1 c)

/-- The analytical connected-finite-set tail: the initial cardinal plus independent gated
descendant progenies conditional on the actual recovery vector. It is totalized for every finite
`A` and is zero for `A = ∅`; its intended source domain is `2 ≤ d` together with
`IsCriticalDaryInitialSet d A`. It is not a general d-ary chase--escape process definition. -/
@[no_expose]
def criticalDaryConnectedFiniteSetTail (d : ℕ) (hd : 2 ≤ d)
    (A : Finset Address) (n : ℕ) : ℝ :=
  letI : IsProbabilityMeasure (criticalDaryRecoveryVectorLaw d A) := by
    unfold criticalDaryRecoveryVectorLaw
    infer_instance
  criticalDaryBoundaryRecoveryProgenyTail d hd
    (criticalDaryRecoveryVectorLaw d A) A.card n

/-! ### Implementation-local checks and recovery-vector facts -/

/-- Nonpositive recovery times leave only the deterministic offset: the exponential infection
clocks are almost surely nonnegative, so every strict gate fails. -/
private theorem criticalDaryConditionalBoundaryProgenyTail_of_nonpos (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} [Fintype ι] {R : ι → ℝ} (hR : ∀ i, R i ≤ 0) (a n : ℕ) :
    criticalDaryConditionalBoundaryProgenyTail d hd R a n = if n < a then 1 else 0 := by
  have : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (CriticalDaryAHZAux.criticalDary_rate_pos d hd)
  have hset : {z : ι → ℝ × ReproductionField | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
      ∑ i, if (z i).1 < R i then totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}
      =ᵐ[Measure.pi (fun _ : ι => (expMeasure (sharedShiftCriticalRate d)).prod
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)))]
      {z | (n : ℝ≥0∞) < (a : ℝ≥0∞)} := by
    filter_upwards [CriticalDaryAHZAux.ae_pi_clock_nonneg d hd (ι := ι)] with z hz
    have hs : (∑ i, if (z i).1 < R i then
        totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => ite_eq_right (not_lt.mpr ((hR i).trans (hz i)))
    change ((n : ℝ≥0∞) < (a : ℝ≥0∞) + _) = ((n : ℝ≥0∞) < (a : ℝ≥0∞))
    rw [hs, add_zero]
  have hcast : ((n : ℝ≥0∞) < (a : ℝ≥0∞)) ↔ n < a := Nat.cast_lt
  unfold criticalDaryConditionalBoundaryProgenyTail
  rw [measure_congr hset]
  by_cases h : n < a
  · rw [ite_eq_left h, show {z : ι → ℝ × ReproductionField | (n : ℝ≥0∞) < (a : ℝ≥0∞)} =
      Set.univ from Set.eq_univ_of_forall fun _ => hcast.mpr h]
    simp
  · rw [ite_eq_right h, show {z : ι → ℝ × ReproductionField | (n : ℝ≥0∞) < (a : ℝ≥0∞)} =
      ∅ from Set.subset_empty_iff.mp fun _ hz => (h (hcast.mp hz)).elim]
    simp

/-- With an empty boundary index, the conditional product is the deterministic offset tail
`if n < a then 1 else 0`. -/
private theorem criticalDaryConditionalBoundaryProgenyTail_of_isEmpty (d : ℕ) (hd : 2 ≤ d)
    {ι : Type*} [Fintype ι] [IsEmpty ι] (R : ι → ℝ) (a n : ℕ) :
    criticalDaryConditionalBoundaryProgenyTail d hd R a n = if n < a then 1 else 0 :=
  criticalDaryConditionalBoundaryProgenyTail_of_nonpos d hd (fun i => isEmptyElim i) a n

/-- Every external d-ary boundary address is nonempty. -/
private theorem criticalDaryBoundary_length_pos {d : ℕ} {A : Finset Address} {u : Address}
    (hu : u ∈ criticalDaryBoundary d A) : 0 < u.length := by
  have hb := (Finset.mem_sdiff.mp hu).1
  rcases Finset.mem_biUnion.mp hb with ⟨v, _, hv⟩
  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
  simp only [List.length_append, List.length_singleton]
  omega

/-- The map from the common recovery-clock field to the d-ary boundary recovery vector is
measurable. -/
private theorem measurable_criticalDaryRecoveryVector (d : ℕ) (A : Finset Address) :
    Measurable (fun (c : Address → ℝ) (u : ↥(criticalDaryBoundary d A)) =>
      chaseEscapeBoundaryRecoveryTime u.1 c) :=
  Measurable.of_eval fun u => measurable_chaseEscapeBoundaryRecoveryTime u.1

/-- Each coordinate of the d-ary boundary recovery vector is Gamma with shape its depth and
rate one. -/
private theorem criticalDaryRecoveryVectorLaw_eval (d : ℕ) (A : Finset Address)
    (u : ↥(criticalDaryBoundary d A)) :
    (criticalDaryRecoveryVectorLaw d A).map (fun R => R u) =
      gammaMeasure (u.1.length : ℝ) 1 := by
  unfold criticalDaryRecoveryVectorLaw
  rw [Measure.map_map (measurable_pi_apply u) (measurable_criticalDaryRecoveryVector d A)]
  exact chaseEscapeRecoveryClockLaw_map_boundaryRecoveryTime
    (criticalDaryBoundary_length_pos u.2)

/-- The d-ary boundary recovery coordinates are almost surely nonnegative. -/
private theorem criticalDaryRecoveryVectorLaw_support (d : ℕ) (A : Finset Address) :
    ∀ᵐ R ∂criticalDaryRecoveryVectorLaw d A, ∀ i, 0 ≤ R i := by
  unfold criticalDaryRecoveryVectorLaw
  have hset : MeasurableSet {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} := by
    rw [show {R : ↥(criticalDaryBoundary d A) → ℝ | ∀ i, 0 ≤ R i} =
      ⋂ i, {R | 0 ≤ R i} by ext R; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  apply (ae_map_iff (measurable_criticalDaryRecoveryVector d A).aemeasurable hset).2
  filter_upwards [CriticalDaryAHZAux.recoveryClockLaw_ae_nonneg] with c hc
  intro u
  show 0 ≤ chaseEscapeBoundaryRecoveryTime u.1 c
  exact Finset.sum_nonneg fun k _ => hc _

/-- The majorant `(x + 1) e^{ρ⋆ x}`, at the nonnegative parts of the recovery coordinates, is
integrable under the d-ary boundary recovery law because `ρ⋆ < 1`. -/
private theorem criticalDaryRecoveryVectorLaw_majorant (d : ℕ) (hd : 2 ≤ d)
    (A : Finset Address) :
    Integrable (fun R => ∑ i, (max (R i) 0 + 1) *
      Real.exp (sharedShiftCriticalTilt d * max (R i) 0))
      (criticalDaryRecoveryVectorLaw d A) := by
  have hρ := CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd
  apply integrable_finsetSum
  intro u _
  have hk : ((u.1.length : ℕ) : ℝ) = ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (criticalDaryBoundary_length_pos u.2), Nat.cast_one]
    ring
  have hgamma : Integrable (fun R : ℝ => (max R 0 + 1) *
      Real.exp (sharedShiftCriticalTilt d * max R 0))
      ((criticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
    rw [criticalDaryRecoveryVectorLaw_eval d A u, hk]
    exact CriticalDaryAHZAux.integrable_gamma_max_add_one_exp _ hρ
  exact hgamma.comp_measurable (measurable_pi_apply u)

/-- The explicit connected-set coefficient from [Kortchemski2013, `thm:tail2(i)`], summed over
the external d-ary boundary. The source's global factor occurs once and each term uses its full
boundary depth. It is totalized for every finite `A` and is zero for `A = ∅`; the source domain is
`2 ≤ d`, where the denominator is positive. -/
def criticalDaryBoundaryWeight (d : ℕ) (A : Finset Address) : ℝ :=
  (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) *
    ∑ u : ↥(criticalDaryBoundary d A),
      (u.1.length : ℝ) /
        ((d : ℝ) * ((d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^
          (u.1.length - 1))

/-- For every intended litter size, the root-only boundary weight is the fixed-start weight at
the origin. -/
theorem criticalDaryBoundaryWeight_root (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryBoundaryWeight d {[]} =
      1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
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
  rw [criticalDaryBoundaryWeight, hb,
    Finset.sum_coe_sort ((Finset.Icc 1 d).image (fun j => [j]))
      (fun u : Address => (u.length : ℝ) /
        ((d : ℝ) * ((d : ℝ) - Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) ^
          (u.length - 1))),
    Finset.sum_image hinj]
  simp only [List.length_singleton, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.Icc 1 d).card : ℝ) = (d : ℝ) := by
    norm_num [Nat.card_Icc]
  rw [hcard]
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  field_simp [hd0]

/-- For the binary root-only initial set, the two depth-one boundary contributions sum to
`1 + √2`. -/
theorem criticalDaryBoundaryWeight_two_root :
    criticalDaryBoundaryWeight 2 {[]} = 1 + Real.sqrt 2 := by
  have h := criticalDaryBoundaryWeight_root 2 (by omega)
  norm_num at h ⊢
  exact h

/-- The deterministic d-ary connected-finite-set critical tail. The parameter `_hA` fixes the
source domain; connectedness is not used by the analytical statement. No general d-ary
source-process identification is asserted. -/
theorem tendsto_criticalDaryConnectedFiniteSetTail (d : ℕ) (hd : 2 ≤ d)
    (A : Finset Address) (_hA : IsCriticalDaryInitialSet d A) :
    Tendsto (fun n : ℕ =>
        (n * Real.log n ^ 2) * criticalDaryConnectedFiniteSetTail d hd A n)
      atTop (𝓝 (criticalDaryBoundaryWeight d A)) := by
  have : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure (CriticalDaryAHZAux.criticalDary_rate_pos d hd)
  have : IsProbabilityMeasure (criticalDaryRecoveryVectorLaw d A) := by
    unfold criticalDaryRecoveryVectorLaw
    infer_instance
  have hρ := CriticalDaryAHZAux.criticalDary_tilt_lt_one d hd
  -- Dominated convergence over the recovery vector; its uniform constant comes from
  -- `critical_dary_progeny_tail_le`, one `C(d)` for all `x ≥ 0` and `n ≥ 2`.
  have hlim : Tendsto (fun n : ℕ =>
      (n * Real.log n ^ 2) * criticalDaryConnectedFiniteSetTail d hd A n) atTop
      (𝓝 (∫ R, ∑ i, criticalDaryRandomStartWeight d (R i)
        ∂criticalDaryRecoveryVectorLaw d A)) :=
    CriticalDaryAHZAux.tendsto_criticalDary_boundaryRecovery_mul d hd
      (fun _ hx => ahzCriticalDaryFixedStartTail d hd hx)
      (criticalDaryRecoveryVectorLaw d A) A.card
      (criticalDaryRecoveryVectorLaw_support d A)
      (criticalDaryRecoveryVectorLaw_majorant d hd A)
  have hlen (u : ↥(criticalDaryBoundary d A)) : 0 < u.1.length :=
    criticalDaryBoundary_length_pos u.2
  have hk (u : ↥(criticalDaryBoundary d A)) :
      ((u.1.length : ℕ) : ℝ) = ((u.1.length - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (hlen u), Nat.cast_one]
    ring
  have hW : criticalDaryRandomStartWeight d = fun R =>
      ((1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d) *
        (if 0 ≤ R then R * Real.exp (sharedShiftCriticalTilt d * R) else 0) := by
    funext R
    rw [criticalDaryRandomStartWeight_eq d hd R]
    by_cases hR : 0 ≤ R
    · rw [max_eq_left hR, ite_eq_left hR]
      ring
    · rw [max_eq_right (le_of_not_ge hR), ite_eq_right hR]
      ring
  have hW' : criticalDaryRandomStartWeight d = fun R =>
      (1 + Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))) * sharedShiftCriticalRate d * max R 0 *
        Real.exp (sharedShiftCriticalTilt d * R) :=
    funext (criticalDaryRandomStartWeight_eq d hd)
  have hmeasW : Measurable (criticalDaryRandomStartWeight d) := by
    rw [hW']
    exact ((continuous_const.mul (continuous_id.max continuous_const)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hweight (u : ↥(criticalDaryBoundary d A)) :
      Integrable (fun R => criticalDaryRandomStartWeight d (R u))
        (criticalDaryRecoveryVectorLaw d A) := by
    have hgamma : Integrable (criticalDaryRandomStartWeight d)
        ((criticalDaryRecoveryVectorLaw d A).map (fun R => R u)) := by
      rw [criticalDaryRecoveryVectorLaw_eval d A u, hk u, hW]
      exact (CriticalDaryAHZAux.integrable_gamma_first_exp _ hρ).const_mul _
    exact hgamma.comp_measurable (measurable_pi_apply u)
  have heval (u : ↥(criticalDaryBoundary d A)) :
      (∫ R, criticalDaryRandomStartWeight d (R u) ∂criticalDaryRecoveryVectorLaw d A) =
        criticalDaryBoundaryStartWeight d (u.1.length - 1) := by
    unfold criticalDaryBoundaryStartWeight
    rw [← integral_map (measurable_pi_apply u).aemeasurable hmeasW.aestronglyMeasurable,
      criticalDaryRecoveryVectorLaw_eval d A u, hk u]
  have hcoef : (∫ R, ∑ i, criticalDaryRandomStartWeight d (R i)
      ∂criticalDaryRecoveryVectorLaw d A) = criticalDaryBoundaryWeight d A := by
    rw [integral_finsetSum Finset.univ (fun u _ => hweight u)]
    simp_rw [heval, criticalDaryBoundaryStartWeight_eq d hd]
    rw [criticalDaryBoundaryWeight, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Nat.cast_sub (hlen u), Nat.cast_one]
    ring
  rw [hcoef] at hlim
  exact hlim

/-- The binary exponential-clock average agrees with the binary random-start weight. -/
theorem criticalDaryRandomStartWeight_two (R : ℝ) :
    criticalDaryRandomStartWeight 2 R = criticalRandomStartWeight R := by
  unfold criticalDaryRandomStartWeight criticalRandomStartWeight
  simp_rw [criticalDaryFixedStartWeight_two]
  norm_num

/-- At `d = 2`, the analytical boundary sum is the coefficient of the binary limit. -/
theorem criticalDaryBoundaryWeight_two (A : Finset Address) :
    criticalDaryBoundaryWeight 2 A = (1 + Real.sqrt 2) *
      ∑ u : ↥(chaseEscapeBoundary A), (u.1.length : ℝ) /
        (2 * (2 - Real.sqrt 2) ^ (u.1.length - 1)) := by
  have hB := criticalDaryBoundary_two A
  unfold criticalDaryBoundaryWeight
  generalize criticalDaryBoundary 2 A = B at *
  subst B
  norm_num

/-- The binary analytical tail agrees with the binary clock-field tail. This is not a CTMC
or a general d-ary source-process identification. -/
theorem criticalDaryConnectedFiniteSetTail_two (A : Finset Address)
    (hA : IsChaseEscapeInitialSet A) (n : ℕ) :
    criticalDaryConnectedFiniteSetTail 2 (by omega) A n = chaseEscapeFiniteSetTail A n := by
  rw [chaseEscape_finiteSet_decomposition A hA n]
  unfold criticalDaryConnectedFiniteSetTail criticalDaryBoundaryRecoveryProgenyTail
    criticalDaryConditionalBoundaryProgenyTail criticalDaryRecoveryVectorLaw
    boundaryRecoveryProgenyTail conditionalBoundaryProgenyTail chaseEscapeRecoveryVectorLaw
    chaseEscapeRecoveryVector
  have hB := criticalDaryBoundary_two A
  generalize criticalDaryBoundary 2 A = B at *
  subst B
  simp [sharedShiftCriticalDaryLaw_two]

end BGW.BranchingRandomWalk
