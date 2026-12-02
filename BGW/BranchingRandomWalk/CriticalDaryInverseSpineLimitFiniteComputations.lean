/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitFiniteComputations
public import BGW.BranchingRandomWalk.CriticalBinaryInverseSpineLimitReverseCoordinates
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.Support
import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitFiniteComputationsAux

/-!
# Critical `d`-ary inverse-spine limit
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Discrete addresses carry the top measurable structure for finite computations. -/
local instance daryInverseSpineFiniteMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

/-! ## `CriticalDaryInverseSpineLimitFiniteComputations` -/

open scoped Classical in
/-- Good killed overshoots at first strict upper exits for the critical `d`-ary sibling filter.
Only `κ ≥ 1` is used; the explicit-tilt P1 definition gives the same totalized convention
outside that domain. `_hd` fixes the common critical family although the law-free carrier uses
only its tilt. -/
@[expose, nolint unusedArguments]
def criticalDaryHighBarrierGoodOvershootMeasure (d : ℕ) (_hd : 2 ≤ d)
    (κ L x : ℝ) (ω : ReproductionField) : Measure ℝ :=
  tiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt d) κ L x ω

/-- The critical `d`-ary renewal start weight `R(x) exp(ρx)`, zero below zero. The explicit
stopped-renewal formula is the binary body under the binary substitution map. Its probability
instance is `(criticalDaryLaw_isCriticalLaw d hd).intensity_eq`. -/
def criticalDaryHighBarrierStartWeight (d : ℕ) (hd : 2 ≤ d) (x : ℝ) : ℝ :=
  letI : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d)) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one _
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
  if 0 ≤ x then
    (stoppedRenewal (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d)) x).toReal * Real.exp (sharedShiftCriticalTilt d * x)
  else 0

/-- The measure-level extended mass integrated by a Laplace transform. This private law-free
helper is repeated because its binary counterpart is private. -/
private def daryInverseSpineLaplaceMassOfMeasure (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (f y) ∂μ

/-- The measure-level Laplace value, zero when the extended mass is infinite. -/
private def daryInverseSpineLaplaceValueOfMeasure (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  if daryInverseSpineLaplaceMassOfMeasure μ f = ⊤ then 0
  else Real.exp (-(daryInverseSpineLaplaceMassOfMeasure μ f).toReal)

/-- The extended unconditioned joint transform. Measurable nonnegative tests have their usual
Laplace interpretation; `ENNReal.ofReal` clips negative test values. The pointwise value is zero
when the integrated overshoot mass is infinite. -/
private def criticalDaryHighBarrierJointLaplaceENNReal (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in highBarrierHitEvent L x,
    ENNReal.ofReal (highBarrierLaplaceValue L x f ω)
    ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)

/-- The real unconditioned joint transform, for measurable nonnegative tests in the probabilistic
statements. Negative values are clipped by `ENNReal.ofReal`; an infinite integrated mass gives a
zero pointwise transform value. -/
def criticalDaryHighBarrierJointLaplace (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (criticalDaryHighBarrierJointLaplaceENNReal d hd L x f).toReal


private theorem daryInverseSpineStepLaw_tail_pos (d : ℕ) (hd : 2 ≤ d) (a : ℝ) :
    0 < (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d)) (Set.Ioi a) := by
  have hm : offspringMean (Measure.dirac d) = d := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac d)).toReal := by
    rw [hm]
    exact_mod_cast (show 1 < d by omega)
  have hdpos : 0 < (d : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_natCast]
    exact_mod_cast (show 0 < d by omega)
  have hrate : 0 < sharedShiftCriticalRate d :=
    sharedShiftCriticalRate_pos (by
      simp only [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega))
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate d)) :=
    isProbabilityMeasure_expMeasure hrate
  have hstep := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac d) hmean
  simp only [hm] at hstep
  change 0 < (tiltedStepLaw (sharedShiftLaw (Measure.dirac d) (expMeasure 1)
    (expMeasure (sharedShiftCriticalRate d))) (sharedShiftCriticalTilt d)) (Set.Ioi a)
  rw [hstep]
  rw [withDensity_apply _ measurableSet_Ioi]
  apply (setLIntegral_pos_iff (by fun_prop)).2
  have hsupp : Function.support (fun u : ℝ => ENNReal.ofReal
      (sharedShiftCriticalRate d * (d : ℝ≥0∞).toReal /
        (1 + sharedShiftCriticalRate d) *
        Real.exp (-(1 + sharedShiftCriticalRate d) * |u| / 2))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    norm_num
    positivity
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  simp

/-- The critical `d`-ary probability of at least one first strict upper exit. -/
def criticalDaryHighBarrierHittingProbability (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) : ℝ :=
  (fieldLaw (sharedShiftCriticalDaryLaw d hd) (highBarrierHitEvent L x)).toReal

/-- Every all-barrier hitting probability is strictly positive for a nonnegative start. The
proof is direct by root absorption or a positive-probability first-generation strict upper jump,
not through the I3 asymptotic. -/
theorem criticalDaryHighBarrierHittingProbability_pos (d : ℕ) (hd : 2 ≤ d)
    {L x : ℝ} (hx : 0 ≤ x) :
    0 < criticalDaryHighBarrierHittingProbability d hd L x := by
  by_cases hLx : L < x
  · have hhit : highBarrierHitEvent L x = Set.univ := by
      ext ω
      simp only [highBarrierHitEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← highBarrierOvershootMeasure_univ,
        highBarrierOvershootMeasure_of_root_absorbed hLx]
      simp
    simp [criticalDaryHighBarrierHittingProbability, hhit]
  have hxL : x ≤ L := le_of_not_gt hLx
  unfold criticalDaryHighBarrierHittingProbability
  apply ENNReal.toReal_pos
  · intro hzero
    have hstep := daryInverseSpineStepLaw_tail_pos d hd (L - x)
    have hg : Measurable (Set.indicator (Set.Ioi (L - x))
        (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator measurableSet_Ioi
    have hactive := measurable_activeSum hg
    have hLint : (∫⁻ r, ∑ i : Fin r.1,
        Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)
        ∂(sharedShiftCriticalDaryLaw d hd)) = 0 := by
      apply (lintegral_eq_zero_iff hactive).2
      have hroot : (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => ω []) =
          (sharedShiftCriticalDaryLaw d hd) := fieldLaw_map_root _
      have hBmeas : MeasurableSet {r : Reproduction |
          ∃ i : Fin r.1, L - x < r.2 i} := by
        have hset : {r : Reproduction | ∃ i : Fin r.1, L - x < r.2 i} =
            {r | (0 : ℝ≥0∞) < ∑ i : Fin r.1,
              Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)} := by
          ext r
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hi⟩
            have hpos : (0 : ℝ≥0∞) < Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i) := by simp [hi]
            exact hpos.trans_le (Finset.single_le_sum
              (f := fun i : Fin r.1 => Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i)) (fun _ _ => zero_le)
              (Finset.mem_univ i))
          · intro hsum
            by_contra hn
            push Not at hn
            have hz : (∑ i : Fin r.1, Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i)) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              simp [hn i]
            exact (ne_of_gt hsum) hz
        rw [hset]
        exact measurableSet_lt measurable_const hactive
      have hB : (sharedShiftCriticalDaryLaw d hd) {r : Reproduction |
          ∃ i : Fin r.1, L - x < r.2 i} = 0 := by
        rw [← hroot, Measure.map_apply (by fun_prop) hBmeas]
        apply measure_mono_null _ hzero
        intro ω hω
        rw [Set.mem_preimage] at hω
        obtain ⟨i, hi⟩ := hω
        let u : Address := [i.val + 1]
        have hmem : u ∈ (generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u) := by
          rw [Finset.mem_filter]
          constructor
          · rw [mem_generation]
            refine ⟨?_, by simp [u]⟩
            simp [u, tree, i.isLt]
          · constructor
            · intro k hk
              have hk0 : k = 0 := by simpa [u] using hk
              subst k
              simp [u, hx, hxL]
            · dsimp [u, position]
              linarith
        change absorbedAtLevel L x ω ≠ 0
        rw [absorbedAtLevel]
        intro hsum
        have hterm : ((generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u)).card = 0 := by
          exact_mod_cast (ENNReal.tsum_eq_zero.mp hsum) 1
        have : u ∉ (generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u) := by
          rw [Finset.card_eq_zero.mp hterm]
          simp
        exact this hmem
      filter_upwards [compl_mem_ae_iff.mpr hB] with r hr
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hr
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Set.indicator_apply, Set.mem_Ioi, ite_eq_right_iff]
      intro h
      exact (hr i h).elim
    have hwactive := measurable_activeSum (g := fun y =>
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * y)) *
        Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y) (by fun_prop)
    have hW : (∫⁻ r, ∑ i : Fin r.1,
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * r.2 i)) *
          Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)
        ∂(sharedShiftCriticalDaryLaw d hd)) = 0 := by
      apply (lintegral_eq_zero_iff hwactive).2
      filter_upwards [(lintegral_eq_zero_iff hactive).mp hLint] with r hr
      apply Finset.sum_eq_zero
      intro i hi
      have hi0 := (Finset.sum_eq_zero_iff.mp hr) i hi
      simp [hi0]
    have hleft : (∫⁻ y, Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y
        ∂tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)) =
        (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d))
          (Set.Ioi (L - x)) := by
      simp only [lintegral_indicator_const measurableSet_Ioi, one_mul]
    have htilt := lintegral_tiltedStepLaw (sharedShiftCriticalDaryLaw d hd)
      (sharedShiftCriticalTilt d) (g := Set.indicator (Set.Ioi (L - x))
        (fun _ => (1 : ℝ≥0∞))) hg
    change (∫⁻ y, Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y
      ∂tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)) = _ at htilt
    rw [hleft, hW, mul_zero] at htilt
    exact (ne_of_gt hstep) htilt
  · exact measure_ne_top _ _



/-- The zero test reduces the joint transform to the hitting probability. -/
theorem criticalDaryHighBarrierJointLaplace_zero (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
    criticalDaryHighBarrierJointLaplace d hd L x (0 : ℝ → ℝ) =
      criticalDaryHighBarrierHittingProbability d hd L x := by
  have hvalue (ω : ReproductionField) : highBarrierLaplaceValue L x (0 : ℝ → ℝ) ω = 1 := by
    rw [CriticalDaryInverseSpineFiniteComputations.binary_laplaceValue_eq]
    simp
  simp [criticalDaryHighBarrierJointLaplace, criticalDaryHighBarrierJointLaplaceENNReal,
    criticalDaryHighBarrierHittingProbability, hvalue]


/-- At a root-only upper exit, the joint transform is the root-overshoot exponential. -/
theorem criticalDaryHighBarrierJointLaplace_of_root_absorbed (d : ℕ) (hd : 2 ≤ d) {L x : ℝ}
    (hLx : L < x) (f : ℝ → ℝ) (hf : 0 ≤ f (x - L)) :
    criticalDaryHighBarrierJointLaplace d hd L x f = Real.exp (-f (x - L)) := by
  have hhit : highBarrierHitEvent L x = Set.univ := by
    ext ω
    simp only [highBarrierHitEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [← highBarrierOvershootMeasure_univ,
      highBarrierOvershootMeasure_of_root_absorbed hLx]
    simp
  have hvalue (ω : ReproductionField) :
      highBarrierLaplaceValue L x f ω = Real.exp (-f (x - L)) :=
    highBarrierLaplaceValue_of_root_absorbed hLx f hf ω
  simp [criticalDaryHighBarrierJointLaplace, criticalDaryHighBarrierJointLaplaceENNReal,
    hhit,
    hvalue]
  positivity

/-- The conditional full overshoot Laplace transform on the all-hit event, with Lean's real
zero-division convention: the quotient is zero at zero hitting probability. -/
@[expose]
def criticalDaryHighBarrierConditionalLaplace (d : ℕ) (hd : 2 ≤ d)
    (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  criticalDaryHighBarrierJointLaplace d hd L x f /
    criticalDaryHighBarrierHittingProbability d hd L x

/-- The extended joint transform for good overshoots on the all-hit event. Measurable nonnegative
tests have their usual Laplace interpretation; `ENNReal.ofReal` clips negative values and infinite
integrated good mass gives zero pointwise. -/
private def criticalDaryHighBarrierGoodJointLaplaceENNReal (d : ℕ) (hd : 2 ≤ d)
    (κ L x : ℝ) (f : ℝ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ ω in highBarrierHitEvent L x,
    ENNReal.ofReal (daryInverseSpineLaplaceValueOfMeasure
      (criticalDaryHighBarrierGoodOvershootMeasure d hd κ L x ω) f)
    ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)

/-- The real joint transform for good overshoots on the all-hit event, with `ENNReal.ofReal`
clipping and the zero-at-infinite-mass convention inherited from `daryInverseSpineLaplaceValueOfMeasure`. -/
def criticalDaryHighBarrierGoodJointLaplace (d : ℕ) (hd : 2 ≤ d)
    (κ L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (criticalDaryHighBarrierGoodJointLaplaceENNReal d hd κ L x f).toReal

/-- The zero test also reduces the good joint transform to the all-hit probability. -/
theorem criticalDaryHighBarrierGoodJointLaplace_zero (d : ℕ) (hd : 2 ≤ d)
    (κ L x : ℝ) :
    criticalDaryHighBarrierGoodJointLaplace d hd κ L x (0 : ℝ → ℝ) =
      criticalDaryHighBarrierHittingProbability d hd L x := by
  have hvalue (ω : ReproductionField) :
      daryInverseSpineLaplaceValueOfMeasure (criticalDaryHighBarrierGoodOvershootMeasure d hd κ L x ω) (0 :
        ℝ → ℝ) = 1 := by
    simp [daryInverseSpineLaplaceValueOfMeasure, daryInverseSpineLaplaceMassOfMeasure]
  simp [criticalDaryHighBarrierGoodJointLaplace,
    criticalDaryHighBarrierGoodJointLaplaceENNReal,
    criticalDaryHighBarrierHittingProbability, hvalue]

/-- The good conditional transform integrates over the all-hit event and divides by its
probability. With Lean's real zero-division convention, the quotient is zero at zero hitting
probability. -/
@[expose]
def criticalDaryHighBarrierGoodConditionalLaplace (d : ℕ) (hd : 2 ≤ d)
    (κ L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  criticalDaryHighBarrierGoodJointLaplace d hd κ L x f /
    criticalDaryHighBarrierHittingProbability d hd L x

/-- The limiting high-barrier Laplace coefficient from zero start. For continuous compactly
supported nonnegative measurable tests, the convergence theorems below identify the limit. Before
that, `limUnder` is not an asserted limit; without convergence its value is `Classical.choice`
from `Nonempty ℝ`, with no guarantee that this fallback is zero. -/
def criticalDaryHighBarrierLaplace (d : ℕ) (hd : 2 ≤ d) (f : ℝ → ℝ) : ℝ :=
  Filter.limUnder atTop (fun L : ℝ =>
    (L * Real.exp (sharedShiftCriticalTilt d * L)) *
      criticalDaryHighBarrierJointLaplace d hd L 0 f)

/-- The critical `d`-ary value `C_R`, intended on the probabilistic domain `2 ≤ d`. The total
formula evaluates to zero at `d = 0` and one at `d = 1`. -/
@[expose]
def criticalDaryHighBarrierCR (d : ℕ) : ℝ :=
  (1 + sharedShiftCriticalRate d) / 2

/-- At a nonnegative start, the start weight has the affine renewal form. The proof uses F's
`criticalDary_stoppedRenewal_eq_affine` and the rate identity `1 - ρ = C_R`. -/
theorem criticalDaryHighBarrierStartWeight_eq (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) :
    criticalDaryHighBarrierStartWeight d hd x =
      (1 + criticalDaryHighBarrierCR d * x) * Real.exp (sharedShiftCriticalTilt d * x) := by
  let _ := criticalDaryStepLaw_probability d hd
  rw [criticalDaryHighBarrierStartWeight, ite_eq_left hx]
  have hR := criticalDary_stoppedRenewal_eq_affine d hd hx
  have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
  have hn : 0 ≤ 1 + (1 - sharedShiftCriticalTilt d) * x := by positivity
  change (stoppedRenewal (criticalDaryStepLaw d hd) x).toReal *
      Real.exp (sharedShiftCriticalTilt d * x) = _
  rw [hR, ENNReal.toReal_ofReal hn]
  congr 2
  rw [sharedShiftCriticalTilt_eq]
  unfold criticalDaryHighBarrierCR
  ring

/-- The critical `d`-ary start weight at zero is one. -/
@[simp]
theorem criticalDaryHighBarrierStartWeight_zero (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierStartWeight d hd 0 = 1 := by
  simpa using criticalDaryHighBarrierStartWeight_eq d hd (le_refl 0)


private theorem criticalDaryHighBarrierStartWeight_pos (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : 0 ≤ x) : 0 < criticalDaryHighBarrierStartWeight d hd x := by
  rw [criticalDaryHighBarrierStartWeight_eq d hd hx]
  apply mul_pos
  · have hCR : 0 < criticalDaryHighBarrierCR d := by
      have ha := (criticalDaryLaw_isCriticalLaw d hd).params.a_pos
      have ht := sharedShiftCriticalTilt_eq d
      unfold criticalDaryHighBarrierCR
      nlinarith
    nlinarith [mul_nonneg hCR.le hx]
  · exact Real.exp_pos _

private theorem criticalDaryHighBarrierStartWeight_of_neg (d : ℕ) (hd : 2 ≤ d)
    {x : ℝ} (hx : x < 0) : criticalDaryHighBarrierStartWeight d hd x = 0 := by
  rw [criticalDaryHighBarrierStartWeight, ite_eq_right (not_le.mpr hx)]

/-- The normalizing inverse mass `C_R Λ(0)`, equal to the reciprocal-mass expectation under the
realization constructed below. -/
@[expose]
def criticalDaryHighBarrierInverseMassNormalizer (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  criticalDaryHighBarrierCR d * criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ)

/-- The `𝓡⁻¹`-biased law, with density `1 / (C_R Λ(0) 𝓡)` with respect to `Q`.
Zero inverse mass and `𝓡 = 0` give zero density because real inverse maps zero to zero and
`ENNReal.ofReal` clips negative values. It is a probability when `Q` is a probability, `𝓡 > 0`
almost surely and `0 < E_Q[𝓡⁻¹] = C_R Λ(0) < ∞`, with reciprocal mass integrable; the realization
supplies this reciprocal-mass normalization. Positivity of the sample mass alone does not suffice
for arbitrary `Q`. -/
@[expose]
def criticalDaryHighBarrierInverseSpineBiasedLaw (d : ℕ) (hd : 2 ≤ d)
    (Q : Measure CriticalHighBarrierInverseSpineSample) :
    Measure CriticalHighBarrierInverseSpineSample :=
  Q.withDensity fun p => ENNReal.ofReal
    ((criticalDaryHighBarrierInverseMassNormalizer d hd)⁻¹ * p.2⁻¹)



section
open CriticalDaryInverseSpineFiniteComputations

private theorem jointLaplace_two (hd : 2 ≤ 2) (L x : ℝ) (f : ℝ → ℝ) :
    criticalDaryHighBarrierJointLaplace 2 hd L x f =
      criticalHighBarrierJointLaplace L x f := by
  rw [criticalDaryHighBarrierJointLaplace, criticalDaryHighBarrierJointLaplaceENNReal,
    binary_jointLaplace_eq]
  simp only [sharedShiftCriticalDaryLaw_two]

private theorem goodJointLaplace_two (hd : 2 ≤ 2) (κ L x : ℝ) (f : ℝ → ℝ) :
    criticalDaryHighBarrierGoodJointLaplace 2 hd κ L x f =
      criticalHighBarrierGoodJointLaplace κ L x f := by
  classical
  have hmeasure (ω : ReproductionField) :
      criticalDaryHighBarrierGoodOvershootMeasure 2 hd κ L x ω =
        highBarrierGoodOvershootMeasure κ L x ω := by
    unfold criticalDaryHighBarrierGoodOvershootMeasure
      highBarrierGoodOvershootMeasure tiltedHighBarrierGoodOvershootMeasure
    simp only [criticalBinaryTilt]
    norm_num only [Nat.cast_ofNat]
    apply congrArg Measure.sum
    funext n
    have hfilter : (generation (tree ω) n).filter (fun u =>
        criticalUpperExit L x ω u ∧
          GoodSiblingPath (sharedShiftCriticalTilt 2)
            (L + 2 * Real.log κ / sharedShiftCriticalTilt 2) x ω u) =
        (generation (tree ω) n).filter (fun u =>
          ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
            L < position x ω u) ∧
          GoodSiblingPath (sharedShiftCriticalTilt 2)
            (L + 2 * Real.log κ / sharedShiftCriticalTilt 2) x ω u) := by
      apply Finset.filter_congr
      intro u hu
      simp only [criticalUpperExit]
      constructor
      · rintro ⟨⟨-, hpre, hup⟩, hg⟩
        exact ⟨⟨hpre, hup⟩, hg⟩
      · rintro ⟨⟨hpre, hup⟩, hg⟩
        exact ⟨⟨((mem_generation _ _ _).mp hu).1, hpre, hup⟩, hg⟩
    rw [hfilter]
    rfl
  rw [criticalDaryHighBarrierGoodJointLaplace,
    criticalDaryHighBarrierGoodJointLaplaceENNReal, binary_goodJointLaplace_eq]
  simp only [sharedShiftCriticalDaryLaw_two]
  apply congrArg ENNReal.toReal
  apply lintegral_congr
  intro ω
  rw [hmeasure, daryInverseSpineLaplaceValueOfMeasure, daryInverseSpineLaplaceMassOfMeasure,
    CriticalDaryInverseSpineFiniteComputations.binary_laplaceValueOfMeasure_eq]


end

/-! ## Deterministic example computations -/

open scoped Classical in
/-- The deterministic `d`-leaf fixture, with every child at position one and no further
children. -/
private def acceptanceCriticalDaryField (d : ℕ) : ReproductionField :=
  fun u => if u = [] then (d, fun _ => 1) else (0, fun _ => 0)

/-- The nonnegative triangular test concentrated at the unit overshoots. -/
private def acceptanceCriticalDaryTriangularTest (y : ℝ) : ℝ :=
  max (1 - |y - 1|) 0


private theorem acceptance_generation_one (d : ℕ) :
    generation (tree (acceptanceCriticalDaryField d)) 1 =
      (Finset.range d).image (fun j => [j + 1]) := by
  simp only [generation, degree_tree, acceptanceCriticalDaryField]
  exact Finset.biUnion_singleton

private theorem acceptance_generation_large (d : ℕ) (n : ℕ) :
    generation (tree (acceptanceCriticalDaryField d)) (n + 2) = ∅ := by
  ext u
  simp only [mem_generation, Finset.notMem_empty, iff_false]
  intro h
  have hu : u.length = n + 2 := h.2
  cases u with
  | nil => simp at hu
  | cons j u =>
    cases u with
    | nil => simp at hu
    | cons k v =>
      have hkdeg := h.1.2.2.2.1
      have hjd : 1 ≤ j ∧ j ≤ (acceptanceCriticalDaryField d []).1 :=
        ⟨h.1.1, h.1.2.1⟩
      rw [tree, child_prune] at hkdeg
      rw [ite_eq_left hjd] at hkdeg
      simp only [degree_prune] at hkdeg
      have hkpos := h.1.2.2.1
      simp [acceptanceCriticalDaryField] at hkdeg
      omega

open scoped Classical in
private theorem acceptance_diracSum (d : ℕ) :
    (∑ u ∈ generation (tree (acceptanceCriticalDaryField d)) 1,
      Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0)) =
        d • Measure.dirac 1 := by
  rw [acceptance_generation_one]
  rw [Finset.sum_image]
  · simp [position, acceptanceCriticalDaryField, Finset.sum_const]
  · intro i _ j _ hij
    simpa using hij

open scoped Classical in
private theorem acceptance_siblingSum (d : ℕ) (hd : 2 ≤ d) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ d) :
    (∑ _i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) + 1 ≠ j),
      (1 + Real.exp (sharedShiftCriticalTilt d * (1 : ℝ)))) =
        ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d)) := by
  let i₀ : Fin d := ⟨j - 1, by omega⟩
  have hfilter : Finset.univ.filter (fun i : Fin d => (i : ℕ) + 1 ≠ j) =
      Finset.univ.erase i₀ := by
    ext _i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    constructor
    · intro hi heq
      have hieq := congrArg Fin.val heq
      apply hi
      dsimp [i₀] at hieq
      omega
    · intro hi heq
      apply hi
      apply Fin.ext
      dsimp [i₀]
      omega
  rw [hfilter]
  have hρ : sharedShiftCriticalTilt d * (1 : ℝ) = sharedShiftCriticalTilt d := mul_one _
  simp only [hρ, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ d by omega),
    Nat.cast_one]

open scoped Classical in
private theorem acceptance_notGood_singleton (d : ℕ) (hd : 2 ≤ d)
    (j : ℕ) (hj : 1 ≤ j ∧ j ≤ d) :
    ¬ GoodSiblingPath (sharedShiftCriticalTilt d) 0 0
      (acceptanceCriticalDaryField d) [j] := by
  intro h
  have h0 := h ⟨0, by simp⟩
  dsimp [acceptanceCriticalDaryField] at h0
  change (∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) + 1 ≠ j),
    (1 + Real.exp (sharedShiftCriticalTilt d *
      active (acceptanceCriticalDaryField d []) i))) ≤
    Real.exp (sharedShiftCriticalTilt d * (0 - 0) / 2) at h0
  have hs := acceptance_siblingSum d hd j hj
  have hs' : (∑ i ∈ Finset.univ.filter
      (fun i : Fin (acceptanceCriticalDaryField d []).1 => (i : ℕ) + 1 ≠ j),
      (1 + Real.exp (sharedShiftCriticalTilt d *
        active (acceptanceCriticalDaryField d []) i))) =
      ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d)) := by
    convert hs using 1
    all_goals simp [acceptanceCriticalDaryField, active]
    all_goals rfl
  have hle := hs'.symm.trans_le h0
  norm_num at hle
  have hρ : 0 < sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have he : 1 < 1 + Real.exp (sharedShiftCriticalTilt d) := by
    have hexp := Real.exp_pos (sharedShiftCriticalTilt d)
    linarith
  have hdn : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hdm : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hdm (by positivity : 0 ≤ 1 +
    Real.exp (sharedShiftCriticalTilt d))]

open scoped Classical in
private theorem acceptance_good_singleton (d : ℕ) (hd : 2 ≤ d)
    (j : ℕ) (hj : 1 ≤ j ∧ j ≤ d) :
    GoodSiblingPath (sharedShiftCriticalTilt d)
      (2 * Real.log (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) /
        sharedShiftCriticalTilt d) 0 (acceptanceCriticalDaryField d) [j] := by
  intro k
  have hk : k = ⟨0, by simp⟩ := Fin.eq_zero k
  subst k
  dsimp [acceptanceCriticalDaryField]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) + 1 ≠ j),
    (1 + Real.exp (sharedShiftCriticalTilt d *
      active (acceptanceCriticalDaryField d []) i))) ≤
    Real.exp (sharedShiftCriticalTilt d *
      (2 * Real.log (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) /
        sharedShiftCriticalTilt d - 0) / 2)
  have hs := acceptance_siblingSum d hd j hj
  have hs' : (∑ i ∈ Finset.univ.filter
      (fun i : Fin (acceptanceCriticalDaryField d []).1 => (i : ℕ) + 1 ≠ j),
      (1 + Real.exp (sharedShiftCriticalTilt d *
        active (acceptanceCriticalDaryField d []) i))) =
      ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d)) := by
    convert hs using 1
    all_goals simp [acceptanceCriticalDaryField, active]
    all_goals rfl
  have hpositive : 0 < ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d)) := by
    have hdn : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    apply mul_pos (by linarith) (by positivity)
  have hρ : 0 < sharedShiftCriticalTilt d :=
    (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have heq : sharedShiftCriticalTilt d *
      (2 * Real.log (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) /
        sharedShiftCriticalTilt d) / 2 =
      Real.log (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) := by
    field_simp [hρ.ne']
  have hle : ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d)) ≤
      Real.exp (sharedShiftCriticalTilt d *
        (2 * Real.log (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) /
          sharedShiftCriticalTilt d - 0) / 2) := by
    rw [sub_zero, heq, Real.exp_log hpositive]
  exact hs'.trans_le hle


/-- At the zero barrier, the `d`-leaf fixture has `d` unit overshoot atoms. -/
private theorem acceptanceCriticalDaryField_full (d : ℕ) :
    highBarrierOvershootMeasure 0 0 (acceptanceCriticalDaryField d) =
      d • Measure.dirac 1 := by
  classical
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree (acceptanceCriticalDaryField d)) n).filter (fun u =>
        (∀ k < u.length, position 0 (acceptanceCriticalDaryField d) (u.take k) ∈ Set.Icc 0 0) ∧
          0 < position 0 (acceptanceCriticalDaryField d) u),
        Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0)) =
      if n = 1 then ∑ u ∈ generation (tree (acceptanceCriticalDaryField d)) 1,
        Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0) else 0 := by
    match n with
    | 0 =>
      apply Finset.sum_eq_zero
      intro u hu
      simp only [generation, Finset.mem_filter, Finset.mem_singleton] at hu
      rcases hu with ⟨rfl, h⟩
      simp at h
    | 1 =>
      have hfilter : (generation (tree (acceptanceCriticalDaryField d)) 1).filter (fun u =>
          (∀ k < u.length, position 0 (acceptanceCriticalDaryField d) (u.take k) ∈
            Set.Icc 0 0) ∧ 0 < position 0 (acceptanceCriticalDaryField d) u) =
          generation (tree (acceptanceCriticalDaryField d)) 1 := by
        apply Finset.filter_eq_self.mpr
        intro u hu
        have hlen : u.length = 1 := ((mem_generation _ _ _).mp hu).2
        obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
        have hj := ((mem_generation _ _ _).mp hu).1
        simp only [present_cons, tree] at hj
        have hjpos : 1 ≤ j := hj.1
        have hjd : j ≤ d := hj.2.1
        constructor
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          simp
        · norm_num [acceptanceCriticalDaryField]
      rw [hfilter]
      simp
    | n + 2 => rw [acceptance_generation_large]; simp
  unfold highBarrierOvershootMeasure
  simp_rw [hterm]
  rw [acceptance_diracSum]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [hn]

/-- The cutoff `κ = 1` strictly rejects the sibling contribution in the `d`-leaf fixture. -/
private theorem acceptanceCriticalDaryField_good_rejection (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierGoodOvershootMeasure d hd 1 0 0
      (acceptanceCriticalDaryField d) = 0 := by
  classical
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree (acceptanceCriticalDaryField d)) n).filter (fun u =>
        criticalUpperExit 0 0 (acceptanceCriticalDaryField d) u ∧
        GoodSiblingPath (sharedShiftCriticalTilt d)
          (0 + 2 * Real.log 1 / sharedShiftCriticalTilt d) 0
          (acceptanceCriticalDaryField d) u),
        Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    by_contra hne
    have hmem := Finset.mem_filter.mp hu
    have hn : n = 1 := by
      by_contra hn
      have hempty : (generation (tree (acceptanceCriticalDaryField d)) n).filter (fun u =>
          criticalUpperExit 0 0 (acceptanceCriticalDaryField d) u ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (0 + 2 * Real.log 1 / sharedShiftCriticalTilt d) 0
            (acceptanceCriticalDaryField d) u) = ∅ := by
        cases n with
        | zero =>
          apply Finset.filter_eq_empty_iff.mpr
          intro u hu h
          have hu0 : u = [] := by simpa [generation] using hu
          subst u
          have hh := h.1.2.2
          simp at hh
        | succ n =>
          cases n with
          | zero => exact (hn rfl).elim
          | succ n => rw [acceptance_generation_large]; simp
      simp only [hempty, Finset.notMem_empty] at hu
    subst n
    have hlen : u.length = 1 := ((mem_generation _ _ _).mp hmem.1).2
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
    have hp := ((mem_generation _ _ _).mp hmem.1).1
    have hj : 1 ≤ j ∧ j ≤ d := ⟨hp.1, hp.2.1⟩
    apply acceptance_notGood_singleton d hd j hj
    simpa using hmem.2.2
  unfold criticalDaryHighBarrierGoodOvershootMeasure tiltedHighBarrierGoodOvershootMeasure
  simp_rw [hterm]
  simp

/-- Equality at `κ = (d - 1)(1 + exp ρ)` passes the sibling test. Each chosen child has `d - 1`
siblings, each contributing `1 + exp ρ`, so equality retains all `d` atoms. -/
private theorem acceptanceCriticalDaryField_good_equality (d : ℕ) (hd : 2 ≤ d) :
    criticalDaryHighBarrierGoodOvershootMeasure d hd
      (((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))) 0 0
      (acceptanceCriticalDaryField d) =
        d • Measure.dirac 1 := by
  classical
  let κ : ℝ := ((d : ℝ) - 1) * (1 + Real.exp (sharedShiftCriticalTilt d))
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree (acceptanceCriticalDaryField d)) n).filter (fun u =>
        criticalUpperExit 0 0 (acceptanceCriticalDaryField d) u ∧
        GoodSiblingPath (sharedShiftCriticalTilt d)
          (0 + 2 * Real.log κ / sharedShiftCriticalTilt d) 0
          (acceptanceCriticalDaryField d) u),
        Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0)) =
      if n = 1 then ∑ u ∈ generation (tree (acceptanceCriticalDaryField d)) 1,
        Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0) else 0 := by
    match n with
    | 0 =>
      apply Finset.sum_eq_zero
      intro u hu
      simp only [generation, Finset.mem_filter, Finset.mem_singleton] at hu
      rcases hu with ⟨rfl, h⟩
      simp [criticalUpperExit] at h
    | 1 =>
      have hfilter : (generation (tree (acceptanceCriticalDaryField d)) 1).filter (fun u =>
          criticalUpperExit 0 0 (acceptanceCriticalDaryField d) u ∧
          GoodSiblingPath (sharedShiftCriticalTilt d)
            (0 + 2 * Real.log κ / sharedShiftCriticalTilt d) 0
            (acceptanceCriticalDaryField d) u) =
            generation (tree (acceptanceCriticalDaryField d)) 1 := by
        apply Finset.filter_eq_self.mpr
        intro u hu
        have hlen : u.length = 1 := ((mem_generation _ _ _).mp hu).2
        obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hlen
        have hp := ((mem_generation _ _ _).mp hu).1
        have hj : 1 ≤ j ∧ j ≤ d := ⟨hp.1, hp.2.1⟩
        refine ⟨⟨hp, ?_, ?_⟩, ?_⟩
        · intro k hk
          have hk0 : k = 0 := by omega
          subst k
          simp
        · norm_num [acceptanceCriticalDaryField]
        · simpa [κ] using acceptance_good_singleton d hd j hj
      rw [hfilter]
      simp
    | n + 2 => rw [acceptance_generation_large]; simp
  unfold criticalDaryHighBarrierGoodOvershootMeasure tiltedHighBarrierGoodOvershootMeasure
  change Measure.sum (fun n : ℕ => ∑ u ∈
    (generation (tree (acceptanceCriticalDaryField d)) n).filter (fun u =>
      criticalUpperExit 0 0 (acceptanceCriticalDaryField d) u ∧
      GoodSiblingPath (sharedShiftCriticalTilt d)
        (0 + 2 * Real.log κ / sharedShiftCriticalTilt d) 0
        (acceptanceCriticalDaryField d) u),
      Measure.dirac (position 0 (acceptanceCriticalDaryField d) u - 0)) = _
  simp_rw [hterm]
  rw [acceptance_diracSum]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp
  · intro n hn
    simp [hn]

/-- The triangular test evaluates to `d` on the full `d`-leaf overshoot measure. -/
private theorem acceptanceCriticalDaryField_triangular (d : ℕ) :
    ∫ y, acceptanceCriticalDaryTriangularTest y
      ∂highBarrierOvershootMeasure 0 0 (acceptanceCriticalDaryField d) = d := by
  rw [acceptanceCriticalDaryField_full]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [integral_smul_measure, integral_dirac]
  norm_num [acceptanceCriticalDaryTriangularTest]

end BGW.BranchingRandomWalk
