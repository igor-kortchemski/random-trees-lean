/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxLaplace
public import BGW.BranchingRandomWalk.CriticalDaryField
public import BGW.BranchingRandomWalk.TiltedSpinalChange
public import BGW.BranchingRandomWalk.PositiveSpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitCoordinates
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxLastMinimum
import all BGW.BranchingRandomWalk.LaplaceReverseExitPathLimitAuxSign
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk

/-!
# Coordinates for symmetric Laplace reverse exits
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Classical Topology
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite


/-- Integrability of every monomial against a two-sided exponential density. -/
private theorem laplace_integrable_doubleExp (c a : ℝ) (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) := by
  have hGamma : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi 0) := by
    convert Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity) using 1
    ext x
    simp [Real.rpow_natCast]
  have hGamma0 : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Set.Ioi (a * 0)) := by
    simpa using hGamma
  have hScaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun x : ℝ => Real.exp (-x) * x ^ n) 0 ha).mpr hGamma0
  have hIoi : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) (Set.Ioi 0) := by
    have hconst : IntegrableOn (fun x : ℝ => (c / a ^ n) *
        (Real.exp (-(a * x)) * (a * x) ^ n)) (Set.Ioi 0) := hScaled.const_mul (c / a ^ n)
    refine hconst.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
    field_simp [ha.ne', pow_ne_zero n ha.ne']
    ring
  have hIic : IntegrableOn (fun x : ℝ => x ^ n * (c * Real.exp (-a * |x|))) (Set.Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
    have hneg : IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ n *
        (x ^ n * (c * Real.exp (-a * |x|)))) (Set.Ici 0) :=
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hIoi).const_mul ((-1 : ℝ) ^ n)
    refine hneg.congr_fun (fun x _ => ?_) measurableSet_Ici
    rw [neg_pow]
    ring
  rw [← Measure.restrict_univ (μ := volume), ← Set.Iic_union_Ioi]
  exact integrableOn_union.mpr ⟨hIic, hIoi⟩

/-- Odd moments of a symmetric two-sided exponential density vanish. -/
private theorem laplace_integral_doubleExp_odd (c a : ℝ) :
    (∫ x : ℝ, x * (c * Real.exp (-a * |x|))) = 0 := by
  let f : ℝ → ℝ := fun x => x * (c * Real.exp (-a * |x|))
  have hsymm : (∫ x : ℝ, f (-x)) = ∫ x, f x := by
    nth_rewrite 2 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun x : ℝ => f (-x)) = fun x => -f x := by
    funext x
    simp [f]
  rw [hfun, integral_neg] at hsymm
  change (∫ x, f x) = 0
  linarith

/-- The symmetric Laplace density integrates to one. -/
private theorem laplace_integral_density {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, a / 2 * Real.exp (-a * |x|)) = 1 := by
  have hi : Integrable (fun x : ℝ => a / 2 * Real.exp (-a * |x|)) := by
    simpa using laplace_integrable_doubleExp (a / 2) a ha 0
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := 0), setIntegral_union
    (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn]
  have hleft : (∫ x in Set.Iic (0 : ℝ), a / 2 * Real.exp (-a * |x|)) = 1 / 2 := by
    have h := congrArg (fun r : ℝ => a / 2 * r) (integral_exp_mul_Iic ha 0)
    rw [← integral_const_mul] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [abs_of_nonpos hx]
      ring_nf
    · field_simp [ha.ne']
      simp
  have hright : (∫ x in Set.Ioi (0 : ℝ), a / 2 * Real.exp (-a * |x|)) = 1 / 2 := by
    have h := congrArg (fun r : ℝ => a / 2 * r)
      (integral_exp_mul_Ioi (a := -a) (by linarith) 0)
    rw [← integral_const_mul] at h
    convert h using 1
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [abs_of_pos hx]
    · field_simp [ha.ne']
      simp
  rw [hleft, hright]
  ring

/-- Every positive-rate symmetric Laplace law is a probability measure. -/
theorem laplaceLaw_probability {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (laplaceLaw a) := by
  constructor
  unfold laplaceLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (fun x : ℝ => a / 2 * Real.exp (-a * |x|)) := by
    simpa using laplace_integrable_doubleExp (a / 2) a ha 0
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => by positivity),
    laplace_integral_density ha]
  exact ENNReal.ofReal_one


/-- Public binary step-law recovery at `a = 2 - √2`, written without a binary literal. -/
theorem criticalBinaryStepLaw_eq_laplaceLaw :
    criticalBinaryStepLaw = laplaceLaw (1 - sharedShiftCriticalTilt 2) := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [hmean]
  have hlaw := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac 2) hm
  simp only [hmean] at hlaw
  rw [criticalBinaryStepLaw]
  unfold sharedShiftCriticalBinaryLaw
  rw [hlaw]
  unfold laplaceLaw
  have hrate : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := by
    norm_num [sharedShiftCriticalRate]
  have htilt : sharedShiftCriticalTilt 2 = Real.sqrt 2 - 1 := by
    unfold sharedShiftCriticalTilt
    norm_num
    ring
  have ha : 1 - sharedShiftCriticalTilt 2 = (1 + sharedShiftCriticalRate 2) / 2 := by
    linarith [sharedShiftCriticalTilt_eq 2]
  rw [ha]
  congr 1
  funext u
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hne : 1 + sharedShiftCriticalRate 2 ≠ 0 := by rw [hrate]; nlinarith
  have hc : sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal /
      (1 + sharedShiftCriticalRate 2) = ((1 + sharedShiftCriticalRate 2) / 2) / 2 := by
    simp only [ENNReal.toReal_ofNat]
    rw [hrate] at hne ⊢
    field_simp [hne]
    nlinarith
  rw [hc]
  congr 1
  ring


/-- The symmetric Laplace walk is centered; centering also holds for the zero law. The unused
hypothesis `_ha` records the positive-rate domain. Twin: `integral_id_criticalBinaryStepLaw`. -/
@[nolint unusedArguments]
theorem integral_id_laplaceLaw {a : ℝ} (_ha : 0 < a) :
    ∫ z, z ∂laplaceLaw a = 0 := by
  unfold laplaceLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ x : ℝ, x * ((a / 2) * Real.exp (-a * |x|)) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    _ = 0 := laplace_integral_doubleExp_odd (a / 2) a


/-- The Laplace step has every finite moment. Twin: `memLp_id_criticalBinaryStepLaw`. -/
theorem memLp_id_laplaceLaw {a : ℝ} (ha : 0 < a) (p : ℝ≥0) :
    MemLp (fun z : ℝ => z) p (laplaceLaw a) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  obtain ⟨n, hn⟩ := exists_nat_ge (p : ℝ)
  apply MemLp.mono_exponent (q := (n : ℝ≥0∞)) ?_ (by exact_mod_cast hn)
  unfold laplaceLaw
  by_cases hn0 : n = 0
  · subst n
    simp only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    fun_prop
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0
  rw [← memLp_norm_rpow_iff (f := fun x : ℝ => x) (p := (n : ℝ≥0∞))
    (q := (n : ℝ≥0∞)) (by fun_prop) hn' (by simp)]
  rw [ENNReal.div_self hn' (by simp), memLp_one_iff_integrable]
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi := (laplace_integrable_doubleExp (a / 2) a ha n).norm
  convert hi using 1
  ext x
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ a / 2),
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  ring_nf


/-- Negation preserves the symmetric Laplace law; for `a ≤ 0` this is symmetry of the zero law.
Twin: private `criticalBinaryStepLaw_map_neg` in `CriticalBinaryReverseExitAuxSign`. -/
theorem laplaceLaw_map_neg (a : ℝ) :
    (laplaceLaw a).map Neg.neg = laplaceLaw a := by
  unfold laplaceLaw
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hvol : MeasurePreserving (fun x : ℝ => -x) volume volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  simpa only [abs_neg] using hvol.setLIntegral_comp_preimage_emb m
    (fun u => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))) s


/-- The symmetric Laplace law has nonzero variance. -/
private theorem laplace_variance_ne_zero {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    variance id (laplaceLaw a) ≠ 0 := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  have hmem := memLp_id_laplaceLaw ha 2
  have hmean := integral_id_laplaceLaw ha
  intro hvar
  have hae := ae_eq_integral_of_variance_eq_zero hmem hvar
  rw [hmean] at hae
  have haeVol : id =ᵐ[volume] (fun _ => 0 : ℝ → ℝ) := by
    have haeD := (ae_withDensity_iff (by fun_prop : Measurable (fun u : ℝ =>
      ENNReal.ofReal (a / 2 * Real.exp (-a * |u|))))).mp (by simpa [laplaceLaw] using hae)
    filter_upwards [haeD] with u hu
    apply hu
    exact (ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (Real.exp_pos _))).ne'
  have hnull := ae_iff.mp haeVol
  have hpos : 0 < volume {x : ℝ | x ≠ 0} := by
    calc
      0 < volume (Set.Ioi (0 : ℝ)) := by simp
      _ ≤ volume {x : ℝ | x ≠ 0} := by
        apply measure_mono
        intro x hx
        simp only [Set.mem_Ioi, Set.mem_ofPred_eq] at hx ⊢
        linarith
  exact hpos.ne' hnull

/-- The ordinary zero-start walk is almost surely unbounded on both sides. -/
private theorem ae_laplace_unbounded {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      (∀ c : ℝ, ∃ n : ℕ, walkPositions 0 ξ n < c) ∧
        (∀ c : ℝ, ∃ n : ℕ, c < walkPositions 0 ξ n) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let ν : ProbabilityMeasure ℝ := ⟨laplaceLaw a, laplaceLaw_probability ha⟩
  have hrec := BGW.Probability.RealWalk.ae_partialSum_unbounded ν
    (memLp_id_laplaceLaw ha 2) (integral_id_laplaceLaw ha) (laplace_variance_ne_zero ha)
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hrec
  simpa only [ν, ProbabilityMeasure.coe_mk, walkPositions, zero_add] using hrec

namespace LaplaceReverseExit

/-- Reusable centered nondegenerate recurrence for the ordinary Laplace walk. -/
theorem ae_unbounded {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      (∀ c : ℝ, ∃ n : ℕ, walkPositions 0 ξ n < c) ∧
        (∀ c : ℝ, ∃ n : ℕ, c < walkPositions 0 ξ n) :=
  _root_.BGW.BranchingRandomWalk.ae_laplace_unbounded ha

end LaplaceReverseExit

/-- The ordinary walk from a nonnegative start enters the negative half-line. -/
private theorem ae_firstNegative_ne_top_laplace {a : ℝ} (ha : 0 < a)
    {x : ℝ} (_hx : 0 ≤ x) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      firstNegative (walkPositions x ξ) ≠ ⊤ := by
  filter_upwards [ae_laplace_unbounded ha] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.1 (-x)
  have hneg : walkPositions x ξ n < 0 := by
    simp only [walkPositions] at hn ⊢
    linarith
  intro htop
  have hno := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) n (Nat.zero_le n)
  exact hno hneg

/-- The Laplace strict lower undershoot at zero has exponential law of the same rate. The no-hit
fallback is zero and is null by centered nondegenerate recurrence. Twin:
`criticalDaryStepLaw_map_undershoot` and the binary sign-reversal identity. -/
theorem laplaceLaw_map_undershoot {a : ℝ} (ha : 0 < a) :
    (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)).map
      (fun ξ : ℕ → ℝ => firstNegativeUndershoot (walkPositions 0 ξ)) = expMeasure a := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let ν : ProbabilityMeasure ℝ := ⟨laplaceLaw a, laplaceLaw_probability ha⟩
  have hν : (ν : Measure ℝ) = volume.withDensity
      (fun u : ℝ => ENNReal.ofReal ((a / 2) * Real.exp (-a * |u|))) := rfl
  have hfin : ∀ᵐ ξ ∂(BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ := by
    rw [BGW.Probability.RealWalk.coe_iidLaw]
    exact ae_firstNegative_ne_top_laplace ha le_rfl
  have hmeas : Measurable (fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)) :=
    measurable_firstNegativeUndershoot_walkPositions 0
  have hmap := map_firstNegativeUndershoot_doubleExp_aux ν (a / 2) a 0
    (by positivity) ha hν le_rfl hfin hmeas
  rw [BGW.Probability.RealWalk.coe_iidLaw] at hmap
  exact hmap


/-- The totalized affine renewal weight of rate `a`: `1 + a*y` at nonnegative starts and zero at
negative starts. For `a > 0` it is the killed-harmonic Doob weight. Binary body twin:
`criticalPositiveWalkWeight`; its critical value agrees with stopped renewal. -/
def laplacePositiveWalkWeight (a y : ℝ) : ℝ :=
  if 0 ≤ y then 1 + a * y else 0

/-- The nonnegative-start affine equation. Twin: `LhutOcc.positiveWalkWeight_eq`. -/
theorem laplacePositiveWalkWeight_eq {a y : ℝ} (hy : 0 ≤ y) :
    laplacePositiveWalkWeight a y = 1 + a * y := by
  simp [laplacePositiveWalkWeight, hy]


/-- Public binary weight recovery at the critical Laplace rate. The proof uses the
stopped-renewal calculation on nonnegative starts and the two zero fallbacks below zero. -/
theorem criticalPositiveWalkWeight_eq_laplacePositiveWalkWeight (y : ℝ) :
    criticalPositiveWalkWeight y =
      laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt 2) y := by
  by_cases hy : 0 ≤ y
  · rw [LhutOcc.positiveWalkWeight_eq hy, laplacePositiveWalkWeight_eq hy]
    have h : 1 - sharedShiftCriticalTilt 2 = (1 + sharedShiftCriticalRate 2) / 2 := by
      linarith [sharedShiftCriticalTilt_eq 2]
    rw [h]
    ring
  · rw [LhutOcc.positiveWalkWeight_nonpos (lt_of_not_ge hy)]
    simp [laplacePositiveWalkWeight, hy]


/-- The affine weight is positive at nonnegative starts. Twin: `positiveWalkWeight_pos`. -/
theorem laplacePositiveWalkWeight_pos {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    0 < laplacePositiveWalkWeight a y := by
  rw [laplacePositiveWalkWeight_eq hy]
  positivity


/-- The affine weight is measurable. Twin: `measurable_positiveWalkWeight`. -/
theorem measurable_laplacePositiveWalkWeight (a : ℝ) :
    Measurable (laplacePositiveWalkWeight a) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) measurable_const


/-- The generic affine harmonic interface in its P1 predicate form, proved by unfolding the
weight in `isKilledHarmonic_laplaceLaw_affine`. -/
theorem isKilledHarmonic_laplacePositiveWalkWeight {a : ℝ} (ha : 0 < a) :
    IsKilledHarmonic (laplaceLaw a) (laplacePositiveWalkWeight a) := by
  unfold IsKilledHarmonic laplacePositiveWalkWeight
  exact isKilledHarmonic_laplaceLaw_affine ha

/-- A positive-walk transform exists from every nonnegative start. -/
theorem exists_laplacePositiveWalkTransform {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ Q : Measure (ℕ → ℝ),
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  exact exists_positiveWalkTransform (laplaceLaw a)
    (isKilledHarmonic_laplacePositiveWalkWeight ha) hx


/-- The distinguished zero-start positive-walk increment law. -/
def laplaceZeroStartPositiveWalkLaw {a : ℝ} (ha : 0 < a) : Measure (ℕ → ℝ) :=
  letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  Classical.choose (exists_laplacePositiveWalkTransform ha (le_refl 0))

/-- The distinguished zero-start law satisfies the affine positive transform. -/
theorem isPositiveWalkTransform_laplaceZeroStart {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a)
      (laplaceZeroStartPositiveWalkLaw ha) 0 := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  exact Classical.choose_spec (exists_laplacePositiveWalkTransform ha (le_refl 0))


/-- Finite histories determine a positive-walk transform uniquely. The proof tests bounded
measurable cylinder indicators, uses the cylinder π-system and measure uniqueness, and recovers
increments from successive path positions. This makes chosen zero-start laws comparable. -/
theorem isPositiveWalkTransform_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} {Q R : Measure (ℕ → ℝ)} {x : ℝ}
    (hQ : IsPositiveWalkTransform μ h Q x) (hR : IsPositiveWalkTransform μ h R x) :
    Q = R := by

  let _ : IsProbabilityMeasure Q := hQ.1
  let _ : IsProbabilityMeasure R := hR.1
  let W : (ℕ → ℝ) → (ℕ → ℝ) := walkPositions x
  have hW : Measurable W := Measurable.of_eval (measurable_walkPositions x)
  have hprefix (J : Finset ℕ) :
      (Q.map W).map J.restrict = (R.map W).map J.restrict := by
    let n := J.sup id
    let e : J → Fin (n + 1) := fun j =>
      ⟨j.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) j.2)⟩
    let c : C((Fin (n + 1) → ℝ), (J → ℝ)) :=
      ⟨fun V j => V (e j), by fun_prop⟩
    have hc : Measurable c := c.continuous.measurable
    have hcomp : J.restrict ∘ W = c ∘
        (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val) := by
      funext ξ j
      rfl
    have hp : Measurable
        (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val) :=
      Measurable.of_eval (fun i => measurable_walkPositions x i.val)
    have hrestr : Measurable (J.restrict : (ℕ → ℝ) → (J → ℝ)) :=
      Measurable.of_eval (fun j : J => measurable_pi_apply j.1)
    have hleft : (Q.map W).map J.restrict =
        (Q.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).map c := by
      rw [Measure.map_map hrestr hW, Measure.map_map hc hp, hcomp]
    have hright : (R.map W).map J.restrict =
        (R.map (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.val)).map c := by
      rw [Measure.map_map hrestr hW, Measure.map_map hc hp, hcomp]
    rw [hleft, hright]
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g := f.compContinuous c
    have hgmeas : Measurable g := g.continuous.measurable
    have hgb : ∃ C : ℝ, ∀ y, |g y| ≤ C :=
      ⟨‖g‖, fun y => by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y⟩
    have hQn := hQ.2 n g hgmeas hgb
    have hRn := hR.2 n g hgmeas hgb
    rw [integral_map hc.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map hc.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    calc
      _ = ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂Q :=
        integral_map hp.aemeasurable g.continuous.measurable.aestronglyMeasurable
      _ = _ := hQn
      _ = ∫ ξ, g (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂R := hRn.symm
      _ = _ := (integral_map hp.aemeasurable
        g.continuous.measurable.aestronglyMeasurable).symm
  have hmaps : Q.map W = R.map W := by
    let P : ∀ J : Finset ℕ, Measure (J → ℝ) := fun J => (Q.map W).map J.restrict
    apply IsProjectiveLimit.unique (P := P) (fun _ => rfl)
    intro J
    exact (hprefix J).symm
  let D : (ℕ → ℝ) → (ℕ → ℝ) := fun S n => S (n + 1) - S n
  have hD : Measurable D := Measurable.of_eval fun n =>
    (measurable_pi_apply (n + 1)).sub (measurable_pi_apply n)
  have hDW : D ∘ W = id := by
    funext ξ n
    simp [D, W, walkPositions_succ]
  calc
    Q = Q.map id := Measure.map_id.symm
    _ = Q.map (D ∘ W) := congrArg (Q.map ·) hDW.symm
    _ = (Q.map W).map D := (Measure.map_map hD hW).symm
    _ = (R.map W).map D := congrArg (Measure.map D) hmaps
    _ = R.map (D ∘ W) := Measure.map_map hD hW
    _ = R.map id := congrArg (R.map ·) hDW
    _ = R := Measure.map_id


/-- Public binary recovery of the positive-transform predicate. After rewriting with the step-law
and weight bridges, use `convert` for propositionally different `Classical` instances. -/
theorem isCriticalPositiveWalkTransform_iff_isPositiveWalkTransform
    (Q : Measure (ℕ → ℝ)) (x : ℝ) :
    letI : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt 2)) :=
      laplaceLaw_probability (sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by norm_num)))
    IsCriticalPositiveWalkTransform Q x ↔
      IsPositiveWalkTransform (laplaceLaw (1 - sharedShiftCriticalTilt 2))
        (laplacePositiveWalkWeight (1 - sharedShiftCriticalTilt 2)) Q x := by
  let _ : IsProbabilityMeasure (laplaceLaw (1 - sharedShiftCriticalTilt 2)) :=
    laplaceLaw_probability (sub_pos.mpr (sharedShiftCriticalTilt_lt_one (by norm_num)))
  constructor
  · intro h
    refine ⟨h.1, fun n g hg hgb => ?_⟩
    simpa only [← criticalBinaryStepLaw_eq_laplaceLaw,
      ← criticalPositiveWalkWeight_eq_laplacePositiveWalkWeight] using h.2 n g hg hgb
  · intro h
    refine ⟨h.1, fun n g hg hgb => ?_⟩
    simpa only [criticalBinaryStepLaw_eq_laplaceLaw,
      criticalPositiveWalkWeight_eq_laplacePositiveWalkWeight] using h.2 n g hg hgb


private theorem laplace_home_tendsto_historyMass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : ℕ) (S : Ω → ℕ → ℝ) :
    Tendsto (fun L : ℝ => (μ {ω | (K : ℕ∞) < firstStrictAbove L (S ω)}).toReal)
      atTop (𝓝 1) := by
  let s : ℝ → Set Ω := fun L => {ω | (K : ℕ∞) < firstStrictAbove L (S ω)}
  have hmono : Monotone s := by
    intro L₁ L₂ hLL ω h₁
    change (K : ℕ∞) < firstStrictAbove L₁ (S ω) at h₁
    change (K : ℕ∞) < firstStrictAbove L₂ (S ω)
    by_contra h₂
    have hτ₂ : firstStrictAbove L₂ (S ω) ≤ (K : ℕ∞) := le_of_not_gt h₂
    rw [firstStrictAbove_eq_hittingAfter] at hτ₂
    obtain ⟨n, hn, hnpos⟩ := MeasureTheory.hittingAfter_le_iff.mp hτ₂
    have hτ₁ : firstStrictAbove L₁ (S ω) ≤ (n : ℕ∞) := by
      rw [firstStrictAbove_eq_hittingAfter]
      exact MeasureTheory.hittingAfter_le_of_mem hn.1 (lt_of_le_of_lt hLL hnpos)
    apply (not_le_of_gt h₁)
    apply hτ₁.trans
    exact_mod_cast hn.2
  have hunion : (⋃ L, s L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    let L := 1 + ∑ k ∈ Finset.range (K + 1), |S ω k|
    have hLb (n : ℕ) (hn : n ≤ K) : S ω n ≤ L := by
      calc
        S ω n ≤ |S ω n| := le_abs_self _
        _ ≤ ∑ k ∈ Finset.range (K + 1), |S ω k| := by
          apply Finset.single_le_sum (fun i _ => abs_nonneg (S ω i))
          exact Finset.mem_range.mpr (by omega)
        _ ≤ L := by dsimp [L]; linarith
    have hgood : (K : ℕ∞) < firstStrictAbove L (S ω) := by
      by_contra hbad
      have hτ : firstStrictAbove L (S ω) ≤ (K : ℕ∞) := le_of_not_gt hbad
      rw [firstStrictAbove_eq_hittingAfter] at hτ
      obtain ⟨n, hn, hnpos⟩ := MeasureTheory.hittingAfter_le_iff.mp hτ
      have hnK : n ≤ K := by exact_mod_cast hn.2
      exact (not_le_of_gt hnpos) (hLb n hnK)
    exact Set.mem_iUnion.mpr ⟨L, hgood⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) (s := s) hmono
  rw [hunion, measure_univ] at ht
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (by simp)).2 ht

/-- The ordinary symmetric Laplace walk crosses every higher barrier almost surely.
Twin: `ae_firstStrictAbove_ne_top_ordinary`; `_hx` records the nonnegative-start domain. -/
@[nolint unusedArguments]
theorem ae_firstStrictAbove_ne_top_laplace_ordinary {a : ℝ} (ha : 0 < a)
    {x : ℝ} (_hx : 0 ≤ x) (L : ℝ) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a),
      firstStrictAbove L (walkPositions x ξ) ≠ ⊤ := by
  filter_upwards [ae_laplace_unbounded ha] with ξ hξ
  obtain ⟨n, hn⟩ := hξ.2 (L - x)
  have hpos : L < walkPositions x ξ n := by
    simp only [walkPositions] at hn ⊢
    linarith
  intro htop
  rw [firstStrictAbove_eq_hittingAfter] at htop
  have hno := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) n (Nat.zero_le n)
  exact hno hpos


/-- Positive transforms are supported on nonnegative canonical paths. -/
private theorem ae_laplacePositive_nonnegative {a : ℝ} (ha : 0 < a)
    {x : ℝ} (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) :
    ∀ᵐ ξ ∂Q, ∀ n : ℕ, 0 ≤ walkPositions x ξ n := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let _ : IsProbabilityMeasure Q := hQ.1
  apply ae_all_iff.2
  intro n
  let A : Set (Fin (n + 1) → ℝ) := {V | V (Fin.last n) < 0}
  let W : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun ξ i => walkPositions x ξ i.1
  let E : Set (ℕ → ℝ) := W ⁻¹' A
  have hA : MeasurableSet A := measurableSet_lt (measurable_pi_apply _) measurable_const
  have hW : Measurable W := Measurable.of_eval fun i => measurable_walkPositions x i.1
  have hE : MeasurableSet E := hW hA
  let g : (Fin (n + 1) → ℝ) → ℝ := A.indicator fun _ => 1
  have hg : Measurable g := measurable_one.indicator hA
  have hgb : ∃ C : ℝ, ∀ V, |g V| ≤ C := by
    refine ⟨1, fun V => ?_⟩
    by_cases hV : V ∈ A <;> simp [g, hV]
  have h := hQ.2 n g hg hgb
  have hleft : (fun ξ => g (W ξ)) = E.indicator (fun _ => (1 : ℝ)) := by
    funext ξ
    simp [g, E, Set.indicator]
  have hright : (fun ξ =>
      (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then
        laplacePositiveWalkWeight a (walkPositions x ξ n) else 0) * g (W ξ)) = 0 := by
    funext ξ
    by_cases hlast : walkPositions x ξ n < 0
    · have hnon : ¬ ∀ k ≤ n, 0 ≤ walkPositions x ξ k := by
        intro hall
        exact (not_le_of_gt hlast) (hall n le_rfl)
      simp [g, W, A, hlast, hnon]
    · simp [g, W, A, hlast]
  have hleftReal : (∫ ξ, g (W ξ) ∂Q) = Q.real E := by
    rw [hleft]
    exact integral_indicator_one hE
  have hreal : Q.real E = 0 := calc
    Q.real E = ∫ ξ, g (W ξ) ∂Q := hleftReal.symm
    _ = _ := h
    _ = 0 := by rw [hright]; simp
  have hzero : Q E = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top Q E)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ξ hξ
  exact le_of_not_gt hξ

/-- A positive-transform prefix confined to a strip is bounded by its ordinary mass. -/
private theorem laplacePositive_prefix_confined_le {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) {L C : ℝ} (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x)
    (hC0 : 0 ≤ C) (hC : ∀ y ∈ Set.Icc 0 L, laplacePositiveWalkWeight a y ≤ C) (n : ℕ) :
    let E := (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.1) ⁻¹'
      {V | ∀ i, V i ∈ Set.Icc 0 L}
    Q E ≤ ENNReal.ofReal (C / laplacePositiveWalkWeight a x) *
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) E := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let _ : IsProbabilityMeasure Q := hQ.1
  let P := Measure.infinitePi (fun _ : ℕ => laplaceLaw a)
  let A : Set (Fin (n + 1) → ℝ) := {V | ∀ i, V i ∈ Set.Icc 0 L}
  let W : (ℕ → ℝ) → (Fin (n + 1) → ℝ) := fun ξ i => walkPositions x ξ i.1
  let E : Set (ℕ → ℝ) := W ⁻¹' A
  have hA : MeasurableSet A := by
    dsimp only [A]
    rw [show {V : Fin (n + 1) → ℝ | ∀ i, V i ∈ Set.Icc 0 L} =
      ⋂ i : Fin (n + 1), {V | V i ∈ Set.Icc 0 L} from by ext; simp]
    exact MeasurableSet.iInter fun i => (measurableSet_Icc.preimage (measurable_pi_apply i))
  have hW : Measurable W := Measurable.of_eval fun i => measurable_walkPositions x i.1
  have hE : MeasurableSet E := hW hA
  let g : (Fin (n + 1) → ℝ) → ℝ := A.indicator fun _ => 1
  have hg : Measurable g := measurable_one.indicator hA
  have hgb : ∃ D : ℝ, ∀ V, |g V| ≤ D := by
    refine ⟨1, fun V => ?_⟩
    by_cases hV : V ∈ A <;> simp [g, hV]
  have h := hQ.2 n g hg hgb
  have hleft : (fun ξ => g (W ξ)) = E.indicator (fun _ => (1 : ℝ)) := by
    funext ξ
    simp [g, E, Set.indicator]
  have hright : (fun ξ =>
      (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then
        laplacePositiveWalkWeight a (walkPositions x ξ n) else 0) * g (W ξ)) =
      E.indicator (fun ξ => laplacePositiveWalkWeight a (walkPositions x ξ n)) := by
    funext ξ
    by_cases hEξ : ξ ∈ E
    · have hnon : ∀ k ≤ n, 0 ≤ walkPositions x ξ k := by
        intro k hk
        exact (hEξ ⟨k, by omega⟩).1
      have hWA : W ξ ∈ A := hEξ
      simp only [g, hWA, hEξ, Set.indicator_of_mem, mul_one]
      exact ite_eq_left hnon
    · have hWA : W ξ ∉ A := hEξ
      rw [show g (W ξ) = 0 from Set.indicator_of_notMem hWA _]
      rw [Set.indicator_of_notMem hEξ, mul_zero]
  have hleftReal : (∫ ξ, g (W ξ) ∂Q) = Q.real E := by
    rw [hleft]
    exact integral_indicator_one hE
  have hrightReal : (∫ ξ, (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then
      laplacePositiveWalkWeight a (walkPositions x ξ n) else 0) * g (W ξ) ∂P) =
      ∫ ξ in E, laplacePositiveWalkWeight a (walkPositions x ξ n) ∂P := by
    rw [hright]
    exact integral_indicator hE
  have hreal : Q.real E =
      (∫ ξ in E, laplacePositiveWalkWeight a (walkPositions x ξ n) ∂P) /
        laplacePositiveWalkWeight a x := calc
    Q.real E = ∫ ξ, g (W ξ) ∂Q := hleftReal.symm
    _ = _ := h
    _ = _ := congrArg (· / laplacePositiveWalkWeight a x) hrightReal
  have hm : Measurable (fun ξ => laplacePositiveWalkWeight a (walkPositions x ξ n)) :=
    (measurable_laplacePositiveWalkWeight a).comp (measurable_walkPositions x n)
  have hb : ∀ᵐ ξ ∂P.restrict E,
      ‖laplacePositiveWalkWeight a (walkPositions x ξ n)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hE] with ξ hξ
    have hy := hξ (Fin.last n)
    have hy' : 0 ≤ walkPositions x ξ n := hy.1
    have hnon : 0 ≤ laplacePositiveWalkWeight a (walkPositions x ξ n) := by
      rw [laplacePositiveWalkWeight_eq hy']
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnon]
    exact hC _ hy
  have hint : IntegrableOn (fun ξ => laplacePositiveWalkWeight a (walkPositions x ξ n)) E P :=
    IntegrableOn.of_bound (measure_lt_top _ _) hm.aestronglyMeasurable.restrict C hb
  have hInt : (∫ ξ in E, laplacePositiveWalkWeight a (walkPositions x ξ n) ∂P) ≤
      C * P.real E := by
    calc
      _ ≤ ∫ _ξ in E, C ∂P := by
        apply integral_mono_ae hint (integrable_const C)
        filter_upwards [hb, ae_restrict_mem hE] with ξ hbound hξ
        have hy' : 0 ≤ walkPositions x ξ n := (hξ (Fin.last n)).1
        have hnon : 0 ≤ laplacePositiveWalkWeight a (walkPositions x ξ n) := by
          rw [laplacePositiveWalkWeight_eq hy']
          positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnon] at hbound
        exact hbound
      _ = C * P.real E := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hreal_le : Q.real E ≤ (C / laplacePositiveWalkWeight a x) * P.real E := by
    rw [hreal, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hInt (laplacePositiveWalkWeight_pos ha hx).le
  change Q E ≤ ENNReal.ofReal (C / laplacePositiveWalkWeight a x) * P E
  calc
    Q E = ENNReal.ofReal (Q.real E) := (ENNReal.ofReal_toReal (measure_ne_top Q E)).symm
    _ ≤ ENNReal.ofReal ((C / laplacePositiveWalkWeight a x) * P.real E) :=
      ENNReal.ofReal_le_ofReal hreal_le
    _ = _ := by
      have hd : 0 ≤ C / laplacePositiveWalkWeight a x :=
        div_nonneg hC0 (laplacePositiveWalkWeight_pos ha hx).le
      rw [ENNReal.ofReal_mul hd, Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top P E)]

/-- A positive affine transform crosses every higher barrier almost surely.
Twin: `ae_firstStrictAbove_ne_top_positive`. -/
theorem ae_firstStrictAbove_ne_top_laplace_positive {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x)
    {L : ℝ} (hxL : x < L) :
    ∀ᵐ ξ ∂Q, firstStrictAbove L (walkPositions x ξ) ≠ ⊤ := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  let _ : IsProbabilityMeasure Q := hQ.1
  let P := Measure.infinitePi (fun _ : ℕ => laplaceLaw a)
  let E (n : ℕ) := (fun ξ => fun i : Fin (n + 1) => walkPositions x ξ i.1) ⁻¹'
    {V | ∀ i, V i ∈ Set.Icc 0 L}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    dsimp only [E]
    rw [show (fun ξ : ℕ → ℝ => fun i : Fin (n + 1) => walkPositions x ξ i.1) ⁻¹'
        {V | ∀ i, V i ∈ Set.Icc 0 L} =
      ⋂ i : Fin (n + 1), {ξ : ℕ → ℝ | walkPositions x ξ i.1 ∈ Set.Icc 0 L} from by
        ext; simp]
    exact MeasurableSet.iInter fun (i : Fin (n + 1)) =>
      (measurable_walkPositions x i.1) measurableSet_Icc
  obtain ⟨C, hC⟩ := (isKilledHarmonic_laplacePositiveWalkWeight ha).2.2.2.2 L
  have hC' (y : ℝ) (hy : y ∈ Set.Icc 0 L) : laplacePositiveWalkWeight a y ≤ C :=
    hC ⟨y, hy, rfl⟩
  have hL : 0 ≤ L := hx.trans hxL.le
  have hC0 : 0 ≤ C :=
    (laplacePositiveWalkWeight_pos ha (le_refl 0)).le.trans
      (hC' 0 ⟨le_rfl, hL⟩)
  have hbound (n : ℕ) : Q (E n) ≤
      ENNReal.ofReal (C / laplacePositiveWalkWeight a x) * P (E n) := by
    simpa only [E, P] using laplacePositive_prefix_confined_le ha hx Q hQ hC0 hC' n
  have hPnull : P (⋂ n, E n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_laplace_unbounded ha] with ξ hξ
    obtain ⟨n, hn⟩ := hξ.2 (L - x)
    have hn' : L < walkPositions x ξ n := by
      simp only [walkPositions] at hn ⊢
      linarith
    intro hmem
    exact (not_le_of_gt hn') ((Set.mem_iInter.mp hmem n) (Fin.last n)).2
  have hPanti : Antitone E := by
    intro m n hmn ξ hξ (i : Fin (m + 1))
    exact hξ ⟨i.1, by omega⟩
  have hPtend := tendsto_measure_iInter_atTop (μ := P) (s := E)
    (fun n => (hE n).nullMeasurableSet) hPanti ⟨0, measure_ne_top P (E 0)⟩
  rw [hPnull] at hPtend
  have hlim : Tendsto (fun n => ENNReal.ofReal (C / laplacePositiveWalkWeight a x) * P (E n))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hPtend
      (a := ENNReal.ofReal (C / laplacePositiveWalkWeight a x)) (Or.inr ENNReal.ofReal_ne_top)
  have hQnull : Q (⋂ n, E n) = 0 := by
    apply le_antisymm _ bot_le
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards with n
    exact (measure_mono (Set.iInter_subset E n)).trans (hbound n)
  filter_upwards [ae_laplacePositive_nonnegative ha Q hQ,
    measure_eq_zero_iff_ae_notMem.mp hQnull] with ξ hnon hnot
  obtain ⟨n, hn⟩ : ∃ n, ξ ∉ E n := by
    simpa only [Set.mem_iInter, not_forall] using hnot
  have hn' : ¬ ∀ i : Fin (n + 1), walkPositions x ξ i.1 ∈ Set.Icc 0 L := hn
  simp only [not_forall] at hn'
  obtain ⟨i, hi⟩ := hn'
  have hlt : L < walkPositions x ξ i.1 := by
    exact lt_of_not_ge fun hle => hi ⟨hnon i.1, hle⟩
  intro htop
  rw [firstStrictAbove_eq_hittingAfter] at htop
  have hno := (MeasureTheory.hittingAfter_eq_top_iff.mp htop) i.1 (Nat.zero_le _)
  exact hno hlt


/-- Ordinary strict-exit history mass tends to one. Twin:
`tendsto_strictAboveHistoryMass_ordinary`; `_hx` records the nonnegative-start domain. -/
@[nolint unusedArguments]
theorem tendsto_laplaceStrictAboveHistoryMass_ordinary {a : ℝ} (ha : 0 < a)
    {x : ℝ} (_hx : 0 ≤ x) (K : ℕ) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    Tendsto (fun L : ℝ => ((Measure.infinitePi (fun _ : ℕ => laplaceLaw a))
      (strictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  simpa only [strictAboveHistoryEvent_eq] using
    (laplace_home_tendsto_historyMass
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) K (walkPositions x))


/-- Positive-transform strict-exit history mass tends to one.
Twin: `tendsto_strictAboveHistoryMass_positive`; `_hx` records the nonnegative-start domain. -/
@[nolint unusedArguments]
theorem tendsto_laplaceStrictAboveHistoryMass_positive {a : ℝ} (ha : 0 < a)
    {x : ℝ} (_hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) (K : ℕ) :
    Tendsto (fun L : ℝ => (Q (strictAboveHistoryEvent L x K)).toReal) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure Q := hQ.1
  simpa only [strictAboveHistoryEvent_eq] using
    (laplace_home_tendsto_historyMass Q K (walkPositions x))


/-- Ordinary strict-exit history mass is eventually positive. -/
theorem eventually_laplaceStrictAboveHistoryMass_pos_ordinary {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∀ᶠ L : ℝ in atTop, 0 < ((Measure.infinitePi (fun _ : ℕ => laplaceLaw a))
      (strictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_laplaceStrictAboveHistoryMass_ordinary ha hx K)).1 0 zero_lt_one] with L hL
  exact hL


/-- Positive-transform strict-exit history mass is eventually positive. -/
theorem eventually_laplaceStrictAboveHistoryMass_pos_positive {a : ℝ} (ha : 0 < a)
    {x : ℝ} (hx : 0 ≤ x) (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) (K : ℕ) :
    ∀ᶠ L : ℝ in atTop, 0 < (Q (strictAboveHistoryEvent L x K)).toReal := by
  filter_upwards [(tendsto_order.1
    (tendsto_laplaceStrictAboveHistoryMass_positive ha hx Q hQ K)).1 0 zero_lt_one] with L hL
  exact hL


/-- The mean first strict ascending ladder height for the Laplace walk. For `a ≤ 0`, the zero
`infinitePi` fallback makes this junk value zero; a path with no strict ascent contributes height
zero. Positive-rate integrability and positivity fence its use as a denominator. Twin:
`criticalFirstLadderHeightMean`; the observable itself is law-free and reused. -/
def laplaceFirstLadderHeightMean (a : ℝ) : ℝ :=
  ∫ ξ, criticalFirstStrictAscendingLadderHeight ξ
    ∂Measure.infinitePi (fun _ : ℕ => laplaceLaw a)

/-- The first strict ascending ladder height is integrable.
Twin: `integrable_criticalFirstStrictAscendingLadderHeight`. -/
theorem integrable_laplaceFirstStrictAscendingLadderHeight {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    Integrable criticalFirstStrictAscendingLadderHeight
      (Measure.infinitePi (fun _ : ℕ => laplaceLaw a)) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  exact LaplaceReverseExit.integrable_firstLadder ha
    (laplaceLaw_map_neg a) (laplaceLaw_map_undershoot ha)


/-- The first strict ascending ladder-height mean is strictly positive.
Twin: `criticalFirstLadderHeightMean_pos`. -/
theorem laplaceFirstLadderHeightMean_pos {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    0 < laplaceFirstLadderHeightMean a := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  exact LaplaceReverseExit.firstLadderMean_pos ha
    (laplaceLaw_map_neg a) (laplaceLaw_map_undershoot ha)
    (ae_firstStrictAbove_ne_top_laplace_ordinary ha (le_refl 0) 0)


/-- The path law associated to the distinguished zero-start positive transform.
Twin: `criticalZeroStartPositivePathLaw`. -/
def laplaceZeroStartPositivePathLaw {a : ℝ} (ha : 0 < a) : Measure (ℕ → ℝ) :=
  (laplaceZeroStartPositiveWalkLaw ha).map (walkPositions 0)

/-- The distinguished path law is the position-path map of the chosen increment law. -/
theorem laplaceZeroStartPositivePathLaw_eq_map {a : ℝ} (ha : 0 < a) :
    laplaceZeroStartPositivePathLaw ha =
      (laplaceZeroStartPositiveWalkLaw ha).map (walkPositions 0) := by
  rfl


/-- Tanaka's identity identifies the last-minimum mean with the ladder-height mean.
Twin: `integral_criticalLastNewMinimumHeight`. -/
theorem integral_laplaceLastNewMinimumHeight {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∫ S, criticalLastNewMinimumHeight S ∂laplaceZeroStartPositivePathLaw ha =
      laplaceFirstLadderHeightMean a := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  unfold laplaceZeroStartPositivePathLaw laplaceFirstLadderHeightMean
  apply LaplaceReverseExit.integral_lastMinimum ha _
  · convert isPositiveWalkTransform_laplaceZeroStart ha using 1
    funext y
    rfl
  · exact laplaceLaw_map_neg a
  · exact laplaceLaw_map_undershoot ha
  · filter_upwards [ae_laplace_unbounded ha] with ξ hξ
    exact hξ.1 0


/-- The last-minimum height is integrable under the zero-start positive path law.
Twin: `integrable_criticalLastNewMinimumHeight`. -/
theorem integrable_laplaceLastNewMinimumHeight {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    Integrable criticalLastNewMinimumHeight (laplaceZeroStartPositivePathLaw ha) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  by_contra hnon
  have hzero := integral_undef hnon
  have hpos := laplaceFirstLadderHeightMean_pos ha
  rw [integral_laplaceLastNewMinimumHeight ha] at hzero
  exact hpos.ne' hzero



/-- Measurability of the law-free last-minimum height. -/
private theorem laplace_measurable_lastNewMinimumHeight :
    Measurable criticalLastNewMinimumHeight := by
  have hmeas : Measurable (fun S : ℕ → ℝ =>
      (reverseExitLimitObservation 0 (1, S)).1) :=
    measurable_fst.comp ((measurable_reverseExitLimitObservation 0).comp
      (measurable_const.prodMk measurable_id))
  simpa only [reverseExitLimitObservation_eq_height, one_mul] using hmeas

/-- Nonnegativity of the last-minimum height under a zero-start positive path law. -/
private theorem ae_laplaceLastHeight_nonneg {a : ℝ} (ha : 0 < a) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    0 ≤ᵐ[laplaceZeroStartPositivePathLaw ha] criticalLastNewMinimumHeight := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  have hpath : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  have hset : MeasurableSet {S : ℕ → ℝ | ∀ n, 0 ≤ S n} := by
    rw [show {S : ℕ → ℝ | ∀ n, 0 ≤ S n} = ⋂ n, {S : ℕ → ℝ | 0 ≤ S n} from by
      ext; simp]
    exact MeasurableSet.iInter fun n => measurableSet_le measurable_const (measurable_pi_apply n)
  have hnon : ∀ᵐ S ∂laplaceZeroStartPositivePathLaw ha, ∀ n, 0 ≤ S n := by
    rw [laplaceZeroStartPositivePathLaw, ae_map_iff hpath.aemeasurable hset]
    exact ae_laplacePositive_nonnegative ha _ (isPositiveWalkTransform_laplaceZeroStart ha)
  filter_upwards [hnon] with S hS
  exact hS (lastNewMinimumTime S)

/-- The zero-start positive path law biased by last-minimum height and normalized by the first
ladder-height mean. Twin: `criticalRenewalBiasedPathLaw`. -/
def laplaceRenewalBiasedPathLaw {a : ℝ} (ha : 0 < a) : Measure (ℕ → ℝ) :=
  (laplaceZeroStartPositivePathLaw ha).withDensity (fun S =>
    ENNReal.ofReal (criticalLastNewMinimumHeight S / laplaceFirstLadderHeightMean a))

/-- The normalized Laplace renewal-biased path law has mass one.
Twin: `criticalRenewalBiasedPathLaw_probability`. -/
theorem laplaceRenewalBiasedPathLaw_probability {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (laplaceRenewalBiasedPathLaw ha) := by
  have hnn := ae_laplaceLastHeight_nonneg ha
  have hmean := laplaceFirstLadderHeightMean_pos ha
  constructor
  unfold laplaceRenewalBiasedPathLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun S => criticalLastNewMinimumHeight S /
      laplaceFirstLadderHeightMean a) (laplaceZeroStartPositivePathLaw ha) :=
    (integrable_laplaceLastNewMinimumHeight ha).div_const _
  have hnonneg : 0 ≤ᵐ[laplaceZeroStartPositivePathLaw ha] fun S =>
      criticalLastNewMinimumHeight S / laplaceFirstLadderHeightMean a :=
    hnn.mono fun S hS => div_nonneg hS hmean.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_div,
    integral_laplaceLastNewMinimumHeight ha, div_self hmean.ne']
  exact ENNReal.ofReal_one


/-- Integral form of the normalized last-minimum-height bias. The binary theorem has the same
unused bounded-measurability guards; they record the domain of the corresponding binary interface.
Twin: `integral_criticalRenewalBiasedPathLaw`. -/
@[nolint unusedArguments]
theorem integral_laplaceRenewalBiasedPathLaw {a : ℝ} (ha : 0 < a)
    {F : (ℕ → ℝ) → ℝ} (_hF : Measurable F) (_hbound : ∃ C : ℝ, ∀ S, |F S| ≤ C) :
    ∫ S, F S ∂laplaceRenewalBiasedPathLaw ha =
      (∫ S, criticalLastNewMinimumHeight S * F S ∂laplaceZeroStartPositivePathLaw ha) /
        laplaceFirstLadderHeightMean a := by
  have hnn := ae_laplaceLastHeight_nonneg ha
  have hmean := laplaceFirstLadderHeightMean_pos ha
  have hd : Measurable (fun S => ENNReal.ofReal
      (criticalLastNewMinimumHeight S / laplaceFirstLadderHeightMean a)) :=
    ENNReal.measurable_ofReal.comp (laplace_measurable_lastNewMinimumHeight.div measurable_const)
  rw [laplaceRenewalBiasedPathLaw, integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun S => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ S, (criticalLastNewMinimumHeight S / laplaceFirstLadderHeightMean a) * F S
        ∂laplaceZeroStartPositivePathLaw ha := by
      apply integral_congr_ae
      filter_upwards [hnn] with S hS
      rw [ENNReal.toReal_ofReal (div_nonneg hS hmean.le)]
      rfl
    _ = ∫ S, (criticalLastNewMinimumHeight S * F S) / laplaceFirstLadderHeightMean a
        ∂laplaceZeroStartPositivePathLaw ha := by
      congr 1
      funext S
      ring
    _ = _ := by rw [integral_div]


/-! ## `LaplaceReverseExitPathLimit`: AHZ Lemma 4 and its common limit law. -/

end BGW.BranchingRandomWalk
