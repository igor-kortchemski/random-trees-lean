/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxMarkedSum
import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleLeaf
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxExitWeight

/-!
# The marked exit sum

The marked exit sum `F_L = Σ_{u ∈ H(L)} e^{ρ (V(u) - L)} D(desc_u)` weights each first strict upper
exit `u` of the barriers `0` and `L` by its exit configuration and marks it with the
derivative-martingale limit of its descendant field ([AidekonHuZindy2013], (7.20)--(7.23), in the
finite-`L` argument). Almost surely the exit configuration has finitely many
nonzero weights, each at least one, and `F_L` is finite. The stopping-line branching property
gives the Laplace transform of `F_L` as the expectation of the product, over the exits, of the
Laplace transforms of the mark law at the exit weights: conditionally on the exits the marks are
independent copies of `D`. The mark law is a probability law on `(0, ∞)` with the Cauchy tail
`t P(D > t) → 1 / ρ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryLeafTailAux

/-- The marked exit sum `F_L = Σ_u e^{ρ (V(u) - L)} D(desc_u)` over the first strict upper exits
`u`, with the marks clipped at zero. -/
private def criticalDaryMarkedExitSum (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (ω : ReproductionField) :
  ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (criticalDaryExitConfig d L x ω u) *
    ENNReal.ofReal (criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u))

/-- The marked exit sum is measurable. -/
private theorem measurable_criticalDaryMarkedExitSum (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) :
  Measurable (criticalDaryMarkedExitSum d hd L x) :=
  Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_criticalDaryExitConfig d L x)).ennreal_ofReal.mul
      (((measurable_criticalDaryDerivativeMartingaleLimit d hd).comp
        (measurable_criticalDescendantField u)).ennreal_ofReal)

/-- Every nonzero weight of the exit configuration is at least one. -/
private theorem one_le_criticalDaryExitConfig (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} {ω :
  ReproductionField} {u : Address}
    (h : criticalDaryExitConfig d L x ω u ≠ 0) : 1 ≤ criticalDaryExitConfig d L x ω u := by
  unfold criticalDaryExitConfig at h ⊢
  split_ifs with hu
  · exact Real.one_le_exp (mul_nonneg (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos.le
    (sub_nonneg.mpr hu.2.2.le))
  · rw [ite_eq_right hu] at h
    exact absurd rfl h

/-- For `0 ≤ x ≤ L`, the exit configuration has finite support almost surely. -/
private theorem ae_finite_support_criticalDaryExitConfig (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0
  ≤ x) (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      (Function.support (criticalDaryExitConfig d L x ω)).Finite := by
  have hfin : ∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)
    ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_criticalDaryExitWeight_le d hd hx hxL)
  filter_upwards [ae_lt_top (measurable_criticalDaryExitWeight d L x) hfin] with ω hω
  refine (ENNReal.finite_const_le_of_tsum_ne_top hω.ne one_ne_zero).subset fun u hu => ?_
  change 1 ≤ ENNReal.ofReal (criticalDaryExitConfig d L x ω u)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_criticalDaryExitConfig d hd hu)

/-- Unit weights: for `0 ≤ x ≤ L`, almost surely the exit configuration has finite support and
every nonzero weight is at least one. -/
private theorem ae_unitWeights_criticalDaryExitConfig (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0 ≤
  x) (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      (Function.support (criticalDaryExitConfig d L x ω)).Finite ∧
        ∀ u, criticalDaryExitConfig d L x ω u ≠ 0 → 1 ≤ criticalDaryExitConfig d L x ω u := by
  filter_upwards [ae_finite_support_criticalDaryExitConfig d hd hx hxL] with ω hω
  exact ⟨hω, fun u hu => one_le_criticalDaryExitConfig d hd hu⟩

/-- On a finitely supported exit configuration, the exit weight is the real sum of the weights. -/
private theorem criticalDaryExitWeight_eq_ofReal_tsum (d : ℕ) (_hd : 2 ≤ d) {L x : ℝ} {ω :
  ReproductionField}
    (hω : (Function.support (criticalDaryExitConfig d L x ω)).Finite) :
    criticalDaryExitWeight d L x ω = ENNReal.ofReal (∑' u, criticalDaryExitConfig d L x ω u) :=
  (ENNReal.ofReal_tsum_of_nonneg (criticalDaryExitConfig_nonneg d L x ω)
    (summable_of_hasFiniteSupport hω)).symm

/-- For `0 ≤ x ≤ L`, the marked exit sum is finite almost surely. -/
private theorem ae_criticalDaryMarkedExitSum_ne_top (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0 ≤ x)
  (hxL : x ≤ L) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), criticalDaryMarkedExitSum d hd L x ω ≠ ⊤ := by
  filter_upwards [ae_finite_support_criticalDaryExitConfig d hd hx hxL] with ω hω
  unfold criticalDaryMarkedExitSum
  rw [tsum_eq_sum (s := hω.toFinset) fun u hu => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
    rw [hu, ENNReal.ofReal_zero, zero_mul]]
  exact ENNReal.sum_ne_top.mpr fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top

/-! ## The mark law -/

/-- The law of the derivative-martingale limit is a probability measure. -/
private theorem isProbabilityMeasure_map_criticalDaryDerivativeMartingaleLimit
    (d : ℕ) (hd : 2 ≤ d) :
    IsProbabilityMeasure ((fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
      (criticalDaryDerivativeMartingaleLimit d hd)) :=
  inferInstance

/-- The mark law charges no negative value. -/
private theorem map_criticalDaryDerivativeMartingaleLimit_Iio_zero
    (d : ℕ) (hd : 2 ≤ d) :
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (criticalDaryDerivativeMartingaleLimit d
      hd) (Iio 0) = 0 := by
  rw [Measure.map_apply (measurable_criticalDaryDerivativeMartingaleLimit d hd) measurableSet_Iio]
  refine measure_mono_null (fun ω (hω : criticalDaryDerivativeMartingaleLimit d hd ω < 0) => ?_)
    (ae_iff.mp (ae_criticalDaryDerivativeMartingaleLimit_pos d hd))
  exact not_lt.mpr hω.le

/-! ## The Laplace transform of the marked exit sum -/

/-- The Laplace transform of the clipped mark at weight `y ≥ 0`, as an integral over the mark
law. -/
private theorem daryLeafTail_lintegral_exp_mark (d : ℕ) (hd : 2 ≤ d) {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (-(r * y * max (criticalDaryDerivativeMartingaleLimit d hd
      ω') 0)))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) =
      ENNReal.ofReal (∫ g, Real.exp (-(r * y * g))
        ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
          (criticalDaryDerivativeMartingaleLimit d hd)) := by
  have hD := measurable_criticalDaryDerivativeMartingaleLimit d hd
  rw [integral_map hD.aemeasurable
    (by fun_prop : Continuous fun g : ℝ => Real.exp (-(r * y * g))).aestronglyMeasurable]
  have hae : (fun ω' => Real.exp (-(r * y * criticalDaryDerivativeMartingaleLimit d hd ω'))) =ᵐ[
      fieldLaw (sharedShiftCriticalDaryLaw d hd)]
      fun ω' => Real.exp (-(r * y * max (criticalDaryDerivativeMartingaleLimit d hd ω') 0)) := by
    filter_upwards [ae_criticalDaryDerivativeMartingaleLimit_pos d hd] with ω' hω'
    rw [max_eq_left hω'.le]
  rw [integral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal]
  · refine (integrable_const (1 : ℝ)).mono
      (by fun_prop : Measurable fun ω' =>
        Real.exp (-(r * y * max (criticalDaryDerivativeMartingaleLimit d hd ω')
          0))).aestronglyMeasurable
      (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hr hy) (le_max_right _ _)))
  · exact ae_of_all _ fun _ => Real.exp_nonneg _

open scoped Classical in
/-- The stopping-line branching property in Laplace form: for `0 ≤ x ≤ L` and `r > 0`, the
Laplace transform of the marked exit sum is the expectation of the product, over the exits, of
the Laplace transforms of the mark law at the exit weights (the infimum of the finite partial
products; each factor is one off the exits). -/
private theorem lintegral_exp_neg_criticalDaryMarkedExitSum (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx
  : 0 ≤ x) (hxL : x ≤ L) {r : ℝ}
    (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (criticalDaryMarkedExitSum d hd L x ω).toReal)))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) =
      ∫⁻ ω, ⨅ F : Finset Address, ∏ u ∈ F, ENNReal.ofReal
        (∫ g, Real.exp (-(r * criticalDaryExitConfig d L x ω u * g))
          ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
            (criticalDaryDerivativeMartingaleLimit d hd))
        ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  set D := criticalDaryDerivativeMartingaleLimit d hd
  let φ : ℝ → ReproductionField → ℝ≥0∞ := fun t ω' =>
    ENNReal.ofReal (Real.exp (-(r * Real.exp (sharedShiftCriticalTilt d * (t - L)) * max (D ω') 0)))
  have hφ : Measurable (Function.uncurry φ) := by
    have hDm : Measurable D := measurable_criticalDaryDerivativeMartingaleLimit d hd
    change Measurable fun p : ℝ × ReproductionField =>
      ENNReal.ofReal (Real.exp (-(r * Real.exp (sharedShiftCriticalTilt d * (p.1 - L)) *
        max (D p.2) 0)))
    fun_prop
  have hφ1 (t : ℝ) (ω' : ReproductionField) : φ t ω' ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    exact mul_nonneg (mul_nonneg hr.le (Real.exp_nonneg _)) (le_max_right _ _)
  -- the factor attached to an address
  have hfac (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
        else 1) =
        ENNReal.ofReal (Real.exp (-(r * (ENNReal.ofReal (criticalDaryExitConfig d L x ω v) *
          ENNReal.ofReal (D (criticalDescendantField ω v))).toReal))) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, criticalDaryExitConfig, ite_eq_left hv, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal']
      simp only [φ, mul_assoc]
    · rw [ite_eq_right hv, criticalDaryExitConfig, ite_eq_right hv]
      simp
  -- step A: pointwise identity on the almost-sure finite-support event
  have hA : (fun ω => ENNReal.ofReal (Real.exp (-(r * (criticalDaryMarkedExitSum d hd L x
    ω).toReal)))) =ᵐ[
      fieldLaw (sharedShiftCriticalDaryLaw d hd)] fun ω => ⨅ S : Finset Address, ∏ v ∈ S,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) := by
    filter_upwards [ae_finite_support_criticalDaryExitConfig d hd hx hxL] with ω hω
    set T := hω.toFinset
    have hzero (v : Address) (hv : v ∉ T) : criticalDaryExitConfig d L x ω v = 0 := by
      rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hv
    have hfac1 (v : Address) (hv : v ∉ T) :
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) = 1 := by
      rw [hfac, hzero v hv]
      simp
    have hle1 (v : Address) :
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) ≤ 1 := by
      split_ifs
      · exact hφ1 _ _
      · exact le_rfl
    have hinf : (⨅ S : Finset Address, ∏ v ∈ S,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1)) = ∏ v ∈ T,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) := by
      refine le_antisymm (iInf_le _ T) (le_iInf fun S => ?_)
      calc ∏ v ∈ T, (if ω ∈ upperExitEvent L x v then
            φ (position x ω v) (criticalDescendantField ω v) else 1)
          = ∏ v ∈ S ∪ T, (if ω ∈ upperExitEvent L x v then
            φ (position x ω v) (criticalDescendantField ω v) else 1) :=
            Finset.prod_subset Finset.subset_union_right fun v _ hv => hfac1 v hv
        _ ≤ _ := Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
            fun v _ _ => hle1 v
    rw [hinf]
    simp_rw [hfac]
    have hsum : criticalDaryMarkedExitSum d hd L x ω = ∑ v ∈ T, ENNReal.ofReal
      (criticalDaryExitConfig d L x ω v) *
        ENNReal.ofReal (D (criticalDescendantField ω v)) := by
      unfold criticalDaryMarkedExitSum
      exact tsum_eq_sum fun v hv => by rw [hzero v hv, ENNReal.ofReal_zero, zero_mul]
    rw [hsum, ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun v _ => Real.exp_nonneg _]
  -- step B: the averaged factors are the Laplace transforms of the mark law
  have hB (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then
        ∫⁻ ω', φ (position x ω v) ω' ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) else 1) =
        ENNReal.ofReal (∫ g, Real.exp (-(r * criticalDaryExitConfig d L x ω v * g))
          ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).map
            (criticalDaryDerivativeMartingaleLimit d hd)) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, criticalDaryExitConfig, ite_eq_left hv]
      exact daryLeafTail_lintegral_exp_mark d hd hr.le (Real.exp_nonneg _)
    · rw [ite_eq_right hv, criticalDaryExitConfig, ite_eq_right hv]
      simp
  rw [lintegral_congr_ae hA, lintegral_iInf_prod_upperExit_descendant_general
    (sharedShiftCriticalDaryLaw d hd) L x hφ hφ1]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext S
  exact Finset.prod_congr rfl fun v _ => hB ω v


/-! ## Inputs for the uniform convolution at finite `L`

The configuration law `ν_L = (P|_{H(L) > 0}) ∘ (criticalDaryExitConfig d L x)⁻¹` carries unit
  weights almost
surely; its total mass is `P(H(L) > 0)`, its mean total weight is `E W_L`, and its second
moment of the total weight is at most `E W_L²`. A uniform second moment makes
`w (1 + log (1 + w))` uniformly integrable. -/

/-- Unit weights for the configuration law: for `0 ≤ x ≤ L` and every event `H`, almost every
configuration under `(P|_H) ∘ (criticalDaryExitConfig d L x)⁻¹` has finite support and nonzero
  weights at least
one. -/
private theorem ae_map_unitWeights_criticalDaryExitConfig (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx :
  0 ≤ x) (hxL : x ≤ L)
    (H : Set ReproductionField) :
    ∀ᵐ y ∂((fieldLaw (sharedShiftCriticalDaryLaw d hd)).restrict H).map (criticalDaryExitConfig
      d L x),
      (Function.support y).Finite ∧ ∀ u, y u ≠ 0 → 1 ≤ y u := by
  rw [ae_map_iff (measurable_criticalDaryExitConfig d L x).aemeasurable
    measurableSet_setOf_finite_support_one_le]
  exact ae_restrict_of_ae (ae_unitWeights_criticalDaryExitConfig d hd hx hxL)

/-- The total mass of the configuration law is `P(H)`. -/
private theorem map_restrict_criticalDaryExitConfig_univ (d : ℕ) (hd : 2 ≤ d) (L x : ℝ) (H :
  Set ReproductionField) :
    ((fieldLaw (sharedShiftCriticalDaryLaw d hd)).restrict H).map (criticalDaryExitConfig d L
      x) univ =
      fieldLaw (sharedShiftCriticalDaryLaw d hd) H := by
  rw [Measure.map_apply (measurable_criticalDaryExitConfig d L x) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

private theorem daryLeafTail_measurable_tsum_config :
    Measurable fun y : Address → ℝ => ∑' u, y u :=
  Measurable.tsum fun u => measurable_pi_apply u

/-- The second moment of the total weight under the configuration law is at most `E W_L²`. -/
private theorem lintegral_map_criticalDaryExitConfig_sq_le (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx :
  0 ≤ x) (hxL : x ≤ L)
    (H : Set ReproductionField) :
    ∫⁻ y, ENNReal.ofReal ((∑' u, y u) ^ 2)
        ∂((fieldLaw (sharedShiftCriticalDaryLaw d hd)).restrict H).map (criticalDaryExitConfig
          d L x) ≤
      ∫⁻ ω, criticalDaryExitWeight d L x ω ^ 2 ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  rw [lintegral_map (daryLeafTail_measurable_tsum_config.pow_const 2).ennreal_ofReal
    (measurable_criticalDaryExitConfig d L x)]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [ae_finite_support_criticalDaryExitConfig d hd hx hxL] with ω hω
  rw [criticalDaryExitWeight_eq_ofReal_tsum d hd hω, ← ENNReal.ofReal_pow
    (tsum_nonneg (criticalDaryExitConfig_nonneg d L x ω))]

/-- Off the hitting event the exit weight vanishes. -/
private theorem criticalDaryExitWeight_eq_zero_of_absorbedAtLevel_eq_zero (d : ℕ) (_hd : 2 ≤ d)
  {L x : ℝ} {ω : ReproductionField}
    (hω : absorbedAtLevel L x ω = 0) : criticalDaryExitWeight d L x ω = 0 := by
  rw [absorbedAtLevel_eq_tsum_indicator, ENNReal.tsum_eq_zero] at hω
  unfold criticalDaryExitWeight
  refine ENNReal.tsum_eq_zero.mpr fun u => ?_
  have hu : ω ∉ upperExitEvent L x u := fun h => by
    have := hω u
    rw [Set.indicator_of_mem h, Pi.one_apply] at this
    exact one_ne_zero this
  rw [criticalDaryExitConfig, ite_eq_right hu, ENNReal.ofReal_zero]

/-- The mean total weight under the configuration law restricted to the hitting event is
`E W_L`. -/
private theorem integral_map_criticalDaryExitConfig_tsum (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0
  ≤ x) (hxL : x ≤ L) :
    ∫ y, ∑' u, y u ∂((fieldLaw (sharedShiftCriticalDaryLaw d hd)).restrict
        {ω | absorbedAtLevel L x ω ≠ 0}).map (criticalDaryExitConfig d L x) =
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal
        := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set H := {ω | absorbedAtLevel L x ω ≠ 0}
  have hHm : MeasurableSet H := by
    have hm : Measurable (fun ω : ReproductionField => absorbedAtLevel L x ω) := by
      have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
        measurable_const.prodMk measurable_id
      simpa only [Function.comp_def] using (measurable_absorbedAtLevel L).comp hp
    exact (measurableSet_singleton 0).compl.preimage hm
  rw [integral_map (measurable_criticalDaryExitConfig d L x).aemeasurable
    daryLeafTail_measurable_tsum_config.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => tsum_nonneg
      (criticalDaryExitConfig_nonneg d L x ω))
      ((daryLeafTail_measurable_tsum_config.comp (measurable_criticalDaryExitConfig d L
        x)).aestronglyMeasurable)]
  congr 1
  have hcongr : (fun ω => ENNReal.ofReal (∑' u, criticalDaryExitConfig d L x ω u)) =ᵐ[P.restrict H]
      criticalDaryExitWeight d L x := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_finite_support_criticalDaryExitConfig d hd hx hxL] with ω hω
    exact (criticalDaryExitWeight_eq_ofReal_tsum d hd hω).symm
  rw [lintegral_congr_ae hcongr, ← lintegral_add_compl (μ := P) _ hHm]
  have hzero : ∫⁻ ω in Hᶜ, criticalDaryExitWeight d L x ω ∂P = 0 := by
    refine setLIntegral_eq_zero_iff hHm.compl (measurable_criticalDaryExitWeight d L x) |>.mpr ?_
    refine ae_of_all _ fun ω hω => ?_
    have h : absorbedAtLevel L x ω = 0 := by
      simpa [H] using hω
    exact criticalDaryExitWeight_eq_zero_of_absorbedAtLevel_eq_zero d hd h
  rw [hzero, add_zero]


end BGW.BranchingRandomWalk
