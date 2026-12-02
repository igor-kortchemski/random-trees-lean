/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitBase
public import BGW.Probability.OneLargeJump.CauchyMarkedSum
import BGW.BranchingRandomWalk.UpperExitIndependence
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitMoments

/-!
# The marked exit sum as a mixture of marked sums

Implementation helpers for the subcritical fixed-start AHZ asymptotic. Almost surely the exit
configuration `y_u = exp (ρ₋ (V(u) - L))` has finitely many nonzero weights, each at least one.
The stopping-line branching property gives the Laplace transform of the marked exit sum
`F_L = Σ_u y_u R_u` as the expectation of the product over the exits of the Laplace transforms of
the Liu law at the exit weights; hence `P(F_L > t)` is the average over the configuration law
`ν_L = P ∘ (y)⁻¹` of the tail of a weighted sum of independent Liu limits ([AidekonHuZindy2013],
Lemma 22 in the finite-barrier formulation of `CriticalFixedStartAHZAuxMarkedSum`).
The Liu law has the tail `t^{ρ₊/ρ₋} P(R > t) → H` ((8.18)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite BGW.Probability.OneLargeJump

/-! ## The configuration and the mark law -/

/-- The Liu limit is measurable. -/
private theorem measurable_subcriticalLiuLimit (d : ℕ) (lam : ℝ) :
    Measurable (subcriticalLiuLimit d lam) :=
  measurable_additiveMartingaleLimit _

/-- Almost surely the exit configuration has finite support. -/
theorem ae_finite_support_subExitConfig (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      (Function.support (subExitConfig (sharedShiftRhoMinus d lam) L x ω)).Finite := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hfin : ∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω
      ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_subExitWeight_le' d hd lam hlam hsub L x)
  filter_upwards [ae_lt_top (measurable_subExitWeight _ L x) hfin] with ω hω
  refine (ENNReal.finite_const_le_of_tsum_ne_top hω.ne one_ne_zero).subset fun u hu => ?_
  change 1 ≤ ENNReal.ofReal (subExitConfig (sharedShiftRhoMinus d lam) L x ω u)
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_subExitConfig hr0.le hu)

/-- Almost surely the exit configuration has unit weights. -/
theorem ae_unitWeights_subExitConfig (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      UnitWeights (subExitConfig (sharedShiftRhoMinus d lam) L x ω) := by
  obtain ⟨hr0, -, -, -, -⟩ := subcriticalDary_roots d hd hlam hsub
  filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub L x] with ω hω
  exact ⟨hω, fun u hu => one_le_subExitConfig hr0.le hu⟩

/-- Almost surely the marked exit sum is finite. -/
private theorem ae_subMarkedExitSum_ne_top (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub),
      subMarkedExitSum d lam L x ω ≠ ⊤ := by
  filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub L x] with ω hω
  unfold subMarkedExitSum
  rw [tsum_eq_sum (s := hω.toFinset) fun u hu => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hu
    rw [hu, ENNReal.ofReal_zero, zero_mul]]
  exact ENNReal.sum_ne_top.mpr fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top

/-- The Liu law charges no negative value. -/
private theorem map_subcriticalLiuLimit_Iio_zero (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
      (subcriticalLiuLimit d lam) (Iio 0) = 0 := by
  rw [Measure.map_apply (measurable_subcriticalLiuLimit d lam) measurableSet_Iio]
  refine measure_mono_null (fun ω (hω : subcriticalLiuLimit d lam ω < 0) => ?_)
    (ae_iff.mp (ae_subcriticalLiuLimit_nonneg d hd lam hlam hsub))
  exact not_le.mpr hω

/-- Liu's tail for the Liu law: `t^{ρ₊/ρ₋} P(R > t) → H`. -/
theorem tendsto_rpow_mul_map_subcriticalLiuLimit_Ioi (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    Tendsto (fun t : ℝ => t ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      ((fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
        (subcriticalLiuLimit d lam)).real (Ioi t))
      atTop (𝓝 (subcriticalLiuConstant d hd lam hlam hsub)) := by
  refine (tendsto_rpow_mul_subcriticalLiuLimit_tail d hd lam hlam hsub).congr fun t => ?_
  rw [map_measureReal_apply (measurable_subcriticalLiuLimit d lam) measurableSet_Ioi]
  rfl

/-! ## The Laplace transform of the marked exit sum -/

private theorem lintegral_exp_liu_mark (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) {r y : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    ∫⁻ ω', ENNReal.ofReal (Real.exp (-(r * y * max (subcriticalLiuLimit d lam ω') 0)))
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ENNReal.ofReal (∫ g, Real.exp (-(r * y * g))
        ∂(fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
          (subcriticalLiuLimit d lam)) := by
  have hW := measurable_subcriticalLiuLimit d lam
  rw [integral_map hW.aemeasurable
    (by fun_prop : Continuous fun g : ℝ => Real.exp (-(r * y * g))).aestronglyMeasurable]
  have hae : (fun ω' => Real.exp (-(r * y * subcriticalLiuLimit d lam ω'))) =ᵐ[
      fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)]
      fun ω' => Real.exp (-(r * y * max (subcriticalLiuLimit d lam ω') 0)) := by
    filter_upwards [ae_subcriticalLiuLimit_nonneg d hd lam hlam hsub] with ω' hω'
    rw [max_eq_left hω']
  rw [integral_congr_ae hae, ofReal_integral_eq_lintegral_ofReal]
  · refine (integrable_const (1 : ℝ)).mono
      ((by fun_prop : Continuous fun g : ℝ => Real.exp (-(r * y * max g 0))).measurable.comp
        hW).aestronglyMeasurable (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), norm_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (mul_nonneg hr hy) (le_max_right _ _)))
  · exact ae_of_all _ fun _ => Real.exp_nonneg _

open scoped Classical in
/-- The stopping-line branching property in Laplace form for the marked exit sum. -/
private theorem lintegral_exp_neg_subMarkedExitSum (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-(r * (subMarkedExitSum d lam L x ω).toReal)))
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) =
      ∫⁻ ω, ⨅ F : Finset Address, ∏ u ∈ F, ENNReal.ofReal
        (∫ g, Real.exp (-(r * subExitConfig (sharedShiftRhoMinus d lam) L x ω u * g))
          ∂(fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
            (subcriticalLiuLimit d lam))
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) := by
  set P := fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
  set W := subcriticalLiuLimit d lam
  set ρ := sharedShiftRhoMinus d lam
  let φ : ℝ → ReproductionField → ℝ≥0∞ := fun t ω' =>
    ENNReal.ofReal (Real.exp (-(r * Real.exp (ρ * (t - L)) * max (W ω') 0)))
  have hφ : Measurable (Function.uncurry φ) := by
    have hWm : Measurable W := measurable_subcriticalLiuLimit d lam
    change Measurable fun p : ℝ × ReproductionField =>
      ENNReal.ofReal (Real.exp (-(r * Real.exp (ρ * (p.1 - L)) * max (W p.2) 0)))
    fun_prop
  have hφ1 (t : ℝ) (ω' : ReproductionField) : φ t ω' ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_))
    exact mul_nonneg (mul_nonneg hr.le (Real.exp_nonneg _)) (le_max_right _ _)
  have hfac (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
        else 1) =
        ENNReal.ofReal (Real.exp (-(r * (ENNReal.ofReal (subExitConfig ρ L x ω v) *
          ENNReal.ofReal (W (criticalDescendantField ω v))).toReal))) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, subExitConfig_of_mem hv, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_ofReal']
      simp only [φ, mul_assoc]
    · rw [ite_eq_right hv, subExitConfig_of_not_mem hv]
      simp
  have hA : (fun ω => ENNReal.ofReal (Real.exp (-(r * (subMarkedExitSum d lam L x ω).toReal))))
      =ᵐ[P] fun ω => ⨅ S : Finset Address, ∏ v ∈ S,
        (if ω ∈ upperExitEvent L x v then φ (position x ω v) (criticalDescendantField ω v)
          else 1) := by
    filter_upwards [ae_finite_support_subExitConfig d hd lam hlam hsub L x] with ω hω
    set T := hω.toFinset
    have hzero (v : Address) (hv : v ∉ T) : subExitConfig ρ L x ω v = 0 := by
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
    have hsum : subMarkedExitSum d lam L x ω = ∑ v ∈ T, ENNReal.ofReal (subExitConfig ρ L x ω v) *
        ENNReal.ofReal (W (criticalDescendantField ω v)) := by
      unfold subMarkedExitSum
      exact tsum_eq_sum fun v hv => by rw [hzero v hv, ENNReal.ofReal_zero, zero_mul]
    rw [hsum, ENNReal.toReal_sum fun v _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun v _ => Real.exp_nonneg _]
  have hB (ω : ReproductionField) (v : Address) :
      (if ω ∈ upperExitEvent L x v then ∫⁻ ω', φ (position x ω v) ω' ∂P else 1) =
        ENNReal.ofReal (∫ g, Real.exp (-(r * subExitConfig ρ L x ω v * g)) ∂P.map W) := by
    by_cases hv : ω ∈ upperExitEvent L x v
    · rw [ite_eq_left hv, subExitConfig_of_mem hv]
      exact lintegral_exp_liu_mark d hd lam hlam hsub hr.le (Real.exp_nonneg _)
    · rw [ite_eq_right hv, subExitConfig_of_not_mem hv]
      simp
  rw [lintegral_congr_ae hA, lintegral_iInf_prod_upperExit_descendant_general
    (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) L x hφ hφ1]
  refine lintegral_congr fun ω => ?_
  congr 1
  funext S
  exact Finset.prod_congr rfl fun v _ => hB ω v

/-! ## The mixture identity -/

/-- The strict tail of the marked exit sum is the expected marked-sum tail of independent Liu
limits with the exit configuration as weights. -/
private theorem measure_lt_subMarkedExitSum_eq (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (L x s : ℝ) :
    fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | ENNReal.ofReal s < subMarkedExitSum d lam L x ω} =
      ∫⁻ ω, ENNReal.ofReal (weightedMarkTail
        ((fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
          (subcriticalLiuLimit d lam))
        (subExitConfig (sharedShiftRhoMinus d lam) L x ω) s)
        ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) :=
  measure_lt_eq_lintegral_weightedMarkTail_of_laplace _
    (map_subcriticalLiuLimit_Iio_zero d hd lam hlam hsub)
    (measurable_subMarkedExitSum d lam L x)
    (ae_subMarkedExitSum_ne_top d hd lam hlam hsub L x) (measurable_subExitConfig _ L x)
    (ae_unitWeights_subExitConfig d hd lam hlam hsub L x)
    (fun _ hr => lintegral_exp_neg_subMarkedExitSum d hd lam hlam hsub L x hr) s

/-- The real form of the mixture identity on the configuration law `ν_L = P ∘ (y)⁻¹`. -/
theorem measureReal_lt_subMarkedExitSum_eq_integral (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (L x s : ℝ) :
    (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)
        {ω | ENNReal.ofReal s < subMarkedExitSum d lam L x ω}).toReal =
      ∫ y, weightedMarkTail
        ((fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
          (subcriticalLiuLimit d lam)) y s
        ∂(fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
          (subExitConfig (sharedShiftRhoMinus d lam) L x) := by
  set γ := (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)).map
    (subcriticalLiuLimit d lam)
  have hT : Measurable (fun y : Address → ℝ => weightedMarkTail γ y s) :=
    measurable_weightedMarkTail γ s
  rw [measure_lt_subMarkedExitSum_eq d hd lam hlam hsub L x s,
    ← lintegral_map hT.ennreal_ofReal (measurable_subExitConfig _ L x),
    integral_eq_lintegral_of_nonneg_ae (f := fun y => weightedMarkTail γ y s)
      (ae_of_all _ fun y => measureReal_nonneg) hT.aestronglyMeasurable]

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
