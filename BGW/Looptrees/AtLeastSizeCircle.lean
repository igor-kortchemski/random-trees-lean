/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeTailConditioning
public import BGW.Looptrees.FiniteTreeDecode
public import BGW.LocallyFinite.Normalization
public import BGW.LocallyFinite.SurvivalBridges
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.ConditionalProbability

/-!
# At-least-size conditioning and the Pareto upper tail

The finite plane-tree law is the pushforward of the tail-conditioned BGW law under the shared
finite decoder. Positive conditioning mass and almost-sure finiteness exclude both totalization
fallbacks almost surely. The Pareto adapter gives `P(J ≥ x) = (γ / x) ^ β` for `x ≥ γ`; in
[KortchemskiRichier2020], Theorem 1.1, `γ = 1 - m_μ` and `β > 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Classical

attribute [local instance] planeTreeMeasurableSpace

namespace BGW.StableTrees.DiscreteForest

/-- For mean at most one and an offspring law other than `δ₁`, tail-conditioned trees are almost
surely finite. The Dirac leaf on a null conditioning event is finite as well. -/
theorem ae_finiteVertices_tailTreeLaw (μ : PMF ℕ)
    (hm : BGW.LocallyFinite.offspringMean μ.toMeasure ≤ 1) (hne : μ 1 ≠ 1) (n : ℕ) :
    ∀ᵐ T ∂(tailTreeLaw μ n).toMeasure, BGW.LocallyFinite.FiniteVertices T := by
  by_cases hMass : BGW.LocallyFinite.bienaymeLaw μ.toMeasure
      (Attraction.sizeGeEvent n) = 0
  · have hLeaf : (tailTreeLaw μ n).toMeasure =
        Measure.dirac BGW.LocallyFinite.leaf := by
      simp [tailTreeLaw, hMass]
    rw [hLeaf, ae_dirac_iff BGW.LocallyFinite.measurableSet_finiteVertices]
    exact (BGW.LocallyFinite.exists_toLocallyFinite_iff BGW.LocallyFinite.leaf).mp
      ⟨PlaneTree.leaf, PlaneTree.toLocallyFinite_leaf⟩
  · rw [tailTreeLaw_toMeasure μ n hMass]
    exact cond_absolutelyContinuous.ae_le
      (BGW.LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hm (by
        rwa [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]))

end BGW.StableTrees.DiscreteForest

namespace BGW.Looptrees

open BGW.StableTrees.DiscreteForest

/-- Decode the existing tail-conditioned BGW law using the local `planeTreeMeasurableSpace`.
On a null conditioning event the input is Dirac at the locally finite leaf. Every non-finite input
decodes to `PlaneTree.leaf`; neither leaf value is a finite-size assertion. -/
noncomputable def tailPlaneTreeLaw (μ : PMF ℕ) (n : ℕ) : ProbabilityMeasure PlaneTree :=
  (tailTreeLaw μ n).map finiteTreeOrLeaf

/-- With positive conditioning mass and almost-sure finiteness of the unconditioned BGW law, the
decoded tree almost surely has size at least the conditioning threshold. Neither totalization
fallback appears on this almost-sure set. -/
theorem ae_tailPlaneTreeLaw_sizeGe (μ : PMF ℕ) (n : ℕ)
    (hMass : BGW.LocallyFinite.bienaymeLaw μ.toMeasure
      (StableTrees.Attraction.sizeGeEvent n) ≠ 0)
    (hFinite : ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw μ.toMeasure,
      BGW.LocallyFinite.FiniteVertices T) :
    ∀ᵐ τ ∂(tailPlaneTreeLaw μ n : Measure PlaneTree), n ≤ τ.size := by
  change ∀ᵐ τ ∂Measure.map finiteTreeOrLeaf (tailTreeLaw μ n).toMeasure, n ≤ τ.size
  apply (ae_map_iff measurable_finiteTreeOrLeaf.aemeasurable
    (measurableSet_le measurable_const measurable_from_top)).2
  rw [tailTreeLaw_toMeasure μ n hMass]
  filter_upwards [cond_absolutelyContinuous.ae_le hFinite,
    ae_cond_mem (measurableSet_sizeGeEvent n)] with T hT htail
  obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
  rw [finiteTreeOrLeaf_toLocallyFinite]
  exact (toLocallyFinite_mem_sizeGe t n).mp htail

/-- The upper tail of Mathlib's Pareto measure, for an argument at least its scale.
The scale `γ` and shape `β` must both be positive. In [KortchemskiRichier2020], Theorem 1.1,
the scale is `γ = 1 - m_μ`. -/
theorem paretoMeasure_real_Ici {γ β x : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hx : γ ≤ x) :
    (paretoMeasure γ β).real (Set.Ici x) = (γ / x) ^ β := by
  have hx0 : 0 < x := hγ.trans_le hx
  rw [paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Ici]
  have hpdf : ∫⁻ y in Set.Ici x, paretoPDF γ β y =
      ∫⁻ y in Set.Ici x, ENNReal.ofReal (β * γ ^ β * y ^ (-(β + 1))) := by
    apply setLIntegral_congr_fun measurableSet_Ici
    intro y hy
    exact paretoPDF_of_le (hx.trans hy)
  rw [hpdf, ← integral_eq_lintegral_of_nonneg_ae]
  · rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hx0]
    rw [show -(β + 1) + 1 = -β by ring]
    field_simp [hβ.ne']
    rw [Real.div_rpow hγ.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
    filter_upwards with y hy
    positivity [hx0.trans_le hy]
  · apply (measurable_paretoPDFReal γ β).aestronglyMeasurable.congr
    refine (ae_restrict_iff' measurableSet_Ici).mpr <|
      ae_of_all _ fun y (hy : x ≤ y) => ?_
    simp_rw [paretoPDFReal, eq_true_intro (hx.trans hy), ite_true]

end BGW.Looptrees
