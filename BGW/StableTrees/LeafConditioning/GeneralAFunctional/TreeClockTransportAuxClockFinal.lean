/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxClockPath
public import BGW.StableTrees.GammaIdentity
public import BGW.Probability.SeparableRepresentation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weighted convergence of marked deterministic tree prefixes
-/


namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

namespace TreeLimitWeight

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeGoodState
open scoped ENNReal NNReal Topology

noncomputable def limitWeight (θ : ℝ) (b : ℝ≥0) (z : PairSpace b × ℝ) : ℝ :=
  max (gammaA θ b (DiscreteBridge.endValue b z.1.1)) 0

theorem measurable_limitWeight (θ : ℝ) (b : ℝ≥0) : Measurable (limitWeight θ b) :=
  (((measurable_gammaA θ).comp (measurable_const.prodMk
    ((measurable_eval _).comp (measurable_fst.comp measurable_fst)))).max measurable_const)

theorem limitWeight_nonneg (θ : ℝ) (b : ℝ≥0) (z : PairSpace b × ℝ) : 0 ≤ limitWeight θ b z :=
  le_max_right _ _

theorem augmentedTailLimit_map_walk (θ : ℝ) (b : ℝ≥0) :
    (augmentedTailLimit θ b).toMeasure.map (fun z => z.1.1) = (PathTail.tailPrefixLimit θ
      b).toMeasure := by
  rw [augmentedTailLimit, ProbabilityMeasure.toMeasure_map,
    Measure.map_map (f := fun z : PairSpace b => (z, (b : ℝ)))
      (g := fun z : PairSpace b × ℝ => z.1.1)
      (measurable_fst.comp measurable_fst) (measurable_id.prodMk measurable_const)]
  exact congrArg ProbabilityMeasure.toMeasure (tailExcLaw_map_fst θ b)

theorem limitWeight_eq_ae {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {b : ℝ≥0}
    (hb : b ∈ Ioo (0 : ℝ≥0) 1) :
    limitWeight θ b =ᵐ[(augmentedTailLimit θ b).toMeasure]
      (fun z => gammaA θ b (DiscreteBridge.endValue b z.1.1)) := by
  filter_upwards [ae_goodState hθ hb.1 (le_refl b) hb] with z hz
  exact max_eq_left (gammaA_nonneg hθ hb.2 hz.2.1)

theorem integral_limitWeight {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {b : ℝ≥0}
    (hb : b ∈ Ioo (0 : ℝ≥0) 1) :
    ∫ z, limitWeight θ b z ∂(augmentedTailLimit θ b).toMeasure = 1 := by
  rw [integral_congr_ae (limitWeight_eq_ae hθ hb)]
  have hm := (integral_gammaA_tail_eq_one hθ b hb).2
  change (∫ x, gammaA θ b (DiscreteBridge.endValue b x) ∂(PathTail.tailPrefixLimit θ b).toMeasure) =
    1 at hm
  rw [← augmentedTailLimit_map_walk θ b,
    integral_map (φ := fun z : PairSpace b × ℝ => z.1.1)
      (f := fun x : D (b : ℝ) ℝ => gammaA θ b (DiscreteBridge.endValue b x))
      (measurable_fst.comp measurable_fst).aemeasurable
      (((measurable_gammaA θ).comp (measurable_const.prodMk (measurable_eval
        _))).aestronglyMeasurable)] at hm
  exact hm

theorem integral_limitWeight_restrict {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ∈ Ioo (0 : ℝ≥0) 1)
    (F : BoundedContinuousFunction (PairSpace a) ℝ) :
    (∫ z, F (restrictPair hab z.1) * limitWeight θ b z ∂(augmentedTailLimit θ b).toMeasure) =
      ∫ z, F z ∂((excLaw θ).map (restrictPair (hab.trans hb.2.le))).toMeasure := by
  have hb0 : 0 < b := hb.1
  have hb1 : b < 1 := hb.2
  let F' : PairSpace b → ℝ := fun z => F (restrictPair hab z)
  have hFm : Measurable F' := F.continuous.measurable.comp (measurable_restrictPair hab)
  have hFb : ∃ C : ℝ, ∀ z, |F' z| ≤ C :=
    ⟨‖F‖, fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (restrictPair hab z)⟩
  have hgamma := (gamma_identity hθ b hb F' hFm hFb).2.2
  rw [integral_congr_ae ((limitWeight_eq_ae hθ hb).mono fun z hz => by rw [hz])]
  change (∫ z, F' z.1 * gammaA θ b (DiscreteBridge.endValue b z.1.1)
    ∂((tailExcLaw θ b).toMeasure.map (fun z => (z, (b : ℝ)))) ) = _
  rw [integral_map (φ := fun z : PairSpace b => (z, (b : ℝ)))
    (f := fun z : PairSpace b × ℝ => F' z.1 * gammaA θ b (DiscreteBridge.endValue b z.1.1))
    (measurable_id.prodMk measurable_const).aemeasurable
    ((hFm.comp measurable_fst).mul
      ((measurable_gammaA θ).comp (measurable_const.prodMk
        ((measurable_eval _).comp (measurable_fst.comp measurable_fst))))).aestronglyMeasurable]
  dsimp only
  have hproj := congrArg ProbabilityMeasure.toMeasure (tailExcLaw_map_restrictPair θ hb1.le)
  rw [← hproj, ProbabilityMeasure.toMeasure_map,
    integral_map (φ := restrictPair hb1.le)
      (f := fun z : PairSpace b => F' z * gammaA θ b (DiscreteBridge.endValue b z.1))
      (measurable_restrictPair hb1.le).aemeasurable
      (hFm.mul ((measurable_gammaA θ).comp
        (measurable_const.prodMk ((measurable_eval _).comp measurable_fst)))).aestronglyMeasurable]
  erw [← hgamma]
  erw [ProbabilityMeasure.toMeasure_map,
    integral_map (φ := restrictPair (hab.trans hb1.le)) (f := F)
      (measurable_restrictPair (hab.trans hb1.le)).aemeasurable F.continuous.aestronglyMeasurable]
  rfl

end TreeLimitWeight

namespace TreeWeighted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

theorem tendsto_integral_abs_sub_of_mass_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ → Ω → ℝ} {w₀ : Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hw₀ : Measurable w₀)
    (hnn : ∀ k ω, 0 ≤ w k ω) (hnn₀ : ∀ ω, 0 ≤ w₀ ω)
    (hi : ∀ k, Integrable (w k) P)
    (hmass : Tendsto (fun k => ∫ ω, w k ω ∂P) atTop (𝓝 1))
    (h10 : ∫ ω, w₀ ω ∂P = 1)
    (hconv : TendstoInMeasure P w atTop w₀) :
    Tendsto (fun k => ∫ ω, |w k ω - w₀ ω| ∂P) atTop (𝓝 0) := by
  have hi₀ := integrable_of_integral_eq_one h10
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hmsmono, hms⟩ := (hconv.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hm (k : ℕ) : Integrable (fun ω => min (w (ns (ms k)) ω) (w₀ ω)) P := by
    apply hi₀.mono' ((hw _).min hw₀).aestronglyMeasurable
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn _ _) (hnn₀ _))]
      exact min_le_right _ _
  have hlim : Tendsto (fun k => ∫ ω, min (w (ns (ms k)) ω) (w₀ ω) ∂P) atTop (𝓝 1) := by
    rw [← h10]
    apply tendsto_integral_of_dominated_convergence w₀
    · intro k
      exact ((hw _).min hw₀).aestronglyMeasurable
    · exact hi₀
    · intro k
      exact ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hnn _ _) (hnn₀ _))]
        exact min_le_right _ _
    · filter_upwards [hms] with ω hω
      simpa only [min_self, Function.comp_apply] using hω.min (tendsto_const_nhds (x := w₀ ω))
  have heq (k : ℕ) : (∫ ω, |w (ns (ms k)) ω - w₀ ω| ∂P) =
      (∫ ω, w (ns (ms k)) ω ∂P) + 1 - 2 * ∫ ω, min (w (ns (ms k)) ω) (w₀ ω) ∂P := by
    have hab (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    simp_rw [hab]
    rw [integral_sub
      (show Integrable (fun ω => w (ns (ms k)) ω + w₀ ω) P from (hi _).add hi₀)
      ((hm k).const_mul 2), integral_add (hi _) hi₀,
      integral_const_mul, h10]
  have hmass' := hmass.comp (hns.comp hmsmono.tendsto_atTop)
  simpa only [heq, Function.comp_def, show (1 : ℝ) + 1 - 2 * 1 = 0 by norm_num] using
    (hmass'.add_const 1).sub (hlim.const_mul 2)

/-- **Weighted convergence** (consequence): uniformly bounded measurable `F_k → F` in measure
and weights as above give `∫ F_k w_k → ∫ F w₀`. -/
theorem tendsto_integral_mul_of_mass_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w : ℕ → Ω → ℝ} {w₀ : Ω → ℝ}
    (hw : ∀ k, Measurable (w k)) (hw₀ : Measurable w₀)
    (hnn : ∀ k ω, 0 ≤ w k ω) (hnn₀ : ∀ ω, 0 ≤ w₀ ω)
    (hi : ∀ k, Integrable (w k) P)
    (hmass : Tendsto (fun k => ∫ ω, w k ω ∂P) atTop (𝓝 1))
    (h10 : ∫ ω, w₀ ω ∂P = 1)
    (hconv : TendstoInMeasure P w atTop w₀)
    {F : ℕ → Ω → ℝ} {F₀ : Ω → ℝ} {C : ℝ} (hF : ∀ k, Measurable (F k)) (hF₀ : Measurable F₀)
    (hC : ∀ k ω, |F k ω| ≤ C) (hC₀ : ∀ ω, |F₀ ω| ≤ C)
    (hFc : TendstoInMeasure P F atTop F₀) :
    Tendsto (fun k => ∫ ω, (F k ω * w k ω) ∂P) atTop (𝓝 (∫ ω, (F₀ ω * w₀ ω) ∂P)) := by
  have hi₀ := integrable_of_integral_eq_one h10
  have hL := tendsto_integral_abs_sub_of_mass_tendsto hw hw₀ hnn hnn₀ hi hmass h10 hconv
  have hip (k : ℕ) := (hi k).bdd_mul (hF k).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).symm ▸ hC k ω)
  have hip₀ := hi₀.bdd_mul hF₀.aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_eq_abs _).symm ▸ hC₀ ω)
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, hmsmono, hms⟩ := (hFc.comp hns).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hD : Tendsto (fun k => ∫ ω, (F (ns (ms k)) ω - F₀ ω) * w₀ ω ∂P)
      atTop (𝓝 0) := by
    have hbound : Integrable (fun ω => (2 * C) * w₀ ω) P := hi₀.const_mul _
    have hlim := tendsto_integral_of_dominated_convergence (fun ω => (2 * C) * w₀ ω)
      (fun k => (((hF _).sub hF₀).mul hw₀).aestronglyMeasurable) hbound
      (fun k => ae_of_all _ fun ω => ?_)
      (show ∀ᵐ ω ∂P, Tendsto (fun k => (F (ns (ms k)) ω - F₀ ω) * w₀ ω)
        atTop (𝓝 ((0 : Ω → ℝ) ω)) from ?_)
    · simpa using hlim
    · change ‖(F (ns (ms k)) ω - F₀ ω) * w₀ ω‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn₀ _)]
      exact mul_le_mul_of_nonneg_right
        ((abs_sub _ _).trans (by linarith [hC (ns (ms k)) ω, hC₀ ω])) (hnn₀ _)
    · filter_upwards [hms] with ω hω
      simpa using (hω.sub_const (F₀ ω)).mul_const (w₀ ω)
  have hE : Tendsto (fun k => ∫ ω, F (ns (ms k)) ω *
      (w (ns (ms k)) ω - w₀ ω) ∂P) atTop (𝓝 0) := by
    have hLC := (hL.comp (hns.comp hmsmono.tendsto_atTop)).const_mul C
    rw [mul_zero] at hLC
    apply squeeze_zero_norm' _ hLC
    · exact Eventually.of_forall fun k => by
        calc ‖∫ ω, F (ns (ms k)) ω * (w (ns (ms k)) ω - w₀ ω) ∂P‖
            ≤ ∫ ω, ‖F (ns (ms k)) ω * (w (ns (ms k)) ω - w₀ ω)‖ ∂P :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω, C * |w (ns (ms k)) ω - w₀ ω| ∂P := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (((hi _).sub hi₀).abs.const_mul C)
            exact ae_of_all _ fun ω => by
              change ‖F (ns (ms k)) ω * (w (ns (ms k)) ω - w₀ ω)‖ ≤
                C * |w (ns (ms k)) ω - w₀ ω|
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
          _ = C * ∫ ω, |w (ns (ms k)) ω - w₀ ω| ∂P := integral_const_mul _ _
  have hsum := hE.add hD
  have heq (k : ℕ) :
      (∫ ω, F (ns (ms k)) ω * w (ns (ms k)) ω ∂P) - (∫ ω, F₀ ω * w₀ ω ∂P) =
      (∫ ω, F (ns (ms k)) ω * (w (ns (ms k)) ω - w₀ ω) ∂P) +
        ∫ ω, (F (ns (ms k)) ω - F₀ ω) * w₀ ω ∂P := by
    have hiF := hi₀.bdd_mul (hF (ns (ms k))).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).symm ▸ hC _ ω)
    rw [← integral_sub (hip _) hip₀,
      ← integral_add ((hip (ns (ms k))).sub hiF |>.congr
        (ae_of_all _ fun ω => (mul_sub _ _ _).symm))
        (hiF.sub hip₀ |>.congr (ae_of_all _ fun ω => (sub_mul _ _ _).symm))]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by ring
  have hh : Tendsto (fun k => (∫ ω, F (ns (ms k)) ω * w (ns (ms k)) ω ∂P) -
      (∫ ω, F₀ ω * w₀ ω ∂P)) atTop (𝓝 0) := by
    simpa only [heq, add_zero] using hsum
  have hh' := hh.add_const (∫ ω, F₀ ω * w₀ ω ∂P)
  simpa only [sub_add_cancel, zero_add, Function.comp_def] using hh'


/-- Weighted weak convergence with finite masses tending to one. -/
theorem tendsto_integral_mul_weight_finiteMass {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.SeparableSpace E] {P : ℕ → ProbabilityMeasure E}
    {P₀ : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 P₀)) {w : ℕ → E → ℝ} {w₀ : E → ℝ}
    (hw : ∀ k, Measurable (w k)) (hw₀ : Measurable w₀)
    (hnn : ∀ k x, 0 ≤ w k x) (hnn₀ : ∀ x, 0 ≤ w₀ x)
    (hi : ∀ k, Integrable (w k) (P k : Measure E))
    (hmass : Tendsto (fun k => ∫ x, w k x ∂(P k : Measure E)) atTop (𝓝 1))
    (h10 : ∫ x, w₀ x ∂(P₀ : Measure E) = 1)
    (S : ℕ → Set E) (hS : ∀ k, (P k : Measure E) (S k)ᶜ = 0)
    (G : Set E) (hG : (P₀ : Measure E) Gᶜ = 0)
    (hconv : ∀ x ∈ G, ∀ y : ℕ → E, (∀ k, y k ∈ S k) → Tendsto y atTop (𝓝 x) →
      Tendsto (fun k => w k (y k)) atTop (𝓝 (w₀ x))) (F : BoundedContinuousFunction E ℝ) :
    Tendsto (fun k => ∫ x, F x * w k x ∂(P k : Measure E)) atTop
      (𝓝 (∫ x, F x * w₀ x ∂(P₀ : Measure E))) := by
  obtain ⟨Ω, mΩ, ν, hν, X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_probabilitySpace_tendsto_ae_of_tendsto_metric hP
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure ν := hν
  have hSae : ∀ᵐ ω ∂ν, ∀ k, X k ω ∈ S k := by
    apply ae_all_iff.mpr
    intro k
    have hs : ∀ᵐ x ∂(P k : Measure E), x ∈ S k := by
      rw [ae_iff]
      exact hS k
    rw [← hXlaw k] at hs
    exact ae_of_ae_map (hXm k).aemeasurable hs
  have hGae : ∀ᵐ ω ∂ν, Y ω ∈ G := by
    have hg : ∀ᵐ x ∂(P₀ : Measure E), x ∈ G := by
      rw [ae_iff]
      exact hG
    rw [← hYlaw] at hg
    exact ae_of_ae_map hYm.aemeasurable hg
  have hweight : ∀ᵐ ω ∂ν,
      Tendsto (fun k => w k (X k ω)) atTop (𝓝 (w₀ (Y ω))) := by
    filter_upwards [hSae, hGae, hXY] with ω hs hg hc
    exact hconv (Y ω) hg (fun k => X k ω) hs hc
  have htest : ∀ᵐ ω ∂ν,
      Tendsto (fun k => F (X k ω)) atTop (𝓝 (F (Y ω))) := by
    filter_upwards [hXY] with ω hc
    exact (F.continuous.tendsto _).comp hc
  have hint (k : ℕ) : Integrable (fun ω => w k (X k ω)) ν := by
    apply (integrable_map_measure (hw k).aestronglyMeasurable (hXm k).aemeasurable).mp
    rw [hXlaw]
    exact hi k
  have hmass' : Tendsto (fun k => ∫ ω, w k (X k ω) ∂ν) atTop (𝓝 1) := by
    convert hmass using 1
    funext k
    rw [← integral_map (hXm k).aemeasurable (hw k).aestronglyMeasurable, hXlaw]
  have hmass₀ : ∫ ω, w₀ (Y ω) ∂ν = 1 := by
    rw [← integral_map hYm.aemeasurable hw₀.aestronglyMeasurable, hYlaw, h10]
  have ht := tendsto_integral_mul_of_mass_tendsto
    (fun k => (hw k).comp (hXm k)) (hw₀.comp hYm)
    (fun k ω => hnn k (X k ω)) (fun ω => hnn₀ (Y ω)) hint hmass' hmass₀
    (tendstoInMeasure_of_tendsto_ae
      (fun k => ((hw k).comp (hXm k)).aestronglyMeasurable) hweight)
    (fun k => F.continuous.measurable.comp (hXm k)) (F.continuous.measurable.comp hYm)
    (fun k ω => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using F.norm_coe_le_norm (X k ω))
    (fun ω => by simpa only [Real.norm_eq_abs, Function.comp_apply] using F.norm_coe_le_norm (Y ω))
    (tendstoInMeasure_of_tendsto_ae
      (fun k => (F.continuous.measurable.comp (hXm k)).aestronglyMeasurable) htest)
  have hsource (k : ℕ) : (∫ ω, F (X k ω) * w k (X k ω) ∂ν) =
      ∫ x, F x * w k x ∂(P k : Measure E) := by
    rw [← hXlaw k, integral_map (hXm k).aemeasurable]
    exact (F.continuous.measurable.mul (hw k)).aestronglyMeasurable
  have htarget : (∫ ω, F (Y ω) * w₀ (Y ω) ∂ν) =
      ∫ x, F x * w₀ x ∂(P₀ : Measure E) := by
    rw [← hYlaw, integral_map hYm.aemeasurable]
    exact (F.continuous.measurable.mul hw₀).aestronglyMeasurable
  simpa only [Function.comp_apply, hsource, htarget] using ht


/-- Finite-mass transfer for bounded measurable tests continuous on the full-mass good set. -/
theorem tendsto_integral_mul_weight_test {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.SeparableSpace E] {P : ℕ → ProbabilityMeasure E}
    {P₀ : ProbabilityMeasure E}
    (hP : Tendsto P atTop (𝓝 P₀)) {w : ℕ → E → ℝ} {w₀ : E → ℝ}
    (hw : ∀ k, Measurable (w k)) (hw₀ : Measurable w₀)
    (hnn : ∀ k x, 0 ≤ w k x) (hnn₀ : ∀ x, 0 ≤ w₀ x)
    (hi : ∀ k, Integrable (w k) (P k : Measure E))
    (hmass : Tendsto (fun k => ∫ x, w k x ∂(P k : Measure E)) atTop (𝓝 1))
    (h10 : ∫ x, w₀ x ∂(P₀ : Measure E) = 1)
    (S : ℕ → Set E) (hS : ∀ k, (P k : Measure E) (S k)ᶜ = 0)
    (G : Set E) (hG : (P₀ : Measure E) Gᶜ = 0)
    (hconv : ∀ x ∈ G, ∀ y : ℕ → E, (∀ k, y k ∈ S k) → Tendsto y atTop (𝓝 x) →
      Tendsto (fun k => w k (y k)) atTop (𝓝 (w₀ x))) (F : E → ℝ) (hFm : Measurable F) {C : ℝ}
    (hFb : ∀ x, |F x| ≤ C) (hFc : ∀ x ∈ G, ContinuousAt F x) :
    Tendsto (fun k => ∫ x, F x * w k x ∂(P k : Measure E)) atTop
      (𝓝 (∫ x, F x * w₀ x ∂(P₀ : Measure E))) := by
  obtain ⟨Ω, mΩ, ν, hν, X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_probabilitySpace_tendsto_ae_of_tendsto_metric hP
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure ν := hν
  have hSae : ∀ᵐ ω ∂ν, ∀ k, X k ω ∈ S k := by
    apply ae_all_iff.mpr
    intro k
    have hs : ∀ᵐ x ∂(P k : Measure E), x ∈ S k := by
      rw [ae_iff]
      exact hS k
    rw [← hXlaw k] at hs
    exact ae_of_ae_map (hXm k).aemeasurable hs
  have hGae : ∀ᵐ ω ∂ν, Y ω ∈ G := by
    have hg : ∀ᵐ x ∂(P₀ : Measure E), x ∈ G := by
      rw [ae_iff]
      exact hG
    rw [← hYlaw] at hg
    exact ae_of_ae_map hYm.aemeasurable hg
  have hweight : ∀ᵐ ω ∂ν,
      Tendsto (fun k => w k (X k ω)) atTop (𝓝 (w₀ (Y ω))) := by
    filter_upwards [hSae, hGae, hXY] with ω hs hg hc
    exact hconv (Y ω) hg (fun k => X k ω) hs hc
  have htest : ∀ᵐ ω ∂ν,
      Tendsto (fun k => F (X k ω)) atTop (𝓝 (F (Y ω))) := by
    filter_upwards [hXY, hGae] with ω hc hg
    exact (hFc (Y ω) hg).tendsto.comp hc
  have hint (k : ℕ) : Integrable (fun ω => w k (X k ω)) ν := by
    apply (integrable_map_measure (hw k).aestronglyMeasurable (hXm k).aemeasurable).mp
    rw [hXlaw]
    exact hi k
  have hmass' : Tendsto (fun k => ∫ ω, w k (X k ω) ∂ν) atTop (𝓝 1) := by
    convert hmass using 1
    funext k
    rw [← integral_map (hXm k).aemeasurable (hw k).aestronglyMeasurable, hXlaw]
  have hmass₀ : ∫ ω, w₀ (Y ω) ∂ν = 1 := by
    rw [← integral_map hYm.aemeasurable hw₀.aestronglyMeasurable, hYlaw, h10]
  have ht := tendsto_integral_mul_of_mass_tendsto
    (fun k => (hw k).comp (hXm k)) (hw₀.comp hYm)
    (fun k ω => hnn k (X k ω)) (fun ω => hnn₀ (Y ω)) hint hmass' hmass₀
    (tendstoInMeasure_of_tendsto_ae
      (fun k => ((hw k).comp (hXm k)).aestronglyMeasurable) hweight)
    (fun k => hFm.comp (hXm k)) (hFm.comp hYm)
    (fun k ω => by
      exact hFb (X k ω))
    (fun ω => by exact hFb (Y ω))
    (tendstoInMeasure_of_tendsto_ae
      (fun k => (hFm.comp (hXm k)).aestronglyMeasurable) htest)
  have hsource (k : ℕ) : (∫ ω, F (X k ω) * w k (X k ω) ∂ν) =
      ∫ x, F x * w k x ∂(P k : Measure E) := by
    rw [← hXlaw k, integral_map (hXm k).aemeasurable]
    exact (hFm.mul (hw k)).aestronglyMeasurable
  have htarget : (∫ ω, F (Y ω) * w₀ (Y ω) ∂ν) =
      ∫ x, F x * w₀ x ∂(P₀ : Measure E) := by
    rw [← hYlaw, integral_map hYm.aemeasurable]
    exact (hFm.mul hw₀).aestronglyMeasurable
  simpa only [Function.comp_apply, hsource, htarget] using ht


/-- Removing a set of vanishing mass changes bounded test integrals by at most
its mass times the test bound. -/
theorem integral_restrict_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : Set Ω} (hS : MeasurableSet S)
    {F : Ω → ℝ} (hi : Integrable F P) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    |(∫ x, F x ∂P) - ∫ x in S, F x ∂P| ≤ C * P.real Sᶜ := by
  have he := integral_add_compl hS hi
  rw [← he, add_sub_cancel_left]
  simpa only [Real.norm_eq_abs, mul_comm] using
    norm_setIntegral_le_of_norm_le_const (f := F) (C := C) (measure_lt_top P Sᶜ)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hC x)

end TreeWeighted

namespace TreePrefixLimit

open MeasureTheory ProbabilityTheory Filter Set BGW BGW.StableTrees.LeafConditioning
  BGW.StableTrees.Attraction BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.TailPair BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeAugmented
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeClocks
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathDensity
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathLimit
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathMeasure
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePathMass
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreePrefixMeasure
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeSurvival
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeGoodState
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeLimitWeight
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeWeighted
open scoped ENNReal NNReal Topology

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

/-- Step E: the walk and height converge JOINTLY on each proper initial interval,
under exact `ζ_A` conditioning, on the deterministic total-size scale. -/
theorem marked_pair_prefix_tendsto {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (h : StableDomain μ θ B) {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) (hA1 : μ.toMeasure A ≠ 1)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (hqadm : ∀ i, ZetaAAdmissible μ A (q i))
    (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    Tendsto (fun i => (zetaATreeLaw μ A (q i)).map
      (treePairPath B (explorationIndex μ A (q i)) a)) atTop
      (𝓝 ((excLaw θ).map (restrictPair ha.2.le))) := by
  let b : ℝ≥0 := (a + 1) / 2
  have hablt : a < b := by
    change (a : ℝ) < (b : ℝ)
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  have hb : b ∈ Ioo (0 : ℝ≥0) 1 := by
    refine ⟨ha.1.trans hablt, ?_⟩
    change (b : ℝ) < 1
    dsimp [b]
    linarith [show (a : ℝ) < 1 from ha.2]
  let r := fun i => explorationIndex μ A (q i)
  let P := fun i => augmentedTailLaw μ A B (q i) b
  let P₀ := augmentedTailLimit θ b
  let w := fun i => safeWeight μ A B (q i) (r i) b
  let w₀ := limitWeight θ b
  have hr : Tendsto r atTop atTop := (explorationIndex_atTop hA).comp hq
  have hP : Tendsto P atTop (𝓝 P₀) := augmentedTailLaw_tendsto h hA hA1 hq hb.1 hb.2
  have hmass : Tendsto (fun i => ∫ z, w i z ∂(P i).toMeasure) atTop (𝓝 1) :=
    safeWeight_mass_tendsto h hA hq hqadm hb.1 hb.2
  let G := goodState hablt.le
  have hG : (P₀ : Measure (PairSpace b × ℝ)) Gᶜ = 0 :=
    ae_iff.mp (ae_goodState h.alpha_mem ha.1 hablt.le hb)
  have hconv : ∀ z ∈ G, ∀ v : ℕ → PairSpace b × ℝ,
      (∀ i, v i ∈ (Set.univ : Set (PairSpace b × ℝ))) → Tendsto v atTop (𝓝 z) →
      Tendsto (fun i => w i (v i)) atTop (𝓝 (w₀ z)) := by
    intro z hz v _ hv
    have ht := pathWeight_continuousConv h hA hq hqadm hb.1 hb.2
      (continuousAt_of_leftLim_eq z.1.1 _ hz.1) hz.2.1 hz.2.2.1 hv
    have hnn := gammaA_nonneg h.alpha_mem hb.2 hz.2.1
    change Tendsto (fun i => w i (v i)) atTop (𝓝 (max (gammaA θ b (DiscreteBridge.endValue b z.1.1))
      0))
    erw [max_eq_left hnn]
    apply ht.congr'
    filter_upwards [eventually_safeWeight hA hq hb.1 hb.2 B] with i hi
    exact (congrFun hi (v i)).symm
  have hp : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hmissing := missing_prefix_mass_tendsto h.critical h.nondegenerate ⟨B, h⟩ hA hq hqadm
    ((prefixLength_exploration_ratio hA b).comp hq) (div_lt_div_of_pos_right hb.2 hp)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  let test : PairSpace b × ℝ → ℝ := fun z => F (restrictPair hablt.le z.1)
  have htest : Measurable test := F.continuous.measurable.comp
    ((measurable_restrictPair hablt.le).comp measurable_fst)
  have htestb : ∀ z, |test z| ≤ ‖F‖ :=
    fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (restrictPair hablt.le z.1)
  have htestc : ∀ z ∈ G, ContinuousAt test z := by
    intro z hz
    exact F.continuous.continuousAt.comp
      ((continuousAt_restrictPair hablt.le (continuousAt_of_leftLim_eq z.1.1 _ hz.2.2.2)).comp
        continuousAt_fst)
  have hweighted := tendsto_integral_mul_weight_test hP
    (fun i => measurable_safeWeight μ A B (q i) (r i) b) (measurable_limitWeight θ b)
    (fun i => safeWeight_nonneg μ A B (q i) (r i) b) (limitWeight_nonneg θ b)
    (fun i => integrable_safeWeight h A (hqadm i) b) hmass (integral_limitWeight h.alpha_mem hb)
    (fun _ => Set.univ) (fun _ => by simp) G hG hconv test htest htestb htestc
  rw [integral_limitWeight_restrict h.alpha_mem hablt.le hb F] at hweighted
  have hroom := hr.eventually (prefixLength_room hablt)
  have herror : Tendsto (fun i =>
      (∫ T, F (treePairPath B (r i) a T) ∂(zetaATreeLaw μ A (q i)).toMeasure) -
        ∫ z, test z * w i z ∂(P i).toMeasure) atTop (𝓝 0) := by
    have hbound := hmissing.const_mul ‖F‖
    rw [mul_zero] at hbound
    apply squeeze_zero_norm' _ hbound
    filter_upwards [hroom, hq.eventually_ge_atTop 1, hr.eventually_ge_atTop 1,
      eventually_safeWeight hA hq hb.1 hb.2 B] with i hri hqi hsize hwi
    have hrpos : 0 < r i := by omega
    have hmr := prefixLength_lt hb.2 hrpos
    have hBr : B (r i) ≠ 0 := (h.pos _ hrpos).ne'
    have he := integral_surviving_pair μ h.critical h.nondegenerate A B (hqadm i)
      (by omega) hBr hablt.le hmr hri F
    have hS : MeasurableSet (treePrefix (prefixLength b (r i)) ⁻¹' goodWords (prefixLength b (r i)))
      :=
      (measurable_treePrefix _) (Set.to_countable _).measurableSet
    have hInt : Integrable (fun T => F (treePairPath B (r i) a T)) (zetaATreeLaw μ A (q
      i)).toMeasure :=
      (F.integrable ((zetaATreeLaw μ A (q i)).toMeasure.map (treePairPath B (r i)
        a))).comp_measurable
        (measurable_treePairPath B (r i) a)
    have hh := integral_restrict_error hS hInt
      (fun T => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm (treePairPath B (r i) a
        T))
    rw [he] at hh
    change ‖_‖ ≤ _
    rw [Real.norm_eq_abs]
    change |_ - ∫ z, test z * safeWeight μ A B (q i) (r i) b z ∂(P i).toMeasure| ≤ _
    rw [hwi]
    exact hh
  have ht := herror.add hweighted
  dsimp only [w, r] at ht
  simp only [sub_add_cancel, zero_add] at ht
  apply ht.congr
  intro i
  exact (integral_map (μ := (zetaATreeLaw μ A (q i)).toMeasure)
    (measurable_treePairPath B (r i) a).aemeasurable
    F.continuous.aestronglyMeasurable).symm

end TreePrefixLimit


end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
