/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import all BGW.Looptrees.ParameterTwoRecordPrefixAuxWeighted

/-!
# Private finite simple record scores

Counting-valued finite-rate windows convert a simple mark integral into a weighted sum of
natural-number counts.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory MeasureTheory
open BGW.Skorokhod BGW.StableTrees BGW.Probability

namespace BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux

private noncomputable def integratedMark (G : (ℝ × ℝ) → ℝ)
    (μ : Measure (ℝ≥0 × (ℝ × ℝ))) : ℝ :=
  (∫⁻ p, ENNReal.ofReal (G p.2) ∂μ).toReal -
    (∫⁻ p, ENNReal.ofReal (-G p.2) ∂μ).toReal

private theorem integratedMark_eq_integral {G : (ℝ × ℝ) → ℝ}
    {μ : Measure (ℝ≥0 × (ℝ × ℝ))} (hint : Integrable (fun p => G p.2) μ) :
    integratedMark G μ = ∫ p, G p.2 ∂μ :=
  (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint).symm

private noncomputable def simpleWindowScore (θ : ℝ) (s t : ℝ≥0)
    (G : (ℝ × ℝ) → ℝ) (f : DLoc) : ℝ :=
  integratedMark G (BGW.Probability.windowRestrict s t (supremumJumpPointMeasure θ f))

private theorem simpleWindowScore_eq_weightedCount {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (g : SimpleFunc (ℝ × ℝ) ℝ) {s t : ℝ≥0}
    (hfin : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)},
      IsFiniteRate (stableLocalLaw θ : Measure DLoc)
        (supremumJumpPointMeasure θ) (g ⁻¹' {y.1})) :
    simpleWindowScore θ s t g =ᵐ[(stableLocalLaw θ : Measure DLoc)]
      fun f => ∑ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, y.1 *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc s t ×ˢ (g ⁻¹' {y.1})) : ℝ) := by
  classical
  let P : Measure DLoc := stableLocalLaw θ
  let ξ := supremumJumpPointMeasure θ
  let A := fun y : {y // y ∈ g.range.filter (fun z => z ≠ 0)} => g ⁻¹' {y.1}
  let sg : SimpleFunc (ℝ≥0 × (ℝ × ℝ)) ℝ := g.comp Prod.snd measurable_snd
  have hξ := isTimeSimpleLevy_supremumJumpPointMeasure hθ
  have hsub (y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}) : Ioc s t ×ˢ A y ⊆ Ioc 0 t ×ˢ A y := by
    exact Set.prod_mono (Ioc_subset_Ioc zero_le le_rfl) Subset.rfl
  have hfinite : ∀ᵐ f ∂P, ∀ y, ξ f (Ioc s t ×ˢ A y) < ⊤ := by
    rw [ae_all_iff]
    intro y
    filter_upwards [(hfin y).2 t] with f hf
    exact (measure_mono (hsub y)).trans_lt hf
  have hcast : ∀ᵐ f ∂P, ∀ y,
      (BGW.Probability.natCount (ξ f) (Ioc s t ×ˢ A y) : ℝ≥0∞) =
        ξ f (Ioc s t ×ˢ A y) := by
    rw [ae_all_iff]
    intro y
    exact BGW.Probability.ae_natCount_cast hξ (measurableSet_Ioc.prod (hfin y).1)
      (hfinite.mono fun f hf => hf y)
  filter_upwards [hfinite, hcast] with f hff hfc
  let μ := BGW.Probability.windowRestrict s t (ξ f)
  have hpre (z : ℝ) (hz : z ∈ g.range) : μ (sg ⁻¹' {z}) = ξ f (Ioc s t ×ˢ (g ⁻¹' {z})) := by
    change BGW.Probability.windowRestrict s t (ξ f) (sg ⁻¹' {z}) = _
    rw [BGW.Probability.windowRestrict,
      Measure.restrict_apply' (measurableSet_Ioc.prod MeasurableSet.univ)]
    congr 1
    ext p
    simp only [sg, mem_preimage, SimpleFunc.coe_comp, Function.comp_apply,
      mem_singleton_iff, mem_inter_iff, mem_prod, mem_univ, mem_Ioc]
    constructor
    · rintro ⟨hz, hwin, -⟩
      exact ⟨hwin, hz⟩
    · rintro ⟨hwin, hz⟩
      exact ⟨hz, hwin, trivial⟩
  have hint : Integrable (fun p => g p.2) μ := by
    change Integrable sg μ
    apply SimpleFunc.integrable_iff.2
    intro z hz
    by_cases hzr : z ∈ g.range
    · rw [hpre z hzr]
      exact hff ⟨z, Finset.mem_filter.2 ⟨hzr, hz⟩⟩
    · have he : sg ⁻¹' {z} = ∅ := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hp
        apply hzr
        rw [← hp]
        exact SimpleFunc.mem_range.2 ⟨p.2, rfl⟩
      rw [he, measure_empty]
      exact ENNReal.zero_lt_top
  rw [simpleWindowScore, integratedMark_eq_integral hint]
  change (∫ p, sg p ∂μ) = _
  rw [← sg.integral_eq_integral hint]
  have hrange : {z ∈ sg.range | z ≠ 0} ⊆ g.range.filter (fun z => z ≠ 0) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨p, hp⟩ := SimpleFunc.mem_range.1 hz.1
    exact Finset.mem_filter.2 ⟨SimpleFunc.mem_range.2 ⟨p.2, hp⟩, hz.2⟩
  rw [SimpleFunc.integral_eq_sum_of_subset hrange]
  have htype : (∑ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, y.1 *
      (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ (g ⁻¹' {y.1})) : ℝ)) = ∑ z ∈ g.range.filter (fun z => z ≠ 0), z *
      (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
        (Ioc s t ×ˢ (g ⁻¹' {z})) : ℝ) := by
    simpa only [Finset.univ_eq_attach] using
      (Finset.sum_attach (g.range.filter (fun z => z ≠ 0)) (fun z : ℝ => z *
        (BGW.Probability.natCount (supremumJumpPointMeasure θ f)
          (Ioc s t ×ˢ (g ⁻¹' {z})) : ℝ)))
  rw [htype]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := Finset.mem_filter.1 hz
  have hμ := hpre z hz'.1
  have hc := hfc ⟨z, hz⟩
  have hreal : μ.real (sg ⁻¹' {z}) =
      (BGW.Probability.natCount (ξ f) (Ioc s t ×ˢ (g ⁻¹' {z})) : ℝ) := by
    rw [Measure.real, hμ, ← hc, ENNReal.toReal_natCast]
  rw [hreal]
  simp only [smul_eq_mul]
  exact mul_comm _ _


private theorem simpleWindowScore_moments {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (g : SimpleFunc (ℝ × ℝ) ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hfin : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)},
      IsFiniteRate (stableLocalLaw θ : Measure DLoc)
        (supremumJumpPointMeasure θ) (g ⁻¹' {y.1}))
    (hν : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, ladderMarkMeasure θ (g ⁻¹' {y.1}) < ⊤) :
    let r := fun y : {y // y ∈ g.range.filter (fun z => z ≠ 0)} =>
      (t - s) * (ladderMarkMeasure θ (g ⁻¹' {y.1})).toNNReal
    MemLp (simpleWindowScore θ s t g) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, simpleWindowScore θ s t g f ∂(stableLocalLaw θ : Measure DLoc)) =
        ∑ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, y.1 * (r y : ℝ) ∧
      Var[simpleWindowScore θ s t g; (stableLocalLaw θ : Measure DLoc)] =
        ∑ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, y.1 ^ 2 * (r y : ℝ) := by
  classical
  dsimp only
  let A := fun y : {y // y ∈ g.range.filter (fun z => z ≠ 0)} => g ⁻¹' {y.1}
  have hdisj : Pairwise (Function.onFun Disjoint fun y => Ioc s t ×ˢ A y) := by
    intro y z hyz
    have hz : y.1 ≠ z.1 := fun h => hyz (Subtype.ext h)
    exact ((Set.disjoint_singleton.mpr hz).preimage g).set_prod_right (Ioc s t) (Ioc s t)
  have hw := weightedCount_moments_fintype hθ A (fun y => (hfin y).1) hν s t
    hst (fun y : {y // y ∈ g.range.filter (fun z => z ≠ 0)} => y.1) hdisj
  have heq := simpleWindowScore_eq_weightedCount hθ g (s := s) (t := t) hfin
  dsimp only at hw
  refine ⟨(memLp_congr_ae heq).2 hw.1, ?_, ?_⟩
  · rw [integral_congr_ae heq]
    exact hw.2.1
  · rw [variance_congr heq]
    exact hw.2.2


private theorem integral_apply_simpleFunc {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : SimpleFunc α ℝ) (φ : ℝ → ℝ)
    (hφ0 : φ 0 = 0) (hfin : ∀ z, z ≠ 0 → μ (g ⁻¹' {z}) < ⊤) :
    (∫ p, φ (g p) ∂μ) = ∑ z ∈ g.range.filter (fun z => z ≠ 0), (μ (g ⁻¹' {z})).toReal * φ z := by
  classical
  let B := fun z => g ⁻¹' {z}
  have hsum (p : α) : φ (g p) =
      ∑ z ∈ g.range.filter (fun z => z ≠ 0),
        (B z).indicator (fun _ => φ z) p := by
    by_cases hp : g p = 0
    · rw [hp, hφ0]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      apply Set.indicator_of_notMem
      simp only [B, mem_preimage, mem_singleton_iff, hp]
      exact (Finset.mem_filter.1 hz).2 ∘ Eq.symm
    · rw [Finset.sum_eq_single (g p)]
      · simp [B]
      · intro z hz hne
        exact Set.indicator_of_notMem (fun h => hne h.symm) _
      · intro hne
        exact (hne (Finset.mem_filter.2 ⟨g.mem_range_self p, hp⟩)).elim
  calc
    _ = ∫ p, (∑ z ∈ g.range.filter (fun z => z ≠ 0),
        (B z).indicator (fun _ => φ z) p) ∂μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = ∑ z ∈ g.range.filter (fun z => z ≠ 0),
        ∫ p, (B z).indicator (fun _ => φ z) p ∂μ := by
      rw [integral_finsetSum]
      intro z hz
      exact (integrable_indicator_iff (g.measurableSet_preimage {z})).2
        (integrableOn_const (C := φ z) (s := B z) (hfin z (Finset.mem_filter.1 hz).2).ne)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_indicator (g.measurableSet_preimage {z}), integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul]


private theorem simpleWindowScore_moments_integral {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (g : SimpleFunc (ℝ × ℝ) ℝ) {s t : ℝ≥0} (hst : s ≤ t)
    (hfin : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)},
      IsFiniteRate (stableLocalLaw θ : Measure DLoc)
        (supremumJumpPointMeasure θ) (g ⁻¹' {y.1}))
    (hν : ∀ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, ladderMarkMeasure θ (g ⁻¹' {y.1}) < ⊤) :
    MemLp (simpleWindowScore θ s t g) 2 (stableLocalLaw θ : Measure DLoc) ∧
      (∫ f, simpleWindowScore θ s t g f ∂(stableLocalLaw θ : Measure DLoc)) =
        ((t - s : ℝ≥0) : ℝ) * ∫ z, g z ∂ladderMarkMeasure θ ∧
      Var[simpleWindowScore θ s t g; (stableLocalLaw θ : Measure DLoc)] =
        ((t - s : ℝ≥0) : ℝ) * ∫ z, (g z) ^ 2 ∂ladderMarkMeasure θ := by
  classical
  let μ := ladderMarkMeasure θ
  let r := fun y : {y // y ∈ g.range.filter (fun z => z ≠ 0)} =>
    (t - s) * (ladderMarkMeasure θ (g ⁻¹' {y.1})).toNNReal
  have hm := simpleWindowScore_moments hθ g hst hfin hν
  dsimp only at hm
  have hsum (φ : ℝ → ℝ) :
      (∑ y : {y // y ∈ g.range.filter (fun z => z ≠ 0)}, φ y.1 * (r y : ℝ)) =
        ((t - s : ℝ≥0) : ℝ) * ∑ z ∈ g.range.filter (fun z => z ≠ 0),
      (μ (g ⁻¹' {z})).toReal * φ z := by
    calc
      _ = ∑ z ∈ g.range.filter (fun z => z ≠ 0), φ z *
          (((t - s) * (μ (g ⁻¹' {z})).toNNReal : ℝ≥0) : ℝ) :=
        (by simpa only [Finset.univ_eq_attach] using
          (Finset.sum_attach (g.range.filter (fun z => z ≠ 0)) (fun z : ℝ => φ z *
            (((t - s) * (μ (g ⁻¹' {z})).toNNReal : ℝ≥0) : ℝ))))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z hz
        simp only [μ, NNReal.coe_mul]
        change φ z * ((↑(t - s) : ℝ) * ((ladderMarkMeasure θ (g ⁻¹' {z})).toReal)) =
          (↑(t - s) : ℝ) * ((ladderMarkMeasure θ (g ⁻¹' {z})).toReal * φ z)
        ring
  have hνall (z : ℝ) (hz0 : z ≠ 0) : μ (g ⁻¹' {z}) < ⊤ := by
    by_cases hz : z ∈ g.range
    · exact hν ⟨z, Finset.mem_filter.2 ⟨hz, hz0⟩⟩
    · have he : g ⁻¹' {z} = ∅ := by
        ext p
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hp
        exact hz (hp ▸ g.mem_range_self p)
      rw [he, measure_empty]
      exact ENNReal.zero_lt_top
  have hi : (∫ p, g p ∂μ) = ∑ z ∈ g.range.filter (fun z => z ≠ 0), (μ (g ⁻¹' {z})).toReal * z := by
    simpa only [id_eq] using integral_apply_simpleFunc g id rfl hνall
  have hs := integral_apply_simpleFunc g (fun z => z ^ 2) (by norm_num) hνall
  refine ⟨hm.1, ?_, ?_⟩
  · rw [hm.2.1, hi]
    exact hsum id
  · rw [hm.2.2, hs]
    exact hsum (fun z => z ^ 2)


private theorem tendsto_integratedMark_approxOn {G : (ℝ × ℝ) → ℝ} (hG : Measurable G)
    {μ : Measure (ℝ≥0 × (ℝ × ℝ))} (hint : Integrable (fun p => G p.2) μ) :
    Tendsto (fun n => integratedMark
      (SimpleFunc.approxOn G hG (Set.range G ∪ {0}) 0 (by simp) n) μ)
      atTop (𝓝 (integratedMark G μ)) := by
  let gn := fun n => SimpleFunc.approxOn G hG (Set.range G ∪ {0}) 0 (by simp) n
  have hgi (n : ℕ) : Integrable (fun p => gn n p.2) μ := by
    apply (hint.norm.const_mul 2).mono'
      ((gn n).comp Prod.snd measurable_snd).aestronglyMeasurable
    filter_upwards [] with p
    simpa only [SimpleFunc.coe_comp, Function.comp_apply, gn, two_mul] using
      SimpleFunc.norm_approxOn_zero_le hG
        (Set.mem_union_right _ (Set.mem_singleton 0)) p.2 n
  change Tendsto (fun n => integratedMark (gn n) μ) atTop (𝓝 (integratedMark G μ))
  rw [integratedMark_eq_integral hint]
  simp_rw [integratedMark_eq_integral (hgi _)]
  apply tendsto_integral_of_dominated_convergence (fun p => 2 * ‖G p.2‖)
  · exact fun n => (gn n).measurable.comp measurable_snd |>.aestronglyMeasurable
  · exact hint.norm.const_mul 2
  · intro n
    filter_upwards [] with p
    simpa only [SimpleFunc.coe_comp, Function.comp_apply, gn, two_mul] using
      SimpleFunc.norm_approxOn_zero_le hG
        (Set.mem_union_right _ (Set.mem_singleton 0)) p.2 n
  · filter_upwards [] with p
    apply SimpleFunc.tendsto_approxOn hG (Set.mem_union_right _ (Set.mem_singleton 0))
    apply subset_closure
    exact Set.mem_union_left {0} ⟨p.2, rfl⟩

end BGW.Looptrees.LooptreeBrownianLimit.RecordPrefixAux
