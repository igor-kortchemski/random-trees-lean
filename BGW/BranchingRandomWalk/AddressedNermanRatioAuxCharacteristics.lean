/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxModel
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxExpectation
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLaws
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRegular
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxBounds

/-!
# Characteristic regularity and discounted means for the critical ladder
-/

public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem sample_ae_finite :
    ∀ᵐ p ∂ladderModel.law, (∀ u, (ladderChildren p.1 u).Finite) ∧
      ∀ v u, (ladderChildren (p.2 v) u).Finite := by
  let P := fieldLaw sharedShiftCriticalBinaryLaw
  let Q := Measure.infinitePi (fun _ : Address => P)
  have hf : ∀ᵐ w ∂P, ∀ u, (ladderChildren w u).Finite := ae_ladderChildren_finite
  have hfst : ladderModel.law.map Prod.fst = P := by
    change (P.prod Q).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h₁ : ∀ᵐ p ∂ladderModel.law, ∀ u, (ladderChildren p.1 u).Finite := by
    rw [← hfst] at hf
    exact ae_of_ae_map measurable_fst.aemeasurable hf
  have h₂ : ∀ᵐ p ∂ladderModel.law, ∀ v u, (ladderChildren (p.2 v) u).Finite := by
    rw [ae_all_iff]
    intro v
    have hmap : ladderModel.law.map (fun p => p.2 v) = P := by
      change (P.prod Q).map ((fun f => f v) ∘ Prod.snd) = P
      rw [← Measure.map_map (measurable_pi_apply v) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval _ _
    rw [← hmap] at hf
    exact ae_of_ae_map ((measurable_pi_apply v).comp measurable_snd).aemeasurable hf
  exact h₁.and h₂

private theorem root_datum (p : LadderSample) :
    selectedDatum p [] = rawDatum p.1 [] := by
  simp [selectedDatum, rawAddress, address]

private def characteristic (F : LadderDatum → ℝ → ℝ) :
    AddressedReproduction.Characteristic LadderSample := fun p u => F (selectedDatum p u)

private theorem characteristic_at (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a) (p : LadderSample) (u : Address) :
    ∃ r a, selectedDatum p u = rawDatum r a ∧
      characteristic F p u = weightedCrossing r K a ∧
      (((∀ v, (ladderChildren p.1 v).Finite) ∧
        ∀ i v, (ladderChildren (p.2 i) v).Finite) → (ladderChildren r a).Finite) := by
  by_cases hp : Present (tree (rawField p.1)) u
  · refine ⟨p.1, rawAddress p.1 u, ?_⟩
    simp only [selectedDatum, ite_eq_left hp, characteristic, hF, true_and]
    exact fun h => h.1 _
  · refine ⟨p.2 u, [], ?_⟩
    simp only [selectedDatum, ite_eq_right hp, characteristic, hF, true_and]
    exact fun h => h.2 _ _

private theorem characteristic_nonneg (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a)
    (hK : ∀ x < 0, 0 ≤ K x) (p : LadderSample) (u : Address) (t : ℝ) :
    0 ≤ characteristic F p u t := by
  obtain ⟨r, a, _, he, _⟩ := characteristic_at F K hF p u
  rw [he, weightedCrossing]
  split
  · apply tsum_nonneg
    intro v
    by_cases h : v ∈ {v | v ∈ ladderChildren r a ∧ t < ladderAge a v r}
    · rw [Set.indicator_of_mem h]
      exact hK _ (sub_neg.mpr h.2)
    · rw [Set.indicator_of_notMem h]
  · exact le_rfl

private theorem characteristic_zero (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a)
    (p : LadderSample) (u : Address) {t : ℝ} (ht : t < 0) :
    characteristic F p u t = 0 := by
  obtain ⟨r, a, _, he, _⟩ := characteristic_at F K hF p u
  rw [he, weightedCrossing, ite_eq_right (not_le_of_gt ht)]

private theorem measurable_characteristic (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a)
    (hK : Measurable K) (u : Address) :
    Measurable (fun p : LadderSample × ℝ => characteristic F p.1 u p.2) := by
  convert measurable_ladderCrossingSum (fun a v p => K (p.2 - ladderAge a v p.1))
    (fun a v => hK.comp (measurable_snd.sub ((measurable_ladderAge a v).comp measurable_fst)))
    u using 1
  funext p
  simp only [characteristic, selectedDatum, selectedLadderData, apply_ite, hF]
  split_ifs <;> first | rfl | rename_i h h'; first | exact (h h').elim | exact (h' h).elim

private theorem litterMeasure_univ (r : Reproduction) :
    AddressedReproduction.litterMeasure r Set.univ = (r.1 : ℝ≥0∞) := by
  rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply]
  simp

private theorem regular (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hmF : Measurable F) (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a)
    (hK : Continuous K) (h0 : ∀ x < 0, 0 ≤ K x) (h1 : ∀ x < 0, K x ≤ 1)
    (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.RegularCharacteristic (characteristic F) := by
  have hlaw : ladderModel.law = (fieldLaw sharedShiftCriticalBinaryLaw).prod
      (Measure.infinitePi fun _ : Address => fieldLaw sharedShiftCriticalBinaryLaw) := rfl
  obtain ⟨hind, hsame⟩ := selectedDatum_laws measurable_selectedDatum
  let f (d : LadderDatum) := (d.1, F d)
  have hf : Measurable f := measurable_fst.prodMk hmF
  have hm := measurable_characteristic F K hF hK.measurable
  have hpaths : ∀ᵐ p ∂ladderModel.law, ∀ u,
      DPath (characteristic F p u) ∧ ∀ t : ℝ,
        Tendsto (characteristic F p u) (𝓝[>] t) (𝓝 (characteristic F p u t)) := by
    filter_upwards [sample_ae_finite] with p hp
    intro u
    obtain ⟨r, a, _, he, hfin⟩ := characteristic_at F K hF p u
    rw [he]
    exact weightedCrossing_limits r K a hK (hfin hp)
  apply (regularCharacteristic_iff _ _).2
  refine ⟨characteristic_nonneg F K hF h0, fun p u t => characteristic_zero F K hF p u,
    hm, fun u => hf.comp (measurable_selectedDatum u),
    hind.comp (fun _ => f) (fun _ => hf), ?_, hpaths.mono (fun _ h u => (h u).1), ?_, ?_⟩
  · apply (sameJointLaw_iff _ _).2
    intro u
    change ladderModel.law.map (f ∘ fun p => selectedDatum p u) =
      ladderModel.law.map (f ∘ fun p => selectedDatum p [])
    rw [← Measure.map_map hf (measurable_selectedDatum u),
      ← Measure.map_map hf (measurable_selectedDatum []), hlaw, hsame u, hsame []]
  · apply (separable_iff _).2
    exact ⟨Set.range ((↑) : ℚ → ℝ), Set.countable_range _, Rat.denseRange_cast,
      hpaths.mono fun _ h u => separableOn_rat_of_right (h u).2⟩
  · have hbound : ∀ᵐ p ∂ladderModel.law,
        AddressedReproduction.characteristicEnvelope (characteristic F) p ≤
          ((ladderModel.reproduction [] p).1 : ℝ≥0∞) := by
      filter_upwards [sample_ae_finite] with p hp
      rw [characteristicEnvelope_eq, show characteristic F p [] = weightedCrossing p.1 K []
        from (congrArg F (root_datum p)).trans (hF _ _)]
      have he := crossing_envelope_le (hp.1 []) (fun v => ladderAge [] v p.1)
        (fun t v => K (t - ladderAge [] v p.1)) (B := 1) zero_le_one
        (fun _ _ _ h => h0 _ (sub_neg.mpr h)) (fun _ _ _ h => h1 _ (sub_neg.mpr h))
      simpa [weightedCrossing, ladderModel, root_datum, rawDatum, ladderReproduction,
        ladderChildrenList, hp.1 [], ENNReal.ofReal_natCast] using he
    have hI' := (hasReproductionIntensity_iff _).mp hI Set.univ MeasurableSet.univ
    simp only [litterMeasure_univ] at hI'
    exact ne_top_of_le_ne_top
      (by rw [← hI']; exact criticalLadderIntensity_finite)
      (lintegral_mono_ae hbound)

private theorem discounted (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (rawDatum r a) = weightedCrossing r K a)
    (hK : Measurable K) (h0 : ∀ x < 0, 0 ≤ K x) (h1 : ∀ x < 0, K x ≤ 1)
    (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.discountedExpectation (characteristic F) =
      (∫⁻ a, discountedKernel K a ∂intensity).toReal := by
  apply discountedExpectation_eq_kernel ladderModel _
    (fun t => (measurable_characteristic F K hF hK []).comp
      (measurable_id.prodMk (measurable_const (a := t))))
    (fun p t => characteristic_nonneg F K hF h0 p [] t)
    (measurable_fst.comp (measurable_selectedDatum [])) hI criticalLadderIntensity_finite K hK h1
  filter_upwards [sample_ae_finite] with p hp
  intro t ht
  change F (selectedDatum p []) t = _
  rw [root_datum, hF]
  change weightedCrossing p.1 K [] t =
    (∫⁻ a, crossingKernel K t a ∂AddressedReproduction.litterMeasure
      (selectedDatum p []).1).toReal
  rw [root_datum]
  exact weightedCrossing_eq_litterIntegral p.1 [] K hK h0 (hp.1 []) t ht

private theorem remainder_nonneg (x : ℝ) (h : x < 0) : 0 ≤ -x * Real.exp x :=
  mul_nonneg (neg_nonneg.mpr h.le) (Real.exp_nonneg _)

private theorem remainder_le_one (x : ℝ) : -x * Real.exp x ≤ 1 := by
  simpa only [neg_neg] using (Real.mul_exp_neg_le_exp_neg_one (-x)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))

/-- The addressed count characteristic satisfies the regularity assumptions. -/
theorem ladderModel_regular_count (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.RegularCharacteristic countPath :=
  regular (fun d => d.2.1) (fun _ => 1) (measurable_fst.comp measurable_snd)
    (fun _ _ => rfl) continuous_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hI

/-- The addressed exponential characteristic satisfies the regularity assumptions. -/
theorem ladderModel_regular_exponential (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.RegularCharacteristic exponentialPath :=
  regular (fun d => d.2.2.1) Real.exp (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (fun _ _ => rfl) Real.continuous_exp (fun x _ => Real.exp_nonneg x)
    (fun _ h => Real.exp_le_one_iff.mpr h.le) hI

/-- The addressed remainder characteristic satisfies the regularity assumptions. -/
theorem ladderModel_regular_remainder (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.RegularCharacteristic remainderPath :=
  regular (fun d => d.2.2.2) (fun x => -x * Real.exp x)
    (measurable_snd.comp (measurable_snd.comp measurable_snd)) rawDatum_remainder
    (by fun_prop) remainder_nonneg (fun x _ => remainder_le_one x) hI

/-- Discounted expectation of the count characteristic. -/
theorem ladderModel_discounted_count (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.discountedExpectation countPath = 1 + Real.sqrt 2 :=
  (discounted (fun d => d.2.1) (fun _ => 1) (fun _ _ => rfl)
    measurable_const (fun _ _ => zero_le_one) (fun _ _ => le_rfl) hI).trans
    critical_discounted_count_kernel

/-- Discounted expectation of the exponential characteristic. -/
theorem ladderModel_discounted_exponential (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.discountedExpectation exponentialPath = Real.sqrt 2 / 2 :=
  (discounted (fun d => d.2.2.1) Real.exp (fun _ _ => rfl)
    Real.measurable_exp (fun x _ => Real.exp_nonneg x)
    (fun _ h => Real.exp_le_one_iff.mpr h.le) hI).trans critical_discounted_exponential_kernel

/-- Discounted expectation of the remainder characteristic. -/
theorem ladderModel_discounted_remainder (hI : ladderModel.HasReproductionIntensity) :
    ladderModel.discountedExpectation remainderPath = 1 / 2 :=
  (discounted (fun d => d.2.2.2) (fun x => -x * Real.exp x) rawDatum_remainder
    (by fun_prop) remainder_nonneg (fun x _ => remainder_le_one x) hI).trans
    critical_discounted_remainder_kernel

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
