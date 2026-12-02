/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimates
public import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxFiniteSpine
import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxNonkilled
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReturnAttachment
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxReturnMass
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowFiniteness

/-! # Returning exits and retained windows for critical d-ary fields -/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite

open BGW.LocallyFinite
open CriticalDaryProgenyEstimatesAux
open CriticalProgenyMoments (returningExit measurableSet_returningExit
  badExitAt_nonneg_iff measurableSet_badExitAt_nonneg measurable_badExitCount_nonneg
  returningExitCount one_le_returningExitCount measurableSet_nonkilledExit_at)

section GenericReturning

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ} {ρ a : ℝ}

private theorem binaryTestedGeneration_eq (ω : ReproductionField)
    (test : Address → Prop) (n : ℕ) :
    CriticalProgenyMoments.testedGeneration ω test n =
      CriticalDaryProgenyEstimatesAux.testedGeneration ω test n := by
  rfl

private theorem binaryExitCount_true_eq (box exit : Set ℝ) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) :
    CriticalProgenyMoments.exitCount box exit (fun _ _ _ => True) n x ω =
      CriticalDaryProgenyEstimatesAux.exitCount box exit n x ω := by
  unfold CriticalProgenyMoments.exitCount CriticalDaryProgenyEstimatesAux.exitCount
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  apply congrArg Finset.card
  rw [binaryTestedGeneration_eq]
  congr 1
  funext u
  apply propext
  simp [CriticalProgenyMoments.ExitAt, CriticalDaryProgenyEstimatesAux.ExitAt]

private theorem dary_badExitCount_succ {box exit : Set ℝ}
    {edge : ℝ → Reproduction → ℕ → Prop} (d n : ℕ) (x : ℝ) (ω : ReproductionField)
    (hω : (ω []).1 = d) :
    CriticalProgenyMoments.badExitCount box exit edge (n + 1) x ω =
      if x ∈ box then ∑ i : Fin d, if edge x (ω []) (i.val + 1) then
        CriticalProgenyMoments.badExitCount box exit edge n
          (x + (ω []).2 i.val) (subfield ω (i.val + 1))
      else CriticalProgenyMoments.exitCount box exit (fun _ _ _ => True) n
        (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else 0 := by
  classical
  unfold CriticalProgenyMoments.badExitCount CriticalProgenyMoments.exitCount
  rw [Finset.sum_range_succ', CriticalProgenyMoments.badAtRoot]
  simp only [Finset.card_empty, Nat.cast_zero, add_zero]
  simp_rw [binaryTestedGeneration_eq,
    CriticalDaryProgenyEstimatesAux.card_testedGeneration_succ, hω,
    ← Fin.sum_univ_eq_sum_range]
  by_cases hb : x ∈ box
  · simp_rw [CriticalProgenyMoments.badExitAt_cons_in_box hb]
    simp only [hb, ite_true]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : edge x (ω []) (j.val + 1) <;> simp [he]
  · simp [hb, CriticalDaryProgenyEstimatesAux.testedGeneration,
      CriticalProgenyMoments.BadExitAt, CriticalProgenyMoments.exitAt_cons]

private theorem dary_lintegral_tsum_bad_le {μ : Measure ReproductionField}
    {box exit : Set ℝ} {edge : ℝ → Reproduction → ℕ → Prop} (x : ℝ) {b : ℝ≥0∞}
    (hm : ∀ n, Measurable (CriticalProgenyMoments.badExitCount box exit edge n x))
    (hb : ∀ n,
      (∫⁻ ω, CriticalProgenyMoments.badExitCount box exit edge n x ω ∂μ) ≤ b) :
    (∫⁻ ω, ∑' n, ((CriticalProgenyMoments.testedGeneration ω
      (CriticalProgenyMoments.BadExitAt box exit edge x ω) n).card : ℝ≥0∞) ∂μ) ≤ b := by
  have he (ω : ReproductionField) :
      (∑' n, ((CriticalProgenyMoments.testedGeneration ω
        (CriticalProgenyMoments.BadExitAt box exit edge x ω) n).card : ℝ≥0∞)) =
        ⨆ n, CriticalProgenyMoments.badExitCount box exit edge n x ω := by
    have ht : Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.2
      intro n
      exact Filter.eventually_atTop.2 ⟨n, fun m hm => by omega⟩
    rw [ENNReal.tsum_eq_iSup_nat' ht]
    rfl
  simp_rw [he]
  rw [lintegral_iSup hm (fun _ _ hnm _ => Finset.sum_le_sum_of_subset
    (Finset.range_mono (Nat.succ_le_succ hnm)))]
  exact iSup_le hb

private theorem dary_lintegral_exitCount_iic_le (hc : CriticalLaw R d ρ a)
    (L : ℝ) (n : ℕ) (y : ℝ) :
    (∫⁻ ω, CriticalProgenyMoments.exitCount (Iic L) (Ioi L)
      (fun _ _ _ => True) n y ω ∂fieldLaw R) ≤
      ENNReal.ofReal (Real.exp (ρ * (y - L))) := by
  let _ : IsProbabilityMeasure (laplaceLaw a) :=
    laplaceLaw_probability hc.params.a_pos
  have heq (n : ℕ) (z : ℝ) (ω : ReproductionField) :
      CriticalProgenyMoments.exitCount (Iic L) (Ioi L) (fun _ _ _ => True) n z ω =
        CriticalDaryProgenyEstimatesAux.exitCount (Iic L) (Ioi L) n z ω :=
    binaryExitCount_true_eq _ _ _ _ _
  simp_rw [heq]
  refine CriticalDaryProgenyEstimatesAux.lintegral_exitCount_le hc.count
    (F := fun z => ENNReal.ofReal (Real.exp (ρ * (z - L))))
    (disjoint_left.mpr fun _ hz hz' => (not_lt_of_ge hz) hz') (fun n => ?_) 
    (by fun_prop) ?_ ?_ n y
  · exact CriticalDaryProgenyEstimatesAux.measurable_exitCount
      measurableSet_Iic measurableSet_Ioi n
  · intro z hz
    change L < z at hz
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Real.one_le_exp (mul_nonneg hc.params.rho_pos.le (sub_nonneg.mpr hz.le)))
  · intro z _
    simp_rw [show ∀ u : ℝ, z + u - L = z - L + u by intro u; ring]
    simpa using (hc.lintegral_step (z - L) (g := fun _ => (1 : ℝ≥0∞)) measurable_const).le

private theorem dary_lintegral_badExitCount_nonneg_le (hc : CriticalLaw R d ρ a)
    (L : ℝ) (n : ℕ) (y : ℝ) :
    (∫⁻ ω, CriticalProgenyMoments.badExitCount (Iic L) (Ioi L)
      (fun z _ _ => 0 ≤ z) n y ω ∂fieldLaw R) ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound ρ a L y := by
  let B := CriticalProgenyMoments.badExitCount (Iic L) (Ioi L) (fun z _ _ => 0 ≤ z)
  let c := ENNReal.ofReal (Real.exp (-ρ * L))
  induction n generalizing y with
  | zero => simp [CriticalProgenyMoments.badExitCount, CriticalProgenyMoments.badAtRoot]
  | succ n ih =>
    by_cases hy : y ∈ Icc 0 L
    · have hrec : (fun ω => B (n + 1) y ω) =ᵐ[fieldLaw R] fun ω =>
          ∑ i : Fin d, B n (y + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_forall_count_eq R d hc.count] with ω hω
        simp only [B, dary_badExitCount_succ d n y ω (hω []), hy.1, hy.2, mem_Iic, ite_true]
      rw [lintegral_congr_ae hrec,
        CriticalDaryProgenyEstimatesAux.lintegral_children_sum hc.count
          (measurable_badExitCount_nonneg L n)]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ => ih (y + r.2 i.val)).trans ?_
      have hm : Measurable (fun u => lowerMeanBound ρ a L (y + u)) :=
        (measurable_lowerMeanBound ρ a L).comp (measurable_const.add measurable_id)
      have hroot := CriticalDaryProgenyEstimatesAux.lintegral_root_sum hc.count
        (show Measurable (fun u : ℝ => c * lowerMeanBound ρ a L (y + u)) from
          measurable_const.mul hm)
      refine hroot.le.trans ?_
      rw [lintegral_const_mul c hm, lintegral_lowerMeanBound hc hy]
    · by_cases hn : y < 0
      · refine (lintegral_mono fun ω => ?_).trans
          ((dary_lintegral_exitCount_iic_le hc L (n + 1) y).trans ?_)
        · unfold CriticalProgenyMoments.badExitCount CriticalProgenyMoments.exitCount
          apply Finset.sum_le_sum
          intro k _
          exact_mod_cast (Finset.card_le_card (by
            intro u hu
            obtain ⟨hgen, htest⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨hgen, htest.1⟩))
        · rw [lowerMeanBound_of_neg hn, mul_one]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonpos_of_nonneg_of_nonpos hc.params.rho_pos.le hn.le]
      · have hnot : y ∉ Iic L := fun h => hy ⟨le_of_not_gt hn, h⟩
        have hzero : (fun ω => B (n + 1) y ω) =ᵐ[fieldLaw R] fun _ => 0 := by
          filter_upwards [ae_forall_count_eq R d hc.count] with ω hω
          simp only [B, dary_badExitCount_succ d n y ω (hω []), hnot, ite_false]
        rw [lintegral_congr_ae hzero, lintegral_zero]
        exact bot_le

private theorem dary_lintegral_returningExitCount_le (hc : CriticalLaw R d ρ a) (L y : ℝ) :
    (∫⁻ ω, returningExitCount L y ω ∂fieldLaw R) ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound ρ a L y := by
  have hinput : Measurable (fun ω : ReproductionField => (y, ω)) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (CriticalProgenyMoments.badExitCount (Iic L)
      (Ioi L) (fun z _ _ => 0 ≤ z) n y) := by
    have h := (measurable_badExitCount_nonneg L n).comp hinput
    simpa only [Function.comp_def] using h
  exact dary_lintegral_tsum_bad_le y hm (fun n => dary_lintegral_badExitCount_nonneg_le hc L n y)

private theorem dary_measure_returningExit_le_profile (hc : CriticalLaw R d ρ a) (L y : ℝ) :
    fieldLaw R {ω | returningExit L y ω} ≤
      ENNReal.ofReal (Real.exp (-ρ * L)) * lowerMeanBound ρ a L y := by
  let A : Set ReproductionField := {ω | returningExit L y ω}
  have hm : MeasurableSet A :=
    (measurableSet_returningExit L).preimage (measurable_const.prodMk measurable_id)
  have hdom : A.indicator (fun _ => (1 : ℝ≥0∞)) ≤ returningExitCount L y := by
    intro ω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      exact one_le_returningExitCount h
    · rw [Set.indicator_of_notMem h]
      exact bot_le
  change fieldLaw R A ≤ _
  rw [← lintegral_indicator_one hm]
  exact (lintegral_mono hdom).trans (dary_lintegral_returningExitCount_le hc L y)

private def daryReturningExitBound (ρ a L : ℝ) : ℝ :=
  Real.exp (-ρ * L) + overshootFactor ρ a * (1 + a / ρ) / (2 + a * L)

private theorem dary_measure_returningExit_le (hc : CriticalLaw R d ρ a)
    {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    (fieldLaw R) {ω | returningExit L y ω} ≤
      ENNReal.ofReal (daryReturningExitBound ρ a L) := by
  refine (dary_measure_returningExit_le_profile hc L y).trans ?_
  have ha := hc.params.a_pos
  have hr := hc.params.rho_pos
  have hden : 0 < 2 + a * L := by positivity
  by_cases hy : y ∈ Icc 0 L
  · rw [lowerMeanBound_of_mem hy, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd : 0 ≤ L - y := sub_nonneg.mpr hy.2
    have h₁ : Real.exp (-(ρ * (L - y))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr.le hd))
    have h₂ : (L - y) * Real.exp (-(ρ * (L - y))) ≤ ρ⁻¹ := by
      rw [Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div]
      rw [div_le_div_iff₀ (Real.exp_pos _) hr]
      nlinarith [Real.add_one_le_exp (ρ * (L - y))]
    calc
      _ = Real.exp (-(ρ * (L - y))) * lowerProfile ρ a L y := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ overshootFactor ρ a * (1 + a / ρ) / (2 + a * L) := by
        unfold lowerProfile upperProfile
        simp only [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hden.le
        have hb : Real.exp (-(ρ * (L - y))) * (1 + a * (L - y)) ≤ 1 + a / ρ := by
          calc
            _ = Real.exp (-(ρ * (L - y))) + a * ((L - y) * Real.exp (-(ρ * (L - y)))) := by
              ring
            _ ≤ 1 + a * ρ⁻¹ := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ ha.le)
            _ = _ := by rw [div_eq_mul_inv]
        rw [show Real.exp (-(ρ * (L - y))) * (overshootFactor ρ a * (1 + a * (L - y))) =
          overshootFactor ρ a * (Real.exp (-(ρ * (L - y))) * (1 + a * (L - y))) by ring]
        exact mul_le_mul_of_nonneg_left hb (overshootFactor_pos hc.params).le
      _ ≤ daryReturningExitBound ρ a L := le_add_of_nonneg_left (Real.exp_nonneg _)
  · by_cases hn : y < 0
    · rw [lowerMeanBound_of_neg hn, mul_one]
      apply ENNReal.ofReal_le_ofReal
      unfold daryReturningExitBound
      exact le_add_of_nonneg_right (by
        have := overshootFactor_pos hc.params
        positivity)
    · rw [lowerMeanBound, CriticalDaryProgenyEstimatesAux.lowerBoundary, ite_eq_right hy,
        ite_eq_right (not_lt.mpr (le_of_not_gt hn)), mul_zero, mul_zero]
      exact bot_le

private theorem tendsto_daryReturningExitBound (hc : CriticalLaw R d ρ a) :
    Tendsto (daryReturningExitBound ρ a) atTop (𝓝 0) := by
  have hmul : Tendsto (fun L : ℝ => ρ * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc.params.rho_pos).2 tendsto_id
  have hExp : Tendsto (fun L : ℝ => Real.exp (-ρ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)
  have hDen : Tendsto (fun L : ℝ => 2 + a * L) atTop atTop :=
    tendsto_const_nhds.add_atTop ((tendsto_const_mul_atTop_of_pos hc.params.a_pos).2 tendsto_id)
  change Tendsto (fun L : ℝ =>
    Real.exp (-ρ * L) + overshootFactor ρ a * (1 + a / ρ) / (2 + a * L)) atTop (𝓝 0)
  simpa only [zero_add] using hExp.add
    (tendsto_const_nhds.div_atTop hDen : Tendsto
      (fun L : ℝ => overshootFactor ρ a * (1 + a / ρ) / (2 + a * L)) atTop (𝓝 0))


end GenericReturning


section DaryReturning

variable (d : ℕ) (hd : 2 ≤ d)

private theorem ae_dary_present_positive {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x,
      ∀ u, Present (tree m.1) u → (m.1 u).1 ≤ d := by
  rw [ae_all_iff]
  intro u
  let n := u.length + 1
  let S : Set (Address → CriticalObservedReproduction) :=
    {obs | ¬(observationValue (obs u)).1 ≤ d}
  let B := criticalGenerationRestriction n ⁻¹' S
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.comp
      (measurable_observationValue.comp (measurable_pi_apply u))) measurable_const).compl
  have hB : MeasurableSet[criticalGenerationMeasurableSpace n] B := ⟨S, hS, rfl⟩
  have hcoord : MeasurableSet B := criticalGenerationMeasurableSpace_le n _ hB
  have hb : fieldLaw (sharedShiftCriticalDaryLaw d hd) B = 0 := by
    suffices h : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ω ∉ B by
      have he : {ω | ¬ω ∉ B} = B := by ext ω; simp
      rw [← he]
      exact ae_iff.mp h
    filter_upwards [ae_forall_count_eq (sharedShiftCriticalDaryLaw d hd) d
      (criticalDaryLaw_isCriticalLaw d hd).count] with ω hω
    by_cases hp : Present (tree ω) u
    · simp [n, B, S, criticalGenerationRestriction, hp, observationValue, hω u,
        restrictActive_count]
    · simp [B, S, criticalGenerationRestriction, hp, observationValue]
  have hb' : criticalDaryPositiveMarkedFieldLaw d hd x (Prod.fst ⁻¹' B) = 0 := by
    rw [← Measure.map_apply measurable_fst hcoord,
      ← trim_measurableSet_eq (criticalGenerationMeasurableSpace_le n) hB,
      ← criticalMarkedGenerationMeasure,
      CriticalDaryReverseExitFinite.positiveLaw_generation_withDensity d hd hx,
      withDensity_apply _ hB]
    have hz : originalGenerationMeasure (sharedShiftCriticalDaryLaw d hd) n B = 0 := by
      unfold originalGenerationMeasure
      rw [trim_measurableSet_eq _ hB, hb]
    rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]
  have havoid : ∀ᵐ m ∂criticalDaryPositiveMarkedFieldLaw d hd x, m.1 ∉ B := by
    apply ae_iff.mpr
    simp only [not_not]
    exact hb'
  filter_upwards [havoid] with m hgood hu
  simpa [n, B, S, criticalGenerationRestriction, hu, observationValue, restrictActive_count]
    using hgood

private theorem measure_retainedReturning_attach_dary_le {L : ℝ} (hL : 0 ≤ L)
    (x : ℝ) (K : ℕ) (s : CriticalStoppedSpineData)
    (hb : ∀ kj, criticalOffSpineSibling s kj → kj.2 ≤ d) :
    offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) s (retainedReturning L x K) ≤
      ((K * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal
        (daryReturningExitBound (sharedShiftCriticalTilt d)
          (1 - sharedShiftCriticalTilt d) L) := by
  let R := sharedShiftCriticalDaryLaw d hd
  let hmk : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => (s, fields)) :=
    measurable_const.prodMk measurable_id
  rw [offSpineAttachLaw, Measure.map_apply hmk (measurableSet_retainedReturning L x K)]
  let index (i : Fin K × Fin d) : ℕ × ℕ := (s.1 - K + i.1.val, i.2.val + 1)
  let A (i : Fin K × Fin d) : Set ((ℕ × ℕ) → ReproductionField) :=
    {fields | criticalOffSpineSibling s (index i) ∧ returningExit L
      (criticalStoppedSiblingPosition x s (index i)) (fields (index i))}
  have hcover : Prod.mk s ⁻¹' retainedReturning L x K ⊆ ⋃ i, A i := by
    rintro fields ⟨kj, hkj, hlo, hreturn⟩
    change s.1 - K < kj.1 + 1 at hlo
    have hlt : kj.1 < s.1 := hkj.1
    have hj : 1 ≤ kj.2 := hkj.2.1
    have hj2 := hb kj hkj
    let i : Fin K × Fin d := (⟨kj.1 - (s.1 - K), by omega⟩, ⟨kj.2 - 1, by omega⟩)
    have heq : index i = kj := by
      apply Prod.ext <;> dsimp [i, index] <;> omega
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change criticalOffSpineSibling s (index i) ∧ returningExit L
      (criticalStoppedSiblingPosition x s (index i)) (fields (index i))
    rw [heq]
    exact ⟨hkj, hreturn⟩
  have hterm (i : Fin K × Fin d) :
      offSpineProductLaw R s (A i) ≤ ENNReal.ofReal
        (daryReturningExitBound (sharedShiftCriticalTilt d)
          (1 - sharedShiftCriticalTilt d) L) := by
    let kj := index i
    by_cases hi : criticalOffSpineSibling s kj
    · let B : Set ReproductionField :=
        {ω | returningExit L (criticalStoppedSiblingPosition x s kj) ω}
      have hm : MeasurableSet B :=
        (measurableSet_returningExit L).preimage (measurable_const.prodMk measurable_id)
      change offSpineProductLaw R s
        {fields | criticalOffSpineSibling s kj ∧ fields kj ∈ B} ≤ _
      simp only [hi, true_and]
      change offSpineProductLaw R s ((fun fields => fields kj) ⁻¹' B) ≤ _
      rw [← Measure.map_apply (measurable_pi_apply kj) hm,
        offSpineProductLaw, Measure.infinitePi_map_eval, ite_eq_left hi]
      exact dary_measure_returningExit_le (criticalDaryLaw_isCriticalLaw d hd) hL _
    · simp [A, kj, hi]
  refine (measure_mono hcover).trans ((measure_iUnion_le A).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Fin K × Fin d, ENNReal.ofReal
        (daryReturningExitBound (sharedShiftCriticalTilt d)
          (1 - sharedShiftCriticalTilt d) L) := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [nsmul_eq_mul]

private theorem measure_retainedReturning_dary_le {L x : ℝ} (hL : 0 ≤ L)
    (hx : 0 ≤ x) (hxL : x < L) (K : ℕ) :
    criticalDaryPositiveMarkedFieldLaw d hd x
      {m | ∃ kj, criticalWindowSibling L x K m kj ∧
        criticalSiblingHasReturningExit L x m kj} ≤
      ((K * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal
        (daryReturningExitBound (sharedShiftCriticalTilt d)
          (1 - sharedShiftCriticalTilt d) L) := by
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  let D := criticalStoppedSpineData L x
  let M := fun m : CriticalMarkedField => (D m, criticalOffSpineFields L x m)
  have hm : Measurable M :=
    (measurable_criticalStoppedSpineData L x).prodMk (measurable_criticalOffSpineFields L x)
  have he : {m | ∃ kj, criticalWindowSibling L x K m kj ∧
      criticalSiblingHasReturningExit L x m kj} =ᵐ[μ] M ⁻¹' retainedReturning L x K := by
    filter_upwards [CriticalDaryReverseExitFinite.ae_positiveMarkedRay d hd hx] with m hr
    apply propext
    change (∃ kj, criticalWindowSibling L x K m kj ∧
      criticalSiblingHasReturningExit L x m kj) ↔
      ∃ kj, criticalOffSpineSibling (D m) kj ∧ (D m).1 - K < kj.1 + 1 ∧
        returningExit L (criticalStoppedSiblingPosition x (D m) kj)
          (criticalOffSpineFields L x m kj)
    constructor
    · rintro ⟨kj, hwindow, hh⟩
      have hwindow' : criticalOffSpineSibling (D m) kj ∧ (D m).1 - K < kj.1 + 1 ∧
          kj.1 + 1 ≤ criticalUpperSpineTime L x m := by
        with_unfolding_all exact hwindow
      obtain ⟨ha, hlow, _⟩ := hwindow'
      refine ⟨kj, ha, hlow, ?_⟩
      rw [stopped_sibling_position L x m hr.1 kj ha]
      with_unfolding_all exact hh
    · rintro ⟨kj, ha, hlow, hh⟩
      have ht : kj.1 < criticalUpperSpineTime L x m := ha.1
      have hwindow' : criticalWindowSibling L x K m kj := by
        with_unfolding_all exact ⟨ha, hlow, by omega⟩
      refine ⟨kj, hwindow', ?_⟩
      rw [stopped_sibling_position L x m hr.1 kj ha] at hh
      exact hh
  change μ _ ≤ _
  rw [measure_congr he, ← Measure.map_apply hm (measurableSet_retainedReturning L x K)]
  change (μ.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)))
    (retainedReturning L x K) ≤ _
  rw [CriticalDaryReverseExitFinite.positiveLaw_offSpine_independence d hd hx hxL,
    Measure.bind_apply (measurableSet_retainedReturning L x K)
      (measurable_offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd)).aemeasurable]
  change (∫⁻ s, offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) s
    (retainedReturning L x K) ∂μ.map D) ≤ _
  have hAttach : Measurable (fun s => offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd) s
    (retainedReturning L x K)) :=
    (Measure.measurable_coe (measurableSet_retainedReturning L x K)).comp
      (measurable_offSpineAttachLaw (sharedShiftCriticalDaryLaw d hd))
  rw [lintegral_map hAttach (show Measurable D from measurable_criticalStoppedSpineData L x)]
  refine (lintegral_mono_ae (g := fun _ => ((K * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal
      (daryReturningExitBound (sharedShiftCriticalTilt d)
        (1 - sharedShiftCriticalTilt d) L)) ?_).trans (by simp)
  filter_upwards [ae_dary_present_positive d hd hx,
    CriticalDaryReverseExitFinite.ae_positiveMarkedRay d hd hx] with m hb hr
  apply measure_retainedReturning_attach_dary_le d hd hL
  intro kj hkj
  have ht : kj.1 < criticalUpperSpineTime L x m := hkj.1
  have hj := hkj.2.2.2
  simp only [D, criticalStoppedSpineData, ht, ↓reduceIte, restrictActive_count] at hj
  exact hj.trans (hb _ (hr.1 kj.1))

private theorem tendsto_stoppedHistory_dary_probability {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalDaryPositiveMarkedFieldLaw d hd x
      {m | K < criticalUpperSpineTime L x m}).toReal) atTop (𝓝 1) := by
  apply (tendsto_criticalDaryMarkedStrictAboveHistoryMass d hd hx K).congr'
  filter_upwards [eventually_gt_atTop x] with L hxL
  congr 1
  apply measure_congr
  filter_upwards [ae_criticalDaryUpperSpineTime_eq_firstStrictAbove d hd hx hxL] with m hm
  have he : firstStrictAbove L (criticalMarkedPath x m) =
      (criticalUpperSpineTime L x m : ℕ∞) := by
    rw [← hm.2, ENat.natCast_toNat_eq_self.mpr hm.1]
  rw [mem_markedStrictAboveHistoryEvent, he]
  simp

/-- AHZ `lemnonkilled`: no returning exits has asymptotically full positive marked mass. -/
theorem tendstoNoReturning {x : ℝ} (hx : 0 ≤ x) (K : ℕ) :
    Tendsto (fun L : ℝ => (criticalDaryPositiveMarkedFieldLaw d hd x
      (criticalNoReturningExitEvent L x K)).toReal) atTop (𝓝 1) := by
  classical
  let ρ := sharedShiftCriticalTilt d
  let a := 1 - sharedShiftCriticalTilt d
  let hc := criticalDaryLaw_isCriticalLaw d hd
  let μ := criticalDaryPositiveMarkedFieldLaw d hd x
  let _ : IsProbabilityMeasure μ := criticalDaryPositiveMarkedFieldLaw_probability d hd hx
  let H (L : ℝ) : Set CriticalMarkedField := {m | K < criticalUpperSpineTime L x m}
  let B (L : ℝ) : Set CriticalMarkedField :=
    {m | ∃ kj, criticalWindowSibling L x K m kj ∧ criticalSiblingHasReturningExit L x m kj}
  let b := daryReturningExitBound ρ a
  have hb : Tendsto (fun L : ℝ => ((K * d : ℕ) : ℝ) * b L) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_daryReturningExitBound hc).const_mul ((K * d : ℕ) : ℝ)
  have hlower : Tendsto (fun L : ℝ => (μ (H L)).toReal - ((K * d : ℕ) : ℝ) * b L)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_stoppedHistory_dary_probability d hd hx K).sub hb
  apply hlower.squeeze' tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop x] with L hxL
    have hL := hx.trans hxL.le
    let A := criticalNoReturningExitEvent L x K
    have hcover : H L ⊆ A ∪ B L := by
      intro m hm
      by_cases h : m ∈ B L
      · exact Or.inr h
      · apply Or.inl
        with_unfolding_all exact ⟨hm, fun kj hkj hr => h ⟨kj, hkj, hr⟩⟩
    have hsum : μ (H L) ≤ μ A + μ (B L) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ A, measure_ne_top μ (B L)⟩) hsum
    rw [ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ (B L))] at hreal
    have hbad := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      (measure_retainedReturning_dary_le d hd hL hx hxL K)
    have hb₀ : 0 ≤ b L := by
      unfold b daryReturningExitBound
      have ha := hc.params.a_pos
      have hr := hc.params.rho_pos
      have ho := overshootFactor_pos hc.params
      positivity
    change (μ (B L)).toReal ≤ _ at hbad
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hb₀] at hbad
    change (μ (H L)).toReal - ((K * d : ℕ) : ℝ) * b L ≤ (μ A).toReal
    linarith
  · exact Eventually.of_forall fun _ => measureReal_le_one



private theorem mem_noReturning_lawFree {L x : ℝ} {K : ℕ} {m : CriticalMarkedField} :
    m ∈ criticalNoReturningExitEvent L x K ↔
      (K < criticalUpperSpineTime L x m ∧ ∀ kj : ℕ × ℕ,
        criticalWindowSibling L x K m kj → ¬criticalSiblingHasReturningExit L x m kj) :=
  Iff.rfl

private theorem offSpineStart_lawFree (x : ℝ) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    criticalOffSpineStart x m kj =
      position x m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) :=
  rfl

private theorem offSpineFields_active_lawFree {L x : ℝ} {m : CriticalMarkedField}
    {kj : ℕ × ℕ}
    (ha : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    criticalOffSpineFields L x m kj =
      criticalDescendantField m.1 (criticalSpineAddress m.2 kj.1 ++ [kj.2]) := by
  simp only [criticalOffSpineFields, ha, ↓reduceIte]

private theorem offSpineFields_inactive_lawFree {L x : ℝ} {m : CriticalMarkedField}
    {kj : ℕ × ℕ}
    (ha : ¬criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    criticalOffSpineFields L x m kj = criticalEmptyField := by
  simp only [criticalOffSpineFields, ha, ↓reduceIte]


private theorem localExitMeasure_eq_of_noReturning_lawFree {L x : ℝ} {K : ℕ}
    {m : CriticalMarkedField} (hm : m ∈ criticalNoReturningExitEvent L x K)
    {kj : ℕ × ℕ} (hkj : criticalWindowSibling L x K m kj) (P : Address → Prop) :
    let _ : MeasurableSpace Address := ⊤
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ∈ Set.Icc 0 L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧ P u), Measure.dirac u) =
    Measure.sum (fun n : ℕ =>
      ∑ u ∈ (generation (tree (criticalOffSpineFields L x m kj)) n).filter (fun u =>
        ((∀ k < u.length, position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) (u.take k) ≤ L) ∧
        L < position (criticalOffSpineStart x m kj)
          (criticalOffSpineFields L x m kj) u) ∧ P u), Measure.dirac u) :=
  binaryReverseExit_localExitMeasure_eq_of_noReturning hm hkj P


private theorem tiltedGood_eq_raw_lawFree (ρ κ L y : ℝ) (field : ReproductionField) :
    let _ : MeasurableSpace Address := ⊤
    tiltedHighBarrierGoodExitAddressMeasure ρ κ L y field =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
            L < position y field u) ∧
          GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) y field u), Measure.dirac u := by
  let _ : MeasurableSpace Address := ⊤
  dsimp only
  unfold tiltedHighBarrierGoodExitAddressMeasure criticalUpperExit
  congr 1
  funext n
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  have hp : Present (tree field) u := (mem_generation _ _ _).mp hu |>.1
  by_cases h : (((∀ k < u.length, position y field (u.take k) ∈ Set.Icc 0 L) ∧
      L < position y field u) ∧ GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) y field u)
  · simp [h, hp]
  · simp only [hp, true_and]

private theorem nonkilledTiltedGood_eq_raw_lawFree (ρ κ L y : ℝ)
    (field : ReproductionField) :
    let _ : MeasurableSpace Address := ⊤
    nonkilledTiltedHighBarrierGoodExitAddressMeasure ρ κ L y field =
      Measure.sum fun n : ℕ =>
        ∑ u ∈ (generation (tree field) n).filter (fun u =>
          ((∀ k < u.length, position y field (u.take k) ≤ L) ∧
            L < position y field u) ∧
          GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) y field u), Measure.dirac u := by
  let _ : MeasurableSpace Address := ⊤
  dsimp only
  unfold nonkilledTiltedHighBarrierGoodExitAddressMeasure criticalFirstUpperExit
  congr 1
  funext n
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  have hp : Present (tree field) u := (mem_generation _ _ _).mp hu |>.1
  by_cases h : (((∀ k < u.length, position y field (u.take k) ≤ L) ∧
      L < position y field u) ∧ GoodSiblingPath ρ (L + 2 * Real.log κ / ρ) y field u)
  · simp [h, hp]
  · simp only [hp, true_and]

theorem goodSiblingPath_append_lawFree (ρ B x : ℝ) (ω : ReproductionField)
    (v u : Address) :
    GoodSiblingPath ρ B x ω (v ++ u) ↔ GoodSiblingPath ρ B x ω v ∧
      GoodSiblingPath ρ B (position x ω v) (criticalDescendantField ω v) u :=
  binaryReverseExit_goodSiblingPath_append ρ B x ω v u

theorem noReturning_of_exitEquality_lawFree {L x : ℝ} {m : CriticalMarkedField}
    (kj : ℕ × ℕ) (heq : criticalGlobalKilledExitAddressMeasure L x m kj =
      criticalGlobalNonkilledExitAddressMeasure L x m kj) :
    ¬criticalSiblingHasReturningExit L x m kj :=
  binaryReverseExit_noReturning_of_exitEquality kj heq

theorem measurableSet_noReturning_lawFree (L x : ℝ) (K : ℕ) :
    MeasurableSet (criticalNoReturningExitEvent L x K) :=
  binaryReverseExit_measurableSet_noReturning L x K

end DaryReturning

end BGW.BranchingRandomWalk.CriticalDaryReverseExitFinite
