/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCutRows
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCharacteristicScore
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxWeightShift
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMarkedMean
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxWeightMean

/-!
# The deviation events for frontier-weight and characteristic rows

At a later cut, the earlier frontier times and the daughter scores are determined by the
observed litters and marks.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The part of the raw frontier scheduled to be born in the sampling window. -/
def nearCut (t b : ℝ) (r : ReproductionField) : Set Address :=
  {u | u ∈ cutFrontier t r ∧ position 0 r u ≤ t + b}

private theorem measurableSet_mem_nearCut (t b : ℝ) (u : Address) :
    MeasurableSet {r : ReproductionField | u ∈ nearCut t b r} :=
  (measurableSet_mem_cutFrontier t u).inter (measurableSet_le
    (measurable_position 0 u) measurable_const)

private theorem measurable_nearCut_ncard (t b : ℝ) :
    Measurable (fun r => ((nearCut t b r).ncard : ℝ)) := by
  let f (u : Address) := {r : ReproductionField | u ∈ nearCut t b r}.indicator
    (1 : ReproductionField → ℝ≥0∞)
  have hf : ∀ u, Measurable (f u) :=
    fun u => measurable_const.indicator (measurableSet_mem_nearCut t b u)
  have he (r : ReproductionField) : (∑' u, f u r).toReal = ((nearCut t b r).ncard : ℝ) := by
    let S := nearCut t b r
    change (∑' u, S.indicator (fun _ => (1 : ℝ≥0∞)) u).toReal = (S.ncard : ℝ)
    rw [← tsum_subtype, ENNReal.tsum_set_one]
    by_cases h : S.Finite
    · rw [h.cast_ncard_eq.symm]
      simp
    · have hi : S.Infinite := h
      simp [hi.encard_eq, hi.ncard]
  have hs : Measurable (fun r => ∑' u : Address, f u r) := by
    apply Measurable.tsum
    exact hf
  simpa only [he] using hs.ennreal_toReal

/-- The raw score at the observation time, discounted from the cut to the daughter's birth.
The real `tsum` has the zero default when its summand is not summable. -/
def fieldWeightRowError (t s b : ℝ) (r : ReproductionField) : ℝ :=
  ∑' u : nearCut t b r, Real.exp (t - position 0 r u) *
    (fieldFrontierWeight (t + s - position 0 r u) (fun a => r (u.val ++ a)) - 1)

private def fieldWeightRowTerm (t s : ℝ) (r : ReproductionField) (u : Address) : ℝ :=
  Real.exp (t - position 0 r u) *
    (fieldFrontierWeight (t + s - position 0 r u) (fun a => r (u ++ a)) - 1)

private theorem fieldWeightRowError_eq_tsum (t s b : ℝ) (r : ReproductionField) :
    fieldWeightRowError t s b r = ∑' u, (nearCut t b r).indicator (fieldWeightRowTerm t s r) u :=
  tsum_subtype (nearCut t b r) (fieldWeightRowTerm t s r)

private theorem measurable_fieldWeightRowError (t s b : ℝ) :
    Measurable (fieldWeightRowError t s b) := by
  change Measurable (fun r => fieldWeightRowError t s b r)
  simp only [fieldWeightRowError_eq_tsum]
  apply Measurable.tsum
  intro u
  have htime := measurable_position 0 u
  have hsub : Measurable (fun (r : ReproductionField) (a : Address) => r (u ++ a)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hw := measurable_fieldFrontierWeight.comp
    (((measurable_const (a := t + s)).sub htime).prodMk hsub)
  exact (((measurable_const (a := t)).sub htime).exp.mul (hw.sub_const 1)).indicator
    (measurableSet_mem_nearCut t b u)

/-- The deviation event on a fixed raw field uses the wider row even if the observation lag
is shorter than the sampling horizon. An infinite near cut has `ncard = 0`. -/
def fieldWeightRowBad (t s b ε : ℝ) : Set ReproductionField :=
  {r | ε * (nearCut t b r).ncard ≤ |fieldWeightRowError t s b r|}

/-- The deviation event is measurable on the raw field. -/
theorem measurableSet_fieldWeightRowBad (t s b ε : ℝ) :
    MeasurableSet (fieldWeightRowBad t s b ε) := by
  simpa only [fieldWeightRowBad, Real.norm_eq_abs, Pi.mul_apply] using
    measurableSet_le (measurable_const.mul (measurable_nearCut_ncard t b))
      (measurable_fieldWeightRowError t s b).norm

private theorem nearCut_congr {t b : ℝ} {r r' : ReproductionField}
    (hr : ∀ v ∈ cutPast t r, r v = r' v) :
    nearCut t b r = nearCut t b r' ∧
      ∀ u ∈ nearCut t b r, position 0 r u = position 0 r' u := by
  obtain ⟨_, hf, ht⟩ := cut_congr hr
  refine ⟨?_, fun u hu => ht u (Or.inr hu.1)⟩
  ext u
  by_cases hu : u ∈ cutFrontier t r
  · have hu' : u ∈ cutFrontier t r' := hf ▸ hu
    simp only [nearCut, mem_ofPred_eq, hu, hu', true_and, ht u (Or.inr hu)]
  · have hu' : u ∉ cutFrontier t r' := hf ▸ hu
    simp [nearCut, hu, hu']

/-- Only the litters observed by the observation time enter the weight-deviation event. -/
theorem mem_fieldWeightRowBad_congr {t s b ε : ℝ} {r r' : ReproductionField} (hs : 0 ≤ s)
    (hr : ∀ v ∈ cutPast (t + s) r, r v = r' v) :
    r ∈ fieldWeightRowBad t s b ε ↔ r' ∈ fieldWeightRowBad t s b ε := by
  have hts : t ≤ t + s := le_add_of_nonneg_right hs
  have h' : ∀ v ∈ cutPast t r, r v = r' v :=
    fun v hv => hr v ⟨hv.1, fun w hw => (hv.2 w hw).trans hts⟩
  obtain ⟨hnear, htime⟩ := nearCut_congr (b := b) h'
  have hscore : fieldWeightRowError t s b r = fieldWeightRowError t s b r' := by
    simp only [fieldWeightRowError_eq_tsum]
    rw [← hnear]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ nearCut t b r
    · have h := fieldFrontierWeight_daughter_congr hts hu.1 hr
      rw [indicator_of_mem hu, indicator_of_mem hu, fieldWeightRowTerm, fieldWeightRowTerm,
        h, htime u hu]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
  change (ε * (nearCut t b r).ncard ≤ |fieldWeightRowError t s b r|) ↔
    (ε * (nearCut t b r').ncard ≤ |fieldWeightRowError t s b r'|)
  rw [hnear, hscore]

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

private def observedLitter {K : Type*} (y : Address → Bool × (Reproduction × K)) :
    ReproductionField :=
  fun u => (y u).2.1

/-- The frontier-weight deviation event is adapted at the later observation cut, including
on fields with ties or an infinite cut. -/
theorem fieldWeightRowBad_measurableSet_cutFiltration {K : Type*} [MeasurableSpace K]
    (k₀ : K) (X : Address → Ω → K)
    (hX : ∀ u, Measurable (fun ω => (M.reproduction u ω, X u ω))) (t s b ε : ℝ) (hs : 0 ≤ s) :
    MeasurableSet[cutFiltration k₀ M X hX (t + s)]
      {ω | (fun u => M.reproduction u ω) ∈ fieldWeightRowBad t s b ε} := by
  refine MeasurableSpace.measurableSet_comap.mpr ⟨observedLitter ⁻¹' fieldWeightRowBad t s b ε,
    (measurableSet_fieldWeightRowBad t s b ε).preimage
      (Measurable.of_eval fun _ =>
        measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _))),
    ?_⟩
  ext ω
  let r : ReproductionField := fun u => M.reproduction u ω
  let r' := observedLitter (cutObservation k₀ M X (t + s) ω)
  have he (u : Address) (hu : u ∈ cutPast (t + s) r) : r u = r' u := by
    simp [r', observedLitter, cutObservation, readCut, r, hu]
  exact (mem_fieldWeightRowBad_congr hs he).symm

/-- On positive-age realizations the raw event represents the deviation of the actual
coming-generation row. -/
theorem mem_fieldWeightRowBad_iff (ω : Ω) (t s b ε : ℝ) (hsb : s ≤ b)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    (fun u => M.reproduction u ω) ∈ fieldWeightRowBad t s b ε ↔
      ε * (nearGeneration M t b ω).ncard ≤ |nearDaughterWeightError M t s ω| := by
  let r : ReproductionField := fun u => M.reproduction u ω
  have hnear : nearCut t b r = nearGeneration M t b ω := by
    ext u
    simp only [nearCut, nearGeneration, mem_ofPred_eq, cutFrontier_eq_comingGeneration M t ω hpos,
      M.birthTime_eq, r]
  have hrow : fieldWeightRowError t s b r = nearDaughterWeightError M t s ω := by
    unfold fieldWeightRowError
    rw [nearDaughterWeightError_eq_wider_row M t s b hsb ω, hnear]
    apply tsum_congr
    intro u
    rw [daughterWeight_eq_fieldFrontierWeight M _ _ ω hpos, M.birthTime_eq]
  change (ε * (nearCut t b r).ncard ≤ |fieldWeightRowError t s b r|) ↔ _
  rw [hnear, hrow]

private abbrev WeightRowMark := Reproduction × (ℝ → ℝ)

private def cellDaughterBirthTime (P D : Set Address) (x : P → WeightRowMark) (u : D) : ℝ :=
  position 0 (restoreCut P fun v => (x v).1) u

private theorem measurable_cellDaughterBirthTime (P D : Set Address) (u : D) :
    Measurable (fun x => cellDaughterBirthTime P D x u) :=
  ((measurable_position 0 u).comp (measurable_restoreCut P)).comp
    (Measurable.of_eval fun _ => measurable_fst.comp (measurable_pi_apply _))

private def cellNear (P D : Set Address) [Fintype D] (t b : ℝ) (x : P → WeightRowMark) :
    Finset D :=
  Finset.univ.filter fun u => cellDaughterBirthTime P D x u ≤ t + b

private def cellScore (P D : Set Address) (t s : ℝ)
    (z : (P → WeightRowMark) × (D × Address → WeightRowMark)) (u : D) : ℝ :=
  let σ := cellDaughterBirthTime P D z.1 u
  Real.exp (t - σ) * (fieldFrontierWeight (t + s - σ) (fun a => (z.2 (u, a)).1) - 1)

private theorem measurable_cellScore (P D : Set Address) (t s : ℝ) (u : D) :
    Measurable (fun z => cellScore P D t s z u) := by
  have htime : Measurable (fun z : (P → WeightRowMark) × (D × Address → WeightRowMark) =>
      cellDaughterBirthTime P D z.1 u) :=
    (measurable_cellDaughterBirthTime P D u).comp measurable_fst
  have hr : Measurable (fun (z : (P → WeightRowMark) × (D × Address → WeightRowMark))
      (v : Address) => (z.2 (u, v)).1) := Measurable.of_eval fun v =>
    measurable_fst.comp ((measurable_pi_apply (u, v)).comp measurable_snd)
  have hw := measurable_fieldFrontierWeight.comp
    (((measurable_const (a := t + s)).sub htime).prodMk hr)
  exact ((measurable_const (a := t)).sub htime).exp.mul (hw.sub_const 1)

private def cellBad (P D : Set Address) [Fintype D] (t s b ε : ℝ) :
    Set ((P → WeightRowMark) × (D × Address → WeightRowMark)) :=
  {z | ε * (cellNear P D t b z.1).card ≤
    |∑ u ∈ cellNear P D t b z.1, cellScore P D t s z u|}

private theorem measurableSet_cellBad (P D : Set Address) [Fintype D] (t s b ε : ℝ) :
    MeasurableSet (cellBad P D t s b ε) := by
  have htest (u : D) : MeasurableSet {z : (P → WeightRowMark) × (D × Address → WeightRowMark) |
      cellDaughterBirthTime P D z.1 u ≤ t + b} :=
    measurableSet_le ((measurable_cellDaughterBirthTime P D u).comp measurable_fst) measurable_const
  have hc : Measurable (fun z : (P → WeightRowMark) × (D × Address → WeightRowMark) =>
      ((cellNear P D t b z.1).card : ℝ)) := by
    simp only [cellNear, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.measurable_sum _ fun u _ =>
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_const.ite (htest u) measurable_const)
  have hs : Measurable (fun z => ∑ u ∈ cellNear P D t b z.1, cellScore P D t s z u) := by
    simp only [cellNear, Finset.sum_filter]
    exact Finset.measurable_sum _ fun u _ =>
      (measurable_cellScore P D t s u).ite (htest u) measurable_const
  simpa only [cellBad, Real.norm_eq_abs, Pi.mul_apply] using
    measurableSet_le (measurable_const.mul hc) hs.norm

private theorem cellDaughterBirthTime_eq {P D : Set Address} {t : ℝ}
    {r : ReproductionField} (hr : r ∈ cutCell t P D) (m : Address → ℝ → ℝ) (u : D) :
    cellDaughterBirthTime P D (fun v => (r v, m v)) u = position 0 r u := by
  let r' := restoreCut P (fun v => r v)
  have he (v : Address) (hv : v ∈ cutPast t r) : r v = r' v := by
    have hP : v ∈ P := hr.1 ▸ hv
    simp [r', restoreCut, hP]
  exact ((cut_congr he).2.2 u (Or.inr (hr.2.symm ▸ u.2))).symm

private theorem cellBad_matches {P D : Set Address} [Fintype D] (t s b ε : ℝ)
    {r : ReproductionField} (hr : r ∈ cutCell t P D) (m : Address → ℝ → ℝ) :
    r ∈ fieldWeightRowBad t s b ε ↔
      (fun u : P => (r u, m u), fun p : D × Address => (r (p.1.val ++ p.2), m (p.1.val ++ p.2))) ∈
        cellBad P D t s b ε := by
  let x (u : P) : WeightRowMark := (r u, m u)
  let y (p : D × Address) : WeightRowMark := (r (p.1.val ++ p.2), m (p.1.val ++ p.2))
  let S := cellNear P D t b x
  have htime (u : D) : cellDaughterBirthTime P D x u = position 0 r u :=
    cellDaughterBirthTime_eq hr m u
  have hS (u : D) : u ∈ S ↔ (u : Address) ∈ nearCut t b r := by
    have hu' : (u : Address) ∈ cutFrontier t r := hr.2.symm ▸ u.2
    simp [S, cellNear, nearCut, htime u, hu']
  let e : (S : Set D) ≃ nearCut t b r :=
    { toFun := fun u => ⟨u.val.val, (hS u.val).mp u.2⟩
      invFun := fun u =>
        let v : D := ⟨u.val, hr.2 ▸ u.2.1⟩
        ⟨v, (hS v).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : (nearCut t b r).ncard = S.card := by
    rw [← Set.ncard_congr' e]
    simp
  have hs : fieldWeightRowError t s b r = ∑ u ∈ S, cellScore P D t s (x, y) u := by
    rw [fieldWeightRowError, ← e.tsum_eq]
    calc
      _ = ∑' u : (S : Set D), cellScore P D t s (x, y) u := by
        apply tsum_congr
        intro u
        simp only [cellScore, htime, y]
        rfl
      _ = _ := Finset.tsum_subtype _ _
  change (ε * (nearCut t b r).ncard ≤ |fieldWeightRowError t s b r|) ↔
    (ε * S.card ≤ |∑ u ∈ S, cellScore P D t s (x, y) u|)
  rw [hc, hs]

variable [IsProbabilityMeasure M.law]

private def nearCutEquiv (t b : ℝ) (r : ReproductionField) (h : (nearCut t b r).Finite) :
    Fin (nearCut t b r).ncard ≃ nearCut t b r := by
  let _ := h.fintype
  exact (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (nearCut t b r))).symm

private def selectedBirthTime (t b : ℝ) (r : ReproductionField) (i : Fin (nearCut t b r).ncard) :
    ℝ :=
  if h : (nearCut t b r).Finite then position 0 r (nearCutEquiv t b r h i) else t

private def rowScore (t s b σ : ℝ) (r : ReproductionField) : ℝ :=
  Real.exp (min 0 (t - σ)) * min (fieldFrontierWeight (t + s - σ) r) (frontierEnvelope b r)

private theorem measurable_rowScore (t s b σ : ℝ) : Measurable (rowScore t s b σ) :=
  measurable_const.mul ((measurable_fieldFrontierWeight.comp
    (measurable_const.prodMk measurable_id)).min (measurable_frontierEnvelope b))

private theorem fieldFrontierWeight_nonneg (a : ℝ) (r : ReproductionField) :
    0 ≤ fieldFrontierWeight a r := by
  unfold fieldFrontierWeight
  split_ifs
  · exact zero_le_one
  · exact tsum_nonneg fun u => indicator_nonneg (fun _ _ => Real.exp_nonneg _) u

private theorem rowScore_bounds (t s b σ : ℝ) (r : ReproductionField) :
    0 ≤ rowScore t s b σ r ∧ rowScore t s b σ r ≤ frontierEnvelope b r := by
  have hz := le_min (fieldFrontierWeight_nonneg (t + s - σ) r) (frontierEnvelope_nonneg b r)
  refine ⟨mul_nonneg (Real.exp_nonneg _) hz, ?_⟩
  calc
    rowScore t s b σ r ≤ 1 * min (fieldFrontierWeight (t + s - σ) r) (frontierEnvelope b r) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (min_le_left _ _)) hz
    _ ≤ _ := by simp only [one_mul, min_le_right]

private theorem map_selectDaughterReproduction (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) {D : Type*} (n : ℕ) (e : Fin n ↪ D) :
    Measure.map (fun x (i : Fin n) (a : Address) => (x (e i, a)).1)
      (Measure.infinitePi fun _ : D × Address =>
        M.law.map (fun ω => (M.reproduction [] ω, χ ω []))) =
      Measure.pi (fun _ : Fin n => M.law.map (fun ω (a : Address) => M.reproduction a ω)) := by
  let X (ω : Ω) : WeightRowMark := (M.reproduction [] ω, χ ω [])
  let Q := M.law.map X
  have hX : Measurable X := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 []
  have hR : Measurable (fun ω (a : Address) => M.reproduction a ω) :=
    Measurable.of_eval fun a => measurable_fst.comp
      (((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 a)
  let _ : IsProbabilityMeasure (M.law.map (fun ω (a : Address) => M.reproduction a ω)) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2
    inferInstance
  let f (x : D × Address → WeightRowMark) (i : Fin n) (a : Address) := x (e i, a)
  let g (x : Fin n → Address → WeightRowMark) (i : Fin n) (a : Address) := (x i a).1
  have hf : Measurable f := Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    measurable_pi_apply _
  have hg : Measurable g := Measurable.of_eval fun i => Measurable.of_eval fun a =>
    measurable_fst.comp ((measurable_pi_apply a).comp (measurable_pi_apply i))
  change (Measure.infinitePi fun _ : D × Address => Q).map (g ∘ f) = _
  rw [← Measure.map_map hg hf, map_selectDaughterArrays Q n e, ← Measure.infinitePi_eq_pi]
  have hfst : Measurable (fun x : Address → WeightRowMark => fun a => (x a).1) :=
    Measurable.of_eval fun _ => measurable_fst.comp (measurable_pi_apply _)
  rw [show g = (fun x i => (fun a : Address => (x i a).1)) from rfl,
    Measure.infinitePi_map_pi _ (fun _ => hfst)]
  rw [← Measure.infinitePi_eq_pi (fun _ : Fin n =>
    M.law.map (fun ω (a : Address) => M.reproduction a ω))]
  congr 1
  funext i
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_fst),
    map_reproductionField_of_regular M χ hχ]
  congr 1
  funext a
  rw [Measure.map_map measurable_fst hX]
  rfl

private def daughterDeviation (t s b ε : ℝ) (r : ReproductionField) (L : Measure ReproductionField)
    (x : Fin (nearCut t b r).ncard → ReproductionField) : Prop :=
  ε * (nearCut t b r).ncard ≤
    |(∑ i, rowScore t s b (selectedBirthTime t b r i) (x i)) -
      ∑ i, ∫ y, rowScore t s b (selectedBirthTime t b r i) y ∂L|

private theorem ae_daughterDeviation_iff {ι : Type*} [Fintype ι]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (t s b : ℝ) (hsb : s ≤ b) (σ : ι → ℝ) (hσ : ∀ i, t < σ i) :
    let L := M.law.map (fun ω (u : Address) => M.reproduction u ω)
    ∀ᵐ x ∂(Measure.pi fun _ : ι => L),
      (∑ i, rowScore t s b (σ i) (x i)) - (∑ i, ∫ y, rowScore t s b (σ i) y ∂L) =
        ∑ i, Real.exp (t - σ i) * (fieldFrontierWeight (t + s - σ i) (x i) - 1) := by
  intro L
  obtain ⟨hm, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hr : Measurable (fun (ω : Ω) (u : Address) => M.reproduction u ω) :=
    Measurable.of_eval hm
  let _ : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have hscore (i : ι) : rowScore t s b (σ i) =ᵐ[L] fun r =>
      Real.exp (t - σ i) * fieldFrontierWeight (t + s - σ i) r := by
    have ha : t + s - σ i ≤ b := by linarith [hσ i]
    filter_upwards [ae_fieldFrontierWeight_le_frontierEnvelope M χ hχ hint hp hone b _ ha]
      with r hr
    simp [rowScore, min_eq_right (sub_nonpos.mpr (hσ i).le), min_eq_left hr]
  have hmean (i : ι) : (∫ y, rowScore t s b (σ i) y ∂L) = Real.exp (t - σ i) := by
    rw [integral_congr_ae (hscore i), integral_const_mul,
      integral_fieldFrontierWeight_eq_one M χ hχ hint hp hone, mul_one]
  have hpoint (i : ι) : ∀ᵐ x ∂(Measure.pi fun _ : ι => L),
      rowScore t s b (σ i) (x i) =
        Real.exp (t - σ i) * fieldFrontierWeight (t + s - σ i) (x i) := by
    rw [← Measure.infinitePi_eq_pi]
    exact (measurePreserving_eval_infinitePi (fun _ : ι => L) i).quasiMeasurePreserving.ae
      (hscore i)
  filter_upwards [ae_all_iff.2 hpoint] with x hx
  simp_rw [hx, hmean, mul_sub, mul_one, Finset.sum_sub_distrib]

private theorem cellBad_measure_eq_daughterDeviation
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (t s b ε : ℝ) (hsb : s ≤ b) (P D : Set Address) [Fintype D]
    (r : ReproductionField) (hr : r ∈ cutCell t P D) (m : Address → ℝ → ℝ) :
    let Q := M.law.map (fun ω => (M.reproduction [] ω, χ ω []))
    let L := M.law.map (fun ω (u : Address) => M.reproduction u ω)
    (Measure.infinitePi fun _ : D × Address => Q)
      (Prod.mk (fun u : P => (r u, m u)) ⁻¹' cellBad P D t s b ε) =
      (Measure.pi fun _ : Fin (nearCut t b r).ncard => L)
        {x | daughterDeviation t s b ε r L x} := by
  intro Q L
  let x (u : P) : WeightRowMark := (r u, m u)
  let S := cellNear P D t b x
  let n := (nearCut t b r).ncard
  have hf : (nearCut t b r).Finite := (Set.toFinite D).subset fun _ hu => hr.2 ▸ hu.1
  let e := nearCutEquiv t b r hf
  let j : Fin n ↪ D :=
    ⟨fun i => ⟨(e i).val, hr.2 ▸ (e i).2.1⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun v : D => v.val) h))⟩
  have ht (u : D) : cellDaughterBirthTime P D x u = position 0 r u :=
    cellDaughterBirthTime_eq hr m u
  have hS (u : D) : u ∈ S ↔ (u : Address) ∈ nearCut t b r := by
    have hu' : (u : Address) ∈ cutFrontier t r := hr.2.symm ▸ u.2
    simp [S, cellNear, nearCut, ht u, hu']
  let e' : Fin n ≃ (S : Set D) :=
    { toFun := fun i => ⟨j i, (hS (j i)).mpr (e i).2⟩
      invFun := fun u => e.symm ⟨u.val.val, (hS u.val).mp u.2⟩
      left_inv := fun i => e.symm_apply_apply i
      right_inv := fun u => by
        apply Subtype.ext
        apply Subtype.ext
        change (e (e.symm ⟨u.val.val, (hS u.val).mp u.2⟩)).val = u.val.val
        exact congrArg (fun v : nearCut t b r => v.val)
          (e.apply_symm_apply ⟨u.val.val, (hS u.val).mp u.2⟩) }
  have hcard : S.card = n := by
    simpa using (Fintype.card_congr e').symm
  let σ := selectedBirthTime t b r
  have hσ (i : Fin n) : σ i = position 0 r (j i) := by
    change selectedBirthTime t b r i = position 0 r (j i)
    rw [selectedBirthTime, dite_eq_left hf]
    rfl
  have hσgt (i : Fin n) : t < σ i := by
    rw [hσ]
    have hu : (j i).val ∈ cutFrontier t r := hr.2.symm ▸ (j i).2
    obtain ⟨_, _, _, _, _, h⟩ := hu
    exact h
  let f (y : D × Address → WeightRowMark) (i : Fin n) (a : Address) := (y (j i, a)).1
  have hfm : Measurable f := Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    measurable_fst.comp (measurable_pi_apply _)
  let A₀ : Set (Fin n → ReproductionField) := {y | ε * n ≤
    |∑ i, Real.exp (t - σ i) * (fieldFrontierWeight (t + s - σ i) (y i) - 1)|}
  have hsum : Measurable (fun y : Fin n → ReproductionField =>
      ∑ i, Real.exp (t - σ i) * (fieldFrontierWeight (t + s - σ i) (y i) - 1)) :=
    Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_fieldFrontierWeight.comp
        (measurable_const.prodMk (measurable_pi_apply i))).sub_const 1)
  have hA₀ : MeasurableSet A₀ := by
    simpa only [A₀, ← Real.norm_eq_abs] using measurableSet_le measurable_const hsum.norm
  have hpre : Prod.mk x ⁻¹' cellBad P D t s b ε = f ⁻¹' A₀ := by
    ext y
    change (ε * S.card ≤ |∑ u ∈ S, cellScore P D t s (x, y) u|) ↔
      (ε * n ≤ |∑ i, Real.exp (t - σ i) * (fieldFrontierWeight (t + s - σ i) (f y i) - 1)|)
    have hsum' : (∑ i : Fin n, cellScore P D t s (x, y) (j i)) =
        ∑ u ∈ S, cellScore P D t s (x, y) u := by
      refine Finset.sum_bij (fun i _ => j i) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun i _ => (e' i).2
      · exact fun i _ i' _ h => j.injective h
      · intro u hu
        obtain ⟨i, hi⟩ := e'.surjective ⟨u, hu⟩
        exact ⟨i, Finset.mem_univ _, congrArg (fun v : (S : Set D) => v.val) hi⟩
    rw [hcard, ← hsum']
    simp only [cellScore, hσ, ht, f]
    rfl
  change (Measure.infinitePi fun _ : D × Address => Q) (Prod.mk x ⁻¹' _) = _
  rw [hpre, ← Measure.map_apply hfm hA₀, map_selectDaughterReproduction M χ hχ n j]
  apply measure_congr
  filter_upwards [ae_daughterDeviation_iff M χ hχ hint hp hone t s b hsb σ hσgt] with y hy
  apply propext
  change (ε * n ≤ |∑ i, Real.exp (t - σ i) *
      (fieldFrontierWeight (t + s - σ i) (y i) - 1)|) ↔ daughterDeviation t s b ε r L y
  unfold daughterDeviation
  rw [hy]

private theorem ae_condExp_weightRow_le
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (t s b ε : ℝ) (hsb : s ≤ b) :
    let L := M.law.map (fun ω (u : Address) => M.reproduction u ω)
    let r (ω : Ω) : ReproductionField := fun u => M.reproduction u ω
    let B := r ⁻¹' fieldWeightRowBad t s b ε
    ∀ᵐ ω ∂M.law, (M.law[B.indicator (1 : Ω → ℝ) |
      cutFiltration (fun _ => 0) M (fun u η => χ η u)
        ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 t]) ω ≤
      ((Measure.pi fun _ : Fin (nearCut t b (r ω)).ncard => L)
        {y | daughterDeviation t s b ε (r ω) L y}).toReal := by
  intro L r B
  have hX := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  have hr : Measurable r := Measurable.of_eval fun u => measurable_fst.comp (hX u)
  apply ae_cutCondExp_le_of_finite_cells M χ hχ t hp
    ((ae_finite_births_of_regular M hint hp hone χ hχ).mono fun _ h => h t)
    ((measurableSet_fieldWeightRowBad t s b ε).preimage hr)
  intro ω hposω hfinω P D X past daughters
  let _ := (finite_comingGeneration M t ω hfinω).fintype
  refine ⟨cellBad P D t s b ε, measurableSet_cellBad P D t s b ε, fun η hη => ?_⟩
  refine ⟨cellBad_matches t s b ε hη _, ?_⟩
  exact le_of_eq (congrArg ENNReal.toReal
    (cellBad_measure_eq_daughterDeviation M χ hχ hint hp hone t s b ε hsb P D (r η) hη
      (fun u => χ η u)))

/-- The normalized centered frontier rows converge on a shifted grid with Nerman's
row-growth bound. The birth-order argument supplies that bound on survival. -/
theorem ae_weightRowError_div_tendsto
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (b : ℝ) (hb : 0 < b) (a s : ℝ)
    (hs : 0 ≤ s) (hsb : s ≤ b)
    (hg : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      let N := fun k : ℕ => (nearGeneration M (a + (k : ℝ) * b) b ω).ncard
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
        ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => nearDaughterWeightError M (a + (k : ℝ) * b) s ω /
        (nearGeneration M (a + (k : ℝ) * b) b ω).ncard) atTop (𝓝 0) := by
  let X (u : Address) (ω : Ω) := χ ω u
  have hX := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  let F := cutFiltration (fun _ => (0 : ℝ)) M X hX
  let t (k : ℕ) := a + (k : ℝ) * b
  have ht : Monotone t := fun _ _ h => by
    dsimp [t]
    gcongr
  let F' : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => F (t k), fun _ _ h => F.mono (ht h), fun k => F.le (t k)⟩
  let r (ω : Ω) : ReproductionField := fun u => M.reproduction u ω
  let L := M.law.map r
  have hr : Measurable r := Measurable.of_eval fun u => measurable_fst.comp (hX u)
  let _ : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2
    inferInstance
  let N (k : ℕ) (ω : Ω) := (nearCut (t k) b (r ω)).ncard
  let f (k : ℕ) (ω : Ω) (i : Fin (N k ω)) : ReproductionField → ℝ :=
    rowScore (t k) s b (selectedBirthTime (t k) b (r ω) i)
  have he (ω : Ω) (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
      (fun k => N k ω) = fun k => (nearGeneration M (t k) b ω).ncard := by
    funext k
    suffices nearCut (t k) b (r ω) = nearGeneration M (t k) b ω by
      exact congrArg Set.ncard this
    ext u
    simp only [nearCut, nearGeneration, mem_ofPred_eq, r, M.birthTime_eq,
      cutFrontier_eq_comingGeneration M (t k) ω hpos]
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n k : ℕ) := r ⁻¹' fieldWeightRowBad (t k) s b (ε n)
  have hB (n k : ℕ) : MeasurableSet[F' (k + 1)] (B n k) := by
    have h := fieldWeightRowBad_measurableSet_cutFiltration M (fun _ => (0 : ℝ)) X hX
      (t k) s b (ε n) hs
    apply F.mono (show t k + s ≤ t (k + 1) by
      dsimp [t]
      push_cast
      nlinarith) _ h
  have hbc (n : ℕ) :
      ∀ᵐ ω ∂M.law, (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, 0 < N k ω ∧
        ∑ j ∈ Finset.range (k + 1), (N j ω : ℝ) ≤ C * N k ω) →
        ∀ᶠ k in atTop, ω ∉ B n k := by
    exact ae_eventually_notMem_of_daughter_row_bounds M.law L F' 1 Nat.one_pos
      (frontierEnvelope b) (measurable_frontierEnvelope b)
      (integrable_frontierEnvelope M χ hχ hint hp hone hlitter b) (frontierEnvelope_nonneg b)
      N f (fun _ _ _ => measurable_rowScore _ _ _ _) (fun _ _ _ _ => rowScore_bounds _ _ _ _ _)
      (show 0 < ε n by dsimp [ε]; positivity) (B n) (hB n)
      (fun k => ae_condExp_weightRow_le M χ hχ hint hp hone (t k) s b (ε n) hsb)
  filter_upwards [hg, (positiveBirths_iff M).mp hp, ae_all_iff.2 hbc] with ω hgω hpos hbcω hsurv
  have hg' : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, 0 < N k ω ∧
        ∑ j ∈ Finset.range (k + 1), (N j ω : ℝ) ≤ C * N k ω := by
    have hn (k : ℕ) : N k ω = (nearGeneration M (t k) b ω).ncard := congrFun (he ω hpos) k
    simp_rw [hn]
    exact hgω hsurv
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨_, _, hgrow⟩ := hgω hsurv
  filter_upwards [hbcω n hg', hgrow] with k hk hk'
  have hbad := mem_fieldWeightRowBad_iff M ω (t k) s b (ε n) hsb hpos
  have hlt : |nearDaughterWeightError M (t k) s ω| <
      ε n * (nearGeneration M (t k) b ω).ncard :=
    lt_of_not_ge (fun h => hk (hbad.mpr h))
  have hN : (0 : ℝ) < (nearGeneration M (t k) b ω).ncard := by
    exact_mod_cast hk'.1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hN.le]
  exact ((div_lt_iff₀ hN).mpr hlt).trans hn

private def centeredScore (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ) (t s σ : ℝ)
    (x : CharacteristicField) : ℝ :=
  Real.exp (t - σ) * (fieldCharacteristicScore E (t + s - σ) x - m (t + s - σ))

private theorem measurable_centeredScore {E : ℝ × (ℝ → ℝ) → ℝ} (hE : Measurable E)
    {m : ℝ → ℝ} (hm : Measurable m) {α : Type*} [MeasurableSpace α] (t s : ℝ)
    {σ : α → ℝ} (hσ : Measurable σ) {x : α → CharacteristicField} (hx : Measurable x) :
    Measurable (fun z => centeredScore E m t s (σ z) (x z)) := by
  have ha := (measurable_const (a := t + s)).sub hσ
  exact ((measurable_const (a := t)).sub hσ).exp.mul
    (((measurable_fieldCharacteristicScore hE).comp (ha.prodMk hx)).sub (hm.comp ha))

private def markedRowError (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ) (t s b : ℝ)
    (x : CharacteristicField) : ℝ :=
  let r : ReproductionField := fun u => (x u).1
  ∑' u : nearCut t b r,
    centeredScore E m t s (position 0 r u) (fun v => x (u.val ++ v))

private theorem markedRowError_eq_tsum (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ)
    (t s b : ℝ) (x : CharacteristicField) :
    markedRowError E m t s b x = ∑' u : Address, (nearCut t b (fun v => (x v).1)).indicator
      (fun u => centeredScore E m t s (position 0 (fun v => (x v).1) u)
        (fun v => x (u ++ v))) u := by
  dsimp only [markedRowError]
  exact tsum_subtype (nearCut t b (fun v => (x v).1))
    (fun u => centeredScore E m t s (position 0 (fun v => (x v).1) u)
      (fun v => x (u ++ v)))

private def markedRowBad (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ) (t s b ε : ℝ) :
    Set CharacteristicField :=
  {x | ε * (nearCut t b fun u => (x u).1).ncard ≤ |markedRowError E m t s b x|}

private theorem measurableSet_markedRowBad {E : ℝ × (ℝ → ℝ) → ℝ} (hE : Measurable E)
    {m : ℝ → ℝ} (hm : Measurable m) (t s b ε : ℝ) :
    MeasurableSet (markedRowBad E m t s b ε) := by
  let r (x : CharacteristicField) : ReproductionField := fun u => (x u).1
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_fst.comp (measurable_pi_apply _)
  have hsum : Measurable (markedRowError E m t s b) := by
    change Measurable (fun x => markedRowError E m t s b x)
    simp only [markedRowError_eq_tsum]
    apply Measurable.tsum
    intro u
    exact (measurable_centeredScore hE hm t s ((measurable_position 0 u).comp hr)
      (Measurable.of_eval fun v => measurable_pi_apply (u ++ v))).indicator
      ((measurableSet_mem_nearCut t b u).preimage hr)
  simpa only [markedRowBad, ← Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply] using
    measurableSet_le (measurable_const.mul ((measurable_nearCut_ncard t b).comp hr)) hsum.norm

private theorem markedRowBad_congr (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ)
    {t s b ε : ℝ} {x y : CharacteristicField} (hs : 0 ≤ s)
    (hxy : ∀ u ∈ cutPast (t + s) (fun v => (x v).1), x u = y u) :
    x ∈ markedRowBad E m t s b ε ↔ y ∈ markedRowBad E m t s b ε := by
  let r : ReproductionField := fun v => (x v).1
  let r' : ReproductionField := fun v => (y v).1
  have hts : t ≤ t + s := le_add_of_nonneg_right hs
  have hr : ∀ u ∈ cutPast t r, r u = r' u := fun u hu =>
    congrArg Prod.fst (hxy u ⟨hu.1, fun v hv => (hu.2 v hv).trans hts⟩)
  obtain ⟨hn, htime⟩ := nearCut_congr (b := b) hr
  have he : markedRowError E m t s b x = markedRowError E m t s b y := by
    simp only [markedRowError_eq_tsum]
    rw [← hn]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ nearCut t b r
    · rw [indicator_of_mem hu, indicator_of_mem hu, ← htime u hu]
      unfold centeredScore
      rw [fieldCharacteristicScore_congr E
        (fun v hv => hxy (u ++ v) (cutPast_daughter_subset hts hu.1 hv))]
    · rw [indicator_of_notMem hu, indicator_of_notMem hu]
  change (ε * (nearCut t b r).ncard ≤ |markedRowError E m t s b x|) ↔
    (ε * (nearCut t b r').ncard ≤ |markedRowError E m t s b y|)
  rw [hn, he]

omit [IsProbabilityMeasure M.law] in
private theorem markedRowBad_adapted (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ)
    {E : ℝ × (ℝ → ℝ) → ℝ} (hE : Measurable E) {m : ℝ → ℝ} (hm : Measurable m)
    (t s b ε : ℝ) (hs : 0 ≤ s) :
    MeasurableSet[cutFiltration (fun _ => 0) M (fun u ω => χ ω u)
      ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1 (t + s)]
      (characteristicField M χ ⁻¹' markedRowBad E m t s b ε) := by
  let f (y : Address → Bool × CharacteristicMark) : CharacteristicField := fun u => (y u).2
  refine MeasurableSpace.measurableSet_comap.mpr ⟨f ⁻¹' markedRowBad E m t s b ε,
    (measurableSet_markedRowBad hE hm t s b ε).preimage
      (Measurable.of_eval fun _ => measurable_snd.comp (measurable_pi_apply _)), ?_⟩
  ext ω
  exact (markedRowBad_congr E m hs (fun u hu => by
    change u ∈ cutPast (t + s) (fun v => M.reproduction v ω) at hu
    simp [f, characteristicField, cutObservation, readCut, hu])).symm

private def markedCellBad (E : ℝ × (ℝ → ℝ) → ℝ) (m : ℝ → ℝ)
    (P D : Set Address) [Fintype D] (t s b ε : ℝ) :
    Set ((P → CharacteristicMark) × (D × Address → CharacteristicMark)) :=
  {z | ε * (cellNear P D t b z.1).card ≤
    |∑ u ∈ cellNear P D t b z.1, centeredScore E m t s
      (cellDaughterBirthTime P D z.1 u) (fun v => z.2 (u, v))|}

private theorem measurableSet_markedCellBad {E : ℝ × (ℝ → ℝ) → ℝ} (hE : Measurable E)
    {m : ℝ → ℝ} (hm : Measurable m) (P D : Set Address) [Fintype D] (t s b ε : ℝ) :
    MeasurableSet (markedCellBad E m P D t s b ε) := by
  let α := (P → CharacteristicMark) × (D × Address → CharacteristicMark)
  have hσ (u : D) : Measurable (fun z : α => cellDaughterBirthTime P D z.1 u) :=
    (measurable_cellDaughterBirthTime P D u).comp measurable_fst
  have htest (u : D) : MeasurableSet {z : α | cellDaughterBirthTime P D z.1 u ≤ t + b} :=
    measurableSet_le (hσ u) measurable_const
  have hc : Measurable (fun z : α => ((cellNear P D t b z.1).card : ℝ)) := by
    simp only [cellNear, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.measurable_sum _ fun u _ =>
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_const.ite (htest u) measurable_const)
  have hz : Measurable (fun z : α => ∑ u ∈ cellNear P D t b z.1, centeredScore E m t s
      (cellDaughterBirthTime P D z.1 u) (fun v => z.2 (u, v))) := by
    simp only [cellNear, Finset.sum_filter]
    exact Finset.measurable_sum _ fun u _ =>
      (measurable_centeredScore hE hm t s (hσ u)
        (Measurable.of_eval fun v => (measurable_pi_apply (u, v)).comp measurable_snd)).ite
        (htest u) measurable_const
  simpa only [markedCellBad, ← Real.norm_eq_abs, Pi.mul_apply] using
    measurableSet_le (measurable_const.mul hc) hz.norm

private def rowEnvelope (V : (ℝ → ℝ) → ℝ) (s : ℝ) (x : CharacteristicField) : ℝ :=
  (fieldCharacteristicEnvelope V s x).toReal

private def markRowScore (E : ℝ × (ℝ → ℝ) → ℝ) (V : (ℝ → ℝ) → ℝ)
    (t s σ : ℝ) (x : CharacteristicField) : ℝ :=
  Real.exp (min 0 (t - σ)) *
    min (max 0 (fieldCharacteristicScore E (t + s - σ) x)) (rowEnvelope V s x)

private theorem measurable_markRowScore {E : ℝ × (ℝ → ℝ) → ℝ} (hE : Measurable E)
    {V : (ℝ → ℝ) → ℝ} (hV : Measurable V) (t s σ : ℝ) :
    Measurable (markRowScore E V t s σ) :=
  measurable_const.mul ((measurable_const.max ((measurable_fieldCharacteristicScore hE).comp
    (measurable_const.prodMk measurable_id))).min
    (measurable_fieldCharacteristicEnvelope hV s).ennreal_toReal)

private theorem markRowScore_bounds (E : ℝ × (ℝ → ℝ) → ℝ) (V : (ℝ → ℝ) → ℝ)
    (t s σ : ℝ) (x : CharacteristicField) :
    0 ≤ markRowScore E V t s σ x ∧ markRowScore E V t s σ x ≤ rowEnvelope V s x := by
  have hz : 0 ≤ min (max 0 (fieldCharacteristicScore E (t + s - σ) x))
      (rowEnvelope V s x) := le_min (le_max_left _ _) ENNReal.toReal_nonneg
  exact ⟨mul_nonneg (Real.exp_nonneg _) hz,
    (mul_le_of_le_one_left hz (Real.exp_le_one_iff.mpr (min_le_left _ _))).trans
      (min_le_right _ _)⟩

private theorem ae_markRowScore_eq {E : ℝ × (ℝ → ℝ) → ℝ}
    {V : (ℝ → ℝ) → ℝ} (hE : ∀ p, 0 ≤ E p) (hEV : ∀ p, E p ≤ V p.2)
    {Q : Measure CharacteristicField} (t s σ : ℝ) (hσ : t < σ)
    (hfin : ∀ᵐ x ∂Q, fieldCharacteristicEnvelope V s x ≠ ⊤) :
    markRowScore E V t s σ =ᵐ[Q]
      fun x => Real.exp (t - σ) * fieldCharacteristicScore E (t + s - σ) x := by
  filter_upwards [hfin] with x hx
  obtain ⟨hn, hb⟩ := fieldCharacteristicScore_le_envelope hE hEV
    (show t + s - σ ≤ s by linarith) hx
  simp only [markRowScore, min_eq_right (sub_nonpos.mpr hσ.le), max_eq_right hn,
    min_eq_left (show _ ≤ rowEnvelope V s x from hb)]

private theorem markedCell_estimate (χ : AddressedReproduction.Characteristic Ω)
    (hχ : M.RegularCharacteristic χ) (hp : M.PositiveBirths)
    {E : ℝ × (ℝ → ℝ) → ℝ} (hEm : Measurable E) (hE : ∀ p, 0 ≤ E p)
    (hEval : ∀ (u : Address) (A : Ω → ℝ), Measurable A →
      IndepFun A (fun ω => χ ω u) M.law →
        ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω))
    {V : (ℝ → ℝ) → ℝ} (hEV : ∀ p, E p ≤ V p.2)
    (t s b ε : ℝ)
    (hfin : ∀ᵐ x ∂(M.law.map (characteristicField M χ)),
      fieldCharacteristicEnvelope V s x ≠ ⊤)
    (P D : Set Address) [Fintype D] (x : CharacteristicField)
    (hr : (fun u => (x u).1) ∈ cutCell t P D) :
    let Q := M.law.map (fun ω => characteristicField M χ ω [])
    let L := M.law.map (characteristicField M χ)
    let m := discountedCharacteristicMean M χ
    let r := fun u => (x u).1
    let N := (nearCut t b r).ncard
    ((x ∈ markedRowBad E m t s b ε) ↔
      (fun u : P => x u, fun p : D × Address => x (p.1.val ++ p.2)) ∈
        markedCellBad E m P D t s b ε) ∧
    (Measure.infinitePi fun _ : D × Address => Q)
      (Prod.mk (fun u : P => x u) ⁻¹' markedCellBad E m P D t s b ε) =
      (Measure.pi fun _ : Fin N => L) {y |
        ε * N ≤ |(∑ i, markRowScore E V t s (selectedBirthTime t b r i) (y i)) -
          ∑ i, ∫ z, markRowScore E V t s (selectedBirthTime t b r i) z ∂L|} := by
  intro Q L m r N
  let p (u : P) := x u
  let S := cellNear P D t b p
  have ht (u : D) : cellDaughterBirthTime P D p u = position 0 r u :=
    cellDaughterBirthTime_eq hr (fun u => (x u).2) u
  have hS (u : D) : u ∈ S ↔ (u : Address) ∈ nearCut t b r := by
    have hu : (u : Address) ∈ cutFrontier t r := hr.2.symm ▸ u.2
    simp [S, cellNear, nearCut, ht u, hu]
  let e : (S : Set D) ≃ nearCut t b r :=
    { toFun := fun u => ⟨u.val.val, (hS u.val).mp u.2⟩
      invFun := fun u =>
        let v : D := ⟨u.val, hr.2 ▸ u.2.1⟩
        ⟨v, (hS v).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc : N = S.card := by
    change (nearCut t b r).ncard = _
    rw [← Set.ncard_congr' e]
    simp
  have hs (y : D × Address → CharacteristicMark) :
      (∑ u ∈ S, centeredScore E m t s (cellDaughterBirthTime P D p u) (fun v => y (u, v))) =
        ∑' u : nearCut t b r, centeredScore E m t s (position 0 r u)
          (fun v => y (⟨u, hr.2 ▸ u.2.1⟩, v)) := by
    rw [← Finset.tsum_subtype, ← e.tsum_eq]
    apply tsum_congr
    intro u
    rw [ht]
    rfl
  refine ⟨?_, ?_⟩
  · change (ε * N ≤ |markedRowError E m t s b x|) ↔
      (ε * S.card ≤ |∑ u ∈ S, centeredScore E m t s (cellDaughterBirthTime P D p u)
        (fun v => x (u.val ++ v))|)
    rw [hs (fun p => x (p.1.val ++ p.2)), ← hc]
    rfl
  have hf : (nearCut t b r).Finite := (Set.toFinite D).subset fun _ hu => hr.2 ▸ hu.1
  let j : Fin N ↪ D :=
    ⟨fun i => (e.symm (nearCutEquiv t b r hf i)).val,
      Subtype.val_injective.comp (e.symm.injective.comp (nearCutEquiv t b r hf).injective)⟩
  let σ := selectedBirthTime t b r
  have hσ (i : Fin N) : σ i = position 0 r (nearCutEquiv t b r hf i) := by
    simp only [σ, selectedBirthTime, dite_eq_left hf]
  have hσgt (i : Fin N) : t < σ i := by
    rw [hσ]
    obtain ⟨_, _, _, _, _, h⟩ := (nearCutEquiv t b r hf i).2.1
    exact h
  let f (y : D × Address → CharacteristicMark) (i : Fin N) (v : Address) := y (j i, v)
  have hfm : Measurable f := Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    measurable_pi_apply _
  let A : Set (Fin N → CharacteristicField) :=
    {y | ε * N ≤ |∑ i, centeredScore E m t s (σ i) (y i)|}
  have hA : MeasurableSet A := by
    have hsum : Measurable (fun (y : Fin N → CharacteristicField) =>
        ∑ i, centeredScore E m t s (σ i) (y i)) :=
      Finset.measurable_sum _ fun i _ => measurable_centeredScore hEm
        (measurable_discountedCharacteristicMean M χ hχ) t s measurable_const
        (measurable_pi_apply i)
    simpa only [A, ← Real.norm_eq_abs] using measurableSet_le measurable_const hsum.norm
  have hpre : Prod.mk p ⁻¹' markedCellBad E m P D t s b ε = f ⁻¹' A := by
    ext y
    change (ε * S.card ≤ |∑ u ∈ S, centeredScore E m t s (cellDaughterBirthTime P D p u)
      (fun v => y (u, v))|) ↔ ε * N ≤ |∑ i, centeredScore E m t s (σ i) (f y i)|
    rw [← hc, hs, ← (nearCutEquiv t b r hf).tsum_eq, tsum_fintype]
    simp only [hσ, f]
    rfl
  have hmX := measurable_characteristicField M χ hχ
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_pi_apply []).comp hmX).aemeasurable).2
      inferInstance
  let _ : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).2 inferInstance
  change (Measure.infinitePi fun _ : D × Address => Q) (Prod.mk p ⁻¹' _) = _
  rw [hpre, ← Measure.map_apply hfm hA, map_selectDaughterArrays Q N j,
    ← map_characteristicField M χ hχ]
  have hscore (i : Fin N) := ae_markRowScore_eq hE hEV t s (σ i) (hσgt i) hfin
  have hmean (i : Fin N) : (∫ y, markRowScore E V t s (σ i) y ∂L) =
      Real.exp (t - σ i) * m (t + s - σ i) := by
    rw [integral_congr_ae (hscore i), integral_const_mul,
      integral_fieldCharacteristicScore M χ hχ hp E hEm hEval]
  have hAE (i : Fin N) : ∀ᵐ y ∂(Measure.pi fun _ : Fin N => L),
      markRowScore E V t s (σ i) (y i) =
        Real.exp (t - σ i) * fieldCharacteristicScore E (t + s - σ i) (y i) := by
    rw [← Measure.infinitePi_eq_pi]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin N => L) i).quasiMeasurePreserving.ae
      (hscore i)
  apply measure_congr
  filter_upwards [ae_all_iff.2 hAE] with y hy
  apply propext
  change (ε * N ≤ |∑ i, centeredScore E m t s (σ i) (y i)|) ↔
    ε * N ≤ |(∑ i, markRowScore E V t s (σ i) (y i)) -
      ∑ i, ∫ z, markRowScore E V t s (σ i) z ∂L|
  simp only [centeredScore, hy, hmean, mul_sub, Finset.sum_sub_distrib]

/-- The near daughters' discounted characteristic scores, centered by their own ages. The real
`tsum` defaults to zero for a nonsummable family. -/
def nearDaughterCharacteristicError (χ : AddressedReproduction.Characteristic Ω)
    (t s b : ℝ) (ω : Ω) : ℝ :=
  ∑' u : nearGeneration M t b ω, Real.exp (t - M.birthTime ω u) *
    (Real.exp (-(t + s - M.birthTime ω u)) * daughterSum M χ u (t + s - M.birthTime ω u) ω -
      discountedCharacteristicMean M χ (t + s - M.birthTime ω u))

/-- Nerman's centered daughter row converges to zero after normalization by the near count.
This applies in particular to a cutoff characteristic when the observation lag exceeds its
cutoff. The observation lag can span more than one grid interval. -/
theorem ae_characteristicRowError_div_tendsto
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hp : M.PositiveBirths) (hone : M.MalthusianOne)
    (b : ℝ) (hb : 0 < b) (a s : ℝ) (hs : 0 ≤ s)
    (hg : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      let N := fun k : ℕ => (nearGeneration M (a + (k : ℝ) * b) b ω).ncard
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ∧
        ∑ j ∈ Finset.range (k + 1), (N j : ℝ) ≤ C * N k) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun k : ℕ => nearDaughterCharacteristicError M χ (a + (k : ℝ) * b) s b ω /
        (nearGeneration M (a + (k : ℝ) * b) b ω).ncard) atTop (𝓝 0) := by
  obtain ⟨E₀, hE₀, hE₀n, hEval₀⟩ := exists_measurable_characteristic_eval M χ hχ
  obtain ⟨V, hV, hVn, hVi, hVb⟩ := exists_measurable_markEnvelope M χ hχ
  let E (p : ℝ × (ℝ → ℝ)) := min (E₀ p) (V p.2)
  have hEm : Measurable E := hE₀.min (hV.comp measurable_snd)
  have hE (p) : 0 ≤ E p := le_min (hE₀n p) (hVn _)
  have hEV (p) : E p ≤ V p.2 := min_le_right _ _
  have hEval (u : Address) (A : Ω → ℝ) (hA : Measurable A)
      (hi : IndepFun A (fun ω => χ ω u) M.law) :
      ∀ᵐ ω ∂M.law, E (A ω, χ ω u) = χ ω u (A ω) := by
    filter_upwards [hEval₀ u A hA hi, hVb] with ω hω hv
    simp [E, hω, min_eq_left (hv u (A ω))]
  let X := characteristicField M χ
  let L := M.law.map X
  let _ : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff (measurable_characteristicField M χ hχ).aemeasurable).2
      inferInstance
  have hlfin := lintegral_fieldCharacteristicEnvelope_ne_top M χ hχ hint hp hone hV hVn hVi s
  have hfin : ∀ᵐ x ∂L, fieldCharacteristicEnvelope V s x ≠ ⊤ :=
    (ae_lt_top (measurable_fieldCharacteristicEnvelope hV s) hlfin).mono fun _ h => h.ne
  have hInt : Integrable (rowEnvelope V s) L :=
    integrable_toReal_of_lintegral_ne_top
      (measurable_fieldCharacteristicEnvelope hV s).aemeasurable hlfin
  let t (k : ℕ) := a + (k : ℝ) * b
  let F := cutFiltration (fun _ => (0 : ℝ)) M (fun u ω => χ ω u)
    ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  have ht : Monotone t := fun _ _ h => by dsimp [t]; gcongr
  let F' : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => F (t k), fun _ _ h => F.mono (ht h), fun k => F.le (t k)⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (s / b)
  have hdb : s < (d : ℝ) * b := (div_lt_iff₀ hb).mp hd
  have hd0 : 0 < d := by
    by_contra h
    have : d = 0 := by omega
    simp [this] at hdb
    linarith
  let m := discountedCharacteristicMean M χ
  have hmm := measurable_discountedCharacteristicMean M χ hχ
  let N (k : ℕ) (ω : Ω) := (nearCut (t k) b fun u => (X ω u).1).ncard
  let f (k : ℕ) (ω : Ω) (i : Fin (N k ω)) : CharacteristicField → ℝ :=
    markRowScore E V (t k) s (selectedBirthTime (t k) b (fun u => (X ω u).1) i)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let B (n k : ℕ) := X ⁻¹' markedRowBad E m (t k) s b (ε n)
  have hB (n k : ℕ) : MeasurableSet[F' (k + d)] (B n k) := by
    apply F.mono (show t k + s ≤ t (k + d) by dsimp [t]; push_cast; linarith) _
    exact markedRowBad_adapted M χ hχ hEm hmm (t k) s b (ε n) hs
  have hbc (n : ℕ) :
      ∀ᵐ ω ∂M.law, (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, 0 < N k ω ∧
        ∑ j ∈ Finset.range (k + 1), (N j ω : ℝ) ≤ C * N k ω) →
        ∀ᶠ k in atTop, ω ∉ B n k := by
    refine ae_eventually_notMem_of_daughter_row_bounds M.law L F' d hd0
      (rowEnvelope V s) (measurable_fieldCharacteristicEnvelope hV s).ennreal_toReal hInt
      (fun _ => ENNReal.toReal_nonneg) N f (fun _ _ _ => measurable_markRowScore hEm hV _ _ _)
      (fun _ _ _ _ => markRowScore_bounds _ _ _ _ _ _)
      (show 0 < ε n from by dsimp [ε]; positivity) (B n) (hB n) fun k => ?_
    apply ae_cutCondExp_le_of_finite_cells M χ hχ (t k) hp
      ((ae_finite_births_of_regular M hint hp hone χ hχ).mono fun _ h => h (t k))
      ((measurableSet_markedRowBad hEm hmm (t k) s b (ε n)).preimage
        (measurable_characteristicField M χ hχ))
    intro ω hposω hfinω P D X' past daughters
    let _ := (finite_comingGeneration M (t k) ω hfinω).fintype
    refine ⟨markedCellBad E m P D (t k) s b (ε n),
      measurableSet_markedCellBad hEm hmm P D (t k) s b (ε n), fun η hη => ?_⟩
    obtain ⟨hmatch, hmeasure⟩ :=
      markedCell_estimate M χ hχ hp hEm hE hEval hEV (t k) s b (ε n) hfin P D (X η) hη
    exact ⟨hmatch, (congrArg ENNReal.toReal hmeasure).le⟩
  have hEvalD (k : ℕ) :=
    ae_fieldCharacteristicScore_daughter M χ hχ hp E hEval (t k + s)
  filter_upwards [hg, (positiveBirths_iff M).mp hp, ae_all_iff.2 hbc, ae_all_iff.2 hEvalD]
    with ω hgω hpos hbcω heval hsurv
  have hnear (k : ℕ) : (nearCut (t k) b fun u => (X ω u).1) = nearGeneration M (t k) b ω := by
    ext u
    simp only [nearCut, nearGeneration, mem_ofPred_eq, X, characteristicField, M.birthTime_eq,
      cutFrontier_eq_comingGeneration M (t k) ω hpos]
  have hN (k : ℕ) : N k ω = (nearGeneration M (t k) b ω).ncard :=
    congrArg Set.ncard (hnear k)
  have hg' : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, 0 < N k ω ∧
        ∑ j ∈ Finset.range (k + 1), (N j ω : ℝ) ≤ C * N k ω := by
    simp_rw [hN]
    exact hgω hsurv
  have hrow (k : ℕ) :
      markedRowError E m (t k) s b (X ω) = nearDaughterCharacteristicError M χ (t k) s b ω := by
    dsimp only [markedRowError]
    rw [hnear k]
    unfold nearDaughterCharacteristicError
    apply tsum_congr
    intro u
    unfold centeredScore
    have htσ : position 0 (fun v => (X ω v).1) u = M.birthTime ω u :=
      (M.birthTime_eq ω u).symm
    rw [htσ]
    dsimp only [X, m]
    rw [heval k u]
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨_, _, hgrow⟩ := hgω hsurv
  filter_upwards [hbcω n hg', hgrow] with k hk hk'
  have hlt : |nearDaughterCharacteristicError M χ (t k) s b ω| <
      ε n * (nearGeneration M (t k) b ω).ncard := by
    have hbad : ¬ ε n * (N k ω : ℝ) ≤ |markedRowError E m (t k) s b (X ω)| := hk
    simpa only [hN k, hrow k] using lt_of_not_ge hbad
  have hN' : (0 : ℝ) < (nearGeneration M (t k) b ω).ncard := by exact_mod_cast hk'.1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hN'.le]
  exact ((div_lt_iff₀ hN').mpr hlt).trans hn

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
