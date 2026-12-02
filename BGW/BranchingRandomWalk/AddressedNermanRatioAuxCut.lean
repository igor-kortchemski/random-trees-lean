/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxDaughters
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxGrowth
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxLocality
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree

/-!
# Observations at the coming generation

Stop each branch at its first birth strictly after the cut. Reconstructing a cut
from the records at its past addresses gives the product law on each cell.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The past of a cut, defined by stopping each branch at its first late birth. -/
def cutPast (t : ℝ) (r : ReproductionField) : Set Address :=
  {u | Present (tree r) u ∧ ∀ v : Address, v <+: u → position 0 r v ≤ t}

/-- The first late births on branches reaching the cut. -/
def cutFrontier (t : ℝ) (r : ReproductionField) : Set Address :=
  {u | ∃ v : Address, ∃ j : ℕ, u = v ++ [j] ∧ v ∈ cutPast t r ∧
    Present (tree r) u ∧ t < position 0 r u}

private theorem cutPast_snoc (r : ReproductionField) (t : ℝ) (u : Address) (j : ℕ) :
    u ++ [j] ∈ cutPast t r ↔ u ∈ cutPast t r ∧
      (1 ≤ j ∧ j ≤ (r u).1) ∧ position 0 r (u ++ [j]) ≤ t := by
  constructor
  · rintro ⟨hp, ht⟩
    obtain ⟨hpar, hj, hj'⟩ := (present_snoc _ _ _).mp hp
    rw [count_eq_degree r hpar] at hj'
    exact ⟨⟨hpar, fun v hv => ht v (hv.trans (List.prefix_append _ _))⟩,
      ⟨hj, hj'⟩, ht _ (List.prefix_refl _)⟩
  · rintro ⟨⟨hp, ht⟩, ⟨hj, hj'⟩, hlast⟩
    refine ⟨(present_snoc _ _ _).mpr ⟨hp, hj, (count_eq_degree r hp).symm ▸ hj'⟩, ?_⟩
    intro v hv
    rcases List.prefix_concat_iff.mp hv with rfl | hv
    · exact hlast
    · exact ht v hv

/-- Cutting reads only the litters at the past addresses, including for the birth times of
the crossing children. Agreement at those addresses suffices for reconstructing the cut. -/
theorem cut_congr {t : ℝ} {r s : ReproductionField}
    (h : ∀ u ∈ cutPast t r, r u = s u) :
    cutPast t r = cutPast t s ∧ cutFrontier t r = cutFrontier t s ∧
      ∀ u ∈ cutPast t r ∪ cutFrontier t r, position 0 r u = position 0 s u := by
  have hp (u : Address) : (u ∈ cutPast t r ↔ u ∈ cutPast t s) ∧
      (u ∈ cutPast t r → position 0 r u = position 0 s u) := by
    induction u using List.reverseRecOn with
    | nil => simp [cutPast]
    | append_singleton u j ih =>
      rw [cutPast_snoc, cutPast_snoc]
      by_cases hu : u ∈ cutPast t r
      · have hu' := ih.1.mp hu
        have he : position 0 r (u ++ [j]) = position 0 s (u ++ [j]) := by
          rw [position_snoc, position_snoc, ih.2 hu, h u hu]
        simp [hu, hu', he, h u hu]
      · simp [hu, mt ih.1.mpr hu]
  have hf : ∀ u ∈ cutFrontier t r, u ∈ cutFrontier t s ∧ position 0 r u = position 0 s u := by
    rintro u ⟨v, j, rfl, hv, hpres, ht⟩
    have hv' := (hp v).1.mp hv
    have he : position 0 r (v ++ [j]) = position 0 s (v ++ [j]) := by
      rw [position_snoc, position_snoc, (hp v).2 hv, h v hv]
    obtain ⟨hr, hj, hj'⟩ := (present_snoc _ _ _).mp hpres
    rw [count_eq_degree r hr, h v hv, ← count_eq_degree s hv'.1] at hj'
    exact ⟨⟨v, j, rfl, hv', (present_snoc _ _ _).mpr ⟨hv'.1, hj, hj'⟩, he ▸ ht⟩, he⟩
  refine ⟨Set.ext fun u => (hp u).1, Subset.antisymm (fun u hu => (hf u hu).1) ?_, ?_⟩
  · rintro u ⟨v, j, rfl, hv, hpres, ht⟩
    have hv' := (hp v).1.mpr hv
    have he : position 0 r (v ++ [j]) = position 0 s (v ++ [j]) := by
      rw [position_snoc, position_snoc, (hp v).2 hv', h v hv']
    obtain ⟨hs, hj, hj'⟩ := (present_snoc _ _ _).mp hpres
    rw [count_eq_degree s hs, ← h v hv', ← count_eq_degree r hv'.1] at hj'
    exact ⟨v, j, rfl, hv', (present_snoc _ _ _).mpr ⟨hv'.1, hj, hj'⟩, he.symm ▸ ht⟩
  · rintro u (hu | hu)
    · exact (hp u).2 hu
    · exact (hf u hu).2

/-- Positive active birth ages make the prefix condition equivalent to being born by the cut. -/
theorem cutPast_eq_bornBy {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (t : ℝ) (ω : Ω) (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    cutPast t (fun u => M.reproduction u ω) = bornBy M t ω := by
  let r : ReproductionField := fun u => M.reproduction u ω
  have hm {u v : Address} (hv : Present (tree r) v) (hu : u <+: v) :
      position 0 r u ≤ position 0 r v := by
    induction v using List.reverseRecOn with
    | nil => simp_all
    | append_singleton v j ih =>
      rcases List.prefix_concat_iff.mp hu with rfl | hpre
      · exact le_rfl
      obtain ⟨hp, hj, hj'⟩ := (present_snoc _ _ _).mp hv
      rw [count_eq_degree r hp] at hj'
      have ha := hpos v (j - 1) (by simpa [r] using (show j - 1 < (r v).1 by omega))
      rw [position_snoc]
      exact (ih hp hpre).trans (le_add_of_nonneg_right ha.le)
  ext u
  simp only [cutPast, bornBy, Set.mem_ofPred_eq, M.tree_eq, M.birthTime_eq]
  exact ⟨fun ⟨hp, ht⟩ => ⟨hp, ht _ (List.prefix_refl _)⟩,
    fun ⟨hp, ht⟩ => ⟨hp, fun _ hpre => (hm hp hpre).trans ht⟩⟩

/-- Under positive birth ages the crossing children are precisely the coming generation. -/
theorem cutFrontier_eq_comingGeneration {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    cutFrontier t (fun u => M.reproduction u ω) = comingGeneration M t ω := by
  ext u
  simp only [cutFrontier, comingGeneration, Set.mem_ofPred_eq, cutPast_eq_bornBy M t ω hpos,
    bornBy, M.tree_eq, M.birthTime_eq]
  constructor
  · rintro ⟨v, j, rfl, ⟨_, htime⟩, hp, ht⟩
    exact ⟨v, j, rfl, hp, htime, ht⟩
  · rintro ⟨v, j, rfl, hp, htime, ht⟩
    exact ⟨v, j, rfl, ⟨((present_snoc _ _ _).mp hp).1, htime⟩, hp, ht⟩

/-- Past membership is jointly measurable in the cut time and reproduction field. -/
theorem measurableSet_mem_cutPast_joint (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | u ∈ cutPast p.1 p.2} := by
  have hp : MeasurableSet {p : ℝ × ReproductionField | Present (tree p.2) u} :=
    ((measurableSet_present u).preimage measurable_tree).preimage measurable_snd
  have ht (v : Address) :
      MeasurableSet {p : ℝ × ReproductionField | position 0 p.2 v ≤ p.1} :=
    measurableSet_le ((measurable_position 0 v).comp measurable_snd) measurable_fst
  refine hp.inter ?_
  change MeasurableSet {p : ℝ × ReproductionField | ∀ v : Address, v <+: u → position 0 p.2 v ≤ p.1}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ : v <+: u => ht v

/-- Frontier membership is jointly measurable in the cut time and the reproduction field. -/
theorem measurableSet_mem_cutFrontier_joint (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | u ∈ cutFrontier p.1 p.2} := by
  change MeasurableSet {p : ℝ × ReproductionField | ∃ v : Address, ∃ j : ℕ, _}
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro j
  by_cases h : u = v ++ [j]
  · simp only [h, true_and, ofPred_and]
    exact (measurableSet_mem_cutPast_joint v).inter
      ((((measurableSet_present (v ++ [j])).preimage measurable_tree).preimage measurable_snd).inter
        (measurableSet_lt measurable_fst ((measurable_position 0 (v ++ [j])).comp measurable_snd)))
  · simp [h]

/-- Each address has a measurable past-membership test. -/
theorem measurableSet_mem_cutPast (t : ℝ) (u : Address) :
    MeasurableSet {r : ReproductionField | u ∈ cutPast t r} :=
  (measurableSet_mem_cutPast_joint u).preimage (measurable_const.prodMk measurable_id)

/-- Each address has a measurable frontier-membership test. -/
theorem measurableSet_mem_cutFrontier (t : ℝ) (u : Address) :
    MeasurableSet {r : ReproductionField | u ∈ cutFrontier t r} :=
  (measurableSet_mem_cutFrontier_joint u).preimage (measurable_const.prodMk measurable_id)

/-- The coming-generation weight on the raw field, with unit weight before the root is born.
At nonnegative ages the real `tsum` has the zero default when it is not summable. -/
def fieldFrontierWeight (t : ℝ) (r : ReproductionField) : ℝ :=
  if t < 0 then 1
  else ∑' u : Address, (cutFrontier t r).indicator (fun v => Real.exp (-position 0 r v)) u

/-- The extended frontier weight is jointly measurable for use as a daughter-row score. -/
theorem measurable_fieldFrontierWeight :
    Measurable (fun p : ℝ × ReproductionField => fieldFrontierWeight p.1 p.2) := by
  refine measurable_const.ite (measurableSet_lt measurable_fst measurable_const) ?_
  apply Measurable.tsum
  intro u
  exact (((measurable_position 0 u).comp measurable_snd).neg.exp).indicator
    (measurableSet_mem_cutFrontier_joint u)

/-- Litters read by the cut determine its weight. -/
theorem fieldFrontierWeight_congr {t : ℝ} {r s : ReproductionField}
    (h : ∀ u ∈ cutPast t r, r u = s u) :
    fieldFrontierWeight t r = fieldFrontierWeight t s := by
  obtain ⟨_, hf, ht⟩ := cut_congr h
  by_cases hneg : t < 0
  · simp [fieldFrontierWeight, hneg]
  simp only [fieldFrontierWeight, hneg, ite_false]
  rw [← hf]
  apply tsum_congr
  intro u
  by_cases hu : u ∈ cutFrontier t r
  · simp [indicator_of_mem hu, ht u (Or.inr hu)]
  · simp [indicator_of_notMem hu]

/-- On positive-age realizations the field process gives the relative daughter weight. -/
theorem daughterWeight_eq_fieldFrontierWeight {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (u : Address) (t : ℝ) (ω : Ω)
    (hpos : ∀ v i, i < (M.reproduction v ω).1 → 0 < (M.reproduction v ω).2 i) :
    daughterWeight M u t ω = fieldFrontierWeight t (fun v => M.reproduction (u ++ v) ω) := by
  by_cases h : t < 0
  · rw [daughterWeight_of_neg M u ω h, fieldFrontierWeight, ite_eq_left h]
  have hp (v : Address) (i : ℕ) (hi : i < ((daughterReproduction M u).reproduction v ω).1) :
      0 < ((daughterReproduction M u).reproduction v ω).2 i := hpos (u ++ v) i hi
  have he : cutFrontier t (fun v => M.reproduction (u ++ v) ω) =
      comingGeneration (daughterReproduction M u) t ω :=
    cutFrontier_eq_comingGeneration (daughterReproduction M u) t ω hp
  rw [daughterWeight, daughterFrontier, fieldFrontierWeight, ite_eq_right h, ite_eq_right h, he]
  have ht (v : Address) : (daughterReproduction M u).birthTime ω v =
      position 0 (fun a => M.reproduction (u ++ a) ω) v :=
    (daughterReproduction M u).birthTime_eq ω v
  simp only [ht]

/-- Addresses read in a daughter process are read in the original cut at the same time. -/
theorem cutPast_daughter_subset {t s : ℝ} {r : ReproductionField} {u : Address}
    (hts : t ≤ s) (hu : u ∈ cutFrontier t r) {v : Address}
    (hv : v ∈ cutPast (s - position 0 r u) (fun a => r (u ++ a))) :
    u ++ v ∈ cutPast s r := by
  induction v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil]
    have htime : position 0 r u ≤ s := by
      have ht := hv.2 [] (List.prefix_refl _)
      simpa using (sub_nonneg.mp (by simpa using ht))
    obtain ⟨p, j, rfl, hp, hpu, _⟩ := hu
    obtain ⟨hP, hj, hj'⟩ := (present_snoc _ _ _).mp hpu
    rw [count_eq_degree r hP] at hj'
    exact (cutPast_snoc _ _ _ _).mpr ⟨⟨hp.1, fun w hw => (hp.2 w hw).trans hts⟩,
      ⟨hj, hj'⟩, htime⟩
  | append_singleton v j ih =>
    obtain ⟨hv', ha, ht⟩ := (cutPast_snoc _ _ _ _).mp hv
    have ht' : position 0 r (u ++ (v ++ [j])) ≤ s := by
      have he : criticalDescendantField r u = fun a => r (u ++ a) :=
        funext fun a => criticalDescendantField_apply r u a
      rw [descendant_position, he, ← le_sub_iff_add_le']
      exact ht
    rw [← List.append_assoc] at ht' ⊢
    exact (cutPast_snoc _ _ _ _).mpr ⟨ih hv', ha, ht'⟩

/-- The daughter's score at the observation time is determined by the litters read at
the later cut in the original tree. -/
theorem fieldFrontierWeight_daughter_congr {t s : ℝ} {r r' : ReproductionField} {u : Address}
    (hts : t ≤ s) (hu : u ∈ cutFrontier t r) (hr : ∀ v ∈ cutPast s r, r v = r' v) :
    fieldFrontierWeight (s - position 0 r u) (fun a => r (u ++ a)) =
      fieldFrontierWeight (s - position 0 r u) (fun a => r' (u ++ a)) :=
  fieldFrontierWeight_congr fun _ hv => hr _ (cutPast_daughter_subset hts hu hv)

/-- Fill the coordinates outside a proposed past with empty litters. -/
def restoreCut (P : Set Address) (x : P → Reproduction) : ReproductionField :=
  fun u => if h : u ∈ P then x ⟨u, h⟩ else (0, fun _ => 0)

theorem measurable_restoreCut (P : Set Address) : Measurable (restoreCut P) := by
  apply Measurable.of_eval
  intro u
  by_cases h : u ∈ P
  · simpa [restoreCut, h] using measurable_pi_apply (⟨u, h⟩ : P)
  · simp only [restoreCut, dite_eq_right h]
    exact measurable_const

/-- The cell recording the past and frontier addresses. -/
def cutCell (t : ℝ) (P D : Set Address) : Set ReproductionField :=
  {r | cutPast t r = P ∧ cutFrontier t r = D}

/-- Both address components of a cut cell are measurable. -/
theorem measurableSet_cutCell (t : ℝ) (P D : Set Address) :
    MeasurableSet (cutCell t P D) := by
  have base (F : ReproductionField → Set Address) (H : Set Address)
      (hF : ∀ u, MeasurableSet {r | u ∈ F r}) : MeasurableSet {r | F r = H} := by
    simp only [Set.ext_iff, ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    by_cases h : u ∈ H
    · simpa only [h, iff_true] using hF u
    · simpa only [h, iff_false, ← compl_ofPred] using (hF u).compl
  exact (base _ _ (measurableSet_mem_cutPast t)).inter
    (base _ _ (measurableSet_mem_cutFrontier t))

/-- Membership in each cut cell is determined by the litters at its proposed past addresses. -/
theorem mem_cutCell_restoreCut_iff (t : ℝ) (P D : Set Address) (r : ReproductionField) :
    restoreCut P (fun u => r u) ∈ cutCell t P D ↔ r ∈ cutCell t P D := by
  let s := restoreCut P (fun u => r u)
  have he (u : Address) (hu : u ∈ P) : s u = r u := dite_eq_left hu
  constructor
  · intro hs
    obtain ⟨hp, hf, _⟩ := cut_congr (fun u hu => he u (hs.1 ▸ hu))
    exact ⟨hp.symm.trans hs.1, hf.symm.trans hs.2⟩
  · intro hr
    obtain ⟨hp, hf, _⟩ := cut_congr (fun u hu => (he u (hr.1 ▸ hu)).symm)
    exact ⟨hp.symm.trans hr.1, hf.symm.trans hr.2⟩

/-- On a cell, each frontier birth time is a measurable function of the past litters. -/
theorem cutCell_frontier_time (t : ℝ) (P D : Set Address) (u : D) :
    ∃ f : (P → Reproduction) → ℝ, Measurable f ∧
      ∀ r ∈ cutCell t P D, f (fun v => r v) = position 0 r u := by
  refine ⟨fun x => position 0 (restoreCut P x) u,
    (measurable_position 0 u).comp (measurable_restoreCut P), ?_⟩
  intro r hr
  have h := cut_congr (t := t) (r := r) (s := restoreCut P fun v => r v)
    (fun v hv => by
      have hvP : v ∈ P := hr.1 ▸ hv
      simp [restoreCut, hvP])
  exact (h.2.2 u (Or.inr (hr.2.symm ▸ u.2))).symm

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- The cut cells indexed by two finite address sets cover every finite realization with
positive active birth ages. -/
theorem exists_finite_cutCell (t : ℝ) (ω : Ω) (hfin : M.totalBirths t ω ≠ ⊤)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    ∃ P D : Finset Address,
      (fun u => M.reproduction u ω) ∈ cutCell t (P : Set Address) (D : Set Address) := by
  have hp := finite_bornBy M t ω hfin
  have hd := finite_comingGeneration M t ω hfin
  exact ⟨hp.toFinset, hd.toFinset,
    (cutPast_eq_bornBy M t ω hpos).trans hp.coe_toFinset.symm,
    (cutFrontier_eq_comingGeneration M t ω hpos).trans hd.coe_toFinset.symm⟩

/-- The restricted marked law on a cell is the joint past law times the daughter product law. -/
theorem cutCell_past_daughter_product [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    {ω : Ω} (t : ℝ)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    let P := bornBy M t ω
    let D := comingGeneration M t ω
    let E := {η : Ω | (fun u => M.reproduction u η) ∈ cutCell t P D}
    let X := fun (u : Address) (η : Ω) => (M.reproduction u η, χ η u)
    let past := fun (η : Ω) (u : P) => X u η
    let daughters := fun (η : Ω) (p : D × Address) => X (p.1.val ++ p.2) η
    (M.law.restrict E).map (fun η => (past η, daughters η)) =
      ((M.law.restrict E).map past).prod
        (Measure.infinitePi fun _ : D × Address => M.law.map (X [])) := by
  intro P D E X past daughters
  let f (x : P → Reproduction × (ℝ → ℝ)) := restoreCut P (fun u => (x u).1)
  have hf : Measurable f := (measurable_restoreCut P).comp
    (Measurable.of_eval fun u => measurable_fst.comp (measurable_pi_apply u))
  let B := f ⁻¹' cutCell t P D
  have hB := (measurableSet_cutCell t P D).preimage hf
  have he : E = past ⁻¹' B := by
    ext η
    exact (mem_cutCell_restoreCut_iff t P D (fun u => M.reproduction u η)).symm
  have hp : Measurable past :=
    Measurable.of_eval fun u => (regularCharacteristic_iff M χ).mp hχ |>.2.2.2.1 u
  rw [he, ← Measure.restrict_map hp hB]
  exact past_daughter_product_on_restriction M χ hχ t hpos B hB

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
