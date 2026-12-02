/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreePrefix
public import BGW.StableTrees.LeafConditioning.GeneralAInf.Defs

import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkClockAll
import BGW.StableTrees.LeafConditioning.GeneralAInf.Asymptotic
import BGW.StableTrees.DiscreteForestPrefixMass

/-!
# Finite marked-tree and forest events

This module removes finiteness almost everywhere from marked events, characterizes admissibility,
and identifies full-mark conditioning with exact-size conditioning.

Provenance: `BGWLeaves/GeneralAFunctional/TreeEvents.lean` in donor
`invariance-principles-galton-watson-leaves` at revision
`0f3642f00d79fe45b87d6dae021868696f9c00f3`; mathematical source [Kortchemski2012], §8.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open scoped ENNReal BigOperators Classical

noncomputable section

/-- Critical nondegenerate Bienaymé trees are almost surely finite. -/
private theorem ae_finiteVertices_of_isCritical (μ : PMF ℕ) (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, FiniteVertices T := by
  have hmean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) = 1 := by
    rw [lintegral_countable']
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using
      (show ∑' k : ℕ, (k : ℝ≥0∞) * μ k = 1 from hc)
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hne
  exact ae_finiteVertices_bienaymeLaw μ.toMeasure hmean.le hne'

/-- Finiteness can be removed a.e. from the fixed-count mark event. -/
theorem zetaAEvent_ae (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (n : ℕ) :
    zetaAEvent A n =ᵐ[bienaymeLaw μ.toMeasure] {T | zetaA A T = (n : ℕ∞)} := by
  rw [zetaAEvent_eq_finiteVertices]
  filter_upwards [ae_finiteVertices_of_isCritical μ hc hne] with T hT
  simp only [hT, true_and]

/-- Forest finiteness can be removed a.e. from the total-mark event. -/
theorem markedForestEvent_ae (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (j n : ℕ) :
    markedForestEvent A j n =ᵐ[forestLaw μ j]
      {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} := by
  change markedForestEvent A j n =ᵐ[Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure] _
  have hf : ∀ᵐ F ∂(Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure),
      ∀ i, FiniteVertices (F i) :=
    ae_all_iff.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually
      (ae_finiteVertices_of_isCritical μ hc hne)
  filter_upwards [hf] with F hF
  apply propext
  exact and_iff_right hF

/-- The finite and unrestricted forest mark events have equal mass. -/
theorem markedForestEvent_mass_eq (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (j n : ℕ) :
    forestLaw μ j (markedForestEvent A j n) =
      forestLaw μ j {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} := by
  exact measure_congr (markedForestEvent_ae μ hc hne A j n)

/-- The real mass of the finite-tree event with `n` marks, as a transparent abbreviation. -/
noncomputable abbrev markedMass (μ : PMF ℕ) (A : Set ℕ) (n : ℕ) : ℝ :=
  (bienaymeLaw μ.toMeasure).real (zetaAEvent A n)

/-- Finite-tree and unrestricted marked masses agree under critical nondegeneracy. -/
theorem markedMass_eq_zetaAProb (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (n : ℕ) :
    markedMass μ A n = zetaAProb μ A n := by
  exact congrArg ENNReal.toReal (measure_congr (zetaAEvent_ae μ hc hne A n))

/-- Admissibility of the finite marked-tree event is equivalent to nonzero mass of the
unrestricted marked-count event. -/
theorem zetaAAdmissible_iff_measure_ne_zero (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (n : ℕ) :
    ZetaAAdmissible μ A n ↔ bienaymeLaw μ.toMeasure {T | zetaA A T = (n : ℕ∞)} ≠ 0 := by
  unfold ZetaAAdmissible
  rw [measure_congr (zetaAEvent_ae μ hc hne A n)]

/-- At full mark mass, the unrestricted marked count equals tree size almost surely. -/
theorem ae_zetaA_eq_size {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} (hA : μ.toMeasure A = 1) :
    ∀ᵐ T ∂bienaymeLaw μ.toMeasure, zetaA A T = (treeSize T : ℕ∞) := by
  rw [← first_block_law μ hc hne]
  have hm : MeasurableSet {T : LocallyFinite.Tree | FiniteVertices T ∧
      zetaA A T = (treeSize T : ℕ∞)} :=
    (ExactContour.countable_finiteVertices.mono fun _ h => h.1).measurableSet
  suffices h : ∀ᵐ T ∂((offspringSeqLaw μ).toMeasure.map (fun ω => blockLF ω 0)),
      FiniteVertices T ∧ zetaA A T = (treeSize T : ℕ∞) from h.mono (fun _ h => h.2)
  apply (ae_map_iff measurable_blockLF.eval.aemeasurable hm).mpr
  filter_upwards [ae_ladderFinite μ hc hne, ae_all_marked μ A hA] with ω hω hmarks
  refine ⟨(blockTree ω 0).finiteVertices_toLocallyFinite, ?_⟩
  rw [zetaA_first_block hω]
  congr 1
  unfold completionMarks prefixMarks
  have hm : (seqPrefix (DiscreteForest.ladderTime ω 1) ω).countP
      (fun d => decide (d ∈ A)) = (seqPrefix (DiscreteForest.ladderTime ω 1) ω).length := by
    apply List.countP_eq_length.mpr
    intro d hd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
    simpa only [decide_eq_true_eq] using hmarks i
  rw [hm]
  simp only [seqPrefix, List.length_map, List.length_range]
  change DiscreteForest.ladderTime ω 1 = treeSize (blockTree ω 0).toLocallyFinite
  rw [treeSize, ncard_present_toLocallyFinite, first_block_size hω]

/-- At full mark mass, the finite marked event and exact-size event agree almost surely.
After identifying the finite and unrestricted events, the `A = Set.univ` case agrees with
`GeneralAInf.Asymptotic.zetaA_univ_eq_sizeEvent`. -/
theorem full_marks_event_ae {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} (hA : μ.toMeasure A = 1) (n : ℕ) :
    zetaAEvent A n =ᵐ[bienaymeLaw μ.toMeasure] sizeEvent n := by
  rw [zetaAEvent_eq_finiteVertices]
  filter_upwards [ae_zetaA_eq_size hc hne hA] with T hT
  simp only [mem_ofPred_eq, sizeEvent, hT, ENat.natCast_inj]
  rfl

/-- At full mark mass, marked-count admissibility is exact-size admissibility. -/
theorem zetaAAdmissible_iff_admissible {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} (hA : μ.toMeasure A = 1) (n : ℕ) :
    ZetaAAdmissible μ A n ↔ Admissible μ n := by
  change bienaymeLaw μ.toMeasure (zetaAEvent A n) ≠ 0 ↔
    bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0
  rw [measure_congr (full_marks_event_ae hc hne hA n)]

/-- A positive admissible count forces positive mark probability. -/
theorem measure_ne_zero_of_admissible {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} {n : ℕ} (hn : 1 ≤ n) (ha : ZetaAAdmissible μ A n) :
    μ.toMeasure A ≠ 0 := by
  intro hzero
  exact (zetaAAdmissible_iff_measure_ne_zero μ hc hne A n).mp ha
    (GeneralAInf.Asymptotic.zetaA_eq_zero_of_measure_zero hc hne hzero hn)

/-- An admissible marked count, including `n=0`, lies on the block-walk lattice. -/
theorem admissible_dvd {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} {n : ℕ} (hn : ZetaAAdmissible μ A n) :
    (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 := by
  by_contra hd
  exact (zetaAAdmissible_iff_measure_ne_zero μ hc hne A n).mp hn
    (GeneralA.MarkedLaw.zetaA_eq_zero_of_not_dvd A hc hne n hd)

/-- An admissible sequence tending to infinity forces positive mark probability. -/
theorem measure_ne_zero_of_sequence {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} {q : ℕ → ℕ} (hqtop : Tendsto q atTop atTop)
    (hq : ∀ k, ZetaAAdmissible μ A (q k)) : μ.toMeasure A ≠ 0 := by
  obtain ⟨k, hk⟩ := (hqtop.eventually_ge_atTop 1).exists
  exact measure_ne_zero_of_admissible hc hne hk (hq k)

/-- Conditioning on marks equals conditioning on total size at full mark mass, including the
coinciding Dirac-leaf junk branches at inadmissible counts. -/
theorem full_marks_law_eq {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} (hA : μ.toMeasure A = 1) {n : ℕ} :
    zetaATreeLaw μ A n = exactTreeLaw μ n := by
  by_cases hn : ZetaAAdmissible μ A n
  · have he := full_marks_event_ae hc hne hA n
    have hadm : Admissible μ n := (zetaAAdmissible_iff_admissible hc hne hA n).mp hn
    apply Subtype.ext
    change (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      (exactTreeLaw μ n : Measure LocallyFinite.Tree)
    rw [coe_zetaATreeLaw hn, exactTreeLaw_toMeasure μ n hadm]
    unfold ProbabilityTheory.cond
    rw [measure_congr he, Measure.restrict_congr_set he]
  · have hn' : ¬ Admissible μ n := fun h =>
      hn ((zetaAAdmissible_iff_admissible hc hne hA n).mpr h)
    have he : exactTreeLaw μ n =
        (⟨Measure.dirac LocallyFinite.leaf, inferInstance⟩ :
          ProbabilityMeasure LocallyFinite.Tree) := by
      unfold exactTreeLaw
      exact dite_eq_right hn'
    apply Subtype.ext
    change (zetaATreeLaw μ A n : Measure LocallyFinite.Tree) =
      (exactTreeLaw μ n : Measure LocallyFinite.Tree)
    rw [zetaATreeLaw_of_not_admissible hn, he]
    rfl

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
