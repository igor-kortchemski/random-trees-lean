/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAux

/-!
# Finite exit counts and their root decomposition
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

/-- The law of the critical binary reproduction field. -/
private abbrev P := fieldLaw sharedShiftCriticalBinaryLawAux

private theorem ae_binary : ∀ᵐ ω ∂P, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : P.map (fun ω => ω u) = sharedShiftCriticalBinaryLawAux :=
    Measure.infinitePi_map_eval _ u
  have h : (P.map fun ω => (ω u).1) = Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, criticalBinary_count_map_aux]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]

private def splitField (ω : ReproductionField) :
    Reproduction × (Fin 2 → ReproductionField) :=
  (ω [], fun i => subfield ω (i.val + 1))

private theorem measurable_splitField : Measurable splitField :=
  (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))

private theorem lintegral_splitField {F : Reproduction × (Fin 2 → ReproductionField) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ ω, F (ω [], fun i : Fin 2 => subfield ω (i.val + 1)) ∂P) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin 2 => P)
        ∂sharedShiftCriticalBinaryLawAux := by
  have hP : P.restrict {ω | (ω []).1 = 2} = P :=
    Measure.restrict_eq_self_of_ae_mem (ae_binary.mono fun ω hω => hω [])
  have hR : sharedShiftCriticalBinaryLawAux.restrict {r | r.1 = 2} =
      sharedShiftCriticalBinaryLawAux := by
    apply Measure.restrict_eq_self_of_ae_mem
    have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
    change ∀ᵐ r ∂sharedShiftCriticalBinaryLawAux, r.1 = 2
    rw [← ae_map_iff measurable_fst.aemeasurable hs, criticalBinary_count_map_aux,
      ae_dirac_iff hs]
  have hmap := fieldLaw_restrict_root sharedShiftCriticalBinaryLawAux 2
  change (P.restrict {ω | (ω []).1 = 2}).map splitField = _ at hmap
  rw [hP, hR] at hmap
  change (∫⁻ ω, F (splitField ω) ∂P) = _
  rw [← lintegral_map hF measurable_splitField, hmap, lintegral_prod _ hF.aemeasurable]

/-- An exit test on an address, with a test on each edge of the path to the exit. -/
private def ExitAt (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, position x ω (u.take k) ∈ box) ∧ position x ω u ∈ exit ∧
    ∀ k : Fin u.length, edge (position x ω (u.take k)) (ω (u.take k)) (u.get k)

private theorem exitAt_cons {box exit : Set ℝ} {edge : ℝ → Reproduction → ℕ → Prop}
    (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    ExitAt box exit edge x ω (j :: u) ↔
      x ∈ box ∧ edge x (ω []) j ∧
        ExitAt box exit edge (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  unfold ExitAt
  rw [position_cons]
  constructor
  · rintro ⟨hbox, hlast, hedge⟩
    refine ⟨by simpa using hbox 0 (by simp), by simpa using hedge 0, ?_, hlast, ?_⟩
    · intro k hk
      simpa using hbox (k + 1) (by simpa using Nat.succ_lt_succ hk)
    · intro k
      simpa [subfield] using hedge k.succ
  · rintro ⟨hx, hj, hbox, hlast, hedge⟩
    refine ⟨?_, hlast, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hx
      | succ k => simpa using hbox k (by simpa using hk)
    · intro k
      refine Fin.cases (by simpa using hj) (fun i => ?_) k
      simpa [subfield] using hedge i

/-- The generation of present addresses passing a given test. -/
private def testedGeneration (ω : ReproductionField) (test : Address → Prop) (n : ℕ) :
    Finset Address :=
  (generation (tree ω) n).filter test

private theorem testedGeneration_succ (ω : ReproductionField) (n : ℕ)
    (hbin : (ω []).1 = 2) (test : Address → Prop) :
    (testedGeneration ω test (n + 1)).card =
      (testedGeneration (subfield ω 1) (fun u => test (1 :: u)) n).card +
      (testedGeneration (subfield ω 2) (fun u => test (2 :: u)) n).card := by
  classical
  let A := testedGeneration (subfield ω 1) (fun u => test (1 :: u)) n
  let B := testedGeneration (subfield ω 2) (fun u => test (2 :: u)) n
  have h₁ := child_tree_eq ω (j := 1) (by simp [hbin])
  have h₂ := child_tree_eq ω (j := 2) (by simp [hbin])
  have hgen : generation (tree ω) (n + 1) =
      (generation (tree (subfield ω 1)) n).image (List.cons 1) ∪
      (generation (tree (subfield ω 2)) n).image (List.cons 2) := by
    simp [generation, degree_tree, hbin, Finset.range_add_one, Finset.biUnion_insert,
      h₁, h₂, Finset.union_comm]
  have htest : testedGeneration ω test (n + 1) =
      A.image (List.cons 1) ∪ B.image (List.cons 2) := by
    unfold testedGeneration
    rw [hgen]
    simp [A, B, testedGeneration, Finset.filter_union, Finset.filter_image]
  rw [htest, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective]
  · rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hv
    have heq := (List.cons.inj h).1
    omega

/-- The count of marked exits through a finite depth. -/
private def exitCount (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (n : ℕ) (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ((testedGeneration ω (ExitAt box exit edge x ω) k).card : ℝ≥0∞)

private theorem exitCount_zero (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) :
    exitCount box exit edge 0 x ω = if x ∈ exit then 1 else 0 := by
  classical
  by_cases hx : x ∈ exit <;> simp [exitCount, testedGeneration, generation, ExitAt,
    Finset.filter_singleton, hx]

private theorem exitCount_succ {box exit : Set ℝ} {edge : ℝ → Reproduction → ℕ → Prop}
    (n : ℕ) (x : ℝ) (ω : ReproductionField) (hbin : (ω []).1 = 2) :
    exitCount box exit edge (n + 1) x ω =
      (if x ∈ exit then 1 else 0) +
        if x ∈ box then ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
          exitCount box exit edge n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else 0
        else 0 := by
  classical
  unfold exitCount
  rw [Finset.sum_range_succ']
  have hroot : ((testedGeneration ω (ExitAt box exit edge x ω) 0).card : ℝ≥0∞) =
      if x ∈ exit then 1 else 0 := by
    simpa [exitCount] using exitCount_zero box exit edge x ω
  rw [hroot, add_comm]
  simp only [testedGeneration_succ ω _ hbin, Nat.cast_add]
  simp_rw [show ∀ j u, ExitAt box exit edge x ω (j :: u) ↔
    x ∈ box ∧ edge x (ω []) j ∧
      ExitAt box exit edge (x + (ω []).2 (j - 1)) (subfield ω j) u from
    fun j u => exitAt_cons x ω j u]
  by_cases hb : x ∈ box
  · simp only [hb, ite_true, true_and, Fin.sum_univ_two]
    by_cases h₁ : edge x (ω []) 1 <;> by_cases h₂ : edge x (ω []) 2 <;>
      simp [h₁, h₂, testedGeneration, Finset.sum_add_distrib]
  · simp [hb, testedGeneration]

private theorem iSup_exitCount (box exit : Set ℝ) (edge : ℝ → Reproduction → ℕ → Prop)
    (x : ℝ) (ω : ReproductionField) :
    (⨆ n, exitCount box exit edge n x ω) =
      ∑' n, ((testedGeneration ω (ExitAt box exit edge x ω) n).card : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m,
      ((testedGeneration ω (ExitAt box exit edge x ω) k).card : ℝ≥0∞)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => exitCount box exit edge n x ω) n

private theorem measurable_position_joint (u : Address) :
    Measurable (fun p : ℝ × ReproductionField => position p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
    have hd : Measurable (fun p : ℝ × ReproductionField => (p.2 []).2 (j - 1)) :=
      (measurable_pi_apply (j - 1)).comp
        (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd))
    have hp : Measurable (fun p : ℝ × ReproductionField =>
        (p.1 + (p.2 []).2 (j - 1), subfield p.2 j)) :=
      (measurable_fst.add hd).prodMk ((measurable_subfield j).comp measurable_snd)
    simpa only [position_cons, Function.comp_def] using ih.comp hp

private theorem measurableSet_survivesAt_joint (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | SurvivesAt p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField | SurvivesAt p.1 p.2 u} =
      ⋂ k : Fin (u.length + 1), {p | 0 ≤ position p.1 p.2 (u.take k.val)} := by
    ext p
    simp [SurvivesAt]
  rw [hset]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le measurable_const (measurable_position_joint (u.take k.val))

private theorem measurable_filteredGeneration
    (P : ℝ × ReproductionField → Address → Prop)
    (hP : ∀ u, MeasurableSet {p | P p u}) (n : ℕ) :
    Measurable (fun p => (generation (tree p.2) n).filter (fun u => P p u)) := by
  classical
  apply measurable_finset_iff.mpr
  intro u
  apply measurableSet_setOfPred.mp
  have hgen : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ generation (tree p.2) n} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
  simpa only [Set.ofPred_mem_eq, Finset.mem_filter, Set.ofPred_and] using
    hgen.inter (hP u)

private theorem measurable_card_filteredGeneration
    (P : ℝ × ReproductionField → Address → Prop)
    (hP : ∀ u, MeasurableSet {p | P p u}) (n : ℕ) :
    Measurable (fun p => (((generation (tree p.2) n).filter
      (fun u => P p u)).card : ℝ≥0∞)) := by
  classical
  exact (measurable_of_countable fun s : Finset Address => (s.card : ℝ≥0∞)).comp
    (measurable_filteredGeneration P hP n)

private theorem measurable_tsum_card_filteredGeneration
    (P : ℝ × ReproductionField → Address → Prop)
    (hP : ∀ u, MeasurableSet {p | P p u}) :
    Measurable (fun p => ∑' n : ℕ, (((generation (tree p.2) n).filter
      (fun u => P p u)).card : ℝ≥0∞)) := by
  classical
  exact Measurable.tsum fun n => measurable_card_filteredGeneration P hP n

end BGW.BranchingRandomWalk.CriticalProgenyMoments
