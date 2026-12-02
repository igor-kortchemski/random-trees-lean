/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxRenewal
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxTree
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Root-splitting helpers for the Liu renewal defect

Measure-theoretic helpers for splitting a reproduction field at its root and for integrating over
pairs of distinct child subfields. These are the independence and countable-reproduction inputs
used to verify the JOC defect-integrability hypotheses for the subcritical Liu tail.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Splitting the field at the root (copies of private N-A helpers) -/

private theorem ae_forall_count_eq'' (L : Measure Reproduction) [IsProbabilityMeasure L] (d : ℕ)
    (hL : L.map Prod.fst = Measure.dirac d) :
    ∀ᵐ ω ∂fieldLaw L, ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw L).map (fun ω => ω u) = L := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw L).map (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, hL]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- Split a root field integral into its reproduction and its first child subfield. -/
theorem lintegral_splitField'' {L : Measure Reproduction} [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d)
    {F : Reproduction × (Fin d → ReproductionField) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω [], fun i : Fin d => subfield ω (i.val + 1)) ∂fieldLaw L) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw L) ∂L := by
  have hP : (fieldLaw L).restrict {ω | (ω []).1 = d} = fieldLaw L :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_forall_count_eq'' L d hL).mono fun ω hω => hω [])
  have hL' : L.restrict {r | r.1 = d} = L := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ r ∂L, r.1 = d
    have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
    rw [← ae_map_iff measurable_fst.aemeasurable hs, hL, ae_dirac_iff hs]
  have hsplit : Measurable (fun ω : ReproductionField =>
      (ω [], fun i : Fin d => subfield ω (i.val + 1))) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hmap := fieldLaw_restrict_root L d
  rw [hP, hL'] at hmap
  rw [← lintegral_map hF hsplit, hmap, lintegral_prod _ hF.aemeasurable]

private theorem lintegral_pi_pair'' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {i j : Fin d} (hij : i ≠ j) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
      (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := by
  have hmap : (Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) = P.prod P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hij
  calc
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
        ∫⁻ z, f z.1 * g z.2 ∂(Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) := by
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [hmap, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

private theorem lintegral_root_pair {L : Measure Reproduction} [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {g : Reproduction → ℝ≥0∞}
    (hg : Measurable g) {h₁ h₂ : ReproductionField → ℝ≥0∞} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) {i j : Fin d} (hij : i ≠ j) :
    ∫⁻ ω, g (ω []) * (h₁ (subfield ω (i.val + 1)) * h₂ (subfield ω (j.val + 1))) ∂fieldLaw L =
      (∫⁻ ρ, g ρ ∂L) * ((∫⁻ ω, h₁ ω ∂fieldLaw L) * ∫⁻ ω, h₂ ω ∂fieldLaw L) := by
  have hF : Measurable fun p : Reproduction × (Fin d → ReproductionField) =>
      g p.1 * (h₁ (p.2 i) * h₂ (p.2 j)) :=
    (hg.comp measurable_fst).mul ((hh₁.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (hh₂.comp ((measurable_pi_apply j).comp measurable_snd)))
  rw [lintegral_splitField'' hL hF, ← lintegral_mul_const _ hg]
  refine lintegral_congr fun ρ => ?_
  dsimp only
  have hm : Measurable fun f : Fin d → ReproductionField => h₁ (f i) * h₂ (f j) :=
    (hh₁.comp (measurable_pi_apply i)).mul (hh₂.comp (measurable_pi_apply j))
  rw [lintegral_const_mul _ hm, lintegral_pi_pair'' (fieldLaw L) hij hh₁ hh₂]

/-- Split a root integral over two distinct natural-number-indexed child subfields. -/
theorem lintegral_root_pair_nat {L : Measure Reproduction} [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {g : Reproduction → ℝ≥0∞}
    (hg : Measurable g) {h₁ h₂ : ReproductionField → ℝ≥0∞} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) {i j : ℕ} (hi : i < d) (hj : j < d) (hij : i ≠ j) :
    ∫⁻ ω, g (ω []) * (h₁ (subfield ω (i + 1)) * h₂ (subfield ω (j + 1))) ∂fieldLaw L =
      (∫⁻ ρ, g ρ ∂L) * ((∫⁻ ω, h₁ ω ∂fieldLaw L) * ∫⁻ ω, h₂ ω ∂fieldLaw L) :=
  lintegral_root_pair hL hg hh₁ hh₂ (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h => hij (Fin.mk.inj h))


end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
