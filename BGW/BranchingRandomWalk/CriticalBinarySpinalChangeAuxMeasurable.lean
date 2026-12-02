/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Private measurable reconstruction for critical binary spinal changes

These helpers reconstruct presence and positions from observations, and provide countable
coordinate and first-hit measurability arguments. They are implementation details of
`CriticalBinarySpinalChange`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def binarySpinalObservationValue (r : Reproduction ⊕ Unit) : Reproduction :=
  Sum.elim id (fun _ => (0, fun _ => 0)) r

private theorem measurable_binarySpinalObservationValue : Measurable binarySpinalObservationValue :=
  Measurable.sumElim measurable_id measurable_const

private def binarySpinalObservedPosition (x : ℝ) (obs : Address → Reproduction ⊕ Unit) :
    Address → ℝ
  | [] => x
  | j :: u => binarySpinalObservedPosition
      (x + (binarySpinalObservationValue (obs [])).2 (j - 1)) (fun v => obs (j :: v)) u

private def binarySpinalObservedPresent (obs : Address → Reproduction ⊕ Unit) : Address → Prop
  | [] => True
  | j :: u => 1 ≤ j ∧ j ≤ (binarySpinalObservationValue (obs [])).1 ∧
      binarySpinalObservedPresent (fun v => obs (j :: v)) u

private theorem measurableSet_binarySpinalObservedPresent (u : Address) :
    MeasurableSet {obs | binarySpinalObservedPresent obs u} := by
  induction u with
  | nil => exact MeasurableSet.univ
  | cons j u ih =>
      have hshift : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
          fun v => obs (j :: v)) := Measurable.of_eval fun v => measurable_pi_apply (j :: v)
      have hcount : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
          (binarySpinalObservationValue (obs [])).1) :=
        measurable_fst.comp (measurable_binarySpinalObservationValue.comp (measurable_pi_apply []))
      have hchild : MeasurableSet {obs : Address → Reproduction ⊕ Unit |
          1 ≤ j ∧ j ≤ (binarySpinalObservationValue (obs [])).1} := by
        by_cases hj : 1 ≤ j
        · simpa only [hj, true_and] using measurableSet_le measurable_const hcount
        · simp [hj]
      unfold binarySpinalObservedPresent
      convert hchild.inter (ih.preimage hshift) using 1
      ext obs
      simp [and_assoc]

private theorem measurable_binarySpinalObservedPosition (u : Address) :
    Measurable (fun p : ℝ × (Address → Reproduction ⊕ Unit) =>
      binarySpinalObservedPosition p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
      have hd : Measurable (fun p : ℝ × (Address → Reproduction ⊕ Unit) =>
          (binarySpinalObservationValue (p.2 [])).2 (j - 1)) :=
        (measurable_pi_apply (j - 1)).comp (measurable_snd.comp
          (measurable_binarySpinalObservationValue.comp ((measurable_pi_apply []).comp measurable_snd)))
      have hshift : Measurable (fun (p : ℝ × (Address → Reproduction ⊕ Unit))
          (v : Address) =>
          p.2 (j :: v)) :=
        Measurable.of_eval fun v => (measurable_pi_apply (j :: v)).comp measurable_snd
      exact ih.comp ((measurable_fst.add hd).prodMk hshift)

private theorem measurable_binarySpinal_nat_sInf {Ω : Type*} [MeasurableSpace Ω]
    (p : Ω → ℕ → Prop) (hp : ∀ k, MeasurableSet {ω | p ω k}) :
    Measurable (fun ω => sInf {k | p ω k}) := by
  classical
  apply measurable_to_nat
  intro ω₀
  let n := sInf {k | p ω₀ k}
  change MeasurableSet {ω | sInf {k | p ω k} = n}
  by_cases hn : n = 0
  · rw [hn]
    have heq : {ω | sInf {k | p ω k} = 0} =
        {ω | p ω 0} ∪ ⋂ k, {ω | ¬p ω k} := by
      ext ω
      simp only [Nat.sInf_eq_zero, Set.mem_union, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.eq_empty_iff_forall_notMem]
    rw [heq]
    exact (hp 0).union (MeasurableSet.iInter fun k => (hp k).compl)
  · have heq : {ω | sInf {k | p ω k} = n} =
        {ω | p ω n} ∩ ⋂ k : ℕ, ⋂ (_ : k < n), {ω | ¬p ω k} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hex : Set.Nonempty {k | p ω k} := Nat.nonempty_of_pos_sInf (by omega)
        refine ⟨h ▸ Nat.sInf_mem hex, ?_⟩
        intro k hk
        exact Nat.notMem_of_lt_sInf (h.symm ▸ hk)
      · intro h
        rw [Nat.sInf_def (s := {k | p ω k}) ⟨n, h.1⟩]
        exact (Nat.find_eq_iff _).mpr h
    rw [heq]
    exact (hp n).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      (hp k).compl)

private theorem measurable_binarySpinal_spineAddress
    (a : (ℕ → ℕ) → ℕ → Address) (ha0 : ∀ s, a s 0 = [])
    (has : ∀ s n, a s (n + 1) = a s n ++ [s n]) (n : ℕ) :
    Measurable (fun s => a s n) := by
  induction n with
  | zero => simp [ha0]
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      have heval : Measurable (fun s : ℕ → ℕ => s n) := measurable_pi_apply n
      simpa only [has, Function.comp_def] using happ.comp (ih.prodMk heval)

private theorem measurable_binarySpinal_position_address (x : ℝ) :
    Measurable (fun p : ReproductionField × Address => position x p.1 p.2) :=
  measurable_from_prod_countable_left fun u => measurable_position x u

private theorem measurable_binarySpinal_restrictActive_address :
    Measurable (fun p : ReproductionField × Address => restrictActive (p.1 p.2)) :=
  measurable_from_prod_countable_left fun u =>
    measurable_restrictActive.comp (measurable_pi_apply u)

private theorem measurable_binarySpinal_reproduction_address :
    Measurable (fun p : ReproductionField × Address => p.1 p.2) :=
  measurable_from_prod_countable_left fun u => measurable_pi_apply u

private theorem binarySpinal_present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction u generalizing T k with
  | nil => simp
  | cons j u ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [present_cons] at hu
      exact ⟨hu.1, hu.2.1, ih hu.2.2 k⟩

private theorem measurable_binarySpinal_comp_comap {α β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] (f : α → β) (g : β → γ) (hg : Measurable g) :
    Measurable[MeasurableSpace.comap f inferInstance] (g ∘ f) := by
  intro s hs
  exact ⟨g ⁻¹' s, hg hs, rfl⟩

private theorem measurableSet_binarySpinal_preimage_comap {α β : Type*}
    [MeasurableSpace β] (f : α → β) (s : Set β) (hs : MeasurableSet s) :
    MeasurableSet[MeasurableSpace.comap f inferInstance] (f ⁻¹' s) := by
  exact ⟨s, hs, rfl⟩

private theorem measurable_binarySpinal_tsum {α : Type*} [MeasurableSpace α]
    (f : Address → α → ℝ≥0∞) (hf : ∀ u, Measurable (f u)) :
    Measurable (fun a => ∑' u, f u a) := by
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun u _ => hf u

/-- The critical-binary reproduction has unit exponential intensity at its critical tilt. -/
private theorem exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal :
    exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) = 1 := by
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [offspringMean]
  simpa [sharedShiftCriticalBinaryLaw, offspringMean] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

end BGW.BranchingRandomWalk
