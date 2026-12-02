/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Finite holding prefixes and raw coordinate events
-/

open Function MeasureTheory Set
open scoped ENNReal

namespace BGW.Probability.JumpHold

private theorem exists_rawPastEvent {I Ω E : Type*} [Preorder I] [MeasurableSpace E]
    {X : I → Ω → E} {s : I} {A : Set Ω}
    (hA : MeasurableSet[⨆ r ≤ s, MeasurableSpace.comap (X r) inferInstance] A) :
    ∃ B : Set (Iic s → E), MeasurableSet B ∧ (fun ω r => X r.1 ω) ⁻¹' B = A := by
  let Y (ω : Ω) (r : Iic s) := X r.1 ω
  have he : (⨆ r ≤ s, MeasurableSpace.comap (X r) inferInstance) =
      MeasurableSpace.comap Y inferInstance := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    apply le_antisymm
    · exact iSup₂_le fun r hr => le_iSup (fun r : Iic s => MeasurableSpace.comap (X r.1) _) ⟨r, hr⟩
    · refine iSup_le fun r : Iic s => le_iSup_of_le r.1 ?_
      change MeasurableSpace.comap (X r.1) _ ≤
        ⨆ _ : r.1 ≤ s, MeasurableSpace.comap (X r.1) inferInstance
      exact le_iSup (fun _ : r.1 ≤ s => MeasurableSpace.comap (X r.1) inferInstance) r.2
  rw [he] at hA
  exact MeasurableSpace.measurableSet_comap.mp hA

open scoped Classical in
private noncomputable def prefixHoldIndex (J : ℕ → ℝ≥0∞) (a : ℝ≥0∞) (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, a < J (k + 1) ∨ n ≤ k from ⟨n, Or.inr le_rfl⟩)

private theorem measurable_prefixHeldValue {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {J : Ω → ℕ → ℝ≥0∞} (hJ : ∀ k, Measurable (fun ω => J ω k))
    {Z : Ω → ℕ → E} (hZ : ∀ k, Measurable (fun ω => Z ω k)) (a : ℝ≥0∞) (n : ℕ) :
    Measurable (fun ω => Z ω (prefixHoldIndex (J ω) a n)) := by
  classical
  apply Measurable.find hZ
  intro k
  exact (measurableSet_lt measurable_const (hJ (k + 1))).union (MeasurableSet.const (n ≤ k))

private theorem prefixHoldIndex_eq {J J' : ℕ → ℝ≥0∞} {a : ℝ≥0∞} {n : ℕ}
    (ht : a < J (n + 1)) (hJ : ∀ k ≤ n, J' k = J k) :
    prefixHoldIndex J' a n = Nat.find (show ∃ k, a < J (k + 1) from ⟨n, ht⟩) := by
  classical
  let h : ∃ k, a < J (k + 1) := ⟨n, ht⟩
  have hn : Nat.find h ≤ n := Nat.find_min' h ht
  unfold prefixHoldIndex
  apply (Nat.find_eq_iff _).mpr
  constructor
  · by_cases he : Nat.find h = n
    · exact Or.inr (le_of_eq he.symm)
    · exact Or.inl (by
        rw [hJ _ (by omega)]
        exact Nat.find_spec h)
  · intro k hk
    have hkn : k + 1 ≤ n := by omega
    rw [hJ _ hkn]
    exact not_or.mpr ⟨Nat.find_min h hk, by omega⟩

end BGW.Probability.JumpHold
