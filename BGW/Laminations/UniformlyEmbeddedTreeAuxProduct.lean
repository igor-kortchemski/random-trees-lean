/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-!
# Reindexing independent uniforms

Taking a finite collection of distinct coordinates from independent uniforms preserves
their product law.
-/

open MeasureTheory
open scoped ENNReal

namespace BGW.Laminations

noncomputable section

private theorem map_sumElim_unitInterval_uniform {n : ℕ} :
    ((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))).map
        (fun p (i : ℕ ⊕ Fin n) => Sum.elim p.1 p.2 i) =
      Measure.infinitePi (fun _ : ℕ ⊕ Fin n => (volume : Measure unitInterval)) := by
  classical
  rw [← Measure.infinitePi_eq_pi]
  let combine : ((ℕ → unitInterval) × (Fin n → unitInterval)) →
      (ℕ ⊕ Fin n → unitInterval) := fun p i => Sum.elim p.1 p.2 i
  have hcombine : Measurable combine := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  apply Measure.eq_infinitePi
  intro s t ht
  change Measure.map combine _ _ = _
  rw [Measure.map_apply hcombine (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have hpre : combine ⁻¹' (Set.pi s t) =
      (Set.pi s.toLeft (fun r => t (Sum.inl r))) ×ˢ
        (Set.pi s.toRight (fun j => t (Sum.inr j))) := by
    ext p
    constructor
    · intro hp
      constructor
      · intro r hr
        exact hp (Sum.inl r) (Finset.mem_toLeft.mp hr)
      · intro j hj
        exact hp (Sum.inr j) (Finset.mem_toRight.mp hj)
    · rintro ⟨hL, hR⟩ i hi
      change Sum.elim p.1 p.2 i ∈ t i
      cases i with
      | inl r => exact hL r (Finset.mem_toLeft.mpr hi)
      | inr j => exact hR j (Finset.mem_toRight.mpr hi)
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun r _ => ht (Sum.inl r)),
    Measure.infinitePi_pi _ (fun j _ => ht (Sum.inr j)),
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

open scoped Classical in
private theorem map_mixed_unitInterval_uniform {n : ℕ} (M : ℕ → Option (Fin n)) :
    ((Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
      (Measure.pi fun _ : Fin n => (volume : Measure unitInterval))).map
        (fun p j => if h : ∃ r, M r = some j then p.1 (Classical.choose h) else p.2 j) =
      Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)) := by
  classical
  let ι : Fin n → ℕ ⊕ Fin n := fun j =>
    if h : ∃ r, M r = some j then Sum.inl (Classical.choose h) else Sum.inr j
  have hι : Function.Injective ι := by
    intro j j' heq
    dsimp only [ι] at heq
    split at heq <;> split at heq
    · next hj hj' =>
      have hs := Classical.choose_spec hj
      have hs' := Classical.choose_spec hj'
      rw [Sum.inl.inj heq] at hs
      exact Option.some.inj (hs.symm.trans hs')
    · contradiction
    · contradiction
    · exact Sum.inr.inj heq
  let combine : ((ℕ → unitInterval) × (Fin n → unitInterval)) →
      (ℕ ⊕ Fin n → unitInterval) := fun p i => Sum.elim p.1 p.2 i
  let project : (ℕ ⊕ Fin n → unitInterval) → (Fin n → unitInterval) :=
    fun ω j => ω (ι j)
  have hcombine : Measurable combine := by
    apply measurable_pi_iff.mpr
    intro i
    cases i with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hproject : Measurable project := measurable_pi_iff.mpr fun j => measurable_pi_apply _
  have hmap := congrArg (Measure.map project) (map_sumElim_unitInterval_uniform (n := n))
  rw [Measure.map_map hproject hcombine, Measure.map_infinitePi_infinitePi_of_inj hι,
    Measure.infinitePi_eq_pi (μ := fun _ : Fin n =>
      (volume : Measure unitInterval))] at hmap
  have hfun : (fun p j => if h : ∃ r, M r = some j then p.1 h.choose else p.2 j) =
      project ∘ combine := by
    funext p j
    change (if h : ∃ r, M r = some j then p.1 h.choose else p.2 j) =
      Sum.elim p.1 p.2 (if h : ∃ r, M r = some j then Sum.inl h.choose else Sum.inr j)
    split <;> rfl
  rw [hfun]
  exact hmap

end

end BGW.Laminations
