/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Combinatorics.Dissection.RandomThresholdAuxWord

/-!
# First-moment transfer for ancestral words

For any predicate of the prefix, the finite-tree event is covered by its realizing
word events. The corresponding cylinders on the sequence space are disjoint.
-/

open MeasureTheory BGW.LocallyFinite BGW.StableTrees.LeafConditioning

namespace BGW.Combinatorics.Dissection.RandomThresholdAux

private theorem word_event_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (ν : Measure (ℕ → AncestralStep)) {h : ℕ}
    (hmass : ∀ w : Fin h → AncestralStep,
      bienaymeLaw μ (finiteTreeEvent (realizes w)) = ν {s | ∀ i : Fin h, s i = w i})
    (P : (Fin h → AncestralStep) → Prop) (A : Set (ℕ → AncestralStep))
    (hP : ∀ w, P w → ∀ s, (∀ i : Fin h, s i = w i) → s ∈ A) :
    bienaymeLaw μ (finiteTreeEvent (fun t => ∃ w, realizes w t ∧ P w)) ≤ ν A := by
  let E : {w // P w} → Set Tree := fun w => finiteTreeEvent (realizes w.1)
  let F : {w // P w} → Set (ℕ → AncestralStep) :=
    fun w => {s | ∀ i : Fin h, s i = w.1 i}
  calc
    _ ≤ bienaymeLaw μ (⋃ w, E w) := by
      apply measure_mono
      rintro T ⟨t, ht, w, hw, hp⟩
      exact Set.mem_iUnion.mpr ⟨⟨w, hp⟩, t, ht, hw⟩
    _ ≤ ∑' w, bienaymeLaw μ (E w) := measure_iUnion_le E
    _ = ∑' w, ν (F w) := tsum_congr fun w => hmass w.1
    _ = ν (⋃ w, F w) := by
      symm
      apply measure_iUnion
      · intro u v huv
        refine Set.disjoint_left.mpr fun s hs ht => huv (Subtype.ext (funext fun i => ?_))
        exact (hs i).symm.trans (ht i)
      · intro w
        have hF : F w = ⋂ i : Fin h, (fun s : ℕ → AncestralStep => s i) ⁻¹' {w.1 i} := by
          ext s
          simp [F]
        rw [hF]
        exact MeasurableSet.iInter fun i =>
          measurable_pi_apply (i : ℕ) (measurableSet_singleton _)
    _ ≤ ν A := measure_mono (Set.iUnion_subset fun w s hs => hP w.1 w.2 s hs)

end BGW.Combinatorics.Dissection.RandomThresholdAux
