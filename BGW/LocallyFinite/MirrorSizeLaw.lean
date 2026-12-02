/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.SizeConditioning
public import BGW.Tree.Weight
public import BGW.Tree.Mirror

/-!
# Mirror invariance of size conditioning

On finite plane trees, mirroring preserves size and weight and is involutive. It therefore
preserves the conditioned Bienaymé mass of every finite-tree event, including at sizes of zero
mass. This finite-atom transport is the measure-theoretic input used to transfer the coding tail
in [Kortchemski2017].
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Mirroring any finite-plane-tree event preserves its measure under the Bienaymé law
conditioned on exact size. The statement needs no measurable structure on finite trees and no
positivity premise; at a null size both conditioned measures are zero. -/
theorem cond_sizeEvent_mirror (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set PlaneTree) :
    (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' (PlaneTree.mirror '' A)) =
      (bienaymeLaw μ)[|sizeEvent n] (PlaneTree.toLocallyFinite '' A) := by
  rw [cond_sizeEvent_image_eq_tsum μ (PlaneTree.mirror '' A), cond_sizeEvent_image_eq_tsum μ A]
  let e : {t : PlaneTree // t.size = n} ≃ {t : PlaneTree // t.size = n} :=
    { toFun := fun t => ⟨t.1.mirror, (PlaneTree.size_mirror t.1).trans t.2⟩
      invFun := fun t => ⟨t.1.mirror, (PlaneTree.size_mirror t.1).trans t.2⟩
      left_inv := fun t => Subtype.ext (PlaneTree.mirror_mirror t.1)
      right_inv := fun t => Subtype.ext (PlaneTree.mirror_mirror t.1) }
  let f (B : Set PlaneTree) (t : {t : PlaneTree // t.size = n}) : ℝ≥0∞ :=
    (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} * Set.indicator B 1 t.1
  calc
    (∑' t, f (PlaneTree.mirror '' A) t) = ∑' t, f (PlaneTree.mirror '' A) (e t) :=
      (e.tsum_eq _).symm
    _ = ∑' t, f A t := by
      apply tsum_congr
      intro t
      have hmem : t.1.mirror ∈ PlaneTree.mirror '' A ↔ t.1 ∈ A := by
        constructor
        · rintro ⟨s, hs, he⟩
          have hst := (Function.Involutive.injective PlaneTree.mirror_mirror) he
          exact hst ▸ hs
        · intro ht
          exact ⟨t.1, ht, rfl⟩
      change (bienaymeLaw μ)[|sizeEvent n] {t.1.mirror.toLocallyFinite} *
          Set.indicator (PlaneTree.mirror '' A) 1 t.1.mirror =
        (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} * Set.indicator A 1 t.1
      have hatom :
          (bienaymeLaw μ)[|sizeEvent n] {t.1.mirror.toLocallyFinite} =
            (bienaymeLaw μ)[|sizeEvent n] {t.1.toLocallyFinite} := by
        simp only [cond_sizeEvent_singleton, PlaneTree.size_mirror, PlaneTree.weight_mirror]
      rw [hatom]
      by_cases ht : t.1 ∈ A
      · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht, Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem (fun h => ht (hmem.mp h)), Set.indicator_of_notMem ht]

end BGW.LocallyFinite

