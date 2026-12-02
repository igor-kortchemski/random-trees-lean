/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxProbability

/-!
An eventwise estimate for transferring real-measure differences between two spaces.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedIndependence

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- Two events whose good parts have equal mass differ by at most the mass outside those parts. -/
theorem abs_measureReal_sub_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsZeroOrProbabilityMeasure P]
    [IsZeroOrProbabilityMeasure Q] {D U : Set Ω} {E V : Set Ξ}
    (hU : MeasurableSet U) (hV : MeasurableSet V)
    (he : P.real (D ∩ U) = Q.real (E ∩ V)) (hv : P.real U = Q.real V) :
    |P.real D - Q.real E| ≤ 1 - P.real U := by
  have hd := measureReal_sdiff_add_inter (μ := P) (s := D) hU
  have hq := measureReal_sdiff_add_inter (μ := Q) (s := E) hV
  have hp : P.real (D \ U) ≤ 1 - P.real U := by
    calc
      _ ≤ P.real Uᶜ := measureReal_mono (fun _ h => h.2)
      _ ≤ _ := by rw [measureReal_compl hU]; exact sub_le_sub_right measureReal_le_one _
  have hq' : Q.real (E \ V) ≤ 1 - P.real U := by
    calc
      _ ≤ Q.real Vᶜ := measureReal_mono (fun _ h => h.2)
      _ ≤ _ := by rw [measureReal_compl hV, hv]; exact sub_le_sub_right measureReal_le_one _
  rw [abs_le]
  constructor <;> linarith only [hd, hq, he, hp, hq',
    measureReal_nonneg (μ := P) (s := D \ U), measureReal_nonneg (μ := Q) (s := E \ V)]


end

end BGW.LocallyFinite.NongenericAttachedIndependence
