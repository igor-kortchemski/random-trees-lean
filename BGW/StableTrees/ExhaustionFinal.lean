/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExhaustionLadder
public import BGW.StableTrees.ExhaustionTransport
import Mathlib.Data.NNRat.Encodable

/-!
# Simultaneous stable-path and normalized-excursion exhaustion
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.Exhaustion

/-- Fixed-time source concentration after prefix reversal ([CurienKortchemski2014], l. 557–570). -/
theorem ae_futureInfSource_countablySupported {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (t : ℝ≥0) : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      IsCountablySupported (futureInfSource f t) := by
  by_cases ht : t = 0
  · subst t
    apply ae_of_all
    intro f
    refine ⟨∅, countable_empty, ?_⟩
    simp only [compl_empty, futureInfSource_univ, futureInf_self, sub_self,
      ENNReal.ofReal_zero]
  · filter_upwards [ae_reversed_pureJump_of_ae ⟨hθ.1, hθ.2.le⟩
      (pos_iff_ne_zero.mpr ht) (ae_supRunning_pureJump hθ t),
      ae_leftLim_le_stableLocalLaw ⟨hθ.1, hθ.2.le⟩] with f hp hn
    exact countablySupported_of_reversed_pureJump f t hn hp

/-- Exhaustion with one exceptional set for all times, by rational source domination
([CurienKortchemski2014], `lem:jumps`, l. 557–562). -/
theorem ae_exhausts {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), Exhausts f := by
  have hall : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ≥0,
      IsCountablySupported (futureInfSource f (q : ℝ≥0)) :=
    ae_all_iff.mpr (fun q => ae_futureInfSource_countablySupported hθ q)
  filter_upwards [hall] with f hf
  intro t
  exact exhaustsAt_of_countablySupported f t (countablySupported_all_of_rat f hf t)

/-- FULL. Structural normalized excursion output on the existing carrier,
with one exceptional set for all times ([CurienKortchemski2014], l. 576–580). -/
theorem ae_unit_futureInfSource_countablySupported {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∀ᵐ e ∂(unitExcursionLaw θ : Measure Excursion),
      ∀ t, IsCountablySupported (futureInfSource e.path t) := by
  apply ae_unit_countablySupported_of_process hθ
  filter_upwards [ae_exhausts hθ] with f hf
  intro t
  exact (exhaustionDefect_eq_zero_iff f t).mp
    ((exhaustsAt_iff_defect_eq_zero f t).mp (hf t))


end BGW.StableTrees.Exhaustion
