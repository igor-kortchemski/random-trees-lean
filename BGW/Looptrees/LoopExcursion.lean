/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.StepApprox

/-!
# Loop excursions

Deterministic càdlàg loop excursions and their nonnegative jumps.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-- Deterministic excursion hypotheses, allowing zero and continuous excursions
([CurienKortchemski2014] l. 332; no negative jumps l. 326). -/
def IsLoopExcursion (f : D 1 ℝ) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ (∀ t, Function.leftLim f t ≤ f t)

/-- Excursions without an exhaustion assumption ([CurienKortchemski2014] l. 332). -/
abbrev LoopExcursion := {f : D 1 ℝ // IsLoopExcursion f}

/-- The jump; at zero the subtype left-limit convention gives zero ([CurienKortchemski2014]
l. 332). -/
def excursionJump (f : D 1 ℝ) (r : unitInterval) : ℝ := f r - Function.leftLim f r

/-- Nonnegative jumps, including zero jumps at both endpoints ([CurienKortchemski2014] l.
326–332). -/
theorem excursionJump_nonneg (f : D 1 ℝ) (hf : IsLoopExcursion f) :
    (∀ r, 0 ≤ excursionJump f r) ∧ excursionJump f 0 = 0 ∧
    excursionJump f 1 = 0 ∧ Function.leftLim f 1 = 0 := by
  have hleftZero : Function.leftLim f 0 = 0 := by
    have h := leftLim_eq_of_isBot (f := (f : unitInterval → ℝ))
      (a := (0 : unitInterval)) (fun b => b.2.1)
    simpa [hf.1] using h
  have hnebot : NeBot (𝓝[Iio (1 : unitInterval)] 1) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, zero_lt_one⟩))]
    exact Set.mem_Iic.mpr le_rfl
  have hnonnegLeft : 0 ≤ Function.leftLim f 1 := by
    exact ge_of_tendsto (hx := hnebot) ((isCadlag f).tendsto_nhdsLT_leftLim 1)
      (Eventually.of_forall fun u => hf.2.2.1 u)
  have hleftOne : Function.leftLim f 1 = 0 := by
    apply le_antisymm
    · simpa [hf.2.1] using hf.2.2.2 1
    · exact hnonnegLeft
  refine ⟨fun r => sub_nonneg.mpr (hf.2.2.2 r), ?_, ?_, hleftOne⟩
  · simp [excursionJump, hleftZero, hf.1]
  · simp [excursionJump, hleftOne, hf.2.1]

end BGW.Looptrees
