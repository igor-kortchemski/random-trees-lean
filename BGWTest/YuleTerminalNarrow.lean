/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.RandomGrowth.YuleTerminal

/-!
Narrow consumer checks for the terminal Yule value and its individual-clock transport.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory Filter
open ProbabilityTheory (expMeasure)
open BGW.Probability
open scoped Topology

example :
    ((yuleHoldingLaw 1).map (yuleTerminalValue 1)) (Set.Ioi 1) =
      ENNReal.ofReal (Real.exp (-1)) := by
  rw [yuleHoldingLaw_map_yuleTerminalValue 1 one_pos,
    expMeasure_Ioi_of_nonneg one_pos (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

example :
    ((yuleClockSourceLaw 1 one_pos).map (yuleClockTerminalValue 1)) (Set.Ioi 0) = 1 := by
  rw [yuleClockSourceLaw_map_yuleClockTerminalValue 1 one_pos,
    expMeasure_Ioi_of_nonneg one_pos (le_refl 0)]
  simp

example (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ ω ∂yuleHoldingLaw lam,
      Tendsto (fun n : ℕ => Real.exp (-(lam * (n : ℝ))) *
        (yulePopulation ω (n : ℝ) : ℝ)) atTop
        (𝓝 (yuleTerminalValue lam ω)) := by
  filter_upwards [ae_tendsto_yulePopulation_terminalValue lam hlam] with ω hω
  simpa only [Function.comp_def] using hω.comp tendsto_natCast_atTop_atTop

example :
    ∀ᵐ ξ ∂yuleClockSourceLaw 1 one_pos,
      Tendsto (fun t : ℝ => Real.exp (-t) *
        (yulePopulation (fun n => yuleClockGap ξ n) t : ℝ)) atTop
        (𝓝 (yuleClockTerminalValue 1 ξ)) := by
  simpa only [one_mul] using ae_tendsto_yulePopulation_yuleClockTerminalValue 1 one_pos

example :
    ((yuleHoldingLaw 2).map (yuleTerminalValue 2)) (Set.Ioi 1) =
      ENNReal.ofReal (Real.exp (-1)) := by
  rw [yuleHoldingLaw_map_yuleTerminalValue 2 (by norm_num),
    expMeasure_Ioi_of_nonneg one_pos (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

end BGW.RandomGrowth
