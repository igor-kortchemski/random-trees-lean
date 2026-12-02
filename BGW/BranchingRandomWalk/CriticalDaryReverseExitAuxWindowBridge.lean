/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowProduct
import BGW.BranchingRandomWalk.CriticalDaryReverseExitAuxWindowCore

/-! Proof tactics for specializing the tilt-parameterized window formulas. -/

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow

open Lean

/-- Compare the two numerator formulas by the option tag and the active sibling guards. -/
scoped macro "dary_window_mass_eq " κ:Lean.Parser.Tactic.elimTarget : tactic => do
  let numerator := mkIdent `BGW.BranchingRandomWalk.criticalDaryReverseWindowNumeratorMass
  `(tactic|
    (cases $κ with
     | none => rfl
     | some c =>
       unfold $numerator windowNumeratorMass
       dsimp only
       congr 1
       · exact ite_cond_congr rfl
       · apply tsum_congr
         intro kj
         exact ite_congr rfl (fun _ => ite_cond_congr rfl) (fun _ => rfl)))

/-- Compare either d-ary ratio with the corresponding specialization of the core formula. -/
scoped macro "dary_window_ratio_eq " d:ident hd:ident L:ident K:ident f:ident : tactic => do
  let mass := mkIdent `BGW.BranchingRandomWalk.criticalDaryReverseWindowNumeratorMass
  let dataOK := mkIdent `BGW.BranchingRandomWalk.criticalDaryReverseWindowDataOK
  let numerator := mkIdent `BGW.BranchingRandomWalk.criticalDaryReverseWindowNumerator
  let finiteRatio := mkIdent `BGW.BranchingRandomWalk.criticalDaryFiniteWindowRatio
  let infiniteRatio := mkIdent `BGW.BranchingRandomWalk.criticalDaryInfiniteWindowRatio
  `(tactic|
    (funext z w
     have hm (o : Option ℝ) :
         $mass $d $hd o $L $K $f z w = windowNumeratorMass (sharedShiftCriticalTilt $d) o
           $L $K $f z w := by
       dary_window_mass_eq o
     have hg (o : Option ℝ) :
         $dataOK $d $hd o $L $K $f z w = windowDataOK (sharedShiftCriticalTilt $d) o
           $L $K $f z w := by
       unfold $dataOK windowDataOK
       rw [hm] <;> rfl
     have hn (o : Option ℝ) :
         $numerator $d $hd o $L $K $f z w = windowNumerator (sharedShiftCriticalTilt $d) o
           $L $K $f z w := by
       unfold $numerator windowNumerator
       rw [hm] <;> rfl
     first
     | unfold $finiteRatio windowFiniteRatio
     | unfold $infiniteRatio windowInfiniteRatio
     rw [hg, hn] <;> exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)))

end BGW.BranchingRandomWalk.CriticalDaryReverseExitWindow
