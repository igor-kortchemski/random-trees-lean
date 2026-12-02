/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.SemigroupConvergenceAuxExp

/-!
# Private orbit derivatives for Trotter--Kato convergence
-/

open Filter MeasureTheory Set Topology
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.TrotterKatoConvergence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem hasDerivWithinAt_orbitReal {T : ContractionSemigroup X} {f g : X}
    (h : HasGenerator T f g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (orbitReal T f) (T.op t.toNNReal g) (Ioi t) t := by
  have hzero := hasDerivWithinAt_orbitReal_zero h
  have hlin : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hc : HasDerivWithinAt (fun s => orbitReal T f (s - t)) g (Ioi t) t := by
    simpa only [Function.comp_def, one_smul] using
      hzero.scomp_of_eq (s := Ioi t) (t' := Ioi 0) t hlin.hasDerivWithinAt
        (fun s hs => sub_pos.mpr hs) (sub_self t).symm
  have hc' := (T.op t.toNNReal).hasFDerivAt.comp_hasDerivWithinAt t hc
  refine hc'.congr_of_eventuallyEq ?_ (by simp [orbitReal, op_zero_apply])
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : 0 ≤ s - t := (sub_pos.mpr hs).le
  simp only [Function.comp_apply, orbitReal]
  rw [← T.op_add (s - t).toNNReal t.toNNReal]
  congr 2
  rw [← NNReal.coe_inj]
  simp [hst, ht, sub_add_cancel, ht.trans hs.le]

end BGW.Probability.Feller.TrotterKatoConvergence
