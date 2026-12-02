/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Gluing

/-!
# Marked convergence under isometric net inclusions
-/

public section

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.Looptrees.BrownianLooptreeGluing

open BGW.ContinuumTrees.RealTree BGW.MetricMeasure

universe u

/-- Extend a coupling from an isometric net to its ambient compact space, keeping every
marked-pair distance and increasing the Hausdorff error by at most the net radius. -/
theorem markedGHDist_le_of_net {V X Y : Type u}
    [MetricSpace V] [CompactSpace V] [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (j : V → X) (hj : Isometry j) {r : ℝ} (hr : 0 ≤ r)
    (hnet : ∀ x : X, ∃ v : V, dist x (j v) ≤ r)
    (k : ℕ) (x : ℕ → V) (y : ℕ → Y) :
    markedGHDist k (j ∘ x) y ≤ markedGHDist k x y + r := by
  let : Nonempty V := ⟨x 0⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨C, hC⟩ := exists_markedCouplingCost_lt_markedGHDist_add k x y hε
  let f := toGlueL hj C.left_isometry
  let g := toGlueR hj C.left_isometry
  have hf : Isometry f := toGlueL_isometry hj C.left_isometry
  have hg : Isometry g := toGlueR_isometry hj C.left_isometry
  have hfg (v : V) : f (j v) = g (C.left v) :=
    congrFun (toGlue_commute hj C.left_isometry) v
  let D : GHPCoupling X Y :=
    ⟨_, inferInstance, f, g ∘ C.right, hf, hg.comp C.right_isometry⟩
  let d := markedCouplingCost k C x y
  have hd : 0 ≤ d := markedCouplingCost_nonneg k C x y
  have hleft := isCompact_range C.left_isometry.continuous
  have hright := isCompact_range C.right_isometry.continuous
  have hnleft : (range C.left).Nonempty := ⟨_, mem_range_self (x 0)⟩
  have hnright : (range C.right).Nonempty := ⟨_, mem_range_self (y 0)⟩
  have hh := hausdorffDist_le_markedCouplingCost k C x y
  have hcost : markedCouplingCost k D (j ∘ x) y ≤ d + r := by
    apply (markedCouplingCost_le_iff k D _ _).2
    constructor
    · apply hausdorffDist_le_of_mem_dist (add_nonneg hd hr)
      · rintro _ ⟨z, rfl⟩
        obtain ⟨v, hv⟩ := hnet z
        obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hright.exists_infDist_eq_dist hnright (C.left v)
        refine ⟨D.right w, mem_range_self _, ?_⟩
        apply (dist_triangle _ (f (j v)) _).trans
        change dist (f z) (f (j v)) + dist (f (j v)) (g (C.right w)) ≤ _
        rw [hf.dist_eq, hfg, hg.dist_eq, ← hw]
        have hnear := infDist_le_hausdorffDist_of_mem (mem_range_self v)
          (hausdorffEDist_ne_top_of_nonempty_of_bounded hnleft hnright
            hleft.isBounded hright.isBounded)
        linarith
      · rintro _ ⟨w, rfl⟩
        obtain ⟨_, ⟨v, rfl⟩, hv⟩ := hleft.exists_infDist_eq_dist hnleft (C.right w)
        refine ⟨D.left (j v), mem_range_self _, ?_⟩
        change dist (g (C.right w)) (f (j v)) ≤ _
        rw [hfg, hg.dist_eq, ← hv]
        have hnear := infDist_le_hausdorffDist_of_mem (mem_range_self w)
          (hausdorffEDist_ne_top_of_nonempty_of_bounded hnright hnleft
            hright.isBounded hleft.isBounded)
        rw [hausdorffDist_comm] at hnear
        linarith
    · intro i
      change dist (f (j (x i))) (g (C.right (y i))) ≤ _
      rw [hfg, hg.dist_eq]
      exact (dist_marked_le_markedCouplingCost k C x y i).trans (le_add_of_nonneg_right hr)
  exact ((markedGHDist_le k D _ _).trans hcost).trans (by dsimp [d]; linarith)

end BGW.Looptrees.BrownianLooptreeGluing
