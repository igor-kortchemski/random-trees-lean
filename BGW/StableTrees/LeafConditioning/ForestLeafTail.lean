/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Conditioning.Defs
public import BGW.StableTrees.OffspringMean
import all BGW.StableTrees.LeafConditioning.ForestLeafTailAux

/-!
# Uniform forest leaf tails

The exact-leaf-count mass of a critical forest, estimated through its block-walk
representation and a uniform negative-endpoint walk bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
open BGW BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees
open BGW.StableTrees.LeafConditioning

namespace BGW.StableTrees.LeafConditioning

/-- Uniform tail for the exact-count mass that `j` independent critical trees have
exactly `r` leaves in total. The mass is finite by `psi_ne_top`, so `toReal` introduces
no infinite-value junk case. All positive integers `r` and `j` are included, with no
bounded-window restriction. Periodic laws and every endpoint residue are admitted;
the large-`j` regime beyond the local-lattice window remains part of this theorem.

Source: [CurienHaasKortchemski2015]. The forest estimate is an ingredient for proving `lem:height`,
which states the conditioned-tree height bound.
Proof reference: `psi_eq_blockWalk`, which supplies the exact `j / r` factor. -/
theorem psi_le_exp_neg_div_sqrt (μ : PMF ℕ)
    (hmean : offspringMean μ.toMeasure = 1) (hμ1 : μ 1 = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ.toMeasure) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ r j : ℕ, 1 ≤ r → 1 ≤ j →
      (psi μ r j).toReal ≤
        C * j * (r : ℝ) ^ (-(3 : ℝ) / 2) *
          Real.exp (-c * j / Real.sqrt r) := by
  have hc : IsCritical μ := (isCritical_iff_offspringMean_eq_one μ).mpr hmean
  have hne : μ 1 ≠ 1 := by simp [hμ1]
  exact ForestLeafTailAux.psi_exp_neg_div_sqrt μ hc hne hμ1 hexp

end BGW.StableTrees.LeafConditioning
