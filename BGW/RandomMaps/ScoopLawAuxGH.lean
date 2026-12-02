/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.ScoopAuxSplitGraph

/-!
# Auxiliary isometry for the simplified scoop graph

Private graph-metric packaging for the Gromov–Hausdorff statements.
-/

public section

noncomputable section

open BGW.PlaneTree BGW.Looptrees BGW.Multitype.TwoType
open scoped Classical

namespace BGW.RandomMaps

private theorem adj_of_connected_ne {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hcard : Fintype.card V = 2) {x y : V} (hxy : x ≠ y) :
    G.Adj x y := by
  obtain ⟨w⟩ := hG.preconnected x y
  cases w with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ h _ =>
    have hz : z = y := by
      by_contra hzy
      have : 2 < Fintype.card V := Fintype.two_lt_card_iff.mpr ⟨x, z, y, h.ne, hxy, hzy⟩
      omega
    simpa [hz] using h

private theorem dist_exterior_eq_one_of_ne {m : ℕ} (R : RawBoundaryMap m)
    (x y : R.ExteriorVertex) (hxy : x ≠ y) :
    let _ : MetricSpace R.ExteriorVertex := R.scoopGraph_connected.metricSpace
    Fintype.card R.ExteriorVertex = 2 → dist x y = 1 := by
  dsimp only
  intro hc
  change (R.scoopGraph.dist x y : ℝ) = 1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr
    (adj_of_connected_ne R.scoopGraph R.scoopGraph_connected hc hxy), Nat.cast_one]

private theorem dist_loopPrime_eq_one_of_ne (t : PlaneTree)
    (x y : LoopPrimePoint t) (hcard : Fintype.card (LoopPrimePoint t) = 2)
    (hxy : x ≠ y) : dist x y = 1 := by
  rw [dist_loopPrime_eq, SimpleGraph.dist_eq_one_iff_adj.mpr
    (adj_of_connected_ne (loopPrimeGraph t) (loopPrimeGraph_connected t) hcard hxy),
    Nat.cast_one]

private def rawScoopIsometry {m : ℕ} (R : RawBoundaryMap m) :
    letI : MetricSpace R.ExteriorVertex := R.scoopGraph_connected.metricSpace
    R.ExteriorVertex ≃ᵢ ContractedLoopPoint (jsCollapseEven R.scoopTree) := by
  let _ : MetricSpace R.ExteriorVertex := R.scoopGraph_connected.metricSpace
  let e : R.ExteriorVertex ≃ᵢ ContractedLoopPoint (jsCollapseEven R.scoopTree) :=
    { toEquiv := R.scoopGraphIsoContracted.toEquiv
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro x y
        exact R.dist_scoopGraphIsoContracted x y }
  exact e

end BGW.RandomMaps

end
