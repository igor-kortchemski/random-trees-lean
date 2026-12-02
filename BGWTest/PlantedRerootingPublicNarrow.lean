/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Combinatorics.Dissection.Rerooting

/-!
# Ordinary-import checks for planted rerooting

The public pair equivalence composes with the fixed-leaf isometry, and its
public inverse and address-projection formulas are usable without private
module access.
-/

noncomputable section

open BGW.PlaneTree BGW.LocallyFinite BGW.Combinatorics.Dissection

example {n : ℕ} (t : LeafOnlyTree n) (x y : PlantedLeafPoint (plantTree t.1)) :
    let a := (rerootLeafPairEquiv n) ⟨t, x, y⟩
    dist a.2.1 a.2.2 = dist (PlantedLeafPoint.root _) y := by
  dsimp only
  rw [rerootLeafPairEquiv_apply]
  exact dist_leafOnlyRerootLeafEquiv t x _ y

example {n : ℕ} (t : LeafOnlyTree n) (x y : PlantedLeafPoint (plantTree t.1)) :
    (rerootLeafPairEquiv n).symm ⟨t, x, y⟩ =
      ⟨leafOnlyReroot t x, leafOnlyRerootLeafEquiv t x (PlantedLeafPoint.root _),
        leafOnlyRerootLeafEquiv t x y⟩ := by
  simp only [rerootLeafPairEquiv_symm]

example {n : ℕ} (t : LeafOnlyTree n) (x y : PlantedLeafPoint (plantTree t.1)) :
    (leafOnlyRerootLeafEquiv t x y).1.1 =
      rerootAddress (plantTree t.1).1 x.1.1 y.1.1 := by
  simp only [leafOnlyRerootLeafEquiv_apply_address]

example (t : BGW.PlaneTree) {u : List ℕ} (hu : t.IsVertex u) (v : t.Vertex) :
    List.IsRotated ((neighborAddresses t v.1).map (rerootAddress t u))
      (neighborAddresses (reroot t u) (rerootAddress t u v.1)) := by
  simpa only [neighborAddresses_def] using
    (isRotated_map_rerootAddress_neighborAddresses t hu v)
