/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import all BGW.Combinatorics.LabelledTreeCountAuxIdentity

/-!
# Labelled trees and Cayley's formula

`LabelledTree k` is the type of simple-graph trees on the vertex type `Fin k`. Cayley's
formula counts these trees by `k ^ (k - 2)` for positive `k`; natural subtraction and natural
powers make the exponent zero at `k = 1`. The separate zero theorem counts the empty type of
labelled trees on `Fin 0`.
-/

@[expose] public section

namespace BGW.Combinatorics

/-- A simple-graph tree whose vertices are labelled by `Fin k`. -/
abbrev LabelledTree (k : ℕ) := {G : SimpleGraph (Fin k) // G.IsTree}

/-- The finite labelled-tree type has a scoped finite enumeration. -/
noncomputable scoped instance labelledTreeFintype (k : ℕ) : Fintype (LabelledTree k) := by
  classical
  infer_instance

open scoped BGW.Combinatorics

/-- Convert a labelled tree to its ambient Prüfer state. -/
private noncomputable def toPruferState {k : ℕ} (T : LabelledTree k) :
    LabelledTreeCountAux.TreeState (Fin k) where
  alive := Finset.univ
  graph := T.1
  support := by simp
  connected := by
    rw [show (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)) = Set.univ by ext; simp]
    exact T.1.induceUnivIso.connected_iff.mpr T.2.connected
  acyclic := T.2.isAcyclic

/-- Convert an ambient Prüfer state on all labels back to a labelled tree. -/
private noncomputable def ofPruferState {k : ℕ} (s : LabelledTreeCountAux.TreeState (Fin k))
    (hs : s.alive = Finset.univ) : LabelledTree k :=
  ⟨s.graph, by
    apply s.graph.induceUnivIso.isTree_iff.mp
    rw [← show (↑s.alive : Set (Fin k)) = Set.univ by rw [hs]; ext; simp]
    exact s.isTree⟩

/-- The Prüfer code as a fixed-length vector. -/
private noncomputable def pruferEncode {k : ℕ} (T : LabelledTree k) :
    List.Vector (Fin k) (k - 2) :=
  ⟨LabelledTreeCountAux.encode (toPruferState T), by
    rw [LabelledTreeCountAux.length_encode]
    simp [toPruferState]⟩

/-- Reconstruct a labelled tree from a Prüfer vector. -/
private noncomputable def pruferDecode {k : ℕ} (hk : 2 ≤ k)
    (w : List.Vector (Fin k) (k - 2)) : LabelledTree k :=
  ofPruferState (LabelledTreeCountAux.decode Finset.univ (by simpa using hk) w.toList
    (by simp) (by simp)) (by simp)

/-- Cayley's formula for positive `k`; the singleton is handled directly. -/
theorem card_labelledTree {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (LabelledTree k) = k ^ (k - 2) := by
  classical
  by_cases hk2 : 2 ≤ k
  · have hbij : Function.Bijective (pruferEncode (k := k)) := by
      constructor
      · intro T U hTU
        have hv : LabelledTreeCountAux.encode (toPruferState T) =
            LabelledTreeCountAux.encode (toPruferState U) := congrArg List.Vector.toList hTU
        have hT := LabelledTreeCountAux.decode_encode (toPruferState T) (by
          simpa only [toPruferState, Fintype.card_fin, Finset.card_univ] using hk2)
        have hU := LabelledTreeCountAux.decode_encode (toPruferState U) (by
          simpa only [toPruferState, Fintype.card_fin, Finset.card_univ] using hk2)
        have hD : LabelledTreeCountAux.decode (toPruferState T).alive
            (by simpa only [toPruferState, Fintype.card_fin, Finset.card_univ] using hk2)
            (LabelledTreeCountAux.encode (toPruferState T)) (LabelledTreeCountAux.length_encode _)
            (fun _ hv => LabelledTreeCountAux.mem_encode (List.mem_toFinset.mp hv)) =
            LabelledTreeCountAux.decode (toPruferState U).alive
            (by simpa only [toPruferState, Fintype.card_fin, Finset.card_univ] using hk2)
            (LabelledTreeCountAux.encode (toPruferState U)) (LabelledTreeCountAux.length_encode _)
            (fun _ hv => LabelledTreeCountAux.mem_encode (List.mem_toFinset.mp hv)) :=
          LabelledTreeCountAux.decode_word_eq _ _ hv _ _ _ _
        apply Subtype.ext
        exact congrArg LabelledTreeCountAux.TreeState.graph (hT.symm.trans (hD.trans hU))
      · intro w
        refine ⟨pruferDecode hk2 w, List.Vector.toList_injective ?_⟩
        change LabelledTreeCountAux.encode (toPruferState (pruferDecode hk2 w)) = w.toList
        have hs : toPruferState (pruferDecode hk2 w) =
            LabelledTreeCountAux.decode Finset.univ (by simpa using hk2) w.toList
              (by simp) (by simp) := by
          apply LabelledTreeCountAux.TreeState.ext
          · exact (LabelledTreeCountAux.decode_alive Finset.univ (by simpa using hk2)
              w.toList (by simp) (by simp)).symm
          · rfl
        rw [hs]
        exact LabelledTreeCountAux.encode_decode Finset.univ (by simpa using hk2)
          w.toList (by simp) (by simp)
    calc
      Fintype.card (LabelledTree k) = Fintype.card (List.Vector (Fin k) (k - 2)) :=
        Fintype.card_congr (Equiv.ofBijective _ hbij)
      _ = k ^ (k - 2) := by simp
  · have hk1 : k = 1 := by omega
    subst k
    rw [show 1 - 2 = 0 by omega, pow_zero, Fintype.card_eq_one_iff]
    refine ⟨⟨⊥, .of_subsingleton⟩, fun T => ?_⟩
    apply Subtype.ext
    ext u v
    have huv : u = v := Subsingleton.elim _ _
    subst v
    simp

/-- There is no connected nonempty graph on the empty vertex type. -/
theorem card_labelledTree_zero : Fintype.card (LabelledTree 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun T => T.2.connected.nonempty.elim Fin.elim0⟩

end BGW.Combinatorics
