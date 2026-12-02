/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux

/-!
# Height through reversed weak upper records

Reversing the strict prefixes of a Łukasiewicz path turns ancestral lower records into weak
upper records. The reversal fixes the empty prefix and exchanges the two finite index sets.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

open scoped Classical in
/-- Discrete height is recovered directly from upper records of the reversed path differences.
The proof reuses `PlaneTree.height_eq_card_recordMin`; there is no separate lower-record wrapper. -/
private theorem height_eq_card_weakUpperRecords_reverse (t : BGW.PlaneTree)
    (i : Fin t.size) :
    t.height i = (weakUpperRecords
      (fun j => t.lukasiewicz i.1 - t.lukasiewicz (i.1 - j)) i.1).card := by
  rw [t.height_eq_card_recordMin]
  apply Finset.card_bij' (fun j _ => i.1 - j) (fun j _ => i.1 - j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    intro k hk
    have hc := hj.2 (i.1 - k) (by omega) (by omega)
    rw [show i.1 - (i.1 - j) = j by omega]
    omega
  · intro j hj
    simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    intro k hk hki
    have hc := hj.2 (i.1 - k) (by omega)
    rw [show i.1 - (i.1 - k) = k by omega] at hc
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    omega
  · intro j hj
    simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc] at hj
    omega

/-- The colour-exchanged coding coordinates of a white-rooted tree in white DFS order:
black children and white grandchildren. -/
private def whitePackets (t : BGW.PlaneTree) : List (ℕ × ℕ) :=
  (evenDepthAddresses t).map fun u => (childDegreeAt t u, grandchildDegreeAt t u)

/-- Two endpoint equalities and strict-prefix excursion inequalities for the white packets. -/
private def whitePacketExcursion {Ω : Type*}
    (Z : ℕ → Ω → ℕ × ℕ) (N A : ℕ) : Set Ω :=
  {ω | (∑ i ∈ Finset.range A, (Z i ω).1) = N ∧
       BGW.Probability.RandomWalk.walkPath (fun i => ((Z i ω).2 : ℤ) - 1) A = -1 ∧
       ∀ k < A, 0 ≤ BGW.Probability.RandomWalk.walkPath (fun i => ((Z i ω).2 : ℤ) - 1) k}

end BGW.Multitype.TwoType
