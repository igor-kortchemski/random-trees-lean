/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.LocallyFinite.Atoms
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.LeafConditioning.ForestLaw.Defs
public import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.Passage.Defs
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization
import BGW.Tree.Finite

/-!
# Leaf conditioning: Vervaat definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Vervaat/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- `W_k = ∑_{i<k} (ω i - 1)`, the walk of Section 1.3 (same expression as `IsFirstHit`).
-/
def walkSum (ω : ℕ → ℕ) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, ((ω i : ℤ) - 1)

/-- `Z^k = (W_1, W_2 - W_1, …, W_k - W_{k-1})`, the word of the first `k` steps, as a list `[ω 0 -
1, …, ω (k-1) - 1]` (the paper's `x_j` is `Z^k.get (j-1)`).
-/
def walkWord (ω : ℕ → ℕ) (k : ℕ) : List ℤ := (List.range k).map fun i => (ω i : ℤ) - 1

/-- The `i`-th cyclic shift `x^{(i)}` of Section 1.3: `x^{(i)}_k = x_{i+k mod p}` for `1 ≤ k ≤ p`
(`p = x.length`), in 0-based form `y[m] = x[(i+m) mod p]`.  The junk value `[]` for `p = 0`.
-/
def cyclicShift (x : List ℤ) (i : ℕ) : List ℤ :=
  List.ofFn fun m : Fin x.length => x.getD ((i + m) % x.length) 0

/-- **Definition 6.3 (`def:vervaat`)**, the index `i_*(x) = inf {j ≥ 1 ; w_j = min_{1 ≤ i ≤ k}
w_i}`, `w_j = x_1 + … + x_j` (`(x.take j).sum`).  The set is the set of `1 ≤ j ≤ k` with `w_j ≤
w_i` for all `1 ≤ i ≤ k` (equivalently `w_j = min`).  It is nonempty for `k ≥ 1`; for `x = []`
the junk value is `0`.
-/
noncomputable def vervaatIdx (x : List ℤ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ j ≤ x.length ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ x.length → (x.take j).sum ≤ (x.take i).sum}

/-- **Definition 6.3 (`def:vervaat`)**: the Vervaat transform `V(x) = x^{(i_*(x))}`.
-/
noncomputable def vervaat (x : List ℤ) : List ℤ := cyclicShift x (vervaatIdx x)

/-- `S̄^k(n)` of Section 6.3: words of length `k` with entries in `{-1,0,1,…}`, sum `-1`, exactly
`n` entries `-1`, and partial sums `> -1` for `1 ≤ m ≤ k-1`. `S̄(n) = ⋃_{k ≥ n} S̄^k(n)` is `⋃ k,
SBar k n`.
-/
def SBar (k n : ℕ) : Set (List ℤ) :=
  {x | x.length = k ∧ (∀ a ∈ x, -1 ≤ a) ∧ x.sum = -1 ∧ x.count (-1) = n ∧
    ∀ m : ℕ, 1 ≤ m → m < k → -1 < (x.take m).sum}

/-- `T_n = k`: `k` is the first time at which `Λ(k) = n` (`eq:notations`, `T_u = inf {k ≥ 0 ; Λ(k) =
⌊u⌋}`, here for integer `u = n`).  `Λ` is `walkLeafCount`.
-/
def IsMarkTime (n : ℕ) (ω : ℕ → ℕ) (k : ℕ) : Prop :=
  walkLeafCount ω k = n ∧ ∀ q < k, walkLeafCount ω q < n

/-- The event `{W_{T_n} = -1}` (`T_n < ∞` is part of it: on `{T_n = ∞}` the value `W_{T_n}` is
undefined and the event does not hold).
-/
def bridgeAtMark (n : ℕ) : Set (ℕ → ℕ) :=
  {ω | ∃ k, IsMarkTime n ω k ∧ walkSum ω k = -1}

/-- The event `{W_{T_n} = -1, V(W_1, W_2 - W_1, …, W_{T_n} - W_{T_n - 1}) = x}`.
-/
def vervaatAtMark (n : ℕ) (x : List ℤ) : Set (ℕ → ℕ) :=
  {ω | ∃ k, IsMarkTime n ω k ∧ walkSum ω k = -1 ∧ vervaat (walkWord ω k) = x}

/-- Tree side: the finite tree has `n` leaves and Łukasiewicz increment word `(W_1(τ), W_2(τ) -
W_1(τ), …, W_ζ(τ) - W_{ζ-1}(τ)) = x` (`PlaneTree.increments`, as in
`BGW.StableTrees.LeafConditioning.LeafConcentration`).
-/
def treeWordLeaves (n : ℕ) (x : List ℤ) : Set LocallyFinite.Tree :=
  finiteTreeEvent fun t => t.increments = x ∧ t.degreeCount 0 = n

/-- The paper's cyclic shift is Mathlib's `List.rotate`.
-/
theorem cyclicShift_eq_rotate (x : List ℤ) (i : ℕ) : cyclicShift x i = x.rotate i := by
  apply List.ext_getElem
  · simp [cyclicShift]
  · intro m h1 h2
    have hl : m < x.length := by simpa [cyclicShift] using h1
    have hp : (i + m) % x.length < x.length := Nat.mod_lt _ (by omega)
    simp [cyclicShift, List.getElem_rotate, List.getD_eq_getElem?_getD, Nat.add_comm,
      List.getElem?_eq_getElem hp]


/-- The Vervaat transform preserves word length. -/
theorem length_vervaat (x : List ℤ) : (vervaat x).length = x.length := by
  simp [vervaat, cyclicShift_eq_rotate]


/-- The Vervaat transform preserves the sum of a word. -/
theorem sum_vervaat (x : List ℤ) : (vervaat x).sum = x.sum := by
  rw [vervaat, cyclicShift_eq_rotate]; exact (List.rotate_perm _ _).sum_eq


/-- The Vervaat transform preserves the multiplicity of every entry. -/
theorem count_vervaat (x : List ℤ) (a : ℤ) : (vervaat x).count a = x.count a := by
  rw [vervaat, cyclicShift_eq_rotate]; exact (List.rotate_perm _ _).count_eq a

/-- `i_*` is the FIRST minimizing index (characterization used by the hand checks).
-/
theorem vervaatIdx_eq_of {x : List ℤ} {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ x.length)
    (hmin : ∀ i : ℕ, 1 ≤ i → i ≤ x.length → (x.take j).sum ≤ (x.take i).sum)
    (hfirst : ∀ j' : ℕ, 1 ≤ j' → j' < j → ∃ i : ℕ, 1 ≤ i ∧ i ≤ x.length ∧
      (x.take i).sum < (x.take j').sum) :
    vervaatIdx x = j := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨h1, h2, hmin⟩
  · have hne : {j : ℕ | 1 ≤ j ∧ j ≤ x.length ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ x.length → (x.take j).sum ≤ (x.take i).sum}.Nonempty :=
      ⟨j, h1, h2, hmin⟩
    obtain ⟨a1, a2, a3⟩ := Nat.sInf_mem hne
    by_contra hlt
    have hlt := Nat.lt_of_not_le hlt
    obtain ⟨i, i1, i2, i3⟩ := hfirst _ a1 hlt
    exact absurd (a3 i i1 i2) (not_le.2 i3)

/-- The vector `(W_0, …, W_m)`.
-/
def walkPath (m : ℕ) (ω : ℕ → ℕ) : Fin (m + 1) → ℤ := fun i => walkSum ω i

/-- The reversed vector `(Ŵ^{(m)}_0, …, Ŵ^{(m)}_m)`, `Ŵ^{(m)}_i = W_m - W_{m-i}`.
-/
def reversedPath (m : ℕ) (ω : ℕ → ℕ) : Fin (m + 1) → ℤ := fun i => walkSum ω m - walkSum ω (m - i)

/-- The conditioning event `{W_m = 0, Λ(m) = n}`.
-/
def timeReversalEvent (m n : ℕ) : Set (ℕ → ℕ) := {ω | walkSum ω m = 0 ∧ walkLeafCount ω m = n}

end BGW.StableTrees.LeafConditioning
