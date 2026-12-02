/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.WeightedBridge.Basic

/-!
# Position paths for finite weighted bridges

Cumulative sums identify increment bridges with nondecreasing position paths from zero to the
prescribed endpoint. The identification transports weighted bridge laws to position paths, and
exponential tilting preserves both the unbundled and bundled position distributions.

Provenance: donor `2402.04098v3-levymaps`.
Snapshot SHA-256: f422836ea7285c0ee07d7cfbc0165806fb4291a6a7c3e9fb6f624df305dac3b3.
Sources:
`LevyMaps/Discrete/WeightedBridge.lean`.
-/

@[expose] public section

namespace BGW.Probability.WeightedBridge

open scoped BigOperators NNReal ENNReal

/-- Cumulative position at a time between zero and `n`, on the bundled bridge domain.
`partialSums` exposes the same sums on arbitrary increment vectors. -/
def position {n m : ℕ} (p : Bridge n m) (k : Fin (n + 1)) : ℕ :=
  ∑ i : Fin n with i.val < k.val, p.val i

/-- Every bridge starts at position zero. -/
@[simp]
theorem position_zero {n m : ℕ} (p : Bridge n m) : position p 0 = 0 := by
  simp [position]

/-- Every bridge ends at its prescribed endpoint. -/
@[simp]
theorem position_last {n m : ℕ} (p : Bridge n m) : position p (Fin.last n) = m := by
  simpa [position] using p.property

/-- Consecutive positions differ by exactly the specified increment. -/
theorem position_succ {n m : ℕ} (p : Bridge n m) (j : Fin n) :
    position p j.succ = position p j.castSucc + p.val j := by
  have hfilter : (Finset.univ.filter fun i : Fin n => i.val < j.val + 1) =
      insert j (Finset.univ.filter fun i : Fin n => i.val < j.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hi
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr (by have := Fin.val_injective.ne hij; omega)
    · intro hi
      rcases hi with rfl | hi <;> omega
  simp only [position, Fin.val_succ, Fin.val_castSucc, hfilter]
  rw [Finset.sum_insert (by simp)]
  exact Nat.add_comm _ _

/-- Cumulative positions are nondecreasing. -/
theorem position_monotone {n m : ℕ} (p : Bridge n m) : Monotone (position p) := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk hij

/-- The position-path carrier in [KM23]: nondecreasing paths from zero to `m`. -/
def PositionBridge (n m : ℕ) :=
  {s : Fin (n + 1) → ℕ // s 0 = 0 ∧ s (Fin.last n) = m ∧ Monotone s}

/-- Recover increments by subtracting adjacent positions. -/
def ofPositions {n m : ℕ} (s : PositionBridge n m) : Bridge n m :=
  ⟨fun i => s.val i.succ - s.val i.castSucc, by
    have hstep (i : Fin n) :
        s.val i.castSucc + (s.val i.succ - s.val i.castSucc) = s.val i.succ :=
      Nat.add_sub_of_le (s.property.2.2 (by change i.val ≤ i.val + 1; omega))
    have hsum :
        (∑ i : Fin n, s.val i.castSucc) +
          (∑ i : Fin n, (s.val i.succ - s.val i.castSucc)) =
            ∑ i : Fin n, s.val i.succ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => hstep i)
    have htel : (∑ i : Fin n, s.val i.succ) =
        (∑ i : Fin n, s.val i.castSucc) + m := by
      have h := (Fin.sum_univ_succ s.val).symm.trans (Fin.sum_univ_castSucc s.val)
      simpa [s.property.1, s.property.2.1] using h
    exact Nat.add_left_cancel (hsum.trans htel)⟩

/-- Partial sums reconstruct every admissible position path, not just a subset. -/
theorem position_ofPositions {n m : ℕ} (s : PositionBridge n m) :
    position (ofPositions s) = s.val := by
  funext k
  refine Fin.induction ?_ (fun i ih => ?_) k
  · simpa using s.property.1.symm
  · rw [position_succ, ih]
    exact Nat.add_sub_of_le (s.property.2.2 (by change i.val ≤ i.val + 1; omega))

/-- The increment representation is equivalent to the paper's position carrier. -/
def positionEquiv (n m : ℕ) : Bridge n m ≃ PositionBridge n m where
  toFun p := ⟨position p, position_zero p, position_last p, position_monotone p⟩
  invFun := ofPositions
  left_inv p := by
    apply Subtype.ext
    funext i
    change position p i.succ - position p i.castSucc = p.val i
    rw [position_succ, Nat.add_sub_cancel_left]
  right_inv s := Subtype.ext (position_ofPositions s)

/-- The concrete position-path distribution, as in [KM23], Section 3.1.1. -/
noncomputable def positionLaw (w : ℕ → ℝ≥0) (n m : ℕ)
    (h : 0 < normalizer w n m) : PMF (Fin (n + 1) → ℕ) :=
  (law w n m h).map position

/-- Tilting also preserves the joint law of all cumulative positions. -/
theorem positionLaw_tilt (w : ℕ → ℝ≥0) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (n m : ℕ) (h : 0 < normalizer w n m) :
    positionLaw (tilt w a b) n m ((normalizer_tilt_pos_iff w ha hb n m).2 h) =
      positionLaw w n m h := by
  unfold positionLaw
  rw [law_tilt w ha hb]

/-- The same invariance directly on the paper's bundled position-path carrier. -/
theorem positionBridgeLaw_tilt (w : ℕ → ℝ≥0) {a b : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (n m : ℕ) (h : 0 < normalizer w n m) :
    (law (tilt w a b) n m ((normalizer_tilt_pos_iff w ha hb n m).2 h)).map
        (positionEquiv n m) =
      (law w n m h).map (positionEquiv n m) := by
  rw [law_tilt w ha hb]

end BGW.Probability.WeightedBridge
