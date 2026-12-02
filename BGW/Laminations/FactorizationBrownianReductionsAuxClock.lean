/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding

/-!
# Elementary comparison of the two [FerayKortchemski2018] clock normalizations
-/

@[expose] public section

open Set Filter Topology
open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossing BGW.Multitype.TwoType
open BGW.Combinatorics.NonCrossingPartition
open scoped Topology

namespace BGW.Laminations.LongCycleFactorization.AuxClock

private theorem natSum_take_le_sum (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  rw [← List.sum_take_add_sum_drop xs k]
  omega

/-- The white-child clock error, written using the parity-degree word. -/
theorem whiteChildPrefixClockError_eq_parityDegrees (t : PlaneTree) (A N : ℕ)
    (hN : (parityDegrees t).1.length = N) :
    whiteChildPrefixClockError t A =
      ⨆ u : Set.Icc (0 : ℝ) 1,
        |((((parityDegrees t).1.take ⌊(N : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ) /
          (A : ℝ) - (u : ℝ)| := by
  unfold whiteChildPrefixClockError whiteChildPrefixClock
  rw [AuxCoding.childDegrees_cast_eq_parityDegrees]
  apply congrArg iSup
  funext u
  change |((((((parityDegrees t).1.map fun a : ℕ => (a : ℤ)).take
      ⌊(((parityDegrees t).1.map fun a : ℕ => (a : ℤ)).length : ℝ) * (u : ℝ)⌋₊).sum :
      ℤ) : ℝ) / (A : ℝ)) - (u : ℝ)| = _
  rw [List.length_map, hN, AuxCoding.intSum_map_natCast_take]
  simp only [Int.cast_natCast]

private theorem abs_iSup_sub_iSup_le {ι : Type*} [Nonempty ι]
    (f g : ι → ℝ) (C : ℝ) (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (h : ∀ i, |f i - g i| ≤ C) : |iSup f - iSup g| ≤ C := by
  have hfg : iSup f ≤ iSup g + C := by
    apply ciSup_le
    intro i
    have hi := (abs_le.mp (h i)).2
    have hgi := le_ciSup hg i
    linarith
  have hgf : iSup g ≤ iSup f + C := by
    apply ciSup_le
    intro i
    have hi := (abs_le.mp (h i)).1
    have hfi := le_ciSup hf i
    linarith
  rw [abs_le]
  constructor <;> linarith

private theorem sum_parityDegrees_fst_eq_whiteCount (t : PlaneTree) :
    (parityDegrees t).1.sum = whiteVertexCount t := by
  rw [(parityDegrees_sums t).1]
  have h := congrArg List.length (AuxCoding.fringeRoots_eq_parityDegrees t).2
  simpa only [whiteVertexCount, List.countP_eq_length_filter, List.length_map] using h.symm

/-- Uniform boundedness of the two possible clock-error families on a dual count cell. -/
theorem whiteChildPrefixClockError_le_dualTree_aux {n K : ℕ} (hn : 1 ≤ n)
    (hKn : K < n) (P : NonCrossingPartition n) (hP : blockCount P = n - K) :
    ∀ u : Set.Icc (0 : ℝ) 1,
      |((((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
        ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ) / (K : ℝ) - (u : ℝ)| ≤
        2 + 1 / (K : ℝ) := by
  rcases eq_or_ne K 0 with rfl | hK
  · intro u
    simp only [Nat.cast_zero, div_zero, zero_sub, abs_neg, add_zero]
    rw [abs_of_nonneg u.2.1]
    exact u.2.2.trans (by norm_num)
  · have hK0 : 0 < K := Nat.pos_of_ne_zero hK
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
    intro u
    have hsumNat : ((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
        ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum ≤ K + 1 := by
      calc
        _ ≤ (parityDegrees (blackCornerDualTreeEquiv n P).1).1.sum := natSum_take_le_sum _ _
        _ = whiteVertexCount (blackCornerDualTreeEquiv n P).1 :=
          sum_parityDegrees_fst_eq_whiteCount _
        _ = blockCount (krewerasComplement P) := (blackCornerDualTreeEquiv_counts hn P).2
        _ = K + 1 := by
          have hb := blockCount_krewerasComplement hn P
          change blockCount P + blockCount (krewerasComplement P) = n + 1 at hb
          omega
    have hsum : (((((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
        ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ)) ≤ K + 1 := by
      exact_mod_cast hsumNat
    have hdiv : (((((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
        ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ)) / (K : ℝ) ≤
        1 + 1 / (K : ℝ) := by
      rw [div_le_iff₀ hKR]
      calc
        _ ≤ (K : ℝ) + 1 := hsum
        _ = (1 + 1 / (K : ℝ)) * (K : ℝ) := by field_simp
    have hdiv0 : 0 ≤ (((((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
        ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ)) / (K : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) hKR.le
    rw [abs_le]
    constructor <;> linarith [u.2.1, u.2.2, one_div_nonneg.mpr hKR.le]

end BGW.Laminations.LongCycleFactorization.AuxClock
