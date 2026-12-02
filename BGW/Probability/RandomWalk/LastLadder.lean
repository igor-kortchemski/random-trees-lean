/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.WienerHopf

import all BGW.Probability.RandomWalk.WienerHopf

/-!
# Last weak ladder times

The last weak ladder time has the exact survival-times-ladder-tail law, obtained by reversing
the prefix and shifting the independent suffix at a last maximum.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace BGW.Probability.RandomWalk

/-- At horizon `n`, `j ≤ n` is the last weak record through `n`. -/
def isWeakLadderTime (n j : ℕ) (ω : ℕ → ℤ) : Prop :=
  j ≤ n ∧ (∀ k ≤ j, walkPath ω k ≤ walkPath ω j) ∧
    ∀ k ≤ n, j < k → walkPath ω k < walkPath ω j

open Classical in
/-- The last weak ladder time through `n`, with time zero always available as the first record.
-/
noncomputable def lastWeakLadder (n : ℕ) (ω : ℕ → ℤ) : ℕ :=
  Nat.findGreatest (fun j => isWeakLadderTime n j ω) n

private theorem exists_isWeakLadderTime (n : ℕ) (ω : ℕ → ℤ) :
    ∃ j : ℕ, j ≤ n ∧ isWeakLadderTime n j ω := by
  classical
  obtain ⟨j, hj, hrecord, hafter⟩ := exists_lastMaximum ω n
  exact ⟨j, Nat.le_of_lt_succ (Finset.mem_range.mp hj), Nat.le_of_lt_succ
    (Finset.mem_range.mp hj), hrecord, hafter⟩

/-- The selected time is at most `n` and satisfies the last-record predicate. -/
theorem lastWeakLadder_mem (n : ℕ) (ω : ℕ → ℤ) :
    lastWeakLadder n ω ≤ n ∧ isWeakLadderTime n (lastWeakLadder n ω) ω := by
  classical
  obtain ⟨j, hj, hrecord⟩ := exists_isWeakLadderTime n ω
  refine ⟨Nat.findGreatest_le n, ?_⟩
  change isWeakLadderTime n (Nat.findGreatest (fun j => isWeakLadderTime n j ω) n) ω
  exact Nat.findGreatest_spec (P := fun j => isWeakLadderTime n j ω) hj hrecord

/-- A time is selected by `lastWeakLadder` exactly when it is the last weak record. -/
theorem lastWeakLadder_eq_iff {n j : ℕ} {ω : ℕ → ℤ} :
    lastWeakLadder n ω = j ↔ isWeakLadderTime n j ω := by
  classical
  constructor
  · rintro rfl
    exact (lastWeakLadder_mem n ω).2
  · intro hj
    apply Nat.le_antisymm
    · by_contra hle
      have hlt : j < lastWeakLadder n ω := Nat.lt_of_not_ge hle
      have hselected := (lastWeakLadder_mem n ω).2
      have hbefore := hselected.2.1 j (by omega)
      have hafter := hj.2.2 (lastWeakLadder n ω) hselected.1 hlt
      exact (not_lt_of_ge hbefore) hafter
    · exact Nat.le_findGreatest hj.1 hj

/-- The last-record predicate at fixed `n,j` is measurable on increment paths. -/
theorem measurableSet_isWeakLadderTime (n j : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | isWeakLadderTime n j ω} := by
  by_cases hj : j ≤ n
  · have hle (k : ℕ) : MeasurableSet {ω : ℕ → ℤ | walkPath ω k ≤ walkPath ω j} :=
      measurableSet_le (measurable_walkPath k) (measurable_walkPath j)
    have hlt (k : ℕ) :
        MeasurableSet {ω : ℕ → ℤ | j < k → walkPath ω k < walkPath ω j} := by
      by_cases hjk : j < k
      · simpa [hjk] using measurableSet_lt (measurable_walkPath k) (measurable_walkPath j)
      · simp [hjk]
    have heq : {ω : ℕ → ℤ | isWeakLadderTime n j ω} =
        (⋂ k ∈ Finset.range (j + 1), {ω : ℕ → ℤ | walkPath ω k ≤ walkPath ω j}) ∩
          ⋂ k ∈ Finset.range (n + 1),
            {ω : ℕ → ℤ | j < k → walkPath ω k < walkPath ω j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Nat.lt_succ_iff, isWeakLadderTime, hj, true_and]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun k _ => hle k).inter
      (Finset.measurableSet_biInter _ fun k _ => hlt k)
  · have heq : {ω : ℕ → ℤ | isWeakLadderTime n j ω} = ∅ := by
      ext ω
      simp [isWeakLadderTime, hj]
    rw [heq]
    exact MeasurableSet.empty

/-- The last weak ladder time is measurable on the infinite increment product. -/
theorem measurable_lastWeakLadder (n : ℕ) : Measurable (lastWeakLadder n) := by
  classical
  apply measurable_to_countable'
  intro j
  have heq : lastWeakLadder n ⁻¹' {j} = {ω | isWeakLadderTime n j ω} := by
    ext ω
    exact lastWeakLadder_eq_iff
  rw [heq]
  exact measurableSet_isWeakLadderTime n j

/-- Record status is equivalent to `j ≤ n`, nonnegativity of the reversed prefix, and strict
negativity of the shifted suffix through time `n-j`; all differences use integer positions. -/
private theorem isWeakLadderTime_iff_reversed_nonneg {n j : ℕ} (ω : ℕ → ℤ) :
    isWeakLadderTime n j ω ↔
      j ≤ n ∧ (∀ k ≤ j, 0 ≤ walkPath ω j - walkPath ω (j - k)) ∧
        ∀ i < n - j, walkPath ω (j + i + 1) - walkPath ω j < 0 := by
  constructor
  · rintro ⟨hjn, hbefore, hafter⟩
    refine ⟨hjn, fun k hk => sub_nonneg.mpr ?_, fun i hi => sub_neg.mpr ?_⟩
    · exact hbefore _ (Nat.sub_le _ _)
    · exact hafter _ (by omega) (by omega)
  · rintro ⟨hjn, hbefore, hafter⟩
    refine ⟨hjn, fun k hk => ?_, fun k hkn hjk => ?_⟩
    · have h := hbefore (j - k) (by omega)
      rwa [Nat.sub_sub_self hk, sub_nonneg] at h
    · have h := hafter (k - j - 1) (by omega)
      rw [show j + (k - j - 1) + 1 = k by omega, sub_neg] at h
      exact h

/-- [KortchemskiRichier2020Condensation], Lemma 3.1: the exact last-weak-ladder mass factors into
strict entrance survival at `j` and the first weak-ladder tail at `n-j`. -/
theorem lastWeakLadder_law (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n j : ℕ} (hj : j ≤ n) :
    (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω = j} =
      survivalTail ν (j + 1) * weakLadderTail ν (n - j) := by
  have heq : {ω | lastWeakLadder n ω = j} = lastMaximumEvent n j := by
    ext ω
    change lastWeakLadder n ω = j ↔ _
    rw [lastWeakLadder_eq_iff]
    simp only [isWeakLadderTime, lastMaximumEvent, Set.mem_ofPred_eq, hj, true_and]
  rw [heq]
  exact measure_lastMaximumEvent ν hj

end BGW.Probability.RandomWalk
