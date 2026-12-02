/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.MassPartitionAux

import all BGW.Probability.MassPartitionAux

/-!
# Mass partitions and decreasing rearrangements

This module defines mass partitions in `ℓ¹(ℕ, ℝ)` and ranks nonnegative masses by strict
threshold exceedance counts. Finite tuples use the reverse of canonical ascending sorting.
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal ENat NNReal lp

open Set

/-!
## Mass partitions and decreasing rearrangements

Main interfaces: `MassPartition`, `exceedance`, `rankedMasses`, and `rankedMassPartition`,
with their norm, total-mass, antitonicity, summability, exceedance, and finite-ranking lemmas.
-/

namespace BGW.Probability

/-- A nonnegative decreasing summable sequence of real masses with total mass at most one. -/
abbrev MassPartition : Type :=
  {s : ℓ¹(ℕ, ℝ) // Antitone (fun n => s n) ∧ (∀ n, 0 ≤ s n) ∧ ∑' n, s n ≤ 1}

/-- The subtype norm induced by the ambient `ℓ¹` norm, activated by
`open scoped BGW.Probability`; its topology is unchanged. -/
scoped instance instNormMassPartition : Norm MassPartition where
  norm s := ‖s.1‖

namespace MassPartition

/-- The sum of the entries of a mass partition. -/
def totalMass (s : MassPartition) : ℝ := ∑' n, s.1 n

/-- The missing unit mass, before separating dust from removed mass. -/
def massDeficit (s : MassPartition) : ℝ := 1 - totalMass s

/-- The entries of a mass partition decrease. -/
theorem antitone (s : MassPartition) : Antitone (fun n => s.1 n) := by
  exact s.2.1

/-- Every entry of a mass partition is nonnegative. -/
theorem nonneg (s : MassPartition) (n : ℕ) : 0 ≤ s.1 n := by
  exact s.2.2.1 n

/-- The entries of a mass partition are summable. -/
theorem summable (s : MassPartition) : Summable (fun n => s.1 n) := by
  have h := (lp.memℓp s.1).summable (p := 1) (by norm_num)
  simpa [Real.norm_eq_abs, abs_of_nonneg (s.nonneg _)] using h

/-- The inherited `ℓ¹` norm of a mass partition is its total mass. -/
theorem norm_eq_totalMass (s : MassPartition) : ‖s‖ = totalMass s := by
  change ‖s.1‖ = ∑' n, s.1 n
  rw [lp.norm_eq_tsum_rpow (p := 1) (by norm_num) s.1]
  simp [Real.norm_eq_abs, abs_of_nonneg (s.nonneg _)]

/-- Total mass is nonnegative. -/
theorem totalMass_nonneg (s : MassPartition) : 0 ≤ totalMass s := by
  exact tsum_nonneg s.nonneg

/-- The defining upper bound on total mass. -/
theorem totalMass_le_one (s : MassPartition) : totalMass s ≤ 1 := by
  exact s.2.2.2

/-- The unit-mass deficit is nonnegative. -/
theorem massDeficit_nonneg (s : MassPartition) : 0 ≤ massDeficit s := by
  exact sub_nonneg.2 s.totalMass_le_one

end MassPartition

/-- The number of indices whose mass strictly exceeds `r`. -/
def exceedance {ι : Type*} (m : ι → ℝ≥0) (r : ℝ≥0) : ℕ∞ :=
  {i | r < m i}.encard

/-- The zero-based decreasing rearrangement, defined and antitone for every family of masses.
If any rank's threshold set is nonempty, a threshold above its finitely many exceeders belongs
to every rank's set; if all sets are empty, every rank is zero. Positive-threshold exceedance
preservation, summability, and sum preservation below require `Summable m`. -/
def rankedMasses {ι : Type*} (m : ι → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  sInf {r | exceedance m r < (k : ℕ∞) + 1}

/-- Ranking an arbitrary family gives a decreasing sequence. -/
theorem antitone_rankedMasses {ι : Type*} {m : ι → ℝ≥0} :
    Antitone (rankedMasses m) := by
  exact MassPartitionRank.antitone_rank

/-- At positive thresholds, ranking preserves exceedance counts, including tied masses. -/
theorem exceedance_rankedMasses {ι : Type*} {m : ι → ℝ≥0}
    (hm : Summable m) {r : ℝ≥0} (hr : 0 < r) :
    exceedance (rankedMasses m) r = exceedance m r := by
  exact MassPartitionRank.exc_rank hm hr

/-- Ranking a summable family gives a summable sequence. -/
theorem summable_rankedMasses {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    Summable (rankedMasses m) := by
  exact MassPartitionRank.summable_rank hm

/-- Ranking preserves the total sum of a summable nonnegative family. -/
theorem tsum_rankedMasses {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    ∑' k, rankedMasses m k = ∑' i, m i := by
  exact MassPartitionRank.tsum_rank hm

/-- Real coercion preserves ranked summation. -/
theorem tsum_coe_rankedMasses {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    ∑' k, (rankedMasses m k : ℝ) = ∑' i, (m i : ℝ) := by
  rw [← NNReal.coe_tsum, ← NNReal.coe_tsum,
    tsum_rankedMasses hm]

/-- Real-valued ranked masses inherit antitonicity from an arbitrary family. -/
private theorem antitone_coe_rankedMasses {ι : Type*} {m : ι → ℝ≥0} :
    Antitone (fun k => (rankedMasses m k : ℝ)) := by
  exact fun _ _ h => NNReal.coe_le_coe.2 (antitone_rankedMasses h)

/-- The real-valued ranked masses belong to `ℓ¹`, using `summable_rankedMasses`. -/
theorem memℓp_rankedMasses {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    Memℓp (fun k => (rankedMasses m k : ℝ)) 1 := by
  have hs : Summable (fun k => (rankedMasses m k : ℝ)) :=
    NNReal.summable_coe.2 (summable_rankedMasses hm)
  have hr : Summable (fun k => ‖(rankedMasses m k : ℝ)‖ ^ (1 : ℝ≥0∞).toReal) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)] using hs
  exact memℓp_gen hr

/-- Package a summable ranked family with real total mass at most one. -/
def rankedMassPartition {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    (hsum : ∑' i, (m i : ℝ) ≤ 1) : MassPartition :=
  ⟨⟨fun k => (rankedMasses m k : ℝ), memℓp_rankedMasses hm⟩,
    (fun _ _ h => NNReal.coe_le_coe.2 (antitone_rankedMasses h)),
    fun _ => NNReal.coe_nonneg _,
    (tsum_coe_rankedMasses hm).le.trans hsum⟩

/-- Entries of the ranked package are the real coercions of the ranked masses. -/
@[simp] theorem rankedMassPartition_apply {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    (hsum : ∑' i, (m i : ℝ) ≤ 1) (k : ℕ) :
    (rankedMassPartition m hm hsum).1 k = (rankedMasses m k : ℝ) := by
  rfl

/-- The total mass of the ranked package is the original real total mass. -/
@[simp] theorem MassPartition.totalMass_rankedMassPartition {ι : Type*}
    (m : ι → ℝ≥0) (hm : Summable m) (hsum : ∑' i, (m i : ℝ) ≤ 1) :
    MassPartition.totalMass (rankedMassPartition m hm hsum) = ∑' i, (m i : ℝ) := by
  exact tsum_coe_rankedMasses hm

/-- The zero family ranks to zero at every index. -/
@[simp] theorem rankedMasses_zero {ι : Type*} (k : ℕ) :
    rankedMasses (fun _ : ι => (0 : ℝ≥0)) k = 0 := by
  exact MassPartitionRank.rank_zero _ _ (fun _ => rfl)

/-- Finite ranking applies `Fin.rev` to the canonical ascending tuple-sort positions,
then pads with zero. -/
theorem rankedMasses_fin {n : ℕ} (m : Fin n → ℝ≥0) (k : ℕ) :
    rankedMasses m k =
      if hk : k < n then m (Tuple.sort m (Fin.rev ⟨k, hk⟩)) else 0 := by
  exact MassPartitionRank.rank_fin m k

end BGW.Probability
