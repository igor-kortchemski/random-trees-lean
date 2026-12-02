/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.BergerLocalLimit
public import BGWTest.IndexOneConcentrationNarrow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Narrow checks for Berger's integer local limit

Exact fair-law insertion checks, degenerate residual events, and applications of the local-limit
interface to the maintained concrete index-one witness.
-/

@[expose] public section

namespace BGWTest.IndexOneBergerLocalLimitNarrow

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.RandomWalk
open BGW.StableTrees BGW.StableTrees.Attraction BGW.StableTrees.IndexOne
open BGWTest.IndexOneConcentrationNarrow
open scoped BigOperators ENNReal

private noncomputable def fairLaw : Measure ℤ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1

private instance : IsProbabilityMeasure fairLaw := ⟨by
  norm_num [fairLaw]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

private lemma pi_sum_real_eq_intWalkProb (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (z : ℤ) :
    (Measure.pi fun _ : Fin j => ν).real {ω | ∑ i, ω i = z} = intWalkProb ν j z := by
  rw [intWalkProb, measureReal_def, measureReal_def, ← map_sum_pi_eq_intWalk ν j,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

private lemma fair_atom_zero : fairLaw {0} = ENNReal.ofReal (1 / 2) := by
  norm_num [fairLaw]

private lemma fair_atom_one : fairLaw {1} = ENNReal.ofReal (1 / 2) := by
  norm_num [fairLaw]

private lemma fair_real_one : fairLaw.real {1} = 1 / 2 := by
  rw [measureReal_def, fair_atom_one, ENNReal.toReal_ofReal (by norm_num)]

private lemma fair_residual_mass :
    (Measure.pi fun _ : Fin 1 => fairLaw).real ({0} : Set (Fin 1 → ℤ)) = 1 / 2 := by
  rw [measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
  change (fairLaw {0}).toReal = 1 / 2
  rw [fair_atom_zero, ENNReal.toReal_ofReal (by norm_num)]

private lemma fair_two : intWalkProb fairLaw 2 1 = 1 / 2 := by
  have h1 : intWalk fairLaw 1 = fairLaw := by
    ext s hs
    rw [intWalk, Measure.conv, Measure.map_apply (measurable_of_countable _) hs]
    simp only [intWalk]
    rw [Measure.prod_apply (measurable_of_countable _ hs)]
    have hset : Prod.mk (0 : ℤ) ⁻¹' (fun x : ℤ × ℤ => x.1 + x.2) ⁻¹' s = s := by
      ext z
      simp
    simpa using congrArg fairLaw hset
  change (intWalk fairLaw 2).real {1} = 1 / 2
  rw [intWalk, h1]
  simp [Measure.add_conv, Measure.conv_add, fairLaw, smul_dirac_conv, measureReal_def]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
  where
    smul_dirac_conv (a b : ℝ≥0∞) (x y : ℤ) :
        ((a • Measure.dirac x).conv (b • Measure.dirac y)) =
          (a * b) • Measure.dirac (x + y) := by
      ext s hs
      rw [Measure.conv, Measure.map_apply (measurable_of_countable _) hs]
      rw [Measure.prod_apply (measurable_of_countable _ hs)]
      by_cases h : x + y ∈ s <;> simp [h]

private lemma singleton_upper (ν : Measure ℤ) (z w : ℤ) (hw : w ∈ ({z} : Set ℤ)) :
    ν.real {w} ≤ 1 * ν.real {z} := by
  rw [Set.mem_singleton_iff] at hw
  simp [hw]

private lemma singleton_lower (ν : Measure ℤ) (z w : ℤ) (hw : w ∈ ({z} : Set ℤ)) :
    1 * ν.real {z} ≤ ν.real {w} := by
  rw [Set.mem_singleton_iff] at hw
  simp [hw]

private lemma fair_residual_bad (y : Fin 1 → ℤ)
    (hy : 1 - ∑ j, y j ∈ ({1} : Set ℤ)) : y ∈ ({0} : Set (Fin 1 → ℤ)) := by
  rw [Set.mem_singleton_iff] at hy ⊢
  rw [Fin.sum_univ_one] at hy
  funext i
  fin_cases i
  change y 0 = 0
  omega

private lemma fair_residual_near (y : Fin 1 → ℤ) (hy : y ∈ ({0} : Set (Fin 1 → ℤ))) :
    1 - ∑ j, y j ∈ ({1} : Set ℤ) := by
  rw [Set.mem_singleton_iff] at hy ⊢
  rw [hy]
  simp

private lemma fair_residual_strict (y : Fin 1 → ℤ) (hy : y ∈ ({0} : Set (Fin 1 → ℤ)))
    (j : Fin 1) : y j < 1 - ∑ k, y k := by
  rw [Set.mem_singleton_iff] at hy
  rw [hy]
  simp

private lemma fair_cell_mass :
    (Measure.pi fun _ : Fin 2 => fairLaw).real
      {x | (∑ j, x j) = 1 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} = 1 / 2 := by
  let a : Fin 2 → ℤ := Fin.cases 1 (fun _ => 0)
  let b : Fin 2 → ℤ := Fin.cases 0 (fun _ => 1)
  have hcell : {x : Fin 2 → ℤ | (∑ j, x j) = 1 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} =
      {a} ∪ {b} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.sum_univ_two]
    constructor
    · rintro ⟨hsum, i, hi⟩
      fin_cases i
      · left
        funext j
        fin_cases j
        · exact hi
        · change x 1 = 0
          change x 0 = 1 at hi
          omega
      · right
        funext j
        fin_cases j
        · change x 0 = 0
          change x 1 = 1 at hi
          omega
        · exact hi
    · rintro (rfl | rfl)
      · exact ⟨by decide, 0, rfl⟩
      · exact ⟨by decide, 1, rfl⟩
  have hab : a ≠ b := by
    intro h
    have hzero := congrFun h 0
    change (1 : ℤ) = 0 at hzero
    omega
  rw [hcell, measureReal_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b)]
  simp only [measureReal_def, Measure.pi_singleton, Fin.prod_univ_two]
  change (fairLaw {1} * fairLaw {0}).toReal + (fairLaw {0} * fairLaw {1}).toReal = 1 / 2
  rw [fair_atom_zero, fair_atom_one, ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1 / 2 : ℝ))]

example : 0 < (2 : ℝ) ∧
    (Measure.pi fun _ : Fin (1 + 1) => fairLaw).real
      {x | (∑ j, x j) = 1 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} ≤ 1 ∧ 0 < (1 : ℝ) := by
  have h := measureReal_pi_sum_exists_mem_le fairLaw 1 1 {1} 1 1 zero_le_one
    (singleton_upper fairLaw 1)
  refine ⟨by norm_num, ?_, by norm_num⟩
  simpa only [fair_real_one, Nat.cast_one, one_mul, mul_one, show (1 + 1 : ℝ) * (1 / 2) = 1 by
    norm_num] using h

example : 0 < (1 / 2 : ℝ) ∧
    (Measure.pi fun _ : Fin (1 + 1) => fairLaw).real
      {x | (∑ j, x j) = 1 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} ≤ 1 / 2 ∧
    (Measure.pi fun _ : Fin (1 + 1) => fairLaw).real
      {x | (∑ j, x j) = 1 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} = 1 / 2 := by
  have h := measureReal_pi_sum_exists_mem_residual_le fairLaw 1 {1}
    ({0} : Set (Fin 1 → ℤ)) 1 1 zero_le_one (singleton_upper fairLaw 1) fair_residual_bad
  refine ⟨by norm_num, ?_, fair_cell_mass⟩
  simpa only [fair_real_one, fair_residual_mass, Nat.cast_one, mul_one, one_mul,
    show (1 + 1 : ℝ) * (1 / 2) = 1 by norm_num] using h

example : (1 / 2 : ℝ) =
    (Measure.pi fun _ : Fin 2 => fairLaw).real {x | ∑ i, x i = 1} := by
  have hlower := measureReal_pi_sum_le_of_strict_insertions fairLaw (m := 1)
    (T := 1) (G := ({0} : Set (Fin 1 → ℤ))) (B := {1}) (c := 1) (z := 1)
    fair_residual_near fair_residual_strict (singleton_lower fairLaw 1)
  apply le_antisymm _ (le_of_eq ((pi_sum_real_eq_intWalkProb fairLaw 2 1).trans fair_two))
  simpa only [fair_real_one, fair_residual_mass, Nat.cast_one, one_mul,
    show (1 + 1 : ℝ) * (1 / 2) = 1 by norm_num] using hlower

private lemma dirac_zero_atom : (Measure.dirac (0 : ℤ)).real {0} = 1 := by
  simp [measureReal_def]

private lemma dirac_zero_sum :
    (Measure.pi fun _ : Fin (0 + 1) => Measure.dirac (0 : ℤ)).real
      {x | ∑ j, x j = 0} = 1 := by
  have hset : {x : Fin 1 → ℤ | ∑ j, x j = 0} = {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext j
      fin_cases j
      exact hx
    · rintro rfl
      rfl
  rw [hset, measureReal_def, Measure.pi_singleton, Fin.prod_univ_one]
  simp

private lemma dirac_zero_cell :
    {x : Fin (0 + 1) → ℤ | (∑ j, x j) = 0 ∧ ∃ i, x i ∈ ({0} : Set ℤ)} =
      {x | ∑ j, x j = 0} := by
  ext x
  simp

example :
    (Measure.pi fun _ : Fin (0 + 1) => Measure.dirac (0 : ℤ)).real
      {x | (∑ j, x j) = 0 ∧ ∃ i, x i ∈ ({1} : Set ℤ)} = 0 ∧
    (Measure.pi fun _ : Fin 0 => Measure.dirac (0 : ℤ)).real
      (∅ : Set (Fin 0 → ℤ)) = 0 ∧ (0 : ℝ) ≤ 1 := by
  have hupper := measureReal_pi_sum_exists_mem_residual_le (Measure.dirac (0 : ℤ)) 0 {1}
    (∅ : Set (Fin 0 → ℤ)) 1 0 zero_le_one (by simp [measureReal_def]) (by simp)
  have hlower := measureReal_pi_sum_le_of_strict_insertions (Measure.dirac (0 : ℤ))
    0 (∅ : Set (Fin 0 → ℤ)) {0} 1 0 (by simp) (by simp) (singleton_lower _ 0)
  refine ⟨le_antisymm ?_ measureReal_nonneg, by simp, ?_⟩
  · simpa only [measureReal_empty, mul_zero] using hupper
  · simpa only [measureReal_empty, mul_zero, dirac_zero_sum] using hlower

example :
    (Measure.pi fun _ : Fin (0 + 1) => Measure.dirac (0 : ℤ)).real
      {x | (∑ j, x j) = 0 ∧ ∃ i, x i ∈ ({0} : Set ℤ)} = 1 := by
  have hupper := measureReal_pi_sum_exists_mem_le (Measure.dirac (0 : ℤ)) 0 0 {0} 1 0
    zero_le_one (singleton_upper _ 0)
  have hres := measureReal_pi_sum_exists_mem_residual_le (Measure.dirac (0 : ℤ)) 0 {0}
    (Set.univ : Set (Fin 0 → ℤ)) 1 0 zero_le_one (singleton_upper _ 0) (by simp)
  have hlower := measureReal_pi_sum_le_of_strict_insertions (Measure.dirac (0 : ℤ))
    0 (Set.univ : Set (Fin 0 → ℤ)) {0} 1 0 (by simp) (fun _ _ j => Fin.elim0 j)
    (singleton_lower _ 0)
  simp only [Nat.cast_zero, zero_add, dirac_zero_atom, probReal_univ, mul_one]
    at hupper hres hlower
  rw [dirac_zero_cell, dirac_zero_sum] at hres
  rw [← dirac_zero_cell] at hlower
  exact le_antisymm (hupper.trans hres) hlower

example : (1 / 2 : ℝ) =
    (Measure.pi fun _ : Fin 2 => fairLaw).real {x | ∑ i, x i = 1} := by
  rw [pi_sum_real_eq_intWalkProb, fair_two]

local notation "νw" => stepLaw indexOneWitness
local notation "aw" => tailQuantile νw

private lemma witness_atom_threshold :
    ∃ K : ℕ, ∀ z : ℤ, (K : ℤ) ≤ z → 0 < (νw).real {z} := by
  obtain ⟨_, hpos, _, _, hlocal, _, _⟩ := indexOneWitness_bergerLocalLimit_hypotheses
  have hatom : ∀ᶠ n : ℕ in atTop, 0 < (νw).real {(n : ℤ)} := by
    have hevent := hlocal.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hevent, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    have hden : 0 < indexOneLogScale n / (n : ℝ) ^ 2 :=
      div_pos (hpos _ hnR) (sq_pos_of_pos hnR)
    have hratio : 0 < (νw).real {z : ℤ | z = (n : ℤ)} /
        (indexOneLogScale n / (n : ℝ) ^ 2) := hn
    simpa only [Set.ofPred_eq_eq_singleton] using (div_pos_iff_of_pos_right hden).mp hratio
  obtain ⟨K, hK⟩ := eventually_atTop.mp hatom
  refine ⟨K, fun z hz => ?_⟩
  have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg ((Int.natCast_nonneg K).trans hz)
  have h := hK z.toNat (by omega)
  rwa [hzNat] at h

example : ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ z : ℤ, aw n ≤ (z : ℝ) → (νw).real {z} ≤ C * (νw).real {z} := by
  obtain ⟨hν, hpos, hLmeas, hLsv, hlocal, _, ha⟩ := indexOneWitness_bergerLocalLimit_hypotheses
  obtain ⟨C, hC, hbound⟩ :=
    atom_potter_of_local νw hpos hLmeas hLsv hlocal (hν.tendsto_scale_atTop ha) one_pos
  have hdiag : ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, aw n ≤ (z : ℝ) →
      (νw).real {z} ≤ C * (νw).real {z} := by
    filter_upwards [hbound] with n hn z hz
    exact hn z z hz (by rw [one_mul])
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdiag
  obtain ⟨K, hK⟩ := witness_atom_threshold
  let z : ℤ := max ⌈aw N⌉ (K : ℤ)
  have hceil : ⌈aw N⌉ ≤ z := le_max_left _ _
  have hz : aw N ≤ (z : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hceil)
  have hzpos := hK z (le_max_right _ _)
  have hmul : 1 * (νw).real {z} ≤ C * (νw).real {z} := by
    rw [one_mul]
    exact hN N le_rfl z hz
  exact ⟨C, hC, le_of_mul_le_mul_right hmul hzpos, hdiag⟩

private lemma witness_compact_ratio (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, aw n ≤ (z : ℝ) →
      (νw).real {z} / (νw).real {z} = 1 ∧ 1 < 1 + η := by
  obtain ⟨hν, hpos, hLmeas, hLsv, hlocal, _, ha⟩ := indexOneWitness_bergerLocalLimit_hypotheses
  obtain ⟨K, hK⟩ := witness_atom_threshold
  have hbase := hν.tendsto_scale_atTop ha
  filter_upwards [atom_ratio_compact_of_local νw hpos hLmeas hLsv hlocal
    (r := 1) (s := 1) one_pos hbase η hη, hbase.eventually_ge_atTop (K : ℝ),
    hbase.eventually_gt_atTop 0] with n hn hb hposbase z hz
  have hz0 : (z : ℝ) ≠ 0 := (hposbase.trans_le hz).ne'
  have hzK : (K : ℤ) ≤ z := by exact_mod_cast hb.trans hz
  have hratio : (νw).real {z} / (νw).real {z} = 1 := div_self (hK z hzK).ne'
  refine ⟨hratio, ?_⟩
  simpa only [hratio, one_pow, inv_one] using hn z z hz (by rw [div_self hz0]; simp)

example : ∀ᶠ n : ℕ in atTop, ∀ z : ℤ, aw n ≤ (z : ℝ) →
    (νw).real {z} / (νw).real {z} < 2 := by
  filter_upwards [witness_compact_ratio 1 one_pos] with n hn z hz
  obtain ⟨hratio, hlt⟩ := hn z hz
  simpa only [hratio, one_add_one_eq_two] using hlt

example (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, ∃ N n : ℕ, 0 < K ∧ N ≤ n ∧ 0 ≤ aw n ∧
      let event : Set (Fin 0 → ℤ) :=
        {y | K * aw n < |(∑ i, (y i : ℝ)) - (0 : ℝ) * truncMean νw (aw n)|}
      (Measure.pi fun _ : Fin 0 => νw).real event ≤ κ ∧ event = ∅ := by
  obtain ⟨hν, _, _, _, _, _, ha⟩ := indexOneWitness_bergerLocalLimit_hypotheses
  obtain ⟨K, hK, N, hN⟩ := measureReal_pi_deviation_tight hν ha κ hκ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hν.tendsto_scale_atTop ha).eventually_ge_atTop 0)
  let n := max N N₀
  have hn0 := hN₀ n (le_max_right _ _)
  refine ⟨K, N, n, hK, le_max_left _ _, hn0, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using hN n (le_max_left _ _) 0 (Nat.zero_le n)
  · ext y
    simp [not_lt_of_ge (mul_nonneg hK.le hn0)]

example (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, ∃ N n : ℕ, 0 < K ∧ N ≤ n ∧
      let event : Set (Fin 0 → ℤ) := {y | ∃ i, K * aw n < (y i : ℝ)}
      (Measure.pi fun _ : Fin 0 => νw).real event ≤ κ ∧ event = ∅ := by
  obtain ⟨hν, _, _, _, _, _, ha⟩ := indexOneWitness_bergerLocalLimit_hypotheses
  obtain ⟨K, hK, N, hN⟩ := measureReal_pi_max_tight hν ha κ hκ
  obtain ⟨N₀, _⟩ := eventually_atTop.mp
    ((hν.tendsto_scale_atTop ha).eventually_ge_atTop 0)
  let n := max N N₀
  refine ⟨K, N, n, hK, le_max_left _ _, hN n (le_max_left _ _) 0 (Nat.zero_le n), ?_⟩
  ext y
  simp

example : ∃ N : ℕ, ∃ R : ℝ, ∃ z : ℤ,
    R * aw N ≤ (z : ℝ) ∧ 0 < (νw).real {z} ∧ 0 < (N : ℝ) * (νw).real {z} ∧
      |(Measure.pi fun _ : Fin N => νw).real
        {x | ∑ i, x i = z + ⌊truncCentering νw aw N⌋} /
        ((N : ℝ) * (νw).real {z}) - 1| ≤ 1 / 2 := by
  obtain ⟨hν, hpos, hLmeas, hLsv, hlocal, hminus, ha⟩ :=
    indexOneWitness_bergerLocalLimit_hypotheses
  obtain ⟨N, R, hbound⟩ := hν.pi_sum_local_limit hpos hLmeas hLsv hlocal hminus ha
    (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := witness_atom_threshold
  let N' := max N 1
  have hNpos : 0 < N' := Nat.zero_lt_one.trans_le (le_max_right _ _)
  let z : ℤ := max ⌈R * aw N'⌉ (K : ℤ)
  have hceil : ⌈R * aw N'⌉ ≤ z := le_max_left _ _
  have hrange : R * aw N' ≤ (z : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hceil)
  have hzpos := hK z (le_max_right _ _)
  have hden : 0 < (N' : ℝ) * (νw).real {z} := mul_pos (Nat.cast_pos.mpr hNpos) hzpos
  exact ⟨N', R, z, hrange, hzpos, hden, hbound N' (le_max_left _ _) z hrange⟩

end BGWTest.IndexOneBergerLocalLimitNarrow

#print axioms BGW.StableTrees.IndexOne.measureReal_pi_sum_exists_mem_le
#print axioms BGW.StableTrees.IndexOne.measureReal_pi_sum_exists_mem_residual_le
#print axioms BGW.StableTrees.IndexOne.measureReal_pi_sum_le_of_strict_insertions
#print axioms BGW.StableTrees.IndexOne.measureReal_pi_deviation_tight
#print axioms BGW.StableTrees.IndexOne.measureReal_pi_max_tight
#print axioms BGW.StableTrees.IndexOne.atom_ratio_compact_of_local
#print axioms BGW.StableTrees.IndexOne.atom_potter_of_local
#print axioms BGW.StableTrees.IndexOne.IsIndexOneStepLaw.pi_sum_local_limit
#print axioms BGWTest.IndexOneConcentrationNarrow.indexOneWitness_bergerLocalLimit_hypotheses
