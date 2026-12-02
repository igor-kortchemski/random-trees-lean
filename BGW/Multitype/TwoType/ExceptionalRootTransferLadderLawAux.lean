/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderReturnAux
import BGW.StableTrees.DiscreteForestPaths
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi

/-!
# Weak ascending ladder-height law for signed walks

A centered downward-skip-free walk is the Łukasiewicz walk of the law of its steps plus one.
Transporting to the canonical offspring sequence gives recurrence and the first ladder atom law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
open BGW.StableTrees BGW.StableTrees.DiscreteForest

namespace BGW.Multitype.TwoType

private theorem firstLadderHeight_recode {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω)
    (hall : ∀ j, -1 ≤ X j ω) :
    let s := fun j => (X j ω + 1).toNat
    (fun j => weakRecordPartialSum X j ω) = walk s := by
  intro s
  funext j
  unfold weakRecordPartialSum BGW.Probability.RandomWalk.walkPath walk
  apply Finset.sum_congr rfl
  intro i _
  change X i ω = ((X i ω + 1).toNat : ℤ) - 1
  rw [Int.toNat_of_nonneg (by have := hall i; omega)]
  omega

private theorem critical_of_stepMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℤ) (hY : Measurable Y)
    (hskip : ∀ᵐ ω ∂μ, -1 ≤ Y ω) (hint : Integrable (fun ω => (Y ω : ℝ)) μ)
    (hmean : ∫ ω, (Y ω : ℝ) ∂μ = 0) (p : PMF ℕ)
    (hp : μ.map (fun ω => (Y ω + 1).toNat) = p.toMeasure) : IsCritical p := by
  let T : Ω → ℕ := fun ω => (Y ω + 1).toNat
  have hT : Measurable T := (measurable_of_countable fun z : ℤ => (z + 1).toNat).comp hY
  have hTae : (fun ω => (T ω : ℝ)) =ᵐ[μ] fun ω => (Y ω : ℝ) + 1 := by
    filter_upwards [hskip] with ω hω
    have h := Int.toNat_of_nonneg (show 0 ≤ Y ω + 1 by omega)
    exact_mod_cast h
  have hintT : Integrable (fun ω => (T ω : ℝ)) μ :=
    (hint.add (integrable_const 1)).congr hTae.symm
  have hi : ∫ ω, (T ω : ℝ) ∂μ = 1 := by
    rw [integral_congr_ae hTae, integral_add hint (integrable_const 1), hmean]
    simp
  unfold IsCritical
  calc
    _ = ∫⁻ j : ℕ, (j : ℝ≥0∞) ∂p.toMeasure := by
      rw [lintegral_countable']
      simp only [PMF.toMeasure_apply_singleton p _ (measurableSet_singleton _)]
    _ = ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ := by
      rw [← hp, lintegral_map (measurable_of_countable _) hT]
    _ = ENNReal.ofReal (∫ ω, (T ω : ℝ) ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hintT (Eventually.of_forall fun _ => by positivity)]
      simp
    _ = 1 := by rw [hi, ENNReal.ofReal_one]

/-- Weak ascending ladder height for a centered downward-skip-free walk. The first weak
ladder time is finite almost surely and the mass at `k ≥ 0` is the closed step tail at `k`. -/
private theorem firstLadderHeight_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℤ)
    (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hskip : ∀ᵐ ω ∂μ, -1 ≤ X 0 ω)
    (hint : Integrable (fun ω => (X 0 ω : ℝ)) μ)
    (hmean : ∫ ω, (X 0 ω : ℝ) ∂μ = 0) :
    (∀ᵐ ω ∂μ, 0 < firstLadderTime (fun k => weakRecordPartialSum X k ω)) ∧
    ∀ k : ℕ, μ {ω | firstLadderHeight X ω = k} = μ {ω | (k : ℤ) ≤ X 0 ω} := by
  let Z : ℕ → Ω → ℕ := fun j ω => (X j ω + 1).toNat
  let S : Ω → ℕ → ℕ := fun ω j => Z j ω
  have hZ : ∀ j, Measurable (Z j) :=
    fun j => (measurable_of_countable fun z : ℤ => (z + 1).toNat).comp (hmeas j)
  have hS : Measurable S := Measurable.of_eval hZ
  have hZI : ∀ j, IdentDistrib (Z j) (Z 0) μ μ :=
    fun j => (hident j).comp (measurable_of_countable fun z : ℤ => (z + 1).toNat)
  have hsall : ∀ᵐ ω ∂μ, ∀ j, -1 ≤ X j ω := by
    rw [ae_all_iff]
    intro j
    have hskipSet : MeasurableSet {x : ℤ | -1 ≤ x} := (Set.to_countable _).measurableSet
    have hs0 := (ae_map_iff (hmeas 0).aemeasurable hskipSet).mpr hskip
    rw [← (hident j).map_eq] at hs0
    exact (ae_map_iff (hmeas j).aemeasurable hskipSet).mp hs0
  let ν := μ.map (Z 0)
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (hZ 0).aemeasurable).mpr inferInstance
  let p : PMF ℕ := ⟨fun j => ν {j}, ENNReal.summable.hasSum_iff.mpr (by
    simpa using (Measure.tsum_indicator_apply_singleton ν Set.univ MeasurableSet.univ))⟩
  have hp : ν = p.toMeasure := by
    apply Measure.ext_of_singleton
    intro j
    rw [PMF.toMeasure_apply_singleton p j (measurableSet_singleton _)]
    rfl
  have hc := critical_of_stepMean μ (X 0) (hmeas 0) hskip hint hmean p hp
  have hmap : μ.map S = (offspringSeqLaw p).toMeasure := by
    have hi : iIndepFun Z μ := hindep.comp
      (fun _ z => (z + 1).toNat) (fun _ => measurable_of_countable _)
    rw [hi.map_fun_eq_infinitePi_map hZ]
    change Measure.infinitePi (fun j => μ.map (Z j)) =
      Measure.infinitePi (fun _ : ℕ => p.toMeasure)
    simp only [fun j => (hZI j).map_eq, ← hp, ν]
  have hpath : ∀ᵐ ω ∂μ, (fun j => weakRecordPartialSum X j ω) = walk (S ω) :=
    hsall.mono fun ω hω => firstLadderHeight_recode X ω hω
  have htail (k : ℕ) : p.toMeasure (Set.Ici (k + 1)) = μ {ω | (k : ℤ) ≤ X 0 ω} := by
    rw [← hp]
    change (μ.map (Z 0)) (Set.Ici (k + 1)) = _
    rw [Measure.map_apply (hZ 0) (measurableSet_Ici (a := k + 1))]
    apply measure_congr
    filter_upwards [hskip] with ω hw
    apply propext
    change k + 1 ≤ (X 0 ω + 1).toNat ↔ (k : ℤ) ≤ X 0 ω
    omega
  by_cases hne : p 1 = 1
  · have hones (j : ℕ) : ∀ᵐ ω ∂μ, Z j ω = 1 := by
      apply (mem_ae_iff_prob_eq_one ((hZ j) (measurableSet_singleton 1))).mpr
      rw [← Measure.map_apply (hZ j) (measurableSet_singleton _),
        (hZI j).map_eq, show μ.map (Z 0) = p.toMeasure from hp,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hne]
    have hzero : ∀ᵐ ω ∂μ, ∀ j, X j ω = 0 := by
      filter_upwards [hsall, ae_all_iff.mpr hones] with ω hω hz
      intro j
      have h := hz j
      change (X j ω + 1).toNat = 1 at h
      omega
    have hwalk : ∀ᵐ ω ∂μ, (fun j => weakRecordPartialSum X j ω) = fun _ => 0 := by
      filter_upwards [hzero] with ω hω
      funext j
      simp [weakRecordPartialSum, BGW.Probability.RandomWalk.walkPath, hω]
    have ht : firstLadderTime (fun _ => 0) = 1 := by
      rw [firstLadderTime_eq_sInf (x := fun _ => 0) rfl]
      have h₁ : 1 ∈ {k : ℕ | 0 < k ∧ (0 : ℤ) ≤ 0} := ⟨by decide, le_rfl⟩
      exact le_antisymm (Nat.sInf_le h₁) (Nat.sInf_mem ⟨1, h₁⟩).1
    refine ⟨hwalk.mono fun ω hω => by rw [hω, ht]; decide, fun k => ?_⟩
    apply measure_congr
    filter_upwards [hzero, hwalk] with ω hω hw
    apply propext
    unfold firstLadderHeight
    change (fun j => weakRecordPartialSum X j ω)
      (firstLadderTime (fun k => weakRecordPartialSum X k ω)) = (k : ℤ) ↔ _
    rw [hw]
    change (0 : ℤ) = k ↔ (k : ℤ) ≤ X 0 ω
    rw [hω]
    omega
  · obtain ⟨hpos, hlaw⟩ := firstWeakReturn_law p hc hne
    refine ⟨?_, fun k => ?_⟩
    · rw [← hmap] at hpos
      filter_upwards [hpath, ae_of_ae_map hS.aemeasurable hpos] with ω hw hf
      rwa [hw]
    · have he : {ω | firstLadderHeight X ω = k} =ᵐ[μ]
          S ⁻¹' {s | walk s (firstLadderTime (walk s)) = (k : ℤ)} := by
        filter_upwards [hpath] with ω hw
        apply propext
        change (fun j => weakRecordPartialSum X j ω)
          (firstLadderTime (fun j => weakRecordPartialSum X j ω)) = (k : ℤ) ↔ _
        rw [hw]
        rfl
      have hm (n : ℕ) : MeasurableSet {s : ℕ → ℕ | firstLadderTime (walk s) = n} :=
        measurableSet_firstWeakReturnTime n
      have hmeas : MeasurableSet {s : ℕ → ℕ | walk s (firstLadderTime (walk s)) = (k : ℤ)} := by
        rw [show {s : ℕ → ℕ | walk s (firstLadderTime (walk s)) = (k : ℤ)} =
            ⋃ n : ℕ, {s | firstLadderTime (walk s) = n} ∩ {s | walk s n = (k : ℤ)} from by
          ext s
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ => hn ▸ h⟩]
        exact MeasurableSet.iUnion fun n =>
          (hm n).inter (measurableSet_eq_fun (measurable_walk n) measurable_const)
      rw [measure_congr he, ← Measure.map_apply hS hmeas, hmap, hlaw, htail]

end BGW.Multitype.TwoType
