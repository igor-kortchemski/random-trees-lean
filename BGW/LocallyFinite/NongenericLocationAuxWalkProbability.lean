/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.LocallyFinite.NongenericLocationAuxWalkMean
import all BGW.LocallyFinite.NongenericLocationAuxWalkBase

/-!
# Cyclic probabilities for the non-generic location theorem

Finite reversed-negative walk events are identified with forest codes. Kemperman's identity then
computes their probabilities in terms of the negative part of the terminal sum.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.RealWalk
open BGW.Probability.WordStatistics

noncomputable section

private def reverseNegative {n : ℕ} (ω : Fin n → ℕ) : Prop :=
  ∀ k < n, (((List.ofFn ω).reverse.map fun d : ℕ => (d : ℤ) - 1).take (k + 1)).sum < 0

private theorem reverseNegative_iff_isForestCode {n ℓ : ℕ} (ω : Fin n → ℕ)
    (hsum : (stepWord ω).sum = -(ℓ : ℤ)) :
    reverseNegative ω ↔ IsForestCode ℓ (stepWord ω) := by
  have hlen : (stepWord ω).length = n := by simp [stepWord]
  have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    omega
  have hrev (k : ℕ) :
      (((List.ofFn ω).reverse.map fun d : ℕ => (d : ℤ) - 1).take k).sum =
        (stepWord ω).sum - ((stepWord ω).take (n - k)).sum := by
    rw [step_take_reverse]
    simp only [List.length_ofFn, stepWord, List.map_ofFn, Function.comp_def]
  constructor
  · intro hneg
    refine ⟨hge, hsum, ?_⟩
    intro i hi
    have hik : n - (n - i) = i := by omega
    have hk : n - i - 1 < n := by omega
    have h := hneg (n - i - 1) hk
    have hki : n - i - 1 + 1 = n - i := by omega
    rw [hki, hrev, hik, hsum] at h
    exact show -(ℓ : ℤ) < ((stepWord ω).take i).sum by omega
  · rintro ⟨-, -, hpre⟩ k hk
    have hki : k + 1 ≤ n := by omega
    have hi : n - (k + 1) < n := by omega
    have h := hpre (n - (k + 1)) (by simpa only [hlen] using hi)
    rw [hrev, hsum]
    omega

private theorem forestCode_pi (μ : Measure ℕ) [IsProbabilityMeasure μ] {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (Measure.pi fun _ : Fin n => μ) {ω | IsForestCode ℓ (stepWord ω)} =
      forestWeight (fun d => μ {d}) ℓ n := by
  rw [pi_eq_tsum_indicator]
  rw [forestWeight_eq_tsum_codes _ hℓ]
  have hrange : Function.support
      (Set.indicator {x : List ℤ | IsForestCode ℓ x ∧ x.length = n} (walkWeight
        (fun d => μ {d}))) ⊆ Set.range (stepWord (n := n)) := by
    intro x hx
    by_contra hr
    apply hx
    have hx' : x ∉ {x : List ℤ | IsForestCode ℓ x ∧ x.length = n} := by
      intro h
      apply hr
      exact exists_stepWord_eq_of_entries h.2 h.1.1
    exact Set.indicator_of_notMem hx' _
  rw [← stepWord_injective.tsum_eq hrange]
  apply tsum_congr
  intro ω
  by_cases hω : IsForestCode ℓ (stepWord ω)
  · have hlen : (stepWord ω).length = n := by simp [stepWord]
    calc
      Set.indicator {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)}
          (fun ω => ∏ i, μ {ω i}) ω = ∏ i, μ {ω i} :=
        Set.indicator_of_mem (s := {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)})
          (a := ω) hω _
      _ = walkWeight (fun d => μ {d}) (stepWord ω) :=
        (walkWeight_stepWord (fun d => μ {d}) ω).symm
      _ = Set.indicator {x : List ℤ | IsForestCode ℓ x ∧ x.length = n}
          (walkWeight (fun d => μ {d})) (stepWord ω) :=
        (Set.indicator_of_mem (s := {x : List ℤ | IsForestCode ℓ x ∧ x.length = n})
          (a := stepWord ω) ⟨hω, hlen⟩ _).symm
  · have hnot : stepWord ω ∉ {x : List ℤ | IsForestCode ℓ x ∧ x.length = n} :=
      fun h => hω h.1
    rw [Set.indicator_of_notMem (s := {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)})
      (a := ω) hω, Set.indicator_of_notMem (s := {x : List ℤ | IsForestCode ℓ x ∧
        x.length = n}) (a := stepWord ω) hnot]

private theorem reverseNegative_sum_neg {n : ℕ} (ω : Fin n → ℕ) (hn : n ≠ 0)
    (hneg : reverseNegative ω) : (stepWord ω).sum < 0 := by
  have h := hneg (n - 1) (by omega)
  have hlen : (List.ofFn ω).length = n := List.length_ofFn
  have htake : n - 1 + 1 = n := by omega
  rw [htake] at h
  rw [List.take_of_length_le (by
    simp only [List.length_map, List.length_reverse, hlen]
    exact le_rfl)] at h
  simpa only [List.map_reverse, List.reverse_reverse, stepWord, List.map_ofFn,
    Function.comp_def, List.sum_reverse] using h

private theorem reverseNegative_eq_biUnion {n : ℕ} (hn : n ≠ 0) :
    {ω : Fin n → ℕ | reverseNegative ω} =
      ⋃ ℓ ∈ Finset.Icc 1 n, {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)} := by
  ext ω
  constructor
  · intro hneg
    let S : ℤ := (stepWord ω).sum
    let ℓ : ℕ := (-S).toNat
    have hSneg : S < 0 := reverseNegative_sum_neg ω hn hneg
    have hS : S = -(ℓ : ℤ) := by dsimp [ℓ]; omega
    have hmem : ω ∈ countForestBridges ℓ n := by
      apply (stepWord_mem_forestBridgeWords_iff ω).mp
      refine ⟨by simp [stepWord], ?_, ?_⟩
      · intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        omega
      · exact hS
    have hℓn : ℓ ≤ n := by
      change (∑ i, ω i) + ℓ = n at hmem
      omega
    have hℓ1 : 1 ≤ ℓ := by omega
    apply Set.mem_iUnion.mpr
    refine ⟨ℓ, Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_Icc.mpr ⟨hℓ1, hℓn⟩
    · exact (reverseNegative_iff_isForestCode ω hS).mp hneg
  · intro hmem
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
    obtain ⟨ℓ, hℓ, hcode⟩ := hmem
    exact (reverseNegative_iff_isForestCode ω hcode.2.1).mpr hcode

private theorem forestCode_pi_real (μ : Measure ℕ) [IsProbabilityMeasure μ] {ℓ n : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (n : ℝ) * (Measure.pi fun _ : Fin n => μ).real {ω | IsForestCode ℓ (stepWord ω)} =
      (ℓ : ℝ) * (Measure.pi fun _ : Fin n => μ).real (countForestBridges ℓ n) := by
  have h := congrArg ENNReal.toReal (natCast_mul_forestWeight_eq_pi μ hℓ n)
  unfold Measure.real
  rw [forestCode_pi μ hℓ]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h

private theorem negativePart_eq_sum_indicator {n : ℕ} (ω : Fin n → ℕ) :
    max (-((stepWord ω).sum : ℝ)) 0 =
      ∑ ℓ ∈ Finset.Icc 1 n, Set.indicator (countForestBridges ℓ n)
        (fun _ => (ℓ : ℝ)) ω := by
  let S : ℤ := (stepWord ω).sum
  by_cases hSneg : S < 0
  · let ℓ : ℕ := (-S).toNat
    have hS : S = -(ℓ : ℤ) := by dsimp [ℓ]; omega
    have hmem : ω ∈ countForestBridges ℓ n := by
      apply (stepWord_mem_forestBridgeWords_iff ω).mp
      refine ⟨by simp [stepWord], ?_, hS⟩
      intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓn : ℓ ≤ n := by
      change (∑ i, ω i) + ℓ = n at hmem
      omega
    rw [Finset.sum_eq_single ℓ]
    · change max (-(S : ℝ)) 0 = Set.indicator (countForestBridges ℓ n)
        (fun _ => (ℓ : ℝ)) ω
      rw [Set.indicator_of_mem hmem, hS]
      simp
    · intro b hb hbℓ
      have hnot : ω ∉ countForestBridges b n := by
        intro hbmem
        have hbword := (stepWord_mem_forestBridgeWords_iff ω).mpr hbmem
        have hbS : S = -(b : ℤ) := hbword.2.2
        apply hbℓ
        have : (ℓ : ℤ) = b := by omega
        exact_mod_cast this.symm
      exact Set.indicator_of_notMem hnot _
    · intro hℓ
      exact (hℓ (Finset.mem_Icc.mpr ⟨hℓ1, hℓn⟩)).elim
  · have hnot (ℓ : ℕ) (hℓ : ℓ ∈ Finset.Icc 1 n) : ω ∉ countForestBridges ℓ n := by
      intro hmem
      have hword := (stepWord_mem_forestBridgeWords_iff ω).mpr hmem
      have hℓpos : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
      have hS : S = -(ℓ : ℤ) := hword.2.2
      omega
    rw [Finset.sum_eq_zero (fun ℓ hℓ => Set.indicator_of_notMem (hnot ℓ hℓ) _)]
    rw [max_eq_right]
    exact neg_nonpos.mpr (by exact_mod_cast le_of_not_gt hSneg)

private theorem mul_reverseNegative_probability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) * (Measure.pi fun _ : Fin n => μ).real {ω | reverseNegative ω} =
      ∫ ω, max (-((stepWord ω).sum : ℝ)) 0 ∂(Measure.pi fun _ : Fin n => μ) := by
  let P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n => μ
  let s : Finset ℕ := Finset.Icc 1 n
  have hdisj : (↑s : Set ℕ).PairwiseDisjoint
      (fun ℓ => {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)}) := by
    intro a ha b hb hab
    simp only [Function.onFun, Set.disjoint_left, Set.mem_ofPred_eq]
    intro ω haω hbω
    apply hab
    have ha := haω.2.1
    have hb := hbω.2.1
    have : (a : ℤ) = b := by omega
    exact_mod_cast this
  have hleft : (n : ℝ) * P.real {ω | reverseNegative ω} =
      ∑ ℓ ∈ s, (ℓ : ℝ) * P.real (countForestBridges ℓ n) := by
    rw [show {ω | reverseNegative ω} = ⋃ ℓ ∈ s,
      {ω : Fin n → ℕ | IsForestCode ℓ (stepWord ω)} from reverseNegative_eq_biUnion hn]
    rw [measureReal_biUnion_finset hdisj (fun ℓ hℓ => (Set.to_countable _).measurableSet)
      (fun ℓ hℓ => measure_ne_top _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    exact forestCode_pi_real μ (Finset.mem_Icc.mp hℓ).1
  rw [hleft]
  have hpoint (ω : Fin n → ℕ) : max (-((stepWord ω).sum : ℝ)) 0 =
      ∑ ℓ ∈ s, Set.indicator (countForestBridges ℓ n) (fun _ => (ℓ : ℝ)) ω :=
    negativePart_eq_sum_indicator ω
  change _ = ∫ ω, max (-((stepWord ω).sum : ℝ)) 0 ∂P
  rw [integral_congr_ae (ae_of_all _ hpoint)]
  rw [integral_finsetSum _ (fun (ℓ : ℕ) hℓ =>
    (integrable_const (ℓ : ℝ)).indicator
      (Set.to_countable (countForestBridges ℓ n)).measurableSet)]
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  rw [integral_indicator_const _ (Set.to_countable (countForestBridges ℓ n)).measurableSet,
    smul_eq_mul, mul_comm]


private def reverseNegativeInt {n : ℕ} (z : Fin n → ℤ) : Prop :=
  ∀ k < n, (((List.ofFn z).reverse.take (k + 1)).sum < 0)

private theorem map_count_increments (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (fun ω i => (ω i : ℤ) - 1) =
      Measure.pi fun _ : Fin n => incrementLaw μ := by
  rw [incrementLaw]
  apply Measure.pi_map_pi (f := fun _ : Fin n => fun k : ℕ => (k : ℤ) - 1)
  exact fun i => (measurable_of_countable _).aemeasurable

private theorem map_count_realIncrements (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (fun ω i => (ω i : ℝ) - 1) =
      Measure.pi fun _ : Fin n => (incrementLaw μ).map (fun z : ℤ => (z : ℝ)) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hcomp : (fun (ω : Fin n → ℕ) (i : Fin n) => (ω i : ℝ) - 1) =
      (fun (z : Fin n → ℤ) (i : Fin n) => (z i : ℝ)) ∘
        (fun (ω : Fin n → ℕ) i => (ω i : ℤ) - 1) := by
    funext ω i
    simp only [Function.comp_apply, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [hcomp, ← Measure.map_map (by fun_prop) (measurable_of_countable _),
    map_count_increments]
  apply Measure.pi_map_pi (f := fun _ : Fin n => fun z : ℤ => (z : ℝ))
  exact fun i => (measurable_of_countable _).aemeasurable


private theorem reverseNegativeInt_count {n : ℕ} (ω : Fin n → ℕ) :
    reverseNegativeInt (fun i => (ω i : ℤ) - 1) ↔ reverseNegative ω := by
  simp only [reverseNegativeInt, reverseNegative, List.map_reverse, List.map_ofFn,
    Function.comp_def]

private theorem reverseNegativeInt_probability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) :
    (Measure.pi fun _ : Fin n => incrementLaw μ).real {z | reverseNegativeInt z} =
      (Measure.pi fun _ : Fin n => μ).real {ω | reverseNegative ω} := by
  rw [← map_count_increments μ n]
  rw [map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  congr 1
  ext ω
  exact reverseNegativeInt_count ω

private theorem reverseNegativeInt_eq_mean (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) :
    (Measure.pi fun _ : Fin n => incrementLaw μ).real {z | reverseNegativeInt z} =
      ∫ ω : ℕ → ℝ, max (-(partialSum ω n / (n : ℝ))) 0
        ∂(iidLaw ⟨(incrementLaw μ).map (fun z : ℤ => (z : ℝ)), by
          let _ : IsProbabilityMeasure (incrementLaw μ) := by
            unfold incrementLaw
            infer_instance
          infer_instance⟩ : Measure (ℕ → ℝ)) := by
  let ν : ProbabilityMeasure ℝ :=
    ⟨(incrementLaw μ).map (fun z : ℤ => (z : ℝ)), by
      let _ : IsProbabilityMeasure (incrementLaw μ) := by
        unfold incrementLaw
        infer_instance
      infer_instance⟩
  let P : Measure (Fin n → ℕ) := Measure.pi fun _ : Fin n => μ
  let R : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (ν : Measure ℝ)
  have hμ : n * (Measure.pi fun _ : Fin n => μ).real {ω | reverseNegative ω} =
      ∫ ω, max (-((stepWord ω).sum : ℝ)) 0 ∂P := mul_reverseNegative_probability μ hn
  have hcount : (Measure.pi fun _ : Fin n => μ).real {ω | reverseNegative ω} =
      ∫ ω : Fin n → ℕ, max (-((stepWord ω).sum : ℝ) / (n : ℝ)) 0 ∂P := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      _ = (∫ ω, max (-((stepWord ω).sum : ℝ)) 0 ∂P) / (n : ℝ) :=
        (eq_div_iff hnR.ne').mpr (by rwa [mul_comm])
      _ = _ := by
        rw [← integral_div]
        apply integral_congr_ae
        filter_upwards [] with ω
        by_cases hx : 0 ≤ -((stepWord ω).sum : ℝ)
        · rw [max_eq_left hx, max_eq_left (div_nonneg hx hnR.le)]
        · have hx' : -((stepWord ω).sum : ℝ) ≤ 0 := le_of_not_ge hx
          rw [max_eq_right hx', max_eq_right
            (div_nonpos_of_nonpos_of_nonneg hx' hnR.le), zero_div]
  have hF : Measurable (fun ω : Fin n → ℕ => fun i => (ω i : ℝ) - 1) := by fun_prop
  have hfinite : (∫ ω : Fin n → ℕ, max (-((stepWord ω).sum : ℝ) / (n : ℝ)) 0 ∂P) =
      ∫ y : Fin n → ℝ, max (-((∑ i, y i) / (n : ℝ))) 0 ∂R := by
    have hmap := integral_map (μ := P) (φ := fun ω : Fin n → ℕ => fun i => (ω i : ℝ) - 1)
      (f := fun y : Fin n → ℝ => max (-((∑ i, y i) / (n : ℝ))) 0)
      hF.aemeasurable (by fun_prop)
    have hlaw : P.map (fun ω : Fin n → ℕ => fun i => (ω i : ℝ) - 1) = R := by
      exact map_count_realIncrements μ n
    rw [hlaw] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [stepWord, List.sum_ofFn, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
      Int.cast_one, neg_div]
  have hprefix : (∫ y : Fin n → ℝ, max (-((∑ i, y i) / (n : ℝ))) 0 ∂R) =
      ∫ ω : ℕ → ℝ, max (-(partialSum ω n / (n : ℝ))) 0 ∂(iidLaw ν) := by
    have hmap := integral_map (μ := (iidLaw ν : Measure (ℕ → ℝ)))
      (φ := prefixVec n) (f := fun y : Fin n → ℝ => max (-((∑ i, y i) / (n : ℝ))) 0)
      (measurable_prefixVec n).aemeasurable (by fun_prop)
    rw [iidLaw_map_prefix] at hmap
    rw [hmap]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [partialSum, prefixVec, Fin.sum_univ_eq_sum_range]
  rw [reverseNegativeInt_probability]
  exact hcount.trans (hfinite.trans hprefix)

private theorem reverseNegativeInt_limit {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => incrementLaw μ).real
      {z | reverseNegativeInt z}) atTop (𝓝 γ) := by
  apply (nongeneric_tendsto_mean_negative_part h hγ).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (reverseNegativeInt_eq_mean μ hn.ne').symm


end

end BGW.LocallyFinite
