/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.IndexOne.MeanderTVComponentAux

/-!
# Setwise three-block comparison on the good event

The exact weighted splicing identity and uniform ladder-shift estimates compare the three-block
law with the conditioned path law in full total variation.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk
open BGW.Probability.TotalVariation

private noncomputable def weightedGoodMassAux (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) (S : Set (ℕ → ℤ)) : ℝ :=
  ∑ k : Fin (n + 1), if k.1 < min (x n) n then lastWeight ν n k.1 *
    (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure.real
      (S ∩ goodEventAux ν a x n) else 0

private theorem weightedGoodMass_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    weightedGoodMassAux ν a x n S ≤ (threeBlockMixtureAux ν a n).real S := by
  rw [weightedGoodMassAux, threeBlockMixtureAux_apply _ _ _ hS]
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k.1 < min (x n) n
  · rw [ite_eq_left hk]
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left (measure_ne_top _ _))
      measureReal_nonneg
  · rw [ite_eq_right hk]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

private theorem weightedGoodMass_add_compl (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    weightedGoodMassAux ν a x n S + weightedGoodMassAux ν a x n Sᶜ =
      weightedGoodMassAux ν a x n univ := by
  rw [weightedGoodMassAux, weightedGoodMassAux, weightedGoodMassAux, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.1 < min (x n) n
  · simp only [ite_eq_left hk, univ_inter]
    rw [← mul_add, inter_comm S, ← sdiff_eq_compl_inter (s := goodEventAux ν a x n) (t := S),
      measureReal_inter_add_sdiff hS (measure_ne_top _ _)]
  · simp [hk]

private theorem isProbabilityMeasure_threeBlockMixtureAux
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (threeBlockMixtureAux ν a n) := by
  refine ⟨?_⟩
  rw [threeBlockMixtureAux, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (f := fun k : Fin (n + 1) => lastWeight ν n k.1) (fun _ _ => measureReal_nonneg),
    lastWeight_sum_one_aux, ENNReal.ofReal_one]

private theorem weightedGoodMass_univ_tendsto_one
    {ν : Measure ℤ} [IsProbabilityMeasure ν] {a : ℕ → ℝ} {x : ℕ → ℕ}
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hxI : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0))
    (hgood : Tendsto (fun n : ℕ => (threeBlockMixtureAux ν a n).real
      (goodEventAux ν a x n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => weightedGoodMassAux ν a x n univ) atTop (𝓝 1) := by
  have hxn : ∀ᶠ n : ℕ in atTop, x n ≤ n := by
    filter_upwards [hxo.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : (x n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hn).le.trans (by simp)
    exact_mod_cast hle
  have hupper : ∀ n : ℕ, weightedGoodMassAux ν a x n univ ≤ 1 := by
    intro n
    let _ := isProbabilityMeasure_threeBlockMixtureAux ν a n
    exact (weightedGoodMass_le ν a x n MeasurableSet.univ).trans measureReal_le_one
  have hlower : ∀ᶠ n : ℕ in atTop,
      (threeBlockMixtureAux ν a n).real (goodEventAux ν a x n) -
      (Measure.infinitePi fun _ : ℕ => ν).real {ω | x n ≤ lastWeakLadder n ω} ≤
      weightedGoodMassAux ν a x n univ := by
    filter_upwards [hxn] with n hn
    have hdecomp : (threeBlockMixtureAux ν a n).real (goodEventAux ν a x n) ≤
        weightedGoodMassAux ν a x n univ +
          ∑ k : Fin (n + 1), if x n ≤ k.1 then lastWeight ν n k.1 else 0 := by
      rw [threeBlockMixtureAux_apply _ _ _ (measurableSet_goodEventAux _ _ _ _),
        weightedGoodMassAux, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k.1 < min (x n) n
      · have hxk : ¬x n ≤ k.1 := not_le_of_gt (hk.trans_le (min_le_left _ _))
        simp [hk, hxk]
      · have hxk : x n ≤ k.1 := by
          have hmin : min (x n) n ≤ k.1 := le_of_not_gt hk
          have hm : min (x n) n ≤ x n := min_le_left _ _
          omega
        rw [ite_eq_right hk, ite_eq_left hxk, zero_add]
        exact (mul_le_mul_of_nonneg_left measureReal_le_one measureReal_nonneg).trans_eq
          (mul_one _)
    rw [omitted_lastWeight ν n (x n)] at hdecomp
    linarith
  have hlow := hgood.sub hxI
  rw [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds hlower
    (Eventually.of_forall hupper)

private noncomputable def ladderShiftError (ν : Measure ℤ) (x : ℕ → ℕ) (n : ℕ) : ℝ :=
  (↑((Finset.range (min (x n) n)).sup (fun k =>
    (⟨|weakLadderTail ν (n - k) / weakLadderTail ν n - 1|, abs_nonneg _⟩ : NNReal))) : ℝ)

private theorem ladderShiftError_nonneg (ν : Measure ℤ) (x : ℕ → ℕ) (n : ℕ) :
    0 ≤ ladderShiftError ν x n := by
  unfold ladderShiftError
  exact NNReal.coe_nonneg _

private theorem ladderShiftError_tendsto_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℕ}
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (ladderShiftError ν x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs := cauchy_firstLadder_shift_ratio hν hmean hLpos hLmeas hLsv hLtail ha
    (x := fun n => (x n : ℝ)) hxo (ε / 2) (half_pos hε)
  have hW := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hw : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
    filter_upwards [hW.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
    by_contra hnon
    have hz : weakLadderTail ν n = 0 := le_antisymm (le_of_not_gt hnon) measureReal_nonneg
    rw [hz, zero_mul] at hn
    exact (lt_irrefl 0) hn
  filter_upwards [hs, hxo.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ), hw] with n hs hn hn0 hw
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxn : x n ≤ n := by
    have hle : (x n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hn).le.trans (by simp)
    exact_mod_cast hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ladderShiftError_nonneg ν x n)]
  unfold ladderShiftError
  have hsup : (Finset.range (min (x n) n)).sup (fun k =>
      (⟨|weakLadderTail ν (n - k) / weakLadderTail ν n - 1|, abs_nonneg _⟩ : NNReal)) ≤
      (⟨ε / 2, (half_pos hε).le⟩ : NNReal) := by
    apply Finset.sup_le
    intro k hk
    have hkmin := Finset.mem_range.mp hk
    have hkx : k < x n := by
      have hm : min (x n) n ≤ x n := min_le_left _ _
      omega
    have hkn : k < n := by
      have hm : min (x n) n ≤ n := min_le_right _ _
      omega
    by_cases hk0 : k = 0
    · subst k
      simpa [hw.ne'] using (half_pos hε).le
    · apply_mod_cast (hs k (Nat.pos_of_ne_zero hk0) (by exact_mod_cast hkx.le) hkn.le).le
  have hreal : (↑((Finset.range (min (x n) n)).sup (fun k =>
      (⟨|weakLadderTail ν (n - k) / weakLadderTail ν n - 1|,
        abs_nonneg _⟩ : NNReal))) : ℝ) ≤ ε / 2 := by
    exact_mod_cast hsup
  exact hreal.trans_lt (half_lt_self hε)

private theorem weightedGoodMass_partition (ν : Measure ℤ)
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) {S : Set (ℕ → ℤ)} :
    (⋃ k ∈ Finset.range (min (x n) n), (S ∩ goodEventAux ν a x n) ∩
      BGW.Probability.RandomWalk.jumpPrefixEvent k |truncCentering ν a n|) =
      S ∩ goodEventAux ν a x n := by
  ext ω
  constructor
  · intro h
    exact (mem_iUnion₂.mp h).choose_spec.choose_spec.1
  · intro h
    obtain ⟨hsurv, k, ⟨hkx, hkn, hj⟩, huniq⟩ := h.2
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (lt_min hkx hkn), h,
      fun i hi => hsurv i (by omega), hj⟩

private theorem weightedGoodMass_disjoint (ν : Measure ℤ)
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) (S : Set (ℕ → ℤ)) :
    (↑(Finset.range (min (x n) n)) : Set ℕ).PairwiseDisjoint fun k =>
      (S ∩ goodEventAux ν a x n) ∩
        BGW.Probability.RandomWalk.jumpPrefixEvent k |truncCentering ν a n| := by
  intro i hi j hj hij
  change Disjoint ((S ∩ goodEventAux ν a x n) ∩ jumpPrefixEvent i |truncCentering ν a n|)
    ((S ∩ goodEventAux ν a x n) ∩ jumpPrefixEvent j |truncCentering ν a n|)
  rw [Set.disjoint_left]
  intro ω hωi hωj
  obtain ⟨_, k, _, huniq⟩ := hωi.1.2
  have hi' : i < x n := (Finset.mem_range.mp hi).trans_le (min_le_left _ _)
  have hin : i < n := (Finset.mem_range.mp hi).trans_le (min_le_right _ _)
  have hj' : j < x n := (Finset.mem_range.mp hj).trans_le (min_le_left _ _)
  have hjn : j < n := (Finset.mem_range.mp hj).trans_le (min_le_right _ _)
  exact hij ((huniq i ⟨hi', hin, hωi.2.2⟩).trans
    (huniq j ⟨hj', hjn, hωj.2.2⟩).symm)

private theorem weightedGoodMass_eq_scaled (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hreg : IsRegVaryAtTop (rightTail ν) (-1))
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    weightedGoodMassAux ν a x n S = ∑ k ∈ Finset.range (min (x n) n),
      (weakLadderTail ν (n - k) / rightTail ν |truncCentering ν a n|) *
        (Measure.infinitePi fun _ : ℕ => ν).real
          ((S ∩ goodEventAux ν a x n) ∩
            BGW.Probability.RandomWalk.jumpPrefixEvent k |truncCentering ν a n|) := by
  classical
  rw [weightedGoodMassAux, Fin.sum_univ_eq_sum_range
    (fun k : ℕ => if k < min (x n) n then lastWeight ν n k *
      (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k).toMeasure.real
        (S ∩ goodEventAux ν a x n) else 0) (n + 1)]
  have hfilter : (Finset.range (n + 1)).filter (fun k => k < min (x n) n) =
      Finset.range (min (x n) n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkm : k < min (x n) n
  swap
  · simp [hkm]
  have hkn : k ≤ n := (hkm.trans_le (min_le_right _ _)).le
  rw [lastWeight, lastWeakLadder_law ν hkn]
  have h := weighted_oneBigJumpAtLaw ν (β := 1) (γ := |truncCentering ν a n|) hreg 1 k
    (S := S ∩ goodEventAux ν a x n) (hS.inter (measurableSet_goodEventAux _ _ _ _))
  simp only [Nat.cast_one, mul_one, iidStepLaw_toMeasure] at h
  rw [ite_eq_left hkm]
  change survivalTail ν (k + 1) * weakLadderTail ν (n - k) *
      (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k).toMeasure.real
        (S ∩ goodEventAux ν a x n) = _
  calc
    _ = weakLadderTail ν (n - k) * (survivalTail ν (k + 1) *
        (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k).toMeasure.real
          (S ∩ goodEventAux ν a x n)) := by ring
    _ = weakLadderTail ν (n - k) *
        ((Measure.infinitePi fun _ : ℕ => ν).real
          ((S ∩ goodEventAux ν a x n) ∩
            BGW.Probability.RandomWalk.jumpPrefixEvent k |truncCentering ν a n|) /
          rightTail ν |truncCentering ν a n|) := by rw [h]
    _ = _ := by simp only [ite_eq_left hkm]; ring

private theorem weightedGoodMass_approx
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hreg : IsRegVaryAtTop (rightTail ν) (-1))
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S)
    (hW : 0 < weakLadderTail ν n) (hR : 0 < rightTail ν |truncCentering ν a n|) :
    |weightedGoodMassAux ν a x n S -
      (weakLadderTail ν n / rightTail ν |truncCentering ν a n|) *
        (Measure.infinitePi fun _ : ℕ => ν).real (S ∩ goodEventAux ν a x n)| ≤
      (weakLadderTail ν n * survivalTail ν n / rightTail ν |truncCentering ν a n|) *
        ladderShiftError ν x n := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let G := goodEventAux ν a x n
  let D : ℕ → Set (ℕ → ℤ) := fun k => (S ∩ G) ∩
    BGW.Probability.RandomWalk.jumpPrefixEvent k |truncCentering ν a n|
  let A := weakLadderTail ν n / rightTail ν |truncCentering ν a n|
  let E := ladderShiftError ν x n
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (hS.inter (measurableSet_goodEventAux _ _ _ _)).inter
      (BGW.Probability.RandomWalk.measurableSet_jumpPrefixEvent _ _)
  have hdisj := weightedGoodMass_disjoint ν a x n S
  have hunion := measureReal_biUnion_finset (μ := μ) hdisj (fun k _ => hD k)
  rw [weightedGoodMass_partition] at hunion
  change μ.real (S ∩ G) = ∑ k ∈ Finset.range (min (x n) n), μ.real (D k) at hunion
  have hA : 0 ≤ A := div_nonneg hW.le hR.le
  have hE : 0 ≤ E := ladderShiftError_nonneg ν x n
  have hδ (k : ℕ) (hk : k ∈ Finset.range (min (x n) n)) :
      |weakLadderTail ν (n - k) / weakLadderTail ν n - 1| ≤ E := by
    unfold E ladderShiftError
    exact_mod_cast Finset.le_sup (f := fun k : ℕ =>
      (⟨|weakLadderTail ν (n - k) / weakLadderTail ν n - 1|, abs_nonneg _⟩ : NNReal)) hk
  have hterm (k : ℕ) (hk : k ∈ Finset.range (min (x n) n)) :
      (weakLadderTail ν (n - k) / rightTail ν |truncCentering ν a n|) * μ.real (D k) =
        A * μ.real (D k) +
          A * (weakLadderTail ν (n - k) / weakLadderTail ν n - 1) * μ.real (D k) := by
    dsimp [A]
    field_simp [hW.ne', hR.ne']
    ring
  have hdecomp : weightedGoodMassAux ν a x n S - A * μ.real (S ∩ G) =
      ∑ k ∈ Finset.range (min (x n) n),
        A * (weakLadderTail ν (n - k) / weakLadderTail ν n - 1) * μ.real (D k) := by
    rw [weightedGoodMass_eq_scaled ν hreg a x n hS]
    calc
      _ = ∑ k ∈ Finset.range (min (x n) n), (A * μ.real (D k) +
          A * (weakLadderTail ν (n - k) / weakLadderTail ν n - 1) * μ.real (D k)) -
          A * μ.real (S ∩ G) := by
        apply congrArg (fun z => z - A * μ.real (S ∩ G))
        exact Finset.sum_congr rfl hterm
      _ = _ := by
        rw [Finset.sum_add_distrib, hunion, Finset.mul_sum]
        ring
  rw [hdecomp]
  calc
    |∑ k ∈ Finset.range (min (x n) n),
        A * (weakLadderTail ν (n - k) / weakLadderTail ν n - 1) * μ.real (D k)| ≤
        ∑ k ∈ Finset.range (min (x n) n),
          |A * (weakLadderTail ν (n - k) / weakLadderTail ν n - 1) * μ.real (D k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (min (x n) n),
        A * |weakLadderTail ν (n - k) / weakLadderTail ν n - 1| * μ.real (D k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg measureReal_nonneg]
    _ ≤ ∑ k ∈ Finset.range (min (x n) n), A * E * μ.real (D k) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hδ k hk) (measureReal_nonneg (μ := μ) (s := D k))) hA
    _ = A * E * μ.real (S ∩ G) := by
      simp only [hunion, Finset.mul_sum, mul_assoc]
    _ ≤ (weakLadderTail ν n * survivalTail ν n / rightTail ν |truncCentering ν a n|) * E := by
      have hs : μ.real (S ∩ G) ≤ survivalTail ν n := by
        rw [survivalTail_eq_measureReal_prefixEvent]
        apply measureReal_mono _ (measure_ne_top _ _)
        intro ω hω j hj
        exact hω.2.1 j (by omega)
      have hleft : A * E * μ.real (S ∩ G) ≤ A * E * survivalTail ν n :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg hA hE)
      apply hleft.trans_eq
      dsimp [A]
      ring

private theorem conditioned_good_scale
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hreg : IsRegVaryAtTop (rightTail ν) (-1))
    (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) (hn : 0 < n) {S : Set (ℕ → ℤ)}
    (hS : MeasurableSet S) (hW : 0 < weakLadderTail ν n)
    (hR : 0 < rightTail ν |truncCentering ν a n|) :
    (weakLadderTail ν n / rightTail ν |truncCentering ν a n|) *
      (Measure.infinitePi fun _ : ℕ => ν).real (S ∩ goodEventAux ν a x n) =
    (survivalTail ν n * weakLadderTail ν n / rightTail ν |truncCentering ν a n|) *
      (conditionedPathLaw ν n).toMeasure.real (S ∩ goodEventAux ν a x n) := by
  have hP : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) ≠ 0 := by
    rw [← Nat.sub_add_cancel hn]
    exact prefix_ne_zero ν hreg (n - 1)
  have hsubset : goodEventAux ν a x n ⊆ prefixEvent n := by
    intro ω hω j hj
    exact hω.1 j (by omega)
  have he : prefixEvent n ∩ (S ∩ goodEventAux ν a x n) = S ∩ goodEventAux ν a x n :=
    inter_eq_right.mpr fun _ h => hsubset h.2
  have hcond : (conditionedPathLaw ν n).toMeasure.real (S ∩ goodEventAux ν a x n) =
      (Measure.infinitePi fun _ : ℕ => ν).real (S ∩ goodEventAux ν a x n) /
        survivalTail ν n := by
    rw [conditionedPathLaw_toMeasure ν hP, measureReal_def,
      cond_apply' (hS.inter (measurableSet_goodEventAux _ _ _ _)), he,
      ENNReal.toReal_mul, ENNReal.toReal_inv, survivalTail_eq_measureReal_prefixEvent]
    rw [inv_mul_eq_div]
    rfl
  rw [hcond]
  have hs : survivalTail ν n ≠ 0 := (survivalTail_pos ν hreg n).ne'
  field_simp [hs, hW.ne', hR.ne']

private theorem threeBlockMixtureAux_tv_tendsto_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℕ}
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hxI : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0))
    (hgood : Tendsto (fun n : ℕ => (threeBlockMixtureAux ν a n).real
      (goodEventAux ν a x n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => tvDist (conditionedPathLaw ν n).toMeasure
      (threeBlockMixtureAux ν a n)) atTop (𝓝 0) := by
  have hbig := cauchy_bigJump_factor_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  let r : ℕ → ℝ := fun n => survivalTail ν n * weakLadderTail ν n /
    rightTail ν |truncCentering ν a n|
  have hr : Tendsto r atTop (𝓝 1) := by
    have h := hbig.inv₀ one_ne_zero
    simpa only [r, inv_div, inv_one] using h
  have hδ := ladderShiftError_tendsto_zero hν hmean hLpos hLmeas hLsv hLtail ha hxo
  have hW := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hw : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n := by
    filter_upwards [hW.eventually_const_lt (show (0 : ℝ) < 1 by norm_num)] with n hn
    by_contra hnon
    have hz : weakLadderTail ν n = 0 := le_antisymm (le_of_not_gt hnon) measureReal_nonneg
    rw [hz, zero_mul] at hn
    exact (lt_irrefl 0) hn
  have hL := weightedGoodMass_univ_tendsto_one hxo hxI hgood
  have happrox : ∀ᶠ n : ℕ in atTop, ∀ S : Set (ℕ → ℤ), MeasurableSet S →
      |weightedGoodMassAux ν a x n S - r n *
        (conditionedPathLaw ν n).toMeasure.real (S ∩ goodEventAux ν a x n)| ≤
        r n * ladderShiftError ν x n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hw] with n hn hwn S hS
    have hR : 0 < rightTail ν |truncCentering ν a n| := hν.nonstrict_tail_pos _
    have h := weightedGoodMass_approx ν hν.nonstrictTail_regVary a x n hS hwn hR
    rw [conditioned_good_scale ν hν.nonstrictTail_regVary a x n hn hS hwn hR] at h
    simpa only [r, mul_comm] using h
  have hb := ((((hr.sub_const 1).abs).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hL)).add
    (hr.mul hδ)).const_mul 2
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [happrox] with n hn
  let P := (conditionedPathLaw ν n).toMeasure
  let Q := threeBlockMixtureAux ν a n
  let G := goodEventAux ν a x n
  let M := weightedGoodMassAux ν a x n
  let δ := ladderShiftError ν x n
  let _ := isProbabilityMeasure_threeBlockMixtureAux ν a n
  have hr0 : 0 ≤ r n := div_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (hν.nonstrict_tail_pos _).le
  have hupper (S : Set (ℕ → ℤ)) (hS : MeasurableSet S) :
      Q.real S - P.real S ≤ |r n - 1| + (1 - M univ) + r n * δ := by
    have hcomp := weightedGoodMass_le ν a x n hS.compl
    have hsum := weightedGoodMass_add_compl ν a x n hS
    change M Sᶜ ≤ Q.real Sᶜ at hcomp
    change M S + M Sᶜ = M univ at hsum
    have hbound' : |M S - r n * P.real (S ∩ G)| ≤ r n * δ := hn S hS
    have hmono : P.real (S ∩ G) ≤ P.real S :=
      measureReal_mono inter_subset_left (measure_ne_top _ _)
    change |M S - r n * P.real (S ∩ G)| ≤ r n * δ at hbound'
    have hstay : M S ≤ r n * P.real S + r n * δ := by
      have hu := (le_abs_self (M S - r n * P.real (S ∩ G))).trans hbound'
      have hm := mul_le_mul_of_nonneg_left hmono hr0
      linarith
    have hratio : (r n - 1) * P.real S ≤ |r n - 1| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
    have hp : P.real S + P.real Sᶜ = 1 := by
      simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := P) hS
    have hq : Q.real S + Q.real Sᶜ = 1 := by
      simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := Q) hS
    linarith
  apply tvDist_le_of_forall_set_prob
  intro S hS
  apply abs_sub_le_iff.mpr
  have hp : P.real S + P.real Sᶜ = 1 := by
    simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := P) hS
  have hq : Q.real S + Q.real Sᶜ = 1 := by
    simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := Q) hS
  exact ⟨by linarith [hupper Sᶜ hS.compl], hupper S hS⟩

end BGW.StableTrees.IndexOne
