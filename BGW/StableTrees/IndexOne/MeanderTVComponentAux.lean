/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.IndexOne.MeanderTVGoodAux

/-!
# Good-event assembly for the three-block law

A five-event union bound controls each spliced component, and the last-ladder weights assemble
those estimates into full mass on the finite-horizon good event.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk

private theorem splice_mem_goodEventAux_of_controls
    {ν : Measure ℤ} {a : ℕ → ℝ} {x : ℕ → ℕ} {n k : ℕ} (hk : k < x n)
    (hkn : k < n) {u v : ℕ → ℤ} {z : ℤ}
    (hu : u ∈ prefixEvent (k + 1))
    (hu' : ∀ i < k, (u i : ℝ) < |truncCentering ν a n|)
    (hz : |truncCentering ν a n| + Real.sqrt (a n * |truncCentering ν a n|) ≤ (z : ℝ))
    (hv' : ∀ i < n, (v i : ℝ) < |truncCentering ν a n|)
    (hv : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      -|truncCentering ν a n| - Real.sqrt (a n * |truncCentering ν a n|) <
        (walkPath v j : ℝ)) :
    spliceIncrements k u z v ∈ goodEventAux ν a x n := by
  let b := |truncCentering ν a n|
  let η := Real.sqrt (a n * b)
  have hb : 0 ≤ b := abs_nonneg _
  have hη : 0 ≤ η := Real.sqrt_nonneg _
  refine ⟨fun i hi => ?_, ⟨k, ⟨hk, hkn, ?_⟩, fun j hj => ?_⟩⟩
  · by_cases hik : i ≤ k
    · rw [walkPath_splice_before k i u v z hik]
      exact hu i (Nat.lt_succ_of_le hik)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
      rw [walkPath_splice_after]
      rcases j with _ | j
      · simp only [walkPath_zero, add_zero]
        have h0 : 0 ≤ (walkPath u k : ℝ) := by exact_mod_cast hu k (Nat.lt_succ_self k)
        exact_mod_cast (show 0 ≤ (walkPath u k : ℝ) + (z : ℝ) by linarith)
      · have hm := hv (j + 1) (Nat.succ_pos j) (by omega)
        have h0 : 0 ≤ (walkPath u k : ℝ) := by exact_mod_cast hu k (Nat.lt_succ_self k)
        exact_mod_cast (show 0 ≤ (walkPath u k : ℝ) + (z : ℝ) + walkPath v (j + 1) by
          linarith)
  · rw [spliceIncrements_apply_self]
    exact (le_add_of_nonneg_right hη).trans hz
  · rcases lt_trichotomy j k with h | h | h
    · exact ((hu' j h).not_ge (by simpa [spliceIncrements_apply_of_lt h] using hj.2.2)).elim
    · exact h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j by omega)
      have he : k + 1 + l = k + l + 1 := by omega
      rw [he, spliceIncrements_apply_add] at hj
      exact ((hv' l (by omega)).not_ge hj.2.2).elim

private theorem oneBigJumpAtLaw_compl_good_le
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ} {x : ℕ → ℕ} (n k : ℕ) (hk : k < x n) (hkn : k < n) :
    (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k).toMeasure.real
      (goodEventAux ν a x n)ᶜ ≤
      rightTail ν |truncCentering ν a n| * entrancePartial ν (x n) / survivalTail ν (x n) +
      (tailStepLaw ν |truncCentering ν a n|).toMeasure.real
        {z : ℤ | (z : ℝ) < |truncCentering ν a n| +
          Real.sqrt (a n * |truncCentering ν a n|)} +
      (n : ℝ) * rightTail ν |truncCentering ν a n| +
      (iidStepLaw ν).toMeasure.real (suffixMinEvent ν a n) := by
  let b := |truncCentering ν a n|
  let η := Real.sqrt (a n * b)
  let P := (conditionedPathLaw ν (k + 1)).toMeasure
  let R := (tailStepLaw ν b).toMeasure
  let Q := (iidStepLaw ν).toMeasure
  let T := P.prod (R.prod Q)
  let F : (ℕ → ℤ) × ℤ × (ℕ → ℤ) → ℕ → ℤ :=
    fun q => spliceIncrements k q.1 q.2.1 q.2.2
  let Z := {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) | q.1 ∉ prefixEvent (k + 1)}
  let A := {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) | q.1 ∈ largeBefore k b}
  let B := {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) | (q.2.1 : ℝ) < b + η}
  let C := {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) | q.2.2 ∈ largeBefore n b}
  let D := {q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) | q.2.2 ∈ suffixMinEvent ν a n}
  have hF : Measurable F := measurable_spliceIncrements k
  have hsubset : F ⁻¹' (goodEventAux ν a x n)ᶜ ⊆ Z ∪ A ∪ B ∪ C ∪ D := by
    rintro ⟨u, z, v⟩ hv
    by_cases hZ : (u, z, v) ∈ Z
    · simp only [Set.mem_union]
      tauto
    by_cases hA : (u, z, v) ∈ A
    · simp only [Set.mem_union]
      tauto
    by_cases hB : (u, z, v) ∈ B
    · simp only [Set.mem_union]
      tauto
    by_cases hC : (u, z, v) ∈ C
    · simp only [Set.mem_union]
      tauto
    by_cases hD : (u, z, v) ∈ D
    · simp only [Set.mem_union]
      tauto
    exfalso
    apply hv
    apply splice_mem_goodEventAux_of_controls hk hkn
    · simpa [Z] using hZ
    · intro i hi
      by_contra hnle
      exact hA (by
        simp only [A, Set.mem_ofPred_eq, largeBefore]
        exact ⟨i, hi, not_lt.mp hnle⟩)
    · simpa [B, b, η, not_lt] using hB
    · intro i hi
      by_contra hnle
      exact hC (by
        simp only [C, Set.mem_ofPred_eq, largeBefore]
        exact ⟨i, hi, not_lt.mp hnle⟩)
    · intro j hj hjn
      by_contra hnlt
      exact hD (by
        simp only [D, Set.mem_ofPred_eq, suffixMinEvent]
        exact ⟨j, hj, hjn, not_lt.mp hnlt⟩)
  have hsP : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent (k + 1)) ≠ 0 :=
    prefix_ne_zero ν hν.nonstrictTail_regVary k
  have hpzero : P.real (prefixEvent (k + 1))ᶜ = 0 := by
    rw [show P = _ from conditionedPathLaw_toMeasure ν hsP, measureReal_def,
      cond_apply' (measurableSet_prefixEvent _).compl, inter_compl_self, measure_empty, mul_zero,
      ENNReal.toReal_zero]
  have hZ : T.real Z = 0 := by
    rw [show Z = (prefixEvent (k + 1))ᶜ ×ˢ (univ : Set (ℤ × (ℕ → ℤ))) by
      ext; simp [Z], measureReal_prod_prod, hpzero]
    simp
  have hA : T.real A = P.real (largeBefore k b) := by
    rw [show A = largeBefore k b ×ˢ (univ : Set (ℤ × (ℕ → ℤ))) by
      ext; simp [A], measureReal_prod_prod]
    simp
  have hB : T.real B = R.real {z : ℤ | (z : ℝ) < b + η} := by
    rw [show B = (univ : Set (ℕ → ℤ)) ×ˢ
      ({z : ℤ | (z : ℝ) < b + η} ×ˢ (univ : Set (ℕ → ℤ))) by
      ext; simp [B], measureReal_prod_prod, measureReal_prod_prod]
    simp
  have hC : T.real C = Q.real (largeBefore n b) := by
    rw [show C = (univ : Set (ℕ → ℤ)) ×ˢ
      ((univ : Set ℤ) ×ˢ largeBefore n b) by
      ext; simp [C], measureReal_prod_prod, measureReal_prod_prod]
    simp
  have hD : T.real D = Q.real (suffixMinEvent ν a n) := by
    rw [show D = (univ : Set (ℕ → ℤ)) ×ˢ
      ((univ : Set ℤ) ×ˢ suffixMinEvent ν a n) by
      ext; simp [D], measureReal_prod_prod, measureReal_prod_prod]
    simp
  have hbad : T.real (F ⁻¹' (goodEventAux ν a x n)ᶜ) ≤
      T.real Z + T.real A + T.real B + T.real C + T.real D := by
    have h0 := measureReal_mono hsubset (measure_ne_top T (Z ∪ A ∪ B ∪ C ∪ D))
    have h1 := measureReal_union_le (μ := T) Z A
    have h2 := measureReal_union_le (μ := T) (Z ∪ A) B
    have h3 := measureReal_union_le (μ := T) (Z ∪ A ∪ B) C
    have h4 := measureReal_union_le (μ := T) (Z ∪ A ∪ B ∪ C) D
    linarith
  rw [oneBigJumpAtLaw_toMeasure,
    map_measureReal_apply hF (measurableSet_goodEventAux _ _ _ _).compl]
  simp only [Nat.cast_one, mul_one]
  change T.real (F ⁻¹' (goodEventAux ν a x n)ᶜ) ≤ _
  rw [hZ, hA, hB, hC, hD] at hbad
  simp only [zero_add] at hbad
  have hp := conditioned_prefix_large_uniform (a := a) hν n k hk
  have hs := iid_largeBefore_le ν n b
  dsimp [P, R, Q, b] at hbad hp hs ⊢
  exact hbad.trans (by linarith)

private theorem threeBlockMixtureAux_apply (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    (threeBlockMixtureAux ν a n).real S = ∑ k : Fin (n + 1), lastWeight ν n k.1 *
      (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure.real S := by
  rw [threeBlockMixtureAux, measureReal_def, Measure.sum_apply _ hS, tsum_fintype,
    ENNReal.toReal_sum (fun k _ => by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, measureReal_def, lastWeight]

private theorem lastWeight_sum_one_aux (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ k : Fin (n + 1), lastWeight ν n k.1 = 1 := by
  rw [Fin.sum_univ_eq_sum_range (lastWeight ν n) (n + 1), ← wienerHopf_product ν n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k hk =>
    lastWeakLadder_law ν (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

private theorem omitted_lastWeight (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n x : ℕ) :
    (∑ k : Fin (n + 1), if x ≤ k.1 then lastWeight ν n k.1 else 0) =
      (Measure.infinitePi fun _ : ℕ => ν).real {ω | x ≤ lastWeakLadder n ω} := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun k => if x ≤ k then lastWeight ν n k else 0) (n + 1),
    lastWeakLadder_mass_ge]
  have heq : (Finset.range (n + 1)).filter (fun k => x ≤ k) = Finset.Ico x (n + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← heq, Finset.sum_filter]

private theorem threeBlockMixtureAux_mem_good_tendsto_one
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (hxo : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hxI : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0))
    (hsuffix : Tendsto (fun n : ℕ => (iidStepLaw ν).toMeasure.real
      {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
          Real.sqrt (a n * |truncCentering ν a n|)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (threeBlockMixtureAux ν a n).real (goodEventAux ν a x n)ᶜ)
      atTop (𝓝 0) := by
  let E (n : ℕ) := rightTail ν |truncCentering ν a n| * entrancePartial ν (x n) /
      survivalTail ν (x n) +
    (tailStepLaw ν |truncCentering ν a n|).toMeasure.real
      {z : ℤ | (z : ℝ) < |truncCentering ν a n| + Real.sqrt (a n * |truncCentering ν a n|)} +
    (n : ℝ) * rightTail ν |truncCentering ν a n| +
    (iidStepLaw ν).toMeasure.real (suffixMinEvent ν a n)
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have h1 := cauchy_prefix_error_tendsto_zero hν hmean hLpos hLmeas hLsv hLtail ha hx hxo hxI
    have h2 := tendsto_tailStepLaw_below_centered_add_sqrt hν hmean ha
    have h3 := cauchy_nat_mul_centeredTail_zero hν hmean ha
    simpa only [E, suffixMinEvent, add_zero] using ((h1.add h2).add h3).add hsuffix
  have hxn : ∀ᶠ n : ℕ in atTop, x n ≤ n := by
    filter_upwards [hxo.eventually_lt_const zero_lt_one, eventually_gt_atTop (0 : ℕ)]
      with n hn hn0
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    have hle : (x n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hn).le.trans (by simp)
    exact_mod_cast hle
  have hbound : ∀ᶠ n : ℕ in atTop, (threeBlockMixtureAux ν a n).real
      (goodEventAux ν a x n)ᶜ ≤ E n +
        (Measure.infinitePi fun _ : ℕ => ν).real {ω | x n ≤ lastWeakLadder n ω} := by
    filter_upwards [hxn] with n hn
    rw [threeBlockMixtureAux_apply _ _ _ (measurableSet_goodEventAux _ _ _ _).compl,
      ← omitted_lastWeight ν n (x n)]
    calc
      _ ≤ ∑ k : Fin (n + 1), (lastWeight ν n k.1 * E n +
          if x n ≤ k.1 then lastWeight ν n k.1 else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k.1 < x n
        · rw [ite_eq_right (not_le_of_gt hk)]
          have h := mul_le_mul_of_nonneg_left
            (oneBigJumpAtLaw_compl_good_le (a := a) hν n k.1 hk (hk.trans_le hn))
            (measureReal_nonneg (μ := Measure.infinitePi fun _ : ℕ => ν)
              (s := {ω | lastWeakLadder n ω = k.1}))
          simpa only [lastWeight, add_zero] using h
        · rw [ite_eq_left (le_of_not_gt hk)]
          have h := mul_le_mul_of_nonneg_left
            (measureReal_le_one (μ := (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure)
              (s := (goodEventAux ν a x n)ᶜ))
            (measureReal_nonneg (μ := Measure.infinitePi fun _ : ℕ => ν)
              (s := {ω | lastWeakLadder n ω = k.1}))
          change lastWeight ν n k.1 *
            (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure.real
              (goodEventAux ν a x n)ᶜ ≤ lastWeight ν n k.1 * 1 at h
          have hdiv : 0 ≤ rightTail ν |truncCentering ν a n| *
              entrancePartial ν (x n) / survivalTail ν (x n) :=
            div_nonneg (mul_nonneg measureReal_nonneg
              (Finset.sum_nonneg fun _ _ => measureReal_nonneg)) measureReal_nonneg
          have hE : 0 ≤ E n := by
            dsimp [E]
            exact add_nonneg (add_nonneg (add_nonneg hdiv measureReal_nonneg)
              (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)) measureReal_nonneg
          have hw : 0 ≤ lastWeight ν n k.1 := measureReal_nonneg
          have hwe : 0 ≤ lastWeight ν n k.1 * E n := mul_nonneg hw hE
          nlinarith
      _ = E n * (∑ k : Fin (n + 1), lastWeight ν n k.1) +
          ∑ k : Fin (n + 1), if x n ≤ k.1 then lastWeight ν n k.1 else 0 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = E n + ∑ k : Fin (n + 1), if x n ≤ k.1 then lastWeight ν n k.1 else 0 := by
        rw [lastWeight_sum_one_aux, mul_one]
  have hlim := hE0.add hxI
  rw [zero_add] at hlim
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hbound hlim

end BGW.StableTrees.IndexOne
