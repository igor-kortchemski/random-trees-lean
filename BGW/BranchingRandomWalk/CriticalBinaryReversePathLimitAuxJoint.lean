/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReversePathLimitAuxLadder

/-! # Joint law of the reversed ladder prefix and its last minimum -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local instance : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability

private theorem criticalStep_nullSingleton : NullSingletonClass criticalBinaryStepLaw := by
  rw [binary_density]
  infer_instance
private theorem ae_criticalBinary_positions_ne {i j : ℕ} (hij : i < j) :
    ∀ᵐ ξ ∂criticalBinaryPathLaw, walkPositions 0 ξ i ≠ walkPositions 0 ξ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let ν : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, inferInstance⟩
  let p := BGW.Probability.RealWalk.prefixVec n
  let D := fun v => walkPositions 0 (extendPrefix n v) n - walkPositions 0 (extendPrefix n v) i
  let X := fun ξ : ℕ → ℝ => ξ n
  have hp : Measurable p := BGW.Probability.RealWalk.measurable_prefixVec n
  have hD : Measurable D := ((measurable_walkPositions 0 n).sub
    (measurable_walkPositions 0 i)).comp (measurable_extendPrefix n)
  have hX : Measurable X := measurable_pi_apply n
  have hind : IndepFun (D ∘ p) X criticalBinaryPathLaw := by
    have hshift : IndepFun p (BGW.Probability.RealWalk.shift n) criticalBinaryPathLaw :=
      BGW.Probability.RealWalk.indepFun_prefix_shift ν n
    have he : (fun f : ℕ → ℝ => f 0) ∘ BGW.Probability.RealWalk.shift n = X := by
      funext ξ
      simp only [Function.comp_apply, BGW.Probability.RealWalk.shift, Nat.add_zero, X]
    rw [← he]
    exact hshift.comp hD (measurable_pi_apply (0 : ℕ))
  have hmap := hind.map_prod_eq_prod_map_map (hD.comp hp).aemeasurable hX.aemeasurable
  have hXlaw : criticalBinaryPathLaw.map X = criticalBinaryStepLaw :=
    Measure.infinitePi_map_eval _ n
  rw [hXlaw] at hmap
  let _ : NullSingletonClass criticalBinaryStepLaw := criticalStep_nullSingleton
  have hA : MeasurableSet {v : ℝ × ℝ | v.1 + v.2 ≠ 0} :=
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl
  have hae : ∀ᵐ v ∂(criticalBinaryPathLaw.map (D ∘ p)).prod criticalBinaryStepLaw,
      v.1 + v.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae hA).2
    refine ae_of_all _ fun a => ?_
    have hne : ∀ᵐ b ∂criticalBinaryStepLaw, b ≠ -a := by simp [ae_iff]
    filter_upwards [hne] with b hb hab
    exact hb (by linarith)
  rw [← hmap, ae_map_iff ((hD.comp hp).prodMk hX).aemeasurable hA] at hae
  filter_upwards [hae] with ξ hξ heq
  have hpre := prefixVec_extendPrefix n (p ξ)
  apply hξ
  change D (p ξ) + ξ n = 0
  dsimp only [D]
  rw [walkPositions_eq_of_prefix hpre n le_rfl,
    walkPositions_eq_of_prefix hpre i (Nat.le_of_lt_succ hij)]
  rw [walkPositions_succ] at heq
  linarith
private abbrev criticalMarkedZeroIncrementLaw : Measure (ℕ → ℝ) :=
  (criticalPositiveMarkedFieldLaw 0).map (criticalMarkedIncrements 0)
private theorem criticalMarkedZeroIncrementLaw_transform :
    IsCriticalPositiveWalkTransform criticalMarkedZeroIncrementLaw 0 :=
  isCriticalPositiveWalkTransform_criticalMarkedLaw_map_increments le_rfl
private theorem criticalMarkedZeroIncrementLaw_path :
    criticalMarkedZeroIncrementLaw.map (walkPositions 0) = criticalZeroStartPositivePathLaw := by
  have hinc : Measurable (criticalMarkedIncrements 0) :=
    Measurable.of_eval fun n => (binaryReverseExit_measurable_markedPosition 0 (n + 1)).sub
      (binaryReverseExit_measurable_markedPosition 0 n)
  rw [← criticalPositiveMarkedFieldLaw_map_markedPath_zero,
    Measure.map_map (Measurable.of_eval (measurable_walkPositions 0)) hinc]
  congr 1
  funext m
  exact walkPositions_criticalMarkedIncrements 0 m
private theorem criticalZeroStartPositivePathLaw_probability :
    IsProbabilityMeasure criticalZeroStartPositivePathLaw := by
  rw [← criticalMarkedZeroIncrementLaw_path]
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval (measurable_walkPositions 0)).aemeasurable).2
    criticalMarkedZeroIncrementLaw_transform.1
private theorem ae_criticalPositive_positions_ne {i j : ℕ} (hij : i < j) :
    ∀ᵐ S ∂criticalZeroStartPositivePathLaw, S i ≠ S j := by
  let A : Set (ℕ → ℝ) := {S | S i = S j}
  let _ : IsProbabilityMeasure criticalZeroStartPositivePathLaw :=
    criticalZeroStartPositivePathLaw_probability
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  have hw₀ : criticalPositiveWalkWeight 0 = 1 := by rw [criticalPositiveWeight_affine le_rfl]; ring
  have hmass := minimum_prefix_mass_of_agreement
    criticalMarkedZeroIncrementLaw_transform hw₀ j hA (fun S T h => by
      change S i = S j ↔ T i = T j
      rw [h i hij.le, h j le_rfl])
  have hnull : criticalBinaryPathLaw (walkPositions 0 ⁻¹' (A ∩ minimumSurvival j 0)) = 0 := by
    apply measure_mono_null (Set.preimage_mono Set.inter_subset_left)
    exact measure_eq_zero_iff_ae_notMem.mpr (ae_criticalBinary_positions_ne hij)
  rw [criticalMarkedZeroIncrementLaw_path, Measure.restrict_eq_zero.mpr hnull,
    integral_zero_measure] at hmass
  apply (measure_eq_zero_iff_ae_notMem (s := A)).mp
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
  simpa only [Measure.real, ENNReal.toReal_zero] using hmass
private theorem ae_criticalPositive_strict_of_le :
    ∀ᵐ S ∂criticalZeroStartPositivePathLaw, ∀ i j, i < j → S i ≤ S j → S i < S j := by
  have h : ∀ᵐ S ∂criticalZeroStartPositivePathLaw, ∀ i j, i < j → S i ≠ S j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i < j
    · simpa only [hij, true_implies] using ae_criticalPositive_positions_ne hij
    · simp [hij]
  filter_upwards [h] with S hS i j hij hle
  exact lt_of_le_of_ne hle (hS i j hij)
/-- Extend the reflected reverse of a finite path by a strictly increasing tail. -/
private def reflectedPrefix (n : ℕ) (S : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then S n - S (n - j) else S n - S 0 + (j - n : ℕ)
private theorem measurable_reflectedPrefix (n : ℕ) : Measurable (reflectedPrefix n) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ≤ n
  · have heq : (fun S => reflectedPrefix n S j) = fun S => S n - S (n - j) := by
      funext S
      simp only [reflectedPrefix, ite_eq_left hj]
    rw [heq]
    fun_prop
  · have heq : (fun S => reflectedPrefix n S j) =
        fun S : ℕ → ℝ => S n - S 0 + (j - n : ℕ) := by
      funext S
      simp only [reflectedPrefix, ite_eq_right hj]
    rw [heq]
    fun_prop
private theorem reflectedPrefix_unbounded (n : ℕ) (S : ℕ → ℝ) (j : ℕ) :
    ∃ k, reflectedPrefix n S j < reflectedPrefix n S k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (reflectedPrefix n S j - (S n - S 0))
  refine ⟨n + (N + 1), ?_⟩
  have htail : ¬n + (N + 1) ≤ n := by omega
  have heq : reflectedPrefix n S (n + (N + 1)) = S n - S 0 + (N : ℝ) + 1 := by
    simp only [reflectedPrefix, ite_eq_right htail, Nat.add_sub_cancel_left, Nat.cast_add,
      Nat.cast_one]
    ring
  rw [heq]
  linarith
private theorem reflectedPrefix_agrees (n : ℕ) {S T : ℕ → ℝ}
    (h : AgreeThrough S T n) : AgreeThrough (reflectedPrefix n S) (reflectedPrefix n T) n := by
  intro j hj
  simp only [reflectedPrefix, ite_eq_left hj, h n le_rfl, h (n - j) (Nat.sub_le _ _)]
private theorem reflectedPrefix_criticalReverse (n : ℕ) (ξ : ℕ → ℝ) :
    AgreeThrough (walkPositions 0 ξ)
      (reflectedPrefix n (walkPositions 0 (criticalReversePrefix n ξ))) n := by
  intro j hj
  simp only [reflectedPrefix, ite_eq_left hj,
    walkPositions_criticalReversePrefix n ξ (Nat.sub_le n j),
    walkPositions_criticalReversePrefix n ξ le_rfl,
    Nat.sub_self, Nat.sub_sub_self hj, walkPositions_zero]
  ring
private def reversedLadderPrefix (m n : ℕ) : Set (ℕ → ℝ) :=
  {S | strictAscendingLadderEpoch (reflectedPrefix n S) m = n}
private theorem measurableSet_reversedLadderPrefix (m n : ℕ) :
    MeasurableSet (reversedLadderPrefix m n) :=
  ((measurable_strictAscendingLadderEpoch m).comp (measurable_reflectedPrefix n))
    (measurableSet_singleton n)
private theorem reversedLadderPrefix_agrees (m n : ℕ) {S T : ℕ → ℝ}
    (h : AgreeThrough S T n) : S ∈ reversedLadderPrefix m n ↔ T ∈ reversedLadderPrefix m n := by
  change strictAscendingLadderEpoch (reflectedPrefix n S) m = n ↔
    strictAscendingLadderEpoch (reflectedPrefix n T) m = n
  constructor <;> intro he
  · exact (strictAscendingLadderEpoch_eq_of_agree (reflectedPrefix_unbounded n S) m n
      (reflectedPrefix_agrees n h) he.le).trans he
  · exact (strictAscendingLadderEpoch_eq_of_agree (reflectedPrefix_unbounded n T) m n
      (reflectedPrefix_agrees n fun j hj => (h j hj).symm) he.le).trans he
private theorem reversedLadderPrefix_criticalReverse {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k) (m n : ℕ) :
    walkPositions 0 (criticalReversePrefix n ξ) ∈ reversedLadderPrefix m n ↔
      criticalLadderEpoch m ξ = n := by
  let S := walkPositions 0 (criticalReversePrefix n ξ)
  have hag := reflectedPrefix_criticalReverse n ξ
  change strictAscendingLadderEpoch (reflectedPrefix n S) m = n ↔
    strictAscendingLadderEpoch (walkPositions 0 ξ) m = n
  constructor <;> intro he
  · exact (strictAscendingLadderEpoch_eq_of_agree (reflectedPrefix_unbounded n S) m n
      (fun j hj => (hag j hj).symm) he.le).trans he
  · exact (strictAscendingLadderEpoch_eq_of_agree hξ m n hag he.le).trans he
private theorem reversedLadderPrefix_positive {m n : ℕ} {S : ℕ → ℝ}
    (hS : S ∈ reversedLadderPrefix m n) : ∀ i, 0 < i → i ≤ n → S 0 < S i := by
  intro i hi hin
  have hn : strictAscendingLadderEpoch (reflectedPrefix n S) m = n := hS
  have h := strictAscendingLadderEpoch_record (reflectedPrefix_unbounded n S) m
  rw [hn] at h
  have hlt := h (n - i) (by omega)
  simpa only [reflectedPrefix, ite_eq_left (Nat.sub_le n i), ite_eq_left le_rfl, Nat.sub_self,
    Nat.sub_sub_self hin, sub_lt_sub_iff_left] using hlt
private def futureFloor (n : ℕ) : Set (ℕ → ℝ) :=
  {S | ∀ j, n ≤ j → S n ≤ S j}
private theorem measurableSet_futureFloor (n : ℕ) : MeasurableSet (futureFloor n) := by
  have heq : futureFloor n = ⋂ j : ℕ, ⋂ (_ : n ≤ j), {S | S n ≤ S j} := by
    ext S
    simp [futureFloor]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply n) (measurable_pi_apply j)
private def reversedLadderCell (m n : ℕ) : Set (ℕ → ℝ) :=
  (reversedLadderPrefix m n ∩ {S | S 0 = 0}) ∩ futureFloor n
private theorem measurableSet_reversedLadderCell (m n : ℕ) :
    MeasurableSet (reversedLadderCell m n) :=
  ((measurableSet_reversedLadderPrefix m n).inter
    ((measurable_pi_apply 0) (measurableSet_singleton 0))).inter (measurableSet_futureFloor n)
/-- A finite ladder prefix with its endpoint a strict floor cannot occur twice at fixed rank. -/
private theorem reversedLadderCell_notMem_later {m n p : ℕ} (hnp : n < p)
    {S : ℕ → ℝ} (hS : S ∈ reversedLadderCell m n)
    (hstrict : ∀ j, n < j → S n < S j) : S ∉ reversedLadderCell m p := by
  intro hSp
  let R := reflectedPrefix n S
  let T := reflectedPrefix p S
  let a := p - n
  have hshift (i : ℕ) (hi : i ≤ n) : T (a + i) = S p - S n + R i := by
    have hai : a + i ≤ p := by dsimp [a]; omega
    have heq : p - (a + i) = n - i := by dsimp [a]; omega
    simp only [T, R, reflectedPrefix, ite_eq_left hai, ite_eq_left hi, heq]
    ring
  have hlower (j : ℕ) (hj : j < a) : T j < T a := by
    have hjp : j ≤ p := by dsimp [a] at hj; omega
    have hap : a ≤ p := Nat.sub_le _ _
    have hpna : p - a = n := Nat.sub_sub_self hnp.le
    have hlt : n < p - j := by dsimp [a] at hj; omega
    simp only [T, reflectedPrefix, ite_eq_left hjp, ite_eq_left hap, hpna, sub_lt_sub_iff_left]
    exact hstrict _ hlt
  have hn : strictAscendingLadderEpoch R m = n := hS.1.1
  have hp : strictAscendingLadderEpoch T m = p := hSp.1.1
  have hmonoR := strictAscendingLadderEpoch_strictMono (reflectedPrefix_unbounded n S)
  have hmonoT := strictAscendingLadderEpoch_strictMono (reflectedPrefix_unbounded p S)
  have hrecord (i : ℕ) (hi : i ≤ m) :
      IsStrictAscendingRecord T (a + strictAscendingLadderEpoch R i) := by
    let b := strictAscendingLadderEpoch R i
    have hbn : b ≤ n := (hmonoR.monotone hi).trans_eq hn
    have hb := strictAscendingLadderEpoch_record (reflectedPrefix_unbounded n S) i
    have hTb : T a ≤ T (a + b) := by
      have hzero : T a = S p - S n + R 0 := by simpa using hshift 0 (Nat.zero_le n)
      rw [hzero, hshift b hbn]
      apply add_le_add_right
      by_cases hb0 : b = 0
      · rw [hb0]
      · exact (hb 0 (Nat.pos_of_ne_zero hb0)).le
    intro j hj
    by_cases hja : j < a
    · exact (hlower j hja).trans_le hTb
    · have hja' : a ≤ j := Nat.le_of_not_gt hja
      have hjb : j - a < b := by omega
      rw [← Nat.add_sub_of_le hja', hshift _ (hjb.le.trans hbn), hshift b hbn]
      exact add_lt_add_right (hb _ hjb) _
  have hindex (i : ℕ) (hi : i ≤ m) : ∃ l ≥ i + 1,
      strictAscendingLadderEpoch T l = a + strictAscendingLadderEpoch R i := by
    induction i with
    | zero =>
      obtain ⟨l, hl⟩ := strictAscendingLadderEpoch_surjective_on_records
        (reflectedPrefix_unbounded p S) (hrecord 0 hi)
      refine ⟨l, ?_, hl⟩
      by_contra! hlt
      have hl0 : l = 0 := by omega
      simp only [hl0, strictAscendingLadderEpoch, add_zero] at hl
      dsimp [a] at hl
      omega
    | succ i ih =>
      obtain ⟨l, hl, he⟩ := ih (by omega)
      obtain ⟨l', he'⟩ := strictAscendingLadderEpoch_surjective_on_records
        (reflectedPrefix_unbounded p S) (hrecord (i + 1) hi)
      have hlt : l < l' := by
        apply hmonoT.lt_iff_lt.mp
        rw [he, he']
        exact Nat.add_lt_add_left (hmonoR (Nat.lt_succ_self i)) _
      exact ⟨l', by omega, he'⟩
  obtain ⟨l, hl, he⟩ := hindex m le_rfl
  rw [hn, Nat.sub_add_cancel hnp.le, ← hp] at he
  have := hmonoT.injective he
  omega
private def reversedPrefixPair (r K n : ℕ) (S : ℕ → ℝ) : (Fin K → ℝ) × ℝ :=
  (fun j => S (j.val + 1), S (n - strictAscendingLadderEpoch (reflectedPrefix n S) r))
private theorem measurable_reversedPrefixPair (r K n : ℕ) :
    Measurable (reversedPrefixPair r K n) := by
  refine (Measurable.of_eval fun j => measurable_pi_apply (j.val + 1)).prodMk ?_
  have hepoch := (measurable_strictAscendingLadderEpoch r).comp (measurable_reflectedPrefix n)
  have hidx := (measurable_of_countable (fun t : ℕ => n - t)).comp hepoch
  have heval : Measurable (fun p : ℕ × (ℕ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply k
  exact heval.comp (hidx.prodMk measurable_id)
private theorem reversedPrefixPair_agrees {r K n : ℕ} (hK : K ≤ n) {S T : ℕ → ℝ}
    (hS : S ∈ reversedLadderPrefix (r + 1) n) (h : AgreeThrough S T n) :
    reversedPrefixPair r K n S = reversedPrefixPair r K n T := by
  have he : strictAscendingLadderEpoch (reflectedPrefix n S) (r + 1) = n := hS
  have hr := ((strictAscendingLadderEpoch_strictMono
    (reflectedPrefix_unbounded n S) (Nat.lt_succ_self r)).le).trans_eq he
  have he' := strictAscendingLadderEpoch_eq_of_agree (reflectedPrefix_unbounded n S) r n
    (reflectedPrefix_agrees n h) hr
  exact Prod.ext (funext fun j => h _ (j.isLt.trans_le hK)) (by
    dsimp only [reversedPrefixPair]
    rw [he']
    exact h _ (Nat.sub_le _ _))
private def ascendingJoint (r K : ℕ) (ξ : ℕ → ℝ) : (Fin K → ℝ) × ℝ :=
  (criticalAscendingWindow (r + 1) K ξ,
    criticalAscendingHeight (r + 1) ξ - criticalAscendingHeight r ξ)
private theorem measurable_ascendingJoint (r K : ℕ) : Measurable (ascendingJoint r K) :=
  (measurable_criticalAscendingWindow _ _).prodMk
    ((measurable_criticalAscendingHeight _).sub (measurable_criticalAscendingHeight _))
private def positiveJoint (K : ℕ) (S : ℕ → ℝ) : (Fin K → ℝ) × ℝ :=
  (fun j => S (j.val + 1), criticalLastNewMinimumHeight S)
private theorem measurable_positiveJoint (K : ℕ) : Measurable (positiveJoint K) := by
  have hh : Measurable criticalLastNewMinimumHeight :=
    by
      have hm : Measurable (fun S => (reverseExitLimitObservation 0 (1, S)).1) :=
        measurable_fst.comp ((measurable_reverseExitLimitObservation 0).comp
          (measurable_const.prodMk measurable_id))
      simpa only [reverseExitLimitObservation_eq_height, one_mul] using hm
  exact (Measurable.of_eval fun j => measurable_pi_apply (j.val + 1)).prodMk hh
private theorem reversedPrefixPair_eq_ascendingJoint {r K n : ℕ} (hK : K ≤ n) {ξ : ℕ → ℝ}
    (hξ : ∀ j, ∃ k, walkPositions 0 ξ j < walkPositions 0 ξ k)
    (hn : criticalLadderEpoch (r + 1) ξ = n) :
    reversedPrefixPair r K n (walkPositions 0 (criticalReversePrefix n ξ)) =
      ascendingJoint r K ξ := by
  have hr := (strictAscendingLadderEpoch_strictMono hξ (Nat.lt_succ_self r)).le.trans_eq hn
  have he := strictAscendingLadderEpoch_eq_of_agree hξ r n
    (reflectedPrefix_criticalReverse n ξ) hr
  refine Prod.ext (funext fun j => ?_) ?_
  · change walkPositions 0 (criticalReversePrefix n ξ) (j.val + 1) =
      walkPositions 0 ξ (criticalLadderEpoch (r + 1) ξ) -
        walkPositions 0 ξ (criticalLadderEpoch (r + 1) ξ - (j.val + 1))
    rw [hn, walkPositions_criticalReversePrefix n ξ (j.isLt.trans_le hK)]
  · change walkPositions 0 (criticalReversePrefix n ξ)
      (n - strictAscendingLadderEpoch
        (reflectedPrefix n (walkPositions 0 (criticalReversePrefix n ξ))) r) = _
    rw [he]
    have hmin := (criticalReversePrefix_last_minimum hξ r).2.2.1
    change walkPositions 0 (criticalReversePrefix (criticalLadderEpoch (r + 1) ξ) ξ)
      (criticalLadderEpoch (r + 1) ξ - criticalLadderEpoch r ξ) = _ at hmin
    rw [hn] at hmin
    exact hmin
private theorem reversedPrefixPair_eq_positiveJoint {r K n : ℕ} {S : ℕ → ℝ}
    (hS : S ∈ reversedLadderCell (r + 1) n)
    (hfloor : ∀ j, n < j → S n < S j) :
    reversedPrefixPair r K n S = positiveJoint K S := by
  let R := reflectedPrefix n S
  let b := strictAscendingLadderEpoch R r
  let k := n - b
  have hn : strictAscendingLadderEpoch R (r + 1) = n := hS.1.1
  have hb : b < n :=
    (strictAscendingLadderEpoch_strictMono (reflectedPrefix_unbounded n S)
      (Nat.lt_succ_self r)).trans_eq hn
  have hk : k ≤ n := Nat.sub_le _ _
  have hnk : n - k = b := Nat.sub_sub_self hb.le
  have hR (i : ℕ) (hi : i ≤ n) : R (n - i) = S n - S i := by
    simp only [R, reflectedPrefix, ite_eq_left (Nat.sub_le n i), Nat.sub_sub_self hi]
  have hRk : R b = S n - S k := by simpa only [hnk] using hR k hk
  have hmin (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : S k ≤ S i := by
    by_contra! hlt
    have hgt : R b < R (n - i) := by rw [hRk, hR i hin]; linarith
    have hn' := nextStrictAscendingRecord_le hgt
    change strictAscendingLadderEpoch R (r + 1) ≤ n - i at hn'
    omega
  have hstrict (i : ℕ) (hi : k < i) (hin : i ≤ n) : S k < S i := by
    have hib : n - i < b := by dsimp [k] at hi; omega
    have hlt := strictAscendingLadderEpoch_record (reflectedPrefix_unbounded n S) r _ hib
    change R (n - i) < R b at hlt
    rw [hR i hin, hRk] at hlt
    linarith
  have hkpos : 1 ≤ k := by dsimp [k]; omega
  have hkn : S k ≤ S n := hmin n (by omega) le_rfl
  have hafter (i : ℕ) (hi : k < i) : S k < S i := by
    rcases le_or_gt i n with hin | hni
    · exact hstrict i hi hin
    rcases eq_or_lt_of_le hk with heq | hlt
    · rw [heq]
      exact hfloor i hni
    · exact (hstrict n hlt le_rfl).trans_le (hS.2 i hni.le)
  have hh := criticalLastNewMinimumHeight_eq_of_last_minimum S k hkpos
    (fun i hi => (le_or_gt i n).elim (hmin i hi) (fun hin => hkn.trans (hfloor i hin).le))
    hafter
  exact Prod.ext rfl hh.symm
private theorem reversedLadderCell_joint_mass {r K : ℕ} (hK : K ≤ r) (n : ℕ)
    {B : Set ((Fin K → ℝ) × ℝ)} (hB : MeasurableSet B) :
    criticalZeroStartPositivePathLaw (positiveJoint K ⁻¹' B ∩ reversedLadderCell (r + 1) n) =
      criticalBinaryPathLaw (ascendingJoint r K ⁻¹' B ∩ {ξ | criticalLadderEpoch (r + 1) ξ = n})
      := by
  let M := criticalZeroStartPositivePathLaw
  let P := criticalBinaryPathLaw
  let W := walkPositions (0 : ℝ)
  let C := reversedLadderCell (r + 1) n
  have hW : Measurable W := Measurable.of_eval (measurable_walkPositions 0)
  by_cases hmn : r + 1 ≤ n
  · have hKn : K ≤ n := by omega
    let A := (reversedLadderPrefix (r + 1) n ∩ {S | S 0 = 0}) ∩
      reversedPrefixPair r K n ⁻¹' B
    have hA : MeasurableSet A := ((measurableSet_reversedLadderPrefix _ _).inter
      ((measurable_pi_apply 0) (measurableSet_singleton 0))).inter
      (measurable_reversedPrefixPair _ _ _ hB)
    have hprefix (S T : ℕ → ℝ) (h : AgreeThrough S T n) : S ∈ A ↔ T ∈ A := by
      change ((S ∈ reversedLadderPrefix (r + 1) n ∧ S 0 = 0) ∧
        reversedPrefixPair r K n S ∈ B) ↔ ((T ∈ reversedLadderPrefix (r + 1) n ∧
        T 0 = 0) ∧ reversedPrefixPair r K n T ∈ B)
      rw [← reversedLadderPrefix_agrees _ _ h, ← h 0 (Nat.zero_le n)]
      by_cases hS : S ∈ reversedLadderPrefix (r + 1) n
      · rw [reversedPrefixPair_agrees hKn hS h]
      · simp [hS]
    have hpositive : A ⊆ minimumSurvival n 0 := by
      intro S hS j hj hj₁
      have hzero : S 0 = 0 := hS.1.2
      rw [← hzero]
      exact (reversedLadderPrefix_positive hS.1.1 j hj₁ hj).le
    have hcancel := criticalPositive_prefix_mass_with_floor
      criticalMarkedZeroIncrementLaw_transform n hA hprefix hpositive
    rw [criticalMarkedZeroIncrementLaw_path] at hcancel
    change M (A ∩ futureFloor n) = P (W ⁻¹' A) at hcancel
    have hrhs : criticalReversePrefix n ⁻¹' (W ⁻¹' A) =ᵐ[P]
        ascendingJoint r K ⁻¹' B ∩ {ξ | criticalLadderEpoch (r + 1) ξ = n} := by
      filter_upwards [ae_criticalBinary_unbounded_records] with ξ hξ
      change (W (criticalReversePrefix n ξ) ∈ A) =
        (ascendingJoint r K ξ ∈ B ∧ criticalLadderEpoch (r + 1) ξ = n)
      apply propext
      change ((_ ∈ reversedLadderPrefix (r + 1) n ∧ W (criticalReversePrefix n ξ) 0 = 0) ∧
        reversedPrefixPair r K n (W (criticalReversePrefix n ξ)) ∈ B) ↔ _
      have hwzero : W (criticalReversePrefix n ξ) 0 = 0 := walkPositions_zero _ _
      rw [reversedLadderPrefix_criticalReverse hξ, hwzero]
      by_cases hn : criticalLadderEpoch (r + 1) ξ = n
      · have he : reversedPrefixPair r K n (W (criticalReversePrefix n ξ)) =
            ascendingJoint r K ξ := reversedPrefixPair_eq_ascendingJoint hKn hξ hn
        simp [hn, he]
      · simp [hn]
    have hlhs : positiveJoint K ⁻¹' B ∩ C =ᵐ[M] A ∩ futureFloor n := by
      filter_upwards [ae_criticalPositive_strict_of_le] with S hS
      by_cases hC : S ∈ C
      · have he := reversedPrefixPair_eq_positiveJoint (K := K) hC
          (fun j hj => hS n j hj (hC.2 j hj.le))
        change (positiveJoint K S ∈ B ∧ S ∈ C) =
          (((S ∈ reversedLadderPrefix (r + 1) n ∧ S 0 = 0) ∧
          reversedPrefixPair r K n S ∈ B) ∧ S ∈ futureFloor n)
        rw [he]
        exact propext ⟨fun h => ⟨⟨hC.1, h.1⟩, hC.2⟩, fun h => ⟨h.1.2, hC⟩⟩
      · have hA' : S ∉ A ∩ futureFloor n := fun h => hC ⟨h.1.1, h.2⟩
        simp [Set.mem_inter_iff, hC, hA']
    calc
      _ = M (A ∩ futureFloor n) := measure_congr hlhs
      _ = P (W ⁻¹' A) := hcancel
      _ = P (criticalReversePrefix n ⁻¹' (W ⁻¹' A)) := by
        rw [← Measure.map_apply (measurable_criticalReversePrefix n) (hW hA),
          criticalReversePrefix_law n]
      _ = _ := measure_congr hrhs
  · have hempty : C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro S hS
      have hn : strictAscendingLadderEpoch (reflectedPrefix n S) (r + 1) = n := hS.1.1
      exact hmn (((strictAscendingLadderEpoch_strictMono
        (reflectedPrefix_unbounded n S)).le_apply).trans_eq hn)
    have hnull : P {ξ | criticalLadderEpoch (r + 1) ξ = n} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_criticalBinary_unbounded_records] with ξ hξ hmem
      exact hmn ((strictAscendingLadderEpoch_strictMono hξ).le_apply.trans_eq hmem)
    rw [show reversedLadderCell (r + 1) n = ∅ from hempty, Set.inter_empty, measure_empty]
    exact (measure_mono_null Set.inter_subset_right hnull).symm
/-- Before biasing, the reversed window and final ladder increment have the positive joint law. -/
private theorem criticalAscendingJoint_law {r K : ℕ} (hK : K ≤ r) :
    criticalBinaryPathLaw.map (ascendingJoint r K) =
      criticalZeroStartPositivePathLaw.map (positiveJoint K) := by
  let C := reversedLadderCell (r + 1)
  let E : ℕ → Set (ℕ → ℝ) := fun n => {ξ | criticalLadderEpoch (r + 1) ξ = n}
  let M := criticalZeroStartPositivePathLaw
  let P := criticalBinaryPathLaw
  let _ : IsProbabilityMeasure M := criticalZeroStartPositivePathLaw_probability
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_reversedLadderCell _ _
  have hE (n : ℕ) : MeasurableSet (E n) :=
    measurable_criticalLadderEpoch _ (measurableSet_singleton n)
  have hdC : Pairwise (Function.onFun (AEDisjoint M) C) := by
    intro n p hnp
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_criticalPositive_strict_of_le] with S hS hs
    rcases lt_or_gt_of_ne hnp with hlt | hlt
    · exact reversedLadderCell_notMem_later hlt hs.1 (fun j hj => hS n j hj (hs.1.2 j hj.le))
        hs.2
    · exact reversedLadderCell_notMem_later hlt hs.2 (fun j hj => hS p j hj (hs.2.2 j hj.le))
        hs.1
  have hdE : Pairwise (Function.onFun Disjoint E) := by
    intro n p hnp
    exact Set.disjoint_left.mpr fun ξ (hn : criticalLadderEpoch (r + 1) ξ = n) hp =>
      hnp (hn.symm.trans hp)
  have hcoverE : (⋃ n, E n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ξ
    exact Set.mem_iUnion.mpr ⟨_, rfl⟩
  have hmass : M (⋃ n, C n) = M Set.univ := by
    rw [measure_iUnion₀ hdC (fun n => (hC n).nullMeasurableSet)]
    have he (n : ℕ) : M (C n) = P (E n) := by
      simpa only [Set.preimage_univ, Set.univ_inter] using
        reversedLadderCell_joint_mass hK n MeasurableSet.univ
    simp_rw [he]
    rw [← measure_iUnion hdE hE, hcoverE, measure_univ, measure_univ]
  have hcoverC : ∀ᵐ S ∂M, S ∈ ⋃ n, C n :=
    (ae_mem_iff_measure_eq (MeasurableSet.iUnion hC).nullMeasurableSet).mpr hmass
  ext B hB
  rw [Measure.map_apply (measurable_ascendingJoint r K) hB,
    Measure.map_apply (measurable_positiveJoint K) hB]
  let A := ascendingJoint r K ⁻¹' B
  let D := positiveJoint K ⁻¹' B
  have hA : MeasurableSet A := measurable_ascendingJoint r K hB
  have hD : MeasurableSet D := measurable_positiveJoint K hB
  change P A = M D
  calc
    P A = P (A ∩ ⋃ n, E n) := by rw [hcoverE, Set.inter_univ]
    _ = ∑' n, P (A ∩ E n) := by
      rw [Set.inter_iUnion]
      exact measure_iUnion
        (fun _ _ h => (hdE h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun n => hA.inter (hE n))
    _ = ∑' n, M (D ∩ C n) := tsum_congr fun n => (reversedLadderCell_joint_mass hK n hB).symm
    _ = M (D ∩ ⋃ n, C n) := by
      rw [Set.inter_iUnion]
      exact (measure_iUnion₀ (fun n p h =>
        (hdC h).mono Set.inter_subset_right Set.inter_subset_right)
        (fun n => (hD.inter (hC n)).nullMeasurableSet)).symm
    _ = M D := measure_inter_conull hcoverC
/-! ## First-exit weights for the positive walk -/
private theorem reverseWeight_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < criticalPositiveWalkWeight x := by
  rw [criticalPositiveWeight_affine hx]
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg reverseRate_pos.le hx)
private theorem reverseOvershoot_law {x L : ℝ} (hxL : x ≤ L) :
    criticalBinaryPathLaw.map (reverseOvershoot L x) = expMeasure reverseRate := by
  let N : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => -ξ n
  let U := fun ξ => firstNegativeUndershoot (walkPositions (L - x) ξ)
  have hN : Measurable N := Measurable.of_eval fun n => (measurable_pi_apply n).neg
  have hU : Measurable U := measurable_firstNegativeUndershoot_walkPositions _
  change criticalBinaryPathLaw.map (U ∘ N) = _
  rw [← Measure.map_map hU hN, binaryReverseExit_infinitePi_map_neg]
  let μ : Measure ℕ := Measure.dirac 2
  have hm : offspringMean μ = 2 := by simp [μ, offspringMean]
  have hmean : 1 < (offspringMean μ).toReal := by simp [hm]
  simpa only [criticalBinaryPathLaw, U, binaryReverseExit_criticalBinaryStepLaw_eq,
    sharedShiftCriticalBinaryLaw, hm, μ, reverseRate] using
      map_firstNegativeUndershoot_sharedShiftCritical μ hmean (sub_nonneg.mpr hxL)
private theorem measurable_reverseOvershoot (L x : ℝ) :
    Measurable (reverseOvershoot L x) :=
  (measurable_firstNegativeUndershoot_walkPositions (L - x)).comp
    (Measurable.of_eval fun n => (measurable_pi_apply n).neg)
private theorem integrable_reverseOvershoot {x L : ℝ} (hxL : x ≤ L) :
    Integrable (reverseOvershoot L x) criticalBinaryPathLaw := by
  have h := binaryReverseExit_integrable_id_expMeasure reverseRate_pos
  rw [← reverseOvershoot_law hxL] at h
  exact (integrable_map_measure measurable_id.aestronglyMeasurable
    (measurable_reverseOvershoot L x).aemeasurable).mp h
private def upperExitPrefix (L : ℝ) (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {v | L < v (Fin.last n) ∧ ∀ j : Fin n, v j.castSucc ≤ L}
private theorem measurableSet_upperExitPrefix (L : ℝ) (n : ℕ) :
    MeasurableSet (upperExitPrefix L n) := by
  have h : upperExitPrefix L n =
      ({v | L < v (Fin.last n)} ∩ ⋂ j : Fin n, {v | v j.castSucc ≤ L}) := by
    ext v
    simp [upperExitPrefix]
  rw [h]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply _) measurable_const)
private abbrev reversePosPrefix (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  fun i => walkPositions x ξ i
private theorem measurable_reversePosPrefix (x : ℝ) (n : ℕ) :
    Measurable (reversePosPrefix x n) :=
  Measurable.of_eval fun i => measurable_walkPositions x i
private def upperExitCell (L x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  reversePosPrefix x n ⁻¹' upperExitPrefix L n
private theorem mem_upperExitCell_iff (L x : ℝ) (n : ℕ) (ξ : ℕ → ℝ) :
    ξ ∈ upperExitCell L x n ↔ firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞) := by
  rw [firstStrictAbove_eq_coe_iff]
  change (L < walkPositions x ξ n ∧ ∀ j : Fin n, walkPositions x ξ j ≤ L) ↔ _
  exact and_congr_right fun _ =>
    ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h _ j.isLt⟩
private theorem measurableSet_upperExitCell (L x : ℝ) (n : ℕ) :
    MeasurableSet (upperExitCell L x n) :=
  measurable_reversePosPrefix x n (measurableSet_upperExitPrefix L n)
private theorem pairwiseDisjoint_upperExitCell (L x : ℝ) :
    Pairwise (fun i j => Disjoint (upperExitCell L x i) (upperExitCell L x j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ξ hi hj
  apply hij
  exact ENat.natCast_inj.mp
    (((mem_upperExitCell_iff L x i ξ).mp hi).symm.trans
      ((mem_upperExitCell_iff L x j ξ).mp hj))
private def survivingUpperExit (L x : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  upperExitCell L x n ∩ {ξ | ∀ j ≤ n, 0 ≤ walkPositions x ξ j}
private theorem measurableSet_survivingUpperExit (L x : ℝ) (n : ℕ) :
    MeasurableSet (survivingUpperExit L x n) := by
  have h : {ξ : ℕ → ℝ | ∀ j ≤ n, 0 ≤ walkPositions x ξ j} =
      ⋂ j : ℕ, ⋂ (_ : j ≤ n), {ξ | 0 ≤ walkPositions x ξ j} := by
    ext ξ
    simp
  unfold survivingUpperExit
  rw [h]
  exact (measurableSet_upperExitCell L x n).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_walkPositions x j))
private def killedUpperHistory (L x : ℝ) (K : ℕ) : Set (ℕ → ℝ) :=
  ⋃ n : {n : ℕ // K < n}, survivingUpperExit L x n
private def killedUpperEvent (L x : ℝ) : Set (ℕ → ℝ) :=
  ⋃ n : ℕ, survivingUpperExit L x n
private theorem mem_killedUpperEvent_iff (L x : ℝ) (ξ : ℕ → ℝ) :
    ξ ∈ killedUpperEvent L x ↔
      firstStrictAbove L (walkPositions x ξ) < firstNegative (walkPositions x ξ) := by
  constructor
  · intro h
    obtain ⟨n, hn, hs⟩ := Set.mem_iUnion.mp h
    rw [(mem_upperExitCell_iff L x n ξ).mp hn]
    exact (nonnegative_prefix_iff_lt_firstNegative _ _).mp hs
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h.ne_top
    have hn' : firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞) := hn.symm
    rw [hn'] at h
    exact Set.mem_iUnion.mpr ⟨n, (mem_upperExitCell_iff L x n ξ).mpr hn',
      (nonnegative_prefix_iff_lt_firstNegative _ _).mpr h⟩
private theorem reverseOvershoot_of_hit {L x : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (h : firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞)) :
    reverseOvershoot L x ξ = walkPositions x ξ n - L := by
  have ht := (reflectedFirstNegative L x ξ).trans h
  rw [reverseOvershoot, firstNegativeUndershoot_of_ne_top (by simp [ht]), ht,
    ENat.toNat_natCast, reverseWalk_translate (L - x), reverseWalk_translate x,
    binaryReverseExit_walkPositions_neg]
  ring
private theorem upperWeight_eq {L x : ℝ} (hL : 0 ≤ L) {n : ℕ} {ξ : ℕ → ℝ}
    (hξ : ξ ∈ upperExitCell L x n) :
    criticalPositiveWalkWeight (walkPositions x ξ n) =
      criticalPositiveWalkWeight L + reverseRate * reverseOvershoot L x ξ := by
  have hn := (mem_upperExitCell_iff L x n ξ).mp hξ
  have hgt := (firstStrictAbove_eq_coe_iff _ _ _).mp hn |>.1
  rw [criticalPositiveWeight_affine (hL.trans hgt.le), criticalPositiveWeight_affine hL]
  rw [reverseOvershoot_of_hit hn]
  unfold reverseRate
  ring
private def reverseExitWeight (L x : ℝ) (ξ : ℕ → ℝ) : ℝ :=
  (criticalPositiveWalkWeight L + reverseRate * reverseOvershoot L x ξ) /
    criticalPositiveWalkWeight x
private theorem integrable_reverseExitWeight {L x : ℝ} (hxL : x ≤ L) :
    Integrable (reverseExitWeight L x) criticalBinaryPathLaw :=
  ((integrable_const _).add ((integrable_reverseOvershoot hxL).const_mul _)).div_const _
/-- Stop the finite-horizon transform on a single first-upper-exit cell. -/
private theorem setIntegral_upperExitPrefix_transform {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    {Q : Measure (ℕ → ℝ)} (hQ : IsCriticalPositiveWalkTransform Q x) (n : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    (∫ ξ in upperExitCell L x n, f (reversePosPrefix x n ξ) ∂Q) =
      ∫ ξ in survivingUpperExit L x n,
        reverseExitWeight L x ξ * f (reversePosPrefix x n ξ) ∂criticalBinaryPathLaw := by
  let g := (upperExitPrefix L n).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_upperExitPrefix L n)
  have hbound (v : Fin (n + 1) → ℝ) : |g v| ≤ C := by
    by_cases hv : v ∈ upperExitPrefix L n
    · simpa [g, hv] using hC v
    · simpa [g, hv] using (abs_nonneg (f v)).trans (hC v)
  have h := hQ.2 n g hg ⟨C, hbound⟩
  have hleft : (fun ξ => g (reversePosPrefix x n ξ)) =
      (upperExitCell L x n).indicator (fun ξ => f (reversePosPrefix x n ξ)) := by
    funext ξ
    by_cases hξ : ξ ∈ upperExitCell L x n
    · have hv : reversePosPrefix x n ξ ∈ upperExitPrefix L n := hξ
      simp [g, hξ, hv]
    · have hv : reversePosPrefix x n ξ ∉ upperExitPrefix L n := hξ
      simp [g, hξ, hv]
  have hright :
      (fun ξ => ((if ∀ j ≤ n, 0 ≤ walkPositions x ξ j then
          criticalPositiveWalkWeight (walkPositions x ξ n) else 0) *
          g (reversePosPrefix x n ξ)) / criticalPositiveWalkWeight x) =
        (survivingUpperExit L x n).indicator
          (fun ξ => reverseExitWeight L x ξ * f (reversePosPrefix x n ξ)) := by
    funext ξ
    rw [show g (reversePosPrefix x n ξ) =
      (upperExitCell L x n).indicator (fun ξ => f (reversePosPrefix x n ξ)) ξ
      from congrFun hleft ξ]
    by_cases he : ξ ∈ upperExitCell L x n
    · by_cases hs : ∀ j ≤ n, 0 ≤ walkPositions x ξ j
      · have hξ : ξ ∈ survivingUpperExit L x n := ⟨he, hs⟩
        simp only [ite_eq_left hs, he, hξ, Set.indicator_of_mem]
        rw [upperWeight_eq (hx.trans hxL) he, reverseExitWeight]
        ring
      · have hξ : ξ ∉ survivingUpperExit L x n := fun h => hs h.2
        simp [hs, hξ]
    · have hξ : ξ ∉ survivingUpperExit L x n := fun h => he h.1
      simp [he, hξ]
  change (∫ ξ, g (reversePosPrefix x n ξ) ∂Q) = _ at h
  rw [hleft, integral_indicator (measurableSet_upperExitCell L x n), ← integral_div] at h
  rw [hright, integral_indicator (measurableSet_survivingUpperExit L x n)] at h
  exact h
private theorem reverseExitWeight_normalized {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) :
    (∫ ξ in killedUpperEvent L x, reverseExitWeight L x ξ ∂criticalBinaryPathLaw) = 1 := by
  obtain ⟨Q, hQ⟩ := exists_criticalPositiveWalkTransform hx
  let _ : IsProbabilityMeasure Q := hQ.1
  have hdisj : Pairwise (fun i j =>
      Disjoint (survivingUpperExit L x i) (survivingUpperExit L x j)) :=
    (pairwiseDisjoint_upperExitCell L x).mono fun _ _ h =>
      h.mono Set.inter_subset_left Set.inter_subset_left
  have hcover : (⋃ n, upperExitCell L x n) =ᵐ[Q] Set.univ := by
    filter_upwards [ae_firstStrictAbove_ne_top_positive hx Q hQ hxL] with ξ hξ
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hξ
    exact propext (iff_of_true
      (Set.mem_iUnion.mpr ⟨n, (mem_upperExitCell_iff L x n ξ).mpr hn.symm⟩) (Set.mem_univ ξ))
  have hsum := integral_iUnion (μ := Q) (f := fun _ => (1 : ℝ))
    (measurableSet_upperExitCell L x) (pairwiseDisjoint_upperExitCell L x)
    (integrable_const _).integrableOn
  rw [Measure.restrict_congr_set hcover, Measure.restrict_univ, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hsum
  simp only [setIntegral_const, smul_eq_mul, mul_one] at hsum
  unfold killedUpperEvent
  rw [integral_iUnion (measurableSet_survivingUpperExit L x) hdisj
    (integrable_reverseExitWeight hxL.le).integrableOn, hsum]
  apply tsum_congr
  intro n
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    (setIntegral_upperExitPrefix_transform hx hxL.le hQ n
      (f := fun _ => (1 : ℝ)) measurable_const (C := 1) (by simp)).symm
private theorem measurableSet_killedUpperEvent (L x : ℝ) :
    MeasurableSet (killedUpperEvent L x) :=
  MeasurableSet.iUnion (measurableSet_survivingUpperExit L x)
private theorem pairwiseDisjoint_survivingUpperExit (L x : ℝ) :
    Pairwise (fun i j => Disjoint (survivingUpperExit L x i) (survivingUpperExit L x j)) :=
  (pairwiseDisjoint_upperExitCell L x).mono fun _ _ h =>
    h.mono Set.inter_subset_left Set.inter_subset_left
private theorem reverseTest_integrable {Q : Measure (ℕ → ℝ)} [IsFiniteMeasure Q]
    {L x : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    Integrable (fun ξ => F (strictAboveReverseExit L x K ξ)) Q :=
  Integrable.of_bound (hF.comp (measurable_strictAboveReverseExit L x K)).aestronglyMeasurable C
    (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hC _)
private theorem setIntegral_upperExit_test_transform {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    {Q : Measure (ℕ → ℝ)} (hQ : IsCriticalPositiveWalkTransform Q x) {K : ℕ}
    {F : ℝ × (Fin K → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ v, |F v| ≤ C) :
    (∫ ξ in strictAboveHistoryEvent L x K, F (strictAboveReverseExit L x K ξ) ∂Q) =
      ∫ ξ in killedUpperHistory L x K,
        reverseExitWeight L x ξ * F (strictAboveReverseExit L x K ξ) ∂criticalBinaryPathLaw := by
  let _ : IsProbabilityMeasure Q := hQ.1
  let I := {n : ℕ // K < n}
  let f := fun ξ => F (strictAboveReverseExit L x K ξ)
  have hcover : strictAboveHistoryEvent L x K =ᵐ[Q] ⋃ n : I, upperExitCell L x n := by
    filter_upwards [ae_firstStrictAbove_ne_top_positive hx Q hQ hxL] with ξ hξ
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hξ
    rw [strictAboveHistoryEvent_eq]
    apply propext
    change ((K : ℕ∞) < firstStrictAbove L (walkPositions x ξ)) ↔ _
    have hn' : firstStrictAbove L (walkPositions x ξ) = (n : ℕ∞) := hn.symm
    simp only [Set.mem_iUnion, mem_upperExitCell_iff, hn', ENat.natCast_inj,
      ENat.natCast_lt_natCast]
    exact ⟨fun h => ⟨⟨n, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi.symm ▸ i.property⟩
  have hwi : Integrable (fun ξ => reverseExitWeight L x ξ * f ξ) criticalBinaryPathLaw :=
    (integrable_reverseExitWeight hxL.le).mul_bdd
      (hF.comp (measurable_strictAboveReverseExit L x K)).aestronglyMeasurable
      (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hC _)
  change (∫ ξ in strictAboveHistoryEvent L x K, f ξ ∂Q) = _
  rw [Measure.restrict_congr_set hcover,
    integral_iUnion (fun n : I => measurableSet_upperExitCell L x n)
      (fun _ _ h => pairwiseDisjoint_upperExitCell L x (Subtype.val_injective.ne h))
      (reverseTest_integrable hF hC).integrableOn]
  unfold killedUpperHistory
  rw [integral_iUnion (fun n : I => measurableSet_survivingUpperExit L x n)
    (fun _ _ h => pairwiseDisjoint_survivingUpperExit L x (Subtype.val_injective.ne h))
    hwi.integrableOn]
  apply tsum_congr
  intro n
  let obs (v : Fin ((n : ℕ) + 1) → ℝ) : ℝ × (Fin K → ℝ) :=
    (v (Fin.last n) - L, fun j => v (Fin.last n) - v ⟨n - (j.val + 1), by omega⟩)
  have hm : Measurable obs := (measurable_pi_apply _ |>.sub measurable_const).prodMk
    (Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have he (ξ : ℕ → ℝ) (hξ : ξ ∈ upperExitCell L x n) :
      f ξ = F (obs (reversePosPrefix x n ξ)) := by
    dsimp only [f]
    rw [strictAboveReverseExit_eq_of_hit _ _ _ _ _
      ((mem_upperExitCell_iff L x n ξ).mp hξ) n.property.le]
    rfl
  calc
    _ = ∫ ξ in upperExitCell L x n, F (obs (reversePosPrefix x n ξ)) ∂Q :=
      setIntegral_congr_fun (measurableSet_upperExitCell L x n) he
    _ = ∫ ξ in survivingUpperExit L x n,
        reverseExitWeight L x ξ * F (obs (reversePosPrefix x n ξ)) ∂criticalBinaryPathLaw :=
      setIntegral_upperExitPrefix_transform hx hxL.le hQ n (hF.comp hm) fun _ => hC _
    _ = _ := setIntegral_congr_fun (measurableSet_survivingUpperExit L x n)
      fun ξ hξ => congrArg (reverseExitWeight L x ξ * ·) (he ξ hξ.1).symm
private theorem reverseHit_translate (L y : ℝ) (ξ : ℕ → ℝ) :
    firstStrictAbove L (walkPositions y ξ) = firstStrictAbove (L - y) (walkPositions 0 ξ) := by
  have he (j : ℕ) : walkPositions y ξ j ∈ Set.Ioi L ↔
      walkPositions 0 ξ j ∈ Set.Ioi (L - y) := by
    rw [Set.mem_Ioi, Set.mem_Ioi, reverseWalk_translate y]
    exact sub_lt_iff_lt_add'.symm
  by_cases h : firstStrictAbove L (walkPositions y ξ) = ⊤
  · have h' : MeasureTheory.hittingAfter (fun j (_ : Unit) => walkPositions y ξ j)
        (Set.Ioi L) 0 () = (⊤ : WithTop ℕ) := (firstStrictAbove_eq_hittingAfter L _).symm.trans h
    have ht : MeasureTheory.hittingAfter (fun j (_ : Unit) => walkPositions 0 ξ j)
        (Set.Ioi (L - y)) 0 () = (⊤ : WithTop ℕ) :=
      MeasureTheory.hittingAfter_eq_top_iff.mpr fun j hj hj' =>
        MeasureTheory.hittingAfter_eq_top_iff.mp h' j hj ((he j).mpr hj')
    exact h.trans ((firstStrictAbove_eq_hittingAfter (L - y) _).trans ht).symm
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    have ht : firstStrictAbove L (walkPositions y ξ) = (n : ℕ∞) := hn.symm
    obtain ⟨h₁, h₂⟩ := (firstStrictAbove_eq_coe_iff _ _ _).mp ht
    rw [ht, eq_comm, firstStrictAbove_eq_coe_iff]
    simp only [reverseWalk_translate y] at h₁ h₂
    exact ⟨by linarith, fun j hj => by linarith [h₂ j hj]⟩
private theorem measurable_walkPositions_start (n : ℕ) :
    Measurable (fun p : ℝ × (ℕ → ℝ) => walkPositions p.1 p.2 n) := by
  convert measurable_fst.add ((measurable_walkPositions 0 n).comp measurable_snd) using 1
  funext p
  exact reverseWalk_translate p.1 p.2 n
private theorem measurableSet_joint_upperExit (L : ℝ) (n : ℕ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ upperExitCell L p.1 n} := by
  simp only [mem_upperExitCell_iff, firstStrictAbove_eq_coe_iff, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_walkPositions_start n)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_walkPositions_start j) measurable_const)
private theorem measurableSet_joint_killedUpperHistory (L : ℝ) (K : ℕ) :
    MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ killedUpperHistory L p.1 K} := by
  simp only [killedUpperHistory, Set.mem_iUnion, Set.ofPred_exists]
  refine MeasurableSet.iUnion fun n : {n : ℕ // K < n} => ?_
  change MeasurableSet {p : ℝ × (ℕ → ℝ) | p.2 ∈ upperExitCell L p.1 n ∧
    ∀ j ≤ (n : ℕ), 0 ≤ walkPositions p.1 p.2 j}
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_joint_upperExit L n).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_walkPositions_start j))
private def reverseContinuation {K : ℕ} (L : ℝ) (F : ℝ × (Fin K → ℝ) → ℝ)
    (p : ℝ × (ℕ → ℝ)) : ℝ := by
  classical
  exact {p | p.2 ∈ killedUpperHistory L p.1 K}.indicator
    (fun p =>
      let n := (firstStrictAbove L (walkPositions p.1 p.2)).toNat
      F (walkPositions p.1 p.2 n - L,
        fun j => walkPositions p.1 p.2 n - walkPositions p.1 p.2 (n - (j.val + 1)))) p
private theorem measurable_reverseContinuation {K : ℕ} (L : ℝ) {F : ℝ × (Fin K → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (reverseContinuation L F) := by
  have ht : Measurable (fun p : ℝ × (ℕ → ℝ) => firstStrictAbove L (walkPositions p.1 p.2)) :=
    ENat.measurable_iff.mpr fun n => by
      convert measurableSet_joint_upperExit L n using 1
      ext p
      exact (mem_upperExitCell_iff L p.1 n p.2).symm
  have hn := (measurable_of_countable ENat.toNat).comp ht
  have hobs :
      Measurable (fun q : ℕ × (ℝ × (ℕ → ℝ)) =>
        (walkPositions q.2.1 q.2.2 q.1 - L,
        fun j : Fin K => walkPositions q.2.1 q.2.2 q.1 -
          walkPositions q.2.1 q.2.2 (q.1 - (j.val + 1)))) :=
    measurable_from_prod_countable_right fun n =>
      ((measurable_walkPositions_start n).sub measurable_const).prodMk
        (Measurable.of_eval fun j => (measurable_walkPositions_start n).sub
          (measurable_walkPositions_start (n - (j.val + 1))))
  exact (hF.comp (hobs.comp (hn.prodMk measurable_id))).indicator
    (measurableSet_joint_killedUpperHistory L K)
private theorem reverseContinuation_apply {L y : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    {ξ : ℕ → ℝ} (hξ : ξ ∈ killedUpperHistory L y K) :
    reverseContinuation L F (y, ξ) = F (strictAboveReverseExit L y K ξ) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ
  have ht := (mem_upperExitCell_iff L y n ξ).mp hn.1
  unfold reverseContinuation
  rw [Set.indicator_of_mem (show (y, ξ) ∈ {p | p.2 ∈ killedUpperHistory L p.1 K} from hξ)]
  simp only [ht, ENat.toNat_natCast]
  rw [strictAboveReverseExit_eq_of_hit _ _ _ _ _ ht n.property.le]
private theorem ae_reverseOvershoot_nonneg {L x : ℝ} (hxL : x ≤ L) :
    ∀ᵐ ξ ∂criticalBinaryPathLaw, 0 ≤ reverseOvershoot L x ξ := by
  have h := BGW.Probability.expMeasure_ae_nonneg reverseRate_pos
  rw [← reverseOvershoot_law hxL, ae_map_iff (measurable_reverseOvershoot L x).aemeasurable
    measurableSet_Ici] at h
  exact h
private theorem reverseWalk_restart (x : ℝ) (ξ : ℕ → ℝ) (n j : ℕ) :
    walkPositions (walkPositions x ξ n) (BGW.Probability.RealWalk.shift n ξ) j =
      walkPositions x ξ (n + j) := by
  rw [reverseWalk_translate (walkPositions x ξ n), criticalRestart_walkPositions,
    reverseWalk_translate x ξ n, reverseWalk_translate x ξ (n + j)]
  ring
private theorem survivingUpperExit_restart_iff {ell L x : ℝ} (hbarrier : ell ≤ L)
    {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ ∈ survivingUpperExit ell x n) (m : ℕ) :
    ξ ∈ survivingUpperExit L x (n + m) ↔
      BGW.Probability.RealWalk.shift n ξ ∈
        survivingUpperExit L (walkPositions x ξ n) m := by
  have hbefore := ((firstStrictAbove_eq_coe_iff _ _ _).mp
    ((mem_upperExitCell_iff _ _ _ _).mp hξ.1)).2
  have hsurvive := hξ.2
  unfold survivingUpperExit
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_upperExitCell_iff,
    firstStrictAbove_eq_coe_iff, reverseWalk_restart]
  constructor
  · rintro ⟨⟨hc, hbefore'⟩, hsurvive'⟩
    exact ⟨⟨hc, fun j hj => hbefore' (n + j) (Nat.add_lt_add_left hj n)⟩,
      fun j hj => hsurvive' (n + j) (Nat.add_le_add_left hj n)⟩
  · rintro ⟨⟨hc, hbefore'⟩, hsurvive'⟩
    refine ⟨⟨hc, fun j hj => ?_⟩, fun j hj => ?_⟩
    · by_cases hjn : j < n
      · exact (hbefore j hjn).trans hbarrier
      · have h := hbefore' (j - n) (by omega)
        rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hjn)] at h
    · by_cases hjn : j ≤ n
      · exact hsurvive j hjn
      · have h := hsurvive' (j - n) (by omega)
        rwa [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hjn))] at h
private theorem reverseExitWeight_test_error {L x C : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    {A : Set (ℕ → ℝ)} (hA : A ⊆ killedUpperEvent L x)
    {f : (ℕ → ℝ) → ℝ} (hf : Measurable f) (hC : ∀ ξ, |f ξ| ≤ C) :
    |(∫ ξ in A, reverseExitWeight L x ξ * f ξ ∂criticalBinaryPathLaw) -
      (criticalPositiveWalkWeight L / criticalPositiveWalkWeight x) *
        (∫ ξ in A, f ξ ∂criticalBinaryPathLaw)| ≤
      (reverseRate / criticalPositiveWalkWeight x * C) *
        (∫ ξ in killedUpperEvent L x, reverseOvershoot L x ξ ∂criticalBinaryPathLaw) := by
  let μ := criticalBinaryPathLaw.restrict A
  let a := reverseRate / criticalPositiveWalkWeight x
  let u := criticalPositiveWalkWeight L / criticalPositiveWalkWeight x
  have ha : 0 ≤ a := div_nonneg reverseRate_pos.le (reverseWeight_pos hx).le
  have hC' : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hfI : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hC ξ)
  have hwI : Integrable (fun ξ => reverseExitWeight L x ξ * f ξ) μ :=
    ((integrable_reverseExitWeight hxL.le).mono_measure Measure.restrict_le_self).mul_bdd
      hf.aestronglyMeasurable (ae_of_all _ fun ξ => by rw [Real.norm_eq_abs]; exact hC ξ)
  have hOI := (integrable_reverseOvershoot hxL.le).mono_measure
    (Measure.restrict_le_self (s := A))
  change |(∫ ξ, reverseExitWeight L x ξ * f ξ ∂μ) - u * (∫ ξ, f ξ ∂μ)| ≤ _
  rw [← integral_const_mul, ← integral_sub hwI (hfI.const_mul _)]
  have hfun (ξ : ℕ → ℝ) : reverseExitWeight L x ξ * f ξ - u * f ξ =
      a * reverseOvershoot L x ξ * f ξ := by
    dsimp [a, u, reverseExitWeight]
    ring
  simp_rw [hfun]
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  apply (norm_integral_le_of_norm_le (hOI.const_mul _) ?_).trans
  · simp only [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono hA le_rfl)
        (ae_mono Measure.restrict_le_self (ae_reverseOvershoot_nonneg hxL.le))
        (integrable_reverseOvershoot hxL.le).integrableOn) (mul_nonneg ha hC')
  · filter_upwards [ae_mono (Measure.restrict_le_self (s := A))
      (ae_reverseOvershoot_nonneg hxL.le)] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg ha hξ)]
    calc
      a * reverseOvershoot L x ξ * |f ξ| ≤ a * reverseOvershoot L x ξ * C :=
        mul_le_mul_of_nonneg_left (hC ξ) (mul_nonneg ha hξ)
      _ = a * C * reverseOvershoot L x ξ := mul_right_comm _ _ _
private theorem reverseContinuation_bound {L : ℝ} {K : ℕ} {F : ℝ × (Fin K → ℝ) → ℝ}
    {C : ℝ} (hC : ∀ v, |F v| ≤ C) (p : ℝ × (ℕ → ℝ)) :
    |reverseContinuation L F p| ≤ C := by
  by_cases hp : p ∈ {p | p.2 ∈ killedUpperHistory L p.1 K}
  · rw [reverseContinuation, Set.indicator_of_mem hp]
    exact hC _
  · rw [reverseContinuation, Set.indicator_of_notMem hp, abs_zero]
    exact (abs_nonneg (F 0)).trans (hC 0)
private theorem killedUpperHistory_subset (L x : ℝ) (K : ℕ) :
    killedUpperHistory L x K ⊆ killedUpperEvent L x := by
  intro ξ hξ
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ
  exact Set.mem_iUnion.mpr ⟨n, hn⟩
private theorem ae_criticalRenewalBiased_records :
    ∀ᵐ S ∂criticalRenewalBiasedPathLaw, S 0 = 0 ∧ Tendsto S atTop atTop ∧
      1 ≤ lastNewMinimumTime S ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ lastNewMinimumTime S → S (lastNewMinimumTime S) ≤ S i) ∧
      (∀ n : ℕ, lastNewMinimumTime S < n → S (lastNewMinimumTime S) < S n) ∧
      0 < S (lastNewMinimumTime S) ∧ ∀ n : ℕ, 0 < S (n + 1) := by
  let _ := criticalRenewalBiasedPathLaw_probability
  have hac : criticalRenewalBiasedPathLaw ≪ criticalZeroStartPositivePathLaw := by
    apply Measure.AbsolutelyContinuous.mk
    intro A hA hnull
    apply (measureReal_eq_zero_iff (μ := criticalRenewalBiasedPathLaw)).mp
    rw [biasedPath_measureReal A hA, Measure.restrict_eq_zero.mpr hnull,
      integral_zero_measure, zero_div]
  have hnegative : ∀ᵐ ξ ∂criticalBinaryPathLaw, ∃ n, walkPositions 0 ξ n < 0 := by
    filter_upwards [criticalBinary_firstNegative_ne_top] with ξ hξ
    exact ⟨_, MeasureTheory.hittingAfter_mem_set_of_ne_top hξ⟩
  have htrans := ae_positiveWalk_tendsto_atTop_of_negative
    criticalMarkedZeroIncrementLaw_transform reverseRate_pos.le
      (fun _ hy => criticalPositiveWeight_affine hy) hnegative
  have hzero : ∀ᵐ S ∂criticalZeroStartPositivePathLaw, S 0 = 0 := by
    have hset : MeasurableSet {S : ℕ → ℝ | S 0 = 0} :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    rw [← criticalMarkedZeroIncrementLaw_path,
      ae_map_iff (Measurable.of_eval (measurable_walkPositions 0)).aemeasurable hset]
    exact ae_of_all _ (walkPositions_zero 0)
  let A := {S | criticalLastNewMinimumHeight S ≤ 0}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_snd.comp (measurable_positiveJoint 0)) measurable_const
  have hnull : criticalRenewalBiasedPathLaw A = 0 := by
    apply (measureReal_eq_zero_iff (μ := criticalRenewalBiasedPathLaw)).mp
    apply le_antisymm _ measureReal_nonneg
    rw [biasedPath_measureReal A hA]
    exact div_nonpos_of_nonpos_of_nonneg (setIntegral_nonpos hA fun _ hs => hs)
      criticalFirstLadderHeightMean_pos.le
  have hpos := measure_eq_zero_iff_ae_notMem.mp hnull
  rw [criticalMarkedZeroIncrementLaw_path] at htrans
  filter_upwards [hac.ae_le hzero, hac.ae_le htrans, hpos] with S hS0 hS hs
  have htime : lastNewMinimumTime S = sSup (weakRecordSet S) :=
    lastNewMinimumTime_eq_sSup S
  have hb := bddAbove_weakRecordSet_of_tendsto hS
  have hlast : lastNewMinimumTime S ∈ weakRecordSet S :=
    htime ▸ (Nat.sSup_mem (weakRecordSet_nonempty S) hb)
  have hmin (i : ℕ) (hi : 1 ≤ i) : S (lastNewMinimumTime S) ≤ S i := by
    rw [htime]
    exact last_minimum_le_all_of_bdd S hb i hi
  have hstrict (n : ℕ) (hn : lastNewMinimumTime S < n) :
      S (lastNewMinimumTime S) < S n := by
    by_contra! hle
    have hr : n ∈ weakRecordSet S := ⟨hlast.1.trans hn.le, fun i hi _ => hle.trans (hmin i hi)⟩
    exact hn.not_ge (htime ▸ le_csSup hb hr)
  have hheight := criticalLastNewMinimumHeight_eq_of_last_minimum S _ hlast.1 hmin hstrict
  have hpos : 0 < S (lastNewMinimumTime S) := hheight ▸ lt_of_not_ge hs
  exact ⟨hS0, hS, hlast.1, hlast.2, hstrict, hpos, fun n => hpos.trans_le (hmin _ (by omega))⟩
end BGW.BranchingRandomWalk
