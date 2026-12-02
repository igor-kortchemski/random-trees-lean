/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxMarked
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSign
import all BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.Probability.ExponentialResidual
import Mathlib.Probability.Independence.InfinitePi

/-!
# Last weak-record coordinates

The set of weak record times and its supremum are measurable, as is the height at the last weak
record. A late-entrance bound proves divergence of the positive walk. Shifting the first
double-exponential increment then identifies the law of the last record height.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Topology Classical Function

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private def weakRecordSet (S : ℕ → ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i}

private abbrev binaryReverseExit_lastNewMinimumTime (S : ℕ → ℝ) : ℕ :=
  sSup (weakRecordSet S)

private abbrev criticalLastNewMinimumHeight (S : ℕ → ℝ) : ℝ :=
  S (binaryReverseExit_lastNewMinimumTime S)

private theorem measurableSet_weakRecordSet (n : ℕ) :
    MeasurableSet {S : ℕ → ℝ | n ∈ weakRecordSet S} := by
  by_cases hn : 1 ≤ n
  · have hall : MeasurableSet {S : ℕ → ℝ |
        ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i} := by
      have hset : {S : ℕ → ℝ | ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i} =
          ⋂ i : ℕ, {S : ℕ → ℝ | 1 ≤ i → i ≤ n → S n ≤ S i} := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hset]
      apply MeasurableSet.iInter
      intro i
      by_cases hi : 1 ≤ i ∧ i ≤ n
      · have hm : MeasurableSet {S : ℕ → ℝ | S n ≤ S i} :=
          measurableSet_le (measurable_pi_apply n) (measurable_pi_apply i)
        rw [show {S : ℕ → ℝ | 1 ≤ i → i ≤ n → S n ≤ S i} =
          {S : ℕ → ℝ | S n ≤ S i} from by
            ext S
            simp [hi.1, hi.2]]
        exact hm
      · convert MeasurableSet.univ
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro hi1 hin
        exact (hi ⟨hi1, hin⟩).elim
    rw [show {S : ℕ → ℝ | n ∈ weakRecordSet S} =
      {S : ℕ → ℝ | ∀ i : ℕ, 1 ≤ i → i ≤ n → S n ≤ S i} from by
        ext S
        simp [weakRecordSet, hn]]
    exact hall
  · convert MeasurableSet.empty
    ext S
    simp [weakRecordSet, hn]

private theorem weakRecordSet_nonempty (S : ℕ → ℝ) : (weakRecordSet S).Nonempty := by
  refine ⟨1, Nat.le_refl 1, ?_⟩
  intro i hi1 hi
  have heq : i = 1 := by omega
  subst i
  exact le_rfl

private theorem measurableSet_bddAbove_weakRecordSet :
    MeasurableSet {S : ℕ → ℝ | BddAbove (weakRecordSet S)} := by
  have hset : {S : ℕ → ℝ | BddAbove (weakRecordSet S)} = ⋃ b : ℕ, ⋂ n : ℕ,
      {S : ℕ → ℝ | n ∈ weakRecordSet S → n ≤ b} := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, bddAbove_def]
  rw [hset]
  apply MeasurableSet.iUnion
  intro b
  apply MeasurableSet.iInter
  intro n
  by_cases hn : n ≤ b
  · convert MeasurableSet.univ
    ext S
    simp [hn]
  · convert (measurableSet_weakRecordSet n).compl using 1
    ext S
    simp [hn]

private theorem measurableSet_greatest_weakRecord (n : ℕ) :
    MeasurableSet {S : ℕ → ℝ |
      n ∈ weakRecordSet S ∧ ∀ k : ℕ, k ∈ weakRecordSet S → k ≤ n} := by
  have hall : MeasurableSet {S : ℕ → ℝ |
      ∀ k : ℕ, k ∈ weakRecordSet S → k ≤ n} := by
    have hset : {S : ℕ → ℝ | ∀ k : ℕ, k ∈ weakRecordSet S → k ≤ n} =
        ⋂ k : ℕ, {S : ℕ → ℝ | k ∈ weakRecordSet S → k ≤ n} := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    apply MeasurableSet.iInter
    intro k
    by_cases hk : k ≤ n
    · convert MeasurableSet.univ
      ext S
      simp [hk]
    · convert (measurableSet_weakRecordSet k).compl using 1
      ext S
      simp [hk]
  exact (measurableSet_weakRecordSet n).inter hall

private theorem sSup_weakRecordSet_eq (S : ℕ → ℝ) (n : ℕ) :
    sSup (weakRecordSet S) = n ↔
      (BddAbove (weakRecordSet S) ∧
        (n ∈ weakRecordSet S ∧ ∀ k : ℕ, k ∈ weakRecordSet S → k ≤ n)) ∨
      (n = 0 ∧ ¬BddAbove (weakRecordSet S)) := by
  constructor
  · intro hsup
    by_cases hb : BddAbove (weakRecordSet S)
    · left
      refine ⟨hb, ?_, ?_⟩
      · rw [← hsup]
        exact Nat.sSup_mem (weakRecordSet_nonempty S) hb
      · intro k hk
        rw [← hsup]
        exact le_csSup hb hk
    · right
      refine ⟨?_, hb⟩
      rw [Nat.sSup_of_not_bddAbove hb] at hsup
      exact hsup.symm
  · rintro (⟨hb, hn, hupper⟩ | ⟨hn, hb⟩)
    · apply le_antisymm
      · exact csSup_le (weakRecordSet_nonempty S) hupper
      · exact le_csSup hb hn
    · simp [Nat.sSup_of_not_bddAbove hb, hn]

private theorem measurable_lastNewMinimumTime :
    Measurable (binaryReverseExit_lastNewMinimumTime : (ℕ → ℝ) → ℕ) := by
  apply measurable_to_countable'
  intro n
  have hset : binaryReverseExit_lastNewMinimumTime ⁻¹' {n} =
      ({S : ℕ → ℝ | BddAbove (weakRecordSet S)} ∩
        {S : ℕ → ℝ | n ∈ weakRecordSet S ∧
          ∀ k : ℕ, k ∈ weakRecordSet S → k ≤ n}) ∪
      (if n = 0 then Set.univ else ∅) ∩
        {S : ℕ → ℝ | ¬BddAbove (weakRecordSet S)} := by
    ext S
    change sSup (weakRecordSet S) = n ↔ _
    rw [sSup_weakRecordSet_eq]
    by_cases hn : n = 0 <;> simp [hn]
  rw [hset]
  by_cases hn : n = 0
  · subst n
    exact (measurableSet_bddAbove_weakRecordSet.inter
      (measurableSet_greatest_weakRecord 0)).union
      (MeasurableSet.univ.inter measurableSet_bddAbove_weakRecordSet.compl)
  · simp only [hn, ↓reduceIte]
    exact (measurableSet_bddAbove_weakRecordSet.inter
      (measurableSet_greatest_weakRecord n)).union
      (MeasurableSet.empty.inter measurableSet_bddAbove_weakRecordSet.compl)

private theorem measurable_criticalLastNewMinimumHeight :
    Measurable criticalLastNewMinimumHeight := by
  have hjoint : Measurable (fun p : ℕ × (ℕ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  exact hjoint.comp (measurable_lastNewMinimumTime.prodMk measurable_id)

private def minimumPrefix (n : ℕ) (S : ℕ → ℝ) : Fin (n + 1) → ℝ :=
  fun i => S i.val

private theorem measurable_minimumPrefix (n : ℕ) : Measurable (minimumPrefix n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

private def minimumSurvival (n : ℕ) (a : ℝ) : Set (ℕ → ℝ) :=
  {S | ∀ k ≤ n, 1 ≤ k → a ≤ S k}

private theorem measurableSet_minimumSurvival (n : ℕ) (a : ℝ) :
    MeasurableSet (minimumSurvival n a) := by
  have heq : minimumSurvival n a = ⋂ k : ℕ,
      (if k ≤ n ∧ 1 ≤ k then {S : ℕ → ℝ | a ≤ S k} else Set.univ) := by
    ext S
    simp only [minimumSurvival, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h k
      split
      · rename_i hk
        exact h k hk.1 hk.2
      · simp
    · intro h k hkn hk
      simpa [hkn, hk] using h k
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  split
  · exact measurableSet_le measurable_const (measurable_pi_apply k)
  · exact MeasurableSet.univ

private theorem minimum_prefix_mass {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0)
    (hw0 : criticalPositiveWalkWeight 0 = 1)
    (n : ℕ) (A : Set (Fin (n + 1) → ℝ)) (hA : MeasurableSet A) :
    (Q.map (walkPositions 0)).real (minimumPrefix n ⁻¹' A) =
      ∫ ξ in walkPositions 0 ⁻¹' (minimumPrefix n ⁻¹' A ∩ minimumSurvival n 0),
        criticalPositiveWalkWeight (walkPositions 0 ξ n)
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  classical
  let g : (Fin (n + 1) → ℝ) → ℝ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_one.indicator hA
  have hbound : ∃ C : ℝ, ∀ y, |g y| ≤ C := by
    refine ⟨1, fun y => ?_⟩
    by_cases hy : y ∈ A <;> simp [g, hy]
  have h := hQ.2 n g hg hbound
  rw [hw0, div_one] at h
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  rw [Measure.real, Measure.map_apply hwalk ((measurable_minimumPrefix n) hA)]
  convert h using 1
  · change Q.real (walkPositions 0 ⁻¹' (minimumPrefix n ⁻¹' A)) =
      ∫ ξ, g (minimumPrefix n (walkPositions 0 ξ)) ∂Q
    exact (integral_indicator_one (μ := Q)
      (((measurable_minimumPrefix n).comp hwalk) hA)).symm
  · rw [← integral_indicator
      (hwalk (((measurable_minimumPrefix n) hA).inter (measurableSet_minimumSurvival n 0)))]
    apply integral_congr_ae
    filter_upwards with ξ
    have hsurv : walkPositions 0 ξ ∈ minimumSurvival n 0 ↔
        ∀ k ≤ n, 0 ≤ walkPositions 0 ξ k := by
      constructor
      · intro hs k hk
        by_cases hz : k = 0
        · simp [hz, walkPositions_zero]
        · exact hs k hk (by omega)
      · exact fun hs k hk _ => hs k hk
    change (walkPositions 0 ⁻¹' (minimumPrefix n ⁻¹' A ∩ minimumSurvival n 0)).indicator
      (fun ξ => criticalPositiveWalkWeight (walkPositions 0 ξ n)) ξ =
        (if ∀ k ≤ n, 0 ≤ walkPositions 0 ξ k then
          criticalPositiveWalkWeight (walkPositions 0 ξ n) else 0) *
          g (minimumPrefix n (walkPositions 0 ξ))
    by_cases hξ : minimumPrefix n (walkPositions 0 ξ) ∈ A <;>
      by_cases hs : (∀ k ≤ n, 0 ≤ walkPositions 0 ξ k) <;>
      simp [Set.indicator_apply, Set.mem_preimage, hsurv, g, hξ, hs]

private theorem last_minimum_le_all_of_bdd (S : ℕ → ℝ) (hS : BddAbove (weakRecordSet S)) :
    ∀ k : ℕ, 1 ≤ k → criticalLastNewMinimumHeight S ≤ S k := by
  have hlast : binaryReverseExit_lastNewMinimumTime S ∈ weakRecordSet S :=
    Nat.sSup_mem (weakRecordSet_nonempty S) hS
  intro k hk
  by_cases hle : k ≤ binaryReverseExit_lastNewMinimumTime S
  · exact hlast.2 k hk hle
  · by_contra hlt
    push Not at hlt
    let s := Finset.Icc 1 k
    have hs : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image s S hs
    have hj' := Finset.mem_Icc.mp hj
    have hjrecord : j ∈ weakRecordSet S := by
      exact ⟨hj'.1, fun i hi hij => hmin i (Finset.mem_Icc.mpr ⟨hi, hij.trans hj'.2⟩)⟩
    have hjlast : j ≤ binaryReverseExit_lastNewMinimumTime S := le_csSup hS hjrecord
    have hle' : S j ≤ S k := hmin k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    exact (not_lt_of_ge (hlast.2 j hj'.1 hjlast)) (hlt.trans_le' hle')

private theorem minimum_prefix_mass_of_agreement {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) (hw0 : criticalPositiveWalkWeight 0 = 1)
    (n : ℕ) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A)
    (hag : ∀ S T : ℕ → ℝ, (∀ k ≤ n, S k = T k) → (S ∈ A ↔ T ∈ A)) :
    (Q.map (walkPositions 0)).real A =
      ∫ ξ in walkPositions 0 ⁻¹' (A ∩ minimumSurvival n 0),
        criticalPositiveWalkWeight (walkPositions 0 ξ n)
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  let extend : (Fin (n + 1) → ℝ) → ℕ → ℝ := fun v k => v ⟨min k n, by omega⟩
  have hm : Measurable extend := Measurable.of_eval fun _ => measurable_pi_apply _
  have heq : minimumPrefix n ⁻¹' (extend ⁻¹' A) = A := by
    ext S
    exact (hag S (extend (minimumPrefix n S)) (fun k hk => by
      simp [extend, minimumPrefix, min_eq_left hk])).symm
  have h := minimum_prefix_mass hQ hw0 n (extend ⁻¹' A) (hm hA)
  rwa [heq] at h

private def minimumFirstLateHit (a : ℝ) (m n : ℕ) : Set (ℕ → ℝ) :=
  {S | m ≤ n ∧ S n ≤ a ∧ ∀ k, m ≤ k → k < n → a < S k}

private theorem measurableSet_minimumFirstLateHit (a : ℝ) (m n : ℕ) :
    MeasurableSet (minimumFirstLateHit a m n) := by
  by_cases hn : m ≤ n
  · have heq : minimumFirstLateHit a m n = {S : ℕ → ℝ | S n ≤ a} ∩ ⋂ k : ℕ,
        (if m ≤ k ∧ k < n then {S : ℕ → ℝ | a < S k} else Set.univ) := by
      ext S
      simp only [minimumFirstLateHit, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, hn, true_and]
      constructor
      · refine fun h => ⟨h.1, ?_⟩
        intro k
        split
        · rename_i hk
          exact h.2 k hk.1 hk.2
        · simp
      · refine fun h => ⟨h.1, ?_⟩
        intro k hm hk
        simpa [hm, hk] using h.2 k
    rw [heq]
    refine (measurableSet_le (measurable_pi_apply n) measurable_const).inter
      (MeasurableSet.iInter fun k => ?_)
    split
    · exact measurableSet_lt measurable_const (measurable_pi_apply k)
    · exact MeasurableSet.univ
  · have heq : minimumFirstLateHit a m n = ∅ := by ext S; simp [minimumFirstLateHit, hn]
    rw [heq]
    exact MeasurableSet.empty

private theorem minimumFirstLateHit_disjoint (a : ℝ) (m : ℕ) :
    Pairwise (Disjoint on minimumFirstLateHit a m) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro S hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge hi.2.1) (hj.2.2 i hi.1 h)
  · exact (not_lt_of_ge hj.2.1) (hi.2.2 j hj.1 h)

private theorem iUnion_minimumFirstLateHit (a : ℝ) (m : ℕ) :
    (⋃ n, minimumFirstLateHit a m n) = {S | ∃ n, m ≤ n ∧ S n ≤ a} := by
  classical
  ext S
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.1, hn.2.1⟩
  · intro h
    refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
    intro k hm hk
    exact lt_of_not_ge fun hle => Nat.find_min h hk ⟨hm, hle⟩

private theorem minimumFirstLateHit_mass_le {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y) (m n : ℕ) :
    (Q.map (walkPositions 0)) (minimumFirstLateHit a m n) ≤
      ENNReal.ofReal (1 + r * a) *
        (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
          (walkPositions 0 ⁻¹' (minimumFirstLateHit a m n ∩ minimumSurvival n 0)) := by
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure Q := hQ.1
  let A := minimumFirstLateHit a m n
  let B := walkPositions 0 ⁻¹' (A ∩ minimumSurvival n 0)
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  let _ : IsProbabilityMeasure (Q.map (walkPositions 0)) :=
    (Measure.isProbabilityMeasure_map_iff hwalk.aemeasurable).2 hQ.1
  have hA := measurableSet_minimumFirstLateHit a m n
  have hB : MeasurableSet B := hwalk (hA.inter (measurableSet_minimumSurvival n 0))
  have hw0 : criticalPositiveWalkWeight 0 = 1 := by simp [hw 0 le_rfl]
  have hmass := minimum_prefix_mass_of_agreement hQ hw0 n hA (by
    intro S T hST
    change (m ≤ n ∧ S n ≤ a ∧ ∀ k, m ≤ k → k < n → a < S k) ↔
      (m ≤ n ∧ T n ≤ a ∧ ∀ k, m ≤ k → k < n → a < T k)
    rw [hST n le_rfl]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun k => imp_congr_right fun _ =>
        imp_congr_right fun hk => by rw [hST k hk.le])
  change (Q.map (walkPositions 0)).real A =
    ∫ ξ in B, criticalPositiveWalkWeight (walkPositions 0 ξ n) ∂P at hmass
  have hbound : (Q.map (walkPositions 0)).real A ≤ (1 + r * a) * P.real B := by
    rw [hmass, mul_comm (1 + r * a)]
    rw [← smul_eq_mul, ← setIntegral_const]
    apply integral_mono_of_nonneg ?_ (integrable_const _) ?_
    · change ∀ᵐ ξ ∂P.restrict B, 0 ≤ criticalPositiveWalkWeight (walkPositions 0 ξ n)
      rw [ae_restrict_iff' hB]
      exact ae_of_all _ fun ξ hξ => by
        have hn : 0 ≤ walkPositions 0 ξ n := by
          by_cases hn : n = 0
          · simp [hn, walkPositions_zero]
          · exact hξ.2 n le_rfl (by omega)
        rw [hw _ hn]
        positivity
    · change ∀ᵐ ξ ∂P.restrict B,
        criticalPositiveWalkWeight (walkPositions 0 ξ n) ≤ 1 + r * a
      rw [ae_restrict_iff' hB]
      exact ae_of_all _ fun ξ hξ => by
        have hn : 0 ≤ walkPositions 0 ξ n := by
          by_cases hn : n = 0
          · simp [hn, walkPositions_zero]
          · exact hξ.2 n le_rfl (by omega)
        rw [hw _ hn]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hξ.1.2.1 hr) 1
  have h := ENNReal.ofReal_le_ofReal hbound
  rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_mul (by positivity), Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)] at h


private theorem minimumSurvival_antitone (a : ℝ) : Antitone (minimumSurvival · a) :=
  fun _ _ hmn _ h k hk => h k (hk.trans hmn)

private theorem tendsto_minimumSurvival_ordinary
    (hnegative : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      ∃ n, walkPositions 0 ξ n < 0) :
    Tendsto (fun n => (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
      (walkPositions 0 ⁻¹' minimumSurvival n 0)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  let A := fun n => walkPositions 0 ⁻¹' minimumSurvival n 0
  have hz : (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)) (⋂ n, A n) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hnegative] with ξ hξ
    obtain ⟨n, hn⟩ := hξ
    intro ha
    have hs : walkPositions 0 ξ ∈ minimumSurvival n 0 := Set.mem_iInter.mp ha n
    have hn1 : 1 ≤ n := by
      by_contra! hn1
      have hn0 : n = 0 := by omega
      simp [hn0, walkPositions_zero] at hn
    exact (not_lt_of_ge (hs n le_rfl hn1)) hn
  have hlim := tendsto_measure_iInter_atTop
    (μ := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw))
    (s := A) (fun n => (hwalk (measurableSet_minimumSurvival n 0)).nullMeasurableSet)
    (fun _ _ h => Set.preimage_mono (minimumSurvival_antitone 0 h)) ⟨0, measure_ne_top _ _⟩
  exact hz ▸ hlim

private theorem ae_positiveWalk_tendsto_atTop_of_negative {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r : ℝ} (hr : 0 ≤ r)
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y)
    (hnegative : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      ∃ n, walkPositions 0 ξ n < 0) :
    ∀ᵐ S ∂Q.map (walkPositions 0), Tendsto S atTop atTop := by
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let M := Q.map (walkPositions 0)
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure Q := hQ.1
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  have hlevels (a : ℕ) : ∀ᵐ S ∂M, ∃ m : ℕ, ∀ n ≥ m, (a : ℝ) < S n := by
    let B (m : ℕ) := {S : ℕ → ℝ | ∃ n, m ≤ n ∧ S n ≤ (a : ℝ)}
    have hbound (m : ℕ) : M (B m) ≤ ENNReal.ofReal (1 + r * (a : ℝ)) *
        P (walkPositions 0 ⁻¹' minimumSurvival m 0) := by
      let A (n : ℕ) := minimumFirstLateHit (a : ℝ) m n
      let D (n : ℕ) := walkPositions 0 ⁻¹' (A n ∩ minimumSurvival n 0)
      have hD (n : ℕ) : MeasurableSet (D n) :=
        hwalk ((measurableSet_minimumFirstLateHit _ _ _).inter
          (measurableSet_minimumSurvival n 0))
      have hdis : Pairwise (Disjoint on D) := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro ξ hi hj
        exact Set.disjoint_left.mp (minimumFirstLateHit_disjoint (a : ℝ) m hij) hi.1 hj.1
      change M {S | ∃ n, m ≤ n ∧ S n ≤ (a : ℝ)} ≤ _
      rw [← iUnion_minimumFirstLateHit, measure_iUnion
        (minimumFirstLateHit_disjoint (a : ℝ) m) (measurableSet_minimumFirstLateHit _ _)]
      calc
        (∑' n, M (A n)) ≤ ∑' n, ENNReal.ofReal (1 + r * (a : ℝ)) * P (D n) :=
          ENNReal.tsum_le_tsum fun n => minimumFirstLateHit_mass_le hQ hr (by positivity) hw m n
        _ = ENNReal.ofReal (1 + r * (a : ℝ)) * P (⋃ n, D n) := by
          rw [measure_iUnion hdis hD, ENNReal.tsum_mul_left]
        _ ≤ _ := by
          gcongr
          intro ξ hξ
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hξ
          exact minimumSurvival_antitone 0 hn.1.1 hn.2
    have hz : M (⋂ m, B m) = 0 := by
      have hle (m : ℕ) : M (⋂ m, B m) ≤
          ENNReal.ofReal (1 + r * (a : ℝ)) * P (walkPositions 0 ⁻¹' minimumSurvival m 0) :=
        (measure_mono (Set.iInter_subset B m)).trans (hbound m)
      have hlim := ENNReal.Tendsto.const_mul (tendsto_minimumSurvival_ordinary hnegative)
        (a := ENNReal.ofReal (1 + r * (a : ℝ))) (Or.inr ENNReal.ofReal_ne_top)
      have hlim' : Tendsto (fun m => ENNReal.ofReal (1 + r * (a : ℝ)) *
          P (walkPositions 0 ⁻¹' minimumSurvival m 0)) atTop (𝓝 0) := by
        simpa using hlim
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim'
        (Eventually.of_forall hle)) bot_le
    rw [measure_eq_zero_iff_ae_notMem] at hz
    filter_upwards [hz] with S hS
    have hsome : ∃ m, S ∉ B m := by simpa only [Set.mem_iInter, not_forall] using hS
    obtain ⟨m, hm⟩ := hsome
    exact ⟨m, fun n hn => lt_of_not_ge fun ha => hm ⟨n, hn, ha⟩⟩
  filter_upwards [ae_all_iff.2 hlevels] with S hS
  apply tendsto_atTop.2
  intro a
  obtain ⟨k, hk⟩ := exists_nat_gt a
  obtain ⟨m, hm⟩ := hS k
  exact eventually_atTop.2 ⟨m, fun n hn => hk.le.trans (hm n hn).le⟩


private def splitMinimumSteps (ξ : ℕ → ℝ) : ℝ × (ℕ → ℝ) :=
  (ξ 0, fun n => ξ (n + 1))

private def joinMinimumSteps (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | n + 1 => p.2 n

private theorem measurable_splitMinimumSteps : Measurable splitMinimumSteps :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun n => measurable_pi_apply (n + 1))

private theorem measurable_joinMinimumSteps : Measurable joinMinimumSteps := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

private theorem join_splitMinimumSteps (ξ : ℕ → ℝ) :
    joinMinimumSteps (splitMinimumSteps ξ) = ξ := by
  funext n
  cases n <;> rfl

private theorem splitMinimumSteps_law (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : ℕ => ν)).map splitMinimumSteps =
      ν.prod (Measure.infinitePi (fun _ : ℕ => ν)) := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let S : Set ℕ := {0}
  let T := Set.range Nat.succ
  have hdis : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro _ rfl ⟨n, hn⟩
    omega
  have hi : iIndepFun (fun (i : ℕ) (ξ : ℕ → ℝ) => ξ i) P :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have h := hi.indepFun_set S T hdis (fun i => measurable_pi_apply i)
  have hsplit : IndepFun (fun ξ : ℕ → ℝ => ξ 0) (fun ξ n => ξ (n + 1)) P := by
    exact h.comp (measurable_pi_apply (⟨0, rfl⟩ : S))
      (Measurable.of_eval fun n => measurable_pi_apply (⟨n + 1, n, rfl⟩ : T))
  have hh := hsplit.map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable
    (Measurable.of_eval fun n => measurable_pi_apply (n + 1)).aemeasurable
  change P.map splitMinimumSteps = _ at hh
  rw [hh, Measure.infinitePi_map_eval,
    Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

private theorem doubleExp_positive_restrict {ν : Measure ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c)
    (hd : ν = volume.withDensity (fun z : ℝ => ENNReal.ofReal (c * Real.exp (-r * |z|)))) :
    ν.restrict (Ici 0) = ENNReal.ofReal (c / r) • expMeasure r := by
  rw [hd, restrict_withDensity measurableSet_Ici, ← withDensity_indicator measurableSet_Ici]
  change volume.withDensity ((Ici (0 : ℝ)).indicator _) =
    ENNReal.ofReal (c / r) • volume.withDensity (exponentialPDF r)
  rw [← withDensity_smul _ (BGW.Probability.measurable_exponentialPDF r)]
  congr 1
  funext z
  by_cases hz : 0 ≤ z
  · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr hz), abs_of_nonneg hz, Pi.smul_apply,
      smul_eq_mul, exponentialPDF_of_nonneg hz]
    rw [← ENNReal.ofReal_mul (div_nonneg hc hr.le)]
    congr 1
    rw [show c / r * (r * Real.exp (-(r * z))) = c * Real.exp (-r * z) by
      rw [neg_mul]
      field_simp]
  · simp [Set.indicator_of_notMem (show z ∉ Ici (0 : ℝ) from hz),
      exponentialPDF_of_neg (lt_of_not_ge hz)]

private theorem doubleExp_positive_shift {ν : Measure ℝ} {r c a : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hd : ν = volume.withDensity (fun z : ℝ => ENNReal.ofReal (c * Real.exp (-r * |z|)))) :
    (ν.restrict (Ici a)).map (fun z => z - a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • ν.restrict (Ici 0) := by
  let _ : NullSingletonClass (expMeasure r) :=
    nullSingletonClass_withDensity (exponentialPDF r)
  rw [← Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr ha),
    doubleExp_positive_restrict hr hc hd, Measure.restrict_smul,
    Measure.map_smul _ (measurable_sub_const a).aemeasurable,
    ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := expMeasure r)),
    BGW.Probability.exponential_residual_law hr ha, smul_comm]

private def shiftMinimumSteps (a : ℝ) (ξ : ℕ → ℝ) : ℕ → ℝ :=
  joinMinimumSteps (ξ 0 - a, fun n => ξ (n + 1))

private theorem measurable_shiftMinimumSteps (a : ℝ) : Measurable (shiftMinimumSteps a) :=
  measurable_joinMinimumSteps.comp
    (((measurable_pi_apply (X := fun _ : ℕ => ℝ) 0).sub_const a).prodMk
      (Measurable.of_eval fun n => measurable_pi_apply (n + 1)))

private theorem shiftMinimumSteps_law {ν : Measure ℝ} [IsProbabilityMeasure ν] {r c a : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hd : ν = volume.withDensity (fun z : ℝ => ENNReal.ofReal (c * Real.exp (-r * |z|)))) :
    let P := Measure.infinitePi (fun _ : ℕ => ν)
    (P.restrict {ξ | a ≤ ξ 0}).map (shiftMinimumSteps a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • P.restrict {ξ | 0 ≤ ξ 0} := by
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  have hsplit (b : ℝ) : (P.restrict {ξ | b ≤ ξ 0}).map splitMinimumSteps =
      (ν.restrict (Ici b)).prod P := by
    have hpre : splitMinimumSteps ⁻¹' (Ici b ×ˢ (univ : Set (ℕ → ℝ))) =
        {ξ | b ≤ ξ 0} := by ext; simp [splitMinimumSteps]
    rw [← hpre]
    rw [← Measure.restrict_map measurable_splitMinimumSteps
      (measurableSet_Ici.prod MeasurableSet.univ), splitMinimumSteps_law,
      ← Measure.restrict_prod_eq_prod_univ]
  let shift : ℝ × (ℕ → ℝ) → ℝ × (ℕ → ℝ) := Prod.map (fun z => z - a) id
  have hs : Measurable shift := (measurable_sub_const a).prodMap measurable_id
  change (P.restrict {ξ | a ≤ ξ 0}).map
    (joinMinimumSteps ∘ shift ∘ splitMinimumSteps) = _
  rw [← Measure.map_map measurable_joinMinimumSteps (hs.comp measurable_splitMinimumSteps),
    ← Measure.map_map hs measurable_splitMinimumSteps, hsplit a, ← Measure.map_prod_map
      _ _ (measurable_sub_const a) measurable_id, Measure.map_id,
    doubleExp_positive_shift hr hc ha hd, Measure.prod_smul_left,
    Measure.map_smul _ measurable_joinMinimumSteps.aemeasurable,
    ← hsplit 0, Measure.map_map measurable_joinMinimumSteps measurable_splitMinimumSteps]
  simp only [Function.comp_def, join_splitMinimumSteps]
  rw [show (fun ξ : ℕ → ℝ => ξ) = id from rfl, Measure.map_id]

private theorem walkPositions_shiftMinimumSteps (a : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions 0 (shiftMinimumSteps a ξ) (n + 1) = walkPositions 0 ξ (n + 1) - a := by
  induction n with
  | zero => simp [shiftMinimumSteps, joinMinimumSteps]
  | succ n ih =>
    rw [walkPositions_succ 0 (shiftMinimumSteps a ξ) (n + 1),
      walkPositions_succ 0 ξ (n + 1), ih]
    change walkPositions 0 ξ (n + 1) - a + ξ (n + 1) =
      walkPositions 0 ξ (n + 1) + ξ (n + 1) - a
    ring


private theorem minimumSurvival_mass {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y) (n : ℕ) :
    (Q.map (walkPositions 0)).real (minimumSurvival n a) =
      ∫ ξ in walkPositions 0 ⁻¹' minimumSurvival n a, 1 + r * walkPositions 0 ξ n
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  have hw0 : criticalPositiveWalkWeight 0 = 1 := by simp [hw 0 le_rfl]
  rw [minimum_prefix_mass_of_agreement hQ hw0 n (measurableSet_minimumSurvival n a) (by
    intro S T h
    exact ⟨fun hs k hk hk1 => h k hk ▸ hs k hk hk1,
      fun hs k hk hk1 => (h k hk).symm ▸ hs k hk hk1⟩)]
  have hsub : minimumSurvival n a ⊆ minimumSurvival n 0 :=
    fun _ hs k hk hk1 => ha.trans (hs k hk hk1)
  rw [Set.inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun (hwalk (measurableSet_minimumSurvival n a))
  intro ξ hξ
  apply hw
  by_cases hn : n = 0
  · simp [hn, walkPositions_zero]
  · exact ha.trans (hξ n le_rfl (by omega))

private theorem minimumSurvival_mass_zero {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r : ℝ}
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y) (n : ℕ) :
    ∫ ξ in walkPositions 0 ⁻¹' minimumSurvival n 0, (1 + r * walkPositions 0 ξ n)
        ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) = 1 := by
  let _ : IsProbabilityMeasure Q := hQ.1
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  let _ : IsProbabilityMeasure (Q.map (walkPositions 0)) :=
    (Measure.isProbabilityMeasure_map_iff hwalk.aemeasurable).2 hQ.1
  have hw0 : criticalPositiveWalkWeight 0 = 1 := by simp [hw 0 le_rfl]
  have hmass := minimum_prefix_mass_of_agreement hQ hw0 n MeasurableSet.univ
    (fun _ _ _ => iff_of_true (Set.mem_univ _) (Set.mem_univ _))
  rw [Measure.real, measure_univ, ENNReal.toReal_one, Set.univ_inter] at hmass
  rw [← minimumSurvival_mass hQ le_rfl hw n, minimum_prefix_mass_of_agreement
    hQ hw0 n (measurableSet_minimumSurvival n 0) (by
      intro S T h
      exact ⟨fun hs k hk hk1 => h k hk ▸ hs k hk hk1,
        fun hs k hk hk1 => (h k hk).symm ▸ hs k hk hk1⟩), Set.inter_self]
  exact hmass.symm

private theorem minimumSurvival_mass_shift {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r c a : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y)
    (hd : criticalBinaryStepLaw =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (c * Real.exp (-r * |z|)))) (n : ℕ) :
    (Q.map (walkPositions 0)).real (minimumSurvival (n + 1) a) =
      Real.exp (-(r * a)) *
        (1 + r * a * (Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)).real
          (walkPositions 0 ⁻¹' minimumSurvival (n + 1) 0)) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let A (b : ℝ) := walkPositions 0 ⁻¹' minimumSurvival (n + 1) b
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  have hA (b : ℝ) : MeasurableSet (A b) := hwalk (measurableSet_minimumSurvival _ _)
  have hhead (b : ℝ) : A b ⊆ {ξ | b ≤ ξ 0} := by
    intro ξ hξ
    have h := hξ 1 (by omega) le_rfl
    simpa [walkPositions_succ] using h
  have hpre : shiftMinimumSteps a ⁻¹' A 0 ∩ {ξ | a ≤ ξ 0} = A a := by
    ext ξ
    constructor
    · rintro ⟨h, _⟩ k hk hk1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hstep : 0 ≤ walkPositions 0 (shiftMinimumSteps a ξ) (j + 1) := h _ hk hk1
      rwa [walkPositions_shiftMinimumSteps, sub_nonneg] at hstep
    · intro h
      refine ⟨fun k hk hk1 => ?_, hhead a h⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [walkPositions_shiftMinimumSteps]
      exact sub_nonneg.mpr (h _ hk hk1)
  have hm := measurable_shiftMinimumSteps a
  have hmeasure : (P.restrict (A a)).map (shiftMinimumSteps a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • P.restrict (A 0) := by
    rw [← hpre, ← Measure.restrict_restrict (hm (hA 0)), ← Measure.restrict_map hm (hA 0),
      shiftMinimumSteps_law hr hc ha hd, Measure.restrict_smul,
      Measure.restrict_restrict_of_subset (hhead 0)]
  have h0 := minimumSurvival_mass_zero hQ hw (n + 1)
  have hi : Integrable (fun ξ => 1 + r * walkPositions 0 ξ (n + 1)) (P.restrict (A 0)) := by
    by_contra h
    exact one_ne_zero (h0.symm.trans (integral_undef h))
  have hfun : Measurable (fun ξ => 1 + r * walkPositions 0 ξ (n + 1) + r * a) := by
    fun_prop (disch := exact measurable_walkPositions _ _)
  rw [minimumSurvival_mass hQ ha hw]
  change (∫ ξ in A a, (1 + r * walkPositions 0 ξ (n + 1)) ∂P) = _
  calc
    _ = ∫ ξ in A a, (1 + r * walkPositions 0 (shiftMinimumSteps a ξ) (n + 1) + r * a) ∂P := by
      apply integral_congr_ae (ae_of_all _ fun ξ => ?_)
      rw [walkPositions_shiftMinimumSteps]
      ring
    _ = _ := by
      rw [← integral_map hm.aemeasurable hfun.aestronglyMeasurable, hmeasure,
        integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul,
        integral_add hi (integrable_const _), h0, integral_const, smul_eq_mul,
        Measure.real, Measure.restrict_apply_univ]
      rw [mul_comm (P (A 0)).toReal]
      rfl


private theorem bddAbove_weakRecordSet_of_tendsto {S : ℕ → ℝ}
    (hS : Tendsto S atTop atTop) : BddAbove (weakRecordSet S) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (tendsto_atTop.1 hS (S 1 + 1))
  refine ⟨n, fun k hk => ?_⟩
  by_contra! hkn
  linarith [hn k hkn.le, hk.2 1 le_rfl hk.1]

private theorem lastMinimum_preimage_Ici {S : ℕ → ℝ}
    (hS : Tendsto S atTop atTop) (a : ℝ) :
    criticalLastNewMinimumHeight S ∈ Ici a ↔ ∀ k : ℕ, 1 ≤ k → a ≤ S k := by
  have hbounded := bddAbove_weakRecordSet_of_tendsto hS
  have hlast : binaryReverseExit_lastNewMinimumTime S ∈ weakRecordSet S :=
    Nat.sSup_mem (weakRecordSet_nonempty S) hbounded
  exact ⟨fun h k hk => h.trans (last_minimum_le_all_of_bdd S hbounded k hk),
    fun h => h _ hlast.1⟩

private theorem map_lastMinimum_eq_expMeasure {Q : Measure (ℕ → ℝ)}
    (hQ : IsCriticalPositiveWalkTransform Q 0) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hw : ∀ y : ℝ, 0 ≤ y → criticalPositiveWalkWeight y = 1 + r * y)
    (hd : criticalBinaryStepLaw =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal (c * Real.exp (-r * |z|))))
    (hnegative : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      ∃ n, walkPositions 0 ξ n < 0) :
    (Q.map (walkPositions 0)).map criticalLastNewMinimumHeight = expMeasure r := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let _ : NullSingletonClass (expMeasure r) := nullSingletonClass_withDensity (exponentialPDF r)
  let _ : IsProbabilityMeasure Q := hQ.1
  let M := Q.map (walkPositions 0)
  let P := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let H := M.map criticalLastNewMinimumHeight
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun k => measurable_walkPositions 0 k
  let _ : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hwalk.aemeasurable).2 hQ.1
  let _ : IsProbabilityMeasure H :=
    (Measure.isProbabilityMeasure_map_iff
      measurable_criticalLastNewMinimumHeight.aemeasurable).2 inferInstance
  have hpos (a : ℝ) (ha : 0 ≤ a) : H (Ici a) = ENNReal.ofReal (Real.exp (-(r * a))) := by
    let A (n : ℕ) := minimumSurvival (n + 1) a
    have hset : criticalLastNewMinimumHeight ⁻¹' Ici a =ᵐ[M] ⋂ n, A n := by
      filter_upwards [ae_positiveWalk_tendsto_atTop_of_negative hQ hr.le hw hnegative] with S hS
      change (criticalLastNewMinimumHeight S ∈ Ici a) = (S ∈ ⋂ n, A n)
      apply propext
      rw [lastMinimum_preimage_Ici hS, Set.mem_iInter]
      exact ⟨fun h n k _ hk => h k hk, fun h k hk => h k k (by omega) hk⟩
    have hM := tendsto_measure_iInter_atTop (μ := M) (s := A)
      (fun n => (measurableSet_minimumSurvival (n + 1) a).nullMeasurableSet)
      (fun _ _ h => minimumSurvival_antitone a (Nat.succ_le_succ h))
      ⟨0, measure_ne_top _ _⟩
    have hMreal : Tendsto (fun n => M.real (A n)) atTop (𝓝 (M.real (⋂ n, A n))) :=
      (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hM
    have hP := (tendsto_minimumSurvival_ordinary hnegative).comp (tendsto_add_atTop_nat 1)
    have hPreal : Tendsto (fun n => P.real (walkPositions 0 ⁻¹' minimumSurvival (n + 1) 0))
        atTop (𝓝 0) := by
      simpa only [ENNReal.toReal_zero, Function.comp_def, P, Measure.real] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
    have heq : M.real (⋂ n, A n) = Real.exp (-(r * a)) := by
      refine tendsto_nhds_unique hMreal ?_
      simp_rw [A, M, minimumSurvival_mass_shift hQ hr hc ha hw hd]
      simpa only [mul_zero, add_zero, mul_one] using
        (tendsto_const_nhds (x := Real.exp (-(r * a)))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add (hPreal.const_mul (r * a)))
    change M.map criticalLastNewMinimumHeight (Ici a) = _
    rw [Measure.map_apply measurable_criticalLastNewMinimumHeight measurableSet_Ici,
      measure_congr hset, ← heq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hExp (a : ℝ) (ha : 0 ≤ a) :
      expMeasure r (Ici a) = ENNReal.ofReal (Real.exp (-(r * a))) := by
    rw [← measure_congr Ioi_ae_eq_Ici, BGW.Probability.expMeasure_Ioi_of_nonneg hr ha]
  change H = expMeasure r
  apply Measure.ext_of_Ici
  intro a
  by_cases ha : 0 ≤ a
  · rw [hpos a ha, hExp a ha]
  · have hmono : Ici (0 : ℝ) ⊆ Ici a := Ici_subset_Ici.mpr (le_of_not_ge ha)
    have hH0 : H (Ici 0) = 1 := by simpa using hpos 0 le_rfl
    have hE0 : expMeasure r (Ici 0) = 1 := by simpa using hExp 0 le_rfl
    have hHa : H (Ici a) = 1 :=
      le_antisymm (prob_le_one) (hH0 ▸ measure_mono hmono)
    have hEa : expMeasure r (Ici a) = 1 :=
      le_antisymm (prob_le_one) (hE0 ▸ measure_mono hmono)
    rw [hHa, hEa]


private theorem binary_density :
    criticalBinaryStepLaw = volume.withDensity (fun u : ℝ => ENNReal.ofReal
      (sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal / (1 + sharedShiftCriticalRate 2) *
        Real.exp (-(1 + sharedShiftCriticalRate 2) * |u| / 2))) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hm]
    norm_num
  simpa only [binaryReverseExit_criticalBinaryStepLaw_eq, sharedShiftCriticalBinaryLaw, hm] using
    tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hmean

private theorem binaryReverseExit_ascendingHeight_law :
    (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw).map H =
      expMeasure ((1 + sharedShiftCriticalRate 2) / 2) := by
  let μ : Measure ℕ := Measure.dirac 2
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw)
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  let U : (ℕ → ℝ) → ℝ := fun ξ => firstNegativeUndershoot (walkPositions 0 ξ)
  let N : (ℕ → ℝ) → (ℕ → ℝ) := fun ξ n => -ξ n
  have hmean : offspringMean μ = 2 := by simp [μ, offspringMean]
  have hm : 1 < (offspringMean μ).toReal := by simp [hmean]
  have hPi : P.map N = P := binaryReverseExit_infinitePi_map_neg
  have hpath (ξ : ℕ → ℝ) : walkPositions 0 (N ξ) = fun n => -walkPositions 0 ξ n :=
    binaryReverseExit_walkPositions_neg ξ
  have hfirst (ξ : ℕ → ℝ) : firstNegative (walkPositions 0 (N ξ)) =
      binaryReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) := by
    exact binaryReverseExit_firstNegative_neg ξ
  have hU (ξ : ℕ → ℝ) : H ξ = U (N ξ) := by
    by_cases hτ : binaryReverseExit_firstStrictAbove 0 (walkPositions 0 ξ) = ⊤
    · have hn : firstNegative (walkPositions 0 (N ξ)) = ⊤ := (hfirst ξ).trans hτ
      simp [H, binaryReverseExit_pathStrictAboveOvershoot, hτ, hn, U,
        firstNegativeUndershoot_eq_zero_of_eq_top]
    · have hn : firstNegative (walkPositions 0 (N ξ)) ≠ ⊤ := by
        rw [hfirst]
        exact hτ
      simp only [H, binaryReverseExit_pathStrictAboveOvershoot, hτ,
        ↓reduceIte, U, firstNegativeUndershoot_of_ne_top hn]
      rw [hfirst, hpath]
      simp only [sub_zero, neg_neg]
  have hNU : P.map U = expMeasure a := by
    have h := map_firstNegativeUndershoot_sharedShiftCritical μ hm (le_refl 0)
    simpa only [binaryReverseExit_criticalBinaryStepLaw_eq, sharedShiftCriticalBinaryLaw,
      hmean, a, μ, U, P] using h
  have hmap : P.map H = expMeasure a := by
    calc
      P.map H = P.map (U ∘ N) := by
        apply Measure.map_congr
        exact ae_of_all _ hU
      _ = (P.map N).map U := (Measure.map_map
        (measurable_firstNegativeUndershoot_walkPositions 0)
        (Measurable.of_eval fun n => (measurable_pi_apply n).neg)).symm
      _ = P.map U := by rw [hPi]
      _ = expMeasure a := hNU
  exact hmap

private theorem binaryReverseExit_integral_lastMinimum (hH : Measurable H) :
    ∫ S, criticalLastNewMinimumHeight S ∂
        (criticalZeroStartPositiveWalkLaw.map (walkPositions 0)) =
      ∫ ξ, H ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw) := by
  let r := (1 + sharedShiftCriticalRate 2) / 2
  let c := sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal / (1 + sharedShiftCriticalRate 2)
  have hrate : 0 < sharedShiftCriticalRate (2 : ℝ≥0∞) :=
    sharedShiftCriticalRate_pos (by norm_num)
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : criticalBinaryStepLaw = volume.withDensity (fun z : ℝ =>
      ENNReal.ofReal (c * Real.exp (-r * |z|))) := by
    rw [binary_density]
    congr 1
    funext z
    dsimp only [c, r]
    congr 2
    ring_nf
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    rw [hm]
    norm_num
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hw (y : ℝ) (hy : 0 ≤ y) : criticalPositiveWalkWeight y = 1 + r * y := by
    rw [binaryReverseExit_positiveWalkWeight_eq, ite_eq_left hy]
    dsimp only [r]
    ring
  have hnegative : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      ∃ n, walkPositions 0 ξ n < 0 := by
    have h := critical_firstNegative_ne_top_ae (Measure.dirac (2 : ℕ)) hmean (le_refl 0)
    dsimp only at h
    simp only [hm] at h
    change ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => criticalBinaryStepLaw),
      firstNegative (walkPositions 0 ξ) ≠ ⊤ at h
    filter_upwards [h] with ξ hξ
    exact ⟨_, MeasureTheory.hittingAfter_mem_set_of_ne_top hξ⟩
  have hlast := map_lastMinimum_eq_expMeasure
    isCriticalPositiveWalkTransform_zeroStart hr hc hw hd hnegative
  calc
    _ = ∫ z : ℝ, z ∂expMeasure r := by
      rw [← hlast]
      exact (integral_map measurable_criticalLastNewMinimumHeight.aemeasurable
        measurable_id.aestronglyMeasurable).symm
    _ = _ := by
      rw [← binaryReverseExit_ascendingHeight_law]
      exact integral_map hH.aemeasurable measurable_id.aestronglyMeasurable

end BGW.BranchingRandomWalk
