/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import BGW.StableTrees.DiscreteForestCylinder
import BGW.StableTrees.DiscreteForestRestart
import BGW.StableTrees.Scalar.ForestBounds

/-!
# First weak return and its height

Finite reversal turns occupation before a weak ascending return into a downward
first passage. The independent exit step gives the ladder-height atoms, whose
sum is one for a critical offspring law.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
open BGW.StableTrees BGW.StableTrees.DiscreteForest

namespace BGW.Multitype.TwoType

private theorem firstLadderTime_eq_sInf {x : ℕ → ℤ} (hx : x 0 = 0) :
    firstLadderTime x = sInf {k | 0 < k ∧ 0 ≤ x k} := by
  let S : Set ℕ := {k | 0 < k ∧ 0 ≤ x k}
  let T : Set ℕ := {k | 0 < k ∧ x k = pathMaximum x k}
  have hsub : T ⊆ S := by
    intro k hk
    refine ⟨hk.1, ?_⟩
    rw [← hx, hk.2]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp))
  change sInf T = sInf S
  by_cases hS : S.Nonempty
  · have hmin := Nat.sInf_mem hS
    have hT : sInf S ∈ T := by
      refine ⟨hmin.1, le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp)))
        (Finset.max'_le _ _ _ ?_)⟩
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj' : j ≤ sInf S := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hj' with rfl | hlt
      · exact le_rfl
      · by_cases hz : j = 0
        · simpa only [hz, hx] using hmin.2
        · have hneg : x j < 0 := by
            by_contra hn
            exact (not_le_of_gt hlt) (Nat.sInf_le (show j ∈ S from
              ⟨Nat.pos_of_ne_zero hz, le_of_not_gt hn⟩))
          exact hneg.le.trans hmin.2
    exact le_antisymm (Nat.sInf_le hT) (Nat.sInf_le (hsub (Nat.sInf_mem ⟨_, hT⟩)))
  · have hT : T = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun h => hS (h.mono hsub))
    rw [hT, Set.not_nonempty_iff_eq_empty.mp hS]

/-- The sequence reversed at `k`: `i ↦ ω (k-1-i)` for `i < k`, unchanged afterwards. -/
private def revSeq (k : ℕ) (ω : ℕ → ℕ) : ℕ → ℕ := fun i => if i < k then ω (k - 1 - i) else ω i

/-- One step of the walk: `W_{n+1} = W_n + ω_n - 1`. -/
private theorem walk_succ_eq (ω : ℕ → ℕ) (n : ℕ) :
    walk ω (n + 1) = walk ω n + (ω n : ℤ) - 1 := by
  simp only [walk, Finset.sum_range_succ]
  ring

/-- Agreement of the first `n` offspring coordinates determines the walk through time `n`. -/
private theorem walk_eq_of_agree {ω ξ : ℕ → ℕ} {n : ℕ}
    (he : ∀ i < n, ω i = ξ i) {u : ℕ} (hu : u ≤ n) : walk ω u = walk ξ u := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [he i (by have := Finset.mem_range.mp hi; omega)]

private def revIndex (k i : ℕ) : ℕ := if i < k then k - 1 - i else i

private theorem revIndex_involutive (k : ℕ) : Function.Involutive (revIndex k) := by
  intro i
  unfold revIndex
  split_ifs <;> omega

/-- Reversal of a finite prefix is measurable. -/
private theorem measurable_revSeq (k : ℕ) : Measurable (revSeq k) := by
  apply Measurable.of_eval
  intro i
  unfold revSeq
  split_ifs <;> exact measurable_pi_apply _

/-- Exchangeability: reversing the first `k` coordinates preserves the iid law. -/
private theorem map_revSeq_offspringSeqLaw (μ : PMF ℕ) (k : ℕ) :
    ((offspringSeqLaw μ : ProbabilityMeasure (ℕ → ℕ)) : Measure (ℕ → ℕ)).map (revSeq k) =
      ((offspringSeqLaw μ : ProbabilityMeasure (ℕ → ℕ)) : Measure (ℕ → ℕ)) := by
  have he : revSeq k = (fun (ω : ℕ → ℕ) i => ω (revIndex k i)) := by
    funext ω i
    unfold revSeq revIndex
    split_ifs <;> rfl
  rw [he]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => μ.toMeasure) (revIndex_involutive k).injective

/-- `walk (revSeq k ω) u = W_k - W_{k-u}` for `u ≤ k`. -/
private theorem walk_revSeq (ω : ℕ → ℕ) {k u : ℕ} (hu : u ≤ k) :
    walk (revSeq k ω) u = walk ω k - walk ω (k - u) := by
  induction u with
  | zero => simp [walk]
  | succ u ih =>
    rw [walk_succ_eq, ih (by omega)]
    have he := walk_succ_eq ω (k - (u + 1))
    have hk : k - (u + 1) + 1 = k - u := by omega
    rw [hk] at he
    have hu' : u < k := by omega
    simp only [revSeq, ite_eq_left hu']
    have hi : k - 1 - u = k - (u + 1) := by omega
    rw [hi]
    omega

/-- First passage to `-j` at time `r`, expressed without a totalized hitting time. -/
private def forestHit (j r : ℕ) : Set (ℕ → ℕ) :=
  {ω | walk ω r = -(j : ℤ) ∧ ∀ i < r, -(j : ℤ) < walk ω i}

/-- The first-passage event is a finite count-vector forest-code cylinder. -/
private theorem forestHit_eq_preimage (j r : ℕ) :
    forestHit j r = (fun ω (i : Fin r) => ω i) ⁻¹'
      {a | IsForestCode j (BGW.stepWord a)} := by
  ext ω
  change (walk ω r = -(j : ℤ) ∧ ∀ i < r, -(j : ℤ) < walk ω i) ↔
    IsForestCode j (BGW.stepWord (fun i : Fin r => ω i))
  rw [stepWord_initial]
  have hsum (i : ℕ) (hi : i ≤ r) :
      (((seqPrefix r ω).map (fun d : ℕ => (d : ℤ) - 1)).take i).sum = walk ω i := by
    rw [← List.map_take, take_seqPrefix r i ω hi, sum_seqPrefix]
  constructor
  · rintro ⟨he, hpre⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hx
      omega
    · rwa [sum_seqPrefix]
    · intro i hi
      have hir : i < r := by simpa [seqPrefix] using hi
      rw [hsum i hir.le]
      exact hpre i hir
  · rintro ⟨_, he, hpre⟩
    refine ⟨?_, fun i hi => ?_⟩
    · rwa [sum_seqPrefix] at he
    · have h := hpre i (by simpa [seqPrefix] using hi)
      rwa [hsum i hi.le] at h

/-- First passage is a measurable finite cylinder. -/
private theorem measurableSet_forestHit (j r : ℕ) : MeasurableSet (forestHit j r) := by
  rw [forestHit_eq_preimage]
  exact (Set.to_countable _).measurableSet.preimage (by fun_prop)

private theorem forestCode_tsum (p : ℕ → ℝ≥0∞) (j r : ℕ) :
    (∑' x : List ℤ, Set.indicator {x | IsForestCode j x ∧ x.length = r}
      (BGW.walkWeight p) x) =
    ∑' a : Fin r → ℕ, Set.indicator {a | IsForestCode j (BGW.stepWord a)}
      (fun a => ∏ i, p (a i)) a := by
  have hrange : Function.support
      (Set.indicator {x : List ℤ | IsForestCode j x ∧ x.length = r} (BGW.walkWeight p)) ⊆
      Set.range (BGW.stepWord (n := r)) := by
    intro x hx
    by_contra hr
    apply hx
    have hnot : x ∉ {x : List ℤ | IsForestCode j x ∧ x.length = r} := fun h =>
      hr (BGW.exists_stepWord_eq_of_entries h.2 h.1.1)
    exact Set.indicator_of_notMem hnot _
  rw [← BGW.stepWord_injective.tsum_eq hrange]
  apply tsum_congr
  intro a
  by_cases ha : IsForestCode j (BGW.stepWord a)
  · rw [Set.indicator_of_mem (show BGW.stepWord a ∈
      {x | IsForestCode j x ∧ x.length = r} from ⟨ha, by simp [BGW.stepWord]⟩),
      Set.indicator_of_mem (show a ∈ {a | IsForestCode j (BGW.stepWord a)} from ha),
      BGW.walkWeight_stepWord]
  · rw [Set.indicator_of_notMem (show BGW.stepWord a ∉
      {x | IsForestCode j x ∧ x.length = r} from fun h => ha h.1),
      Set.indicator_of_notMem (show a ∉ {a | IsForestCode j (BGW.stepWord a)} from ha)]

/-- The mass of first passage to `-j` is the mass of the corresponding `j`-forest. -/
private theorem forestHit_mass (μ : PMF ℕ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) :
    (offspringSeqLaw μ).toMeasure (forestHit j r) = BGW.forestWeight μ j r := by
  rw [forestHit_eq_preimage, ← Measure.map_apply (by fun_prop)
    (Set.to_countable _).measurableSet, map_offspringSeqLaw_initial,
    BGW.pi_eq_tsum_indicator, BGW.forestWeight_eq_tsum_codes μ hj, forestCode_tsum]
  apply tsum_congr
  intro a
  by_cases ha : IsForestCode j (BGW.stepWord a)
  · simp only [Set.indicator_of_mem (show a ∈ {a | IsForestCode j (BGW.stepWord a)} from ha),
      PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  · simp only [Set.indicator_of_notMem (show a ∉ {a | IsForestCode j (BGW.stepWord a)} from ha)]

/-- Strict negativity at positive times through `n`, before the first weak return. -/
private def NegativePrefix (ω : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ u, 1 ≤ u → u ≤ n → walk ω u < 0

/-- Occupation of gap `y` at time `n` before any weak ascending return. -/
private def negativeLevelEvent (y n : ℕ) : Set (ℕ → ℕ) :=
  {ω | walk ω n = -(y : ℤ) ∧ NegativePrefix ω n}

/-- Negative level occupations are measurable finite-prefix events. -/
private theorem measurableSet_negativeLevelEvent (y n : ℕ) :
    MeasurableSet (negativeLevelEvent y n) := by
  have hm : MeasurableSet {ω | NegativePrefix ω n} := by
    simp only [NegativePrefix, ofPred_forall]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_walk u) measurable_const
  exact (measurableSet_eq_fun (measurable_walk n) measurable_const).inter hm

/-- Finite reversal sends a negative-prefix occupation to a strict downward passage. -/
private theorem negativeLevelEvent_eq_preimage (y n : ℕ) :
    negativeLevelEvent y n = revSeq n ⁻¹' forestHit y n := by
  ext ω
  have hw : walk (revSeq n ω) n = walk ω n := by
    simpa [walk] using walk_revSeq ω (k := n) (u := n) le_rfl
  change (walk ω n = -(y : ℤ) ∧ NegativePrefix ω n) ↔
    (walk (revSeq n ω) n = -(y : ℤ) ∧
      ∀ i < n, -(y : ℤ) < walk (revSeq n ω) i)
  rw [hw]
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, fun i hi => ?_⟩
    rw [walk_revSeq ω hi.le, he]
    have hlt := hn (n - i) (by omega) (by omega)
    omega
  · rintro ⟨he, hn⟩
    refine ⟨he, fun u hu hun => ?_⟩
    have hlt := hn (n - u) (by omega)
    rw [walk_revSeq ω (by omega), Nat.sub_sub_self hun, he] at hlt
    omega

/-- The occupation and downward first-passage events have equal probabilities. -/
private theorem negativeLevelEvent_mass (μ : PMF ℕ) (y n : ℕ) :
    (offspringSeqLaw μ).toMeasure (negativeLevelEvent y n) =
      (offspringSeqLaw μ).toMeasure (forestHit y n) := by
  rw [negativeLevelEvent_eq_preimage, ← Measure.map_apply (measurable_revSeq n)
    (measurableSet_forestHit y n), map_revSeq_offspringSeqLaw]

/-- The expected pre-return occupation of each integer gap is exactly one,
expressed as a nonnegative series without presupposing return finiteness. -/
private theorem tsum_negativeLevelEvent_mass (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (y : ℕ) :
    ∑' n : ℕ, (offspringSeqLaw μ).toMeasure (negativeLevelEvent y n) = 1 := by
  simp_rw [negativeLevelEvent_mass]
  rcases y with _ | y
  · have he (n : ℕ) : forestHit 0 n = if n = 0 then Set.univ else ∅ := by
      split_ifs with hn
      · subst n
        ext ω
        simp [forestHit, walk]
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        have hlt := hω.2 0 (by omega)
        simp [walk] at hlt
    simp [he, apply_ite]
  · simp_rw [forestHit_mass μ (show 1 ≤ y + 1 by omega)]
    exact Scalar.tsum_forestWeight_eq_one hc hne (y + 1)

/-- A negative-level event is determined by the offspring prefix before its time. -/
private theorem preStopped_negativeLevelEvent (y n : ℕ) :
    PreStopped (fun _ => (n : ℕ∞)) (negativeLevelEvent y n) := by
  intro m ω ξ hm he
  have hnm : n = m := ENat.natCast_inj.mp hm
  subst m
  refine ⟨rfl, ?_⟩
  have hw (u : ℕ) (hu : u ≤ n) := walk_eq_of_agree he hu
  change (walk ω n = -(y : ℤ) ∧ NegativePrefix ω n) ↔
    (walk ξ n = -(y : ℤ) ∧ NegativePrefix ξ n)
  simp only [NegativePrefix, hw n le_rfl]
  constructor <;> rintro ⟨heq, hn⟩
  · exact ⟨heq, fun u hu hun => (hw u hun) ▸ hn u hu hun⟩
  · exact ⟨heq, fun u hu hun => (hw u hun).symm ▸ hn u hu hun⟩

/-- The sum of offspring upper tails is exactly the offspring mean. -/
private theorem tsum_offspring_tails (μ : PMF ℕ) (hc : IsCritical μ) :
    ∑' y : ℕ, μ.toMeasure (Set.Ici (y + 1)) = 1 := by
  simp_rw [PMF.toMeasure_apply_eq_tsum, Set.indicator_apply, Set.mem_Ici]
  rw [ENNReal.tsum_comm]
  have he (k : ℕ) : (∑' y : ℕ, if y + 1 ≤ k then μ k else 0) = (k : ℝ≥0∞) * μ k := by
    rw [tsum_eq_sum (s := Finset.range k)]
    · calc
        _ = ∑ _y ∈ Finset.range k, μ k := by
          apply Finset.sum_congr rfl
          intro y hy
          exact ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hy))
        _ = (k : ℝ≥0∞) * μ k := by simp [nsmul_eq_mul]
    · intro y hy
      exact ite_eq_right (by have := Finset.mem_range.not.mp hy; omega)
  simp_rw [he]
  exact hc

private def ladderExit (j y n : ℕ) : Set (ℕ → ℕ) :=
  negativeLevelEvent y n ∩ {ω | ω n = y + j + 1}

private theorem measurableSet_ladderExit (j y n : ℕ) : MeasurableSet (ladderExit j y n) :=
  (measurableSet_negativeLevelEvent y n).inter
    (measurableSet_eq_fun (measurable_pi_apply n) measurable_const)

private theorem ladderExit_walk {ω : ℕ → ℕ} {j y n : ℕ} (he : ω ∈ ladderExit j y n) :
    walk ω (n + 1) = (j : ℤ) := by
  have hs := walk_succ_eq ω n
  have hn := he.1.1
  have hd := he.2
  rw [hd] at hs
  push_cast at hs
  omega

private theorem ladderExit_mass (μ : PMF ℕ) (j y n : ℕ) :
    (offspringSeqLaw μ).toMeasure (ladderExit j y n) =
      (offspringSeqLaw μ).toMeasure (negativeLevelEvent y n) * μ (y + j + 1) := by
  let A : Set (ℕ → ℕ) := {ω | ω 0 = y + j + 1}
  have hN : IsSeqStoppingTime (fun _ : ℕ → ℕ => (n : ℕ∞)) :=
    fun _ _ _ hm _ => ⟨hm, Iff.rfl⟩
  have hfin : ∀ᵐ ω ∂(offspringSeqLaw μ).toMeasure, (n : ℕ∞) ≠ ⊤ := by simp
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hr := stoppedRestart μ (fun _ => (n : ℕ∞)) hN hfin
    (preStopped_negativeLevelEvent y n) hA
  have he : {ω : ℕ → ℕ | ∃ m : ℕ, (n : ℕ∞) = m ∧ shiftSeq m ω ∈ A} =
      {ω | ω n = y + j + 1} := by
    ext ω
    constructor
    · rintro ⟨m, hm, hmem⟩
      have hnm : n = m := ENat.natCast_inj.mp hm
      subst m
      exact hmem
    · intro hmem
      exact ⟨n, rfl, hmem⟩
  have hm : (offspringSeqLaw μ).toMeasure A = μ (y + j + 1) := by
    change (Measure.infinitePi (fun _ : ℕ => μ.toMeasure))
      ((fun ω : ℕ → ℕ => ω 0) ⁻¹' {y + j + 1}) = _
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      Measure.infinitePi_map_eval,
      PMF.toMeasure_apply_singleton μ (y + j + 1) (measurableSet_singleton _)]
  rw [he, hm] at hr
  exact hr

private theorem tsum_shift_pmf (μ : PMF ℕ) (j : ℕ) :
    ∑' y : ℕ, μ (y + j + 1) = μ.toMeasure (Set.Ici (j + 1)) := by
  let e : ℕ ≃ Set.Ici (j + 1) :=
    { toFun := fun n => ⟨n + j + 1, by change j + 1 ≤ n + j + 1; omega⟩
      invFun := fun u => u.val - (j + 1)
      left_inv := fun n => by change n + j + 1 - (j + 1) = n; omega
      right_inv := fun u => by
        apply Subtype.ext
        change u.val - (j + 1) + j + 1 = u.val
        have hu : j + 1 ≤ u.val := u.property
        omega }
  rw [PMF.toMeasure_apply_eq_tsum, ← tsum_subtype]
  exact e.tsum_eq (fun u : Set.Ici (j + 1) => μ u)

private theorem ladderExit_iff {ω : ℕ → ℕ} {j n : ℕ} :
    (∃ y, ω ∈ ladderExit j y n) ↔
      firstLadderTime (walk ω) = n + 1 ∧ walk ω (n + 1) = j := by
  rw [firstLadderTime_eq_sInf (by simp [walk])]
  let S : Set ℕ := {k | 0 < k ∧ 0 ≤ walk ω k}
  change (∃ y, ω ∈ ladderExit j y n) ↔ sInf S = n + 1 ∧ walk ω (n + 1) = j
  constructor
  · rintro ⟨y, he⟩
    have hw := ladderExit_walk he
    have hm : n + 1 ∈ S := ⟨Nat.succ_pos n, by rw [hw]; exact Int.natCast_nonneg j⟩
    have hmin : sInf S ∈ S := Nat.sInf_mem ⟨_, hm⟩
    have hle := Nat.sInf_le hm
    refine ⟨le_antisymm hle ?_, hw⟩
    by_contra! hn
    exact (not_lt_of_ge hmin.2) (he.1.2 (sInf S) hmin.1 (by omega))
  · rintro ⟨ht, hw⟩
    have hprefix : NegativePrefix ω n := by
      intro u hu hun
      by_contra! hneg
      have hle : sInf S ≤ u := Nat.sInf_le (show u ∈ S from ⟨hu, hneg⟩)
      omega
    have hwn : walk ω n ≤ 0 := by
      by_cases hn : n = 0
      · simp [hn, walk]
      · exact (hprefix n (by omega) le_rfl).le
    let y := (-walk ω n).toNat
    have hy : (y : ℤ) = -walk ω n := Int.toNat_of_nonneg (by omega)
    have hstep := walk_succ_eq ω n
    refine ⟨y, ⟨by omega, hprefix⟩, ?_⟩
    change ω n = y + j + 1
    omega

private theorem measurableSet_firstWeakReturnTime (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ | firstLadderTime (walk ω) = n} := by
  have hpos (m : ℕ) : MeasurableSet {ω : ℕ → ℕ | firstLadderTime (walk ω) = m + 1} := by
    rw [show {ω : ℕ → ℕ | firstLadderTime (walk ω) = m + 1} =
        ⋃ p : ℕ × ℕ, ladderExit p.1 p.2 m from by
      ext ω
      constructor
      · intro ht
        change firstLadderTime (walk ω) = m + 1 at ht
        have hnonneg : 0 ≤ walk ω (m + 1) := by
          rw [firstLadderTime_eq_sInf (by simp [walk])] at ht
          let S : Set ℕ := {k | 0 < k ∧ 0 ≤ walk ω k}
          change sInf S = m + 1 at ht
          have hS : S.Nonempty := by
            by_contra! h
            rw [h, Nat.sInf_empty] at ht
            omega
          have hm := Nat.sInf_mem hS
          rw [ht] at hm
          exact hm.2
        let j := (walk ω (m + 1)).toNat
        obtain ⟨y, hy⟩ := ladderExit_iff.mpr ⟨ht, (Int.toNat_of_nonneg hnonneg).symm⟩
        exact Set.mem_iUnion.mpr ⟨(j, y), hy⟩
      · intro h
        obtain ⟨⟨j, y⟩, hy⟩ := Set.mem_iUnion.mp h
        exact (ladderExit_iff.mp ⟨y, hy⟩).1]
    exact MeasurableSet.iUnion fun p => measurableSet_ladderExit p.1 p.2 m
  cases n with
  | zero =>
    rw [show {ω : ℕ → ℕ | firstLadderTime (walk ω) = 0} =
      (⋃ m : ℕ, {ω : ℕ → ℕ | firstLadderTime (walk ω) = m + 1})ᶜ from by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        cases firstLadderTime (walk ω) with
        | zero => simp
        | succ k => exact ⟨fun h => (Nat.noConfusion h), fun h => (h k rfl).elim⟩]
    exact (MeasurableSet.iUnion hpos).compl
  | succ m => exact hpos m

private theorem ladderExit_disjoint : Pairwise (fun p q : ℕ × (ℕ × ℕ) =>
    Disjoint (ladderExit p.1 p.2.2 p.2.1) (ladderExit q.1 q.2.2 q.2.1)) := by
  rintro ⟨j, n, y⟩ ⟨k, m, z⟩ hne
  apply Set.disjoint_left.mpr
  intro ω hn hm
  change ω ∈ ladderExit j y n at hn
  change ω ∈ ladderExit k z m at hm
  obtain ⟨htn, hwn⟩ := ladderExit_iff.mp ⟨y, hn⟩
  obtain ⟨htm, hwm⟩ := ladderExit_iff.mp ⟨z, hm⟩
  have he : n = m := by omega
  subst m
  have hy := hn.1.1
  have hz := hm.1.1
  have hjk : j = k := by omega
  have hyz : y = z := by omega
  exact hne (Prod.ext hjk (Prod.ext rfl hyz))

private theorem ladderExit_sum (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) (j : ℕ) :
    (∑' p : ℕ × ℕ, (offspringSeqLaw μ).toMeasure (ladderExit j p.2 p.1)) =
      μ.toMeasure (Set.Ici (j + 1)) := by
  rw [ENNReal.tsum_prod']
  simp_rw [ladderExit_mass]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, tsum_negativeLevelEvent_mass μ hc hne, one_mul]
  exact tsum_shift_pmf μ j

/-- The first positive weak return exists almost surely. Its height has the offspring-tail law. -/
private theorem firstWeakReturn_law (μ : PMF ℕ) (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    (∀ᵐ ω ∂(offspringSeqLaw μ).toMeasure, 0 < firstLadderTime (walk ω)) ∧
    ∀ j : ℕ, (offspringSeqLaw μ).toMeasure
      {ω | walk ω (firstLadderTime (walk ω)) = (j : ℤ)} = μ.toMeasure (Set.Ici (j + 1)) := by
  let E (p : ℕ × (ℕ × ℕ)) := ladderExit p.1 p.2.2 p.2.1
  have hE (p : ℕ × (ℕ × ℕ)) : MeasurableSet (E p) := measurableSet_ladderExit _ _ _
  have hm : (offspringSeqLaw μ).toMeasure (⋃ p, E p) = 1 := by
    rw [measure_iUnion ladderExit_disjoint hE, ENNReal.tsum_prod']
    change ∑' j : ℕ, (∑' p : ℕ × ℕ, (offspringSeqLaw μ).toMeasure
      (ladderExit j p.2 p.1)) = 1
    simp_rw [ladderExit_sum μ hc hne]
    exact tsum_offspring_tails μ hc
  have ha := (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hE)).mpr hm
  have hpos : ∀ᵐ ω ∂(offspringSeqLaw μ).toMeasure, 0 < firstLadderTime (walk ω) := by
    filter_upwards [ha] with ω hω
    obtain ⟨⟨j, n, y⟩, h⟩ := Set.mem_iUnion.mp hω
    change ω ∈ ladderExit j y n at h
    rw [(ladderExit_iff.mp ⟨y, h⟩).1]
    exact Nat.succ_pos n
  refine ⟨hpos, fun j => ?_⟩
  have he : {ω | walk ω (firstLadderTime (walk ω)) = (j : ℤ)} =ᵐ[(offspringSeqLaw μ).toMeasure]
      ⋃ p : ℕ × ℕ, ladderExit j p.2 p.1 := by
    filter_upwards [hpos] with ω hω
    apply propext
    constructor
    · intro hw
      let n := firstLadderTime (walk ω) - 1
      have ht : firstLadderTime (walk ω) = n + 1 := by omega
      obtain ⟨y, h⟩ := ladderExit_iff.mpr ⟨ht, by simpa only [← ht] using hw⟩
      exact Set.mem_iUnion.mpr ⟨(n, y), h⟩
    · intro h
      obtain ⟨⟨n, y⟩, h⟩ := Set.mem_iUnion.mp h
      obtain ⟨ht, hw⟩ := ladderExit_iff.mp ⟨y, h⟩
      simpa only [Set.mem_ofPred_eq, ht] using hw
  rw [measure_congr he,
    measure_iUnion (fun p q hpq => ladderExit_disjoint (show (j, p) ≠ (j, q) from
      fun h => hpq (congrArg Prod.snd h))) (fun p => measurableSet_ladderExit j p.2 p.1)]
  exact ladderExit_sum μ hc hne j

end BGW.Multitype.TwoType
