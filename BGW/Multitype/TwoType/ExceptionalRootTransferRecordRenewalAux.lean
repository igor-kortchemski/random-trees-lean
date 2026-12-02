/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderLawAux
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Finite-horizon renewal at weak ascending records

A truncated exponential weight counts only realized ladder epochs. Splitting the
increment sequence at the first ladder time bounds the successive weights by powers
of the first-ladder MGF, including when an epoch lies beyond the horizon.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical

namespace BGW.Multitype.TwoType

private abbrev walk (z : ℕ → ℤ) := BGW.Probability.RandomWalk.walkPath z

private def shift (t : ℕ) (z : ℕ → ℤ) : ℕ → ℤ := fun j => z (t + j)

private theorem walk_shift (z : ℕ → ℤ) (t j : ℕ) :
    walk (shift t z) j = walk z (t + j) - walk z t := by
  induction j with
  | zero => simp [BGW.Probability.RandomWalk.walkPath]
  | succ j ih =>
    simp only [BGW.Probability.RandomWalk.walkPath, Nat.add_succ, Finset.sum_range_succ]
    change walk (shift t z) j + z (t + j) = walk z (t + j) + z (t + j) - walk z t
    rw [ih]
    ring

private def FirstAt (z : ℕ → ℤ) (t : ℕ) : Prop :=
  0 < t ∧ 0 ≤ walk z t ∧ ∀ j, 0 < j → j < t → walk z j < 0

private theorem firstAt_iff (z : ℕ → ℤ) (t : ℕ) :
    FirstAt z t ↔ 0 < t ∧ firstLadderTime (walk z) = t := by
  rw [firstLadderTime_eq_sInf (by simp [BGW.Probability.RandomWalk.walkPath])]
  let S : Set ℕ := {j | 0 < j ∧ 0 ≤ walk z j}
  change FirstAt z t ↔ 0 < t ∧ sInf S = t
  constructor
  · rintro ⟨ht, hnon, hmin⟩
    have htS : t ∈ S := ⟨ht, hnon⟩
    have hs := Nat.sInf_mem ⟨t, htS⟩
    refine ⟨ht, (Nat.sInf_le htS).antisymm (le_of_not_gt fun h => ?_)⟩
    exact (not_lt_of_ge hs.2) (hmin _ hs.1 h)
  · rintro ⟨ht, he⟩
    have hS : S.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at he
      omega
    have htS : t ∈ S := he ▸ Nat.sInf_mem hS
    refine ⟨ht, htS.2, fun j hj hjt => lt_of_not_ge fun h => ?_⟩
    exact (not_le_of_gt hjt) (he ▸ Nat.sInf_le (show j ∈ S from ⟨hj, h⟩))

private theorem firstAt_of_records {z : ℕ → ℤ} {k : ℕ}
    (h : (weakUpperRecords (walk z) k).Nonempty) :
    ∃ t ≤ k, FirstAt z t := by
  obtain ⟨j, hj⟩ := h
  simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc] at hj
  let S : Set ℕ := {t | 0 < t ∧ 0 ≤ walk z t}
  have hjS : j ∈ S := ⟨by omega, by
    simpa [BGW.Probability.RandomWalk.walkPath] using hj.2 0 (by omega)⟩
  have hpos : 0 < sInf S := (Nat.sInf_mem ⟨j, hjS⟩).1
  refine ⟨sInf S, (Nat.sInf_le hjS).trans hj.1.2, (firstAt_iff _ _).mpr ⟨hpos, ?_⟩⟩
  exact firstLadderTime_eq_sInf (by simp [BGW.Probability.RandomWalk.walkPath])

private theorem records_from_first {z : ℕ → ℤ} {t k : ℕ} (ht : FirstAt z t) (htk : t ≤ k) :
    weakUpperRecords (walk z) k =
      insert t ((weakUpperRecords (walk (shift t z)) (k - t)).image (t + ·)) := by
  ext j
  simp only [weakUpperRecords, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_Icc]
  have hpre (u : ℕ) (hu : u ≤ t) : walk z u ≤ walk z t := by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact le_rfl
    · rcases Nat.eq_zero_or_pos u with rfl | hp
      · simpa [BGW.Probability.RandomWalk.walkPath] using ht.2.1
      · exact (ht.2.2 u hp hlt).le.trans ht.2.1
  constructor
  · rintro ⟨⟨hj, hjk⟩, hr⟩
    have htj : t ≤ j := by
      by_contra hn
      have h0 := hr 0 (Nat.zero_le _)
      have hneg := ht.2.2 j (by omega) (by omega)
      have hz : walk z 0 = 0 := by simp [BGW.Probability.RandomWalk.walkPath]
      rw [hz] at h0
      omega
    rcases eq_or_lt_of_le htj with rfl | hlt
    · exact Or.inl rfl
    · right
      refine ⟨j - t, ⟨⟨by omega, by omega⟩, fun u hu => ?_⟩, by omega⟩
      rw [walk_shift, walk_shift, Nat.add_sub_of_le htj]
      exact sub_le_sub_right (hr _ (by omega)) _
  · rintro (rfl | ⟨u, ⟨⟨hu, huk⟩, hr⟩, rfl⟩)
    · exact ⟨⟨by have := ht.1; omega, htk⟩, hpre⟩
    · refine ⟨⟨by omega, by omega⟩, fun v hv => ?_⟩
      have hbound := hr 0 (Nat.zero_le _)
      rw [walk_shift, walk_shift, Nat.add_zero] at hbound
      by_cases hvt : v ≤ t
      · exact (hpre v hvt).trans (by omega)
      · have h := hr (v - t) (by omega)
        rw [walk_shift, walk_shift, Nat.add_sub_of_le (by omega : t ≤ v)] at h
        omega

private theorem records_card_from_first {z : ℕ → ℤ} {t k : ℕ}
    (ht : FirstAt z t) (htk : t ≤ k) :
    (weakUpperRecords (walk z) k).card =
      (weakUpperRecords (walk (shift t z)) (k - t)).card + 1 := by
  rw [records_from_first ht htk, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  intro h
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
  simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc] at hj
  omega

private theorem maximum_from_first {z : ℕ → ℤ} {t k : ℕ} (ht : FirstAt z t) (htk : t ≤ k) :
    pathMaximum (walk z) k = walk z t + pathMaximum (walk (shift t z)) (k - t) := by
  have hnon : 0 ≤ pathMaximum (walk (shift t z)) (k - t) := by
    have h := Finset.le_max' ((Finset.range (k - t + 1)).image (walk (shift t z)))
      (walk (shift t z) 0) (Finset.mem_image_of_mem _ (by simp))
    simpa [pathMaximum, BGW.Probability.RandomWalk.walkPath] using h
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjt : j < t
    · have hj0 : walk z j ≤ 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hp
        · simp [BGW.Probability.RandomWalk.walkPath]
        · exact (ht.2.2 j hp hjt).le
      linarith [ht.2.1]
    · have h := Finset.le_max' ((Finset.range (k - t + 1)).image (walk (shift t z)))
        (walk (shift t z) (j - t)) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
      change walk (shift t z) (j - t) ≤ pathMaximum (walk (shift t z)) (k - t) at h
      rw [walk_shift, Nat.add_sub_of_le (by omega : t ≤ j)] at h
      omega
  · have hmem : pathMaximum (walk (shift t z)) (k - t) ∈
        (Finset.range (k - t + 1)).image (walk (shift t z)) := Finset.max'_mem _ _
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
    change walk (shift t z) j = pathMaximum (walk (shift t z)) (k - t) at he
    rw [← he, walk_shift]
    rw [show walk z t + (walk z (t + j) - walk z t) = walk z (t + j) by ring]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj
      omega)))

private theorem maximum_without_records (z : ℕ → ℤ) (k : ℕ)
    (h : (weakUpperRecords (walk z) k).card = 0) : pathMaximum (walk z) k = 0 := by
  have hz : walk z 0 = 0 := by simp [BGW.Probability.RandomWalk.walkPath]
  have hmax : walk z 0 ≤ pathMaximum (walk z) k :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (by simp))
  apply le_antisymm _ (hz ▸ hmax)
  by_contra hn
  have hp : 0 < pathMaximum (walk z) k := lt_of_not_ge hn
  have hmem : pathMaximum (walk z) k ∈ (Finset.range (k + 1)).image (walk z) :=
    Finset.max'_mem _ _
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
  change walk z j = pathMaximum (walk z) k at he
  have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hj0 : 0 < j := Nat.pos_of_ne_zero (fun hn => by rw [hn, hz] at he; omega)
  have hrec : j ∈ weakUpperRecords (walk z) k := by
    simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hjk⟩, fun u hu => ?_⟩
    rw [he]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  exact (Finset.card_pos.mpr ⟨j, hrec⟩).ne' h

private noncomputable def recordWeight (c l : ℝ) : ℕ → ℕ → (ℕ → ℤ) → ℝ≥0∞
  | 0, _, _ => 1
  | r + 1, k, z => ∑ t ∈ Finset.range (k + 1),
    if FirstAt z t then ENNReal.ofReal (Real.exp (l * ((walk z t : ℝ) - c))) *
      recordWeight c l r (k - t) (shift t z) else 0

private theorem recordWeight_of_card (c l : ℝ) (r k : ℕ) (z : ℕ → ℤ)
    (h : (weakUpperRecords (walk z) k).card = r) :
    recordWeight c l r k z =
      ENNReal.ofReal (Real.exp (l * ((pathMaximum (walk z) k : ℝ) - c * r))) := by
  induction r generalizing k z with
  | zero => simp [recordWeight, maximum_without_records z k h]
  | succ r ih =>
    obtain ⟨t, htk, ht⟩ := firstAt_of_records (Finset.card_pos.mp (by omega : 0 <
      (weakUpperRecords (walk z) k).card))
    have hcard := records_card_from_first ht htk
    unfold recordWeight
    rw [Finset.sum_eq_single t, ite_eq_left ht, ih _ _ (by omega),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, maximum_from_first ht htk]
    · push_cast
      congr 2
      ring
    · intro j _ hj
      apply ite_eq_right
      intro hh
      exact hj (((firstAt_iff z j).mp hh).2.symm.trans ((firstAt_iff z t).mp ht).2)
    · exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))

private def prefixExtend {t : ℕ} (v : Fin t → ℤ) (j : ℕ) : ℤ :=
  if h : j < t then v ⟨j, h⟩ else 0

private theorem walk_prefix {z : ℕ → ℤ} {t j : ℕ} (hj : j ≤ t) :
    walk (prefixExtend (fun i : Fin t => z i)) j = walk z j := by
  apply Finset.sum_congr rfl
  intro i hi
  simp only [prefixExtend, dite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]

private theorem firstAt_prefix (z : ℕ → ℤ) (t : ℕ) :
    FirstAt (prefixExtend (fun i : Fin t => z i)) t ↔ FirstAt z t := by
  unfold FirstAt
  rw [walk_prefix le_rfl]
  apply and_congr_right'
  apply and_congr_right'
  constructor <;> intro h j hj hjt
  · simpa only [walk_prefix hjt.le] using h j hj hjt
  · simpa only [walk_prefix hjt.le] using h j hj hjt

private noncomputable abbrev iidLaw (ν : Measure ℤ) := Measure.infinitePi (fun _ : ℕ => ν)

private theorem indep_prefix_shift (ν : Measure ℤ) [IsProbabilityMeasure ν] (t : ℕ) :
    IndepFun (fun (z : ℕ → ℤ) (i : Fin t) => z i) (shift t) (iidLaw ν) := by
  have hdisj : Disjoint (Set.range fun i : Fin t => (i : ℕ))
      (Set.range fun i : ℕ => t + i) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    change t + j = (i : ℕ) at hj
    have hi := i.isLt
    omega
  have hind : iIndepFun (fun i (z : ℕ → ℤ) => z i) (iidLaw ν) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hind.iIndep hdisj
  change Indep (MeasurableSpace.comap (fun (z : ℕ → ℤ) (i : Fin t) => z i) inferInstance)
    (MeasurableSpace.comap (fun (z : ℕ → ℤ) i => z (t + i)) inferInstance) _
  rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
  simpa only [iSup_range] using h

private theorem measurable_shift (t : ℕ) : Measurable (shift t) :=
  Measurable.of_eval fun j => measurable_pi_apply (t + j)

private noncomputable def firstWeight (c l : ℝ) (t : ℕ) (z : ℕ → ℤ) : ℝ≥0∞ :=
  if FirstAt z t then ENNReal.ofReal (Real.exp (l * ((walk z t : ℝ) - c))) else 0

private theorem firstWeight_prefix (c l : ℝ) (t : ℕ) (z : ℕ → ℤ) :
    firstWeight c l t (prefixExtend (fun i : Fin t => z i)) = firstWeight c l t z := by
  simp only [firstWeight, firstAt_prefix, walk_prefix le_rfl]

private theorem measurable_firstWeight (c l : ℝ) (t : ℕ) :
    Measurable (firstWeight c l t) := by
  have he : firstWeight c l t =
      (fun v : Fin t → ℤ => firstWeight c l t (prefixExtend v)) ∘
        (fun z : ℕ → ℤ => fun i => z (i : Fin t).val) := by
    funext z
    exact (firstWeight_prefix c l t z).symm
  rw [he]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

private theorem measurable_recordWeight (c l : ℝ) (r k : ℕ) :
    Measurable (recordWeight c l r k) := by
  induction r generalizing k with
  | zero => exact measurable_const
  | succ r ih =>
    have he : recordWeight c l (r + 1) k = fun z =>
        ∑ t ∈ Finset.range (k + 1),
          firstWeight c l t z * recordWeight c l r (k - t) (shift t z) := by
      funext z
      rw [recordWeight]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : FirstAt z t <;> simp [firstWeight, ht]
    rw [he]
    exact Finset.measurable_sum _ fun t _ =>
      (measurable_firstWeight c l t).mul ((ih (k - t)).comp (measurable_shift t))

private theorem recordWeight_lintegral_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c l : ℝ) (r k : ℕ) (L : ℝ≥0∞)
    (hL : ∫⁻ z, ENNReal.ofReal (Real.exp
      (l * ((firstLadderHeight (fun j (z : ℕ → ℤ) => z j) z : ℝ) - c))) ∂iidLaw ν ≤ L) :
    ∫⁻ z, recordWeight c l r k z ∂iidLaw ν ≤ L ^ r := by
  induction r generalizing k with
  | zero => simp [recordWeight]
  | succ r ih =>
    have he : recordWeight c l (r + 1) k = fun z =>
        ∑ t ∈ Finset.range (k + 1),
          firstWeight c l t z * recordWeight c l r (k - t) (shift t z) := by
      funext z
      rw [recordWeight]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : FirstAt z t <;> simp [firstWeight, ht]
    rw [he]
    let F : ℕ → (ℕ → ℤ) → ℝ≥0∞ := fun t z =>
      firstWeight c l t z * recordWeight c l r (k - t) (shift t z)
    change (∫⁻ z, ∑ t ∈ Finset.range (k + 1), F t z ∂iidLaw ν) ≤ _
    have hF (t : ℕ) : Measurable (F t) := (measurable_firstWeight c l t).mul
      ((measurable_recordWeight c l r (k - t)).comp (measurable_shift t))
    rw [lintegral_finsetSum (μ := iidLaw ν) (f := F) _ fun t _ => hF t]
    have hsum : ∑ t ∈ Finset.range (k + 1), ∫⁻ z, firstWeight c l t z ∂iidLaw ν ≤ L := by
      rw [← lintegral_finsetSum (μ := iidLaw ν) (f := firstWeight c l) _
        fun t _ => measurable_firstWeight c l t]
      refine (lintegral_mono fun z => ?_).trans hL
      let t := firstLadderTime (walk z)
      by_cases ht : t ∈ Finset.range (k + 1)
      · rw [Finset.sum_eq_single_of_mem t ht]
        · by_cases hp : 0 < t
          · simp only [firstWeight, ite_eq_left ((firstAt_iff _ _).mpr ⟨hp, rfl⟩)]
            exact le_rfl
          · rw [firstWeight, ite_eq_right (fun h => hp h.1)]
            exact zero_le
        · intro j _ hj
          unfold firstWeight
          exact ite_eq_right (fun h => hj ((firstAt_iff _ _).mp h).2.symm)
      · rw [Finset.sum_eq_zero (fun j hj => show firstWeight c l j z = 0 from by
          unfold firstWeight
          exact ite_eq_right (fun h => by
            have htj : t = j := ((firstAt_iff z j).mp h).2
            exact ht (htj.symm ▸ hj)))]
        exact zero_le
    calc
      _ ≤ ∑ t ∈ Finset.range (k + 1), (∫⁻ z, firstWeight c l t z ∂iidLaw ν) * L ^ r := by
        apply Finset.sum_le_sum
        intro t _
        have hind : IndepFun (firstWeight c l t)
            (fun z => recordWeight c l r (k - t) (shift t z)) (iidLaw ν) := by
          have h := (indep_prefix_shift ν t).comp
            (measurable_of_countable (fun v : Fin t → ℤ => firstWeight c l t (prefixExtend v)))
            (measurable_recordWeight c l r (k - t))
          exact h.congr (Eventually.of_forall fun z => firstWeight_prefix c l t z)
            (Eventually.of_forall fun _ => rfl)
        change (∫⁻ z, firstWeight c l t z * recordWeight c l r (k - t) (shift t z) ∂iidLaw ν) ≤ _
        have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (measurable_firstWeight c l t)
          ((measurable_recordWeight c l r (k - t)).comp (measurable_shift t)) hind
        simp only [Pi.mul_apply, Function.comp_apply] at hmul
        rw [hmul, ← lintegral_map (measurable_recordWeight c l r (k - t)) (measurable_shift t)]
        have hmap : (iidLaw ν).map (shift t) = iidLaw ν :=
          Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_left_cancel h)
        rw [hmap]
        exact mul_le_mul_right (ih _) _
      _ ≤ L ^ (r + 1) := by
        rw [← Finset.sum_mul, pow_succ']
        exact mul_le_mul_left hsum _

end BGW.Multitype.TwoType
