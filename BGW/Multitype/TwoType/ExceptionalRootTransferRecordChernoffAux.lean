/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordRenewalAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import Mathlib.Probability.Moments.Basic

/-!
# Chernoff bounds for a signed iid walk

The finite-horizon ladder weight gives both signs of the deviation bound at any specified
record count. The ordinary step Chernoff bound controls the walk maximum.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem maximum_congr {x y : ℕ → ℤ} {k : ℕ} (h : ∀ j ≤ k, x j = y j) :
    pathMaximum x k = pathMaximum y k := by
  have he : (Finset.range (k + 1)).image x = (Finset.range (k + 1)).image y := by
    apply Finset.image_congr
    exact fun j hj => h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  unfold pathMaximum
  congr

private theorem records_prefix (z : ℕ → ℤ) (k : ℕ) :
    weakUpperRecords (walk (prefixExtend (fun i : Fin k => z i))) k =
      weakUpperRecords (walk z) k := by
  classical
  ext j
  simp only [weakUpperRecords, Finset.mem_filter, Finset.mem_Icc]
  constructor <;> rintro ⟨hj, hp⟩ <;> refine ⟨hj, fun i hi => ?_⟩
  · simpa only [walk_prefix (hi.trans hj.2), walk_prefix hj.2] using hp i hi
  · simpa only [walk_prefix (hi.trans hj.2), walk_prefix hj.2] using hp i hi

private theorem measurable_walkMaximum (k : ℕ) :
    Measurable (fun z : ℕ → ℤ => pathMaximum (walk z) k) := by
  have h : (fun z : ℕ → ℤ => pathMaximum (walk z) k) =
      (fun v : Fin k → ℤ => pathMaximum (walk (prefixExtend v)) k) ∘
        (fun z (i : Fin k) => z i) := by
    funext z
    exact maximum_congr (fun _ hj => (walk_prefix hj).symm)
  rw [h]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

private theorem measurable_walkRecords (k : ℕ) :
    Measurable (fun z : ℕ → ℤ => (weakUpperRecords (walk z) k).card) := by
  have h : (fun z : ℕ → ℤ => (weakUpperRecords (walk z) k).card) =
      (fun v : Fin k → ℤ => (weakUpperRecords (walk (prefixExtend v)) k).card) ∘
        (fun z (i : Fin k) => z i) := by
    funext z
    exact congrArg Finset.card (records_prefix z k).symm
  rw [h]
  exact (measurable_of_countable _).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

private theorem measure_record_oneSign_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c l d : ℝ) (r k : ℕ) (hc : ℝ)
    (hL : ∫⁻ z, ENNReal.ofReal (Real.exp
      (l * ((firstLadderHeight (fun j (z : ℕ → ℤ) => z j) z : ℝ) - c))) ∂iidLaw ν ≤
        ENNReal.ofReal (Real.exp hc)) :
    (iidLaw ν).real {z | (weakUpperRecords (walk z) k).card = r ∧
      d ≤ l * ((pathMaximum (walk z) k : ℝ) - c * r)} ≤
      Real.exp (hc * r - d) := by
  let E : Set (ℕ → ℤ) := {z | (weakUpperRecords (walk z) k).card = r ∧
    d ≤ l * ((pathMaximum (walk z) k : ℝ) - c * r)}
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (measurable_walkRecords k) measurable_const).inter
      (measurableSet_le measurable_const
        ((((measurable_of_countable fun j : ℤ => (j : ℝ)).comp
          (measurable_walkMaximum k)).sub_const _).const_mul _))
  change (iidLaw ν).real E ≤ _
  have h := (lintegral_mono (μ := iidLaw ν)
    (g := recordWeight c l r k)
    (f := E.indicator (fun _ => ENNReal.ofReal (Real.exp d))) fun z => by
      by_cases hz : z ∈ E
      · rw [Set.indicator_of_mem hz, recordWeight_of_card c l r k z hz.1]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz.2)
      · rw [Set.indicator_of_notMem hz]
        exact zero_le).trans (recordWeight_lintegral_le ν c l r k _ hL)
  rw [lintegral_indicator_const hE] at h
  have hfin : ENNReal.ofReal (Real.exp hc) ^ r ≠ ⊤ := by finiteness
  have he := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos d).le,
    ENNReal.toReal_ofReal (Real.exp_pos hc).le, ← Real.exp_nat_mul] at he
  have hpos := Real.exp_pos d
  rw [mul_comm] at he
  have he' : (iidLaw ν).real E ≤ Real.exp ((r : ℝ) * hc) / Real.exp d := by
    exact (le_div_iff₀ hpos).mpr he
  rwa [← Real.exp_sub, mul_comm (r : ℝ)] at he'

private theorem measure_record_error_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c l d hc : ℝ) (hl : 0 ≤ l) (r k : ℕ)
    (hL : ∀ a ∈ ({l, -l} : Set ℝ), ∫⁻ z, ENNReal.ofReal (Real.exp
      (a * ((firstLadderHeight (fun j (z : ℕ → ℤ) => z j) z : ℝ) - c))) ∂iidLaw ν ≤
        ENNReal.ofReal (Real.exp hc)) :
    (iidLaw ν).real {z | (weakUpperRecords (walk z) k).card = r ∧
      d ≤ |(pathMaximum (walk z) k : ℝ) - c * r|} ≤
      2 * Real.exp (hc * r - l * d) := by
  let E : ℝ → Set (ℕ → ℤ) := fun a => {z | (weakUpperRecords (walk z) k).card = r ∧
    l * d ≤ a * ((pathMaximum (walk z) k : ℝ) - c * r)}
  have hsub : {z | (weakUpperRecords (walk z) k).card = r ∧
      d ≤ |(pathMaximum (walk z) k : ℝ) - c * r|} ⊆ E l ∪ E (-l) := by
    intro z hz
    obtain ⟨hr, hd⟩ := hz
    rcases le_abs.mp hd with hd | hd
    · exact Or.inl ⟨hr, mul_le_mul_of_nonneg_left hd hl⟩
    · right
      refine ⟨hr, ?_⟩
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hd hl
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add
    (measure_record_oneSign_le ν c l (l * d) r k hc (hL l (by simp)))
    (measure_record_oneSign_le ν c (-l) (l * d) r k hc (hL (-l) (by simp)))

private theorem measure_walkMaximum_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (l : ℝ) (hl : 0 ≤ l) (a hc : ℝ) (hhc : 0 ≤ hc) (k : ℕ)
    (hint : Integrable (fun j : ℤ => Real.exp (l * (j : ℝ))) ν)
    (hmgf : ∫ j : ℤ, Real.exp (l * (j : ℝ)) ∂ν ≤ Real.exp hc) :
    (iidLaw ν).real {z | a ≤ (pathMaximum (walk z) k : ℝ)} ≤
      (k + 1 : ℕ) * Real.exp ((k : ℝ) * hc - l * a) := by
  let E := fun j => {z : ℕ → ℤ | a ≤ (walk z j : ℝ)}
  have hsub : {z | a ≤ (pathMaximum (walk z) k : ℝ)} ⊆
      ⋃ j ∈ Finset.range (k + 1), E j := by
    intro z hz
    have hmem : pathMaximum (walk z) k ∈ (Finset.range (k + 1)).image (walk z) :=
      Finset.max'_mem _ _
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmem
    change walk z j = pathMaximum (walk z) k at he
    exact Set.mem_iUnion₂.mpr ⟨j, hj, by simpa only [E, Set.mem_ofPred_eq, he] using hz⟩
  refine (measureReal_mono hsub (measure_ne_top (iidLaw ν) _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  let Y : ℕ → (ℕ → ℤ) → ℝ := fun i z => (z i : ℝ)
  have hmY (i : ℕ) : Measurable (Y i) :=
    (measurable_of_countable fun j : ℤ => (j : ℝ)).comp (measurable_pi_apply i)
  have hiY : iIndepFun Y (iidLaw ν) :=
    iIndepFun_infinitePi (X := fun _ (j : ℤ) => (j : ℝ)) (fun _ => measurable_of_countable _)
  have hin (i : ℕ) : Integrable (fun z => Real.exp (l * Y i z)) (iidLaw ν) := by
    have hi : Integrable (fun j : ℤ => Real.exp (l * (j : ℝ)))
        ((iidLaw ν).map (fun z : ℕ → ℤ => z i)) := by
      rw [Measure.infinitePi_map_eval]
      exact hint
    exact hi.comp_measurable (measurable_pi_apply i)
  have hid : ∀ i, mgf (Y i) (iidLaw ν) l = ∫ j : ℤ, Real.exp (l * (j : ℝ)) ∂ν := by
    intro i
    change (∫ z : ℕ → ℤ, Real.exp (l * (z i : ℝ)) ∂iidLaw ν) = _
    rw [← integral_map (φ := fun z : ℕ → ℤ => z i) (measurable_pi_apply i).aemeasurable
      (measurable_of_countable (fun j : ℤ => Real.exp (l * (j : ℝ)))).aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  have hwalk (j : ℕ) : (fun z => (walk z j : ℝ)) = ∑ i ∈ Finset.range j, Y i := by
    funext z
    simp [BGW.Probability.RandomWalk.walkPath, Y, Int.cast_sum]
  have hjbound (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : (iidLaw ν).real (E j) ≤
      Real.exp ((k : ℝ) * hc - l * a) := by
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hE : E j = {z | a ≤ (∑ i ∈ Finset.range j, Y i) z} := by
      ext z
      exact Iff.of_eq (congrArg (fun x : ℝ => a ≤ x) (congrFun (hwalk j) z))
    rw [hE]
    have h := measure_ge_le_exp_mul_mgf (μ := iidLaw ν) a hl
      (hiY.integrable_exp_mul_sum hmY (s := Finset.range j) (fun i _ => hin i))
    refine h.trans ?_
    rw [hiY.mgf_sum hmY, Finset.prod_congr rfl (fun i _ => hid i), Finset.prod_const,
      Finset.card_range]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (integral_nonneg fun _ => (Real.exp_pos _).le) hmgf j) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hjk hhc]
  refine (Finset.sum_le_sum hjbound).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end BGW.Multitype.TwoType
