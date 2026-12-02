/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.ExceptionalRootTransferLadderLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRecordAux
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Uniform centered moment bounds for weak ladder heights

The atom law converts a nonnegative ladder observable into the expected sum over the
closed upper step tail. The first moment gives half the step variance. An exponential
envelope gives a common quadratic bound for the centered step and ladder MGFs.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem measurable_partialSum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    Measurable (fun ω => weakRecordPartialSum X k ω) := by
  unfold weakRecordPartialSum BGW.Probability.RandomWalk.walkPath
  exact Finset.measurable_sum _ fun i _ => hX i

private theorem measurable_firstLadderHeight {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℤ} (hX : ∀ k, Measurable (X k)) : Measurable (firstLadderHeight X) := by
  classical
  let W := fun k ω => weakRecordPartialSum X k ω
  let E := fun k => {ω | 0 < k ∧ 0 ≤ W k ω}
  have hE (k) : MeasurableSet (E k) := by
    by_cases hk : 0 < k
    · simpa [E, hk, W] using
        measurableSet_le (measurable_const (a := (0 : ℤ))) (measurable_partialSum hX k)
    · simp [E, hk]
  let τ := fun ω => sInf {k | ω ∈ E k}
  have hτ : Measurable τ := by
    apply measurable_to_countable'
    intro k
    change MeasurableSet {ω | τ ω = k}
    by_cases hk : k = 0
    · subst k
      have he : {ω | τ ω = 0} = (⋃ j, E j)ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        constructor
        · intro h j hj
          have hs := Nat.sInf_mem (show {j | ω ∈ E j}.Nonempty from ⟨j, hj⟩)
          exact (Nat.lt_irrefl 0) (h ▸ hs.1)
        · intro h
          have he : {j | ω ∈ E j} = ∅ := Set.eq_empty_iff_forall_notMem.mpr h
          simp [τ, he]
      rw [he]
      exact (MeasurableSet.iUnion hE).compl
    · have he : {ω | τ ω = k} = E k ∩ ⋂ j : Set.Iio k, (E j)ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro h
          have hs : {j | ω ∈ E j}.Nonempty := by
            by_contra hn
            exact hk (h.symm.trans (by simp [τ, Set.not_nonempty_iff_eq_empty.mp hn]))
          refine ⟨h ▸ Nat.sInf_mem hs, fun j hj => ?_⟩
          have hmin : τ ω ≤ j := Nat.sInf_le (show j.val ∈ {j | ω ∈ E j} from hj)
          rw [h] at hmin
          exact (not_le_of_gt j.2) hmin
        · rintro ⟨hmem, hmin⟩
          have hs : τ ω ≤ k := Nat.sInf_le (show k ∈ {j | ω ∈ E j} from hmem)
          apply hs.antisymm
          apply le_of_not_gt
          intro hlt
          exact hmin ⟨τ ω, hlt⟩ (Nat.sInf_mem (show {j | ω ∈ E j}.Nonempty from ⟨k, hmem⟩))
      rw [he]
      exact (hE k).inter (MeasurableSet.iInter fun j => (hE j).compl)
  have hvalue : Measurable (fun p : Ω × ℕ => W p.2 p.1) :=
    measurable_from_prod_countable_left fun n => measurable_partialSum hX n
  have he : firstLadderHeight X = fun ω => W (τ ω) ω := by
    funext ω
    unfold firstLadderHeight
    rw [firstLadderTime_eq_sInf (x := fun k => W k ω) (by
      simp [W, weakRecordPartialSum, BGW.Probability.RandomWalk.walkPath])]
    rfl
  rw [he]
  exact hvalue.comp (measurable_id.prodMk hτ)

private theorem firstLadderHeight_nonneg {Ω : Type*} (X : ℕ → Ω → ℤ) (ω : Ω) :
    0 ≤ firstLadderHeight X ω := by
  let x := fun k => weakRecordPartialSum X k ω
  have hx : x 0 = 0 := by simp [x, weakRecordPartialSum, BGW.Probability.RandomWalk.walkPath]
  change 0 ≤ x (firstLadderTime x)
  rw [firstLadderTime_eq_sInf hx]
  let S : Set ℕ := {k | 0 < k ∧ 0 ≤ x k}
  change 0 ≤ x (sInf S)
  by_cases hs : S.Nonempty
  · exact (Nat.sInf_mem hs).2
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty, hx]

private def stepUpperSum (f : ℕ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1).toNat, f k

private theorem lintegral_ladder_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℤ) (hX : ∀ k, Measurable (X k))
    (hatom : ∀ k : ℕ, μ {ω | firstLadderHeight X ω = k} = μ {ω | (k : ℤ) ≤ X 0 ω})
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∫⁻ ω, ENNReal.ofReal (f (firstLadderHeight X ω).toNat) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (stepUpperSum f (X 0 ω)) ∂μ := by
  let H := fun ω => (firstLadderHeight X ω).toNat
  have hH : Measurable H :=
    (measurable_of_countable Int.toNat).comp (measurable_firstLadderHeight hX)
  change (∫⁻ ω, ENNReal.ofReal (f (H ω)) ∂μ) = _
  rw [← lintegral_map (measurable_of_countable fun k => ENNReal.ofReal (f k)) hH,
    lintegral_countable']
  have ha (k : ℕ) : (μ.map H) {k} = μ {ω | (k : ℤ) ≤ X 0 ω} := by
    rw [Measure.map_apply hH (measurableSet_singleton k), ← hatom k]
    congr 1
    ext ω
    change (firstLadderHeight X ω).toNat = k ↔ firstLadderHeight X ω = (k : ℤ)
    have hp := Int.toNat_of_nonneg (firstLadderHeight_nonneg X ω)
    omega
  simp_rw [ha]
  let F : ℕ → Ω → ℝ≥0∞ := fun k =>
    {ω | (k : ℤ) ≤ X 0 ω}.indicator (fun _ => ENNReal.ofReal (f k))
  have hmeas (k : ℕ) : MeasurableSet {ω | (k : ℤ) ≤ X 0 ω} :=
    measurableSet_le measurable_const (hX 0)
  have hF : ∀ k, AEMeasurable (F k) μ :=
    fun k => (measurable_const.indicator (hmeas k)).aemeasurable
  have hl (k : ℕ) : ∫⁻ ω, F k ω ∂μ =
      ENNReal.ofReal (f k) * μ {ω | (k : ℤ) ≤ X 0 ω} :=
    lintegral_indicator_const (hmeas k) _
  simp_rw [← hl]
  rw [← lintegral_tsum hF]
  congr 1
  funext ω
  rw [tsum_eq_sum (s := Finset.range (X 0 ω + 1).toNat), stepUpperSum, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : (k : ℤ) ≤ X 0 ω := by simp only [Finset.mem_range] at hk; omega
    exact Set.indicator_of_mem (show ω ∈ {ω | (k : ℤ) ≤ X 0 ω} from hk') _
  · exact fun k _ => hf k
  · intro k hk
    apply Set.indicator_of_notMem
    simp only [Finset.mem_range, not_lt] at hk
    exact fun h : (k : ℤ) ≤ X 0 ω => by omega

private theorem stepUpperSum_id (j : ℤ) (hj : -1 ≤ j) :
    stepUpperSum (fun k => (k : ℝ)) j = ((j : ℝ) ^ 2 + j) / 2 := by
  let q := (j + 1).toNat
  have hq : (q : ℝ) = (j : ℝ) + 1 := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j + 1 by omega)
  by_cases hz : q = 0
  · change (∑ k ∈ Finset.range q, (k : ℝ)) = _
    rw [hz] at hq ⊢
    simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty] at hq ⊢
    nlinarith
  · have hq' : ((q - 1 : ℕ) : ℝ) = j := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hz), hq]
      simp
    have hs : (∑ k ∈ Finset.range q, (k : ℝ)) * 2 = (q : ℝ) * ((q - 1 : ℕ) : ℝ) := by
      have h := congrArg (fun j : ℕ => (j : ℝ)) (Finset.sum_range_id_mul_two q)
      push_cast at h
      exact h
    rw [hq, hq'] at hs
    change (∑ k ∈ Finset.range q, (k : ℝ)) = _
    linarith

/-- A global second-order bound for the exponential. -/
private theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have hsq : x ^ 2 ≤ x ^ 2 * Real.exp |x| :=
    le_mul_of_one_le_right (sq_nonneg x) (Real.one_le_exp (abs_nonneg x))
  rcases le_or_gt |x| 1 with hx | hx
  · have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
    linarith
  · rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx hsq
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have h2 : Real.exp x ≤ x ^ 2 * Real.exp x :=
        le_mul_of_one_le_left (Real.exp_pos x).le h1
      rw [abs_of_nonneg h0]
      linarith
    · rw [abs_of_neg h0] at hx
      have h1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      have h2 : -x ≤ x ^ 2 := by nlinarith
      linarith

/-- A square is dominated by an exponential of the absolute value. -/
private theorem sq_le_mul_exp_mul_abs {a : ℝ} (ha : 0 < a) (y : ℝ) :
    y ^ 2 ≤ 4 / a ^ 2 * Real.exp (a * |y|) := by
  have ha' := ha.ne'
  have hz : 0 ≤ a * |y| / 2 := by positivity
  have h1 : a * |y| / 2 ≤ Real.exp (a * |y| / 2) := by
    linarith [Real.add_one_le_exp (a * |y| / 2)]
  have h2 : (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y|) := by
    calc (a * |y| / 2) ^ 2 ≤ Real.exp (a * |y| / 2) ^ 2 := pow_le_pow_left₀ hz h1 2
      _ = Real.exp (a * |y|) := by rw [sq, ← Real.exp_add]; ring_nf
  have h3 : y ^ 2 = 4 / a ^ 2 * (a * |y| / 2) ^ 2 := by
    rw [← sq_abs y]
    field_simp
    ring
  rw [h3]
  gcongr


private theorem integrable_of_exp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) {r : ℝ} (hr : 0 < r)
    (he : Integrable (fun ω => Real.exp (r * |Y ω|)) μ) : Integrable Y μ := by
  refine (he.const_mul (1 / r)).mono' hY.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, one_div_mul_eq_div, le_div_iff₀ hr]
  linarith [Real.add_one_le_exp (r * |Y ω|)]

private theorem centered_mgf_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmean : ∫ ω, Y ω ∂μ = 0) {r M : ℝ} (hr : 0 < r)
    (he : Integrable (fun ω => Real.exp (r * |Y ω|)) μ)
    (hM : ∫ ω, Real.exp (r * |Y ω|) ∂μ ≤ M)
    {l : ℝ} (hl : |l| ≤ r / 2) :
    Integrable (fun ω => Real.exp (l * Y ω)) μ ∧
      ∫ ω, Real.exp (l * Y ω) ∂μ ≤ Real.exp ((16 / r ^ 2 * M) * l ^ 2) := by
  let W := fun ω => Y ω ^ 2 * Real.exp (r / 2 * |Y ω|)
  have hW (ω : Ω) : W ω ≤ 16 / r ^ 2 * Real.exp (r * |Y ω|) := by
    have h := sq_le_mul_exp_mul_abs (a := r / 2) (by positivity) (Y ω)
    calc
      W ω ≤ (4 / (r / 2) ^ 2 * Real.exp (r / 2 * |Y ω|)) * Real.exp (r / 2 * |Y ω|) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hiW : Integrable W μ := by
    refine (he.const_mul (16 / r ^ 2)).mono'
      ((hY.pow_const 2).mul (Real.measurable_exp.comp
        ((continuous_abs.measurable.comp hY).const_mul _))).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W ω by dsimp [W]; positivity)]
    exact hW ω
  have hWe : ∫ ω, W ω ∂μ ≤ 16 / r ^ 2 * M := by
    refine (integral_mono hiW (he.const_mul _) hW).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by positivity)
  have harg (ω : Ω) : |l * Y ω| ≤ r / 2 * |Y ω| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hiE : Integrable (fun ω => Real.exp (l * Y ω)) μ :=
    he.mono' (Real.measurable_exp.comp (hY.const_mul l)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        exact (le_abs_self _).trans ((harg ω).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))))
  have hiY := (integrable_of_exp_abs hY hr he).const_mul l
  have hpt (ω : Ω) : Real.exp (l * Y ω) ≤ 1 + l * Y ω + l ^ 2 * W ω := by
    refine (exp_le_one_add_add_sq_mul_exp_abs _).trans ?_
    rw [mul_pow, mul_assoc]
    dsimp [W]
    gcongr
    exact harg ω
  refine ⟨hiE, (integral_mono hiE (((integrable_const 1).add hiY).add
    (hiW.const_mul (l ^ 2))) hpt).trans ?_⟩
  have hW' : Integrable (fun ω => l ^ 2 * W ω) μ := hiW.const_mul (l ^ 2)
  have hY' : Integrable (fun ω => 1 + l * Y ω) μ := (integrable_const 1).add hiY
  change (∫ ω, (1 + l * Y ω) + l ^ 2 * W ω ∂μ) ≤ _
  rw [integral_add hY' hW', integral_add (integrable_const (1 : ℝ)) hiY,
    integral_const_mul, hmean, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
  calc
    _ ≤ 1 + l ^ 2 * (16 / r ^ 2 * M) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hWe (sq_nonneg _)) _
    _ ≤ _ := by rw [mul_comm (l ^ 2), add_comm]; exact Real.add_one_le_exp _

private theorem stepUpperSum_exp_le {r : ℝ} (hr : 0 < r) (j : ℤ) :
    stepUpperSum (fun k => Real.exp (r / 2 * k)) j ≤
      (1 + 2 / r) * Real.exp (r * |(j : ℝ)|) := by
  have hcount : ((j + 1).toNat : ℝ) ≤ |(j : ℝ)| + 1 := by
    by_cases hj : 0 ≤ j + 1
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hj, Int.cast_add, Int.cast_one]
      linarith [le_abs_self (j : ℝ)]
    · have hn : (j + 1).toNat = 0 := by omega
      rw [hn, Nat.cast_zero]
      positivity
  calc
    _ ≤ ((j + 1).toNat : ℝ) * Real.exp (r / 2 * |(j : ℝ)|) := by
      unfold stepUpperSum
      have he : ∑ _ ∈ Finset.range (j + 1).toNat, Real.exp (r / 2 * |(j : ℝ)|) =
          ((j + 1).toNat : ℝ) * Real.exp (r / 2 * |(j : ℝ)|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← he]
      apply Finset.sum_le_sum
      intro k hk
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hkj : (k : ℤ) ≤ j := by simp only [Finset.mem_range] at hk; omega
      exact (show (k : ℝ) ≤ j by exact_mod_cast hkj).trans (le_abs_self _)
    _ ≤ (|(j : ℝ)| + 1) * Real.exp (r / 2 * |(j : ℝ)|) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le
    _ ≤ _ := by
      have hle : |(j : ℝ)| + 1 ≤ (1 + 2 / r) * Real.exp (r / 2 * |(j : ℝ)|) := by
        have h := Real.add_one_le_exp (r / 2 * |(j : ℝ)|)
        have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / r by positivity)
        have hid : 2 / r * (r / 2 * |(j : ℝ)| + 1) = |(j : ℝ)| + 2 / r := by
          field_simp
        rw [hid] at h'
        rw [add_mul, one_mul]
        have h1 := Real.one_le_exp (show 0 ≤ r / 2 * |(j : ℝ)| by positivity)
        have h2 : 0 ≤ (2 : ℝ) / r := by positivity
        linarith only [h', h1, h2]
      calc
        _ ≤ ((1 + 2 / r) * Real.exp (r / 2 * |(j : ℝ)|)) * Real.exp (r / 2 * |(j : ℝ)|) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Uniform exponential integrability of the steps gives both uniform quadratic MGF bounds.
The ladder mean is half the variance, by the weak-ladder atom formula and skip-freeness. -/
private theorem step_ladder_uniformMGF
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : (n : ℕ) → ℕ → Ω n → ℤ) (σ : ℕ → ℝ)
    (hmeas : ∀ n k, Measurable (X n k))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hident : ∀ n k, IdentDistrib (X n k) (X n 0) (μ n) (μ n))
    (hskip : ∀ n, ∀ᵐ ω ∂(μ n), -1 ≤ X n 0 ω)
    (hmean : ∀ n, ∫ ω, (X n 0 ω : ℝ) ∂(μ n) = 0)
    (hvar : ∀ n, ∫ ω, (X n 0 ω : ℝ) ^ 2 ∂(μ n) = σ n ^ 2)
    (hexp : ∃ r M : ℝ, 0 < r ∧ ∀ n,
      Integrable (fun ω => Real.exp (r * |(X n 0 ω : ℝ)|)) (μ n) ∧
      ∫ ω, Real.exp (r * |(X n 0 ω : ℝ)|) ∂(μ n) ≤ M) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ n (lam : ℝ), |lam| ≤ r →
      (Integrable (fun ω => Real.exp (lam * (X n 0 ω : ℝ))) (μ n) ∧
        ∫ ω, Real.exp (lam * (X n 0 ω : ℝ)) ∂(μ n) ≤ Real.exp (C * lam ^ 2)) ∧
      (Integrable (fun ω => Real.exp
        (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2))) (μ n) ∧
        ∫ ω, Real.exp (lam * ((firstLadderHeight (X n) ω : ℝ) - σ n ^ 2 / 2)) ∂(μ n) ≤
          Real.exp (C * lam ^ 2)) := by
  obtain ⟨r, M, hr, hexp⟩ := hexp
  let s := r / 2
  have hs : 0 < s := half_pos hr
  let Q := (1 + 2 / r) * M
  have hM : 0 ≤ M := (integral_nonneg fun _ => (Real.exp_pos _).le).trans (hexp 0).2
  let H := fun n ω => (firstLadderHeight (X n) ω : ℝ)
  have hH (n : ℕ) : Measurable (H n) :=
    (measurable_of_countable fun j : ℤ => (j : ℝ)).comp (measurable_firstLadderHeight (hmeas n))
  have hH0 (n : ℕ) (ω : Ω n) : 0 ≤ H n ω := by
    dsimp [H]
    exact_mod_cast firstLadderHeight_nonneg (X n) ω
  have hX (n : ℕ) : Measurable (fun ω => (X n 0 ω : ℝ)) :=
    (measurable_of_countable fun j : ℤ => (j : ℝ)).comp (hmeas n 0)
  have hint (n) : Integrable (fun ω => (X n 0 ω : ℝ)) (μ n) :=
    integrable_of_exp_abs (hX n) hr (hexp n).1
  have hatom (n) := (firstLadderHeight_apply (μ n) (X n) (hmeas n) (hindep n)
    (hident n) (hskip n) (hint n) (hmean n)).2
  have htransport (n) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
      (hfint : Integrable (fun ω => stepUpperSum f (X n 0 ω)) (μ n)) :
      Integrable (fun ω => f (firstLadderHeight (X n) ω).toNat) (μ n) ∧
      ∫ ω, f (firstLadderHeight (X n) ω).toNat ∂(μ n) =
        ∫ ω, stepUpperSum f (X n 0 ω) ∂(μ n) := by
    have hm := (measurable_of_countable (f ∘ Int.toNat)).comp
      (measurable_firstLadderHeight (hmeas n))
    have hnon : 0 ≤ᵐ[μ n] fun ω => f (firstLadderHeight (X n) ω).toNat :=
      Eventually.of_forall fun _ => hf _
    have hnon' : 0 ≤ᵐ[μ n] fun ω => stepUpperSum f (X n 0 ω) :=
      Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => hf _
    have he := lintegral_ladder_tail (μ n) (X n) (hmeas n) (hatom n) f hf
    refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnon).mp
      (he ▸ (lintegral_ofReal_ne_top_iff_integrable hfint.aestronglyMeasurable hnon').mpr hfint),
      ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae hnon hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hnon' hfint.aestronglyMeasurable, he]
  have hHE (n) : Integrable (fun ω => Real.exp (s * |H n ω|)) (μ n) ∧
      ∫ ω, Real.exp (s * |H n ω|) ∂(μ n) ≤ Q := by
    let f := fun k : ℕ => Real.exp (s * k)
    have hbound (ω : Ω n) := stepUpperSum_exp_le hr (X n 0 ω)
    have hi : Integrable (fun ω => stepUpperSum f (X n 0 ω)) (μ n) :=
      ((hexp n).1.const_mul (1 + 2 / r)).mono'
        ((measurable_of_countable (stepUpperSum f)).comp (hmeas n 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ stepUpperSum f (X n 0 ω) from
            Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))]
          exact hbound ω)
    obtain ⟨hi', he⟩ := htransport n f (fun _ => (Real.exp_pos _).le) hi
    have hfun : (fun ω => f (firstLadderHeight (X n) ω).toNat) =
        fun ω => Real.exp (s * |H n ω|) := by
      funext ω
      rw [abs_of_nonneg (hH0 n ω)]
      have hc : ((firstLadderHeight (X n) ω).toNat : ℝ) = H n ω := by
        dsimp [H]
        exact_mod_cast Int.toNat_of_nonneg (firstLadderHeight_nonneg (X n) ω)
      simp only [f, hc]
    rw [hfun] at hi' he
    refine ⟨hi', he.trans_le ((integral_mono hi ((hexp n).1.const_mul _) hbound).trans ?_)⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hexp n).2 (by positivity)
  have hmeanH (n) : ∫ ω, H n ω ∂(μ n) = σ n ^ 2 / 2 := by
    have hiSq : Integrable (fun ω => (X n 0 ω : ℝ) ^ 2) (μ n) :=
      ((hexp n).1.const_mul (4 / r ^ 2)).mono' ((hX n).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_mul_exp_mul_abs hr _)
    have hEq : (fun ω => stepUpperSum (fun k => (k : ℝ)) (X n 0 ω)) =ᵐ[μ n]
        (fun ω => ((X n 0 ω : ℝ) ^ 2 + X n 0 ω) / 2) :=
      (hskip n).mono fun ω hw => stepUpperSum_id _ hw
    have hI := ((hiSq.add (hint n)).div_const 2).congr hEq.symm
    have he := (htransport n (fun k => (k : ℝ)) (fun _ => by positivity) hI).2
    have hcast : (fun ω => ((firstLadderHeight (X n) ω).toNat : ℝ)) = H n := by
      funext ω
      dsimp [H]
      exact_mod_cast Int.toNat_of_nonneg (firstLadderHeight_nonneg (X n) ω)
    rw [hcast, integral_congr_ae hEq, integral_div, integral_add hiSq (hint n),
      hmean n, hvar n, add_zero] at he
    exact he
  have hcenter (n) : |σ n ^ 2 / 2| ≤ Q / s := by
    rw [abs_of_nonneg (by positivity), ← hmeanH n, le_div_iff₀ hs, ← integral_mul_const]
    have hI := integrable_of_exp_abs (hH n) hs (hHE n).1
    refine (integral_mono (hI.mul_const _) (hHE n).1 fun ω => ?_).trans (hHE n).2
    rw [mul_comm, abs_of_nonneg (hH0 n ω)]
    linarith [Real.add_one_le_exp (s * H n ω)]
  let Q' := Real.exp (s * (Q / s)) * Q
  have hHE' (n) :
      Integrable (fun ω => Real.exp (s * |H n ω - σ n ^ 2 / 2|)) (μ n) ∧
      ∫ ω, Real.exp (s * |H n ω - σ n ^ 2 / 2|) ∂(μ n) ≤ Q' := by
    have hpt (ω : Ω n) : Real.exp (s * |H n ω - σ n ^ 2 / 2|) ≤
        Real.exp (s * (Q / s)) * Real.exp (s * |H n ω|) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by linarith [hcenter n])) hs.le
    have hi : Integrable (fun ω => Real.exp (s * |H n ω - σ n ^ 2 / 2|)) (μ n) :=
      ((hHE n).1.const_mul _).mono'
        (Real.measurable_exp.comp ((continuous_abs.measurable.comp
          ((hH n).sub_const _)).const_mul _)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact hpt ω)
    refine ⟨hi, (integral_mono hi ((hHE n).1.const_mul _) hpt).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hHE n).2 (Real.exp_pos _).le
  let C := max (16 / r ^ 2 * M) (16 / s ^ 2 * Q') + 1
  have hC : 0 < C := by
    dsimp [C]
    have : 0 ≤ 16 / r ^ 2 * M := by positivity
    linarith [le_max_left (16 / r ^ 2 * M) (16 / s ^ 2 * Q')]
  refine ⟨C, s / 2, hC, half_pos hs, fun n lam hlam => ?_⟩
  have hr' : |lam| ≤ r / 2 := hlam.trans (by dsimp [s]; linarith)
  obtain ⟨hI, hE⟩ := centered_mgf_le (hX n) (hmean n) hr (hexp n).1 (hexp n).2 hr'
  have hm : ∫ ω, H n ω - σ n ^ 2 / 2 ∂(μ n) = 0 := by
    rw [integral_sub (integrable_of_exp_abs (hH n) hs (hHE n).1) (integrable_const _),
      hmeanH n]
    simp
  obtain ⟨hI', hE'⟩ := centered_mgf_le ((hH n).sub_const _) hm hs (hHE' n).1 (hHE' n).2 hlam
  refine ⟨⟨hI, hE.trans ?_⟩, hI', hE'.trans ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;>
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;>
    dsimp [C]
  · linarith [le_max_left (16 / r ^ 2 * M) (16 / s ^ 2 * Q')]
  · linarith [le_max_right (16 / r ^ 2 * M) (16 / s ^ 2 * Q')]

end BGW.Multitype.TwoType
