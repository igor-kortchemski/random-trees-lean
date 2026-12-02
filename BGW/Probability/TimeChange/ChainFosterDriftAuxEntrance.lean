/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LampertiAssembly
import BGW.Probability.TimeChange.LampertiAssemblyAuxExtended
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-! One-step conditioning and finite survival events for the entrance law of
[BertoinKortchemski2016]. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.TimeChange.FosterEstimates

/-- Condition a measurable event of the shifted chain on its first state. -/
public theorem measure_shift_one (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ)
    {B : Set (ℕ → ℕ)} (hB : MeasurableSet B) :
    canonicalChainMeasure P i ((fun (x : ℕ → ℕ) n => x (1 + n)) ⁻¹' B) =
      ∑' j : ℕ, P i {j} * canonicalChainMeasure P j B := by
  let shift (x : ℕ → ℕ) (n : ℕ) := x (1 + n)
  let A (j : ℕ) := {x : ℕ → ℕ | x 1 = j}
  have hA (j : ℕ) : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) 1] (A j) :=
    (AbsorbedConvergenceAux.stronglyAdapted_chain 1).measurable (.singleton j)
  have hm : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  have hdisj : Pairwise (Function.onFun Disjoint (fun j => A j ∩ shift ⁻¹' B)) := by
    intro j l hjl
    exact disjoint_left.mpr fun _ hj hl => hjl (hj.1.symm.trans hl.1)
  rw [show shift ⁻¹' B = ⋃ j, A j ∩ shift ⁻¹' B by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨x 1, rfl, hx⟩,
      fun hx => (mem_iUnion.mp hx).choose_spec.2⟩,
    measure_iUnion hdisj (fun j => ((Filtration.piLE (X := fun _ : ℕ => ℕ)).le _ _ (hA j)).inter
      (hB.preimage hm))]
  apply tsum_congr
  intro j
  rw [Lamperti.canonicalChain_shift_inter_of_measurable i 1 j (hA j) (fun _ hx => hx) hB]
  congr 1
  rw [← map_one_canonicalChainMeasure P i,
    Measure.map_apply (measurable_pi_apply 1) (.singleton j)]
  rfl

/-- Integrate a nonnegative functional of the chain after its first step. -/
private theorem lintegral_shift_one (P : Kernel ℕ ℕ) [IsMarkovKernel P] (i : ℕ)
    {f : (ℕ → ℕ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (fun n => x (1 + n)) ∂canonicalChainMeasure P i) =
      ∫⁻ j, (∫⁻ x, f x ∂canonicalChainMeasure P j) ∂P i := by
  let shift (x : ℕ → ℕ) (n : ℕ) := x (1 + n)
  have hs : Measurable shift := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmap : (canonicalChainMeasure P i).map shift =
      Measure.sum (fun j => P i {j} • canonicalChainMeasure P j) := by
    ext B hB
    rw [Measure.map_apply hs hB, Measure.sum_apply _ hB, measure_shift_one P i hB]
    simp only [Measure.smul_apply, smul_eq_mul]
  change (∫⁻ x, f (shift x) ∂canonicalChainMeasure P i) = _
  rw [← lintegral_map hf hs, hmap, lintegral_sum_measure, lintegral_countable']
  simp only [lintegral_smul_measure, smul_eq_mul, mul_comm]

private theorem hittingAfter_one_eq_patched (K : ℕ) (x : ℕ → ℕ) :
    hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 1 x =
      hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0
        (Function.update x 0 (K + 1)) := by
  classical
  simp only [hittingAfter_def]
  have h (j : ℕ) : (1 ≤ j ∧ x j ∈ Iic K) ↔
      (0 ≤ j ∧ Function.update x 0 (K + 1) j ∈ Iic K) := by
    cases j with
    | zero => simp
    | succ j => simp
  simp only [h]

/-- Strict entrance is one plus the entrance time of the shifted chain. -/
private theorem strict_entrance_eq_shift (K : ℕ) (x : ℕ → ℕ) :
    ENat.toENNReal (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 1 x) =
      1 + extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K (fun n => x (1 + n)) := by
  classical
  rw [hittingAfter_one_eq_patched K x]
  have hpatch (n : ℕ) : Function.update x 0 (K + 1) (1 + n) = x (1 + n) :=
    Function.update_of_ne (by omega) _ _
  have hshift := AbsorbedConvergenceAux.hittingAfter_shift_of_notMem
    (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 1 (Function.update x 0 (K + 1)) (by
      intro l hl
      have : l = 0 := by omega
      subst l
      simp)
  let τ : ℕ∞ := hittingAfter (fun n (ω : ℕ → ℕ) => ω (1 + n)) (Iic K) 0
    (Function.update x 0 (K + 1))
  have hh : (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0
      (Function.update x 0 (K + 1)) : ℕ∞) = τ + ((1 : ℕ) : ℕ∞) := hshift
  calc
    _ = ENat.toENNReal (τ + ((1 : ℕ) : ℕ∞)) := congrArg ENat.toENNReal hh
    _ = ENat.toENNReal τ + ENat.toENNReal ((1 : ℕ) : ℕ∞) :=
      ENat.toENNReal_add τ (1 : ℕ)
    _ = _ := by
      rw [ENat.toENNReal_coe, Nat.cast_one, add_comm]
      congr 1
      unfold τ extendedAbsorptionTime
      simp only [hittingAfter_def, hpatch]

/-- The strict entrance mean is one plus the next-state average of the entrance means. -/
public theorem lintegral_strict_entrance (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K i : ℕ) :
    (∫⁻ x, ENat.toENNReal (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 1 x)
      ∂canonicalChainMeasure P i) = 1 + ∫⁻ j,
        (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
          ∂canonicalChainMeasure P j) ∂P i := by
  simp_rw [strict_entrance_eq_shift]
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_shift_one P i (measurable_extendedAbsorptionTime _ measurable_pi_apply K)]
  simp

private def survives (K n : ℕ) : Set (ℕ → ℕ) :=
  {x | ∀ k ≤ n, K < x k}

private theorem measurableSet_survives (K n : ℕ) : MeasurableSet (survives K n) := by
  rw [show survives K n = ⋂ k : Fin (n + 1), (fun x : ℕ → ℕ => x k) ⁻¹' Ioi K by
    ext x
    simp only [survives, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioi]
    exact ⟨fun h k => h k (by omega), fun h k hk => h ⟨k, by omega⟩⟩]
  exact MeasurableSet.iInter fun k => measurable_pi_apply _ MeasurableSet.of_discrete

private theorem measure_survives_succ (R : Kernel ℕ ℕ) [IsMarkovKernel R]
    (K n i : ℕ) :
    canonicalChainMeasure R i (survives K (n + 1)) =
      if K < i then (∑' j : ℕ, R i {j} * canonicalChainMeasure R j (survives K n))
      else 0 := by
  by_cases hi : K < i
  · rw [ite_eq_left hi, ← measure_shift_one R i (measurableSet_survives K n)]
    apply measure_congr
    filter_upwards [ae_apply_zero_canonicalChainMeasure R i] with x hx
    change (∀ k ≤ n + 1, K < x k) = (∀ k ≤ n, K < x (1 + k))
    apply propext
    constructor
    · intro h k hk
      exact h _ (by omega)
    · intro h k hk
      cases k with
      | zero => simpa [hx] using hi
      | succ k => simpa [Nat.add_comm] using h k (by omega)
  · rw [ite_eq_right hi]
    have hz : ∀ᵐ x ∂canonicalChainMeasure R i, x ∉ survives K (n + 1) := by
      filter_upwards [ae_apply_zero_canonicalChainMeasure R i] with x hx hxsurv
      exact hi (hx ▸ hxsurv 0 (Nat.zero_le _))
    exact compl_mem_ae_iff.mp hz

private theorem measure_survives_eq (P Q : Kernel ℕ ℕ) [IsMarkovKernel P] [IsMarkovKernel Q]
    (K : ℕ) (hPQ : ∀ i, K < i → P i = Q i) (n i : ℕ) :
    canonicalChainMeasure P i (survives K n) = canonicalChainMeasure Q i (survives K n) := by
  induction n generalizing i with
  | zero =>
    have aux (R : Kernel ℕ ℕ) [IsMarkovKernel R] :
        canonicalChainMeasure R i (survives K 0) =
          canonicalChainMeasure R i (if K < i then univ else ∅) := by
      apply measure_congr
      filter_upwards [ae_apply_zero_canonicalChainMeasure R i] with x hx
      by_cases hi : K < i <;> simp [survives, hx, hi]
    rw [aux P, aux Q]
    split_ifs <;> simp
  | succ n ih =>
    rw [measure_survives_succ P, measure_survives_succ Q]
    split_ifs with hi
    · simp only [hPQ i hi, ih]
    · rfl

/-- Equality of kernels off the entrance set preserves the first-entrance law. -/
public theorem map_entrance_eq (P Q : Kernel ℕ ℕ) [IsMarkovKernel P] [IsMarkovKernel Q]
    (K : ℕ) (hPQ : ∀ i, K < i → P i = Q i) (i : ℕ) (hi : K < i) :
    (canonicalChainMeasure P i).map (extendedAbsorptionTime (fun k x => x k) K) =
      (canonicalChainMeasure Q i).map (extendedAbsorptionTime (fun k x => x k) K) := by
  let T := extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K
  have hm : Measurable T := measurable_extendedAbsorptionTime _ measurable_pi_apply K
  change (canonicalChainMeasure P i).map T = (canonicalChainMeasure Q i).map T
  apply Measure.ext_of_Iic
  intro t
  simp only [Measure.map_apply hm measurableSet_Iic]
  by_cases ht : t = ⊤
  · simp [ht]
  by_cases ht0 : t = 0
  · subst t
    have heq : T ⁻¹' Iic 0 = {x : ℕ → ℕ | x 0 ≤ K} := by
      ext x
      exact le_bot_iff.trans extendedAbsorptionTime_eq_zero_iff
    have hz (R : Kernel ℕ ℕ) [IsMarkovKernel R] :
        canonicalChainMeasure R i {x : ℕ → ℕ | x 0 ≤ K} = 0 := by
      apply compl_mem_ae_iff.mp
      filter_upwards [ae_apply_zero_canonicalChainMeasure R i] with x hx h
      exact hi.not_ge (hx ▸ h)
    rw [heq, hz P, hz Q]
  let n := ⌊t.toReal⌋₊
  have heq : T ⁻¹' Iic t = (survives K n)ᶜ := by
    ext x
    let τ := hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0 x
    have hfloor (a : ℕ∞) : ENat.toENNReal a ≤ t ↔ a ≤ (n : ℕ∞) := by
      induction a using ENat.recTopCoe with
      | top => simp [ht]
      | coe k =>
        rw [ENat.toENNReal_coe, ENat.natCast_le_natCast,
          ← ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top k) ht, ENNReal.toReal_natCast,
          Nat.le_floor_iff ENNReal.toReal_nonneg]
    change ENat.toENNReal τ ≤ t ↔ ¬ ∀ k ≤ n, K < x k
    rw [hfloor (show ℕ∞ from τ)]
    change hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0 x ≤ (n : WithTop ℕ) ↔ _
    have hh : hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0 x ≤ (n : WithTop ℕ) ↔
        ∃ j ∈ Icc 0 n, x j ∈ Iic K := hittingAfter_le_iff
    rw [hh]
    simp [not_lt]
  rw [heq, measure_compl (measurableSet_survives K n) (measure_ne_top _ _),
    measure_compl (measurableSet_survives K n) (measure_ne_top _ _),
    measure_survives_eq P Q K hPQ, measure_univ, measure_univ]

private noncomputable abbrev entrance (K : ℕ) :=
  extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K

private theorem measurable_entrance (K : ℕ) : Measurable (entrance K) :=
  measurable_extendedAbsorptionTime _ measurable_pi_apply K

private noncomputable def killedAverage (P : Kernel ℕ ℕ) (K : ℕ) (f : ℕ → ℝ≥0∞)
    (i : ℕ) : ℝ≥0∞ :=
  if K < i then ∫⁻ j, f j ∂P i else 0

private theorem killedAverage_mono (P : Kernel ℕ ℕ) (K : ℕ) :
    Monotone (killedAverage P K) := by
  intro f g h i
  unfold killedAverage
  split_ifs
  · exact lintegral_mono h
  · rfl

private theorem killedAverage_add_mul (P : Kernel ℕ ℕ) (K : ℕ)
    (f g : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    killedAverage P K (fun i => f i + c * g i) =
      fun i => killedAverage P K f i + c * killedAverage P K g i := by
  funext i
  by_cases hi : K < i
  · simp only [killedAverage, ite_eq_left hi]
    rw [lintegral_add_left (measurable_of_countable f),
      lintegral_const_mul c (measurable_of_countable g)]
  · simp [killedAverage, hi]

private theorem killedAverage_iterate_add_mul (P : Kernel ℕ ℕ) (K r : ℕ)
    (f g : ℕ → ℝ≥0∞) (c : ℝ≥0∞) :
    (killedAverage P K)^[r] (fun i => f i + c * g i) =
      fun i => (killedAverage P K)^[r] f i + c * (killedAverage P K)^[r] g i := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply', ih, killedAverage_add_mul]

private theorem killedAverage_iterate_one (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K r : ℕ) :
    (killedAverage P K)^[r + 1] 1 = fun i => canonicalChainMeasure P i (survives K r) := by
  induction r with
  | zero =>
    funext i
    have h : canonicalChainMeasure P i (survives K 0) =
        canonicalChainMeasure P i (if K < i then univ else ∅) := by
      apply measure_congr
      filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
      by_cases hi : K < i <;> simp [survives, hx, hi]
    rw [h]
    by_cases hi : K < i <;> simp [killedAverage, hi]
  | succ r ih =>
    funext i
    rw [Function.iterate_succ_apply', ih, measure_survives_succ, killedAverage]
    split_ifs
    · rw [lintegral_countable']
      exact tsum_congr fun _ => mul_comm _ _
    · rfl

/-- Measurable comparison of first entrance with a deterministic time. -/
public theorem entrance_le_nat_iff (K r : ℕ) (x : ℕ → ℕ) :
    extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x ≤ (r : ℝ≥0∞) ↔
      ∃ k ≤ r, x k ∈ Iic K := by
  let τ : ℕ∞ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0 x
  change ENat.toENNReal τ ≤ (r : ℝ≥0∞) ↔ _
  rw [ENat.toENNReal_le_natCast]
  change hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0 x ≤ (r : WithTop ℕ) ↔ _
  have hh : hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 0 x ≤ (r : WithTop ℕ) ↔
      ∃ j ∈ Icc (0 : ℕ) r, x j ∈ Iic K := hittingAfter_le_iff
  rw [hh]
  simp only [mem_Icc, zero_le, true_and]

private noncomputable def truncatedMean (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K n i : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, min (entrance K x) (n : ℝ≥0∞) ∂canonicalChainMeasure P i

private noncomputable def entranceMean (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K i : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, entrance K x ∂canonicalChainMeasure P i

private theorem truncatedMean_eq_zero (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {K i : ℕ} (hi : i ≤ K) (n : ℕ) : truncatedMean P K n i = 0 := by
  rw [truncatedMean, ← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
  have hz : entrance K x = 0 := extendedAbsorptionTime_eq_zero_of_mem (hx ▸ hi)
  simp [hz]

private theorem entrance_eq_strict {K : ℕ} {x : ℕ → ℕ} (hx : K < x 0) :
    entrance K x = ENat.toENNReal (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic K) 1 x) := by
  unfold entrance extendedAbsorptionTime
  congr 1
  simp only [hittingAfter_def]
  have h (j : ℕ) : (0 ≤ j ∧ x j ∈ Iic K) ↔ (1 ≤ j ∧ x j ∈ Iic K) := by
    cases j with
    | zero => simp [hx.not_ge]
    | succ j => simp
  have he : (∃ j : ℕ, 0 ≤ j ∧ x j ∈ Iic K) ↔ ∃ j : ℕ, 1 ≤ j ∧ x j ∈ Iic K :=
    exists_congr h
  have hs : {j : ℕ | 0 ≤ j ∧ x j ∈ Iic K} = {j : ℕ | 1 ≤ j ∧ x j ∈ Iic K} :=
    Set.ext h
  rw [propext he, hs]

private theorem truncatedMean_succ (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    {K i : ℕ} (hi : K < i) (n : ℕ) :
    truncatedMean P K (n + 1) i = 1 + killedAverage P K (truncatedMean P K n) i := by
  rw [truncatedMean, killedAverage, ite_eq_left hi]
  have hm : Measurable (fun x => min (entrance K x) (n : ℝ≥0∞)) :=
    (measurable_entrance K).min measurable_const
  calc
    _ = ∫⁻ x, 1 + min (entrance K (fun k => x (1 + k))) (n : ℝ≥0∞)
        ∂canonicalChainMeasure P i := by
      apply lintegral_congr_ae
      filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
      rw [entrance_eq_strict (show K < x 0 by simpa only [hx] using hi),
        strict_entrance_eq_shift, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ≥0∞), add_min]
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_shift_one P i hm]
      simp only [measure_univ, mul_one, truncatedMean]

private theorem entranceMean_eq_iSup (P : Kernel ℕ ℕ) [IsMarkovKernel P] (K i : ℕ) :
    entranceMean P K i = ⨆ n, truncatedMean P K n i := by
  unfold entranceMean truncatedMean
  rw [← lintegral_iSup
    (fun n => (measurable_entrance K).min (measurable_const (a := (n : ℝ≥0∞))))
    (fun n m hnm x => min_le_min_left _ (Nat.cast_le.mpr hnm))]
  apply lintegral_congr
  intro x
  refine le_antisymm ?_ (iSup_le fun _ => min_le_left _ _)
  by_cases h : entrance K x = ⊤
  · simp [h, ENNReal.iSup_natCast]
  · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    exact (min_eq_left hn.le).ge.trans (le_iSup (fun n : ℕ => min (entrance K x) n) n)

private theorem entranceMean_succ (P : Kernel ℕ ℕ) [IsMarkovKernel P] {K i : ℕ}
    (hi : K < i) :
    entranceMean P K i = 1 + (∫⁻ j, entranceMean P K j ∂P i) := by
  unfold entranceMean entrance
  rw [← lintegral_strict_entrance P K i]
  apply lintegral_congr_ae
  filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with x hx
  exact entrance_eq_strict (show K < x 0 by simpa only [hx] using hi)

private theorem truncatedMean_le_iterate (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (K n r : ℕ) :
    truncatedMean P K (n + r) ≤
      fun i => (r : ℝ≥0∞) + (killedAverage P K)^[r] (truncatedMean P K n) i := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro i
    by_cases hi : K < i
    · rw [Nat.add_succ, truncatedMean_succ P hi, Function.iterate_succ_apply']
      refine (add_le_add_right (killedAverage_mono P K ih i) 1).trans ?_
      simp only [killedAverage, ite_eq_left hi]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        Nat.cast_succ]
      exact le_of_eq (by ac_rfl)
    · rw [truncatedMean_eq_zero P (le_of_not_gt hi)]
      exact bot_le

/-- Bounded-access attempts at the finite band transfer a weighted entrance mean bound. -/
public theorem canonicalChain_entrance_mean_le_of_foster_return
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ} (hKM : K ≤ M)
    (V : ℕ → ℝ≥0∞) (hV : ∀ j, V j ≠ ⊤)
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hstep : ∀ j, K < j → (∫⁻ k, V k ∂P j) ≤ A * (1 + V j))
    (hmeanM : ∀ j, (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
      ∂canonicalChainMeasure P j) ≤ B * (1 + V j))
    (haccess : ∀ j, K < j → j ≤ M → ∃ r : ℕ, 0 <
      (canonicalChainMeasure P j).real {x | ∃ k ≤ r, x k ∈ Iic K}) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ j,
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K x
        ∂canonicalChainMeasure P j) ≤ D * (1 + V j) := by
  classical
  let T := killedAverage P K
  let U := entranceMean P M
  let G : ℕ → ℝ≥0∞ := fun j => 1 + V j
  let F := truncatedMean P K
  have hG : T G ≤ fun j => (1 + A) * G j := by
    intro j
    by_cases hj : K < j
    · simp only [T, killedAverage, ite_eq_left hj, G]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, add_mul,
        one_mul]
      exact add_le_add (by simp) (hstep j hj)
    · change killedAverage P K G j ≤ _
      simp [killedAverage, hj]
  have hGU (r : ℕ) : T^[r] U ≤ fun j => B * (1 + A) ^ r * G j := by
    induction r with
    | zero =>
      intro j
      rw [Function.iterate_zero_apply]
      change U j ≤ B * (1 + A) ^ 0 * G j
      rw [pow_zero, mul_one]
      exact hmeanM j
    | succ r ih =>
      intro j
      rw [Function.iterate_succ_apply']
      have h := killedAverage_mono P K ih j
      refine h.trans ?_
      by_cases hj : K < j
      · simp only [killedAverage, ite_eq_left hj]
        rw [lintegral_const_mul _ (measurable_of_countable G), pow_succ]
        rw [show B * ((1 + A) ^ r * (1 + A)) * G j =
          (B * (1 + A) ^ r) * ((1 + A) * G j) by ac_rfl]
        apply mul_le_mul_right
        simpa only [T, killedAverage, ite_eq_left hj] using hG j
      · simp [killedAverage, hj]
  let S := Finset.Ioc K M
  have hlocal (j : ℕ) (hj : j ∈ S) :
      ∃ r : ℕ, 0 < r ∧ (T^[r] 1) j < 1 := by
    have hj' := Finset.mem_Ioc.mp hj
    obtain ⟨r, hr⟩ := haccess j hj'.1 hj'.2
    refine ⟨r + 1, by omega, ?_⟩
    rw [killedAverage_iterate_one]
    have heq : survives K r = {x | ∃ k ≤ r, x k ∈ Iic K}ᶜ := by
      ext x
      simp [survives, not_le]
    have hm : MeasurableSet {x : ℕ → ℕ | ∃ k ≤ r, x k ∈ Iic K} := by
      simpa only [heq, compl_compl] using (measurableSet_survives K r).compl
    change canonicalChainMeasure P j (survives K r) < 1
    rw [heq, measure_compl hm (measure_ne_top _ _), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.toReal_pos_iff.mp hr).1.ne'
  have hexists (j : ℕ) (hj : j ∈ S) :
      ∃ r : ℕ, ∃ d : ℝ≥0∞, 0 < r ∧ d ≠ ⊤ ∧ (r : ℝ≥0∞) + B * (1 + A) ^ r * G j ≤ d ∧
        ∀ z, d ≤ z → (r : ℝ≥0∞) + B * (1 + A) ^ r * G j +
          z * (T^[r] 1) j ≤ z := by
    obtain ⟨r, hrpos, hr⟩ := hlocal j hj
    let L : ℝ≥0∞ := r + B * (1 + A) ^ r * G j
    let ρ := (T^[r] 1) j
    have hρ : ρ < 1 := hr
    have hL : L ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top r,
      ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hB (ENNReal.pow_ne_top (ENNReal.add_ne_top.mpr
          ⟨ENNReal.one_ne_top, hA⟩)))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hV j⟩)⟩
    have hgap : 1 - ρ ≠ 0 := tsub_pos_of_lt hρ |>.ne'
    have hgapt : 1 - ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    let d := L * (1 - ρ)⁻¹
    have hd : d ≠ ⊤ := ENNReal.mul_ne_top hL (ENNReal.inv_ne_top.mpr hgap)
    have hm : d * (1 - ρ) = L := by
      dsimp [d]
      rw [mul_assoc, ENNReal.inv_mul_cancel hgap hgapt, mul_one]
    have hone : (1 - ρ) + ρ = 1 := tsub_add_cancel_of_le hρ.le
    have haux (z : ℝ≥0∞) : z * (1 - ρ) + z * ρ = z := by
      rw [← mul_add, hone, mul_one]
    refine ⟨r, d, hrpos, hd, ?_, ?_⟩
    · change L ≤ d
      rw [← hm]
      simpa using mul_le_mul_right (show 1 - ρ ≤ 1 from tsub_le_self) d
    · intro z hz
      change L + z * ρ ≤ z
      calc
        L + z * ρ = d * (1 - ρ) + z * ρ := by rw [hm]
        _ ≤ z * (1 - ρ) + z * ρ := add_le_add_left (mul_le_mul_left hz _) _
        _ = z := haux z
  choose r d hrpos hd hcost hcontract using hexists
  let D₀ := ∑ j : S, d j j.property
  have hD₀ : D₀ ≠ ⊤ := by
    apply ENNReal.sum_ne_top.mpr
    intro j _
    exact hd j j.property
  have hdD (j : ℕ) (hj : j ∈ S) : d j hj ≤ D₀ :=
    Finset.single_le_sum (f := fun j : S => d j j.property)
      (fun _ _ => zero_le) (Finset.mem_univ (⟨j, hj⟩ : S))
  have hF (n : ℕ) : F n ≤ fun j => U j + D₀ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j
      by_cases hjM : M < j
      · have hjK := hKM.trans_lt hjM
        cases n with
        | zero => simp [F, truncatedMean]
        | succ n =>
          change truncatedMean P K (n + 1) j ≤ entranceMean P M j + D₀
          rw [truncatedMean_succ P hjK, entranceMean_succ P hjM]
          have he := killedAverage_mono P K (ih n (Nat.lt_succ_self n)) j
          exact (add_le_add_right he 1).trans (by
            simp only [killedAverage, ite_eq_left hjK]
            rw [lintegral_add_right U (measurable_const (a := D₀)), lintegral_const,
              measure_univ, mul_one, add_assoc])
      · by_cases hjK : K < j
        · have hjS : j ∈ S := Finset.mem_Ioc.mpr ⟨hjK, le_of_not_gt hjM⟩
          have hctr := hcontract j hjS D₀ (hdD j hjS)
          by_cases hrn : r j hjS ≤ n
          · let m := n - r j hjS
            have hmn : m < n := by
              have := hrpos j hjS
              dsimp [m]
              omega
            calc
              F n j ≤ (r j hjS : ℝ≥0∞) + T^[r j hjS] (F m) j := by
                have h := truncatedMean_le_iterate P K m (r j hjS) j
                rwa [Nat.sub_add_cancel hrn] at h
              _ ≤ (r j hjS : ℝ≥0∞) + (T^[r j hjS] U j + D₀ * T^[r j hjS] 1 j) := by
                rw [← congrFun (killedAverage_iterate_add_mul P K _ U 1 D₀) j]
                simpa only [Pi.one_apply, mul_one] using
                  add_le_add_right ((killedAverage_mono P K).iterate _ (ih m hmn) j)
                    (r j hjS : ℝ≥0∞)
              _ ≤ D₀ := by
                rw [← add_assoc]
                exact (add_le_add (add_le_add_right (hGU _ j) _) le_rfl).trans hctr
              _ ≤ U j + D₀ := by simp
          · have htr : F n j ≤ (n : ℝ≥0∞) := by
              change (∫⁻ x, min (entrance K x) (n : ℝ≥0∞) ∂canonicalChainMeasure P j) ≤ _
              refine (lintegral_mono (fun x => min_le_right (entrance K x) _)).trans_eq ?_
              rw [lintegral_const, measure_univ, mul_one]
            exact htr.trans ((Nat.cast_le.mpr (le_of_not_ge hrn)).trans
              ((le_self_add.trans (hcost j hjS)).trans ((hdD j hjS).trans (by simp))))
        · change truncatedMean P K n j ≤ _
          rw [truncatedMean_eq_zero P (le_of_not_gt hjK)]
          exact bot_le
  refine ⟨B + D₀, ENNReal.add_ne_top.mpr ⟨hB, hD₀⟩, fun j => ?_⟩
  change entranceMean P K j ≤ _
  rw [entranceMean_eq_iSup]
  calc
    _ ≤ U j + D₀ := iSup_le fun n => hF n j
    _ ≤ B * G j + D₀ := add_le_add_left (hmeanM j) _
    _ ≤ (B + D₀) * G j := by
      rw [add_mul]
      apply add_le_add_right
      simpa using mul_le_mul_right (show 1 ≤ G j by simp [G]) D₀

/-- Positive entrance probability at an unbounded time implies bounded-time accessibility. -/
public theorem exists_bounded_access (μ : Measure (ℕ → ℕ)) [IsFiniteMeasure μ] (K : ℕ)
    (h : 0 < μ.real {x | ∃ k, x k ∈ Iic K}) :
    ∃ r : ℕ, 0 < μ.real {x | ∃ k ≤ r, x k ∈ Iic K} := by
  let E (r : ℕ) : Set (ℕ → ℕ) := {x | ∃ k ≤ r, x k ∈ Iic K}
  have hE : (⋃ r, E r) = {x : ℕ → ℕ | ∃ k, x k ∈ Iic K} := by
    ext x
    simp only [E, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, k, le_rfl, hk⟩⟩
  have hpos := (ENNReal.toReal_pos_iff.mp h).1
  rw [← hE] at hpos
  obtain ⟨r, hr⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos.ne'
  exact ⟨r, ENNReal.toReal_pos hr.ne' (measure_ne_top _ _)⟩

/-- A power Foster bound supplies a weighted first-moment bound at the drift level. -/
public theorem exists_foster_mean_majorant {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {M : ℕ} {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (ha : ∀ j, 0 ≤ a j) (hpos : ∀ j, M < j → 0 < a j)
    (hint : ∀ j, M < j → Integrable (fun k => a k ^ p) (P j))
    (hd : ∀ j, M < j →
      (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j,
      (∫⁻ x, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M x
        ∂canonicalChainMeasure P j) ≤ B * (1 + ENNReal.ofReal (a j ^ p)) := by
  obtain ⟨C, hC, hpow⟩ := exists_absorptionTime_rpow_bound
    (BGW.Probability.IsFosterExponentPair.of_one_le hp) hc
  let B := 1 + ENNReal.ofReal C
  refine ⟨B, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩, fun j => ?_⟩
  let T := entrance M
  have h := hpow ha hpos hint hd j
  calc
    _ ≤ ∫⁻ x, 1 + T x ^ p ∂canonicalChainMeasure P j := by
      apply lintegral_mono
      intro x
      by_cases h : 1 ≤ T x
      · exact (by
          simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h hp :
            T x ≤ T x ^ p).trans (by simp)
      · exact (le_of_not_ge h).trans (by simp)
    _ = 1 + (∫⁻ x, T x ^ p ∂canonicalChainMeasure P j) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ 1 + ENNReal.ofReal C * ENNReal.ofReal (a j ^ p) := by
      rw [← ENNReal.ofReal_mul hC.le]
      exact add_le_add_right h _
    _ ≤ _ := by
      rw [show B * (1 + ENNReal.ofReal (a j ^ p)) =
        (1 + ENNReal.ofReal C * ENNReal.ofReal (a j ^ p)) +
          (ENNReal.ofReal C + ENNReal.ofReal (a j ^ p)) by dsimp [B]; ring]
      exact le_self_add

end BGW.Probability.TimeChange.FosterEstimates
