/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialWinner

/-!
# Finite exponential residual clocks

This module proves fixed-shift memorylessness and the exact restricted joint
winner--minimum--residual factorization for a finite exponential race.

## Provenance

The statements and definition bodies below are adapted from the formalization accompanying
[BellinBlancRenaudieKammererKortchemski2023], with namespace `Freezing1.SIR` changed to
`BGW.Probability`: `exponential_residual_law`,
`independent_exponential_residual_law`, `exponentialPDF_mul_exponential_weight`,
`exponential_weighted_law`, `expMeasure_ae_nonneg`, `allAfterFirst`, `splitClockResidual`,
`measurableSet_allAfterFirst`, `measurable_splitClockResidual`,
`split_exponential_winner_residual_law`, `winnerResidual`, `measurable_winnerResidual`,
`independent_exponential_winner_residual_law`, `clockWins_earliestClock`, and
`independent_exponential_winner_minimum_residual_law`. The proofs were written for this library.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

/-- Memorylessness after a fixed nonnegative shift, with the mass of the retained tail as the
measure scalar. -/
theorem exponential_residual_law {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ((expMeasure r).restrict (Ioi s)).map (fun t : ℝ => t - s) =
      ENNReal.ofReal (Real.exp (-(r * s))) • expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  apply Measure.ext_of_Iic
  intro x
  have hm : Measurable (fun t : ℝ => t - s) := measurable_sub_const s
  rw [Measure.map_apply hm measurableSet_Iic,
    Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply]
  have hpre : (fun t : ℝ => t - s) ⁻¹' Iic x ∩ Ioi s = Ioc s (x + s) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
    constructor
    · rintro ⟨htx, hts⟩
      exact ⟨hts, by linarith⟩
    · rintro ⟨hts, htx⟩
      exact ⟨by linarith, hts⟩
  rw [hpre]
  by_cases hx : 0 ≤ x
  · have hxs : 0 ≤ x + s := add_nonneg hx hs
    have htail : Ioi (x + s) ⊆ Ioi s := Ioi_subset_Ioi (by linarith)
    have hmeasure : expMeasure r (Ioc s (x + s)) =
        expMeasure r (Ioi s) - expMeasure r (Ioi (x + s)) := by
      rw [← Ioi_sdiff_Ioi, measure_sdiff htail nullMeasurableSet_Ioi (measure_ne_top _ _)]
    rw [hmeasure, expMeasure_Ioi_of_nonneg hr hs, expMeasure_Ioi_of_nonneg hr hxs,
      ← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      expMeasure_Ioi_of_nonneg hr hx]
    rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (Real.exp_pos _).le, smul_eq_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [show -(r * (x + s)) = -(r * s) + -(r * x) by ring, Real.exp_add]
    ring
  · have hxn : x < 0 := lt_of_not_ge hx
    have hempty : Ioc s (x + s) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      linarith [ht.1, ht.2]
    have hzero : expMeasure r (Iic x) = 0 := by
      rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
        expMeasure_Ioi_of_neg hr hxn]
      simp
    rw [hempty, hzero]
    simp

/-- Simultaneous fixed-shift memorylessness of a finite independent exponential product.
The index type may be empty, in which case both sides equal the unit point mass. -/
theorem independent_exponential_residual_law {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) {s : ℝ} (hs : 0 ≤ s) :
    ((Measure.pi (fun j => expMeasure (rate j))).restrict {t | ∀ j, s < t j}).map
      (fun t : ι → ℝ => fun j => t j - s) =
      ENNReal.ofReal (Real.exp (-((∑ j, rate j) * s))) •
        Measure.pi (fun j => expMeasure (rate j)) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  have htail : {t : ι → ℝ | ∀ j, s < t j} = Set.univ.pi (fun _ => Ioi s) := by
    ext t
    simp [Set.mem_pi]
  rw [htail, Measure.restrict_pi_pi]
  rw [Measure.pi_map_pi (fun j => (measurable_sub_const s).aemeasurable)]
  simp_rw [exponential_residual_law (hr _) hs]
  have : ∀ j, IsFiniteMeasure
      (ENNReal.ofReal (Real.exp (-(rate j * s))) • expMeasure (rate j)) :=
    fun j => Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hpi : Measure.pi (fun j =>
        ENNReal.ofReal (Real.exp (-(rate j * s))) • expMeasure (rate j)) =
      (∏ j, ENNReal.ofReal (Real.exp (-(rate j * s)))) •
        Measure.pi (fun j => expMeasure (rate j)) := by
    apply Measure.pi_eq
    intro A hA
    simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul,
      Finset.prod_mul_distrib]
  rw [hpi, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le),
    ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- The pointwise identity behind exponential tilt by an exponential weight. Valid for all real
`x`; both sides vanish for `x < 0`. Helper lemma. -/
theorem exponentialPDF_mul_exponential_weight {a b : ℝ}
    (ha : 0 < a) (hab : 0 < a + b) (x : ℝ) :
    exponentialPDF a x * ENNReal.ofReal (Real.exp (-(b * x))) =
      ENNReal.ofReal (a / (a + b)) * exponentialPDF (a + b) x := by
  by_cases hx : 0 ≤ x
  · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
      ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (div_nonneg ha.le hab.le)]
    congr 1
    have hne : a + b ≠ 0 := ne_of_gt hab
    rw [show -((a + b) * x) = -(a * x) + -(b * x) by ring, Real.exp_add]
    field_simp [hne]
  · have hn : x < 0 := by linarith
    rw [exponentialPDF_of_neg hn, exponentialPDF_of_neg hn, zero_mul, mul_zero]

/-- Exponential tilt of an exponential law gives a scalar multiple of the summed-rate law. The
scalar is a winner probability when `b > 0`; under the stated hypotheses it may exceed one.
Helper lemma. -/
theorem exponential_weighted_law {a b : ℝ} (ha : 0 < a) (hab : 0 < a + b) :
    (expMeasure a).withDensity (fun s : ℝ => ENNReal.ofReal (Real.exp (-(b * s)))) =
      ENNReal.ofReal (a / (a + b)) • expMeasure (a + b) := by
  have hw : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(b * s)))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal
  change (volume.withDensity (exponentialPDF a)).withDensity
      (fun s : ℝ => ENNReal.ofReal (Real.exp (-(b * s)))) =
    ENNReal.ofReal (a / (a + b)) • volume.withDensity (exponentialPDF (a + b))
  rw [← withDensity_mul volume (measurable_exponentialPDF a) hw]
  have heq : exponentialPDF a * (fun s : ℝ => ENNReal.ofReal (Real.exp (-(b * s)))) =
      ENNReal.ofReal (a / (a + b)) • exponentialPDF (a + b) := by
    funext x
    exact exponentialPDF_mul_exponential_weight ha hab x
  rw [heq, withDensity_smul _ (measurable_exponentialPDF (a + b))]

/-- Positive-rate exponential time is almost surely nonnegative. Helper lemma. -/
theorem expMeasure_ae_nonneg {a : ℝ} (ha : 0 < a) :
    ∀ᵐ s ∂expMeasure a, 0 ≤ s := by
  have := isProbabilityMeasure_expMeasure ha
  rw [ae_iff]
  have hset : {s : ℝ | ¬0 ≤ s} = Iio 0 := by
    ext s
    simp
  rw [hset]
  change (volume.withDensity (exponentialPDF a)) (Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio,
    lintegral_exponentialPDF_of_nonpos (le_refl 0)]

/-- In a split clock product, the first clock is strictly earlier than all remaining clocks.
Helper definition. -/
def allAfterFirst {ι : Type*} : Set (ℝ × (ι → ℝ)) :=
  {z | ∀ j, z.1 < z.2 j}

/-- Keep the selected time and subtract it from every remaining clock. Helper definition. -/
def splitClockResidual {ι : Type*} (z : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) :=
  (z.1, fun j => z.2 j - z.1)

/-- The strictly-after-first event is measurable for a finite remaining family. Helper lemma. -/
theorem measurableSet_allAfterFirst {ι : Type*} [Fintype ι] :
    MeasurableSet (allAfterFirst (ι := ι)) := by
  have he : allAfterFirst (ι := ι) =
      ⋂ j : ι, {z : ℝ × (ι → ℝ) | z.1 < z.2 j} := by
    ext z
    simp [allAfterFirst]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)

/-- The selected-time/residual map is measurable without a finiteness assumption. Helper lemma. -/
theorem measurable_splitClockResidual {ι : Type*} :
    Measurable (splitClockResidual (ι := ι)) := by
  exact measurable_fst.prodMk <| Measurable.of_eval fun j =>
    ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst

/-- Exact restricted law of selected time and residual clocks after splitting off one clock.
The remaining family may be empty. Helper lemma. -/
theorem split_exponential_winner_residual_law {ι : Type*} [Fintype ι]
    {a : ℝ} (ha : 0 < a) (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) :
    (((expMeasure a).prod (Measure.pi (fun j => expMeasure (rate j)))).restrict
      allAfterFirst).map splitClockResidual =
      ENNReal.ofReal (a / (a + ∑ j, rate j)) •
        ((expMeasure (a + ∑ j, rate j)).prod
          (Measure.pi (fun j => expMeasure (rate j)))) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  have hsum : 0 < a + ∑ j, rate j := by
    exact add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun j _ => (hr j).le)
  have hw : Measurable (fun s : ℝ =>
      ENNReal.ofReal (Real.exp (-((∑ j, rate j) * s)))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal
  ext A hA
  rw [Measure.map_apply measurable_splitClockResidual hA,
    Measure.restrict_apply (measurable_splitClockResidual hA),
    Measure.prod_apply ((measurable_splitClockResidual hA).inter
      measurableSet_allAfterFirst)]
  have hsections : (fun s : ℝ => (Measure.pi (fun j => expMeasure (rate j)))
      (Prod.mk s ⁻¹' (splitClockResidual ⁻¹' A ∩ allAfterFirst))) =ᵐ[expMeasure a]
      (fun s : ℝ => ENNReal.ofReal (Real.exp (-((∑ j, rate j) * s))) *
        (Measure.pi (fun j => expMeasure (rate j))) (Prod.mk s ⁻¹' A)) := by
    filter_upwards [expMeasure_ae_nonneg ha] with s hs
    have hmap := congrArg (fun μ : Measure (ι → ℝ) => μ (Prod.mk s ⁻¹' A))
      (independent_exponential_residual_law rate hr hs)
    have hm : Measurable (fun t : ι → ℝ => fun j => t j - s) := by fun_prop
    rw [Measure.map_apply hm (measurable_prodMk_left hA),
      Measure.restrict_apply (hm (measurable_prodMk_left hA)),
      Measure.smul_apply, smul_eq_mul] at hmap
    exact hmap
  rw [lintegral_congr_ae hsections]
  change (∫⁻ s : ℝ,
    ((fun s : ℝ => ENNReal.ofReal (Real.exp (-((∑ j, rate j) * s)))) *
      (fun s => (Measure.pi (fun j => expMeasure (rate j)))
        (Prod.mk s ⁻¹' A))) s ∂expMeasure a) = _
  rw [← lintegral_withDensity_eq_lintegral_mul (expMeasure a) hw
      (measurable_measure_prodMk_left hA),
    exponential_weighted_law ha hsum, lintegral_smul_measure,
    ← Measure.prod_apply hA, ← Measure.smul_apply]

/-- Keep the selected clock and subtract it from all nonselected clocks. Helper definition. -/
def winnerResidual {ι : Type*} (i : ι) (t : ι → ℝ) : ℝ × ({j // j ≠ i} → ℝ) :=
  (t i, fun j => t j - t i)

/-- The selected-time/residual map is measurable. -/
theorem measurable_winnerResidual {ι : Type*} (i : ι) :
    Measurable (winnerResidual i) := by
  exact (measurable_pi_apply i).prodMk <| Measurable.of_eval fun j =>
    (measurable_pi_apply (j : ι)).sub (measurable_pi_apply i)

/-- Exact joint law of winning time and nonwinning residuals, restricted to a designated strict
winner. This also covers a singleton family. -/
theorem independent_exponential_winner_residual_law {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) (i : ι) :
    ((Measure.pi (fun j => expMeasure (rate j))).restrict (clockWins i)).map
      (winnerResidual i) = ENNReal.ofReal (rate i / ∑ j, rate j) •
        ((expMeasure (∑ j, rate j)).prod
          (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j)))) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  let g : (ι → ℝ) → ℝ × ({j // j ≠ i} → ℝ) :=
    fun t => (t i, fun j => t j)
  have hg : Measurable g :=
    (measurable_pi_apply i).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (j : ι))
  have hW : clockWins i = g ⁻¹' allAfterFirst := by
    ext t
    simp only [clockWins, Set.mem_ofPred_eq, Set.mem_preimage, allAfterFirst, g]
    constructor
    · intro ht j
      exact ht j j.property
    · intro ht j hj
      exact ht ⟨j, hj⟩
  rw [hW]
  calc
    ((Measure.pi (fun j => expMeasure (rate j))).restrict
        (g ⁻¹' allAfterFirst)).map (winnerResidual i) =
        (((Measure.pi (fun j => expMeasure (rate j))).restrict
          (g ⁻¹' allAfterFirst)).map g).map splitClockResidual := by
      rw [Measure.map_map measurable_splitClockResidual hg]
      rfl
    _ = (((Measure.pi (fun j => expMeasure (rate j))).map g).restrict
        allAfterFirst).map splitClockResidual := by
      rw [Measure.restrict_map hg measurableSet_allAfterFirst]
    _ = (((expMeasure (rate i)).prod
        (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j)))).restrict
          allAfterFirst).map splitClockResidual := by
      rw [independent_clock_split_law rate hr i]
    _ = _ := by
      rw [split_exponential_winner_residual_law (hr i)
        (fun j : {j // j ≠ i} => rate j) (fun j => hr j), sum_rate_split rate i]

/-- On the event that clock `i` wins strictly, its time is the minimum of the whole family.
The `[Nonempty ι]` instance is only needed to typecheck `earliestClock`; it follows from `i : ι`,
so a consumer may use `haveI : Nonempty ι := ⟨i⟩`. -/
theorem clockWins_earliestClock {ι : Type*} [Fintype ι] [Nonempty ι]
    {i : ι} {t : ι → ℝ} (hi : t ∈ clockWins i) : earliestClock t = t i := by
  apply le_antisymm
  · exact Finset.inf'_le t (Finset.mem_univ i)
  · apply Finset.le_inf'
    intro j _
    by_cases hji : j = i
    · simp [hji]
    · exact (hi j hji).le

/-- Exact restricted joint law of actual minimum and residuals. The winner factor multiplies the
independent product of the summed-rate minimum and original-rate residuals. The `[Nonempty ι]`
instance is only needed to typecheck `earliestClock`; it follows from `i : ι`, so a consumer may
use `haveI : Nonempty ι := ⟨i⟩`. -/
theorem independent_exponential_winner_minimum_residual_law {ι : Type*}
    [Fintype ι] [Nonempty ι] (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) (i : ι) :
    ((Measure.pi (fun j => expMeasure (rate j))).restrict (clockWins i)).map
      (fun t : ι → ℝ => (earliestClock t,
        fun j : {j // j ≠ i} => t j - earliestClock t)) =
      ENNReal.ofReal (rate i / ∑ j, rate j) •
        ((expMeasure (∑ j, rate j)).prod
          (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j)))) := by
  have heq : (fun t : ι → ℝ => (earliestClock t,
      fun j : {j // j ≠ i} => t j - earliestClock t)) =ᵐ[
        (Measure.pi (fun j => expMeasure (rate j))).restrict (clockWins i)]
      winnerResidual i := by
    filter_upwards [ae_restrict_mem (measurableSet_clockWins i)] with t ht
    simp only [winnerResidual]
    rw [clockWins_earliestClock ht]
  rw [Measure.map_congr heq]
  exact independent_exponential_winner_residual_law rate hr i

end BGW.Probability
