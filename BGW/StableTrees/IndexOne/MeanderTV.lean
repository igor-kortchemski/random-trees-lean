/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.LastLadder
public import BGW.Probability.RandomWalk.NegativeDriftPathTV
public import BGW.StableTrees.IndexOne.LadderTimes

import all BGW.Analysis.RegularVariation.GeneratingTauberian
import all BGW.StableTrees.IndexOne.MeanderTVAux
import all BGW.StableTrees.IndexOne.MeanderTVCompareAux
import BGW.StableTrees.Attraction.TailTransfer
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The index-one meander three-block approximation

The explicit Cauchy ladder scale gives the last-ladder limit laws. The finite three-block law
mixes a conditioned prefix, one large jump, and an independent suffix with last-ladder weights.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open BGW.Analysis.RegularVariation
open scoped Topology ENNReal BigOperators

namespace BGW.StableTrees.IndexOne

open BGW.Probability.RandomWalk
open BGW.Probability.TotalVariation

private theorem continuous_generatingBase : Continuous generatingBase := by
  have hmax : Continuous (fun x : ℝ => max 1 x) := continuous_const.max continuous_id
  exact continuous_const.sub (hmax.inv₀ fun x =>
    (zero_lt_one.trans_le (le_max_left (1 : ℝ) x)).ne')

/-- The explicit Cauchy ladder scale is continuous for every probability step law. -/
theorem continuous_cauchyLambda (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Continuous (cauchyLambda ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Real.continuous_exp.continuousAt.comp
  have hc : ∀ k, 0 ≤ sumTail ν (k + 1) := fun _ => measureReal_nonneg
  have hbdd : BddAbove (Set.range (sumTail ν)) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ measureReal_le_one⟩
  let y := x + 1
  let r := generatingBase y
  have hr0 : 0 ≤ r := (generatingBase_mem_Ico y).1
  have hr1 : r < 1 := (generatingBase_mem_Ico y).2
  have hcont : ContinuousOn (fun z : ℝ =>
      ∑' k : ℕ, sumTail ν (k + 1) / ((k : ℝ) + 1) * generatingBase z ^ (k + 1))
      (Set.Iio y) := by
    apply continuousOn_tsum (u := fun k : ℕ => r ^ (k + 1))
    · intro k
      exact (continuous_const.mul (continuous_generatingBase.pow (k + 1))).continuousOn
    · exact (summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)
    · intro k z hz
      have hzy : generatingBase z ≤ r := generatingBase_mono (le_of_lt hz)
      have hsum : sumTail ν (k + 1) / ((k : ℝ) + 1) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hm : sumTail ν (k + 1) ≤ 1 := measureReal_le_one
        nlinarith
      rw [norm_mul, norm_div, Real.norm_of_nonneg (hc k), norm_pow,
        Real.norm_of_nonneg (generatingBase_mem_Ico z).1]
      calc
        sumTail ν (k + 1) / |(k : ℝ) + 1| * generatingBase z ^ (k + 1) ≤
            1 * r ^ (k + 1) := by
          apply mul_le_mul
          · simpa only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)] using hsum
          · exact pow_le_pow_left₀ (generatingBase_mem_Ico z).1 hzy (k + 1)
          · exact pow_nonneg (generatingBase_mem_Ico z).1 _
          · exact zero_le_one
        _ = r ^ (k + 1) := one_mul _
  exact hcont.continuousAt (Iio_mem_nhds (show x < y by simp [y]))

/-- For an index-one step law, the Cauchy ladder scale is strictly increasing from one onward.
-/
theorem strictMonoOn_cauchyLambda {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) : StrictMonoOn (cauchyLambda ν) (Set.Ici 1) := by
  have hc : ∀ k, 0 ≤ sumTail ν (k + 1) := fun _ => measureReal_nonneg
  have hbdd : BddAbove (Set.range (sumTail ν)) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ measureReal_le_one⟩
  have hsumOne : 0 < sumTail ν 1 := by
    rw [sumTail_eq_infinitePi]
    simp only [Finset.sum_range_one]
    have he : {ω : ℕ → ℤ | 0 ≤ ω 0} =
        (fun ω : ℕ → ℤ => ω 0) ⁻¹' Set.Ici 0 := rfl
    rw [he, ← map_measureReal_apply (measurable_pi_apply 0) MeasurableSet.of_discrete,
      Measure.infinitePi_map_eval]
    exact (hν.tail_pos 0).trans_le
      (measureReal_mono (fun z hz => by
        change (0 : ℤ) ≤ z
        change (0 : ℝ) < (z : ℝ) at hz
        exact_mod_cast hz.le) (measure_ne_top ν _))
  intro x hx y hy hxy
  have hbxy : generatingBase x < generatingBase y := by
    have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx
    simp only [generatingBase, max_eq_right hx, max_eq_right hy]
    simpa only [one_div] using sub_lt_sub_left (one_div_lt_one_div_of_lt hx0 hxy) 1
  change Real.exp _ < Real.exp _
  apply Real.exp_lt_exp.2
  refine Summable.tsum_lt_tsum_of_nonneg
    (f := fun k : ℕ => sumTail ν (k + 1) / ((k : ℝ) + 1) * generatingBase x ^ (k + 1))
    (g := fun k : ℕ => sumTail ν (k + 1) / ((k : ℝ) + 1) * generatingBase y ^ (k + 1))
    (i := 0) (fun k => mul_nonneg (div_nonneg (hc k) (by positivity))
      (pow_nonneg (generatingBase_mem_Ico x).1 _)) ?_ ?_
    (summable_expLogSeries_terms hc hbdd y)
  · intro k
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (generatingBase_mem_Ico x).1 (generatingBase_mono hxy.le) _)
      (div_nonneg (hc k) (by positivity))
  · simpa only [Nat.cast_zero, zero_add, pow_one, div_one] using
      mul_lt_mul_of_pos_left hbxy hsumOne

/-- For a centred index-one step law, the explicit slowly varying ladder scale diverges. -/
theorem tendsto_cauchyLambda_atTop {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0) : Tendsto (cauchyLambda ν) atTop atTop := by
  rw [(monotone_cauchyLambda ν).tendsto_atTop_atTop_iff]
  intro B
  by_contra h
  push Not at h
  exact cauchy_entranceTail_not_summable hν hmean
    (summable_entranceTail_of_bounded_cauchyLambda hν hmean (fun n : ℕ => h n))

private theorem tendsto_weighted_sum_ratio
    {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) {v : ℕ → ℕ → ℝ} {k : ℕ → ℕ}
    (hw : ∀ᶠ n : ℕ in atTop, 0 < v n 0)
    (huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      j ≤ k n → |v n j / v n 0 - 1| < ε)
    (hqpos : ∀ᶠ n : ℕ in atTop, 0 < ∑ j ∈ Finset.range (k n + 1), u j) :
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (k n + 1), u j * v n j) /
        (v n 0 * ∑ j ∈ Finset.range (k n + 1), u j)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [huniform (ε / 2) (half_pos hε), hqpos, hw] with n hn hqn hwn
  let D := v n 0 * ∑ j ∈ Finset.range (k n + 1), u j
  let A := ∑ j ∈ Finset.range (k n + 1), u j * v n j
  have hD : 0 < D := mul_pos (hwn) hqn
  have hterm (j : ℕ) (hj : j ≤ k n) : |v n j - v n 0| < (ε / 2) * v n 0 := by
    have hratio := hn j hj
    have hlt : |v n j - v n 0| / v n 0 < ε / 2 := by
      calc
        |v n j - v n 0| / v n 0 = |(v n j - v n 0) / v n 0| := by
          rw [abs_div, abs_of_pos (hwn)]
        _ = |v n j / v n 0 - 1| := by rw [div_sub_one (hwn).ne']
        _ < ε / 2 := hratio
    exact (div_lt_iff₀ (hwn)).1 hlt
  have hdiff : |A - D| ≤ (ε / 2) * D := by
    have hsub : A - D = ∑ j ∈ Finset.range (k n + 1), u j * (v n j - v n 0) := by
      dsimp [A, D]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsub]
    calc
      |∑ j ∈ Finset.range (k n + 1), u j * (v n j - v n 0)| ≤
          ∑ j ∈ Finset.range (k n + 1), |u j * (v n j - v n 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (k n + 1), u j * |v n j - v n 0| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (hu j)]
      _ ≤ ∑ j ∈ Finset.range (k n + 1), u j * ((ε / 2) * v n 0) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hterm j (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp hj))).le (hu j)
      _ = (ε / 2) * D := by
        dsimp [D]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hone : A / D - 1 = (A - D) / D := by field_simp
  rw [Real.dist_eq, hone, abs_div, abs_of_pos hD]
  calc
    |A - D| / D ≤ ((ε / 2) * D) / D :=
      div_le_div_of_nonneg_right hdiff hD.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private theorem lastWeakLadder_mass_sum (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n k : ℕ) (hkn : k ≤ n) :
    (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω ≤ k} =
      ∑ j ∈ Finset.range (k + 1), survivalTail ν (j + 1) * weakLadderTail ν (n - j) := by
  · let μ := Measure.infinitePi fun _ : ℕ => ν
    let E (j : ℕ) := {ω | lastWeakLadder n ω = j}
    have hmeas (j : ℕ) : MeasurableSet (E j) := by
      change MeasurableSet (lastWeakLadder n ⁻¹' {j})
      exact MeasurableSet.of_discrete.preimage (measurable_lastWeakLadder n)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1))) E := by
      intro i _ j _ hij
      change Disjoint (E i) (E j)
      rw [Set.disjoint_left]
      intro ω hi hj
      exact hij (hi.symm.trans hj)
    have heq : (⋃ j ∈ Finset.range (k + 1), E j) = {ω | lastWeakLadder n ω ≤ k} := by
      ext ω
      simp only [Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, E, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, hlast⟩
        exact hlast ▸ hj
      · intro hlast
        exact ⟨lastWeakLadder n ω, hlast, rfl⟩
    rw [← heq, measureReal_biUnion_finset hdisj (fun j _ => hmeas j)]
    apply Finset.sum_congr rfl
    intro j hj
    exact lastWeakLadder_law ν ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hkn)


/-- For a diverging natural window `k_n = o(n)`, the discrete last-ladder CDF is asymptotic to
`Λ(k_n)/Λ(n)` ([KortchemskiRichier2020Condensation], Proposition 3.5). -/
theorem cauchy_lastLadder_le_asymp
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hko : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω ≤ k n} /
        (cauchyLambda ν (k n) / cauchyLambda ν n)) atTop (𝓝 1) := by
  let q (n : ℕ) := ∑ j ∈ Finset.range (n + 1), survivalTail ν (j + 1)
  let w (n j : ℕ) := weakLadderTail ν (n - j)
  have hE0 := cauchy_entranceTail_partialSum_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hE := hE0.comp hk
  have hW := cauchy_firstLadder_tail_asymp hν hmean hLpos hLmeas hLsv hLtail ha
  have hq : ∀ n, 0 ≤ q n := fun _ => Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hqpos0 : ∀ᶠ n : ℕ in atTop, 0 < q n := by
    apply eventually_pos_of_mul_tendsto_one (f := q) hq
    simpa only [div_eq_mul_inv, Function.comp_def, q] using hE0
  have hqpos : ∀ᶠ n : ℕ in atTop, 0 < q (k n) := hk.eventually hqpos0
  have hw : ∀ᶠ n : ℕ in atTop, 0 < weakLadderTail ν n :=
    eventually_pos_of_mul_tendsto_one (fun _ => measureReal_nonneg) hW
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      j ≤ k n → |w n j / w n 0 - 1| < ε := by
    intro ε hε
    have hshift := cauchy_firstLadder_shift_ratio hν hmean hLpos hLmeas hLsv hLtail ha hko ε hε
    filter_upwards [hshift, hko.eventually_lt_const zero_lt_one,
      eventually_gt_atTop (0 : ℕ), hw] with n hs hkn hn0 hwn j hj
    have hjn : j ≤ n := by
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have hkle : (k n : ℝ) ≤ n := ((div_lt_iff₀ hnpos).1 hkn).le.trans (by simp)
      have hj' : (j : ℝ) ≤ k n := by exact_mod_cast hj
      exact_mod_cast hj'.trans hkle
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa [w, hwn.ne'] using hε
    · exact hs j hj0 (by exact_mod_cast hj) hjn
  have hmain : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range (k n + 1), survivalTail ν (j + 1) * w n j) /
        (w n 0 * q (k n))) atTop (𝓝 1) := by
    apply tendsto_weighted_sum_ratio (fun _ => measureReal_nonneg) _ hu hqpos
    filter_upwards [hw] with n hn
    simpa [w] using hn
  have hbase : Tendsto (fun n : ℕ => w n 0 * q (k n) /
      (cauchyLambda ν (k n) / cauchyLambda ν n)) atTop (𝓝 1) := by
    have h := hW.mul hE
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [] with n
    dsimp [w, q]
    field_simp [(cauchyLambda_pos ν (k n)).ne', (cauchyLambda_pos ν n).ne']
  have hprod := hmain.mul hbase
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [hw, hqpos, hko.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0 : ℕ)] with n hwn hqn hlt hn0
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkn : k n ≤ n := by
    have hle : (k n : ℝ) ≤ n := ((div_lt_iff₀ hnn).1 hlt).le.trans (by simp)
    exact_mod_cast hle
  rw [lastWeakLadder_mass_sum ν n (k n) hkn]
  dsimp [w]
  field_simp [hwn.ne', (mul_pos hwn hqn).ne', (cauchyLambda_pos ν (k n)).ne',
    (cauchyLambda_pos ν n).ne']

open Classical in
private noncomputable def cauchyLambdaLevel (ν : Measure ℤ) (x : ℝ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n) n

private theorem cauchyLambdaLevel_properties
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let k := cauchyLambdaLevel ν x
    Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => cauchyLambda ν (k n) / cauchyLambda ν n) atTop (𝓝 x) := by
  classical
  let k := cauchyLambdaLevel ν x
  have hΛtop : Tendsto (fun n : ℕ => cauchyLambda ν n) atTop atTop :=
    (tendsto_cauchyLambda_atTop hν hmean).comp tendsto_natCast_atTop_atTop
  have hspec : ∀ᶠ n : ℕ in atTop, cauchyLambda ν (k n) ≤ x * cauchyLambda ν n := by
    have he : ∀ᶠ n : ℕ in atTop, cauchyLambda ν 0 ≤ x * cauchyLambda ν n := by
      filter_upwards [hΛtop.eventually_ge_atTop (cauchyLambda ν 0 / x)] with n hn
      simpa only [mul_comm] using (div_le_iff₀ hx0).mp hn
    filter_upwards [he] with n hn
    exact Nat.findGreatest_spec (P := fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n)
      (Nat.zero_le n) (by simpa only [Nat.cast_zero] using hn)
  have hkn (n : ℕ) : k n ≤ n := Nat.findGreatest_le n
  have hkTop : Tendsto k atTop atTop := by
    rw [tendsto_atTop]
    intro m
    filter_upwards [hΛtop.eventually_ge_atTop (cauchyLambda ν m / x),
      eventually_ge_atTop m] with n hn hmn
    exact Nat.le_findGreatest (P := fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n)
      hmn (by simpa only [mul_comm] using (div_le_iff₀ hx0).mp hn)
  have hkSucc : ∀ᶠ n : ℕ in atTop, k n < n := by
    filter_upwards [hspec] with n hn
    have hne : k n ≠ n := by
      intro he
      rw [he] at hn
      nlinarith [cauchyLambda_pos ν n]
    exact lt_of_le_of_ne (hkn n) hne
  have hsvΛ := slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha
  have hkRatio (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => cauchyLambda ν ⌊c * (n : ℝ)⌋₊ / cauchyLambda ν n)
        atTop (𝓝 1) := by
    apply slow_nat_ratio (monotone_cauchyLambda ν).measurable
      (fun y _ => (cauchyLambda_pos ν y).le) hsvΛ hc
    exact (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
      tendsto_natCast_atTop_atTop
  have hkLittle : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans_le
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    · intro b hb
      have hb0 : 0 < b := lt_of_not_ge fun h => (not_lt_of_ge h) hb
      let c := min b 1 / 2
      have hc : 0 < c := half_pos (lt_min hb0 zero_lt_one)
      have hslow := hkRatio c hc
      let y := (1 + x) / 2
      have hxy : x < y := by dsimp [y]; linarith
      have hy1 : y < 1 := by dsimp [y]; linarith
      filter_upwards [hspec, hslow.eventually_const_lt hy1,
        eventually_gt_atTop (0 : ℕ)] with n hn hs hn0
      by_contra hlt
      have hbk : b ≤ (k n : ℝ) / (n : ℝ) := le_of_not_gt hlt
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
      have hmk : ⌊c * (n : ℝ)⌋₊ ≤ k n := by
        have hfloor : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * n :=
          Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
        have hbk' : b * n ≤ k n := (le_div_iff₀ hnpos).mp hbk
        have hcb : c ≤ b := by
          dsimp [c]
          linarith [min_le_left b 1]
        exact_mod_cast hfloor.trans (hbk'.trans' (mul_le_mul_of_nonneg_right hcb
          (Nat.cast_nonneg n)))
      have hle : cauchyLambda ν ⌊c * (n : ℝ)⌋₊ / cauchyLambda ν n ≤ x := by
        calc
          _ ≤ cauchyLambda ν (k n) / cauchyLambda ν n :=
            div_le_div_of_nonneg_right (monotone_cauchyLambda ν (by exact_mod_cast hmk))
              (cauchyLambda_pos ν n).le
          _ ≤ x := (div_le_iff₀ (cauchyLambda_pos ν n)).2 hn
      exact (lt_irrefl y (hs.trans_le (hle.trans hxy.le)))
  have hkR : Tendsto (fun n : ℕ => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hkTop
  have hsuccRatio : Tendsto (fun n : ℕ =>
      cauchyLambda ν (k n + 1) / cauchyLambda ν (k n)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (k n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hkR
    have hr : Tendsto (fun n : ℕ => ((k n : ℝ) + 1) / (k n : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
      rw [add_zero] at h
      apply h.congr'
      filter_upwards [hkR.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto
      (monotone_cauchyLambda ν).measurable (fun y _ => (cauchyLambda_pos ν y).le)
      hsvΛ one_pos hkR hr
    apply h.congr'
    filter_upwards [hkR.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hratio : Tendsto (fun n : ℕ => cauchyLambda ν (k n) / cauchyLambda ν n)
      atTop (𝓝 x) := by
    let A (n : ℕ) := cauchyLambda ν (k n) / cauchyLambda ν n
    let R (n : ℕ) := cauchyLambda ν (k n + 1) / cauchyLambda ν (k n)
    have hleft : Tendsto (fun n : ℕ => x / R n) atTop (𝓝 x) := by
      dsimp [R]
      have hh := (tendsto_const_nhds (x := x)).div hsuccRatio one_ne_zero
      rw [div_one] at hh
      apply hh.congr'
      filter_upwards [] with n
      rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft tendsto_const_nhds ?_ ?_
    · filter_upwards [hspec, hkSucc] with n hn hkn'
      have hnot : x * cauchyLambda ν n < cauchyLambda ν (k n + 1) := by
        by_contra hle
        have hp : cauchyLambda ν (k n + 1) ≤ x * cauchyLambda ν n := le_of_not_gt hle
        have hkdef : Nat.findGreatest
            (fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n) n = k n := rfl
        have hbad := (Nat.findGreatest_eq_iff.1 hkdef).2.2
          (Nat.lt_succ_self (k n)) (show k n + 1 ≤ n by omega)
          (by simpa only [Nat.cast_succ] using hp)
        exact hbad
      have hxA : x < R n * A n := by
        calc
          x < cauchyLambda ν (k n + 1) / cauchyLambda ν n :=
            (lt_div_iff₀ (cauchyLambda_pos ν n)).2 hnot
          _ = R n * A n := by
            dsimp [R, A]
            rw [div_mul_div_cancel₀ (cauchyLambda_pos ν (k n)).ne']
      have hRpos : 0 < R n := div_pos (cauchyLambda_pos ν (k n + 1))
        (cauchyLambda_pos ν (k n))
      exact (div_le_iff₀ hRpos).2 (by simpa only [mul_comm] using hxA.le)
    · filter_upwards [hspec] with n hn
      exact (div_le_iff₀ (cauchyLambda_pos ν n)).2 hn
  exact ⟨hkTop, hkLittle, hratio⟩

/-- [KortchemskiRichier2020Condensation], Proposition 3.5(i): for the canonical `cauchyLambda`
and `0 < x < 1`, its CDF of the last weak ladder time converges to `x`. -/
theorem cauchy_lastLadder_lambda_ratio
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | cauchyLambda ν (lastWeakLadder n ω) / cauchyLambda ν n ≤ x})
      atTop (𝓝 x) := by
  classical
  let k := cauchyLambdaLevel ν x
  obtain ⟨hk, hko, hratio⟩ := cauchyLambdaLevel_properties hν hmean hLpos hLmeas hLsv
    hLtail ha hx0 hx1
  have hspec : ∀ᶠ n : ℕ in atTop, cauchyLambda ν (k n) ≤ x * cauchyLambda ν n := by
    have htop : Tendsto (fun n : ℕ => cauchyLambda ν n) atTop atTop :=
      (tendsto_cauchyLambda_atTop hν hmean).comp tendsto_natCast_atTop_atTop
    filter_upwards [htop.eventually_ge_atTop (cauchyLambda ν 0 / x)] with n hn
    exact Nat.findGreatest_spec (P := fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n)
      (Nat.zero_le n) (by
        simpa only [Nat.cast_zero, mul_comm] using (div_le_iff₀ hx0).mp hn)
  have hevent : ∀ᶠ n : ℕ in atTop, {ω |
      cauchyLambda ν (lastWeakLadder n ω) / cauchyLambda ν n ≤ x} =
      {ω | lastWeakLadder n ω ≤ k n} := by
    filter_upwards [hspec] with n hn
    ext ω
    constructor
    · intro h
      apply Nat.le_findGreatest (P := fun j => cauchyLambda ν j ≤ x * cauchyLambda ν n)
        (lastWeakLadder_mem n ω).1
      exact (div_le_iff₀ (cauchyLambda_pos ν n)).1 h
    · intro h
      have h' : (lastWeakLadder n ω : ℝ) ≤ k n := by exact_mod_cast h
      exact (div_le_iff₀ (cauchyLambda_pos ν n)).2
        ((monotone_cauchyLambda ν h').trans hn)
  have hle := cauchy_lastLadder_le_asymp hν hmean hLpos hLmeas hLsv hLtail ha hk hko
  have hprod := hle.mul hratio
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [hevent] with n hn
  rw [hn]
  exact div_mul_cancel₀ _ (div_pos (cauchyLambda_pos ν (cauchyLambdaLevel ν x n))
    (cauchyLambda_pos ν n)).ne'

private theorem cauchy_lastLadder_linear_cdf
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | lastWeakLadder n ω ≤ ⌊c * (n : ℝ)⌋₊}) atTop (𝓝 1) := by
  have hm : Tendsto (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 c) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp tendsto_natCast_atTop_atTop
  have hslow := slow_nat_ratio (monotone_cauchyLambda ν).measurable
    (fun x _ => (cauchyLambda_pos ν x).le)
    (slowlyVarying_cauchyLambda hν hmean hLpos hLmeas hLsv hLtail ha) hc hm
  rw [tendsto_order]
  constructor
  · intro b hb
    let z := (1 + max b 0) / 2
    have hz0 : 0 < z := by dsimp [z]; positivity
    have hz1 : z < 1 := by
      dsimp [z]
      linarith [max_lt hb zero_lt_one]
    have hbz : b < z := by
      dsimp [z]
      linarith [le_max_left b 0, le_max_right b 0]
    have hlim := cauchy_lastLadder_lambda_ratio hν hmean hLpos hLmeas hLsv hLtail ha hz0 hz1
    filter_upwards [hlim.eventually_const_lt hbz, hslow.eventually_const_lt hz1] with n hn hs
    have hsub : {ω | cauchyLambda ν (lastWeakLadder n ω) / cauchyLambda ν n ≤ z} ⊆
        {ω | lastWeakLadder n ω ≤ ⌊c * (n : ℝ)⌋₊} := by
      intro ω hω
      by_contra hnot
      have hmI : ⌊c * (n : ℝ)⌋₊ ≤ lastWeakLadder n ω := Nat.le_of_lt (lt_of_not_ge hnot)
      have hmI' : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ lastWeakLadder n ω := by exact_mod_cast hmI
      have hmono := div_le_div_of_nonneg_right (monotone_cauchyLambda ν hmI')
        (cauchyLambda_pos ν n).le
      exact (not_le_of_gt (hs.trans_le hmono)) hω
    exact hn.trans_le (measureReal_mono hsub (measure_ne_top _ _))
  · intro b hb
    exact Eventually.of_forall fun n => measureReal_le_one.trans_lt hb

/-- [KortchemskiRichier2020Condensation], Proposition 3.5(ii), in probability: for every
`ε > 0`, the strict upper-tail probability of `I_n/n` above `ε` tends to zero. -/
theorem cauchy_lastLadder_div_tendsto_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | ε < (lastWeakLadder n ω : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  let c := min ε 1 / 2
  let k (n : ℕ) := ⌊c * (n : ℝ)⌋₊
  have hc : 0 < c := half_pos (lt_min hε zero_lt_one)
  have hce : c < ε := by dsimp [c]; linarith [min_le_left ε 1]
  have hk : Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
    exact (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
      tendsto_natCast_atTop_atTop
  have hcdf := cauchy_lastLadder_linear_cdf hν hmean hLpos hLmeas hLsv hLtail ha hc
  have hcomp : Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | k n < lastWeakLadder n ω}) atTop (𝓝 0) := by
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
    simp only [sub_self] at hlim
    apply hlim.congr'
    filter_upwards [] with n
    have hm : MeasurableSet {ω | lastWeakLadder n ω ≤ k n} :=
      measurableSet_le (measurable_lastWeakLadder n) measurable_const
    rw [show {ω | k n < lastWeakLadder n ω} = {ω | lastWeakLadder n ω ≤ k n}ᶜ by
      ext; simp, measureReal_compl hm, probReal_univ]
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hcomp
  filter_upwards [hk.eventually_lt_const hce, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change ε < (lastWeakLadder n ω : ℝ) / (n : ℝ) at hω
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hkI : ε * (n : ℝ) < (lastWeakLadder n ω : ℝ) := by
    exact (lt_div_iff₀ hnpos).1 hω
  have hk' : (k n : ℝ) ≤ c * n := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
  have hlt : (k n : ℝ) < lastWeakLadder n ω := by
    have hcn : c * n < ε * n := mul_lt_mul_of_pos_right hce hnpos
    exact hk'.trans_lt (hcn.trans hkI)
  exact_mod_cast hlt

/-- There is a divergent little-`o` natural window outside which the last weak ladder time has
asymptotically vanishing mass, as required by the good-event reduction in
[KortchemskiRichier2020Condensation], Theorem 5.1. -/
theorem cauchy_exists_lastLadder_window
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (Measure.infinitePi fun _ : ℕ => ν).real
        {ω | k n ≤ lastWeakLadder n ω}) atTop (𝓝 0) := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let K (q n : ℕ) := ⌊(1 / (q + 1 : ℝ)) * (n : ℝ)⌋₊
  have hfixed (q : ℕ) : Tendsto (fun n : ℕ => μ.real {ω | K q n < lastWeakLadder n ω})
      atTop (𝓝 0) := by
    have hq : (0 : ℝ) < 1 / (q + 1 : ℝ) := by positivity
    have hcdf := cauchy_lastLadder_linear_cdf hν hmean hLpos hLmeas hLsv hLtail ha hq
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hcdf
    simp only [sub_self] at hlim
    apply hlim.congr'
    filter_upwards [] with n
    have hm : MeasurableSet {ω | lastWeakLadder n ω ≤ K q n} :=
      measurableSet_le (measurable_lastWeakLadder n) measurable_const
    rw [show {ω | K q n < lastWeakLadder n ω} = {ω | lastWeakLadder n ω ≤ K q n}ᶜ by
      ext; simp, measureReal_compl hm, probReal_univ]
  have hKlower (q n : ℕ) (hq : q ^ 2 ≤ n) : q ≤ K q n + 1 := by
    cases q with
    | zero => simp
    | succ q =>
      apply Nat.succ_le_succ
      apply Nat.le_floor
      simp only [Nat.cast_add, Nat.cast_one]
      rw [show (q : ℝ) + 1 + 1 = q + 2 by ring, one_div, inv_mul_eq_div]
      have hnpos : (0 : ℝ) < q + 2 := by positivity
      apply (le_div_iff₀ hnpos).2
      have hq' : ((q + 1 : ℕ) ^ 2 : ℝ) ≤ n := by exact_mod_cast hq
      simp only [Nat.cast_add, Nat.cast_one] at hq' ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
  have hKupper (q n : ℕ) (hq : q ^ 2 + 1 ≤ n) (hn : 0 < n) :
      ((K q n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 / (q + 1 : ℝ) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfloor : (K q n : ℝ) ≤ (1 / (q + 1 : ℝ)) * n :=
      Nat.floor_le (mul_nonneg (by positivity) (Nat.cast_nonneg n))
    have hfraction : (K q n : ℝ) / (n : ℝ) ≤ 1 / (q + 1 : ℝ) := by
      calc
        _ ≤ ((1 / (q + 1 : ℝ)) * n) / n :=
          div_le_div_of_nonneg_right hfloor hnpos.le
        _ = 1 / (q + 1 : ℝ) := by field_simp
    have hq1 : q + 1 ≤ n := by
      have hqq : q + 1 ≤ q ^ 2 + 1 := by nlinarith [Nat.zero_le q]
      exact hqq.trans hq
    have hr : (1 : ℝ) / n ≤ 1 / (q + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hq1
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (add_le_add hfraction hr).trans_eq (by ring)
  exact exists_diagonal_window_family μ lastWeakLadder K hfixed hKlower hKupper

/-- The finite-horizon good event for the Cauchy window: nonnegative positions through `n` and a
unique large increment at a coordinate `< min (x n) n`, equivalently an increment time from `1`
through `min (x n) n`. In particular, the event is empty at `n = 0`. -/
def cauchyGoodEvent (ν : Measure ℤ) (a : ℕ → ℝ) (x : ℕ → ℕ) (n : ℕ) :
    Set (ℕ → ℤ) :=
  {ω | ω ∈ prefixEvent (n + 1) ∧ ∃! i : ℕ,
    i < x n ∧ i < n ∧ |truncCentering ν a n| ≤ (ω i : ℝ)}

/-- The Cauchy good event is measurable on infinite increment paths. -/
theorem measurableSet_cauchyGoodEvent (ν : Measure ℤ) (a : ℕ → ℝ)
    (x : ℕ → ℕ) (n : ℕ) : MeasurableSet (cauchyGoodEvent ν a x n) := by
  let L : ℕ → Set (ℕ → ℤ) := fun k =>
    {ω | |truncCentering ν a n| ≤ (ω k : ℝ)}
  have hL (k : ℕ) : MeasurableSet (L k) := measurableSet_le measurable_const (by fun_prop)
  have hunique : MeasurableSet {ω : ℕ → ℤ |
      ∃! k : ℕ, k < min (x n) n ∧ |truncCentering ν a n| ≤ (ω k : ℝ)} := by
    have heq : {ω : ℕ → ℤ |
        ∃! k : ℕ, k < min (x n) n ∧ |truncCentering ν a n| ≤ (ω k : ℝ)} =
        ⋃ k ∈ Finset.range (min (x n) n), L k ∩ ⋂ l ∈ Finset.range (min (x n) n),
          (L l)ᶜ ∪ {ω | l = k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ExistsUnique, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, L]
      constructor
      · rintro ⟨w, ⟨hw, hPw⟩, huniq⟩
        refine ⟨w, hw, hPw, fun l hl => ?_⟩
        by_cases hPl : |truncCentering ν a n| ≤ (ω l : ℝ)
        · exact Or.inr (huniq l ⟨hl, hPl⟩)
        · exact Or.inl hPl
      · rintro ⟨w, hw, hPw, huniq⟩
        refine ⟨w, ⟨hw, hPw⟩, fun l hl => ?_⟩
        rcases huniq l hl.1 with hnl | hlw
        · exact (hnl hl.2).elim
        · exact hlw
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ => (hL k).inter <|
      Finset.measurableSet_biInter _ fun l _ =>
        (hL l).compl.union (by by_cases h : l = k <;> simp [h])
  have heq : cauchyGoodEvent ν a x n = {ω : ℕ → ℤ |
      ω ∈ prefixEvent (n + 1) ∧ ∃! i : ℕ,
        i < min (x n) n ∧ |truncCentering ν a n| ≤ (ω i : ℝ)} := by
    ext ω
    simp only [cauchyGoodEvent, ExistsUnique, Set.mem_ofPred_eq, lt_min_iff, and_assoc]
  rw [heq]
  exact (measurableSet_prefixEvent (n + 1)).inter hunique

/-- The private raw finite last-ladder mixture, using the supplied one-big-jump component. -/
private noncomputable def cauchyThreeBlockMixture (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) : Measure (ℕ → ℤ) :=
  Measure.sum fun k : Fin (n + 1) =>
    ENNReal.ofReal ((Measure.infinitePi fun _ : ℕ => ν).real
      {ω | lastWeakLadder n ω = k.1}) •
        (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure

private theorem lastWeakLadder_weights_sum_one (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    ∑ k : Fin (n + 1), (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | lastWeakLadder n ω = k.1} = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    (Measure.infinitePi fun _ : ℕ => ν).real {ω | lastWeakLadder n ω = k}) (n + 1)]
  rw [← wienerHopf_product ν n, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun k hk =>
    lastWeakLadder_law ν (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The private raw finite mixture is a probability because the last-ladder weights sum to one.
-/
private theorem isProbabilityMeasure_cauchyThreeBlockMixture
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (cauchyThreeBlockMixture ν a n) := by
  refine ⟨?_⟩
  rw [cauchyThreeBlockMixture, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
    lastWeakLadder_weights_sum_one, ENNReal.ofReal_one]

/-- The whole three-block increment law, packaged as a probability measure. On null events,
`conditionedPathLaw` falls back to the zero increment path and `tailStepLaw` to the zero step. At
`n = 0`, the mixture has only its `k = 0` component, with these fallbacks still in force. -/
@[no_expose]
noncomputable def cauchyThreeBlockLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (ℕ → ℤ) :=
  ⟨cauchyThreeBlockMixture ν a n, isProbabilityMeasure_cauchyThreeBlockMixture ν a n⟩

/-- The underlying measure of the three-block law is exactly its displayed finite mixture. -/
theorem cauchyThreeBlockLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (a : ℕ → ℝ) (n : ℕ) :
    (cauchyThreeBlockLaw ν a n).toMeasure =
      Measure.sum fun k : Fin (n + 1) =>
        ENNReal.ofReal ((Measure.infinitePi fun _ : ℕ => ν).real
          {ω | lastWeakLadder n ω = k.1}) •
            (oneBigJumpAtLaw ν |truncCentering ν a n| 1 k.1).toMeasure := by
  rfl

/-- Fourth error term: with `η_n = √(a_n |b_n|)`, an independent suffix is unlikely to reach
`-|b_n|-η_n` by time `n`. The proof uses common-centering tightness and Ottaviani. -/
private theorem cauchy_suffix_min_tendsto_zero
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (iidStepLaw ν).toMeasure.real
      {ω | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
        (walkPath ω k : ℝ) ≤ -|truncCentering ν a n| -
          Real.sqrt (a n * |truncCentering ν a n|)}) atTop (𝓝 0) := by
  exact cauchy_suffix_min_aux hν hmean ha

/-- The three-block law assigns asymptotically full mass to the Cauchy good event along a divergent
little-`o` window ([KortchemskiRichier2020Condensation], Lemma 5.2). -/
theorem cauchyThreeBlock_mem_goodEvent_tendsto_one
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
      {ω | x n ≤ lastWeakLadder n ω}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      (cauchyThreeBlockLaw ν a n).toMeasure.real (cauchyGoodEvent ν a x n))
      atTop (𝓝 1) := by
  have hsuffix := cauchy_suffix_min_tendsto_zero hν hmean ha
  have hcomp : Tendsto (fun n : ℕ =>
      (cauchyThreeBlockLaw ν a n).toMeasure.real (cauchyGoodEvent ν a x n)ᶜ)
      atTop (𝓝 0) := by
    apply (threeBlockMixtureAux_mem_good_tendsto_one hν hmean hLpos hLmeas hLsv hLtail ha
      hx hxo hxI hsuffix).congr'
    filter_upwards [] with n
    rw [cauchyThreeBlockLaw_toMeasure]
    rfl
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hcomp
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  rw [measureReal_compl (measurableSet_cauchyGoodEvent _ _ _ _), probReal_univ]
  ring

/-- [KortchemskiRichier2020Condensation], Theorem 5.1: after pushing increments to positions, the
meander and three-block whole-path laws are asymptotically indistinguishable in full `L^1` total
variation. -/
theorem cauchyMeander_tv
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    (hmean : (∫ z, (z : ℝ) ∂ν) = 0)
    {L : ℝ → ℝ} (hLpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hLtail : Tendsto (fun x : ℝ => rightTail ν x / (L x / x)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * rightTail ν (a n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => tvDist
      ((conditionedPathLaw ν n).toMeasure.map walkPath)
      ((cauchyThreeBlockLaw ν a n).toMeasure.map walkPath)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hxo, hxI⟩ := cauchy_exists_lastLadder_window hν hmean hLpos hLmeas hLsv
    hLtail ha
  have hgood := cauchyThreeBlock_mem_goodEvent_tendsto_one hν hmean hLpos hLmeas hLsv hLtail ha
    hx hxo hxI
  have hgoodAux : Tendsto (fun n : ℕ => (threeBlockMixtureAux ν a n).real
      (goodEventAux ν a x n)) atTop (𝓝 1) := by
    apply hgood.congr'
    filter_upwards [] with n
    rw [cauchyThreeBlockLaw_toMeasure]
    rfl
  have hraw := threeBlockMixtureAux_tv_tendsto_zero hν hmean hLpos hLmeas hLsv hLtail ha
    hxo hxI hgoodAux
  have hrawLaw : Tendsto (fun n : ℕ => tvDist (conditionedPathLaw ν n).toMeasure
      (cauchyThreeBlockLaw ν a n).toMeasure) atTop (𝓝 0) := by
    apply hraw.congr'
    filter_upwards [] with n
    rw [cauchyThreeBlockLaw_toMeasure]
    rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrawLaw
    (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
  exact tvDist_map_le _ _ _ measurable_walkPath_fun

end BGW.StableTrees.IndexOne
