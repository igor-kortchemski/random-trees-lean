/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Analysis.RegularVariation.Bridges
public import BGW.Probability.RandomWalk.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.HittingTime

import BGW.Probability.OneLargeJump.FukNagaev
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.SuccPred.ENat

/-!
# Hitting tails of downward-skip-free random walks with negative drift

Closed upper tails of the step law, nonnegative tails of the walk, survival probabilities of the
first strictly negative hitting time, and their expectation and asymptotics. The clock starts at
time one on the infinite product of independent integer steps.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
open BGW.Analysis.RegularVariation

namespace BGW.Probability.RandomWalk

/-- The position of the walk after `k` integer increments, starting from zero. -/
def walkPath (ω : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ω i

/-- The walk starts at zero. -/
theorem walkPath_zero (ω : ℕ → ℤ) : walkPath ω 0 = 0 := by
  simp [walkPath]

/-- The next walk position is obtained by adding the next increment. -/
theorem walkPath_succ (ω : ℕ → ℤ) (k : ℕ) :
    walkPath ω (k + 1) = walkPath ω k + ω k := by
  simp [walkPath, Finset.sum_range_succ]

/-- Each finite walk position is measurable in the infinite product space. -/
theorem measurable_walkPath (k : ℕ) : Measurable (fun ω : ℕ → ℤ => walkPath ω k) := by
  unfold walkPath
  fun_prop

/-- The real mass of the closed upper tail `{z : ℤ | x ≤ z}`, namely `P(X ≥ x)` for a
probability law. `Measure.real` sends infinite mass to zero. This closed tail differs from
strict-tail functions based on `x < z` and from their regular-variation lemmas. -/
noncomputable def rightTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ν.real {z : ℤ | x ≤ (z : ℝ)}

/-- The real mass of `Set.Ici 0` under `intWalk ν n`. It is the probability that the `n`-step
walk is nonnegative when `ν` is a probability law; `Measure.real` sends infinite mass to zero. -/
noncomputable def sumTail (ν : Measure ℤ) (n : ℕ) : ℝ :=
  (intWalk ν n).real (Set.Ici 0)

/-- The real mass of the event that the first `n` partial sums `W₀, …, W_(n-1)` are nonnegative.
For a probability law this is `P(ζ ≥ n)`; for a non-probability law it is identically zero. -/
noncomputable def survivalTail (ν : Measure ℤ) (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => ν).real
    {ω | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i}

/-- For a probability law, this is the real tail sum for the first strictly negative hitting time.
For non-probability input it is identically zero. It equals the expectation when the shifted
survival tail is summable, but is zero on nonsummable input, as for `δ₀`. -/
noncomputable def expectedHittingTime (ν : Measure ℤ) : ℝ :=
  ∑' n : ℕ, survivalTail ν (n + 1)

/-- The finite-prefix survival event is measurable. -/
theorem measurableSet_survivalTail (n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i} := by
  have h (k : ℕ) : MeasurableSet {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range k, ω i} := by
    exact measurableSet_le measurable_const (by fun_prop)
  have heq : {ω : ℕ → ℤ | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i} =
      ⋂ k ∈ Finset.range n, {ω : ℕ → ℤ | 0 ≤ ∑ i ∈ Finset.range k, ω i} := by
    ext ω
    simp
  rw [heq]
  exact (Finset.range n).measurableSet_biInter fun k _ => h k

/-- The closed upper-tail function is measurable as a real function of its threshold. -/
theorem measurable_rightTail (ν : Measure ℤ) : Measurable (rightTail ν) := by
  have hanti : Antitone (fun x : ℝ => ν {z : ℤ | x ≤ (z : ℝ)}) := by
    intro x y hxy
    exact measure_mono fun _ hz => hxy.trans hz
  exact hanti.measurable.ennreal_toReal

/-- The empty walk is zero, hence its nonnegative-tail probability is one. -/
@[simp] theorem sumTail_zero (ν : Measure ℤ) : sumTail ν 0 = 1 := by
  simp [sumTail, intWalk]

/-- The hitting time is at least zero almost surely. -/
@[simp] theorem survivalTail_zero (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    survivalTail ν 0 = 1 := by
  simp [survivalTail]

/-- The hitting time is at least one almost surely, since `W₀ = 0`. -/
@[simp] theorem survivalTail_one (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    survivalTail ν 1 = 1 := by
  simp [survivalTail]

private theorem map_infinitePi_prefix (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => ν) :=
  (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans (Measure.infinitePi_eq_pi _)

/-- Equality of the nonnegative-event masses under the `n`-step walk law and under the law of
the first `n` independent product coordinates. -/
theorem sumTail_eq_infinitePi (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    sumTail ν n = (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | 0 ≤ ∑ i ∈ Finset.range n, ω i} := by
  rw [sumTail, ← map_sum_pi_eq_intWalk, ← map_infinitePi_prefix, Measure.map_map (by fun_prop)
    (by fun_prop), measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete,
    ← measureReal_def]
  congr 1
  ext ω
  change 0 ≤ (∑ i : Fin n, ω i) ↔ 0 ≤ ∑ i ∈ Finset.range n, ω i
  rw [Fin.sum_univ_eq_sum_range (fun i => ω i) n]

/-- Nonnegative partial sums before `n` are equivalent to hitting negativity no earlier than `n`. -/
theorem survivalTail_event_eq_hittingAfter (n : ℕ) :
    {ω : ℕ → ℤ | ∀ k < n, 0 ≤ ∑ i ∈ Finset.range k, ω i} =
      {ω | (n : WithTop ℕ) ≤ hittingAfter
        (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Set.Iio 0) 1 ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    by_cases htop : hittingAfter (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i)
        (Set.Iio 0) 1 ω = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp htop
      have hna : n ≤ a := by
        rcases lt_or_ge a n with ha' | hna
        · have hneg := hittingAfter_mem_set_of_ne_top htop
          rw [← ha] at hneg
          simp only [Set.mem_Iio] at hneg
          exact absurd hneg (not_lt_of_ge (h a ha'))
        · exact hna
      rw [← ha]
      exact WithTop.coe_mono hna
  · intro h k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · have hkn : (k : WithTop ℕ) < (n : WithTop ℕ) := by exact_mod_cast hk
      have hkζ : (k : WithTop ℕ) < hittingAfter
          (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Set.Iio 0) 1 ω :=
        hkn.trans_le h
      have hnonneg : (∑ i ∈ Finset.range k, ω i) ∉ Set.Iio (0 : ℤ) :=
        notMem_of_lt_hittingAfter (u := fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i)
          (s := Set.Iio 0) (n := 1) hkζ hk0
      exact le_of_not_gt hnonneg

private theorem enat_toENNReal_eq_tsum_one (t : ℕ∞) : ENat.toENNReal t =
    ∑' n : ℕ, if (n + 1 : ℕ∞) ≤ t then (1 : ℝ≥0∞) else 0 := by
  induction t using ENat.recTopCoe with
  | top =>
    rw [ENat.toENNReal_top]
    simp only [le_top, ite_true, ENNReal.tsum_one, ENat.card_eq_top_of_infinite,
      ENat.toENNReal_top]
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m)]
    · have heq : (Finset.range m).filter
          (fun x : ℕ => (x : ℕ∞) + 1 ≤ (m : ℕ∞)) = Finset.range m := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · exact fun h => h.1
        · intro hn
          exact ⟨hn, WithTop.coe_mono (Nat.succ_le_of_lt hn)⟩
      symm
      calc
        _ = (((Finset.range m).filter
            (fun x : ℕ => (x : ℕ∞) + 1 ≤ (m : ℕ∞))).card : ℝ≥0∞) := by simp
        _ = (m : ℝ≥0∞) := by rw [heq]; simp
        _ = ENat.toENNReal (m : ℕ∞) := (ENat.toENNReal_coe m).symm
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      have hnm : ¬(n + 1 : ℕ∞) ≤ (m : ℕ∞) := by
        intro h
        have h' : n + 1 ≤ m := by exact_mod_cast h
        omega
      simp [hnm]

/-- Under tail summability, the hitting time has finite lintegral and its real expectation is
the shifted survival-tail sum. -/
theorem expectedHittingTime_eq_lintegral_toReal (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hsummable : Summable (fun n : ℕ => survivalTail ν (n + 1))) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter
      (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Set.Iio 0) 1 ω)
      ∂(Measure.infinitePi fun _ : ℕ => ν)) ≠ ⊤ ∧
    expectedHittingTime ν = (∫⁻ ω, ENat.toENNReal (hittingAfter
      (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Set.Iio 0) 1 ω)
      ∂(Measure.infinitePi fun _ : ℕ => ν)).toReal := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let τ := hittingAfter (fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i) (Set.Iio 0) 1
  let A : ℕ → Set (ℕ → ℤ) := fun n => {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    dsimp [A, τ]
    rw [← survivalTail_event_eq_hittingAfter (n + 1)]
    exact measurableSet_survivalTail (n + 1)
  have hmeasure (n : ℕ) : μ (A n) = ENNReal.ofReal (survivalTail ν (n + 1)) := by
    change (Measure.infinitePi fun _ : ℕ => ν) (A n) = _
    rw [survivalTail, measureReal_def, survivalTail_event_eq_hittingAfter]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hpoint (ω : ℕ → ℤ) : ENat.toENNReal (τ ω) =
      ∑' n : ℕ, (A n).indicator 1 ω := by
    rw [enat_toENNReal_eq_tsum_one (τ ω)]
    apply tsum_congr
    intro n
    simp only [A, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_add, Nat.cast_one, Pi.one_apply]
    rfl
  have hlint : (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ) = ∑' n : ℕ, μ (A n) := by
    calc
      (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ) =
          ∫⁻ ω, ∑' n : ℕ, (A n).indicator 1 ω ∂μ := lintegral_congr hpoint
      _ = ∑' n : ℕ, ∫⁻ ω, (A n).indicator 1 ω ∂μ := by
        apply lintegral_tsum
        intro n
        exact (Measurable.indicator measurable_const (hA n)).aemeasurable
      _ = ∑' n : ℕ, μ (A n) := by
        apply tsum_congr
        intro n
        exact lintegral_indicator_one (hA n)
  have htotal : (∑' n : ℕ, μ (A n)) = ENNReal.ofReal (expectedHittingTime ν) := by
    have hof := ENNReal.ofReal_tsum_of_nonneg
      (f := fun n : ℕ => survivalTail ν (n + 1))
      (fun _ => ENNReal.toReal_nonneg) hsummable
    rw [expectedHittingTime, hof]
    exact tsum_congr hmeasure
  change (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ) ≠ ⊤ ∧
    expectedHittingTime ν = (∫⁻ ω, ENat.toENNReal (τ ω) ∂μ).toReal
  rw [hlint, htotal]
  have hnonneg : 0 ≤ expectedHittingTime ν :=
    tsum_nonneg fun _ => ENNReal.toReal_nonneg
  exact ⟨ENNReal.ofReal_ne_top, (ENNReal.toReal_ofReal hnonneg).symm⟩

/-- The closed right tail of a law with regularly varying tail is eventually positive. -/
theorem eventually_rightTail_pos (ν : Measure ℤ) {β : ℝ}
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    ∀ᶠ x : ℝ in atTop, 0 < rightTail ν x := by
  have hlim : Tendsto (fun x : ℝ => rightTail ν (1 * x) / rightTail ν x) atTop (𝓝 1) := by
    simpa using hreg 1 one_pos
  filter_upwards [hlim.eventually_ne one_ne_zero] with x hx
  have hnonneg : 0 ≤ rightTail ν x := ENNReal.toReal_nonneg
  refine hnonneg.lt_of_ne' fun hz => hx ?_
  simp [hz]

/-- Summability makes the real tail-sum expectation at least one. -/
theorem one_le_expectedHittingTime (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hsummable : Summable (fun n : ℕ => survivalTail ν (n + 1))) :
    1 ≤ expectedHittingTime ν := by
  have h := hsummable.le_tsum 0 fun n _ => ENNReal.toReal_nonneg
  simpa [expectedHittingTime] using h

/-- The event that all partial sums before time `n` are nonnegative. -/
def prefixEvent (n : ℕ) : Set (ℕ → ℤ) :=
  {ω | ∀ k < n, 0 ≤ walkPath ω k}

private noncomputable def stoppedIncrements (N : ℕ) (ω : ℕ → ℤ) : ℝ :=
  ∑ n ∈ Finset.range N, (prefixEvent (n + 1)).indicator (fun x => (x n : ℝ)) ω

/-- The nonnegative-prefix event is measurable. -/
theorem measurableSet_prefixEvent (n : ℕ) : MeasurableSet (prefixEvent n) := by
  exact measurableSet_survivalTail n

/-- The survival tail is the product-measure mass of the nonnegative-prefix event. -/
theorem survivalTail_eq_measureReal_prefixEvent (ν : Measure ℤ) (n : ℕ) :
    survivalTail ν n = (Measure.infinitePi fun _ : ℕ => ν).real (prefixEvent n) := by
  rfl

private theorem integrable_eval_real (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (n : ℕ) :
    Integrable (fun ω : ℕ → ℤ => (ω n : ℝ)) (Measure.infinitePi fun _ : ℕ => ν) := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω n) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) n
  have hi : Integrable (fun z : ℤ => (z : ℝ))
      ((Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω n)) := by rwa [hmap]
  have hc := (integrable_map_measure hi.aestronglyMeasurable
    ((measurable_pi_apply n).aemeasurable : AEMeasurable (fun ω : ℕ → ℤ => ω n)
      (Measure.infinitePi fun _ : ℕ => ν))).mp hi
  simpa [Function.comp_def] using hc

private theorem integral_eval_fun (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {f : ℤ → ℝ} (hfint : Integrable f ν) (n : ℕ) :
    (∫ ω : ℕ → ℤ, f (ω n) ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ z, f z ∂ν := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω n) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) n
  have he := integral_map (μ := Measure.infinitePi fun _ : ℕ => ν)
    (f := f) (measurable_pi_apply n).aemeasurable
    (hmap.symm ▸ hfint.aestronglyMeasurable)
  simpa only [hmap] using he.symm

private theorem integrable_stoppedIncrements (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (N : ℕ) :
    Integrable (stoppedIncrements N) (Measure.infinitePi fun _ : ℕ => ν) := by
  apply integrable_finsetSum
  intro n _
  exact (integrable_eval_real ν hint n).indicator (measurableSet_prefixEvent (n + 1))

private theorem integral_indicator_prefix_mul_eval_fun (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {f : ℤ → ℝ} (hfint : Integrable f ν) (n : ℕ) :
    (∫ ω, (prefixEvent (n + 1)).indicator (fun x => f (x n)) ω
      ∂(Measure.infinitePi fun _ : ℕ => ν)) = survivalTail ν (n + 1) * ∫ z, f z ∂ν := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let Y : (ℕ → ℤ) → (↥(Finset.range n) → ℤ) := (Finset.range n).restrict
  let g : (↥(Finset.range n) → ℤ) → ℝ := fun x =>
    {x | ∀ k < n + 1, 0 ≤ ∑ i ∈ Finset.range k,
      if hi : i ∈ Finset.range n then x ⟨i, hi⟩ else 0}.indicator 1 x
  have hsum (ω : ℕ → ℤ) (k : ℕ) (hk : k < n + 1) :
      (∑ i ∈ Finset.range k, if hi : i ∈ Finset.range n then Y ω ⟨i, hi⟩ else 0) =
        ∑ i ∈ Finset.range k, ω i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ∈ Finset.range n := by
      rw [Finset.mem_range] at hi ⊢
      omega
    simp [hin, Y]
  have hgY (ω : ℕ → ℤ) : g (Y ω) = (prefixEvent (n + 1)).indicator 1 ω := by
    have he : (∀ k < n + 1, 0 ≤ ∑ i ∈ Finset.range k,
        if hi : i ∈ Finset.range n then Y ω ⟨i, hi⟩ else 0) ↔
        ω ∈ prefixEvent (n + 1) := by
      constructor <;> intro h k hk <;> specialize h k hk
      · rwa [hsum ω k hk] at h
      · rwa [hsum ω k hk]
    classical
    unfold g
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq, he, Pi.one_apply]
  have hind0 : IndepFun Y (fun ω : ℕ → ℤ => ω n) μ := by
    have hi : iIndepFun (fun _ (ω : ℕ → ℤ) => ω ‹ℕ›) μ := by
      exact iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
    have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
    have h := hi.indepFun_finset (Finset.range n) {n} hd (by fun_prop)
    have hr := h.comp measurable_id (measurable_pi_apply (⟨n, by simp⟩ : ↥({n} : Finset ℕ)))
    change IndepFun (fun a (i : ↥(Finset.range n)) => a i) (fun ω : ℕ → ℤ => ω n) μ
    simpa [Function.comp_def] using hr
  have hind : IndepFun (g ∘ Y) (f ∘ (fun ω : ℕ → ℤ => ω n)) μ :=
    hind0.comp (measurable_of_countable g) (by fun_prop)
  have hprod := hind.integral_fun_mul_eq_mul_integral
    (by fun_prop : AEStronglyMeasurable (fun ω => g (Y ω)) μ)
    ((measurable_of_countable f).comp (measurable_pi_apply n) |>.aestronglyMeasurable :
      AEStronglyMeasurable (fun ω : ℕ → ℤ => f (ω n)) μ)
  simp only [hgY, Function.comp_apply] at hprod
  calc
    (∫ ω, (prefixEvent (n + 1)).indicator (fun x => f (x n)) ω ∂μ) =
        ∫ ω, (prefixEvent (n + 1)).indicator 1 ω * f (ω n) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      by_cases hω : ω ∈ prefixEvent (n + 1) <;> simp [Set.indicator, hω]
    _ = (∫ ω, (prefixEvent (n + 1)).indicator 1 ω ∂μ) * ∫ ω, f (ω n) ∂μ := hprod
    _ = survivalTail ν (n + 1) * ∫ z, f z ∂ν := by
      rw [integral_indicator_one (measurableSet_prefixEvent (n + 1)), integral_eval_fun ν hfint]
      rfl

private theorem integral_stoppedIncrements (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (N : ℕ) :
    (∫ ω, stoppedIncrements N ω ∂(Measure.infinitePi fun _ : ℕ => ν)) =
      -γ * ∑ n ∈ Finset.range N, survivalTail ν (n + 1) := by
  unfold stoppedIncrements
  rw [integral_finsetSum _ fun n _ =>
    (integrable_eval_real ν hint n).indicator (measurableSet_prefixEvent (n + 1))]
  simp_rw [integral_indicator_prefix_mul_eval_fun ν (f := fun z : ℤ => (z : ℝ)) hint]
  change (∑ n ∈ Finset.range N, survivalTail ν (n + 1) * mean ν) = _
  simp_rw [hmean]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The first time from time one at which the walk is strictly negative. -/
noncomputable def walkHitting (ω : ℕ → ℤ) : ℕ∞ :=
  hittingAfter (fun k (ω : ℕ → ℤ) => walkPath ω k) (Set.Iio 0) 1 ω

/-- The nonnegative-prefix event is precisely the event that hitting occurs no earlier than `n`. -/
theorem prefixEvent_eq_le_walkHitting (n : ℕ) :
    prefixEvent n = {ω | (n : WithTop ℕ) ≤ walkHitting ω} := by
  exact survivalTail_event_eq_hittingAfter n

private theorem stoppedIncrements_add_one (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ν {z : ℤ | z < -1} = 0) (N : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), stoppedIncrements N ω + 1 =
      (prefixEvent N).indicator
        (fun x => ((∑ i ∈ Finset.range N, x i : ℤ) : ℝ) + 1) ω := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hstep (n : ℕ) : ∀ᵐ ω ∂μ, -1 ≤ ω n := by
    have hν : ∀ᵐ z ∂ν, -1 ≤ z := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
      exact le_of_not_gt hz
    have hmap : μ.map (fun ω : ℕ → ℤ => ω n) = ν :=
      Measure.infinitePi_map_eval (fun _ : ℕ => ν) n
    apply (ae_map_iff (measurable_pi_apply n).aemeasurable MeasurableSet.of_discrete).mp
    rwa [hmap]
  have hall : ∀ᵐ ω ∂μ, ∀ n, -1 ≤ ω n := ae_all_iff.mpr hstep
  filter_upwards [hall] with ω hω
  by_cases hN : (N : WithTop ℕ) ≤ walkHitting ω
  · have hEN : ω ∈ prefixEvent N := by rwa [prefixEvent_eq_le_walkHitting]
    rw [Set.indicator_of_mem hEN]
    have hmem (n : ℕ) (hn : n ∈ Finset.range N) : ω ∈ prefixEvent (n + 1) := by
      rw [prefixEvent_eq_le_walkHitting]
      apply le_trans _ hN
      exact WithTop.coe_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hn))
    unfold stoppedIncrements
    rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (hmem n hn) _]
    push_cast
    rfl
  · have htop : walkHitting ω ≠ ⊤ := by
      intro ht
      rw [ht] at hN
      exact hN le_top
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp htop
    have hjN : j < N := by
      have hlt : walkHitting ω < (N : WithTop ℕ) := lt_of_not_ge hN
      rw [← hj] at hlt
      exact WithTop.coe_lt_coe.mp hlt
    have hEN : ω ∉ prefixEvent N := by
      intro h
      apply hN
      have h' : ω ∈ {ω | (N : WithTop ℕ) ≤ walkHitting ω} := by
        rw [← prefixEvent_eq_le_walkHitting]
        exact h
      exact h'
    have hj1 : 1 ≤ j := by
      have h := le_hittingAfter (u := fun k (ω : ℕ → ℤ) => ∑ i ∈ Finset.range k, ω i)
        (s := Set.Iio 0) (n := 1) ω
      change 1 ≤ walkHitting ω at h
      rw [← hj] at h
      exact WithTop.coe_le_coe.mp h
    have hmem (n : ℕ) : ω ∈ prefixEvent (n + 1) ↔ n < j := by
      rw [prefixEvent_eq_le_walkHitting]
      change ((n + 1 : ℕ) : WithTop ℕ) ≤ walkHitting ω ↔ n < j
      rw [← hj]
      constructor
      · intro h
        have h' := WithTop.coe_le_coe.mp h
        change n + 1 ≤ j at h'
        omega
      · intro h
        have hnj : n + 1 ≤ j := by omega
        exact WithTop.coe_mono hnj
    have hstop : stoppedIncrements N ω = ∑ n ∈ Finset.range j, (ω n : ℝ) := by
      unfold stoppedIncrements
      have hsubset : Finset.range j ⊆ Finset.range N := by
        intro x hx
        exact Finset.mem_range.mpr ((Finset.mem_range.mp hx).trans hjN)
      have hsumsub : (∑ n ∈ Finset.range j,
          (prefixEvent (n + 1)).indicator (fun x => (x n : ℝ)) ω) =
          ∑ n ∈ Finset.range N, (prefixEvent (n + 1)).indicator (fun x => (x n : ℝ)) ω := by
        apply Finset.sum_subset hsubset
        intro n _ hnj
        have hn : ¬n < j := by simpa using hnj
        exact Set.indicator_of_notMem (fun h => hn ((hmem n).mp h)) _
      rw [← hsumsub]
      apply Finset.sum_congr rfl
      intro n hn
      exact Set.indicator_of_mem ((hmem n).mpr (Finset.mem_range.mp hn)) _
    have hneg : (∑ i ∈ Finset.range j, ω i) < 0 := by
      have h := hittingAfter_mem_set_of_ne_top (u := fun k (ω : ℕ → ℤ) =>
        ∑ i ∈ Finset.range k, ω i) (s := Set.Iio 0) (n := 1) htop
      change (∑ i ∈ Finset.range (walkHitting ω).untopA, ω i) < 0 at h
      rw [← hj] at h
      exact h
    have hpref : ω ∈ prefixEvent j := by
      rw [prefixEvent_eq_le_walkHitting]
      change (j : WithTop ℕ) ≤ walkHitting ω
      rw [← hj]
      exact le_rfl
    have hprev : 0 ≤ ∑ i ∈ Finset.range (j - 1), ω i :=
      hpref (j - 1) (by omega)
    have hsum : (∑ i ∈ Finset.range j, ω i) =
        (∑ i ∈ Finset.range (j - 1), ω i) + ω (j - 1) := by
      calc
        _ = ∑ i ∈ Finset.range (j - 1 + 1), ω i := by congr 2; omega
        _ = _ := Finset.sum_range_succ _ _
    have hjval : (∑ i ∈ Finset.range j, ω i) = -1 := by
      have hlow : -1 ≤ ∑ i ∈ Finset.range j, ω i := by
        rw [hsum]
        linarith [hω (j - 1)]
      omega
    have hjvalR : (∑ n ∈ Finset.range j, (ω n : ℝ)) = -1 := by exact_mod_cast hjval
    rw [Set.indicator_of_notMem hEN, hstop, hjvalR]
    ring

private theorem stoppedIncrements_add_one_nonneg (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ν {z : ℤ | z < -1} = 0) (N : ℕ) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), 0 ≤ stoppedIncrements N ω + 1 := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  have hν : ∀ᵐ z ∂ν, -1 ≤ z := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
    exact le_of_not_gt hz
  have hmap : μ.map (fun ω : ℕ → ℤ => ω (N - 1)) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) (N - 1)
  have hlast : ∀ᵐ ω ∂μ, -1 ≤ ω (N - 1) := by
    apply (ae_map_iff (measurable_pi_apply (N - 1)).aemeasurable
      MeasurableSet.of_discrete).mp
    rwa [hmap]
  filter_upwards [stoppedIncrements_add_one ν hskip N, hlast] with ω hω hlast
  rw [hω]
  by_cases h : ω ∈ prefixEvent N
  · rw [Set.indicator_of_mem h]
    have hk := h (N - 1)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hnonneg := hk (by omega)
      change 0 ≤ ∑ i ∈ Finset.range (N - 1), ω i at hnonneg
      have hsum : (∑ i ∈ Finset.range N, ω i) =
          (∑ i ∈ Finset.range (N - 1), ω i) + ω (N - 1) := by
        calc
          _ = ∑ i ∈ Finset.range (N - 1 + 1), ω i := by congr 2; omega
          _ = _ := Finset.sum_range_succ _ _
      have hnonneg' : 0 ≤ (∑ i ∈ Finset.range N, ω i) + 1 := by
        rw [hsum]
        linarith [hlast]
      exact_mod_cast hnonneg'
  · simp [Set.indicator_of_notMem h]

/-- Negative drift and downward-skip-free support imply summability of the hitting tail. -/
theorem summable_survivalTail_add_one (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (hskip : ν {z : ℤ | z < -1} = 0) :
    Summable (fun n : ℕ => survivalTail ν (n + 1)) := by
  apply summable_of_sum_range_le (c := γ⁻¹) (fun _ => ENNReal.toReal_nonneg)
  intro N
  have hnonneg : 0 ≤ ∫ ω, stoppedIncrements N ω + 1
      ∂(Measure.infinitePi fun _ : ℕ => ν) := by
    apply integral_nonneg_of_ae
    exact stoppedIncrements_add_one_nonneg ν hskip N
  rw [integral_add (integrable_stoppedIncrements ν hint N) (integrable_const 1),
    integral_stoppedIncrements ν hint hmean, integral_const, probReal_univ, one_smul] at hnonneg
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hγ).mpr
  calc
    _ = γ * ∑ n ∈ Finset.range N, survivalTail ν (n + 1) := mul_comm _ _
    _ ≤ 1 := by linarith

private theorem integrable_eval_fun (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {f : ℤ → ℝ} (hfint : Integrable f ν) (n : ℕ) :
    Integrable (fun ω : ℕ → ℤ => f (ω n)) (Measure.infinitePi fun _ : ℕ => ν) := by
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω n) = ν :=
    Measure.infinitePi_map_eval (fun _ : ℕ => ν) n
  have hi : Integrable f ((Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ω n)) := by
    rwa [hmap]
  have hc := (integrable_map_measure hi.aestronglyMeasurable
    (measurable_pi_apply n).aemeasurable).mp hi
  simpa [Function.comp_def] using hc

/-- The first strictly negative hitting time is measurable. -/
theorem measurable_walkHitting : Measurable walkHitting := by
  rw [ENat.measurable_iff]
  intro n
  have hn := measurableSet_prefixEvent n
  have hs := measurableSet_prefixEvent (n + 1)
  rw [prefixEvent_eq_le_walkHitting] at hn hs
  have heq : walkHitting ⁻¹' {(n : WithTop ℕ)} =
      {ω | (n : WithTop ℕ) ≤ walkHitting ω} \
        {ω | ((n + 1 : ℕ) : WithTop ℕ) ≤ walkHitting ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
      exact ⟨le_rfl, not_le_of_gt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))⟩
    · rintro ⟨hle, hnot⟩
      change walkHitting ω = (n : WithTop ℕ)
      exact le_antisymm (ENat.lt_natCast_add_one_iff.mp (lt_of_not_ge hnot)) hle
  exact heq.symm ▸ hn.diff hs

private theorem integrable_tsum_and_ae_summable_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n => ∫ ω, ‖F n ω‖ ∂μ) :
    Integrable (fun ω => ∑' n, F n ω) μ ∧
      ∀ᵐ ω ∂μ, Summable fun n => ‖F n ω‖ := by
  have hnorm (n : ℕ) : (∫⁻ ω, ‖F n ω‖ₑ ∂μ) =
      ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂μ) := by
    rw [integral_norm_eq_lintegral_enorm (hF_int n).1]
    exact (ENNReal.ofReal_toReal (hF_int n).2.ne).symm
  have hsumenn : (∑' n, ∫⁻ ω, ‖F n ω‖ₑ ∂μ) =
      ENNReal.ofReal (∑' n, ∫ ω, ‖F n ω‖ ∂μ) := by
    calc
      _ = ∑' n, ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂μ) := tsum_congr hnorm
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg
        (fun _ => integral_nonneg fun _ => norm_nonneg _) hF_sum).symm
  have hfinite : (∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hF_int n).1.enorm), hsumenn]
    exact ENNReal.ofReal_ne_top
  constructor
  · refine ⟨AEMeasurable.tsum (fun n => (hF_int n).1.aemeasurable) |>.aestronglyMeasurable, ?_⟩
    calc
      (∫⁻ ω, ‖∑' n, F n ω‖ₑ ∂μ) ≤ ∫⁻ ω, ∑' n, ‖F n ω‖ₑ ∂μ := by
        apply lintegral_mono
        intro ω
        exact enorm_tsum_le_tsum_enorm
      _ < ⊤ := hfinite.lt_top
  · have hae := ae_lt_top' (AEMeasurable.tsum fun n => (hF_int n).1.enorm) hfinite
    filter_upwards [hae] with ω hω
    exact tsum_enorm_ne_top_iff_summable_norm.mp hω.ne

private noncomputable def stoppedResidual (N : ℕ) (ω : ℕ → ℤ) : ℝ :=
  (prefixEvent N).indicator (fun x => ((∑ i ∈ Finset.range N, x i : ℤ) : ℝ) + 1) ω

/-- Wald's identity for the first strictly negative time gives `E[ζ] = γ⁻¹`. -/
theorem expectedHittingTime_eq_inv (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ : 0 < γ) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hmean : mean ν = -γ) (hskip : ν {z : ℤ | z < -1} = 0) :
    expectedHittingTime ν = γ⁻¹ := by
  let μ := Measure.infinitePi fun _ : ℕ => ν
  let G : ℕ → (ℕ → ℤ) → ℝ := fun n =>
    (prefixEvent (n + 1)).indicator (fun x => |x n|)
  let D : (ℕ → ℤ) → ℝ := fun ω => 1 + ∑' n, G n ω
  have hsummable := summable_survivalTail_add_one ν hγ hint hmean hskip
  have hGint (n : ℕ) : Integrable (G n) μ :=
    (integrable_eval_fun ν hint.abs n).indicator (measurableSet_prefixEvent (n + 1))
  have hGnorm_int (n : ℕ) : (∫ ω, ‖G n ω‖ ∂μ) =
      survivalTail ν (n + 1) * ∫ z, |(z : ℝ)| ∂ν := by
    calc
      (∫ ω, ‖G n ω‖ ∂μ) = ∫ ω, G n ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        by_cases hω : ω ∈ prefixEvent (n + 1) <;>
          simp [G, hω, Real.norm_eq_abs]
      _ = _ := integral_indicator_prefix_mul_eval_fun ν
        (f := fun z : ℤ => |(z : ℝ)|) hint.abs n
  have hGsum : Summable fun n => ∫ ω, ‖G n ω‖ ∂μ := by
    simpa only [hGnorm_int] using hsummable.mul_right (∫ z, |(z : ℝ)| ∂ν)
  have hseries := integrable_tsum_and_ae_summable_norm hGint hGsum
  have hDint : Integrable D μ := (integrable_const 1).add hseries.1
  have hRmeas (N : ℕ) : AEStronglyMeasurable (stoppedResidual N) μ := by
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ (measurableSet_prefixEvent N)
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (by fun_prop)).add_const 1
  have hbound (N : ℕ) : ∀ᵐ ω ∂μ, ‖stoppedResidual N ω‖ ≤ D ω := by
    filter_upwards [stoppedIncrements_add_one ν hskip N,
      stoppedIncrements_add_one_nonneg ν hskip N, hseries.2] with ω heq hnonneg hs
    have hRnonneg : 0 ≤ stoppedResidual N ω := by
      unfold stoppedResidual
      rw [← heq]
      exact hnonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hRnonneg]
    have hGnonneg (n : ℕ) : 0 ≤ G n ω := by
      by_cases hω : ω ∈ prefixEvent (n + 1) <;> simp [G, hω]
    have hGnorm (n : ℕ) : ‖G n ω‖ = G n ω := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGnonneg n)]
    have hs' : Summable fun n => G n ω := by simpa only [hGnorm] using hs
    have hterm (n : ℕ) :
        (prefixEvent (n + 1)).indicator (fun x => (x n : ℝ)) ω ≤ G n ω := by
      by_cases hω : ω ∈ prefixEvent (n + 1) <;>
        simp [G, hω, le_abs_self]
    have hsum : stoppedIncrements N ω ≤ ∑ n ∈ Finset.range N, G n ω := by
      unfold stoppedIncrements
      exact Finset.sum_le_sum fun n _ => hterm n
    have hpart : (∑ n ∈ Finset.range N, G n ω) ≤ ∑' n, G n ω :=
      Summable.sum_le_tsum (Finset.range N) (fun n _ => hGnonneg n) hs'
    calc
      stoppedResidual N ω = stoppedIncrements N ω + 1 := heq.symm
      _ ≤ (∑ n ∈ Finset.range N, G n ω) + 1 := by linarith
      _ ≤ (∑' n, G n ω) + 1 := by linarith
      _ = D ω := by dsimp [D]; ring
  have hfinite : ∀ᵐ ω ∂μ, ENat.toENNReal (walkHitting ω) < ⊤ := by
    exact ae_lt_top (Measurable.of_discrete.comp measurable_walkHitting)
      (expectedHittingTime_eq_lintegral_toReal ν hsummable).1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => stoppedResidual N ω) atTop (𝓝 0) := by
    filter_upwards [hfinite] with ω hτ
    have htop : walkHitting ω ≠ ⊤ := by
      intro ht
      rw [ht, ENat.toENNReal_top] at hτ
      exact (lt_irrefl _ hτ)
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
    have heq : ∀ᶠ N : ℕ in atTop, stoppedResidual N ω = 0 := by
      filter_upwards [eventually_ge_atTop (m + 1)] with N hN
      unfold stoppedResidual
      rw [Set.indicator_of_notMem]
      intro hmem
      have hle : (N : WithTop ℕ) ≤ walkHitting ω := by
        have h' : ω ∈ {ω | (N : WithTop ℕ) ≤ walkHitting ω} := by
          rw [← prefixEvent_eq_le_walkHitting]
          exact hmem
        exact h'
      rw [← hm] at hle
      have hle' : N ≤ m := WithTop.coe_le_coe.mp hle
      omega
    apply tendsto_const_nhds.congr'
    filter_upwards [heq] with N hN
    exact hN.symm
  have hlimInt : Tendsto (fun N => ∫ ω, stoppedResidual N ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence D hRmeas hDint hbound hlim
    simpa using h
  have href (N : ℕ) : (∫ ω, stoppedResidual N ω ∂μ) =
      1 - γ * ∑ n ∈ Finset.range N, survivalTail ν (n + 1) := by
    have hi : (∫ ω, stoppedIncrements N ω + 1 ∂μ) = ∫ ω, stoppedResidual N ω ∂μ :=
      integral_congr_ae (stoppedIncrements_add_one ν hskip N)
    rw [integral_add (integrable_stoppedIncrements ν hint N) (integrable_const 1),
      integral_stoppedIncrements ν hint hmean, integral_const, probReal_univ, one_smul] at hi
    calc
      _ = -γ * (∑ n ∈ Finset.range N, survivalTail ν (n + 1)) + 1 := hi.symm
      _ = _ := by ring
  have hsum : Tendsto (fun N => ∑ n ∈ Finset.range N, survivalTail ν (n + 1))
      atTop (𝓝 (expectedHittingTime ν)) := hsummable.hasSum.tendsto_sum_nat
  have hconst : Tendsto (fun N => 1 - γ * ∑ n ∈ Finset.range N, survivalTail ν (n + 1))
      atTop (𝓝 (1 - γ * expectedHittingTime ν)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hsum)
  have heq : 1 - γ * expectedHittingTime ν = 0 := by
    apply tendsto_nhds_unique hconst
    simpa only [href] using hlimInt
  rw [inv_eq_one_div]
  apply (eq_div_iff hγ.ne').mpr
  nlinarith

private theorem rightTail_slow (ν : Measure ℤ) {β : ℝ}
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    SlowlyVarying (fun x => x ^ β * rightTail ν x) := by
  intro c hc
  have h := (hreg c hc).const_mul (c ^ β)
  rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_rightTail_pos ν hreg] with x hx htail
  rw [Real.mul_rpow hc.le hx.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hx β), htail.ne']

private theorem rightTail_power_zero (ν : Measure ℤ) {β q : ℝ} (hq : q < β)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun x => x ^ q * rightTail ν x) atTop (𝓝 0) := by
  have h := SlowVariation.slow_rpow_neg_mul_tendsto_zero
    ((measurable_id.pow_const β).mul (measurable_rightTail ν))
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le β) ENNReal.toReal_nonneg)
    (rightTail_slow ν hreg) (sub_pos.mpr hq)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (-(β - q)) * (x ^ β * rightTail ν x) = _
  rw [← mul_assoc, ← Real.rpow_add hx, neg_sub, sub_add_cancel]

private theorem rightTail_power_top (ν : Measure ℤ) {β q : ℝ} (hq : β < q)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun x => x ^ q * rightTail ν x) atTop atTop := by
  have h := SlowVariation.slow_rpow_mul_tendsto_atTop
    ((measurable_id.pow_const β).mul (measurable_rightTail ν))
    (fun x hx => mul_nonneg (Real.rpow_nonneg hx.le β) ENNReal.toReal_nonneg)
    (rightTail_slow ν hreg) (sub_pos.mpr hq)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (q - β) * (x ^ β * rightTail ν x) = _
  rw [← mul_assoc, ← Real.rpow_add hx, sub_add_cancel]

private theorem integrable_posPart_rpow (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β p : ℝ} (hp : 1 < p) (hpβ : p < β)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν := by
  let q := (p + β) / 2
  let f : ℝ → ℝ := fun t => rightTail ν t * t ^ (p - 1)
  have hq : p < q := by dsimp [q]; linarith
  have hf : Measurable f := (measurable_rightTail ν).mul (measurable_id.pow_const _)
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t :=
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht _)
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    ((rightTail_power_zero ν (q := q) (by dsimp [q]; linarith) hreg).eventually_le_const
      (show 0 < (1 : ℝ) by norm_num))
  let B := max 1 A
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hnear : IntegrableOn f (Set.Ioc 0 B) := by
    apply Integrable.mono' (integrable_const (B ^ (p - 1))) hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem₀ measurableSet_Ioc.nullMeasurableSet] with t ht
    rw [Real.norm_of_nonneg (hnonneg t ht.1.le)]
    have htail : rightTail ν t ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) htail |>.trans
      (Real.rpow_le_rpow ht.1.le ht.2 (by linarith))
  have hfar : IntegrableOn f (Set.Ioi B) := by
    apply Integrable.mono' (integrableOn_Ioi_rpow_of_lt
      (a := p - 1 - q) (by linarith) hB) hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem₀ measurableSet_Ioi.nullMeasurableSet] with t ht
    have ht0 : 0 < t := hB.trans ht
    have hh := hA t ((le_max_right 1 A).trans ht.le)
    rw [Real.norm_of_nonneg (hnonneg t ht0.le), sub_eq_add_neg (p - 1), Real.rpow_add ht0]
    calc f t = (t ^ q * rightTail ν t) * (t ^ (p - 1) * t ^ (-q)) := by
          dsimp [f]
          rw [Real.rpow_neg ht0.le]
          field_simp [ne_of_gt (Real.rpow_pos_of_pos ht0 q)]
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hh
  have hfi : IntegrableOn f (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hB.le]
    exact hnear.union hfar
  have hm : Measurable (fun z : ℤ => max (z : ℝ) 0) := measurable_of_countable _
  rw [← lintegral_ofReal_ne_top_iff_integrable (hm.pow_const p).aestronglyMeasurable
    (ae_of_all _ fun z => Real.rpow_nonneg (le_max_right (z : ℝ) 0) p)]
  rw [lintegral_rpow_eq_lintegral_meas_le_mul ν (ae_of_all _ fun z => le_max_right (z : ℝ) 0)
    hm.aemeasurable (zero_lt_one.trans hp)]
  have heq : (∫⁻ t in Set.Ioi (0 : ℝ), ν {z : ℤ | t ≤ max (z : ℝ) 0} *
      ENNReal.ofReal (t ^ (p - 1))) = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (f t) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem₀ measurableSet_Ioi.nullMeasurableSet] with t ht
    have hs : {z : ℤ | t ≤ max (z : ℝ) 0} = {z : ℤ | t ≤ (z : ℝ)} := by
      ext z
      simp [le_max_iff, not_le.mpr (Set.mem_Ioi.mp ht)]
    rw [hs]
    simp [f, rightTail, measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem₀ measurableSet_Ioi.nullMeasurableSet] with t ht
      exact hnonneg t (Set.mem_Ioi.mp ht).le)).2 hfi)

private theorem truncated_envelope (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p) (hp2 : p < 2)
    (hmom : Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν ≤ 0)
    (hskip : ν {z : ℤ | z < -1} = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      let m := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
      m ≤ mean ν ∧ (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (m + 1) ^ 2 ≤ C * (y + 1) ^ (2 - p) := by
  let M := ∫ z : ℤ, (max (z : ℝ) 0) ^ p ∂ν
  have hM : 0 ≤ M := integral_nonneg (fun z => Real.rpow_nonneg (le_max_right (z : ℝ) 0) _)
  refine ⟨4 * M + 6, by positivity, ?_⟩
  intro y hy m
  let B := (y + 1) ^ (2 - p)
  have hB : 1 ≤ B := Real.one_le_rpow (by linarith) (by linarith)
  have hmInt : Integrable (fun z : ℤ => if (z : ℝ) ≤ y then (z : ℝ) else 0) ν := by
    apply hint.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards [] with z
    change ‖(if (z : ℝ) ≤ y then (z : ℝ) else 0)‖ ≤ ‖(z : ℝ)‖
    split_ifs <;> simp
  have hlower : -1 ≤ m := by
    simpa [m] using integral_mono_ae (integrable_const (-1 : ℝ)) hmInt (by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
      have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
      split_ifs <;> linarith)
  have hupper : m ≤ mean ν := integral_mono hmInt hint (fun z => by split_ifs <;> linarith)
  refine ⟨hupper, ?_⟩
  have htr : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      ∫ z : ℤ, (4 * B) * (max (z : ℝ) 0) ^ p + 1 ∂ν := by
    apply integral_mono_of_nonneg (Eventually.of_forall (fun z => by split_ifs <;> positivity))
      ((hmom.const_mul _).add (integrable_const _))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hskip] with z hz
    have hz' : (-1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt hz
    change (if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0) ≤
      4 * B * (max (z : ℝ) 0) ^ p + 1
    split_ifs with hzy
    · by_cases hz0 : (z : ℝ) ≤ 0
      · have := Real.rpow_nonneg (le_max_right (z : ℝ) 0) p
        nlinarith [mul_nonneg (show 0 ≤ 4 * B by linarith) this]
      · have hzpos : (0 : ℤ) < z := by exact_mod_cast lt_of_not_ge hz0
        have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hzpos
        rw [max_eq_left (le_of_lt (lt_of_not_ge hz0))]
        have hpw : (z : ℝ) ^ (2 - p) ≤ B :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hsq : ((z : ℝ) + 1) ^ 2 ≤ 4 * (z : ℝ) ^ 2 := by nlinarith
        have he : (z : ℝ) ^ (2 : ℕ) = (z : ℝ) ^ (2 - p) * (z : ℝ) ^ p := by
          rw [← Real.rpow_add (by linarith : 0 < (z : ℝ)), sub_add_cancel, Real.rpow_two]
        rw [he] at hsq
        exact hsq.trans (by
          have := mul_le_mul_of_nonneg_right hpw (Real.rpow_nonneg (zero_le_one.trans hz1) p)
          linarith)
    · have := Real.rpow_nonneg (le_max_right (z : ℝ) 0) p
      nlinarith [mul_nonneg (show 0 ≤ 4 * B by linarith) this]
  rw [integral_add (hmom.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at htr
  have hm0 := hupper.trans hmean
  have hbound : (m + 1) ^ 2 ≤ 1 := by nlinarith
  change _ ≤ (4 * M + 6) * B
  nlinarith

/-- A sufficiently small linear cutoff makes a nonnegative endpoint with only truncated steps
negligible even on the scale of one step's right tail. -/
theorem exists_tendsto_truncatedSumTail_div_rightTail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0) (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    ∃ d : ℝ, 0 < d ∧ d < γ / 2 ∧ Tendsto (fun n : ℕ =>
      (Measure.pi fun _ : Fin n => ν).real
        {x | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ d * (n : ℝ) - 1} /
        rightTail ν (γ * (n : ℝ))) atTop (𝓝 0) := by
  let p := (1 + min β 2) / 2
  have hp : 1 < p := by dsimp [p]; linarith [lt_min hβ (by norm_num : (1 : ℝ) < 2)]
  have hpβ : p < β := by dsimp [p]; linarith [min_le_left β (2 : ℝ)]
  have hp2 : p < 2 := by dsimp [p]; linarith [min_le_right β (2 : ℝ)]
  obtain ⟨C, hC, henv⟩ := truncated_envelope ν hp hp2 (integrable_posPart_rpow ν hp hpβ hreg)
    hint (by rw [hmean]; linarith) hskip
  let q := β + 1
  let a := q / (p - 1)
  have ha : 2 < a := (lt_div_iff₀ (by linarith)).2 (by dsimp [q]; linarith)
  let d := γ / a
  have hd : 0 < d := div_pos hγ (by linarith)
  refine ⟨d, hd, (div_lt_div_iff_of_pos_left hγ (by linarith) (by norm_num)).2 ha, ?_⟩
  let K := γ / C * d ^ (p - 1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hγtop : Tendsto (fun n : ℕ => γ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hγ
  have hP := (rightTail_power_top ν (q := q) (by dsimp [q]; linarith) hreg).comp hγtop
  have hlim := hP.inv_tendsto_atTop.const_mul (Real.exp a * K ^ (-a) * γ ^ q)
  simp only [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually_ge_atTop 2,
    eventually_gt_atTop (0 : ℕ), hγtop.eventually (eventually_rightTail_pos ν hreg)]
    with n hcut hn htail
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let y := d * (n : ℝ) - 1
  have hy : 1 ≤ y := by dsimp [y]; linarith
  let m := ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν
  obtain ⟨hm, hV⟩ := henv y hy
  have hb : y + 1 = d * (n : ℝ) := by dsimp [y]; ring
  have hB : 0 < y + 1 := by linarith
  have hscale : γ * (n : ℝ) / (y + 1) = a := by
    rw [hb]; dsimp [d]; field_simp [show a ≠ 0 by linarith, hnR.ne']
  have hbase : γ * (n : ℝ) * (y + 1) / ((n : ℝ) * (C * (y + 1) ^ (2 - p))) =
      K * (n : ℝ) ^ (p - 1) := by
    have he : K * (n : ℝ) ^ (p - 1) = γ / C * (y + 1) ^ (p - 1) := by
      rw [hb, Real.mul_rpow hd.le hnR.le]; dsimp [K]; ring
    rw [he, Real.rpow_sub hB 2 p, Real.rpow_two, Real.rpow_sub hB p 1, Real.rpow_one]
    field_simp [hnR.ne', hC.ne', hB.ne', (Real.rpow_pos_of_pos hB p).ne']
  have hpow : (p - 1) * (-a) = -q := by dsimp [a]; field_simp [show p - 1 ≠ 0 by linarith]
  have hsub : {x : Fin n → ℤ | 0 ≤ ∑ i, (x i : ℝ) ∧ ∀ i, (x i : ℝ) ≤ y} ⊆
      {x : Fin n → ℤ | γ * n ≤ (∑ i, (x i : ℝ)) - (n : ℝ) * m ∧
        ∀ i, (x i : ℝ) ≤ y} := by
    intro x hx
    refine ⟨?_, hx.2⟩
    have hxm := hx.1
    change m ≤ mean ν at hm
    rw [hmean] at hm
    linarith [mul_le_mul_of_nonneg_left hm hnR.le]
  refine (div_le_div_of_nonneg_right (measureReal_mono hsub) htail.le).trans ?_
  apply (div_le_div_of_nonneg_right (BGW.Probability.OneLargeJump.fukNagaev_truncated_le ν hskip
    y (γ * n) (C * (y + 1) ^ (2 - p)) m n n hy (mul_pos hγ hnR) hn le_rfl
    (by positivity) rfl hV) htail.le).trans
  rw [hscale, hbase]
  change _ ≤ Real.exp a * K ^ (-a) * γ ^ q * (((γ * (n : ℝ)) ^ q * _)⁻¹)
  calc
    _ ≤ (Real.exp a * (K * (n : ℝ) ^ (p - 1)) ^ (-a)) / _ := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) htail.le
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    _ = _ := by
      rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hnR.le, hpow,
        Real.rpow_neg hnR.le, Real.mul_rpow hγ.le hnR.le]
      field_simp [(Real.rpow_pos_of_pos hγ q).ne']

/-- The one-big-jump asymptotic `P(Wₙ ≥ 0) ∼ n P(X₁ ≥ γ n)`. -/
theorem tendsto_sumTail_div_natCast_mul_rightTail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => sumTail ν n / ((n : ℝ) * rightTail ν (γ * (n : ℝ))))
      atTop (𝓝 1) := by
  obtain ⟨d, hd, _, htr⟩ :=
    exists_tendsto_truncatedSumTail_div_rightTail ν hβ hγ hint hmean hskip hreg
  apply tendsto_intWalk_nonneg_div_natCast_mul_tail ν hγ hint hmean hreg ⟨d, hd, htr⟩
  intro c hc
  have h := (rightTail_power_zero ν hβ hreg).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa only [Function.comp_def, Real.rpow_one, zero_div, mul_assoc,
    mul_div_cancel_left₀ _ hc.ne', rightTail] using h.div_const c

end BGW.Probability.RandomWalk
