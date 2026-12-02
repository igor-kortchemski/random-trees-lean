/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Combining two-barrier moment bounds into a progeny tail bound

Implementation helpers for the critical deterministic d-ary progeny estimates. At the
logarithmic barrier `L` with `ρ L = 1 + log n + log (1 + log n)`, Markov's inequality applied to
the first moment of the upper exits and to the second moment of the lower exits gives the
uniform tail `C (x + 1) e^{ρ x} / (n (log n)²)` ([AidekonHuZindy2013], proof of Theorem 1 from
Proposition 3 and Lemma 14; [Kortchemski2013], §4).

The arguments are copied from the private binary helpers of `CriticalProgenyMomentsAuxTail` and
`CriticalProgenyMomentsAuxTailProbability`, with the binary tilt replaced by a parameter
`0 < ρ ≤ 1`. The binary combination also used a first-moment bound for the bad lower exits; here
the second moment of all lower exits is used directly, so that term is dropped.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Elementary estimates at the logarithmic barrier -/

/-- The upper-exit term at the barrier (copied from the binary `tail_upper_term`). -/
theorem tail_upper_term {n u v ℓ E W : ℝ} (hn : 0 < n) (hu : 0 < u)
    (huv : u ≤ v) (hvℓ : v ≤ ℓ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    W * (E / (Real.exp 1 * n * v)) / ℓ ≤ W * E / (n * u ^ 2) := by
  have hv := hu.trans_le huv
  have hℓ := hv.trans_le hvℓ
  rw [mul_div_assoc, div_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (mul_nonneg hW hE) (by positivity)
  have h₁ : u ^ 2 ≤ v * ℓ := by
    rw [sq]
    gcongr
    exact huv.trans hvℓ
  have h₂ : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  calc
    n * u ^ 2 ≤ n * (v * ℓ) := by gcongr
    _ ≤ Real.exp 1 * (n * (v * ℓ)) := le_mul_of_one_le_left (by positivity) h₂
    _ = (Real.exp 1 * n * v) * ℓ := by ring

/-- The lower-exit term at the barrier (copied from the binary `tail_good_term`). -/
theorem tail_good_term {n u v ℓ E W : ℝ} (hn : 0 < n) (hu : 0 < u)
    (huv : u ≤ v) (hvℓ : v ≤ ℓ) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    W * (E * (Real.exp 1 * n * v)) / ℓ ^ 3 / (n / 2) ^ 2 ≤
      (4 * Real.exp 1) * (W * E / (n * u ^ 2)) := by
  have hv := hu.trans_le huv
  have hℓ := hv.trans_le hvℓ
  have h : v * u ^ 2 ≤ ℓ ^ 3 := by
    calc
      _ ≤ ℓ * ℓ ^ 2 := mul_le_mul hvℓ
        (pow_le_pow_left₀ hu.le (huv.trans hvℓ) 2) (sq_nonneg _) hℓ.le
      _ = _ := by ring
  have he₁ : W * (E * (Real.exp 1 * n * v)) / ℓ ^ 3 / (n / 2) ^ 2 =
      (4 * Real.exp 1) * (W * E / n) * (v / ℓ ^ 3) := by
    field_simp
    ring
  have he₂ : (4 * Real.exp 1) * (W * E / (n * u ^ 2)) =
      (4 * Real.exp 1) * (W * E / n) * (1 / u ^ 2) := by
    field_simp
  rw [he₁, he₂]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_iff₀ (pow_pos hℓ 3) (pow_pos hu 2)).mpr (by simpa only [one_mul] using h)

/-- The logarithmic barrier, intended for `0 < ρ` and `2 ≤ n`; these hypotheses ensure that
every denominator and logarithm used in the tail estimates has its intended positive value. -/
def tailLevel (ρ : ℝ) (n : ℕ) : ℝ := (1 + Real.log n + Real.log (1 + Real.log n)) / ρ

/-- The scaled barrier. -/
theorem tailLevel_mul {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ρ * tailLevel ρ n = 1 + Real.log n + Real.log (1 + Real.log n) := by
  unfold tailLevel
  field_simp [hρ.ne']

/-- The logarithm of an integer at least two is positive. -/
theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

/-- The exponential of the scaled barrier. -/
theorem exp_tailLevel {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (ρ * tailLevel ρ n) = Real.exp 1 * n * (1 + Real.log n) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [tailLevel_mul hρ, Real.exp_add, Real.exp_add, Real.exp_log hn0,
    Real.exp_log (by linarith [log_nat_pos hn])]

/-- The scaled barrier is at least one. -/
theorem one_le_tailLevel_mul {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ρ * tailLevel ρ n := by
  rw [tailLevel_mul hρ]
  have hu := log_nat_pos hn
  linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log n by linarith)]

/-- The scaled barrier dominates `1 + log n`. -/
theorem one_add_log_le_tailLevel {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} (hn : 2 ≤ n) :
    1 + Real.log n ≤ ρ * tailLevel ρ n := by
  rw [tailLevel_mul hρ]
  have hu := log_nat_pos hn
  exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))

/-- The two moment terms at the barrier are bounded by the target tail (copied from the binary
`tail_bound_terms`, without its bad-exit component). -/
theorem tail_bound_terms {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
    (hn : 2 ≤ n) :
    let ℓ := ρ * tailLevel ρ n
    let W := (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)
    (1 + ρ * x) * Real.exp (ρ * x - ℓ) / ℓ ≤ W ∧
      (1 + ρ * x) * Real.exp (ρ * x + ℓ) / ℓ ^ 3 / ((n : ℝ) / 2) ^ 2 ≤
        4 * Real.exp 1 * W := by
  dsimp only
  let ℓ := ρ * tailLevel ρ n
  let u := Real.log n
  have hu : 0 < u := log_nat_pos hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hvℓ : 1 + u ≤ ℓ := one_add_log_le_tailLevel hρ hn
  have hW : 1 + ρ * x ≤ x + 1 := by
    have := mul_le_mul_of_nonneg_right hρ1 hx
    linarith
  have hW0 : 0 ≤ 1 + ρ * x := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.exp_sub, exp_tailLevel hρ hn]
    refine (tail_upper_term hn0 hu (by linarith) hvℓ (Real.exp_nonneg _) hW0).trans ?_
    gcongr
  · rw [Real.exp_add, exp_tailLevel hρ hn]
    refine (tail_good_term hn0 hu (by linarith) hvℓ (Real.exp_nonneg _) hW0).trans ?_
    gcongr

/-- Beyond the barrier, the target tail is at least one (copied from the binary
`one_le_tail_bound_of_level_lt`). -/
theorem one_le_tail_bound_of_level_lt {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : tailLevel ρ n < x) :
    1 ≤ (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2) := by
  have hu := log_nat_pos hn
  have hx0 : 0 < x := by
    have hL : 0 < tailLevel ρ n := by
      by_contra! hh
      linarith [one_le_tailLevel_mul hρ hn, mul_nonpos_of_nonneg_of_nonpos hρ.le hh]
    exact hL.trans hx
  have h₁ : Real.log n ≤ x + 1 := by
    have hℓ := one_add_log_le_tailLevel hρ hn
    have hlt := mul_lt_mul_of_pos_left hx hρ
    have hρx := mul_le_mul_of_nonneg_right hρ1 hx0.le
    linarith
  have h₂ : Real.exp 1 * (n : ℝ) * (1 + Real.log n) ≤ Real.exp (ρ * x) := by
    rw [← exp_tailLevel hρ hn]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hρ.le)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (le_div_iff₀ (by positivity)).2
  rw [one_mul, sq]
  calc
    (n : ℝ) * (Real.log n * Real.log n) ≤ (x + 1) * (n * (1 + Real.log n)) := by
      rw [mul_left_comm]
      gcongr
      linarith
    _ ≤ (x + 1) * Real.exp (ρ * x) := by
      gcongr
      calc
        (n : ℝ) * (1 + Real.log n) ≤ Real.exp 1 * (n * (1 + Real.log n)) := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)) (by positivity)
        _ ≤ _ := by rw [← mul_assoc]; exact h₂

/-! ## Markov's inequality at the barrier -/

/-- A nonzero sum of natural-number casts is at least one. -/
theorem one_le_tsum_natCast_of_ne_zero {f : ℕ → ℕ}
    (h : (∑' n, (f n : ℝ≥0∞)) ≠ 0) : 1 ≤ ∑' n, (f n : ℝ≥0∞) := by
  obtain ⟨n, hn⟩ := not_forall.mp (mt ENNReal.tsum_eq_zero.mpr h)
  have hn' : f n ≠ 0 := by intro h; exact hn (by simp [h])
  exact (show (1 : ℝ≥0∞) ≤ f n by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn').trans
    (ENNReal.le_tsum (f := fun k => (f k : ℝ≥0∞)) n)

/-- Markov's inequality with a real bound on the integral. -/
theorem measure_ge_le_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {B t : ℝ} (ht : 0 < t)
    (hB : (∫⁻ ω, f ω ∂μ) ≤ ENNReal.ofReal B) :
    μ {ω | ENNReal.ofReal t ≤ f ω} ≤ ENNReal.ofReal (B / t) := by
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr ht))) (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm]
  exact (mul_meas_ge_le_lintegral hf _).trans hB

/-- The uniform tail bound from a first-moment bound on the upper exits `H` and a second-moment
bound on the lower exits `G`, when `T ≤ G` on the event without upper exits (adapted from the
binary `tail_le_from_moments`, which also allowed an additive first-moment term). -/
theorem tail_le_from_moments {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℝ → Ω → ℝ≥0∞) (H G : ℝ → ℝ → Ω → ℝ≥0∞)
    (hmH : ∀ L x, Measurable (H L x)) (hmG : ∀ L x, Measurable (G L x))
    (hH₁ : ∀ L x ω, H L x ω ≠ 0 → 1 ≤ H L x ω)
    (hcmp : ∀ L x, ∀ᵐ ω ∂μ, H L x ω = 0 → T x ω ≤ G L x ω)
    {C₁ C₃ : ℝ} (h₁ : 0 < C₁) (h₃ : 0 < C₃)
    (hH : ∀ L x : ℝ, 1 ≤ ρ * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, H L x ω ∂μ) ≤
        ENNReal.ofReal (C₁ * (1 + ρ * x) * Real.exp (ρ * (x - L)) / (ρ * L)))
    (hG : ∀ L x : ℝ, 1 ≤ ρ * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, G L x ω ^ 2 ∂μ) ≤
        ENNReal.ofReal (C₃ * (1 + ρ * x) * Real.exp (ρ * x + ρ * L) / (ρ * L) ^ 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      μ {ω | (n : ℝ≥0∞) < T x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)) := by
  let C := 1 + C₁ + C₃ * (4 * Real.exp 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun x hx n hn => ?_⟩
  let W := (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hgoal : C * W = C * (x + 1) * Real.exp (ρ * x) / (n * Real.log n ^ 2) := by
    unfold W
    ring
  rw [← hgoal]
  let L := tailLevel ρ n
  by_cases hxL : x ≤ L
  · have hnat : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn2 : 0 < (n : ℝ) / 2 := div_pos hnat (by norm_num)
    let t := ENNReal.ofReal ((n : ℝ) / 2)
    let AH := {ω | (1 : ℝ≥0∞) ≤ H L x ω}
    let AG := {ω | t ≤ G L x ω}
    have hsum : t + t = (n : ℝ≥0∞) := by
      dsimp [t]
      rw [← ENNReal.ofReal_add hn2.le hn2.le,
        show (n : ℝ) / 2 + n / 2 = n by ring, ENNReal.ofReal_natCast]
    have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | (n : ℝ≥0∞) < T x ω} → ω ∈ AH ∪ AG := by
      filter_upwards [hcmp L x] with ω hω ht
      by_contra hh
      simp only [Set.mem_union, not_or, AH, AG, Set.mem_ofPred_eq, not_le] at hh
      have hz : H L x ω = 0 := by
        by_contra hz
        exact not_le_of_gt hh.1 (hH₁ L x ω hz)
      exact (not_lt_of_ge ((hω hz).trans ((hh.2.le.trans le_add_self).trans_eq hsum))) ht
    have hL : 1 ≤ ρ * L := one_le_tailLevel_mul hρ hn
    obtain ⟨htermH, htermG⟩ := tail_bound_terms hρ hρ1 hx hn
    have hHA : μ AH ≤ ENNReal.ofReal (C₁ * W) := by
      refine (by simpa [AH] using mul_meas_ge_le_lintegral (hmH L x) 1 :
        μ AH ≤ ∫⁻ ω, H L x ω ∂μ).trans ((hH L x hL hx hxL).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      simpa only [show ρ * (x - L) = ρ * x - ρ * L by ring, L, W, mul_assoc,
        mul_div_assoc] using mul_le_mul_of_nonneg_left htermH h₁.le
    have hGA : μ AG ≤ ENNReal.ofReal (C₃ * (4 * Real.exp 1) * W) := by
      refine (measure_mono (show AG ⊆ {ω | ENNReal.ofReal (((n : ℝ) / 2) ^ 2) ≤
          G L x ω ^ 2} from fun ω hω => ?_)).trans ?_
      · rw [ENNReal.ofReal_pow hn2.le]
        exact pow_le_pow_left' (show t ≤ G L x ω from hω) 2
      · refine (measure_ge_le_of_lintegral ((hmG L x).pow_const 2)
          (sq_pos_of_pos hn2) (hG L x hL hx hxL)).trans ?_
        apply ENNReal.ofReal_le_ofReal
        simpa only [L, W, mul_assoc, mul_div_assoc] using mul_le_mul_of_nonneg_left htermG h₃.le
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hHA hGA).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    linarith
  · have hμ : μ {ω | (n : ℝ≥0∞) < T x ω} ≤ 1 := by
      rw [← measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ _)
    refine hμ.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    refine (one_le_tail_bound_of_level_lt hρ hρ1 hn (lt_of_not_ge hxL)).trans ?_
    have h : 1 ≤ C := by
      dsimp [C]
      linarith [show 0 ≤ C₃ * (4 * Real.exp 1) by positivity]
    exact le_mul_of_one_le_left hW h

end BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
