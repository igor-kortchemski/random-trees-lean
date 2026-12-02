/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

/-! Bounds for the count and the largest of a random number of amplitudes. -/

public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace BGW.StableTrees.LargeJumpAmplitude

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A nonnegative integrable random variable has its Markov upper bound at a positive level. -/
theorem measureReal_gt_le_mean_div {X : Ω → ℝ} (hX₀ : ∀ f, 0 ≤ X f)
    (hX : Integrable X P) {x : ℝ} (hx : 0 < x) :
    P.real {f | x < X f} ≤ (∫ f, X f ∂P) / x := by
  apply (le_div_iff₀ hx).2
  rw [mul_comm]
  have hm : P.real {f | x < X f} ≤ P.real {f | x ≤ X f} :=
    measureReal_mono (fun f hf => show x ≤ X f from le_of_lt (show x < X f from hf))
      (measure_ne_top P _)
  exact (mul_le_mul_of_nonneg_left hm hx.le).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX₀) hX x)

private lemma expMoment_tail {X : Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hX : Integrable (fun f => Real.exp (lam * X f)) P) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 < x → P.real {f | x < X f} ≤ K / x ^ m := by
  let M := ∫ f, Real.exp (lam * X f) ∂P
  let K := M * ((m.factorial : ℝ) / lam ^ m)
  have hM : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨K, by positivity, fun x hx => ?_⟩
  let b := (lam * x) ^ m / (m.factorial : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsub : {f | x < X f} ⊆ {f | b < Real.exp (lam * X f)} := by
    intro f hf
    exact (Real.pow_div_factorial_le_exp (lam * x) (mul_pos hlam hx).le m).trans_lt
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hf hlam))
  calc
    _ ≤ P.real {f | b < Real.exp (lam * X f)} := measureReal_mono hsub
    _ ≤ M / b := measureReal_gt_le_mean_div (fun _ => (Real.exp_pos _).le) hX hb
    _ = K / x ^ m := by
      dsimp [b, K]
      rw [mul_pow]
      field_simp

private lemma measureReal_biUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  simp only [measureReal_def, ← ENNReal.toReal_sum (fun i _ => measure_ne_top P (A i))]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
    (measure_biUnion_finset_le _ _)

/-- An exponential unit-scale tail and a mean count bound give a power bound on failures. -/
theorem count_amplitude_bad_bound (N : ℝ → Ω → ℕ) (A : ℝ → ℕ → Ω → ℝ)
    (X : Ω → ℝ) {η κ α lam : ℝ} (hη : 0 < η) (hκ : 0 ≤ κ) (hlam : 0 < lam)
    (hX : Integrable (fun f => Real.exp (lam * X f)) P)
    (hN : ∀ ε : ℝ, 0 < ε → P.real {f | ε ^ (-1 - η) < (N ε f : ℝ)} ≤ κ * ε ^ η)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ j : ℕ,
      P.real {f | ε ^ (α - η) < A ε j f} = P.real {f | ε ^ (-η) < X f}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      P.real {f | ¬ ((N ε f : ℝ) ≤ ε ^ (-1 - η) ∧
        ∀ n : ℕ, n ≤ N ε f → A ε n f ≤ ε ^ (α - η))} ≤ C * ε ^ η := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((1 + 2 * η) / η)
  have hm' : 1 + 2 * η ≤ η * (m : ℝ) := by
    linarith [(div_lt_iff₀ hη).mp hm]
  obtain ⟨K, hK, htail⟩ := expMoment_tail hlam hX m
  refine ⟨κ + 2 * K, by positivity, fun ε hε hε₁ => ?_⟩
  let a := ε ^ (-1 - η)
  let b := ε ^ (α - η)
  let S := Finset.range (⌊a⌋₊ + 1)
  let E : Set Ω := {f | a < (N ε f : ℝ)}
  let B (n : ℕ) : Set Ω := {f | b < A ε n f}
  have ha : 1 ≤ a := by
    simpa only [a, Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show -1 - η ≤ 0 by linarith)
  have hcard : (S.card : ℝ) ≤ 2 * a := by
    simp only [S, Finset.card_range, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (zero_le_one.trans ha)]
  have hsub : {f | ¬ ((N ε f : ℝ) ≤ a ∧ ∀ n : ℕ, n ≤ N ε f → A ε n f ≤ b)} ⊆
      E ∪ ⋃ n ∈ S, B n := by
    intro f hf
    by_cases hn : a < (N ε f : ℝ)
    · exact Or.inl hn
    · right
      have hNf : (N ε f : ℝ) ≤ a := le_of_not_gt hn
      obtain ⟨n, hnf, hnB⟩ : ∃ n ≤ N ε f, b < A ε n f := by
        simpa only [mem_ofPred_eq, not_and, hNf, true_implies, not_forall, not_le, exists_prop]
          using hf
      have hnS : n ∈ S := Finset.mem_range.mpr <|
        Nat.lt_succ_of_le (hnf.trans ((Nat.le_floor_iff (zero_le_one.trans ha)).2 hNf))
      exact mem_iUnion₂.mpr ⟨n, hnS, hnB⟩
  have hj (j : ℕ) : P.real (B j) ≤ K * ε ^ (1 + 2 * η) := by
    rw [show P.real (B j) = P.real {f | ε ^ (-η) < X f} from hA ε hε j]
    have hbound := htail (ε ^ (-η)) (Real.rpow_pos_of_pos hε _)
    have hpow : ((ε ^ (-η)) ^ m)⁻¹ = ε ^ (η * (m : ℝ)) := by
      rw [← Real.rpow_mul_natCast hε.le, ← Real.rpow_neg hε.le]
      congr 1
      ring
    rw [div_eq_mul_inv, hpow] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ hm') hK)
  have hprod : a * ε ^ (1 + 2 * η) = ε ^ η := by
    change ε ^ (-1 - η) * ε ^ (1 + 2 * η) = ε ^ η
    rw [← Real.rpow_add hε]
    congr 1
    ring
  calc
    _ ≤ P.real (E ∪ ⋃ n ∈ S, B n) := measureReal_mono hsub
    _ ≤ P.real E + P.real (⋃ n ∈ S, B n) := measureReal_union_le _ _
    _ ≤ κ * ε ^ η + ∑ n ∈ S, P.real (B n) :=
      add_le_add (hN ε hε) (measureReal_biUnion_finset_le _ _)
    _ ≤ κ * ε ^ η + (S.card : ℝ) * (K * ε ^ (1 + 2 * η)) := by
      gcongr
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_le_sum fun j _ => hj j)
    _ ≤ κ * ε ^ η + (2 * a) * (K * ε ^ (1 + 2 * η)) := by gcongr
    _ = (κ + 2 * K) * ε ^ η := by
      calc
        _ = κ * ε ^ η + 2 * K * (a * ε ^ (1 + 2 * η)) := by ring
        _ = _ := by rw [hprod]; ring

/-- Power control at zero implies convergence of the complementary success probabilities. -/
theorem tendsto_good_of_bad_bound (G : ℝ → Set Ω) {η C : ℝ} (hη : 0 < η)
    (hG : ∀ ε : ℝ, 0 < ε → MeasurableSet (G ε))
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → P.real (G ε)ᶜ ≤ C * ε ^ η) :
    Tendsto (fun ε => P.real (G ε)) (𝓝[>] 0) (𝓝 1) := by
  have ht : Tendsto (fun ε : ℝ => C * ε ^ η) (𝓝[>] 0) (𝓝 0) := by
    have ht' := (Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto
    simpa only [Real.zero_rpow hη.ne', mul_zero] using
      (ht'.mono_left nhdsWithin_le_nhds).const_mul C
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0 : ℝ) ∧ ε < 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with ε hε hε₁
      exact ⟨hε, hε₁⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using tendsto_const_nhds.sub ht) tendsto_const_nhds
  · filter_upwards [hev] with ε hε
    have h := hbound ε hε.1 hε.2.le
    rw [measureReal_compl (hG ε hε.1), probReal_univ] at h
    linarith
  · exact Eventually.of_forall fun _ => measureReal_le_one

omit [IsProbabilityMeasure P] in
/-- Power control at the dyadic scales implies summability. -/
theorem summable_dyadic_of_bad_bound (G : ℝ → Set Ω) {η C : ℝ} (hη : 0 < η)
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → P.real (G ε) ≤ C * ε ^ η) :
    Summable (fun n : ℕ => P.real (G ((2 : ℝ) ^ (-(n : ℝ))))) := by
  have hr₀ : 0 ≤ (2 : ℝ) ^ (-η) := by positivity
  have hr₁ : (2 : ℝ) ^ (-η) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => C * ((2 : ℝ) ^ (-η)) ^ n)
    (fun _ => measureReal_nonneg) ?_ ((summable_geometric_of_lt_one hr₀ hr₁).mul_left C)
  intro n
  have hε : (2 : ℝ) ^ (-(n : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg n))
  refine (hbound _ (by positivity) hε).trans_eq ?_
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  congr 2
  ring

end BGW.StableTrees.LargeJumpAmplitude
