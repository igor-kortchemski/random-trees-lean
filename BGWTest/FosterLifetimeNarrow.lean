/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.FosterLifetime
import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Narrow consumer: Foster moments and absorption lifetimes

Deterministic descent `j ↦ j - 1` with scale `a j = j` instantiates the abstract estimate (on
the one-point space) and the canonical-chain estimate at the exponent pairs `(2, 2)`,
`(1, 1 / 2)` and `(1, 1)`, with drift constant one. The canonical moment bounds then feed the
almost-sure finiteness, the real-moment conversion, tightness at scale `n`, finite-start
tightness at `K = 0`, `M = 2`, and the small-start bound at `γ = 1`, `δ = 1 / 2`.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGWTest.FosterLifetimeNarrow

open BGW.Probability BGW.Probability.TimeChange BGW.Analysis.RegularVariation

/-! ### Exponent pairs -/

example : IsFosterExponentPair 2 2 := IsFosterExponentPair.of_one_le (by norm_num)

example : IsFosterExponentPair 1 1 := IsFosterExponentPair.of_one_le le_rfl

example : IsFosterExponentPair 1 (1 / 2) :=
  IsFosterExponentPair.of_lt (by norm_num) (by norm_num) le_rfl

/-- The pair `(1 / 2, 1 / 2)` is rejected: no equality below one, no slack at equality. -/
example : ¬IsFosterExponentPair (1 / 2) (1 / 2) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> norm_num at h

/-! ### The abstract estimate on the one-point space -/

/-- Deterministic descent from `A₀` on the one-point space. -/
private def descent (A₀ k : ℕ) (_ : Unit) : ℝ := ((A₀ - k : ℕ) : ℝ)

/-- The constant filtration of the one-point space. -/
private def unitFiltration : Filtration ℕ PUnit.instMeasurableSpace :=
  Filtration.const ℕ _ le_rfl

private lemma descent_drift {p : ℝ} (hp : p = 1 ∨ p = 2) (A₀ k : ℕ) (hk : k + 1 < A₀) :
    ENNReal.ofReal (((A₀ - (k + 1) : ℕ) : ℝ) ^ p) +
        ENNReal.ofReal 1 * ENNReal.ofReal (((A₀ - k : ℕ) : ℝ) ^ (p - 1)) ≤
      ENNReal.ofReal (((A₀ - k : ℕ) : ℝ) ^ p) := by
  have hx : ((A₀ - k : ℕ) : ℝ) = (A₀ : ℝ) - k := by
    rw [Nat.cast_sub (by omega)]
  have hx1 : ((A₀ - (k + 1) : ℕ) : ℝ) = (A₀ : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : (2 : ℝ) ≤ (A₀ : ℝ) - k := by
    have h : k + 2 ≤ A₀ := hk
    have h' : ((k + 2 : ℕ) : ℝ) ≤ A₀ := by exact_mod_cast h
    push_cast at h'
    linarith
  rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hx, hx1]
  rcases hp with rfl | rfl
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    linarith
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_two]
    nlinarith

/-- The abstract estimate for deterministic descent from `A₀ ≥ 2` to `Iic 1`, entered at time
`A₀ - 1`, with one constant for all starting values. -/
private lemma abstract_descent {p β : ℝ} (hpβ : IsFosterExponentPair p β)
    (hp : p = 1 ∨ p = 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ A₀ : ℕ, 2 ≤ A₀ →
      (∫⁻ ω, ENat.toENNReal ((fun _ : Unit => ((A₀ - 1 : ℕ) : WithTop ℕ)) ω) ^ β ∂
        Measure.dirac ()) ≤ ENNReal.ofReal (C * (A₀ : ℝ) ^ β) := by
  obtain ⟨C, hC, h⟩ :=
    exists_lintegral_stoppedProcess_time_rpow_le_of_modulated_drift hpβ one_pos
  refine ⟨C, hC, fun A₀ hA₀ => ?_⟩
  have hdrift : ∀ (k : ℕ) (s : Set Unit), MeasurableSet[unitFiltration k] s →
      s ⊆ {ω | (k : WithTop ℕ) < (fun _ : Unit => ((A₀ - 1 : ℕ) : WithTop ℕ)) ω} →
        (∫⁻ ω in s, ENNReal.ofReal (descent A₀ (k + 1) ω ^ p) ∂Measure.dirac ()) +
            ENNReal.ofReal 1 * ∫⁻ ω in s, ENNReal.ofReal (descent A₀ k ω ^ (p - 1)) ∂
              Measure.dirac () ≤
          ∫⁻ ω in s, ENNReal.ofReal (descent A₀ k ω ^ p) ∂Measure.dirac () := by
    intro k s _ hs
    rw [← lintegral_const_mul _ (measurable_of_countable _),
      ← lintegral_add_left (measurable_of_countable _)]
    apply setLIntegral_mono' MeasurableSet.of_discrete
    intro ω hω
    have hk' : (k : WithTop ℕ) < ((A₀ - 1 : ℕ) : WithTop ℕ) := hs hω
    have hk : k < A₀ - 1 := by exact_mod_cast hk'
    exact descent_drift hp A₀ k (by omega)
  exact h (μ := Measure.dirac ()) (ℱ := unitFiltration) (X := descent A₀)
    (τ := fun _ => ((A₀ - 1 : ℕ) : WithTop ℕ)) (r := 1) (A := A₀) one_pos
    (fun k => by unfold descent; exact stronglyMeasurable_const)
    (isStoppingTime_const _ _) (fun _ _ => Nat.cast_nonneg _)
    (fun k ω hk => by
      have hk' : k < A₀ - 1 := by exact_mod_cast hk
      have h1 : 1 ≤ A₀ - k := by omega
      change (1 : ℝ) ≤ ((A₀ - k : ℕ) : ℝ)
      exact_mod_cast h1)
    (ae_of_all _ fun ω => by simp [descent]) (fun _ => Integrable.of_finite) hdrift

private lemma descent_moment (A₀ : ℕ) (β : ℝ) :
    (∫⁻ ω, ENat.toENNReal ((fun _ : Unit => ((A₀ - 1 : ℕ) : WithTop ℕ)) ω) ^ β ∂
      Measure.dirac ()) = ((A₀ - 1 : ℕ) : ℝ≥0∞) ^ β := by
  rw [lintegral_dirac]
  rfl

/-- One abstract constant at `(1, 1 / 2)` serves the initial values `3` and `5`; the moment
from `3` is `2 ^ (1 / 2)`, the entrance time being `2`. -/
example : ∃ C : ℝ, 0 < C ∧
    (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * 3 ^ (1 / 2 : ℝ)) ∧
    (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * 5 ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := abstract_descent
    (IsFosterExponentPair.of_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl)
    (Or.inl rfl)
  have h3 := h 3 (by norm_num)
  have h5 := h 5 (by norm_num)
  rw [descent_moment] at h3 h5
  norm_num at h3 h5
  exact ⟨C, hC, h3, h5⟩

/-- At `(1, 1)` the moment from `3` is the entrance time `2`. -/
example : ∃ C : ℝ, 0 < C ∧ (2 : ℝ≥0∞) ≤ ENNReal.ofReal (C * 3) := by
  obtain ⟨C, hC, h⟩ := abstract_descent (IsFosterExponentPair.of_one_le le_rfl) (Or.inl rfl)
  have h3 := h 3 (by norm_num)
  rw [descent_moment] at h3
  exact ⟨C, hC, by simpa using h3⟩

/-- At `(2, 2)` the moment from `3` is `2 ^ 2`. -/
example : ∃ C : ℝ, 0 < C ∧ (2 : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (C * 3 ^ (2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := abstract_descent
    (IsFosterExponentPair.of_one_le (by norm_num : (1 : ℝ) ≤ 2)) (Or.inr rfl)
  have h3 := h 3 (by norm_num)
  rw [descent_moment] at h3
  exact ⟨C, hC, by simpa using h3⟩

/-! ### The canonical estimate for deterministic descent -/

private def desc (j : ℕ) : ℕ := j - 1

private noncomputable def descKernel : Kernel ℕ ℕ :=
  Kernel.deterministic desc (measurable_of_countable _)

private local instance : IsMarkovKernel descKernel := by
  unfold descKernel
  infer_instance

private lemma descLaw (i : ℕ) :
    canonicalChainMeasure descKernel i = Measure.dirac (fun k => desc^[k] i) :=
  canonicalChainMeasure_deterministic (measurable_of_countable desc) i

private lemma desc_iterate (k i : ℕ) : desc^[k] i = i - k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [desc]
    omega

private lemma descTime (n : ℕ) (hn : 2 ≤ n) :
    extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun k => desc^[k] n) = (n - 1 : ℕ) := by
  simp only [extendedAbsorptionTime, desc_iterate]
  have h : hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic 1) 0 (fun k => n - k) =
      ((n - 1 : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · exact hittingAfter_le_of_mem (Nat.zero_le _) (by simp; omega)
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨j, hj, hmem⟩ := hittingAfter_lt_iff.mp hlt
      simp only [mem_Iic] at hmem
      have h2 : j < n - 1 := by exact_mod_cast hj.2
      omega
  rw [h]
  rfl

/-- The identity kernel, whose canonical chain never enters `Iic 0` from a positive start. -/
private noncomputable def idKernel : Kernel ℕ ℕ :=
  Kernel.deterministic id measurable_id

private local instance : IsMarkovKernel idKernel := by
  unfold idKernel
  infer_instance

private lemma idLaw (j : ℕ) :
    canonicalChainMeasure idKernel j = Measure.dirac (fun _ => j) := by
  simpa only [idKernel, Function.iterate_id, id_eq] using
    (canonicalChainMeasure_deterministic (f := id) measurable_id j)

private lemma descKernel_integral (p : ℝ) (j : ℕ) :
    ∫ k, (k : ℝ) ^ p ∂descKernel j = ((j - 1 : ℕ) : ℝ) ^ p := by
  rw [descKernel, Kernel.deterministic_apply, integral_dirac]
  rfl

private lemma descKernel_integrable (p : ℝ) (j : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ) ^ p) (descKernel j) := by
  rw [descKernel, Kernel.deterministic_apply]
  exact integrable_dirac (by simp)

private lemma descKernel_drift {p : ℝ} (hp : p = 1 ∨ p = 2) {j : ℕ} (hj : 1 ≤ j) :
    (∫ k, (k : ℝ) ^ p ∂descKernel j) - (j : ℝ) ^ p ≤ -1 * (j : ℝ) ^ (p - 1) := by
  rw [descKernel_integral, Nat.cast_sub hj, Nat.cast_one]
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  rcases hp with rfl | rfl
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero]
    linarith
  · rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Real.rpow_two]
    nlinarith

/-- At drift power one the drift of deterministic descent at `j = 2` is exactly `-1`. -/
example : (∫ k, (k : ℝ) ^ (1 : ℝ) ∂descKernel 2) - (2 : ℝ) ^ (1 : ℝ) = -1 := by
  rw [descKernel_integral]
  norm_num

/-- The canonical estimate for deterministic descent, with scale `a j = j` and drift
constant one. -/
private lemma desc_moment {p β : ℝ} (hpβ : IsFosterExponentPair p β) (hp : p = 1 ∨ p = 2)
    (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure descKernel i) ≤ ENNReal.ofReal (C * (i : ℝ) ^ β) := by
  obtain ⟨C, hC, h⟩ := exists_absorptionTime_rpow_bound hpβ one_pos
  exact ⟨C, hC, h (P := descKernel) (a := fun j => (j : ℝ)) (M := M)
    (fun j => Nat.cast_nonneg j) (fun j hj => by exact_mod_cast Nat.zero_lt_of_lt hj)
    (fun j _ => descKernel_integrable p j) (fun j hj => descKernel_drift hp (by omega))⟩

/-- Canonical moments and bounds at `i = 3` for the three pairs. -/
example : ∃ C : ℝ, 0 < C ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = 4 ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) ≤ ENNReal.ofReal (C * ((3 : ℕ) : ℝ) ^ (2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := desc_moment
    (IsFosterExponentPair.of_one_le (by norm_num : (1 : ℝ) ≤ 2)) (Or.inr rfl) 1
  have hm : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = 4 := by
    rw [descLaw, lintegral_dirac, descTime 3 (by norm_num)]
    norm_num
  exact ⟨C, hC, hm, h 3⟩

example : ∃ C : ℝ, 0 < C ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 / 2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 / 2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) ≤
        ENNReal.ofReal (C * ((3 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := desc_moment
    (IsFosterExponentPair.of_lt (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl)
    (Or.inl rfl) 1
  have hm : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 / 2 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [descLaw, lintegral_dirac, descTime 3 (by norm_num)]
    norm_num
  exact ⟨C, hC, hm, h 3⟩

example : ∃ C : ℝ, 0 < C ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = 2 ∧
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 : ℝ) ∂
      canonicalChainMeasure descKernel 3) ≤ ENNReal.ofReal (C * ((3 : ℕ) : ℝ) ^ (1 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := desc_moment (IsFosterExponentPair.of_one_le le_rfl) (Or.inl rfl) 1
  have hm : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 : ℝ) ∂
      canonicalChainMeasure descKernel 3) = 2 := by
    rw [descLaw, lintegral_dirac, descTime 3 (by norm_num)]
    norm_num
  exact ⟨C, hC, hm, h 3⟩

private lemma desc_finite (M i : ℕ) :
    (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ (1 : ℝ) ∂
      canonicalChainMeasure descKernel i) ≠ ⊤ := by
  obtain ⟨C, -, h⟩ := desc_moment (IsFosterExponentPair.of_one_le le_rfl) (Or.inl rfl) M
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h i)

/-! ### Extended absorption time -/

example : extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun _ => 1) = 0 :=
  extendedAbsorptionTime_eq_zero_iff.mpr le_rfl

example : extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun _ => 0) = 0 :=
  extendedAbsorptionTime_eq_zero_of_mem (by simp)

example : extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun _ => 3) = ⊤ :=
  extendedAbsorptionTime_eq_top_iff.mpr fun _ => by norm_num

example : ¬extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun k => 3 - k) = ⊤ := by
  rw [extendedAbsorptionTime_eq_top_iff]
  intro h
  have := h 3
  norm_num at this

example : Measurable (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1) :=
  measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) 1

/-- The never-hitting constant path has infinite positive-power moment; no `toReal` is
applied. -/
example : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 / 2 : ℝ) ∂
    canonicalChainMeasure idKernel 3) = ⊤ := by
  rw [idLaw, lintegral_dirac' _ ((measurable_extendedAbsorptionTime _
    (fun k => measurable_pi_apply k) 1).pow_const _),
    extendedAbsorptionTime_eq_top_iff.mpr fun _ => by norm_num]
  exact ENNReal.top_rpow_of_pos (by norm_num)

/-- Almost-sure finiteness recovered on deterministic descent. -/
example (i : ℕ) : ∀ᵐ ω ∂canonicalChainMeasure descKernel i,
    extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ≠ ⊤ :=
  ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top
    (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) 1).aemeasurable
    one_pos (desc_finite 1 i)

/-- The real-moment conversion on deterministic descent. -/
example (i : ℕ) :
    (∫ ω, (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω).toReal ^ (1 : ℝ) ∂
      canonicalChainMeasure descKernel i) =
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω ^ (1 : ℝ) ∂
        canonicalChainMeasure descKernel i).toReal :=
  integral_toReal_extendedAbsorptionTime_rpow
    (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) 1).aemeasurable
    one_pos (desc_finite 1 i)

/-! ### Laws and tightness -/

example : IsProbabilityMeasure (absorptionTimeLaw descKernel 1 3) := inferInstance

example : IsProbabilityMeasure
    (rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 3 3) := inferInstance

example (n : ℕ) : rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n =
    (absorptionTimeLaw descKernel 1 n).map (fun x : ℝ => x / n) :=
  rescaledAbsorptionTimeLaw_eq_map _ _ _ _ _

/-- The direct path-space formula for the rescaled law. -/
example (n : ℕ) : rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n =
    (canonicalChainMeasure descKernel n).map
      (fun ω => (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω).toReal / n) := by
  rw [rescaledAbsorptionTimeLaw_eq_map, absorptionTimeLaw, Measure.map_map (by fun_prop)
    (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) 1).ennreal_toReal]
  rfl

private lemma descRescaledLaw (n : ℕ) (hn : 2 ≤ n) :
    rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n =
      Measure.dirac (((n - 1 : ℕ) : ℝ) / n) := by
  rw [rescaledAbsorptionTimeLaw, absorptionTimeLaw, descLaw,
    Measure.map_dirac' (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k)
      1).ennreal_toReal, Measure.map_dirac' (by fun_prop), descTime n hn]
  rfl

/-- The non-absorbed descending laws converge to `diracProba 1`. -/
example : Tendsto (fun n : ℕ =>
    (rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n).toProbabilityMeasure)
    atTop (𝓝 (diracProba 1)) := by
  have hbase : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
    apply hbase.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  apply (continuous_diracProba.continuousAt.tendsto.comp hlim).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.dirac _ = rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n
  exact (descRescaledLaw n hn).symm

/-- An absorbed start has the law `Measure.dirac 0`. -/
example : absorptionTimeLaw descKernel 1 1 = Measure.dirac 0 := by
  have h : (fun ω => (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω).toReal)
      =ᵐ[canonicalChainMeasure descKernel 1] fun _ => 0 := by
    filter_upwards [ae_apply_zero_canonicalChainMeasure descKernel 1] with ω hω
    rw [extendedAbsorptionTime_eq_zero_of_mem (by simp [hω])]
    rfl
  rw [absorptionTimeLaw, Measure.map_congr h]
  simp

/-- Tightness of the laws at scale `n`, from the moment bound at `(1, 1)`. -/
example : IsTightMeasureSet
    (Set.range fun n => rescaledAbsorptionTimeLaw descKernel (fun n => (n : ℝ)) 1 n n) := by
  obtain ⟨C, hC, h⟩ := desc_moment (IsFosterExponentPair.of_one_le le_rfl) (Or.inl rfl) 1
  exact rescaledAbsorptionTime_tight one_pos hC (fun i _ => h i)
    (fun n hn => by exact_mod_cast Nat.zero_lt_of_lt hn)

/-- Finite-start tightness at `K = 0`, `M = 2`, with its uniform extended tail. -/
private lemma desc_finiteStart :
    IsTightMeasureSet (absorptionTimeLaw descKernel 0 '' {j | 0 < j ∧ j ≤ 2}) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ j, 0 < j → j ≤ 2 →
        (canonicalChainMeasure descKernel j).real
          {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} < ε :=
  finiteStart_absorptionTime_tight fun j _ _ =>
    ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top
      (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) 0).aemeasurable
      one_pos (desc_finite 0 j)

example : ∃ R : ℕ, ∀ j, 0 < j → j ≤ 2 →
    (canonicalChainMeasure descKernel j).real
      {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} < 1 / 2 :=
  desc_finiteStart.2 _ (by norm_num)

/-- The identity kernel violates the drift hypothesis of the canonical estimate at every state,
so the moment bound and the finite-start hypothesis are not available for it. -/
example (j : ℕ) : ¬((∫ k, (k : ℝ) ^ (1 : ℝ) ∂idKernel j) - (j : ℝ) ^ (1 : ℝ) ≤
    -1 * (j : ℝ) ^ ((1 : ℝ) - 1)) := by
  rw [idKernel, Kernel.deterministic_apply, integral_dirac]
  norm_num

/-- A never-hitting path keeps every extended tail at one, so the uniform tail conclusion
fails for it at `ε = 1`. -/
example (R : ℕ) : (canonicalChainMeasure idKernel 3).real
    {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} = 1 := by
  have hmem : (R : ℝ≥0∞) <
      extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 (fun _ : ℕ => 3) := by
    rw [extendedAbsorptionTime_eq_top_iff.mpr fun _ => by norm_num]
    exact ENNReal.natCast_lt_top R
  rw [idLaw, measureReal_def, Measure.dirac_apply_of_mem
    (show (fun _ : ℕ => 3) ∈
      {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} from hmem),
    ENNReal.toReal_one]

example : ¬∃ R : ℕ, ∀ j, 0 < j → j ≤ 2 →
    (canonicalChainMeasure idKernel j).real
      {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} < 1 := by
  rintro ⟨R, hR⟩
  have h := hR 1 (by norm_num) (by norm_num)
  rw [idLaw] at h
  have hmem : (R : ℝ≥0∞) <
      extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 (fun _ : ℕ => 1) := by
    rw [extendedAbsorptionTime_eq_top_iff.mpr fun _ => by norm_num]
    exact ENNReal.natCast_lt_top R
  rw [measureReal_def, Measure.dirac_apply_of_mem
    (show (fun _ : ℕ => 1) ∈
      {ω | (R : ℝ≥0∞) < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 0 ω} from hmem),
    ENNReal.toReal_one] at h
  exact lt_irrefl 1 h

/-! ### The small-start bound in the Potter direction -/

private lemma regularlyVaryingSeq_natCast : RegularlyVaryingSeq 1 (fun n : ℕ => (n : ℝ)) := by
  intro c hc
  rw [Real.rpow_one]
  convert (tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.le).comp
    tendsto_natCast_atTop_atTop using 1
  funext n
  rfl

private lemma monotone_natCast : Monotone (fun n : ℕ => (n : ℝ)) := by
  intro m n h
  show (m : ℝ) ≤ n
  exact_mod_cast h

/-- The small-start bound at `γ = 1`, `δ = 1 / 2`, `β = 2`, evaluated at
`(n, i, η, t) = (12, 3, 1 / 4, 1 / 4)`. -/
example : ∃ C : ℝ, 0 < C ∧
    (canonicalChainMeasure descKernel 3).real
      {ω | ENNReal.ofReal ((1 / 4 : ℝ) * ((12 : ℕ) : ℝ) / 2) <
        extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} ≤
      C * (1 / 4 : ℝ) ^ (-(2 : ℝ)) * (1 / 4 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 2)) := by
  obtain ⟨C₂, hC₂, hmom⟩ := desc_moment
    (IsFosterExponentPair.of_one_le (by norm_num : (1 : ℝ) ≤ 2)) (Or.inr rfl) 1
  obtain ⟨C, hC, h⟩ := smallStart_absorptionTime_tail_bound (P := descKernel)
    (a := fun n => (n : ℝ)) (β := 2) (γ := 1) (δ := 1 / 2) (M := 1) (by norm_num) hC₂
    (fun i _ => hmom i) regularlyVaryingSeq_natCast monotone_natCast
    (fun n hn => by exact_mod_cast hn) (by norm_num) (by norm_num)
  exact ⟨C, hC, h (1 / 4) (1 / 4) 12 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩

example : (canonicalChainMeasure descKernel 3).real
    {ω | ENNReal.ofReal ((1 / 4 : ℝ) * ((12 : ℕ) : ℝ) / 2) <
      extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} = 1 := by
  have hmem : ENNReal.ofReal ((1 / 4 : ℝ) * ((12 : ℕ) : ℝ) / 2) <
      extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 (fun k => desc^[k] 3) := by
    rw [descTime 3 (by norm_num)]
    norm_num
  rw [descLaw, measureReal_def, Measure.dirac_apply_of_mem
    (show (fun k => desc^[k] 3) ∈
      {ω | ENNReal.ofReal ((1 / 4 : ℝ) * ((12 : ℕ) : ℝ) / 2) <
        extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) 1 ω} from hmem),
    ENNReal.toReal_one]

/-- At `β = 2`, `γ = 1`, `δ = 1 / 2` the small-`η` factor is exactly `η`. -/
example (η : ℝ) : η ^ ((2 : ℝ) * (1 - 1 / 2)) = η := by norm_num

/-- The lifetime exponent on the fixture is `γ * (γ - δ)` at `β = γ`. -/
example : (1 / 4 : ℝ) ^ ((2 : ℝ) * (1 - 1 / 2)) ≠ (1 / 4 : ℝ) ^ ((1 : ℝ) + 1) := by
  norm_num [Real.rpow_two]

end BGWTest.FosterLifetimeNarrow
