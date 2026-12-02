/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.AdaptiveSampling

/-! ## Narrow deterministic consumer test -/

namespace BGWTest.AdaptiveSamplingNarrow

open BGW.Probability MeasureTheory ProbabilityTheory

/-- The deterministic rule reading the natural-number indices in their usual order. (F; narrow) -/
private def identityChoice {α : Type*} (n : ℕ) (_ : Fin n → α) : ℕ :=
  n

/-- Read `0`, then read `2` after `true` and `1` after `false`, then read the other of `1`
and `2`; all later indices are read in their usual order. This rule uses the first value and
is non-repeating. (F; narrow) -/
private def dependentChoice : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | 1, h => if h ⟨0, by omega⟩ then 2 else 1
  | 2, h => if h ⟨0, by omega⟩ then 1 else 2
  | n + 3, _ => n + 3

/-- The identity rule is measurable and fresh for every field on the natural numbers.
(F; narrow) -/
private theorem identityChoice_spec {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → α) :
    MeasurableChoice (@identityChoice α) ∧ FreshChoice (@identityChoice α) X P := by
  refine ⟨fun n => measurable_const, ae_of_all _ fun ω n k => ?_⟩
  simp only [sampledIndex, identityChoice]
  omega

/-- The genuinely history-dependent rule is measurable and fresh on every Boolean sequence.
(F; narrow) -/
private theorem dependentChoice_spec (P : Measure (ℕ → Bool)) :
    MeasurableChoice dependentChoice ∧
      FreshChoice dependentChoice (fun i (ω : ℕ → Bool) => ω i) P := by
  constructor
  · intro n
    exact measurable_of_finite _
  · refine Filter.Eventually.of_forall fun ω n k => ?_
    rcases n with _ | _ | _ | n
    · exact Fin.elim0 k
    · fin_cases k
      by_cases h : ω 0 <;>
        simp [sampledIndex, samplingHistory, dependentChoice, Fin.snoc_zero, h]
    · by_cases h : ω 0 <;> fin_cases k <;>
        simp [sampledIndex, samplingHistory, dependentChoice, Fin.snoc_zero, h]
    · rcases k with ⟨k, hk⟩
      rcases k with _ | _ | _ | k
      · simp [sampledIndex, dependentChoice]
      · by_cases h : ω 0 <;>
          simp [sampledIndex, samplingHistory, dependentChoice, Fin.snoc_zero, h]
      · by_cases h : ω 0 <;>
          simp [sampledIndex, samplingHistory, dependentChoice, Fin.snoc_zero, h]
      · simp only [sampledIndex, dependentChoice]
        omega

/-- Exact sampled-index values detect both the first-read dependence and the non-repeating
third choice. (F; narrow) -/
private theorem dependentChoice_first_indices (ω : ℕ → Bool) :
    sampledIndex dependentChoice (fun i (ω : ℕ → Bool) => ω i) 0 ω = 0 ∧
      sampledIndex dependentChoice (fun i (ω : ℕ → Bool) => ω i) 1 ω =
        (if ω 0 then 2 else 1) ∧
      sampledIndex dependentChoice (fun i (ω : ℕ → Bool) => ω i) 2 ω =
        (if ω 0 then 1 else 2) := by
  by_cases h : ω 0 <;> simp [sampledIndex, samplingHistory,
    dependentChoice, Fin.snoc_zero, h]

/-- The identity rule reads exactly the coordinate with the same number. (F; narrow) -/
private theorem identityChoice_sampledValue {α : Type*} (n : ℕ) (ω : ℕ → α) :
    sampledValue (@identityChoice α) (fun i (ω : ℕ → α) => ω i) n ω = ω n := by
  rfl

/-- Test through the sole export: canonical identity sampling has the original product
law. The separate pointwise check detects a fixed off-by-one shift. (F; narrow) -/
private theorem identityChoice_law {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    HasLaw
      (fun ω n => sampledValue (@identityChoice α)
        (fun i (ω : ℕ → α) => ω i) n ω)
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  refine adaptiveSampling (X := fun i (ω : ℕ → α) => ω i)
    (P := Measure.infinitePi (fun _ : ℕ => μ)) (μ := μ)
    (choose := @identityChoice α) (fun i => measurable_pi_apply i) ?_
    (fun i => Measure.infinitePi_map_eval _ i)
    (identityChoice_spec (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i (ω : ℕ → α) => ω i)).1
    (identityChoice_spec (Measure.infinitePi (fun _ : ℕ => μ))
      (fun i (ω : ℕ → α) => ω i)).2
  exact iIndepFun_infinitePi (P := fun _ : ℕ => μ)
    (Ω := fun _ : ℕ => α) (𝓧 := fun _ : ℕ => α)
    (X := fun (_ : ℕ) (x : α) => x) (fun _ => measurable_id)

/-- Test through the sole export: a rule using its first Boolean read still has the
original product law. (F; narrow) -/
private theorem dependentChoice_law (μ : Measure Bool) [IsProbabilityMeasure μ] :
    HasLaw
      (fun ω n => sampledValue dependentChoice
        (fun i (ω : ℕ → Bool) => ω i) n ω)
      (Measure.infinitePi (fun _ : ℕ => μ))
      (Measure.infinitePi (fun _ : ℕ => μ)) := by
  refine adaptiveSampling (X := fun i (ω : ℕ → Bool) => ω i)
    (P := Measure.infinitePi (fun _ : ℕ => μ)) (μ := μ)
    (choose := dependentChoice) (fun i => measurable_pi_apply i) ?_
    (fun i => Measure.infinitePi_map_eval _ i)
    (dependentChoice_spec (Measure.infinitePi (fun _ : ℕ => μ))).1
    (dependentChoice_spec (Measure.infinitePi (fun _ : ℕ => μ))).2
  exact iIndepFun_infinitePi (P := fun _ : ℕ => μ)
    (Ω := fun _ : ℕ => Bool) (𝓧 := fun _ : ℕ => Bool)
    (X := fun (_ : ℕ) (x : Bool) => x) (fun _ => measurable_id)

end BGWTest.AdaptiveSamplingNarrow
