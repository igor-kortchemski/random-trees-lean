/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorbedConvergence
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import all BGW.Probability.TimeChange.LampertiAssemblyAuxRates

/-! Raw forms of private extended-count, stopped-rate, and stopped-integral facts. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

open BGW.Skorokhod

/-- Deterministic-time Markov factorization for a measurable future event. -/
public theorem canonicalChain_shift_inter_of_measurable {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    (i k j : ℕ) {s B : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s)
    (hj : ∀ ω ∈ s, ω k = j) (hB : MeasurableSet B) :
    canonicalChainMeasure P i (s ∩ (fun ω n => ω (k + n)) ⁻¹' B) =
      canonicalChainMeasure P i s * canonicalChainMeasure P j B :=
  canonicalChain_shift_inter i k j hs hj hB

private theorem extended_ofReal_min_eq {N : ℝ → ℝ} (hN : Monotone N)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    (⨆ k : ℕ, ENNReal.ofReal (N (min t (k : ℝ≥0∞)).toReal)) =
      ENNReal.ofReal (N t.toReal) := by
  obtain ⟨k, hk⟩ := exists_nat_ge t.toReal
  have htk : t ≤ (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hk
  apply le_antisymm
  · refine iSup_le fun j => ENNReal.ofReal_le_ofReal (hN (ENNReal.toReal_mono ht ?_))
    exact min_le_left _ _
  · exact le_iSup_of_le k (by rw [min_eq_left htk])

private theorem extended_ofReal_min_monotone {N : ℝ → ℝ} (hN : Monotone N) :
    Monotone (fun t : ℝ≥0∞ => ⨆ k : ℕ,
      ENNReal.ofReal (N (min t (k : ℝ≥0∞)).toReal)) := by
  intro t v htv
  exact iSup_mono fun k => ENNReal.ofReal_le_ofReal (hN (ENNReal.toReal_mono
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (min_le_right _ _))
    (min_le_min_right _ htv)))

private theorem monotone_stopped_rate {a : ℕ → ℝ} (M : ℕ)
    (hmono : Monotone a) (hpos : ∀ n, 1 ≤ n → 0 < a n) :
    Monotone (fun j => if M < j then a j else 0) := by
  intro i j hij
  dsimp only
  split_ifs with hi hj
  · exact hmono hij
  · exact (hj (hi.trans_le hij)).elim
  · exact (hpos j (by omega)).le
  · exact le_rfl

private theorem continuous_monotone_stopped_integral {a : ℕ → ℝ} {M n : ℕ}
    (han : 0 < a n) (ha : ∀ j, M < j → 0 < a j) (L : DLoc) :
    Continuous (fun T : ℝ≥0 => ∫ s in Ioc 0 (T : ℝ),
      (if M < ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ then
        a ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ else 0) / a n) ∧
    Monotone (fun T : ℝ≥0 => ∫ s in Ioc 0 (T : ℝ),
      (if M < ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ then
        a ⌊(n : ℝ) * Real.exp (L.1 s.toNNReal)⌋₊ else 0) / a n) := by
  exact continuous_monotone_integral_floor_exp L n
    (b := fun j => (if M < j then a j else 0) / a n) fun j => by
      split_ifs with h
      · exact div_nonneg (ha _ h).le han.le
      · simp

end BGW.Probability.TimeChange.Lamperti
