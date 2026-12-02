/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ForestLaw.Factorization
import BGW.StableTrees.LeafConditioning.ForestLaw.Transport
import BGW.StableTrees.LeafConditioning.MarkedForest.Proof

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/ForestLaw.lean`.
Only the theorem `pi_bienaymeLaw_forestEvent_eq_mul_pi_eta` was extracted from this umbrella file.

# The forest law and Proposition 1.6

Source: arXiv:1110.2163v4, Section 1.3 (lines 503–562 of the LaTeX source): the law of `j`
  independent
Galton–Watson trees, `eq:LambdaUtile` and Proposition 1.6 (`prop:K`).
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.ForestLaw.SizeLeaves

open MeasureTheory ProbabilityTheory BGW
open scoped ENNReal

/-- Proposition 1.6 (`prop:K`): `P_{μ,j}(ζ = p, λ = n) = (j/p) P[S_p = n] P[W'_{p-n} = n-j]`. -/
theorem pi_bienaymeLaw_forestEvent_eq_mul_pi_eta (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ
    {0} ≠ 1)
    {j p n : ℕ} (hj : 1 ≤ j) (hp : 1 ≤ p) (hn : n ≤ p) :
    Measure.pi (fun _ : Fin j => LocallyFinite.bienaymeLaw μ) (forestEvent j p n) =
      ((j : ℝ≥0∞) / p) * ((p.choose n : ℝ≥0∞) * μ {0} ^ n * (1 - μ {0}) ^ (p - n)) *
        Measure.pi (fun _ : Fin (p - n) => eta μ) {ω | ∑ i, ω i + j = n} := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpT : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hbridge : ∑' ω : Fin p → ℕ,
      (leafMarkedForestBridges j p n).indicator (fun ω => ∏ i, (fun d => μ {d}) (ω i)) ω =
        Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n) :=
    (BGW.pi_eq_tsum_indicator μ (leafMarkedForestBridges j p n)).symm
  have hkey :=
    MarkedForest.Proof.natCast_mul_forestLeafWeight_eq_natCast_mul_tsum_leafMarkedForestBridges (fun
    d => μ {d}) hj p n
  rw [hbridge] at hkey
  rw [Transport.pi_bienaymeLaw_forestEvent μ j p n]
  calc forestLeafWeight (fun d => μ {d}) j p n
      = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * forestLeafWeight (fun d => μ {d}) j p n) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hpT, one_mul]
    _ = (p : ℝ≥0∞)⁻¹ * ((j : ℝ≥0∞) *
          Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n)) := by rw [hkey]
    _ = ((j : ℝ≥0∞) / p) *
          Measure.pi (fun _ : Fin p => μ) (leafMarkedForestBridges j p n) := by
        rw [div_eq_mul_inv]; ring
    _ = _ := by rw [Factorization.pi_leafMarkedBridges μ h0 hj hn]; ring

end BGW.StableTrees.LeafConditioning.ForestLaw.SizeLeaves
