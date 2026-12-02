/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import BGW.StableTrees.CriticalSupport

/-!
# Admissible leaf-count sequences

`exists_tendsto_leafAdmissible`: for a critical offspring law `μ` with `μ 1 ≠ 1` there are leaf counts
`q k → ∞` at which a Galton–Watson tree has exactly `q k` leaves with positive probability. No
attraction or aperiodicity hypothesis is needed: if `μ j ≠ 0` with `j ≥ 2`, every count `1 + (j - 1) k`
is attained. This shows that the admissibility hypothesis of the leaf-conditioned limit theorems is
never vacuous; it does not by itself produce an offspring law in a stable domain.
-/

@[expose] public section

open Filter

namespace BGW.StableTrees.LeafConditioning.LeafMass.Admissible

/-- Admissible leaf-count sequences exist: for a critical offspring law `μ` with `μ 1 ≠ 1` there are
leaf counts `q k → ∞` with `LeafAdmissible μ (q k)` for every `k`, for instance `q k = 1 + (j - 1) k`
for any `j ≥ 2` with `μ j ≠ 0`. -/
theorem exists_tendsto_leafAdmissible {μ : PMF ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ k, LeafAdmissible μ (q k) := by
  obtain ⟨j, hj, hμj⟩ := hc.exists_two_le_ne_zero hne
  refine ⟨fun k => 1 + (j - 1) * k, ?_, fun k => ?_⟩
  · refine tendsto_atTop_mono (fun k => ?_) tendsto_id
    have : 1 ≤ j - 1 := by omega
    simp only [id]
    nlinarith [Nat.mul_le_mul_right k this]
  · have hmem : (j - 1) * k ∈ leafMonoid μ := by
      have h1 : j - 1 ∈ leafMonoid μ :=
        AddSubmonoid.subset_closure (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hμj)
      simpa [smul_eq_mul, Nat.mul_comm] using AddSubmonoid.nsmul_mem _ h1 k
    have hpos := (LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid hc hne _).2 hmem
    beta_reduce
    unfold LeafAdmissible
    rw [show 1 + (j - 1) * k = (j - 1) * k + 1 by omega]
    intro h
    unfold leafProb at hpos
    rw [MeasureTheory.Measure.real, h] at hpos
    simp at hpos

end BGW.StableTrees.LeafConditioning.LeafMass.Admissible
