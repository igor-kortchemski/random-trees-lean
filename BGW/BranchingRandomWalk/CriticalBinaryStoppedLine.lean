/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale

import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxBarrier

/-!
# The stopped derivative martingale on the first strict descending line

For the critical binary shared-shift branching random walk started at zero, the first strict
descending line below `-t` has a stopped derivative sum in the original positions and at the
actual critical tilt. Translation identifies its `ℝ≥0∞`-valued count with first-negative
progeny. Almost surely, every real line is finite by the binary-progeny argument. As the real
parameter `t` tends to infinity, the stopped derivative sum converges to the generation
derivative-martingale limit on the same field. The convergence specializes [BigginsKyprianou2004],
Theorem 5.3, as applied by [AidekonHuZindy2013].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The first strict descending line `𝓛[-t]` of [AidekonHuZindy2013] on the unkilled field
started at zero. The source domain is `t ≥ 0`; the library extends it to all real `t`, with root
singleton `{[]}` for `t < 0`.
For a nonroot endpoint, the root and every strict ancestor stay at or above `-t`, while the
endpoint is strictly below `-t`. Presence excludes totalized positions at absent addresses. -/
def criticalStoppedLine (t : ℝ) (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧
    (∀ k < u.length, -t ≤ position 0 ω (u.take k)) ∧ position 0 ω u < -t}

/-- The `ℝ≥0∞`-valued number of vertices in `criticalStoppedLine t`. It is zero on an empty
line
and one on the root singleton for `t < 0`. An infinite line has count `⊤`; no finiteness or
survival assumption is built into the definition. -/
def criticalStoppedLineCount (t : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, (criticalStoppedLine t ω).indicator (fun _ => (1 : ℝ≥0∞)) u

/-- The derivative martingale stopped on `criticalStoppedLine t`, in original positions and at
the actual critical tilt. This is the stopped sum of [AidekonHuZindy2013]. It is zero on an empty
line and on the root singleton for `t < 0`. The real `tsum` uses Mathlib's zero value for a
nonsummable family. -/
def criticalStoppedDerivativeMartingale (t : ℝ) (ω : ReproductionField) : ℝ :=
  -(∑' u : Address, (criticalStoppedLine t ω).indicator (fun u =>
    position 0 ω u * Real.exp (criticalBinaryTilt * position 0 ω u)) u)

private theorem position_start_eq_add_position_zero (t : ℝ) (ω : ReproductionField)
    (u : Address) : position t ω u = t + position 0 ω u := by
  rw [position_eq_add_sum_increments, position_eq_add_sum_increments]
  ring

/-- Translation identifies the first strict descending-line count with the existing
first-negative progeny from start `t` on the same field. In particular, this is a pointwise
identity, not merely an equality in law. -/
theorem criticalStoppedLineCount_eq_firstNegativeProgeny (t : ℝ)
    (ω : ReproductionField) :
    criticalStoppedLineCount t ω = firstNegativeProgeny t ω := by
  classical
  unfold criticalStoppedLineCount firstNegativeProgeny
  rw [← ENNReal.tsum_fiberwise
    (fun u : Address => (criticalStoppedLine t ω).indicator (fun _ => (1 : ℝ≥0∞)) u)
    (fun u => u.length)]
  apply tsum_congr
  intro n
  rw [tsum_subtype, Set.indicator_indicator, ← tsum_subtype, ENNReal.tsum_set_one]
  have hset : (fun u : Address => u.length) ⁻¹' {n} ∩ criticalStoppedLine t ω =
      ↑((generation (tree ω) n).filter fun u =>
        (∀ k < u.length, 0 ≤ position t ω (u.take k)) ∧ position t ω u < 0) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, criticalStoppedLine,
      Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, mem_generation]
    constructor
    · rintro ⟨hlen, hpresent, hancestors, hendpoint⟩
      refine ⟨⟨hpresent, hlen⟩, ?_, ?_⟩
      · intro k hk
        have h := hancestors k hk
        rw [position_start_eq_add_position_zero] at h ⊢
        linarith
      · rw [position_start_eq_add_position_zero]
        linarith
    · rintro ⟨⟨hpresent, hlen⟩, hancestors, hendpoint⟩
      refine ⟨hlen, hpresent, ?_, ?_⟩
      · intro k hk
        have h := hancestors k hk
        rw [position_start_eq_add_position_zero] at h ⊢
        linarith
      · rw [position_start_eq_add_position_zero] at hendpoint
        linarith
  rw [hset, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

private theorem ae_criticalBinaryField :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

private theorem totalSurvivingProgeny_mono {x y : ℝ} (hxy : x ≤ y)
    (ω : ReproductionField) : totalSurvivingProgeny x ω ≤ totalSurvivingProgeny y ω := by
  unfold totalSurvivingProgeny
  apply ENNReal.tsum_le_tsum
  intro n
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro u hu
  rw [mem_survivingGeneration] at hu ⊢
  refine ⟨hu.1, fun k => ?_⟩
  have hk := hu.2 k
  rw [position_start_eq_add_position_zero, position_start_eq_add_position_zero] at hk ⊢
  linarith

/-- Almost surely, every real first strict descending line is finite simultaneously, by the
binary-progeny argument. -/
theorem ae_criticalStoppedLine_finite :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ t : ℝ, (criticalStoppedLine t ω).Finite := by
  have hfinite : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      ∀ n : ℕ, totalSurvivingProgeny n ω ≠ ⊤ :=
    ae_all_iff.mpr fun n => ae_totalSurvivingProgeny_ne_top n
  filter_upwards [ae_criticalBinaryField, hfinite] with ω hbin hfinite
  intro t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsurviving : totalSurvivingProgeny t ω ≠ ⊤ :=
    ne_top_of_le_ne_top (hfinite n) (totalSurvivingProgeny_mono hn ω)
  have hcount : criticalStoppedLineCount t ω ≠ ⊤ := by
    rw [criticalStoppedLineCount_eq_firstNegativeProgeny,
      firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hbin hsurviving]
    exact ENNReal.add_ne_top.mpr ⟨hsurviving, ENNReal.one_ne_top⟩
  change (∑' u : Address,
    (criticalStoppedLine t ω).indicator (fun _ => (1 : ℝ≥0∞)) u) ≠ ⊤ at hcount
  apply (ENNReal.finite_const_le_of_tsum_ne_top hcount one_ne_zero).subset
  intro u hu
  simp [Set.indicator_of_mem hu]

/-- [BigginsKyprianou2004], Theorem 5.3, as applied by [AidekonHuZindy2013], specialized to
the critical shared-shift binary law. For real `t → ∞`, the stopped derivative
sum converges almost surely to the generation derivative-martingale limit on that same field. -/
theorem ae_tendsto_criticalStoppedDerivativeMartingale :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      Tendsto (fun t : ℝ => criticalStoppedDerivativeMartingale t ω) atTop
        (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  refine CriticalBinaryStoppedLine.stoppedDerivative_of_optional_projection ?_ ae_criticalStoppedLine_finite
  intro a Y ha hY hgen q
  exact CriticalBinaryStoppedLine.stoppedBarrier_project a Y ha hY hgen q
    ((ae_criticalStoppedLine_finite).mono fun ω h => h q)

end BGW.BranchingRandomWalk
