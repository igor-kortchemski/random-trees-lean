/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
import BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAuxShared

/-!
# Law facts and upper-truncated sums for the critical `d`-ary derivative martingale

Every critical `d`-ary litter has exactly `d` children, the critical tilt has unit exponential
intensity, and the tilted step law is the symmetric Laplace law of rate `1 - ρ`. The renewal
weight `1 + (1 - ρ) x` kills the derivative sums on crossing an upper barrier; on paths that
stay below the barrier the killed sums recover the derivative sums.

These are helpers for the critical `d`-ary derivative martingale, in a dedicated namespace and
documented because the later proof modules use them. The private import of
`CriticalDaryProgenyEstimatesAuxShared` supplies exactly `one_lt_toReal_natCast`, `criticalDaryLaw`
(definitionally `sharedShiftCriticalDaryLaw`), `criticalDaryLaw_count` and
`criticalDaryLaw_intensity`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux

open BGW.LocallyFinite BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Critical parameters and the reproduction law -/

/-- The critical `d`-ary tilt is positive. -/
theorem tilt_pos {d : ℕ} (hd : 2 ≤ d) : 0 < sharedShiftCriticalTilt d :=
  sharedShiftCriticalTilt_pos (one_lt_toReal_natCast hd)

/-- The Laplace rate `1 - ρ` of the critical `d`-ary step law is positive. -/
theorem laplaceRate_pos {d : ℕ} (hd : 2 ≤ d) : 0 < 1 - sharedShiftCriticalTilt d :=
  sub_pos.mpr (sharedShiftCriticalTilt_lt_one (one_lt_toReal_natCast hd))

/-- The critical `d`-ary law has unit exponential intensity at the critical tilt. -/
theorem unitIntensity {d : ℕ} (hd : 2 ≤ d) :
    exponentialIntensity (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) = 1 :=
  criticalDaryLaw_intensity d hd

/-- The critical `d`-ary tilted step law is a probability measure. -/
theorem stepLaw_probability {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure
      (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)) :=
  criticalDaryStepLaw_probability d hd

/-- The critical `d`-ary tilted step law has the Laplace density of rate `1 - ρ`. -/
theorem stepLaw_eq {d : ℕ} (hd : 2 ≤ d) :
    tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) =
      volume.withDensity (fun z : ℝ => ENNReal.ofReal
        ((1 - sharedShiftCriticalTilt d) / 2 *
          Real.exp (-(1 - sharedShiftCriticalTilt d) * |z|))) :=
  criticalDaryStepLaw_eq_laplaceLaw d hd

/-- Every critical `d`-ary litter has exactly `d` children almost surely. -/
theorem ae_litter {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ r ∂sharedShiftCriticalDaryLaw d hd, r.1 = d := by
  have hm : Measurable (fun r : Reproduction => r.1) := measurable_fst
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs]
  change ∀ᵐ k ∂(criticalDaryLaw d hd).map Prod.fst, k = d
  rw [criticalDaryLaw_count d hd, ae_dirac_iff hs]

/-- Every vertex of a critical `d`-ary field has exactly `d` children almost surely. -/
theorem ae_count {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ u, (ω u).1 = d :=
  ae_forall_count_eq _ d (criticalDaryLaw_count d hd)

/-- A root with `d` children splits a generation sum over its `d` child subtrees. -/
theorem sum_succ {d : ℕ} {ω : ReproductionField} (hb : (ω []).1 = d) (n : ℕ)
    (F : Address → ℝ) :
    (∑ u ∈ generation (tree ω) (n + 1), F u) =
      ∑ i : Fin d, ∑ u ∈ generation (tree (subfield ω (i.val + 1))) n,
        F ((i.val + 1) :: u) := by
  classical
  rw [generation, degree_tree, hb, Finset.sum_biUnion]
  · rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
      child_tree_eq ω ⟨by omega, by rw [hb]; omega⟩]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hi hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hj
    exact hij (Nat.succ.inj (List.cons.inj hw).1).symm

/-! ## The renewal weight and the upper-truncated sums -/

/-- The renewal weight `1 + (1 - ρ) x` of the critical `d`-ary walk killed below zero. -/
def barrierRenewal (d : ℕ) (x : ℝ) : ℝ := 1 + (1 - sharedShiftCriticalTilt d) * x

/-- The renewal weight is positive at nonnegative arguments. -/
theorem barrierRenewal_pos {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < barrierRenewal d x := by
  unfold barrierRenewal
  have h := mul_nonneg (laplaceRate_pos hd).le hx
  linarith

/-- Renewal-weighted generation sums, killed once a path reaches the upper barrier `a`. -/
def upperTruncated (d : ℕ) (a : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n,
    if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      barrierRenewal d (a - position 0 ω u) *
        Real.exp (sharedShiftCriticalTilt d * position 0 ω u)
    else 0

/-- The killed sums are nonnegative. -/
theorem upperTruncated_nonneg {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (n : ℕ) (ω : ReproductionField) :
    0 ≤ upperTruncated d a n ω := by
  apply Finset.sum_nonneg
  intro u _
  split
  · rename_i h
    have hgap : 0 < a - position 0 ω u := by
      simpa using sub_pos.mpr (h u.length le_rfl)
    exact mul_nonneg (barrierRenewal_pos hd hgap.le).le (Real.exp_pos _).le
  · rfl

/-- Prefixes of present addresses are present. -/
theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
      cases u with
      | nil => simp
      | cons j u =>
          change Present T (j :: u.take k)
          rw [present_cons] at hu ⊢
          exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

private theorem upperWeight_sum (d : ℕ) (a : ℝ) (n : ℕ) (ω : ReproductionField) :
    (∑ u ∈ generation (tree ω) n, barrierRenewal d (a - position 0 ω u) *
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) =
    barrierRenewal d a *
      (∑ u ∈ generation (tree ω) n, Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) +
      (1 - sharedShiftCriticalTilt d) * (-(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))) := by
  rw [mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  unfold barrierRenewal
  ring

private theorem upperTruncated_eq_on_cap (d : ℕ) (a : ℝ) (n : ℕ) (ω : ReproductionField)
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a) :
    upperTruncated d a n ω = barrierRenewal d a *
      (∑ u ∈ generation (tree ω) n, Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) +
      (1 - sharedShiftCriticalTilt d) * (-(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))) := by
  rw [← upperWeight_sum]
  unfold upperTruncated
  apply Finset.sum_congr rfl
  intro u hu
  have hp := ((mem_generation (tree ω) n u).mp hu).1
  exact ite_eq_left (fun k _ => hcap _ (present_take hp k))

/-- If generation `n` stays weakly below `a`, the killed sum is dominated by the affine
combination of the additive and derivative sums. -/
theorem upperTruncated_le_of_endpoints {d : ℕ} (hd : 2 ≤ d) (a : ℝ) (n : ℕ)
    (ω : ReproductionField) (hcap : ∀ u ∈ generation (tree ω) n, position 0 ω u ≤ a) :
    upperTruncated d a n ω ≤ barrierRenewal d a *
      (∑ u ∈ generation (tree ω) n, Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) +
      (1 - sharedShiftCriticalTilt d) * (-(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))) := by
  rw [← upperWeight_sum]
  unfold upperTruncated
  apply Finset.sum_le_sum
  intro u hu
  split
  · exact le_rfl
  · exact mul_nonneg (barrierRenewal_pos hd (sub_nonneg.mpr (hcap u hu))).le
      (Real.exp_pos _).le

/-- Vanishing additive sums force generation endpoints eventually below zero. -/
theorem eventually_endpoints_nonpos {d : ℕ} (hd : 2 ≤ d) {ω : ReproductionField}
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ u ∈ generation (tree ω) n, position 0 ω u ≤ 0 := by
  filter_upwards [hW.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn u hu
  have hterm := Finset.single_le_sum
    (f := fun v => Real.exp (sharedShiftCriticalTilt d * position 0 ω v))
    (fun v _ => (Real.exp_pos _).le) hu
  have he := Real.exp_lt_exp.mp ((hterm.trans_lt hn).trans_eq Real.exp_zero.symm)
  exact nonpos_of_mul_nonpos_right he.le (tilt_pos hd)

/-- Below a barrier never reached, convergent killed sums and vanishing additive sums give
convergent derivative sums. -/
theorem tendsto_of_truncated {d : ℕ} (hd : 2 ≤ d) {a l : ℝ} {ω : ReproductionField}
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) atTop (𝓝 0))
    (hH : Tendsto (fun n => upperTruncated d a n ω) atTop (𝓝 l)) :
    Tendsto (fun n => -(∑ u ∈ generation (tree ω) n,
      position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))) atTop
      (𝓝 (l / (1 - sharedShiftCriticalTilt d))) := by
  have hc := laplaceRate_pos hd
  have heq (n : ℕ) : (upperTruncated d a n ω - barrierRenewal d a *
      (∑ u ∈ generation (tree ω) n, Real.exp (sharedShiftCriticalTilt d * position 0 ω u))) /
        (1 - sharedShiftCriticalTilt d) =
      -(∑ u ∈ generation (tree ω) n,
        position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) := by
    rw [upperTruncated_eq_on_cap d a n ω hcap, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hc.ne']
  have ht := (hH.sub (tendsto_const_nhds.mul hW : Tendsto
    (fun n => barrierRenewal d a * ∑ u ∈ generation (tree ω) n,
      Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) atTop
      (𝓝 (barrierRenewal d a * 0)))).div_const (1 - sharedShiftCriticalTilt d)
  simpa only [heq, mul_zero, sub_zero] using ht

end BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux
