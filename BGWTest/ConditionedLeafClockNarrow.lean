/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ConditionedLeafClock
import BGW.Laminations.StableExcursion
import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic

/-!
# Narrow checks for conditioned leaf clocks
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning
open scoped ENNReal NNReal Topology

namespace BGW.Laminations

noncomputable section
private local instance : MeasurableSpace PlaneTree := ⊤



/-! ### Degenerate words and exact prefix conventions -/

/-- Empty and leaf-free words have error one, so the totalized definition has no zero-supremum
fallback in these cases. -/
private theorem acceptance_leafClockError_degenerate :
    leafClockError [] = 1 ∧ leafClockError [0, 1] = 1 := by
  constructor <;> apply le_antisymm (leafClockError_le_one _)
  · simpa [excursionLeafTime, excursionLeafCount] using
      (abs_excursionLeafTime_sub_le_leafClockError ([] : List ℤ) 1)
  · simpa [excursionLeafTime, excursionLeafCount] using
      (abs_excursionLeafTime_sub_le_leafClockError [0, 1] 1)

private def acceptanceHalf : unitInterval := ⟨1 / 2, by norm_num⟩

/-- On `[1,-1,-1]`, the `UniformLeafClock` clock is zero at time `1/2` and is `2/3` at time one.
The inclusive `Lambda` numerator is one at `3/2` and two at tree size three. The final conjunct is
the numerical denominator bound at `(M, L, q) = (0, 1, 2)`. -/
private theorem acceptance_twoLeaf_clock_times :
    (excursionLeafTime [1, -1, -1]
      ⌊(([1, -1, -1] : List ℤ).length : ℝ) * (acceptanceHalf : ℝ)⌋₊ : ℝ) = 0 ∧
    (excursionLeafTime [1, -1, -1]
      ⌊(([1, -1, -1] : List ℤ).length : ℝ) *
        ((1 : unitInterval) : ℝ)⌋₊ : ℝ) = 2 / 3 ∧
    Lambda (PlaneTree.node [PlaneTree.node [], PlaneTree.node []]) (3 / 2) = 1 ∧
    Lambda (PlaneTree.node [PlaneTree.node [], PlaneTree.node []]) 3 = 2 ∧
    (PlaneTree.node [PlaneTree.node [], PlaneTree.node []]).increments = [1, -1, -1] ∧
    |(0 : ℝ) / (2 + 1) - (1 : ℝ) / 2| ≤ 2 / (2 + 1) := by
  norm_num [acceptanceHalf, excursionLeafTime, excursionLeafCount, Lambda,
    childCountAt, PlaneTree.increments, PlaneTree.degreeCount, PlaneTree.degrees_node]
  ; decide

/-! ### The periodic fair binary law at `θ = 2` -/

/-- The fair offspring law supported on zero and two. -/
private def acceptanceBinaryLaw : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b (1 / 2 : ℝ≥0∞) (1 / 2 : ℝ≥0∞))
    (by simpa [two_mul, one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)))).map
    (fun b => cond b 2 0)

/-- Fair binary criticality, proved by the finite-support expectation computation. -/
private theorem acceptanceBinary_critical : IsCritical acceptanceBinaryLaw := by
  have hmass (j : ℕ) : acceptanceBinaryLaw j =
      if j = 0 then 1 / 2 else if j = 2 then 1 / 2 else 0 := by
    cases j with
    | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
    | succ j =>
      cases j with
      | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
      | succ j =>
        cases j with
        | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
        | succ j => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
  change ∑' k : ℕ, (k : ℝ≥0∞) * acceptanceBinaryLaw k = 1
  rw [tsum_eq_sum (s := ({0, 2} : Finset ℕ))]
  · norm_num [hmass]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    have hk0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have hk2 : k ≠ 2 := by simpa using fun h => hk (by simp [h])
    simp [hmass, hk0, hk2]

/-- The fair binary law is nondegenerate as an offspring law. -/
private theorem acceptanceBinary_nondegenerate : acceptanceBinaryLaw 1 ≠ 1 := by
  simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]

/-- The offspring variance is one, whereas the normalized Gaussian limit has variance two. The
attraction premise follows from the finite-variance stable-domain recipe after checking
`MemLp (fun j => (j : ℝ)) 2`. -/
private theorem acceptanceBinary_realAttraction :
    IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryLaw) 2
      (norming (stepLaw acceptanceBinaryLaw) 2) := by
  have hmem : MemLp (fun j : ℕ => (j : ℝ)) 2 acceptanceBinaryLaw.toMeasure := by
    apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
    filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := acceptanceBinaryLaw)] with k hk
    have hmass : acceptanceBinaryLaw k =
        if k = 0 then 1 / 2 else if k = 2 then 1 / 2 else 0 := by
      cases k with
      | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
      | succ k =>
        cases k with
        | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
        | succ k =>
          cases k with
          | zero => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
          | succ k => simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
    have hk2 : k ≤ 2 := by
      by_contra h
      apply hk
      simp [hmass, show k ≠ 0 by omega, show k ≠ 2 by omega]
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk2
  exact (Attraction.stableDomain_norming_finiteVariance acceptanceBinary_critical
    acceptanceBinary_nondegenerate hmem).isRealStableAttracted

/-- A full binary tree with `k` internal vertices has `k + 1` leaves and positive weight. Every
positive leaf count is admissible; periodicity concerns the walk lattice and the odd tree sizes.
The offspring law has span two, and every tree has odd total progeny. -/
private theorem acceptanceBinary_leafAdmissible (k : ℕ) :
    LeafAdmissible acceptanceBinaryLaw (k + 1) := by
  have hone : (1 : ℕ) ∈ leafMonoid acceptanceBinaryLaw := by
    apply AddSubmonoid.subset_closure
    change acceptanceBinaryLaw (1 + 1) ≠ 0
    simp [acceptanceBinaryLaw, PMF.map_apply, PMF.ofFintype_apply]
  have hmem : k ∈ leafMonoid acceptanceBinaryLaw := by
    induction k with
    | zero => exact zero_mem _
    | succ k ih => simpa [Nat.succ_eq_add_one, add_comm] using add_mem ih hone
  have hpos := (LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid
    acceptanceBinary_critical acceptanceBinary_nondegenerate k).2 hmem
  unfold LeafAdmissible
  intro hzero
  unfold leafProb at hpos
  rw [Measure.real, hzero] at hpos
  simp at hpos

/-- Concrete `θ = 2` joint-law test for the periodic fair binary offspring law. -/
private theorem acceptance_fairBinary_joint :
    Tendsto (fun k => (leafTreeLaw acceptanceBinaryLaw (k + 1)).map (fun τ =>
      (rescaledLuka (treeSize τ)
          (norming (stepLaw acceptanceBinaryLaw) 2 (treeSize τ)) τ,
        leafClockError (toPlaneTree τ).increments))) atTop
      (𝓝 ((levyExcLaw 2).map (fun Z => (Z, 0)))) := by
  exact tendsto_leafTreeLaw_rescaledLuka_prod_leafClockError
    acceptanceBinary_critical acceptanceBinary_nondegenerate acceptanceBinary_realAttraction
    (tendsto_add_atTop_nat 1) acceptanceBinary_leafAdmissible

/-- The fair binary law and `q k = k + 1` jointly witness every premise of
`exists_leafConditioned_walkClock`. -/
private theorem acceptance_fairBinary_walkClock :
    letI : MeasurableSpace PlaneTree := ⊤
    ∃ (B' : ℕ → ℝ) (T : ℕ → unitInterval → PlaneTree)
      (X : ℕ → unitInterval → D 1 ℝ × ℝ) (Z : unitInterval → D 1 ℝ),
      (∀ n, 0 < B' n) ∧
      (∀ᶠ n in atTop, norming (stepLaw acceptanceBinaryLaw) 2 n = B' n) ∧
      IsRealStableAttracted (realOffspringStepLaw acceptanceBinaryLaw) 2 B' ∧
      (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Z ∧
      (∀ n, Measure.map (fun ω => (T n ω, X n ω)) (volume : Measure unitInterval) =
        Measure.map (fun t : PlaneTree =>
          (t, (stepPath t.increments (B' t.size), leafClockError t.increments)))
          (((leafTreeLaw acceptanceBinaryLaw (n + 1)).map toPlaneTree :
            ProbabilityMeasure PlaneTree) : Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) =
        (levyExcLaw 2 : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, X n ω =
          (stepPath (T n ω).increments (B' (T n ω).size),
            leafClockError (T n ω).increments)) ∧
        Tendsto (fun n => X n ω) atTop (𝓝 (Z ω, 0)) ∧
        Tendsto (fun n => stepPath (T n ω).increments (B' (T n ω).size)) atTop
          (𝓝 (Z ω)) ∧
        UniformLeafClock (fun n => (T n ω).increments)) := by
  exact exists_leafConditioned_walkClock acceptanceBinary_critical
    acceptanceBinary_nondegenerate acceptanceBinary_realAttraction
    (tendsto_add_atTop_nat 1) acceptanceBinary_leafAdmissible

end

end BGW.Laminations
