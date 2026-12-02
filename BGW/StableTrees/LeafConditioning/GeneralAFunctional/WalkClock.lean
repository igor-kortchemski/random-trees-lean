/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Vervaat.MarkTime
public import BGW.StableTrees.LeafConditioning.Vervaat.TimeReversal
public import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Arbitrary-mark iid clocks

For an arbitrary set `A` of offspring values, `walkACount A ω k` counts marked entries among
`ω 0, …, ω (k - 1)`. The predicate `IsAMarkTime A n ω k` identifies the first time at which this
count reaches `n`. The five public definitions are `walkACount`, `IsAMarkTime`, `markIndicator`,
`aMarkTime`, and `indicatorLaw`.

Recoding marks as zero and nonmarks as one transports the existing leaf clock to arbitrary marks.
The natural-valued `aMarkTime` has junk value zero when the recoded clock is infinite; an actual
`IsAMarkTime` witness or almost-sure existence theorem is needed to interpret it as a hit. Zero is
the first hit at time zero for `n = 0`, and is never a first hit at time zero for positive `n`.
A positive first hit at time `k` records the time just after the marked step.

For non-zero mark mass, every mark time exists simultaneously almost surely, including unit mark
mass. For mark mass strictly between zero and one, Bernoulli concentration bounds the probability
of a missing hit or a normalized deviation of order `n^(-1/4)` around the reciprocal mark mass.

The counting, recoding, and clock constructions are adapted from donor
`invariance-principles-galton-watson-leaves`, revision
`0f3642f00d79fe45b87d6dae021868696f9c00f3`, as recorded on the individual declarations.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable

/-- The number of `A`-marked offspring among the first `k` entries of the walk.
(F definition; M body; donor `GeneralAFunctional/WalkCyclic.lean:26-27`) -/
def walkACount (A : Set ℕ) (ω : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => ω i ∈ A).card

/-- The predicate that `k` is the first time at which exactly `n` entries are `A`-marked.
(F definition; M body; donor `GeneralAFunctional/WalkCyclic.lean:30-31`) -/
def IsAMarkTime (A : Set ℕ) (n : ℕ) (ω : ℕ → ℕ) (k : ℕ) : Prop :=
  walkACount A ω k = n ∧ ∀ q < k, walkACount A ω q < n

/-- Appending one entry adds one to the arbitrary-mark count exactly when that entry is marked.
(M; donor `GeneralAFunctional/WalkCyclic.lean:42-44`) -/
theorem walkACount_succ (A : Set ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    walkACount A ω (k + 1) = walkACount A ω k + if ω k ∈ A then 1 else 0 := by
  simp only [walkACount, Finset.card_filter, Finset.sum_range_succ]

/-- The arbitrary-mark prefix count is monotone in the length of the prefix.
(M; donor `GeneralAFunctional/WalkCyclic.lean:46-48`) -/
theorem walkACount_mono (A : Set ℕ) (ω : ℕ → ℕ) {q k : ℕ} (h : q ≤ k) :
    walkACount A ω q ≤ walkACount A ω k := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

/-- First-hit witnesses for the same arbitrary-mark count are unique.
(M; donor `GeneralAFunctional/WalkCyclic.lean:50-55`) -/
theorem IsAMarkTime.unique {A : Set ℕ} {n : ℕ} {ω : ℕ → ℕ} {k k' : ℕ}
    (h : IsAMarkTime A n ω k) (h' : IsAMarkTime A n ω k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hlt
  · have := h'.2 k hlt; have := h.1; omega
  · exact heq
  · have := h.2 k' hlt; have := h'.1; omega

/-- Recode `A`-marked offspring as `0` and every other offspring as `1`.
(F definition; M body; donor `GeneralAFunctional/WalkVervaat.lean:22-23`) -/
def markIndicator (A : Set ℕ) (ω : ℕ → ℕ) : ℕ → ℕ :=
  fun i => if ω i ∈ A then 0 else 1

/-- The natural-valued arbitrary-mark clock, with junk value `0` if the recoded leaf clock is
infinite. (F definition; M body; donor `GeneralAFunctional/WalkVervaat.lean:25-26`) -/
def aMarkTime (A : Set ℕ) (n : ℕ) (ω : ℕ → ℕ) : ℕ :=
  markTime n (markIndicator A ω)

/-- Recoding turns the existing leaf count into the arbitrary-mark prefix count.
(M; donor `GeneralAFunctional/WalkVervaat.lean:28-33`) -/
theorem walkLeafCount_markIndicator (A : Set ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    walkLeafCount (markIndicator A ω) k = walkACount A ω k := by
  unfold walkLeafCount walkACount
  congr 1
  ext i
  simp [markIndicator]

/-- Zero/one recoding is measurable on the infinite product of discrete measurable spaces.
(M; donor `GeneralAFunctional/WalkVervaat.lean:35-39`) -/
theorem measurable_markIndicator (A : Set ℕ) : Measurable (markIndicator A) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_from_top (f := fun a : ℕ => if a ∈ A then 0 else 1)).comp
    (measurable_pi_apply i)

/-- The natural-valued arbitrary-mark clock is measurable.
(M; donor `GeneralAFunctional/WalkVervaat.lean:41-42`) -/
theorem measurable_aMarkTime (A : Set ℕ) (n : ℕ) : Measurable (aMarkTime A n) := by
  exact (measurable_markTime n).comp (measurable_markIndicator A)

/-- The natural-valued arbitrary-mark clock agrees with every first-hit witness.
(M; donor `GeneralAFunctional/WalkVervaat.lean:44-59`) -/
theorem aMarkTime_eq {A : Set ℕ} {n : ℕ} {ω : ℕ → ℕ} {m : ℕ}
    (h : IsAMarkTime A n ω m) : aMarkTime A n ω = m := by
  have he : walkLeafTime (markIndicator A ω) n = (m : ℕ∞) := by
    unfold walkLeafTime
    apply le_antisymm
    · exact iInf₂_le m (by rw [walkLeafCount_markIndicator]; exact h.1)
    · refine le_iInf₂ fun q hq => ?_
      rw [walkLeafCount_markIndicator] at hq
      have hle : m ≤ q := by
        by_contra hlt
        have := h.2 q (not_le.mp hlt)
        omega
      exact_mod_cast hle
  unfold aMarkTime markTime
  rw [he]
  rfl

/-- The zero/one offspring law obtained by recording whether an offspring belongs to `A`.
(F definition; M body; donor `GeneralAFunctional/WalkClock.lean:21-22`) -/
def indicatorLaw (μ : PMF ℕ) (A : Set ℕ) : PMF ℕ :=
  μ.map (fun a => if a ∈ A then 0 else 1)

/-- The zero atom of the recoded law is exactly the original mass of `A`.
(M; donor `GeneralAFunctional/WalkClock.lean:24-32`) -/
theorem indicatorLaw_zero (μ : PMF ℕ) (A : Set ℕ) :
    indicatorLaw μ A 0 = μ.toMeasure A := by
  have he : (fun a : ℕ => if a ∈ A then 0 else 1) ⁻¹' {0} = A := by
    ext a
    simp
  rw [← PMF.toMeasure_apply_singleton (indicatorLaw μ A) 0 (measurableSet_singleton _)]
  change (μ.map (fun a => if a ∈ A then 0 else 1)).toMeasure {0} = _
  rw [← PMF.toMeasure_map (fun a : ℕ => if a ∈ A then 0 else 1) μ measurable_from_top,
    Measure.map_apply measurable_from_top (measurableSet_singleton _), he]

/-- Independent zero/one recoding pushes the iid offspring walk to the iid indicator-law walk.
(M; donor `GeneralAFunctional/WalkClock.lean:34-41`) -/
theorem map_markIndicator (μ : PMF ℕ) (A : Set ℕ) :
    (iidWalk μ).map (markIndicator A) = iidWalk (indicatorLaw μ A) := by
  unfold iidWalk markIndicator
  rw [Measure.infinitePi_map_pi (f := fun (_ : ℕ) (a : ℕ) => if a ∈ A then 0 else 1)
    _ (fun _ => measurable_from_top)]
  congr 1
  funext i
  exact PMF.toMeasure_map (fun a : ℕ => if a ∈ A then 0 else 1) μ measurable_from_top

/-- First hits of the recoded leaf counter are exactly first hits of the arbitrary-mark counter.
(M; donor `GeneralAFunctional/WalkClock.lean:43-45`) -/
theorem isMarkTime_indicator_iff (A : Set ℕ) (n : ℕ) (ω : ℕ → ℕ) (k : ℕ) :
    IsMarkTime n (markIndicator A ω) k ↔ IsAMarkTime A n ω k := by
  simp only [IsMarkTime, IsAMarkTime, walkLeafCount_markIndicator]

/-- For nondegenerate mark mass, the probability that the `n`th arbitrary-mark time is absent or
has normalized deviation greater than `n^(-1/4)` is exponentially small at scale `1/2`.
(F interface; M proof; donor `GeneralAFunctional/WalkClock.lean:47-83`, `markTime_exponential`) -/
theorem isOe_aMarkTime_ratio_deviation (μ : PMF ℕ) (A : Set ℕ) (hA0 : μ.toMeasure A ≠ 0)
    (hA1 : μ.toMeasure A ≠ 1) :
    IsOe (1 / 2) fun n : ℕ =>
      (iidWalk μ).real {ω | (¬ ∃ k, IsAMarkTime A n ω k) ∨
        ∃ k, IsAMarkTime A n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1 / (μ.toMeasure A).toReal|} := by
  have ht := Vervaat.MarkTime.isOe_markTime_ratio_deviation (indicatorLaw μ A)
    (by rwa [indicatorLaw_zero]) (by rwa [indicatorLaw_zero])
  have he (n : ℕ) :
      (iidWalk (indicatorLaw μ A)).real
        {ω | (¬ ∃ k, IsMarkTime n ω k) ∨
          ∃ k, IsMarkTime n ω k ∧
            1 / (n : ℝ) ^ (1 / 4 : ℝ) <
              |(k : ℝ) / n - 1 / (indicatorLaw μ A 0).toReal|} =
      (iidWalk μ).real {ω | (¬ ∃ k, IsAMarkTime A n ω k) ∨
        ∃ k, IsAMarkTime A n ω k ∧
          1 / (n : ℝ) ^ (1 / 4 : ℝ) < |(k : ℝ) / n - 1 / (μ.toMeasure A).toReal|} := by
    rw [← map_markIndicator μ A, measureReal_def, Measure.map_apply
      (measurable_markIndicator A)]
    · simp only [Set.preimage_ofPred_eq, isMarkTime_indicator_iff, indicatorLaw_zero,
        measureReal_def]
    · have hm (k : ℕ) : MeasurableSet {ω : ℕ → ℕ | IsMarkTime n ω k} := by
        have he : {ω : ℕ → ℕ | IsMarkTime n ω k} =
            {ω | walkLeafCount ω k = n} ∩
              ⋂ q ∈ Finset.range k, {ω | walkLeafCount ω q < n} := by
          ext ω
          simp [IsMarkTime]
        rw [he]
        exact ((Vervaat.TimeReversal.measurable_walkLeafCount k)
          (measurableSet_singleton _)).inter
          (Finset.measurableSet_biInter _ fun q _ =>
            (Vervaat.TimeReversal.measurable_walkLeafCount q)
              (MeasurableSet.of_discrete (s := Set.Iio n)))
      simp only [Set.ofPred_or, ← Set.compl_ofPred, Set.ofPred_exists]
      refine ((MeasurableSet.iUnion hm).compl).union ?_
      exact MeasurableSet.iUnion fun (k : ℕ) =>
        (hm k).inter (MeasurableSet.const _)
  simpa only [← he, iidWalk] using ht

/-- Positive mark mass implies that, almost surely, every arbitrary-mark first-hit time exists.
This includes unit mark mass.
(F interface; M proof; donor `GeneralAFunctional/WalkClock.lean:85-95`) -/
theorem ae_exists_aMarkTime (μ : PMF ℕ) (A : Set ℕ) (hA : μ.toMeasure A ≠ 0) :
    ∀ᵐ ω ∂iidWalk μ, ∀ n, ∃ k, IsAMarkTime A n ω k := by
  have ht := Vervaat.MarkTime.ae_exists_markTime (indicatorLaw μ A)
    (by rwa [indicatorLaw_zero])
  change ∀ᵐ ω ∂iidWalk (indicatorLaw μ A), ∀ n, ∃ k, IsMarkTime n ω k at ht
  have hp : MeasurePreserving (markIndicator A) (iidWalk μ) (iidWalk (indicatorLaw μ A)) :=
    ⟨measurable_markIndicator A, map_markIndicator μ A⟩
  have h := hp.quasiMeasurePreserving.ae ht
  simpa only [isMarkTime_indicator_iff] using h

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
