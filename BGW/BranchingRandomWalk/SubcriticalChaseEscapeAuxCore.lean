/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
public import BGW.BranchingRandomWalk.ChaseEscape
public import BGW.BranchingRandomWalk.DaryInitialSets
public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZ

/-!
# Subcritical chase--escape core declarations

Implementation core; public results are assembled in `SubcriticalChaseEscape`

Below the critical clock rate, the total-progeny tail from a finite connected initial set has a
pure power normalization. The analytical tail averages independent gated descendant progenies over
the joint recovery vector, without identifying a general d-ary source process. Each boundary
vertex has an explicit Gamma-averaged weight involving the two subcritical roots and the same root
constant as the fixed-start AHZ theorem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## Connected finite sets and explicit boundary weights -/

/-- The fixed-start AHZ weight averaged over an independent rate-`lam` infection clock, with the
strict gate `E < R`. The same N-B root constant multiplies every start. Nonpositive recovery times
contribute zero through the exponential support and gate. -/
private def subcriticalDaryRandomStartWeight (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (R : ℝ) : ℝ :=
  subcriticalRootConstant d hd lam hlam hsub *
    ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
      Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam


/-- The mean random-start weight at a Gamma recovery time of shape `k + 1` and rate one, hence at
a boundary vertex of depth `k + 1`. Its closed client equation is
`subcriticalDaryBoundaryStartWeight_eq`. -/
@[no_expose]
def subcriticalDaryBoundaryStartWeight (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) (k : ℕ) : ℝ :=
  ∫ R, subcriticalDaryRandomStartWeight d hd lam hlam hsub R ∂gammaMeasure (k + 1) 1

private theorem subcriticalDaryBoundaryStartWeight_def_aux (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (k : ℕ) :
    subcriticalDaryBoundaryStartWeight d hd lam hlam hsub k =
      ∫ R, subcriticalRootConstant d hd lam hlam hsub *
        ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
          Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam
        ∂gammaMeasure (k + 1) 1 := rfl

/-- Exposed equation for the Gamma-averaged boundary weight. -/
private theorem subcriticalDaryBoundaryStartWeight_def (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) (k : ℕ) :
    subcriticalDaryBoundaryStartWeight d hd lam hlam hsub k =
      ∫ R, subcriticalRootConstant d hd lam hlam hsub *
        ∫ e in Set.Iio R, subcriticalDaryRenewalFunction d lam (R - e) *
          Real.exp (sharedShiftRhoPlus d lam * (R - e)) ∂expMeasure lam
        ∂gammaMeasure (k + 1) 1 :=
  subcriticalDaryBoundaryStartWeight_def_aux d hd lam hlam hsub k

/-- Conditional on recovery `R`, the product-law tail of `a` plus independent gated d-ary branch
progenies. Infection clocks and reproduction fields are independent across and within branches.
For an empty index, the value is `if n < a then 1 else 0`. -/
def subcriticalDaryConditionalBoundaryProgenyTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {ι : Type*} [Fintype ι] (R : ι → ℝ) (a n : ℕ) : ℝ :=
  letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  (Measure.pi (fun _ : ι =>
      (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)))
    {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) +
      ∑ i, if (z i).1 < R i then
        totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal

/-- The joint law of recovery times at the external d-ary boundary. Coordinates may be dependent
because boundary vertices share ancestral clocks. -/
def subcriticalDaryRecoveryVectorLaw (d : ℕ) (A : Finset Address) :
    Measure (↥(criticalDaryBoundary d A) → ℝ) :=
  chaseEscapeRecoveryClockLaw.map (fun c u => chaseEscapeBoundaryRecoveryTime u.1 c)

/-- The analytical connected-finite-set tail: the initial cardinal plus independent gated
progenies conditional on the actual recovery vector. It is totalized for every finite `A`, is zero
for `A = ∅`, and has source domain `IsCriticalDaryInitialSet d A`. This is not a general d-ary
source-process definition. -/
def subcriticalDaryConnectedFiniteSetTail (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    (A : Finset Address) (n : ℕ) : ℝ :=
  ∫ R, subcriticalDaryConditionalBoundaryProgenyTail d hd lam hlam hsub R A.card n
    ∂subcriticalDaryRecoveryVectorLaw d A

/-- Threshold-wise characterization of the analytical tail as the real probability of the strict
initial-cardinal-plus-gated-progenies event. The recovery coordinates have their actual joint law,
while infection clocks and branch fields form the displayed independent product. -/
theorem subcriticalDaryConnectedFiniteSetTail_eq (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    (A : Finset Address) (n : ℕ) :
    subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub A n =
      letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
      ∫ R, (Measure.pi (fun _ : ↥(criticalDaryBoundary d A) =>
          (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)))
        {z | (n : ℝ≥0∞) < (A.card : ℝ≥0∞) +
          ∑ i, if (z i).1 < R i then
            totalSurvivingProgeny (R i - (z i).1) (z i).2 else 0}).toReal
        ∂(chaseEscapeRecoveryClockLaw.map
          (fun c u => chaseEscapeBoundaryRecoveryTime u.1 c)) := by
  rfl

/-- Generic measurability of a strictly gated progeny count. -/
private theorem measurable_subcriticalGatedJoint {Ω : Type*} [MeasurableSpace Ω]
    {N : ℝ × Ω → ℝ≥0∞} (hN : Measurable N) :
    Measurable (fun p : ℝ × (ℝ × Ω) =>
      if p.2.1 < p.1 then N (p.1 - p.2.1, p.2.2) else 0) := by
  have hR : Measurable (fun p : ℝ × (ℝ × Ω) => p.1) := measurable_fst
  have he : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.1) := measurable_fst.comp measurable_snd
  have hω : Measurable (fun p : ℝ × (ℝ × Ω) => p.2.2) := measurable_snd.comp measurable_snd
  exact Measurable.ite (measurableSet_lt he hR)
    (hN.comp ((hR.sub he).prodMk hω)) measurable_const

/-- Client equation for the analytical tail as the probability of one strict count event under
the product of the actual common recovery law and the independent branch law. The first component
of a sample is the whole dependent recovery vector; the second contains independent infection
clocks and reproduction fields. This is the single-event counterpart of
`subcriticalDaryConnectedFiniteSetTail_eq`, which retains the iterated conditional form. -/
theorem subcriticalDaryConnectedFiniteSetTail_eq_jointLaw (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    (A : Finset Address) (n : ℕ) :
    subcriticalDaryConnectedFiniteSetTail d hd lam hlam hsub A n =
      letI : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
      (((chaseEscapeRecoveryClockLaw.map
          (fun c u => chaseEscapeBoundaryRecoveryTime u.1 c)).prod
        (Measure.pi (fun _ : ↥(criticalDaryBoundary d A) =>
          (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)))))
        {p | (n : ℝ≥0∞) < (A.card : ℝ≥0∞) +
          ∑ i, if (p.2 i).1 < p.1 i then
            totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0}).toReal := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let S : Set ((↥(criticalDaryBoundary d A) → ℝ) ×
      (↥(criticalDaryBoundary d A) → ℝ × ReproductionField)) :=
    {p | (n : ℝ≥0∞) < (A.card : ℝ≥0∞) +
      ∑ i, if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0}
  let ν := chaseEscapeRecoveryClockLaw.map
    (fun (c : Address → ℝ) (u : ↥(criticalDaryBoundary d A)) =>
      chaseEscapeBoundaryRecoveryTime u.1 c)
  let Q := Measure.pi (fun _ : ↥(criticalDaryBoundary d A) =>
    (expMeasure lam).prod (fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub)))
  change (∫ R, (Q (Prod.mk R ⁻¹' S)).toReal ∂ν) = ((ν.prod Q) S).toReal
  have hg (i : ↥(criticalDaryBoundary d A)) : Measurable (fun p :
      (↥(criticalDaryBoundary d A) → ℝ) ×
        (↥(criticalDaryBoundary d A) → ℝ × ReproductionField) =>
      if (p.2 i).1 < p.1 i then
        totalSurvivingProgeny (p.1 i - (p.2 i).1) (p.2 i).2 else 0) := by
    have hi : Measurable (fun p :
        (↥(criticalDaryBoundary d A) → ℝ) ×
          (↥(criticalDaryBoundary d A) → ℝ × ReproductionField) => (p.1 i, p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_subcriticalGatedJoint measurable_totalSurvivingProgeny).comp hi
  have hS : MeasurableSet S := by
    apply measurableSet_lt measurable_const
    exact (Finset.measurable_fun_sum _ fun i _ => hg i).const_add _
  have hsect : Measurable (fun R : ↥(criticalDaryBoundary d A) → ℝ =>
      Q (Prod.mk R ⁻¹' S)) := measurable_measure_prodMk_left hS
  rw [Measure.prod_apply hS]
  exact (integral_toReal hsect.aemeasurable
    (Measure.ae_measure_lt_top (μ := ν) hS (measure_ne_top (ν.prod Q) S)))

end BGW.BranchingRandomWalk
