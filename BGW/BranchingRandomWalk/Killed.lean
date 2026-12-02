/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ManyToOne

/-!
# Generations of a branching random walk killed below zero

A generation member survives when its position is nonnegative at its root, at every strict
ancestor, and at the member itself. The surviving generation is a measurable finset. Many-to-one
restricts the existing recursive path intensity to increment vectors with nonnegative partial
sums; it assumes neither finite intensity nor independence between siblings.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The initial point and every partial sum of a length-`n` real increment vector. Index `k`
adds precisely the increments whose indices are below `k`; index zero is the initial point. -/
def pathPositions (x : ℝ) {n : ℕ} (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  fun k => x + Fin.partialSum y k

/-- Every cumulative position path starts at its initial point. -/
@[simp]
theorem pathPositions_zero (x : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    pathPositions x y 0 = x := by
  simp [pathPositions]

/-- The final cumulative position is the initial point plus all increments. -/
@[simp]
theorem pathPositions_last (x : ℝ) {n : ℕ} (y : Fin n → ℝ) :
    pathPositions x y (Fin.last n) = x + ∑ i, y i := by
  simp [pathPositions, Fin.partialSum, List.take_of_length_le, List.sum_ofFn]

/-- Cumulative path positions depend measurably on the increment vector. -/
theorem measurable_pathPositions (x : ℝ) (n : ℕ) :
    Measurable (fun y : Fin n → ℝ => pathPositions x y) := by
  apply measurable_pi_iff.mpr
  intro k
  have hm : Measurable (fun y : Fin n → ℝ => Fin.partialSum y k) := by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih =>
      simp only [Fin.partialSum_succ]
      exact ih.add (measurable_pi_apply k)
  exact measurable_const.add hm

/-- An increment path survives the zero killing barrier when all its positions, including the
initial point and final position, are nonnegative. Equality to zero is allowed. -/
def SurvivingPath (x : ℝ) {n : ℕ} (y : Fin n → ℝ) : Prop :=
  ∀ k, 0 ≤ pathPositions x y k

/-- The empty increment path survives exactly when its initial point is nonnegative. -/
@[simp]
theorem survivingPath_empty_iff (x : ℝ) (y : Fin 0 → ℝ) :
    SurvivingPath x y ↔ 0 ≤ x := by
  simp [SurvivingPath, Fin.forall_fin_one]

/-- Nonnegative partial-sum paths form a measurable set of increment vectors. -/
theorem measurableSet_survivingPath (x : ℝ) (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | SurvivingPath x y} := by
  have hset : {y : Fin n → ℝ | SurvivingPath x y} =
      ⋂ k, {y | 0 ≤ pathPositions x y k} := by
    ext y
    simp [SurvivingPath]
  rw [hset]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le measurable_const ((measurable_pi_apply k).comp
      (measurable_pathPositions x n))

/-- An address survives when its initial point and its positions at all its prefixes are
nonnegative. The prefixes include the empty address and the address itself. At an absent address
this raw predicate reads the totalized `position` values; actual survival requires
`Present (tree ω) u`, as supplied by generation membership. Use `survivingGeneration`, which
excludes absent addresses. -/
def SurvivesAt (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  ∀ k : Fin (u.length + 1), 0 ≤ position x ω (u.take k.val)

/-- Survival at the root is exactly nonnegativity of the initial point. -/
@[simp]
theorem survivesAt_nil_iff (x : ℝ) (ω : ReproductionField) :
    SurvivesAt x ω [] ↔ 0 ≤ x := by
  simp [SurvivesAt]

/-- The position at a prefix is the initial point plus the corresponding partial sum of the
increment vector of the full address. This also identifies strict ancestors and the
endpoint. -/
theorem position_take_eq_pathPositions (x : ℝ) (ω : ReproductionField)
    (u : Address) (k : Fin (u.length + 1)) :
    position x ω (u.take k.val) = pathPositions x (increments ω u) k := by
  induction u generalizing x ω with
  | nil =>
    have hk0 : k.val = 0 := by
      have hlt := k.isLt
      simp only [List.length_nil, Nat.zero_add, Nat.lt_one_iff] at hlt
      exact hlt
    have hk : k = 0 := Fin.ext hk0
    subst k
    simp [pathPositions]
  | cons j u ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp [pathPositions]
    · simp only [Fin.val_succ, List.take_succ_cons, position_cons, increments_cons]
      rw [ih]
      simp only [pathPositions, Fin.partialSum_succ', Fin.cons_zero, Fin.tail_cons]
      abel

/-- Address-prefix survival is precisely partial-sum survival of its increment vector. -/
theorem survivesAt_iff_survivingPath (x : ℝ) (ω : ReproductionField) (u : Address) :
    SurvivesAt x ω u ↔ SurvivingPath x (increments ω u) := by
  simp only [SurvivesAt, SurvivingPath, position_take_eq_pathPositions]

/-- Survival at each fixed address is a measurable event in the reproduction field. The address
is arbitrary, present or not. -/
theorem measurableSet_survivesAt (x : ℝ) (u : Address) :
    MeasurableSet {ω : ReproductionField | SurvivesAt x ω u} := by
  have hset : {ω : ReproductionField | SurvivesAt x ω u} =
      ⋂ k : Fin (u.length + 1), {ω | 0 ≤ position x ω (u.take k.val)} := by
    ext ω
    simp [SurvivesAt]
  rw [hset]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le measurable_const (measurable_position x (u.take k.val))

open scoped Classical in
/-- The members of generation `n` whose complete ancestral paths stay nonnegative. Filtering the
existing generation ensures that absent addresses never contribute, even though positions are
totalized there. -/
def survivingGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) : Finset Address :=
  (generation (tree ω) n).filter (fun u => SurvivesAt x ω u)

/-- Membership in the surviving generation is generation membership plus ancestral survival. The
address is arbitrary, present or not. -/
@[simp]
theorem mem_survivingGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) (u : Address) :
    u ∈ survivingGeneration x ω n ↔
      u ∈ generation (tree ω) n ∧ SurvivesAt x ω u := by
  classical
  simp [survivingGeneration]

/-- The surviving generation is measurable as a finite set of addresses, using the discrete
σ-algebra on `Finset Address`. -/
theorem measurable_survivingGeneration (x : ℝ) (n : ℕ) :
    Measurable (fun ω : ReproductionField => survivingGeneration x ω n) := by
  apply measurable_finset_iff.mpr
  intro u
  apply measurableSet_setOfPred.mp
  have hgen : MeasurableSet {ω : ReproductionField | u ∈ generation (tree ω) n} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation n).comp measurable_tree)
  simpa only [Set.ofPred_mem_eq, mem_survivingGeneration, Set.ofPred_and] using
    hgen.inter (measurableSet_survivesAt x u)

/-- The cardinality of the surviving generation is measurable. -/
theorem measurable_card_survivingGeneration (x : ℝ) (n : ℕ) :
    Measurable (fun ω : ReproductionField => (survivingGeneration x ω n).card) := by
  exact (measurable_of_countable (fun s : Finset Address => s.card)).comp
    (measurable_survivingGeneration x n)

/-- Generation zero contains the root exactly when the initial point is nonnegative. -/
theorem survivingGeneration_zero (x : ℝ) (ω : ReproductionField) :
    survivingGeneration x ω 0 = if 0 ≤ x then {[]} else ∅ := by
  classical
  by_cases hx : 0 ≤ x <;> simp [survivingGeneration, generation, hx]

private def incrementsOfGeneration (ω : ReproductionField) (n : ℕ) (u : Address) :
    Fin n → ℝ :=
  if hu : u ∈ generation (tree ω) n then incrementsOfMem ω hu else 0

private theorem incrementsOfGeneration_eq (ω : ReproductionField) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) :
    incrementsOfGeneration ω n u = incrementsOfMem ω hu := by
  simp [incrementsOfGeneration, hu]

private theorem survivingPath_incrementsOfMem (x : ℝ) (ω : ReproductionField)
    {n : ℕ} {u : Address} (hu : u ∈ generation (tree ω) n) :
    SurvivingPath x (incrementsOfMem ω hu) ↔ SurvivesAt x ω u := by
  rw [survivesAt_iff_survivingPath]
  have hlen := ((mem_generation (tree ω) n u).mp hu).2
  subst n
  have hvec : incrementsOfMem ω hu = increments ω u := by
    funext i
    simp [incrementsOfMem]
  rw [hvec]

/-- **Many-to-one for the killed branching random walk:** the restriction of
`lintegral_sum_generation` by the zero killing barrier of [Kortchemski2013], §1. The expectation
of a nonnegative measurable increment-path observable summed over the surviving generation is its
integral over nonnegative partial-sum paths against recursive path intensity. Every ancestral
partial sum and the root are tested. No independence between siblings is required. -/
theorem lintegral_sum_survivingGeneration (L : Measure Reproduction)
    [IsProbabilityMeasure L] (n : ℕ) (x : ℝ) {G : (Fin n → ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ ω, (survivingGeneration x ω n).attach.sum (fun u =>
        G (incrementsOfMem ω
          ((mem_survivingGeneration x ω n u.val).mp u.property).1)) ∂fieldLaw L) =
      ∫⁻ y in {y | SurvivingPath x y}, G y ∂pathIntensity L n := by
  classical
  let F : (Fin n → ℝ) → ℝ≥0∞ := {y | SurvivingPath x y}.indicator G
  have hF : Measurable F := hG.indicator (measurableSet_survivingPath x n)
  rw [← lintegral_indicator (measurableSet_survivingPath x n),
    ← lintegral_sum_generation L n hF]
  apply lintegral_congr
  intro ω
  have hleft (u : survivingGeneration x ω n) :
      G (incrementsOfMem ω
        ((mem_survivingGeneration x ω n u.val).mp u.property).1) =
        G (incrementsOfGeneration ω n u.val) := by
    rw [incrementsOfGeneration_eq ω
      ((mem_survivingGeneration x ω n u.val).mp u.property).1]
  have hright (u : generation (tree ω) n) :
      F (incrementsOfMem ω u.property) = F (incrementsOfGeneration ω n u.val) := by
    rw [incrementsOfGeneration_eq ω u.property]
  simp_rw [hleft, hright]
  unfold survivingGeneration
  calc
    _ = ∑ u ∈ (generation (tree ω) n).filter (fun u => SurvivesAt x ω u),
        G (incrementsOfGeneration ω n u) := Finset.sum_attach _ _
    _ = ∑ u ∈ generation (tree ω) n,
        if SurvivesAt x ω u then G (incrementsOfGeneration ω n u) else 0 :=
      Finset.sum_filter _ _
    _ = ∑ u ∈ generation (tree ω) n, F (incrementsOfGeneration ω n u) := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases hs : SurvivesAt x ω u
      · have hp : SurvivingPath x (incrementsOfGeneration ω n u) := by
          rw [incrementsOfGeneration_eq ω hu]
          exact (survivingPath_incrementsOfMem x ω hu).mpr hs
        simp [F, hs, hp]
      · have hp : ¬SurvivingPath x (incrementsOfGeneration ω n u) := by
          rw [incrementsOfGeneration_eq ω hu]
          exact fun h => hs ((survivingPath_incrementsOfMem x ω hu).mp h)
        simp [F, hs, hp]
    _ = _ := (Finset.sum_attach _ _).symm

/-- The expected cardinality of the surviving generation is the recursive path-intensity mass of
increment paths whose root and every ancestral partial sum are nonnegative. -/
theorem lintegral_card_survivingGeneration (L : Measure Reproduction)
    [IsProbabilityMeasure L] (n : ℕ) (x : ℝ) :
    (∫⁻ ω, (survivingGeneration x ω n).card ∂fieldLaw L) =
      pathIntensity L n {y | SurvivingPath x y} := by
  have h := lintegral_sum_survivingGeneration L n x (G := fun _ => 1) measurable_const
  simpa using h

end BGW.BranchingRandomWalk
