/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.KilledRenewal
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.Probability.ExponentialResidual
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAux
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxFiniteness
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxFinal
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxUpper
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxTailProbability

/-!
# Critical progeny tails of the binary shared-shift branching random walk

The branching random walk of [Kortchemski2013] gives each particle two children displaced
by `E - I₁` and `E - I₂`. The unit exponential clock `E` is shared by the siblings, and
the `Iᵢ` are independent with critical rate `λ_c = 3 - 2 √2`. Killing below zero leaves a
finite number `Z` of surviving particles almost surely. Between the barriers `0` and `L`,
the first strict exits above `L` and below `0` are counted. The lower exits are split into
good and bad ones by the sibling test of [AidekonHuZindy2013]. Bounds for the first
moments of upper exits and bad lower exits and the second moment of good lower exits give
the uniform tail bound `P_x(Z > n) ≤ C (x + 1) e^{ρ⋆ x} / (n (log n)²)` for `n ≥ 2`, where
`ρ⋆ = √2 - 1`; at `n = 1` the tail is computed exactly.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The critical binary model -/

/-- The binary shared-shift reproduction law at the critical rate: exactly two children, with
displacements `E - I₁` and `E - I₂`, where `E` is a unit exponential clock shared by the
siblings and `I₁, I₂` are independent exponentials of rate
`λ_c = sharedShiftCriticalRate 2 = 3 - 2 √2`
[Kortchemski2013], §2.1. -/
def sharedShiftCriticalBinaryLaw : Measure Reproduction :=
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  sharedShiftLaw (Measure.dirac 2) (expMeasure 1) (expMeasure (sharedShiftCriticalRate 2))

/-- The critical binary shared-shift law is a probability measure. -/
instance sharedShiftCriticalBinaryLaw_probability :
    IsProbabilityMeasure sharedShiftCriticalBinaryLaw := by
  unfold sharedShiftCriticalBinaryLaw
  infer_instance

/-- The offspring-count marginal of the critical binary shared-shift law is the point mass at
exactly two children. -/
theorem sharedShiftCriticalBinaryLaw_map_fst :
    sharedShiftCriticalBinaryLaw.map Prod.fst = Measure.dirac 2 := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure (sharedShiftCriticalRate_pos (by norm_num))
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  have hT : Measurable T := by fun_prop
  change (Measure.map T (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 2)))).map Prod.fst = _
  rw [Measure.map_map measurable_fst hT]
  change Measure.map (Prod.fst ∘ Prod.fst)
    (((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
      (Measure.infinitePi fun _ : ℕ => expMeasure (sharedShiftCriticalRate 2))) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]

/-! ## Progeny counts -/

/-- The total surviving progeny `Z = Σₙ Zₙ` of the branching random walk killed below zero: the
number of present vertices whose root, strict ancestors and own position are nonnegative. It is
`⊤` when infinitely many particles survive. -/
def totalSurvivingProgeny (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, ((survivingGeneration x ω n).card : ℝ≥0∞)

open scoped Classical in
/-- The number `#𝓛[0]` of first strict lower exits of the unkilled walk: present vertices at a
strictly negative position whose strict ancestors, the root included, are all nonnegative.
A negative root counts once. -/
def firstNegativeProgeny (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, (((generation (tree ω) n).filter fun u =>
    (∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧ position x ω u < 0).card : ℝ≥0∞)

open scoped Classical in
/-- The number `H(L)` of particles absorbed at level `L` by the two barriers `0` and `L`: present
vertices strictly above `L` whose strict ancestors, the root included, lie in `[0, L]`. A root
strictly above `L` counts once. For `L < 0` the box `[0, L]` is empty, so only the root can be
counted; at `L = 0` the box is `{0}`. The moment estimates assume `1 ≤ ρ⋆ L`. -/
def absorbedAtLevel (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, (((generation (tree ω) n).filter fun u =>
    (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u).card :
      ℝ≥0∞)

open scoped Classical in
/-- The number `Z[0, L]` of first strict lower exits before any upper exit: present vertices
strictly below `0` whose strict ancestors, the root included, lie in `[0, L]`. A negative root
counts once. For `L < 0` the box `[0, L]` is empty, so only the root can be counted; when
`L < x < 0` the root is counted both here and by `absorbedAtLevel`. The moment estimates
assume `1 ≤ ρ⋆ L`. -/
def lowerExitProgeny (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, (((generation (tree ω) n).filter fun u =>
    (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0).card :
      ℝ≥0∞)

/-- The sibling test of [AidekonHuZindy2013], (7.1) at `λ = 1`, the value [Kortchemski2013]
prescribes, at tilt `ρ` and barrier `L`; [AidekonHuZindy2013], (7.2) splits the lower exits
by it. Along every edge from a strict ancestor `v = u.take k` of `u` to the next vertex of the
path (the final edge to `u` included), the siblings `s` of the chosen child satisfy
`Σ_s (1 + exp (ρ (V s - V v))) ≤ exp (ρ (L - V v) / 2)`; equality passes. Child `i + 1` of
`v` has displacement `active (ω v) i`. The root, whose path has no edge, passes. At an address
absent from `tree ω` the condition reads the totalized field and is a junk value; the counts
below apply it only to members of `generation (tree ω) n`. -/
def GoodSiblingPath (ρ L x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  ∀ k : Fin u.length,
    (∑ i ∈ Finset.univ.filter
        (fun i : Fin (ω (u.take k)).1 => (i : ℕ) + 1 ≠ u.get k),
      (1 + Real.exp (ρ * active (ω (u.take k)) i))) ≤
      Real.exp (ρ * (L - position x ω (u.take k)) / 2)

open scoped Classical in
/-- The number `Z_g[0, L]` of good lower exits: the lower exits counted by `lowerExitProgeny`
that pass `GoodSiblingPath ρ L x ω`. -/
def goodLowerExitProgeny (ρ L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, (((generation (tree ω) n).filter fun u =>
    ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) ∧
      GoodSiblingPath ρ L x ω u).card : ℝ≥0∞)

open scoped Classical in
/-- The number `Z_b[0, L]` of bad lower exits: the lower exits counted by `lowerExitProgeny`
that fail `GoodSiblingPath ρ L x ω`. -/
def badLowerExitProgeny (ρ L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' n : ℕ, (((generation (tree ω) n).filter fun u =>
    ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) ∧
      ¬GoodSiblingPath ρ L x ω u).card : ℝ≥0∞)

open CriticalProgenyMoments (measurable_position_joint measurableSet_survivesAt_joint
  measurable_card_filteredGeneration measurable_tsum_card_filteredGeneration)

private theorem measurableSet_firstNegativePredicate (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, 0 ≤ position p.1 p.2 (u.take k)) ∧ position p.1 p.2 u < 0} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, 0 ≤ position p.1 p.2 (u.take k)) ∧ position p.1 p.2 u < 0} =
      (⋂ k : Fin u.length, {p | 0 ≤ position p.1 p.2 (u.take k.val)}) ∩
        {p | position p.1 p.2 u < 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hneg⟩
      exact ⟨fun k => hanc k k.isLt, hneg⟩
    · rintro ⟨hanc, hneg⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hneg⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    measurableSet_le measurable_const (measurable_position_joint (u.take k.val))).inter
      (measurableSet_lt (measurable_position_joint u) measurable_const)

private theorem measurableSet_boxPredicate (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0} =
      (⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ∈ Set.Icc 0 L}) ∩
        {p | position p.1 p.2 u < 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k => hanc k k.isLt, hend⟩
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hend⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    (measurableSet_le measurable_const (measurable_position_joint (u.take k.val))).inter
      (measurableSet_le (measurable_position_joint (u.take k.val)) measurable_const)).inter
        (measurableSet_lt (measurable_position_joint u) measurable_const)

private theorem measurableSet_upperBoxPredicate (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        L < position p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        L < position p.1 p.2 u} =
      (⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ∈ Set.Icc 0 L}) ∩
        {p | L < position p.1 p.2 u} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k => hanc k k.isLt, hend⟩
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hend⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    (measurableSet_le measurable_const (measurable_position_joint (u.take k.val))).inter
      (measurableSet_le (measurable_position_joint (u.take k.val)) measurable_const)).inter
        (measurableSet_lt measurable_const (measurable_position_joint u))

private theorem measurableSet_goodSiblingPath (ρ L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | GoodSiblingPath ρ L p.1 p.2 u} := by
  let B : Fin u.length → ℕ → Set (ℝ × ReproductionField) := fun k m =>
    {p | (p.2 (u.take k)).1 = m} ∩
      {p | (∑ i ∈ Finset.univ.filter
          (fun i : Fin m => (i : ℕ) + 1 ≠ u.get k),
        (1 + Real.exp (ρ * (p.2 (u.take k)).2 i))) ≤
          Real.exp (ρ * (L - position p.1 p.2 (u.take k)) / 2)}
  have hset : {p : ℝ × ReproductionField | GoodSiblingPath ρ L p.1 p.2 u} =
      ⋂ k : Fin u.length, ⋃ m : ℕ, B k m := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, B, Set.mem_inter_iff]
    constructor
    · intro h k
      refine ⟨(p.2 (u.take k)).1, rfl, ?_⟩
      simpa only [active] using h k
    · intro h k
      obtain ⟨m, hm, hineq⟩ := h k
      subst m
      simpa only [active] using hineq
  rw [hset]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro m
  apply MeasurableSet.inter
  · exact measurableSet_eq_fun
      (measurable_fst.comp ((measurable_pi_apply (u.take k)).comp measurable_snd))
      measurable_const
  · apply measurableSet_le
    · apply Finset.measurable_sum
      intro i hi
      apply measurable_const.add
      apply Real.measurable_exp.comp
      apply measurable_const.mul
      exact (measurable_pi_apply (i : ℕ)).comp
        (measurable_snd.comp ((measurable_pi_apply (u.take k)).comp measurable_snd))
    · apply Real.measurable_exp.comp
      exact (measurable_const.mul
        ((measurable_const.sub (measurable_position_joint (u.take k))))).div_const 2

/-! ## Measurability, jointly in the starting point -/

/-- The total surviving progeny is jointly measurable in the starting point and the field. -/
theorem measurable_totalSurvivingProgeny :
    Measurable (fun p : ℝ × ReproductionField => totalSurvivingProgeny p.1 p.2) := by
  unfold totalSurvivingProgeny survivingGeneration
  exact measurable_tsum_card_filteredGeneration (fun p u => SurvivesAt p.1 p.2 u)
    measurableSet_survivesAt_joint

/-- The number of first strict lower exits is jointly measurable in the starting point and the
field. -/
theorem measurable_firstNegativeProgeny :
    Measurable (fun p : ℝ × ReproductionField => firstNegativeProgeny p.1 p.2) := by
  unfold firstNegativeProgeny
  convert measurable_tsum_card_filteredGeneration
    (fun (p : ℝ × ReproductionField) (u : Address) =>
      (∀ k < u.length, 0 ≤ position p.1 p.2 (u.take k)) ∧ position p.1 p.2 u < 0)
    measurableSet_firstNegativePredicate
/-- At every barrier, the number of upper exits is jointly measurable in the starting point and
the field. -/
theorem measurable_absorbedAtLevel (L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField => absorbedAtLevel L p.1 p.2) := by
  unfold absorbedAtLevel
  convert measurable_tsum_card_filteredGeneration
    (fun (p : ℝ × ReproductionField) (u : Address) =>
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        L < position p.1 p.2 u)
    (measurableSet_upperBoxPredicate L)
/-- At every barrier, the number of lower exits is jointly measurable in the starting point and
the field. -/
theorem measurable_lowerExitProgeny (L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField => lowerExitProgeny L p.1 p.2) := by
  unfold lowerExitProgeny
  convert measurable_tsum_card_filteredGeneration
    (fun (p : ℝ × ReproductionField) (u : Address) =>
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0)
    (measurableSet_boxPredicate L)
/-- At every tilt and barrier, the number of good lower exits is jointly measurable in the
starting point and the field. -/
theorem measurable_goodLowerExitProgeny (ρ L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField => goodLowerExitProgeny ρ L p.1 p.2) := by
  unfold goodLowerExitProgeny
  convert measurable_tsum_card_filteredGeneration
    (fun (p : ℝ × ReproductionField) (u : Address) =>
      ((∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0) ∧ GoodSiblingPath ρ L p.1 p.2 u) (fun u =>
    (measurableSet_boxPredicate L u).inter (measurableSet_goodSiblingPath ρ L u))
/-- At every tilt and barrier, the number of bad lower exits is jointly measurable in the
starting point and the field. -/
theorem measurable_badLowerExitProgeny (ρ L : ℝ) :
    Measurable (fun p : ℝ × ReproductionField => badLowerExitProgeny ρ L p.1 p.2) := by
  unfold badLowerExitProgeny
  convert measurable_tsum_card_filteredGeneration
    (fun (p : ℝ × ReproductionField) (u : Address) =>
      ((∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0) ∧ ¬GoodSiblingPath ρ L p.1 p.2 u) (fun u =>
    (measurableSet_boxPredicate L u).inter (measurableSet_goodSiblingPath ρ L u).compl)


private def FirstNegativeAt (x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧ position x ω u < 0

private def firstNegativeGeneration (x : ℝ) (ω : ReproductionField) (n : ℕ) :
    Finset Address := open scoped Classical in
  (generation (tree ω) n).filter (fun u => FirstNegativeAt x ω u)

private theorem generation_cons_iff (ω : ReproductionField) (j : ℕ) (u : Address) (n : ℕ) :
    j :: u ∈ generation (tree ω) (n + 1) ↔
      (1 ≤ j ∧ j ≤ (ω []).1) ∧ u ∈ generation (tree (subfield ω j)) n := by
  rw [mem_generation, mem_generation]
  constructor
  · rintro ⟨⟨hj1, hjdeg, hpresent⟩, hlen⟩
    have hchild : child (tree ω) j = tree (subfield ω j) :=
      child_tree_eq ω ⟨hj1, by simpa only [degree_tree] using hjdeg⟩
    refine ⟨⟨hj1, by simpa only [degree_tree] using hjdeg⟩, ?_, by simpa using hlen⟩
    rwa [← hchild]
  · rintro ⟨⟨hj1, hjdeg⟩, hpresent, hlen⟩
    have hchild : child (tree ω) j = tree (subfield ω j) :=
      child_tree_eq ω ⟨hj1, by simpa only [degree_tree] using hjdeg⟩
    refine ⟨⟨hj1, by simpa only [degree_tree] using hjdeg, ?_⟩, by simpa using hlen⟩
    rwa [hchild]

private theorem survivesAt_cons (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    SurvivesAt x ω (j :: u) ↔ 0 ≤ x ∧
      SurvivesAt (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  constructor
  · intro h
    have hx := h ⟨0, by simp⟩
    refine ⟨by simpa using hx, fun k => ?_⟩
    have hk := h ⟨k.val + 1, by simp only [List.length_cons]; omega⟩
    simpa only [List.take_succ_cons, position_cons] using hk
  · rintro ⟨hx, hs⟩ k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hx
    · simpa only [Fin.val_succ, List.take_succ_cons, position_cons] using hs k

private theorem firstNegativeAt_cons (x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    FirstNegativeAt x ω (j :: u) ↔ 0 ≤ x ∧
      FirstNegativeAt (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  constructor
  · rintro ⟨hanc, hneg⟩
    have hx := hanc 0 (by simp)
    refine ⟨by simpa using hx, ?_, ?_⟩
    · intro k hk
      have h := hanc (k + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.take_succ_cons, position_cons] using h
    · simpa only [position_cons] using hneg
  · rintro ⟨hx, hanc, hneg⟩
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hx
      | succ k =>
        have h := hanc k (by simp only [List.length_cons] at hk; omega)
        simpa only [List.take_succ_cons, position_cons] using h
    · simpa only [position_cons] using hneg

private theorem survivingGeneration_succ_of_binary {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) (hbin : (ω []).1 = 2) (n : ℕ) :
    survivingGeneration x ω (n + 1) = (Finset.range 2).biUnion fun j =>
      (survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
        (List.cons (j + 1)) := by
  classical
  ext w
  cases w with
  | nil =>
    constructor
    · intro h
      have hlen := ((mem_generation (tree ω) (n + 1) []).mp
        ((mem_survivingGeneration x ω (n + 1) []).mp h).1).2
      simp at hlen
    · intro h
      obtain ⟨j, hj, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v, hv, heq'⟩ := Finset.mem_image.mp himage
      simp at heq'
  | cons j v =>
    constructor
    · intro h
      have hg := ((mem_survivingGeneration x ω (n + 1) (j :: v)).mp h).1
      have hs := ((mem_survivingGeneration x ω (n + 1) (j :: v)).mp h).2
      rw [generation_cons_iff] at hg
      rw [survivesAt_cons] at hs
      have hj : j = 1 ∨ j = 2 := by
        rw [hbin] at hg
        omega
      rcases hj with rfl | rfl
      · refine Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_image.mpr ?_⟩
        exact ⟨v, (mem_survivingGeneration _ _ _ _).mpr ⟨hg.2, hs.2⟩, rfl⟩
      · refine Finset.mem_biUnion.mpr ⟨1, by simp, Finset.mem_image.mpr ?_⟩
        exact ⟨v, (mem_survivingGeneration _ _ _ _).mpr ⟨hg.2, hs.2⟩, rfl⟩
    · intro h
      obtain ⟨k, hk, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp himage
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      have hv := (mem_survivingGeneration _ _ _ _).mp hv'
      apply (mem_survivingGeneration _ _ _ _).mpr
      refine ⟨?_, (survivesAt_cons _ _ _ _).mpr ⟨hx, hv.2⟩⟩
      rw [generation_cons_iff]
      refine ⟨⟨?_, ?_⟩, hv.1⟩
      · omega
      · rw [hbin]
        exact Finset.mem_range.mp hk

private theorem firstNegativeGeneration_succ_of_binary {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) (hbin : (ω []).1 = 2) (n : ℕ) :
    firstNegativeGeneration x ω (n + 1) = (Finset.range 2).biUnion fun j =>
      (firstNegativeGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).image
        (List.cons (j + 1)) := by
  classical
  ext w
  cases w with
  | nil =>
    constructor
    · intro h
      have hlen := ((mem_generation (tree ω) (n + 1) []).mp
        (Finset.mem_filter.mp h).1).2
      simp at hlen
    · intro h
      obtain ⟨j, hj, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v, hv, heq'⟩ := Finset.mem_image.mp himage
      simp at heq'
  | cons j v =>
    constructor
    · intro h
      have hg := (Finset.mem_filter.mp h).1
      have hs := (Finset.mem_filter.mp h).2
      rw [generation_cons_iff] at hg
      rw [firstNegativeAt_cons] at hs
      have hj : j = 1 ∨ j = 2 := by
        rw [hbin] at hg
        omega
      rcases hj with rfl | rfl
      · refine Finset.mem_biUnion.mpr ⟨0, by simp, Finset.mem_image.mpr ?_⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hg.2, hs.2⟩, rfl⟩
      · refine Finset.mem_biUnion.mpr ⟨1, by simp, Finset.mem_image.mpr ?_⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hg.2, hs.2⟩, rfl⟩
    · intro h
      obtain ⟨k, hk, himage⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp himage
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      have hv := Finset.mem_filter.mp hv'
      apply Finset.mem_filter.mpr
      refine ⟨?_, (firstNegativeAt_cons _ _ _ _).mpr ⟨hx, hv.2⟩⟩
      rw [generation_cons_iff]
      refine ⟨⟨?_, ?_⟩, hv.1⟩
      · omega
      · rw [hbin]
        exact Finset.mem_range.mp hk

private theorem card_biUnion_cons_two (s : ℕ → Finset Address) :
    ((Finset.range 2).biUnion fun j => (s j).image (List.cons (j + 1))).card =
      (s 0).card + (s 1).card := by
  classical
  rw [Finset.card_biUnion]
  · have himage (j : ℕ) : ((s j).image (List.cons (j + 1))).card = (s j).card :=
      Finset.card_image_of_injective _ (fun a b h => (List.cons.inj h).2)
    simp [Finset.sum_range_succ, himage]
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)

private theorem firstNegativeProgeny_eq_tsum (x : ℝ) (ω : ReproductionField) :
    firstNegativeProgeny x ω =
      ∑' n : ℕ, ((firstNegativeGeneration x ω n).card : ℝ≥0∞) := by
  unfold firstNegativeProgeny firstNegativeGeneration FirstNegativeAt
  apply tsum_congr
  intro n
  apply congrArg (fun s : Finset Address => (s.card : ℝ≥0∞))
  ext u
  simp

private theorem totalSurvivingProgeny_eq_two_children {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) (hbin : (ω []).1 = 2) :
    totalSurvivingProgeny x ω =
      1 + totalSurvivingProgeny (x + (ω []).2 0) (subfield ω 1) +
        totalSurvivingProgeny (x + (ω []).2 1) (subfield ω 2) := by
  classical
  unfold totalSurvivingProgeny
  let f : ℕ → ℝ≥0∞ := fun n => ((survivingGeneration x ω n).card : ℝ≥0∞)
  let g : ℕ → ℕ → ℝ≥0∞ := fun j n =>
    ((survivingGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).card : ℝ≥0∞)
  calc
    _ = f 0 + ∑' n : ℕ, f (n + 1) := by
      have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
      simpa only [Finset.sum_range_one, Nat.zero_add] using h
    _ = 1 + ∑' n : ℕ, (g 0 n + g 1 n) := by
      congr 1
      · simp [f, survivingGeneration_zero, hx]
      · apply tsum_congr
        intro n
        simp only [f, g]
        rw [survivingGeneration_succ_of_binary hx hbin n,
          card_biUnion_cons_two, Nat.cast_add]
    _ = 1 + ((∑' n : ℕ, g 0 n) + ∑' n : ℕ, g 1 n) := by
      rw [ENNReal.tsum_add]
    _ = _ := by simp only [g, add_assoc]

private theorem firstNegativeProgeny_eq_two_children {x : ℝ} {ω : ReproductionField}
    (hx : 0 ≤ x) (hbin : (ω []).1 = 2) :
    firstNegativeProgeny x ω =
      firstNegativeProgeny (x + (ω []).2 0) (subfield ω 1) +
        firstNegativeProgeny (x + (ω []).2 1) (subfield ω 2) := by
  classical
  simp only [firstNegativeProgeny_eq_tsum]
  let f : ℕ → ℝ≥0∞ := fun n => ((firstNegativeGeneration x ω n).card : ℝ≥0∞)
  let g : ℕ → ℕ → ℝ≥0∞ := fun j n =>
    ((firstNegativeGeneration (x + (ω []).2 j) (subfield ω (j + 1)) n).card : ℝ≥0∞)
  calc
    _ = f 0 + ∑' n : ℕ, f (n + 1) := by
      have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
      simpa only [Finset.sum_range_one, Nat.zero_add] using h
    _ = ∑' n : ℕ, (g 0 n + g 1 n) := by
      have hzero : f 0 = 0 := by
        have hgen : firstNegativeGeneration x ω 0 = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro u hu
          have hu0 : u = [] := by
            simpa [firstNegativeGeneration, generation] using (Finset.mem_filter.mp hu).1
          subst u
          have hneg := (Finset.mem_filter.mp hu).2.2
          exact (not_lt_of_ge hx) (by simpa using hneg)
        simp only [f, hgen, Finset.card_empty, Nat.cast_zero]
      rw [hzero, zero_add]
      apply tsum_congr
      intro n
      simp only [f, g]
      rw [firstNegativeGeneration_succ_of_binary hx hbin n,
        card_biUnion_cons_two, Nat.cast_add]
    _ = _ := ENNReal.tsum_add

/-- A negative starting position has no surviving progeny. -/
theorem totalSurvivingProgeny_eq_zero_of_neg {x : ℝ} {ω : ReproductionField}
    (hx : x < 0) : totalSurvivingProgeny x ω = 0 := by
  classical
  unfold totalSurvivingProgeny
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  have hgen : survivingGeneration x ω n = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hs := ((mem_survivingGeneration x ω n u).mp hu).2
    have h0 := hs ⟨0, by simp⟩
    exact (not_le_of_gt hx) (by simpa using h0)
  simp only [hgen, Finset.card_empty, Nat.cast_zero]

/-- A negative starting position is itself the unique first negative particle. -/
theorem firstNegativeProgeny_eq_one_of_neg {x : ℝ} {ω : ReproductionField}
    (hx : x < 0) : firstNegativeProgeny x ω = 1 := by
  classical
  rw [firstNegativeProgeny_eq_tsum]
  let f : ℕ → ℝ≥0∞ := fun n => ((firstNegativeGeneration x ω n).card : ℝ≥0∞)
  have hzero : f 0 = 1 := by
    have hgen : firstNegativeGeneration x ω 0 = {[]} := by
      ext u
      constructor
      · intro hu
        simpa [firstNegativeGeneration, generation] using (Finset.mem_filter.mp hu).1
      · intro hu
        have hu0 : u = [] := by simpa using hu
        subst u
        exact Finset.mem_filter.mpr ⟨by simp [generation], by simp [FirstNegativeAt, hx]⟩
    simp only [f, hgen, Finset.card_singleton, Nat.cast_one]
  have hsucc (n : ℕ) : f (n + 1) = 0 := by
    have hgen : firstNegativeGeneration x ω (n + 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hmem := Finset.mem_filter.mp hu
      have hlen := ((mem_generation (tree ω) (n + 1) u).mp hmem.1).2
      have h0 := hmem.2.1 0 (by omega)
      exact (not_le_of_gt hx) (by simpa using h0)
    simp only [f, hgen, Finset.card_empty, Nat.cast_zero]
  calc
    _ = f 0 + ∑' n : ℕ, f (n + 1) := by
      have h := (ENNReal.summable.sum_add_tsum_nat_add' (f := f) (k := 1)).symm
      simpa only [Finset.sum_range_one, Nat.zero_add] using h
    _ = 1 := by simp [hzero, hsucc]

private theorem binary_identity_aux (N : ℕ) (x : ℝ) (ω : ReproductionField)
    (hbin : ∀ u, (ω u).1 = 2) (hfin : totalSurvivingProgeny x ω ≠ ⊤)
    (hN : ⌊(totalSurvivingProgeny x ω).toReal⌋₊ = N) :
    firstNegativeProgeny x ω = totalSurvivingProgeny x ω + 1 := by
  induction N using Nat.strong_induction_on generalizing x ω with
  | h N ih =>
    by_cases hx : 0 ≤ x
    · let Z := totalSurvivingProgeny x ω
      let Z0 := totalSurvivingProgeny (x + (ω []).2 0) (subfield ω 1)
      let Z1 := totalSurvivingProgeny (x + (ω []).2 1) (subfield ω 2)
      have hZ : Z = 1 + Z0 + Z1 := totalSurvivingProgeny_eq_two_children hx (hbin [])
      have hF : firstNegativeProgeny x ω =
          firstNegativeProgeny (x + (ω []).2 0) (subfield ω 1) +
            firstNegativeProgeny (x + (ω []).2 1) (subfield ω 2) :=
        firstNegativeProgeny_eq_two_children hx (hbin [])
      have hfin01 : 1 + Z0 + Z1 ≠ ⊤ := by rwa [← hZ]
      have hfin0 : Z0 ≠ ⊤ := (ENNReal.add_ne_top.mp
        (ENNReal.add_ne_top.mp hfin01).1).2
      have hfin1 : Z1 ≠ ⊤ := (ENNReal.add_ne_top.mp hfin01).2
      have hZreal := congrArg ENNReal.toReal hZ
      rw [ENNReal.toReal_add (a := 1 + Z0) (b := Z1)
        (ENNReal.add_ne_top.mp hfin01).1 hfin1,
        ENNReal.toReal_add (a := 1) (b := Z0) ENNReal.one_ne_top hfin0,
        ENNReal.toReal_one] at hZreal
      have hreal0 : Z0.toReal + 1 ≤ Z.toReal := by
        rw [hZreal]
        linarith [ENNReal.toReal_nonneg (a := Z1)]
      have hreal1 : Z1.toReal + 1 ≤ Z.toReal := by
        rw [hZreal]
        linarith [ENNReal.toReal_nonneg (a := Z0)]
      have hlt0 : ⌊Z0.toReal⌋₊ < N := by
        have hfloor : ⌊Z0.toReal⌋₊ + 1 ≤ ⌊Z.toReal⌋₊ := by
          rw [← Nat.floor_add_one ENNReal.toReal_nonneg]
          exact Nat.floor_mono hreal0
        change ⌊Z.toReal⌋₊ = N at hN
        omega
      have hlt1 : ⌊Z1.toReal⌋₊ < N := by
        have hfloor : ⌊Z1.toReal⌋₊ + 1 ≤ ⌊Z.toReal⌋₊ := by
          rw [← Nat.floor_add_one ENNReal.toReal_nonneg]
          exact Nat.floor_mono hreal1
        change ⌊Z.toReal⌋₊ = N at hN
        omega
      have hbin0 : ∀ u, ((subfield ω 1) u).1 = 2 := fun u => hbin (1 :: u)
      have hbin1 : ∀ u, ((subfield ω 2) u).1 = 2 := fun u => hbin (2 :: u)
      have ih0 := ih ⌊Z0.toReal⌋₊ hlt0 (x + (ω []).2 0) (subfield ω 1)
        hbin0 hfin0 rfl
      have ih1 := ih ⌊Z1.toReal⌋₊ hlt1 (x + (ω []).2 1) (subfield ω 2)
        hbin1 hfin1 rfl
      rw [hF, ih0, ih1]
      change _ = Z + 1
      rw [hZ]
      ac_rfl
    · have hxneg : x < 0 := lt_of_not_ge hx
      rw [firstNegativeProgeny_eq_one_of_neg hxneg, totalSurvivingProgeny_eq_zero_of_neg hxneg]
      simp

open CriticalProgenyMoments (generation_take)

private theorem not_absorbed_mem {L x : ℝ} {ω : ReproductionField}
    (h : absorbedAtLevel L x ω = 0) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) :
    ¬((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
      L < position x ω u) := by
  classical
  intro hmem
  unfold absorbedAtLevel at h
  have hzero := (ENNReal.tsum_eq_zero.mp h) n
  have hcard : ((generation (tree ω) n).filter (fun v =>
      (∀ k < v.length, position x ω (v.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω v)).card = 0 := by
    exact_mod_cast hzero
  have hempty := Finset.card_eq_zero.mp hcard
  have humem : u ∈ (generation (tree ω) n).filter (fun v =>
      (∀ k < v.length, position x ω (v.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω v) := Finset.mem_filter.mpr ⟨hu, hmem⟩
  rw [hempty] at humem
  simp at humem

/-! ## Count identities -/
/-- The sibling test partitions the lower exits into good and bad ones, for every tilt, barrier,
start and field. -/
theorem lowerExitProgeny_eq_good_add_bad (ρ L x : ℝ) (ω : ReproductionField) :
    lowerExitProgeny L x ω = goodLowerExitProgeny ρ L x ω + badLowerExitProgeny ρ L x ω := by
  classical
  unfold lowerExitProgeny goodLowerExitProgeny badLowerExitProgeny
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← Nat.cast_add]
  congr 1
  let s := generation (tree ω) n
  let P : Address → Prop := fun u =>
    (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0
  let Q : Address → Prop := fun u => GoodSiblingPath ρ L x ω u
  change (s.filter P).card = (s.filter (fun u => P u ∧ Q u)).card +
    (s.filter (fun u => P u ∧ ¬Q u)).card
  rw [show (s.filter (fun u => P u ∧ Q u)) = (s.filter P).filter Q by
      ext u; simp [and_assoc],
    show (s.filter (fun u => P u ∧ ¬Q u)) = (s.filter P).filter (fun u => ¬Q u) by
      ext u; simp [and_assoc]]
  exact (Finset.card_filter_add_card_filter_not (s := s.filter P) (p := Q)).symm

/-- Without any particle absorbed at level `L`, every first strict lower exit leaves the box
`[0, L]` through `0`, so `#𝓛[0] = Z[0, L]`. -/
theorem firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit {L x : ℝ}
    {ω : ReproductionField} (h : absorbedAtLevel L x ω = 0) :
    firstNegativeProgeny x ω = lowerExitProgeny L x ω := by
  classical
  have hle (u : Address) (hu : u ∈ generation (tree ω) u.length)
      (hnonneg : ∀ k < u.length, 0 ≤ position x ω (u.take k)) :
      ∀ k < u.length, position x ω (u.take k) ≤ L := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      apply le_of_not_gt
      intro hL
      apply not_absorbed_mem h (generation_take hu hk.le)
      refine ⟨?_, hL⟩
      intro j hj
      have hjk : j < k := by
        simpa [List.length_take, Nat.min_eq_left hk.le] using hj
      simpa only [List.take_take, Nat.min_eq_left hjk.le, Set.mem_Icc] using
        (⟨hnonneg j (hjk.trans hk), ih j hjk (hjk.trans hk)⟩ :
          position x ω (u.take j) ∈ Set.Icc 0 L)
  unfold firstNegativeProgeny lowerExitProgeny
  apply tsum_congr
  intro n
  congr 1
  have heq : (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, 0 ≤ position x ω (u.take k)) ∧ position x ω u < 0) =
      (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
          position x ω u < 0) := by
    ext u
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hu, hnonneg, hneg⟩
      have hulen : u ∈ generation (tree ω) u.length := by
        rw [mem_generation] at hu ⊢
        exact ⟨hu.1, rfl⟩
      exact ⟨hu, fun k hk => ⟨hnonneg k hk, hle u hulen hnonneg k hk⟩, hneg⟩
    · rintro ⟨hu, hbox, hneg⟩
      exact ⟨hu, fun k hk => (hbox k hk).1, hneg⟩
  rw [heq]


/-- In a binary field with finitely many survivors, the survivors are the internal vertices and
the first strict lower exits the leaves of a full binary tree, so `#𝓛[0] = Z + 1`: the case
`ν ≡ 2` of the identity `#𝓛[0] = 1 + Σ_{u surviving} (ν(u) - 1)` in
[AidekonHuZindy2013], proof of Lemma 2. A negative start gives `1 = 0 + 1`. -/
theorem firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary {x : ℝ}
    {ω : ReproductionField} (hbin : ∀ u, (ω u).1 = 2)
    (hfin : totalSurvivingProgeny x ω ≠ ⊤) :
    firstNegativeProgeny x ω = totalSurvivingProgeny x ω + 1 := by
  exact binary_identity_aux _ x ω hbin hfin rfl

/-! ## Two-barrier moment estimates for the critical binary model -/

open scoped Classical in
private theorem upperTestedGeneration (L x : ℝ) (ω : ReproductionField) (n : ℕ) :
    CriticalProgenyMoments.testedGeneration ω
        (CriticalProgenyMoments.ExitAt (Set.Icc 0 L) (Set.Ioi L) (fun _ _ _ => True) x ω) n =
      (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u) := by
  ext u
  simp [CriticalProgenyMoments.testedGeneration, CriticalProgenyMoments.ExitAt]

open scoped Classical in
private theorem lowerTestedGeneration (L x : ℝ) (ω : ReproductionField) (n : ℕ) :
    CriticalProgenyMoments.testedGeneration ω
        (CriticalProgenyMoments.ExitAt (Set.Icc 0 L) (Set.Iio 0) (fun _ _ _ => True) x ω) n =
      (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) := by
  ext u
  simp [CriticalProgenyMoments.testedGeneration, CriticalProgenyMoments.ExitAt]

private theorem criticalFieldLaw_eq :
    CriticalProgenyMoments.P = fieldLaw sharedShiftCriticalBinaryLaw := rfl

/-- Upper exits of the critical binary walk: with `ρ⋆ = sharedShiftCriticalTilt 2`, uniformly in
barriers with `1 ≤ ρ⋆ L` and starts `0 ≤ x ≤ L`,
`E_x H(L) ≤ C (1 + ρ⋆ x) e^{ρ⋆ (x - L)} / (ρ⋆ L)` [Kortchemski2013], §4;
[AidekonHuZindy2013], Prop. 3 and (4.12). -/
theorem absorbedAtLevel_expectation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L x : ℝ, 1 ≤ sharedShiftCriticalTilt 2 * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, absorbedAtLevel L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt 2 * x) *
          Real.exp (sharedShiftCriticalTilt 2 * (x - L)) / (sharedShiftCriticalTilt 2 * L)) := by
  refine ⟨1, zero_lt_one, fun L x hL hx hxL => ?_⟩
  have hm (n : ℕ) : Measurable (fun p : ℝ × ReproductionField =>
      CriticalProgenyMoments.exitCount (Set.Icc 0 L) (Set.Ioi L)
        (fun _ _ _ => True) n p.1 p.2) := by
    classical
    unfold CriticalProgenyMoments.exitCount
    apply Finset.measurable_fun_sum
    intro k _
    simp_rw [upperTestedGeneration]
    convert measurable_card_filteredGeneration
        (fun p u => (∀ j < u.length, position p.1 p.2 (u.take j) ∈ Set.Icc 0 L) ∧
          L < position p.1 p.2 u) (measurableSet_upperBoxPredicate L) k using 1
    funext p
    apply congrArg (fun Z : Finset Address => (Z.card : ℝ≥0∞))
    ext u
    simp only [Finset.mem_filter]
  simpa only [absorbedAtLevel, upperTestedGeneration, criticalFieldLaw_eq, one_mul] using
      CriticalProgenyMoments.upper_exit_bound ⟨hx, hxL⟩ hL hm

private theorem measurable_lowerCount (L : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField =>
      CriticalProgenyMoments.exitCount (Set.Icc 0 L) (Set.Iio 0)
        (fun _ _ _ => True) n p.1 p.2) := by
  classical
  unfold CriticalProgenyMoments.exitCount
  apply Finset.measurable_fun_sum
  intro k _
  simp_rw [lowerTestedGeneration]
  convert measurable_card_filteredGeneration
      (fun p u => (∀ j < u.length, position p.1 p.2 (u.take j) ∈ Set.Icc 0 L) ∧
        position p.1 p.2 u < 0) (measurableSet_boxPredicate L) k using 1
  funext p
  apply congrArg (fun Z : Finset Address => (Z.card : ℝ≥0∞))
  ext u
  simp only [Finset.mem_filter]

private theorem badExitAt_iff {L x : ℝ} {ω : ReproductionField} {u : Address} :
    CriticalProgenyMoments.BadExitAt (Set.Icc 0 L) (Set.Iio 0)
        (CriticalProgenyMoments.goodEdge L) x ω u ↔
      ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) ∧
        ¬GoodSiblingPath (sharedShiftCriticalTilt 2) L x ω u := by
  unfold CriticalProgenyMoments.BadExitAt CriticalProgenyMoments.ExitAt
  simp only [CriticalProgenyMoments.goodEdge, Set.mem_Iio, implies_true, and_true,
    GoodSiblingPath]
  tauto

open scoped Classical in
private theorem badTestedGeneration (L x : ℝ) (ω : ReproductionField) (n : ℕ) :
    CriticalProgenyMoments.testedGeneration ω
        (CriticalProgenyMoments.BadExitAt (Set.Icc 0 L) (Set.Iio 0)
          (CriticalProgenyMoments.goodEdge L) x ω) n =
      (generation (tree ω) n).filter (fun u =>
        ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ position x ω u < 0) ∧
          ¬GoodSiblingPath (sharedShiftCriticalTilt 2) L x ω u) := by
  ext u
  simp only [CriticalProgenyMoments.testedGeneration, Finset.mem_filter, badExitAt_iff]

private theorem measurableSet_goodEdge (L x : ℝ) (j : ℕ) :
    MeasurableSet {r | CriticalProgenyMoments.goodEdge L x r j} := by
  let f : Reproduction → ℝ × ReproductionField := fun r => (x, fun _ => r)
  have hm : Measurable f := by fun_prop
  convert (measurableSet_goodSiblingPath (sharedShiftCriticalTilt 2) L [j]).preimage hm using 1
  ext r
  change CriticalProgenyMoments.goodEdge L x r j ↔
    GoodSiblingPath (sharedShiftCriticalTilt 2) L x (fun _ => r) [j]
  constructor
  · intro h k
    have hk : k = 0 := Fin.eq_zero k
    subst k
    exact h
  · exact fun h => h 0

/-- Bad lower exits of the critical binary walk: with `ρ⋆ = sharedShiftCriticalTilt 2`, uniformly
in barriers with `1 ≤ ρ⋆ L` and starts `0 ≤ x ≤ L`,
`E_x Z_b[0, L] ≤ C ((1 + ρ⋆ x) e^{ρ⋆ x} / (ρ⋆ L)² + e^{ρ⋆ x - c ρ⋆ L})`
[Kortchemski2013], §4; [AidekonHuZindy2013], Lemma 13, (7.3). -/
theorem badLowerExitProgeny_expectation_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L x : ℝ, 1 ≤ sharedShiftCriticalTilt 2 * L → 0 ≤ x →
      x ≤ L →
      (∫⁻ ω, badLowerExitProgeny (sharedShiftCriticalTilt 2) L x ω
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ENNReal.ofReal (C * ((1 + sharedShiftCriticalTilt 2 * x) *
          Real.exp (sharedShiftCriticalTilt 2 * x) / (sharedShiftCriticalTilt 2 * L) ^ 2 +
          Real.exp (sharedShiftCriticalTilt 2 * x - c * (sharedShiftCriticalTilt 2 * L)))) := by
  obtain ⟨C, hC, h⟩ := CriticalProgenyMoments.bad_exit_bound measurable_lowerCount
    (fun L n => by
      classical
      unfold CriticalProgenyMoments.badExitCount
      apply Finset.measurable_fun_sum
      intro k _
      simp_rw [badTestedGeneration]
      convert measurable_card_filteredGeneration
          (fun p u => ((∀ j < u.length, position p.1 p.2 (u.take j) ∈ Set.Icc 0 L) ∧
            position p.1 p.2 u < 0) ∧ ¬GoodSiblingPath (sharedShiftCriticalTilt 2) L p.1 p.2 u)
          (fun u => (measurableSet_boxPredicate L u).inter
            (measurableSet_goodSiblingPath (sharedShiftCriticalTilt 2) L u).compl) k using 1
      funext p
      apply congrArg (fun Z : Finset Address => (Z.card : ℝ≥0∞))
      ext u
      simp only [Finset.mem_filter])
    measurableSet_goodEdge
  refine ⟨C, 1, hC, zero_lt_one, fun L x hL hx hxL => ?_⟩
  have hb := h L x hL ⟨hx, hxL⟩
  simp_rw [badTestedGeneration, criticalFieldLaw_eq] at hb
  unfold badLowerExitProgeny
  refine hb.trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * ((1 + sharedShiftCriticalTilt 2 * x) * Real.exp (sharedShiftCriticalTilt 2 * x) /
      (sharedShiftCriticalTilt 2 * L) ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_nonneg _)) hC.le

/-- Good lower exits of the critical binary walk: with `ρ⋆ = sharedShiftCriticalTilt 2`,
uniformly in barriers with `1 ≤ ρ⋆ L` and starts `0 ≤ x ≤ L`,
`E_x Z_g[0, L]² ≤ C (1 + ρ⋆ x) e^{ρ⋆ x + ρ⋆ L} / (ρ⋆ L)³` [Kortchemski2013], §4;
[AidekonHuZindy2013], Lemma 14. -/
theorem goodLowerExitProgeny_sq_expectation_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L x : ℝ, 1 ≤ sharedShiftCriticalTilt 2 * L → 0 ≤ x → x ≤ L →
      (∫⁻ ω, goodLowerExitProgeny (sharedShiftCriticalTilt 2) L x ω ^ 2
          ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
        ENNReal.ofReal (C * (1 + sharedShiftCriticalTilt 2 * x) *
          Real.exp (sharedShiftCriticalTilt 2 * x + sharedShiftCriticalTilt 2 * L) /
            (sharedShiftCriticalTilt 2 * L) ^ 3) := by
  obtain ⟨C, hC, h⟩ := CriticalProgenyMoments.lower_exit_sq_bound measurable_lowerCount
  refine ⟨C, hC, fun L x hL hx hxL => ?_⟩
  refine (lintegral_mono (g := fun ω => lowerExitProgeny L x ω ^ 2) fun ω => ?_).trans ?_
  · apply pow_le_pow_left' _ 2
    rw [lowerExitProgeny_eq_good_add_bad (sharedShiftCriticalTilt 2) L x ω]
    exact le_self_add
  · simpa only [lowerExitProgeny, lowerTestedGeneration, criticalFieldLaw_eq] using
      h L x hL ⟨hx, hxL⟩

/-! ## Finiteness and tail of the total surviving progeny -/

/-- At the critical rate, the binary branching random walk killed below zero has finitely many
survivors almost surely, from every real start [Kortchemski2013], proof of Proposition 3. The
source argues from start `0`; shifting the start does not change the argument, and a negative
start has no survivor. -/
theorem ae_totalSurvivingProgeny_ne_top (x : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, totalSurvivingProgeny x ω ≠ ⊤ := by
  exact CriticalProgenyMoments.ae_totalSurvivingProgenyAux_ne_top x

/-- Uniform critical tail of the total surviving progeny for the binary model: one constant `C`
gives `P_x(Z > n) ≤ C (x + 1) e^{ρ⋆ x} / (n (log n)²)` for every `x ≥ 0` and `n ≥ 2`, with
`ρ⋆ = sharedShiftCriticalTilt 2` [Kortchemski2013], Proposition 10 (i). The case `n = 1` is handled
separately by `critical_binary_progeny_tail_one`. -/
theorem critical_binary_progeny_tail_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 2 ≤ n →
      fieldLaw sharedShiftCriticalBinaryLaw {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
        ENNReal.ofReal (C * (x + 1) * Real.exp (sharedShiftCriticalTilt 2 * x) /
          (n * Real.log n ^ 2)) := by
  obtain ⟨C₁, h₁, H⟩ := absorbedAtLevel_expectation_le
  obtain ⟨C₂, c, h₂, hc, B⟩ := badLowerExitProgeny_expectation_le
  obtain ⟨C₃, h₃, G⟩ := goodLowerExitProgeny_sq_expectation_le
  have hH (L x : ℝ) : Measurable (fun ω => absorbedAtLevel L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_absorbedAtLevel L).comp hm
  have hB (L x : ℝ) : Measurable (fun ω =>
      badLowerExitProgeny (sharedShiftCriticalTilt 2) L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_badLowerExitProgeny (sharedShiftCriticalTilt 2) L).comp hm
  have hG (L x : ℝ) : Measurable (fun ω =>
      goodLowerExitProgeny (sharedShiftCriticalTilt 2) L x ω) := by
    have hm : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_goodLowerExitProgeny (sharedShiftCriticalTilt 2) L).comp hm
  refine CriticalProgenyMoments.tail_le_from_moments (fieldLaw sharedShiftCriticalBinaryLaw)
    totalSurvivingProgeny absorbedAtLevel (badLowerExitProgeny (sharedShiftCriticalTilt 2))
    (goodLowerExitProgeny (sharedShiftCriticalTilt 2)) hH hB hG
    (fun L x ω h => ?_) (fun L x => ?_) h₁ h₂ h₃ hc H B G
  · unfold absorbedAtLevel at h ⊢
    exact CriticalProgenyMoments.one_le_tsum_natCast_of_ne_zero h
  · have hbin : ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ω u).1 = 2 :=
      CriticalProgenyMoments.ae_binary
    filter_upwards [hbin, ae_totalSurvivingProgeny_ne_top x] with ω hbin hfin hupper
    rw [← lowerExitProgeny_eq_good_add_bad, ←
      firstNegativeProgeny_eq_lowerExitProgeny_of_no_upper_exit hupper,
      firstNegativeProgeny_eq_totalSurvivingProgeny_add_one_of_binary hbin hfin]
    exact le_self_add

/-- The case `n = 1` of the critical binary tail, computed exactly by conditioning on the shared
root clock: `P_x(Z > 1) = 1 - e^{-2 λ_c x} / (1 + 2 λ_c)` for every `x ≥ 0`, with
`λ_c = sharedShiftCriticalRate 2`. -/
theorem critical_binary_progeny_tail_one {x : ℝ} (hx : 0 ≤ x) :
    fieldLaw sharedShiftCriticalBinaryLaw {ω | (1 : ℝ≥0∞) < totalSurvivingProgeny x ω} =
      ENNReal.ofReal (1 - Real.exp (-(2 * sharedShiftCriticalRate 2 * x)) /
        (1 + 2 * sharedShiftCriticalRate 2)) := by
  exact critical_binary_progeny_tail_one_aux hx
end BGW.BranchingRandomWalk
