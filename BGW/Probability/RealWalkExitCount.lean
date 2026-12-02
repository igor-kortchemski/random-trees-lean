/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RealWalkExits
public import BGW.Probability.RealWalkMaximal
public import BGW.Skorokhod.ExitPartition
public import BGW.Skorokhod.Tightness
public import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import BGW.Skorokhod.Separable
import BGW.Skorokhod.CompleteMetricCompleteness
import BGW.Skorokhod.MeasurableExtrema
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Order.Lattice

/-!
# Expected exit counts and close-pair probabilities

The expected number of restart exits is controlled by splitting exits according to their gap
from the previous exit.  Far exits inject into time blocks.  Close successive exits are charged
to the preceding exit by finite-prefix determination and fresh-start independence.

The resulting estimates control the modulus of the floor-step path and complement its exact
finite-dimensional increment law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

namespace BGW.Probability.RealWalk

private lemma index_le_exitTimes {M : ℕ} {r : ℝ} {ω : ℕ → ℝ} {j : ℕ}
    (hj : j ≤ M + 1) : j ≤ exitTimes M r ω j := by
  induction j with
  | zero => simp [exitTimes]
  | succ j ih =>
      by_cases hprev : exitTimes M r ω j ≤ M
      · have hlt := exitTimes_lt_succ hprev
        have hle := ih (by omega)
        omega
      · have hs : exitTimes M r ω (j + 1) = M + 1 := by
          simp [exitTimes, hprev]
        omega

private lemma exitTimes_lt_of_lt {M : ℕ} {r : ℝ} {ω : ℕ → ℝ} {i j : ℕ}
    (hij : i < j) (hj : exitTimes M r ω j ≤ M) :
    exitTimes M r ω i < exitTimes M r ω j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
      have hprev : exitTimes M r ω j ≤ M := by
        by_contra! hn
        simp [exitTimes, not_le_of_gt hn] at hj
      have hlast := exitTimes_lt_succ hprev
      by_cases hi : i = j
      · simpa [hi] using hlast
      · exact (ih (by omega) hprev).trans hlast

private lemma measurableSet_actualExit (M : ℕ) (r : ℝ) (j : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | 1 ≤ j ∧ exitTimes M r ω j ≤ M} := by
  by_cases hj : 1 ≤ j
  · simpa [hj] using measurableSet_le (measurable_exitTimes M r j) measurable_const
  · simp [hj]

private lemma integral_card_filter (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (P : ℕ → (ℕ → ℝ) → Prop)
    (d : ∀ ω, DecidablePred fun j => P j ω) (hP : ∀ j, MeasurableSet {ω | P j ω}) :
    ∫ ω, (((@Finset.filter ℕ (fun j => P j ω) (d ω) s).card : ℕ) : ℝ) ∂μ =
      ∑ j ∈ s, μ.real {ω | P j ω} := by
  classical
  have hpoint : (fun ω =>
      (((@Finset.filter ℕ (fun j => P j ω) (d ω) s).card : ℕ) : ℝ)) = fun ω =>
      ∑ j ∈ s, {ω' | P j ω'}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp [Set.indicator]
  rw [hpoint, integral_finsetSum s fun j _ => (integrable_const 1).indicator (hP j)]
  apply Finset.sum_congr rfl
  intro j hj
  exact integral_indicator_one (hP j)

private lemma integrable_card_filter (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (P : ℕ → (ℕ → ℝ) → Prop)
    (d : ∀ ω, DecidablePred fun j => P j ω) (hP : ∀ j, MeasurableSet {ω | P j ω}) :
    Integrable (fun ω =>
      (((@Finset.filter ℕ (fun j => P j ω) (d ω) s).card : ℕ) : ℝ)) μ := by
  classical
  have hpoint : (fun ω =>
      (((@Finset.filter ℕ (fun j => P j ω) (d ω) s).card : ℕ) : ℝ)) = fun ω =>
      ∑ j ∈ s, {ω' | P j ω'}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp [Set.indicator]
  rw [hpoint]
  exact integrable_finsetSum s fun j _ => (integrable_const 1).indicator (hP j)

private lemma integral_exitCount_eq_sum (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ) :
    ∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) =
      ∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real
          {ω | 1 ≤ j ∧ exitTimes M r ω j ≤ M} := by
  classical
  simpa only [exitCount, Finset.filter_congr_decidable] using
    (integral_card_filter (iidLaw ν : Measure (ℕ → ℝ)) (Finset.range (M + 1)) _
      (fun _ => inferInstance) (measurableSet_actualExit M r))

private noncomputable def closePairAt (M : ℕ) (r : ℝ) (l j : ℕ) :
    Set (ℕ → ℝ) := {ω | 1 ≤ j ∧ exitTimes M r ω (j + 1) ≤ M ∧
    exitTimes M r ω (j + 1) - exitTimes M r ω j ≤ l}

private lemma measurableSet_closePairAt (M : ℕ) (r : ℝ) (l j : ℕ) :
    MeasurableSet (closePairAt M r l j) := by
  by_cases hj : 1 ≤ j
  · have heq : closePairAt M r l j = {ω | exitTimes M r ω (j + 1) ≤ M} ∩
        {ω | exitTimes M r ω (j + 1) - exitTimes M r ω j ≤ l} := by
      ext ω
      simp [closePairAt, hj]
    rw [heq]
    exact (measurableSet_le (measurable_exitTimes M r (j + 1)) measurable_const).inter
      (measurableSet_le ((measurable_exitTimes M r (j + 1)).sub
        (measurable_exitTimes M r j)) measurable_const)
  · simp [closePairAt, hj, MeasurableSet.empty]

private noncomputable def shiftedPairAt (M : ℕ) (r : ℝ) (l j k : ℕ) :
    Set (ℕ → ℝ) := {ω | exitTimes M r ω j = k} ∩ shift k ⁻¹' maxExceed l r

private lemma measurableSet_shiftedPairAt (M : ℕ) (r : ℝ) (l j k : ℕ) (hk : k ≤ M) :
    MeasurableSet (shiftedPairAt M r l j k) := by
  obtain ⟨A, hA, heq⟩ := exists_prefixSet_exitTimes M r j k hk
  rw [shiftedPairAt, heq]
  exact (measurable_prefixVec k hA).inter
    (measurable_shift k (measurableSet_maxExceed l r))

private lemma measureReal_shiftedPairAt (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ)
    (l j k : ℕ) (hk : k ≤ M) :
    (iidLaw ν : Measure (ℕ → ℝ)).real (shiftedPairAt M r l j k) =
      (iidLaw ν : Measure (ℕ → ℝ)).real {ω | exitTimes M r ω j = k} *
        maxTail ν l r := by
  obtain ⟨A, hA, heq⟩ := exists_prefixSet_exitTimes M r j k hk
  rw [shiftedPairAt, heq]
  simp only [measureReal_def, measure_prefix_inter_shift ν k hA
    (measurableSet_maxExceed l r), ENNReal.toReal_mul, maxTail]

private lemma nextExit_exceed {M : ℕ} {r : ℝ} {ω : ℕ → ℝ} {a : ℕ}
    (h : nextExit M r ω a ≤ M) :
    r < |partialSum ω (nextExit M r ω a) - partialSum ω a| := by
  classical
  unfold nextExit at h ⊢
  split_ifs at h ⊢ with hex
  · exact (Nat.find_spec hex).2.2
  · omega

private lemma closePairAt_subset_iUnion (M : ℕ) (r : ℝ) (l j : ℕ) :
    closePairAt M r l j ⊆ ⋃ k ∈ Finset.range (M + 1), shiftedPairAt M r l j k := by
  intro ω hω
  rcases hω with ⟨hj, hnext, hgap⟩
  have hk : exitTimes M r ω j ≤ M := by
    by_contra! hn
    simp [exitTimes, not_le_of_gt hn] at hnext
  have hshift := exitTimes_succ_eq_shift hk (rfl : exitTimes M r ω j = exitTimes M r ω j)
  let i := nextExit (M - exitTimes M r ω j) r (shift (exitTimes M r ω j) ω) 0
  have hiM : i ≤ M - exitTimes M r ω j := by
    dsimp [i]
    omega
  have hi : i ≤ l := by
    dsimp [i]
    omega
  have hex := nextExit_exceed hiM
  apply Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨rfl, ?_⟩
  refine ⟨i, hi, ?_⟩
  simpa [partialSum] using hex

private lemma measureReal_actualExit_eq_sum (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ)
    (j : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | exitTimes M r ω j ≤ M} =
      ∑ k ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | exitTimes M r ω j = k} := by
  have hset : {ω : ℕ → ℝ | exitTimes M r ω j ≤ M} =
      ⋃ k ∈ Finset.range (M + 1), {ω | exitTimes M r ω j = k} := by
    ext ω
    constructor
    · intro h
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le h)) rfl
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨k, h⟩
      rcases Set.mem_iUnion.mp h with ⟨hk, heq⟩
      exact heq.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (M + 1)))
      (fun k => {ω : ℕ → ℝ | exitTimes M r ω j = k}) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωa hωb
    exact hab (hωa ▸ hωb)
  have hmeas : ∀ k ∈ Finset.range (M + 1),
      MeasurableSet {ω : ℕ → ℝ | exitTimes M r ω j = k} := by
    intro k hk
    exact measurable_exitTimes M r j (measurableSet_singleton k)
  rw [hset, measureReal_biUnion_finset hdisj hmeas]

private lemma measureReal_closePairAt_le (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ)
    (l j : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r l j) ≤
      (iidLaw ν : Measure (ℕ → ℝ)).real {ω | 1 ≤ j ∧ exitTimes M r ω j ≤ M} *
        maxTail ν l r := by
  by_cases hj : 1 ≤ j
  swap
  · simp [closePairAt, hj]
  calc
    _ ≤ (iidLaw ν : Measure (ℕ → ℝ)).real
        (⋃ k ∈ Finset.range (M + 1), shiftedPairAt M r l j k) :=
      measureReal_mono (closePairAt_subset_iUnion M r l j) (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real (shiftedPairAt M r l j k) :=
      measureReal_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | exitTimes M r ω j = k} *
          maxTail ν l r := by
      apply Finset.sum_congr rfl
      intro k hk
      exact measureReal_shiftedPairAt ν M r l j k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = (∑ k ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | exitTimes M r ω j = k}) *
          maxTail ν l r := by rw [Finset.sum_mul]
    _ = _ := by rw [← measureReal_actualExit_eq_sum]; simp [hj]

private lemma measureReal_closeExit_aux (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ)
    (l : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | closeExit M r l ω} ≤
      (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
        maxTail ν l r := by
  have hset : {ω : ℕ → ℝ | closeExit M r l ω} =
      ⋃ j ∈ Finset.range (M + 1), closePairAt M r l j := by
    ext ω
    constructor
    · rintro ⟨j, hj, hnext, hgap⟩
      have hjM : j ≤ M := by
        by_contra! hjM
        have hbase : M < exitTimes M r ω (M + 1) := by
          have h := index_le_exitTimes (M := M) (r := r) (ω := ω) (j := M + 1) le_rfl
          omega
        have hprev : M < exitTimes M r ω j := by
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show M + 1 ≤ j by omega)
          by_cases hi : i = 0
          · simpa [hi] using hbase
          · have heq := exitTimes_eq_sentinel hbase (i := i) (by omega)
            rw [heq]
            omega
        simp [exitTimes, not_le_of_gt hprev] at hnext
      exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hjM))
        ⟨hj, hnext, hgap⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨j, h⟩
      rcases Set.mem_iUnion.mp h with ⟨hj, hclose⟩
      exact ⟨j, hclose⟩
  rw [hset, integral_exitCount_eq_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r l j) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | 1 ≤ j ∧ exitTimes M r ω j ≤ M} *
          maxTail ν l r := by
      apply Finset.sum_le_sum
      intro j hj
      exact measureReal_closePairAt_le ν M r l j
    _ = (∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | 1 ≤ j ∧ exitTimes M r ω j ≤ M}) *
          maxTail ν l r := by rw [Finset.sum_mul]
    _ = _ := rfl

/-- Close pairs are bounded by the expected exit count times the fresh-start tail. -/
theorem measure_closeExit_le (ν : ProbabilityMeasure ℝ) {M : ℕ} {r : ℝ} (hr : 0 < r)
    (l : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | closeExit M r l ω} ≤
      (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
        maxTail ν l r := by
  have _ : 0 < r := hr
  exact measureReal_closeExit_aux ν M r l

private noncomputable def farExitCount (M : ℕ) (r : ℝ) (L : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ((Finset.range (M + 1)).filter fun j => 1 ≤ j ∧ exitTimes M r ω j ≤ M ∧
    (j = 1 ∨ L < exitTimes M r ω j - exitTimes M r ω (j - 1))).card

private noncomputable def closePairCount (M : ℕ) (r : ℝ) (L : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ((Finset.range (M + 1)).filter fun j => 2 ≤ j ∧ exitTimes M r ω j ≤ M ∧
    exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L).card

private lemma measurableSet_farExit (M : ℕ) (r : ℝ) (L j : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | 1 ≤ j ∧ exitTimes M r ω j ≤ M ∧
      (j = 1 ∨ L < exitTimes M r ω j - exitTimes M r ω (j - 1))} := by
  by_cases hj : 1 ≤ j
  · have hone : MeasurableSet {ω : ℕ → ℝ | j = 1} := by
      by_cases h : j = 1
      · simp [h]
      · simp [h]
    have hactual : MeasurableSet {ω : ℕ → ℝ | exitTimes M r ω j ≤ M} :=
      measurableSet_le (measurable_exitTimes M r j) measurable_const
    have hgap : MeasurableSet {ω : ℕ → ℝ |
        L < exitTimes M r ω j - exitTimes M r ω (j - 1)} :=
      measurableSet_lt measurable_const ((measurable_exitTimes M r j).sub
        (measurable_exitTimes M r (j - 1)))
    have hmeas := hactual.inter (hone.union hgap)
    have heq : {ω : ℕ → ℝ | 1 ≤ j ∧ exitTimes M r ω j ≤ M ∧
        (j = 1 ∨ L < exitTimes M r ω j - exitTimes M r ω (j - 1))} =
        {ω | exitTimes M r ω j ≤ M} ∩
          ({ω : ℕ → ℝ | j = 1} ∪
            {ω | L < exitTimes M r ω j - exitTimes M r ω (j - 1)}) := by
      ext ω
      simp [hj]
    rw [heq]
    exact hmeas
  · simp [hj]

private lemma measurableSet_closePairCount (M : ℕ) (r : ℝ) (L j : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | 2 ≤ j ∧ exitTimes M r ω j ≤ M ∧
      exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L} := by
  by_cases hj : 2 ≤ j
  · have heq : {ω : ℕ → ℝ | 2 ≤ j ∧ exitTimes M r ω j ≤ M ∧
        exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L} =
        {ω | exitTimes M r ω j ≤ M} ∩
          {ω | exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L} := by
      ext ω
      simp [hj]
    rw [heq]
    exact (measurableSet_le (measurable_exitTimes M r j) measurable_const).inter
      (measurableSet_le ((measurable_exitTimes M r j).sub
        (measurable_exitTimes M r (j - 1))) measurable_const)
  · simp [hj]

private lemma nat_div_lt_of_add_lt {a b L : ℕ} (hL : 1 ≤ L) (h : a + L < b) :
    a / L < b / L := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < L)).2
  have hbdiv := Nat.div_add_mod b L
  have hbmod := Nat.mod_lt b (by omega : 0 < L)
  nlinarith

private lemma farExitCount_le (M : ℕ) (r : ℝ) (L : ℕ) (hL : 1 ≤ L) (ω : ℕ → ℝ) :
    farExitCount M r L ω ≤ M / L + 1 := by
  classical
  let s := (Finset.range (M + 1)).filter fun j => 1 ≤ j ∧ exitTimes M r ω j ≤ M ∧
    (j = 1 ∨ L < exitTimes M r ω j - exitTimes M r ω (j - 1))
  have hstrict : ∀ i ∈ s, ∀ j ∈ s, i < j →
      exitTimes M r ω i / L < exitTimes M r ω j / L := by
    intro i hi j hj hij
    simp only [s, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hi hj
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by
      intro heq
      subst j
      have := hi.2.1
      omega
    have hprevlt : j - 1 < j := by omega
    have hprev : exitTimes M r ω (j - 1) ≤ M :=
      (exitTimes_lt_of_lt hprevlt hj.2.2.1).le.trans hj.2.2.1
    have hile : exitTimes M r ω i ≤ exitTimes M r ω (j - 1) := by
      by_cases heq : i = j - 1
      · rw [heq]
      · exact (exitTimes_lt_of_lt (by omega) hprev).le
    have hgap := hj.2.2.2.resolve_left hj1
    apply nat_div_lt_of_add_lt hL
    omega
  change s.card ≤ M / L + 1
  have hcard : s.card ≤ (Finset.range (M / L + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun j => exitTimes M r ω j / L)
    · intro j hj
      simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_range,
        Nat.lt_succ_iff] at hj ⊢
      exact Nat.div_le_div_right hj.2.2.1
    · intro i hi j hj heq
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hstrict i hi j hj hij).ne heq).elim
      · exact hij
      · exact ((hstrict j hj i hi hij).ne heq.symm).elim
  simpa using hcard

private lemma exitCount_eq_far_add_close (M : ℕ) (r : ℝ) (L : ℕ) (ω : ℕ → ℝ) :
    exitCount M r ω = farExitCount M r L ω + closePairCount M r L ω := by
  classical
  simp only [exitCount, farExitCount, closePairCount]
  have hcard (P : ℕ → Prop) [DecidablePred P] :
      ((Finset.range (M + 1)).filter P).card =
        ∑ j ∈ Finset.range (M + 1), if P j then 1 else 0 := by simp
  rw [hcard, hcard, hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hj0 : j = 0
  · simp [hj0]
  by_cases hj1 : j = 1
  · by_cases h : exitTimes M r ω j ≤ M <;> simp [hj1]
  have hj2 : 2 ≤ j := by omega
  by_cases ha : exitTimes M r ω j ≤ M
  · by_cases hg : L < exitTimes M r ω j - exitTimes M r ω (j - 1)
    · simp [hj1, hj2, ha, hg, not_le_of_gt hg]
    · have hg' : exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L := le_of_not_gt hg
      simp [hj0, hj1, hj2, ha, hg, hg']
  · simp [hj1, hj2, ha]

private lemma integral_closePairCount_le (ν : ProbabilityMeasure ℝ) (M : ℕ) (r : ℝ)
    (L : ℕ) :
    ∫ ω, (closePairCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) ≤
      (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
        maxTail ν L r := by
  classical
  have heq : ∫ ω, (closePairCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) =
      ∑ j ∈ Finset.range (M + 1), (iidLaw ν : Measure (ℕ → ℝ)).real
        {ω | 2 ≤ j ∧ exitTimes M r ω j ≤ M ∧
          exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L} := by
    simpa only [closePairCount, Finset.filter_congr_decidable] using
      (integral_card_filter (iidLaw ν : Measure (ℕ → ℝ)) (Finset.range (M + 1)) _
        (fun _ => inferInstance) (measurableSet_closePairCount M r L))
  have hzero : (iidLaw ν : Measure (ℕ → ℝ)).real
      {ω | 2 ≤ (0 : ℕ) ∧ exitTimes M r ω 0 ≤ M ∧
        exitTimes M r ω 0 - exitTimes M r ω (0 - 1) ≤ L} = 0 := by
    convert measureReal_empty
    ext ω
    simp
  have hshift : (∑ j ∈ Finset.range (M + 1),
      (iidLaw ν : Measure (ℕ → ℝ)).real {ω | 2 ≤ j ∧ exitTimes M r ω j ≤ M ∧
        exitTimes M r ω j - exitTimes M r ω (j - 1) ≤ L}) =
      ∑ j ∈ Finset.range M, (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r L j) := by
    rw [Finset.sum_range_succ', hzero, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : 1 ≤ j
    · have heq : {ω : ℕ → ℝ | 2 ≤ j + 1 ∧ exitTimes M r ω (j + 1) ≤ M ∧
          exitTimes M r ω (j + 1) - exitTimes M r ω (j + 1 - 1) ≤ L} =
          closePairAt M r L j := by
        ext ω
        simp [closePairAt, h]
      rw [heq]
    · have heq : {ω : ℕ → ℝ | 2 ≤ j + 1 ∧ exitTimes M r ω (j + 1) ≤ M ∧
          exitTimes M r ω (j + 1) - exitTimes M r ω (j + 1 - 1) ≤ L} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega
      rw [heq]
      simp [closePairAt, h]
  have hlast : (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r L M) = 0 := by
    have hempty : closePairAt M r L M = ∅ := by
      ext ω
      constructor
      · rintro ⟨hj, hnext, hgap⟩
        have hle := index_le_exitTimes (M := M) (r := r) (ω := ω) (j := M + 1) le_rfl
        omega
      · simp
    rw [hempty, measureReal_empty]
  have hextend : (∑ j ∈ Finset.range M,
      (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r L j)) =
      ∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real (closePairAt M r L j) := by
    rw [Finset.sum_range_succ, hlast, add_zero]
  rw [heq, hshift, hextend]
  calc
    _ ≤ ∑ j ∈ Finset.range (M + 1),
        (iidLaw ν : Measure (ℕ → ℝ)).real {ω | 1 ≤ j ∧ exitTimes M r ω j ≤ M} *
          maxTail ν L r := by
      apply Finset.sum_le_sum
      intro j hj
      exact measureReal_closePairAt_le ν M r L j
    _ = _ := by rw [integral_exitCount_eq_sum, Finset.sum_mul]

/-- Expected number of exits under the safe-block hypothesis. -/
theorem integral_exitCount_le (ν : ProbabilityMeasure ℝ) {M L : ℕ} {r : ℝ} (hr : 0 < r)
    (hL : 1 ≤ L) (hsafe : maxTail ν L r ≤ (1 / 2 : ℝ)) :
    ∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) ≤
      2 * ((M : ℝ) / L + 1) := by
  have _ : 0 < r := hr
  have hdecomp : (fun ω => (exitCount M r ω : ℝ)) = fun ω =>
      (farExitCount M r L ω : ℝ) + (closePairCount M r L ω : ℝ) := by
    funext ω
    exact_mod_cast exitCount_eq_far_add_close M r L ω
  have hFi : Integrable (fun ω => (farExitCount M r L ω : ℝ))
      (iidLaw ν : Measure (ℕ → ℝ)) := by
    simpa only [farExitCount, Finset.filter_congr_decidable] using
      (integrable_card_filter (iidLaw ν : Measure (ℕ → ℝ)) (Finset.range (M + 1)) _
        (fun _ => inferInstance) (measurableSet_farExit M r L))
  have hCi : Integrable (fun ω => (closePairCount M r L ω : ℝ))
      (iidLaw ν : Measure (ℕ → ℝ)) := by
    simpa only [closePairCount, Finset.filter_congr_decidable] using
      (integrable_card_filter (iidLaw ν : Measure (ℕ → ℝ)) (Finset.range (M + 1)) _
        (fun _ => inferInstance) (measurableSet_closePairCount M r L))
  have hEN : (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) =
      (∫ ω, (farExitCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) +
        ∫ ω, (closePairCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) := by
    rw [hdecomp, integral_add hFi hCi]
  have hF : ∫ ω, (farExitCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) ≤
      ((M / L + 1 : ℕ) : ℝ) := by
    have hle : (∫ ω, (farExitCount M r L ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) ≤
        ∫ _ : ℕ → ℝ, ((M / L + 1 : ℕ) : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) := by
      apply integral_mono hFi (integrable_const _)
      intro ω
      change (farExitCount M r L ω : ℝ) ≤ ((M / L + 1 : ℕ) : ℝ)
      exact_mod_cast farExitCount_le M r L hL ω
    simpa using hle
  have hC := integral_closePairCount_le ν M r L
  have hN0 : 0 ≤ ∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ)) :=
    integral_nonneg fun ω => Nat.cast_nonneg _
  have hmul : (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
      maxTail ν L r ≤ (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
        (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hsafe hN0
  have hcast : ((M / L + 1 : ℕ) : ℝ) ≤ (M : ℝ) / L + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le (α := ℝ)) (le_refl 1)
  nlinarith [hEN]

/-- Close-pair bound with the safe-block expected-count estimate. -/
theorem measure_closeExit_le_of_safe (ν : ProbabilityMeasure ℝ) {M L : ℕ} {r : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L) (hsafe : maxTail ν L r ≤ (1 / 2 : ℝ)) (l : ℕ) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | closeExit M r l ω} ≤
      2 * ((M : ℝ) / L + 1) * maxTail ν l r := by
  calc
    _ ≤ (∫ ω, (exitCount M r ω : ℝ) ∂(iidLaw ν : Measure (ℕ → ℝ))) *
        maxTail ν l r :=
      measure_closeExit_le ν hr l
    _ ≤ 2 * ((M : ℝ) / L + 1) * maxTail ν l r :=
      mul_le_mul_of_nonneg_right (integral_exitCount_le ν hr hL hsafe) (maxTail_nonneg ν l r)

end BGW.Probability.RealWalk

open scoped Topology ENNReal

namespace BGW.Skorokhod

open BGW.Probability.RealWalk

/-- The step path depends continuously on the real walk with its product topology. -/
theorem continuous_realStepPath (T : ℝ) (n : ℕ) (b : ℝ) :
    Continuous (realStepPath T n b) := by
  by_cases hT : 0 ≤ T
  · apply continuous_iff_continuousAt.2
    intro ω₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    let M : ℕ := ⌊(n : ℝ) * T⌋₊
    let s : Finset (Fin (M + 1)) := Finset.univ
    let p (k : Fin (M + 1)) (ω : ℕ → ℝ) : ℝ :=
      |partialSum ω k.val / b - partialSum ω₀ k.val / b|
    let q (ω : ℕ → ℝ) : ℝ := s.sup' Finset.univ_nonempty fun k => p k ω
    have hq_cont : Continuous q := by
      change Continuous (fun ω => s.sup' Finset.univ_nonempty (fun k => p k ω))
      exact Continuous.finset_sup'_apply Finset.univ_nonempty fun k hk => by
        dsimp [p]
        unfold partialSum
        fun_prop
    have hq_zero : q ω₀ = 0 := by
      simp [q, p, s]
    have hq_event : ∀ᶠ ω in 𝓝 ω₀, q ω < ε := by
      have hcont : ContinuousAt q ω₀ := hq_cont.continuousAt
      have hq_lt : q ω₀ < ε := by simpa [hq_zero] using hε
      exact hcont.eventually (Iio_mem_nhds hq_lt)
    filter_upwards [hq_event] with ω hω
    ·
      have hdist : dist (realStepPath T n b ω) (realStepPath T n b ω₀) ≤ q ω := by
        refine (dist_le_iSup_dist _ _).trans ?_
        apply csSup_le
        · exact ⟨_, ⟨⟨0, by simp [hT]⟩, rfl⟩⟩
        · intro d hd
          rcases hd with ⟨t, rfl⟩
          change dist (realStepPath T n b ω t) (realStepPath T n b ω₀ t) ≤ q ω
          rw [realStepPath_apply, realStepPath_apply]
          let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
          have ht : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * T :=
            mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
          have hk : k ≤ M := by
            dsimp [k, M]
            exact Nat.floor_mono ht
          have hk' : k < M + 1 := by omega
          have hle := Finset.le_sup' (fun j : Fin (M + 1) => p j ω)
            (Finset.mem_univ ⟨k, hk'⟩)
          change p ⟨k, hk'⟩ ω ≤ s.sup' Finset.univ_nonempty (fun j => p j ω)
          exact hle
      exact lt_of_le_of_lt hdist hω
  · have hneg : T < 0 := lt_of_not_ge hT
    have hsubsingleton : ∀ f g : D T ℝ, f = g := by
      intro f g
      apply BGW.Skorokhod.ext
      intro t
      exact (not_le_of_gt hneg (le_trans t.property.1 t.property.2)).elim
    have hconst : realStepPath T n b = fun _ => realStepPath T n b 0 := by
      funext ω
      exact hsubsingleton _ _
    rw [hconst]
    exact continuous_const

/-- The continuous step-path map is Borel measurable. -/
theorem measurable_realStepPath (T : ℝ) (n : ℕ) (b : ℝ) :
    Measurable (realStepPath T n b) :=
  (continuous_realStepPath T n b).measurable

/-- The step path starts at zero whenever its time interval contains zero. -/
theorem realStepPath_apply_zero {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) :
    realStepPath T n b ω ⟨0, le_rfl, hT⟩ = 0 := by
  simp [realStepPath, BGW.Probability.RealWalk.partialSum]

end BGW.Skorokhod

namespace BGW.StableTrees

open BGW.Probability.RealWalk BGW.Skorokhod

/-- The law of the floor-step path `t ↦ S_{⌊n t⌋} / B n` on `[0,T]`,
as the genuine pushforward of `iidLaw ν` under the canonical walk map. The normalizer `B n` is
arbitrary; no attraction
hypothesis is needed to define the law. -/
noncomputable def stepPathLaw (ν : ProbabilityMeasure ℝ) (T : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    ProbabilityMeasure (D T ℝ) :=
  (iidLaw ν).map (realStepPath T n (B n))

/-- The coercion of `stepPathLaw` to a measure is the pushforward of the canonical walk measure. -/
theorem coe_stepPathLaw (ν : ProbabilityMeasure ℝ) (T : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    (stepPathLaw ν T B n : Measure (D T ℝ)) =
      Measure.map (realStepPath T n (B n)) (iidLaw ν : Measure (ℕ → ℝ)) := rfl

/-- Every individual step-path law is tight, independently of attraction assumptions. -/
theorem isTightMeasureSet_stepPathLaw_singleton (ν : ProbabilityMeasure ℝ) (T : ℝ)
    (B : ℕ → ℝ) (n : ℕ) :
    IsTightMeasureSet {(stepPathLaw ν T B n : Measure (D T ℝ))} := by
  exact MeasureTheory.isTightMeasureSet_singleton

private theorem measure_maxExceed_eq_ofReal_maxTail (ν : ProbabilityMeasure ℝ)
    (m : ℕ) (r : ℝ) :
    (iidLaw ν : Measure (ℕ → ℝ)) (maxExceed m r) = ENNReal.ofReal (maxTail ν m r) := by
  rw [maxTail, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Compact containment of a step path is bounded by the walk's finite-horizon maximum tail. -/
theorem stepPathLaw_not_mem_Icc_le (ν : ProbabilityMeasure ℝ) {T : ℝ} (hT : 0 < T)
    (B : ℕ → ℝ) (n : ℕ) (hB : 0 < B n) (K : ℝ) :
    (stepPathLaw ν T B n : Measure (D T ℝ)) {f | ∃ t, f t ∉ Set.Icc (-K) K} ≤
      ENNReal.ofReal (maxTail ν ⌊(n : ℝ) * T⌋₊ (K * B n)) := by
  -- Positivity is part of the audited finite-horizon statement; the countable-time argument
  -- below also works for an empty or degenerate interval.
  have _hT : 0 < T := hT
  let A : Set (D T ℝ) := {f | ∃ t, f t ∉ Set.Icc (-K) K}
  let J : Set (Set.Icc (0 : ℝ) T) := Set.univ
  have hJ : Set.OrdConnected J := by
    simpa [J] using (Set.ordConnected_univ : Set.OrdConnected
      (Set.univ : Set (Set.Icc (0 : ℝ) T)))
  obtain ⟨Q, hQ_countable, hQ_detect⟩ :=
    BGW.Skorokhod.exists_countable_detecting_times hJ
  let QT := {q : J // q ∈ Q}
  let _ : Countable QT := hQ_countable.to_subtype
  have hAeq : A = ⋃ q : QT, {f | f q.val.val ∉ Set.Icc (-K) K} := by
    ext f
    constructor
    · rintro ⟨t, ht⟩
      have hnot : f t ∈ (Set.Icc (-K) K)ᶜ := ht
      obtain ⟨q, hq, hqnot⟩ := hQ_detect ℝ f (Set.Icc (-K) K)ᶜ
        isClosed_Icc.isOpen_compl
        ⟨t, Set.mem_univ t⟩ hnot
      exact Set.mem_iUnion.2 ⟨⟨q, hq⟩, hqnot⟩
    · intro hf
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hf
      exact ⟨q.val.val, hq⟩
  have hA_meas : MeasurableSet A := by
    rw [hAeq]
    exact MeasurableSet.iUnion fun q =>
      measurable_eval q.val.val isClosed_Icc.measurableSet.compl
  have hpre : realStepPath T n (B n) ⁻¹' A ⊆
      maxExceed ⌊(n : ℝ) * T⌋₊ (K * B n) := by
    rintro ω ⟨t, ht⟩
    have habs : K < |realStepPath T n (B n) ω t| := by
      simp only [Set.mem_Icc, not_and_or] at ht
      rcases ht with hlow | hhigh
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · exact (lt_of_not_ge hhigh).trans_le (le_abs_self _)
    let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hk : k ≤ ⌊(n : ℝ) * T⌋₊ := by
      apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg n)
    rw [realStepPath_apply] at habs
    rw [abs_div, abs_of_pos hB] at habs
    refine ⟨k, hk, ?_⟩
    exact (lt_div_iff₀ hB).mp habs
  calc
    _ = Measure.map (realStepPath T n (B n)) (iidLaw ν : Measure (ℕ → ℝ)) A := by
      rw [coe_stepPathLaw]
    _ = (iidLaw ν : Measure (ℕ → ℝ)) (realStepPath T n (B n) ⁻¹' A) :=
      Measure.map_apply_of_aemeasurable
        (measurable_realStepPath T n (B n)).aemeasurable hA_meas
    _ ≤ (iidLaw ν : Measure (ℕ → ℝ)) (maxExceed ⌊(n : ℝ) * T⌋₊ (K * B n)) :=
      measure_mono hpre
    _ = ENNReal.ofReal (maxTail ν ⌊(n : ℝ) * T⌋₊ (K * B n)) :=
      measure_maxExceed_eq_ofReal_maxTail ν _ _

/-- The initial-window bad event is bounded by the corresponding short-block maximum. -/
theorem measureReal_initialBad_le (ν : ProbabilityMeasure ℝ) (T : ℝ) (n : ℕ) {b ε δ : ℝ}
    (hb : 0 < b) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | initialBad T n b ε δ ω} ≤
      maxTail ν ⌊2 * (n : ℝ) * δ⌋₊ (ε * b) := by
  let m := ⌊2 * (n : ℝ) * δ⌋₊
  by_cases hδ : 0 ≤ δ
  · have hsub : {ω | initialBad T n b ε δ ω} ⊆ maxExceed m (ε * b) := by
      rintro ω ⟨t, ht0, htδ, htT, hmove⟩
      have htM : (n : ℝ) * t ≤ 2 * (n : ℝ) * δ := by
        nlinarith [mul_le_mul_of_nonneg_left htδ (Nat.cast_nonneg n)]
      let k := ⌊(n : ℝ) * t⌋₊
      have hk : k ≤ m := by
        dsimp [k, m]
        exact Nat.floor_mono htM
      have hstep : ε < |partialSum ω k / b| := by
        simpa [stepValue, k, partialSum] using hmove
      have hscaled : ε * b < |partialSum ω k| := by
        rw [abs_div, abs_of_pos hb] at hstep
        exact (lt_div_iff₀ hb).mp hstep
      exact ⟨k, hk, hscaled⟩
    calc
      _ ≤ (iidLaw ν : Measure (ℕ → ℝ)).real (maxExceed m (ε * b)) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ = maxTail ν m (ε * b) := rfl
  · have hempty : {ω | initialBad T n b ε δ ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨t, ht0, htδ, htT, _⟩
      linarith
    rw [hempty]
    simpa [hempty] using maxTail_nonneg ν m (ε * b)

/-- The terminal-window bad event is bounded using a fresh start at its left endpoint. -/
theorem measureReal_terminalBad_le (ν : ProbabilityMeasure ℝ) {T : ℝ} (n : ℕ) {b ε δ : ℝ}
    (hb : 0 < b) (hδ : 0 ≤ δ) (hδT : 2 * δ ≤ T) :
    (iidLaw ν : Measure (ℕ → ℝ)).real {ω | terminalBad T n b ε δ ω} ≤
      maxTail ν (⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊) (ε * b) := by
  -- Retain the audited nonnegative-window premise; the endpoint estimate itself also follows
  -- from the left and right endpoint inequalities.
  have _hδ : 0 ≤ δ := hδ
  let M := ⌊(n : ℝ) * T⌋₊
  let j := ⌊(n : ℝ) * (T - 2 * δ)⌋₊
  let m := M - j
  have hsub : {ω | terminalBad T n b ε δ ω} ⊆
      {ω | ∃ k ≤ m, ε * b < |blockSum ω j k|} := by
    rintro ω ⟨t, htleft, htright, hmove⟩
    let k := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hs_nonneg : 0 ≤ T - 2 * δ := by linarith
    have hjk : j ≤ k := by
      dsimp [j, k]
      apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_left htleft (Nat.cast_nonneg n)
    have hkM : k ≤ M := by
      dsimp [k, M]
      apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_left htright (Nat.cast_nonneg n)
    have hq : k - j ≤ m := by
      dsimp [m, M, j]
      exact Nat.sub_le_sub_right hkM _
    have hstep : ε < |(partialSum ω k - partialSum ω j) / b| := by
      have hmove' := hmove
      change ε < |partialSum ω k / b - partialSum ω j / b| at hmove'
      have hdiv : partialSum ω k / b - partialSum ω j / b =
          (partialSum ω k - partialSum ω j) / b := by ring
      rw [hdiv] at hmove'
      exact hmove'
    have hsum : partialSum ω k - partialSum ω j = blockSum ω j (k - j) := by
      have hkEq : j + (k - j) = k := by omega
      calc
        partialSum ω k - partialSum ω j =
            partialSum ω (j + (k - j)) - partialSum ω j := by rw [hkEq]
        _ = blockSum ω j (k - j) := by rw [partialSum_add]; ring
    have hscaled : ε * b < |blockSum ω j (k - j)| := by
      have hstepBlock : ε < |blockSum ω j (k - j) / b| := by
        rw [← hsum]
        exact hstep
      rw [abs_div, abs_of_pos hb] at hstepBlock
      exact (lt_div_iff₀ hb).mp hstepBlock
    exact ⟨k - j, hq, hscaled⟩
  calc
    _ ≤ (iidLaw ν : Measure (ℕ → ℝ)).real {ω | ∃ k ≤ m, ε * b < |blockSum ω j k|} :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = maxTail ν m (ε * b) := measureReal_exceed_block ν j m (ε * b)

/-- The terminal window spans at most `2 n δ + 1` discrete indices. -/
theorem floor_sub_floor_le {T : ℝ} (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδT : 2 * δ ≤ T) :
    ((⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊ : ℕ) : ℝ) ≤
      2 * n * δ + 1 := by
  let x := (n : ℝ) * T
  let y := (n : ℝ) * (T - 2 * δ)
  have hT : 0 ≤ T := le_trans (mul_nonneg (by norm_num) hδ) hδT
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hδT)
  have hyx : y ≤ x := by dsimp [y, x]; nlinarith
  have hfloor : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hyx
  have hx_floor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hT)
  have hy_floor : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hcast : ((⌊x⌋₊ - ⌊y⌋₊ : ℕ) : ℝ) = (⌊x⌋₊ : ℝ) - ⌊y⌋₊ :=
    Nat.cast_sub hfloor
  rw [show ⌊(n : ℝ) * T⌋₊ = ⌊x⌋₊ by rfl,
    show ⌊(n : ℝ) * (T - 2 * δ)⌋₊ = ⌊y⌋₊ by rfl, hcast]
  dsimp [x, y]
  nlinarith

/-- The outer measure of the path modulus event is controlled by the three finite-coordinate
bad events from the exit partition. Inner regularity on the walk space bridges the potentially
nonmeasurable modulus event without applying `Measure.map` to it. -/
theorem stepPathLaw_modulus_le (ν : ProbabilityMeasure ℝ) {T : ℝ} (hT : 0 < T)
    (B : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (hB : 0 < B n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hδT : 4 * δ < T) :
    (stepPathLaw ν T B n : Measure (D T ℝ)) {f | 4 * ε < cadlagModulus f δ} ≤
      ENNReal.ofReal
        ((iidLaw ν : Measure (ℕ → ℝ)).real
            {ω | closeExit ⌊(n : ℝ) * T⌋₊ (ε * B n) ⌈2 * n * δ + 2⌉₊ ω} +
          (iidLaw ν : Measure (ℕ → ℝ)).real {ω | initialBad T n (B n) ε δ ω} +
          (iidLaw ν : Measure (ℕ → ℝ)).real {ω | terminalBad T n (B n) ε δ ω}) := by
  let μ : Measure (ℕ → ℝ) := iidLaw ν
  let μp : Measure (D T ℝ) := stepPathLaw ν T B n
  let M := ⌊(n : ℝ) * T⌋₊
  let L := ⌈2 * n * δ + 2⌉₊
  let C : Set (ℕ → ℝ) := {ω | closeExit M (ε * B n) L ω}
  let I : Set (ℕ → ℝ) := {ω | initialBad T n (B n) ε δ ω}
  let U : Set (ℕ → ℝ) := {ω | terminalBad T n (B n) ε δ ω}
  let Bad : Set (ℕ → ℝ) := C ∪ (I ∪ U)
  let G : Set (ℕ → ℝ) := (toMeasurable μ Bad)ᶜ
  let A : Set (D T ℝ) := {f | 4 * ε < cadlagModulus f δ}
  let r : ℝ := μ.real C + μ.real I + μ.real U
  let g : (ℕ → ℝ) → D T ℝ := realStepPath T n (B n)
  have hcoe : μp = Measure.map g μ := by
    dsimp [μp, μ, g]
    exact coe_stepPathLaw ν T B n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hBad_real : μ.real Bad ≤ r := by
    calc
      μ.real Bad = μ.real (C ∪ (I ∪ U)) := rfl
      _ ≤ μ.real C + μ.real (I ∪ U) := measureReal_union_le _ _
      _ ≤ μ.real C + (μ.real I + μ.real U) := by
        have h := measureReal_union_le (μ := μ) I U
        linarith
      _ = r := by dsimp [r]; ring
  have hBad_enn : μ Bad ≤ ENNReal.ofReal r := by
    calc
      μ Bad = ENNReal.ofReal (μ.real Bad) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hBad_real
  have hG_meas : MeasurableSet G := by
    change MeasurableSet ((toMeasurable μ Bad)ᶜ)
    exact (measurableSet_toMeasurable μ Bad).compl
  have hgood (ω : ℕ → ℝ) (hω : ω ∈ G) : g ω ∉ A := by
    have hω_notBad : ω ∉ Bad := by
      intro hωBad
      exact hω (subset_toMeasurable μ Bad hωBad)
    have hclose : ¬ closeExit M (ε * B n) L ω := by
      intro hc
      exact hω_notBad (Or.inl hc)
    have hinitial : ¬ initialBad T n (B n) ε δ ω := by
      intro hi
      exact hω_notBad (Or.inr (Or.inl hi))
    have hterminal : ¬ terminalBad T n (B n) ε δ ω := by
      intro ht
      exact hω_notBad (Or.inr (Or.inr ht))
    have hmod := cadlagModulus_realStepPath_le hT hn hB hε hδ hδT hclose hinitial hterminal
    change ¬ (4 * ε < cadlagModulus (g ω) δ)
    exact not_lt_of_ge hmod
  have hbound (e : ℝ) (he : 0 < e) : μp A ≤ ENNReal.ofReal (r + e) := by
    obtain ⟨K, hKG, hKcompact, hGminus⟩ :=
      hG_meas.exists_isCompact_sdiff_lt (measure_ne_top μ G)
        (ε := ENNReal.ofReal e) (ENNReal.ofReal_ne_zero_iff.mpr he)
    have hA_image : A ⊆ (g '' K)ᶜ := by
      intro f hf himage
      obtain ⟨ω, hωK, hωeq⟩ := himage
      apply hgood ω (hKG hωK)
      rw [hωeq]
      exact hf
    have hpre : g ⁻¹' (g '' K)ᶜ ⊆ Kᶜ := by
      intro ω hω hωK
      exact hω ⟨ω, hωK, rfl⟩
    have himage_closed : IsClosed (g '' K) := by
      have hcompact : IsCompact (g '' K) :=
        hKcompact.image (continuous_realStepPath T n (B n))
      exact hcompact.isClosed
    have hmap_le : μp A ≤ μ Kᶜ := by
      rw [hcoe]
      calc
        Measure.map g μ A ≤ Measure.map g μ (g '' K)ᶜ := measure_mono hA_image
        _ = μ (g ⁻¹' (g '' K)ᶜ) :=
          Measure.map_apply_of_aemeasurable (measurable_realStepPath T n (B n)).aemeasurable
            himage_closed.measurableSet.compl
        _ ≤ μ Kᶜ := measure_mono hpre
    have hKcompl_eq : Kᶜ = toMeasurable μ Bad ∪ (G \ K) := by
      ext ω
      constructor
      · intro hωK
        by_cases hωbad : ω ∈ toMeasurable μ Bad
        · exact Or.inl hωbad
        · exact Or.inr ⟨hωbad, hωK⟩
      · rintro (hωbad | ⟨hωgood, hωK⟩)
        · intro hωK'
          exact (hKG hωK') hωbad
        · exact hωK
    have hKcompl_le : μ Kᶜ ≤ ENNReal.ofReal (r + e) := by
      rw [hKcompl_eq]
      calc
        μ (toMeasurable μ Bad ∪ (G \ K)) ≤
            μ (toMeasurable μ Bad) + μ (G \ K) := measure_union_le _ _
        _ = μ Bad + μ (G \ K) := by rw [measure_toMeasurable]
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal e := add_le_add hBad_enn hGminus.le
        _ = ENNReal.ofReal (r + e) := (ENNReal.ofReal_add hr he.le).symm
    exact hmap_le.trans hKcompl_le
  by_contra hnot
  have hμpA_top : μp A ≠ ∞ := measure_ne_top _ _
  have hμpA_gt : ENNReal.ofReal r < μp A := lt_of_not_ge hnot
  have hμpA_gt_real : r < (μp A).toReal :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr hμpA_top).mp hμpA_gt
  let e := ((μp A).toReal - r) / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hsmall := hbound e he
  have hμpA_le_real : (μp A).toReal ≤ r + e := by
    have h := ENNReal.toReal_mono (by simp) hsmall
    simpa [ENNReal.toReal_ofReal, add_nonneg hr he.le] using h
  dsimp [e] at hμpA_le_real
  linarith

/-- The increment vector `(f t_1 - f t_0, …, f t_k - f t_{k-1})` of a path at the times `t`. -/
def incrementsMap {T : ℝ} {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) T) :
    D T ℝ → (Fin k → ℝ) := fun f i => f (t i.succ) - f (t i.castSucc)

theorem measurable_incrementsMap {T : ℝ} {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) T) :
    Measurable (incrementsMap t) := by
  apply Measurable.of_eval
  intro i
  exact (BGW.Skorokhod.measurable_eval (t i.succ)).sub
    (BGW.Skorokhod.measurable_eval (t i.castSucc))

/-- The step path starts at `0` with the exact increments being block sums: for `0 ≤ s ≤ u`,
`path u - path s = blockSum ω ⌊n s⌋₊ (⌊n u⌋₊ - ⌊n s⌋₊) / b`. -/
theorem realStepPath_sub {T : ℝ} (n : ℕ) (b : ℝ) (ω : ℕ → ℝ) (s u : Set.Icc (0 : ℝ) T)
    (hsu : s ≤ u) :
    realStepPath T n b ω u - realStepPath T n b ω s =
      blockSum ω ⌊(n : ℝ) * s⌋₊ (⌊(n : ℝ) * u⌋₊ - ⌊(n : ℝ) * s⌋₊) / b := by
  rw [realStepPath_apply, realStepPath_apply]
  let a := ⌊(n : ℝ) * (s : ℝ)⌋₊
  let c := ⌊(n : ℝ) * (u : ℝ)⌋₊
  have hac : a ≤ c := by
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg n)
  have hidx : a + (c - a) = c := Nat.add_sub_of_le hac
  have hsum : partialSum ω c = partialSum ω a + blockSum ω a (c - a) := by
    rw [← hidx, partialSum_add]
    rw [Nat.add_sub_cancel_left]
  change partialSum ω c / b - partialSum ω a / b = blockSum ω a (c - a) / b
  rw [hsum]
  ring

/-- Exact finite-dimensional structure for every `n` (Node 1 block independence, valid even when
blocks are empty): along a monotone family of times the increments of the step path are
independent, with the laws of the normalized block sums of lengths
`⌊n t_{i+1}⌋₊ - ⌊n t_i⌋₊`. -/
theorem map_stepPathLaw_incrementsMap (ν : ProbabilityMeasure ℝ) (T : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) T) (ht : Monotone t) :
    ((stepPathLaw ν T B n).map (incrementsMap t) : Measure (Fin k → ℝ)) =
      Measure.pi (fun i : Fin k =>
        (sumLaw ν (⌊(n : ℝ) * t i.succ⌋₊ - ⌊(n : ℝ) * t i.castSucc⌋₊) : Measure ℝ).map
          (fun x => x / B n)) := by
  let a : Fin k → ℕ := fun i => ⌊(n : ℝ) * (t i.castSucc : ℝ)⌋₊
  let e : Fin k → ℕ := fun i => ⌊(n : ℝ) * (t i.succ : ℝ)⌋₊
  let m : Fin k → ℕ := fun i => e i - a i
  have hae : ∀ i, a i ≤ e i := by
    intro i
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (ht (Fin.castSucc_le_succ i)) (Nat.cast_nonneg n)
  have hdisj : ∀ i j : Fin k, i < j → a i + m i ≤ a j := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      apply Fin.le_iff_val_le_val.mpr
      change i.val + 1 ≤ j.val
      omega
    have htime : t i.succ ≤ t j.castSucc := ht hij'
    have heaj : e i ≤ a j := by
      apply Nat.floor_mono
      exact mul_le_mul_of_nonneg_left htime (Nat.cast_nonneg n)
    have hsum : a i + m i = e i := Nat.add_sub_of_le (hae i)
    exact hsum ▸ heaj
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => blockSum ω (a i) (m i))
      (iidLaw ν : Measure (ℕ → ℝ)) := iIndepFun_blockSum ν a m hdisj
  have hmeas (i : Fin k) :
      AEMeasurable (fun ω : ℕ → ℝ => blockSum ω (a i) (m i) / B n)
        (iidLaw ν : Measure (ℕ → ℝ)) :=
    ((measurable_blockSum (a i) (m i)).div_const (B n)).aemeasurable
  have hscaled : Measure.map (fun ω (i : Fin k) => blockSum ω (a i) (m i) / B n)
      (iidLaw ν : Measure (ℕ → ℝ)) =
      Measure.pi (fun i : Fin k =>
        (sumLaw ν (m i) : Measure ℝ).map (fun x => x / B n)) := by
    calc
      Measure.map (fun ω (i : Fin k) => blockSum ω (a i) (m i) / B n)
          (iidLaw ν : Measure (ℕ → ℝ)) =
      Measure.pi (fun i : Fin k => Measure.map
          (fun ω : ℕ → ℝ => blockSum ω (a i) (m i) / B n)
          (iidLaw ν : Measure (ℕ → ℝ))) := by
        have hind' := hind.comp (fun _ x => x / B n) (fun _ => by fun_prop)
        exact iIndepFun.map_fun_eq_pi_map hmeas hind'
      _ = Measure.pi (fun i : Fin k =>
          (sumLaw ν (m i) : Measure ℝ).map (fun x => x / B n)) := by
        congr 1
        funext i
        calc
          Measure.map (fun ω : ℕ → ℝ => blockSum ω (a i) (m i) / B n)
              (iidLaw ν : Measure (ℕ → ℝ)) =
            Measure.map (fun x : ℝ => x / B n)
              (Measure.map (fun ω : ℕ → ℝ => blockSum ω (a i) (m i))
                (iidLaw ν : Measure (ℕ → ℝ))) := by
              exact (Measure.map_map (g := fun x : ℝ => x / B n)
                (f := fun ω : ℕ → ℝ => blockSum ω (a i) (m i))
                (measurable_id.div_const _) (measurable_blockSum (a i) (m i))).symm
          _ = (sumLaw ν (m i) : Measure ℝ).map (fun x => x / B n) := by
            rw [iidLaw_map_blockSum]
  have hfun : (incrementsMap t ∘ realStepPath T n (B n)) =
      (fun ω i => blockSum ω (a i) (m i) / B n) := by
    funext ω i
    dsimp [incrementsMap, a, e, m, Function.comp_apply]
    exact realStepPath_sub n (B n) ω (t i.castSucc) (t i.succ)
      (ht (Fin.castSucc_le_succ i))
  change Measure.map (incrementsMap t)
      (Measure.map (realStepPath T n (B n)) (iidLaw ν : Measure (ℕ → ℝ))) = _
  rw [Measure.map_map (measurable_incrementsMap t) (measurable_realStepPath T n (B n)), hfun]
  simpa [a, e, m] using hscaled

end BGW.StableTrees
