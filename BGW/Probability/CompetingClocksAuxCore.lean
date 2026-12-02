/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Competing exponential clocks

A `CompetingClockSpec` has a state space `C`, linearly ordered labels `L`, positive label rates,
active labels determined by the state, and a deterministic next state for every label. Several
labels may have the same next state; disabled transitions are represented by omitting their labels.
A memory records the current state, every label ever activated, and all clock coordinates. The
winner is the lexicographically least label attaining the minimum. Ties have source probability
zero, but this convention makes the deterministic trajectory total.

At a jump, the winning holding time is subtracted from every currently active coordinate. Active
coordinates in the new state therefore retain their elapsed-time-adjusted residuals, newly active
coordinates retain their fresh source values, and cancelled coordinates are ignored. The freshness
invariant says that every new active set consists only of nonwinning continuing clocks and labels
unused so far; in particular a winning or cancelled label cannot be restarted. With no active
clock, the holding time is zero and the state and memory repeat.

The deterministic operations accept arbitrary real source vectors, including negative and tied
coordinates. The probability results instead use the independent product of positive-rate
exponential source laws.

The exported residual vector sets cancelled coordinates to zero. Its law is a product of original
exponential laws on active and unused coordinates and Dirac masses at zero on cancelled coordinates.
The finite-prefix theorem identifies the joint law of the observed holding/state prefix and this
vector with composition by the product-law residual kernel. This is a regular conditional product
law given the observed jump history, without restricting to zero-probability exact real histories.
The final theorem identifies the source-built whole holding/state sequence with
`Kernel.trajMeasure`, started at `(0,c₀)`, for the rate-weighted exit kernel.

The probabilistic iteration follows the memorylessness argument in the discussion immediately
following the coupling theorem of [Kortchemski2013].
-/

@[expose] public section

noncomputable section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {C L : Type*}

/-- A competing-clock specification: positive rates, active labels, and their targets. Freshness
permits absorbing self-loops, but prevents nonabsorbing self-loops and revisits to states with
nonempty active sets; consequently there are at most `|L|` nonabsorbing jumps. Values of `next` at
inactive labels are junk, and `rate_pos` applies to every label, including never-active labels. -/
structure CompetingClockSpec (C L : Type*) where
  /-- The rate assigned to a label, independently of the state. -/
  rate : L → ℝ
  /-- Every label has positive rate. -/
  rate_pos : ∀ l, 0 < rate l
  /-- Exactly these labels run in a state. -/
  active : C → Finset L
  /-- The state reached when a label wins; labels may share a target. -/
  next : C → L → C

/-- The internal deterministic memory of a clock trajectory. Coordinates outside the active and
unused sets are stale and are suppressed by `competingClockResidual`. -/
private structure CompetingClockMemory (C L : Type*) where
  /-- Current state. -/
  state : C
  /-- Labels activated at least once, including currently active labels. -/
  used : Finset L
  /-- Current residual or still-unused source values; cancelled coordinates are junk. -/
  clocks : L → ℝ

/-- The independent exponential source attached to all clock labels. -/
def competingClockSourceLaw [Fintype L] (S : CompetingClockSpec C L) : Measure (L → ℝ) :=
  Measure.pi fun l => expMeasure (S.rate l)

/-- The source law is a probability measure. This is an ordinary theorem for local installation,
not a global instance on `Measure`. -/
theorem isProbabilityMeasure_competingClockSourceLaw [Fintype L]
    (S : CompetingClockSpec C L) : IsProbabilityMeasure (competingClockSourceLaw S) := by
  let _ : ∀ l, IsProbabilityMeasure (expMeasure (S.rate l)) :=
    fun l => isProbabilityMeasure_expMeasure (S.rate_pos l)
  unfold competingClockSourceLaw
  infer_instance

/-- The lexicographically earliest minimum of a nonempty finite active family. -/
private def competingClockWinner [LinearOrder L] {A : Finset L} (hA : A.Nonempty)
    (clock : ↥A → ℝ) : ↥A :=
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  (ofLex (Finset.univ.inf' Finset.univ_nonempty
    (fun i => toLex (clock i, i)))).2

private theorem competingClockWinner_toLex [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) (clock : ↥A → ℝ) :
    toLex (clock (competingClockWinner hA clock), competingClockWinner hA clock) =
      let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
      Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i)) := by
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  change toLex (clock (competingClockWinner hA clock), competingClockWinner hA clock) =
    Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i))
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    Finset.univ_nonempty (fun i : ↥A => toLex (clock i, i))
  have hw : k = competingClockWinner hA clock := by
    have h := congrArg (fun z => (ofLex z).2) hk
    simpa only [ofLex_toLex, competingClockWinner] using h.symm
  rw [← hw]
  exact hk.symm

/-- The selected winner has minimum clock value. -/
private theorem competingClockWinner_clock_le [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) (clock : ↥A → ℝ) (j : ↥A) :
    clock (competingClockWinner hA clock) ≤ clock j := by
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have hle := Finset.inf'_le (fun i : ↥A => toLex (clock i, i)) (Finset.mem_univ j)
  have hlex : toLex (clock (competingClockWinner hA clock),
      competingClockWinner hA clock) ≤ toLex (clock j, j) := by
    rw [competingClockWinner_toLex]
    exact hle
  rw [Prod.Lex.toLex_le_toLex] at hlex
  exact hlex.elim (fun h => h.le) (fun h => h.1.le)

/-- Among labels attaining the minimum clock value, the winner has the least label. -/
private theorem competingClockWinner_le_of_clock_eq [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) (clock : ↥A → ℝ) (j : ↥A)
    (hj : clock j = clock (competingClockWinner hA clock)) :
    competingClockWinner hA clock ≤ j := by
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have hle := Finset.inf'_le (fun i : ↥A => toLex (clock i, i)) (Finset.mem_univ j)
  have hlex : toLex (clock (competingClockWinner hA clock),
      competingClockWinner hA clock) ≤ toLex (clock j, j) := by
    rw [competingClockWinner_toLex]
    exact hle
  rw [Prod.Lex.toLex_le_toLex] at hlex
  rcases hlex with hlt | ⟨heq, hle⟩
  · exact ((ne_of_lt hlt) hj.symm).elim
  · exact hle

/-- On a strict-winner event, the lexicographic winner is that event's distinguished label. -/
private theorem competingClockWinner_eq_of_mem_clockWins [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) {i : ↥A} {clock : ↥A → ℝ} (h : clock ∈ clockWins i) :
    competingClockWinner hA clock = i := by
  apply Subtype.ext
  by_contra hne
  have hwi : competingClockWinner hA clock ≠ i := by
    intro heq
    exact hne (congrArg Subtype.val heq)
  have hlt := h _ hwi
  exact (not_lt_of_ge (competingClockWinner_clock_le hA clock i)) hlt

/-- The winning clock is the earliest clock in the active family. -/
private theorem competingClockWinner_clock_eq_earliestClock [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) [Nonempty ↥A] (clock : ↥A → ℝ) :
    clock (competingClockWinner hA clock) = earliestClock clock := by
  unfold earliestClock
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun j _ => competingClockWinner_clock_le hA clock j)
  · exact Finset.inf'_le _ (Finset.mem_univ (competingClockWinner hA clock))

/-- The selected label is a simple function: its fiber is determined by finitely many clock
comparisons, and its label range is finite. -/
private def competingClockWinnerSimple [LinearOrder L] {A : Finset L}
    (hA : A.Nonempty) : MeasureTheory.SimpleFunc (↥A → ℝ) ↥A where
  toFun := competingClockWinner hA
  finite_range' := Set.toFinite _
  measurableSet_fiber' i := by
    have hset : competingClockWinner hA ⁻¹' {i} = ⋂ j : ↥A,
        {clock : ↥A → ℝ | toLex (clock i, i) ≤ toLex (clock j, j)} := by
      ext clock
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hi j
        subst i
        rw [competingClockWinner_toLex]
        exact Finset.inf'_le _ (Finset.mem_univ j)
      · intro hi
        have hge := hi (competingClockWinner hA clock)
        have hle : toLex (clock (competingClockWinner hA clock),
            competingClockWinner hA clock) ≤ toLex (clock i, i) := by
          rw [competingClockWinner_toLex]
          exact Finset.inf'_le _ (Finset.mem_univ i)
        have heq : toLex (clock i, i) = toLex
            (clock (competingClockWinner hA clock), competingClockWinner hA clock) :=
          le_antisymm hge hle
        exact (congrArg (fun z => (ofLex z).2) heq).symm
    rw [hset]
    apply MeasurableSet.iInter
    intro j
    have hord : {clock : ↥A → ℝ | toLex (clock i, i) ≤ toLex (clock j, j)} =
        {clock : ↥A → ℝ | clock i < clock j ∨ clock i = clock j ∧ i ≤ j} := by
      ext clock
      exact Prod.Lex.toLex_le_toLex
    rw [hord]
    by_cases hij : i ≤ j
    · simp only [hij, and_true]
      exact (measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)).union
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
    · simp only [hij, and_false, or_false]
      exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- One deterministic clock step. Every formerly active coordinate is shifted, including the
winner and newly cancelled clocks, whose stored values then become irrelevant. Fresh and cancelled
coordinates are otherwise left untouched in memory. Absorption repeats the memory at time zero. -/
private def competingClockStep [LinearOrder L] (S : CompetingClockSpec C L)
    (m : CompetingClockMemory C L) : ℝ × CompetingClockMemory C L :=
  if h : (S.active m.state).Nonempty then
    let w := competingClockWinner h (fun l => m.clocks l)
    let t := m.clocks w
    let c' := S.next m.state w
    (t, { state := c'
          used := m.used ∪ S.active c'
          clocks := fun l =>
            if l ∈ S.active m.state then m.clocks l - t else m.clocks l })
  else
    (0, m)

/-- The initial memory activates precisely the clocks of `c₀`. -/
private def competingClockInitialMemory (S : CompetingClockSpec C L) (c₀ : C)
    (ξ : L → ℝ) : CompetingClockMemory C L :=
  { state := c₀, used := S.active c₀, clocks := ξ }

/-- Memory after `n` jumps generated from one independent clock source. -/
private def competingClockMemory [LinearOrder L] (S : CompetingClockSpec C L) (c₀ : C)
    (ξ : L → ℝ) : ℕ → CompetingClockMemory C L
  | 0 => competingClockInitialMemory S c₀ ξ
  | n + 1 => (competingClockStep S (competingClockMemory S c₀ ξ n)).2

/-- A new active label is either a nonwinning continuing clock or outside the spent set consisting
of all previously used and currently active labels. -/
def CompetingClockSpec.FreshAt [Fintype L] [LinearOrder L] (S : CompetingClockSpec C L)
    (c : C) (used : Finset L) : Prop :=
  ∀ w : ↥(S.active c),
    S.active (S.next c w) ⊆ (S.active c).erase w ∪ (used ∪ S.active c)ᶜ

/-- Freshness along every deterministic trajectory from `c₀`. Quantifying over all sources also
covers zero-probability ties and makes the invariant independent of tie-breaking. It permits
absorbing self-loops, but prevents nonabsorbing self-loops and revisits to nonempty-active states,
so at most `|L|` jumps can be nonabsorbing. -/
@[no_expose]
def CompetingClockSpec.Fresh [Fintype L] [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) : Prop :=
  ∀ (ξ : L → ℝ) (n : ℕ),
    S.FreshAt (competingClockMemory S c₀ ξ n).state (competingClockMemory S c₀ ξ n).used

/-- A state/used-set invariant preserved by every active-winner step proves trajectory freshness. -/
theorem CompetingClockSpec.fresh_of_invariant [Fintype L] [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (I : C → Finset L → Prop)
    (h0 : I c₀ (S.active c₀))
    (hstep : ∀ c u, I c u → ∀ w : ↥(S.active c),
      I (S.next c w) (u ∪ S.active (S.next c w)))
    (hfresh : ∀ c u, I c u → ∀ w : ↥(S.active c),
      S.active (S.next c w) ⊆
        (S.active c).erase w ∪ (u ∪ S.active c)ᶜ) :
    S.Fresh c₀ := by
  have hI : ∀ (ξ : L → ℝ) (n : ℕ), I (competingClockMemory S c₀ ξ n).state
      (competingClockMemory S c₀ ξ n).used := by
    intro ξ n
    induction n with
    | zero => exact h0
    | succ n ih =>
        unfold competingClockMemory competingClockStep
        split_ifs with h
        · exact hstep _ _ ih
            (competingClockWinner h (fun l => (competingClockMemory S c₀ ξ n).clocks l))
        · exact ih
  intro ξ n
  exact hfresh _ _ (hI ξ n)

/-- The generated trajectory has zero bookkeeping time at index zero and then successive holding
times and states. Arbitrary real source vectors define a total deterministic trajectory. -/
@[no_expose]
def competingClockTrajectory [LinearOrder L] (S : CompetingClockSpec C L) (c₀ : C)
    (ξ : L → ℝ) : ℕ → ℝ × C
  | 0 => (0, c₀)
  | n + 1 =>
      let z := competingClockStep S (competingClockMemory S c₀ ξ n)
      (z.1, z.2.state)

/-- Index zero contains only the zero holding time and initial state. -/
theorem competingClockTrajectory_zero [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) : competingClockTrajectory S c₀ ξ 0 = (0, c₀) := by
  rfl

/-- The first `n` noninitial holding/state pairs in the generated trajectory. -/
def competingClockPrefix [LinearOrder L] (S : CompetingClockSpec C L) (c₀ : C)
    (ξ : L → ℝ) (n : ℕ) : Fin n → ℝ × C :=
  fun i => competingClockTrajectory S c₀ ξ (i.1 + 1)

/-- Prefix entry `i` is trajectory entry `i.val + 1`. -/
theorem competingClockPrefix_apply [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) {n : ℕ} (i : Fin n) :
    competingClockPrefix S c₀ ξ n i = competingClockTrajectory S c₀ ξ (i.1 + 1) := by
  rfl

/-- The public residual vector: active residuals and fresh unused clocks, with zero on every
cancelled coordinate. Arbitrary real source vectors are accepted. -/
@[no_expose]
def competingClockResidual [LinearOrder L] (S : CompetingClockSpec C L) (c₀ : C)
    (ξ : L → ℝ) (n : ℕ) : L → ℝ :=
  let m := competingClockMemory S c₀ ξ n
  fun l => if l ∈ S.active m.state ∨ l ∉ m.used then m.clocks l else 0

/-- At time zero, the residual vector is the original source vector. -/
theorem competingClockResidual_zero [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) : competingClockResidual S c₀ ξ 0 = ξ := by
  funext l
  by_cases hl : l ∈ S.active c₀ <;>
    simp [competingClockResidual, competingClockMemory, competingClockInitialMemory, hl]

private theorem competingClockTrajectory_snd [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    (competingClockTrajectory S c₀ ξ n).2 = (competingClockMemory S c₀ ξ n).state := by
  cases n <;> rfl

private theorem competingClockMemory_used_succ [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    (competingClockMemory S c₀ ξ (n + 1)).used =
      (competingClockMemory S c₀ ξ n).used ∪
        S.active (competingClockMemory S c₀ ξ (n + 1)).state := by
  change (competingClockStep S (competingClockMemory S c₀ ξ n)).2.used =
    (competingClockMemory S c₀ ξ n).used ∪
      S.active (competingClockStep S (competingClockMemory S c₀ ξ n)).2.state
  unfold competingClockStep
  split_ifs with h
  · rfl
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem competingClockMemory_active_subset_used [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    S.active (competingClockMemory S c₀ ξ n).state ⊆
      (competingClockMemory S c₀ ξ n).used := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
      rw [competingClockMemory_used_succ]
      exact Finset.subset_union_right

private theorem competingClockMemory_used_eq_history [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    (competingClockMemory S c₀ ξ n).used = S.active c₀ ∪ Finset.univ.biUnion
      (fun i : Fin n => S.active (competingClockPrefix S c₀ ξ n i).2) := by
  induction n with
  | zero =>
      ext l
      simp [competingClockMemory, competingClockInitialMemory]
  | succ n ih =>
      rw [competingClockMemory_used_succ, ih]
      have hb : (Finset.univ.biUnion (fun i : Fin (n + 1) =>
          S.active (competingClockTrajectory S c₀ ξ (i.1 + 1)).2)) =
          (Finset.univ.biUnion (fun i : Fin n =>
            S.active (competingClockTrajectory S c₀ ξ (i.1 + 1)).2)) ∪
            S.active (competingClockTrajectory S c₀ ξ (n + 1)).2 := by
        ext l
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.lastCases (motive := fun i =>
            l ∈ S.active (competingClockTrajectory S c₀ ξ (i.1 + 1)).2 →
              (∃ j : Fin n, l ∈ S.active
                (competingClockTrajectory S c₀ ξ (j.1 + 1)).2) ∨
              l ∈ S.active (competingClockTrajectory S c₀ ξ (n + 1)).2)
            (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi
        · rintro (⟨j, hj⟩ | h)
          · exact ⟨Fin.castSucc j, hj⟩
          · exact ⟨Fin.last n, h⟩
      rw [← competingClockTrajectory_snd]
      simp only [competingClockPrefix]
      rw [hb, Finset.union_assoc]

/-- Once an empty-active state is reached, all later states are the same and all holds are zero. -/
theorem competingClockTrajectory_absorbing [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (ξ : L → ℝ) (n : ℕ)
    (h : S.active (competingClockTrajectory S c₀ ξ n).2 = ∅) (k : ℕ) :
    competingClockTrajectory S c₀ ξ (n + 1 + k) =
      (0, (competingClockTrajectory S c₀ ξ n).2) := by
  rw [competingClockTrajectory_snd] at h
  have hm : ∀ k, competingClockMemory S c₀ ξ (n + k) = competingClockMemory S c₀ ξ n := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Nat.add_succ, competingClockMemory, ih]
        simp [competingClockStep, h]
  rw [show n + 1 + k = n + k + 1 by omega, competingClockTrajectory, hm k]
  simp [competingClockStep, h, competingClockTrajectory_snd]

/-- On a strict-winner event under freshness, the successor pair consists of the winning residual
and that label's target. Continuing active coordinates are shifted, newly active or still-unused
coordinates retain their values, and spent inactive coordinates vanish. The displayed used set is
computed entirely from the observable initial state and successor prefix. -/
theorem competingClockResidual_succ_of_clockWins [Fintype L] [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (hFresh : S.Fresh c₀) (ξ : L → ℝ) (n : ℕ)
    (w : ↥(S.active (competingClockTrajectory S c₀ ξ n).2))
    (hw : (fun j : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) =>
      competingClockResidual S c₀ ξ n j) ∈ clockWins w) :
    let c := (competingClockTrajectory S c₀ ξ n).2
    let c' := S.next c w
    let u' := S.active c₀ ∪ Finset.univ.biUnion (fun i : Fin (n + 1) =>
      S.active (competingClockPrefix S c₀ ξ (n + 1) i).2)
    competingClockTrajectory S c₀ ξ (n + 1) =
        (competingClockResidual S c₀ ξ n w, c') ∧
      ∀ l, competingClockResidual S c₀ ξ (n + 1) l =
        if l ∈ S.active c ∧ l ∈ S.active c' then
          competingClockResidual S c₀ ξ n l - competingClockResidual S c₀ ξ n w
        else if l ∈ S.active c' ∨ l ∉ u' then competingClockResidual S c₀ ξ n l
        else 0 := by
  let m := competingClockMemory S c₀ ξ n
  let m' := competingClockMemory S c₀ ξ (n + 1)
  let w' : ↥(S.active m.state) := ⟨w, by
    simpa only [m, competingClockTrajectory_snd] using w.property⟩
  have hA : (S.active m.state).Nonempty := ⟨w', w'.property⟩
  have hw0 : (fun j : ↥(S.active m.state) => competingClockResidual S c₀ ξ n j) ∈
      clockWins w' := by
    intro j hj
    let j' : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) := ⟨j, by
      simpa only [m, competingClockTrajectory_snd] using j.property⟩
    have hj' : j' ≠ w := by
      intro heq
      apply hj
      apply Subtype.ext
      exact congrArg (fun z : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) =>
        (z : L)) heq
    exact hw j' hj'
  have hw' : (fun j : ↥(S.active m.state) => m.clocks j) ∈ clockWins w' := by
    intro j hj
    have hlt := hw0 j hj
    simpa only [m, competingClockResidual, j.property, w'.property, true_or, ite_true] using hlt
  have hwinner : competingClockWinner hA (fun l : ↥(S.active m.state) => m.clocks l) = w' :=
    competingClockWinner_eq_of_mem_clockWins hA hw'
  have hmc : ∀ l, m'.clocks l = if l ∈ S.active m.state then
      m.clocks l - m.clocks w' else m.clocks l := by
    intro l
    change (competingClockStep S m).2.clocks l = _
    unfold competingClockStep
    rw [dite_eq_left hA]
    simp [hwinner]
  have hms : m'.state = S.next m.state w' := by
    change (competingClockStep S m).2.state = _
    unfold competingClockStep
    rw [dite_eq_left hA]
    simp [hwinner]
  have hmu : m'.used = m.used ∪ S.active (S.next m.state w') := by
    rw [competingClockMemory_used_succ, hms]
  have hmuh : m'.used = S.active c₀ ∪ Finset.univ.biUnion (fun i : Fin (n + 1) =>
      S.active (competingClockPrefix S c₀ ξ (n + 1) i).2) :=
    competingClockMemory_used_eq_history S c₀ ξ (n + 1)
  dsimp only
  simp only [w', m, competingClockTrajectory_snd] at *
  have hwactive : (w : L) ∈ S.active m.state := by
    simpa only [m, competingClockTrajectory_snd] using w.property
  constructor
  · change (let z := competingClockStep S m; (z.1, z.2.state)) =
      (competingClockResidual S c₀ ξ n w', S.next m.state w')
    simp only [competingClockStep, hA, ↓reduceDIte]
    apply Prod.ext
    · simp only [hwinner, w', m, competingClockResidual]
      split_ifs with h
      · rfl
      · exact (h (Or.inl hwactive)).elim
    · simpa only [w'] using
        congrArg (fun z : ↥(S.active m.state) => S.next m.state (z : L)) hwinner
  · intro l
    rw [← hmuh]
    simp only [m', competingClockResidual] at hms hmc hmu ⊢
    rw [hms, hmc, hmu]
    by_cases hFirst : l ∈ S.active m.state ∧ l ∈ S.active (S.next m.state w')
    · rcases hFirst with ⟨hlc, hlc'⟩
      simp [m, w', hlc, hlc', hwactive]
    · by_cases hSecond : l ∈ S.active (S.next m.state w') ∨ l ∉ m'.used
      · rcases hSecond with hnew | hunused
        · have hroles := Finset.mem_union.mp (hFresh ξ n w' hnew)
          have hlu : l ∉ m.used := by
            rcases hroles with hcont | hnew'
            · exact (hFirst ⟨(Finset.mem_erase.mp hcont).2, hnew⟩).elim
            · exact fun hl => (Finset.mem_compl.mp hnew') (Finset.mem_union_left _ hl)
          have hlc : l ∉ S.active m.state := by
            intro hl
            exact (Finset.mem_compl.mp (hroles.resolve_left fun hcont =>
              hFirst ⟨(Finset.mem_erase.mp hcont).2, hnew⟩))
                (Finset.mem_union_right _ hl)
          simp [m, w', hnew, hlu, hlc]
        · have hlu : l ∉ m.used := by
            intro hl
            apply hunused
            rw [hmu]
            exact Finset.mem_union_left _ hl
          have hlc : l ∉ S.active m.state := by
            intro hl
            exact hlu (competingClockMemory_active_subset_used S c₀ ξ n hl)
          simp [m, hlu, hlc]
      · have hnext : l ∉ S.active (S.next m.state w') := fun hn => hSecond (Or.inl hn)
        have hused' : l ∈ m'.used := by
          by_contra hu
          exact hSecond (Or.inr hu)
        have hused : l ∈ m.used := by
          have hu := hused'
          rw [hmu] at hu
          exact (Finset.mem_union.mp hu).resolve_right hnext
        simp [m, w', hnext, hused]

private theorem competingClockMemory_simple [LinearOrder L] (S : CompetingClockSpec C L)
    (c₀ : C) (n : ℕ) :
    ∃ f : MeasureTheory.SimpleFunc (L → ℝ) C,
      (∀ ξ, f ξ = (competingClockMemory S c₀ ξ n).state) ∧
        ∀ l, Measurable (fun ξ => (competingClockMemory S c₀ ξ n).clocks l) := by
  induction n with
  | zero =>
      refine ⟨SimpleFunc.const _ c₀, fun _ => rfl, fun l => ?_⟩
      exact measurable_pi_apply l
  | succ n ih =>
      let _ : MeasurableSpace C := ⊤
      let _ : ∀ A : Finset L, MeasurableSpace ↥A := fun _ => ⊤
      obtain ⟨f, hf, hc⟩ := ih
      let hold : C → (L → ℝ) → ℝ := fun c ξ =>
        if h : (S.active c).Nonempty then
          (competingClockMemory S c₀ ξ n).clocks
            (competingClockWinner h (fun l : ↥(S.active c) =>
              (competingClockMemory S c₀ ξ n).clocks l))
        else 0
      have hhold : ∀ c, Measurable (hold c) := by
        intro c
        by_cases h : (S.active c).Nonempty
        · simp only [hold, h, ↓reduceDIte]
          exact ((competingClockWinnerSimple h).comp
            (fun ξ (l : ↥(S.active c)) => (competingClockMemory S c₀ ξ n).clocks l)
            (Measurable.of_eval fun l => hc l)).measurable_bind _ (fun l => hc l)
        · simp [hold, h]
      refine ⟨f.bind (fun c =>
        if h : (S.active c).Nonempty then
          ((competingClockWinnerSimple h).comp
            (fun ξ (l : ↥(S.active c)) => (competingClockMemory S c₀ ξ n).clocks l)
            (Measurable.of_eval fun l => hc l)).map (fun w : ↥(S.active c) => S.next c w)
        else SimpleFunc.const _ c), ?_, ?_⟩
      · intro ξ
        simp only [SimpleFunc.bind_apply]
        rw [show S.active (f ξ) = S.active (competingClockMemory S c₀ ξ n).state from
          congrArg S.active (hf ξ)]
        simp only [hf, competingClockMemory, competingClockStep, competingClockWinnerSimple]
        split_ifs with h
        · simp only [SimpleFunc.map_apply, SimpleFunc.coe_comp, Function.comp_apply,
            SimpleFunc.coe_mk]
        · rfl
      · intro l
        have hnext : Measurable (fun ξ => if l ∈ S.active (f ξ) then
            (competingClockMemory S c₀ ξ n).clocks l - hold (f ξ) ξ
            else (competingClockMemory S c₀ ξ n).clocks l) := by
          apply f.measurable_bind (fun c ξ => if l ∈ S.active c then
            (competingClockMemory S c₀ ξ n).clocks l - hold c ξ
            else (competingClockMemory S c₀ ξ n).clocks l)
          intro c
          by_cases hl : l ∈ S.active c
          · simp only [hl, ↓reduceIte]
            exact (hc l).sub (hhold c)
          · simp [hl, hc l]
        convert hnext using 1
        ext ξ
        rw [hf]
        simp only [competingClockMemory, competingClockStep, hold]
        split_ifs <;> simp_all

/-- Each trajectory coordinate is measurable. The discrete-state interface retains the
discrete measurable-space instance although the finite-range proof works without it. -/
@[nolint unusedArguments]
theorem measurable_competingClockTrajectory_apply [LinearOrder L] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Measurable (fun ξ : L → ℝ => competingClockTrajectory S c₀ ξ n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
      let _ : ∀ A : Finset L, MeasurableSpace ↥A := fun _ => ⊤
      obtain ⟨f, hf, hc⟩ := competingClockMemory_simple S c₀ n
      let hold : C → (L → ℝ) → ℝ := fun c ξ =>
        if h : (S.active c).Nonempty then
          (competingClockMemory S c₀ ξ n).clocks
            (competingClockWinner h (fun l : ↥(S.active c) =>
              (competingClockMemory S c₀ ξ n).clocks l))
        else 0
      have hhold : ∀ c, Measurable (hold c) := by
        intro c
        by_cases h : (S.active c).Nonempty
        · simp only [hold, h, ↓reduceDIte]
          exact ((competingClockWinnerSimple h).comp
            (fun ξ (l : ↥(S.active c)) => (competingClockMemory S c₀ ξ n).clocks l)
            (Measurable.of_eval fun l => hc l)).measurable_bind _ (fun l => hc l)
        · simp [hold, h]
      have ht : Measurable (fun ξ => hold (f ξ) ξ) := f.measurable_bind _ hhold
      have hstate : Measurable (fun ξ : L → ℝ =>
          (competingClockStep S (competingClockMemory S c₀ ξ n)).2.state) := by
        obtain ⟨g, hg, _⟩ := competingClockMemory_simple S c₀ (n + 1)
        convert g.measurable using 1
        ext ξ
        exact (hg ξ).symm
      apply Measurable.prodMk _ hstate
      convert ht using 1
      ext ξ
      rw [hf]
      simp only [competingClockStep, hold]
      split_ifs <;> rfl

private theorem competingClockMemory_used_simple [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    ∃ f : MeasureTheory.SimpleFunc (L → ℝ) (Finset L),
      ∀ ξ, f ξ = (competingClockMemory S c₀ ξ n).used := by
  induction n with
  | zero => exact ⟨SimpleFunc.const _ (S.active c₀), fun _ => rfl⟩
  | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨f, hf, _⟩ := competingClockMemory_simple S c₀ (n + 1)
      refine ⟨u.bind (fun v => f.map (fun c => v ∪ S.active c)), fun ξ => ?_⟩
      rw [SimpleFunc.bind_apply, SimpleFunc.map_apply, hu, hf,
        competingClockMemory_used_succ]

/-- The whole trajectory sequence is measurable as a function of its source clocks. -/
theorem measurable_competingClockTrajectory [LinearOrder L] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) :
    Measurable (competingClockTrajectory S c₀) := by
  exact Measurable.of_eval (measurable_competingClockTrajectory_apply S c₀)

/-- Each observed finite prefix is measurable. -/
theorem measurable_competingClockPrefix [LinearOrder L] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Measurable (fun ξ : L → ℝ => competingClockPrefix S c₀ ξ n) := by
  exact Measurable.of_eval fun i => measurable_competingClockTrajectory_apply S c₀ (i.1 + 1)

/-- Each public residual vector is measurable. The discrete-state interface retains the
discrete measurable-space instance although the finite-range proof works without it. -/
@[nolint unusedArguments]
theorem measurable_competingClockResidual [LinearOrder L] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Measurable (fun ξ : L → ℝ => competingClockResidual S c₀ ξ n) := by
  obtain ⟨f, hf, hc⟩ := competingClockMemory_simple S c₀ n
  obtain ⟨u, hu⟩ := competingClockMemory_used_simple S c₀ n
  apply Measurable.of_eval
  intro l
  have hm : MeasurableSet {ξ : L → ℝ | l ∈ S.active (f ξ) ∨ l ∉ u ξ} := by
    apply MeasurableSet.union
    · change MeasurableSet (f ⁻¹' {c | l ∈ S.active c})
      exact f.measurableSet_preimage _
    · change MeasurableSet (u ⁻¹' {v | l ∉ v})
      exact u.measurableSet_preimage _
  have hmeas : Measurable (fun ξ : L → ℝ => if l ∈ S.active (f ξ) ∨ l ∉ u ξ then
      (competingClockMemory S c₀ ξ n).clocks l else 0) :=
    Measurable.ite hm (hc l) measurable_const
  convert hmeas using 1
  ext ξ
  simp only [competingClockResidual, hf, hu]

/-- The last observed state, or `c₀` for the empty prefix. -/
private def competingClockHistoryState (c₀ : C) : {n : ℕ} → (Fin n → ℝ × C) → C
  | 0, _ => c₀
  | n + 1, h => (h (Fin.last n)).2

private theorem measurable_competingClockHistoryState [MeasurableSpace C] (c₀ : C) (n : ℕ) :
    Measurable (competingClockHistoryState c₀ (n := n)) := by
  cases n with
  | zero => exact measurable_const
  | succ n => exact (measurable_pi_apply (Fin.last n)).snd

/-- Labels activated in the initial state or in any state of an observed prefix. -/
private def competingClockHistoryUsed [LinearOrder L] (S : CompetingClockSpec C L) (c₀ : C)
    {n : ℕ} (h : Fin n → ℝ × C) : Finset L :=
  S.active c₀ ∪ Finset.univ.biUnion (fun i => S.active (h i).2)


private theorem competingClockHistoryState_prefix [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    competingClockHistoryState c₀ (competingClockPrefix S c₀ ξ n) =
      (competingClockTrajectory S c₀ ξ n).2 := by
  cases n <;> rfl

private theorem competingClockHistoryUsed_prefix [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n) =
      (competingClockMemory S c₀ ξ n).used := by
  exact (competingClockMemory_used_eq_history S c₀ ξ n).symm

/-- Product residual law after a state and used set: original exponentials on active and unused
labels, and deterministic zero on cancelled labels. -/
def competingClockResidualLaw [Fintype L] [LinearOrder L] (S : CompetingClockSpec C L) (c : C)
    (used : Finset L) : Measure (L → ℝ) :=
  Measure.pi fun l => if l ∈ S.active c ∨ l ∉ used then
    expMeasure (S.rate l) else Measure.dirac 0

/-- The residual product law is a probability measure. -/
theorem isProbabilityMeasure_competingClockResidualLaw [Fintype L] [LinearOrder L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) :
    IsProbabilityMeasure (competingClockResidualLaw S c used) := by
  let _ : ∀ l, IsProbabilityMeasure (if l ∈ S.active c ∨ l ∉ used then
      expMeasure (S.rate l) else Measure.dirac 0) := fun l => by
    split_ifs
    · exact isProbabilityMeasure_expMeasure (S.rate_pos l)
    · infer_instance
  unfold competingClockResidualLaw
  infer_instance


private theorem measurable_competingClockHistoryUsed [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Measurable (competingClockHistoryUsed S c₀ (n := n)) := by
  have hcoe : Measurable (fun h : Fin n → ℝ × C =>
      (competingClockHistoryUsed S c₀ h : Set L)) := by
    simp only [competingClockHistoryUsed, Finset.coe_union, Finset.coe_biUnion]
    have hstate : ∀ i : Fin n, Measurable (fun h : Fin n → ℝ × C =>
        (S.active (h i).2 : Set L)) := fun i =>
      (show Measurable (fun c : C => (S.active c : Set L)) from
        Measurable.of_discrete).comp (measurable_pi_apply i).snd
    have hUnion : ∀ s : Finset (Fin n), Measurable (fun h : Fin n → ℝ × C =>
        s.sup (fun i => (S.active (h i).2 : Set L))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sup_empty] using measurable_const
      | insert a s ha ih =>
        simpa only [Finset.sup_insert, Set.sup_eq_union] using (hstate a).union ih
    have hb : Measurable (fun h : Fin n → ℝ × C => ⋃ x ∈ (Finset.univ : Finset (Fin n)),
        (S.active (h x).2 : Set L)) := by
      simpa only [Finset.sup_set_eq_biUnion] using hUnion Finset.univ
    exact Measurable.union measurable_const hb
  have heq : competingClockHistoryUsed S c₀ (n := n) = fun h =>
      (competingClockHistoryUsed S c₀ h : Set L).toFinite.toFinset := by
    funext h
    ext l
    simp
  rw [heq]
  exact (show Measurable (fun s : Set L => s.toFinite.toFinset) from
    Measurable.of_discrete).comp hcoe

/-- Measurability of the history-indexed product residual law. The residual law depends on the
history only through the pair (active set of the last state, used set), which has finite range
because `L` is finite; holding times range over `ℝ`. -/
private theorem measurable_competingClockResidualLaw_history [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Measurable (fun h : Fin n → ℝ × C =>
      competingClockResidualLaw S (competingClockHistoryState c₀ h)
        (competingClockHistoryUsed S c₀ h)) := by
  have hs := measurable_competingClockHistoryState c₀ n
  have ha : Measurable (fun h : Fin n → ℝ × C =>
      S.active (competingClockHistoryState c₀ h)) :=
    (show Measurable S.active from Measurable.of_discrete).comp hs
  have hu : Measurable (competingClockHistoryUsed S c₀ (n := n)) := by
    have hcoe : Measurable (fun h : Fin n → ℝ × C =>
        (competingClockHistoryUsed S c₀ h : Set L)) := by
      simp only [competingClockHistoryUsed, Finset.coe_union, Finset.coe_biUnion]
      have hstate : ∀ i : Fin n, Measurable (fun h : Fin n → ℝ × C =>
          (S.active (h i).2 : Set L)) := fun i =>
        (show Measurable (fun c : C => (S.active c : Set L)) from
          Measurable.of_discrete).comp (measurable_pi_apply i).snd
      have hUnion : ∀ s : Finset (Fin n), Measurable (fun h : Fin n → ℝ × C =>
          s.sup (fun i => (S.active (h i).2 : Set L))) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.sup_empty]
            exact measurable_const
        | insert a s ha ih =>
            simp only [Finset.sup_insert]
            exact (hstate a).union ih
      have hb : Measurable (fun h : Fin n → ℝ × C => ⋃ x ∈ (Finset.univ : Finset (Fin n)),
          (S.active (h x).2 : Set L)) := by
        simpa only [Finset.sup_set_eq_biUnion] using hUnion Finset.univ
      apply Measurable.union measurable_const
      exact hb
    have heq : competingClockHistoryUsed S c₀ (n := n) = fun h =>
        (competingClockHistoryUsed S c₀ h : Set L).toFinite.toFinset := by
      funext h
      ext l
      simp
    rw [heq]
    exact (show Measurable (fun s : Set L => s.toFinite.toFinset) from
      Measurable.of_discrete).comp hcoe
  let q : Finset L × Finset L → Measure (L → ℝ) := fun p =>
    Measure.pi fun l => if l ∈ p.1 ∨ l ∉ p.2 then
      expMeasure (S.rate l) else Measure.dirac 0
  have hq : Measurable q := measurable_of_finite q
  exact hq.comp (ha.prodMk hu)

/-- The regular residual product kernel indexed by an observed holding/state prefix. -/
@[no_expose]
def competingClockResidualKernel [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    Kernel (Fin n → ℝ × C) (L → ℝ) where
  toFun h := competingClockResidualLaw S (competingClockHistoryState c₀ h)
    (competingClockHistoryUsed S c₀ h)
  measurable' := measurable_competingClockResidualLaw_history S c₀ n

/-- The empty-history residual kernel is the full product at the initial state and active set. -/
theorem competingClockResidualKernel_zero_apply [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (h : Fin 0 → ℝ × C) :
    competingClockResidualKernel S c₀ 0 h =
      competingClockResidualLaw S c₀ (S.active c₀) := by
  simp [competingClockResidualKernel, competingClockHistoryState,
    competingClockHistoryUsed]

/-- At a nonempty history, the residual kernel reads the last state and every active set observed
in the initial state and prefix. -/
theorem competingClockResidualKernel_succ_apply [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) (h : Fin (n + 1) → ℝ × C) :
    competingClockResidualKernel S c₀ (n + 1) h =
      competingClockResidualLaw S (h (Fin.last n)).2
        (S.active c₀ ∪ Finset.univ.biUnion (fun i => S.active (h i).2)) := by
  rfl

/-- The residual product kernel is Markov. This is an ordinary theorem for local installation. -/
theorem isMarkovKernel_competingClockResidualKernel [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) (n : ℕ) :
    IsMarkovKernel (competingClockResidualKernel S c₀ n) := by
  constructor
  intro h
  exact isProbabilityMeasure_competingClockResidualLaw S _ _

