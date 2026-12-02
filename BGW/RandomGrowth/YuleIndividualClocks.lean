/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.Yule
public import BGW.Probability.ExponentialRace
public import BGW.Probability.ExponentialResidual
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Individual clocks of the Yule process

Residual live clocks produce the Yule holding times. At each birth the lexicographically earliest
clock wins, its residual is subtracted from every survivor, and two fresh source clocks are added.
Births are indexed from zero, with `n + 1` live clocks before birth `n`. For `0 < lam`,
`yuleClockGapPrefix_law` identifies each finite gap prefix with the corresponding Yule holding-law
prefix, and `iIndepFun_yuleClockGap` proves joint independence of the gaps.
-/

@[expose] public section

namespace BGW.RandomGrowth

open MeasureTheory ProbabilityTheory
open BGW.Probability

/-- The index of an earliest live clock, breaking ties by the smaller `Fin` index. The pairs are
compared in `Lex (ℝ × Fin (n+1))` via `toLex`, making this a total deterministic choice on every
real clock vector. The default product order would instead be componentwise and select index `0`.
-/
noncomputable def yuleClockWinner {n : ℕ} (clock : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  (ofLex (Finset.univ.inf' Finset.univ_nonempty
    (fun i => toLex (clock i, i)))).2

/-- The selected winner has minimum clock value. The index component is used only to break ties.
-/
theorem yuleClockWinner_clock_le {n : ℕ} (clock : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    clock (yuleClockWinner clock) ≤ clock j := by
  have h := Finset.inf'_le (fun i => toLex (clock i, i)) (Finset.mem_univ j)
  have hdef : toLex (clock (yuleClockWinner clock), yuleClockWinner clock) =
      Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i)) := by
    let m := Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i))
    obtain ⟨b, _, hb⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp (le_refl m)
    have heq : m = toLex (clock b, b) :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ b)) hb
    have hw : yuleClockWinner clock = b := by
      change (ofLex m).2 = b
      rw [heq]
      rfl
    rw [hw, ← heq]
  rw [← hdef, Prod.Lex.toLex_le_toLex] at h
  exact h.elim (fun hlt => hlt.le) (fun heq => heq.1.le)

/-- Among indices attaining the minimum clock value, the winner has the least index. -/
theorem yuleClockWinner_le_of_clock_eq {n : ℕ} (clock : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : clock j = clock (yuleClockWinner clock)) :
    yuleClockWinner clock ≤ j := by
  have h := Finset.inf'_le (fun i => toLex (clock i, i)) (Finset.mem_univ j)
  have hdef : toLex (clock (yuleClockWinner clock), yuleClockWinner clock) =
      Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i)) := by
    let m := Finset.univ.inf' Finset.univ_nonempty (fun i => toLex (clock i, i))
    obtain ⟨b, _, hb⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp (le_refl m)
    have heq : m = toLex (clock b, b) :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ b)) hb
    have hw : yuleClockWinner clock = b := by
      change (ofLex m).2 = b
      rw [heq]
      rfl
    rw [hw, ← heq]
  rw [← hdef, Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, hle⟩
  · exact (hlt.ne hj.symm).elim
  · simpa only [yuleClockWinner, toLex_ofLex] using hle

/-- On a strict-winner event, the lexicographic winner is that event's distinguished index. -/
theorem yuleClockWinner_eq_of_mem_clockWins {n : ℕ} {i : Fin (n + 1)}
    {clock : Fin (n + 1) → ℝ} (h : clock ∈ clockWins i) :
    yuleClockWinner clock = i := by
  by_contra hne
  exact (h (yuleClockWinner clock) hne).not_ge
    (yuleClockWinner_clock_le clock i)

/-- The `BGW.Probability.earliestClock` functional is the winning individual's clock. -/
theorem earliestClock_eq_apply_yuleClockWinner {n : ℕ} (clock : Fin (n + 1) → ℝ) :
    earliestClock clock = clock (yuleClockWinner clock) := by
  apply le_antisymm
  · exact Finset.inf'_le clock (Finset.mem_univ _)
  · exact Finset.le_inf' Finset.univ_nonempty clock fun j _ => yuleClockWinner_clock_le clock j

/-- An index wins exactly when its clock is minimal and strictly below every smaller index's
clock. -/
theorem yuleClockWinner_eq_iff {n : ℕ} (clock : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    yuleClockWinner clock = i ↔
      (∀ j, clock i ≤ clock j) ∧ ∀ j, j < i → clock i < clock j := by
  constructor
  · rintro rfl
    refine ⟨fun j => yuleClockWinner_clock_le clock j, fun j hj => ?_⟩
    exact lt_of_le_of_ne (yuleClockWinner_clock_le clock j) fun heq =>
      (hj.not_ge (yuleClockWinner_le_of_clock_eq clock j heq.symm)).elim
  · rintro ⟨hmin, hstrict⟩
    have heq : clock i = clock (yuleClockWinner clock) :=
      le_antisymm (hmin _) (yuleClockWinner_clock_le clock i)
    apply le_antisymm (yuleClockWinner_le_of_clock_eq clock i heq)
    by_contra hnot
    exact (hstrict _ (lt_of_not_ge hnot)).not_ge (yuleClockWinner_clock_le clock i)

/-- The deterministic winner function is measurable. -/
theorem measurable_yuleClockWinner (n : ℕ) :
    Measurable (yuleClockWinner (n := n)) := by
  apply measurable_to_countable'
  intro i
  have heq : {clock | yuleClockWinner clock = i} =
      {clock | (∀ j, clock i ≤ clock j) ∧ ∀ j, j < i → clock i < clock j} := by
    ext clock
    exact yuleClockWinner_eq_iff clock i
  change MeasurableSet {clock | yuleClockWinner clock = i}
  rw [heq]
  apply MeasurableSet.inter
  · have hle : (fun clock : Fin (n + 1) → ℝ => ∀ j, clock i ≤ clock j) =
        ⋂ j, {clock | clock i ≤ clock j} := by
      funext clock
      apply propext
      change _ ↔ clock ∈ ⋂ j, {clock | clock i ≤ clock j}
      constructor
      · intro h
        exact Set.mem_iInter.2 h
      · intro h j
        exact Set.mem_iInter.1 h j
    rw [hle]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (show Measurable (fun clock : Fin (n + 1) → ℝ => clock i) from
        measurable_pi_apply i) (measurable_pi_apply j)
  · have hlt : (fun clock : Fin (n + 1) → ℝ => ∀ j, j < i → clock i < clock j) =
        ⋂ j, {clock | j < i → clock i < clock j} := by
      funext clock
      apply propext
      change _ ↔ clock ∈ ⋂ j, {clock | j < i → clock i < clock j}
      constructor
      · intro h
        exact Set.mem_iInter.2 h
      · intro h j
        exact Set.mem_iInter.1 h j
    rw [hlt]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < i
    · simpa [hj] using measurableSet_lt
        (show Measurable (fun clock : Fin (n + 1) → ℝ => clock i) from
          measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hj]

/-- The live residual clocks before birth `n`. Initially there is one clock `ξ 0`. At a birth,
remove the winner, subtract its time from every survivor, and append two fresh clocks. -/
noncomputable def yuleClocks (ξ : ℕ → ℝ) : (n : ℕ) → Fin (n + 1) → ℝ
  | 0 => fun _ => ξ 0
  | n + 1 =>
      let previous := yuleClocks ξ n
      let winner := yuleClockWinner previous
      @Fin.addCases n 2 (fun _ => ℝ)
        (fun j => previous (winner.succAbove j) - earliestClock previous)
        (fun j => ξ (2 * n + 1 + (j : ℕ)))

/-- The sole initial clock is source clock zero. -/
@[simp] theorem yuleClocks_zero (ξ : ℕ → ℝ) (i : Fin 1) :
    yuleClocks ξ 0 i = ξ 0 := by
  rfl

/-- After birth `n`, an initial-segment coordinate is a survivor, reindexed by
`winner.succAbove`, with the elapsed earliest time subtracted. -/
theorem yuleClocks_succ_survivor (ξ : ℕ → ℝ) (n : ℕ) (j : Fin n) :
    yuleClocks ξ (n + 1) (Fin.castAdd 2 j) =
      yuleClocks ξ n ((yuleClockWinner (yuleClocks ξ n)).succAbove j) -
        earliestClock (yuleClocks ξ n) := by
  rw [yuleClocks, Fin.addCases_left]

/-- After birth `n`, each of the final two coordinates is a fresh, previously unused source
clock. -/
@[simp] theorem yuleClocks_succ_fresh (ξ : ℕ → ℝ) (n : ℕ) (j : Fin 2) :
    yuleClocks ξ (n + 1) (Fin.natAdd n j) = ξ (2 * n + 1 + (j : ℕ)) := by
  rw [yuleClocks, Fin.addCases_right]

private theorem measurable_eval_fin {n : ℕ} :
    Measurable (fun z : (Fin n → ℝ) × Fin n => z.1 z.2) := by
  have heq : (fun z : (Fin n → ℝ) × Fin n => z.1 z.2) =
      fun z => ∑ i, if z.2 = i then z.1 i else 0 := by
    funext z
    simp
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    ((measurable_pi_apply i).comp measurable_fst) measurable_const

/-- Every finite vector of live clocks is measurable in its source path. -/
theorem measurable_yuleClocks (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => yuleClocks ξ n) := by
  induction n with
  | zero => exact Measurable.of_eval fun _ => measurable_pi_apply 0
  | succ n ih =>
      apply Measurable.of_eval
      intro i
      refine @Fin.addCases n 2 (fun i => Measurable (fun ξ : ℕ → ℝ =>
        yuleClocks ξ (n + 1) i)) ?_ ?_ i
      · intro j
        simp only [yuleClocks_succ_survivor]
        have hw : Measurable (fun ξ : ℕ → ℝ => yuleClockWinner (yuleClocks ξ n)) :=
          (measurable_yuleClockWinner n).comp ih
        have hs : Measurable (fun w : Fin (n + 1) => w.succAbove j) :=
          measurable_of_countable _
        exact (measurable_eval_fin.comp (ih.prodMk (hs.comp hw))).sub
            (measurable_earliestClock.comp ih)
      · intro j
        simp only [yuleClocks_succ_fresh]
        exact measurable_pi_apply _

/-- The holding time before birth `n`, namely the earliest of its `n+1` live clocks. -/
noncomputable def yuleClockGap (ξ : ℕ → ℝ) (n : ℕ) : ℝ :=
  earliestClock (yuleClocks ξ n)

/-- Every individual-clock holding time is measurable. -/
theorem measurable_yuleClockGap (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => yuleClockGap ξ n) := by
  exact measurable_earliestClock.comp (measurable_yuleClocks n)

/-- The vector of the first `m` holding times produced by the live individual clocks. -/
noncomputable def yuleClockGapPrefix (ξ : ℕ → ℝ) (m : ℕ) : Fin m → ℝ :=
  fun i => yuleClockGap ξ (i : ℕ)

/-- Every finite individual-clock gap prefix is measurable. -/
theorem measurable_yuleClockGapPrefix (m : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ m) := by
  exact Measurable.of_eval fun i => measurable_yuleClockGap (i : ℕ)

/-- The canonical source of independent rate-`lam` exponential clocks. This is the coercion of
`RealWalk.iidLaw`; positive rate is part of the source-law domain. Rates `lam ≤ 0` are not
modelled, while `yuleHoldingLaw lam` is the zero measure there. -/
noncomputable def yuleClockSourceLaw (lam : ℝ) (hlam : 0 < lam) : Measure (ℕ → ℝ) :=
  (RealWalk.iidLaw ⟨expMeasure lam, isProbabilityMeasure_expMeasure hlam⟩ :
    Measure (ℕ → ℝ))

/-- The canonical individual-clock source is a probability measure at positive rate. This
ordinary theorem is intended for installation with `letI`, not as a global instance. -/
theorem isProbabilityMeasure_yuleClockSourceLaw (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (yuleClockSourceLaw lam hlam) := by
  exact inferInstanceAs (IsProbabilityMeasure
    (RealWalk.iidLaw ⟨expMeasure lam, isProbabilityMeasure_expMeasure hlam⟩ :
      Measure (ℕ → ℝ)))

/-- Every source coordinate has the prescribed exponential law under the canonical source. This
is the exponential-measure specialization of `RealWalk.map_coord`. -/
theorem yuleClockSourceLaw_map_eval (lam : ℝ) (hlam : 0 < lam) (i : ℕ) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => ξ i) = expMeasure lam := by
  exact RealWalk.map_coord ⟨expMeasure lam, isProbabilityMeasure_expMeasure hlam⟩ i

private theorem measurable_snoc {n : ℕ} :
    Measurable (fun z : (Fin n → ℝ) × ℝ => (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases (motive := fun i => Measurable (fun z : (Fin n → ℝ) × ℝ =>
    (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ) i)) ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply _).comp measurable_fst

private theorem measure_pi_snoc {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi (fun i : Fin n => μ (Fin.castSucc i))).prod (μ (Fin.last n))).map
      (fun z => (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply measurable_snoc (MeasurableSet.univ_pi hA)]
  have hpre : (fun z => (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ)) ⁻¹'
      Set.univ.pi A = (Set.univ.pi (fun i : Fin n => A (Fin.castSucc i))) ×ˢ
        A (Fin.last n) := by
    ext z
    constructor
    · intro h
      exact ⟨fun i _ => by simpa using h (Fin.castSucc i) (Set.mem_univ _),
        by simpa using h (Fin.last n) (Set.mem_univ _)⟩
    · rintro ⟨hleft, hright⟩ i _
      refine Fin.lastCases (motive := fun i =>
        (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ) i ∈ A i) ?_ (fun j => ?_) i
      · simpa using hright
      · simpa using hleft j (Set.mem_univ _)
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]

private theorem measurable_addCases {n : ℕ} :
    Measurable (fun z : (Fin n → ℝ) × (Fin 2 → ℝ) =>
      (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ)) := by
  apply Measurable.of_eval
  intro i
  refine @Fin.addCases n 2 (fun i => Measurable (fun z : (Fin n → ℝ) × (Fin 2 → ℝ) =>
    (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ) i)) ?_ ?_ i
  · intro j
    simp only [Fin.addCases_left]
    exact (measurable_pi_apply _).comp measurable_fst
  · intro j
    simp only [Fin.addCases_right]
    exact (measurable_pi_apply _).comp measurable_snd

private theorem measure_pi_addCases {n : ℕ} (μ : Fin (n + 2) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi (fun i : Fin n => μ (Fin.castAdd 2 i))).prod
      (Measure.pi (fun i : Fin 2 => μ (Fin.natAdd n i)))).map
        (fun z => (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ)) = Measure.pi μ := by
  symm
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply measurable_addCases (MeasurableSet.univ_pi hA)]
  have hpre : (fun z => (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ)) ⁻¹'
      Set.univ.pi A = (Set.univ.pi (fun i : Fin n => A (Fin.castAdd 2 i))) ×ˢ
        Set.univ.pi (fun i : Fin 2 => A (Fin.natAdd n i)) := by
    ext z
    constructor
    · intro h
      exact ⟨fun i _ => by simpa using h (Fin.castAdd 2 i) (Set.mem_univ _),
        fun i _ => by simpa using h (Fin.natAdd n i) (Set.mem_univ _)⟩
    · rintro ⟨hleft, hright⟩ i _
      refine @Fin.addCases n 2 (fun i =>
        (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ) i ∈ A i) ?_ ?_ i
      · intro j
        simpa using hleft j (Set.mem_univ _)
      · intro j
        simpa using hright j (Set.mem_univ _)
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let f : Fin (n + 2) → ENNReal := fun i => μ i (A i)
  calc
    _ = ∏ i : Fin n ⊕ Fin 2, f (finSumFinEquiv i) := by
      rw [Fintype.prod_sum_type]
      rfl
    _ = _ := finSumFinEquiv.prod_comp f

private theorem residual_fin_law {n : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (i : Fin (n + 1)) :
    (((Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)).restrict (clockWins i)).map
      (fun c => (earliestClock c, fun j : Fin n =>
        c (i.succAbove j) - earliestClock c))) =
      ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        ((expMeasure (∑ _ : Fin (n + 1), lam)).prod
          (Measure.pi (fun _ : Fin n => expMeasure lam))) := by
  classical
  let _ : DecidableEq (Fin (n + 1)) := Classical.decEq _
  let _ : ∀ j : Fin (n + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : {j : Fin (n + 1) // j ≠ i}, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let e := finSuccAboveEquiv i
  let rmap := (MeasurableEquiv.piCongrLeft
    (fun _ : {j : Fin (n + 1) // j ≠ i} => ℝ) e).symm
  let RMap : ℝ × ({j : Fin (n + 1) // j ≠ i} → ℝ) → ℝ × (Fin n → ℝ) :=
    Prod.map id rmap
  have hRMap : Measurable RMap := measurable_id.prodMap rmap.measurable
  let Tsub : (Fin (n + 1) → ℝ) → ℝ × ({j : Fin (n + 1) // j ≠ i} → ℝ) := fun c =>
    (earliestClock c, fun j => c j - earliestClock c)
  let Tfin : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun c =>
    (earliestClock c, fun j => c (i.succAbove j) - earliestClock c)
  change ((Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)).restrict
    (clockWins i)).map Tfin = _
  have hTsub : Measurable Tsub := measurable_earliestClock.prodMk <|
    Measurable.of_eval fun j => (measurable_pi_apply (j : Fin (n + 1))).sub
      measurable_earliestClock
  have hres := independent_exponential_winner_minimum_residual_law
    (fun _ : Fin (n + 1) => lam) (fun _ => hlam) i
  calc
    ((Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)).restrict
        (clockWins i)).map Tfin =
      (((Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)).restrict
        (clockWins i)).map Tsub).map RMap := by
      rw [Measure.map_map hRMap hTsub]
      congr 1
    _ = (ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        ((expMeasure (∑ _ : Fin (n + 1), lam)).prod
          (Measure.pi (fun j : {j : Fin (n + 1) // j ≠ i} => expMeasure lam)))).map
            RMap := by
      exact congrArg (fun μ : Measure (ℝ × ({j : Fin (n + 1) // j ≠ i} → ℝ)) =>
        μ.map RMap) hres
    _ = ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        ((expMeasure (∑ _ : Fin (n + 1), lam)).prod
          (Measure.pi (fun j : {j : Fin (n + 1) // j ≠ i} => expMeasure lam))).map
            RMap := by
      rw [Measure.map_smul _ hRMap.aemeasurable]
    _ = _ := by
      rw [← Measure.map_prod_map _ _ measurable_id rmap.measurable, Measure.map_id]
      have hmap : (Measure.pi (fun j : {j : Fin (n + 1) // j ≠ i} =>
          expMeasure lam)).map rmap = Measure.pi (fun _ : Fin n => expMeasure lam) := by
        let eMap := MeasurableEquiv.piCongrLeft
          (fun _ : {j : Fin (n + 1) // j ≠ i} => ℝ) e
        have hfwd : (Measure.pi (fun _ : Fin n => expMeasure lam)).map eMap =
            Measure.pi (fun j : {j : Fin (n + 1) // j ≠ i} => expMeasure lam) :=
          Measure.pi_map_piCongrLeft e (fun j : {j : Fin (n + 1) // j ≠ i} =>
            expMeasure lam)
        calc
          (Measure.pi (fun j : {j : Fin (n + 1) // j ≠ i} => expMeasure lam)).map
              rmap = ((Measure.pi (fun _ : Fin n => expMeasure lam)).map eMap).map
                eMap.symm := by rw [hfwd]
          _ = (Measure.pi (fun _ : Fin n => expMeasure lam)).map
              (eMap.symm ∘ eMap) := by
            rw [Measure.map_map eMap.symm.measurable eMap.measurable]
          _ = _ := by simp
      rw [hmap]

private noncomputable def yuleGapPi (lam : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun i : Fin n => expMeasure (lam * ((i : ℝ) + 1)))

private noncomputable def yuleLivePi (lam : ℝ) (n : ℕ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)

private noncomputable def yuleStep {n : ℕ}
    (z : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) × (Fin 2 → ℝ)) :
    (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ) :=
  (Fin.snoc z.1.1 (earliestClock z.1.2),
    Fin.addCases (fun j =>
      z.1.2 ((yuleClockWinner z.1.2).succAbove j) - earliestClock z.1.2) z.2)

private theorem measurable_yuleStep (n : ℕ) : Measurable (yuleStep (n := n)) := by
  have hc : Measurable (fun z : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) ×
      (Fin 2 → ℝ) => z.1.2) := measurable_snd.comp measurable_fst
  have hw : Measurable (fun z : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) ×
      (Fin 2 → ℝ) => yuleClockWinner z.1.2) := (measurable_yuleClockWinner n).comp hc
  have hr : Measurable (fun z : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) ×
      (Fin 2 → ℝ) => fun j : Fin n =>
        z.1.2 ((yuleClockWinner z.1.2).succAbove j) - earliestClock z.1.2) := by
    apply Measurable.of_eval
    intro j
    have hs : Measurable (fun w : Fin (n + 1) => w.succAbove j) :=
      measurable_of_countable _
    exact (measurable_eval_fin.comp (hc.prodMk (hs.comp hw))).sub
      (measurable_earliestClock.comp hc)
  exact (measurable_snoc.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_earliestClock.comp hc))).prodMk
      (measurable_addCases.comp (hr.prodMk measurable_snd))

private noncomputable abbrev yuleStepSplit {n : ℕ} (i : Fin (n + 1))
    (z : ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) × (Fin 2 → ℝ)) :
    ((Fin n → ℝ) × (ℝ × (Fin n → ℝ))) × (Fin 2 → ℝ) :=
  Prod.map (Prod.map id (fun c : Fin (n + 1) → ℝ =>
    (earliestClock c, fun j : Fin n => c (i.succAbove j) - earliestClock c))) id z

private noncomputable abbrev yuleStepReassoc {n : ℕ}
    (z : ((Fin n → ℝ) × (ℝ × (Fin n → ℝ))) × (Fin 2 → ℝ)) :
    (((Fin n → ℝ) × ℝ) × (Fin n → ℝ)) × (Fin 2 → ℝ) :=
  Prod.map MeasurableEquiv.prodAssoc.symm id z

private noncomputable abbrev yuleStepFinish {n : ℕ}
    (z : (((Fin n → ℝ) × ℝ) × (Fin n → ℝ)) × (Fin 2 → ℝ)) :
    (Fin (n + 1) → ℝ) × (Fin (n + 2) → ℝ) :=
  Prod.map (fun z : (Fin n → ℝ) × ℝ => Fin.snoc z.1 z.2)
    (fun z : (Fin n → ℝ) × (Fin 2 → ℝ) => Fin.addCases z.1 z.2)
      (MeasurableEquiv.prodAssoc z)

private theorem restricted_yuleStep_law {n : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (i : Fin (n + 1)) :
    ((((yuleGapPi lam n).prod (yuleLivePi lam n)).prod
      (Measure.pi (fun _ : Fin 2 => expMeasure lam))).restrict
        {z | z.1.2 ∈ clockWins i}).map
      ((yuleStepFinish (n := n)) ∘ yuleStepReassoc ∘ yuleStepSplit i) =
      ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        ((yuleGapPi lam (n + 1)).prod (yuleLivePi lam (n + 1))) := by
  let G := yuleGapPi lam n
  let C := yuleLivePi lam n
  let F := Measure.pi (fun _ : Fin 2 => expMeasure lam)
  let E := expMeasure (∑ _ : Fin (n + 1), lam)
  let R := Measure.pi (fun _ : Fin n => expMeasure lam)
  let K := (yuleGapPi lam (n + 1)).prod (yuleLivePi lam (n + 1))
  let _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (lam * ((j : ℝ) + 1))) :=
    fun j => isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  let _ : ∀ j : Fin (n + 1), IsProbabilityMeasure
      (expMeasure (lam * ((j : ℝ) + 1))) :=
    fun j => isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  let _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin (n + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin (n + 2), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin (n + 1 + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure G := by dsimp [G, yuleGapPi]; infer_instance
  let _ : IsProbabilityMeasure C := by dsimp [C, yuleLivePi]; infer_instance
  let _ : IsProbabilityMeasure F := by dsimp [F]; infer_instance
  let _ : IsProbabilityMeasure E := by
    dsimp [E]
    exact isProbabilityMeasure_expMeasure
      (Finset.sum_pos (fun _ _ => hlam) Finset.univ_nonempty)
  let _ : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let T : (Fin (n + 1) → ℝ) → ℝ × (Fin n → ℝ) := fun c =>
    (earliestClock c, fun j => c (i.succAbove j) - earliestClock c)
  have hT : Measurable T := measurable_earliestClock.prodMk <|
    Measurable.of_eval fun j => (measurable_pi_apply (i.succAbove j)).sub
      measurable_earliestClock
  have hM : Measurable (yuleStepSplit i) := by
    change Measurable (Prod.map (Prod.map id T) id)
    exact (measurable_id.prodMap hT).prodMap measurable_id
  have hQ : Measurable (yuleStepReassoc (n := n)) := by
    change Measurable (fun z : ((Fin n → ℝ) × (ℝ × (Fin n → ℝ))) ×
      (Fin 2 → ℝ) => (((z.1.1, z.1.2.1), z.1.2.2), z.2))
    fun_prop
  have hU : Measurable (yuleStepFinish (n := n)) := by
    unfold yuleStepFinish
    exact (measurable_snoc.prodMap measurable_addCases).comp
      MeasurableEquiv.prodAssoc.measurable
  have hW : MeasurableSet (clockWins i : Set (Fin (n + 1) → ℝ)) :=
    measurableSet_clockWins i
  have hrestrict : (((G.prod C).prod F).restrict {z | z.1.2 ∈ clockWins i}) =
      (G.prod (C.restrict (clockWins i))).prod F := by
    have hinner : G.prod (C.restrict (clockWins i)) =
        (G.prod C).restrict (Set.univ ×ˢ clockWins i) := by
      simpa using (Measure.prod_restrict (μ := G) (ν := C) Set.univ (clockWins i))
    rw [hinner]
    symm
    rw [show {z | z.1.2 ∈ clockWins i} =
      (Set.univ ×ˢ clockWins i) ×ˢ Set.univ from by ext z; simp]
    simpa using (Measure.prod_restrict (μ := G.prod C) (ν := F)
      (Set.univ ×ˢ clockWins i) Set.univ)
  have hmapM : (((G.prod (C.restrict (clockWins i))).prod F).map (yuleStepSplit i)) =
      (G.prod ((C.restrict (clockWins i)).map T)).prod F := by
    change (((G.prod (C.restrict (clockWins i))).prod F).map
      (Prod.map (Prod.map id T) id)) = _
    rw [← Measure.map_prod_map _ _ (measurable_id.prodMap hT) measurable_id,
      ← Measure.map_prod_map _ _ measurable_id hT, Measure.map_id, Measure.map_id]
  have hQinv : (G.prod (E.prod R)).map MeasurableEquiv.prodAssoc.symm =
      (G.prod E).prod R := by
    calc
      (G.prod (E.prod R)).map MeasurableEquiv.prodAssoc.symm =
          (((G.prod E).prod R).map MeasurableEquiv.prodAssoc).map
            MeasurableEquiv.prodAssoc.symm := by rw [Measure.prodAssoc_prod]
      _ = _ := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
          MeasurableEquiv.prodAssoc.measurable]
        simp
  have hsnoc : ((G.prod E).map (fun z : (Fin n → ℝ) × ℝ =>
      Fin.snoc z.1 z.2)) = yuleGapPi lam (n + 1) := by
    have hsum : (∑ _ : Fin (n + 1), lam) = lam * ((n : ℝ) + 1) := by
      simp [mul_comm]
    dsimp [E]
    rw [hsum]
    simpa [G, yuleGapPi, mul_comm] using
      (measure_pi_snoc (fun j : Fin (n + 1) => expMeasure (lam * ((j : ℝ) + 1))))
  have hadd : ((R.prod F).map (fun z : (Fin n → ℝ) × (Fin 2 → ℝ) =>
      (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ))) = yuleLivePi lam (n + 1) := by
    dsimp [R, F, yuleLivePi]
    exact @measure_pi_addCases n (fun _ : Fin (n + 2) => expMeasure lam)
      (fun _ => isProbabilityMeasure_expMeasure hlam)
  have hres : (C.restrict (clockWins i)).map T =
      ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) • (E.prod R) := by
    simpa [C, T, E, R, yuleLivePi] using residual_fin_law lam hlam i
  change ((((G.prod C).prod F).restrict {z | z.1.2 ∈ clockWins i}).map
    ((yuleStepFinish (n := n)) ∘ yuleStepReassoc ∘ yuleStepSplit i)) =
      ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) • K
  rw [hrestrict]
  calc
    (((G.prod (C.restrict (clockWins i))).prod F).map
      ((yuleStepFinish (n := n)) ∘ yuleStepReassoc ∘ yuleStepSplit i)) =
        ((((G.prod (C.restrict (clockWins i))).prod F).map
          (yuleStepSplit i)).map yuleStepReassoc).map (yuleStepFinish (n := n)) := by
      rw [← Measure.map_map hU (hQ.comp hM), ← Measure.map_map hQ hM]
    _ = (((G.prod ((C.restrict (clockWins i)).map T)).prod F).map
      yuleStepReassoc).map (yuleStepFinish (n := n)) := by
      rw [hmapM]
    _ = (((G.prod (ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        (E.prod R))).prod F).map yuleStepReassoc).map (yuleStepFinish (n := n)) := by
      rw [hres]
    _ = (ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        (((G.prod E).prod R).prod F)).map (yuleStepFinish (n := n)) := by
      rw [Measure.prod_smul_right, Measure.prod_smul_left,
        Measure.map_smul _ hQ.aemeasurable]
      unfold yuleStepReassoc
      rw [← Measure.map_prod_map _ _ MeasurableEquiv.prodAssoc.symm.measurable
        measurable_id, hQinv, Measure.map_id]
    _ = ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) •
        (((G.prod E).prod R).prod F).map (yuleStepFinish (n := n)) := by
      rw [Measure.map_smul _ hU.aemeasurable]
    _ = _ := by
      unfold yuleStepFinish
      change _ • Measure.map ((Prod.map (fun z : (Fin n → ℝ) × ℝ =>
        (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ))
        (fun z : (Fin n → ℝ) × (Fin 2 → ℝ) =>
          (Fin.addCases z.1 z.2 : Fin (n + 2) → ℝ))) ∘
          MeasurableEquiv.prodAssoc) _ = _
      rw [← Measure.map_map (measurable_snoc.prodMap measurable_addCases)
        MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
        ← Measure.map_prod_map _ _ measurable_snoc measurable_addCases, hsnoc, hadd]

private theorem sum_yule_winner_weights {n : ℕ} (lam : ℝ) (hlam : 0 < lam) :
    (∑ i : Fin (n + 1), (fun _ : Fin (n + 1) =>
      ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam)) i) = 1 := by
  let _ : ∀ j : Fin (n + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let C := Measure.pi (fun _ : Fin (n + 1) => expMeasure lam)
  have hw := independent_exponential_has_winner (fun _ : Fin (n + 1) => lam)
    (fun _ => hlam)
  have hset : MeasurableSet (⋃ i : Fin (n + 1), clockWins i) :=
    MeasurableSet.iUnion measurableSet_clockWins
  have hunion : C (⋃ i : Fin (n + 1), clockWins i) = 1 :=
    (mem_ae_iff_prob_eq_one hset).mp (by
      filter_upwards [hw] with t ht
      rcases ht with ⟨i, hi⟩
      exact Set.mem_iUnion_of_mem i hi)
  rw [measure_iUnion (fun i j hij => clockWins_disjoint hij) measurableSet_clockWins,
    tsum_fintype] at hunion
  simpa only [C, independent_exponential_clock_wins (fun _ : Fin (n + 1) => lam)
    (fun _ => hlam)] using hunion

private theorem yuleStep_law {n : ℕ} (lam : ℝ) (hlam : 0 < lam) :
    ((((yuleGapPi lam n).prod (yuleLivePi lam n)).prod
      (Measure.pi (fun _ : Fin 2 => expMeasure lam))).map yuleStep) =
      (yuleGapPi lam (n + 1)).prod (yuleLivePi lam (n + 1)) := by
  let G := yuleGapPi lam n
  let C := yuleLivePi lam n
  let F := Measure.pi (fun _ : Fin 2 => expMeasure lam)
  let K := (yuleGapPi lam (n + 1)).prod (yuleLivePi lam (n + 1))
  let _ : ∀ j : Fin n, IsProbabilityMeasure (expMeasure (lam * ((j : ℝ) + 1))) :=
    fun j => isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  let _ : ∀ j : Fin (n + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : ∀ j : Fin 2, IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure G := by dsimp [G, yuleGapPi]; infer_instance
  let _ : IsProbabilityMeasure C := by dsimp [C, yuleLivePi]; infer_instance
  let _ : IsProbabilityMeasure F := by dsimp [F]; infer_instance
  let S : Fin (n + 1) → Set (((Fin n → ℝ) × (Fin (n + 1) → ℝ)) × (Fin 2 → ℝ)) :=
    fun i => {z | z.1.2 ∈ clockWins i}
  have hGC : IsProbabilityMeasure (G.prod C) := inferInstance
  have hF : IsProbabilityMeasure F := inferInstance
  have hae : ∀ᵐ z ∂((G.prod C).prod F), ∃ i, z.1.2 ∈ clockWins i := by
    have hmp : MeasurePreserving (fun z : ((Fin n → ℝ) ×
        (Fin (n + 1) → ℝ)) × (Fin 2 → ℝ) => z.1.2) ((G.prod C).prod F) C :=
      measurePreserving_snd.comp measurePreserving_fst
    exact MeasureTheory.QuasiMeasurePreserving.ae hmp.quasiMeasurePreserving
      (independent_exponential_has_winner (fun _ : Fin (n + 1) => lam)
      (fun _ => hlam))
  have hSm (i : Fin (n + 1)) : MeasurableSet (S i) :=
    (measurableSet_clockWins i).preimage (measurable_snd.comp measurable_fst)
  have hSd : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hzi hzj =>
      Set.disjoint_left.mp (clockWins_disjoint hij) hzi hzj
  have hrestrict : (((G.prod C).prod F).restrict (⋃ i, S i)) =
      Measure.sum (fun i => (((G.prod C).prod F).restrict (S i))) :=
    Measure.restrict_iUnion hSd hSm
  have hunion : (((G.prod C).prod F).restrict (⋃ i, S i)) = (G.prod C).prod F :=
    Measure.restrict_eq_self_of_ae_mem (by
      filter_upwards [hae] with z hz
      rcases hz with ⟨i, hi⟩
      exact Set.mem_iUnion_of_mem i hi)
  change (((G.prod C).prod F).map yuleStep) = K
  calc
    (((G.prod C).prod F).map yuleStep) =
        (((G.prod C).prod F).restrict (⋃ i, S i)).map yuleStep := by rw [hunion]
    _ = (Measure.sum (fun i => (((G.prod C).prod F).restrict (S i)))).map
        yuleStep := by rw [hrestrict]
    _ = Measure.sum (fun i => ((((G.prod C).prod F).restrict (S i)).map
        yuleStep)) := Measure.map_sum (measurable_yuleStep n).aemeasurable
    _ = ∑ i : Fin (n + 1), ((((G.prod C).prod F).restrict (S i)).map
        yuleStep) := Measure.sum_fintype _
    _ = ∑ i : Fin (n + 1), (ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam) • K) := by
      apply Finset.sum_congr rfl
      intro i _
      refine (Measure.map_congr ?_).trans (restricted_yuleStep_law lam hlam i)
      filter_upwards [ae_restrict_mem (hSm i)] with z hz
      change ((Fin.snoc z.1.1 (earliestClock z.1.2) : Fin (n + 1) → ℝ),
        (Fin.addCases (fun j => z.1.2 ((yuleClockWinner z.1.2).succAbove j) -
          earliestClock z.1.2) z.2 : Fin (n + 2) → ℝ)) =
        ((Fin.snoc z.1.1 (earliestClock z.1.2) : Fin (n + 1) → ℝ),
          (Fin.addCases (fun j => z.1.2 (i.succAbove j) - earliestClock z.1.2) z.2 :
            Fin (n + 2) → ℝ))
      rw [yuleClockWinner_eq_of_mem_clockWins hz]
    _ = (∑ i : Fin (n + 1), ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam)) • K := by
      rw [Finset.sum_smul]
    _ = K := by
      have hw : (∑ i : Fin (n + 1),
          ENNReal.ofReal (lam / ∑ _ : Fin (n + 1), lam)) = 1 :=
        sum_yule_winner_weights lam hlam
      rw [hw, one_smul]

private noncomputable abbrev yuleJoint (ξ : ℕ → ℝ) (n : ℕ) :=
  (yuleClockGapPrefix ξ n, yuleClocks ξ n)

private noncomputable abbrev yulePad (k : ℕ) (v : Fin k → ℝ) : ℕ → ℝ :=
  fun i => if h : i < k then v ⟨i, h⟩ else 0

private theorem measurable_yuleJoint (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ => yuleJoint ξ n) :=
  (measurable_yuleClockGapPrefix n).prodMk (measurable_yuleClocks n)

private theorem yuleClocks_congr {ξ η : ℕ → ℝ} {n : ℕ}
    (h : ∀ i, i < 2 * n + 1 → ξ i = η i) : yuleClocks ξ n = yuleClocks η n := by
  induction n with
  | zero =>
      funext i
      simp only [yuleClocks_zero]
      exact h 0 (by omega)
  | succ n ih =>
      have hc := ih fun i hi => h i (by omega)
      funext j
      refine @Fin.addCases n 2 (fun j => yuleClocks ξ (n + 1) j =
        yuleClocks η (n + 1) j) ?_ ?_ j
      · intro j
        simp only [yuleClocks_succ_survivor, hc]
      · intro j
        simp only [yuleClocks_succ_fresh]
        exact h _ (by omega)

private theorem yuleJoint_pad (ξ : ℕ → ℝ) (n : ℕ) :
    yuleJoint (yulePad (2 * n + 1) (RealWalk.prefixVec (2 * n + 1) ξ)) n =
      yuleJoint ξ n := by
  apply Prod.ext
  · funext i
    change yuleClockGap _ (i : ℕ) = yuleClockGap ξ (i : ℕ)
    have hi : (i : ℕ) < n := i.isLt
    have hc := yuleClocks_congr (ξ := yulePad (2 * n + 1)
      (RealWalk.prefixVec (2 * n + 1) ξ)) (η := ξ) (n := (i : ℕ)) (by
        intro j hj
        simp [yulePad, RealWalk.prefixVec, show j < 2 * n + 1 by omega])
    unfold yuleClockGap
    rw [hc]
  · exact yuleClocks_congr (by
      intro i hi
      simp [yulePad, RealWalk.prefixVec, hi])

private theorem yuleJoint_succ (ξ : ℕ → ℝ) (n : ℕ) :
    yuleJoint ξ (n + 1) = yuleStep (yuleJoint ξ n,
      RealWalk.blockVec (2 * n + 1) 2 ξ) := by
  apply Prod.ext
  · funext i
    refine Fin.lastCases (motive := fun i => yuleClockGapPrefix ξ (n + 1) i =
      (Fin.snoc (yuleClockGapPrefix ξ n) (earliestClock (yuleClocks ξ n)) :
        Fin (n + 1) → ℝ) i) ?_ (fun j => ?_) i
    · simp [yuleClockGapPrefix, yuleClockGap]
    · simp [yuleClockGapPrefix]
  · funext j
    refine @Fin.addCases n 2 (fun j => yuleClocks ξ (n + 1) j =
      (Fin.addCases (fun j => yuleClocks ξ n
        ((yuleClockWinner (yuleClocks ξ n)).succAbove j) - earliestClock (yuleClocks ξ n))
        (RealWalk.blockVec (2 * n + 1) 2 ξ) : Fin (n + 2) → ℝ) j) ?_ ?_ j
    · intro j
      simpa using yuleClocks_succ_survivor ξ n j
    · intro j
      simp [RealWalk.blockVec]

private theorem yuleJoint_law {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleJoint ξ n) =
      (yuleGapPi lam n).prod (yuleLivePi lam n) := by
  let _ := isProbabilityMeasure_yuleClockSourceLaw lam hlam
  induction n with
  | zero =>
      let empty : Fin 0 → ℝ := fun i => i.elim0
      have hfun : (fun ξ : ℕ → ℝ => yuleJoint ξ 0) =
          fun ξ => (empty, fun _ : Fin 1 => ξ 0) := by
        funext ξ
        apply Prod.ext
        · funext i
          exact i.elim0
        · funext i
          exact yuleClocks_zero ξ i
      have hpi : yuleGapPi lam 0 = Measure.dirac empty := by
        exact Measure.pi_of_empty _ empty
      rw [hfun, hpi]
      let _ : ∀ j : Fin 1, IsProbabilityMeasure (expMeasure lam) := fun _ =>
        isProbabilityMeasure_expMeasure hlam
      let _ : IsProbabilityMeasure (yuleLivePi lam 0) := by
        dsimp [yuleLivePi]
        infer_instance
      have hlive : (expMeasure lam).map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm =
          yuleLivePi lam 0 :=
        (measurePreserving_funUnique (expMeasure lam) (Fin 1)).symm.map_eq
      calc
        (yuleClockSourceLaw lam hlam).map (fun ξ => (empty, fun _ : Fin 1 => ξ 0)) =
            ((yuleClockSourceLaw lam hlam).map
              (fun ξ : ℕ → ℝ => ξ 0)).map
                ((Prod.mk empty) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) := by
          rw [← Measure.map_map measurable_prodMk_left
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable,
            Measure.map_map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
              (measurable_pi_apply 0),
            Measure.map_map measurable_prodMk_left
              ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable.comp
                (measurable_pi_apply 0))]
          apply Measure.map_congr
          exact Filter.Eventually.of_forall fun ξ => by
            apply Prod.ext
            · rfl
            · funext i
              have hi : i = 0 := Subsingleton.elim _ _
              subst i
              rfl
        _ = (((yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => ξ 0)).map
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).map (Prod.mk empty) := by
          rw [← Measure.map_map measurable_prodMk_left
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable]
        _ = (yuleLivePi lam 0).map (Prod.mk empty) := by
          rw [yuleClockSourceLaw_map_eval, hlive]
        _ = _ := by rw [Measure.dirac_prod]
  | succ n ih =>
      let ν : ProbabilityMeasure ℝ := ⟨expMeasure lam, isProbabilityMeasure_expMeasure hlam⟩
      let k := 2 * n + 1
      have hstate : (fun ξ : ℕ → ℝ =>
          yuleJoint (yulePad k (RealWalk.prefixVec k ξ)) n) =
          (fun ξ => yuleJoint ξ n) := by
        funext ξ
        exact yuleJoint_pad ξ n
      have hfresh : (fun ξ : ℕ → ℝ => RealWalk.blockVec 0 2 (RealWalk.shift k ξ)) =
          RealWalk.blockVec k 2 := by
        funext ξ i
        simp [RealWalk.blockVec, RealWalk.shift]
      have hpad : Measurable (yulePad k) := by
        unfold yulePad
        fun_prop
      have hi : IndepFun (fun ξ : ℕ → ℝ => yuleJoint ξ n)
          (RealWalk.blockVec k 2) (RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
        have h := (RealWalk.indepFun_prefix_shift ν k).comp
          (φ := fun v => yuleJoint (yulePad k v) n)
          (ψ := fun ω => RealWalk.blockVec 0 2 ω)
          ((measurable_yuleJoint n).comp hpad) (RealWalk.measurable_blockVec 0 2)
        simp only [Function.comp_def] at h
        rw [show (fun ξ : ℕ → ℝ => yuleJoint (yulePad k (RealWalk.prefixVec k ξ)) n) =
          (fun ξ => yuleJoint ξ n) from hstate, hfresh] at h
        exact h
      have hpair : (yuleClockSourceLaw lam hlam).map
          (fun ξ : ℕ → ℝ => (yuleJoint ξ n, RealWalk.blockVec k 2 ξ)) =
          ((yuleGapPi lam n).prod (yuleLivePi lam n)).prod
            (Measure.pi (fun _ : Fin 2 => expMeasure lam)) := by
        change (RealWalk.iidLaw ν : Measure (ℕ → ℝ)).map
          (fun ξ : ℕ → ℝ => (yuleJoint ξ n, RealWalk.blockVec k 2 ξ)) = _
        have ihn : (RealWalk.iidLaw ν : Measure (ℕ → ℝ)).map
            (fun ξ : ℕ → ℝ => yuleJoint ξ n) =
            (yuleGapPi lam n).prod (yuleLivePi lam n) := by
          change (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleJoint ξ n) = _
          exact ih
        rw [hi.map_prod_eq_prod_map_map (measurable_yuleJoint n).aemeasurable
          (RealWalk.measurable_blockVec k 2).aemeasurable, ihn]
        rw [RealWalk.iidLaw_map_block ν k 2]
        rfl
      calc
        (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleJoint ξ (n + 1)) =
            ((yuleClockSourceLaw lam hlam).map
              (fun ξ : ℕ → ℝ => (yuleJoint ξ n, RealWalk.blockVec k 2 ξ))).map
                yuleStep := by
          rw [Measure.map_map (measurable_yuleStep n)
            ((measurable_yuleJoint n).prodMk (RealWalk.measurable_blockVec k 2))]
          congr 1
          funext ξ
          exact yuleJoint_succ ξ n
        _ = _ := by rw [hpair, yuleStep_law lam hlam]

/-- The first `m` Yule holding times have product exponential law at rates `lam * (i + 1)`. -/
theorem yuleHoldingLaw_map_prefix (lam : ℝ) (hlam : 0 < lam) (m : ℕ) :
    (yuleHoldingLaw lam).map (fun ω : ℕ → ℝ => RealWalk.prefixVec m ω) =
      Measure.pi (fun i : Fin m => expMeasure (lam * ((i : ℝ) + 1))) := by
  let _ : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  rw [yuleHoldingLaw]
  change Measure.map (fun ω (i : Fin m) => ω (i : ℕ))
    (Measure.infinitePi (fun i : ℕ => expMeasure (lam * ((i : ℝ) + 1)))) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

/-- **Individual-clock identification.** Every finite gap-prefix law of the residual/fresh-clock
process is exactly the corresponding finite prefix of `yuleHoldingLaw`, at successive rates
`lam, 2*lam, ...`. This is the finite-prefix form of [Kortchemski2015], Proposition 1.3(i). -/
theorem yuleClockGapPrefix_law (lam : ℝ) (hlam : 0 < lam) (m : ℕ) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ m) =
      (yuleHoldingLaw lam).map (fun ω : ℕ → ℝ => RealWalk.prefixVec m ω) := by
  let _ := isProbabilityMeasure_yuleClockSourceLaw lam hlam
  let _ := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let _ : ∀ j : Fin (m + 1), IsProbabilityMeasure (expMeasure lam) := fun _ =>
    isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (yuleLivePi lam m) := by
    dsimp [yuleLivePi]
    infer_instance
  rw [yuleHoldingLaw_map_prefix lam hlam m]
  have hjoint := yuleJoint_law hlam m
  have hmeas : Measurable (Prod.fst : ((Fin m → ℝ) × (Fin (m + 1) → ℝ)) →
      (Fin m → ℝ)) := measurable_fst
  calc
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleClockGapPrefix ξ m) =
        ((yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleJoint ξ m)).map
          Prod.fst := by
      rw [Measure.map_map hmeas (measurable_yuleJoint m)]
      rfl
    _ = ((yuleGapPi lam m).prod (yuleLivePi lam m)).map Prod.fst := by rw [hjoint]
    _ = _ := by
      rw [Measure.map_fst_prod, measure_univ, one_smul, yuleGapPi]

/-- Before birth `n`, the earliest of the `n+1` live clocks has the Yule holding law at rate
`lam * (n+1)`. -/
theorem yuleClockGap_law (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleClockGap ξ n) =
      expMeasure (lam * ((n : ℝ) + 1)) := by
  let _ := isProbabilityMeasure_yuleClockSourceLaw lam hlam
  let _ : ∀ i : Fin (n + 1),
      IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  have hp := yuleClockGapPrefix_law lam hlam (n + 1)
  rw [yuleHoldingLaw_map_prefix lam hlam (n + 1)] at hp
  have hlast : Measurable (fun v : Fin (n + 1) → ℝ => v (Fin.last n)) :=
    measurable_pi_apply _
  have hmap := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) =>
    μ.map (fun v => v (Fin.last n))) hp
  rw [Measure.map_map hlast (measurable_yuleClockGapPrefix (n + 1))] at hmap
  change (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => yuleClockGap ξ n) =
    (yuleGapPi lam (n + 1)).map (fun v => v (Fin.last n)) at hmap
  have hleft : ((yuleGapPi lam (n + 1)).map fun v => v (Fin.last n)) =
      expMeasure (lam * ((n : ℝ) + 1)) := by
    exact (measurePreserving_eval (fun i : Fin (n + 1) =>
      expMeasure (lam * ((i : ℝ) + 1))) (Fin.last n)).map_eq
  rw [hleft] at hmap
  exact hmap

/-- The entire gap sequence from the individual clocks has the Yule holding law, so results
under that law, such as `yule_nonexplosion`, transport to the individual-clock construction. -/
theorem yuleClockGap_sequence_law (lam : ℝ) (hlam : 0 < lam) :
    (yuleClockSourceLaw lam hlam).map (fun ξ : ℕ → ℝ => fun n => yuleClockGap ξ n) =
      yuleHoldingLaw lam := by
  let _ := isProbabilityMeasure_yuleClockSourceLaw lam hlam
  let _ := isProbabilityMeasure_yuleHoldingLaw lam hlam
  let _ : ∀ i : ℕ, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  apply MeasureTheory.Measure.eq_infinitePi
  intro s t ht
  let m := s.sup id + 1
  let A : Set (Fin m → ℝ) := Set.univ.pi (fun i => if (i : ℕ) ∈ s then t i else Set.univ)
  have hA : MeasurableSet A := MeasurableSet.univ_pi fun i => by
    by_cases hi : (i : ℕ) ∈ s <;> simp [hi, ht]
  have hpre : (fun ξ : ℕ → ℝ => fun n => yuleClockGap ξ n) ⁻¹' Set.pi s t =
      (fun ξ => yuleClockGapPrefix ξ m) ⁻¹' A := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, yuleClockGapPrefix, A, Set.mem_univ,
      true_implies]
    constructor
    · intro h i
      by_cases hi : (i : ℕ) ∈ s
      · simpa [hi] using h i hi
      · simp [hi]
    · intro h i hi
      have him : i < m := by
        dsimp [m]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have := h ⟨i, him⟩
      have hi' : ((⟨i, him⟩ : Fin m) : ℕ) ∈ s := hi
      rw [ite_eq_left hi'] at this
      exact this
  rw [Measure.map_apply (Measurable.of_eval fun n => measurable_yuleClockGap n)
    (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), hpre,
    ← Measure.map_apply (measurable_yuleClockGapPrefix m) hA,
    yuleClockGapPrefix_law lam hlam m, yuleHoldingLaw_map_prefix lam hlam m]
  let _ : ∀ i : Fin m, IsProbabilityMeasure (expMeasure (lam * ((i : ℝ) + 1))) := fun i =>
    isProbabilityMeasure_expMeasure (mul_pos hlam (by positivity))
  change (yuleGapPi lam m) A = _
  dsimp only [yuleGapPi, A]
  rw [Measure.pi_pi]
  classical
  let sf : Finset (Fin m) := Finset.univ.filter fun i => (i : ℕ) ∈ s
  calc
    _ = ∏ i : Fin m, if i ∈ sf then
        expMeasure (lam * ((i : ℝ) + 1)) (t i) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : (i : ℕ) ∈ s <;> simp [sf, hi]
    _ = ∏ i ∈ sf, expMeasure (lam * ((i : ℝ) + 1)) (t i) :=
      Finset.prod_ite_mem_eq sf _
    _ = _ := by
      refine Finset.prod_bij (s := sf) (t := s)
        (fun (i : Fin m) _ => (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi
        simpa [sf] using hi
      · intro i _ j _ hij
        exact Fin.ext hij
      · intro j hj
        have hjm : j < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
        exact ⟨⟨j, hjm⟩, by simp [sf, hj], rfl⟩
      · intro i hi
        rfl

/-- The individual-clock construction produces jointly independent holding times. Together with
`yuleClockGap_law`, this is the independence assertion in [Kortchemski2015],
Proposition 1.3(i). -/
theorem iIndepFun_yuleClockGap (lam : ℝ) (hlam : 0 < lam) :
    iIndepFun (fun (n : ℕ) (ξ : ℕ → ℝ) => yuleClockGap ξ n)
      (yuleClockSourceLaw lam hlam) := by
  let _ := isProbabilityMeasure_yuleClockSourceLaw lam hlam
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_yuleClockGap n)]
  rw [yuleClockGap_sequence_law lam hlam]
  unfold yuleHoldingLaw
  congr 1
  funext i
  exact (yuleClockGap_law lam hlam i).symm

end BGW.RandomGrowth
