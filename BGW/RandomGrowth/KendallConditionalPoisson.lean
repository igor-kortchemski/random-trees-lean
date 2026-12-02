/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.YuleTerminal
import all BGW.RandomGrowth.KendallConditionalPoissonAux
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Kendall's conditional Poisson cylinders

At a positive terminal value `e`, Kendall time is `log (1 + t / e) / lam`. A Yule path evaluated
at this time and decreased by one has the finite-dimensional laws of a unit-rate Poisson process,
independently of the exponential terminal value. The joint statement concerns finitely many
strictly positive, strictly increasing times and integer counts at least one.

The finite cylinder law first samples independent Poisson increments. At coordinate `i`, its mean
is the nonnegative part of `t_i - t_{i-1}`, with `t_{-1} = 0`; inclusive partial sums then give the
counts. `poissonCylinderTimeGap` is the exact consecutive time gap and
`poissonCylinderCountGap` is the corresponding shifted-count increment. Negative time gaps
consequently have mean zero. These totalized values have no probabilistic meaning outside the
stated domain, and natural subtraction similarly totalizes invalid population values.

Source: [Kortchemski2015], Proposition 1.4. Path-level time reversal, functional laws, and
crossing events are outside this finite-dimensional interface.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

noncomputable section

namespace BGW.RandomGrowth

open BGW.Probability

/-- Kendall's logarithmic clock. Outside positive `lam`, positive `e`, and nonnegative `t`, this
totalized real expression is a junk value with no probabilistic interpretation. -/
def kendallTime (lam e t : ℝ) : ℝ :=
  Real.log (1 + t / e) / lam

/-- Kendall time is measurable for every real `t`; its probabilistic meaning requires `0 < lam`,
`0 < e`, and `0 ≤ t`. -/
theorem measurable_kendallTime (lam e : ℝ) :
    Measurable (kendallTime lam e) := by
  exact ((Real.measurable_log.comp (measurable_const.add
    (measurable_id.div_const e))).div_const lam)

/-- For fixed `lam`, Kendall time is jointly measurable in the terminal value and time on all of
`ℝ × ℝ`; the probabilistic domain restrictions are not measurability hypotheses. -/
theorem measurable_kendallTime_joint (lam : ℝ) :
    Measurable (fun z : ℝ × ℝ => kendallTime lam z.1 z.2) := by
  exact ((Real.measurable_log.comp (measurable_const.add
    (measurable_snd.div measurable_fst))).div_const lam)

/-- The shifted Yule population at Kendall time. Natural subtraction gives zero when the
underlying Yule population is its junk value zero; on valid paths it subtracts the initial
individual. -/
def kendallPopulation (lam : ℝ) (ω : ℕ → ℝ) (e t : ℝ) : ℕ :=
  yulePopulation ω (kendallTime lam e t) - 1

private theorem measurable_yulePopulation_comp {α : Type*} [MeasurableSpace α]
    (ω : α → ℕ → ℝ) (u : α → ℝ) (hω : ∀ n, Measurable fun a => ω a n)
    (hu : Measurable u) :
    Measurable fun a => yulePopulation (ω a) (u a) := by
  have hJ (n : ℕ) : Measurable fun a => RealWalk.partialSum (ω a) n := by
    unfold RealWalk.partialSum
    exact Finset.measurable_sum _ fun i _ => hω i
  have hcross (n : ℕ) : MeasurableSet {a | u a < RealWalk.partialSum (ω a) n} :=
    measurableSet_lt hu (hJ n)
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | yulePopulation (ω a) (u a) = k}
  cases k with
  | zero =>
      have heq : {a | yulePopulation (ω a) (u a) = 0} =
          {a | u a < RealWalk.partialSum (ω a) 0} ∪
            ⋂ n, {a | RealWalk.partialSum (ω a) n ≤ u a} := by
        ext a
        simp [yulePopulation, Set.eq_empty_iff_forall_notMem, not_lt]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_le (hJ n) hu)
  | succ k =>
      have heq : {a | yulePopulation (ω a) (u a) = k + 1} =
          {a | u a < RealWalk.partialSum (ω a) (k + 1)} ∩
            ⋂ j : Fin (k + 1), {a | RealWalk.partialSum (ω a) j ≤ u a} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        change sInf {n : ℕ | u a < RealWalk.partialSum (ω a) n} = k + 1 ↔ _
        constructor
        · intro h
          have hne : {n : ℕ | u a < RealWalk.partialSum (ω a) n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_lt.mp
            change (j : ℕ) ∉ {n : ℕ | u a < RealWalk.partialSum (ω a) n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | u a < RealWalk.partialSum (ω a) n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | u a < RealWalk.partialSum (ω a) n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge (hbefore ⟨sInf {n | u a < RealWalk.partialSum (ω a) n},
            hlt⟩)) hmem
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_le (hJ j) hu)

/-- For fixed `lam` and `t`, the Kendall population is jointly measurable in the holding-time path
and terminal value. Its fibers are countable Boolean combinations of jointly measurable crossing
events. -/
theorem measurable_kendallPopulation (lam t : ℝ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => kendallPopulation lam z.1 z.2 t) := by
  exact ((measurable_yulePopulation_comp Prod.fst
    (fun z => kendallTime lam z.2 t) (fun n => measurable_pi_apply n |>.comp measurable_fst)
    ((Real.measurable_log.comp (measurable_const.add
      (measurable_const.div measurable_snd))).div_const lam)).sub measurable_const)

/-- Composition with a measurable terminal value makes the random-clock Kendall population
measurable. -/
theorem _root_.Measurable.kendallPopulation {E : (ℕ → ℝ) → ℝ} (hE : Measurable E)
    (lam t : ℝ) :
    Measurable (fun ω => kendallPopulation lam ω (E ω) t) := by
  exact ((measurable_yulePopulation_comp id (fun ω => kendallTime lam (E ω) t)
    (fun n => measurable_pi_apply n) ((Real.measurable_log.comp
      (measurable_const.add (measurable_const.div hE))).div_const lam)).sub measurable_const)

/-- The real gap `t_i - t_{i-1}`, with the convention `t_{-1} = 0`. The predecessor index is
constructed explicitly so the definition also handles the empty cylinder. -/
def poissonCylinderTimeGap {k : ℕ} (t : Fin k → ℝ) (i : Fin k) : ℝ :=
  t i - if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩

/-- The increment `q_i - q_{i-1}` of a shifted count vector `q`, with `q_{-1} = 0`. Natural
subtraction totalizes a decreasing shifted vector; the singleton formula then gives mass zero. -/
def poissonCylinderCountGap {k : ℕ} (q : Fin k → ℕ) (i : Fin k) : ℕ :=
  q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)

/-- The finite-dimensional law of the counts of a unit-rate Poisson process at the times `t`.
Independent Poisson increments have means given by successive real time gaps, totalized by
`Real.toNNReal`; inclusive partial sums produce the cylinder counts. -/
noncomputable def poissonCylinderLaw {k : ℕ} (t : Fin k → ℝ) : Measure (Fin k → ℕ) :=
  (Measure.pi fun i : Fin k =>
    poissonMeasure (poissonCylinderTimeGap t i).toNNReal).map
    (fun x i => Fin.partialSum x i.succ)

/-- A finite Poisson cylinder law is a probability measure, including for negative or zero gaps,
where the corresponding increment is deterministic zero. -/
theorem isProbabilityMeasure_poissonCylinderLaw {k : ℕ} (t : Fin k → ℝ) :
    IsProbabilityMeasure (poissonCylinderLaw t) := by
  unfold poissonCylinderLaw
  infer_instance

/-- The empty Poisson cylinder is Dirac at the unique empty vector. -/
theorem poissonCylinderLaw_empty (t : Fin 0 → ℝ) :
    poissonCylinderLaw t = Measure.dirac default := by
  unfold poissonCylinderLaw
  rw [Measure.pi_of_empty, Measure.map_dirac]
  rfl

private def poissonCylinderPartialSum {k : ℕ} (x : Fin k → ℕ) : Fin k → ℕ :=
  fun i => Fin.partialSum x i.succ

private theorem poissonCylinderPartialSum_zero {k : ℕ} (x : Fin (k + 1) → ℕ) :
    poissonCylinderPartialSum x 0 = x 0 := by
  change Fin.partialSum x 1 = x 0
  rw [show (1 : Fin (k + 2)) = (0 : Fin (k + 1)).succ by rfl,
    Fin.partialSum_succ]
  simp

private theorem poissonCylinderPartialSum_succ {k : ℕ} (x : Fin (k + 1) → ℕ)
    (i : Fin k) :
    poissonCylinderPartialSum x i.succ =
      poissonCylinderPartialSum x i.castSucc + x i.succ := by
  simp [poissonCylinderPartialSum, Fin.partialSum_succ]

private theorem countGap_zero {k : ℕ} (q : Fin (k + 1) → ℕ) :
    poissonCylinderCountGap q 0 = q 0 := by
  simp [poissonCylinderCountGap]

private theorem countGap_succ {k : ℕ} (q : Fin (k + 1) → ℕ) (i : Fin k) :
    poissonCylinderCountGap q i.succ = q i.succ - q i.castSucc := by
  simp only [poissonCylinderCountGap, Fin.val_succ, Nat.add_eq_zero_iff,
    Nat.one_ne_zero, and_false, ↓reduceDIte]
  have hp : (⟨i.val, by omega⟩ : Fin (k + 1)) = i.castSucc := rfl
  convert congrArg (fun j => q i.succ - q j) hp using 1; simp

private theorem countGap_partialSum {k : ℕ} (x : Fin k → ℕ) :
    poissonCylinderCountGap (poissonCylinderPartialSum x) = x := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
      funext i
      induction i using Fin.cases with
      | zero => simp [countGap_zero, poissonCylinderPartialSum_zero]
      | succ i =>
          rw [countGap_succ, poissonCylinderPartialSum_succ,
            Nat.add_sub_cancel_left]

private theorem monotone_partialSum {k : ℕ} (x : Fin k → ℕ) :
    Monotone (poissonCylinderPartialSum x) := by
  cases k with
  | zero => intro i; exact i.elim0
  | succ k =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      rw [poissonCylinderPartialSum_succ]
      exact Nat.le_add_right _ _

private theorem partialSum_countGap {k : ℕ} (q : Fin k → ℕ) (hq : Monotone q) :
    poissonCylinderPartialSum (poissonCylinderCountGap q) = q := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
      funext i
      induction i using Fin.induction with
      | zero => simp [poissonCylinderPartialSum_zero, countGap_zero]
      | succ i ih =>
          rw [poissonCylinderPartialSum_succ, ih, countGap_succ]
          have hle := hq (Fin.castSucc_le_succ i)
          omega

private theorem partialSum_zero {k : ℕ} :
    poissonCylinderPartialSum (0 : Fin k → ℕ) = 0 := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
      funext i
      induction i using Fin.induction with
      | zero => simp [poissonCylinderPartialSum_zero]
      | succ i ih => rw [poissonCylinderPartialSum_succ, ih]; rfl

private theorem partialSum_preimage_singleton {k : ℕ} (q : Fin k → ℕ) :
    poissonCylinderPartialSum ⁻¹' {q} =
      if Monotone q then {poissonCylinderCountGap q} else ∅ := by
  by_cases hq : Monotone q
  · simp only [hq, ↓reduceIte]
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      rw [← h, countGap_partialSum]
    · intro h
      rw [h, partialSum_countGap q hq]
  · simp only [hq, ↓reduceIte]
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    exact hq (h ▸ monotone_partialSum x)

/-- The exact increment-product formula for every shifted count vector `q`, without domain
hypotheses. The predecessor increment is `q 0`, and a nonmonotone `q` has cylinder mass zero. -/
theorem poissonCylinderLaw_singleton {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ) :
    poissonCylinderLaw t {q} =
      if Monotone q then
        ∏ i : Fin k,
          poissonMeasure (poissonCylinderTimeGap t i).toNNReal
            {poissonCylinderCountGap q i}
      else 0 := by
  rw [poissonCylinderLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton q)]
  change (Measure.pi fun i : Fin k =>
    poissonMeasure (poissonCylinderTimeGap t i).toNNReal)
      (poissonCylinderPartialSum ⁻¹' {q}) = _
  rw [partialSum_preimage_singleton]
  split_ifs with hq
  · exact Measure.pi_singleton _ _
  · exact measure_empty

/-- At the zero time vector, every increment vanishes and the cylinder is Dirac at the zero count
vector. -/
@[simp]
theorem poissonCylinderLaw_zero {k : ℕ} :
    poissonCylinderLaw (0 : Fin k → ℝ) = Measure.dirac 0 := by
  classical
  apply Measure.ext_of_singleton
  intro q
  rw [poissonCylinderLaw_singleton]
  by_cases hq : q = 0
  · subst q
    have hmono : Monotone (0 : Fin k → ℕ) := monotone_const
    simp [hmono, poissonCylinderCountGap, poissonCylinderTimeGap,
      poissonMeasure_singleton]
  · have hdirac : (Measure.dirac (0 : Fin k → ℕ)) {q} = 0 := by simp [hq]
    rw [hdirac]
    by_cases hmono : Monotone q
    · simp only [hmono, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i, poissonCylinderCountGap q i ≠ 0 := by
        by_contra h
        push Not at h
        apply hq
        rw [← partialSum_countGap q hmono]
        have hD : poissonCylinderCountGap q = 0 := funext h
        rw [hD, partialSum_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [poissonMeasure_singleton]
      simp [poissonCylinderTimeGap, hi]
    · simp [hmono]

private theorem measurableSet_kendallCylinder {k : ℕ} (lam : ℝ) (t : Fin k → ℝ)
    (n : Fin k → ℕ) (B : Set ℝ) (hB : MeasurableSet B) :
    MeasurableSet {ω | yuleTerminalValue lam ω ∈ B ∧
      ∀ i, kendallPopulation lam ω (yuleTerminalValue lam ω) (t i) = n i - 1} := by
  convert ((measurable_yuleTerminalValue lam) hB).inter (MeasurableSet.iInter fun i =>
    ((measurable_yuleTerminalValue lam).kendallPopulation lam (t i))
      (measurableSet_singleton (n i - 1))) using 1
  ext ω
  simp

private theorem kendallTime_exp (lam e t : ℝ) (hlam : 0 < lam) (he : 0 < e) (ht : 0 ≤ t) :
    e * (Real.exp (lam * kendallTime lam e t) - 1) = t := by
  unfold kendallTime
  rw [mul_div_cancel₀ _ hlam.ne', Real.exp_log (by positivity), add_sub_cancel_left,
    mul_div_cancel₀ _ he.ne']

private theorem yulePopulation_pos_at_nonneg {ω : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hω : Filter.Tendsto (RealWalk.partialSum ω) Filter.atTop Filter.atTop) :
    1 ≤ yulePopulation ω u := by
  have hex : {j | u < RealWalk.partialSum ω j}.Nonempty := by
    obtain ⟨j, hj⟩ := (hω.eventually_gt_atTop u).exists
    exact ⟨j, hj⟩
  have hj : u < RealWalk.partialSum ω (yulePopulation ω u) := Nat.sInf_mem hex
  by_contra h
  have hz : yulePopulation ω u = 0 := by omega
  rw [hz, show RealWalk.partialSum ω 0 = 0 by simp [RealWalk.partialSum]] at hj
  exact (not_lt_of_ge hu) hj

/-- On the holding-time source, the shifted Yule populations at Kendall times are independent of
the terminal value and have the finite-dimensional law of a unit-rate Poisson process. This is
[Kortchemski2015], Proposition 1.4, including its exact terminal-event factorization. -/
theorem yuleHoldingLaw_kendall_cylinder {k : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (t : Fin k → ℝ) (htpos : ∀ i, 0 < t i) (htmono : StrictMono t)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleHoldingLaw lam) {ω | yuleTerminalValue lam ω ∈ B ∧
        ∀ i, kendallPopulation lam ω (yuleTerminalValue lam ω) (t i) = n i - 1} =
      expMeasure 1 B * poissonCylinderLaw t {p | ∀ i, p i = n i - 1} := by
  classical
  let q (i : Fin k) := n i - 1
  let J (ω : ℕ → ℝ) (m : ℕ) :=
    yuleTerminalValue lam ω * (Real.exp (lam * RealWalk.partialSum ω m) - 1)
  let A : Set (ℕ → ℝ) := {ω | yuleTerminalValue lam ω ∈ B ∧
    ∀ i, J ω (q i) ≤ t i ∧ t i < J ω (q i + 1)}
  have hqset : {p | ∀ i, p i = n i - 1} = {q} := by
    ext p
    exact ⟨fun hp => Set.mem_singleton_iff.mpr (funext hp),
      fun hp => congrFun (Set.mem_singleton_iff.mp hp)⟩
  rw [hqset, poissonCylinderLaw_singleton]
  have hE : ∀ᵐ ω ∂yuleHoldingLaw lam, 0 < yuleTerminalValue lam ω := by
    rw [← ae_map_iff (measurable_yuleTerminalValue lam).aemeasurable measurableSet_Ioi,
      yuleHoldingLaw_map_yuleTerminalValue lam hlam]
    have h : ∀ᵐ x ∂expMeasure 1, x ∈ Set.Ioi (0 : ℝ) :=
      (ae_forall_pos_of_exponential (expMeasure 1) (fun _ : Unit => id) (fun _ => 1)
        (fun _ => measurable_id) (fun _ => Measure.map_id)).mono fun x hx => hx ()
    exact h
  have hA : {ω | yuleTerminalValue lam ω ∈ B ∧
      ∀ i, kendallPopulation lam ω (yuleTerminalValue lam ω) (t i) = n i - 1}
        =ᵐ[yuleHoldingLaw lam] A := by
    filter_upwards [hE, yule_strictMono_birthTimes lam hlam, yule_nonexplosion lam hlam]
      with ω hpos hmono htop
    apply propext
    apply and_congr_right'
    apply forall_congr'
    intro i
    let e := yuleTerminalValue lam ω
    let u := kendallTime lam e (t i)
    have hu : 0 ≤ u := div_nonneg (Real.log_nonneg (by
      have := div_nonneg (htpos i).le hpos.le
      linarith)) hlam.le
    have hp := yulePopulation_pos_at_nonneg hu htop
    have hshift : kendallPopulation lam ω e (t i) = n i - 1 ↔
        yulePopulation ω u = n i := by
      change yulePopulation ω u - 1 = n i - 1 ↔ _
      have hi := hn i
      omega
    have hnq : n i = q i + 1 := by
      have hi := hn i
      dsimp [q]
      omega
    rw [hshift, yulePopulation_eq_iff hmono.monotone (hn i)]
    change RealWalk.partialSum ω (q i) ≤ u ∧ u < RealWalk.partialSum ω (n i) ↔ _
    rw [hnq]
    have hF : StrictMono (fun s : ℝ => e * (Real.exp (lam * s) - 1)) := fun a b hab =>
      mul_lt_mul_of_pos_left
        (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hlam)) _) hpos
    have hu' := kendallTime_exp lam e (t i) hlam hpos (htpos i).le
    rw [← hF.le_iff_le, ← hF.lt_iff_lt, hu']
  rw [measure_congr hA]
  by_cases hq : Monotone q
  · rw [ite_eq_left hq]
    exact KendallConditionalPoisson.terminal_transformedBirth_cylinder lam hlam t q
      htpos htmono hq B hB
  · rw [ite_eq_right hq, mul_zero]
    refine (measure_congr (t := (∅ : Set (ℕ → ℝ))) ?_).trans measure_empty
    filter_upwards [hE, yule_strictMono_birthTimes lam hlam] with ω hpos hmono
    change (ω ∈ A) = False
    apply propext
    apply iff_false_intro
    intro h
    apply hq
    intro i j hij
    by_contra! hji
    have hJ : Monotone (J ω) := fun a b hab =>
      mul_le_mul_of_nonneg_left
        (sub_le_sub_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hmono.monotone hab) hlam.le)) _) hpos.le
    have hcounts : q j + 1 ≤ q i := by omega
    have hcross := ((h.2 i).1.trans (htmono.monotone hij)).trans_lt (h.2 j).2
    exact (not_lt_of_ge (hJ hcounts)) hcross

/-- The Kendall cylinder factorization transported from the holding-time source to the canonical
individual-clock source through its entire gap-sequence law. -/
theorem yuleClockSourceLaw_kendall_cylinder {k : ℕ} (lam : ℝ) (hlam : 0 < lam)
    (t : Fin k → ℝ) (htpos : ∀ i, 0 < t i) (htmono : StrictMono t)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (B : Set ℝ) (hB : MeasurableSet B) :
    (yuleClockSourceLaw lam hlam) {ξ | yuleClockTerminalValue lam ξ ∈ B ∧
        ∀ i, kendallPopulation lam (fun j => yuleClockGap ξ j)
          (yuleClockTerminalValue lam ξ) (t i) = n i - 1} =
      expMeasure 1 B * poissonCylinderLaw t {p | ∀ i, p i = n i - 1} := by
  rw [← yuleHoldingLaw_kendall_cylinder lam hlam t htpos htmono n hn B hB,
    ← yuleClockGap_sequence_law lam hlam,
    Measure.map_apply (Measurable.of_eval fun j => measurable_yuleClockGap j)
      (measurableSet_kendallCylinder lam t n B hB)]
  rfl

end BGW.RandomGrowth
