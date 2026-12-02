/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import BGW.Probability.Feller.SemigroupConvergence
import all BGW.Probability.Feller.PathLawConvergenceAuxCore
import all BGW.Probability.Feller.PathLawConvergenceAuxAldous
import all BGW.Probability.Feller.PathLawConvergenceAuxContainment
import all BGW.Probability.Feller.PathLawConvergenceAuxEvaluation
import all BGW.Probability.Feller.PathLawConvergenceAuxZero
import all BGW.Probability.Feller.PathLawConvergenceAuxTightness
import all BGW.Probability.Feller.PathLawConvergenceAuxFiniteD
public import BGW.Skorokhod.AldousCriterion
public import BGW.Skorokhod.MeasurableLaws
import BGW.Skorokhod.MeasurableJumps
import BGW.Skorokhod.MetricAldousModulus
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Data.List.Sort
public import BGW.Skorokhod.PolishTightness
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# From Feller semigroup convergence to fixed-horizon path-law convergence

The state space is a separable locally compact metric space. At zero horizon the initial Dirac
laws determine the path laws. At positive horizon, compact containment and short-time controls
give tightness; finite-dimensional convergence on a dense set containing the terminal time then
identifies every subsequential limit. Ordered cylinders use nested semigroup factors, and the
empty cylinder has value one.

This is the fixed-horizon path-law component of Kallenberg's Theorem 19.25, as cited by
[BertoinKortchemski2016]. No completeness assumption is made on the state space.
-/

/-
The generic mathematical source is Kallenberg's Theorem 19.25,
as cited by [BertoinKortchemski2016] (`selfsimilarlimits_final.tex:367`; `Kal02` is the
article's internal key, not a project bibliography key).

The maintained home is `BGW/Probability/Feller/PathLawConvergence.lean`, namespace
`BGW.Probability.Feller`. The shared definitions and public cylinder characterization come from
`BGW/Probability/Feller/Basic.lean`. `StrongC0ConvergenceOnCompactTime` and the Trotter--Kato
supplier remain in `BGW/Probability/Feller/SemigroupConvergence.lean`.
`BGW/Probability/Feller/GeneratorConvergence.lean` imports both supplier modules and composes
their results with unchanged assumptions and conclusion. The test module imports only the
present module, whose public semigroup-convergence import makes that composition available.

The positive-horizon proof obligations are:
* derive compact-exit bounds on finite time grids using a terminal cutoff `0 ≤ g ≤ 1`, the
  martingale `S_n(T-t)g(X_t)`, expectation near one and convergent starts;
* derive increment controls from ordered cylinders using `f` and `f²`, with finitely many tests
  separating points of the containment compact;
* supply a private metric-valued modulus/Aldous bridge with positive horizon, adaptedness and
  capped stopping-time increments, using `dist` and eventual compact containment;
* approximate bounded stopping times from above by finite-grid times and make the
  sequence-form/diagonal conversion required by the real Aldous supplier from
  `BGW/Skorokhod/AldousCriterion.lean`;
* for the private E-valued tightness bridge, choose a topology-compatible proper metric on a
  state synonym, transport càdlàg paths by the induced `J₁` homeomorphism, and apply
  `isTightMeasureSet_of_cadlagModulus_eventually`. Derive the new-metric modulus bound from
  compact containment and uniform continuity on containment compacts; topological equivalence
  alone does not rewrite `cadlagModulus`. Use singleton tightness for the finite initial segment
  and transport the resulting compact sets back to the original metric.

The ordered-cylinder supplier uses `fellerMarkovCompatible_iff_cylinders`. Its private
finite-dimensional follow-on sorts the times and uses product `C₀` tests, density of finite sums
of such products, probability normalization including the empty cylinder, and the
Stone--Weierstrass/vague-plus-mass-one argument. Cylinder convergence alone is not the marginal
hypothesis of the identification theorem.

The positive-horizon tightness theorem is the analytic-control theorem followed by the private
E-valued bridge. In the main theorem, use `isCompact_closure_of_isTightMeasureSet` directly in
the original topology to extract subsequences, then identify their limits through dense
continuity times and finite-dimensional marginals. No `CompleteSpace` assumption or
[BertoinKortchemski2016] import is introduced. At zero horizon, evaluation at zero and constant
paths give the homeomorphism
with the state space. For negative horizons, `Plimit.horizon_nonneg` makes the assumptions
impossible.

`BGW/Skorokhod/AldousCriterion.lean` supplies the positive-horizon analytic input,
`BGW/Skorokhod/MeasurableLaws.lean` supplies finite-dimensional identification, and
`BGW/Skorokhod/PolishTightness.lean` retains the Prokhorov re-export used for direct
`tight-to-compact` extraction.

Hand checks: trivial semigroups have constant deterministic path laws; constant semigroup and
path-law sequences have constant path-law sequences; deterministic drift on `ℝ`,
`p_x(t) = x + t`, verifies the ordered-cylinder formula and every marginal. At `T = 0`, the
laws are Dirac laws on constant zero-horizon paths indexed by their starts.

Tests in `BGWTest/FellerPathLawConvergenceNarrow.lean`:
* retain the trivial-semigroup, constant-sequence, nonzero-bump, empty-cylinder and zero-horizon
  checks;
* on `ℝ`, use speeds `c_n = 1 + 1/(n+1)`, starts `a_n = 1/(n+1)`, translation semigroups
  `S_n(t)f(x) = f(x+c_n*t)`, path laws `δ_{a_n+c_n·}` and limit `δ_{0+1·}`. Prove that the
  approximating path laws are pairwise distinct, and use a nonzero compactly supported smooth
  bump in a two-time cylinder and a terminal evaluation;
* derive `hS` through the semigroup-convergence theorem from `A_n f = c_n f'` on smooth
  compactly supported tests. Prove
  that the full right-derivative graph of the speed-`c` translation is
  `{(f, c f') | f ∈ C¹(ℝ), f ∈ C₀(ℝ), f' ∈ C₀(ℝ)}`, with smooth compactly supported
  tests graph-norm dense;
* include a generic call on `(0,1)` with its usual incomplete metric;
* add the killing example on `ℕ` with its discrete metric at `T = 1`. The rate-one process
  indexed by `n` jumps from `x` to `x+n`, with `A_n f(x) = f(x+n)-f(x)` (zero for `n = 0`), and
  the semigroups converge to `S∞(t) = e^{-t} id`. Prove that this limit has no
  `HasFellerPathLaw`. For `η = (1-e^{-1})/2` and every compact, hence finite, `K`, also prove
  the claimed compact-containment failure from the jump probability `1-e^{-1}` and escape of the
  post-jump states. Thus the conservativity premise cannot be discarded.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty BoundedContinuousFunction

namespace BGW.Probability.Feller

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Eventually uniform compact containment of the values of a sequence of path laws. The exit
event ranges over all times, hence includes the terminal value when the interval is nonempty;
it is empty when `T < 0`. -/
def PathLawCompactContainment {T : ℝ} (μ : ℕ → ProbabilityMeasure (D T E)) : Prop :=
  ∀ η > 0, ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop,
    ((μ n : Measure (D T E)) {p | ∃ t, p t ∉ K}) ≤ ENNReal.ofReal η

/-- Eventually uniform control of the càdlàg modulus, intended for `0 < T`. It is uninhabited
for every `T ≤ 0`, since no `δ` satisfies `0 < δ < T`. As in CT10, the modulus event has its
outer-measure interpretation when no measurability result is supplied. -/
def PathLawShortTimeControl {T : ℝ} (μ : ℕ → ProbabilityMeasure (D T E)) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ δ > 0, δ < T ∧ ∀ᶠ n in atTop,
    ((μ n : Measure (D T E)) {p | ε < cadlagModulus p δ}) ≤ ENNReal.ofReal η

/-- The two analytic tightness inputs obtained from strong semigroup convergence and convergent
initial states. The limit path law is the conservativity witness excluding the rate-one killing
example on `ℕ`; it need not occur in the conclusion. No complete metric is assumed. -/
@[nolint unusedArguments]
theorem compactContainment_and_shortTimeControl_of_strongC0ConvergenceOnCompactTime
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] {T : ℝ} (hT : 0 < T)
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T))
    (_Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) :
    PathLawCompactContainment (fun n => (P n).pathLaw (x n)) ∧
      PathLawShortTimeControl (fun n => (P n).pathLaw (x n)) := by
  have hcompact : PathLawCompactContainment (fun n => (P n).pathLaw (x n)) :=
    fun η hη => PathLawConvergence.eventually_compact_containment S Slimit P _Plimit hS hx hη
  refine ⟨hcompact, ?_⟩
  exact BGW.Skorokhod.metric_aldous_modulus hT
    (fun n => (P n).pathLaw (x n))
    PathLawConvergence.rawPathFiltration PathLawConvergence.measurable_raw_eval
    (PathLawConvergence.pathLaw_aldous hT S Slimit P hS x hcompact)

set_option linter.unusedSectionVars false in
/-- Ordered-cylinder convergence from the public cylinder characterization and convergent
starts. The empty product, hence the empty-cylinder value, is one on both sides. The local lint
exemptions preserve the existing state instances while the proof uses the canonical path-space
measurable structure. -/
@[nolint unusedArguments]
private theorem tendsto_ordered_cylinders_of_strongC0ConvergenceOnCompactTime
    {T : ℝ} (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T)) (Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) (times : List (Set.Icc (0 : ℝ) T))
    (functions : List C₀(E, ℝ)) (hlength : times.length = functions.length)
    (hordered : times.Pairwise (· ≤ ·)) :
    Tendsto
      (fun n => ∫ p, ((times.zip functions).map fun q => q.2 (p q.1)).prod
        ∂((P n).pathLaw (x n) : Measure (D T E))) atTop
      (𝓝 (∫ p, ((times.zip functions).map fun q => q.2 (p q.1)).prod
        ∂(Plimit.pathLaw xlimit : Measure (D T E)))) := by
  have hP (n : ℕ) := (fellerMarkovCompatible_iff_cylinders (S n) (P n).pathLaw).mp
    (P n).markov (x n) times functions hlength hordered
  have hPlimit := (fellerMarkovCompatible_iff_cylinders Slimit Plimit.pathLaw).mp
    Plimit.markov xlimit times functions hlength hordered
  simp_rw [hP]
  rw [hPlimit]
  have hm := PathLawConvergence.tendsto_mean S Slimit hS hx
    ((times.zip functions).map fun q => (q.1.1.toNNReal, q.2))
  convert hm using 1 <;> simp only [PathLawConvergence.mean_eq_fold] <;> rfl

/-- Weak convergence of every finite evaluation pushforward, obtained from sorted ordered
cylinders, product `C₀` tests and probability normalization, including the empty cylinder. -/
private theorem tendsto_finiteDimensional_of_strongC0ConvergenceOnCompactTime
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]
    {T : ℝ} (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T)) (Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) :
    ∀ s : Finset (Set.Icc (0 : ℝ) T),
      Tendsto
        (fun n => ((P n).pathLaw (x n)).map (fun p : D T E => fun t : s => p t)) atTop
        (𝓝 ((Plimit.pathLaw xlimit).map (fun p : D T E => fun t : s => p t))) := by
  classical
  intro s
  let ev : D T E → (↑s → E) := fun p t => p t.1
  let R : ℕ → ProbabilityMeasure (↑s → E) := fun n => (P n).pathLaw (x n) |>.map ev
  let Q : ProbabilityMeasure (↑s → E) := Plimit.pathLaw xlimit |>.map ev
  have hev : Measurable ev := Measurable.of_eval fun t : s => measurable_eval t.1
  have hmap (μ : ProbabilityMeasure (D T E)) (g : (↑s → E) →ᵇ ℝ) :
      (∫ z, g z ∂((μ.map ev : ProbabilityMeasure (↑s → E)) : Measure (↑s → E))) =
        ∫ p, (g ∘ ev) p ∂(μ : Measure (D T E)) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map hev.aemeasurable (f := fun z => g z)
      g.continuous.aestronglyMeasurable
  change Tendsto (fun n => (P n).pathLaw (x n) |>.map ev) atTop
    (𝓝 (Plimit.pathLaw xlimit |>.map ev))
  change Tendsto R atTop (𝓝 Q)
  apply PathLawConvergence.tendsto_probabilityMeasure_pi_of_cylinders R Q
  · intro t f
    have hc := tendsto_ordered_cylinders_of_strongC0ConvergenceOnCompactTime
      S Slimit P Plimit hS hx [t.1] [f] rfl (by simp)
    have hcoord (μ : ProbabilityMeasure (D T E)) :
        (∫ z, f (z t) ∂((μ.map ev : ProbabilityMeasure (↑s → E)) : Measure (↑s → E))) =
          ∫ p, f (p t.1) ∂(μ : Measure (D T E)) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map hev.aemeasurable (f := fun z => f (z t))
        (f.continuous.comp (continuous_apply t)).aestronglyMeasurable
    have hzip : [t.1].zip [f] = [(t.1, f)] := rfl
    simpa only [R, Q, hcoord, hzip, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] using hc
  · intro l
    let sorted := l.mergeSort (fun a b => decide (a.1 ≤ b.1))
    have hpairs : sorted.Pairwise (fun a b => a.1 ≤ b.1) := by
      let _ : Std.Total (fun a b : (↑s × C₀(E, ℝ)) => a.1 ≤ b.1) :=
        ⟨fun _ _ => le_total _ _⟩
      let _ : IsTrans (↑s × C₀(E, ℝ)) (fun a b => a.1 ≤ b.1) := ⟨fun _ _ _ => le_trans⟩
      exact List.pairwise_mergeSort' _ _
    let times : List (Set.Icc (0 : ℝ) T) := sorted.map fun q => q.1.1
    let functions := sorted.map Prod.snd
    have hlength : times.length = functions.length := by simp [times, functions]
    have hordered : times.Pairwise (· ≤ ·) :=
      hpairs.map (fun a : ↑s × C₀(E, ℝ) => a.1.1) (fun _ _ h => h)
    have hc := tendsto_ordered_cylinders_of_strongC0ConvergenceOnCompactTime
      S Slimit P Plimit hS hx times functions hlength hordered
    have hperm : List.Perm sorted l := List.mergeSort_perm _ _
    have hzip (u : List (↑s × C₀(E, ℝ))) :
        (u.map fun q : ↑s × C₀(E, ℝ) => q.1.1).zip (u.map Prod.snd) =
          u.map (fun q : ↑s × C₀(E, ℝ) => (q.1.1, q.2)) := by
      induction u with
      | nil => rfl
      | cons q u ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    have hprod : PathLawConvergence.cylinderTest sorted = PathLawConvergence.cylinderTest l := by
      exact (hperm.map fun q => PathLawConvergence.liftTest q.1 q.2).prod_eq
    have hc' : Tendsto (fun n => ∫ z, (PathLawConvergence.cylinderTest sorted) z ∂(R n)) atTop
        (𝓝 (∫ z, (PathLawConvergence.cylinderTest sorted) z ∂(Q : Measure (↑s → E)))) := by
      simp only [R, Q]
      simp_rw [hmap]
      simpa only [ev, hzip, times, functions, List.map_map,
        Function.comp_def, PathLawConvergence.cylinderTest_apply] using hc
    rw [hprod] at hc'
    exact hc'

/-- A dense set of times containing the terminal coordinate and avoiding every fixed jump of the
selected path law in the strict interior. At `T = 0`, the singleton time set is used. -/
theorem exists_dense_terminal_times_without_fixed_jumps
    [TopologicalSpace.SeparableSpace E] {T : ℝ} (hT : 0 ≤ T)
    (μlimit : ProbabilityMeasure (D T E)) :
    ∃ continuityTimes : Set (Set.Icc (0 : ℝ) T), Dense continuityTimes ∧
      (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) ∈ continuityTimes ∧
      ∀ t ∈ continuityTimes, t.1 < T →
        (μlimit : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0 := by
  classical
  by_cases hzero : T = 0
  · subst T
    let terminal : Set.Icc (0 : ℝ) 0 := ⟨0, le_rfl, le_rfl⟩
    refine ⟨{terminal}, ?_, mem_singleton _, ?_⟩
    · have huniv : ({terminal} : Set (Set.Icc (0 : ℝ) 0)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro t
        exact mem_singleton_iff.mpr (Subtype.ext (le_antisymm t.2.2 t.2.1))
      rw [huniv]
      exact dense_univ
    · intro t ht hlt
      exact (not_lt_of_ge t.2.1 hlt).elim
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    let terminal : Set.Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
    let bad : Set ℝ := Subtype.val '' {t : Set.Icc (0 : ℝ) T |
      (μlimit : Measure (D T E)) {p | Function.leftLim p t ≠ p t} ≠ 0}
    have hbad : bad.Countable := (countable_setOf_measure_jump_ne_zero μlimit).image _
    have hdenseReal : Dense badᶜ := hbad.dense_compl ℝ
    let good : Set (Set.Icc (0 : ℝ) T) :=
      {t | (μlimit : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0} ∪ {terminal}
    refine ⟨good, ?_, Or.inr (mem_singleton _), ?_⟩
    · rw [Metric.dense_iff]
      intro t r hr
      by_cases ht : (t : ℝ) = T
      · refine ⟨t, Metric.mem_ball_self hr, Or.inr ?_⟩
        exact mem_singleton_iff.mpr (Subtype.ext ht)
      · have htlt : (t : ℝ) < T := lt_of_le_of_ne t.2.2 ht
        obtain ⟨u, hu, htu, hub⟩ := hdenseReal.exists_mem_open isOpen_Ioo
          (Set.nonempty_Ioo.mpr (lt_min htlt (by linarith : (t : ℝ) < (t : ℝ) + r)))
        let v : Set.Icc (0 : ℝ) T :=
          ⟨u, t.2.1.trans htu.le, (hub.trans_le (min_le_left _ _)).le⟩
        refine ⟨v, ?_, Or.inl ?_⟩
        · rw [Metric.mem_ball]
          change dist u (t : ℝ) < r
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
          linarith [hub, min_le_right T ((t : ℝ) + r)]
        · by_contra hv
          exact hu ⟨v, hv, rfl⟩
    · intro t ht hlt
      rcases ht with ht | ht
      · exact ht
      · have heq : t = terminal := mem_singleton_iff.mp ht
        exact (not_lt_of_ge (show T ≤ t.1 from heq ▸ le_rfl) hlt).elim

/-- Identification of a limit by all finite-dimensional laws at a supplied dense set of times
containing the terminal coordinate. In the application that set consists of continuity times of
`Q`; this lets `hQ` pass to its evaluation marginals. An extracted subsequence is supplied to
this theorem as the single sequence `ν`. -/
theorem eq_pathLaw_of_tendsto_finiteDimensional_on_dense
    [TopologicalSpace.SeparableSpace E] {T : ℝ} (hT : 0 ≤ T)
    (ν : ℕ → ProbabilityMeasure (D T E)) (Q μlimit : ProbabilityMeasure (D T E))
    (hQ : Tendsto ν atTop (𝓝 Q))
    (continuityTimes : Set (Set.Icc (0 : ℝ) T)) (hdense : Dense continuityTimes)
    (hterminal : (⟨T, hT, le_rfl⟩ : Set.Icc (0 : ℝ) T) ∈ continuityTimes)
    (hcontinuity : ∀ t ∈ continuityTimes, t.1 < T →
      (Q : Measure (D T E)) {p | Function.leftLim p t ≠ p t} = 0)
    (hmarginals : ∀ s : Finset (Set.Icc (0 : ℝ) T),
      (↑s : Set (Set.Icc (0 : ℝ) T)) ⊆ continuityTimes →
        Tendsto (fun k => (ν k).map (fun p : D T E => fun t : s => p t)) atTop
          (𝓝 (μlimit.map (fun p : D T E => fun t : s => p t)))) :
    Q = μlimit := by
  apply ext_of_finiteDimensional hdense hT hterminal
  intro s hs
  exact tendsto_nhds_unique
    (PathLawConvergence.tendsto_finite_eval_of_tendsto hT ν Q hQ continuityTimes hcontinuity s hs)
    (hmarginals s hs)

set_option linter.unusedSectionVars false in
/-- The direct E-valued tightness bridge from compact containment and short-time control. The
hypothesis `hT` is retained, although `hmod` already forces positivity. Its
proof uses `hT` to shrink the modulus radius, transports a compatible proper metric on a state
synonym, controls the transported modulus on containment compacts, handles the finite initial
segment by singleton tightness, and returns
through the induced path-space homeomorphism. The local lint exemptions preserve the existing
state instances while the proof uses the canonical path-space measurable structure. -/
@[nolint unusedArguments]
private theorem isTightMeasureSet_pathLaw_of_compactContainment_of_shortTimeControl
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] {T : ℝ} (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure (D T E))
    (hcompact : PathLawCompactContainment μ)
    (hmod : PathLawShortTimeControl μ) :
    IsTightMeasureSet (Set.range fun n => (μ n : Measure (D T E))) := by
  have hmod' : PathLawShortTimeControl μ := by
    intro ε hε η hη
    obtain ⟨δ, hδ, hδT, hevent⟩ := hmod ε hε η hη
    refine ⟨min δ (T / 2), lt_min hδ (half_pos hT),
      (min_le_right _ _).trans_lt (half_lt_self hT), ?_⟩
    filter_upwards [hevent] with n hn
    apply (measure_mono ?_).trans hn
    intro p hp
    exact hp.trans_le (cadlagModulus_mono p (min_le_left _ _) hδ hδT)
  exact PathLawConvergence.isTightMeasureSet_of_compact_modulus_transport μ hcompact hmod'

/-- At exactly zero horizon, compatible path laws converge as soon as their starts converge:
their initial marginals are Dirac and every path on the singleton time interval is determined by
its initial value. No semigroup-convergence, tightness, or completeness hypothesis is needed. -/
theorem tendsto_pathLaw_zero_of_convergent_starts
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := 0)) (Plimit : HasFellerPathLaw Slimit (T := 0))
    {x : ℕ → E} {xlimit : E} (hx : Tendsto x atTop (𝓝 xlimit)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  exact PathLawConvergence.tendsto_pathLaw_zero P Plimit hx

/-- Strong semigroup convergence and convergent starts give tight compatible path laws at every
positive horizon. The limit path law is the conservativity witness excluding the rate-one
killing example on `ℕ`; it need not occur in the conclusion. -/
@[nolint unusedArguments]
theorem isTightMeasureSet_pathLaw_of_strongC0ConvergenceOnCompactTime
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] {T : ℝ} (hT : 0 < T)
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T))
    (_Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) :
    IsTightMeasureSet (Set.range fun n => ((P n).pathLaw (x n) : Measure (D T E))) := by
  obtain ⟨hcompact, hmod⟩ :=
    compactContainment_and_shortTimeControl_of_strongC0ConvergenceOnCompactTime
      hT S Slimit P _Plimit hS hx
  exact isTightMeasureSet_pathLaw_of_compactContainment_of_shortTimeControl
    hT (fun n => (P n).pathLaw (x n)) hcompact hmod

/-- Semigroup-to-path-law convergence. For `T > 0`, tightness and the ordered-cylinder
formula identify subsequential limits at continuity times on a dense set containing `T`; for
`T = 0`, `start_law` and paths on the singleton time interval give the initial Dirac
identification. For `T < 0`, the limit path law's nonnegative-horizon field makes the assumptions
impossible. -/
theorem tendsto_pathLaw_of_strongC0ConvergenceOnCompactTime
    [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E] {T : ℝ}
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T)) (Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  rcases lt_trichotomy T 0 with hneg | hzero | hpos
  · exact (not_lt_of_ge Plimit.horizon_nonneg hneg).elim
  · subst T
    exact tendsto_pathLaw_zero_of_convergent_starts S Slimit P Plimit hx
  · have htight := isTightMeasureSet_pathLaw_of_strongC0ConvergenceOnCompactTime
      hpos S Slimit P Plimit hS hx
    have htight' : IsTightMeasureSet
        {((μ : ProbabilityMeasure (D T E)) : Measure (D T E)) |
          μ ∈ Set.range (fun n => (P n).pathLaw (x n))} := by
      rw [show {((μ : ProbabilityMeasure (D T E)) : Measure (D T E)) |
          μ ∈ Set.range (fun n => (P n).pathLaw (x n))} =
          Set.range (fun n => ((P n).pathLaw (x n) : Measure (D T E))) by
        ext μ
        constructor
        · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, rfl⟩
        · rintro ⟨n, rfl⟩
          exact ⟨(P n).pathLaw (x n), ⟨n, rfl⟩, rfl⟩]
      exact htight
    have hK : IsCompact (closure (Set.range fun n => (P n).pathLaw (x n))) :=
      isCompact_closure_of_isTightMeasureSet htight'
    apply Filter.tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨Q, hQmem, ψ, hψ, hQ⟩ := hK.tendsto_subseq
      (x := fun n => (P (φ n)).pathLaw (x (φ n))) (fun n => subset_closure ⟨φ n, rfl⟩)
    obtain ⟨continuityTimes, hdense, hterminal, hcontinuity⟩ :=
      exists_dense_terminal_times_without_fixed_jumps hpos.le Q
    have hmarginals := tendsto_finiteDimensional_of_strongC0ConvergenceOnCompactTime
      S Slimit P Plimit hS hx
    have heq : Q = Plimit.pathLaw xlimit :=
      eq_pathLaw_of_tendsto_finiteDimensional_on_dense hpos.le
        (fun k => (P (φ (ψ k))).pathLaw (x (φ (ψ k)))) Q (Plimit.pathLaw xlimit)
        hQ continuityTimes hdense hterminal hcontinuity (fun s hs =>
          (hmarginals s).comp (hφ.comp hψ.tendsto_atTop))
    exact ⟨ψ, heq ▸ hQ⟩

end BGW.Probability.Feller
