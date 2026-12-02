/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import BGW.Probability.ExponentialResidual
public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteSet
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxSurvival
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxProjective
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
/-!
# Chase--escape CTMC and its exponential-clock coupling
Finite ancestor-closed restrictions specify the exact infected/recovered-neighbour Markov rates.
The all-time product-path law needs no nonexplosion assumption. The source has independent
unit recovery and rate-`lam` infection clocks, weak infection gates, strict/permanent recovery.
Ever-infection uses integer-time samples; extended counts preserve infinity. Delayed
starts occur only in the source; the rate-law interface for coupling and finite sets has zero delay.
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal Topology
namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
/-!
## Status, configurations, and transitions
-/
-- Allow the derived finite enumeration to reduce in module mode.
set_option backward.isDefEq.respectTransparency false in
/-- The three states of a vertex in the chase--escape process. -/
inductive ChaseEscapeStatus where
  | S | I | R
  deriving DecidableEq, Fintype
/-- The discrete measurable space on vertex statuses. -/
instance chaseEscapeStatusMeasurableSpace : MeasurableSpace ChaseEscapeStatus := ⊤
/-- Every set of statuses is measurable. -/
instance : DiscreteMeasurableSpace ChaseEscapeStatus := ⟨fun _ => trivial⟩
/-- A configuration assigns a status to every potential address. -/
abbrev ChaseEscapeConfig := Address → ChaseEscapeStatus
/-- A product-measurable chase--escape path, indexed by nonnegative real time. -/
abbrev ChaseEscapePath := ℝ≥0 → ChaseEscapeConfig
/-- A configuration on a finite ancestor-closed subtree. -/
abbrev ChaseEscapeFiniteConfig (U : Finset Address) := ↥U → ChaseEscapeStatus
/-- A path on a finite ancestor-closed subtree. -/
abbrev ChaseEscapeFinitePath (U : Finset Address) := ℝ≥0 → ChaseEscapeFiniteConfig U
/-- The number of infected children and the possible infected parent of `u`. The neighbour
interpretation assumes `Present T u`. -/
def chaseEscapeInfectedNeighbours (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = .I then 1 else 0) +
    if u ≠ [] ∧ c u.dropLast = .I then 1 else 0
/-- The number of recovered children, parent, and external recovered parent of the root. The
neighbour interpretation assumes `Present T u`. -/
def chaseEscapeRecoveredNeighbours (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℕ :=
  (∑ j ∈ Finset.Icc 1 (T.val u), if c (u ++ [j]) = .R then 1 else 0) +
    (if u ≠ [] ∧ c u.dropLast = .R then 1 else 0) + if u = [] then 1 else 0
/-- A susceptible present vertex is infected at rate `λ` times its infected neighbours. Nonpositive
`λ` has the safe zero-infection convention; the exported source-clock existence theorem assumes
`0 < λ`. -/
def chaseEscapeInfectionRate (T : Tree) (lam : ℝ) (c : ChaseEscapeConfig) (u : Address) : ℝ :=
  if 0 < lam ∧ Present T u ∧ c u = .S then lam * chaseEscapeInfectedNeighbours T c u else 0
/-- An infected vertex recovers at the number of its recovered neighbours, including the external
recovered parent of the root. -/
def chaseEscapeRecoveryRate (T : Tree) (c : ChaseEscapeConfig) (u : Address) : ℝ :=
  if Present T u ∧ c u = .I then chaseEscapeRecoveredNeighbours T c u else 0
/-- Initially `A` is infected and every other present vertex is susceptible. Outside
`Present T`, the value is permanently susceptible. The external recovered parent is a rate
parameter, not an address in this configuration. -/
def chaseEscapeInitialConfig (T : Tree) (A : Finset Address) : ChaseEscapeConfig :=
  fun u => if Present T u then if u ∈ A then .I else .S else .S
/-- A finite ancestor-closed subtree rooted at the recovered parent's infected child. -/
def IsChaseEscapeSubtree (T : Tree) (U : Finset Address) : Prop :=
  [] ∈ U ∧ (∀ u ∈ U, Present T u) ∧ ∀ u ∈ U, u.dropLast ∈ U
/-- A finite infected initial condition is connected and contains the root. -/
abbrev IsChaseEscapeInitialConfiguration (T : Tree) (A : Finset Address) : Prop :=
  IsChaseEscapeSubtree T A
/-- Restrict a full configuration to a finite subtree. -/
def chaseEscapeRestrictConfig (U : Finset Address) (c : ChaseEscapeConfig) :
    ChaseEscapeFiniteConfig U := fun u => c u.1
private def chaseEscapeExtendConfig (U : Finset Address) (c : ChaseEscapeFiniteConfig U) :
    ChaseEscapeConfig := fun u => if h : u ∈ U then c ⟨u, h⟩ else .S
/-- Restrict a full product path to a finite subtree. -/
def chaseEscapeRestrictPath (U : Finset Address) (X : ChaseEscapePath) :
    ChaseEscapeFinitePath U := fun t => chaseEscapeRestrictConfig U (X t)
/-- Restriction of a full path to a finite subtree is measurable. -/
theorem measurable_chaseEscapeRestrictPath (U : Finset Address) :
    Measurable (chaseEscapeRestrictPath U) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  exact (measurable_pi_apply u.1).comp (measurable_pi_apply t)
/-- Restriction between nested finite subtrees. -/
def chaseEscapeFiniteRestrictPath {U V : Finset Address} (hUV : U ⊆ V)
    (X : ChaseEscapeFinitePath V) : ChaseEscapeFinitePath U :=
  fun t u => X t ⟨u.1, hUV u.2⟩
/-- Restriction between nested finite paths is measurable. -/
theorem measurable_chaseEscapeFiniteRestrictPath {U V : Finset Address} (hUV : U ⊆ V) :
    Measurable (chaseEscapeFiniteRestrictPath hUV) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.of_eval
  intro u
  exact (measurable_pi_apply (⟨u.1, hUV u.2⟩ : ↥V)).comp (measurable_pi_apply t)
/-- A potential transition changes the status at one vertex of `U`. -/
abbrev ChaseEscapeTransition (U : Finset Address) := Σ _u : ↥U, ChaseEscapeStatus
/-- The two nonzero transition rates at a vertex are `S→I` and `I→R`. -/
@[no_expose]
def chaseEscapeTransitionRate (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) (q : ChaseEscapeTransition U) : ℝ :=
  if q.2 = .I then chaseEscapeInfectionRate T lam (chaseEscapeExtendConfig U c) q.1
  else if q.2 = .R then chaseEscapeRecoveryRate T (chaseEscapeExtendConfig U c) q.1
  else 0
/-- The transition rate in terms of the public infection and recovery rates, with the susceptible
extension written explicitly for ordinary-import consumers. -/
theorem chaseEscapeTransitionRate_eq (T : Tree) (lam : ℝ) (U : Finset Address) (c :
    ChaseEscapeFiniteConfig U) (q : ChaseEscapeTransition U) : chaseEscapeTransitionRate T lam U
    c q = if q.2 = .I then chaseEscapeInfectionRate T lam (fun u => if h : u ∈ U then c ⟨u, h⟩
    else .S) q.1 else if q.2 = .R then chaseEscapeRecoveryRate T (fun u => if h : u ∈ U then c
    ⟨u, h⟩ else .S) q.1 else 0 := by
  rfl
/-- Apply a one-vertex transition to a finite configuration. -/
def chaseEscapeApplyTransition {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    (q : ChaseEscapeTransition U) : ChaseEscapeFiniteConfig U :=
  Function.update c q.1 q.2
/-- The total outgoing rate of a finite configuration. -/
def chaseEscapeTotalRate (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : ℝ :=
  ∑ q : ChaseEscapeTransition U, chaseEscapeTransitionRate T lam U c q
private def chaseEscapeTransitionMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ChaseEscapeFiniteConfig U) :=
  ∑ q : ChaseEscapeTransition U, ENNReal.ofReal
    (chaseEscapeTransitionRate T lam U c q) • Measure.dirac (chaseEscapeApplyTransition c q)
private def chaseEscapeExitMeasure (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : Measure (ℝ × ChaseEscapeFiniteConfig U) :=
  if chaseEscapeTotalRate T lam U c = 0 then Measure.dirac (0, c)
  else (expMeasure (chaseEscapeTotalRate T lam U c)).prod
    ((ENNReal.ofReal (chaseEscapeTotalRate T lam U c))⁻¹ •
      chaseEscapeTransitionMeasure T lam U c)
/-- The finite-state transition kernel on configurations. -/
@[no_expose]
def chaseEscapeExitKernel (T : Tree) (lam : ℝ) (U : Finset Address) :
    Kernel (ChaseEscapeFiniteConfig U) (ℝ × ChaseEscapeFiniteConfig U) :=
  Kernel.ofFunOfCountable (chaseEscapeExitMeasure T lam U)
private theorem chaseEscapeTransitionRate_nonneg (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) (q : ChaseEscapeTransition U) :
    0 ≤ chaseEscapeTransitionRate T lam U c q := by
  unfold chaseEscapeTransitionRate
  split_ifs
  · unfold chaseEscapeInfectionRate
    split_ifs with h
    · exact mul_nonneg h.1.le (Nat.cast_nonneg _)
    · exact le_rfl
  · unfold chaseEscapeRecoveryRate
    split_ifs <;> positivity
  · exact le_rfl
private theorem chaseEscapeTotalRate_nonneg (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) : 0 ≤ chaseEscapeTotalRate T lam U c := by
  exact Finset.sum_nonneg fun q _ => chaseEscapeTransitionRate_nonneg T lam U c q
private theorem chaseEscapeTransitionMeasure_univ (T : Tree) (lam : ℝ) (U : Finset Address) (c :
    ChaseEscapeFiniteConfig U) : chaseEscapeTransitionMeasure T lam U c Set.univ =
    ENNReal.ofReal (chaseEscapeTotalRate T lam U c) := by
  unfold chaseEscapeTotalRate
  rw [ENNReal.ofReal_sum_of_nonneg fun q _ => chaseEscapeTransitionRate_nonneg T lam U c q]
  simp [chaseEscapeTransitionMeasure]
private local instance chaseEscapeExitKernel_isMarkov
    (T : Tree) (lam : ℝ) (U : Finset Address) :
    IsMarkovKernel (chaseEscapeExitKernel T lam U) := by
  constructor
  intro c
  change IsProbabilityMeasure (chaseEscapeExitMeasure T lam U c)
  have hnonneg := chaseEscapeTotalRate_nonneg T lam U c
  have hmass := chaseEscapeTransitionMeasure_univ T lam U c
  by_cases h : chaseEscapeTotalRate T lam U c = 0
  · rw [chaseEscapeExitMeasure, ite_eq_left h]
    infer_instance
  · have hpos : 0 < chaseEscapeTotalRate T lam U c := lt_of_le_of_ne hnonneg (Ne.symm h)
    let _ : IsProbabilityMeasure (expMeasure (chaseEscapeTotalRate T lam U c)) :=
      isProbabilityMeasure_expMeasure hpos
    constructor
    simp [chaseEscapeExitMeasure, h, Measure.prod_apply, hmass,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
/-- The holding-time marginal is exponential at the total outgoing rate, with absorbing zero-time
convention when that rate vanishes. -/
theorem chaseEscapeExitKernel_map_fst (T : Tree) (lam : ℝ) (U : Finset Address) (c :
    ChaseEscapeFiniteConfig U) : ((chaseEscapeExitKernel T lam U) c).map Prod.fst = if
    chaseEscapeTotalRate T lam U c = 0 then Measure.dirac 0 else expMeasure
    (chaseEscapeTotalRate T lam U c) := by
  classical
  change (chaseEscapeExitMeasure T lam U c).map Prod.fst = _
  have hmass := chaseEscapeTransitionMeasure_univ T lam U c
  by_cases h : chaseEscapeTotalRate T lam U c = 0
  · simp [chaseEscapeExitMeasure, h]
  · have hpos : 0 < chaseEscapeTotalRate T lam U c :=
      lt_of_le_of_ne (chaseEscapeTotalRate_nonneg T lam U c) (Ne.symm h)
    let _ : IsProbabilityMeasure (expMeasure (chaseEscapeTotalRate T lam U c)) :=
      isProbabilityMeasure_expMeasure hpos
    simp [chaseEscapeExitMeasure, h, Measure.map_fst_prod, hmass,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
/-- The next-state marginal is the rate-normalized transition measure, with Dirac absorption if the
total outgoing rate vanishes. -/
theorem chaseEscapeExitKernel_map_snd (T : Tree) (lam : ℝ) (U : Finset Address) (c :
    ChaseEscapeFiniteConfig U) : ((chaseEscapeExitKernel T lam U) c).map Prod.snd = if
    chaseEscapeTotalRate T lam U c = 0 then Measure.dirac c else (ENNReal.ofReal
    (chaseEscapeTotalRate T lam U c))⁻¹ • ∑ q : ChaseEscapeTransition U, ENNReal.ofReal
    (chaseEscapeTransitionRate T lam U c q) • Measure.dirac (chaseEscapeApplyTransition c q) :=
    by
  classical
  change (chaseEscapeExitMeasure T lam U c).map Prod.snd = _
  by_cases h : chaseEscapeTotalRate T lam U c = 0
  · simp [chaseEscapeExitMeasure, h]
  · have hpos : 0 < chaseEscapeTotalRate T lam U c :=
      lt_of_le_of_ne (chaseEscapeTotalRate_nonneg T lam U c) (Ne.symm h)
    let _ : IsProbabilityMeasure (expMeasure (chaseEscapeTotalRate T lam U c)) :=
      isProbabilityMeasure_expMeasure hpos
    simp [chaseEscapeExitMeasure, h, Measure.map_snd_prod,
      chaseEscapeTransitionMeasure]
private def chaseEscapeStepKernel (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    Kernel (Π _i : Finset.Iic n, ℝ × ChaseEscapeFiniteConfig U)
      (ℝ × ChaseEscapeFiniteConfig U) :=
  (chaseEscapeExitKernel T lam U).comap (fun h => (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)
    (by fun_prop)
private local instance chaseEscapeStepKernel_isMarkov
    (T : Tree) (lam : ℝ) (U : Finset Address) (n : ℕ) :
    IsMarkovKernel (chaseEscapeStepKernel T lam U n) := by
  unfold chaseEscapeStepKernel
  infer_instance
private def chaseEscapeRateClockLaw (T : Tree) (lam : ℝ) (A U : Finset Address) :
    Measure (ℕ → ℝ × ChaseEscapeFiniteConfig U) :=
  Kernel.trajMeasure
    (Measure.dirac (0, chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)))
    (chaseEscapeStepKernel T lam U)
/-- Arrival time of trajectory state `z n`: the first `n` post-state holding clocks. -/
private def chaseEscapeJumpTime {U : Finset Address}
    (z : ℕ → ℝ × ChaseEscapeFiniteConfig U) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (z (k + 1)).1

open scoped Classical in
/-- Piecewise-constant path from a finite-subtree holding/transition trajectory.  The first `n`
whose next arrival time exceeds `t` determines `z n`.  If no such `n` exists, the fallback is
the state after `2*|U|` steps; this denotes absorption only on generated trajectories. -/
private def chaseEscapeJumpPath {U : Finset Address}
    (z : ℕ → ℝ × ChaseEscapeFiniteConfig U) : ChaseEscapeFinitePath U :=
  fun t => if h : ∃ n : ℕ, (t : ℝ) < chaseEscapeJumpTime z (n + 1) then
      (z (Nat.find h)).2
    else (z (2 * U.card)).2

/-- The finite-subtree holding/transition trajectory is measurably converted into a path. -/
private theorem measurable_chaseEscapeJumpPath (U : Finset Address) :
    Measurable (chaseEscapeJumpPath (U := U)) := by
  exact ChaseEscapeCTMCAuxLaw.measurable_jumpPath U

private theorem chaseEscapeJumpPath_eq_jumpPath {U : Finset Address} :
    chaseEscapeJumpPath (U := U) =
      ChaseEscapeCTMCAuxLaw.jumpPath (U := U) (α := ChaseEscapeStatus) := by
  rfl

/-- The rate-based path law on one finite subtree. -/
@[no_expose]
def chaseEscapeFiniteRateLaw (T : Tree) (lam : ℝ) (A U : Finset Address) :
    Measure (ChaseEscapeFinitePath U) :=
  (chaseEscapeRateClockLaw T lam A U).map chaseEscapeJumpPath
/-- Independent all-time rate specification. Every valid finite rooted restriction has exactly the
finite-state chain law, and every fixed absent coordinate is almost surely susceptible at each
time. No clock-coupling term occurs in this definition. -/
def ChaseEscapeRateLaw (T : Tree) (lam : ℝ) (A : Finset Address)
    (μ : Measure ChaseEscapePath) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ U, IsChaseEscapeSubtree T U →
      μ.map (chaseEscapeRestrictPath U) = chaseEscapeFiniteRateLaw T lam A U) ∧
    ∀ (t : ℝ≥0) (u : Address), ¬ Present T u →
      ∀ᵐ X ∂μ, X t u = ChaseEscapeStatus.S
private theorem chaseEscapeExitKernel_support (T : Tree) (lam : ℝ) (U : Finset Address)
    (c : ChaseEscapeFiniteConfig U) :
    ∀ᵐ y ∂chaseEscapeExitKernel T lam U c, 0 ≤ y.1 ∧ (y.1 = 0 → y.2 = c) := by
  classical
  change ∀ᵐ y ∂chaseEscapeExitMeasure T lam U c, 0 ≤ y.1 ∧ (y.1 = 0 → y.2 = c)
  by_cases h : chaseEscapeTotalRate T lam U c = 0
  · simp [chaseEscapeExitMeasure, h]
  · have hpos : 0 < chaseEscapeTotalRate T lam U c :=
      lt_of_le_of_ne (chaseEscapeTotalRate_nonneg T lam U c) (Ne.symm h)
    apply ChaseEscapeCTMCAuxLaw.ae_nonneg_zero_implies_of_map_fst _ _ hpos
      (P := fun d => d = c)
    change ((chaseEscapeExitKernel T lam U) c).map Prod.fst = _
    rw [chaseEscapeExitKernel_map_fst, ite_eq_right h]
private theorem chaseEscapeRateClockLaw_step_support (T : Tree) (lam : ℝ) (A U : Finset Address)
    (n : ℕ) : ∀ᵐ z ∂chaseEscapeRateClockLaw T lam A U,
      0 ≤ (z (n + 1)).1 ∧ ((z (n + 1)).1 = 0 → (z (n + 1)).2 = (z n).2) := by
  apply ChaseEscapeCTMCAuxLaw.trajMeasure_step_support
  intro n h; exact chaseEscapeExitKernel_support T lam U (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2
private theorem chaseEscapeJumpPath_zero_ae (T : Tree) (lam : ℝ) (A U : Finset Address) : ∀ᵐ z
    ∂chaseEscapeRateClockLaw T lam A U, ChaseEscapeCTMCAuxLaw.jumpPath z 0 = (z 0).2 := by
  exact ChaseEscapeCTMCAuxLaw.jumpPath_zero_ae _
    (chaseEscapeRateClockLaw_step_support T lam A U)
/-- The initial marginal of every finite rate chain is the required deterministic state. -/
theorem chaseEscapeFiniteRateLaw_initial (T : Tree) (lam : ℝ) (A U : Finset Address) :
    (chaseEscapeFiniteRateLaw T lam A U).map (fun X => X 0) =
      Measure.dirac (chaseEscapeRestrictConfig U (chaseEscapeInitialConfig T A)) := by
  rw [chaseEscapeFiniteRateLaw, chaseEscapeJumpPath_eq_jumpPath]
  exact ChaseEscapeCTMCAuxLaw.jumpLaw_map_zero_dirac _ _
    (chaseEscapeJumpPath_zero_ae T lam A U)
/-!
## Source exponential-clock construction
-/
/-- Independent unit recovery and rate-`λ` infection clocks at every potential address. The measure
is zero outside the positive-rate domain; all process theorems exclude it. The physical
source-clock domain has connected ancestor-closed `A` and `0≤x`. -/
def chaseEscapeClockFieldLaw (lam : ℝ) : Measure (Address → ℝ × ℝ) :=
  if h : 0 < lam then
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
      isProbabilityMeasure_expMeasure zero_lt_one
    let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure h
    Measure.infinitePi fun _ : Address => (expMeasure 1).prod (expMeasure lam)
  else 0
/-- The exact source clock path. `I≤t<R` yields `I`; `R≤t` then yields `R`; otherwise `S`. In
particular a tie at which both times equal `t` gives `R`. -/
def chaseEscapeClockPath (T : Tree) (A : Finset Address) (x : ℝ)
    (c : Address → ℝ × ℝ) : ChaseEscapePath :=
  fun t u => if chaseEscapeSurvives T A x c u then
      if t < chaseEscapeRecoveryTime x c u then
        if chaseEscapeInfectionTime A c u ≤ t then ChaseEscapeStatus.I else .S
      else ChaseEscapeStatus.R
    else .S
/-- Evaluation of the source clock path is product-measurable. -/
theorem measurable_chaseEscapeClockPath (T : Tree) (A : Finset Address) (x : ℝ) :
    Measurable (chaseEscapeClockPath T A x) := by
  unfold chaseEscapeClockPath
  exact ChaseEscapeCTMCAuxLaw.measurable_clockPath T A x
    ChaseEscapeStatus.S ChaseEscapeStatus.I ChaseEscapeStatus.R
/-- The whole source clock-path law, with arbitrary initial set and delay. For `lam ≤ 0`, this is
the zero measure. -/
def chaseEscapeClockPathLaw (T : Tree) (lam : ℝ) (A : Finset Address) (x : ℝ) :
    Measure ChaseEscapePath := (chaseEscapeClockFieldLaw lam).map (chaseEscapeClockPath T A x)

end BGW.BranchingRandomWalk
