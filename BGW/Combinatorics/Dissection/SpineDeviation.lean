/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.Dissection.Exploration
public import BGW.Probability.MarkovAdditive.ExponentialDeviation
public import BGW.Spine.SizeBias
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import BGW.Combinatorics.Dissection.SpineDeviationAux

/-!
# Spinal deviations of the [CurienHaasKortchemski2015] geodesic exploration

The spinal exploration of [CurienHaasKortchemski2015] runs the automaton `explorationStep`
on iid spinal steps of `BGW.Spine.spineStepLaw`: at a valid pair `(k,j)` the ancestral data are
`(j-1,k-j)`, and the raw run starts at `(0,L)`, so the inclusive sum `explorationSum` at `n` has
exactly `n` genuine transitions. Collapsing `L` and `R` to the driver `D` gives a two-state
Markov-additive chain (`map_spinalCollapsedExploration_eq_markovAdditivePathMeasure`); the L/R collapse is lawful because reflecting
the distinguished child exchanges the two orientations.

With `e=∑j μ{2j}`, the driver transitions are `P(D,U)=e-μ{0}` and `P(U,D)=e`, the explicit
stationary law has masses `e/(2e-μ{0})` and `(e-μ{0})/(2e-μ{0})`, and the stationary reward
mean is the geometric center `(σ²+μ{0}e/(2e-μ{0}))/4`. Under criticality, `μ{1}=0` and a
positive exponential moment, `spinal_explorationSum_exp_deviation` is Proposition `prop:dev`: eventual
two-sided exponential deviation of the exploration sum around that center. In the branch
`e=μ{0}`, the rewards from the reachable `D` state are iid (`map_spinalExplorationRewards_eq_infinitePi_of_positiveEvenMass_eq_zero`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace BGW.Combinatorics.Dissection

open BGW.Probability.MarkovAdditive

/-- Collapse the determined left and right exploration positions to D; keep U unchanged.. -/
def collapsedDrivingPosition : ExplorationPosition → MarkovDriver
  | .L | .R => .D
  | .U => .U

/-- Convert a valid degree and one-based distinguished child `(k,j)` to `(j-1,k-j)`;
invalid pairs return the junk value `(0,0)`.. -/
private def spinalAncestralData (k j : ℕ) : ℕ × ℕ :=
  if 1 ≤ j ∧ j ≤ k then (j - 1, k - j) else (0, 0)

/-- On a valid pair, ancestral conversion selects the two strict complements.. -/
@[simp] private theorem spinalAncestralData_of_valid {k j : ℕ} (h : 1 ≤ j ∧ j ≤ k) :
    spinalAncestralData k j = (j - 1, k - j) := by
  simp [spinalAncestralData, h]

/-- A unit offspring mean is nonzero. The probability-measure instance fixes the domain of
`BGW.Spine.spineStepLaw`, which consumes this proof; the proof does not use it. -/
@[nolint unusedArguments]
private theorem spinal_offspringMean_ne_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    BGW.LocallyFinite.offspringMean μ ≠ 0 := by
  simp [hmean]

/-- A unit offspring mean is finite. The probability-measure instance fixes the domain of
`BGW.Spine.spineStepLaw`, which consumes this proof; the proof does not use it. -/
@[nolint unusedArguments]
private theorem spinal_offspringMean_ne_top (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    BGW.LocallyFinite.offspringMean μ ≠ ⊤ := by
  simp [hmean]

/-- The natural-reward, next-driver law obtained by pushing one spinal step through the
exploration automaton. D uses L; the L/R laws agree by symmetry.. -/
private noncomputable def spinalRewardCountLaw
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (s : MarkovDriver) :
    PMF (ℕ × MarkovDriver) :=
  (BGW.Spine.spineStepLaw μ
    (spinal_offspringMean_ne_zero μ hmean) (spinal_offspringMean_ne_top μ hmean)).map
    (fun step =>
      let p : ExplorationPosition := match s with | .D => .L | .U => .U
      let data := spinalAncestralData step.1.1 step.1.2
      let next := explorationStep p data.1 data.2
      (next.1, collapsedDrivingPosition next.2))

/-- The joint law of next driver and real reward in the collapsed spinal chain.. -/
private noncomputable def spinalRewardLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (s : MarkovDriver) :
    Measure (MarkovDriver × ℝ) :=
  (spinalRewardCountLaw μ hmean s).toMeasure.map
    (fun x => (x.2, (x.1 : ℝ)))

/-- The collapsed spinal joint transition kernel.. -/
noncomputable def spinalRewardKernel (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    Kernel MarkovDriver (MarkovDriver × ℝ) :=
  Kernel.ofFunOfCountable fun s =>
    (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure.map
      (fun step =>
        let p : ExplorationPosition := match s with | .D => .L | .U => .U
        let next := explorationStep p
          (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.2 - 1 else 0)
          (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.1 - step.1.2 else 0)
        (collapsedDrivingPosition next.2, (next.1 : ℝ)))

/-- Each joint row is the raw spinal-step law pushed through one exploration transition.. -/
theorem spinalRewardKernel_eq_map (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (s : MarkovDriver) :
    spinalRewardKernel μ hmean s =
      (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure.map
        (fun step =>
          let p : ExplorationPosition := match s with | .D => .L | .U => .U
          let next := explorationStep p
            (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.2 - 1 else 0)
            (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.1 - step.1.2 else 0)
          (collapsedDrivingPosition next.2, (next.1 : ℝ))) := by
  rfl

/-- Every row of the collapsed spinal kernel is a probability measure.. -/
instance (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    IsMarkovKernel (spinalRewardKernel μ hmean) :=
  ⟨fun s => by
    rw [spinalRewardKernel_eq_map]
    infer_instance⟩

/-- The raw iid spinal-step law underlying `BGW.Spine.jointLaw`.. -/
noncomputable def spinalPathMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) : Measure (ℕ → BGW.Spine.SpineStep) :=
  Measure.infinitePi fun _ =>
    (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure

/-- A raw finite product cylinder has the product of its one-step atom masses.. -/
theorem spinalPathMeasure_cylinder (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1)
    (n : ℕ) (f : Fin n → BGW.Spine.SpineStep) :
    spinalPathMeasure μ hmean {steps | ∀ i : Fin n, steps i = f i} =
      ∏ i, (BGW.Spine.spineStepLaw μ
        (by simp [hmean]) (by simp [hmean])).toMeasure {f i} := by
  classical
  let t : ℕ → Set BGW.Spine.SpineStep := fun k =>
    if hk : k < n then {f ⟨k, hk⟩} else Set.univ
  have hset : {steps | ∀ i : Fin n, steps i = f i} = Set.pi (Finset.range n) t := by
    ext steps
    simp only [Set.mem_ofPred_eq, Set.mem_pi]
    constructor
    · intro h k hk
      have hk' := Finset.mem_range.mp hk
      simpa [t, hk'] using h ⟨k, hk'⟩
    · intro h i
      have hi := h i.1 (Finset.mem_range.mpr i.2)
      simpa [t, i.2] using hi
  rw [hset, spinalPathMeasure, Measure.infinitePi_pi _ (by
    intro i hi
    by_cases hin : i < n <;> simp [t, hin])]
  simp only [t]
  rw [Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  simp [i.2]

/-- Ancestral data read from one valid spinal step. Its subtype proof makes the fallback
unreachable on this input.. -/
private def spinalData (steps : ℕ → BGW.Spine.SpineStep) (i : ℕ) : ℕ × ℕ :=
  spinalAncestralData (steps i).1.1 (steps i).1.2

/-- The spinal-step subtype makes the invalid-pair fallback unreachable.. -/
private theorem spinalData_eq (steps : ℕ → BGW.Spine.SpineStep) (i : ℕ) :
    spinalData steps i = ((steps i).1.2 - 1, (steps i).1.1 - (steps i).1.2) := by
  exact spinalAncestralData_of_valid (steps i).2

/-- The existing exploration run driven by iid raw spinal data.. -/
def spinalExplorationRun (steps : ℕ → BGW.Spine.SpineStep) :
    ℕ → ℕ × ExplorationPosition :=
  explorationRun (fun i => (steps i).1.2 - 1) (fun i => (steps i).1.1 - (steps i).1.2)

/-- The public spinal run advances by the strict complements of the next valid pair.. -/
theorem spinalExplorationRun_succ (steps : ℕ → BGW.Spine.SpineStep) (n : ℕ) :
    spinalExplorationRun steps (n + 1) =
      explorationStep (spinalExplorationRun steps n).2
        ((steps n).1.2 - 1) ((steps n).1.1 - (steps n).1.2) := by
  rfl

/-- Collapse a raw exploration run to the supplier's driver/reward path, including `(D,0)`
at time zero.. -/
def spinalCollapsedExploration (steps : ℕ → BGW.Spine.SpineStep) :
    ℕ → MarkovDriver × ℝ :=
  fun n => let z := spinalExplorationRun steps n
    (collapsedDrivingPosition z.2, (z.1 : ℝ))

/-- The inclusive exploration sum evaluated on raw iid spinal data. -/
def spinalExplorationSum (steps : ℕ → BGW.Spine.SpineStep) (n : ℕ) : ℕ :=
  explorationSum (fun i => (steps i).1.2 - 1) (fun i => (steps i).1.1 - (steps i).1.2) n

/-- The canonical real reward sum agrees with the inclusive natural exploration sum.. -/
theorem markovAdditiveSum_spinalCollapsedExploration (steps : ℕ → BGW.Spine.SpineStep) (n : ℕ) :
    markovAdditiveSum (spinalCollapsedExploration steps) n = (spinalExplorationSum steps n : ℝ) := by
  simp only [markovAdditiveSum, spinalExplorationSum, explorationSum]
  rw [Finset.sum_range_succ']
  push_cast
  simp only [explorationRun_zero, Nat.cast_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp [spinalCollapsedExploration, spinalExplorationRun]

/-! ### Implementation: the raw spinal exploration as a collapsed Markov-additive path -/

/-- A fixed valid spinal step, used only to witness that spinal steps exist. -/
private def spinalPadStep : BGW.Spine.SpineStep := ⟨(1, 1), by omega⟩

/-- One raw exploration transition driven by a spinal step. -/
private def spinalExplorationStep (r : ℕ × ExplorationPosition) (z : BGW.Spine.SpineStep) :
    ℕ × ExplorationPosition :=
  explorationStep r.2 (z.1.2 - 1) (z.1.1 - z.1.2)

/-- Collapse a raw exploration state to a driver and a real reward. -/
private def spinalCollapse (r : ℕ × ExplorationPosition) : MarkovDriver × ℝ :=
  (collapsedDrivingPosition r.2, (r.1 : ℝ))

private theorem spinalExplorationRun_eq_iidRun (ω : ℕ → BGW.Spine.SpineStep) (n : ℕ) :
    spinalExplorationRun ω n = Internal.iidRun spinalExplorationStep (0, .L) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [spinalExplorationRun_succ, Internal.iidRun_succ, ← ih]
      rfl

private theorem spinalCollapsedExploration_eq_iidRun :
    spinalCollapsedExploration =
      fun ω n => spinalCollapse (Internal.iidRun spinalExplorationStep (0, .L) ω n) := by
  funext ω n
  simp only [spinalCollapsedExploration, spinalCollapse, spinalExplorationRun_eq_iidRun]

private theorem measurable_spinalCollapsedExploration : Measurable spinalCollapsedExploration := by
  have : Nonempty BGW.Spine.SpineStep := ⟨spinalPadStep⟩
  rw [spinalCollapsedExploration_eq_iidRun]
  exact measurable_pi_iff.mpr fun n => Internal.measurable_iidRun_apply _ _ _ n

/-- The collapsed driver and real reward of one raw transition from a degree/child pair. -/
private def spinalCollapsedPair (p : ExplorationPosition) (z : ℕ × ℕ) : MarkovDriver × ℝ :=
  (collapsedDrivingPosition (explorationStep p (z.2 - 1) (z.1 - z.2)).2,
    ((explorationStep p (z.2 - 1) (z.1 - z.2)).1 : ℝ))

/-- Reflect the distinguished child of a spinal step: `j ↦ k+1-j`. -/
private def spinalReflectStep (z : BGW.Spine.SpineStep) : BGW.Spine.SpineStep :=
  ⟨(z.1.1, z.1.1 + 1 - z.1.2), by have := z.2; omega⟩

private theorem spinalReflectStep_involutive : Function.Involutive spinalReflectStep := by
  intro z
  have := z.2
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · change z.1.1 + 1 - (z.1.1 + 1 - z.1.2) = z.1.2
    omega

private theorem spinal_collapse_R_eq_L (g d : ℕ) :
    (collapsedDrivingPosition (explorationStep .R g d).2, ((explorationStep .R g d).1 : ℝ)) =
      (collapsedDrivingPosition (explorationStep .L d g).2, ((explorationStep .L d g).1 : ℝ)) := by
  simp only [explorationStep]
  split_ifs <;> rfl

private theorem spinalCollapsedPair_R (z : BGW.Spine.SpineStep) :
    spinalCollapsedPair .R z.1 = spinalCollapsedPair .L (spinalReflectStep z).1 := by
  have := z.2
  have h1 : z.1.1 + 1 - z.1.2 - 1 = z.1.1 - z.1.2 := by omega
  have h2 : z.1.1 - (z.1.1 + 1 - z.1.2) = z.1.2 - 1 := by omega
  simp only [spinalCollapsedPair, spinalReflectStep, h1, h2]
  exact spinal_collapse_R_eq_L _ _

private theorem spineStepLaw_map_reflect (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : BGW.LocallyFinite.offspringMean μ ≠ 0)
    (hmfin : BGW.LocallyFinite.offspringMean μ ≠ ⊤) :
    (BGW.Spine.spineStepLaw μ hm0 hmfin).toMeasure.map spinalReflectStep =
      (BGW.Spine.spineStepLaw μ hm0 hmfin).toMeasure := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hpre : spinalReflectStep ⁻¹' {z} = {spinalReflectStep z} := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact (spinalReflectStep_involutive w).symm
    · rintro rfl
      exact spinalReflectStep_involutive z
  rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    BGW.Spine.spineStepLaw_apply, BGW.Spine.spineStepLaw_apply]
  rfl

/-- Every exploration position transitions, after collapsing, with its driver's kernel row. -/
private theorem spinalRewardKernel_eq_map_pair (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (p : ExplorationPosition) :
    spinalRewardKernel μ hmean (collapsedDrivingPosition p) =
      (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure.map
        (fun z => spinalCollapsedPair p z.1) := by
  have hL : spinalRewardKernel μ hmean .D =
      (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure.map
        (fun z => spinalCollapsedPair .L z.1) := by
    rw [spinalRewardKernel_eq_map]
    congr 1
    funext z
    simp only [spinalCollapsedPair, z.2.1, z.2.2, and_self, ↓reduceIte]
  have hU : spinalRewardKernel μ hmean .U =
      (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure.map
        (fun z => spinalCollapsedPair .U z.1) := by
    rw [spinalRewardKernel_eq_map]
    congr 1
    funext z
    simp only [spinalCollapsedPair, z.2.1, z.2.2, and_self, ↓reduceIte]
  cases p
  · exact hL
  · change spinalRewardKernel μ hmean .D = _
    rw [hL]
    conv_lhs => rw [← spineStepLaw_map_reflect μ (by simp [hmean]) (by simp [hmean])]
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext z
    exact (spinalCollapsedPair_R z).symm
  · exact hU

/-- The raw iid spinal exploration has the canonical law of the collapsed reward kernel,
starting at `(D,0)`; on the raw side this is `(0,L)`.. -/
theorem map_spinalCollapsedExploration_eq_markovAdditivePathMeasure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    (spinalPathMeasure μ hmean).map spinalCollapsedExploration =
      markovAdditivePathMeasure (spinalRewardKernel μ hmean) .D := by
  have : Nonempty BGW.Spine.SpineStep := ⟨spinalPadStep⟩
  rw [spinalCollapsedExploration_eq_iidRun]
  exact Internal.map_iidRun_eq_markovAdditivePath
    (BGW.Spine.spineStepLaw μ (by simp [hmean]) (by simp [hmean])).toMeasure
    spinalExplorationStep (0, .L) spinalCollapse (spinalRewardKernel μ hmean)
    (fun r => (spinalRewardKernel_eq_map_pair μ hmean r.2).symm) (by simp [spinalCollapse])

/-- The total even offspring mass `e=∑j μ{2j}`.. -/
noncomputable def offspringEvenMass (μ : Measure ℕ) : ℝ≥0∞ :=
  ∑' i, μ {2 * i}

/-- The positive even offspring mass `e-μ{0}`, without truncated subtraction.. -/
noncomputable def offspringPositiveEvenMass (μ : Measure ℕ) : ℝ≥0∞ :=
  ∑' i, μ {2 * (i + 1)}

/-- Split the even mass into its zero atom and positive even atoms.. -/
theorem offspringEvenMass_eq_add (μ : Measure ℕ) :
    offspringEvenMass μ = μ {0} + offspringPositiveEvenMass μ := by
  rw [offspringEvenMass, offspringPositiveEvenMass, tsum_eq_zero_add' ENNReal.summable]

private def spinalDUStep (i : ℕ) : BGW.Spine.SpineStep :=
  ⟨(2 * (i + 1), i + 2), by omega⟩

private theorem spinal_D_next_eq_U_iff (step : BGW.Spine.SpineStep) :
    collapsedDrivingPosition (explorationStep .L
      (step.1.2 - 1) (step.1.1 - step.1.2)).2 = .U ↔
      ∃ i, step = spinalDUStep i := by
  constructor
  · intro h
    rcases step with ⟨⟨k, j⟩, hk, hjk⟩
    by_cases h1 : j - 1 < k - j + 1
    · rw [explorationStep_L_of_lt h1] at h
      contradiction
    by_cases h2 : k - j + 1 < j - 1
    · rw [explorationStep_L_of_gt h2] at h
      contradiction
    have heq : j - 1 = k - j + 1 := by omega
    refine ⟨j - 2, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp [spinalDUStep] <;> omega
  · rintro ⟨i, rfl⟩
    change collapsedDrivingPosition (explorationStep .L (i + 2 - 1)
      (2 * (i + 1) - (i + 2))).2 = .U
    simp [explorationStep, collapsedDrivingPosition,
      show 2 * (i + 1) - (i + 2) = i by omega]

private theorem spinalRewardKernel_DU_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    spinalRewardKernel μ hmean .D {x | x.1 = .U} = offspringPositiveEvenMass μ := by
  have hmeas : MeasurableSet {x : MarkovDriver × ℝ | x.1 = .U} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [spinalRewardKernel_eq_map, Measure.map_apply (measurable_of_countable _) hmeas]
  have hset : (fun step : BGW.Spine.SpineStep =>
      let p : ExplorationPosition := match MarkovDriver.D with | .D => .L | .U => .U
      let next := explorationStep p
        (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.2 - 1 else 0)
        (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.1 - step.1.2 else 0)
      (collapsedDrivingPosition next.2, (next.1 : ℝ))) ⁻¹' {x | x.1 = .U} =
      Set.range spinalDUStep := by
    ext step
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, step.2, true_and, ite_true]
    simpa only [Set.mem_range, eq_comm] using spinal_D_next_eq_U_iff step
  rw [hset, PMF.toMeasure_apply_eq_tsum, ← tsum_subtype]
  let f : ℕ → Set.range spinalDUStep := fun i => ⟨spinalDUStep i, Set.mem_range_self i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg (fun x : Set.range spinalDUStep => x.1.1.1) hij
      dsimp [f, spinalDUStep] at h
      omega
    · rintro ⟨step, i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq]
  simp [f, spinalDUStep, offspringPositiveEvenMass, BGW.Spine.spineStepLaw_apply, hmean]

/-- The collapsed D-to-U transition probability is the positive even mass.. -/
theorem spinalRewardKernel_transitionProbability_DU
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    twoStateTransitionProbability (spinalRewardKernel μ hmean) .D .U =
      (offspringPositiveEvenMass μ).toReal := by
  exact congrArg ENNReal.toReal (spinalRewardKernel_DU_apply μ hmean)

private noncomputable def offspringOddMass (μ : Measure ℕ) : ℝ≥0∞ :=
  ∑' i, μ {2 * i + 1}

private def spinalUUStep (i : ℕ) : BGW.Spine.SpineStep :=
  ⟨(2 * i + 1, i + 1), by omega⟩

private theorem spinal_U_next_eq_U_iff (step : BGW.Spine.SpineStep) :
    collapsedDrivingPosition (explorationStep .U
      (step.1.2 - 1) (step.1.1 - step.1.2)).2 = .U ↔
      ∃ i, step = spinalUUStep i := by
  constructor
  · intro h
    rcases step with ⟨⟨k, j⟩, hk, hjk⟩
    by_cases h1 : k - j < j - 1
    · rw [explorationStep_U_of_lt h1] at h
      contradiction
    by_cases h2 : j - 1 < k - j
    · rw [explorationStep_U_of_gt h2] at h
      contradiction
    have heq : j - 1 = k - j := by omega
    refine ⟨j - 1, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp [spinalUUStep] <;> omega
  · rintro ⟨i, rfl⟩
    change collapsedDrivingPosition (explorationStep .U (i + 1 - 1)
      (2 * i + 1 - (i + 1))).2 = .U
    simp [explorationStep, collapsedDrivingPosition,
      show 2 * i + 1 - (i + 1) = i by omega]

private theorem spinalRewardKernel_UU_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    spinalRewardKernel μ hmean .U {x | x.1 = .U} = offspringOddMass μ := by
  have hmeas : MeasurableSet {x : MarkovDriver × ℝ | x.1 = .U} :=
    measurableSet_eq_fun measurable_fst measurable_const
  rw [spinalRewardKernel_eq_map, Measure.map_apply (measurable_of_countable _) hmeas]
  have hset : (fun step : BGW.Spine.SpineStep =>
      let p : ExplorationPosition := match MarkovDriver.U with | .D => .L | .U => .U
      let next := explorationStep p
        (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.2 - 1 else 0)
        (if 1 ≤ step.1.2 ∧ step.1.2 ≤ step.1.1 then step.1.1 - step.1.2 else 0)
      (collapsedDrivingPosition next.2, (next.1 : ℝ))) ⁻¹' {x | x.1 = .U} =
      Set.range spinalUUStep := by
    ext step
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, step.2, true_and, ite_true]
    simpa only [Set.mem_range, eq_comm] using spinal_U_next_eq_U_iff step
  rw [hset, PMF.toMeasure_apply_eq_tsum, ← tsum_subtype]
  let f : ℕ → Set.range spinalUUStep := fun i => ⟨spinalUUStep i, Set.mem_range_self i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg (fun x : Set.range spinalUUStep => x.1.1.1) hij
      dsimp [f, spinalUUStep] at h
      omega
    · rintro ⟨step, i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← (Equiv.ofBijective f hf).tsum_eq]
  simp [f, spinalUUStep, offspringOddMass, BGW.Spine.spineStepLaw_apply, hmean]

/-- The collapsed U-to-D transition probability is the total even mass.. -/
theorem spinalRewardKernel_transitionProbability_UD
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) :
    twoStateTransitionProbability (spinalRewardKernel μ hmean) .U .D =
      (offspringEvenMass μ).toReal := by
  have hmeas : MeasurableSet {x : MarkovDriver × ℝ | x.1 = .U} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hrow := probReal_add_probReal_compl
    (μ := spinalRewardKernel μ hmean .U) hmeas
  have hcompl : {x : MarkovDriver × ℝ | x.1 = .D} = {x | x.1 = .U}ᶜ := by
    ext x
    rcases x with ⟨s, r⟩
    cases s <;> simp
  change (spinalRewardKernel μ hmean .U {x | x.1 = .U}).toReal +
    (spinalRewardKernel μ hmean .U {x | x.1 = .U}ᶜ).toReal = 1 at hrow
  rw [← hcompl, spinalRewardKernel_UU_apply] at hrow
  have hnat : offspringEvenMass μ + offspringOddMass μ = 1 := by
    rw [offspringEvenMass, offspringOddMass, tsum_even_add_odd (f := fun k : ℕ => μ {k})
      ENNReal.summable ENNReal.summable]
    have hsum := μ.toPMF.tsum_coe
    change (∑' k : ℕ, μ {k}) = 1 at hsum
    exact hsum
  have hfinE : offspringEvenMass μ ≠ ∞ := by
    intro h
    rw [h] at hnat
    simp at hnat
  have hfinO : offspringOddMass μ ≠ ∞ := by
    intro h
    rw [h] at hnat
    simp at hnat
  have hnatReal := congrArg ENNReal.toReal hnat
  rw [ENNReal.toReal_add hfinE hfinO] at hnatReal
  change (offspringEvenMass μ).toReal + (offspringOddMass μ).toReal = 1 at hnatReal
  change (spinalRewardKernel μ hmean .U {x | x.1 = .D}).toReal =
    (offspringEvenMass μ).toReal
  linarith

/-- In the zero-positive-even-mass branch, the genuine next rewards from reachable D form
an iid product with the D one-step law.. -/
theorem map_spinalExplorationRewards_eq_infinitePi_of_positiveEvenMass_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1)
    (heven : offspringPositiveEvenMass μ = 0) :
    (spinalPathMeasure μ hmean).map
        (fun steps n => (spinalCollapsedExploration steps (n + 1)).2) =
      Measure.infinitePi fun _ =>
        (spinalRewardKernel μ hmean .D).map Prod.snd := by
  have hF : Measurable fun (x : ℕ → MarkovDriver × ℝ) (n : ℕ) => (x (n + 1)).2 :=
    measurable_pi_iff.mpr fun n => measurable_snd.comp (measurable_pi_apply _)
  rw [show (fun steps n => (spinalCollapsedExploration steps (n + 1)).2) =
      (fun (x : ℕ → MarkovDriver × ℝ) (n : ℕ) => (x (n + 1)).2) ∘ spinalCollapsedExploration
      from rfl, ← Measure.map_map hF measurable_spinalCollapsedExploration,
    map_spinalCollapsedExploration_eq_markovAdditivePathMeasure]
  exact Internal.map_markovAdditivePath_rewards_of_absorbing _
    (by rw [spinalRewardKernel_DU_apply, heven])

/-- The stationary D mass `e/(e+(e-μ{0}))`; zero denominators have totalized value zero.. -/
noncomputable def driverStationaryMassD (μ : Measure ℕ) : ℝ≥0∞ :=
  offspringEvenMass μ / (offspringEvenMass μ + offspringPositiveEvenMass μ)

/-- The stationary U mass `(e-μ{0})/(e+(e-μ{0}))`; zero denominators are junk.. -/
noncomputable def driverStationaryMassU (μ : Measure ℕ) : ℝ≥0∞ :=
  offspringPositiveEvenMass μ / (offspringEvenMass μ + offspringPositiveEvenMass μ)

/-- The explicit two-atom stationary driver measure. Under criticality and `μ{1}=0`, its
denominator is finite and positive. At `μ=δ₁`, totalized zero weights give the zero measure.. -/
noncomputable def explorationDrivingStationaryLaw (μ : Measure ℕ) : Measure MarkovDriver :=
  driverStationaryMassD μ • Measure.dirac .D + driverStationaryMassU μ • Measure.dirac .U

private theorem offspring_even_add_odd (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    offspringEvenMass μ + offspringOddMass μ = 1 := by
  rw [offspringEvenMass, offspringOddMass, tsum_even_add_odd (f := fun k : ℕ => μ {k})
    ENNReal.summable ENNReal.summable]
  have hsum := μ.toPMF.tsum_coe
  change (∑' k : ℕ, μ {k}) = 1 at hsum
  exact hsum

private theorem offspringEvenMass_ne_top (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    offspringEvenMass μ ≠ ∞ := by
  have h := offspring_even_add_odd μ
  intro he
  rw [he] at h
  simp at h

private theorem offspringPositiveEvenMass_ne_top (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    offspringPositiveEvenMass μ ≠ ∞ := by
  apply ne_top_of_le_ne_top (offspringEvenMass_ne_top μ)
  rw [offspringEvenMass_eq_add]
  exact le_add_left (le_refl _)

private theorem offspringEvenMass_pos_of_critical (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0) :
    0 < offspringEvenMass μ := by
  by_contra hpos
  have he : offspringEvenMass μ = 0 := le_antisymm (le_of_not_gt hpos) bot_le
  rw [offspringEvenMass, ENNReal.tsum_eq_zero] at he
  have hμ0 : μ {0} = 0 := by simpa using he 0
  have hsum := μ.toPMF.tsum_coe
  change (∑' k : ℕ, μ {k}) = 1 at hsum
  have hmean' : ∑' k : ℕ, (k : ℝ≥0∞) * μ {k} = 1 := by
    simpa only [BGW.LocallyFinite.offspringMean, lintegral_countable'] using hmean
  have hle : (2 : ℝ≥0∞) ≤ 1 := by
    calc
      (2 : ℝ≥0∞) = ∑' k : ℕ, 2 * μ {k} := by
        rw [ENNReal.tsum_mul_left, hsum, mul_one]
      _ ≤ ∑' k : ℕ, (k : ℝ≥0∞) * μ {k} := by
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hk : μ {k} = 0
        · simp [hk]
        have hk2 : 2 ≤ k := by
          by_contra hkn
          have hk01 : k = 0 ∨ k = 1 := by omega
          rcases hk01 with rfl | rfl
          · exact hk hμ0
          · exact hk hμ1
        gcongr
        exact_mod_cast hk2
      _ = 1 := hmean'
  norm_num at hle

/-- The explicit stationary masses satisfy D/U balance.. -/
theorem driverStationaryMass_balance (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0) :
    driverStationaryMassD μ * offspringPositiveEvenMass μ =
      driverStationaryMassU μ * offspringEvenMass μ := by
  have hden0 : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ 0 := by
    have h := offspringEvenMass_pos_of_critical μ hmean hμ1
    positivity
  have hdenfin : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨offspringEvenMass_ne_top μ, offspringPositiveEvenMass_ne_top μ⟩
  have hscaled := congrArg (fun z : ℝ≥0∞ =>
    z * ((offspringEvenMass μ + offspringPositiveEvenMass μ) /
      (offspringEvenMass μ + offspringPositiveEvenMass μ)))
    (show driverStationaryMassD μ * offspringPositiveEvenMass μ =
      driverStationaryMassU μ * offspringEvenMass μ by
        simp only [driverStationaryMassD, driverStationaryMassU, div_eq_mul_inv]
        ac_rfl)
  simpa [ENNReal.div_self hden0 hdenfin] using hscaled

private theorem spinalRewardKernel_D_add_U_apply (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (s : MarkovDriver) :
    spinalRewardKernel μ hmean s {x | x.1 = .D} +
      spinalRewardKernel μ hmean s {x | x.1 = .U} = 1 := by
  have hmeas : MeasurableSet {x : MarkovDriver × ℝ | x.1 = .D} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hcompl : {x : MarkovDriver × ℝ | x.1 = .D}ᶜ = {x | x.1 = .U} := by
    ext x
    rcases x with ⟨d, r⟩
    cases d <;> simp
  rw [← hcompl, measure_add_measure_compl hmeas, measure_univ]

/-- The explicit two-atom law is invariant for the driver marginal of the spinal kernel.. -/
theorem explorationDrivingStationaryLaw_invariant
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0) :
    (explorationDrivingStationaryLaw μ).bind
        (fun s => (spinalRewardKernel μ hmean s).map Prod.fst) =
      explorationDrivingStationaryLaw μ := by
  have hb := driverStationaryMass_balance μ hmean hμ1
  have hDD := spinalRewardKernel_D_add_U_apply μ hmean .D
  have hUU := spinalRewardKernel_D_add_U_apply μ hmean .U
  rw [spinalRewardKernel_DU_apply] at hDD
  rw [spinalRewardKernel_UU_apply] at hUU
  have hodd : offspringOddMass μ ≠ ∞ := by
    intro h
    have h2 := offspring_even_add_odd μ
    rw [h] at h2
    simp at h2
  have hUD : spinalRewardKernel μ hmean .U {x | x.1 = .D} = offspringEvenMass μ :=
    (ENNReal.add_left_inj hodd).mp (hUU.trans (offspring_even_add_odd μ).symm)
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.bind_apply (measurableSet_singleton t) (measurable_of_countable _).aemeasurable]
  have hmap (s : MarkovDriver) : (spinalRewardKernel μ hmean s).map Prod.fst {t} =
      spinalRewardKernel μ hmean s {x | x.1 = t} := by
    rw [Measure.map_apply measurable_fst (measurableSet_singleton t)]
    rfl
  simp_rw [hmap]
  simp only [explorationDrivingStationaryLaw, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hd1 (a : MarkovDriver) : Measure.dirac a {a} = 1 := Measure.dirac_apply_of_mem rfl
  have hd0 (a b : MarkovDriver) (h : a ≠ b) : Measure.dirac a {b} = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [h]
  cases t
  · rw [hd1, hd0 .U .D (by intro h; cases h), mul_one, mul_zero, add_zero, hUD, ← hb,
      ← mul_add, hDD, mul_one]
  · rw [hd1, hd0 .D .U (by intro h; cases h), mul_zero, mul_one, zero_add,
      spinalRewardKernel_DU_apply, hb, spinalRewardKernel_UU_apply, ← mul_add,
      offspring_even_add_odd, mul_one]

/-- The one-driver expectation of the next spinal reward under the explicit stationary law.
Both integrals use Bochner totalization.. -/
noncomputable def spinalStationaryExpectation (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) : ℝ :=
  ∫ s, (∫ x, x.2 ∂spinalRewardKernel μ hmean s) ∂explorationDrivingStationaryLaw μ

/-- Criticality and exclusion of unary offspring make the explicit driver law a probability
measure, including the degenerate iid branch with U mass zero.. -/
theorem isProbabilityMeasure_explorationDrivingStationaryLaw
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0) :
    IsProbabilityMeasure (explorationDrivingStationaryLaw μ) := by
  refine ⟨?_⟩
  have hE0 := (offspringEvenMass_pos_of_critical μ hmean hμ1).ne'
  have hden0 : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ 0 := by positivity
  have hdenfin : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨offspringEvenMass_ne_top μ, offspringPositiveEvenMass_ne_top μ⟩
  simp only [explorationDrivingStationaryLaw, Measure.coe_add, Pi.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one]
  rw [driverStationaryMassD, driverStationaryMassU, ENNReal.div_add_div_same,
    ENNReal.div_self hden0 hdenfin]

private theorem spinal_integrable_twoState (ν : Measure MarkovDriver) [IsFiniteMeasure ν]
    (F : MarkovDriver → ℝ) : Integrable F ν := by
  refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
    (‖F .D‖ + ‖F .U‖) (ae_of_all _ fun s => ?_)
  cases s
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)

/-- With integrable reward in both rows, the stationary expectation is the supplier's
`(q*m_D+p*m_U)/(p+q)`.. -/
theorem spinalStationaryExpectation_eq_twoStateCenter (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0)
    (hint : ∀ s, Integrable (fun x => x.2) (spinalRewardKernel μ hmean s)) :
    spinalStationaryExpectation μ hmean = twoStateCenter (spinalRewardKernel μ hmean) := by
  classical
  have hden0 : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ 0 := by
    have h := offspringEvenMass_pos_of_critical μ hmean hμ1
    positivity
  have hdenfin : offspringEvenMass μ + offspringPositiveEvenMass μ ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨offspringEvenMass_ne_top μ, offspringPositiveEvenMass_ne_top μ⟩
  have hDfin : driverStationaryMassD μ ≠ ∞ := by
    rw [driverStationaryMassD]
    exact ENNReal.div_ne_top (offspringEvenMass_ne_top μ) hden0
  have hUfin : driverStationaryMassU μ ≠ ∞ := by
    rw [driverStationaryMassU]
    exact ENNReal.div_ne_top (offspringPositiveEvenMass_ne_top μ) hden0
  let _ : IsFiniteMeasure (driverStationaryMassD μ • Measure.dirac MarkovDriver.D) :=
    Measure.smul_finite _ hDfin
  let _ : IsFiniteMeasure (driverStationaryMassU μ • Measure.dirac MarkovDriver.U) :=
    Measure.smul_finite _ hUfin
  let F : MarkovDriver → ℝ := fun s =>
    if _ : Integrable (fun x => x.2) (spinalRewardKernel μ hmean s) then
      ∫ x, x.2 ∂spinalRewardKernel μ hmean s else 0
  have hF (s : MarkovDriver) : F s = ∫ x, x.2 ∂spinalRewardKernel μ hmean s := by
    simp [F, hint s]
  have hD : Integrable F (driverStationaryMassD μ • Measure.dirac .D) :=
    spinal_integrable_twoState _ _
  have hU : Integrable F (driverStationaryMassU μ • Measure.dirac .U) :=
    spinal_integrable_twoState _ _
  rw [spinalStationaryExpectation]
  conv_lhs => enter [2, s]; rw [← hF s]
  rw [explorationDrivingStationaryLaw, integral_add_measure hD hU]
  simp only [hF, integral_smul_measure, integral_dirac, smul_eq_mul]
  change (driverStationaryMassD μ).toReal * twoStateRewardMean (spinalRewardKernel μ hmean) .D +
    (driverStationaryMassU μ).toReal * twoStateRewardMean (spinalRewardKernel μ hmean) .U = _
  rw [driverStationaryMassD, driverStationaryMassU, ENNReal.toReal_div, ENNReal.toReal_div,
    twoStateCenter, spinalRewardKernel_transitionProbability_DU,
    spinalRewardKernel_transitionProbability_UD,
    ENNReal.toReal_add (offspringEvenMass_ne_top μ) (offspringPositiveEvenMass_ne_top μ)]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    add_comm (offspringPositiveEvenMass μ).toReal (offspringEvenMass μ).toReal]

/-- The closed-form geometric center `(σ²+μ{0}e/(2e-μ{0}))/4` of
[CurienHaasKortchemski2015]. Outside its intended critical, finite-moment domain, zero
denominators and infinite variance are totalized.. -/
noncomputable def meanGeodesicIncrement (μ : Measure ℕ) : ℝ :=
  (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ +
    (μ {0}).toReal * (offspringEvenMass μ).toReal /
      (2 * (offspringEvenMass μ).toReal - (μ {0}).toReal)) / 4

/-! ### Implementation: closed-form row means and exponential moments -/

/-- Valid spinal steps are degrees with a zero-based child index. -/
private def spinalStepEquiv : BGW.Spine.SpineStep ≃ Σ k : ℕ, Fin k where
  toFun p := ⟨p.1.1, ⟨p.1.2 - 1, by have := p.2; omega⟩⟩
  invFun p := ⟨(p.1, p.2.1 + 1), by have := p.2.2; omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Nat.sub_add_cancel p.2.1
  right_inv := by
    rintro ⟨k, j⟩
    apply Sigma.ext rfl
    simp

private theorem spinal_tsum_spineStep (g : ℕ × ℕ → ℝ≥0∞) :
    ∑' z : BGW.Spine.SpineStep, g z.1 = ∑' k : ℕ, ∑ i ∈ Finset.range k, g (k, i + 1) := by
  rw [← spinalStepEquiv.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => g (k, i + 1)) k

/-- A row integral of the collapsed kernel as a degree/child series. -/
private theorem spinal_lintegral_row (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (p : ExplorationPosition)
    (f : MarkovDriver × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂spinalRewardKernel μ hmean (collapsedDrivingPosition p) =
      ∑' k : ℕ, ∑ i ∈ Finset.range k, f (spinalCollapsedPair p (k, i + 1)) * μ {k} := by
  rw [spinalRewardKernel_eq_map_pair, lintegral_map hf (measurable_of_countable _),
    lintegral_countable']
  refine (tsum_congr fun z => ?_).trans
    (spinal_tsum_spineStep fun z => f (spinalCollapsedPair p z) * μ {z.1})
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    BGW.Spine.spineStepLaw_apply, hmean, div_one]

private theorem spinalCollapsedPair_snd_le (p : ExplorationPosition) {k i : ℕ} (hi : i < k) :
    (spinalCollapsedPair p (k, i + 1)).2 ≤ k := by
  have h := explorationStep_fst_le p (i + 1 - 1) (k - (i + 1))
  simp only [spinalCollapsedPair]
  exact_mod_cast h.trans (by omega)

private theorem spinalCollapsedPair_L_snd {k i : ℕ} (hi : i < k) :
    (spinalCollapsedPair .L (k, i + 1)).2 = ((min i (k - i) : ℕ) : ℝ) := by
  simp only [spinalCollapsedPair, Nat.add_sub_cancel]
  congr 1
  simp only [explorationStep]
  split_ifs <;> simp only [] <;> omega

private theorem spinalCollapsedPair_U_snd {k i : ℕ} :
    (spinalCollapsedPair .U (k, i + 1)).2 = ((min i (k - (i + 1)) : ℕ) : ℝ) := by
  simp only [spinalCollapsedPair, Nat.add_sub_cancel]
  congr 1
  simp only [explorationStep]
  split_ifs <;> simp only [] <;> omega

private theorem spinal_ae_reward_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (p : ExplorationPosition) :
    ∀ᵐ x ∂spinalRewardKernel μ hmean (collapsedDrivingPosition p), 0 ≤ x.2 := by
  rw [spinalRewardKernel_eq_map_pair]
  exact (ae_map_iff (measurable_of_countable _).aemeasurable
    (measurableSet_le measurable_const measurable_snd)).mpr
      (ae_of_all _ fun z => Nat.cast_nonneg _)

/-- The source exponential moment gives a common exponential moment of the collapsed rewards. -/
private theorem spinal_hasCommonExponentialMoment (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun k : ℕ => Real.exp (t * k)) μ) :
    HasCommonExponentialMoment (spinalRewardKernel μ hmean) (t / 2) := by
  refine ⟨by positivity, fun s => ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p, collapsedDrivingPosition p = s := by
    cases s
    · exact ⟨.L, rfl⟩
    · exact ⟨.U, rfl⟩
  have hm : Measurable fun x : MarkovDriver × ℝ => Real.exp (t / 2 * |x.2|) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ?_⟩
  rw [spinal_lintegral_row μ hmean p (fun x => ENNReal.ofReal (Real.exp (t / 2 * |x.2|)))
    (ENNReal.measurable_ofReal.comp hm)]
  have hk (k : ℕ) : (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (t / 2 * k)) ≤
      ENNReal.ofReal (2 / t) * ENNReal.ofReal (Real.exp (t * k)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Real.add_one_le_exp (t / 2 * k)
    have h2 : Real.exp (t * k) = Real.exp (t / 2 * k) * Real.exp (t / 2 * k) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2]
    have h3 : (k : ℝ) ≤ 2 / t * Real.exp (t / 2 * k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 := (Real.exp_pos (t / 2 * k)).le
    nlinarith
  calc ∑' k : ℕ, ∑ i ∈ Finset.range k,
        ENNReal.ofReal (Real.exp (t / 2 * |(spinalCollapsedPair p (k, i + 1)).2|)) * μ {k}
      ≤ ∑' k : ℕ, ∑ _i ∈ Finset.range k,
          ENNReal.ofReal (Real.exp (t / 2 * k)) * μ {k} := by
        refine ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        have hle := spinalCollapsedPair_snd_le p hi'
        have hnn : 0 ≤ (spinalCollapsedPair p (k, i + 1)).2 := Nat.cast_nonneg _
        gcongr
        rw [abs_of_nonneg hnn]
        exact hle
    _ = ∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp (t / 2 * k)) * μ {k} := by
        refine tsum_congr fun k => ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 / t) * (ENNReal.ofReal (Real.exp (t * k)) * μ {k}) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hk k) (by positivity)
    _ = ENNReal.ofReal (2 / t) * ∫⁻ k, ENNReal.ofReal (Real.exp (t * k)) ∂μ := by
        rw [ENNReal.tsum_mul_left, lintegral_countable']
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint.lintegral_lt_top

private theorem spinal_integrable_reward (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun k : ℕ => Real.exp (t * k)) μ) (s : MarkovDriver) :
    Integrable (fun x : MarkovDriver × ℝ => x.2) (spinalRewardKernel μ hmean s) := by
  have h := (spinal_hasCommonExponentialMoment μ hmean ht hint).2 s
  refine (h.const_mul (2 / t)).mono' measurable_snd.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have h1 := Real.add_one_le_exp (t / 2 * |x.2|)
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ ht]
  nlinarith [abs_nonneg x.2]

/-- The geometric center of [CurienHaasKortchemski2015] is its stationary reward expectation.. -/
theorem meanGeodesicIncrement_eq_spinalStationaryExpectation (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ) :
    meanGeodesicIncrement μ = spinalStationaryExpectation μ hmean := by
  obtain ⟨t, ht, hint⟩ := hexp
  rw [spinalStationaryExpectation_eq_twoStateCenter μ hmean hμ1
    (spinal_integrable_reward μ hmean ht hint)]
  obtain ⟨hDsum, hUsum⟩ := Internal.spinalRowSums_toReal μ hmean ht hint
  set LD : ℝ≥0∞ := ∑' k : ℕ, (Internal.spinalRowSumD k : ℝ≥0∞) * μ {k} with hLD
  set LU : ℝ≥0∞ := ∑' k : ℕ, (Internal.spinalRowSumU k : ℝ≥0∞) * μ {k} with hLU
  have hrowD : ∫⁻ x, ENNReal.ofReal x.2 ∂spinalRewardKernel μ hmean .D = LD := by
    rw [show (MarkovDriver.D) = collapsedDrivingPosition .L from rfl,
      spinal_lintegral_row μ hmean .L (fun x => ENNReal.ofReal x.2)
        (ENNReal.measurable_ofReal.comp measurable_snd)]
    refine tsum_congr fun k => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Internal.spinalRowSumD, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [spinalCollapsedPair_L_snd (Finset.mem_range.mp hi), ENNReal.ofReal_natCast]
  have hrowU : ∫⁻ x, ENNReal.ofReal x.2 ∂spinalRewardKernel μ hmean .U = LU := by
    rw [show (MarkovDriver.U) = collapsedDrivingPosition .U from rfl,
      spinal_lintegral_row μ hmean .U (fun x => ENNReal.ofReal x.2)
        (ENNReal.measurable_ofReal.comp measurable_snd)]
    refine tsum_congr fun k => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [Internal.spinalRowSumU, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spinalCollapsedPair_U_snd, ENNReal.ofReal_natCast]
  have hmD : twoStateRewardMean (spinalRewardKernel μ hmean) .D = LD.toReal := by
    rw [twoStateRewardMean, integral_eq_lintegral_of_nonneg_ae
      (show (0 : MarkovDriver × ℝ → ℝ) ≤ᵐ[spinalRewardKernel μ hmean .D]
        fun x => x.2 from spinal_ae_reward_nonneg μ hmean .L)
      measurable_snd.aestronglyMeasurable]
    exact congrArg ENNReal.toReal hrowD
  have hmU : twoStateRewardMean (spinalRewardKernel μ hmean) .U = LU.toReal := by
    rw [twoStateRewardMean, integral_eq_lintegral_of_nonneg_ae
      (show (0 : MarkovDriver × ℝ → ℝ) ≤ᵐ[spinalRewardKernel μ hmean .U]
        fun x => x.2 from spinal_ae_reward_nonneg μ hmean .U)
      measurable_snd.aestronglyMeasurable]
    exact congrArg ENNReal.toReal hrowU
  have he0 : (offspringEvenMass μ).toReal = (μ {0}).toReal + (offspringPositiveEvenMass μ).toReal := by
    rw [offspringEvenMass_eq_add, ENNReal.toReal_add (measure_ne_top _ _)
      (offspringPositiveEvenMass_ne_top μ)]
  have hepos : 0 < (offspringEvenMass μ).toReal :=
    ENNReal.toReal_pos (offspringEvenMass_pos_of_critical μ hmean hμ1).ne' (offspringEvenMass_ne_top μ)
  have hpe : 0 ≤ (offspringPositiveEvenMass μ).toReal := ENNReal.toReal_nonneg
  change 4 * LD.toReal = _ + (offspringEvenMass μ).toReal at hDsum
  change 4 * LU.toReal = _ - (offspringEvenMass μ).toReal at hUsum
  rw [meanGeodesicIncrement, twoStateCenter, spinalRewardKernel_transitionProbability_DU,
    spinalRewardKernel_transitionProbability_UD, hmD, hmU]
  have hLD' : LD.toReal = (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ +
      (offspringEvenMass μ).toReal) / 4 := by linarith
  have hLU' : LU.toReal = (ProbabilityTheory.variance (fun k : ℕ => (k : ℝ)) μ -
      (offspringEvenMass μ).toReal) / 4 := by linarith
  have hm0 : (μ {0}).toReal = (offspringEvenMass μ).toReal - (offspringPositiveEvenMass μ).toReal := by
    linarith
  rw [hLD', hLU', hm0, show 2 * (offspringEvenMass μ).toReal - ((offspringEvenMass μ).toReal -
      (offspringPositiveEvenMass μ).toReal) = (offspringEvenMass μ).toReal +
        (offspringPositiveEvenMass μ).toReal by ring,
    add_comm (offspringPositiveEvenMass μ).toReal (offspringEvenMass μ).toReal]
  have hden : (offspringEvenMass μ).toReal + (offspringPositiveEvenMass μ).toReal ≠ 0 := by linarith
  field_simp
  ring

/-- Proposition `prop:dev` of [CurienHaasKortchemski2015]: eventual two-sided exponential
deviation of the inclusive exploration sum, started at `(0,L)`, with its exact
`n`-transition convention. -/
theorem spinal_explorationSum_exp_deviation (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hmean : BGW.LocallyFinite.offspringMean μ = 1) (hμ1 : μ {1} = 0)
    (hexp : ∃ t : ℝ, 0 < t ∧ Integrable (fun k : ℕ => Real.exp (t * k)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B N, 0 < B ∧ 1 ≤ N ∧ ∀ n ≥ N,
      (spinalPathMeasure μ hmean
        {steps | |(spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ| ≥ ε}).toReal ≤
          Real.exp (-B * n) := by
  obtain ⟨t, ht, hint⟩ := hexp
  have hpq : 0 < twoStateTransitionProbability (spinalRewardKernel μ hmean) .D .U +
      twoStateTransitionProbability (spinalRewardKernel μ hmean) .U .D := by
    rw [spinalRewardKernel_transitionProbability_DU,
      spinalRewardKernel_transitionProbability_UD]
    have h1 := ENNReal.toReal_pos (offspringEvenMass_pos_of_critical μ hmean hμ1).ne'
      (offspringEvenMass_ne_top μ)
    have h2 : 0 ≤ (offspringPositiveEvenMass μ).toReal := ENNReal.toReal_nonneg
    linarith
  obtain ⟨B, N, hB, hN, hdev⟩ := exists_exp_markovAdditive_deviation
    (spinalRewardKernel μ hmean) ⟨t / 2, spinal_hasCommonExponentialMoment μ hmean ht hint⟩
    hpq hε
  have hgeo : meanGeodesicIncrement μ = twoStateCenter (spinalRewardKernel μ hmean) :=
    (meanGeodesicIncrement_eq_spinalStationaryExpectation μ hmean hμ1 ⟨t, ht, hint⟩).trans
      (spinalStationaryExpectation_eq_twoStateCenter μ hmean hμ1
        (spinal_integrable_reward μ hmean ht hint))
  refine ⟨B, N, hB, hN, fun n hn => ?_⟩
  have hset : {steps : ℕ → BGW.Spine.SpineStep |
      |(spinalExplorationSum steps n : ℝ) / n - meanGeodesicIncrement μ| ≥ ε} =
      spinalCollapsedExploration ⁻¹' {x | |markovAdditiveSum x n / n -
        twoStateCenter (spinalRewardKernel μ hmean)| ≥ ε} := by
    ext steps
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, markovAdditiveSum_spinalCollapsedExploration, hgeo]
  rw [hset]
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) (hdev n hn .D)
  rw [← map_spinalCollapsedExploration_eq_markovAdditivePathMeasure μ hmean]
  exact Measure.le_map_apply measurable_spinalCollapsedExploration.aemeasurable _

end BGW.Combinatorics.Dissection
