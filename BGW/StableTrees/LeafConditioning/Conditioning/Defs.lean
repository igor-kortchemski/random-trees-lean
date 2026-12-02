/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.DiscreteForestBasic
import BGW.StableTrees.LeafConditioning.ForestLaw.Defs
import BGW.StableTrees.LeafConditioning.LeafConcentration.Defs
import BGW.StableTrees.LeafConditioning.LeafMass.Defs
import BGW.StableTrees.LeafConditioning.Passage.Defs
import BGW.Analysis.RegularVariation.Potter
import BGW.StableTrees.Attraction.Defs
import BGW.StableTrees.Attraction.Norming
import BGW.StableTrees.Scalar.DensityLaw
import BGW.StableTrees.Scalar.FiniteVariance
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.LocalLimit
import BGW.StableTrees.Scalar.Normalization
public import BGW.StableTrees.LeafConditioning.Vervaat.Defs
public import BGW.Tree.Height

/-!
# Leaf conditioning: Conditioning definitions and adapters

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/Conditioning/Defs.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning

open MeasureTheory ProbabilityTheory Filter Asymptotics BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open scoped ENNReal NNReal Topology

/-- The law of `j` independent `GW_μ` trees, `P_{μ,j}` of the paper.
-/
noncomputable abbrev forestLaw (μ : PMF ℕ) (j : ℕ) : Measure (Fin j → LocallyFinite.Tree) :=
  Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure

/-- "`U` is a bounded nonnegative measurable test with bound `M`": `0 ≤ U ≤ M` pointwise and `U`
measurable for the sigma-algebra of the ambient space (`LocallyFinite.Tree`, or `Fin j →
LocallyFinite.Tree`). The paper's `‖U‖` is any `M` with this property (the least one is
`‖U‖_∞`).
-/
def IsBoundedTest {α : Type*} [MeasurableSpace α] (M : ℝ) (U : α → ℝ) : Prop :=
  Measurable U ∧ ∀ x, 0 ≤ U x ∧ U x ≤ M

open scoped Classical in
/-- Lift of a functional of finite plane trees to `LocallyFinite.Tree`: `g t` at
`t.toLocallyFinite`, junk value `0` at infinite trees (null in the critical case).  Used to
state results about functionals of `PlaneTree` (the Łukasiewicz prefix, ...) against
`bienaymeLaw`.
-/
noncomputable def finiteTreeLift (g : PlaneTree → ℝ≥0∞) : LocallyFinite.Tree → ℝ≥0∞ :=
  fun T => if h : ∃ t : PlaneTree, t.toLocallyFinite = T then g h.choose else 0


/-- Evaluating a finite-tree lift at the locally finite embedding of a plane tree recovers its
value. -/
theorem finiteTreeLift_toLocallyFinite (g : PlaneTree → ℝ≥0∞) (t : PlaneTree) :
    finiteTreeLift g t.toLocallyFinite = g t := by
  have h : ∃ t' : PlaneTree, t'.toLocallyFinite = t.toLocallyFinite := ⟨t, rfl⟩
  simp only [finiteTreeLift, h, ↓reduceDIte]
  exact congrArg g (PlaneTree.toLocallyFinite_injective h.choose_spec)

/-- `{λ(F) = m}` for a forest of `j` trees: the forest is finite and has `m` leaves in total (`= ⋃_p
forestEvent j p m`).  For `j = 1` it is `leafCountEvent m` (`psi_one`).
-/
def forestLeafCountEvent (j m : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  ⋃ p : ℕ, forestEvent j p m

/-- `{λ(F) ≥ m}` for a forest of `j` trees, FINITE forests only (an infinite forest is null for
critical `μ`; this is the convention of `leafCountEvent`).  `m` is a natural number; the real
threshold of the paper is `⌈·⌉₊` (`mem_forestLeafGeEvent_real_iff`).
-/
def forestLeafGeEvent (j m : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | ∃ p m' : ℕ, m ≤ m' ∧ F ∈ forestEvent j p m'}

/-- `{ζ(F) ≥ n}` for a forest, INCLUDING the infinite forests (as `sizeGeEvent`).
-/
def forestSizeGeEvent (j n : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | (∃ i, ¬ FiniteVertices (F i)) ∨ ∃ p : ℕ, F ∈ forestSizeEvent j p ∧ n ≤ p}

/-- The size window `{n - (μ₀⁻¹ + 1) n^{3/4} ≤ ζ(F) ≤ n}` of Lemma 4.3 (`μ0 = μ₀`), finite forests.
-/
def forestSizeWindow (μ0 : ℝ) (j n : ℕ) : Set (Fin j → LocallyFinite.Tree) :=
  {F | ∃ p : ℕ, F ∈ forestSizeEvent j p ∧
    (n : ℝ) - (1 / μ0 + 1) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ p ∧ p ≤ n}

/-- `{λ(τ) ≥ m}` for a single tree: the tree is finite and has at least `m` leaves.
-/
def leafGeEvent (m : ℕ) : Set LocallyFinite.Tree :=
  finiteTreeEvent fun t => m ≤ t.degreeCount 0

/-- The size window `{n - (μ₀⁻¹ + 1) n^{3/4} ≤ ζ(τ) ≤ n}` for a single tree.
-/
def sizeWindow (μ0 : ℝ) (n : ℕ) : Set LocallyFinite.Tree :=
  {T | ∃ p : ℕ, T ∈ sizeEvent p ∧ (n : ℝ) - (1 / μ0 + 1) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ p ∧ p ≤ n}

/-- The CEILING cutoff `⌈μ₀ n - n^{3/4}⌉` of Proposition 4.4(ii) (`ℕ`-valued; the ceiling of a
negative number is `0`, which only affects the small `n` for which `μ₀ n < n^{3/4}`).
-/
noncomputable def leafCutoff (μ : PMF ℕ) (n : ℕ) : ℕ :=
  ⌈(μ 0).toReal * n - (n : ℝ) ^ (3 / 4 : ℝ)⌉₊

/-- `ψ_p(j) = P_{μ,j}(λ = p)` (value in `ℝ≥0∞`, the mass of `forestLeafCountEvent j p`).
-/
noncomputable def psi (μ : PMF ℕ) (p j : ℕ) : ℝ≥0∞ := forestLaw μ j (forestLeafCountEvent j p)

/-- `ψ*_p(j) = P_{μ,j}(λ ≥ p)`.
-/
noncomputable def psiStar (μ : PMF ℕ) (p j : ℕ) : ℝ≥0∞ := forestLaw μ j (forestLeafGeEvent j p)

/-- `ψ_p(j) ≤ ψ*_p(j)` (`forestLeafCountEvent ⊂ forestLeafGeEvent`).
-/
theorem psi_le_psiStar (μ : PMF ℕ) (p j : ℕ) : psi μ p j ≤ psiStar μ p j := by
  refine measure_mono ?_
  rintro F hF
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hF
  exact ⟨q, p, le_rfl, hq⟩

/-- `ψ`, `ψ*` are finite (masses of events of probability measures).
-/
theorem psi_ne_top (μ : PMF ℕ) (p j : ℕ) : psi μ p j ≠ ⊤ := by
  have : IsProbabilityMeasure (forestLaw μ j) := by unfold forestLaw; infer_instance
  exact measure_ne_top _ _


/-- The forest leaf-tail probability is finite. -/
theorem psiStar_ne_top (μ : PMF ℕ) (p j : ℕ) : psiStar μ p j ≠ ⊤ := by
  have : IsProbabilityMeasure (forestLaw μ j) := by unfold forestLaw; infer_instance
  exact measure_ne_top _ _

/-- `T_k(τ)` of Section 5 (line 1280): the first index `i` (zero-based, lexicographic order) such
that `{u(0), …, u(i)}` contains `k` leaves, `∞` if there is none (`⊤`).  Stated as the least `i`
with at least `k` leaves among `u(0..i)` (equal to "exactly `k`" for `k ≥ 1`; for `k = 0` it is
`0`, an irrelevant degenerate case: the paper takes `k ≥ 1`).  `t.degrees` is the depth-first
list of offspring numbers (`childCountAt t i = t.degrees.getD i 0`).
-/
noncomputable def treeLeafTime (t : PlaneTree) (k : ℕ) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : k ≤ (t.degrees.take (i + 1)).count 0), (i : ℕ∞)

/-- `W^{(k)}(τ) = (W_0(τ), …, W_{T_k(τ)}(τ))`, as a list of length `T_k + 1` (junk `[W_0] = [0]` if
`T_k = ∞`; this only happens if `λ(τ) < k`, outside every event below).  `PlaneTree.lukasiewicz
t i = ∑_{r < i} (k_r - 1)` is the paper's `W_i(τ)` (`W_0 = 0`, `W_{i+1} = W_i + k_i - 1`).
-/
noncomputable def treeStopPath (t : PlaneTree) (k : ℕ) : List ℤ :=
  (List.range ((treeLeafTime t k).toNat + 1)).map t.lukasiewicz

/-- `W_{T_k(τ)}(τ)`, the position of the Łukasiewicz path at the `k`-th leaf (BEFORE the leaf is
read, in the paper's indexing).  It equals the NUMBER OF PENDING TREES `j` after the leaf is
read: the remaining part of the tree is a forest of `W_{T_k}` trees
(`treeStopPos_nonneg_and_eq_zero_iff`).
-/
noncomputable def treeStopPos (t : PlaneTree) (k : ℕ) : ℤ :=
  t.lukasiewicz (treeLeafTime t k).toNat

/-- The number of pending trees `j := W_{T_k(τ)}(τ)` as a natural number (`≥ 0` for `k ≤ λ(τ)`).
-/
noncomputable def pendingTrees (t : PlaneTree) (k : ℕ) : ℕ := (treeStopPos t k).toNat

/-- The event "the first-leaf clock deviates": `T = ∞` or `|T/n - target| > n^{-1/4}` (`T : ℕ∞` a
value of `treeLeafTime`; the paper's `|T_u/n - b| > n^{-1/4}` with `T_u = ∞` when the tree has
fewer than `⌊u⌋` leaves, for which the deviation is `+∞`).
-/
def ClockDev (n : ℕ) (target : ℝ) (T : ℕ∞) : Prop :=
  T = ⊤ ∨ (n : ℝ) ^ (-(1 / 4 : ℝ)) < |(T.toNat : ℝ) / n - target|

/-- The i.i.d. walk steps `ω i ∼ μ` (the walk of Proposition 1.4 has increments `ω i - 1`);
`Measure.infinitePi`, as in `BGW.StableTrees.LeafConditioning.Passage`.
-/
noncomputable abbrev iidWalk (μ : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ => μ.toMeasure

/-- `T_k = inf{m ≥ 0 : Λ(m) = k}` of (`eq:notations`, line 1999), with `Λ(m) = walkLeafCount ω m`
(the number of the first `m` steps equal to `-1`); `⊤` if there is none.  `T_k` is the time just
AFTER the `k`-th step `-1` (`T_0 = 0`).  NOTE the offset with the tree clock `treeLeafTime`:
`T_k(walk) = T_k(tree) + 1` (the paper uses `T_k` for both).
-/
noncomputable def walkLeafTime (ω : ℕ → ℕ) (k : ℕ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : walkLeafCount ω m = k), (m : ℕ∞)

/-- `W_{T_k}`, junk `W_0 = 0` if `T_k = ⊤` (null event, never relevant: the events below require
`T_k ≠ ⊤`).
-/
noncomputable def walkStopPos (ω : ℕ → ℕ) (k : ℕ) : ℤ := walkSum ω (walkLeafTime ω k).toNat

/-- `W^{(k)} = (W_0, …, W_{T_k})` as a list of length `T_k + 1`.
-/
noncomputable def walkStopPath (ω : ℕ → ℕ) (k : ℕ) : List ℤ :=
  (List.range ((walkLeafTime ω k).toNat + 1)).map (walkSum ω)

/-- `{T_k < ∞, W_{T_k} = x}`.
-/
def walkStopEvent (k : ℕ) (x : ℤ) : Set (ℕ → ℕ) :=
  {ω | walkLeafTime ω k ≠ ⊤ ∧ walkStopPos ω k = x}

/-- `χ_k(j) = P_j[W_{T_k} = -1]` for the walk started at `j ∈ ℤ`; by translation `P_j[W_{T_k} = -1]
= P[W_{T_k} = -1 - j]` (the clock `T_k` does not depend on the starting point; the paper writes
this identity in the proof of Lemma 6.11).  `χ_n(0) = P[W_{T_n} = -1]`.
-/
noncomputable def chi (μ : PMF ℕ) (k : ℕ) (j : ℤ) : ℝ≥0∞ := iidWalk μ (walkStopEvent k (-1 - j))

/-- The constant test `1` is a bounded nonnegative measurable test (bound `1`); with it Lemma 4.3
and Proposition 4.4 are statements about probabilities.
-/
theorem isBoundedTest_one {α : Type*} [MeasurableSpace α] :
    IsBoundedTest (1 : ℝ) (fun _ : α => (1 : ℝ)) :=
  ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- `χ_k(j)` is finite.
-/
theorem chi_ne_top (μ : PMF ℕ) (k : ℕ) (j : ℤ) : chi μ k j ≠ ⊤ := by
  have : IsProbabilityMeasure (iidWalk μ) := by unfold iidWalk; infer_instance
  exact measure_ne_top _ _

end BGW.StableTrees.LeafConditioning
