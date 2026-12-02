/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.TwoCoordinateBridge
public import BGW.ContinuumTrees.BrownianD
public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Skorokhod.Postcomp
public import BGW.Skorokhod.ScalingMultiplication
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import all BGW.Multitype.TwoType.JointBridgeLimitAux
public import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import BGW.Probability.Rounding
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Laws and prefixes for the joint two-coordinate bridge

Finite path laws, the joint walk limit and the bridge prefix identities for
[FerayKortchemski2018], Lemmas 4.12 and 4.13. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType
open BGW.Skorokhod
open BGW.Probability.BridgeConvergence
open BGW.ContinuumTrees.BrownianD
open BGW.Probability.WeightedBridge (normalizer)
open JointBridgeLimitAux JointBridgeLimitPrefixAux
/-- Pair two scalar càdlàg paths as one path valued in `ℝ × ℝ`, using one time
domain. -/
def pairedPath {T : ℝ} (f g : D T ℝ) : D T (ℝ × ℝ) :=
  ⟨fun t => (f t, g t),
    (isCadlag f).continuous_comp₂ (isCadlag g) (by fun_prop)⟩

/-- Evaluation of a paired path is the pair of scalar evaluations. -/
@[simp] theorem pairedPath_apply {T : ℝ} (f g : D T ℝ) (t : Set.Icc (0 : ℝ) T) :
    pairedPath f g t = (f t, g t) := by
  rfl

/-- Pairing is continuous at a pair of continuous paths, where scalar J1 convergence gives
uniform convergence in each coordinate. -/
theorem continuousAt_pairedPath {T : ℝ} {f g : D T ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    ContinuousAt (fun p : D T ℝ × D T ℝ => pairedPath p.1 p.2) (f, g) := by
  exact continuousAt_pair_eval (fun p => pairedPath p.1 p.2) (fun _ _ => rfl) hf hg

/-- Pairing is measurable for the Borel sigma-algebras of the J1 spaces. -/
theorem measurable_pairedPath {T : ℝ} :
    Measurable (fun p : D T ℝ × D T ℝ => pairedPath p.1 p.2) := by
  by_cases hT : 0 ≤ T
  · apply measurable_D_of_eval hT
    intro t
    exact ((measurable_eval t).comp measurable_fst).prodMk
      ((measurable_eval t).comp measurable_snd)
  · have hempty : IsEmpty (Set.Icc (0 : ℝ) T) :=
      ⟨fun t => (not_le_of_gt (lt_of_not_ge hT)) (le_trans t.property.1 t.property.2)⟩
    let _ : Subsingleton (D T (ℝ × ℝ)) :=
      ⟨fun f g => Skorokhod.ext fun t => isEmptyElim t⟩
    exact measurable_of_subsingleton_codomain _

/-- First scalar component of a vector-valued càdlàg path. -/
def pairFst {T : ℝ} (f : D T (ℝ × ℝ)) : D T ℝ :=
  D.postcomp ⟨Prod.fst, continuous_fst⟩ f

/-- Second scalar component of a vector-valued càdlàg path. -/
def pairSnd {T : ℝ} (f : D T (ℝ × ℝ)) : D T ℝ :=
  D.postcomp ⟨Prod.snd, continuous_snd⟩ f

/-- The first component of a paired path is the original first path. -/
@[simp] theorem pairFst_pairedPath {T : ℝ} (f g : D T ℝ) :
    pairFst (pairedPath f g) = f := by
  rfl

/-- The second component of a paired path is the original second path. -/
@[simp] theorem pairSnd_pairedPath {T : ℝ} (f g : D T ℝ) :
    pairSnd (pairedPath f g) = g := by
  rfl

/-- Extend a finite two-coordinate increment vector by `(0,0)`, reusing the scalar extension. -/
private def extendTwoCoordinateIncrements {N A B : ℕ} (p : TwoCoordinateBridge N A B) :
    ℕ → ℕ × ℕ := fun i =>
  (extendIncrements (fun k => (p.val k).1) i,
    extendIncrements (fun k => (p.val k).2) i)

/-- Group white increments into consecutive blocks of lengths given by the black increments. -/
private def groupedPairIncrements (ω : (ℕ → ℕ) × (ℕ → ℕ)) (i : ℕ) : ℕ × ℕ :=
  (ω.1 i, ∑ j ∈ Finset.range (ω.1 i),
    ω.2 ((∑ k ∈ Finset.range i, ω.1 k) + j))

/-- The signed endpoint `(H_N, B̄_N)`. Every second-coordinate increment is centered in `ℤ`. -/
def rawEndpoint (N : ℕ) (x : ℕ → ℕ × ℕ) : ℤ × ℤ :=
  ((∑ i ∈ Finset.range N, (x i).1 : ℕ),
    ∑ i ∈ Finset.range N, (((x i).2 : ℤ) - 1))

/-- The centered hidden path `(H_floor - u A) / Dbullet`.
At `Dbullet = 0` it is the zero path by totalized division. -/
noncomputable def hiddenCenteredPath (N A : ℕ) (Dbullet : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ :=
  movingWalkPath A Dbullet N (fun i => (x i).1)

/-- The ordinary signed residual path `B̄_floor / Dcirc`, zero at `Dcirc = 0`. -/
noncomputable def ordinaryResidualPath (N : ℕ) (Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ :=
  realStepPath 1 N Dcirc
    (fun i => ((((x i).2 : ℤ) - 1 : ℤ) : ℝ))

/-- The centered residual `(B̄_floor - (N/A) Dbullet Hhat) / Dcirc`.
At `Dbullet = 0` or `A = 0` the cross-term vanishes. At `Dcirc = 0` the path is zero. -/
noncomputable def residualCenteredPath (N A : ℕ) (Dbullet Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ where
  toFun t := ordinaryResidualPath N Dcirc x t -
    (((N : ℝ) / (A : ℝ)) * Dbullet * hiddenCenteredPath N A Dbullet x t) / Dcirc
  isCadlag' := (isCadlag (ordinaryResidualPath N Dcirc x)).sub
    ((isCadlag (hiddenCenteredPath N A Dbullet x)).continuous_comp
      (g := fun y : ℝ => ((N : ℝ) / (A : ℝ)) * Dbullet * y / Dcirc) (by fun_prop))

/-- The joint hidden and centered-residual path on vector-valued Skorokhod space. -/
noncomputable def jointCenteredPath (N A : ℕ) (Dbullet Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 (ℝ × ℝ) :=
  pairedPath (hiddenCenteredPath N A Dbullet x)
    (residualCenteredPath N A Dbullet Dcirc x)
private theorem joint_eval_sums (N A : ℕ) (Db Dc : ℝ) (x : ℕ → ℕ × ℕ)
    (t : Set.Icc (0 : ℝ) 1) :
    let m := ⌊(N : ℝ) * (t : ℝ)⌋₊
    let h := ∑ i ∈ Finset.range m, (x i).1
    let j := ∑ i ∈ Finset.range m, (x i).2
    let u := (h : ℝ) / Db - (A / Db) * (t : ℝ)
    jointCenteredPath N A Db Dc x t =
      (u, ((j : ℝ) - m) / Dc - ((N : ℝ) / A * Db * u) / Dc) := by
  simp only [jointCenteredPath, pairedPath_apply, hiddenCenteredPath, movingWalkPath,
    residualCenteredPath, ordinaryResidualPath, driftPath, realStepPath_apply, coe_mk,
    linearPath, ofContinuous, ContinuousMap.coe_mk, BGW.Probability.RealWalk.partialSum,
    Int.cast_sub, Int.cast_natCast, Int.cast_one, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_sum]

/-- The centered joint path depends measurably on the increment sequence. -/
theorem measurable_jointCenteredPath (N A : ℕ) (Dbullet Dcirc : ℝ) :
    Measurable (jointCenteredPath N A Dbullet Dcirc) := by
  apply measurable_D_of_eval zero_le_one
  intro t
  simp only [joint_eval_sums]
  fun_prop

/-- The ordinary residual path depends measurably on the increment sequence. -/
theorem measurable_ordinaryResidualPath (N : ℕ) (Dcirc : ℝ) :
    Measurable (ordinaryResidualPath N Dcirc) := by
  apply measurable_D_of_eval (F := _) zero_le_one
  intro t
  change Measurable (fun x : ℕ → ℕ × ℕ =>
    (∑ i ∈ Finset.range ⌊(N : ℝ) * (t : ℝ)⌋₊,
      ((((x i).2 : ℤ) - 1 : ℤ) : ℝ)) / Dcirc)
  fun_prop

/-- The discrete clock path `H_floor / K - u`, using floor `N u` and denominator `K`.
At `K = 0` it is the path `u ↦ -u`. -/
noncomputable def clockPath (N K : ℕ) (x : ℕ → ℕ × ℕ) : D 1 ℝ :=
  driftPath 1 (realStepPath 1 N K (fun i => ((x i).1 : ℝ)))

/-- The uniform additive clock error `sup_u |H_floor / K - u|`. The supremum is over a
nonempty time domain and is finite by boundedness of càdlàg paths. At `K = 0` the error is 1. -/
noncomputable def clockError (N K : ℕ) (x : ℕ → ℕ × ℕ) : ℝ :=
  ⨆ t, |clockPath N K x t|

/-- The clock path depends measurably on the increment sequence. -/
theorem measurable_clockPath (N K : ℕ) :
    Measurable (clockPath N K) := by
  apply measurable_D_of_eval (F := _) zero_le_one
  intro t
  simp only [clockPath, driftPath, realStepPath_apply, linearPath, ofContinuous,
    coe_mk, ContinuousMap.coe_mk, one_mul]
  change Measurable (fun x : ℕ → ℕ × ℕ =>
    (∑ i ∈ Finset.range ⌊(N : ℝ) * (t : ℝ)⌋₊, ((x i).1 : ℝ)) / (K : ℝ) -
      (t : ℝ))
  fun_prop

/-- The uniform clock error is a measurable real observation. -/
theorem measurable_clockError (N K : ℕ) :
    Measurable (clockError N K) := by
  exact measurable_path_sup (measurable_clockPath N K)

/-- Grouping is Borel measurable, with each output coordinate given by a finite block sum. -/
private theorem measurable_groupedPairIncrements :
    Measurable groupedPairIncrements := by
  exact measurable_grouped groupedPairIncrements (fun _ _ => rfl)

/-- The pushforward of the independent black and white row laws by block grouping. -/
@[no_expose]
noncomputable def twoCoordinateWalkSequenceLaw (μ ν : ℕ → PMF ℕ) (n : ℕ) :
    ProbabilityMeasure (ℕ → ℕ × ℕ) :=
  ((natIidLaw (μ n)).prod (natIidLaw (ν n))).map groupedPairIncrements

/-- The grouped increments are iid with the atom formula of the finite two-coordinate bridge.
The displayed measure equality identifies all finite-dimensional laws of the row. -/
theorem twoCoordinateWalkSequenceLaw_eq_infinitePi (μ ν : ℕ → PMF ℕ) (n : ℕ) :
    ∃ Q : ProbabilityMeasure (ℕ × ℕ),
      (∀ p, (Q : Measure (ℕ × ℕ)) {p} =
        (twoCoordinateStepWeight
          (fun c => if c = .even then stepWeights (μ n) else stepWeights (ν n)) p :
            ℝ≥0∞)) ∧
      (twoCoordinateWalkSequenceLaw μ ν n : Measure (ℕ → ℕ × ℕ)) =
        Measure.infinitePi (fun _ : ℕ => (Q : Measure (ℕ × ℕ))) := by
  exact grouped_iid_law (μ n) (ν n) groupedPairIncrements measurable_groupedPairIncrements
    (fun _ _ => rfl)

/-- Law of the joint hidden and centered-residual paths under the unconditioned row law. -/
noncomputable def jointWalkLaw (μ ν : ℕ → PMF ℕ) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure (D 1 (ℝ × ℝ)) :=
  (twoCoordinateWalkSequenceLaw μ ν n).map
    (jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n))

/-- Law of the joint paths on an ordinary `(N,A,N-1)` bridge cell.
Positive length excludes the positive-weight empty cell; a positive normalizer supplies the
finite PMF. -/
@[nolint unusedArguments, no_expose]
noncomputable def jointBridgeLaw (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    ProbabilityMeasure (D 1 (ℝ × ℝ)) :=
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  ⟨(twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
    (fun p => jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n)
      (extendTwoCoordinateIncrements p)), inferInstance⟩

/-- Public pushforward characterization of the joint bridge law on a positive cell. -/
theorem jointBridgeLaw_eq_map (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    (jointBridgeLaw w N A Dbullet Dcirc n _hN hpos : Measure (D 1 (ℝ × ℝ))) =
      (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
        (fun p =>
          let x : ℕ → ℕ × ℕ := fun i =>
            (extendIncrements (fun k => (p.val k).1) i,
              extendIncrements (fun k => (p.val k).2) i)
          jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) x) := by
  rfl

/-- Vector analogue of `BridgeConvergence.prefixLaw`: restriction of a unit-interval
path law to `[0,a]`, including `a = 1`. -/
noncomputable def jointPrefixLaw (P : ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (a : ℝ≥0) (ha : a ≤ 1) : ProbabilityMeasure (D (a : ℝ) (ℝ × ℝ)) :=
  P.map (BGW.Skorokhod.restrict (E := ℝ × ℝ)
    (show (a : ℝ) ≤ 1 by exact_mod_cast ha))

/-- Taking either scalar component of a vector prefix gives the existing scalar `prefixLaw`. -/
theorem jointPrefixLaw_map_components (P : ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (a : ℝ≥0) (ha : a ≤ 1) :
    (jointPrefixLaw P a ha).map pairFst = prefixLaw (P.map pairFst) a ha ∧
      (jointPrefixLaw P a ha).map pairSnd = prefixLaw (P.map pairSnd) a ha := by
  exact ⟨map_restrict_postcomp P a ha ⟨Prod.fst, continuous_fst⟩,
    map_restrict_postcomp P a ha ⟨Prod.snd, continuous_snd⟩⟩
/-- Ordinary residual law on an ordinary bridge cell of positive length and positive weight.
Positive length excludes the positive-weight empty cell. -/
@[nolint unusedArguments, no_expose]
noncomputable def ordinaryResidualLaw (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    ProbabilityMeasure (D 1 ℝ) :=
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  ⟨(twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
    (fun p => ordinaryResidualPath (N n) (Dcirc n)
      (extendTwoCoordinateIncrements p)), inferInstance⟩

/-- Public pushforward characterization of the ordinary residual law on a positive cell. -/
theorem ordinaryResidualLaw_eq_map (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    (ordinaryResidualLaw w N A Dcirc n _hN hpos : Measure (D 1 ℝ)) =
      (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
        (fun p =>
          let x : ℕ → ℕ × ℕ := fun i =>
            (extendIncrements (fun k => (p.val k).1) i,
              extendIncrements (fun k => (p.val k).2) i)
          ordinaryResidualPath (N n) (Dcirc n) x) := by
  rfl

/-- Pair the ordinary residual path with its scalar uniform clock error. -/
private noncomputable def ordinaryResidualClockObservation (N K : ℕ) (Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) : D 1 ℝ × ℝ :=
  (ordinaryResidualPath N Dcirc x, clockError N K x)

/-- The ordinary residual observation is measurable. -/
private theorem measurable_ordinaryResidualClockObservation (N K : ℕ) (Dcirc : ℝ) :
    Measurable (ordinaryResidualClockObservation N K Dcirc) := by
  exact (measurable_ordinaryResidualPath N Dcirc).prodMk (measurable_clockError N K)

/-- Joint law of the ordinary residual path and uniform clock error on an ordinary bridge cell
of positive length and positive weight. Positive length excludes the positive-weight empty cell. -/
@[nolint unusedArguments, no_expose]
noncomputable def ordinaryResidualClockLaw (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A K : ℕ → ℕ) (Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    ProbabilityMeasure (D 1 ℝ × ℝ) :=
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  ⟨(twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
    (fun p => ordinaryResidualClockObservation (N n) (K n) (Dcirc n)
      (extendTwoCoordinateIncrements p)), inferInstance⟩

/-- Public pushforward characterization of the ordinary residual and clock law on a positive
cell. -/
theorem ordinaryResidualClockLaw_eq_map (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A K : ℕ → ℕ) (Dcirc : ℕ → ℝ) (n : ℕ)
    (_hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1)) :
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    (ordinaryResidualClockLaw w N A K Dcirc n _hN hpos : Measure (D 1 ℝ × ℝ)) =
      (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) hpos).toMeasure.map
        (fun p =>
          let x : ℕ → ℕ × ℕ := fun i =>
            (extendIncrements (fun k => (p.val k).1) i,
              extendIncrements (fun k => (p.val k).2) i)
          (ordinaryResidualPath (N n) (Dcirc n) x, clockError (N n) (K n) x)) := by
  rfl

/-- Under a positive cell, the extended grouped bridge is the pushforward of two independent
scalar bridges. The scalar positivity premises follow from `twoCoordinateNormalizer_eq_mul`. -/
private theorem twoCoordinateLaw_map_extend_eq_grouped_scalar_bridges
    (w : VertexType → ℕ → ℝ≥0) (N A B : ℕ)
    (hpos : 0 < twoCoordinateNormalizer w N A B)
    (hBlack : 0 < normalizer (w .even) N A) (hWhite : 0 < normalizer (w .odd) A B) :
    (twoCoordinateLaw w N A B hpos).map extendTwoCoordinateIncrements =
      (BGW.Probability.WeightedBridge.law (w .even) N A hBlack).bind
        (fun b => (BGW.Probability.WeightedBridge.law (w .odd) A B hWhite).map
          (fun c => groupedPairIncrements (extendIncrements b.val, extendIncrements c.val))) := by
  exact map_extended_grouped_bridges w N A B hpos hBlack hWhite
    groupedPairIncrements (fun _ _ => rfl)

/-- The product-Gaussian endpoint LLT on signed lattice cells `(h,b)`, uniform on each fixed
box in the centered and scaled coordinates. It follows from scalar normalizer estimates
and the grouped row atom formula. -/
theorem jointEndpointGaussianLLT (μ ν : ℕ → PMF ℕ) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ)
    (hN : ∀ᶠ n in atTop, 0 < N n) (hA : ∀ᶠ n in atTop, 0 < A n)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n) (hDc : ∀ᶠ n in atTop, 0 < Dcirc n)
    (hDbA : Tendsto (fun n => Dbullet n / (A n : ℝ)) atTop (𝓝 0))
    (hlltB : UniformRowNormalizerGaussianLLT μ N (fun n => (A n : ℝ) / N n) Dbullet)
    (hlltW : UniformRowNormalizerGaussianLLT ν A (fun n => (N n : ℝ) / A n) Dcirc) :
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop, ∀ h b : ℤ,
      let x := ((h : ℝ) - A n) / Dbullet n
      let y := ((b : ℝ) - ((N n : ℝ) / A n) * ((h : ℝ) - A n)) / Dcirc n
      |x| ≤ R → |y| ≤ R →
      |Dbullet n * Dcirc n *
        (twoCoordinateWalkSequenceLaw μ ν n : Measure (ℕ → ℕ × ℕ)).real
          {ω | rawEndpoint (N n) ω = (h, b)} - normalDensity 1 x * normalDensity 1 y| < ε := by
  intro R ε hR hε
  let M := normalDensity 1 0 + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left
    (by unfold normalDensity; positivity)
  let e := min 1 (ε / (6 * M))
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  obtain ⟨δ, hδ, hδclose⟩ := gaussian_near_one R e he
  have hratio := hDbA.eventually (Metric.ball_mem_nhds (0 : ℝ)
    (show 0 < min δ (1 / 2) / R by positivity))
  filter_upwards [hN, hA, hDb, hDc, hratio, hlltB (1 / 2) e (by norm_num) he,
    hlltW (1 / 2) e (by norm_num) he] with n hn ha hdb hdc hrat hB hW
  intro h b
  let x := ((h : ℝ) - A n) / Dbullet n
  let y := ((b : ℝ) - ((N n : ℝ) / A n) * ((h : ℝ) - A n)) / Dcirc n
  change |x| ≤ R → |y| ≤ R → _
  intro hx hy
  have ha' : 0 < (A n : ℝ) := by exact_mod_cast ha
  have hn' : 0 < (N n : ℝ) := by exact_mod_cast hn
  have hrat' : |Dbullet n / (A n : ℝ)| < min δ (1 / 2) / R := by
    rw [Real.dist_eq, sub_zero] at hrat
    exact hrat
  have hh : |(h : ℝ) / A n - 1| < min δ (1 / 2) := by
    rw [show (h : ℝ) / A n - 1 = x * (Dbullet n / A n) by
      dsimp [x]
      field_simp, abs_mul]
    calc
      _ ≤ R * |Dbullet n / (A n : ℝ)| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ < _ := (lt_div_iff₀' hR).mp hrat'
  have hh' := abs_lt.mp (hh.trans_le (min_le_right _ _))
  have hhreal : 0 < (h : ℝ) := by
    have hh₁ := (lt_div_iff₀ ha').mp (show 0 < (h : ℝ) / A n by linarith)
    simpa using hh₁
  have hh0 : 0 ≤ h := by exact_mod_cast hhreal.le
  have hcast : (h.toNat : ℝ) = h := by exact_mod_cast Int.toNat_of_nonneg hh0
  have hk₁ : (1 / 2 : ℝ) * A n ≤ h.toNat := by
    rw [hcast]
    exact (le_div_iff₀ ha').mp (by linarith)
  have hk₂ : (h.toNat : ℝ) ≤ 2 * A n := by
    rw [hcast]
    exact (div_le_iff₀ ha').mp (by linarith)
  let z : ℤ := b + (N n : ℤ)
  let s := Dbullet n * (normalizer (stepWeights (μ n)) (N n) h.toNat : ℝ)
  let t := Dcirc n * (if z < 0 then 0 else
    (normalizer (stepWeights (ν n)) h.toNat z.toNat : ℝ))
  have hs : |s - normalDensity 1 x| < e := by
    simpa only [s, x, ite_eq_right (not_lt_of_ge hh0), div_self hn'.ne', one_mul,
      mul_div_cancel₀ _ hn'.ne'] using
      hB (N n) (by linarith) (by linarith) h
  have hy' : (((z : ℝ) - (h.toNat : ℝ) * ((N n : ℝ) / A n)) / Dcirc n) = y := by
    rw [hcast]
    simp only [z, Int.cast_add, Int.cast_natCast, y]
    apply (div_left_inj' hdc.ne').2
    field_simp
    ring
  have ht₀ : |t - normalDensity ((h : ℝ) / A n) y| < e := by
    have hw := hW h.toNat hk₁ hk₂ z
    rw [hy', hcast] at hw
    exact hw
  have ht : |t - normalDensity 1 y| < 2 * e := by
    have h' := hδclose _ _ (hh.trans_le (min_le_left _ _)) hy
    calc
      _ ≤ |t - normalDensity ((h : ℝ) / A n) y| +
          |normalDensity ((h : ℝ) / A n) y - normalDensity 1 y| := abs_sub_le _ _ _
      _ < _ := by linarith
  have hsM : |s| ≤ M := by
    have hu := (abs_sub_le s (normalDensity 1 x) 0)
    simp only [sub_zero] at hu
    have hpeak := normalDensity_one_bound x
    have he₁ : e ≤ 1 := min_le_left _ _
    dsimp [M]
    linarith
  have hyM : |normalDensity 1 y| ≤ M := (normalDensity_one_bound y).trans (by
    dsimp [M]; linarith)
  have heM : 3 * M * e < ε := by
    have hel : e * (6 * M) ≤ ε :=
      (le_div_iff₀ (show 0 < 6 * M by positivity)).mp (min_le_right 1 (ε / (6 * M)))
    nlinarith
  have heq : (twoCoordinateWalkSequenceLaw μ ν n : Measure (ℕ → ℕ × ℕ)).real
      {ω | rawEndpoint (N n) ω = (h, b)} =
        (normalizer (stepWeights (μ n)) (N n) h.toNat : ℝ) *
          (if z < 0 then 0 else (normalizer (stepWeights (ν n)) h.toNat z.toNat : ℝ)) := by
    let B := {ω : ℕ → ℕ | ((∑ i ∈ Finset.range (N n), ω i : ℕ) : ℤ) = h}
    let W := {ω : ℕ → ℕ | ((∑ i ∈ Finset.range h.toNat, ω i : ℕ) : ℤ) = z}
    have hset : groupedPairIncrements ⁻¹' {ω | rawEndpoint (N n) ω = (h, b)} = B ×ˢ W := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, rawEndpoint, groupedPairIncrements,
        Prod.mk.injEq, Finset.sum_sub_distrib, ← Nat.cast_sum, sum_consecutive_blocks,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, mem_prod, B, W]
      constructor <;> rintro ⟨hb, hw⟩ <;> refine ⟨hb, ?_⟩
      all_goals
        have hhN : ∑ i ∈ Finset.range (N n), ω.1 i = h.toNat := by omega
        simp only [hhN, z] at *
        omega
    have hm : Measurable (rawEndpoint (N n)) := by
      unfold rawEndpoint
      fun_prop
    have hmeas : MeasurableSet {ω | rawEndpoint (N n) ω = (h, b)} :=
      hm (measurableSet_singleton (h, b))
    rw [measureReal_def, twoCoordinateWalkSequenceLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply measurable_groupedPairIncrements hmeas,
      ProbabilityMeasure.toMeasure_prod, hset, Measure.prod_prod]
    rw [show (natIidLaw (μ n) : Measure (ℕ → ℕ)) B = _ from
      iid_prefix_sum (μ n) (N n) h, show (natIidLaw (ν n) : Measure (ℕ → ℕ)) W = _ from
      iid_prefix_sum (ν n) h.toNat z]
    rw [ite_eq_right (not_lt_of_ge hh0), ENNReal.toReal_mul]
    split_ifs <;> simp
  rw [heq, show Dbullet n * Dcirc n * _ = s * t by dsimp [s, t]; ring]
  change |s * t - normalDensity 1 x * normalDensity 1 y| < ε
  let u := normalDensity 1 x
  let v := normalDensity 1 y
  rw [show s * t - u * v = s * (t - v) + (s - u) * v by ring]
  calc
    _ ≤ |s| * |t - v| + |s - u| * |v| := by
      simpa only [abs_mul] using abs_add_le (s * (t - v)) ((s - u) * v)
    _ ≤ M * (2 * e) + e * M := add_le_add
      (mul_le_mul hsM ht.le (abs_nonneg _) (by positivity))
      (mul_le_mul hs.le hyM (abs_nonneg _) he.le)
    _ < ε := by linarith

/-- Walk tightness from weak convergence of both scalar marginals to almost surely continuous
paths. Continuity at the limiting pairs allows a common J1 time change. -/
theorem isTightMeasureSet_jointWalkLaw (μ ν : ℕ → PMF ℕ) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ) (QH QR : ProbabilityMeasure (D 1 ℝ))
    (hH : Tendsto (fun n => (jointWalkLaw μ ν N A Dbullet Dcirc n).map pairFst)
      atTop (𝓝 QH))
    (hR : Tendsto (fun n => (jointWalkLaw μ ν N A Dbullet Dcirc n).map pairSnd)
      atTop (𝓝 QR))
    (hHcont : ∀ᵐ (f : D 1 ℝ) ∂(QH : Measure (D 1 ℝ)), Continuous f)
    (hRcont : ∀ᵐ (f : D 1 ℝ) ∂(QR : Measure (D 1 ℝ)), Continuous f) :
    IsTightMeasureSet (Set.range fun n =>
      (jointWalkLaw μ ν N A Dbullet Dcirc n : Measure (D 1 (ℝ × ℝ)))) := by
  exact tight_vector_paths (jointWalkLaw μ ν N A Dbullet Dcirc) pairFst pairSnd
    (fun p => pairedPath p.1 p.2) (D.measurable_postcomp _) (D.measurable_postcomp _)
    measurable_pairedPath (fun x => Skorokhod.ext fun t => Prod.eta (x t))
    (fun _ _ => continuousAt_pairedPath) QH QR hH hR hHcont hRcont

/-- Conditioned tightness from weak convergence of both scalar marginals to almost surely
continuous paths. The limiting marginals can have dependent couplings. -/
theorem isTightMeasureSet_jointBridgeLaw (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (QH QR : ProbabilityMeasure (D 1 ℝ))
    (hH : Tendsto (fun n =>
      (jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairFst) atTop (𝓝 QH))
    (hR : Tendsto (fun n =>
      (jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairSnd) atTop (𝓝 QR))
    (hHcont : ∀ᵐ (f : D 1 ℝ) ∂(QH : Measure (D 1 ℝ)), Continuous f)
    (hRcont : ∀ᵐ (f : D 1 ℝ) ∂(QR : Measure (D 1 ℝ)), Continuous f) :
    IsTightMeasureSet (Set.range fun n =>
      (jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n) : Measure (D 1 (ℝ × ℝ)))) := by
  exact tight_vector_paths (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n))
    pairFst pairSnd
    (fun p => pairedPath p.1 p.2) (D.measurable_postcomp _) (D.measurable_postcomp _)
    measurable_pairedPath (fun x => Skorokhod.ext fun t => Prod.eta (x t))
    (fun _ _ => continuousAt_pairedPath) QH QR hH hR hHcont hRcont
/-- Generic form of the joint walk limit in [FerayKortchemski2018], Lemma 4.12.
The scalar white walk is independent of the black walk before it is evaluated at the black clock
`H_floor / A`, which tends uniformly to the identity by `hDbA` and the black functional limit.
The white functional limit on `[0,2]` accommodates clocks slightly above one.
The white mean fixes the residual centering, and `hA` gives positivity of the black clock
denominator. The white variance normalization `_hvarν` is retained as a domain condition,
although this proof does not use it.
The diverging residual scale removes the bounded floor error and is eventually positive. -/
@[nolint unusedArguments]
theorem jointWalkLaw_tendsto (μ ν : ℕ → PMF ℕ) (N A K : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ)
    (hA : ∀ᶠ n in atTop, A n = K n + 1)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n) (hDc : Tendsto Dcirc atTop atTop)
    (hDbA : Tendsto (fun n => Dbullet n / (A n : ℝ)) atTop (𝓝 0))
    (hmeanν : ∀ᶠ n in atTop, stepMean (ν n) = (N n : ℝ) / (A n : ℝ))
    (_hvarν : ∀ᶠ n in atTop,
      Dcirc n ^ 2 = stepVariance (ν n) * (K n : ℝ))
    (hH : Tendsto (fun n => (natIidLaw (μ n)).map
      (movingWalkPath (A n) (Dbullet n) (N n))) atTop (𝓝 (wienerD 1 1)))
    (hW : Tendsto (fun n => (natIidLaw (ν n)).map
      (fun ω => realStepPath 2 (A n) (Dcirc n) (fun i => (ω i : ℝ) - stepMean (ν n))))
        atTop (𝓝 (wienerD 1 2))) :
    Tendsto (jointWalkLaw μ ν N A Dbullet Dcirc) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map
        (fun p => pairedPath p.1 p.2))) := by
  let J (n : ℕ) := jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) ∘ groupedPairIncrements
  have hrow (n : ℕ) : jointWalkLaw μ ν N A Dbullet Dcirc n =
      (((natIidLaw (μ n)).prod (natIidLaw (ν n))).map (J n)) :=
    ProbabilityMeasure.toMeasure_injective
      (Measure.map_map (measurable_jointCenteredPath _ _ _ _)
        measurable_groupedPairIncrements)
  rw [show jointWalkLaw μ ν N A Dbullet Dcirc = _ from funext hrow]
  exact tendsto_grouped_rows μ ν N A Dbullet Dcirc
    groupedPairIncrements (fun _ _ => rfl) J (fun _ _ _ => rfl)
    (fun p => pairedPath p.1 p.2) measurable_pairedPath
    (fun _ _ _ => rfl) (hA.mono fun _ h => by omega) hDb hDc hDbA hmeanν hH hW

/-- The finite prefix density on `[0,a]`. Reconstruct the two unsigned lattice sums at
`m = floor (N * a)` by rounding. On walk prefixes at nonzero scales this recovers the exact sums.
The density is the product of the black and white suffix normalizers divided by the full
two-coordinate normalizer. Inadmissible reconstructed sums give zero. Division totalizes to
zero for zero normalizer, which positivity excludes in the density identity. -/
noncomputable def jointBridgePrefixDensity (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (Dbullet Dcirc : ℝ) (a : ℝ≥0) (x : D (a : ℝ) (ℝ × ℝ)) : ℝ :=
  let m := ⌊(N : ℝ) * (a : ℝ)⌋₊
  let q := x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩
  let h := round ((a : ℝ) * A + Dbullet * q.1)
  let j := round ((m : ℝ) + ((N : ℝ) / A) * Dbullet * q.1 + Dcirc * q.2)
  if m ≤ N ∧ 0 ≤ h ∧ h ≤ (A : ℤ) ∧ 0 ≤ j ∧ j ≤ ((N - 1 : ℕ) : ℤ) then
    (normalizer (w .even) (N - m) (A - h.toNat) : ℝ) *
      (normalizer (w .odd) (A - h.toNat) (N - 1 - j.toNat) : ℝ) /
      (twoCoordinateNormalizer w N A (N - 1) : ℝ)
  else 0

/-- The concrete suffix-normalizer density is measurable by endpoint evaluation. -/
theorem measurable_jointBridgePrefixDensity (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ) (Dbullet Dcirc : ℝ) (a : ℝ≥0) :
    Measurable (jointBridgePrefixDensity w N A Dbullet Dcirc a) := by
  let m := ⌊(N : ℝ) * (a : ℝ)⌋₊
  let h : D (a : ℝ) (ℝ × ℝ) → ℤ := fun x =>
    round ((a : ℝ) * A + Dbullet * (x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩).1)
  let j : D (a : ℝ) (ℝ × ℝ) → ℤ := fun x =>
    round ((m : ℝ) + ((N : ℝ) / A) * Dbullet *
      (x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩).1 + Dcirc *
        (x ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩).2)
  have hm : Measurable (fun z : ℤ => (normalizer (w .even) (N - m) (A - z.toNat) : ℝ)) :=
    measurable_of_countable _
  have hEval := measurable_eval (E := ℝ × ℝ) ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩
  have hh : Measurable h := (BGW.Probability.measurable_round).comp <| by
    exact measurable_const.add (measurable_const.mul (hEval.fst))
  have hj : Measurable j := (BGW.Probability.measurable_round).comp <| by
    exact (measurable_const.add (hEval.fst.const_mul ((N : ℝ) / A * Dbullet))).add
      (hEval.snd.const_mul Dcirc)
  unfold jointBridgePrefixDensity
  dsimp only
  apply Measurable.ite (by measurability)
  · apply Measurable.div
    · apply Measurable.mul
      · exact hm.comp hh
      · have hw : Measurable (fun z : ℤ × ℤ =>
            (normalizer (w .odd) (A - z.1.toNat) (N - 1 - z.2.toNat) : ℝ)) :=
          measurable_of_countable _
        exact hw.comp (hh.prodMk hj)
    · exact measurable_const
  · exact measurable_const
private theorem joint_prefix_sums (N A : ℕ) (Db Dc : ℝ) (hDb : Db ≠ 0) (hDc : Dc ≠ 0)
    (x : ℕ → ℕ × ℕ) (t : Set.Icc (0 : ℝ) 1) :
    let m := ⌊(N : ℝ) * (t : ℝ)⌋₊
    let q := jointCenteredPath N A Db Dc x t
    (t : ℝ) * A + Db * q.1 = (∑ i ∈ Finset.range m, (x i).1 : ℕ) ∧
      (m : ℝ) + ((N : ℝ) / A) * Db * q.1 + Dc * q.2 =
        (∑ i ∈ Finset.range m, (x i).2 : ℕ) := by
  rw [joint_eval_sums]
  dsimp only
  constructor <;> field_simp <;> ring
private theorem joint_prefix_dep (N A : ℕ) (Db Dc : ℝ) (a : ℝ≥0) (ha : a ≤ 1) :
    let m := ⌊(N : ℝ) * (a : ℝ)⌋₊
    let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha)
    ∀ x y, (∀ i < m, x i = y i) →
      cut (jointCenteredPath N A Db Dc x) = cut (jointCenteredPath N A Db Dc y) := by
  dsimp only
  intro x y h
  apply Skorokhod.ext
  intro t
  change jointCenteredPath N A Db Dc x _ = jointCenteredPath N A Db Dc y _
  rw [joint_eval_sums, joint_eval_sums]
  have ht : ⌊(N : ℝ) * (t : ℝ)⌋₊ ≤ ⌊(N : ℝ) * (a : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg _))
  have hs (f : ℕ × ℕ → ℕ) :
      (∑ i ∈ Finset.range ⌊(N : ℝ) * (t : ℝ)⌋₊, f (x i)) =
      ∑ i ∈ Finset.range ⌊(N : ℝ) * (t : ℝ)⌋₊, f (y i) :=
    Finset.sum_congr rfl fun i hi => congrArg f (h i ((Finset.mem_range.mp hi).trans_le ht))
  simp only [hs]

/-- The discrete Radon–Nikodym identity for joint prefixes. Summing over the remaining increments
and applying `twoCoordinateNormalizer_eq_mul` gives the concrete density.
The given weights are the actual row atoms. Positive tilts of the weights can be transported
separately using `twoCoordinateLaw_tilt`. -/
theorem jointPrefixLaw_bridge_eq_withDensity (μ ν : ℕ → PMF ℕ)
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ)
    (n : ℕ) (hN : 0 < N n)
    (hpos : 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hw : w n .even = stepWeights (μ n) ∧ w n .odd = stepWeights (ν n))
    (hDb : Dbullet n ≠ 0) (hDc : Dcirc n ≠ 0)
    (a : ℝ≥0) (ha : a ≤ 1) :
    (jointPrefixLaw (jointBridgeLaw w N A Dbullet Dcirc n hN hpos) a ha :
      Measure (D (a : ℝ) (ℝ × ℝ))) =
      (jointPrefixLaw (jointWalkLaw μ ν N A Dbullet Dcirc n) a ha :
        Measure (D (a : ℝ) (ℝ × ℝ))).withDensity
          (fun x => ENNReal.ofReal (jointBridgePrefixDensity (w n) (N n) (A n)
            (Dbullet n) (Dcirc n) a x)) := by
  let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
  let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha)
  let G := cut ∘ jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n)
  let m := ⌊(N n : ℝ) * (a : ℝ)⌋₊
  have hm : m ≤ N n := by
    have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    simpa [m] using Nat.floor_mono (mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (N n)))
  have hcut : Measurable cut := measurable_restrict_of_nonneg a.coe_nonneg (by exact_mod_cast ha)
  have hpath := measurable_jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n)
  obtain ⟨Q, hQ, hQlaw⟩ := twoCoordinateWalkSequenceLaw_eq_infinitePi μ ν n
  have hw' : w n = fun c => if c = .even then stepWeights (μ n) else stepWeights (ν n) := by
    funext c
    cases c
    · simpa using hw.1
    · simpa using hw.2
  simp only [jointPrefixLaw, jointWalkLaw, ProbabilityMeasure.toMeasure_map]
  change Measure.map cut (Measure.map _ (twoCoordinateLaw (w n) _ _ _ hpos).toMeasure) = _
  rw [Measure.map_map hcut (measurable_of_countable _), Measure.map_map hcut hpath, hQlaw]
  apply density_of_finite_prefix Q (w n) (hw'.symm ▸ hQ) hm hpos G
  · exact joint_prefix_dep _ _ _ _ a ha
  · exact ENNReal.measurable_ofReal.comp (measurable_jointBridgePrefixDensity _ _ _ _ _ _)
  · intro x
    have hs := joint_prefix_sums (N n) (A n) (Dbullet n) (Dcirc n) hDb hDc x
      ⟨a, a.coe_nonneg, by exact_mod_cast ha⟩
    dsimp only at hs
    unfold jointBridgePrefixDensity
    dsimp only
    change ENNReal.ofReal (if _ ∧ 0 ≤ round _ ∧ _ then _ else _) = _
    rw [show (G x ⟨a, a.coe_nonneg, le_rfl⟩) =
      jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) x
        ⟨a, a.coe_nonneg, by exact_mod_cast ha⟩ from rfl, hs.1, hs.2]
    have hm' : ⌊(N n : ℝ) * (a : ℝ)⌋₊ ≤ N n := hm
    simp only [round_natCast, Nat.cast_nonneg, Int.ofNat_le, Int.toNat_natCast,
      true_and, hm', twoCoordinateNormalizer_eq_mul (w n) (N n - m)]
    split_ifs
    · rw [← NNReal.coe_mul, ← NNReal.coe_div, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_div hpos.ne']
    · exact ENNReal.ofReal_zero
/-- Convergence of strict vector prefixes and scalar terminal bounds give full convergence. -/
private theorem tendsto_vector_prefix
    (B : ℕ → ProbabilityMeasure (D 1 (ℝ × ℝ))) (Q : ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (hprefix : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun n => (B n).map
        (BGW.Skorokhod.restrict (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le))) atTop
        (𝓝 (Q.map (BGW.Skorokhod.restrict (show (a : ℝ) ≤ 1 by exact_mod_cast ha.2.le)))))
    (hterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        ((B n).map pairFst : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η ∧
        ((B n).map pairSnd : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hQterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1,
        (Q.map pairFst : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η ∧
        (Q.map pairSnd : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    Tendsto B atTop (𝓝 Q) := by
  obtain ⟨a, ha0, ha1, halim⟩ := exists_prefix_times
  have mf : Measurable (pairFst (T := 1)) := D.measurable_postcomp _
  have ms : Measurable (pairSnd (T := 1)) := D.measurable_postcomp _
  have hcf := ae_continuousAt_terminal (Q.map pairFst) fun hε hη => by
    obtain ⟨δ, hδ, hf, _⟩ := hQterminal hε hη
    exact ⟨δ, hδ, hf⟩
  have hcs := ae_continuousAt_terminal (Q.map pairSnd) fun hε hη => by
    obtain ⟨δ, hδ, _, hs⟩ := hQterminal hε hη
    exact ⟨δ, hδ, hs⟩
  have hcf' : QuasiMeasurePreserving pairFst (Q : Measure (D 1 (ℝ × ℝ)))
      (Q.map pairFst : Measure (D 1 ℝ)) :=
    ⟨mf, (ProbabilityMeasure.toMeasure_map Q).symm.le.absolutelyContinuous⟩
  have hcs' : QuasiMeasurePreserving pairSnd (Q : Measure (D 1 (ℝ × ℝ)))
      (Q.map pairSnd : Measure (D 1 ℝ)) :=
    ⟨ms, (ProbabilityMeasure.toMeasure_map Q).symm.le.absolutelyContinuous⟩
  have hQ : ∀ᵐ x : D 1 (ℝ × ℝ) ∂(Q : Measure (D 1 (ℝ × ℝ))),
      ContinuousAt x ⟨1, zero_le_one, le_rfl⟩ := by
    filter_upwards [hcf'.ae hcf, hcs'.ae hcs] with x hf hs
    exact hf.prodMk hs
  have hp (k : ℕ) : Tendsto (fun n => (B n).map (BGW.Skorokhod.restrict (ha1 k).le ∘ id))
      atTop (𝓝 (Q.map (BGW.Skorokhod.restrict (ha1 k).le ∘ id))) :=
    hprefix ⟨a k, (ha0 k).le⟩ ⟨ha0 k, ha1 k⟩
  have hfinal := tendsto_of_tendsto_restrict_of_oscillation B (Y := fun _ => id)
    (fun _ => measurable_id) zero_lt_one (fun k => (ha0 k).le) ha1 halim hp hQ (by
      intro ε hε
      let s (k : ℕ) : Set (D 1 (ℝ × ℝ)) :=
        {x | ε < ⨆ t : {t : Set.Icc (0 : ℝ) 1 // a k ≤ (t : ℝ)},
          dist (x t) (x ⟨a k, (ha0 k).le, (ha1 k).le⟩)}
      change Tendsto (fun k => limsup (fun n =>
        (B n : Measure (D 1 (ℝ × ℝ))).real (s k)) atTop)
        atTop (𝓝 0)
      rw [Metric.tendsto_nhds]
      intro η hη
      obtain ⟨d, hd, hbound⟩ := hterminal (half_pos hε) (show 0 < η / 4 by positivity)
      filter_upwards [halim.eventually (Ioi_mem_nhds (sub_lt_self 1 hd.1))] with k hk
      have hnn : 0 ≤ limsup (fun n => (B n : Measure (D 1 (ℝ × ℝ))).real (s k)) atTop :=
        le_limsup_of_frequently_le (Frequently.of_forall fun _ => measureReal_nonneg)
          (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      refine lt_of_le_of_lt (b := η / 2) ?_ (half_lt_self hη)
      apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg)
      let W := windowExceed (T := 1) (1 - d) (ε / 2)
      have hW : MeasurableSet W :=
        measurableSet_windowExceed (sub_nonneg.mpr hd.2.le) (by linarith [hd.1])
      have hsub : s k ⊆ pairFst ⁻¹' W ∪ pairSnd ⁻¹' W := by
        intro x hx
        by_contra hn
        have hf := fun t ht => le_of_not_gt
          (fun ht' => hn (Or.inl ⟨t, ht, ht'⟩))
        have hs := fun t ht => le_of_not_gt
          (fun ht' => hn (Or.inr ⟨t, ht, ht'⟩))
        let t₀ : Set.Icc (0 : ℝ) 1 := ⟨a k, (ha0 k).le, (ha1 k).le⟩
        let _ : Nonempty {t : Set.Icc (0 : ℝ) 1 // a k ≤ (t : ℝ)} := ⟨⟨t₀, le_rfl⟩⟩
        change ε < ⨆ t : {t : Set.Icc (0 : ℝ) 1 // a k ≤ (t : ℝ)},
          dist (x t) (x t₀) at hx
        apply (not_lt_of_ge ?_) hx
        apply ciSup_le
        intro t
        change max |(x t).1 - (x t₀).1| |(x t).2 - (x t₀).2| ≤ ε
        apply max_le
        · have hh := hf t.val (hk.le.trans t.property)
          have hh₀ := hf t₀ hk.le
          change |(x t).1| ≤ ε / 2 at hh
          change |(x t₀).1| ≤ ε / 2 at hh₀
          have hb : |(x t).1 - (x t₀).1| ≤ |(x t).1| + |(x t₀).1| := by
            simpa using abs_sub_le (x t).1 0 (x t₀).1
          linarith
        · have hh := hs t.val (hk.le.trans t.property)
          have hh₀ := hs t₀ hk.le
          change |(x t).2| ≤ ε / 2 at hh
          change |(x t₀).2| ≤ ε / 2 at hh₀
          have hb : |(x t).2 - (x t₀).2| ≤ |(x t).2| + |(x t₀).2| := by
            simpa using abs_sub_le (x t).2 0 (x t₀).2
          linarith
      filter_upwards [hbound] with n hn
      have hb : (B n : Measure (D 1 (ℝ × ℝ))).real (s k) ≤ η / 2 := by
        have hm := (measure_mono (μ := (B n : Measure (D 1 (ℝ × ℝ)))) hsub).trans
          (measure_union_le _ _)
        have hf := ProbabilityMeasure.toMeasure_map (f := pairFst) (B n)
        have hs := ProbabilityMeasure.toMeasure_map (f := pairSnd) (B n)
        rw [← Measure.map_apply mf hW, ← Measure.map_apply ms hW, ← hf, ← hs] at hm
        rw [measureReal_def]
        apply ENNReal.toReal_le_of_le_ofReal (by positivity)
        exact hm.trans ((add_le_add hn.1.le hn.2.le).trans (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)))
      exact hb)
  have hid (P : ProbabilityMeasure (D 1 (ℝ × ℝ))) : P.map id = P :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  simpa only [hid] using hfinal
/-- Vector analogue of `tendsto_of_prefixLaw_tendsto`. Combine the two scalar terminal
controls to bound vector oscillations and apply the generic restriction criterion. -/
theorem tendsto_of_jointPrefixLaw_tendsto
    (B : ℕ → ProbabilityMeasure (D 1 (ℝ × ℝ))) (Q : ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (hprefix : ∀ (a : ℝ≥0) (ha : a ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun n => jointPrefixLaw (B n) a ha.2.le) atTop
        (𝓝 (jointPrefixLaw Q a ha.2.le)))
    (hterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        ((B n).map pairFst : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η ∧
        ((B n).map pairSnd : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hQterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1,
        (Q.map pairFst : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η ∧
        (Q.map pairSnd : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    Tendsto B atTop (𝓝 Q) := by
  exact tendsto_vector_prefix B Q hprefix hterminal hQterminal
end BGW.Multitype.TwoType
