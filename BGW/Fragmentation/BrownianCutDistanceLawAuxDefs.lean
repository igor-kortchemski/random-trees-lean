/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.PoissonCayley
public import BGW.ContinuumTrees.ContourLawConvergence
public import BGW.Fragmentation.BrownianCuts
public import BGW.Fragmentation.BrownianMarkedCuts
public import BGW.Fragmentation.CayleyCutCompensator
public import BGW.Fragmentation.CayleyCutComparison
public import BGW.MetricMeasure.SampledDistanceContinuity
public import BGW.StableTrees.FiniteVarianceContour
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure

/-!
# Coherent Brownian and finite Cayley cut-distance observables
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- The coded distance is jointly continuous in the path and its two coding times. -/
theorem BrownianCutDistanceLaw.continuous_codingDistance :
    Continuous (fun z : C(unitInterval, ℝ) × unitInterval × unitInterval =>
      Coding.codingDist z.1 z.2.1 z.2.2) := by
  rw [Metric.continuous_iff]
  intro z ε hε
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuous_iff.mp (Coding.continuous_codingDist z.1) z.2 (ε / 2) (by positivity)
  refine ⟨min (ε / 8) δ, lt_min (by positivity) hδ, ?_⟩
  intro w hw
  rw [Prod.dist_eq, max_lt_iff] at hw
  have hnorm : ‖w.1 - z.1‖ < ε / 8 := by
    simpa only [dist_eq_norm] using hw.1.trans_le (min_le_left _ _)
  have ht := hclose w.2 (hw.2.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at ht ⊢
  refine (abs_sub_le _ (Coding.codingDist z.1 w.2.1 w.2.2) _).trans_lt ?_
  linarith [Coding.abs_codingDist_sub_le_norm w.1 z.1 w.2.1 w.2.2]

/-- The joint law of the Vervaat excursion and the independent sequence of uniform times. -/
def brownianMarkCoordinatesLaw :
    ProbabilityMeasure (C(unitInterval, ℝ) × (ℕ → unitInterval)) :=
  ⟨(VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))), inferInstance⟩

/-- The ordinary distance matrix with the original CRT root first and `m` mass marks. -/
def brownianRootedInputMatrix (m : ℕ) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  distanceMatrix (m + 1) (fun i => codedMarks e v i.val)

/-- The ordinary side of BM13 Lemma 5. Matrix index `i` represents `ξ(i+1)`, coded by
`v i`, in the same `2e` metric. -/
def brownianShiftedInputMatrix (m : ℕ) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  distanceMatrix (m + 1) (fun i => Coding.projection (codedExcursion e) (v i.val))

/-- The finite source coordinates are the unrooted labelled tree, iid vertex marks and the
common edge and auxiliary clock labels. The original root has fixed label zero at positive
size. Actual-cut observables use only the original-edge clocks. -/
abbrev CayleyMarkedInput (n m : ℕ) :=
  LabelledTree n × (Fin m → Fin n) × (CayleyClockLabel n → ℝ)

/-- The product source for the rooted input under independent uniform sampling with replacement
and independent rate-`1/√n` clocks. The size-zero product has zero mass. -/
def cayleyMarkedInputMeasure (n m : ℕ) : Measure (CayleyMarkedInput n m) :=
  (uniformCayleyLaw n).prod
    ((Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n)))).prod
      (cayleyClockSourceLaw n (1 / Real.sqrt n)))

/-- The finite source is a probability law at every positive size, including a singleton. -/
theorem isProbabilityMeasure_cayleyMarkedInputMeasure {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsProbabilityMeasure (cayleyMarkedInputMeasure n m) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let := isProbabilityMeasure_uniformCayleyLaw hn
  let : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true]
      exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr Finset.univ_nonempty))
        (ENNReal.natCast_ne_top _)⟩
  have hrate : 0 < 1 / Real.sqrt n := by positivity
  let := isProbabilityMeasure_expMeasure hrate
  unfold cayleyMarkedInputMeasure cayleyClockSourceLaw
  infer_instance

/-- The positive-size finite source, as a law for weak convergence. -/
def cayleyMarkedInputLaw {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ProbabilityMeasure (CayleyMarkedInput n m) :=
  ⟨cayleyMarkedInputMeasure n m, isProbabilityMeasure_cayleyMarkedInputMeasure hn m⟩

/-- Fix label zero as the input root and put the iid vertex samples in the successor slots. -/
def cayleyRootedMarks {n m : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m) :
    Fin (m + 1) → Fin n :=
  Fin.cases ⟨0, hn⟩ x.2.1

/-- The normalized rooted input matrix under the fixed-root convention. -/
def cayleyRootedInputMatrix {n m : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  fun i j => scaledCayleyDistance x.1 (cayleyRootedMarks hn x i) (cayleyRootedMarks hn x j)

/-- The normalized unrooted input matrix, using iid labels in every slot. -/
def cayleyIIDInputMatrix {n m : ℕ} (x : CayleyMarkedInput n m) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => scaledCayleyDistance x.1 (x.2.1 i) (x.2.1 j)

/-- The source assumptions are the coordinates, marginal laws and independence required by
`exists_brownianRainSource`. The two finite-slab observables agree as counting measures.
 -/
structure IsBrownianCutRainSource {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)) : Prop where
  measurable_excursion : Measurable e
  excursion_law : (P : Measure Ω).map e = (VervaatBridge.law : Measure C(unitInterval, ℝ))
  measurable_times : Measurable v
  time_law : (P : Measure Ω).map v =
    Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  measurable_points : ∀ q, Measurable (fun ω => points ω q)
  poisson_slabs : ∀ q, IsPoissonRandomMeasure (P : Measure Ω) (fun ω => ξ ω q) slabIntensity
  representation : ∀ q, ∀ᵐ ω ∂(P : Measure Ω),
    ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum
  independent_slabs : iIndepFun (fun q ω => points ω q) (P : Measure Ω)
  independent_excursion_times : IndepFun e v (P : Measure Ω)
  independent_marks_slabs :
    IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) (P : Measure Ω)

/-- Cumulative geometric locations of the Brownian rain on the `2e`-coded carrier. -/
def brownianCutLocations (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : ℝ → Set (Coding.Space (codedExcursion e)) :=
  geometricRain (Coding.fourPoint (codedExcursion e))
    (fun a b => (Coding.isRealTree (codedExcursion e) a b).1) (codedMarks e v) points

/-- The full mass of the component of input label `i` at time `s`. -/
def brownianCutMass (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) (i : ℕ) (s : ℝ) : ℝ :=
  fullComponentMass (Coding.mass (codedExcursion e)).toFiniteMeasure
    (brownianCutLocations e v points) s (codedMarks e v i)

/-- The infinite cut-distance array of [KortchemskiThevenin2023], computed from one Brownian rain.
A non-integrable component mass gives the Bochner junk value zero; `brownianCutMass_tail`
and `ae_integrableOn_brownianCutMass` exclude this almost surely on the source. -/
def brownianCutDistanceArray (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : Option ℕ → Option ℕ → ℝ :=
  sampledCutDistance (Coding.mass (codedExcursion e)).toFiniteMeasure
    (brownianCutLocations e v points) (codedMarks e v)

/-- The cut root followed by the labels `0,…,k` of [KortchemskiThevenin2023]. A non-integrable
component mass gives the Bochner junk value zero; `brownianCutMass_tail` and
`ae_integrableOn_brownianCutMass` exclude this almost surely on the source. -/
def brownianCutDistanceMatrix (k : ℕ) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  let label : Fin (k + 2) → Option ℕ := Fin.cases none (fun i => some i.val)
  fun i j => brownianCutDistanceArray e v points (label i) (label j)

/-- Root and two-mass cut integrals restricted to `(0,T]`, keeping the extended separation
event and the zero diagonal. -/
def brownianTruncatedCutMatrix (k : ℕ) (T : ℝ≥0) (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  let m := brownianCutMass e v points
  let h (i : Fin (k + 1)) := ∫ s in Ioc (0 : ℝ) (T : ℝ), m i.val s
  Fin.cases (Fin.cases 0 h) (fun i =>
    Fin.cases (h i) fun j =>
      ∫ s in {s ∈ Ioc (0 : ℝ) (T : ℝ) |
        firstSeparation (brownianCutLocations e v points)
          (codedMarks e v i.val) (codedMarks e v j.val) ≤ ENNReal.ofReal s},
        m i.val s + m j.val s)

/-- Lineage-mass integrals of the discrete cut components at horizon `T`. Pair entries
integrate both fractions after separation. Equal input vertices have zero pair entry.
The Cayley construction clips supplied negative clocks to zero, so zero-time cuts can count on raw
input;
the probability model has strictly positive clocks almost surely. -/
def cayleyTruncatedCutMatrix {n k : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (marks : Fin (k + 1) → Fin n) (T : ℝ≥0) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  let m (i : Fin (k + 1)) (s : ℝ) :=
    ((cayleyComponent tree τ s.toNNReal (marks i)).card : ℝ) / n
  let h (i : Fin (k + 1)) := ∫ s in Ioc (0 : ℝ) (T : ℝ), m i s
  Fin.cases (Fin.cases 0 h) (fun i =>
    Fin.cases (h i) fun j =>
      if marks i = marks j then 0 else
        ∫ s in Ioc (cayleySeparationTime tree τ (marks i) (marks j) : ℝ) (T : ℝ),
          m i s + m j s)

/-- The normalized effective counts up to `T`. Subtracting the count up to the earlier
of separation and `T` puts strictly post-separation counts in the pair entries.
The Cayley construction clips supplied negative clocks to zero, so zero-time cuts can count on raw
input;
the probability model has strictly positive clocks almost surely. -/
def cayleyActualCutMatrix {n k : ℕ} (tree : LabelledTree n)
    (τ : tree.1.edgeSet → ℝ) (marks : Fin (k + 1) → Fin n) (T : ℝ≥0) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  let N (i : Fin (k + 1)) (t : ℝ≥0) :=
    (cayleyEffectiveCutCount tree τ (marks i) t : ℝ) / Real.sqrt n
  Fin.cases (Fin.cases 0 (N · T)) (fun i =>
    Fin.cases (N i T) fun j =>
      if marks i = marks j then 0 else
        let t := min T (cayleySeparationTime tree τ (marks i) (marks j))
        (N i T - N i t) + (N j T - N j t))

/-- Output coordinates for the joint finite-input, probe and bounded-horizon limit. -/
abbrev CayleyBrownianJointOutput (k p q : ℕ) :=
  (Fin (k + p + 1) → Fin (k + p + 1) → ℝ) ×
    (Fin q → Fin (k + 2) → Fin (k + 2) → ℝ)

/-- Joint law of the excursion, retained iid marks and one fresh independent time probe. -/
def brownianProbeCoordinatesLaw :
    ProbabilityMeasure ((C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval) :=
  ⟨brownianMarkCoordinatesLaw.toMeasure.prod (volume : Measure unitInterval), inferInstance⟩

/-- Distance from a retained mark to a fresh independent uniform coding-time probe.
Index zero is the coding root by definition. -/
def brownianDistanceToProbe (i : ℕ)
    (z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval) : ℝ :=
  dist (codedMarks z.1.1 z.1.2 i) (Coding.projection (codedExcursion z.1.1) z.2)

/-- Inverse-distance tail with the exponential survival factor at a nonnegative horizon.
At distance zero, Lean's totalized division gives value zero. -/
def brownianInverseDistanceTail (i : ℕ) (T : ℝ≥0)
    (z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval) : ℝ :=
  Real.exp (-(T : ℝ) * brownianDistanceToProbe i z) / brownianDistanceToProbe i z

/-- The Brownian-rain construction supplies all the source hypotheses simultaneously. -/
theorem exists_brownianCutRainSource :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      IsBrownianCutRainSource P e v points ξ := by
  obtain ⟨Ω, mΩ, hBorel, P, hP, e, v, points, ξ, he, heLaw, hv, hvLaw,
    hslabs, hi, hev, hindep⟩ := exists_brownianRainSource
  let : MeasurableSpace Ω := mΩ
  exact ⟨Ω, mΩ, hBorel, ⟨P, hP⟩, e, v, points, ξ,
    ⟨he, heLaw, hv, hvLaw, fun q => (hslabs q).1, fun q => (hslabs q).2.1,
      fun q => (hslabs q).2.2, hi, hev, hindep⟩⟩

end

end BGW.Fragmentation
