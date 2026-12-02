/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.SkeletonPoissonCuts
public import BGW.MetricMeasure.SampledDistanceContinuity
public import Mathlib.Probability.ProductMeasure
import all BGW.Fragmentation.CodedTreeCutsAux
import all BGW.Fragmentation.CodedTreeCutsAuxLaw

/-!
# Random stick sequences and mixed global cut laws

For `x : ℕ → X`, `sampledStickSequence x` records the successive nearest-point attachment
lengths. Its first `n` entries form the sampled prefix determined by `x 0, …, x n`: they agree
with `stickCoordinates` of the corresponding sampled-distance matrix and have the pushforward
law given by `sampledStickLawOn_prefix`. Sampling is with replacement, so repeated samples and
points already in the preceding span contribute zero-length sticks rather than being discarded.
The nearest-point attachment geometry follows [CurienDuquesneKortchemskiManolescu2015].

For a measured Gromov–Hausdorff tree, `sampledStickLaw` is the canonical infinite-stick law on
its quotient. At a fixed time horizon, `stickExhaustionCutLaw` is the canonical Poisson random
cut law associated with a stick sequence. `mixedSkeletonCutLaw` mixes these laws by binding
against a measure on stick sequences; restriction to finite stick prefixes and finite disjoint
counting families intertwines with this mixing.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability
open BGW.MetricMeasure

universe u

/-! ## A. Infinite samples and their stick exhaustion -/

variable {X : Type*} [MetricSpace X]

/-- The successive lengths attached by an infinite sample. Entry `n` uses the
literal distance matrix under `x 0, …, x (n + 1)` and its last stick; repetitions
are kept. -/
noncomputable def sampledStickSequence (x : ℕ → X) : ℕ → ℝ := fun n =>
  stickLength (distanceMatrix (n + 2) (fun i : Fin (n + 2) => x i)) (Fin.last n)

/-- Every coordinate of the infinite sampled-stick sequence is continuous. -/
theorem continuous_sampledStickSequence : Continuous (sampledStickSequence (X := X)) := by
  apply continuous_pi
  intro n
  exact (continuous_stickLength (Fin.last n)).comp
    ((continuous_distanceMatrix (n + 2)).comp
      (continuous_pi fun i => continuous_apply (i : ℕ)))

/-- The first `n` entries depend only on the first `n + 1` samples and are the
existing finite stick-coordinate vector of their distance matrix. -/
theorem sampledStickSequence_prefix (x : ℕ → X) (n : ℕ) (i : Fin n) :
    sampledStickSequence x i = stickCoordinates
      (distanceMatrix (n + 1) (fun j : Fin (n + 1) => x j)) i := by
  rfl

/-- Every stick length of a genuine sampled-distance matrix is nonnegative. -/
theorem sampledStickSequence_nonneg (x : ℕ → X) (n : ℕ) :
    0 ≤ sampledStickSequence x n := by
  exact stickLength_distanceMatrix_nonneg _ _

/-- Repeating any point of the preceding sample gives a zero added stick. -/
theorem sampledStickSequence_eq_zero_of_eq (x : ℕ → X) (n : ℕ)
    (j : Fin (n + 1)) (h : x (n + 1) = x j) :
    sampledStickSequence x n = 0 := by
  apply stickLength_distanceMatrix_eq_zero_of_eq _ (Fin.last n) j
  exact h

/-- Geometrically, the new stick length is the distance from the new sample to
its nearest-point projection onto the preceding span. -/
theorem sampledStickSequence_eq_dist_spanProjection (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (n : ℕ) :
    sampledStickSequence x n = dist (x (n + 1))
      (spanProjection h4 hseg (fun i : Fin (n + 1) => x i) (x (n + 1))) := by
  rw [sampledStickSequence, dist_spanProjection]
  exact stickLength_distanceMatrix h4 hseg (fun i : Fin (n + 2) => x i) (Fin.last n)

/-- The next sampled span is the preceding span together with the segment from
the projected attachment to the new sample. -/
theorem sampledSpan_succ (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (n : ℕ) :
    span (fun i : Fin (n + 2) => x i) = span (fun i : Fin (n + 1) => x i) ∪
      segment
        (spanProjection h4 hseg (fun i : Fin (n + 1) => x i) (x (n + 1)))
        (x (n + 1)) := by
  exact CodedTreeCuts.sampledSpan_succ h4 hseg x n

/-- The sampled spans exhaust the initial point together with all successively
attached segments. This is a set equality, with no distinctness or density
assumption and no claim that the union is closed. -/
theorem iUnion_sampledSpan_eq (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    (⋃ n, span (fun i : Fin (n + 1) => x i)) = {x 0} ∪
      ⋃ n, segment
        (spanProjection h4 hseg (fun i : Fin (n + 1) => x i) (x (n + 1)))
        (x (n + 1)) := by
  ext z
  constructor
  · intro hz
    simp only [mem_iUnion] at hz
    obtain ⟨n, hz⟩ := hz
    induction n with
    | zero =>
        left
        simp only [span, mem_iUnion] at hz
        obtain ⟨i, j, hz⟩ := hz
        have hij : dist (x 0) z = 0 := by
          change dist (x i) z + dist z (x j) = dist (x i) (x j) at hz
          have h0 : i = 0 := Fin.eq_zero i
          have h1 : j = 0 := Fin.eq_zero j
          subst i
          subst j
          have h₁ := dist_nonneg (x := x 0) (y := z)
          have h₂ := dist_nonneg (x := z) (y := x 0)
          rw [dist_self] at hz
          change dist (x 0) z + dist z (x 0) = 0 at hz
          linarith
        exact mem_singleton_iff.mpr (dist_eq_zero.mp hij).symm
    | succ n ih =>
        rw [CodedTreeCuts.sampledSpan_succ h4 hseg x n] at hz
        rcases hz with hz | hz
        · exact ih hz
        · exact Or.inr (mem_iUnion_of_mem n hz)
  · intro hz
    rcases hz with hz | hz
    · rw [mem_singleton_iff] at hz
      subst z
      exact mem_iUnion_of_mem 0 (by
        simpa using sample_mem_span (fun i : Fin 1 => x i) 0)
    · simp only [mem_iUnion] at hz
      obtain ⟨n, hz⟩ := hz
      apply mem_iUnion_of_mem (n + 1)
      rw [CodedTreeCuts.sampledSpan_succ h4 hseg x n]
      exact Or.inr hz

/-! ## B. Infinite stick laws, uniqueness, and conditional mixing -/

variable [MeasurableSpace X]

/-- Borel compatibility and second countability make the infinite stick map
measurable, excluding the arbitrary-Dirac fallback of a nonmeasurable
`Measure.map`. -/
theorem measurable_sampledStickSequence [BorelSpace X] [SecondCountableTopology X] :
    Measurable (sampledStickSequence (X := X)) := by
  exact continuous_sampledStickSequence.measurable

/-- The law of all successive stick lengths under iid sampling with replacement
from `μ`. The full infinite product is pushed forward at once. The Borel and second-countable
instances ensure that the iid pushforward uses the measurable stick map;
the body does not mention them, hence the `nolint`. -/
@[nolint unusedArguments] noncomputable def sampledStickLawOn
    [BorelSpace X] [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (ℕ → ℝ) :=
  ⟨(Measure.infinitePi fun _ : ℕ => (μ : Measure X)).map sampledStickSequence,
    inferInstance⟩

variable [BorelSpace X]

/-- The first `n` infinite stick coordinates have the law obtained by applying
the existing finite stick coordinates to the iid sampled-distance law. -/
theorem sampledStickLawOn_prefix [SecondCountableTopology X]
    (μ : ProbabilityMeasure X) (n : ℕ) :
    (sampledStickLawOn μ).map (fun ℓ => fun i : Fin n => ℓ i) =
      (iidDistanceLawOn μ (n + 1)).map stickCoordinates := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((Measure.infinitePi fun _ : ℕ => (μ : Measure X)).map sampledStickSequence).map
      (fun ℓ => fun i : Fin n => ℓ i) =
    ((Measure.pi fun _ : Fin (n + 1) => (μ : Measure X)).map
      (distanceMatrix (n + 1))).map stickCoordinates
  rw [Measure.map_map (by fun_prop) measurable_sampledStickSequence,
    Measure.map_map (continuous_stickCoordinates n).measurable
      (continuous_distanceMatrix (n + 1)).measurable]
  have hp : (Measure.infinitePi fun _ : ℕ => (μ : Measure X)).map
      (fun x => fun i : Fin (n + 1) => x i) =
      Measure.pi (fun _ : Fin (n + 1) => (μ : Measure X)) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (n + 1) => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [← hp]
  have hfun : (fun (ℓ : ℕ → ℝ) (i : Fin n) => ℓ i) ∘ sampledStickSequence =
      (fun D => stickCoordinates D) ∘ distanceMatrix (n + 1) ∘
        (fun (x : ℕ → X) (i : Fin (n + 1)) => x i) := by
    funext x i
    exact sampledStickSequence_prefix x n i
  rw [hfun]
  have hprefix : Measurable (fun (x : ℕ → X) (i : Fin (n + 1)) => x i) := by fun_prop
  exact (Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => (μ : Measure X))
    (f := fun (x : ℕ → X) (i : Fin (n + 1)) => x i)
    (g := (fun D => stickCoordinates D) ∘ distanceMatrix (n + 1))
    ((continuous_stickCoordinates n).measurable.comp
      (continuous_distanceMatrix (n + 1)).measurable) hprefix).symm

/-- An isometry preserving the sampling measure leaves the infinite stick law
unchanged, including all repeated-sample events. -/
theorem sampledStickLawOn_map_isometry [SecondCountableTopology X]
    {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (f : X → Y) (hf : Isometry f) :
    sampledStickLawOn (μ.map f) = sampledStickLawOn μ := by
  apply ProbabilityMeasure.toMeasure_injective
  have hfm : Measurable f := hf.continuous.measurable
  have hp : (Measure.infinitePi fun _ : ℕ => ((μ.map f : ProbabilityMeasure Y) : Measure Y)) =
      (Measure.infinitePi fun _ : ℕ => (μ : Measure X)).map (fun x i => f (x i)) := by
    exact (Measure.infinitePi_map_pi (μ := fun _ : ℕ => (μ : Measure X))
      (f := fun _ => f) (fun _ => hfm)).symm
  change (Measure.infinitePi fun _ : ℕ => ((μ.map f : ProbabilityMeasure Y) : Measure Y)).map
      sampledStickSequence = (Measure.infinitePi fun _ : ℕ => (μ : Measure X)).map
      sampledStickSequence
  rw [hp, Measure.map_map measurable_sampledStickSequence (by fun_prop)]
  congr 1
  funext x
  apply funext
  intro n
  change sampledStickSequence (fun i => f (x i)) n = sampledStickSequence x n
  unfold sampledStickSequence distanceMatrix
  congr 2
  funext i j
  exact hf.dist_eq _ _

/-- The infinite sampled-stick law on the whole measured-isometry quotient. -/
noncomputable def sampledStickLaw : MeasuredGHSpace.{u} → ProbabilityMeasure (ℕ → ℝ) :=
  Quotient.lift (fun X : CompactMeasuredSpace.{u} => sampledStickLawOn X.law)
    (fun (X Y : CompactMeasuredSpace.{u}) h => by
      obtain ⟨e, he⟩ := h
      have hp : X.law.map e = Y.law := ProbabilityMeasure.toMeasure_injective he
      rw [← hp]
      exact (sampledStickLawOn_map_isometry X.law e e.isometry).symm)

/-- On a represented compact measured space, the quotient stick law is the
fixed-carrier iid construction. -/
@[simp] theorem sampledStickLaw_toMeasuredGHSpace (X : CompactMeasuredSpace.{u}) :
    sampledStickLaw (toMeasuredGHSpace X) = sampledStickLawOn X.law := rfl

/-- Finite-prefix agreement of the quotient infinite stick law with the
existing sampled-distance law. -/
theorem sampledStickLaw_prefix (T : MeasuredGHSpace.{u}) (n : ℕ) :
    (sampledStickLaw T).map (fun ℓ => fun i : Fin n => ℓ i) =
      (MeasuredGHSpace.sampledDistanceLaw (n + 1) T).map stickCoordinates := by
  induction T using Quotient.inductionOn with
  | _ X => exact sampledStickLawOn_prefix X.law n

/-- The quotient infinite stick law is measurable in the measured-isometry
class, using the Giry measurable space on its measure-valued coercion. -/
theorem measurable_sampledStickLaw :
    Measurable (fun T : MeasuredGHSpace.{u} =>
      (sampledStickLaw T : Measure (ℕ → ℝ))) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro S hS
  obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders S).mp hS
  let n := I.sup id + 1
  let g : (Fin n → ℝ) → (I → ℝ) := fun v i =>
    v ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hp : Measurable (fun (ℓ : ℕ → ℝ) (i : Fin n) => ℓ i) := by fun_prop
  have hg : Measurable g := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply _
  let _ : MeasurableSpace (ProbabilityMeasure (Fin (n + 1) → Fin (n + 1) → ℝ)) := borel _
  let _ : BorelSpace (ProbabilityMeasure (Fin (n + 1) → Fin (n + 1) → ℝ)) := ⟨rfl⟩
  have hd₀ : Measurable (MeasuredGHSpace.sampledDistanceLaw.{u} (n + 1)) := by
    exact MeasuredGHSpace.measurable_sampledDistanceLaw (n + 1)
  have hc := CodedTreeCuts.measurable_probabilityMeasure_toMeasure
    (E := Fin (n + 1) → Fin (n + 1) → ℝ)
  have hd : Measurable (fun T : MeasuredGHSpace.{u} =>
      ((MeasuredGHSpace.sampledDistanceLaw (n + 1) T :
        ProbabilityMeasure (Fin (n + 1) → Fin (n + 1) → ℝ)) :
        Measure (Fin (n + 1) → Fin (n + 1) → ℝ))) := by
    change Measurable ((fun μ : ProbabilityMeasure (Fin (n + 1) → Fin (n + 1) → ℝ) =>
      (μ : Measure (Fin (n + 1) → Fin (n + 1) → ℝ))) ∘
        MeasuredGHSpace.sampledDistanceLaw (n + 1))
    exact hc.comp hd₀
  have hf : Measurable (fun T : MeasuredGHSpace.{u} =>
      ((MeasuredGHSpace.sampledDistanceLaw (n + 1) T).map stickCoordinates).toMeasure) := by
    change Measurable ((fun μ : Measure (Fin (n + 1) → Fin (n + 1) → ℝ) =>
      μ.map stickCoordinates) ∘ fun T : MeasuredGHSpace.{u} =>
        ((MeasuredGHSpace.sampledDistanceLaw (n + 1) T :
          ProbabilityMeasure (Fin (n + 1) → Fin (n + 1) → ℝ)) :
          Measure (Fin (n + 1) → Fin (n + 1) → ℝ)))
    exact (Measure.measurable_map _ (continuous_stickCoordinates n).measurable).comp hd
  have heq : (fun T : MeasuredGHSpace.{u} => (sampledStickLaw T : Measure (ℕ → ℝ))
      (cylinder I B)) = (fun T : MeasuredGHSpace.{u} =>
        ((MeasuredGHSpace.sampledDistanceLaw (n + 1) T).map stickCoordinates).toMeasure
          (g ⁻¹' B)) := by
    funext T
    have hfin : ((MeasuredGHSpace.sampledDistanceLaw (n + 1) T).map stickCoordinates).toMeasure =
        ((sampledStickLaw T).map (fun (ℓ : ℕ → ℝ) (i : Fin n) => ℓ i)).toMeasure :=
      congrArg (fun μ : ProbabilityMeasure (Fin n → ℝ) => μ.toMeasure)
        (sampledStickLaw_prefix T n).symm
    have hgcomp : g ∘ (fun (ℓ : ℕ → ℝ) (i : Fin n) => ℓ i) = I.restrict := by
      funext ℓ i
      rfl
    rw [cylinder, hfin, ← Measure.map_apply hg hB,
      ← Measure.map_apply (Finset.measurable_restrict I) hB,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hg hp, hgcomp]
  rw [heq]
  exact (Measure.measurable_coe (hg hB)).comp hf

/-- There is a probability law shared by every global Poisson random measure with the given
intensity. This packages existence with the uniqueness used by the canonical
definition; joint finite-intensity counts are the determining observables. -/
private theorem exists_canonical_stickExhaustionCutLaw (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    ∃ ν : Measure (Measure (ℝ≥0 × (ℕ × ℝ))), IsProbabilityMeasure ν ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))},
        IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T ℓ) → P.map ξ = ν := by
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hξ, hi, hm, hrep, hperm⟩ :=
    exists_stickExhaustionPoissonCuts T ℓ
  let _ : MeasurableSpace Ω := mΩ
  let _ : IsProbabilityMeasure P := hP
  refine ⟨P.map ξ, inferInstance, ?_⟩
  intro Ω' _ Q ζ hζ
  apply CodedTreeCuts.prm_map_eq hζ hξ
  intro n
  rw [stickExhaustionIntensity_prefix]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)

/-- The canonical law of a global Poisson random measure with the given
stick-exhaustion intensity. Choice is extensional: every such PRM has this law.
At zero intensity, including `T = 0` or every `ℓ k ≤ 0`, this is
`Measure.dirac 0`. -/
@[no_expose]
noncomputable def stickExhaustionCutLaw (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    Measure (Measure (ℝ≥0 × (ℕ × ℝ))) :=
  Classical.choose (exists_canonical_stickExhaustionCutLaw.{0} T ℓ)

/-- The canonical global cut law is a probability measure. -/
theorem stickExhaustionCutLaw_isProbability (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    IsProbabilityMeasure (stickExhaustionCutLaw T ℓ) :=
  by
    unfold stickExhaustionCutLaw
    exact (Classical.choose_spec (exists_canonical_stickExhaustionCutLaw T ℓ)).1

/-- Uniqueness in law for the global PRM: every representation with the
same stick-exhaustion intensity has the canonical law. -/
theorem map_isPoissonRandomMeasure_stickExhaustion
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} {ℓ : ℕ → ℝ}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    (hξ : IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T ℓ)) :
    P.map ξ = stickExhaustionCutLaw T ℓ := by
  have hs : (CodedTreeCuts.somePRMMeasure T ℓ).map (CodedTreeCuts.somePRMValue T ℓ) =
      stickExhaustionCutLaw T ℓ := by
    unfold stickExhaustionCutLaw
    exact (Classical.choose_spec (exists_canonical_stickExhaustionCutLaw.{0} T ℓ)).2
      (CodedTreeCuts.some_stickExhaustionPRM T ℓ)
  rw [← hs]
  apply CodedTreeCuts.prm_map_eq hξ (CodedTreeCuts.some_stickExhaustionPRM T ℓ)
  intro n
  rw [stickExhaustionIntensity_prefix]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top
    (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)

/-- The canonical global cut law depends measurably on the infinite sequence of
real stick lengths, at each fixed nonnegative time horizon. -/
theorem measurable_stickExhaustionCutLaw (T : ℝ≥0) :
    Measurable (stickExhaustionCutLaw T) := by
  let _ (ℓ : ℕ → ℝ) : IsProbabilityMeasure (stickExhaustionCutLaw T ℓ) :=
    stickExhaustionCutLaw_isProbability T ℓ
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    CodedTreeCuts.generateFrom_evalCellFamily CodedTreeCuts.isPiSystem_evalCellFamily
  rintro _ ⟨k, A, r, hA, rfl⟩
  have hu (ℓ : ℕ → ℝ) : (CodedTreeCuts.somePRMMeasure T ℓ).map (CodedTreeCuts.somePRMValue T ℓ) =
      stickExhaustionCutLaw T ℓ :=
    map_isPoissonRandomMeasure_stickExhaustion (CodedTreeCuts.some_stickExhaustionPRM T ℓ)
  have hFm : ∀ n : ℕ, Measurable (fun (ℓ : ℕ → ℝ) => stickExhaustionCutLaw T ℓ
      (CodedTreeCuts.evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)) := by
    intro n
    have hm := CodedTreeCuts.measurable_map_evalCell_finite_some T _
      (fun i => (hA i).inter (measurableSet_stickExhaustionPrefix n)) (by
        intro ℓ i
        apply (measure_mono inter_subset_right).trans_lt
        rw [stickExhaustionIntensity_prefix]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)) r
    have heq : (fun ℓ => (CodedTreeCuts.somePRMMeasure T ℓ).map (CodedTreeCuts.somePRMValue T ℓ)
        (CodedTreeCuts.evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)) =
        (fun ℓ => stickExhaustionCutLaw T ℓ
          (CodedTreeCuts.evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)) := by
      funext ℓ
      exact congrArg (fun ν => ν (CodedTreeCuts.evalCell
        (fun i => A i ∩ stickExhaustionPrefix n) r)) (hu ℓ)
    exact heq ▸ hm
  have hlim : ∀ (ℓ : ℕ → ℝ), Tendsto (fun n : ℕ => stickExhaustionCutLaw T ℓ
      (CodedTreeCuts.evalCell (fun i => A i ∩ stickExhaustionPrefix n) r)) atTop
      (𝓝 (stickExhaustionCutLaw T ℓ (CodedTreeCuts.evalCell A r))) := by
    intro ℓ
    have h := CodedTreeCuts.law_evalCell_eq_limit (CodedTreeCuts.some_stickExhaustionPRM T ℓ) A hA r
    simp only [hu ℓ] at h
    exact h
  exact measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr hlim)

/-- The joint natural counts of the canonical global cut law on a finite
pairwise-disjoint measurable finite-intensity family have product-Poisson law.
The empty family is included. -/
theorem stickExhaustionCutLaw_map_natCount (T : ℝ≥0) (ℓ : ℕ → ℝ)
    {k : ℕ} (A : Fin k → Set (ℝ≥0 × (ℕ × ℝ)))
    (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, stickExhaustionIntensity T ℓ (A i) < ⊤)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (stickExhaustionCutLaw T ℓ).map (fun ξ i => natCount ξ (A i)) =
      Measure.pi (fun i =>
        poissonMeasure (stickExhaustionIntensity T ℓ (A i)).toNNReal) := by
  rw [← map_isPoissonRandomMeasure_stickExhaustion
    (CodedTreeCuts.some_stickExhaustionPRM T ℓ)]
  rw [Measure.map_map (by
    exact measurable_pi_iff.mpr (fun i => BGW.Probability.measurable_natCount
      measurable_id (hA i))) (CodedTreeCuts.some_stickExhaustionPRM T ℓ).measurable]
  change (CodedTreeCuts.somePRMMeasure T ℓ).map
    (fun ω i => natCount (CodedTreeCuts.somePRMValue T ℓ ω) (A i)) = _
  unfold BGW.Probability.natCount
  rw [(CodedTreeCuts.some_stickExhaustionPRM T ℓ).indep k A hA hfin hdisj |>.map_fun_eq_pi_map]
  · congr 1
    funext i
    exact (CodedTreeCuts.some_stickExhaustionPRM T ℓ).poisson (A i) (hA i) (hfin i)
  · intro i
    exact (BGW.Probability.measurable_natCount
      (CodedTreeCuts.some_stickExhaustionPRM T ℓ).measurable (hA i)).aemeasurable

/-- Mix global cut laws over a law of infinite real stick lengths. A
non-probability or infinite length measure scales the total mass without normalization. -/
noncomputable def mixedSkeletonCutLaw (T : ℝ≥0) (ρ : Measure (ℕ → ℝ)) :
    Measure (Measure (ℝ≥0 × (ℕ × ℝ))) :=
  ρ.bind (stickExhaustionCutLaw T)

/-- The total mass of a mixed cut law is exactly the total mass of its length
measure, including infinite mass; there is no normalization. -/
theorem mixedSkeletonCutLaw_univ (T : ℝ≥0) (ρ : Measure (ℕ → ℝ)) :
    mixedSkeletonCutLaw T ρ univ = ρ univ := by
  rw [mixedSkeletonCutLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_stickExhaustionCutLaw T).aemeasurable]
  simp only [stickExhaustionCutLaw_isProbability, measure_univ, lintegral_one]

/-- Mixing canonical cut laws over a probability length law gives a probability
measure. This is a theorem, not a global instance on a Mathlib measure carrier. -/
theorem isProbabilityMeasure_mixedSkeletonCutLaw
    (T : ℝ≥0) (ρ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (mixedSkeletonCutLaw T ρ) := by
  apply MeasureTheory.isProbabilityMeasure_bind (measurable_stickExhaustionCutLaw T).aemeasurable
  exact Filter.Eventually.of_forall (stickExhaustionCutLaw_isProbability T)

/-- Restriction to a finite stick prefix commutes with mixing. The right side
mixes the correspondingly restricted canonical cut laws. -/
theorem mixedSkeletonCutLaw_prefix (T : ℝ≥0) (ρ : Measure (ℕ → ℝ)) (n : ℕ) :
    (mixedSkeletonCutLaw T ρ).map (fun ξ => ξ.restrict (stickExhaustionPrefix n)) =
      ρ.bind (fun ℓ => (stickExhaustionCutLaw T ℓ).map
        (fun ξ => ξ.restrict (stickExhaustionPrefix n))) := by
  apply Measure.map_bind
  · exact (measurable_stickExhaustionCutLaw T).aemeasurable
  · exact (CodedTreeCuts.measurable_restrict_prefix n).aemeasurable

/-- Joint counts on a finite pairwise-disjoint measurable family of sets having
finite intensity under every length sequence have the mixed product-Poisson law. -/
theorem mixedSkeletonCutLaw_counts (T : ℝ≥0) (ρ : Measure (ℕ → ℝ))
    {k : ℕ} (A : Fin k → Set (ℝ≥0 × (ℕ × ℝ)))
    (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i ℓ, stickExhaustionIntensity T ℓ (A i) < ⊤)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    (mixedSkeletonCutLaw T ρ).map (fun ξ i => natCount ξ (A i)) =
      ρ.bind (fun ℓ => Measure.pi (fun i =>
        poissonMeasure (stickExhaustionIntensity T ℓ (A i)).toNNReal)) := by
  rw [mixedSkeletonCutLaw, Measure.map_bind (m := ρ) (f := stickExhaustionCutLaw T)
    (g := fun ξ i => natCount ξ (A i)) (measurable_stickExhaustionCutLaw T).aemeasurable
    ((measurable_pi_iff.mpr (fun i => BGW.Probability.measurable_natCount
      measurable_id (hA i))).aemeasurable)]
  congr 1
  funext ℓ
  exact stickExhaustionCutLaw_map_natCount T ℓ A hA (fun i => hfin i ℓ) hdisj

/-- For a family inside a finite prefix, finite intensity under every length
sequence follows from the finite-prefix mass formula. Its joint counts therefore
have the mixed product-Poisson law without a separate finiteness premise. -/
theorem mixedSkeletonCutLaw_prefix_counts (T : ℝ≥0) (ρ : Measure (ℕ → ℝ))
    {k n : ℕ} (A : Fin k → Set (ℝ≥0 × (ℕ × ℝ)))
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hprefix : ∀ i, A i ⊆ stickExhaustionPrefix n) :
    (mixedSkeletonCutLaw T ρ).map (fun ξ i => natCount ξ (A i)) =
      ρ.bind (fun ℓ => Measure.pi (fun i =>
        poissonMeasure (stickExhaustionIntensity T ℓ (A i)).toNNReal)) := by
  apply mixedSkeletonCutLaw_counts T ρ A hA _ hdisj
  intro i ℓ
  calc
    stickExhaustionIntensity T ℓ (A i) ≤
        stickExhaustionIntensity T ℓ (stickExhaustionPrefix n) := measure_mono (hprefix i)
    _ = (T : ℝ≥0∞) * ∑ j : Fin n, ENNReal.ofReal (ℓ j) :=
      stickExhaustionIntensity_prefix T ℓ n
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)

