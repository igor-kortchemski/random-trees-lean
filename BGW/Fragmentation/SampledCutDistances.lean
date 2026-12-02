/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton
public import BGW.Fragmentation.CodedTreeCuts
public import BGW.Fragmentation.CutComponents
public import BGW.MetricMeasure.SampledDistanceLaw
public import BGW.Probability.PoissonRandomMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.ProductMeasure
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import BGW.Fragmentation.SampledCutDistancesAuxFourPoint
public import BGW.Fragmentation.SampledCutDistancesAuxRain
public import BGW.Fragmentation.SampledCutDistancesAuxSeparation

import BGW.Fragmentation.FiniteCutsAux

/-!
# Sampled cut-tree distances

## Conventions

[KortchemskiThevenin2023] `coupling_additive_coalescents-revised.tex:341,352--357` fixes the
skeleton, the `2e`
metric, the pushforward mass and unit length intensity. Lines 363--367 specify a
“Poissonian rain of intensity” `dλ ⊗ dt`, cumulative deletion for `s ∈ [0,t]` and
`T_t(x) = ∅` at a deleted point. Lines 371--374 set `U_0 = ∅` for the original root
and specify the positive mass samples, first separation and the two distance integrals.

BM13 `aap877.tex:513--546` takes the “atoms of a Poisson random measure with intensity”
`dt ⊗ dλ`, “removing the points” marked at `t_i ≤ t` (521--527).
It sets “`μ_x(t)=0`” at deleted targets (529--531). Lines 550--565 give `h_x = ∫ μ_x(t) dt`
and “`0 < h_x < ∞` a.s. for `μ`-almost every `x`.” Lines 571--595 adjoin an extra root,
assign “`δ(0,0)=0`”, and integrate both masses from first separation for “`x ≠ y`”.
BM13's extra root is [KortchemskiThevenin2023]'s `ρ`. In `Option ℕ`, `none` denotes `ρ` and `some 0`
denotes
the original root.

The mark observable is a random counting measure on `ℝ≥0 × X`. Distances integrate in real
time on the original clock. The mark at time zero is included, as in [KortchemskiThevenin2023]. For
the source
Poisson intensity the zero-time slice is null. First
separation uses the source set of unequal components. Its infimum is extended nonnegative,
so an empty separation set gives an empty integral tail. This covers coincident targets.
Unequal components can both become empty at a later time.

The real-valued integrals use finite mass measures. Mathlib gives the value zero to a
nonintegrable Bochner integral. The source-facing formula and four-point theorems have
explicit time-integrability premises. The fixed-carrier core derives joint measurability for
counting configurations on a common countable cover. At a fixed horizon, the coded Poisson
law supplies the mark counts once a measurable location map is given. The closed-segment
test here concerns full components. A comparison with `sampleCutComponent` uses agreement
between the whole-tree cuts restricted to the sampled span and the finite family's cut set.
The fixed-carrier results separate measurability from the Brownian inputs needed for finiteness.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation
section Measurability

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

variable [TopologicalSpace X]

/-- Integrating the jointly measurable component-membership indicator against the finite
mass kernel makes the full-component mass jointly measurable. [KortchemskiThevenin2023]:367--371. -/
theorem measurable_fullComponentMass (μ : Ω → FiniteMeasure X) (P : Ω → ℝ → Set X)
    (hμ : Measurable fun ω => (μ ω : Measure X))
    (hC : MeasurableSet {q : (Ω × ℝ × X) × X |
      q.2 ∈ fullComponent (P q.1.1) q.1.2.1 q.1.2.2}) :
    Measurable fun q : Ω × ℝ × X => fullComponentMass (μ q.1) (P q.1) q.2.1 q.2.2 := by
  let κ : ProbabilityTheory.Kernel (Ω × ℝ × X) X :=
    ⟨fun q => (μ q.1 : Measure X), hμ.comp measurable_fst⟩
  have hfin : ∀ q, IsFiniteMeasure (κ q) := by
    intro q
    change IsFiniteMeasure (μ q.1 : Measure X)
    infer_instance
  have hm := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite
    (κ := κ) hC hfin
  exact hm.ennreal_toReal
/-- Evaluation at one measurable target preserves joint outcome and time measurability,
given a jointly measurable mass map. [KortchemskiThevenin2023]:367--371. -/
theorem measurable_fullComponentMass_sample (μ : Ω → FiniteMeasure X) (P : Ω → ℝ → Set X)
    (V : Ω → X) (hV : Measurable V) (hmass : Measurable fun q : Ω × ℝ × X =>
      fullComponentMass (μ q.1) (P q.1) q.2.1 q.2.2) :
    Measurable fun q : Ω × ℝ => fullComponentMass (μ q.1) (P q.1) q.2 (V q.1) := by
  exact hmass.comp (measurable_fst.prodMk (measurable_snd.prodMk (hV.comp measurable_fst)))
/-- The entire root-marked array is measurable from a measurable finite mass kernel,
coherent cuts with measurable membership, and measurable samples.
[KortchemskiThevenin2023]:367--374. -/
theorem measurable_sampledCutDistance {ι : Type*} (μ : Ω → FiniteMeasure X)
    (P : Ω → ℝ → Set X) (U : ι → Ω → X)
    (hμ : Measurable fun ω => (μ ω : Measure X))
    (hP : ∀ ω, MonotoneOn (P ω) (Set.Ici 0)) (hU : ∀ i, Measurable (U i))
    (hC : MeasurableSet {q : (Ω × ℝ × X) × X |
      q.2 ∈ fullComponent (P q.1.1) q.1.2.1 q.1.2.2}) :
    Measurable fun ω => sampledCutDistance (μ ω) (P ω) (fun i => U i ω) := by
  have hmass := measurable_fullComponentMass μ P hμ hC
  have hm : ∀ (V : Ω → X), Measurable V → Measurable fun q : Ω × ℝ =>
      fullComponentMass (μ q.1) (P q.1) q.2 (V q.1) := by
    intro V hV
    exact measurable_fullComponentMass_sample μ P V hV hmass
  have hroot : ∀ (V : Ω → X), Measurable V →
      Measurable fun ω => rootCutDistance (μ ω) (P ω) (V ω) := by
    intro V hV
    have hset : MeasurableSet {q : Ω × ℝ | q.2 ∈ Set.Ici 0} :=
      measurableSet_Ici.preimage measurable_snd
    have hf := (hm V hV).indicator hset
    have hi := hf.stronglyMeasurable.integral_prod_right' (ν := volume)
    change Measurable fun ω => ∫ s in Set.Ici 0,
      fullComponentMass (μ ω) (P ω) s (V ω)
    have heq : (fun ω => ∫ s in Set.Ici 0, fullComponentMass (μ ω) (P ω) s (V ω)) =
        fun ω => ∫ s, {q : Ω × ℝ | q.2 ∈ Set.Ici 0}.indicator
          (fun q => fullComponentMass (μ q.1) (P q.1) q.2 (V q.1)) (ω, s) := by
      funext ω
      rw [← MeasureTheory.integral_indicator measurableSet_Ici]
      rfl
    rw [heq]
    exact hi.measurable
  have hpair : ∀ (V W : Ω → X), Measurable V → Measurable W →
      Measurable fun ω => pairCutDistance (μ ω) (P ω) (V ω) (W ω) := by
    intro V W hV hW
    have hτ := measurable_firstSeparation P V W hP hV hW hC
    have hset : MeasurableSet {q : Ω × ℝ | 0 ≤ q.2 ∧
        firstSeparation (P q.1) (V q.1) (W q.1) ≤ ENNReal.ofReal q.2} :=
      (measurableSet_Ici.preimage measurable_snd).inter
        (measurableSet_le (hτ.comp measurable_fst)
          (ENNReal.measurable_ofReal.comp measurable_snd))
    have hf := ((hm V hV).add (hm W hW)).indicator hset
    have hi := hf.stronglyMeasurable.integral_prod_right' (ν := volume)
    change Measurable fun ω => ∫ s in {s : ℝ | 0 ≤ s ∧
      firstSeparation (P ω) (V ω) (W ω) ≤ ENNReal.ofReal s},
      fullComponentMass (μ ω) (P ω) s (V ω) + fullComponentMass (μ ω) (P ω) s (W ω)
    have heq : (fun ω => ∫ s in {s : ℝ | 0 ≤ s ∧
        firstSeparation (P ω) (V ω) (W ω) ≤ ENNReal.ofReal s},
        fullComponentMass (μ ω) (P ω) s (V ω) + fullComponentMass (μ ω) (P ω) s (W ω)) =
        fun ω => ∫ s, {q : Ω × ℝ | 0 ≤ q.2 ∧
          firstSeparation (P q.1) (V q.1) (W q.1) ≤ ENNReal.ofReal q.2}.indicator
          (fun q => fullComponentMass (μ q.1) (P q.1) q.2 (V q.1) +
            fullComponentMass (μ q.1) (P q.1) q.2 (W q.1)) (ω, s) := by
      funext ω
      have hT : MeasurableSet {s : ℝ | 0 ≤ s ∧
          firstSeparation (P ω) (V ω) (W ω) ≤ ENNReal.ofReal s} := measurable_prodMk_left hset
      rw [← MeasureTheory.integral_indicator hT]
      apply integral_congr_ae
      filter_upwards [] with s
      rfl
    rw [heq]
    exact hi.measurable
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  cases a <;> cases b <;> simp only [sampledCutDistance]
  · exact measurable_const
  · exact hroot _ (hU _)
  · exact hroot _ (hU _)
  · exact hpair _ _ (hU _) (hU _)
/-- A finite list of timed cuts gives a step function at a fixed target. The decoder
uses the measurable singleton locations in the list. [KortchemskiThevenin2023]:363--367. -/
theorem measurable_fullComponentMass_finiteMarks
    (μ : FiniteMeasure X) (marks : List (ℝ≥0 × X)) (x : X) :
    Measurable fun s =>
      fullComponentMass μ (rainCuts (marks.map Measure.dirac).sum) s x := by
  classical
  have hne : ∀ (p : ℝ≥0 × X), MeasurableSet ({p} : Set (ℝ≥0 × X)) →
      ((marks.map Measure.dirac).sum {p} ≠ 0 ↔ p ∈ marks) := by
    intro p hp
    induction marks with
    | nil => simp
    | cons a marks ih =>
        simp only [List.map_cons, List.sum_cons, Measure.add_apply, ne_eq, add_eq_zero,
          not_and_or, List.mem_cons] at ih ⊢
        rw [Measure.dirac_apply' _ hp]
        by_cases hpa : p = a
        · subst p
          simp
        · have hnot : p ∉ ({a} : Set (ℝ≥0 × X)) := by simpa using hpa
          simp [hpa, Ne.symm hpa, ih]
  let J := {a // a ∈ marks.toFinset}
  let sig : ℝ → (J → Bool) := fun s a => decide ((a.1.1 : ℝ) ≤ s)
  have hsig : Measurable sig := by
    apply Measurable.of_eval
    intro a
    apply measurable_to_bool
    have heq : (fun s => sig s a) ⁻¹' {true} = Set.Ici (a.1.1 : ℝ) := by
      ext s
      simp [sig]
    rw [heq]
    exact measurableSet_Ici
  have hs : ∀ s r, sig r = sig s →
      rainCuts (marks.map Measure.dirac).sum r = rainCuts (marks.map Measure.dirac).sum s := by
    intro s r hrs
    ext z
    constructor <;> rintro ⟨hzm, t, htt, ht⟩
    · have hpair : MeasurableSet ({(t, z)} : Set (ℝ≥0 × X)) := by
        rw [← Set.singleton_prod_singleton]
        exact (measurableSet_singleton t).prod hzm
      have hm : (t, z) ∈ marks := (hne (t, z) hpair).1 ht
      have htime := congrFun hrs ⟨(t, z), List.mem_toFinset.mpr hm⟩
      refine ⟨hzm, t, ?_, (hne (t, z) hpair).2 hm⟩
      apply of_decide_eq_true
      have hdec : decide ((t : ℝ) ≤ r) = decide ((t : ℝ) ≤ s) := by
        simpa only [sig] using htime
      exact hdec.symm.trans (decide_eq_true htt)
    · have hpair : MeasurableSet ({(t, z)} : Set (ℝ≥0 × X)) := by
        rw [← Set.singleton_prod_singleton]
        exact (measurableSet_singleton t).prod hzm
      have hm : (t, z) ∈ marks := (hne (t, z) hpair).1 ht
      have htime := congrFun hrs ⟨(t, z), List.mem_toFinset.mpr hm⟩
      refine ⟨hzm, t, ?_, (hne (t, z) hpair).2 hm⟩
      apply of_decide_eq_true
      have hdec : decide ((t : ℝ) ≤ r) = decide ((t : ℝ) ≤ s) := by
        simpa only [sig] using htime
      exact hdec.trans (decide_eq_true htt)
  let F : (J → Bool) → ℝ := fun b => fullComponentMass μ
    (rainCuts (marks.map Measure.dirac).sum) (Function.invFun sig b) x
  have hf : Measurable F := measurable_of_finite _
  have heq : (fun s => fullComponentMass μ (rainCuts (marks.map Measure.dirac).sum) s x) =
      F ∘ sig := by
    funext s
    dsimp [F, Function.comp_apply]
    unfold fullComponentMass
    have hcut := hs s (Function.invFun sig (sig s)) (Function.invFun_eq ⟨s, rfl⟩)
    have hcomp := congrArg (fun D : Set X => connectedComponentIn Dᶜ x) hcut
    unfold fullComponent
    exact congrArg (μ : Measure X).real hcomp.symm
  rw [heq]
  exact hf.comp hsig
end Measurability

section Sampling

variable {X Ω : Type*} [MeasurableSpace X]

/-- Root-marked distances obtained from the observed tree's mass, the cumulative cuts of the
observed mark measure and the sampled labels at the same outcome. The counting-mark
interpretation uses measurable singletons on the carrier. At points with nonmeasurable
singletons, `rainCuts` ignores marks. [KortchemskiThevenin2023]:363--374. -/
def rootMarkedSampledCutDistance {T : Type*} [TopologicalSpace X]
    (tree : Ω → T) (μ : T → ProbabilityMeasure X) (U : ℕ → Ω → X)
    (ξ : Ω → Measure (ℝ≥0 × X)) (ω : Ω) : Option ℕ → Option ℕ → ℝ :=
  sampledCutDistance (μ (tree ω)).toFiniteMeasure (rainCuts (ξ ω)) (fun i => U i ω)

variable [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- Given the tree sigma-algebra, the measurable positive samples have the infinite product
of the mass law. The domain witness `_hmT` fixes the conditioning sigma-algebra for clients.
Mathlib's `condExpKernel` itself accepts any sigma-algebra. `mT` is used only for conditioning;
the samples are measurable for the ambient `mΩ`. [KortchemskiThevenin2023]:371. -/
@[nolint unusedArguments]
def ConditionallyIIDMassSamples (Q : Measure Ω) [IsProbabilityMeasure Q]
    (mT : MeasurableSpace Ω) (_hmT : mT ≤ mΩ)
    (μ : Ω → ProbabilityMeasure X) (U : ℕ → Ω → X) : Prop :=
  (∀ i, Measurable[mΩ] (U (i + 1))) ∧
    ∀ᵐ ω ∂Q, @Measure.map Ω (ℕ → X) mΩ inferInstance (fun ω' i => U (i + 1) ω')
      (@condExpKernel Ω mΩ inferInstance Q inferInstance mT ω) =
    Measure.infinitePi (fun _ : ℕ => (μ ω : Measure X))

/-- The positive samples and the mark measure are conditionally independent given the tree.
Giry measurability observes counts on measurable sets, including when mark locations have
diffuse laws. The array measurability theorem needs a separate counting-configuration premise.
`mT` is used only for conditioning; the rain is measurable for the ambient `mΩ`.
[KortchemskiThevenin2023]:363--371, BM13:519--546. -/
def CondIndepSamplesRain (Q : Measure Ω) [IsProbabilityMeasure Q]
    (mT : MeasurableSpace Ω) (hmT : mT ≤ mΩ) (U : ℕ → Ω → X)
    (ξ : Ω → Measure (ℝ≥0 × X)) : Prop :=
  Measurable[mΩ] ξ ∧ CondIndepFun mT hmT (μ := Q) (fun ω i => U (i + 1) ω) ξ

/-- Source sampling conditions on a fixed carrier. The tree observation determines the
sigma-algebra, its mass law and its original root. The distance array uses the cumulative
cuts of this same `ξ`. Its counting-mark interpretation uses measurable singletons on the
carrier, since `rainCuts` ignores points with nonmeasurable singletons.
[KortchemskiThevenin2023]:363--372, BM13:519--546. -/
def IsRootMarkedCutSample {T : Type*} [MeasurableSpace T]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (tree : Ω → T) (htree : Measurable tree)
    (root : T → X) (μ : T → ProbabilityMeasure X) (U : ℕ → Ω → X)
    (ξ : Ω → Measure (ℝ≥0 × X)) : Prop :=
  Measurable root ∧ Measurable (fun t => (μ t : Measure X)) ∧ U 0 = root ∘ tree ∧
    ConditionallyIIDMassSamples Q (MeasurableSpace.comap tree inferInstance)
      (Measurable.comap_le htree) (μ ∘ tree) U ∧
    CondIndepSamplesRain Q (MeasurableSpace.comap tree inferInstance)
      (Measurable.comap_le htree) U ξ

/-- The array of a rooted sample on a fixed real-tree carrier is jointly measurable when
the observed rain is a finite point configuration on each piece of a common countable cover.
The component tests and conditional independence use the same mark measure.
[KortchemskiThevenin2023]:363--374. -/
theorem measurable_rootMarkedSampledCutDistance {T : Type*} [MeasurableSpace T]
    [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ x y : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment x y γ)
    (Q : Measure Ω) [IsProbabilityMeasure Q] (tree : Ω → T) (htree : Measurable tree)
    (root : T → X) (μ : T → ProbabilityMeasure X) (U : ℕ → Ω → X)
    (ξ : Ω → Measure (ℝ≥0 × X))
    (hsample : IsRootMarkedCutSample Q tree htree root μ U ξ)
    (A : ℕ → Set (ℝ≥0 × X)) (hA : ∀ n, MeasurableSet (A n))
    (hcover : (⋃ n, A n) = Set.univ)
    (hcount : ∀ ω n, ∃ marks : List (ℝ≥0 × X),
      (ξ ω).restrict (A n) = (marks.map Measure.dirac).sum) :
    Measurable (rootMarkedSampledCutDistance tree μ U ξ) := by
  rcases hsample with ⟨hroot, hμ, hU0, hIID, hξ, _hIndep⟩
  apply measurable_sampledCutDistance
  · exact hμ.comp htree
  · intro ω
    exact fun _ hs _ ht hst => monotone_rainCuts (ξ ω) hst
  · intro i
    cases i with
    | zero =>
        rw [hU0]
        exact hroot.comp htree
    | succ i => exact hIID.1 i
  · exact measurableSet_fullComponent_rainCuts h4 hseg ξ
      hξ A hA hcover hcount
end Sampling

end BGW.Fragmentation
