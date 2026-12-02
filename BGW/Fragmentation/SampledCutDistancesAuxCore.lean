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

import BGW.Fragmentation.FiniteCutsAux

/-!
Core definitions and deterministic calculations for sampled cut-tree distances.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation

/-- Cumulative cut locations through time `s`, decoded from nonzero measurable singleton
masses. On a Borel metric carrier this reads the locations of counting marks. A diffuse
measure contributes no singleton atoms. Use the measure itself for observations of the rain.
[KortchemskiThevenin2023]:363--367, BM13:521--531. -/
def rainCuts {X : Type*} [MeasurableSpace X]
    (ξ : Measure (ℝ≥0 × X)) (s : ℝ) : Set X :=
  {x | MeasurableSet ({x} : Set X) ∧ ∃ t : ℝ≥0, (t : ℝ) ≤ s ∧ ξ {(t, x)} ≠ 0}

/-- Accumulation of marks from the same clock, including across horizons.
[KortchemskiThevenin2023]:363--367. -/
theorem monotone_rainCuts {X : Type*} [MeasurableSpace X]
    (ξ : Measure (ℝ≥0 × X)) : Monotone (rainCuts ξ) := by
  intro s t hst x hx
  obtain ⟨hxm, u, hus, hu⟩ := hx
  exact ⟨hxm, u, hus.trans hst, hu⟩

/-- A finite configuration on a carrier with measurable singletons gives exactly the
listed cut locations through time `s`. Repeated marks give the same cut location.
[KortchemskiThevenin2023]:363--367, BM13:521--531. -/
theorem rainCuts_sum_dirac {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (marks : List (ℝ≥0 × X)) (s : ℝ) :
    rainCuts (marks.map Measure.dirac).sum s =
      {x | ∃ t : ℝ≥0, (t, x) ∈ marks ∧ (t : ℝ) ≤ s} := by
  have hne : ∀ (marks : List (ℝ≥0 × X)) (p : ℝ≥0 × X),
      (marks.map Measure.dirac).sum {p} ≠ 0 ↔ p ∈ marks := by
    intro marks
    induction marks with
    | nil => simp
    | cons a marks ih =>
        intro p
        simp only [List.map_cons, List.sum_cons, Measure.add_apply, ne_eq, add_eq_zero,
          not_and_or, List.mem_cons, ih]
        rw [Measure.dirac_apply' _ (measurableSet_singleton p)]
        by_cases hp : p = a
        · subst p
          simp
        · have hpa : p ∉ ({a} : Set (ℝ≥0 × X)) := by simpa using hp
          simp [hp, Ne.symm hp]
  ext x
  simp only [rainCuts, Set.mem_ofPred_eq, hne]
  constructor
  · rintro ⟨_, t, hts, ht⟩
    exact ⟨t, ht, hts⟩
  · rintro ⟨t, ht, hts⟩
    exact ⟨measurableSet_singleton x, t, hts, ht⟩
section Components

variable {X : Type*} [TopologicalSpace X]

/-- Component of `x` among the points surviving through time `s`.
[KortchemskiThevenin2023]:363--367. -/
def fullComponent (P : ℝ → Set X) (s : ℝ) (x : X) : Set X :=
  connectedComponentIn (P s)ᶜ x

/-- A deleted target has empty component. [KortchemskiThevenin2023]:367, BM13:529--531. -/
theorem fullComponent_eq_empty_of_mem {P : ℝ → Set X} {s : ℝ} {x : X}
    (hx : x ∈ P s) : fullComponent P s x = ∅ := by
  exact connectedComponentIn_eq_empty (by simpa using hx)
/-- Real mass of the full component, with finite spatial mass built into the input.
For a nonmeasurable component, `Measure.real` gives its finite outer-measure value.
[KortchemskiThevenin2023]:367, BM13:529--531. -/
def fullComponentMass [MeasurableSpace X] (μ : FiniteMeasure X)
    (P : ℝ → Set X) (s : ℝ) (x : X) : ℝ :=
  (μ : Measure X).real (fullComponent P s x)

/-- Full-component mass decreases as the surviving components shrink.
[KortchemskiThevenin2023]:363--367. -/
theorem fullComponentMass_anti [MeasurableSpace X] (μ : FiniteMeasure X)
    {P : ℝ → Set X} (hP : MonotoneOn P (Set.Ici 0)) (x : X) :
    AntitoneOn (fun s => fullComponentMass μ P s x) (Set.Ici 0) := by
  intro s hs t ht hst
  exact measureReal_mono
    (connectedComponentIn_mono x (Set.compl_subset_compl.mpr (hP hs ht hst)))

/-- Nonnegative times when the two components differ, with the same empty component for two
deleted targets. [KortchemskiThevenin2023]:367,371. -/
def separationTimes (P : ℝ → Set X) (x y : X) : Set ℝ :=
  {s | 0 ≤ s ∧ fullComponent P s x ≠ fullComponent P s y}

/-- Infimum of nonnegative separation times in extended nonnegative time. The value `⊤`
means that separation never occurs. [KortchemskiThevenin2023]:371, BM13:585--595. -/
def firstSeparation (P : ℝ → Set X) (x y : X) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' separationTimes P x y)

/-- A pair whose components differ at some nonnegative time. [KortchemskiThevenin2023]:371. -/
def SeparatedEventually (P : ℝ → Set X) (x y : X) : Prop :=
  (separationTimes P x y).Nonempty

/-- The separation infimum is finite exactly when the separation set is nonempty.
[KortchemskiThevenin2023]:371. -/
theorem firstSeparation_ne_top_iff (P : ℝ → Set X) (x y : X) :
    firstSeparation P x y ≠ ⊤ ↔ SeparatedEventually P x y := by
  constructor
  · intro h
    by_contra hn
    have he : separationTimes P x y = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [firstSeparation, he] at h
  · rintro ⟨s, hs⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le ⟨s, hs, rfl⟩)
/-- On eventual separation the finite time agrees with the real infimum in
[KortchemskiThevenin2023]:371. -/
theorem firstSeparation_toReal {P : ℝ → Set X} {x y : X}
    (hsep : SeparatedEventually P x y) :
    (firstSeparation P x y).toReal = sInf (separationTimes P x y) := by
  have htop : firstSeparation P x y ≠ ⊤ := (firstSeparation_ne_top_iff _ _ _).2 hsep
  have hnonneg : 0 ≤ sInf (separationTimes P x y) :=
    le_csInf hsep (fun _ hs => hs.1)
  rw [← ENNReal.toReal_ofReal hnonneg]
  apply (ENNReal.toReal_eq_toReal_iff' htop ENNReal.ofReal_ne_top).2
  rw [firstSeparation]
  let _ : Nonempty (separationTimes P x y) := hsep.to_subtype
  calc
    sInf (ENNReal.ofReal '' separationTimes P x y) =
        sInf (Set.range fun s : separationTimes P x y => ENNReal.ofReal (s : ℝ)) :=
      congrArg sInf (Set.image_eq_range _ _)
    _ = ⨅ s : separationTimes P x y, ENNReal.ofReal (s : ℝ) := sInf_range
    _ = ENNReal.ofReal (⨅ s : separationTimes P x y, (s : ℝ)) :=
      (ENNReal.ofReal_iInf _).symm
    _ = ENNReal.ofReal (sInf (Set.range fun s : separationTimes P x y => (s : ℝ))) := by
      rw [sInf_range]
    _ = ENNReal.ofReal (sInf (separationTimes P x y)) := by rw [Subtype.range_coe]
/-- Swapping the targets preserves first separation. [KortchemskiThevenin2023]:371. -/
theorem firstSeparation_comm (P : ℝ → Set X) (x y : X) :
    firstSeparation P x y = firstSeparation P y x := by
  simp only [firstSeparation, separationTimes]
  congr 2
  ext s
  exact and_congr_right (fun _ => ne_comm)

/-- Before separation the targets have equal components. The time comparison takes place in
a nonnegative type. [KortchemskiThevenin2023]:371. -/
theorem fullComponent_eq_of_lt_firstSeparation {P : ℝ → Set X} {x y : X} {s : ℝ}
    (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < firstSeparation P x y) :
    fullComponent P s x = fullComponent P s y := by
  by_contra hne
  have hle : firstSeparation P x y ≤ ENNReal.ofReal s :=
    sInf_le ⟨s, ⟨hs, hne⟩, rfl⟩
  exact (not_lt_of_ge hle) hlt

/-- Before separation the targets have equal full-component masses.
[KortchemskiThevenin2023]:367,371. -/
theorem fullComponentMass_eq_of_lt_firstSeparation [MeasurableSpace X] (μ : FiniteMeasure X)
    {P : ℝ → Set X} {x y : X} {s : ℝ}
    (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < firstSeparation P x y) :
    fullComponentMass μ P s x = fullComponentMass μ P s y := by
  rw [fullComponentMass, fullComponentMass,
    fullComponent_eq_of_lt_firstSeparation hs hlt]

end Components

section Distances

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Time integral for the cut-root arc. Its finite-distance interpretation uses integrability
on the nonnegative half-line. [KortchemskiThevenin2023]:372, BM13:550--565. -/
def rootCutDistance (μ : FiniteMeasure X) (P : ℝ → Set X) (x : X) : ℝ :=
  ∫ s in Set.Ici 0, fullComponentMass μ P s x

/-- Two-mass tail integral. At an infinite separation time the domain is empty, including for
coincident targets. Finite tails use time-integrable masses. [KortchemskiThevenin2023]:372,
BM13:585--595. -/
def pairCutDistance (μ : FiniteMeasure X) (P : ℝ → Set X) (x y : X) : ℝ :=
  ∫ s in {s : ℝ | 0 ≤ s ∧ firstSeparation P x y ≤ ENNReal.ofReal s},
    fullComponentMass μ P s x + fullComponentMass μ P s y

/-- Root-marked sampled cut distances. For natural labels, `none` is the cut root and
`some 0` is the original root. [KortchemskiThevenin2023]:371--374, BM13:571--595. -/
def sampledCutDistance {ι : Type*} (μ : FiniteMeasure X) (P : ℝ → Set X)
    (U : ι → X) : Option ι → Option ι → ℝ
  | none, none => 0
  | none, some i => rootCutDistance μ P (U i)
  | some i, none => rootCutDistance μ P (U i)
  | some i, some j => pairCutDistance μ P (U i) (U j)

/-- The finite root-distance formula, including the original root at label zero.
[KortchemskiThevenin2023]:372,
BM13:550--565,585--588. The domain witness `_hfin` excludes the nonintegrable
Bochner value zero. -/
@[nolint unusedArguments]
theorem sampledCutDistance_root_label_eq_integral {ι : Type*}
    (μ : FiniteMeasure X) (P : ℝ → Set X) (U : ι → X) (i : ι)
    (_hfin : IntegrableOn (fun s => fullComponentMass μ P s (U i)) (Set.Ici 0)) :
    sampledCutDistance μ P U none (some i) =
      ∫ s in Set.Ici 0, fullComponentMass μ P s (U i) := by
  rfl

/-- Root arc integrability is a sufficient condition for integrability of the pair tail,
including the empty tail at `⊤`. [KortchemskiThevenin2023]:372, BM13:550--565,585--595. -/
theorem integrableOn_pairCutDistance (μ : FiniteMeasure X) (P : ℝ → Set X) (x y : X)
    (hx : IntegrableOn (fun s => fullComponentMass μ P s x) (Set.Ici 0))
    (hy : IntegrableOn (fun s => fullComponentMass μ P s y) (Set.Ici 0)) :
    IntegrableOn (fun s => fullComponentMass μ P s x + fullComponentMass μ P s y)
      {s : ℝ | 0 ≤ s ∧ firstSeparation P x y ≤ ENNReal.ofReal s} := by
  exact (hx.add hy).mono_set (fun _ hs => hs.1)

/-- Finite separation and integrable target masses give the source's real-tail formula.
The domain witnesses `_hi` and `_hj` ensure that the tail integral is integrable, excluding
the nonintegrable Bochner value zero. [KortchemskiThevenin2023]:371--372, BM13:585--595. -/
@[nolint unusedArguments]
theorem sampledCutDistance_label_label_eq_integral {ι : Type*}
    (μ : FiniteMeasure X) (P : ℝ → Set X) (U : ι → X) {i j : ι}
    (hsep : SeparatedEventually P (U i) (U j))
    (_hi : IntegrableOn (fun s => fullComponentMass μ P s (U i)) (Set.Ici 0))
    (_hj : IntegrableOn (fun s => fullComponentMass μ P s (U j)) (Set.Ici 0)) :
    sampledCutDistance μ P U (some i) (some j) =
      ∫ s in Set.Ici (sInf (separationTimes P (U i) (U j))),
        fullComponentMass μ P s (U i) + fullComponentMass μ P s (U j) := by
  change (∫ s in {s : ℝ | 0 ≤ s ∧ firstSeparation P (U i) (U j) ≤ ENNReal.ofReal s},
      fullComponentMass μ P s (U i) + fullComponentMass μ P s (U j)) = _
  have htop : firstSeparation P (U i) (U j) ≠ ⊤ :=
    (firstSeparation_ne_top_iff _ _ _).2 hsep
  have hnonneg : 0 ≤ sInf (separationTimes P (U i) (U j)) :=
    Real.sInf_nonneg (fun _ hs => hs.1)
  have hset : {s : ℝ | 0 ≤ s ∧ firstSeparation P (U i) (U j) ≤ ENNReal.ofReal s} =
      Set.Ici (sInf (separationTimes P (U i) (U j))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨hs, h⟩
      rw [ENNReal.le_ofReal_iff_toReal_le htop hs, firstSeparation_toReal hsep] at h
      exact h
    · intro h
      have hs : 0 ≤ s := hnonneg.trans h
      refine ⟨hs, (ENNReal.le_ofReal_iff_toReal_le htop hs).2 ?_⟩
      rwa [firstSeparation_toReal hsep]
  rw [hset]
/-- The nonseparating pair tail is empty. This also covers repeated targets.
[KortchemskiThevenin2023]:371--372. -/
theorem pairCutDistance_eq_zero_of_not_separated (μ : FiniteMeasure X)
    {P : ℝ → Set X} {x y : X} (h : ¬ SeparatedEventually P x y) :
    pairCutDistance μ P x y = 0 := by
  have htop : firstSeparation P x y = ⊤ := by
    by_contra hne
    exact h ((firstSeparation_ne_top_iff P x y).1 hne)
  have hempty : {s : ℝ | 0 ≤ s ∧ firstSeparation P x y ≤ ENNReal.ofReal s} = ∅ := by
    ext s
    simp [htop]
  simp [pairCutDistance, hempty]

/-- The cut root and each sampled label have zero self-distance. [KortchemskiThevenin2023]:371--374,
BM13:571--595. -/
@[simp] theorem sampledCutDistance_self {ι : Type*} (μ : FiniteMeasure X)
    (P : ℝ → Set X) (U : ι → X) (a : Option ι) :
    sampledCutDistance μ P U a a = 0 := by
  cases a with
  | none => rfl
  | some i =>
      exact pairCutDistance_eq_zero_of_not_separated μ (fun ⟨s, hs⟩ => hs.2 rfl)

/-- Symmetry of the root-marked array. [KortchemskiThevenin2023]:372, BM13:585--588. -/
theorem sampledCutDistance_comm {ι : Type*} (μ : FiniteMeasure X)
    (P : ℝ → Set X) (U : ι → X) (a b : Option ι) :
    sampledCutDistance μ P U a b = sampledCutDistance μ P U b a := by
  cases a <;> cases b <;>
    simp [sampledCutDistance, pairCutDistance, firstSeparation_comm, add_comm]
/-- Reindexing labels preserves the corresponding distances in the same array.
[KortchemskiThevenin2023]:371--374. -/
theorem sampledCutDistance_reindex {ι κ : Type*} (μ : FiniteMeasure X)
    (P : ℝ → Set X) (U : ι → X) (f : κ → ι) (a b : Option κ) :
    sampledCutDistance μ P (U ∘ f) a b = sampledCutDistance μ P U (a.map f) (b.map f) := by
  cases a <;> cases b <;> rfl

/-- Enlarging a sampled prefix preserves every entry for the old labels, including the cut
root. This is `sampledCutDistance_reindex` with `Fin.val`. [KortchemskiThevenin2023]:371--374. -/
theorem sampledCutDistance_prefix (μ : FiniteMeasure X) (P : ℝ → Set X)
    (U : ℕ → X) (n : ℕ) (a b : Option (Fin n)) :
    sampledCutDistance μ P (fun i : Fin n => U i) a b =
      sampledCutDistance μ P U (a.map Fin.val) (b.map Fin.val) := by
  exact sampledCutDistance_reindex μ P U Fin.val a b

/-- A metric realization gives the finite distance matrix, with the cut root first
and every original label shifted by one. [KortchemskiThevenin2023]:371--374. -/
theorem sampledCutDistance_eq_distanceMatrix {Y : Type*} [PseudoMetricSpace Y] {n : ℕ}
    (μ : FiniteMeasure X) (P : ℝ → Set X) (U : Fin n → X) (v : Option (Fin n) → Y)
    (hv : ∀ a b, sampledCutDistance μ P U a b = dist (v a) (v b)) :
    (fun a b : Fin (n + 1) =>
      sampledCutDistance μ P U (Fin.cases none some a) (Fin.cases none some b)) =
        BGW.MetricMeasure.distanceMatrix (n + 1) (Fin.cases (v none) (v ∘ some)) := by
  funext a b
  induction a using Fin.cases <;> induction b using Fin.cases <;>
    simp [BGW.MetricMeasure.distanceMatrix, hv]
/-- A single component mass is integrable if it is measurable on a bounded horizon and
vanishes thereafter. Total spatial mass provides the bound. [KortchemskiThevenin2023]:372. -/
theorem integrableOn_boundedHorizon (μ : FiniteMeasure X) (P : ℝ → Set X) (x : X)
    (T : ℝ≥0) (hmeas : AEStronglyMeasurable (fun s => fullComponentMass μ P s x)
      (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hzero : ∀ s : ℝ, (T : ℝ) < s → fullComponentMass μ P s x = 0) :
    IntegrableOn (fun s => fullComponentMass μ P s x) (Set.Ici 0) := by
  let f : ℝ → ℝ := fun s => fullComponentMass μ P s x
  have hbound : ∀ s, ‖f s‖ ≤ (μ : Measure X).real Set.univ := by
    intro s
    change ‖fullComponentMass μ P s x‖ ≤ (μ : Measure X).real Set.univ
    rw [Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ fullComponentMass μ P s x from measureReal_nonneg)]
    exact measureReal_mono (Set.subset_univ _)
  have hIcc : IntegrableOn f (Set.Icc 0 (T : ℝ)) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top hmeas
    exact Filter.Eventually.of_forall hbound
  have hi : Integrable (μ := volume) ((Set.Icc 0 (T : ℝ)).indicator f) :=
    (integrable_indicator_iff measurableSet_Icc).2 hIcc
  apply hi.integrableOn.congr_fun_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  by_cases hsT : s ≤ (T : ℝ)
  · rw [Set.indicator_of_mem (show s ∈ Set.Icc 0 (T : ℝ) from ⟨hs, hsT⟩)]
  · have hTs : (T : ℝ) < s := lt_of_not_ge hsT
    have hnot : s ∉ Set.Icc 0 (T : ℝ) := fun h => hsT h.2
    simp [Set.indicator_of_notMem hnot, hzero s hTs, f]
end Distances

section Measurability

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

omit [MeasurableSpace X] in
/-- A point belongs to the full component exactly when its closed segment from the target
contains no cut. This includes the removal of either endpoint. [KortchemskiThevenin2023]:367,371,
BM13:590--595. -/
theorem mem_fullComponent_iff_disjoint_segment [MetricSpace X]
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ x y : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment x y γ)
    (P : ℝ → Set X) (s : ℝ) (x y : X) :
    y ∈ fullComponent P s x ↔ Disjoint (BGW.ContinuumTrees.RealTree.segment x y) (P s) := by
  rw [Set.disjoint_left]
  change y ∈ connectedComponentIn (P s)ᶜ x ↔ _
  constructor
  · intro hy z hz hzP
    apply FiniteCuts.not_mem_connectedComponentIn_diff (S := Set.univ) h4 hz hzP
    simpa [Set.sdiff_eq] using hy
  · intro h
    have hj := FiniteCuts.joinedIn_of_forall_not_mem_segment h4 hseg (Set.subset_univ _)
      (fun z hzP hz => h hz hzP)
    have hc := FiniteCuts.mem_connectedComponentIn_of_joinedIn hj
    simpa [Set.sdiff_eq] using hc

omit [MeasurableSpace X] in
/-- On the sampled span, the fixed-time full component agrees with
`sampleCutComponent` when the whole-tree and finite-family cut sets agree there. -/
theorem fullComponent_inter_span_eq_sampleCutComponent [MetricSpace X] {n : ℕ}
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ x y : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment x y γ)
    (P : ℝ → Set X) (s : ℝ) (x : Fin (n + 1) → X)
    (C : FiniteCuts.CutFamily (BGW.MetricMeasure.distanceMatrix (n + 1) x))
    (i : FiniteCuts.Survivor C)
    (hP : P s ∩ BGW.ContinuumTrees.RealTree.span x = FiniteCuts.cutSet h4 hseg x C) :
    fullComponent P s (x i.1) ∩ BGW.ContinuumTrees.RealTree.span x =
      sampleCutComponent h4 hseg x C i := by
  let S := BGW.ContinuumTrees.RealTree.span x
  have hspan : FiniteCuts.cutSpan h4 hseg x C = S \ P s := by
    rw [FiniteCuts.cutSpan, ← hP]
    ext z
    simp [S]
  ext y
  change y ∈ fullComponent P s (x i.1) ∩ S ↔ y ∈ sampleCutComponent h4 hseg x C i
  rw [sampleCutComponent, hspan]
  constructor
  · rintro ⟨hy, hyS⟩
    rw [mem_fullComponent_iff_disjoint_segment h4 hseg, Set.disjoint_left] at hy
    apply FiniteCuts.mem_connectedComponentIn_of_joinedIn
    apply FiniteCuts.joinedIn_of_forall_not_mem_segment h4 hseg
    · exact BGW.ContinuumTrees.RealTree.segment_subset_span h4 hseg x
        (BGW.ContinuumTrees.RealTree.sample_mem_span x i.1) hyS
    · exact fun z hzP hz => hy hz hzP
  · intro hy
    have hyS : y ∈ S := (connectedComponentIn_subset (S \ P s) _ hy).1
    exact ⟨connectedComponentIn_mono _ (fun z hz => hz.2) hy, hyS⟩

end Measurability

end BGW.Fragmentation
