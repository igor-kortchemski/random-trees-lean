/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLaw
public import BGW.ContinuumTrees.RootedSampledReconstruction
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.ContinuumTrees.StandardBrownianExcursion

/-!
# The Brownian cut tree

The additional cut root `ρ` is `none`, the original CRT root `U₀` is `some 0`, and empirical
prefix index `n` weights only labels `1,…,n+1`. `VervaatBridge.treeLaw` is the law of the rooted
measured tree coded by twice the Vervaat transform of the constructed anchored bridge. It is the
standard Brownian CRT law `StandardBrownianExcursion.treeLaw`, coded by twice the radial
excursion, by `StandardBrownianExcursion.treeLaw_eq_vervaatBridge`; the cut tree therefore has
the standard law (`brownianCutTree_hasLaw_standard`), and the excursion marginal of a rain
source is the standard excursion law (`IsBrownianCutRainSource.map_excursion_standard`).

The Bochner integral of a nonintegrable component-mass function is zero. Reconstruction outside
the good event uses the singleton fallback. Under the Brownian source these are null events, fenced
by the almost-sure statements below.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace BGW.Fragmentation

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped RootedArcCompletion

private def rootedLabelIndex : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def reindexRootedArray (D : ℕ → ℕ → ℝ) : RootedDistanceArray :=
  fun i j => D (rootedLabelIndex i) (rootedLabelIndex j)

private theorem measurable_reindexRootedArray : Measurable reindexRootedArray :=
  Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (rootedLabelIndex j)).comp (measurable_pi_apply (rootedLabelIndex i))

private def codedMarkDistanceArray (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
    ℕ → ℕ → ℝ :=
  fun i j => dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j)

private theorem measurable_codedMarkDistanceArray : Measurable codedMarkDistanceArray := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  let m := max i j
  let a : Fin (m + 1) := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
  let b : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
  exact (measurable_pi_apply b).comp
    ((measurable_pi_apply a).comp (measurable_brownianRootedInputMatrix m))

private def ordinaryDistanceArray (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
    RootedDistanceArray :=
  reindexRootedArray (codedMarkDistanceArray z)

private theorem measurable_ordinaryDistanceArray : Measurable ordinaryDistanceArray :=
  measurable_reindexRootedArray.comp measurable_codedMarkDistanceArray

private theorem isOpenPosMeasure_unitInterval : (volume : Measure unitInterval).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    rw [unitInterval.volume_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    obtain ⟨t, ht⟩ := hne
    have hc : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact t.property
    have hn := mem_closure_iff.mp hc V hV ht
    exact ((hV.inter isOpen_Ioo).measure_pos volume hn |>.trans_le
      (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'⟩

private abbrev uniformTimes : Measure (ℕ → unitInterval) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

private theorem measurePreserving_firstAndTail :
    MeasurePreserving (fun v : ℕ → unitInterval => (v 0, fun n => v (n + 1)))
      uniformTimes ((volume : Measure unitInterval).prod uniformTimes) := by
  let S : Set ℕ := {0}
  let T : Set ℕ := Ioi 0
  have hd : Disjoint S T := by
    simp [S, T]
  have hi : iIndepFun (fun (n : ℕ) (v : ℕ → unitInterval) => v n) uniformTimes :=
    iIndepFun_infinitePi (X := fun _ t => t) (fun _ => measurable_id)
  have hind := (hi.indepFun_set S T hd (fun n => measurable_pi_apply n)).comp
    (measurable_pi_apply (⟨0, rfl⟩ : S))
    (Measurable.of_eval fun n => measurable_pi_apply (⟨n + 1, Nat.zero_lt_succ n⟩ : T))
  have hf : Measurable (fun v : ℕ → unitInterval => v 0) := measurable_pi_apply 0
  have hg : Measurable (fun (v : ℕ → unitInterval) n => v (n + 1)) :=
    Measurable.of_eval fun n => measurable_pi_apply (n + 1)
  refine ⟨hf.prodMk hg, ?_⟩
  rw [hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

private def codedTreeClass (e : C(unitInterval, ℝ)) : RootedMeasuredGHSpace.{0} :=
  Coding.rootedMeasuredGHSpace (codedExcursion e)

private theorem measurable_codedTreeClass : Measurable codedTreeClass :=
  Coding.measurable_rootedMeasuredGHSpace.comp
    (continuous_const_smul (2 : ℝ) :
      Continuous (fun e : C(unitInterval, ℝ) => (2 : ℝ) • e)).measurable

private theorem ae_ordinaryDistanceArray_recovery :
    ∀ᵐ z ∂brownianMarkCoordinatesLaw.toMeasure,
      RootedReconstructionGood (ordinaryDistanceArray z) ∧
        rootedSampledReconstruction (ordinaryDistanceArray z) = codedTreeClass z.1 := by
  have hReconstruction := measurable_rootedSampledReconstruction.{0}.comp
    measurable_ordinaryDistanceArray
  have hgood : MeasurableSet {z | RootedReconstructionGood (ordinaryDistanceArray z) ∧
      rootedSampledReconstruction (ordinaryDistanceArray z) = codedTreeClass z.1} :=
    (measurable_ordinaryDistanceArray measurableSet_rootedReconstructionGood).inter
      (measurableSet_eq_fun hReconstruction (measurable_codedTreeClass.comp measurable_fst))
  apply (Measure.ae_prod_iff_ae_ae hgood).mpr
  apply Eventually.of_forall
  intro e
  let g := codedExcursion e
  let : (volume : Measure unitInterval).IsOpenPosMeasure := isOpenPosMeasure_unitInterval
  let : (Coding.mass g).toMeasure.IsOpenPosMeasure :=
    (Coding.continuous_projection g).isOpenPosMeasure_map (Coding.projection_surjective g)
  let array := fun (p : unitInterval × (ℕ → unitInterval)) =>
    ordinaryDistanceArray (e, fun n => Nat.casesOn n p.1 p.2)
  have harray : Measurable array := measurable_ordinaryDistanceArray.comp
    (measurable_const.prodMk (Measurable.of_eval fun n => by
      cases n with
      | zero => exact measurable_fst
      | succ n => exact (measurable_pi_apply n).comp measurable_snd))
  have hgood : MeasurableSet {p | RootedReconstructionGood (array p) ∧
      rootedSampledReconstruction (array p) = codedTreeClass e} :=
    (harray measurableSet_rootedReconstructionGood).inter
      (measurableSet_eq_fun (measurable_rootedSampledReconstruction.comp harray) measurable_const)
  have hrecovered : ∀ᵐ p ∂(volume : Measure unitInterval).prod uniformTimes,
      RootedReconstructionGood (array p) ∧
        rootedSampledReconstruction (array p) = codedTreeClass e := by
    apply (Measure.ae_prod_iff_ae_ae hgood).mpr
    apply Eventually.of_forall
    intro t
    let sample := fun v : ℕ → unitInterval => fun n => Coding.projection g (v n)
    have hsample : MeasurePreserving sample uniformTimes
        (Measure.infinitePi (fun _ : ℕ => (Coding.mass g : Measure (Coding.Space g)))) :=
      ⟨Measurable.of_eval fun n => (Coding.measurable_projection g).comp (measurable_pi_apply n),
        Measure.infinitePi_map_pi _ (fun _ => Coding.measurable_projection g)⟩
    filter_upwards [hsample.quasiMeasurePreserving.ae
      (ae_rootedSampledReconstruction_recovery (Coding.mass g) (Coding.root g)
        (Coding.projection g t) (Coding.isRealTree g))] with v hv
    have heq : array (t, v) =
        rootedSampledDistanceArray (Coding.root g) (Coding.projection g t) (sample v) := by
      funext i j
      have hmark (i : Option ℕ) :
          codedMarks e (Nat.casesOn · t v) (rootedLabelIndex i) =
            rootedSamplePoint (Coding.root g) (Coding.projection g t) (sample v) i := by
        cases i with
        | none => rfl
        | some i => cases i <;> rfl
      exact congrArg₂ dist (hmark i) (hmark j)
    rw [heq]
    exact hv
  filter_upwards [measurePreserving_firstAndTail.quasiMeasurePreserving.ae hrecovered]
    with v hv
  have hv' : (fun n => Nat.casesOn n (v 0) (fun j => v (j + 1))) = v := by
    funext n
    cases n <;> rfl
  have hArrayEq : array (v 0, fun n => v (n + 1)) = ordinaryDistanceArray (e, v) := by
    change ordinaryDistanceArray (e, fun n => Nat.casesOn n (v 0) (fun j => v (j + 1))) = _
    rw [hv']
  change RootedReconstructionGood (array (v 0, fun n => v (n + 1))) ∧
    rootedSampledReconstruction (array (v 0, fun n => v (n + 1))) = codedTreeClass e at hv
  rwa [hArrayEq] at hv

section BrownianLaws

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- The total completed rooted-arc realization, meaningful on the almost-sure good event, with
singleton fallback outside it. Under the Brownian source, `brownianCutTree_hasLaw` supplies the
separate source-relative a.e. measurability conclusion through
`measurable_rootedSampledReconstruction`; the bare definition is not asserted measurable. -/
noncomputable def brownianCutTree (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) : RootedMeasuredGHSpace.{0} :=
  rootedSampledReconstruction (brownianCutDistanceArray e v points)

-- The exact rooted-array theorem, at the current source parameters.
private abbrev RootedArrayLaw
    (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)) : Prop :=
  ∀ [StandardBorelSpace Ω], IsBrownianCutRainSource P e v points ξ →
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some i
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j))) (P : Measure Ω)

private theorem cutArray_hasLaw_of_brownianCutDistanceArray_hasLaw_rooted
    (hArray : RootedArrayLaw P e v points ξ) (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutDistanceArray (e ω) (v ω) (points ω))
      (brownianMarkCoordinatesLaw.toMeasure.map ordinaryDistanceArray) (P : Measure Ω) := by
  let label : ℕ → Option ℕ
    | 0 => none
    | i + 1 => some i
  have hlabel (i : Option ℕ) : label (rootedLabelIndex i) = i := by
    cases i <;> rfl
  have h := (hasLaw_map measurable_reindexRootedArray.aemeasurable).fun_comp (hArray hP)
  change HasLaw (fun ω => reindexRootedArray (fun i j =>
    brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j)))
    (Measure.map reindexRootedArray (Measure.map codedMarkDistanceArray
      brownianMarkCoordinatesLaw.toMeasure)) (P : Measure Ω) at h
  rw [Measure.map_map measurable_reindexRootedArray measurable_codedMarkDistanceArray] at h
  refine h.congr (EventuallyEq.of_eq ?_)
  funext ω i j
  change _ = brownianCutDistanceArray (e ω) (v ω) (points ω)
    (label (rootedLabelIndex i)) (label (rootedLabelIndex j))
  rw [hlabel i, hlabel j]

/-- Almost surely the Brownian array admits a compact completed arc realization whose positive
labels are dense and whose positive-label empirical probabilities converge. -/
private theorem ae_brownianCutTree_reconstructionGood_of_brownianCutDistanceArray_hasLaw_rooted
    (hArray : RootedArrayLaw P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      RootedReconstructionGood (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
  have hCut := cutArray_hasLaw_of_brownianCutDistanceArray_hasLaw_rooted hArray hP
  apply ae_of_ae_map hCut.aemeasurable
  rw [hCut.map_eq]
  exact (ae_map_iff measurable_ordinaryDistanceArray.aemeasurable
    measurableSet_rootedReconstructionGood).2
    (ae_ordinaryDistanceArray_recovery.mono fun _ h => h.1)

/-- Simultaneously almost surely, the completed Brownian arcs have compact completion and dense
positive-labelled points, and form a real tree. The real-tree conjunct is deterministic by
`isRealTree_rootedArcCompletion`; compactness and density use the good event. -/
private theorem ae_brownianCutTree_geometry_of_brownianCutDistanceArray_hasLaw_rooted
    (hArray : RootedArrayLaw P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∃ hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)),
        let A : RootedFourPointArray :=
          ⟨brownianCutDistanceArray (e ω) (v ω) (points ω), hD⟩
        (RootedCompletionCompact (brownianCutDistanceArray (e ω) (v ω) (points ω)) ∧
          RootedPositiveLabelDense (brownianCutDistanceArray (e ω) (v ω) (points ω))) ∧
          IsRealTree (RootedArcCompletion A) := by
  filter_upwards [
    ae_brownianCutTree_reconstructionGood_of_brownianCutDistanceArray_hasLaw_rooted hArray hP]
    with ω hω
  exact ⟨hω.1.choose, ⟨hω.1, hω.2.1⟩, isRealTree_rootedArcCompletion _⟩

/-- Almost surely the positive-label empirical probabilities have a weak limit in the completed
arc realization. Prefix index `n` weights labels `1,…,n+1`; the index-0 prefix is the Dirac
probability at label 1 by `rootedEmpiricalPrefix_zero`. -/
private theorem ae_brownianCutTree_empiricalConverges_of_brownianCutDistanceArray_hasLaw_rooted
    (hArray : RootedArrayLaw P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      RootedEmpiricalConverges (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
  filter_upwards [
    ae_brownianCutTree_reconstructionGood_of_brownianCutDistanceArray_hasLaw_rooted hArray hP]
    with ω hω
  exact hω.2.2

/-- Almost surely the Brownian array admits a compact completed arc realization whose positive
labels are dense and whose positive-label empirical probabilities converge. -/
theorem ae_brownianCutTree_reconstructionGood
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      RootedReconstructionGood (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
  exact ae_brownianCutTree_reconstructionGood_of_brownianCutDistanceArray_hasLaw_rooted
    brownianCutDistanceArray_hasLaw_rooted hP

/-- Simultaneously almost surely, the completed Brownian arcs have compact completion and dense
positive-labelled points, and form a real tree. The real-tree conjunct is deterministic by
`isRealTree_rootedArcCompletion`; compactness and density use the good event. -/
theorem ae_brownianCutTree_geometry
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∃ hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)),
        let A : RootedFourPointArray :=
          ⟨brownianCutDistanceArray (e ω) (v ω) (points ω), hD⟩
        (RootedCompletionCompact (brownianCutDistanceArray (e ω) (v ω) (points ω)) ∧
          RootedPositiveLabelDense (brownianCutDistanceArray (e ω) (v ω) (points ω))) ∧
          IsRealTree (RootedArcCompletion A) := by
  exact ae_brownianCutTree_geometry_of_brownianCutDistanceArray_hasLaw_rooted
    brownianCutDistanceArray_hasLaw_rooted hP

/-- Almost surely the positive-label empirical probabilities have a weak limit in the completed
arc realization. Prefix index `n` weights labels `1,…,n+1`; the index-0 prefix is the Dirac
probability at label 1 by `rootedEmpiricalPrefix_zero`. -/
theorem ae_brownianCutTree_empiricalConverges
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      RootedEmpiricalConverges (brownianCutDistanceArray (e ω) (v ω) (points ω)) := by
  exact ae_brownianCutTree_empiricalConverges_of_brownianCutDistanceArray_hasLaw_rooted
    brownianCutDistanceArray_hasLaw_rooted hP

/-- Almost surely, on one validity witness, every root-to-label distance equals the integral of
its component mass, which is time-integrable. This is the formula of [KortchemskiThevenin2023]
`d°(ρ,i) = ∫ μ_s(U_i) ds`; the integrability conclusion excludes Bochner's junk value. -/
theorem ae_brownianCutTree_dist_root_label
    (hP : IsBrownianCutRainSource P e v points ξ) :
    ∀ᵐ ω ∂(P : Measure Ω),
      ∃ hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)),
        let A : RootedFourPointArray := ⟨_, hD⟩
        ∀ i : ℕ, IntegrableOn (brownianCutMass (e ω) (v ω) (points ω) i) (Ici 0) ∧
          dist (rootedArcRoot A) (rootedLabelPoint A (some i)) =
            ∫ s in Ici 0, brownianCutMass (e ω) (v ω) (points ω) i s := by
  have hmass := ae_all_iff.mpr (ae_integrableOn_brownianCutMass hP)
  filter_upwards [hmass] with ω hω
  let μ := (Coding.mass (codedExcursion (e ω))).toFiniteMeasure
  let cuts := brownianCutLocations (e ω) (v ω) (points ω)
  let marks := codedMarks (e ω) (v ω)
  have hD : IsRootedFourPointArray (brownianCutDistanceArray (e ω) (v ω) (points ω)) :=
    ⟨sampledCutDistance_self μ cuts marks, sampledCutDistance_comm μ cuts marks,
      sampledCutDistance_fourPoint μ cuts marks hω⟩
  refine ⟨hD, fun i => ⟨hω i, ?_⟩⟩
  rw [rootedArcRoot, dist_rootedLabelPoint]
  exact sampledCutDistance_root_label_eq_integral μ cuts marks i (hω i)

/-- Brownian cut-tree identity: Bertoin–Miermont (2013), Lemma 5 and Theorem 1.
Construction follows BM13/ADG19 as presented in [KortchemskiThevenin2023], §2. Our proof uses
a finite Cayley comparison, not BM13's fragmentation proof. Here `VervaatBridge.treeLaw` is the
law of the tree coded by twice the Vervaat transform of the constructed anchored bridge; it is
the standard Brownian CRT law by `StandardBrownianExcursion.treeLaw_eq_vervaatBridge` (see
`brownianCutTree_hasLaw_standard`). -/
private theorem brownianCutTree_hasLaw_of_brownianCutDistanceArray_hasLaw_rooted
    (hArray : RootedArrayLaw P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutTree (e ω) (v ω) (points ω))
      (VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0}) (P : Measure Ω) := by
  have hFirst : MeasurePreserving Prod.fst brownianMarkCoordinatesLaw.toMeasure
      (VervaatBridge.law : Measure C(unitInterval, ℝ)) := measurePreserving_fst
  have hCoding : HasLaw codedTreeClass
      (VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0})
      (VervaatBridge.law : Measure C(unitInterval, ℝ)) := by
    rw [VervaatBridge.treeLaw_eq_map, ProbabilityMeasure.toMeasure_map]
    exact hasLaw_map measurable_codedTreeClass.aemeasurable
  have hOrdinary :
      HasLaw (fun z => rootedSampledReconstruction (ordinaryDistanceArray z))
        (VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0})
        brownianMarkCoordinatesLaw.toMeasure :=
    (hCoding.fun_comp hFirst.hasLaw).congr
      (ae_ordinaryDistanceArray_recovery.mono fun _ h => h.2)
  exact HasLaw.comp_of_hasLaw_comp measurable_rootedSampledReconstruction.aemeasurable
    (hasLaw_map measurable_ordinaryDistanceArray.aemeasurable)
    (cutArray_hasLaw_of_brownianCutDistanceArray_hasLaw_rooted hArray hP) hOrdinary

/-- Brownian cut-tree identity: Bertoin–Miermont (2013), Lemma 5 and Theorem 1.
Construction follows BM13/ADG19 as presented in [KortchemskiThevenin2023], §2. Our proof uses
a finite Cayley comparison, not BM13's fragmentation proof. Here `VervaatBridge.treeLaw` is the
law of the tree coded by twice the Vervaat transform of the constructed anchored bridge; it is
the standard Brownian CRT law by `StandardBrownianExcursion.treeLaw_eq_vervaatBridge` (see
`brownianCutTree_hasLaw_standard`). -/
theorem brownianCutTree_hasLaw (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutTree (e ω) (v ω) (points ω))
      (VervaatBridge.treeLaw : Measure RootedMeasuredGHSpace.{0}) (P : Measure Ω) := by
  exact brownianCutTree_hasLaw_of_brownianCutDistanceArray_hasLaw_rooted
    brownianCutDistanceArray_hasLaw_rooted hP

/-- The cut tree has the standard rooted measured Brownian CRT law. The source
specifies the Vervaat excursion law, which `StandardBrownianExcursion.law_eq_vervaatBridge`
identifies with the radial excursion law. -/
theorem brownianCutTree_hasLaw_standard (hP : IsBrownianCutRainSource P e v points ξ) :
    HasLaw (fun ω => brownianCutTree (e ω) (v ω) (points ω))
      (StandardBrownianExcursion.treeLaw : Measure RootedMeasuredGHSpace.{0})
      (P : Measure Ω) := by
  rw [StandardBrownianExcursion.treeLaw_eq_vervaatBridge]
  exact brownianCutTree_hasLaw hP

-- The section's `[StandardBorelSpace Ω]` binder is kept in this statement to preserve the
-- cut-tree-law interface. The proof does not use it, so Lean's unused section
-- variable linter is silenced for this declaration only; `nolint` covers Mathlib's linter.
set_option linter.unusedSectionVars false in
/-- The excursion marginal of a Brownian cut-rain source is the radial excursion law. The
`[StandardBorelSpace Ω]` binder preserves that interface, although the direct
rewrite uses only `hP.excursion_law` and `StandardBrownianExcursion.law_eq_vervaatBridge`. -/
@[nolint unusedArguments]
theorem IsBrownianCutRainSource.map_excursion_standard
    (hP : IsBrownianCutRainSource P e v points ξ) :
    (P : Measure Ω).map e =
      (StandardBrownianExcursion.law : Measure C(unitInterval, ℝ)) := by
  rw [hP.excursion_law, StandardBrownianExcursion.law_eq_vervaatBridge]

end BrownianLaws

end BGW.Fragmentation
