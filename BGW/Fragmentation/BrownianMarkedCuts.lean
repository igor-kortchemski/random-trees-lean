/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.BrownianMarkedCutsAuxRain
public import BGW.Fragmentation.CodedTreeCuts
public import BGW.Fragmentation.SampledCutDistances
public import BGW.ContinuumTrees.CodingMeasure
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.ContinuumTrees.BrownianCRTGeometry
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.Probability.PoissonRandomMeasure
public import BGW.Fragmentation.BrownianMarkedCutsAuxLaw
public import Mathlib.Probability.Independence.Conditional

import BGW.ContinuumTrees.CodingScaling
import BGW.ContinuumTrees.BrownianPathRegularityMinima
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import BGW.Fragmentation.BrownianMarkedCutsAux
import BGW.Fragmentation.BrownianMarkedCutsAuxTiling
import BGW.Fragmentation.BrownianMarkedCutsAuxConditional
public import BGW.Fragmentation.BrownianMarkedCutsAuxBranch

/-!
# A coherent marked rain on the coded Brownian tree

The excursion has law `VervaatBridge.law`, the law of the Vervaat transform of the constructed
anchored Brownian bridge path. Its identification with the standard Brownian excursion is unproved.
Coding is by `2 • e`, uniform times are sampled with replacement, and coding time zero is the
root.
Independent finite Poisson configurations use stick, unit positive-time slab, and unit
positive-offset slab. Horizons restrict their translated sum. Strict offsets remove stick
endpoints. The omitted integer offsets form a Lebesgue-null set. Time slabs exclude zero and
include their right endpoint. The geometric comparison uses intrinsic skeletal length, with
countable branchpoints and stick endpoints accounted for by nullity. The library's `skeleton`
excludes only leaves, whereas [KortchemskiThevenin2023] also excludes branchpoints. The length
measures agree because branchpoints are countable.

[KortchemskiThevenin2023] lines 341 and 350--357 fix the skeleton, `2e` coding, length and mass.
Lines 363--367 supply the rain, horizons, full components and the deleted-point convention. Line 371
supplies the root and iid mass marks. The construction follows BM13/ADG19 as presented in
[KortchemskiThevenin2023] §2.
BM13 (`aap877.tex:513--546`) gives the conditional intensity `dt ⊗ dλ`, removes marks with
`tᵢ ≤ t`, and gives deleted points mass zero. Its lines 550--565 define `hₓ = ∫ μₓ(t) dt`
and give finiteness for mass-almost every point. Lines 571--595 adjoin the cut root, set its
diagonal to zero, and integrate both masses from first separation for distinct targets.
The finite Cayley comparison supplies those distance formulas. The Brownian cut-tree identity is
due to Bertoin--Miermont (2013), Lemma 5 and Theorem 1. Its Lean proof uses a separate finite
Cayley comparison.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators MeasureTheory unitInterval

namespace BGW.Fragmentation

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability

/-- There is one fixed probability space carrying the excursion, iid uniform coding times and
independent finite Poisson slabs. Source: [KortchemskiThevenin2023] lines 350--367. -/
theorem exists_brownianRainSource :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (e : Ω → C(unitInterval, ℝ))
      (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      Measurable e ∧ P.map e = (VervaatBridge.law : Measure C(unitInterval, ℝ)) ∧
      Measurable v ∧
      P.map v = Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) ∧
      (∀ q, Measurable (fun ω => points ω q) ∧
        IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity ∧
        ∀ᵐ ω ∂P, ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum) ∧
      iIndepFun (fun q ω => points ω q) P ∧ IndepFun e v P ∧
      IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P := by
  exact MarkedPoissonCuts.exists_rainSource


/-- Twice the excursion is the coding function. Source: [KortchemskiThevenin2023] line 352. -/
def codedExcursion (e : C(unitInterval, ℝ)) : C(unitInterval, ℝ) := (2 : ℝ) • e

/-- The root and mass-sampled marks on the varying `2e`-coded carrier. Source:
[KortchemskiThevenin2023] line 371. -/
noncomputable def codedMarks (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    ℕ → Coding.Space (codedExcursion e)
  | 0 => Coding.root (codedExcursion e)
  | i + 1 => Coding.projection (codedExcursion e) (v i)

/-- Label zero is the original CRT root. Source: [KortchemskiThevenin2023] line 371. -/
@[simp] theorem codedMarks_zero (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) :
    codedMarks e v 0 = Coding.root (codedExcursion e) := by
  rfl

/-- Positive labels are the projections of the uniform coding times. [KortchemskiThevenin2023] lines
357 and 371. -/
@[simp] theorem codedMarks_succ (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (i : ℕ) :
    codedMarks e v (i + 1) = Coding.projection (codedExcursion e) (v i) := by
  rfl

/-- For a fixed code, projection sends iid uniform times to iid mass samples.
[KortchemskiThevenin2023]:357,371. -/
theorem map_codedMarks_succ (e : C(unitInterval, ℝ)) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map
      (fun v i => codedMarks e v (i + 1)) =
    Measure.infinitePi (fun _ : ℕ => (Coding.mass (codedExcursion e) : Measure _)) := by
  change (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map
      (fun v i => Coding.projection (codedExcursion e) (v i)) = _
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => (volume : Measure unitInterval))
    (f := fun _ => Coding.projection (codedExcursion e))
    (fun _ => Coding.measurable_projection (codedExcursion e))]
  rfl

/-- Successive stick lengths determined by the root and marks. Source: [KortchemskiThevenin2023]
lines 356 and 371. -/
noncomputable def codedStickLengths (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) : ℕ → ℝ :=
  sampledStickSequence (codedMarks e v)

/-- Joint continuity of the coding pseudodistance in the code and both coding times.
This is the joint-input form of `continuous_codingDist` and `abs_codingDist_sub_le_norm`. -/
private theorem continuous_codingDist_joint :
    Continuous fun q : C(unitInterval, ℝ) × unitInterval × unitInterval =>
      Coding.codingDist q.1 q.2.1 q.2.2 := by
  rw [Metric.continuous_iff]
  intro q ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuous_iff.mp
    (Coding.continuous_codingDist q.1) q.2 (ε / 2) (by positivity)
  refine ⟨min (ε / 8) δ, lt_min (by positivity) hδ, ?_⟩
  intro q' hq'
  have hdist : max (dist q'.1 q.1) (dist q'.2 q.2) < min (ε / 8) δ := by
    simpa only [Prod.dist_eq] using hq'
  have hgdist : dist q'.1 q.1 < ε / 8 :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have htdist : dist q'.2 q.2 < δ :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hgnorm : ‖q'.1 - q.1‖ < ε / 8 := by
    simpa only [dist_eq_norm] using hgdist
  have h₁ : |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
      Coding.codingDist q.1 q'.2.1 q'.2.2| < ε / 2 := by
    apply (Coding.abs_codingDist_sub_le_norm q'.1 q.1 q'.2.1 q'.2.2).trans_lt
    calc
      4 * ‖q'.1 - q.1‖ < 4 * (ε / 8) := by nlinarith
      _ = ε / 2 := by ring
  have h₂ : |Coding.codingDist q.1 q'.2.1 q'.2.2 -
      Coding.codingDist q.1 q.2.1 q.2.2| < ε / 2 := by
    simpa only [Real.dist_eq] using hclose q'.2 htdist
  rw [Real.dist_eq]
  calc
    |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q.2.1 q.2.2| ≤
      |Coding.codingDist q'.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q'.2.1 q'.2.2| +
      |Coding.codingDist q.1 q'.2.1 q'.2.2 -
        Coding.codingDist q.1 q.2.1 q.2.2| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := by ring

/-- The coding time representing a root-or-positive sampled mark. -/
private def codedMarkTime {n : ℕ} (v : ℕ → unitInterval) (i : Fin (n + 2)) : unitInterval :=
  Fin.cases 0 (fun j => v j) i

/-- Distances between root-or-positive coded marks are joint coding pseudodistances. -/
private theorem dist_codedMarks_fin {n : ℕ} (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (i j : Fin (n + 2)) :
    dist (codedMarks e v i) (codedMarks e v j) =
      Coding.codingDist (codedExcursion e) (codedMarkTime v i) (codedMarkTime v j) := by
  induction i using Fin.cases with
  | zero =>
      induction j using Fin.cases with
      | zero => simp [codedMarks, codedMarkTime, Coding.root]
      | succ j => simp [codedMarks, codedMarkTime, Coding.root, Coding.dist_projection]
  | succ i =>
      induction j using Fin.cases with
      | zero => simp [codedMarks, codedMarkTime, Coding.root, Coding.dist_projection]
      | succ j => simp [codedMarks, codedMarkTime, Coding.dist_projection]

/-- The stick-length array is measurable in the fixed excursion and time coordinates. -/
theorem measurable_codedStickLengths :
    Measurable fun q : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      codedStickLengths q.1 q.2 := by
  apply measurable_pi_iff.mpr
  intro n
  have htime (i : Fin (n + 2)) : Measurable fun q :
      C(unitInterval, ℝ) × (ℕ → unitInterval) => codedMarkTime q.2 i := by
    have htime' : Measurable (fun v : ℕ → unitInterval => codedMarkTime v i) := by
      refine Fin.cases (motive := fun i =>
        Measurable (fun v : ℕ → unitInterval => codedMarkTime v i)) ?_ ?_ i
      · exact measurable_const
      · intro j
        exact measurable_pi_apply (j : ℕ)
    exact htime'.comp measurable_snd
  have hdist (i j : Fin (n + 2)) : Measurable fun q :
      C(unitInterval, ℝ) × (ℕ → unitInterval) =>
        dist (codedMarks q.1 q.2 i) (codedMarks q.1 q.2 j) := by
    have hcode : Measurable (fun q : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
        codedExcursion q.1) := (continuous_const_smul (2 : ℝ)).measurable.comp measurable_fst
    simpa only [dist_codedMarks_fin, Function.comp_def] using
      continuous_codingDist_joint.measurable.comp
        (hcode.prodMk ((htime i).prodMk (htime j)))
  have hmat : Measurable fun q : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      distanceMatrix (n + 2) (fun i : Fin (n + 2) => codedMarks q.1 q.2 i) := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact hdist i j
  exact (continuous_stickLength (Fin.last n)).measurable.comp hmat

/-- One full-measure set of iid uniform time arrays gives dense sampled spans simultaneously
for every continuous code. The zeroth span consists of the root.
[KortchemskiThevenin2023]:356--357,371. -/
theorem ae_dense_codedSpan :
    ∀ᵐ v ∂(Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))),
    ∀ e : C(unitInterval, ℝ),
    Dense (⋃ n, span (fun i : Fin (n + 1) => codedMarks e v i)) := by
  have hpos {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
      0 < (volume : Measure unitInterval) U := by
    rw [unitInterval.volume_apply]
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    obtain ⟨t, ht⟩ := hne
    change (t : ℝ) ∈ V at ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t ht
    let a := max 0 ((t : ℝ) - ε / 2)
    let b := min 1 ((t : ℝ) + ε / 2)
    have hab : a < b := by
      dsimp only [a, b]
      apply max_lt <;> apply lt_min <;> linarith [t.property.1, t.property.2]
    have hsub : Set.Ioo a b ⊆ V ∩ (unitInterval : Set ℝ) := by
      intro r hr
      have ha := hr.1
      have hb := hr.2
      have hrb := hb.trans_le (min_le_right 1 ((t : ℝ) + ε / 2))
      have hra := (le_max_right 0 ((t : ℝ) - ε / 2)).trans_lt ha
      refine ⟨hball ?_, ⟨(le_max_left _ _).trans ha.le, hb.le.trans (min_le_left _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hpos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr hab
    exact hpos.trans_le (measure_mono hsub)
  let Q := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let B := TopologicalSpace.countableBasis unitInterval
  let _ : Countable B := (TopologicalSpace.countable_countableBasis unitInterval).to_subtype
  have hb := TopologicalSpace.isBasis_countableBasis unitInterval
  have hhit (U : B) : ∀ᵐ v ∂Q, (U : Set unitInterval).Nonempty →
      ((U : Set unitInterval) ∩ range v).Nonempty := by
    by_cases hU : (U : Set unitInterval).Nonempty
    · let E (n : ℕ) := (fun v : ℕ → unitInterval => v n) ⁻¹' (U : Set unitInterval)
      have hmU := (hb.isOpen U.property).measurableSet
      have hm n : MeasurableSet (E n) := hmU.preimage (measurable_pi_apply n)
      have hi : iIndepSet E Q := by
        apply (iIndepSet_iff_meas_biInter hm).mpr
        intro J
        exact (iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
          (fun _ => measurable_id)).measure_inter_preimage_eq_mul J
            (sets := fun _ => (U : Set unitInterval)) (fun _ _ => hmU)
      have hmass n : Q (E n) = volume (U : Set unitInterval) := by
        rw [← Measure.map_apply (measurable_pi_apply n) hmU, Measure.infinitePi_map_eval]
      have htotal : (∑' n, Q (E n)) = ⊤ := by
        simp_rw [hmass]
        exact ENNReal.tsum_const_eq_top_of_ne_zero (hpos (hb.isOpen U.property) hU).ne'
      have hlim := measure_limsup_eq_one hm hi htotal
      have hAE := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).mpr hlim
      filter_upwards [hAE] with v hv _
      obtain ⟨n, hn⟩ := (Filter.mem_limsup_iff_frequently_mem.mp hv).exists
      exact ⟨v n, hn, mem_range_self n⟩
    · exact Filter.Eventually.of_forall fun _ h => (hU h).elim
  have hD : ∀ᵐ v ∂Q, DenseRange v := by
    filter_upwards [ae_all_iff.mpr hhit] with v hv
    exact hb.dense_iff.mpr fun U hU hne => hv ⟨U, hU⟩ hne
  filter_upwards [hD] with v hdense
  intro e
  have hpos : DenseRange (fun i => codedMarks e v (i + 1)) := by
    simpa only [codedMarks_succ, Function.comp_def] using
      (Coding.projection_surjective (codedExcursion e)).denseRange.comp hdense
        (Coding.continuous_projection (codedExcursion e))
  apply hpos.mono
  rintro y ⟨i, rfl⟩
  apply mem_iUnion.mpr
  refine ⟨i + 1, ?_⟩
  exact sample_mem_span (fun j : Fin (i + 2) => codedMarks e v j) (Fin.last (i + 1))

/-- The σ-algebra generated by the excursion and all coding-time marks. -/
abbrev excursionMarkMeasurableSpace {Ω : Type*}
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (e ω, v ω)) inferInstance

/-- The conditional kernel retains the excursion and all marks almost surely. -/
private theorem ae_condExpKernel_excursionMark_eq {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (he : Measurable e) (hv : Measurable v) :
    ∀ᵐ ω ∂P,
      ∀ᵐ ω' ∂condExpKernel (mΩ := mΩ) P (excursionMarkMeasurableSpace e v) ω,
        (e ω', v ω') = (e ω, v ω) := by
  simpa only [excursionMarkMeasurableSpace] using
    (MarkedPoissonCuts.ae_condExpKernel_comap_eq P (Z := fun ω => (e ω, v ω)) (he.prodMk hv))


private theorem ae_conditionalSlabs {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (he : Measurable e) (hv : Measurable v)
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hslab : iIndepFun (fun q ω => points ω q) P)
    (hindep : IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P) :
    ∀ᵐ ω ∂P,
      let K := condExpKernel (mΩ := mΩ) P (excursionMarkMeasurableSpace e v) ω
      (∀ q, IsPoissonRandomMeasure K
        (fun ω' => MarkedPoissonCuts.finiteSlabMeasure (points ω' q)) slabIntensity) ∧
        iIndepFun (fun q ω' => points ω' q) K := by
  let _ : IsProbabilityMeasure P := hslab.isProbabilityMeasure
  have hp : Measurable points := measurable_pi_iff.mpr hpoints
  have hi := MarkedPoissonCuts.iIndepFun_map (X := fun q (s : RainSlab → FiniteSlab) => s q)
    hp (fun q => measurable_pi_apply q) hslab
  let F (q : RainSlab) (s : RainSlab → FiniteSlab) := MarkedPoissonCuts.finiteSlabMeasure (s q)
  have hF (q : RainSlab) : Measurable (F q) :=
    MarkedPoissonCuts.measurable_finiteSlabMeasure.comp (measurable_pi_apply q)
  have hprm (q : RainSlab) : IsPoissonRandomMeasure (P.map points) (F q) slabIntensity := by
    have hq := MarkedPoissonCuts.prm_congr_ae (hξ q) (F q ∘ points) ((hF q).comp hp) (hrepr q)
    exact MarkedPoissonCuts.prm_of_map hp (hF q) hq fun s _ hA => by
      classical
      exact ⟨_, MarkedPoissonCuts.restrict_list_dirac_eq (List.ofFn (s q).2) hA⟩
  filter_upwards [MarkedPoissonCuts.ae_condExpKernel_map_slabs P (he.prodMk hv) hp hindep] with ω hmap
  exact ⟨fun q => MarkedPoissonCuts.prm_comp_of_map_eq (f := points) (ξ := F q) hp hmap (hprm q),
    MarkedPoissonCuts.iIndepFun_comp_of_map_eq (f := points)
      (X := fun q (s : RainSlab → FiniteSlab) => s q) hp hmap (fun q => measurable_pi_apply q) hi⟩

/-- Conditional on the excursion and marks, the geometric Brownian rain is a PRM for the
intrinsic length-time measure. Uniqueness for that intensity makes the conditional law a law
of the coded tree alone. The uniform time law yields dense spans for every continuous code.
The predecessor's `heLaw` and `hev` hypotheses keep the source-domain API, although this proof
route does not use them. Source: [KortchemskiThevenin2023] lines 341, 350--357 and 363--371. -/
@[nolint unusedArguments]
theorem conditional_brownianGeometricRain_isPoissonRandomMeasure {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (he : Measurable e) (hv : Measurable v)
    (_heLaw : P.map e = (VervaatBridge.law : Measure C(unitInterval, ℝ)))
    (hvLaw : P.map v = Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))
    (_hev : IndepFun e v P)
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hslab : iIndepFun (fun q ω => points ω q) P)
    (hindep : IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P) :
    ∀ᵐ ω ∂P, IsPoissonRandomMeasure
      (condExpKernel (mΩ := mΩ) P (excursionMarkMeasurableSpace e v) ω)
      (fun ω' => geometricRainMeasure (Coding.fourPoint (codedExcursion (e ω)))
        (fun a b => (Coding.isRealTree (codedExcursion (e ω)) a b).1)
        (codedMarks (e ω) (v ω)) (points ω'))
      (lebNN.prod (lengthMeasure (Coding.Space (codedExcursion (e ω))))) := by
  have hd := ae_of_ae_map hv.aemeasurable (by rw [hvLaw]; exact ae_dense_codedSpan)
  filter_upwards [ae_conditionalSlabs P e v he hv points ξ hpoints hξ hrepr hslab hindep, hd]
    with ω hω hdω
  exact geometricRain_isPoissonRandomMeasure _ _ _ _ (hdω (e ω))
    points (fun ω' q => MarkedPoissonCuts.finiteSlabMeasure (points ω' q)) hpoints hω.1
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) hω.2

/-- The finite component mass measures points whose closed arc from the basepoint survives.
Source: [KortchemskiThevenin2023] lines 356--357 and 367. -/
theorem fullComponentMass_eq_measure_arcSurvivors {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : FiniteMeasure X) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (P : ℝ → Set X) (s : ℝ) (x : X) :
    fullComponentMass μ P s x =
      (μ : Measure X).real {y | Disjoint (RealTree.segment x y) (P s)} := by
  unfold fullComponentMass
  congr 1
  ext y
  exact mem_fullComponent_iff_disjoint_segment h4 hseg P s x y

/-- A deleted point has zero full-component mass, as [KortchemskiThevenin2023] explicitly requires.
-/
theorem fullComponentMass_eq_zero_of_mem {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : FiniteMeasure X) (P : ℝ → Set X) {s : ℝ} {x : X} (hx : x ∈ P s) :
    fullComponentMass μ P s x = 0 := by
  rw [fullComponentMass, fullComponent_eq_empty_of_mem hx]
  simp

/-- At time zero the one coherent rain has full component mass one. -/
theorem fullComponentMass_geometricRain_zero {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) (z : X) :
    fullComponentMass μ.toFiniteMeasure (geometricRain h4 hseg x points) 0 z = 1 := by
  let _ : PathConnectedSpace X :=
    { nonempty := ⟨z⟩
      joined := by
        intro a b
        obtain ⟨γ, hγ⟩ := hseg a b
        rw [← joinedIn_univ]
        apply JoinedIn.ofLine (f := fun t => γ (dist a b * t))
        · apply hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn
          intro t ht
          exact ⟨mul_nonneg dist_nonneg ht.1, mul_le_of_le_one_right dist_nonneg ht.2⟩
        · simpa using hγ.1
        · simpa using hγ.2.1
        · rintro w ⟨t, ht, rfl⟩
          exact mem_univ _ }
  have hz : geometricRain h4 hseg x points 0 = ∅ := geometricRain_zero h4 hseg x points
  rw [fullComponentMass, fullComponent, hz, compl_empty]
  rw [isPreconnected_univ.connectedComponentIn (mem_univ z)]
  change (((μ.toFiniteMeasure : FiniteMeasure X) : Measure X) univ).toReal = 1
  simp

/-- On the excursion-and-mark σ-algebra, the same rain is a PRM conditionally, with lengths fixed
by `2e` and the marks. The measurable slabs are independent of the conditioning coordinates.
Source: [KortchemskiThevenin2023] lines 352, 356 and 363--371. -/
theorem conditional_codedRain_isPoissonRandomMeasure {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (he : Measurable e) (hv : Measurable v)
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hslab : iIndepFun (fun q ω => points ω q) P)
    (hindep : IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IsPoissonRandomMeasure
      (condExpKernel (mΩ := mΩ) P (excursionMarkMeasurableSpace e v) ω)
      (fun ω' => horizonRainMeasure (codedStickLengths (e ω) (v ω)) (points ω') T)
      (stickExhaustionIntensity T (codedStickLengths (e ω) (v ω))) := by
  filter_upwards [ae_conditionalSlabs P e v he hv points ξ hpoints hξ hrepr hslab hindep]
    with ω hω T
  exact horizonRain_isPoissonRandomMeasure _ _ points
    (fun ω' q => MarkedPoissonCuts.finiteSlabMeasure (points ω' q)) hpoints hω.1
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) hω.2 T

/-- The conditional law of the coherent coordinate rain through `T` is the canonical law
for the lengths fixed by the excursion and marks. Source: [KortchemskiThevenin2023] lines 352, 356
and 363--371. -/
theorem conditional_codedRain_law {Ω : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
    (he : Measurable e) (hv : Measurable v)
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hslab : iIndepFun (fun q ω => points ω q) P)
    (hindep : IndepFun (fun ω => (e ω, v ω)) (fun ω q => points ω q) P) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      (condExpKernel (mΩ := mΩ) P (excursionMarkMeasurableSpace e v) ω).map
      (fun ω' => horizonRainMeasure (codedStickLengths (e ω') (v ω')) (points ω') T) =
        stickExhaustionCutLaw T (codedStickLengths (e ω) (v ω)) := by
  filter_upwards [conditional_codedRain_isPoissonRandomMeasure P e v he hv
      points ξ hpoints hξ hrepr hslab hindep, ae_condExpKernel_excursionMark_eq P e v he hv]
    with ω hω hFibre T
  refine (Measure.map_congr (hFibre.mono fun ω' hEq => ?_)).trans
    (map_isPoissonRandomMeasure_stickExhaustion (hω T))
  obtain ⟨heq, hvq⟩ := Prod.mk.inj hEq
  rw [heq, hvq]

/-- Positive scaling transports the existing degree-one, singleton-fibre sampling theorem to the
scaled code, in particular the `2e` used here. Source: [KortchemskiThevenin2023] lines 352 and 371.
-/
theorem ae_degree_one_and_singleton_fibre_smul_vervaatBridge (c : ℝ) (hc : 0 < c) :
    ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)),
    degree (Coding.projection (c • z.1) z.2) = 1 ∧
      ∀ s : unitInterval,
        Coding.projection (c • z.1) s = Coding.projection (c • z.1) z.2 → s = z.2 := by
  have hloop : ∀ᵐ z ∂((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (volume : Measure unitInterval)), z.1 0 = z.1 1 ∧ ∀ t, z.1 0 ≤ z.1 t := by
    have hmap := (measurePreserving_fst
      (μ := (VervaatBridge.law : Measure C(unitInterval, ℝ)))
      (ν := (volume : Measure unitInterval))).map_eq
    have hloopMap : ∀ᵐ f ∂(((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
        (volume : Measure unitInterval)).map Prod.fst), f 0 = f 1 ∧ ∀ t, f 0 ≤ f t := by
      rw [hmap]
      exact BrownianAux.ae_vervaatBridge_loop_min
    exact ae_of_ae_map measurable_fst.aemeasurable hloopMap
  filter_upwards [hloop, Coding.ae_twoSided_below_vervaatBridge_prod_volume] with z hloop htwo
  have hseam : (c • z.1) 0 = (c • z.1) 1 := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [hloop.1]
  have hbase : ∀ t, (c • z.1) 0 ≤ (c • z.1) t := by
    intro t
    exact mul_le_mul_of_nonneg_left (hloop.2 t) hc.le
  have hbelow : ∀ ⦃a b : unitInterval⦄, a < z.2 → z.2 < b →
      (∃ s ∈ Ioo a z.2, (c • z.1) s < (c • z.1) z.2) ∧
        (∃ u ∈ Ioo z.2 b, (c • z.1) u < (c • z.1) z.2) := by
    intro a b ha hb
    obtain ⟨⟨s, hs, hslt⟩, ⟨u, hu, hult⟩⟩ := htwo.2 ha hb
    constructor
    · refine ⟨s, hs, ?_⟩
      exact mul_lt_mul_of_pos_left hslt hc
    · refine ⟨u, hu, ?_⟩
      exact mul_lt_mul_of_pos_left hult hc
  exact Coding.degree_eq_one_and_eq_of_projection_eq_of_twoSided_below
    (c • z.1) hseam hbase z.2 htwo.1 hbelow

end BGW.Fragmentation
