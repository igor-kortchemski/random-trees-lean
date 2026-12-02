/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Measurable counting-measure modifications and segment tests
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation.SampledCutDistances

variable {Ω M N : Type*} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace N]

/-- Restricting the values of a measurable measure-valued function preserves measurability. -/
private theorem measurable_restrict_measure (ξ : Ω → Measure M) (hξ : Measurable ξ)
    {A : Set M} (hA : MeasurableSet A) : Measurable fun ω => (ξ ω).restrict A := by
  apply Measure.measurable_of_measurable_coe
  intro D hD
  simp only [Measure.restrict_apply hD]
  exact (Measure.measurable_coe (hD.inter hA)).comp hξ

private theorem counting_finite (marks : List M) :
    IsFiniteMeasure ((marks.map Measure.dirac).sum : Measure M) := by
  induction marks with
  | nil => exact ⟨by simp⟩
  | cons p marks ih =>
      rw [List.map_cons, List.sum_cons]
      let _ : IsFiniteMeasure (Measure.dirac p) := isFiniteMeasure_dirac
      let _ := ih
      infer_instance

private theorem counting_map (f : M → N) (hf : Measurable f) (marks : List M) :
    ((marks.map Measure.dirac).sum : Measure M).map f =
      ((marks.map f).map Measure.dirac).sum := by
  induction marks with
  | nil => simp
  | cons p marks ih =>
      simp only [List.map_cons, List.sum_cons, Measure.map_add _ _ hf, Measure.map_dirac' hf, ih]

/-- Change a measurable random measure on a measurable null envelope of the exceptional set
so it is a finite counting measure on each cover set at every outcome. -/
private theorem exists_counting_modification (Q : Measure Ω)
    (ξ : Ω → Measure M) (hξ : Measurable ξ)
    (A : ℕ → Set M)
    (hcount : ∀ n, ∀ᵐ ω ∂Q, ∃ l : List M,
      (ξ ω).restrict (A n) = (l.map Measure.dirac).sum) :
    ∃ ζ : Ω → Measure M, ζ =ᵐ[Q] ξ ∧ Measurable ζ ∧
      ∀ ω n, ∃ l : List M, (ζ ω).restrict (A n) = (l.map Measure.dirac).sum := by
  classical
  have hall := ae_all_iff.mpr hcount
  obtain ⟨bad, hbad, hbadm, hbadQ⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  let ζ := bad.piecewise (fun _ : Ω => (0 : Measure M)) ξ
  refine ⟨ζ, ?_, measurable_const.piecewise hbadm hξ, ?_⟩
  · have hae : ∀ᵐ ω ∂Q, ω ∉ bad := ae_iff.mpr (by simpa using hbadQ)
    filter_upwards [hae] with ω hω
    exact Set.piecewise_eq_of_notMem bad _ _ hω
  · intro ω n
    by_cases hw : ω ∈ bad
    · exact ⟨[], by simp [ζ, Set.piecewise_eq_of_mem bad _ _ hw]⟩
    · rw [show ζ ω = ξ ω from Set.piecewise_eq_of_notMem bad _ _ hw]
      have hgood : ∀ n, ∃ l : List M, (ξ ω).restrict (A n) = (l.map Measure.dirac).sum :=
        not_not.mp fun hb => hw (hbad hb)
      exact hgood n

/-- Pushforward by a jointly measurable map, using finite counting restrictions on an
increasing cover. The same decoded restrictions determine singleton masses. -/
private theorem measurable_counting_map_cover (ζ : Ω → Measure M) (hζ : Measurable ζ)
    (A : ℕ → Set M) (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : (⋃ n, A n) = Set.univ)
    (hcount : ∀ ω n, ∃ l : List M, (ζ ω).restrict (A n) = (l.map Measure.dirac).sum)
    (f : Ω × M → N) (hf : Measurable f) :
    let ν (ω : Ω) := (ζ ω).map (fun p => f (ω, p))
    let κ (n : ℕ) (ω : Ω) := ((ζ ω).restrict (A n)).map (fun p => f (ω, p))
    Measurable ν ∧
      (∀ n, Measurable (κ n)) ∧
      (∀ ω n, ∃ l : List N, κ n ω = (l.map Measure.dirac).sum) ∧
      (∀ ω D, MeasurableSet D → ν ω D = ⨆ n, κ n ω D) := by
  dsimp only
  have hsection (ω : Ω) : Measurable fun p => f (ω, p) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hmeas (n : ℕ) : Measurable fun ω =>
      ((ζ ω).restrict (A n)).map (fun p => f (ω, p)) := by
    let K : Kernel Ω M :=
      ⟨_, measurable_restrict_measure ζ hζ (hA n)⟩
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simp only [Measure.map_apply (hsection _) hD]
    change Measurable fun ω => K ω (Prod.mk ω ⁻¹' (f ⁻¹' D))
    apply Kernel.measurable_kernel_prodMk_left_of_finite (hD.preimage hf)
    intro ω
    obtain ⟨l, hl⟩ := hcount ω n
    change IsFiniteMeasure ((ζ ω).restrict (A n))
    rw [hl]
    exact counting_finite l
  have heval (ω : Ω) (D : Set N) (hD : MeasurableSet D) :
      (ζ ω).map (fun p => f (ω, p)) D =
        ⨆ n, ((ζ ω).restrict (A n)).map (fun p => f (ω, p)) D := by
    simp only [Measure.map_apply (hsection ω) hD]
    conv_lhs => rw [← Measure.restrict_univ (μ := ζ ω), ← hcover]
    exact Measure.restrict_iUnion_apply_eq_iSup hmono.directed_le (hD.preimage (hsection ω))
  refine ⟨?_, hmeas, ?_, heval⟩
  · apply Measure.measurable_of_measurable_coe
    intro D hD
    simp only [heval _ D hD]
    exact Measurable.iSup fun n => (Measure.measurable_coe hD).comp (hmeas n)
  · intro ω n
    obtain ⟨l, hl⟩ := hcount ω n
    exact ⟨l.map (fun p => f (ω, p)), by rw [hl, counting_map _ (hsection ω)]⟩

private theorem counting_zero_iff [MeasurableSingletonClass M] (l : List M)
    {D : Set M} (hD : MeasurableSet D) :
    (l.map Measure.dirac).sum D = 0 ↔
      ∀ p ∈ D, (l.map Measure.dirac).sum {p} = 0 := by
  constructor
  · intro h p hp
    exact measure_mono_null (Set.singleton_subset_iff.mpr hp) h
  · intro h
    induction l with
    | nil => simp
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Measure.add_apply, add_eq_zero] at h ⊢
        refine ⟨?_, ih (fun p hp => (h p hp).2)⟩
        rw [Measure.dirac_apply' _ hD]
        by_cases ha : a ∈ D
        · have hz := (h a ha).1
          rw [Measure.dirac_apply' _ (measurableSet_singleton a)] at hz
          simp at hz
        · exact Set.indicator_of_notMem ha _

private abbrev RainState (Ω X : Type*) := (Ω × ℝ × X) × X

open BGW.ContinuumTrees.RealTree in
/-- Segment avoidance is measurable when singleton masses are detected by a countable
family of measurable finite counting measures. -/
private theorem measurableSet_disjoint_segment_marks {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (ν : Ω → Measure (ℝ≥0 × X)) (κ : ℕ → Ω → Measure (ℝ≥0 × X))
    (hκ : ∀ n, Measurable (κ n))
    (hcount : ∀ ω n, ∃ l : List (ℝ≥0 × X), κ n ω = (l.map Measure.dirac).sum)
    (hatom : ∀ ω p, ν ω {p} = 0 ↔ ∀ n, κ n ω {p} = 0) :
    MeasurableSet {q : (Ω × ℝ × X) × X | Disjoint (segment q.1.2.2 q.2)
      {z | ∃ t : ℝ≥0, (t : ℝ) ≤ q.1.2.1 ∧ ν q.1.1 {(t, z)} ≠ 0}} := by
  let B : Set (RainState Ω X × (ℝ≥0 × X)) := {r |
    (r.2.1 : ℝ) ≤ r.1.1.2.1 ∧ r.2.2 ∈ segment r.1.1.2.2 r.1.2}
  have hB : MeasurableSet B := by
    have hx : Measurable fun r : RainState Ω X × (ℝ≥0 × X) => r.1.1.2.2 := by fun_prop
    have hy : Measurable fun r : RainState Ω X × (ℝ≥0 × X) => r.1.2 := by fun_prop
    have hz : Measurable fun r : RainState Ω X × (ℝ≥0 × X) => r.2.2 := by fun_prop
    have ht : Measurable fun r : RainState Ω X × (ℝ≥0 × X) => (r.2.1 : ℝ) := by fun_prop
    have hs : Measurable fun r : RainState Ω X × (ℝ≥0 × X) => r.1.1.2.1 := by fun_prop
    have hmetric : MeasurableSet {r : RainState Ω X × (ℝ≥0 × X) |
        r.2.2 ∈ segment r.1.1.2.2 r.1.2} := by
      simpa only [mem_segment_iff, Pi.add_apply] using
        measurableSet_eq_fun ((hx.dist hz).add (hz.dist hy)) (hx.dist hy)
    have hB_eq : B = {r : RainState Ω X × (ℝ≥0 × X) | (r.2.1 : ℝ) ≤ r.1.1.2.1} ∩
        {r : RainState Ω X × (ℝ≥0 × X) | r.2.2 ∈ segment r.1.1.2.2 r.1.2} := by
      ext r
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hB_eq]
    exact (measurableSet_le ht hs).inter hmetric
  let K (n : ℕ) : Kernel (RainState Ω X) (ℝ≥0 × X) :=
    ⟨fun q => κ n q.1.1, (hκ n).comp (measurable_fst.comp measurable_fst)⟩
  have hmeas (n : ℕ) : Measurable fun q => K n q (Prod.mk q ⁻¹' B) := by
    apply Kernel.measurable_kernel_prodMk_left_of_finite hB
    intro q
    obtain ⟨l, hl⟩ := hcount q.1.1 n
    change IsFiniteMeasure (κ n q.1.1)
    rw [hl]
    exact counting_finite l
  have htest (q : RainState Ω X) (n : ℕ) :
      K n q (Prod.mk q ⁻¹' B) = 0 ↔ ∀ p ∈ Prod.mk q ⁻¹' B, κ n q.1.1 {p} = 0 := by
    obtain ⟨l, hl⟩ := hcount q.1.1 n
    change κ n q.1.1 (Prod.mk q ⁻¹' B) = 0 ↔ _
    rw [hl]
    exact counting_zero_iff l (measurable_prodMk_left hB)
  convert MeasurableSet.iInter (fun n => (hmeas n) (measurableSet_singleton 0)) using 1
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, htest]
  rw [Set.disjoint_left]
  constructor
  · intro h n p hp
    have hp' : Prod.mk q p ∈ B := hp
    refine (hatom _ p).mp ?_ n
    by_contra hn
    exact h hp'.2 ⟨p.1, hp'.1, hn⟩
  · rintro h z hz ⟨t, ht, hn⟩
    exact hn ((hatom _ _).mpr fun n => h n (t, z) ⟨ht, hz⟩)

end BGW.Fragmentation.SampledCutDistances

namespace BGW.Fragmentation

section Measurability

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Joint membership is measurable for a measurable mark measure with finite point
configurations on a common countable cover. Test for zero marks through time `s` along the
closed segment on each cover set. [KortchemskiThevenin2023]:363--371, BM13:513--546. -/
theorem measurableSet_fullComponent_rainCuts [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ x y : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment x y γ)
    (ξ : Ω → Measure (ℝ≥0 × X)) (hξ : Measurable ξ)
    (A : ℕ → Set (ℝ≥0 × X)) (hA : ∀ n, MeasurableSet (A n))
    (hcover : (⋃ n, A n) = Set.univ)
    (hcount : ∀ ω n, ∃ marks : List (ℝ≥0 × X),
      (ξ ω).restrict (A n) = (marks.map Measure.dirac).sum) :
    MeasurableSet {q : (Ω × ℝ × X) × X |
      q.2 ∈ fullComponent (rainCuts (ξ q.1.1)) q.1.2.1 q.1.2.2} := by
  have hatom (ω : Ω) (p : ℝ≥0 × X) :
      ξ ω {p} = 0 ↔ ∀ n, ((ξ ω).restrict (A n)) {p} = 0 := by
    constructor
    · intro h n
      exact bot_unique (((Measure.restrict_le_self (μ := ξ ω) (s := A n)) {p}).trans_eq h)
    · intro h
      have hp : p ∈ ⋃ n, A n := by simp [hcover]
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      have hzero := h n
      rwa [Measure.restrict_apply (measurableSet_singleton p),
        Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hn)] at hzero
  have hm := SampledCutDistances.measurableSet_disjoint_segment_marks ξ
    (fun n ω => (ξ ω).restrict (A n))
    (fun n => SampledCutDistances.measurable_restrict_measure ξ hξ (hA n)) hcount hatom
  simpa only [mem_fullComponent_iff_disjoint_segment h4 hseg, rainCuts,
    measurableSet_singleton, true_and] using hm

/-- Push coded stick marks to the carrier, preserving their time coordinates. At each outcome
`ω`, the mark map must be a.e. measurable with respect to `ζ ω` for the pushforward
interpretation. On nonzero input without this condition, `Measure.map` returns an arbitrary
Dirac measure. A measurable `locate` suffices at every outcome.
[KortchemskiThevenin2023]:363--367. -/
def codedRainMarks (ζ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
    (locate : Ω × (ℕ × ℝ) → X) (ω : Ω) : Measure (ℝ≥0 × X) :=
  (ζ ω).map fun p => (p.1, locate (ω, p.2))

/-- The coded Poisson rain at a fixed horizon gives a jointly measurable component
relation under a measurable location map. A single almost-sure modification of the entire
coded measure suffices for all times and target pairs. The modification has the canonical
`stickExhaustionCutLaw`, and the decoded mark measure is measurable.
[KortchemskiThevenin2023]:363--367, BM13:513--546. -/
theorem exists_measurableSet_fullComponent_codedRain
    [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : BGW.ContinuumTrees.RealTree.FourPoint X)
    (hseg : ∀ x y : X, ∃ γ, BGW.ContinuumTrees.RealTree.IsSegment x y γ)
    (T : ℝ≥0) (ℓ : ℕ → ℝ) (Q : Measure Ω)
    (ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
    (hξ : BGW.Probability.IsPoissonRandomMeasure Q ξ (stickExhaustionIntensity T ℓ))
    (locate : Ω × (ℕ × ℝ) → X) (hlocate : Measurable locate) :
    ∃ ζ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)),
      ζ =ᵐ[Q] ξ ∧ Measurable ζ ∧ Q.map ζ = stickExhaustionCutLaw T ℓ ∧
        Measurable (codedRainMarks ζ locate) ∧
        MeasurableSet {q : (Ω × ℝ × X) × X |
          q.2 ∈ fullComponent (rainCuts (codedRainMarks ζ locate q.1.1))
            q.1.2.1 q.1.2.2} := by
  have hcount (n : ℕ) := hξ.counting (stickExhaustionPrefix n)
    (measurableSet_stickExhaustionPrefix n) (by
      rw [stickExhaustionIntensity_prefix]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top))
  obtain ⟨ζ, hζeq, hζ, hζcount⟩ :=
    SampledCutDistances.exists_counting_modification Q ξ hξ.measurable _ hcount
  have hmono : Monotone stickExhaustionPrefix := fun _ _ h _ hp =>
    mem_stickExhaustionPrefix.mpr ((mem_stickExhaustionPrefix.mp hp).trans_le h)
  have hcover : (⋃ n, stickExhaustionPrefix n) = Set.univ := by
    ext p
    simp only [Set.mem_iUnion, mem_stickExhaustionPrefix, Set.mem_univ, iff_true]
    exact ⟨p.2.1 + 1, Nat.lt_succ_self _⟩
  let f (r : Ω × (ℝ≥0 × (ℕ × ℝ))) : ℝ≥0 × X := (r.2.1, locate (r.1, r.2.2))
  have hf : Measurable f :=
    (measurable_fst.comp measurable_snd).prodMk
      (hlocate.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  obtain ⟨hm, hκ, hκcount, heval⟩ :=
    SampledCutDistances.measurable_counting_map_cover ζ hζ _
      measurableSet_stickExhaustionPrefix hmono hcover hζcount f hf
  refine ⟨ζ, hζeq, hζ, (Measure.map_congr hζeq).trans
    (map_isPoissonRandomMeasure_stickExhaustion hξ), hm, ?_⟩
  have hsegm := SampledCutDistances.measurableSet_disjoint_segment_marks
    (codedRainMarks ζ locate) _ hκ hκcount (fun ω p => by
      change (ζ ω).map (fun p => f (ω, p)) {p} = 0 ↔ _
      rw [heval ω {p} (measurableSet_singleton p), ENNReal.iSup_eq_zero])
  simpa only [mem_fullComponent_iff_disjoint_segment h4 hseg, rainCuts,
    measurableSet_singleton, true_and] using hsegm

end Measurability

end BGW.Fragmentation
