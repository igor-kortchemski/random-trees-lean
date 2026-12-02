/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.CodedTreeCuts
public import BGW.Fragmentation.SampledCutDistances
public import BGW.ContinuumTrees.LengthMeasure
public import BGW.Fragmentation.BrownianMarkedCutsAuxSlab

import BGW.Fragmentation.BrownianMarkedCutsAux
import BGW.Fragmentation.BrownianMarkedCutsAuxCounts
import BGW.Fragmentation.BrownianMarkedCutsAuxTiling
import BGW.Fragmentation.FiniteCutsAux

/-!
# Coordinate and geometric realizations of one coherent cut rain
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators MeasureTheory

namespace BGW.Fragmentation

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability

/-- A local atom belongs to its unit slabs and, after offset translation, to its strict stick
interior. This excludes both stick endpoints. -/
private def validSlabPoint (ℓ : ℕ → ℝ) (q : RainSlab) (p : ℝ≥0 × ℝ) : Prop :=
  0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
    0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1

/-- Translate a local slab atom to global time, stick and offset coordinates. -/
private def translateSlabPoint (q : RainSlab) (p : ℝ≥0 × ℝ) : ℝ≥0 × (ℕ × ℝ) :=
  (⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
    q.1, (q.2.2 : ℝ) + p.2)

/-- The finite list of valid global atoms contributed by one local slab. -/
private noncomputable def slabCutCoordinates (ℓ : ℕ → ℝ) (q : RainSlab) (c : FiniteSlab) :
    List (ℝ≥0 × (ℕ × ℝ)) :=
  let _ : DecidablePred (validSlabPoint ℓ q) := Classical.decPred _
  ((List.ofFn c.2).filter (validSlabPoint ℓ q)).map (translateSlabPoint q)

/-- One coherent sky rain, before any time restriction. Source: [KortchemskiThevenin2023] lines
363--367. -/
@[no_expose] noncomputable def rainMeasure (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab) :
    Measure (ℝ≥0 × (ℕ × ℝ)) :=
  Measure.sum fun q => ((slabCutCoordinates ℓ q (points q)).map Measure.dirac).sum

private theorem slabCutCoordinates_apply (ℓ : ℕ → ℝ) (q : RainSlab) (c : FiniteSlab)
    (A : Set (ℝ≥0 × (ℕ × ℝ))) (hA : MeasurableSet A) :
    ((slabCutCoordinates ℓ q c).map Measure.dirac).sum A =
      ∑ i : Fin c.1,
        let p := c.2 i
        if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
            0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1 then
          A.indicator (fun _ => (1 : ℝ≥0∞)) (translateSlabPoint q p) else 0 := by
  classical
  have hlist (L : List (ℝ≥0 × ℝ)) :
      ((((L.filter (validSlabPoint ℓ q)).map (translateSlabPoint q)).map
        Measure.dirac).sum) A =
        (L.map fun p => if validSlabPoint ℓ q p then
          A.indicator (fun _ => (1 : ℝ≥0∞)) (translateSlabPoint q p) else 0).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_map, Function.comp_def] at ih
        by_cases ha : validSlabPoint ℓ q a
        · simp [ha, Measure.dirac_apply' _ hA, ih, Function.comp_def, List.map_map]
          rw [Pi.one_def]
        · simp [ha, ih, Function.comp_def, List.map_map]
  rw [slabCutCoordinates, hlist]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  simp only [validSlabPoint]
  apply Finset.sum_congr rfl
  intro i hi
  congr

/-- On a measurable test set, the sky rain counts each valid translated slab atom with its
multiplicity. The explicit sum exposes the private construction through its evaluation only. -/
theorem rainMeasure_apply (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab)
    (A : Set (ℝ≥0 × (ℕ × ℝ))) (hA : MeasurableSet A) :
    rainMeasure ℓ points A =
      ∑' q, ∑ i : Fin (points q).1,
        let p := (points q).2 i
        if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
            0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1 then
          A.indicator (fun _ => (1 : ℝ≥0∞))
            ((⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
              q.1, (q.2.2 : ℝ) + p.2) : ℝ≥0 × (ℕ × ℝ)) else 0 := by
  rw [rainMeasure, Measure.sum_apply _ hA]
  exact tsum_congr fun q => slabCutCoordinates_apply ℓ q (points q) A hA

/-- Restriction of the one rain to `(0,T]`. Source: [KortchemskiThevenin2023] lines 363--366. -/
noncomputable def horizonRainMeasure (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab)
    (T : ℝ≥0) : Measure (ℝ≥0 × (ℕ × ℝ)) :=
  (rainMeasure ℓ points).restrict {p | p.1 ∈ Ioc 0 T}

/-- Measurability of a function on finite configurations reduces to every fixed cardinality. -/
private theorem measurable_from_finiteSlab {Y : Type*} [MeasurableSpace Y]
    {f : FiniteSlab → Y}
    (hf : ∀ n, Measurable (fun x : Fin n → (ℝ≥0 × ℝ) => f ⟨n, x⟩)) :
    Measurable f := by
  intro s hs
  exact MeasurableSpace.measurableSet_iInf.mpr fun n => hf n hs

/-- The cardinality projection on finite configurations is measurable. -/
private theorem measurable_finiteSlab_card : Measurable (fun c : FiniteSlab => c.1) := by
  apply measurable_from_finiteSlab
  intro n
  exact measurable_const

/-- Extend a finite configuration by the zero atom, without changing its old entries. -/
private def extendFiniteSlab (n : ℕ) (c : FiniteSlab) (i : Fin n) : ℝ≥0 × ℝ :=
  if h : (i : ℕ) < c.1 then c.2 ⟨i, h⟩ else 0

/-- The extended coordinates are measurable. -/
private theorem measurable_extendFiniteSlab (n : ℕ) (i : Fin n) :
    Measurable (fun c : FiniteSlab => extendFiniteSlab n c i) := by
  apply measurable_from_finiteSlab
  intro m
  by_cases hi : (i : ℕ) < m
  · simp only [extendFiniteSlab, hi, dite_true]
    exact measurable_pi_apply (⟨i, hi⟩ : Fin m)
  · simp only [extendFiniteSlab, hi, dite_false]
    exact measurable_const

/-- The sky rain is jointly measurable in the length array and the slab configurations. -/
theorem measurable_rainMeasure_joint :
    Measurable fun q : (ℕ → ℝ) × (RainSlab → FiniteSlab) => rainMeasure q.1 q.2 := by
  classical
  have hcontrib (slab : RainSlab) : Measurable fun z : (ℕ → ℝ) × FiniteSlab =>
      ((slabCutCoordinates z.1 slab z.2).map Measure.dirac).sum := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have hextend (z : (ℕ → ℝ) × FiniteSlab) :
        (∑ i : Fin z.2.1,
          let p := z.2.2 i
          if validSlabPoint z.1 slab p then
            A.indicator (fun _ => (1 : ℝ≥0∞)) (translateSlabPoint slab p) else 0) =
        ∑' n : ℕ, if z.2.1 = n then
          ∑ i : Fin n, if validSlabPoint z.1 slab (extendFiniteSlab n z.2 i) then
            A.indicator (fun _ => (1 : ℝ≥0∞))
              (translateSlabPoint slab (extendFiniteSlab n z.2 i)) else 0 else 0 := by
      symm
      rw [tsum_eq_single z.2.1]
      · simp only [↓reduceIte]
        apply Finset.sum_congr rfl
        intro i hi
        simp [extendFiniteSlab, i.isLt]
      · intro n hn
        simp [Ne.symm hn]
    have heval : (fun z : (ℕ → ℝ) × FiniteSlab =>
        ((slabCutCoordinates z.1 slab z.2).map Measure.dirac).sum A) =
        (fun z : (ℕ → ℝ) × FiniteSlab => ∑ i : Fin z.2.1,
          let p := z.2.2 i
          if validSlabPoint z.1 slab p then
            A.indicator (fun _ => (1 : ℝ≥0∞)) (translateSlabPoint slab p) else 0) := by
      funext z
      rw [slabCutCoordinates_apply z.1 slab z.2 A hA]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [validSlabPoint]
      congr
    rw [heval]
    simp_rw [hextend]
    apply Measurable.tsum
    intro n
    apply Measurable.ite
    · exact ((measurable_finiteSlab_card.comp measurable_snd).eq_const n).setOf
    · apply Finset.measurable_sum
      intro i hi
      let point : ((ℕ → ℝ) × FiniteSlab) → (ℝ≥0 × ℝ) := fun z =>
        extendFiniteSlab n z.2 i
      have hpoint : Measurable point := (measurable_extendFiniteSlab n i).comp measurable_snd
      have hvalid : Measurable (fun z : (ℕ → ℝ) × FiniteSlab =>
          validSlabPoint z.1 slab (point z)) := by
        unfold validSlabPoint
        fun_prop
      apply Measurable.ite hvalid.setOf
      · have htrans : Measurable (fun z : (ℕ → ℝ) × FiniteSlab =>
            translateSlabPoint slab (point z)) := by
          exact (Measurable.subtype_mk (measurable_const.add
            (measurable_subtype_coe.comp hpoint.fst))).prodMk
              (measurable_const.prodMk (measurable_const.add
                hpoint.snd))
        have hset : MeasurableSet {z : (ℕ → ℝ) × FiniteSlab |
            translateSlabPoint slab (point z) ∈ A} := hA.preimage htrans
        simpa only [Set.indicator, mem_ofPred_eq] using
          (Measurable.ite hset measurable_const measurable_const :
            Measurable fun z : (ℕ → ℝ) × FiniteSlab =>
              if translateSlabPoint slab (point z) ∈ A then (1 : ℝ≥0∞) else 0)
      · exact measurable_const
    · exact measurable_const
  have hlift : Measurable (fun z : (ℕ → ℝ) × (RainSlab → FiniteSlab) =>
      fun slab => ((slabCutCoordinates z.1 slab (z.2 slab)).map Measure.dirac).sum) := by
    apply measurable_pi_iff.mpr
    intro slab
    exact (hcontrib slab).comp
      (measurable_fst.prodMk ((measurable_pi_apply slab).comp measurable_snd))
  have hsum :
      Measurable (fun m : RainSlab → Measure (ℝ≥0 × (ℕ × ℝ)) => Measure.sum m) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.sum_apply _ hA]
    exact Measurable.tsum fun slab => (Measure.measurable_coe hA).comp (measurable_pi_apply slab)
  exact hsum.comp hlift

/-- The coherent sky-rain construction is measurable on the fixed slab coordinates. -/
theorem measurable_rainMeasure (ℓ : ℕ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (points : Ω → RainSlab → FiniteSlab)
    (hpoints : ∀ q, Measurable (fun ω => points ω q)) :
    Measurable (fun ω => rainMeasure ℓ (points ω)) := by
  have hpi : Measurable points := measurable_pi_iff.mpr hpoints
  exact measurable_rainMeasure_joint.comp (measurable_const.prodMk hpi)

private def localClip (ℓ : ℕ → ℝ) (q : RainSlab) : Set (ℝ≥0 × ℝ) :=
  Ioc 0 1 ×ˢ (Ioo 0 1 ∩ (fun u : ℝ => (q.2.2 : ℝ) + u) ⁻¹' Ioo 0 (ℓ q.1))

private theorem measurableSet_localClip (ℓ : ℕ → ℝ) (q : RainSlab) :
    MeasurableSet (localClip ℓ q) :=
  measurableSet_Ioc.prod (measurableSet_Ioo.inter (measurableSet_Ioo.preimage (by fun_prop)))

private theorem measurable_translateSlabPoint (q : RainSlab) :
    Measurable (translateSlabPoint q) := by
  change Measurable (fun p : ℝ≥0 × ℝ =>
    ((q.2.1 : ℝ≥0) + p.1, q.1, (q.2.2 : ℝ) + p.2))
  fun_prop

private theorem restrict_slabIntensity (ℓ : ℕ → ℝ) (q : RainSlab) :
    slabIntensity.restrict (localClip ℓ q) =
      slabIntensity.restrict
        (univ ×ˢ ((fun u : ℝ => (q.2.2 : ℝ) + u) ⁻¹' Ioo 0 (ℓ q.1))) := by
  let _ : SigmaFinite lebNN := MarkedPoissonCuts.sigmaFinite_time
  rw [localClip, slabIntensity, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioc, inter_self,
    Measure.restrict_restrict (measurableSet_Ioo.inter
      (measurableSet_Ioo.preimage (by fun_prop))),
    Measure.restrict_restrict (measurableSet_Ioo.preimage (by fun_prop))]
  congr 2
  ext u
  simp [and_left_comm, and_comm]

private theorem slab_map_eq_list (ℓ : ℕ → ℝ) (q : RainSlab) (c : FiniteSlab) :
    ((MarkedPoissonCuts.finiteSlabMeasure c).restrict (localClip ℓ q)).map (translateSlabPoint q) =
      ((slabCutCoordinates ℓ q c).map Measure.dirac).sum := by
  classical
  rw [MarkedPoissonCuts.finiteSlabMeasure, MarkedPoissonCuts.restrict_list_dirac_eq _ (measurableSet_localClip ℓ q)]
  have heq : (fun p => decide (p ∈ localClip ℓ q)) =
      (fun p => decide (validSlabPoint ℓ q p)) := by
    funext p
    simp only [decide_eq_decide]
    change (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 < 1) ∧
        (0 < (q.2.2 : ℝ) + p.2 ∧ (q.2.2 : ℝ) + p.2 < ℓ q.1) ↔ _
    unfold validSlabPoint
    tauto
  rw [heq, slabCutCoordinates]
  generalize (List.ofFn c.2).filter (fun p => decide (validSlabPoint ℓ q p)) = L
  induction L with
  | nil => simp
  | cons p L ih =>
      simp only [List.map_cons, List.sum_cons,
        Measure.map_add _ _ (measurable_translateSlabPoint q),
        Measure.map_dirac' (measurable_translateSlabPoint q), ih]

private theorem coordinateRain_version {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℓ : ℕ → ℝ) (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hindep : iIndepFun (fun q ω => points ω q) P) :
    ∃ ζ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)),
      IsPoissonRandomMeasure P ζ (MarkedPoissonCuts.coordinateIntensity ℓ) ∧
      ζ =ᵐ[P] fun ω => rainMeasure ℓ (points ω) := by
  let F (q : RainSlab) (μ : Measure (ℝ≥0 × ℝ)) :=
    (μ.restrict (localClip ℓ q)).map (translateSlabPoint q)
  have hF (q : RainSlab) : Measurable (F q) := by
    apply (Measure.measurable_map _ (measurable_translateSlabPoint q)).comp
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter (measurableSet_localClip ℓ q))
  have hiξ : iIndepFun (fun q ω => ξ ω q) P := by
    apply (hindep.comp (fun _ => MarkedPoissonCuts.finiteSlabMeasure)
      (fun _ => MarkedPoissonCuts.measurable_finiteSlabMeasure)).congr
    intro q
    filter_upwards [hrepr q] with ω hω
    exact hω.symm
  let η (q : RainSlab) := F q slabIntensity
  have hη : MarkedPoissonCuts.coordinateIntensity ℓ = Measure.sum η := by
    rw [MarkedPoissonCuts.coordinateIntensity_eq_sum]
    congr 1
    funext q
    change _ = (slabIntensity.restrict (localClip ℓ q)).map (translateSlabPoint q)
    rw [restrict_slabIntensity]
    rfl
  have hlocal (q : RainSlab) : IsPoissonRandomMeasure P (fun ω => F q (ξ ω q)) (η q) :=
    MarkedPoissonCuts.prm_map ((hξ q).restrict (measurableSet_localClip ℓ q))
      (translateSlabPoint q) (measurable_translateSlabPoint q)
  let e : ℕ ≃ RainSlab := (Denumerable.eqv RainSlab).symm
  have hi : iIndepFun (fun q ω => F q (ξ ω q)) P := hiξ.comp F hF
  refine ⟨fun ω => Measure.sum (fun q => F q (ξ ω q)), ?_, ?_⟩
  · have hs := MarkedPoissonCuts.independent_sum_prm (fun i => hlocal (e i)) (hi.precomp e.injective)
    rw [hη]
    convert hs using 1
    · funext ω
      exact (Measure.sum_comp_equiv e (fun q => F q (ξ ω q))).symm
    · exact (Measure.sum_comp_equiv e η).symm
  · filter_upwards [ae_all_iff.mpr hrepr] with ω hω
    unfold rainMeasure
    congr 1
    funext q
    rw [hω q]
    exact slab_map_eq_list ℓ q (points ω q)

/-- For fixed lengths, independent finite slabs superpose to the unit length-time PRM at every
horizon. Source: [KortchemskiThevenin2023] lines 356 and 363--366. -/
theorem horizonRain_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℓ : ℕ → ℝ) (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hindep : iIndepFun (fun q ω => points ω q) P) (T : ℝ≥0) :
    IsPoissonRandomMeasure P (fun ω => horizonRainMeasure ℓ (points ω) T)
      (stickExhaustionIntensity T ℓ) := by
  obtain ⟨ζ, hζ, hEq⟩ := coordinateRain_version P ℓ points ξ hξ hrepr hindep
  have hTime : MeasurableSet {p : ℝ≥0 × (ℕ × ℝ) | p.1 ∈ Ioc 0 T} :=
    measurableSet_Ioc.preimage measurable_fst
  have hPrm := hζ.restrict hTime
  rw [MarkedPoissonCuts.coordinateIntensity_restrict] at hPrm
  have hMeas : Measurable (fun ω => horizonRainMeasure ℓ (points ω) T) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [horizonRainMeasure, Measure.restrict_apply hA]
    exact (Measure.measurable_coe (hA.inter hTime)).comp
      (measurable_rainMeasure ℓ points hpoints)
  exact MarkedPoissonCuts.prm_congr_ae hPrm _ hMeas (hEq.mono fun ω h => by
    change ζ ω = rainMeasure ℓ (points ω) at h
    rw [horizonRainMeasure, ← h])

/-- Restriction to a horizon has the canonical law for fixed lengths.
The law requires only almost-everywhere agreement with the measurable slab measures.
Source: [KortchemskiThevenin2023] lines 363--366. -/
theorem horizonRain_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ℓ : ℕ → ℝ) (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hindep : iIndepFun (fun q ω => points ω q) P) (T : ℝ≥0) :
    P.map (fun ω => horizonRainMeasure ℓ (points ω) T) = stickExhaustionCutLaw T ℓ := by
  obtain ⟨ζ, hζ, hEq⟩ := coordinateRain_version P ℓ points ξ hξ hrepr hindep
  have hTime : MeasurableSet {p : ℝ≥0 × (ℕ × ℝ) | p.1 ∈ Ioc 0 T} :=
    measurableSet_Ioc.preimage measurable_fst
  have hPrm := hζ.restrict hTime
  rw [MarkedPoissonCuts.coordinateIntensity_restrict] at hPrm
  refine (Measure.map_congr (hEq.mono fun ω h => ?_)).trans
    (map_isPoissonRandomMeasure_stickExhaustion hPrm)
  rw [horizonRainMeasure, h]

/-- The zero-horizon restricted rain is empty, even for unbounded stick lengths. -/
theorem horizonRainMeasure_zero (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab) :
    horizonRainMeasure ℓ points 0 = 0 := by
  change (rainMeasure ℓ points).restrict {p | p.1 ∈ Ioc 0 0} = 0
  convert Measure.restrict_empty (μ := rainMeasure ℓ points)
  ext p
  simp only [mem_Ioc, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun h => (not_lt_of_ge h.2) h.1

/-- Nested horizons are restrictions of one and the same coherent rain. -/
theorem horizonRainMeasure_mono (ℓ : ℕ → ℝ) (points : RainSlab → FiniteSlab)
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂) :
    horizonRainMeasure ℓ points T₁ =
      (horizonRainMeasure ℓ points T₂).restrict {p | p.1 ∈ Ioc 0 T₁} := by
  unfold horizonRainMeasure
  rw [Measure.restrict_restrict]
  · congr 1
    ext p
    simp only [mem_Ioc, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      have hle : p.1 ≤ T₂ := h.2.trans hT
      aesop
    · intro h
      aesop
  · exact measurableSet_Ioc.preimage measurable_fst

/-- Realize a valid offset on stick `k` by the existing finite-span cut point.
The junk value at an invalid offset is the root and is fenced by `validSlabPoint`. -/
noncomputable def realizedCutPoint {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (k : ℕ) (u : ℝ) : X :=
  if hu : 0 < u ∧ u < sampledStickSequence x k then
    FiniteCuts.cutPoint h4 hseg (fun i : Fin (k + 2) => x i)
      (⟨u, hu.1, hu.2⟩ : FiniteCuts.StickCut
        (distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i)) (Fin.last k))
  else x 0

/-- The realized location map is measurable on a second-countable Borel carrier, although the
implementation uses only the Borel structure. -/
@[nolint unusedArguments]
theorem measurable_realizedCutPoint {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Measurable (fun p : ℕ × ℝ => realizedCutPoint h4 hseg x p.1 p.2) := by
  simpa only [realizedCutPoint, sampledStickSequence_eq_dist_spanProjection h4 hseg x] using
    (MarkedPoissonCuts.measurable_cutPoint_if_valid h4 hseg x)

/-- A valid realized cut lies on its stick segment, at its prescribed offset from the new
sample. This uses the finite cut-point construction. -/
theorem realizedCutPoint_mem_segment {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (k : ℕ) {u : ℝ} (hu : 0 < u ∧ u < sampledStickSequence x k) :
    realizedCutPoint h4 hseg x k u ∈
        RealTree.segment
          (spanProjection h4 hseg
            (prefixSample (fun i : Fin (k + 2) => x i) (Fin.last k)) (x (k + 1)))
          (x (k + 1)) ∧
      dist (x (k + 1)) (realizedCutPoint h4 hseg x k u) = u := by
  simp only [realizedCutPoint, hu]
  exact ⟨FiniteCuts.cutPoint_mem_segment h4 hseg _ _, by
    simpa using FiniteCuts.dist_newSample_cutPoint h4 hseg
      (fun i : Fin (k + 2) => x i)
      (⟨u, hu.1, hu.2⟩ : FiniteCuts.StickCut
        (distanceMatrix (k + 2) (fun i : Fin (k + 2) => x i)) (Fin.last k))⟩

/-- The full geometric cut set at a real time horizon. Source: [KortchemskiThevenin2023] lines
363--367. -/
@[no_expose] noncomputable def geometricRain {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) (T : ℝ) : Set X :=
  {z | ∃ q, ∃ p ∈ slabCutCoordinates (sampledStickSequence x) q (points q),
    (p.1 : ℝ) ≤ T ∧ z = realizedCutPoint h4 hseg x p.2.1 p.2.2}

/-- Geometric horizons cohere by inclusion on every outcome. Source: [KortchemskiThevenin2023] lines
363--366. -/
theorem geometricRain_mono {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) : Monotone (geometricRain h4 hseg x points) := by
  intro s t hst z hz
  obtain ⟨q, p, hp, hps, rfl⟩ := hz
  exact ⟨q, p, hp, hps.trans hst, rfl⟩

/-- No geometric cut occurs at time zero. Source: [KortchemskiThevenin2023] lines 363--366. -/
theorem geometricRain_zero {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) : geometricRain h4 hseg x points 0 = ∅ := by
  classical
  ext z
  simp only [geometricRain, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨q, p, hp, hp0, rfl⟩
  have hp' : p ∈ ((List.ofFn (points q).2).filter
      (validSlabPoint (sampledStickSequence x) q)).map (translateSlabPoint q) := by
    simpa only [slabCutCoordinates] using hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp'
  have hvalid : validSlabPoint (sampledStickSequence x) q a :=
    of_decide_eq_true (List.mem_filter.mp ha).2
  change (q.2.1 : ℝ) + a.1 ≤ 0 at hp0
  have hnonneg : 0 ≤ (q.2.1 : ℝ) := Nat.cast_nonneg _
  have hpos : 0 < (a.1 : ℝ) := by exact_mod_cast hvalid.1
  linarith

/-- The time-indexed measure of geometric cuts, using the same slab coordinates.
Each coordinate rain is supported on countably many measurable singletons, so the location map
is a.e. measurable there. On a second-countable Borel metric carrier it is measurable. -/
@[no_expose] noncomputable def geometricRainMeasure {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) : Measure (ℝ≥0 × X) :=
  (rainMeasure (sampledStickSequence x) points).map
    (fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2))

/-- Geometric marks are the time-preserving pushforward of the coherent coordinate rain. -/
theorem geometricRainMeasure_eq_map {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) :
    geometricRainMeasure h4 hseg x points =
      (rainMeasure (sampledStickSequence x) points).map
        (fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)) := by
  rfl

/-- For a fixed tree, the geometric rain depends measurably on measurable slab coordinates. -/
theorem measurable_geometricRainMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : Ω → RainSlab → FiniteSlab) (hpoints : ∀ q, Measurable (fun ω => points ω q)) :
    Measurable (fun ω => geometricRainMeasure h4 hseg x (points ω)) := by
  let f : ℝ≥0 × (ℕ × ℝ) → ℝ≥0 × X := fun p =>
    (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_realizedCutPoint h4 hseg x).comp measurable_snd)
  rw [show (fun ω => geometricRainMeasure h4 hseg x (points ω)) =
    (fun ω => (rainMeasure (sampledStickSequence x) (points ω)).map f) from
      funext fun ω => geometricRainMeasure_eq_map h4 hseg x (points ω)]
  exact (Measure.measurable_map _ hf).comp (measurable_rainMeasure _ points hpoints)

/-- The geometric rain is the sum of its explicitly mapped finite slab lists. -/
private theorem geometricRainMeasure_eq_sum_lists {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) :
    geometricRainMeasure h4 hseg x points = Measure.sum fun q =>
      (((slabCutCoordinates (sampledStickSequence x) q (points q)).map fun p =>
        (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)).map Measure.dirac).sum := by
  let f : ℝ≥0 × (ℕ × ℝ) → ℝ≥0 × X := fun p =>
    (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_realizedCutPoint h4 hseg x).comp measurable_snd)
  change ((Measure.sum fun q => ((slabCutCoordinates (sampledStickSequence x) q
    (points q)).map Measure.dirac).sum).map f) = _
  rw [Measure.map_sum hf.aemeasurable]
  congr 1
  funext q
  generalize slabCutCoordinates (sampledStickSequence x) q (points q) = L
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, Measure.map_add _ _ hf,
        Measure.map_dirac' hf, ih, f]

/-- On a measurable test set, geometric rain counts realized valid atoms with multiplicity. -/
theorem geometricRainMeasure_apply {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) (A : Set (ℝ≥0 × X)) (hA : MeasurableSet A) :
    geometricRainMeasure h4 hseg x points A =
      ∑' q, ∑ i : Fin (points q).1,
        let p := (points q).2 i
        if 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 < p.2 ∧ p.2 < 1 ∧
            0 < (q.2.2 : ℝ) + p.2 ∧
            (q.2.2 : ℝ) + p.2 < sampledStickSequence x q.1 then
          A.indicator (fun _ => (1 : ℝ≥0∞))
            ((⟨(q.2.1 : ℝ) + p.1, add_nonneg (Nat.cast_nonneg _) p.1.2⟩,
              realizedCutPoint h4 hseg x q.1 ((q.2.2 : ℝ) + p.2)) : ℝ≥0 × X)
        else 0 := by
  classical
  rw [geometricRainMeasure_eq_sum_lists, Measure.sum_apply _ hA]
  apply tsum_congr
  intro q
  have hlist (L : List (ℝ≥0 × (ℕ × ℝ))) :
      (((L.map fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)).map
        Measure.dirac).sum) A =
        (L.map fun p => A.indicator (fun _ => (1 : ℝ≥0∞))
          (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
        simp only [List.map_map, Function.comp_def] at ih
        simp [Measure.dirac_apply' _ hA, ih, List.map_map, Function.comp_def]
        rw [Pi.one_def]
  have hfilter (L : List (ℝ≥0 × ℝ)) :
      (((L.filter (validSlabPoint (sampledStickSequence x) q)).map fun p =>
        A.indicator (fun _ => (1 : ℝ≥0∞))
          ((translateSlabPoint q p).1,
            realizedCutPoint h4 hseg x (translateSlabPoint q p).2.1
              (translateSlabPoint q p).2.2)).sum) =
      (L.map fun p => if validSlabPoint (sampledStickSequence x) q p then
        A.indicator (fun _ => (1 : ℝ≥0∞))
          ((translateSlabPoint q p).1,
            realizedCutPoint h4 hseg x (translateSlabPoint q p).2.1
              (translateSlabPoint q p).2.2) else 0).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
        by_cases ha : validSlabPoint (sampledStickSequence x) q a <;> simp [ha, ih]
  rw [hlist]
  rw [slabCutCoordinates]
  rw [List.map_map, Function.comp_def, hfilter]
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [validSlabPoint, translateSlabPoint, Function.comp_apply]
  congr

private def prefixSpan {X : Type*} [MetricSpace X] (x : ℕ → X) (k : ℕ) : Set X :=
  span (fun i : Fin (k + 1) => x i)

private noncomputable def attachment {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) : X :=
  spanProjection h4 hseg (fun i : Fin (k + 1) => x i) (x (k + 1))

private noncomputable def stickInterior {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) : Set X :=
  RealTree.openSegment (attachment h4 hseg x k) (x (k + 1))

private theorem prefixSpan_mono {X : Type*} [MetricSpace X] (x : ℕ → X) :
    Monotone (prefixSpan x) := by
  intro i j hij
  simpa only [prefixSpan, span] using
    (show (⋃ a : Fin (i + 1), ⋃ b : Fin (i + 1),
          RealTree.segment (x a) (x b)) ⊆
        ⋃ a : Fin (j + 1), ⋃ b : Fin (j + 1), RealTree.segment (x a) (x b) from by
      intro z hz
      obtain ⟨a, ha⟩ := mem_iUnion.mp hz
      obtain ⟨b, hb⟩ := mem_iUnion.mp ha
      exact mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hij) a)
        (mem_iUnion_of_mem (Fin.castLE (Nat.succ_le_succ hij) b) hb))

private theorem stickInterior_disjoint {X : Type*} [MetricSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Pairwise (Function.onFun Disjoint (stickInterior h4 hseg x)) := by
  suffices h : ∀ i j : ℕ, i < j → Disjoint (stickInterior h4 hseg x i)
      (stickInterior h4 hseg x j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h i j hlt
    · exact (h j i hlt).symm
  intro i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hi : z ∈ prefixSpan x (i + 1) := by
    rw [prefixSpan, sampledSpan_succ h4 hseg x i]
    exact Or.inr (mem_openSegment_iff.mp hzi).1
  have hj : z ∈ prefixSpan x j := prefixSpan_mono x hij hi
  obtain ⟨hsegz, hne, _⟩ := mem_openSegment_iff.mp hzj
  have hmin := dist_spanProjection_le h4 hseg (fun i : Fin (j + 1) => x i) (x (j + 1)) hj
  change dist (x (j + 1)) (attachment h4 hseg x j) ≤ dist (x (j + 1)) z at hmin
  rw [mem_segment_iff, dist_comm z (x (j + 1)),
    dist_comm (attachment h4 hseg x j) (x (j + 1))] at hsegz
  linarith [dist_pos.mpr (Ne.symm hne)]

private theorem realized_mem_stickInterior {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (k : ℕ) {u : ℝ} (hu : 0 < u ∧ u < sampledStickSequence x k) :
    realizedCutPoint h4 hseg x k u ∈ stickInterior h4 hseg x k := by
  obtain ⟨hm, hd⟩ := realizedCutPoint_mem_segment h4 hseg x k hu
  refine mem_openSegment_iff.mpr ⟨hm, ?_, ?_⟩
  · intro h
    have hlen : dist (x (k + 1)) (attachment h4 hseg x k) = sampledStickSequence x k :=
      (sampledStickSequence_eq_dist_spanProjection h4 hseg x k).symm
    rw [h, hlen] at hd
    exact (ne_of_lt hu.2) hd.symm
  · intro h
    rw [h, dist_self] at hd
    exact (ne_of_gt hu.1) hd.symm

private theorem restrict_sum_dirac_lists {I M : Type*} [MeasurableSpace M] (L : I → List M)
    {A : Set M} (hA : MeasurableSet A) (s : Finset I)
    (hs : ∀ i, i ∉ s → ∀ p ∈ L i, p ∉ A) :
    ∃ marks : List M, (Measure.sum (fun i => ((L i).map Measure.dirac).sum)).restrict A =
      (marks.map Measure.dirac).sum := by
  classical
  let K (i : I) := (L i).filter (fun p => decide (p ∈ A))
  rw [Measure.restrict_sum _ hA]
  simp_rw [MarkedPoissonCuts.restrict_list_dirac_eq _ hA]
  change ∃ marks : List M, Measure.sum (fun i => ((K i).map Measure.dirac).sum) =
    (marks.map Measure.dirac).sum
  obtain ⟨marks, hmarks⟩ := MarkedPoissonCuts.exists_list_dirac_sum_finset s K
  refine ⟨marks, ?_⟩
  rw [hmarks]
  apply Measure.ext
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.coe_finsetSum, Finset.sum_apply]
  apply tsum_eq_sum
  intro i hi
  have hnil : K i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact hs i hi p (List.mem_filter.mp hp).1 (of_decide_eq_true (List.mem_filter.mp hp).2)
  simp [hnil]

/-- One sure measurable cover uses bounded times on each individual stick interior, together
with the complement of all these interiors. On every piece, every geometric rain is a finite
mark list, independently of the slab configurations. -/
theorem exists_measurableCover_finite_geometricRainMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    ∃ A : ℕ → Set (ℝ≥0 × X), (∀ n, MeasurableSet (A n)) ∧ (⋃ n, A n) = univ ∧
      ∀ (points : RainSlab → FiniteSlab) n, ∃ marks : List (ℝ≥0 × X),
        (geometricRainMeasure h4 hseg x points).restrict (A n) =
          (marks.map Measure.dirac).sum := by
  classical
  let S := stickInterior h4 hseg x
  have hmS (k : ℕ) : MeasurableSet (S k) := measurableSet_openSegment _ _
  let A : ℕ → Set (ℝ≥0 × X)
    | 0 => univ ×ˢ (⋃ k, S k)ᶜ
    | n + 1 => Iic (n.unpair.1 : ℝ≥0) ×ˢ S n.unpair.2
  have hA (n : ℕ) : MeasurableSet (A n) := by
    cases n with
    | zero => exact MeasurableSet.univ.prod (MeasurableSet.iUnion hmS).compl
    | succ n => exact measurableSet_Iic.prod (hmS n.unpair.2)
  refine ⟨A, hA, ?_, ?_⟩
  · refine eq_univ_iff_forall.mpr fun p => ?_
    by_cases h : p.2 ∈ ⋃ k, S k
    · obtain ⟨k, hk⟩ := mem_iUnion.mp h
      obtain ⟨t, ht⟩ := exists_nat_gt p.1
      refine mem_iUnion_of_mem (Nat.pair t k + 1) ?_
      simpa only [A, Nat.unpair_pair] using
        (show p ∈ Iic (t : ℝ≥0) ×ˢ S k from ⟨ht.le, hk⟩)
    · exact mem_iUnion_of_mem 0 ⟨mem_univ _, h⟩
  intro points n
  let L (q : RainSlab) := (slabCutCoordinates (sampledStickSequence x) q (points q)).map
    (fun p => (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2))
  have hl (q : RainSlab) {p : ℝ≥0 × X} (hp : p ∈ L q) :
      p.2 ∈ S q.1 ∧ (q.2.1 : ℝ) ≤ p.1 ∧ (q.2.2 : ℝ) < sampledStickSequence x q.1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    rw [slabCutCoordinates] at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hv : validSlabPoint (sampledStickSequence x) q b :=
      of_decide_eq_true (List.mem_filter.mp hb).2
    exact ⟨realized_mem_stickInterior h4 hseg x _ ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩,
      le_add_of_nonneg_right b.1.2, lt_of_lt_of_le' hv.2.2.2.2.2
        (le_add_of_nonneg_right hv.2.2.1.le)⟩
  rw [geometricRainMeasure_eq_sum_lists]
  cases n with
  | zero =>
    apply restrict_sum_dirac_lists L (hA 0) ∅
    intro q _ p hp hmem
    exact hmem.2 (mem_iUnion_of_mem q.1 (hl q hp).1)
  | succ n =>
    let t := n.unpair.1
    let k := n.unpair.2
    obtain ⟨r, hr⟩ := exists_nat_gt (sampledStickSequence x k)
    apply restrict_sum_dirac_lists L (hA (n + 1))
      ({k} ×ˢ (Finset.range (t + 1) ×ˢ Finset.range r))
    intro q hq p hp hmem
    obtain ⟨hsp, htime, hoff⟩ := hl q hp
    have hk : q.1 = k := by
      by_contra hne
      exact Set.disjoint_left.mp (stickInterior_disjoint h4 hseg x hne) hsp hmem.2
    have ht : q.2.1 ≤ t := by
      have ht' : (p.1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hmem.1
      exact_mod_cast htime.trans ht'
    have ho : q.2.2 < r := by
      rw [hk] at hoff
      exact_mod_cast hoff.trans hr
    apply hq
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hk, Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht), Finset.mem_range.mpr ho⟩⟩

/-- A countable sum of finite Dirac lists charges a measurable set iff a listed atom
belongs to it. -/
private theorem sum_list_dirac_ne_zero_iff {ι M : Type*}
    [MeasurableSpace M] (marks : ι → List M) {B : Set M} (hB : MeasurableSet B) :
    (Measure.sum fun i => ((marks i).map Measure.dirac).sum) B ≠ 0 ↔
      ∃ i, ∃ a ∈ marks i, a ∈ B := by
  have hlist (L : List M) : ((L.map Measure.dirac).sum) B ≠ 0 ↔ ∃ a ∈ L, a ∈ B := by
    induction L with
    | nil => simp
    | cons a L ih =>
        by_cases ha : a ∈ B <;>
          simp [Measure.add_apply, Measure.dirac_apply' _ hB, ha, ih]
  rw [Measure.sum_apply _ hB]
  constructor
  · intro h
    by_contra hn
    have hn' : ∀ i a, a ∈ marks i → a ∉ B := by
      intro i a ha haB
      exact hn ⟨i, a, ha, haB⟩
    apply h
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    apply not_ne_iff.mp
    rw [hlist]
    exact fun ⟨a, ha, haB⟩ => hn' i a ha haB
  · rintro ⟨i, a, ha, haB⟩ hi
    have hzero : ((marks i).map Measure.dirac).sum B = 0 := ENNReal.tsum_eq_zero.mp hi i
    exact (hlist (marks i)).mpr ⟨a, ha, haB⟩ hzero

/-- The geometric cut set is the cumulative atom set of the same mark measure.
The real horizon allows the empty negative-time case. [KortchemskiThevenin2023]:363--367,
BM13:521--531. -/
theorem geometricRain_eq_rainCuts {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) :
    geometricRain h4 hseg x points = rainCuts (geometricRainMeasure h4 hseg x points) := by
  ext T z
  simp only [rainCuts, mem_ofPred_eq, measurableSet_singleton, true_and, geometricRain]
  constructor
  · rintro ⟨q, p, hp, hpT, rfl⟩
    refine ⟨p.1, hpT, ?_⟩
    rw [geometricRainMeasure_eq_sum_lists,
      sum_list_dirac_ne_zero_iff _ (measurableSet_singleton _)]
    exact ⟨q, (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2),
      List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨t, htT, ht⟩
    rw [geometricRainMeasure_eq_sum_lists,
      sum_list_dirac_ne_zero_iff _ (measurableSet_singleton _)] at ht
    obtain ⟨q, a, ha, hpa⟩ := ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hpq : (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2) = (t, z) := by
      simpa only [mem_singleton_iff] using hpa
    have ht : p.1 = t := congrArg Prod.fst hpq
    have hz : realizedCutPoint h4 hseg x p.2.1 p.2.2 = z := congrArg Prod.snd hpq
    subst t
    subst z
    exact ⟨q, p, hp, htT, rfl⟩

/-- A point is deleted through time `T` exactly when its time strip has positive count.
The strip includes its right endpoint. [KortchemskiThevenin2023]:363--367, BM13:521--531. -/
theorem mem_geometricRain_iff {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (points : RainSlab → FiniteSlab) (T : ℝ) (z : X) :
    z ∈ geometricRain h4 hseg x points T ↔
      geometricRainMeasure h4 hseg x points {p | (p.1 : ℝ) ≤ T ∧ p.2 = z} ≠ 0 := by
  have ht : Measurable (fun p : ℝ≥0 × X => (p.1 : ℝ)) := by fun_prop
  have hB : MeasurableSet {p : ℝ≥0 × X | (p.1 : ℝ) ≤ T ∧ p.2 = z} :=
    (measurableSet_le ht measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  rw [geometricRainMeasure_eq_sum_lists, sum_list_dirac_ne_zero_iff _ hB]
  constructor
  · rintro ⟨q, p, hp, hpT, rfl⟩
    exact ⟨q, (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2),
      List.mem_map.mpr ⟨p, hp, rfl⟩, hpT, rfl⟩
  · rintro ⟨q, a, ha, haT, haz⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ⟨q, p, hp, haT, haz.symm⟩

private theorem map_stickOffset {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (k : ℕ) :
    (volume.restrict (Ioo 0 (sampledStickSequence x k))).map (realizedCutPoint h4 hseg x k) =
      (lengthMeasure X).restrict (stickInterior h4 hseg x k) := by
  let a := attachment h4 hseg x k
  let z := x (k + 1)
  let L := sampledStickSequence x k
  let f := realizedCutPoint h4 hseg x k
  let U := Ioo 0 L
  let V := stickInterior h4 hseg x k
  obtain ⟨γ, hγ⟩ := hseg z a
  have hL : L = dist z a := sampledStickSequence_eq_dist_spanProjection h4 hseg x k
  have he {u : ℝ} (hu : u ∈ U) : f u = γ u := by
    obtain ⟨hm, hd⟩ := realizedCutPoint_mem_segment h4 hseg x k hu
    change f u ∈ RealTree.segment a z at hm
    rw [segment_comm] at hm
    exact (eq_of_dist_add_dist h4 hγ hm).symm.trans (congrArg γ hd)
  let F : U → X := fun u => f u
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (f u) (f v) = dist (u : ℝ) (v : ℝ)
    rw [he u.property, he v.property, Real.dist_eq]
    exact hγ.2.2 _ ⟨u.property.1.le, hL ▸ u.property.2.le⟩
      _ ⟨v.property.1.le, hL ▸ v.property.2.le⟩
  have himg : f '' U = V := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact realized_mem_stickInterior h4 hseg x k hu
    · intro hy
      obtain ⟨hh, ha, hz⟩ := mem_openSegment_iff.mp hy
      change y ∈ RealTree.segment a z at hh
      rw [segment_comm] at hh
      have hpos : 0 < dist z y := dist_pos.mpr hz.symm
      have hlt : dist z y < L := by
        rw [mem_segment_iff] at hh
        linarith [dist_pos.mpr ha]
      refine ⟨dist z y, ⟨hpos, hlt⟩, ?_⟩
      rw [he ⟨hpos, hlt⟩]
      exact eq_of_dist_add_dist h4 hγ hh
  have hf : Measurable f := (measurable_realizedCutPoint h4 hseg x).comp measurable_prodMk_left
  have hV : MeasurableSet V := measurableSet_openSegment _ _
  have hsv : V ⊆ skeleton X :=
    fun _ h => mem_skeleton_iff_exists_mem_openSegment.mpr ⟨_, _, h⟩
  apply Measure.ext
  intro B hB
  change ((volume.restrict U).map f) B = ((lengthMeasure X).restrict V) B
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), Measure.restrict_apply hB,
    lengthMeasure_apply (hB.inter hV), inter_eq_left.mpr (inter_subset_right.trans hsv)]
  let C : Set U := (Subtype.val : U → ℝ) ⁻¹' (f ⁻¹' B)
  have hc : (Subtype.val : U → ℝ) '' C = f ⁻¹' B ∩ U := by
    ext t
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨hu, u.property⟩,
      by rintro ⟨hb, ht⟩; exact ⟨⟨t, ht⟩, hb, rfl⟩⟩
  have hFC : F '' C = B ∩ V := by
    rw [← himg, inter_comm B, ← image_inter_preimage, inter_comm U]
    rw [← hc]
    exact (image_image f Subtype.val C).symm
  rw [← hausdorffMeasure_real, ← hc, ← hFC,
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl zero_le_one),
    hF.hausdorffMeasure_image (Or.inl zero_le_one)]

private theorem lengthMeasure_eq_sum_stickInteriors {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (hdense : Dense (⋃ n, prefixSpan x n)) :
    lengthMeasure X = Measure.sum (fun k => (lengthMeasure X).restrict (stickInterior h4 hseg x k))
    := by
  let S := stickInterior h4 hseg x
  have hSk : skeleton X ⊆ ⋃ n, prefixSpan x n := by
    rw [skeleton_eq_iUnion_openSegment h4 hdense]
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨a, ⟨n, ha⟩, b, ⟨m, hb⟩, hab⟩ := hz
    exact mem_iUnion_of_mem (max n m) (segment_subset_span h4 hseg _
      (prefixSpan_mono x (le_max_left n m) ha)
      (prefixSpan_mono x (le_max_right n m) hb) (mem_openSegment_iff.mp hab).1)
  have hm (n : ℕ) : MeasurableSet (S n) := measurableSet_openSegment _ _
  rw [← Measure.restrict_iUnion (stickInterior_disjoint h4 hseg x) hm]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change lengthMeasure X (⋃ n, S n)ᶜ = 0
  rw [lengthMeasure_apply (MeasurableSet.iUnion hm).compl]
  let E := {x 0} ∪ (range (attachment h4 hseg x) ∪ range (fun n : ℕ => x (n + 1)))
  have hE : E.Countable :=
    (countable_singleton _).union ((countable_range _).union (countable_range _))
  have hsub : (⋃ n, S n)ᶜ ∩ skeleton X ⊆ E := by
    intro z hz
    have hz' := hSk hz.2
    change z ∈ (⋃ n, span (fun i : Fin (n + 1) => x i)) at hz'
    rw [iUnion_sampledSpan_eq h4 hseg x] at hz'
    rcases hz' with hz' | hz'
    · exact Or.inl hz'
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
      have hn' : z ∉ S n := fun h => hz.1 (mem_iUnion_of_mem n h)
      have hend : z = attachment h4 hseg x n ∨ z = x (n + 1) := by
        by_contra hnE
        exact hn' (mem_openSegment_iff.mpr
          ⟨hn, fun h => hnE (Or.inl h), fun h => hnE (Or.inr h)⟩)
      rcases hend with rfl | rfl
      · exact Or.inr (Or.inl (mem_range_self n))
      · exact Or.inr (Or.inr (mem_range_self n))
  let _ : NullSingletonClass (μH[1] : Measure X) :=
    Measure.nullSingletonClass_hausdorff X zero_lt_one
  exact measure_mono_null hsub (hE.measure_zero _)

/-- Conditional on the tree and marks, geometric counts have unit intrinsic length-time intensity.
Density lets the stick interiors recover length measure; branchpoints, stick endpoints and time
zero are null and cannot alter the count law. The equality `lengthMeasure_eq_restrict_degree_two`
identifies this intensity with the degree-two skeleton of [KortchemskiThevenin2023].
Source: [KortchemskiThevenin2023] lines 341, 356 and 363--366. -/
theorem geometricRain_isPoissonRandomMeasure {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (P : Measure Ω) (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : ℕ → X) (hdense : Dense (⋃ n, span (fun i : Fin (n + 1) => x i)))
    (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ))
    (hpoints : ∀ q, Measurable (fun ω => points ω q))
    (hξ : ∀ q, IsPoissonRandomMeasure P (fun ω => ξ ω q) slabIntensity)
    (hrepr : ∀ q, ∀ᵐ ω ∂P,
      ξ ω q = ((List.ofFn (points ω q).2).map Measure.dirac).sum)
    (hindep : iIndepFun (fun q ω => points ω q) P) :
    IsPoissonRandomMeasure P (fun ω => geometricRainMeasure h4 hseg x (points ω))
      (lebNN.prod (lengthMeasure X)) := by
  let f : ℝ≥0 × (ℕ × ℝ) → ℝ≥0 × X := fun p =>
    (p.1, realizedCutPoint h4 hseg x p.2.1 p.2.2)
  have hf : Measurable f :=
    measurable_fst.prodMk ((measurable_realizedCutPoint h4 hseg x).comp measurable_snd)
  have hIntensity : (MarkedPoissonCuts.coordinateIntensity (sampledStickSequence x)).map f =
      lebNN.prod (lengthMeasure X) := by
    let V (k : ℕ) := (lengthMeasure X).restrict (stickInterior h4 hseg x k)
    let _ (k : ℕ) : IsFiniteMeasure (V k) := ⟨by
      rw [Measure.restrict_apply_univ, stickInterior, lengthMeasure_openSegment h4 (hseg _ _)]
      exact ENNReal.ofReal_lt_top⟩
    rw [lengthMeasure_eq_sum_stickInteriors h4 hseg x hdense, Measure.prod_sum_right,
      MarkedPoissonCuts.coordinateIntensity, Measure.map_sum hf.aemeasurable]
    congr 1
    funext k
    rw [← map_stickOffset h4 hseg x k]
    let B := volume.restrict (Ioo 0 (sampledStickSequence x k))
    change (lebNN.prod ((Measure.dirac k).prod B)).map f =
      lebNN.prod (B.map (realizedCutPoint h4 hseg x k))
    rw [Measure.dirac_prod]
    have hleft := Measure.map_prod_map lebNN B
      (measurable_id (α := ℝ≥0)) (measurable_prodMk_left (x := k))
    have hm : Measurable (realizedCutPoint h4 hseg x k) :=
      (measurable_realizedCutPoint h4 hseg x).comp (measurable_prodMk_left (x := k))
    have hright := Measure.map_prod_map lebNN B (measurable_id (α := ℝ≥0)) hm
    rw [Measure.map_id] at hleft hright
    rw [hleft, hright, Measure.map_map hf (by fun_prop)]
    rfl
  obtain ⟨ζ, hζ, hEq⟩ := coordinateRain_version P (sampledStickSequence x)
    points ξ hξ hrepr hindep
  have hprm := MarkedPoissonCuts.prm_map hζ f hf
  rw [hIntensity] at hprm
  exact MarkedPoissonCuts.prm_congr_ae hprm _
    (measurable_geometricRainMeasure h4 hseg x points hpoints)
    (hEq.mono fun ω h => congrArg (Measure.map f) h)

end BGW.Fragmentation
