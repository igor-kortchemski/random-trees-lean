/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.LabelledTreeCount
public import BGW.Probability.PoissonCharacterizationBasic
import BGW.Fragmentation.CayleyCutCompensatorAux
import BGW.Fragmentation.CayleyCutCompensatorAuxProcess
import BGW.Fragmentation.CayleyCutCompensatorAuxGraph
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Martingale.Basic

/-!
# Compensated effective cuts of a Cayley tree

Independent exponential clocks delete the edges of a finite labelled tree. For each target,
this module defines the left-limit component, its effective-cut count and the integrated
compensator. It proves the natural-history martingale property and the mean-square estimates,
including the process stopped when two targets separate.

The model and normalization follow Bertoin--Miermont (2013), BM13: `aap877.tex`, lines 808--826,
introduces independent edge clocks of rate `1 / sqrt n`; lines 894--909 give the lineage martingale,
and lines 917--922 its bracket. This is the unplanted vertex-component adaptation: a size-`m`
target component has `m - 1` live edges, hence integrated intensity `(m - 1) / n` after
normalizing the count by `sqrt n`.
-/


@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation

open BGW.Combinatorics

/-- Independent exponential edge clocks, each of rate `1 / √n`. -/
noncomputable def cayleyClockLaw {n : ℕ} (T : LabelledTree n) :
    Measure (T.1.edgeSet → ℝ) := by
  classical
  exact Measure.pi fun _ : T.1.edgeSet => expMeasure (Real.sqrt n)⁻¹

/-- The independent-clock law is a probability measure. Every `LabelledTree n` supplies `0 < n`. -/
theorem isProbabilityMeasure_cayleyClockLaw {n : ℕ} (T : LabelledTree n) :
    IsProbabilityMeasure (cayleyClockLaw T) := by
  classical
  let _ : Nonempty (Fin n) := T.2.connected.nonempty
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  let _ : ∀ _ : T.1.edgeSet, IsProbabilityMeasure (expMeasure (Real.sqrt n)⁻¹) :=
    fun _ => isProbabilityMeasure_expMeasure <| inv_pos.mpr <|
      Real.sqrt_pos.mpr (by exact_mod_cast hn)
  unfold cayleyClockLaw
  infer_instance

/-- The graph immediately before time `s`, removing exactly clocks below `s`.
Negative clock values are truncated to zero; they form a null event under `cayleyClockLaw`. -/
def cayleyCutGraph {n : ℕ} (T : LabelledTree n) (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) :
    SimpleGraph (Fin n) :=
  T.1.deleteEdges ((fun e : T.1.edgeSet => (e : Sym2 (Fin n))) ''
    {e | (τ e).toNNReal < s})

/-- The target's vertex component immediately before time `s`. -/
noncomputable def cayleyComponent {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => (cayleyCutGraph T τ s).Reachable i j

/-- The finite point measure of all edge cuts, used only to define the natural-history
filtration below; it does not replace the independent-clock law. Measurability uses the quotient
space on `Sym2`, its induced subtype on `edgeSet`, and the resulting discrete mark space. -/
private noncomputable def cayleyCutPointMeasure {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) : Measure (ℝ≥0 × T.1.edgeSet) := by
  classical
  exact ∑ e : T.1.edgeSet, Measure.dirac ((τ e).toNNReal, e)

/-- The finite edge-cut point measure depends measurably on the clocks. -/
private theorem measurable_cayleyCutPointMeasure {n : ℕ} (T : LabelledTree n) :
    Measurable (cayleyCutPointMeasure T) := by
  classical
  unfold cayleyCutPointMeasure
  fun_prop

/-- The natural history of all edge cuts. -/
@[no_expose]
noncomputable def cayleyClockFiltration {n : ℕ} (T : LabelledTree n) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (T.1.edgeSet → ℝ)) where
  seq t := BGW.Probability.naturalHistory (cayleyCutPointMeasure T) t
  mono' s t hst := by
    unfold BGW.Probability.naturalHistory
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (fun μ : Measure (ℝ≥0 × T.1.edgeSet) => μ.restrict (Iic s ×ˢ univ))
      (BGW.Probability.measurable_restrict_pointMeasure measurable_id
        (measurableSet_Iic.prod MeasurableSet.univ))
    funext τ
    simpa only [Function.comp_apply] using
      (Measure.restrict_restrict_of_subset
        (prod_mono (Iic_subset_Iic.mpr hst)
          (Subset.rfl : (univ : Set T.1.edgeSet) ⊆ univ))).symm
  le' t := (BGW.Probability.measurable_historyRestriction
    (measurable_cayleyCutPointMeasure T) t).comap_le

private theorem cayleyClockFiltration_eq_pointMeasure {n : ℕ} (T : LabelledTree n) (t : ℝ≥0) :
    cayleyClockFiltration T t =
      BGW.Probability.naturalHistory (cayleyCutPointMeasure T) t := rfl

open scoped Classical in
/-- At time `t`, the clock filtration is the natural history of the explicit finite sum of edge-cut
Dirac masses. -/
theorem cayleyClockFiltration_apply {n : ℕ} (T : LabelledTree n) (t : ℝ≥0) :
    cayleyClockFiltration T t = BGW.Probability.naturalHistory
      (fun τ : T.1.edgeSet → ℝ =>
        ∑ e : T.1.edgeSet, Measure.dirac ((τ e).toNNReal, e)) t :=
  cayleyClockFiltration_eq_pointMeasure T t

/-- Number of effective cuts on the target lineage through time `t`. A cut is effective
when one endpoint of its edge is reachable from the target immediately before that cut. -/
noncomputable def cayleyEffectiveCutCount {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : T.1.edgeSet =>
    (τ e).toNNReal ≤ t ∧
      ∃ v ∈ (e : Sym2 (Fin n)),
        (cayleyCutGraph T τ (τ e).toNNReal).Reachable i v).card

/-- On an edge with endpoints `a` and `b`, effectiveness is reachability of either endpoint.
This choice-free equivalence supports unfolding `cayleyEffectiveCutCount` at `s(a,b)`. -/
theorem cayleyEffectiveCutCount_edge_iff {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (e : T.1.edgeSet) (a b : Fin n)
    (he : (e : Sym2 (Fin n)) = s(a,b)) :
    (∃ v ∈ (e : Sym2 (Fin n)),
      (cayleyCutGraph T τ (τ e).toNNReal).Reachable i v) ↔
      (cayleyCutGraph T τ (τ e).toNNReal).Reachable i a ∨
        (cayleyCutGraph T τ (τ e).toNNReal).Reachable i b := by
  rw [he]
  simp only [Sym2.mem_iff]
  aesop

private theorem measurable_cayleyCutGraph_adj {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (T : LabelledTree n) (τ : Ω → T.1.edgeSet → ℝ) (hτ : Measurable τ)
    (s : Ω → ℝ≥0) (hs : Measurable s) (u v : Fin n) :
    Measurable fun ω => (cayleyCutGraph T (τ ω) (s ω)).Adj u v := by
  classical
  have hmem (ω : Ω) :
      s(u,v) ∈ (fun e : T.1.edgeSet => (e : Sym2 (Fin n))) ''
        {e | (τ ω e).toNNReal < s ω} ↔
      ∃ e : T.1.edgeSet, (τ ω e).toNNReal < s ω ∧ (e : Sym2 (Fin n)) = s(u,v) := by
    simp only [Set.mem_image, Set.mem_ofPred_eq]
  simp only [cayleyCutGraph, SimpleGraph.deleteEdges_adj, hmem]
  have heval (e : T.1.edgeSet) : Measurable fun ω => τ ω e :=
    (measurable_pi_apply e).comp hτ
  fun_prop

private theorem measurable_cayleyCutGraph_reachable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (T : LabelledTree n) (τ : Ω → T.1.edgeSet → ℝ) (hτ : Measurable τ)
    (s : Ω → ℝ≥0) (hs : Measurable s) (u v : Fin n) :
    Measurable fun ω => (cayleyCutGraph T (τ ω) (s ω)).Reachable u v := by
  apply CayleyCutCompensatorAux.measurable_reachable
  exact measurable_cayleyCutGraph_adj T τ hτ s hs

private theorem measurable_cayleyEffectiveCutCount_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (T : LabelledTree n) (i : Fin n)
    (τ : Ω → T.1.edgeSet → ℝ) (hτ : Measurable τ) (t : Ω → ℝ≥0) (ht : Measurable t) :
    Measurable fun ω => cayleyEffectiveCutCount T (τ ω) i (t ω) := by
  classical
  have heq : (fun ω => cayleyEffectiveCutCount T (τ ω) i (t ω)) =
      fun ω => ∑ e : T.1.edgeSet, if (τ ω e).toNNReal ≤ t ω ∧
        ∃ v ∈ (e : Sym2 (Fin n)),
          (cayleyCutGraph T (τ ω) (τ ω e).toNNReal).Reachable i v then 1 else 0 := by
    funext ω
    simp only [cayleyEffectiveCutCount, Finset.card_filter]
  rw [heq]
  apply Finset.measurable_sum
  intro e _
  apply Measurable.ite
  · have heval := ((measurable_pi_apply e).comp hτ).real_toNNReal
    have hle : Measurable fun ω => (τ ω e).toNNReal ≤ t ω := by fun_prop
    have he : Measurable fun ω =>
        ∃ v ∈ (e : Sym2 (Fin n)),
          (cayleyCutGraph T (τ ω) (τ ω e).toNNReal).Reachable i v := by
      apply Measurable.exists
      intro v
      exact Measurable.and measurable_const <|
        measurable_cayleyCutGraph_reachable T τ hτ _ heval i v
    exact (hle.and he).setOf
  · exact measurable_const
  · exact measurable_const

private theorem measurable_cayleyEffectiveCutCount {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (t : ℝ≥0) :
    Measurable fun τ : T.1.edgeSet → ℝ => cayleyEffectiveCutCount T τ i t :=
  measurable_cayleyEffectiveCutCount_of_measurable T i id measurable_id
    (fun _ => t) measurable_const

private theorem measurable_cayleyComponent_card_real {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (T : LabelledTree n) (τ : Ω → T.1.edgeSet → ℝ) (hτ : Measurable τ)
    (s : Ω → ℝ≥0) (hs : Measurable s) (i : Fin n) :
    Measurable fun ω => ((cayleyComponent T (τ ω) (s ω) i).card : ℝ) := by
  classical
  have heq : (fun ω => ((cayleyComponent T (τ ω) (s ω) i).card : ℝ)) =
      fun ω => ∑ j : Fin n, if (cayleyCutGraph T (τ ω) (s ω)).Reachable i j
        then (1 : ℝ) else 0 := by
    funext ω
    simp [cayleyComponent]
  rw [heq]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (measurable_cayleyCutGraph_reachable T τ hτ s hs i j).setOf
    measurable_const measurable_const

/-- The infimum of the times at which two targets have separated. For distinct targets this is
the minimum of the truncated clocks on their path, including zeros and ties. The left-limit graph
still connects the targets at that time for `i ≠ j`; after deleting clocks `≤ t`, disconnection
is then equivalent to separation at most `t`. The totalized `sInf` value is zero if the set is
empty. -/
noncomputable def cayleySeparationTime {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i j : Fin n) : ℝ≥0 :=
  sInf {s : ℝ≥0 | ¬ (cayleyCutGraph T τ s).Reachable i j}

/-- An edge is retained immediately before `s` exactly when its truncated clock is at least `s`. -/
theorem cayleyCutGraph_edgeSet_iff {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (e : T.1.edgeSet) :
    e.val ∈ (cayleyCutGraph T τ s).edgeSet ↔ s ≤ (τ e).toNNReal := by
  rw [cayleyCutGraph, SimpleGraph.edgeSet_deleteEdges, mem_sdiff, and_iff_right e.property,
    Subtype.val_injective.mem_set_image]
  exact not_lt

/-- The separation time of a target from itself is zero. -/
theorem cayleySeparationTime_eq_zero {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) : cayleySeparationTime T τ i i = 0 := by
  simp [cayleySeparationTime, NNReal.sInf_empty]

/-- For distinct targets, reachability immediately before `s` is equivalent to separation at
time at least `s`. -/
theorem reachable_iff_le_cayleySeparationTime {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) {i j : Fin n} (hij : i ≠ j) (s : ℝ≥0) :
    (cayleyCutGraph T τ s).Reachable i j ↔ s ≤ cayleySeparationTime T τ i j := by
  classical
  obtain ⟨p, hp⟩ := (T.2.connected.preconnected i j).exists_isPath
  let E := Finset.univ.filter fun e : T.1.edgeSet => e.val ∈ p.edges
  have hE : E.Nonempty := by
    obtain ⟨k, hk⟩ : ∃ k, k ∈ p.edges := by
      cases p with
      | nil => exact (hij rfl).elim
      | cons h q => exact ⟨_, List.mem_cons_self⟩
    exact ⟨⟨k, p.edges_subset_edgeSet hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let V := E.image fun e => (τ e).toNNReal
  let a := V.min' (hE.image _)
  have he (r : ℝ≥0) : (cayleyCutGraph T τ r).Reachable i j ↔ r ≤ a := by
    have hle : cayleyCutGraph T τ r ≤ T.1 := T.1.deleteEdges_le _
    change (cayleyCutGraph T τ r).Reachable i j ↔ r ≤ V.min' (hE.image _)
    rw [CayleyCutCompensatorAuxGraph.reachable_iff_edges T.2.isAcyclic hle ⟨p, hp⟩,
      Finset.le_min'_iff]
    constructor
    · intro h x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (cayleyCutGraph_edgeSet_iff T τ r e).mp (h e.val (Finset.mem_filter.mp he).2)
    · intro h e he
      let k : T.1.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
      exact (cayleyCutGraph_edgeSet_iff T τ r k).mpr
        (h _ (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩))
  have ha : cayleySeparationTime T τ i j = a := by
    unfold cayleySeparationTime
    rw [show {r | ¬ (cayleyCutGraph T τ r).Reachable i j} = Ioi a from by
      ext r
      simp only [mem_ofPred_eq, he, not_le, mem_Ioi]]
    exact CayleyCutCompensatorAuxGraph.sInf_Ioi_nnreal a
  simpa only [ha] using he s

private theorem measurable_cayleySeparationTime {n : ℕ} (T : LabelledTree n)
    (i j : Fin n) : Measurable fun τ => cayleySeparationTime T τ i j := by
  by_cases hij : i = j
  · subst j
    simp only [cayleySeparationTime_eq_zero]
    exact measurable_const
  · apply measurable_of_Iio
    intro s
    have h := (measurable_cayleyCutGraph_reachable T id measurable_id
      (fun _ => s) measurable_const i j).setOf
    convert h.compl using 1
    ext τ
    exact not_le.symm.trans (not_congr (reachable_iff_le_cayleySeparationTime T τ hij s).symm)

/-- The integrated compensator of the normalized effective-cut count. -/
noncomputable def cayleyCutCompensator {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) : ℝ :=
  ∫ s in Ioc (0 : ℝ) t,
    (((cayleyComponent T τ s.toNNReal i).card : ℝ) - 1) / n

private theorem measurable_cayleyCutCompensator_of_measurable {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (T : LabelledTree n) (i : Fin n)
    (τ : Ω → T.1.edgeSet → ℝ) (hτ : Measurable τ) (t : Ω → ℝ≥0) (ht : Measurable t) :
    Measurable fun ω => cayleyCutCompensator T (τ ω) i (t ω) := by
  have hcard := measurable_cayleyComponent_card_real T
    (fun z : ℝ × Ω => τ z.2) (hτ.comp measurable_snd)
    (fun z => z.1.toNNReal) measurable_fst.real_toNNReal i
  have hrate : Measurable fun z : ℝ × Ω =>
      (((cayleyComponent T (τ z.2) z.1.toNNReal i).card : ℝ) - 1) / n := by
    fun_prop
  have hs : MeasurableSet {z : ℝ × Ω | 0 < z.1 ∧ z.1 ≤ (t z.2 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (ht.coe_nnreal_real.comp measurable_snd))
  have hm := (hrate.indicator hs).stronglyMeasurable.integral_prod_left' (μ := volume)
  have heq : (fun ω => ∫ r, {z : ℝ × Ω | 0 < z.1 ∧ z.1 ≤ (t z.2 : ℝ)}.indicator
      (fun z => (((cayleyComponent T (τ z.2) z.1.toNNReal i).card : ℝ) - 1) / n) (r, ω)) =
        fun ω => cayleyCutCompensator T (τ ω) i (t ω) := by
    funext ω
    exact integral_indicator (μ := volume) (s := Ioc (0 : ℝ) (t ω : ℝ)) measurableSet_Ioc
  rw [← heq]
  exact hm.measurable

private theorem measurable_cayleyCutCompensator {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (t : ℝ≥0) :
    Measurable fun τ : T.1.edgeSet → ℝ => cayleyCutCompensator T τ i t :=
  measurable_cayleyCutCompensator_of_measurable T i id measurable_id
    (fun _ => t) measurable_const

/-- Component membership is reachability in the left-limit cut graph. -/
theorem cayleyComponent_mem_iff {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i j : Fin n) :
    j ∈ cayleyComponent T τ s i ↔ (cayleyCutGraph T τ s).Reachable i j := by
  classical
  simp [cayleyComponent]

private theorem cayleyComponent_mem {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i : Fin n) : i ∈ cayleyComponent T τ s i := by
  simp [cayleyComponent]

private theorem cayleyComponent_card_pos {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i : Fin n) : 0 < (cayleyComponent T τ s i).card :=
  Finset.card_pos.mpr ⟨i, cayleyComponent_mem T τ s i⟩

private theorem cayleyComponent_card_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i : Fin n) : (cayleyComponent T τ s i).card ≤ n := by
  simpa using Finset.card_le_univ (cayleyComponent T τ s i)

private theorem cayleyRate_mem_Icc {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (s : ℝ≥0) (i : Fin n) :
    (((cayleyComponent T τ s i).card : ℝ) - 1) / n ∈ Icc 0 1 := by
  let _ : Nonempty (Fin n) := T.2.connected.nonempty
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := cayleyComponent_card_pos T τ s i
  have hle := cayleyComponent_card_le T τ s i
  constructor
  · have hc : (1 : ℝ) ≤ (cayleyComponent T τ s i).card := by exact_mod_cast hpos
    exact div_nonneg (sub_nonneg.mpr hc) hnR.le
  · rw [div_le_one hnR]
    have hc : ((cayleyComponent T τ s i).card : ℝ) ≤ n := by exact_mod_cast hle
    linarith

private theorem norm_cayleyCutCompensator_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) :
    ‖cayleyCutCompensator T τ i t‖ ≤ (t : ℝ) := by
  have hb := norm_setIntegral_le_of_norm_le_const (s := Ioc (0 : ℝ) (t : ℝ))
    (f := fun s => (((cayleyComponent T τ s.toNNReal i).card : ℝ) - 1) / n)
    (C := 1) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun _ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cayleyRate_mem_Icc T τ _ i).1]
      exact (cayleyRate_mem_Icc T τ _ i).2)
  change ‖∫ s in Ioc (0 : ℝ) t,
    (((cayleyComponent T τ s.toNNReal i).card : ℝ) - 1) / n‖ ≤ (t : ℝ)
  calc
    _ ≤ 1 * volume.real (Ioc (0 : ℝ) (t : ℝ)) := hb
    _ = (t : ℝ) := by rw [one_mul, Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero]

private theorem cayleyEffectiveCutCount_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) :
    cayleyEffectiveCutCount T τ i t ≤ n := by
  classical
  have hedge : Fintype.card T.1.edgeSet + 1 = n := by
    rw [SimpleGraph.card_edgeSet]
    simpa using T.2.card_edgeFinset
  unfold cayleyEffectiveCutCount
  calc
    _ ≤ (Finset.univ : Finset T.1.edgeSet).card := Finset.card_filter_le _ _
    _ = Fintype.card T.1.edgeSet := Finset.card_univ
    _ ≤ n := by omega

/-- The normalized compensated effective-cut martingale on one target lineage. The clock argument
comes last to match `time → clocks → ℝ`. Other definitions put clocks before the indices for
direct deterministic computations. -/
noncomputable def cayleyCenteredCutCount {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (t : ℝ≥0) (τ : T.1.edgeSet → ℝ) : ℝ :=
  (cayleyEffectiveCutCount T τ i t : ℝ) / Real.sqrt n -
    cayleyCutCompensator T τ i t

private noncomputable def cayleyRevealedClocks {n : ℕ} (T : LabelledTree n)
    (t : ℝ≥0) (μ : Measure (ℝ≥0 × T.1.edgeSet)) : T.1.edgeSet → ℝ := by
  let _ : DiscreteMeasurableSpace (Fin n × Fin n) := inferInstance
  let _ : DiscreteMeasurableSpace (Sym2 (Fin n)) := ⟨fun A => by
    change MeasurableSet (Quot.mk (Sym2.Rel (Fin n)) ⁻¹' A)
    exact MeasurableSet.of_discrete⟩
  let _ : MeasurableSingletonClass T.1.edgeSet := inferInstance
  exact fun e => (CayleyCutCompensatorAux.revealedClock t e μ : ℝ)

private theorem cayleyRevealedClocks_toNNReal {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (t : ℝ≥0) (e : T.1.edgeSet) :
    (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ) e).toNNReal =
      if (τ e).toNNReal ≤ t then (τ e).toNNReal else t + 1 := by
  let _ : DiscreteMeasurableSpace (Fin n × Fin n) := inferInstance
  let _ : DiscreteMeasurableSpace (Sym2 (Fin n)) := ⟨fun A => by
    change MeasurableSet (Quot.mk (Sym2.Rel (Fin n)) ⁻¹' A)
    exact MeasurableSet.of_discrete⟩
  let _ : MeasurableSingletonClass T.1.edgeSet := inferInstance
  simp [cayleyRevealedClocks, cayleyCutPointMeasure,
    CayleyCutCompensatorAux.revealedClock_sum_dirac]

private theorem cayleyCutGraph_eq_revealed {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    cayleyCutGraph T τ s =
      cayleyCutGraph T (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ)) s := by
  apply congrArg T.1.deleteEdges
  ext z
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, ?_, rfl⟩
    change (τ e).toNNReal < s at he
    change (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ) e).toNNReal < s
    rw [cayleyRevealedClocks_toNNReal]
    by_cases h : (τ e).toNNReal ≤ t
    · simpa [h] using he
    · simp only [h, ↓reduceIte]
      exact (not_lt_of_ge (hst.trans (lt_of_not_ge h).le)) he |>.elim
  · rintro ⟨e, he, rfl⟩
    refine ⟨e, ?_, rfl⟩
    change (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ) e).toNNReal < s at he
    rw [cayleyRevealedClocks_toNNReal] at he
    change (τ e).toNNReal < s
    by_cases h : (τ e).toNNReal ≤ t
    · simpa [h] using he
    · simp only [h, ↓reduceIte] at he
      exact (not_le_of_gt (lt_add_of_pos_right t zero_lt_one) (he.le.trans hst)).elim

private theorem cayleyComponent_eq_revealed {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin n) :
    cayleyComponent T τ s i =
      cayleyComponent T (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ)) s i := by
  unfold cayleyComponent
  rw [cayleyCutGraph_eq_revealed T τ hst]

private theorem centered_eq_revealed_of_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) {s t : ℝ≥0} (hst : s ≤ t) :
    cayleyCenteredCutCount T i s τ = cayleyCenteredCutCount T i s
      (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ)) := by
  classical
  unfold cayleyCenteredCutCount
  congr 1
  · congr 2
    unfold cayleyEffectiveCutCount
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cayleyRevealedClocks_toNNReal]
    by_cases h : (τ e).toNNReal ≤ t
    · simp only [h, ↓reduceIte]
      rw [cayleyCutGraph_eq_revealed T τ h]
    · have h₁ : ¬ (τ e).toNNReal ≤ s := fun hs => h (hs.trans hst)
      have h₂ : ¬ t + 1 ≤ s := not_le_of_gt (lt_of_le_of_lt hst (lt_add_of_pos_right _ zero_lt_one))
      simp [h, h₁, h₂]
  · unfold cayleyCutCompensator
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu' : u.toNNReal ≤ t := (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hst
    simp only [cayleyComponent_eq_revealed T τ hu' i]

private theorem cayleyCenteredCutCount_eq_history {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) :
    cayleyCenteredCutCount T i t τ = cayleyCenteredCutCount T i t
      (cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ))) := by
  let _ : DiscreteMeasurableSpace (Fin n × Fin n) := inferInstance
  let _ : DiscreteMeasurableSpace (Sym2 (Fin n)) := ⟨fun A => by
    change MeasurableSet (Quot.mk (Sym2.Rel (Fin n)) ⁻¹' A)
    exact MeasurableSet.of_discrete⟩
  let _ : MeasurableSingletonClass T.1.edgeSet := inferInstance
  rw [centered_eq_revealed_of_le T τ i le_rfl]
  have hre : cayleyRevealedClocks T t (cayleyCutPointMeasure T τ) =
      cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ)) := by
    funext e
    exact congrArg ((↑) : ℝ≥0 → ℝ) (CayleyCutCompensatorAux.revealedClock_restrict_history
      t e (cayleyCutPointMeasure T τ)).symm
  rw [hre]

private theorem stronglyMeasurable_history_cayleyCenteredCutCount {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (t : ℝ≥0) :
    StronglyMeasurable[cayleyClockFiltration T t] (cayleyCenteredCutCount T i t) := by
  let _ : DiscreteMeasurableSpace (Fin n × Fin n) := inferInstance
  let _ : DiscreteMeasurableSpace (Sym2 (Fin n)) := ⟨fun A => by
    change MeasurableSet (Quot.mk (Sym2.Rel (Fin n)) ⁻¹' A)
    exact MeasurableSet.of_discrete⟩
  let _ : MeasurableSingletonClass T.1.edgeSet := inferInstance
  have hclocks : Measurable (cayleyRevealedClocks T t) :=
    Measurable.of_eval fun e =>
      (CayleyCutCompensatorAux.measurable_revealedClock t e).coe_nnreal_real
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hcount : Measurable fun μ : Measure (ℝ≥0 × T.1.edgeSet) =>
      (cayleyEffectiveCutCount T (cayleyRevealedClocks T t μ) i t : ℝ) / Real.sqrt n :=
    (hcast.comp ((measurable_cayleyEffectiveCutCount T i t).comp hclocks)).div_const _
  have hcomp : Measurable fun μ : Measure (ℝ≥0 × T.1.edgeSet) =>
      cayleyCutCompensator T (cayleyRevealedClocks T t μ) i t :=
    (measurable_cayleyCutCompensator T i t).comp hclocks
  have hH : Measurable fun μ : Measure (ℝ≥0 × T.1.edgeSet) =>
      cayleyCenteredCutCount T i t (cayleyRevealedClocks T t μ) := hcount.sub hcomp
  rw [show cayleyCenteredCutCount T i t = fun τ => cayleyCenteredCutCount T i t
    (cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ))) from
      funext fun τ => cayleyCenteredCutCount_eq_history T τ i t]
  unfold cayleyClockFiltration BGW.Probability.naturalHistory
  exact (show Measurable[MeasurableSpace.comap
    (fun τ : T.1.edgeSet → ℝ =>
      (cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ)) inferInstance]
    (fun τ => cayleyCenteredCutCount T i t
      (cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ))))
    from by
      intro A hA
      exact ⟨(fun μ => cayleyCenteredCutCount T i t (cayleyRevealedClocks T t μ)) ⁻¹' A,
        hH hA, rfl⟩).stronglyMeasurable

/-- The centered process stopped at pair separation, using Mathlib's `stoppedProcess` with the
coerced separation time. On the diagonal it is `M₀`; this is zero for strictly positive clocks,
hence almost surely under the clock law. -/
noncomputable def cayleyStoppedCenteredCutCount {n : ℕ} (T : LabelledTree n)
    (i j : Fin n) (t : ℝ≥0) (τ : T.1.edgeSet → ℝ) : ℝ :=
  stoppedProcess (cayleyCenteredCutCount T i)
    (fun τ => (cayleySeparationTime T τ i j : WithTop ℝ≥0)) t τ

/-- The stopped process is the centered process evaluated at the minimum of the horizon and the
separation time. -/
theorem cayleyStoppedCenteredCutCount_eq_min {n : ℕ} (T : LabelledTree n)
    (i j : Fin n) (t : ℝ≥0) (τ : T.1.edgeSet → ℝ) :
    cayleyStoppedCenteredCutCount T i j t τ =
      cayleyCenteredCutCount T i (min t (cayleySeparationTime T τ i j)) τ := by
  unfold cayleyStoppedCenteredCutCount stoppedProcess
  rw [← WithTop.coe_min]
  rfl

private theorem measurable_cayleyStoppedCenteredCutCount {n : ℕ} (T : LabelledTree n)
    (i j : Fin n) (t : ℝ≥0) : Measurable (cayleyStoppedCenteredCutCount T i j t) := by
  change Measurable (fun τ => cayleyStoppedCenteredCutCount T i j t τ)
  simp_rw [cayleyStoppedCenteredCutCount_eq_min, cayleyCenteredCutCount]
  have ht := (measurable_const : Measurable (fun _ : T.1.edgeSet → ℝ => t)).min
    (measurable_cayleySeparationTime T i j)
  have hcount := measurable_cayleyEffectiveCutCount_of_measurable T i id measurable_id _ ht
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  exact ((hcast.comp hcount).div_const _).sub
    (measurable_cayleyCutCompensator_of_measurable T i id measurable_id _ ht)

private theorem norm_cayleyCenteredCutCount_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i : Fin n) (t : ℝ≥0) :
    ‖cayleyCenteredCutCount T i t τ‖ ≤ (n : ℝ) / Real.sqrt n + (t : ℝ) := by
  unfold cayleyCenteredCutCount
  have hc : (cayleyEffectiveCutCount T τ i t : ℝ) ≤ n := by
    exact_mod_cast cayleyEffectiveCutCount_le T τ i t
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hcn : ‖(cayleyEffectiveCutCount T τ i t : ℝ) / Real.sqrt n‖ ≤ n / Real.sqrt n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs)]
    exact div_le_div_of_nonneg_right hc hs
  exact (norm_sub_le _ _).trans (add_le_add hcn (norm_cayleyCutCompensator_le T τ i t))

open Function CayleyCutCompensatorAuxClock CayleyCutCompensatorAuxProcess in
private theorem history_update_of_lt {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (e : T.1.edgeSet) [DecidableEq T.1.edgeSet]
    {s : ℝ≥0} {x y : ℝ} (hx : (s : ℝ) < x) (hy : (s : ℝ) < y) :
    (cayleyCutPointMeasure T (update τ e x)).restrict (Iic s ×ˢ univ) =
      (cayleyCutPointMeasure T (update τ e y)).restrict (Iic s ×ˢ univ) := by
  classical
  have hB : MeasurableSet (Iic s ×ˢ (univ : Set T.1.edgeSet)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  simp only [cayleyCutPointMeasure, ← Measure.sum_fintype, Measure.restrict_sum _ hB]
  apply congrArg Measure.sum
  funext k
  by_cases hk : k = e
  · subst k
    simp only [update_self, restrict_dirac' hB, mem_prod, mem_Iic, mem_univ, and_true]
    rw [ite_eq_right (not_le_of_gt (Real.lt_toNNReal_iff_coe_lt.mpr hx)),
      ite_eq_right (not_le_of_gt (Real.lt_toNNReal_iff_coe_lt.mpr hy))]
  · rw [update_of_ne hk, update_of_ne hk]

private theorem cutGraph_update_of_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (e : T.1.edgeSet) [DecidableEq T.1.edgeSet]
    {u x y : ℝ} (hx : u ≤ x) (hy : u ≤ y) :
    cayleyCutGraph T (Function.update τ e x) u.toNNReal =
      cayleyCutGraph T (Function.update τ e y) u.toNNReal := by
  apply congrArg T.1.deleteEdges
  congr 1
  ext k
  by_cases hk : k = e
  · subst k
    simpa only [mem_ofPred_eq, Function.update_self] using
      (iff_of_false (not_lt_of_ge (Real.toNNReal_le_toNNReal hx))
        (not_lt_of_ge (Real.toNNReal_le_toNNReal hy)))
  · simp [Function.update_of_ne hk]

private theorem norm_cayleyStoppedCenteredCutCount_le {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i j : Fin n) (t : ℝ≥0) :
    ‖cayleyStoppedCenteredCutCount T i j t τ‖ ≤ (n : ℝ) / Real.sqrt n + (t : ℝ) := by
  rw [cayleyStoppedCenteredCutCount_eq_min]
  exact (norm_cayleyCenteredCutCount_le T τ i _).trans <|
    add_le_add le_rfl (show ((min t (cayleySeparationTime T τ i j) : ℝ≥0) : ℝ) ≤ t from
      min_le_left _ _)

private theorem clippedSeparation_eq_revealed {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (i j : Fin n) (t : ℝ≥0) :
    min t (cayleySeparationTime T τ i j) =
      min t (cayleySeparationTime T
        (cayleyRevealedClocks T t (cayleyCutPointMeasure T τ)) i j) := by
  by_cases hij : i = j
  · subst j
    simp only [cayleySeparationTime_eq_zero]
  · apply le_antisymm
    · refine le_min (min_le_left _ _) ?_
      apply (reachable_iff_le_cayleySeparationTime T _ hij _).mp
      rw [← cayleyCutGraph_eq_revealed T τ (min_le_left _ _)]
      exact (reachable_iff_le_cayleySeparationTime T τ hij _).mpr (min_le_right _ _)
    · refine le_min (min_le_left _ _) ?_
      apply (reachable_iff_le_cayleySeparationTime T _ hij _).mp
      rw [cayleyCutGraph_eq_revealed T τ (min_le_left _ _)]
      exact (reachable_iff_le_cayleySeparationTime T _ hij _).mpr (min_le_right _ _)

private theorem stronglyMeasurable_history_cayleyStoppedCenteredCutCount {n : ℕ}
    (T : LabelledTree n) (i j : Fin n) (t : ℝ≥0) :
    StronglyMeasurable[cayleyClockFiltration T t] (cayleyStoppedCenteredCutCount T i j t) := by
  let _ : DiscreteMeasurableSpace (Fin n × Fin n) := inferInstance
  let _ : DiscreteMeasurableSpace (Sym2 (Fin n)) := ⟨fun A => by
    change MeasurableSet (Quot.mk (Sym2.Rel (Fin n)) ⁻¹' A)
    exact MeasurableSet.of_discrete⟩
  let _ : MeasurableSingletonClass T.1.edgeSet := inferInstance
  have hclocks : Measurable (cayleyRevealedClocks T t) :=
    Measurable.of_eval fun e =>
      (CayleyCutCompensatorAux.measurable_revealedClock t e).coe_nnreal_real
  have hm := (measurable_cayleyStoppedCenteredCutCount T i j t).comp hclocks
  have he (τ : T.1.edgeSet → ℝ) :
      cayleyStoppedCenteredCutCount T i j t τ = cayleyStoppedCenteredCutCount T i j t
        (cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ))) := by
    have hre : cayleyRevealedClocks T t ((cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ)) =
        cayleyRevealedClocks T t (cayleyCutPointMeasure T τ) := by
      funext e
      exact congrArg ((↑) : ℝ≥0 → ℝ) (CayleyCutCompensatorAux.revealedClock_restrict_history
        t e (cayleyCutPointMeasure T τ))
    rw [hre, cayleyStoppedCenteredCutCount_eq_min, cayleyStoppedCenteredCutCount_eq_min]
    rw [centered_eq_revealed_of_le T τ i (min_le_left _ _), clippedSeparation_eq_revealed T]
  apply Measurable.stronglyMeasurable
  intro A hA
  change MeasurableSet[MeasurableSpace.comap
    (fun τ : T.1.edgeSet → ℝ => (cayleyCutPointMeasure T τ).restrict (Iic t ×ˢ univ))
    inferInstance] (cayleyStoppedCenteredCutCount T i j t ⁻¹' A)
  exact ⟨_, hm hA, Set.ext fun τ => by simp only [mem_preimage, Function.comp_apply, he τ]⟩

open Function CayleyCutCompensatorAuxClock CayleyCutCompensatorAuxProcess in
private noncomputable def lineageWeight {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (e : T.1.edgeSet) (z : ℝ × (T.1.edgeSet → ℝ)) : ℝ := by
  classical
  let G := cayleyCutGraph T z.2 z.1.toNNReal
  exact if (∃ v ∈ e.val, G.Reachable i v) ∧ (∀ k ∈ j, i ≠ k ∧ G.Reachable i k)
    then 1 else 0

private theorem lineageWeight_zero_or_one {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (e : T.1.edgeSet) (z : ℝ × (T.1.edgeSet → ℝ)) :
    lineageWeight T i j e z = 0 ∨ lineageWeight T i j e z = 1 := by
  unfold lineageWeight
  dsimp only
  split_ifs <;> simp

private theorem measurable_lineageWeight {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (e : T.1.edgeSet) : Measurable (lineageWeight T i j e) := by
  have hm (v : Fin n) := measurable_cayleyCutGraph_reachable T _ measurable_snd _
    measurable_fst.real_toNNReal i v
  apply Measurable.ite _ measurable_const measurable_const
  have he := Measurable.exists fun v => Measurable.and (measurable_const (a := v ∈ e.val)) (hm v)
  apply (he.and ?_).setOf
  apply Measurable.forall
  intro k
  exact Measurable.imp measurable_const (Measurable.and measurable_const (hm k))

private theorem lineageWeight_update {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) [DecidableEq T.1.edgeSet]
    (f e : T.1.edgeSet) (u : ℝ) (τ : T.1.edgeSet → ℝ) (x y : ℝ)
    (hx : u ≤ x) (hy : u ≤ y) :
    lineageWeight T i j f (u, Function.update τ e x) =
      lineageWeight T i j f (u, Function.update τ e y) := by
  unfold lineageWeight
  dsimp only
  rw [cutGraph_update_of_le T τ e hx hy]

open scoped Classical in
private theorem live_component_edges_card {n : ℕ} (T : LabelledTree n)
    (τ : T.1.edgeSet → ℝ) (u : ℝ≥0) (i : Fin n) :
    (Finset.univ.filter fun e : T.1.edgeSet =>
      u ≤ (τ e).toNNReal ∧ ∃ v ∈ e.val, (cayleyCutGraph T τ u).Reachable i v).card + 1 =
        (cayleyComponent T τ u i).card := by
  classical
  let G := cayleyCutGraph T τ u
  have hle : G ≤ T.1 := T.1.deleteEdges_le _
  have hcard := CayleyCutCompensatorAuxGraph.card_reachable_edges T.2.isAcyclic hle i
  have hcomp : (Finset.univ.filter (G.Reachable i)) = cayleyComponent T τ u i := by
    unfold cayleyComponent
    exact Finset.filter_congr fun _ _ => Iff.rfl
  rw [hcomp] at hcard
  have hfilter := Finset.filter_congr (s := (Finset.univ : Finset T.1.edgeSet))
    (fun e _ => and_congr (cayleyCutGraph_edgeSet_iff T τ u e).symm
      (Iff.rfl : (∃ v ∈ e.val, G.Reachable i v) ↔ _))
  exact (congrArg (fun S : Finset T.1.edgeSet => S.card + 1) hfilter).trans hcard

private noncomputable def lineageHorizon {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (τ : T.1.edgeSet → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  j.elim t (fun k => min t (cayleySeparationTime T τ i k))

private theorem lineageHorizon_le {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (τ : T.1.edgeSet → ℝ) (t : ℝ≥0) :
    lineageHorizon T i j τ t ≤ t := by
  cases j
  · exact le_rfl
  · exact min_le_left _ _

private theorem le_lineageHorizon_iff {n : ℕ} (T : LabelledTree n)
    (i : Fin n) (j : Option (Fin n)) (τ : T.1.edgeSet → ℝ) (t u : ℝ≥0) (hu : 0 < u) :
    u ≤ lineageHorizon T i j τ t ↔
      u ≤ t ∧ (∀ k ∈ j, i ≠ k ∧ (cayleyCutGraph T τ u).Reachable i k) := by
  cases j with
  | none => simp [lineageHorizon]
  | some k =>
    by_cases h : i = k
    · subst k
      simp [lineageHorizon, cayleySeparationTime_eq_zero, not_le_of_gt hu]
    · simp [lineageHorizon, h, reachable_iff_le_cayleySeparationTime T τ h]

open scoped Classical in
open CayleyCutCompensatorAuxProcess in
private theorem lineage_compensator_eq {n : ℕ} (T : LabelledTree n) (i : Fin n)
    (j : Option (Fin n)) (t : ℝ≥0) (τ : T.1.edgeSet → ℝ) (hτ : ∀ e, 0 < τ e) :
    (Real.sqrt n)⁻¹ * integratedRate (Real.sqrt n)⁻¹ (lineageWeight T i j) t τ =
      cayleyCutCompensator T τ i (lineageHorizon T i j τ t) := by
  classical
  let rate := (Real.sqrt n)⁻¹
  let b := lineageHorizon T i j τ t
  change rate * integratedRate rate (lineageWeight T i j) t τ = cayleyCutCompensator T τ i b
  have htotal (u : ℝ) :
      (∑ e : T.1.edgeSet, if u.toNNReal ≤ (τ e).toNNReal ∧
        ∃ v ∈ e.val, (cayleyCutGraph T τ u.toNNReal).Reachable i v then (1 : ℝ) else 0) =
        ((cayleyComponent T τ u.toNNReal i).card : ℝ) - 1 := by
    have he := congrArg (Nat.cast : ℕ → ℝ) (live_component_edges_card T τ u.toNNReal i)
    simp only [Finset.card_filter, Nat.cast_add, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero] at he
    linarith
  have hrate (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) t) :
      rate * jumpRate rate (lineageWeight T i j) u τ =
        (Iic (b : ℝ)).indicator
          (fun u => (((cayleyComponent T τ u.toNNReal i).card : ℝ) - 1) / n) u := by
    have hu' : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu.1
    have ht : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    have hg : u ∈ Iic (b : ℝ) ↔
        ∀ k ∈ j, i ≠ k ∧ (cayleyCutGraph T τ u.toNNReal).Reachable i k := by
      rw [mem_Iic, ← Real.toNNReal_le_iff_le_coe, le_lineageHorizon_iff T i j τ t _ hu',
        and_iff_right ht]
    have hmem (e : T.1.edgeSet) : τ e ∈ Ici u ↔ u.toNNReal ≤ (τ e).toNNReal := by
      rw [mem_Ici, Real.toNNReal_le_iff_le_coe, Real.coe_toNNReal _ (hτ e).le]
    by_cases hb : u ∈ Iic (b : ℝ)
    · rw [indicator_of_mem hb, jumpRate, ← mul_assoc]
      have hsum (e : T.1.edgeSet) :
          (Ici u).indicator (fun _ => lineageWeight T i j e (u, τ)) (τ e) =
            if u.toNNReal ≤ (τ e).toNNReal ∧
              ∃ v ∈ e.val, (cayleyCutGraph T τ u.toNNReal).Reachable i v then 1 else 0 := by
        by_cases h : τ e ∈ Ici u
        · rw [indicator_of_mem h]
          unfold lineageWeight
          dsimp only
          simp only [(hmem e).mp h, true_and]
          exact if_congr (and_iff_left (hg.mp hb)) rfl rfl
        · rw [indicator_of_notMem h]
          simp only [(hmem e).not.mp h, false_and, ite_false]
      simp_rw [hsum]
      rw [htotal, show rate * rate = (n : ℝ)⁻¹ by
        change (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt n)⁻¹ = _
        rw [← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
      rw [div_eq_mul_inv, mul_comm]
    · rw [indicator_of_notMem hb, jumpRate]
      have hz (e : T.1.edgeSet) : lineageWeight T i j e (u, τ) = 0 := by
        unfold lineageWeight
        dsimp only
        exact ite_eq_right (fun h => hg.not.mp hb h.2)
      simp [hz, indicator_apply]
  unfold integratedRate cayleyCutCompensator
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioc hrate,
    setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
    min_eq_right (show (b : ℝ) ≤ t from lineageHorizon_le T i j τ t)]

open scoped Classical in
open CayleyCutCompensatorAuxProcess in
private theorem lineage_centered_eq {n : ℕ} (T : LabelledTree n) (i : Fin n)
    (j : Option (Fin n)) (t : ℝ≥0) (τ : T.1.edgeSet → ℝ) (hτ : ∀ e, 0 < τ e) :
    (Real.sqrt n)⁻¹ * centered (Real.sqrt n)⁻¹ (lineageWeight T i j) t τ =
      cayleyCenteredCutCount T i (lineageHorizon T i j τ t) τ := by
  classical
  let rate := (Real.sqrt n)⁻¹
  let b := lineageHorizon T i j τ t
  have hcount : jumpSum (lineageWeight T i j) (Ioc 0 (t : ℝ)) τ =
      (cayleyEffectiveCutCount T τ i b : ℝ) := by
    simp only [jumpSum, cayleyEffectiveCutCount, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hpos : 0 < (τ e).toNNReal := Real.toNNReal_pos.mpr (hτ e)
    have ht : τ e ≤ (t : ℝ) ↔ (τ e).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.symm
    have hb : (τ e).toNNReal ≤ b ↔ (τ e).toNNReal ≤ t ∧
        ∀ k ∈ j, i ≠ k ∧ (cayleyCutGraph T τ (τ e).toNNReal).Reachable i k :=
      le_lineageHorizon_iff T i j τ t _ hpos
    simp only [hb, ← ht, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, lineageWeight,
      indicator_apply, mem_Ioc, hτ e, true_and]
    by_cases hs : τ e ≤ (t : ℝ)
    · simp only [hs, ite_true, true_and]
      exact if_congr and_comm rfl rfl
    · simp only [hs, ite_false, false_and]
  change rate * centered rate (lineageWeight T i j) t τ = _
  have hi : rate * integratedRate rate (lineageWeight T i j) t τ =
      cayleyCutCompensator T τ i b := lineage_compensator_eq T i j t τ hτ
  rw [centered, mul_sub, hcount, hi, cayleyCenteredCutCount, div_eq_mul_inv, mul_comm rate]

open CayleyCutCompensatorAuxClock CayleyCutCompensatorAuxProcess in
private theorem lineage_martingale {n : ℕ} (T : LabelledTree n) (i : Fin n) (j : Option (Fin n))
    (X : ℝ≥0 → (T.1.edgeSet → ℝ) → ℝ)
    (hX : ∀ t τ, X t τ = cayleyCenteredCutCount T i (lineageHorizon T i j τ t) τ)
    (ha : StronglyAdapted (cayleyClockFiltration T) X)
    (hi : ∀ t, Integrable (X t) (cayleyClockLaw T)) :
    Martingale X (cayleyClockFiltration T) (cayleyClockLaw T) := by
  classical
  let _ := isProbabilityMeasure_cayleyClockLaw T
  let rate := (Real.sqrt n)⁻¹
  have hn : 0 < n := (Nat.zero_le i.val).trans_lt i.isLt
  have hr : 0 < rate := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have hre (t : ℝ≥0) : X t =ᵐ[cayleyClockLaw T]
      fun τ => rate * centered rate (lineageWeight T i j) t τ := by
    filter_upwards [ae_clock_pos (E := T.1.edgeSet) hr] with τ hτ
    exact (hX t τ).trans (lineage_centered_eq T i j t τ hτ).symm
  refine ⟨ha, fun s t hst => ?_⟩
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((cayleyClockFiltration T).le s) (hi t)
    (fun _ _ _ => (hi s).integrableOn) (fun A hA _ => ?_) (ha s).aestronglyMeasurable
  have hAm := (cayleyClockFiltration T).le s _ hA
  have he : ∀ e u τ x, (s : ℝ) < u → u ≤ x →
      (Function.update τ e x ∈ A ↔ Function.update τ e u ∈ A) := by
    intro e u τ x hu hx
    change MeasurableSet[MeasurableSpace.comap
      (fun τ : T.1.edgeSet → ℝ => (cayleyCutPointMeasure T τ).restrict (Iic s ×ˢ univ))
      inferInstance] A at hA
    obtain ⟨B, _, rfl⟩ := hA
    simp only [mem_preimage, history_update_of_lt T τ e (hu.trans_le hx) hu]
  have hI (r : ℝ) (hr' : r ∈ Icc (s : ℝ) t) :
      Integrable (centered rate (lineageWeight T i j) r) (clockLaw rate) := by
    have hr0 := s.coe_nonneg.trans hr'.1
    have h := (hi r.toNNReal).congr (hre r.toNNReal)
    rw [Real.coe_toNNReal _ hr0] at h
    change Integrable (centered rate (lineageWeight T i j) r) (cayleyClockLaw T)
    convert h.const_mul rate⁻¹ using 1
    funext τ
    exact (inv_mul_cancel_left₀ hr.ne' _).symm
  have h := setIntegral_centered_eq hr (measurable_lineageWeight T i j) 1 zero_le_one
    (fun e z => by rcases lineageWeight_zero_or_one T i j e z with h | h <;> simp [h])
    (fun f u τ x _ hx => lineageWeight_update T i j f f u τ x u hx le_rfl)
    s.coe_nonneg (show (s : ℝ) ≤ t from hst) hAm he hI
  rw [setIntegral_congr_ae hAm ((hre s).mono fun _ h _ => h),
    setIntegral_congr_ae hAm ((hre t).mono fun _ h _ => h),
    integral_const_mul, integral_const_mul]
  exact congrArg (rate * ·) h

open CayleyCutCompensatorAuxClock CayleyCutCompensatorAuxProcess in
private theorem lineage_sq_le {n : ℕ} (T : LabelledTree n) (i : Fin n) (j : Option (Fin n))
    (t : ℝ≥0) :
    ∫ τ, (cayleyCenteredCutCount T i (lineageHorizon T i j τ t) τ) ^ 2 ∂cayleyClockLaw T ≤
      (t : ℝ) / Real.sqrt n := by
  classical
  let _ := isProbabilityMeasure_cayleyClockLaw T
  let rate := (Real.sqrt n)⁻¹
  have hn : 0 < n := (Nat.zero_le i.val).trans_lt i.isLt
  have hr : 0 < rate := inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  calc
    _ = ∫ τ, rate ^ 2 * (centered rate (lineageWeight T i j) t τ) ^ 2 ∂cayleyClockLaw T := by
      apply integral_congr_ae
      filter_upwards [ae_clock_pos (E := T.1.edgeSet) hr] with τ hτ
      rw [← lineage_centered_eq T i j t τ hτ, mul_pow]
    _ = rate ^ 2 * ∫ τ, integratedRate rate (lineageWeight T i j) t τ ∂cayleyClockLaw T := by
      rw [integral_const_mul]
      exact congrArg (rate ^ 2 * ·) (integral_centered_sq_eq hr
        (measurable_lineageWeight T i j) (lineageWeight_zero_or_one T i j)
        (fun f e u τ x y _ => lineageWeight_update T i j f e u τ x y) t.coe_nonneg)
    _ = rate * ∫ τ, rate * integratedRate rate (lineageWeight T i j) t τ ∂cayleyClockLaw T := by
      rw [integral_const_mul, ← mul_assoc, pow_two]
    _ ≤ _ := by
      rw [div_eq_mul_inv, mul_comm (t : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hr.le
      calc
        _ ≤ ∫ _ : T.1.edgeSet → ℝ, (t : ℝ) ∂cayleyClockLaw T := by
          apply integral_mono_of_nonneg
          · filter_upwards [] with τ
            apply mul_nonneg hr.le
            apply integral_nonneg
            intro u
            unfold jumpRate
            apply mul_nonneg hr.le (Finset.sum_nonneg fun e _ => ?_)
            by_cases h : τ e ∈ Ici u
            · rw [indicator_of_mem h]
              rcases lineageWeight_zero_or_one T i j e (u, τ) with h | h <;> simp [h]
            · rw [indicator_of_notMem h]
          · exact integrable_const _
          · filter_upwards [ae_clock_pos (E := T.1.edgeSet) hr] with τ hτ
            rw [lineage_compensator_eq T i j t τ hτ]
            exact (le_abs_self _).trans ((norm_cayleyCutCompensator_le T τ i _).trans
              (show ((lineageHorizon T i j τ t : ℝ≥0) : ℝ) ≤ t from lineageHorizon_le T i j τ t))
        _ = _ := by simp

/-- One target's compensated process is a martingale for the natural edge-cut history.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem martingale_cayleyCenteredCutCount {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i : Fin n) :
    Martingale (cayleyCenteredCutCount T i) (cayleyClockFiltration T) (cayleyClockLaw T) := by
  let _ := isProbabilityMeasure_cayleyClockLaw T
  exact lineage_martingale T i none (cayleyCenteredCutCount T i) (fun _ _ => rfl)
    (stronglyMeasurable_history_cayleyCenteredCutCount T i) fun t =>
      Integrable.of_bound ((stronglyMeasurable_history_cayleyCenteredCutCount T i t).mono
        ((cayleyClockFiltration T).le t)).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun τ => norm_cayleyCenteredCutCount_le T τ i t)

/-- One target's compensated process is square-integrable at every horizon.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem integrable_sq_cayleyCenteredCutCount {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i : Fin n) (t : ℝ≥0) :
    Integrable (fun τ => (cayleyCenteredCutCount T i t τ) ^ 2) (cayleyClockLaw T) := by
  let _ := isProbabilityMeasure_cayleyClockLaw T
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := by fun_prop
  have hcount : Measurable fun τ : T.1.edgeSet → ℝ =>
      (cayleyEffectiveCutCount T τ i t : ℝ) / Real.sqrt n :=
    (hcast.comp (measurable_cayleyEffectiveCutCount T i t)).div_const _
  have hmeas : Measurable fun τ : T.1.edgeSet → ℝ => cayleyCenteredCutCount T i t τ := by
    unfold cayleyCenteredCutCount
    exact hcount.sub (measurable_cayleyCutCompensator T i t)
  apply Integrable.of_bound (hmeas.pow_const 2).aestronglyMeasurable
    (((n : ℝ) / Real.sqrt n + t) ^ 2)
  filter_upwards [] with τ
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_cayleyCenteredCutCount_le T τ i t) 2

/-- One target's compensated process has horizon-`t` mean square at most `t / √n`.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem integral_sq_cayleyCenteredCutCount_le {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i : Fin n) (t : ℝ≥0) :
    ∫ τ, (cayleyCenteredCutCount T i t τ) ^ 2 ∂cayleyClockLaw T ≤
      (t : ℝ) / Real.sqrt n := by
  exact lineage_sq_le T i none t

/-- The compensated process stopped at the separation of two targets is a martingale, proved by
the same weighted-clock argument with an inclusive separation cutoff. An `L²` bound on the
post-separation increment is a separate step, not part of this statement.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem martingale_cayleyStoppedCenteredCutCount {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i j : Fin n) :
    Martingale
      (cayleyStoppedCenteredCutCount T i j) (cayleyClockFiltration T) (cayleyClockLaw T) := by
  let _ := isProbabilityMeasure_cayleyClockLaw T
  exact lineage_martingale T i (some j) (cayleyStoppedCenteredCutCount T i j)
    (fun t τ => cayleyStoppedCenteredCutCount_eq_min T i j t τ)
    (stronglyMeasurable_history_cayleyStoppedCenteredCutCount T i j) fun t =>
      Integrable.of_bound (measurable_cayleyStoppedCenteredCutCount T i j t).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun τ => norm_cayleyStoppedCenteredCutCount_le T τ i j t)

/-- The stopped compensated process is square-integrable at every horizon.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem integrable_sq_cayleyStoppedCenteredCutCount {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i j : Fin n) (t : ℝ≥0) :
    Integrable (fun τ => (cayleyStoppedCenteredCutCount T i j t τ) ^ 2)
      (cayleyClockLaw T) := by
  let _ := isProbabilityMeasure_cayleyClockLaw T
  apply Integrable.of_bound
    ((measurable_cayleyStoppedCenteredCutCount T i j t).pow_const 2).aestronglyMeasurable
    (((n : ℝ) / Real.sqrt n + t) ^ 2)
  filter_upwards [] with τ
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_cayleyStoppedCenteredCutCount_le T τ i j t) 2

/-- The stopped compensated process has horizon-`t` mean square at most `t / √n`.
The positive-size hypothesis follows from `T`; it is retained uniformly across these results. -/
@[nolint unusedArguments]
theorem integral_sq_cayleyStoppedCenteredCutCount_le {n : ℕ} (_hn : 0 < n)
    (T : LabelledTree n) (i j : Fin n) (t : ℝ≥0) :
    ∫ τ, (cayleyStoppedCenteredCutCount T i j t τ) ^ 2 ∂cayleyClockLaw T ≤
      (t : ℝ) / Real.sqrt n := by
  simpa only [cayleyStoppedCenteredCutCount_eq_min, lineageHorizon, Option.elim_some] using
    lineage_sq_le T i (some j) t

end BGW.Fragmentation
