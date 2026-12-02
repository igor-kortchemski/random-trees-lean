/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.CayleyPairDistance
public import BGW.Probability.CompetingClocks
public import BGW.Fragmentation.CayleyCutComparisonAuxClock
public import BGW.Fragmentation.CayleyCutComparisonAuxOutput
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxMeasure
import BGW.Fragmentation.CayleyCutComparisonAuxLate
import BGW.Fragmentation.CayleyCutComparisonAuxError
public import BGW.Fragmentation.CayleyCutComparisonAuxHistory
import BGW.Fragmentation.CayleyCutComparisonAuxPrefix

/-!
# Cayley cutting and comparison with actual edge cuts

The discrete cutting recursion tracks ordered blocks and the original target labels.
Each detached block with targets is joined at its transformed output root.
The common clocks drive both the recursion and the lineage counts in the original tree.
The good event excludes an auxiliary stop in any call through the comparison horizon.

The Brownian cut-tree identity is Bertoin–Miermont (2013), Lemma 5 and Theorem 1.
The construction follows Bertoin–Miermont and Addario-Berry, Dieuleveut and Goldschmidt
as presented in [KortchemskiThevenin2023] §2. The finite comparison uses the common-clock lineage
counts and
the recursive Cayley law to approach the root and pair distance formulas in
[KortchemskiThevenin2023] §2.
-/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Probability
open scoped BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Two labels have separated by time `t` when an input-path edge has fired. For distinct labels
and nonnegative time, this agrees with L4's `cayleySeparationTime`. -/
def SeparatedBy {n k : ℕ} (run : CommonClockRun n k) (i j : Fin n) (t : ℝ) : Prop :=
  let G := run.input.1
  let onPath (u : Fin n) := G.dist i u + G.dist u j = G.dist i j
  ∃ u v, G.Adj u v ∧ onPath u ∧ onPath v ∧ run.edgeClock s(u, v) ≤ t

/-- Actual cuts through `t` in target `i`'s component just before each cut.
The order on labels counts each undirected edge once. For nonnegative time and positive clocks,
this agrees with L4's `cayleyEffectiveCutCount`. -/
def actualCutCount {n k : ℕ} (run : CommonClockRun n k) (i : Fin k) (t : ℝ) : ℕ :=
  Nat.card {e : Fin n × Fin n //
    let time := run.edgeClock s(e.1, e.2)
    e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ time ≤ t ∧
      ∀ before < time, ¬SeparatedBy run (run.targets i) e.1 before ∧
        ¬SeparatedBy run (run.targets i) e.2 before}
/-- Number of late actual cuts on target `i`'s lineage. -/
def lateCutCount {n k : ℕ} (run : CommonClockRun n k) (i : Fin k) (T : ℝ) : ℕ :=
  Nat.card {e : Fin n × Fin n //
    let time := run.edgeClock s(e.1, e.2)
    e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ T < time ∧
      ∀ before < time, ¬SeparatedBy run (run.targets i) e.1 before ∧
        ¬SeparatedBy run (run.targets i) e.2 before}
/-- Matrix made from root lineage counts and strictly post-separation pair counts. Pairs still
together at `T`, coincident marks and the diagonal have zero entries. -/
def horizonDistanceMatrix {n k : ℕ} (run : CommonClockRun n k) (T : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let postSeparationCutCount (i j : Fin k) :=
    Nat.card {e : Fin n × Fin n //
      let time := run.edgeClock s(e.1, e.2)
      e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ time ≤ T ∧
        (∃ before < time, SeparatedBy run (run.targets i) (run.targets j) before) ∧
        ∀ before < time, ¬SeparatedBy run (run.targets i) e.1 before ∧
          ¬SeparatedBy run (run.targets i) e.2 before}
  fun i j => if i = j then 0 else Fin.cases
    (Fin.cases 0 (fun b => (actualCutCount run b T : ℝ) / Real.sqrt n) j)
    (fun a => Fin.cases ((actualCutCount run a T : ℝ) / Real.sqrt n)
      (fun b => if run.targets a = run.targets b then 0 else
        ((postSeparationCutCount a b + postSeparationCutCount b a : ℕ) : ℝ) /
          Real.sqrt n) j) i

private theorem measurable_runFields {n k : ℕ} :
    Measurable (fun run : CommonClockRun n k =>
      (run.input, run.targets, run.history, run.clocks)) := comap_measurable _

private theorem measurable_runEdgeClock {n k : ℕ} (e : Sym2 (Fin n)) :
    Measurable (fun run : CommonClockRun n k => run.edgeClock e) :=
  (measurable_pi_apply (Sum.inl e : CayleyClockLabel n)).comp
    (measurable_runFields (n := n) (k := k)).snd.snd.snd

private def inputPathEdge {n : ℕ} (tree : LabelledTree n) (a b u v : Fin n) : Prop :=
  s(u, v) ∈ (CayleyCutComparisonAux.treePath tree.2 a b).val.edges

private theorem measurable_inputPathEdge {n k : ℕ} (i : Fin k)
    (b : (Fin k → Fin n) → Fin n) (u v : Fin n) :
    Measurable (fun run : CommonClockRun n k =>
      inputPathEdge run.input (run.targets i) (b run.targets) u v) :=
  (measurable_of_countable (fun p : LabelledTree n × (Fin k → Fin n) =>
    inputPathEdge p.1 (p.2 i) (b p.2) u v)).comp
      (measurable_runFields.fst.prodMk measurable_runFields.snd.fst)

private theorem measurable_separatedBefore {n k : ℕ} (i : Fin k)
    (b : (Fin k → Fin n) → Fin n) {t : CommonClockRun n k → ℝ} (ht : Measurable t) :
    Measurable (fun run => ∃ before < t run, SeparatedBy run (run.targets i) (b run.targets) before)
      := by
  have heq : (fun run => ∃ before < t run, SeparatedBy run (run.targets i) (b run.targets) before) =
      fun run => ∃ u v, inputPathEdge run.input (run.targets i) (b run.targets) u v ∧
        run.edgeClock s(u, v) < t run := by
    funext run
    apply propext
    constructor
    · rintro ⟨before, htime, u, v, hu, hv, hw, hclock⟩
      exact ⟨u, v, (CayleyCutComparisonAux.mem_treePathEdges_iff run.input.2).mpr ⟨hu, hv, hw⟩,
        hclock.trans_lt htime⟩
    · rintro ⟨u, v, hedge, hclock⟩
      obtain ⟨hu, hv, hw⟩ := (CayleyCutComparisonAux.mem_treePathEdges_iff run.input.2).mp hedge
      exact ⟨run.edgeClock s(u, v), hclock, u, v, hu, hv, hw, le_rfl⟩
  rw [heq]
  exact Measurable.exists fun u => Measurable.exists fun v =>
    (measurable_inputPathEdge i b u v).and ((measurable_runEdgeClock _).lt ht)

private theorem measurable_actualCutPredicate {n k : ℕ} (i : Fin k) (T : ℝ)
    (e : Fin n × Fin n) :
    Measurable (fun run : CommonClockRun n k =>
      let time := run.edgeClock s(e.1, e.2)
      e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ time ≤ T ∧
        ∀ before < time, ¬SeparatedBy run (run.targets i) e.1 before ∧
          ¬SeparatedBy run (run.targets i) e.2 before) := by
  have hAdj : Measurable (fun run : CommonClockRun n k => run.input.1.Adj e.1 e.2) :=
    (measurable_of_countable fun tree : LabelledTree n => tree.1.Adj e.1 e.2).comp
      measurable_runFields.fst
  have htime := measurable_runEdgeClock (k := k) s(e.1, e.2)
  have h₁ := (measurable_separatedBefore i (fun _ => e.1) htime).not
  have h₂ := (measurable_separatedBefore i (fun _ => e.2) htime).not
  convert (measurable_const.and (hAdj.and ((htime.le' measurable_const).and (h₁.and h₂))))
    using 1
  funext run
  apply propext
  simp only [not_exists, not_and]
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  exact ⟨fun h => ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩,
    fun ⟨h₁, h₂⟩ t ht => ⟨h₁ t ht, h₂ t ht⟩⟩

private theorem measurable_scaledActualCutCount {n k : ℕ} (i : Fin k) (T : ℝ) :
    Measurable (fun run : CommonClockRun n k => (actualCutCount run i T : ℝ) / Real.sqrt n) := by
  have h : Measurable (fun run : CommonClockRun n k => actualCutCount run i T) :=
    CayleyCutComparisonAux.measurable_natCard _ (measurable_actualCutPredicate i T)
  exact ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp h).div_const _

/-- The horizon distance matrix is measurable at each fixed horizon. -/
theorem measurable_horizonDistanceMatrix {n k : ℕ} (T : ℝ) :
    Measurable (fun run : CommonClockRun n k => horizonDistanceMatrix run T) := by
  classical
  let post (a b : Fin k) (run : CommonClockRun n k) :=
    Nat.card {e : Fin n × Fin n //
      let time := run.edgeClock s(e.1, e.2)
      e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ time ≤ T ∧
        (∃ before < time, SeparatedBy run (run.targets a) (run.targets b) before) ∧
        ∀ before < time, ¬SeparatedBy run (run.targets a) e.1 before ∧
          ¬SeparatedBy run (run.targets a) e.2 before}
  have hp (a b : Fin k) : Measurable (post a b) := by
    apply CayleyCutComparisonAux.measurable_natCard
    intro e
    have hh := measurable_separatedBefore a (fun f => f b)
      (measurable_runEdgeClock (k := k) s(e.1, e.2))
    convert (hh.and (measurable_actualCutPredicate a T e)) using 1
    funext run
    apply propext
    dsimp only
    tauto
  refine CayleyCutComparisonAux.measurable_countMatrix
    (fun b run => (actualCutCount run b T : ℝ) / Real.sqrt n)
    (fun a b run => ((post a b run + post b a run : ℕ) : ℝ) / Real.sqrt n)
    (fun a b run => run.targets a = run.targets b) (measurable_scaledActualCutCount · T) ?_ ?_
  · intro a b
    have hAdd : Measurable (fun p : ℕ × ℕ => ((p.1 + p.2 : ℕ) : ℝ)) :=
      measurable_of_countable _
    exact (hAdd.comp ((hp a b).prodMk (hp b a))).div_const _
  · intro a b
    exact (measurable_of_countable (fun f : Fin k → Fin n => f a = f b)).comp
      measurable_runFields.snd.fst

/-- Output graph distance divided by `√n`, on the output root and original sampled labels. -/
def scaledOutputDistanceMatrix {n k : ℕ} (run : CommonClockRun n k) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  fun i j => (markedDistanceMatrix (rawOutput run.history).graph
    (rawOutput run.history).root run.targets i j : ℝ) / Real.sqrt n

/-- The scaled output distance matrix is measurable. -/
theorem measurable_scaledOutputDistanceMatrix {n k : ℕ} :
    Measurable (fun run : CommonClockRun n k => scaledOutputDistanceMatrix run) := by
  let f : CommonClockRun n k → (Fin k → Fin n) × RawCallHistory n :=
    fun run => (run.targets, run.history)
  let g (p : (Fin k → Fin n) × RawCallHistory n) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    fun i j => (markedDistanceMatrix (rawOutput p.2).graph
      (rawOutput p.2).root p.1 i j : ℝ) / Real.sqrt n
  have hm : Measurable (fun run : CommonClockRun n k =>
      (run.input, run.targets, run.history, run.clocks)) := comap_measurable _
  have hf : Measurable f := hm.snd.fst.prodMk hm.snd.snd.fst
  have hg : Measurable g := CayleyCutComparisonAux.measurable_of_countable_discrete_prod g
  change Measurable (g ∘ f)
  exact hg.comp hf

/-- No auxiliary stop by `T`, and every pair of distinct target labels separated by `T`. -/
def GoodClockEvent {n k : ℕ} (run : CommonClockRun n k) (T : ℝ) : Prop :=
  ¬AuxiliaryStopBy run.edgeClock run.stopClock run.history 0 T ∧
  ∀ i j : Fin k, run.targets i ≠ run.targets j →
    SeparatedBy run (run.targets i) (run.targets j) T

open scoped Matrix.Norms.Elementwise in
/-- Entrywise sup error between the scaled output and horizon matrices. In its bounds, `2 * k - 1`
uses natural subtraction and is exact for `k ≥ 1`, which common-clock validity forces. -/
def markedDistanceError {n k : ℕ} (run : CommonClockRun n k) (T : ℝ) : ℝ :=
  ‖scaledOutputDistanceMatrix run - horizonDistanceMatrix run T‖

open CayleyCutComparisonAux.Error
open scoped symmDiff

private theorem reach_before_iff {n k : ℕ} (run : CommonClockRun n k)
    (u v : Fin n) (t : ℝ) :
    (before run.input.val run.edgeClock t).Reachable u v ↔
      ∀ a < t, ¬SeparatedBy run u v a := by
  rw [before, reachable_deleteEdges_iff run.input.property]
  simpa only [Set.mem_ofPred_eq, not_lt, SeparatedBy] using
    (CayleyCutComparisonAux.noEarlierSeparation_iff run.input.property u v run.edgeClock t).symm

private theorem reach_after_iff {n k : ℕ} (run : CommonClockRun n k)
    (u v : Fin n) (T : ℝ) :
    (run.input.val.deleteEdges {e | run.edgeClock e ≤ T}).Reachable u v ↔
      ¬SeparatedBy run u v T := by
  rw [reachable_deleteEdges_iff run.input.property]
  constructor
  · intro hn ⟨a, b, hab, ha, hb, ht⟩
    exact hn s(a, b) ((CayleyCutComparisonAux.mem_treePathEdges_iff run.input.property).mpr
      ⟨hab, ha, hb⟩) ht
  · intro hn e he
    induction e using Sym2.ind with
    | h a b =>
      intro ht
      obtain ⟨hab, ha, hb⟩ :=
        (CayleyCutComparisonAux.mem_treePathEdges_iff run.input.property).mp he
      exact hn ⟨a, b, hab, ha, hb, ht⟩

private theorem mem_run_lineage {n k : ℕ} (run : CommonClockRun n k)
    (p : ℝ → Prop) (u v w : Fin n) :
    s(v, w) ∈ lineage run.input.val run.edgeClock Finset.univ p u ↔
      run.input.val.Adj v w ∧ p (run.edgeClock s(v, w)) ∧
        ∀ a < run.edgeClock s(v, w), ¬SeparatedBy run u v a ∧ ¬SeparatedBy run u w a := by
  rw [mem_lineage, SimpleGraph.mem_edgeSet, onBlock_adj]
  simp only [Finset.mem_univ, and_true]
  apply and_congr_right
  intro hadj
  refine and_congr_right (fun _ => ?_)
  rw [live_iff hadj, reach_before_iff]
  have hr : (before run.input.val run.edgeClock (run.edgeClock s(v, w))).Reachable v w :=
    (show (before run.input.val run.edgeClock (run.edgeClock s(v, w))).Adj v w from
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj, lt_irrefl (run.edgeClock s(v, w))⟩).reachable
  exact ⟨fun h t ht => ⟨h t ht, (reach_before_iff run u w _).mp
    (((reach_before_iff run u v _).mpr h).trans hr) t ht⟩, fun h t ht => (h t ht).1⟩

private theorem card_increasing_edges {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Sym2 (Fin n))) (p : Fin n × Fin n → Prop)
    (hp : ∀ u v, s(u, v) ∈ S ↔ G.Adj u v ∧ p (u, v)) :
    S.card = Nat.card {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ p e} := by
  let A := {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}
  let e := (CayleyCutComparisonAux.increasingEdgeEquiv G).subtypeEquiv
    (p := fun a : A => p a.val) (q := fun s => s.val ∈ S) (by
      intro a
      rw [CayleyCutComparisonAux.increasingEdgeEquiv_val, hp]
      exact ⟨fun h => ⟨a.property.2, h⟩, And.right⟩)
  let g : {s : G.edgeSet // s.val ∈ S} ≃ S :=
    { toFun := fun s => ⟨s.val.val, s.property⟩
      invFun := fun s => ⟨⟨s.val, by
        obtain ⟨e, he⟩ := s
        induction e using Sym2.ind with
        | h u v => exact (hp u v).mp he |>.1⟩, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_eq_finsetCard]
  let assoc : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ p e} ≃
      {e : Fin n × Fin n // (e.1 < e.2 ∧ G.Adj e.1 e.2) ∧ p e} :=
    Equiv.subtypeEquivRight (fun _ => and_assoc.symm)
  exact (Nat.card_congr (assoc.trans ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans
    (e.trans g)))).symm

private theorem lineage_card {n k : ℕ} (run : CommonClockRun n k) (p : ℝ → Prop) (u : Fin n) :
    (lineage run.input.val run.edgeClock Finset.univ p u).card =
      Nat.card {e : Fin n × Fin n // let t := run.edgeClock s(e.1, e.2)
        e.1 < e.2 ∧ run.input.val.Adj e.1 e.2 ∧ p t ∧
          ∀ a < t, ¬SeparatedBy run u e.1 a ∧ ¬SeparatedBy run u e.2 a} :=
  card_increasing_edges _ _ (mem_run_lineage run p u)

private theorem lineage_sdiff_card {n k : ℕ} (run : CommonClockRun n k) (T : ℝ) (u v : Fin n) :
    (lineage run.input.val run.edgeClock Finset.univ (· ≤ T) u \
      lineage run.input.val run.edgeClock Finset.univ (· ≤ T) v).card =
        Nat.card {e : Fin n × Fin n // let t := run.edgeClock s(e.1, e.2)
          e.1 < e.2 ∧ run.input.val.Adj e.1 e.2 ∧ t ≤ T ∧
            (∃ a < t, SeparatedBy run u v a) ∧
            ∀ a < t, ¬SeparatedBy run u e.1 a ∧ ¬SeparatedBy run u e.2 a} := by
  apply card_increasing_edges
  intro a b
  rw [Finset.mem_sdiff]
  have hs (hu : s(a, b) ∈ lineage run.input.val run.edgeClock Finset.univ (· ≤ T) u) :
      s(a, b) ∉ lineage run.input.val run.edgeClock Finset.univ (· ≤ T) v ↔
        ∃ c < run.edgeClock s(a, b), SeparatedBy run u v c := by
    obtain ⟨hab, ht, _⟩ := (mem_run_lineage run (· ≤ T) u a b).mp hu
    have hr := (live_iff hab).mp (mem_lineage.mp hu).2.2
    rw [mem_lineage, live_iff hab]
    have hG : s(a, b) ∈ (onBlock run.input.val Finset.univ).edgeSet :=
      (onBlock_adj _ _).mpr ⟨hab, Finset.mem_univ _, Finset.mem_univ _⟩
    simp only [hG, ht, true_and]
    rw [← reachable_iff_of_reachable hr, SimpleGraph.reachable_comm (u := v), reach_before_iff]
    push Not
    rfl
  constructor
  · rintro ⟨hu, hv⟩
    obtain ⟨hab, ht, h⟩ := (mem_run_lineage run (· ≤ T) u a b).mp hu
    exact ⟨hab, ht, (hs hu).mp hv, h⟩
  · rintro ⟨hab, ht, hsep, h⟩
    have hu := (mem_run_lineage run (· ≤ T) u a b).mpr ⟨hab, ht, h⟩
    exact ⟨hu, (hs hu).mpr hsep⟩

private theorem horizon_eq_card {n k : ℕ} (run : CommonClockRun n k) (T : ℝ) :
    let E : Fin (k + 1) → Finset (Sym2 (Fin n)) := Fin.cons ∅ (fun i : Fin k =>
      lineage run.input.val run.edgeClock Finset.univ (· ≤ T) (run.targets i))
    ∀ i j, horizonDistanceMatrix run T i j =
      ((E i ∆ E j).card : ℝ) / Real.sqrt n := by
  dsimp only
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [horizonDistanceMatrix, symmDiff_self]
    · have hne : (0 : Fin (k + 1)) ≠ b.succ := (Fin.succ_ne_zero b).symm
      simp only [horizonDistanceMatrix, hne, ite_false, Fin.cases_zero, Fin.cases_succ,
        Fin.cons_zero, Fin.cons_succ]
      change _ / _ = (((⊥ : Finset _) ∆ _).card : ℝ) / _
      rw [bot_symmDiff, lineage_card]
      rfl
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp only [horizonDistanceMatrix, Fin.succ_ne_zero, ite_false, Fin.cases_succ,
        Fin.cases_zero, Fin.cons_zero, Fin.cons_succ]
      change _ / _ = ((_ ∆ (⊥ : Finset _)).card : ℝ) / _
      rw [symmDiff_bot, lineage_card]
      rfl
    · by_cases hab : run.targets a = run.targets b
      · simp only [horizonDistanceMatrix, Fin.cases_succ, Fin.cons_succ, hab, ite_eq_left,
          symmDiff_self, Finset.bot_eq_empty, Finset.card_empty, Nat.cast_zero, zero_div, ite_self]
      · have hn : a.succ ≠ b.succ := fun h => hab (congrArg run.targets
          (Fin.succ_injective _ h))
        simp only [horizonDistanceMatrix, hn, ite_false, Fin.cases_succ, Fin.cons_succ, hab]
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint
          (Finset.disjoint_left.mpr fun _ h h' =>
            (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h').1),
          lineage_sdiff_card, lineage_sdiff_card]

private theorem length_eraseDups_le {α : Type*} [BEq α] (l : List α) :
    l.eraseDups.length ≤ l.length := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind m ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.eraseDups_cons, List.length_cons, ← h, List.length_cons]
      have hlen := List.length_filter_le (fun b => !(b == a)) l
      exact Nat.succ_le_succ ((ih _ (by simp only [List.length_cons] at h; omega) _ rfl).trans hlen)

private theorem card_symmDiff_abs_le {α : Type*} [DecidableEq α] (A B X Y : Finset α) :
    |((A ∆ B).card : ℝ) - (X ∆ Y).card| ≤ ((A ∆ X).card + (B ∆ Y).card : ℕ) := by
  have triangle (a b c : Finset α) : (a ∆ c).card ≤ (a ∆ b).card + (b ∆ c).card :=
    (Finset.card_le_card (symmDiff_triangle a b c)).trans (Finset.card_union_le _ _)
  have h₁ := triangle A X B
  have h₂ := triangle X Y B
  have h₃ := triangle X A Y
  have h₄ := triangle A B Y
  rw [symmDiff_comm Y B] at h₂
  rw [symmDiff_comm X A] at h₃
  have h₅ : (A ∆ B).card ≤ (X ∆ Y).card + ((A ∆ X).card + (B ∆ Y).card) := by omega
  have h₆ : (X ∆ Y).card ≤ (A ∆ B).card + ((A ∆ X).card + (B ∆ Y).card) := by omega
  have g₁ : ((A ∆ B).card : ℝ) ≤ (X ∆ Y).card + ((A ∆ X).card + (B ∆ Y).card : ℕ) := by
    exact_mod_cast h₅
  have g₂ : ((X ∆ Y).card : ℝ) ≤ (A ∆ B).card + ((A ∆ X).card + (B ∆ Y).card : ℕ) := by
    exact_mod_cast h₆
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.Elementwise in
/-- Common-clock good-event distance comparison. The allowance accounts for target moves
between calls and all late cuts. -/
theorem markedDistanceError_le_of_goodClockEvent {n k : ℕ} (run : CommonClockRun n k) (T : ℝ)
    (hvalid : run.Valid) (hgood : GoodClockEvent run T) :
    markedDistanceError run T ≤
      (((2 * k - 1 + ∑ i : Fin k, lateCutCount run i T : ℕ) : ℝ) / Real.sqrt n) := by
  classical
  obtain ⟨htime, _, hv, hV, hmarks, hG, hc⟩ := hvalid
  have hreg : Region run.input.val run.edgeClock run.history.vertices
      run.history.inputTree.val 0 :=
    ⟨hG, fun {_ v} _ _ h => (h (hV.symm ▸ Finset.mem_univ v)).elim, fun _ _ _ => htime _⟩
  have hm (i : Fin k) : run.targets i ∈ run.history.targets := by
    rw [hmarks, canonicalTargets, List.mem_eraseDups, List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hsep : ∀ u ∈ run.history.targets, ∀ v ∈ run.history.targets, u ≠ v →
      ¬(run.input.val.deleteEdges {e | run.edgeClock e ≤ T}).Reachable u v := by
    intro u hu v hvm h
    rw [hmarks, canonicalTargets, List.mem_eraseDups, List.mem_ofFn] at hu hvm
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hvm
    exact fun hr => (reach_after_iff run _ _ T).mp hr (hgood.2 i j h)
  obtain ⟨D⟩ := exists_callCode run.input.property run.edgeClock run.stopClock T
    run.history 0 hv hreg hc hgood.1 hsep
  let o := rawOutput run.history
  let points : Fin (k + 1) → Fin n := Fin.cons o.root run.targets
  let E : Fin (k + 1) → Finset (Sym2 (Fin n)) := Fin.cons ∅ (fun i : Fin k =>
    lineage run.input.val run.edgeClock Finset.univ (· ≤ T) (run.targets i))
  have hconn : o.graph.Preconnected := by
    intro u v
    have ht := (rawOutput_isTree run.history hv).1.connected
    have hin (u : Fin n) : u ∈ run.history.vertices := hV.symm ▸ Finset.mem_univ _
    exact (ht ⟨u, hin u⟩ ⟨v, hin v⟩).map ⟨Subtype.val, fun ha => ha⟩
  have hlen : run.history.targets.length ≤ k := by
    rw [hmarks, canonicalTargets]
    simpa only [List.length_ofFn] using length_eraseDups_le (List.ofFn run.targets)
  have hE (i : Fin k) : (D.paths.code (run.targets i) ∆ E i.succ).card ≤
      k - 1 + lateCutCount run i T := by
    let a := run.targets i
    let C := D.paths.code a
    let L := lineage run.input.val run.edgeClock Finset.univ (· ≤ T) a
    let F := lineage run.input.val run.edgeClock Finset.univ (T < ·) a
    have hL : lineage run.input.val run.edgeClock run.history.vertices (· ≤ T) a = L :=
      congrArg (fun V => lineage run.input.val run.edgeClock V (· ≤ T) a) hV
    have hmissing := D.missing a (hm i)
    rw [hL] at hmissing
    have hsub : C \ L ⊆ F := by
      intro e he
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
      have hsupport := D.paths.support a e he
      rw [hV] at hsupport
      have hactive := D.live a (hm i) e he
      exact mem_lineage.mpr ⟨hsupport, lt_of_not_ge
        (fun ht => hn (mem_lineage.mpr ⟨hsupport, ht, hactive⟩)), hactive⟩
    have hlate : F.card = lateCutCount run i T := lineage_card run (T < ·) a
    change (C ∆ L).card ≤ _
    calc
      _ ≤ (C \ L).card + (L \ C).card := Finset.card_union_le _ _
      _ ≤ lateCutCount run i T + (run.history.targets.length - 1) := by
        rw [← hlate]
        exact Nat.add_le_add (Finset.card_le_card hsub) hmissing
      _ ≤ _ := by omega
  have hnonneg : 0 ≤
      (((2 * k - 1 + ∑ i : Fin k, lateCutCount run i T : ℕ) : ℝ) / Real.sqrt n) := by
    positivity
  rw [markedDistanceError, Matrix.norm_le_iff hnonneg]
  intro i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.sub_apply, horizon_eq_card]
    simpa [scaledOutputDistanceMatrix, markedDistanceMatrix, symmDiff_self] using hnonneg
  have hright : ((D.paths.code (points i) ∆ E i).card +
      (D.paths.code (points j) ∆ E j).card) ≤
      2 * k - 1 + ∑ i : Fin k, lateCutCount run i T := by
    have hz : (D.paths.code (points 0) ∆ E 0).card = 0 := by
      change (D.paths.code o.root ∆ ∅).card = 0
      rw [D.paths.root]
      simp [symmDiff_self]
    revert hij
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun hi => (hi rfl).elim) (fun b _ => ?_) j
      rw [hz, Nat.zero_add]
      have hb := Finset.single_le_sum (f := fun i : Fin k => lateCutCount run i T)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      exact (hE b).trans (by omega)
    · refine Fin.cases (fun _ => ?_) (fun b hab => ?_) j
      · rw [hz, Nat.add_zero]
        have ha := Finset.single_le_sum (f := fun i : Fin k => lateCutCount run i T)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        exact (hE a).trans (by omega)
      · have hne : a ≠ b := fun he => hab (congrArg Fin.succ he)
        have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin k => lateCutCount run i T)
          (Finset.subset_univ ({a, b} : Finset (Fin k)))
        rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hle
        exact (Nat.add_le_add (hE a) (hE b)).trans (by omega)
  rw [Matrix.sub_apply, Real.norm_eq_abs, horizon_eq_card]
  change |((o.graph.dist (points i) (points j) : ℝ) / Real.sqrt n) -
    ((E i ∆ E j).card : ℝ) / Real.sqrt n| ≤ _
  rw [← D.paths.card_eq_dist (hconn (points i) (points j)), ← sub_div, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right ((card_symmDiff_abs_le _ _ _ _).trans
    (by exact_mod_cast hright)) (Real.sqrt_nonneg _)


/-- The exponential pair-separation functional at a fixed horizon. -/
def cayleySeparationFunctional {n : ℕ} (horizon : ℝ) (a b : Fin n)
    (tree : LabelledTree n) : ℝ :=
  Real.exp (-horizon * scaledCayleyDistance tree a b)

/-- Exponential inverse-distance functional, with value zero exactly when `a = b`. -/
def cayleyInverseSeparationFunctional {n : ℕ} (horizon : ℝ) (a b : Fin n)
    (tree : LabelledTree n) : ℝ :=
  Real.exp (-horizon * scaledCayleyDistance tree a b) * scaledInverseDistance tree a b
/-- Expected late cuts from path-indexed original edge clocks. The reference label `b` is distinct
from target `i`. Uniform input makes the choice of reference pair immaterial.
The size and mark-count binders record the finite comparison domain. -/
@[nolint unusedArguments]
theorem lateCutCount_expectation {n k : ℕ} (_hn : 2 ≤ n) (_hk : 1 ≤ k)
    (μ : Measure (CommonClockRun n k)) (targets : Fin k → Fin n)
    (hμ : CommonClockLaw μ targets (1 / Real.sqrt n)) (i : Fin k) (b : Fin n)
    (hib : targets i ≠ b) (T : ℝ) (hT : 0 ≤ T) :
    ∫ run, (lateCutCount run i T : ℝ) / Real.sqrt n ∂μ =
      ((n - 1 : ℕ) : ℝ) / n *
        ∫ tree, cayleyInverseSeparationFunctional T (targets i) b tree ∂
          uniformCayleyLaw n := by
  let μtree := uniformCayleyLaw n
  let _ : IsProbabilityMeasure μtree :=
    isProbabilityMeasure_uniformCayleyLaw (Nat.succ_le_of_lt (Nat.zero_lt_of_lt b.isLt))
  let f : Sym2 (Fin n) ↪ CayleyClockLabel n := ⟨Sum.inl, Sum.inl_injective⟩
  let a (marks : Fin k → Fin n) := marks i
  let g (z : LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) :=
    (CayleyCutComparisonAux.rootedLateCount z.1.2 (a z.2.1) (z.2.2 ∘ f) T : ℝ)
  have hg : Measurable g := CayleyCutComparisonAux.measurable_rootedLateCount id a f T
  have he (r : CommonClockRun n k) :
      (lateCutCount r i T : ℝ) = g (r.input, r.targets, r.clocks) := by
    exact congrArg (fun m : ℕ => (m : ℝ))
      (CayleyCutComparisonAux.card_late_from_separation r.input.2 (r.targets i) r.edgeClock T)
  have hm : Measurable (fun r : CommonClockRun n k => (r.input, r.targets, r.clocks)) :=
    measurable_runFields.fst.prodMk
      (measurable_runFields.snd.fst.prodMk measurable_runFields.snd.snd.snd)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (Nat.zero_lt_of_lt b.isLt))
  rw [integral_div]
  simp_rw [he]
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, hμ.2.1,
    cayleyInputClockLaw, cayleyClockSourceLaw]
  rw [CayleyCutComparisonAux.integral_rootedLateCount_prod μtree id a targets f
    (one_div_pos.mpr hs) hT]
  dsimp only [id_eq, a]
  have hpair (v : Fin n) (hv : v ≠ targets i) :
      cayleyPairDistanceLaw n (targets i) v = cayleyPairDistanceLaw n (targets i) b := by
    rw [cayleyPairDistanceLaw_eq_sum _hn _ _ hv.symm, cayleyPairDistanceLaw_eq_sum _hn _ _ hib]
  rw [CayleyCutComparisonAux.integral_sum_of_pair_laws μtree (fun tree v =>
    tree.1.dist (targets i) v) (fun d => Real.exp (-((d : ℝ) * (1 / Real.sqrt n) * T)) / d)
    (targets i) b hpair, Fintype.card_fin]
  simp_rw [CayleyCutComparisonAux.raceWeight_eq_scaled hs]
  change ((n - 1 : ℕ) : ℝ) * (∫ tree, cayleyInverseSeparationFunctional T (targets i) b tree /
    Real.sqrt n ∂uniformCayleyLaw n) / Real.sqrt n = _
  rw [integral_div]
  let I := ∫ tree, cayleyInverseSeparationFunctional T (targets i) b tree ∂uniformCayleyLaw n
  calc
    _ = ((n - 1 : ℕ) : ℝ) * I / (Real.sqrt n * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; ring

private theorem measurable_scaled_late {n k : ℕ} (i : Fin k) (T : ℝ) :
    Measurable (fun r : CommonClockRun n k => (lateCutCount r i T : ℝ) / Real.sqrt n) := by
  let proj (r : CommonClockRun n k) := (r.input, r.targets, r.clocks)
  have hfields : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hp : Measurable proj :=
    hfields.fst.prodMk (hfields.snd.fst.prodMk hfields.snd.snd.snd)
  let f : Sym2 (Fin n) ↪ CayleyClockLabel n := ⟨Sum.inl, Sum.inl_injective⟩
  let u (marks : Fin k → Fin n) := marks i
  let g (z : LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) :=
      (CayleyCutComparisonAux.rootedLateCount z.1.2 (u z.2.1) (z.2.2 ∘ f) T : ℝ)
  have hg : Measurable g := CayleyCutComparisonAux.measurable_rootedLateCount id u f T
  have he (r : CommonClockRun n k) :
      (lateCutCount r i T : ℝ) = g (proj r) := by
    exact congrArg (fun m : ℕ => (m : ℝ))
      (CayleyCutComparisonAux.card_late_from_separation r.input.2 (r.targets i) r.edgeClock T)
  simp_rw [he]
  exact (hg.comp hp).div_const _

private theorem late_sum_tail {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (μ : Measure (CommonClockRun n k)) (targets : Fin k → Fin n)
    (hμ : CommonClockLaw μ targets (1 / Real.sqrt n)) (a b : Fin n) (hab : a ≠ b)
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    (μ {r | ε < ∑ i : Fin k, (lateCutCount r i T : ℝ) / Real.sqrt n}).toReal ≤
      (k / ε) * ∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n := by
  classical
  let _ := hμ.1
  let X (i : Fin k) (r : CommonClockRun n k) : ℝ := (lateCutCount r i T : ℝ) / Real.sqrt n
  have hm (i : Fin k) : Measurable (X i) := measurable_scaled_late i T
  have hnon (i : Fin k) (r : CommonClockRun n k) : 0 ≤ X i r := by
    unfold X
    positivity
  have hbound (i : Fin k) (r : CommonClockRun n k) :
      ‖X i r‖ ≤ ((n * n : ℕ) : ℝ) / Real.sqrt n := by
    rw [Real.norm_of_nonneg (hnon i r)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have he : lateCutCount r i T ≤ Nat.card (Fin n × Fin n) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Nat.card_prod, Nat.card_fin] at he
    exact_mod_cast he
  have hi (i : Fin k) : Integrable (X i) μ := (integrable_const _).mono'
    (hm i).aestronglyMeasurable (Filter.Eventually.of_forall (hbound i))
  let I := ∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n
  have hIp : 0 ≤ I := by
    apply integral_nonneg
    intro tree
    unfold cayleyInverseSeparationFunctional scaledInverseDistance scaledCayleyDistance
    positivity
  have hmean (i : Fin k) : (∫ r, X i r ∂μ) = ((n - 1 : ℕ) : ℝ) / n * I := by
    let c := if targets i = a then b else a
    have hc : targets i ≠ c := by
      unfold c
      split
      · rename_i h
        rw [h]
        exact hab
      · assumption
    change (∫ r, (lateCutCount r i T : ℝ) / Real.sqrt n ∂μ) = _
    rw [lateCutCount_expectation hn hk μ targets hμ i c hc T hT]
    congr 1
    let F (d : ℕ) := Real.exp (-T * ((d : ℝ) / Real.sqrt n)) * ((d : ℝ) / Real.sqrt n)⁻¹
    have he : cayleyPairDistanceLaw n (targets i) c = cayleyPairDistanceLaw n a b := by
      rw [cayleyPairDistanceLaw_eq_sum hn _ _ hc, cayleyPairDistanceLaw_eq_sum hn _ _ hab]
    have h := congrArg (fun ν : Measure ℕ => ∫ d, F d ∂ν) he
    unfold cayleyPairDistanceLaw at h
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable] at h
    exact h
  have hcoef : ((n - 1 : ℕ) : ℝ) / n ≤ 1 := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ hn', one_mul]
    exact_mod_cast Nat.sub_le n 1
  let Y (r : CommonClockRun n k) := (∑ i, X i r) / ε
  have hY : Integrable Y μ := (integrable_finsetSum _ (fun i _ => hi i)).div_const ε
  have hYp : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun r =>
    div_nonneg (Finset.sum_nonneg fun i _ => hnon i r) hε.le
  have hM := hY.measure_le_integral hYp
    (s := {r | ε < ∑ i, X i r}) (fun r hr => (le_div_iff₀ hε).2 (by simpa using hr.le))
  have hR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hYp)] at hR
  apply hR.trans
  change (∫ r, (∑ i, X i r) / ε ∂μ) ≤ (k / ε) * I
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [hmean]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (k * I) / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hIp hcoef) (Nat.cast_nonneg _)
    _ = _ := by ring


private theorem commonClock_pair_survives {n k : ℕ} (hn : 1 ≤ n)
    (μ : Measure (CommonClockRun n k)) (targets : Fin k → Fin n)
    (hμ : CommonClockLaw μ targets (1 / Real.sqrt n)) (a b : Fin n)
    (T : ℝ) (hT : 0 ≤ T) :
    (μ {r | ¬SeparatedBy r a b T}).toReal =
      ∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n := by
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ := hμ.1
  let f : Sym2 (Fin n) ↪ CayleyClockLabel n := ⟨Sum.inl, Sum.inl_injective⟩
  let p (z : LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) :=
    ∀ e ∈ (CayleyCutComparisonAux.treePath z.1.2 a b).val.edges, T < z.2.2 (f e)
  have he (r : CommonClockRun n k) :
      ¬SeparatedBy r a b T ↔ p (r.input, r.targets, r.clocks) := by
    constructor
    · intro h e he
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨hu, hv, hw⟩ := (CayleyCutComparisonAux.mem_treePathEdges_iff r.input.2).mp he
        exact lt_of_not_ge (fun ht => h ⟨u, v, hu, hv, hw, ht⟩)
    · rintro h ⟨u, v, hu, hv, hw, ht⟩
      exact (not_le_of_gt (h _ ((CayleyCutComparisonAux.mem_treePathEdges_iff r.input.2).mpr
        ⟨hu, hv, hw⟩))) ht
  have hp : Measurable p := by
    refine Measurable.forall fun e => ?_
    have hedge : Measurable (fun tree : LabelledTree n =>
        e ∈ (CayleyCutComparisonAux.treePath tree.2 a b).val.edges) := measurable_of_countable _
    exact (hedge.comp measurable_fst).imp
      (measurable_const.lt ((measurable_pi_apply (f e)).comp measurable_snd.snd))
  let project (r : CommonClockRun n k) := (r.input, r.targets, r.clocks)
  have hf : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hm : Measurable project := hf.fst.prodMk (hf.snd.fst.prodMk hf.snd.snd.snd)
  have hS : {r : CommonClockRun n k | ¬SeparatedBy r a b T} = project ⁻¹' {z | p z} :=
    Set.ext (fun r => he r)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [hS, ← Measure.map_apply hm hp.setOf, hμ.2.1, cayleyInputClockLaw, cayleyClockSourceLaw]
  change (((uniformCayleyLaw n).prod ((Measure.dirac targets).prod _)) {z | p z}).toReal = _
  rw [CayleyCutComparisonAux.measure_pathSurvives_prod (uniformCayleyLaw n)
    (Measure.dirac targets) id a b f (one_div_pos.mpr hs) hT]
  apply integral_congr_ae
  filter_upwards with tree
  unfold cayleySeparationFunctional scaledCayleyDistance
  simp only [id_eq]
  congr 1
  ring

private theorem separated_symmetric {n k : ℕ} (r : CommonClockRun n k) {a b : Fin n} {T : ℝ} :
    SeparatedBy r a b T → SeparatedBy r b a T := by
  rintro ⟨u, v, hu, hv, hw, ht⟩
  let G := r.input.val
  change G.dist a u + G.dist u b = G.dist a b at hv
  change G.dist a v + G.dist v b = G.dist a b at hw
  refine ⟨u, v, hu, ?_, ?_, ht⟩
  · change G.dist b u + G.dist u a = G.dist b a
    rwa [G.dist_comm (u := b) (v := u), G.dist_comm (u := u) (v := a),
      G.dist_comm (u := b) (v := a), add_comm]
  · change G.dist b v + G.dist v a = G.dist b a
    rwa [G.dist_comm (u := b) (v := v), G.dist_comm (u := v) (v := a),
      G.dist_comm (u := b) (v := a), add_comm]

open Set in
/-- Explicit common-clock probability bound at `λ = 1 / √n`. The union event contains every
early auxiliary stop and every unseparated distinct pair. Markov gives the late-cut term.
Uniform input makes the choice of distinct reference labels `a, b` immaterial.
The size and mark-count binders record the finite comparison domain. -/
@[nolint unusedArguments]
theorem markedDistanceError_probability {n k : ℕ} (_hn : 2 ≤ n) (_hk : 1 ≤ k)
    (μ : Measure (CommonClockRun n k)) (targets : Fin k → Fin n)
    (hμ : CommonClockLaw μ targets (1 / Real.sqrt n)) (a b : Fin n) (hab : a ≠ b)
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    (μ {run | markedDistanceError run T >
      (((2 * k - 1 : ℕ) : ℝ) / Real.sqrt n + ε)}).toReal ≤
      k * T / Real.sqrt n + (Nat.choose k 2 : ℝ) *
        (∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n) +
      (k / ε) * (∫ tree, cayleyInverseSeparationFunctional T a b tree ∂
        uniformCayleyLaw n) := by
  classical
  let _ := hμ.1
  have hn' : 1 ≤ n := by omega
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn')
  have hp := one_div_pos.mpr hs
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hp
  let _ := isProbabilityMeasure_uniformCayleyLaw hn'
  have hf : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have ht := hf.fst.prodMk (hf.snd.fst.prodMk hf.snd.snd.snd)
  have hm : μ.map CommonClockRun.targets = Measure.dirac targets := by
    change μ.map ((Prod.fst ∘ Prod.snd) ∘
      fun r : CommonClockRun n k => (r.input, r.targets, r.clocks)) = _
    rw [← Measure.map_map (measurable_fst.comp measurable_snd) ht, hμ.2.1,
      cayleyInputClockLaw, ← Measure.map_map measurable_fst measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmarks : ∀ᵐ r ∂μ, r.targets = targets := by
    have hMeas : Measurable (@CommonClockRun.targets n k) := hf.snd.fst
    apply (ae_map_iff (μ := μ) hMeas.aemeasurable (p := fun m => m = targets)
      (measurableSet_singleton targets)).mp
    rw [hm]
    exact (ae_dirac_iff (measurableSet_singleton targets)).mpr rfl
  let I := ∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n
  let J := ∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  let Q : Finset (Fin k × Fin k) := ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ).filter
    (fun p => p.1 < p.2)
  have hc : Q.card = Nat.choose k 2 := by
    unfold Q
    rw [Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]
  let S := {r : CommonClockRun n k | AuxiliaryStopBy r.edgeClock r.stopClock r.history 0 T}
  let P (p : Fin k × Fin k) :=
    {r : CommonClockRun n k | targets p.1 ≠ targets p.2 ∧
      ¬SeparatedBy r (targets p.1) (targets p.2) T}
  let L := {r : CommonClockRun n k | ε < ∑ i, (lateCutCount r i T : ℝ) / Real.sqrt n}
  let B := ⋃ p ∈ Q, P p
  let E := {r : CommonClockRun n k |
    markedDistanceError r T > ((2 * k - 1 : ℕ) : ℝ) / Real.sqrt n + ε}
  have hs' : μ.real S ≤ k * T / Real.sqrt n := by
    have h := CayleyCutComparisonAux.earlyStopProbability hn' hμ hp T hT
    unfold S Measure.real
    convert h using 1
    ring
  have hL : μ.real L ≤ (k / ε) * J := late_sum_tail _hn _hk μ targets hμ a b hab T ε hT hε
  have hP (p : Fin k × Fin k) : μ.real (P p) ≤ I := by
    by_cases h : targets p.1 = targets p.2
    · simpa [P, h] using hI
    · have hset : P p = {r | ¬SeparatedBy r (targets p.1) (targets p.2) T} := by
        ext r
        exact ⟨And.right, fun hsep => ⟨h, hsep⟩⟩
      rw [hset, Measure.real_def, commonClock_pair_survives hn' μ targets hμ _ _ T hT]
      apply le_of_eq
      let F (d : ℕ) := Real.exp (-T * ((d : ℝ) / Real.sqrt n))
      have hdist : cayleyPairDistanceLaw n (targets p.1) (targets p.2) =
          cayleyPairDistanceLaw n a b := by
        rw [cayleyPairDistanceLaw_eq_sum _hn _ _ h, cayleyPairDistanceLaw_eq_sum _hn _ _ hab]
      have hEq := congrArg (fun ν : Measure ℕ => ∫ d, F d ∂ν) hdist
      unfold cayleyPairDistanceLaw at hEq
      rw [integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable] at hEq
      exact hEq
  have hB : μ.real B ≤ (Nat.choose k 2 : ℝ) * I := by
    calc
      _ ≤ ∑ p ∈ Q, μ.real (P p) := measureReal_biUnion_finset_le Q P
      _ ≤ ∑ _p ∈ Q, I := Finset.sum_le_sum fun p _ => hP p
      _ = _ := by simp [hc, nsmul_eq_mul]
  have hE : μ E ≤ μ (S ∪ B ∪ L) := by
    apply measure_mono_ae
    filter_upwards [hμ.2.2, hmarks] with r hvalid hr hE
    by_contra hb
    have hrest := not_or.mp hb
    have hnot := not_or.mp hrest.1
    have hsep (i j : Fin k) (hij : i < j) (hne : targets i ≠ targets j) :
        SeparatedBy r (targets i) (targets j) T := by
      by_contra hbad
      have hmem : (i, j) ∈ Q := by simp [Q, hij]
      exact hnot.2 (mem_iUnion.mpr ⟨(i, j), mem_iUnion.mpr ⟨hmem, ⟨hne, hbad⟩⟩⟩)
    have hgood : GoodClockEvent r T := by
      refine ⟨hnot.1, ?_⟩
      rw [hr]
      intro i j hne
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact hsep i j hij hne
      · exact (hne rfl).elim
      · exact separated_symmetric r (hsep j i hij (fun h => hne h.symm))
    have hD := markedDistanceError_le_of_goodClockEvent r T hvalid hgood
    rw [Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div] at hD
    have hlate : (∑ i, (lateCutCount r i T : ℝ) / Real.sqrt n) ≤ ε :=
      le_of_not_gt hrest.2
    change (((2 * k - 1 : ℕ) : ℝ) / Real.sqrt n + ε) < markedDistanceError r T at hE
    linarith
  change μ.real E ≤ _
  calc
    _ ≤ μ.real (S ∪ B ∪ L) := ENNReal.toReal_mono (measure_ne_top _ _) hE
    _ ≤ μ.real (S ∪ B) + μ.real L := measureReal_union_le _ _
    _ ≤ μ.real S + μ.real B + μ.real L := add_le_add (measureReal_union_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add hs' hB) hL

end

end BGW.Fragmentation
