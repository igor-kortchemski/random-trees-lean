/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.CayleyCutComparison

/-! Deterministic fixtures for the discrete Cayley cutting recursion and its clocks. -/

namespace BGWTest.CayleyCutComparison

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Fragmentation
open MeasureTheory SimpleGraph
open scoped BGW.Combinatorics.CayleyPairDistance ENNReal

noncomputable section

private def starGraph {V : Type*} (root : V) : SimpleGraph V :=
  .fromRel fun v _ => v = root

/-- The fixture star has decidable adjacency. -/
local instance {V : Type*} [DecidableEq V] (root : V) :
    DecidableRel (starGraph root).Adj :=
  inferInstanceAs (DecidableRel fun u v => u ≠ v ∧ (u = root ∨ v = root))

@[simp] private theorem starGraph_adj {V : Type*} {root u v : V} :
    (starGraph root).Adj u v ↔ u ≠ v ∧ (u = root ∨ v = root) := by
  simp [starGraph, fromRel]

private theorem isTree_starGraph {V : Type*} (root : V) : (starGraph root).IsTree := by
  refine ⟨.of_isUniversal (v := root) (by intro v hv; simp [hv]), ?_⟩
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  have bridge (v : V) (hne : root ≠ v) : (starGraph root).IsBridge s(root, v) := by
    apply not_reachable_of_neighborSet_right_eq_empty hne
    ext x
    simp only [Set.mem_empty_iff_false, mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff,
      starGraph_adj, iff_false]
    rintro ⟨⟨hvx, h | h⟩, hdel⟩
    · exact hne h.symm
    · exact hdel (h ▸ Sym2.eq_swap)
  intro u v huv
  obtain ⟨hne, h | h⟩ := starGraph_adj.mp huv
  · subst u
    exact bridge v hne
  · subst v
    rw [Sym2.eq_swap]
    exact bridge u hne.symm

private abbrev stoppedShape {n : ℕ} (V : Finset (Fin n)) (x : V) :
    OrderedBlockShape V x where
  q := 0
  blocks := fun _ => ⟨V, ⟨x.val, x.property⟩⟩
  disjoint := by
    intro i j h
    exact (h (Fin.ext (by omega))).elim
  cover := fun _ => ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩
  terminal_mem := x.property

private def stoppedFirst {n : ℕ} {V : Finset (Fin n)} (x : V) (G : CayleyTreeOn V) :
    FirstCallHistory (stoppedShape V x) where
  input := G
  blocks := ⟨fun _ => G, fun j => Fin.elim0 j⟩
  attachment := Fin.elim0

private def stoppedHistory {n : ℕ} {V : Finset (Fin n)} (x : V) (G : CayleyTreeOn V)
    (targets : List V) : RawCallHistory n :=
  .mk V targets x (stoppedShape V x) (stoppedFirst x G) Fin.elim0

private theorem stoppedHistory_valid {n : ℕ} {V : Finset (Fin n)} (x : V)
    (G : CayleyTreeOn V) (targets : List V) (hx : targets.head? = some x) :
    (stoppedHistory x G targets).Valid := by
  rw [stoppedHistory, RawCallHistory.valid_mk]
  refine ⟨hx, ⟨?_, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩, fun j => Fin.elim0 j⟩
  · intros
    rfl
  · intro u v hadj
    exact Or.inl ⟨0, u.property, v.property, hadj⟩

private theorem stoppedHistory_weight {n : ℕ} {V : Finset (Fin n)} (x : V)
    (G : CayleyTreeOn V) (targets : List V) :
    rawProcessWeight (stoppedHistory x G targets) = (V.card : ℝ≥0∞)⁻¹ := by
  rw [stoppedHistory, rawProcessWeight_mk]
  simp [firstCallWeight, suffixSize]

private theorem stoppedHistory_output {n : ℕ} {V : Finset (Fin n)} (x : V)
    (G : CayleyTreeOn V) (targets : List V) :
    rawOutput (stoppedHistory x G targets) = ⟨G.val.spanningCoe, x.val⟩ := by
  rw [stoppedHistory, rawOutput_mk]
  have hzero (i : Fin 1) : i = Fin.last 0 := Fin.ext (by omega)
  dsimp only
  apply congrArg (fun W => (⟨W, x.val⟩ : RawRootedOutput n))
  ext a b
  rw [SimpleGraph.fromRel_adj]
  simp only [stoppedFirst, hzero, Fin.lastCases_last, exists_const, Fin.exists_fin_zero, or_false]
  exact ⟨fun h => h.2.elim id SimpleGraph.Adj.symm, fun h => ⟨h.ne, Or.inl h⟩⟩

private abbrev SingletonBlock : Finset (Fin 1) := Finset.univ

private def singletonPivot : SingletonBlock := ⟨0, Finset.mem_univ _⟩

private def singletonTree : CayleyTreeOn SingletonBlock :=
  have : Nonempty (↥SingletonBlock) := ⟨singletonPivot⟩
  ⟨⊥, .of_subsingleton⟩

private def singletonHistory : RawCallHistory 1 :=
  stoppedHistory singletonPivot singletonTree [singletonPivot]

private theorem singletonHistory_valid : singletonHistory.Valid := stoppedHistory_valid _ _ _ rfl

example : rawProcessWeight singletonHistory = 1 := by
  rw [singletonHistory, stoppedHistory_weight]
  simp

private theorem singletonOutput : rawOutput singletonHistory = ⟨⊥, 0⟩ := by
  rw [singletonHistory, stoppedHistory_output]
  simp [singletonTree, singletonPivot]
  ext a b
  simp

example (targets : Fin 1 → Fin 1) :
    (rawMarkedOutput targets singletonHistory).2 = 0 := by
  ext i j
  simp [rawMarkedOutput, singletonOutput, markedDistanceMatrix, SimpleGraph.dist_bot]

example {n k : ℕ} (run : CommonClockRun n k) (i : Fin k) (hn : n = 1) (t : ℝ) :
    actualCutCount run i t = 0 ∧ lateCutCount run i t = 0 := by
  subst n
  unfold actualCutCount lateCutCount
  constructor <;> refine @Nat.card_of_isEmpty _ ⟨?_⟩ <;>
    intro ⟨e, he⟩ <;> exact (lt_irrefl e.1) (Subsingleton.elim e.2 e.1 ▸ he.1)

private theorem singletonHistory_clocked (edgeClock : Sym2 (Fin 1) → ℝ)
    (stopClock : Fin 1 → ℝ) (activation : ℝ) :
    singletonHistory.ClockedBy edgeClock stopClock activation := by
  rw [singletonHistory, stoppedHistory, RawCallHistory.clockedBy_mk,
    FirstCallHistory.clockedBy_iff]
  simp [stoppedFirst, singletonTree]

example (edgeClock : Sym2 (Fin 1) → ℝ) (stopClock : Fin 1 → ℝ) (activation T : ℝ) :
    AuxiliaryStopBy edgeClock stopClock singletonHistory activation T ↔
      activation + stopClock 0 ≤ T := by
  rw [singletonHistory, stoppedHistory, auxiliaryStopBy_mk]
  simp [singletonPivot]

private def singletonRun : CommonClockRun 1 1 where
  input := ⟨⊥, .of_subsingleton⟩
  targets := fun _ => 0
  history := singletonHistory
  edgeClock := fun _ => 1
  stopClock := fun _ => 1

example : singletonRun.Valid := by
  refine ⟨fun _ => zero_lt_one, fun _ => zero_lt_one, singletonHistory_valid, rfl, ?_, ?_,
    singletonHistory_clocked _ _ _⟩
  · simp [singletonRun, singletonHistory, stoppedHistory, RawCallHistory.targets,
      singletonPivot, canonicalTargets, List.ofFn_succ]
    rfl
  · simp [singletonRun, singletonHistory, stoppedHistory, stoppedFirst,
      RawCallHistory.inputTree, singletonTree]
    rfl

private abbrev PairBlock : Finset (Fin 2) := Finset.univ

private def pairPivot (i : Fin 2) : PairBlock := ⟨i, Finset.mem_univ _⟩

private def pairTree : CayleyTreeOn PairBlock :=
  have : Nonempty (↥PairBlock) := ⟨pairPivot 0⟩
  ⟨⊤, ⟨connected_top, .of_card_le_two (by simp [ENat.card_eq_coe_fintype_card])⟩⟩

private def pairStop : RawCallHistory 2 :=
  stoppedHistory (pairPivot 0) pairTree [pairPivot 0, pairPivot 1]

example : pairStop.Valid := stoppedHistory_valid _ _ _ rfl

example : rawProcessWeight pairStop = 1 / 2 := by
  rw [pairStop, stoppedHistory_weight]
  simp [one_div]

private theorem pairStop_output : rawOutput pairStop = ⟨⊤, 0⟩ := by
  rw [pairStop, stoppedHistory_output]
  apply congrArg (fun G => (⟨G, 0⟩ : RawRootedOutput 2))
  ext u v
  exact ⟨fun h => h.ne, fun h =>
    (SimpleGraph.map_adj _ _ _ _).mpr ⟨pairPivot u, pairPivot v,
      fun he => h (congrArg Subtype.val he), rfl, rfl⟩⟩

private def pointTree {n : ℕ} (a : Fin n) : CayleyTreeOn {a} :=
  have : Nonempty (↥({a} : Finset (Fin n))) := ⟨⟨a, Finset.mem_singleton_self _⟩⟩
  have : Subsingleton (↥({a} : Finset (Fin n))) :=
    ⟨fun u v => Subtype.ext ((Finset.mem_singleton.mp u.property).trans
      (Finset.mem_singleton.mp v.property).symm)⟩
  ⟨⊥, .of_subsingleton⟩

private abbrev pairCutBlocks : Fin 2 → CayleyBlock 2 :=
  Fin.lastCases ⟨{0}, ⟨0, by decide⟩⟩ (fun _ => ⟨{1}, ⟨1, by decide⟩⟩)

private abbrev pairCutShape : OrderedBlockShape PairBlock (pairPivot 0) where
  q := 1
  blocks := pairCutBlocks
  disjoint := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  cover := by
    intro v
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  terminal_mem := by decide

private abbrev detachedPoint : ({1} : Finset (Fin 2)) := ⟨1, by decide⟩

private abbrev pairCutFirst : FirstCallHistory pairCutShape where
  input := pairTree
  blocks := {
    trees := fun j => by
      refine Fin.lastCases ?_ (fun _ => ?_) j
      · simpa only [pairCutShape, pairCutBlocks, Fin.lastCases_last] using pointTree (0 : Fin 2)
      · simpa only [pairCutShape, pairCutBlocks, Fin.lastCases_castSucc] using pointTree (1 : Fin 2)
    detachedRoot := fun j => by
      simpa only [pairCutShape, pairCutBlocks, Fin.lastCases_castSucc] using detachedPoint }
  attachment := fun _ => pairPivot 0

private def pairCut : RawCallHistory 2 :=
  .mk PairBlock [pairPivot 0, pairPivot 1] (pairPivot 0) pairCutShape pairCutFirst
    (fun _ => some (stoppedHistory detachedPoint (pointTree 1) [detachedPoint]))

private theorem pairCut_valid : pairCut.Valid := by
  rw [pairCut, RawCallHistory.valid_mk]
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j u v hu hv
      have h : u.val = v.val := by
        fin_cases j
        · exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
        · exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
      have he : u = v := Subtype.ext h
      subst v
      simp
    · intro j
      fin_cases j
      exact ⟨1, by decide, by decide⟩
    · intro j he
      fin_cases j
      exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Subtype.val he)
    · intro u v hadj
      have hc (w : Fin 2) : w = 0 ∨ w = 1 := by
        fin_cases w <;> simp
      rcases hc u.val with hu | hu <;> rcases hc v.val with hv | hv
      · exact (hadj.ne (Subtype.ext (hu.trans hv.symm))).elim
      · exact Or.inr ⟨0, Or.inr ⟨Subtype.ext hv, Subtype.ext hu⟩⟩
      · exact Or.inr ⟨0, Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩⟩
      · exact (hadj.ne (Subtype.ext (hu.trans hv.symm))).elim
  · intro j
    fin_cases j
    exact ⟨rfl, rfl, HEq.rfl, stoppedHistory_valid _ _ _ rfl⟩

example : rawProcessWeight pairCut = 1 / 2 := by
  rw [pairCut, rawProcessWeight_mk]
  have h0 : (pairCutShape.blocks 0).vertices.card = 1 := rfl
  have h1 : (pairCutShape.blocks 1).vertices.card = 1 := rfl
  simp [firstCallWeight, suffixSize, Fin.sum_univ_two, Fin.prod_univ_two, stoppedHistory_weight,
    h0, h1, one_div]
  norm_num

private theorem pairCut_root : (rawOutput pairCut).root = 1 := by
  rw [pairCut, rawOutput_mk]
  change (rawOutput (stoppedHistory detachedPoint (pointTree 1) [detachedPoint])).root = 1
  rw [stoppedHistory_output]

private theorem pairCut_graph : (rawOutput pairCut).graph = ⊤ := by
  rw [pairCut, rawOutput_mk]
  ext u v
  constructor
  · exact SimpleGraph.Adj.ne
  · intro hn
    have hu : u = 1 ∧ v = 0 ∨ v = 1 ∧ u = 0 := by
      fin_cases u <;> fin_cases v <;> simp_all
    have hroot : (rawOutput (stoppedHistory detachedPoint (pointTree 1) [detachedPoint])).root
        = 1 := by rw [stoppedHistory_output]
    refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hn, ?_⟩
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨0, hroot.symm, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, hroot.symm, rfl⟩)

private theorem dist_top_eq {α : Type*} [DecidableEq α] (u v : α) :
    (⊤ : SimpleGraph α).dist u v = if u = v then 0 else 1 := by
  by_cases h : u = v
  · simp [h]
  · exact (dist_eq_one_iff_adj.mpr h).trans (ite_eq_right h).symm

example : (rawMarkedOutput id pairStop).2 0 1 = 0 ∧
    (rawMarkedOutput id pairStop).2 0 2 = 1 ∧
    (rawMarkedOutput id pairStop).2 1 2 = 1 := by
  simp only [rawMarkedOutput, markedDistanceMatrix, pairStop_output, dist_top_eq]
  decide

example : (rawMarkedOutput id pairCut).2 0 1 = 1 ∧
    (rawMarkedOutput id pairCut).2 0 2 = 0 ∧
    (rawMarkedOutput id pairCut).2 1 2 = 1 := by
  simp only [rawMarkedOutput, markedDistanceMatrix, pairCut_graph, pairCut_root, dist_top_eq]
  decide

private theorem pairEdge_eq {a b : Fin 2} (h : a ≠ b) : s(a, b) = s(0, 1) := by
  fin_cases a <;> fin_cases b <;> simp_all

private def pairRun : CommonClockRun 2 2 where
  input := ⟨⊤, ⟨connected_top, .of_card_le_two (by simp [ENat.card_eq_coe_fintype_card])⟩⟩
  targets := id
  history := pairCut
  edgeClock := fun _ => 1
  stopClock := fun _ => 2

example : pairRun.Valid := by
  refine ⟨fun _ => zero_lt_one, fun _ => zero_lt_two, pairCut_valid, rfl, ?_, ?_, ?_⟩
  · rfl
  · change (⊤ : SimpleGraph ↥PairBlock) = (⊤ : SimpleGraph (Fin 2)).comap Subtype.val
    ext a b
    exact Subtype.val_injective.ne_iff.symm
  · change pairCut.ClockedBy pairRun.edgeClock pairRun.stopClock 0
    rw [pairCut, RawCallHistory.clockedBy_mk, FirstCallHistory.clockedBy_iff]
    refine ⟨⟨fun _ => zero_lt_one, ?_, ?_, ?_⟩, ?_⟩
    · intro j
      change (1 : ℝ) < 0 + 2
      norm_num
    · intro j u v hadj _ _ hne
      fin_cases j
      have he := pairEdge_eq (Subtype.val_injective.ne hadj.ne)
      exact (hne ((Sym2.eq_swap : s((1 : Fin 2), 0) = s(0, 1)).trans he.symm)).elim
    · intro u v hadj hu hv
      have hu' : u.val = 0 := Finset.mem_singleton.mp hu
      have hv' : v.val = 0 := Finset.mem_singleton.mp hv
      exact (hadj.ne (Subtype.ext (hu'.trans hv'.symm))).elim
    · intro j
      change (stoppedHistory detachedPoint (pointTree 1) [detachedPoint]).ClockedBy
        pairRun.edgeClock pairRun.stopClock _
      rw [stoppedHistory, RawCallHistory.clockedBy_mk, FirstCallHistory.clockedBy_iff]
      simp [stoppedFirst, pointTree]

private theorem pairRun_noEarlierSeparation {t : ℝ} (ht : t < 1) (a b : Fin 2) :
    ¬SeparatedBy pairRun a b t := by
  rintro ⟨u, v, _, _, _, hv⟩
  exact (not_le_of_gt ht) hv

example : GoodClockEvent pairRun 1 := by
  constructor
  · change ¬AuxiliaryStopBy pairRun.edgeClock pairRun.stopClock pairCut 0 1
    rw [pairCut, auxiliaryStopBy_mk]
    simp [pairRun, stoppedHistory, pairPivot]
  · intro i j h
    exact ⟨i, j, h, by simp [pairRun], by simp [pairRun], le_rfl⟩

private theorem pairRun_cutCount (i : Fin 2) : actualCutCount pairRun i 1 = 1 := by
  unfold actualCutCount
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨(0, 1), by
    refine ⟨by decide, by change (0 : Fin 2) ≠ 1; decide, le_rfl, fun _ ht => ?_⟩
    exact ⟨pairRun_noEarlierSeparation ht _ _, pairRun_noEarlierSeparation ht _ _⟩⟩, ?_⟩
  rintro ⟨⟨u, v⟩, hv⟩
  apply Subtype.ext
  have huv := hv.1
  fin_cases u <;> fin_cases v <;> simp_all

example (i : Fin 2) : lateCutCount pairRun i 1 = 0 := by
  unfold lateCutCount
  refine @Nat.card_of_isEmpty _ ⟨?_⟩
  intro ⟨e, he⟩
  exact (lt_irrefl (1 : ℝ)) he.2.2.1

example (i : Fin 2) :
    horizonDistanceMatrix pairRun 1 0 i.succ = 1 / Real.sqrt 2 := by
  have hi : (0 : Fin 3) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp [horizonDistanceMatrix, pairRun_cutCount, hi]

private abbrev TripleBlock : Finset (Fin 3) := Finset.univ

private abbrev triplePoint (i : Fin 3) : TripleBlock := ⟨i, Finset.mem_univ _⟩

private abbrev tripleDetached : Finset (Fin 3) := {1, 2}

private abbrev detachedTriplePoint₁ : tripleDetached := ⟨1, by decide⟩

private abbrev detachedTriplePoint₂ : tripleDetached := ⟨2, by decide⟩

private abbrev tripleBlocks : Fin 2 → CayleyBlock 3 :=
  Fin.lastCases ⟨{0}, ⟨0, by decide⟩⟩ (fun _ => ⟨tripleDetached, ⟨1, by decide⟩⟩)

private abbrev tripleShape : OrderedBlockShape TripleBlock (triplePoint 0) where
  q := 1
  blocks := tripleBlocks
  disjoint := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  cover := by
    intro v
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  terminal_mem := by decide

private def tripleDetachedTree : CayleyTreeOn tripleDetached :=
  ⟨starGraph detachedTriplePoint₁, isTree_starGraph _⟩

private abbrev tripleFirst : FirstCallHistory tripleShape where
  input := ⟨starGraph (triplePoint 1), isTree_starGraph _⟩
  blocks := {
    trees := fun j => by
      refine Fin.lastCases ?_ (fun _ => ?_) j
      · simpa only [tripleShape, tripleBlocks, Fin.lastCases_last] using pointTree (0 : Fin 3)
      · simpa only [tripleShape, tripleBlocks, Fin.lastCases_castSucc] using tripleDetachedTree
    detachedRoot := fun _ => by
      simpa only [tripleShape, tripleBlocks, Fin.lastCases_castSucc] using detachedTriplePoint₁ }
  attachment := fun _ => triplePoint 0

private theorem star_adj_labels {n : ℕ} {V : Finset (Fin n)} (root u v : V) :
    (starGraph root).Adj u v ↔ u.val ≠ v.val ∧ (u.val = root.val ∨ v.val = root.val) := by
  rw [starGraph_adj]
  simp only [ne_eq, Subtype.val_inj]

private theorem inverse_three_mul_inverse_two : (3 : ℝ≥0∞)⁻¹ * 2⁻¹ = 6⁻¹ := by
  have h := ENNReal.mul_inv (a := 3) (b := 2) (Or.inl (by norm_num)) (Or.inr (by norm_num))
  norm_num at h
  exact h.symm

private theorem tripleFirst_valid : tripleFirst.Valid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j u v hu hv
    fin_cases j
    · let u' : tripleDetached := ⟨u.val, hu⟩
      let v' : tripleDetached := ⟨v.val, hv⟩
      change (starGraph detachedTriplePoint₁).Adj u' v' ↔ (starGraph (triplePoint 1)).Adj u v
      exact (star_adj_labels detachedTriplePoint₁ u' v').trans
        (star_adj_labels (triplePoint 1) u v).symm
    · let u' : ({0} : Finset (Fin 3)) := ⟨u.val, hu⟩
      let v' : ({0} : Finset (Fin 3)) := ⟨v.val, hv⟩
      change (⊥ : SimpleGraph ↥({0} : Finset (Fin 3))).Adj u' v' ↔
        (starGraph (triplePoint 1)).Adj u v
      have huv : u = v := Subtype.ext ((Finset.mem_singleton.mp hu).trans
        (Finset.mem_singleton.mp hv).symm)
      exact (bot_adj u' v').trans ⟨False.elim, fun hadj => hadj.ne huv⟩
  · intro j
    fin_cases j
    exact ⟨1, by decide, by decide⟩
  · intro j
    fin_cases j
    change (starGraph (triplePoint 1)).Adj (triplePoint 1) (triplePoint 0)
    decide
  · intro u v huv
    have hu : u.val = 0 ∨ u.val ∈ tripleDetached := by
      fin_cases u <;> decide
    have hv : v.val = 0 ∨ v.val ∈ tripleDetached := by
      fin_cases v <;> decide
    change (starGraph (triplePoint 1)).Adj u v at huv
    rw [starGraph_adj] at huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (huv.1 (Subtype.ext (hu.trans hv.symm))).elim
    · have hcenter : v = triplePoint 1 :=
        huv.2.resolve_left (by
          intro h
          have hne : (0 : Fin 3) ≠ 1 := by decide
          exact hne (hu.symm.trans (congrArg Subtype.val h)))
      exact Or.inr ⟨0, Or.inr ⟨hcenter, Subtype.ext hu⟩⟩
    · have hcenter : u = triplePoint 1 :=
        huv.2.resolve_right (by
          intro h
          have hne : (0 : Fin 3) ≠ 1 := by decide
          exact hne (hv.symm.trans (congrArg Subtype.val h)))
      exact Or.inr ⟨0, Or.inl ⟨hcenter, Subtype.ext hv⟩⟩
    · refine Or.inl ⟨0, hu, hv, ?_⟩
      let u' : tripleDetached := ⟨u.val, hu⟩
      let v' : tripleDetached := ⟨v.val, hv⟩
      change (starGraph detachedTriplePoint₁).Adj u' v'
      have hcenter : u.val = (1 : Fin 3) ∨ v.val = 1 :=
        huv.2.imp (congrArg (fun z : TripleBlock => z.val))
          (congrArg (fun z : TripleBlock => z.val))
      exact (star_adj_labels detachedTriplePoint₁ u' v').mpr
        ⟨fun h => huv.1 (Subtype.ext h), hcenter⟩

private abbrev childCutBlocks : Fin 2 → CayleyBlock 3 :=
  Fin.lastCases ⟨{1}, ⟨1, by decide⟩⟩ (fun _ => ⟨{2}, ⟨2, by decide⟩⟩)

private abbrev childCutShape : OrderedBlockShape tripleDetached detachedTriplePoint₁ where
  q := 1
  blocks := childCutBlocks
  disjoint := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  cover := by
    intro v
    fin_cases v
    · simp [childCutBlocks, Fin.exists_fin_two]
      decide
    · exact ⟨fun _ => ⟨1, by decide⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨0, by decide⟩, fun _ => by decide⟩
  terminal_mem := by decide

private abbrev childCutFirst : FirstCallHistory childCutShape where
  input := tripleDetachedTree
  blocks := {
    trees := fun j => by
      refine Fin.lastCases ?_ (fun _ => ?_) j
      · simpa only [childCutShape, childCutBlocks, Fin.lastCases_last] using pointTree (1 : Fin 3)
      · simpa only [childCutShape, childCutBlocks, Fin.lastCases_castSucc] using
          pointTree (2 : Fin 3)
    detachedRoot := fun j => ⟨2, by
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      decide⟩ }
  attachment := fun _ => detachedTriplePoint₁

private def nestedChild : RawCallHistory 3 :=
  .mk tripleDetached [detachedTriplePoint₁, detachedTriplePoint₂] detachedTriplePoint₁
    childCutShape childCutFirst
    (fun _ => some (stoppedHistory ⟨2, by decide⟩ (pointTree 2) [⟨2, by decide⟩]))

private def nestedHistory : RawCallHistory 3 :=
  .mk TripleBlock [triplePoint 0, triplePoint 1, triplePoint 2] (triplePoint 0)
    tripleShape tripleFirst (fun _ => some nestedChild)

private theorem nestedChild_valid : nestedChild.Valid := by
  rw [nestedChild, RawCallHistory.valid_mk]
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j u v hu hv
      have huv : u = v := by
        fin_cases j
        · exact Subtype.ext ((Finset.mem_singleton.mp hu).trans
            (Finset.mem_singleton.mp hv).symm)
        · exact Subtype.ext ((Finset.mem_singleton.mp hu).trans
            (Finset.mem_singleton.mp hv).symm)
      subst v
      simp
    · intro j
      fin_cases j
      exact ⟨1, by decide, by decide⟩
    · intro j
      fin_cases j
      change (starGraph detachedTriplePoint₁).Adj detachedTriplePoint₂ detachedTriplePoint₁
      decide
    · intro u v huv
      fin_cases u <;> fin_cases v
      · exact (huv.ne rfl).elim
      · exact Or.inr ⟨0, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact (huv.ne rfl).elim
  · intro j
    fin_cases j
    exact ⟨rfl, rfl, HEq.rfl, stoppedHistory_valid _ _ _ rfl⟩

example : nestedHistory.Valid := by
  rw [nestedHistory, RawCallHistory.valid_mk]
  exact ⟨rfl, tripleFirst_valid, fun j => by
    fin_cases j
    exact ⟨rfl, rfl, HEq.rfl, nestedChild_valid⟩⟩

example : rawProcessWeight nestedHistory = 1 / 6 := by
  simp only [nestedHistory, nestedChild, rawProcessWeight_mk, Option.map_some, Option.getD_some]
  have h₀ : (tripleShape.blocks 0).vertices.card = 2 := rfl
  have h₁ : (tripleShape.blocks 1).vertices.card = 1 := rfl
  have h₂ : (childCutShape.blocks 0).vertices.card = 1 := rfl
  have h₃ : (childCutShape.blocks 1).vertices.card = 1 := rfl
  simp [firstCallWeight, suffixSize, Fin.sum_univ_two, Fin.prod_univ_two,
    stoppedHistory_weight, h₀, h₁, h₂, h₃, one_div]
  norm_num
  exact inverse_three_mul_inverse_two

private abbrev sharedTerminal : Finset (Fin 3) := {0, 1}

private abbrev sharedPivot : sharedTerminal := ⟨0, by decide⟩

private abbrev sharedBlocks : Fin 2 → CayleyBlock 3 :=
  Fin.lastCases ⟨sharedTerminal, ⟨0, by decide⟩⟩ (fun _ => ⟨{2}, ⟨2, by decide⟩⟩)

private abbrev sharedShape : OrderedBlockShape TripleBlock (triplePoint 0) where
  q := 1
  blocks := sharedBlocks
  disjoint := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  cover := by
    intro v
    refine ⟨fun _ => ?_, fun _ => Finset.mem_univ _⟩
    fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  terminal_mem := by decide

private def sharedTree : CayleyTreeOn sharedTerminal :=
  ⟨starGraph sharedPivot, isTree_starGraph _⟩

private abbrev sharedFirst : FirstCallHistory sharedShape where
  input := ⟨starGraph (triplePoint 0), isTree_starGraph _⟩
  blocks := {
    trees := fun j => by
      refine Fin.lastCases ?_ (fun _ => ?_) j
      · simpa only [sharedShape, sharedBlocks, Fin.lastCases_last] using sharedTree
      · simpa only [sharedShape, sharedBlocks, Fin.lastCases_castSucc] using pointTree (2 : Fin 3)
    detachedRoot := fun j => ⟨2, by
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      decide⟩ }
  attachment := fun _ => triplePoint 0

private def sharedHistory : RawCallHistory 3 :=
  .mk TripleBlock [triplePoint 0, triplePoint 1] (triplePoint 0) sharedShape sharedFirst
    (fun _ => none)

example : sharedHistory.Valid := by
  rw [sharedHistory, RawCallHistory.valid_mk]
  refine ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j u v hu hv
    fin_cases j
    · let u' : ({2} : Finset (Fin 3)) := ⟨u.val, hu⟩
      let v' : ({2} : Finset (Fin 3)) := ⟨v.val, hv⟩
      change (⊥ : SimpleGraph ↥({2} : Finset (Fin 3))).Adj u' v' ↔
        (starGraph (triplePoint 0)).Adj u v
      have huv : u = v := Subtype.ext ((Finset.mem_singleton.mp hu).trans
        (Finset.mem_singleton.mp hv).symm)
      exact (bot_adj u' v').trans ⟨False.elim, fun hadj => hadj.ne huv⟩
    · let u' : sharedTerminal := ⟨u.val, hu⟩
      let v' : sharedTerminal := ⟨v.val, hv⟩
      change (starGraph sharedPivot).Adj u' v' ↔ (starGraph (triplePoint 0)).Adj u v
      exact (star_adj_labels sharedPivot u' v').trans (star_adj_labels (triplePoint 0) u v).symm
  · intro j
    fin_cases j
    exact ⟨1, by decide, by decide⟩
  · intro j
    fin_cases j
    change (starGraph (triplePoint 0)).Adj (triplePoint 2) (triplePoint 0)
    decide
  · intro u v huv
    have hu : u.val = 2 ∨ u.val ∈ sharedTerminal := by
      fin_cases u <;> decide
    have hv : v.val = 2 ∨ v.val ∈ sharedTerminal := by
      fin_cases v <;> decide
    change (starGraph (triplePoint 0)).Adj u v at huv
    rw [starGraph_adj] at huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (huv.1 (Subtype.ext (hu.trans hv.symm))).elim
    · have hcenter : v = triplePoint 0 :=
        huv.2.resolve_left (by
          intro h
          have hne : (2 : Fin 3) ≠ 0 := by decide
          exact hne (hu.symm.trans (congrArg Subtype.val h)))
      exact Or.inr ⟨0, Or.inl ⟨Subtype.ext hu, hcenter⟩⟩
    · have hcenter : u = triplePoint 0 :=
        huv.2.resolve_right (by
          intro h
          have hne : (2 : Fin 3) ≠ 0 := by decide
          exact hne (hv.symm.trans (congrArg Subtype.val h)))
      exact Or.inr ⟨0, Or.inr ⟨Subtype.ext hv, hcenter⟩⟩
    · refine Or.inl ⟨1, hu, hv, ?_⟩
      let u' : sharedTerminal := ⟨u.val, hu⟩
      let v' : sharedTerminal := ⟨v.val, hv⟩
      change (starGraph sharedPivot).Adj u' v'
      have hcenter : u.val = (0 : Fin 3) ∨ v.val = 0 :=
        huv.2.imp (congrArg (fun z : TripleBlock => z.val))
          (congrArg (fun z : TripleBlock => z.val))
      exact (star_adj_labels sharedPivot u' v').mpr
        ⟨fun h => huv.1 (Subtype.ext h), hcenter⟩
  · intro j t ht
    fin_cases j
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide

example : rawProcessWeight sharedHistory = 1 / 6 := by
  rw [sharedHistory, rawProcessWeight_mk]
  have h₀ : (sharedShape.blocks 0).vertices.card = 1 := rfl
  have h₁ : (sharedShape.blocks 1).vertices.card = 2 := rfl
  simp [firstCallWeight, suffixSize, Fin.sum_univ_two, Fin.prod_univ_two, h₀, h₁, one_div]
  norm_num
  exact inverse_three_mul_inverse_two

private def reversedChild : RawCallHistory 3 :=
  stoppedHistory detachedTriplePoint₂ tripleDetachedTree
    [detachedTriplePoint₂, detachedTriplePoint₁]

private def reversedHistory : RawCallHistory 3 :=
  .mk TripleBlock [triplePoint 0, triplePoint 1, triplePoint 2] (triplePoint 0)
    tripleShape tripleFirst (fun _ => some reversedChild)

private theorem reversedHistory_invalid : ¬reversedHistory.Valid := by
  rw [reversedHistory, RawCallHistory.valid_mk]
  intro hv
  have h := hv.2.2 (0 : Fin 1)
  have he : ([2, 1] : List (Fin 3)) = [1, 2] := h.2.1
  exact (by decide : ([2, 1] : List (Fin 3)) ≠ [1, 2]) he

example : rawHistoryMass reversedHistory = 0 := by
  simp [rawHistoryMass, reversedHistory_invalid]

example : ¬GoodClockEvent singletonRun 1 := by
  intro h
  apply h.1
  change AuxiliaryStopBy singletonRun.edgeClock singletonRun.stopClock singletonHistory 0 1
  rw [singletonHistory, stoppedHistory, auxiliaryStopBy_mk]
  exact Or.inl (by change (0 : ℝ) + 1 ≤ 1; norm_num)

example (h : RawCallHistory 2) (j : Fin 4) :
    (rawMarkedOutput (fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0) h).2 1 j =
      (rawMarkedOutput (fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0) h).2 2 j := by
  rfl

example : canonicalTargets (Fin.cons (0 : Fin 2) id) = [0, 1] := by
  decide

example : canonicalTargets (fun i : Fin 3 => if i = 2 then (1 : Fin 2) else 0) =
    [0, 1] := by
  decide

example {n k : ℕ} (targets : Fin k → Fin n) (lam : ℝ) :
    Measure (LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) :=
  cayleyInputClockLaw targets lam

open scoped Classical in
example {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (targets : Fin k → Fin n)
    (a b : Fin n) (hab : a ≠ b) (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ μ : Measure (CommonClockRun n k),
      CommonClockLaw μ targets (1 / Real.sqrt n) ∧
      (∀ h : RawCallHistory n, μ {run | run.history = h} =
        if h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets then
          rawHistoryMass h else 0) ∧
      (∀ o, μ.map (fun run => rawMarkedOutput run.targets run.history) {o} =
        freshOutputMass targets o) ∧
      (μ {run | markedDistanceError run T >
        (((2 * k - 1 : ℕ) : ℝ) / Real.sqrt n + ε)}).toReal ≤
        k * T / Real.sqrt n + (Nat.choose k 2 : ℝ) *
          (∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n) +
        (k / ε) * (∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n) := by
  have hn' : 1 ≤ n := by omega
  have hlam : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  obtain ⟨μ, hμ⟩ := exists_commonClockLaw hn' hk targets hlam
  exact ⟨μ, hμ, hμ.measure_history hlam, hμ.measure_markedOutput hlam,
    markedDistanceError_probability hn hk μ targets hμ a b hab T ε hT hε⟩

end

end BGWTest.CayleyCutComparison
