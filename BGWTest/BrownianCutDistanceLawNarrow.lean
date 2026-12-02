/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.BrownianCutDistanceLaw

/-!
# Narrow checks for the Brownian cut-distance laws
-/

namespace BGWTest.BrownianCutDistanceLaw

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.ContinuumTrees
open BGW.Fragmentation MeasureTheory ProbabilityTheory Set Filter Topology
open BGW.ContinuumTrees.RealTree BGW.MetricMeasure
open scoped ENNReal NNReal unitInterval

noncomputable section

example (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in Ioc 0 x, t * Real.exp (-t ^ 2 / 2) = 1 - Real.exp (-x ^ 2 / 2) := by
  have hDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => -Real.exp (-(s ^ 2) / 2))
        (t * Real.exp (-(t ^ 2) / 2)) t := by
    have h : HasDerivAt (fun s : ℝ => -(s ^ 2) / 2) (-t) t := by
      convert (((hasDerivAt_id t).pow 2).neg.div_const (2 : ℝ)) using 1
      · rfl
      · change -t = -(2 * t ^ (2 - 1) * 1) / 2
        ring
    convert h.exp.neg using 1
    ring
  rw [← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t)]
  · norm_num
    ring
  · have hc : Continuous (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) := by fun_prop
    exact hc.intervalIntegrable _ _

example (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
      1 - (scaledCayleyPairDistanceLaw (n + 2) (0 : Fin (n + 2)) (1 : Fin (n + 2))
        {y | x < y}).toReal) atTop (𝓝 (1 - Real.exp (-x ^ 2 / 2))) :=
  tendsto_const_nhds.sub (tendsto_cayleyPairDistance_rayleigh x hx)

example : 1 - Real.exp (-(0 : ℝ) ^ 2 / 2) = 0 := by norm_num

example (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab)
    (i j : Fin 3) :
    horizonRainMeasure (codedStickLengths e v) points 0 = 0 ∧
    horizonRainMeasure (codedStickLengths e v) points (1 / 4) =
      (horizonRainMeasure (codedStickLengths e v) points 1).restrict {p | p.1 ∈ Ioc 0 (1 / 4)} ∧
    brownianTruncatedCutMatrix 1 0 e v points i j = 0 ∧
    brownianTruncatedCutMatrix 1 (1 / 4) e v points i j ≤
      brownianTruncatedCutMatrix 1 1 e v points i j := by
  have hT : (1 / 4 : ℝ≥0) ≤ 1 := by
    exact_mod_cast (show (1 / 4 : ℝ) ≤ 1 by norm_num)
  exact ⟨horizonRainMeasure_zero _ _, horizonRainMeasure_mono _ _ hT,
    brownianTruncatedCutMatrix_zero _ _ _ _ _ _,
    brownianTruncatedCutMatrix_mono 1 e v points i j hT⟩

private def twoTree : LabelledTree 2 :=
  ⟨SimpleGraph.pathGraph 2, SimpleGraph.isTree_pathGraph_add_one 1⟩

private def oneEdge : twoTree.1.edgeSet :=
  ⟨s(0, 1), by
    change s((0 : Fin 2), 1) ∈ (SimpleGraph.pathGraph 2).edgeSet
    rw [SimpleGraph.mem_edgeSet]
    decide⟩

private theorem eq_oneEdge (e : twoTree.1.edgeSet) : e = oneEdge := by
  classical
  have h := twoTree.2.card_edgeFinset
  rw [SimpleGraph.edgeFinset_card, Fintype.card_fin] at h
  exact Fintype.card_le_one_iff.mp (by omega) _ _

private theorem twoTree_preCut (a t : ℝ≥0) (ht : t ≤ a) :
    cayleyCutGraph twoTree (fun _ => (a : ℝ)) t = twoTree.1 := by
  rw [← SimpleGraph.edgeSet_inj]
  apply le_antisymm (SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _))
  intro e he
  exact (cayleyCutGraph_edgeSet_iff twoTree (fun _ => (a : ℝ)) t ⟨e, he⟩).mpr (by simpa)

private theorem twoTree_postCut (a t : ℝ≥0) (ht : a < t) :
    cayleyCutGraph twoTree (fun _ => (a : ℝ)) t = ⊥ := by
  rw [← SimpleGraph.edgeSet_inj]
  apply le_antisymm ?_ (SimpleGraph.edgeSet_mono bot_le)
  intro e he
  have he' := SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
  have hn := (cayleyCutGraph_edgeSet_iff twoTree (fun _ => (a : ℝ)) t ⟨e, he'⟩).mp he
  exact (ht.not_ge (by simpa using hn)).elim

private theorem twoTree_sep (a : ℝ≥0) :
    cayleySeparationTime twoTree (fun _ => (a : ℝ)) 0 1 = a := by
  have hab : (0 : Fin 2) ≠ 1 := by decide
  apply le_antisymm
  · by_contra! h
    have := (reachable_iff_le_cayleySeparationTime twoTree _ hab _).mpr
      (le_refl (cayleySeparationTime twoTree (fun _ => (a : ℝ)) 0 1))
    rw [twoTree_postCut _ _ h, SimpleGraph.reachable_bot] at this
    exact hab this
  · exact (reachable_iff_le_cayleySeparationTime twoTree _ hab _).mp
      (by rw [twoTree_preCut _ _ le_rfl]; exact twoTree.2.connected.preconnected 0 1)

private theorem twoTree_count (a t : ℝ≥0) (i : Fin 2) :
    cayleyEffectiveCutCount twoTree (fun _ => (a : ℝ)) i t = if a ≤ t then 1 else 0 := by
  classical
  have hU : (Finset.univ : Finset twoTree.1.edgeSet) = {oneEdge} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun e _ => eq_oneEdge e⟩
  have hreach : (cayleyCutGraph twoTree (fun _ => (a : ℝ)) a).Reachable i (0 : Fin 2) := by
    rw [twoTree_preCut _ _ le_rfl]
    exact twoTree.2.connected.preconnected _ _
  have hev : ∃ v ∈ (oneEdge : Sym2 (Fin 2)),
      (cayleyCutGraph twoTree (fun _ => (a : ℝ)) a).Reachable i v :=
    ⟨0, by simp [oneEdge], hreach⟩
  rw [cayleyEffectiveCutCount, Finset.card_filter, hU, Finset.sum_singleton]
  simp only [Real.toNNReal_coe, hev, and_true]

private def twoMarks : Fin 2 → Fin 2 := id

private theorem twoTree_actual_root (a T : ℝ≥0) :
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T 0 1 =
      if a ≤ T then 1 / Real.sqrt 2 else 0 := by
  change (cayleyEffectiveCutCount twoTree (fun _ => (a : ℝ)) 0 T : ℝ) /
    Real.sqrt 2 = _
  rw [twoTree_count]
  split <;> simp

private theorem twoTree_actual_pair (a T : ℝ≥0) :
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T 1 2 = 0 := by
  let N (i : Fin 2) (t : ℝ≥0) :=
    (cayleyEffectiveCutCount twoTree (fun _ => (a : ℝ)) i t : ℝ) / Real.sqrt 2
  let S := cayleySeparationTime twoTree (fun _ => (a : ℝ)) 0 1
  change (if (0 : Fin 2) = 1 then 0 else
    (N 0 T - N 0 (min T S)) + (N 1 T - N 1 (min T S))) = 0
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp [hn, N, S, twoTree_sep, twoTree_count]

private theorem twoTree_fraction (a : ℝ≥0) (i : Fin 2) (s : ℝ) (hs : 0 ≤ s) :
    ((cayleyComponent twoTree (fun _ => (a : ℝ)) s.toNNReal i).card : ℝ) / 2 =
      if s ≤ (a : ℝ) then 1 else 1 / 2 := by
  by_cases h : s ≤ (a : ℝ)
  · have ht : s.toNNReal ≤ a := by
      exact NNReal.coe_le_coe.mp (by simpa only [Real.coe_toNNReal _ hs] using h)
    have hC : cayleyComponent twoTree (fun _ => (a : ℝ)) s.toNNReal i = Finset.univ := by
      ext j
      rw [cayleyComponent_mem_iff, twoTree_preCut _ _ ht]
      simp only [Finset.mem_univ, iff_true]
      exact twoTree.2.connected.preconnected _ _
    simp [hC, h]
  · have ht : a < s.toNNReal := by
      exact NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal _ hs] using lt_of_not_ge h)
    have hC : cayleyComponent twoTree (fun _ => (a : ℝ)) s.toNNReal i = {i} := by
      ext j
      rw [cayleyComponent_mem_iff, twoTree_postCut _ _ ht, SimpleGraph.reachable_bot,
        Finset.mem_singleton, eq_comm]
    simp [hC, h]

private theorem twoTree_truncated_root (a T : ℝ≥0) :
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T 0 1 =
      min (T : ℝ) a + max ((T : ℝ) - a) 0 / 2 := by
  let m (s : ℝ) := ((cayleyComponent twoTree (fun _ => (a : ℝ)) s.toNNReal 0).card : ℝ) / 2
  change (∫ s in Ioc (0 : ℝ) (T : ℝ), m s) = _
  by_cases h : (T : ℝ) ≤ a
  · have h_eq : EqOn m (fun _ => 1) (Ioc (0 : ℝ) (T : ℝ)) := by
      intro s hs
      dsimp only [m]
      rw [twoTree_fraction a 0 s hs.1.le, ite_eq_left (hs.2.trans h)]
    have hv : (volume : Measure ℝ).real (Ioc 0 (T : ℝ)) = T := by
      rw [Real.volume_real_Ioc, sub_zero]
      exact max_eq_left (show 0 ≤ (T : ℝ) from T.2)
    rw [setIntegral_congr_fun measurableSet_Ioc h_eq, setIntegral_const, smul_eq_mul, hv]
    simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
  · push Not at h
    let l := Ioc (0 : ℝ) (a : ℝ)
    let r := Ioc (a : ℝ) (T : ℝ)
    have hl : EqOn m (fun _ => 1) l := by
      intro s hs
      dsimp only [m]
      rw [twoTree_fraction a 0 s hs.1.le, ite_eq_left hs.2]
    have hr : EqOn m (fun _ => (1 / 2 : ℝ)) r := by
      intro s hs
      dsimp only [m]
      rw [twoTree_fraction a 0 s (a.2.trans hs.1.le), ite_eq_right hs.1.not_ge]
    have hil : IntegrableOn m l :=
      (integrableOn_const (by simp [l, Real.volume_Ioc])).congr_fun hl.symm measurableSet_Ioc
    have hir : IntegrableOn m r :=
      (integrableOn_const (by simp [r, Real.volume_Ioc])).congr_fun hr.symm measurableSet_Ioc
    have hUnion : l ∪ r = Ioc 0 (T : ℝ) := Ioc_union_Ioc_eq_Ioc
      (show 0 ≤ (a : ℝ) from a.2) h.le
    rw [← hUnion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hil hir,
      setIntegral_congr_fun measurableSet_Ioc hl, setIntegral_congr_fun measurableSet_Ioc hr]
    have ha : 0 ≤ (a : ℝ) := a.2
    simp [ha, h.le, div_eq_mul_inv]

private theorem twoTree_truncated_pair (a T : ℝ≥0) :
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T 1 2 =
      max ((T : ℝ) - a) 0 := by
  let m (i : Fin 2) (s : ℝ) :=
    ((cayleyComponent twoTree (fun _ => (a : ℝ)) s.toNNReal i).card : ℝ) / 2
  let S := cayleySeparationTime twoTree (fun _ => (a : ℝ)) 0 1
  change (if (0 : Fin 2) = 1 then 0 else
    ∫ s in Ioc (S : ℝ) (T : ℝ), m 0 s + m 1 s) = max ((T : ℝ) - a) 0
  rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  have he : S = a := twoTree_sep a
  rw [he, setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1 : ℝ))]
  · rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc]
  · intro s hs
    dsimp only [m]
    rw [twoTree_fraction a 0 s (a.2.trans hs.1.le),
      twoTree_fraction a 1 s (a.2.trans hs.1.le), ite_eq_right hs.1.not_ge]
    norm_num

example (a T₁ T₂ : ℝ≥0) (h₁ : T₁ < a) (h₂ : a < T₂) :
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T₁ 1 2 = 0 ∧
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T₂ 1 2 = (T₂ : ℝ) - a ∧
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T₁ 1 2 = 0 ∧
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks T₂ 1 2 = 0 := by
  have ha : (T₁ : ℝ) ≤ a := NNReal.coe_le_coe.mpr h₁.le
  have hb : (a : ℝ) ≤ T₂ := NNReal.coe_le_coe.mpr h₂.le
  exact ⟨(twoTree_truncated_pair a T₁).trans (max_eq_right (sub_nonpos.mpr ha)),
    (twoTree_truncated_pair a T₂).trans (max_eq_left (sub_nonneg.mpr hb)),
    twoTree_actual_pair a T₁, twoTree_actual_pair a T₂⟩

example (a : ℝ≥0) :
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks a 0 1 = 1 / Real.sqrt 2 ∧
    cayleyActualCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks a 1 2 = 0 ∧
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks a 1 2 = 0 ∧
    cayleyTruncatedCutMatrix twoTree (fun _ => (a : ℝ)) twoMarks a 0 1 = (a : ℝ) := by
  refine ⟨?_, twoTree_actual_pair a a, ?_, ?_⟩
  · rw [twoTree_actual_root, ite_eq_left le_rfl]
  · rw [twoTree_truncated_pair, sub_self, max_self]
  · rw [twoTree_truncated_root, min_self, sub_self, max_self, zero_div, add_zero]

open SimpleGraph

private def twoEdges : LabelledTree 3 :=
  ⟨edge 0 1 ⊔ edge 1 2, isTree_iff_connected_and_card.mpr
    ⟨(connected_pathGraph_add_one 2).mono (by
        intro u v h
        rw [pathGraph_adj] at h
        fin_cases u <;> fin_cases v <;> simp_all [edge_adj]),
      by
        classical
        rw [Nat.card_eq_fintype_card, ← edgeFinset_card,
          card_edgeFinset_sup_edge (edge (0 : Fin 3) 1)
            (by simp [edge_adj] : ¬ (edge (0 : Fin 3) 1).Adj 1 2) (by decide : (1 : Fin 3) ≠ 2)]
        simp [edgeFinset, edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]⟩⟩

private def leftEdge : twoEdges.1.edgeSet :=
  ⟨s((0 : Fin 3), 1), by
    change s((0 : Fin 3), 1) ∈ (edge (0 : Fin 3) 1 ⊔ edge 1 2).edgeSet
    simp [edgeSet_sup, edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]⟩

private def rightEdge : twoEdges.1.edgeSet :=
  ⟨s((1 : Fin 3), 2), by
    change s((1 : Fin 3), 2) ∈ (edge (0 : Fin 3) 1 ⊔ edge 1 2).edgeSet
    simp [edgeSet_sup, edgeSet_edge_of_ne (by decide : (1 : Fin 3) ≠ 2)]⟩

private theorem leftEdge_ne_rightEdge : leftEdge ≠ rightEdge := by
  intro h
  have he := congrArg Subtype.val h
  change s((0 : Fin 3), 1) = s((1 : Fin 3), 2) at he
  exact (by decide : s((0 : Fin 3), 1) ≠ s((1 : Fin 3), 2)) he

private theorem edge3_cases (e : twoEdges.1.edgeSet) : e = leftEdge ∨ e = rightEdge := by
  have he := e.property
  change e.val ∈ (edge (0 : Fin 3) 1 ⊔ edge 1 2).edgeSet at he
  rw [edgeSet_sup, edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1),
    edgeSet_edge_of_ne (by decide : (1 : Fin 3) ≠ 2)] at he
  exact he.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))

private def clock3 (a b : ℝ≥0) (e : twoEdges.1.edgeSet) : ℝ := by
  classical
  exact if e = leftEdge then a else b

private theorem clock3_left (a b : ℝ≥0) : (clock3 a b leftEdge).toNNReal = a := by
  simp [clock3]

private theorem clock3_right (a b : ℝ≥0) : (clock3 a b rightEdge).toNNReal = b := by
  simp [clock3, leftEdge_ne_rightEdge.symm]

private theorem cutGraph3_adj (a b t : ℝ≥0) (u v : Fin 3) :
    (cayleyCutGraph twoEdges (clock3 a b) t).Adj u v ↔
      ((edge 0 1 : SimpleGraph (Fin 3)).Adj u v ∧ t ≤ a) ∨
      ((edge 1 2 : SimpleGraph (Fin 3)).Adj u v ∧ t ≤ b) := by
  have hleft : s(u,v) = leftEdge.val ↔ (edge (0 : Fin 3) 1).Adj u v := by
    rw [← mem_edgeSet, edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rfl
  have hright : s(u,v) = rightEdge.val ↔ (edge (1 : Fin 3) 2).Adj u v := by
    rw [← mem_edgeSet, edgeSet_edge_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rfl
  have hdis : ¬ ((edge (0 : Fin 3) 1).Adj u v ∧ (edge (1 : Fin 3) 2).Adj u v) :=
    fun ⟨h, h'⟩ =>
      leftEdge_ne_rightEdge (Subtype.ext ((hleft.mpr h).symm.trans (hright.mpr h')))
  have heq : s(u,v) ∈ (Subtype.val : twoEdges.1.edgeSet → Sym2 (Fin 3)) ''
      {e | (clock3 a b e).toNNReal < t} ↔
      ((edge (0 : Fin 3) 1).Adj u v ∧ a < t) ∨
        ((edge (1 : Fin 3) 2).Adj u v ∧ b < t) := by
    constructor
    · rintro ⟨e, he, huv⟩
      rcases edge3_cases e with rfl | rfl
      · exact Or.inl ⟨hleft.mp huv.symm, by simpa only [mem_ofPred_eq, clock3_left] using he⟩
      · exact Or.inr ⟨hright.mp huv.symm, by simpa only [mem_ofPred_eq, clock3_right] using he⟩
    · rintro (⟨he, ht⟩ | ⟨he, ht⟩)
      · exact ⟨leftEdge, by simpa only [mem_ofPred_eq, clock3_left] using ht,
          (hleft.mpr he).symm⟩
      · exact ⟨rightEdge, by simpa only [mem_ofPred_eq, clock3_right] using ht,
          (hright.mpr he).symm⟩
  rw [cayleyCutGraph, deleteEdges_adj, heq]
  change ((edge (0 : Fin 3) 1).Adj u v ∨ (edge (1 : Fin 3) 2).Adj u v) ∧ _ ↔ _
  rw [← not_lt, ← not_lt]
  tauto

private theorem reach3_left (a b t : ℝ≥0) :
    (cayleyCutGraph twoEdges (clock3 a b) t).Reachable 0 1 ↔ t ≤ a := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.nonempty_neighborSet_left (by decide)
    rcases (cutGraph3_adj a b t 0 v).mp hv with ⟨_, ha⟩ | ⟨hv, _⟩
    · exact ha
    · simp [edge_adj] at hv
  · intro h
    apply Adj.reachable
    exact (cutGraph3_adj a b t 0 1).mpr (Or.inl ⟨by simp [edge_adj], h⟩)

private theorem reach3_right (a b t : ℝ≥0) :
    (cayleyCutGraph twoEdges (clock3 a b) t).Reachable 0 2 ↔ t ≤ min a b := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.nonempty_neighborSet_left (by decide)
    obtain ⟨w, hw⟩ := h.symm.nonempty_neighborSet_left (by decide)
    apply le_min
    · exact ((cutGraph3_adj a b t 0 v).mp hv).elim And.right
        (fun h => by simp [edge_adj] at h)
    · exact ((cutGraph3_adj a b t 2 w).mp hw).elim
        (fun h => by simp [edge_adj] at h) And.right
  · intro h
    apply ((reach3_left a b t).mpr (h.trans (min_le_left _ _))).trans
    apply Adj.reachable
    exact (cutGraph3_adj a b t 1 2).mpr
      (Or.inr ⟨by simp [edge_adj], h.trans (min_le_right _ _)⟩)

private theorem count3 (a b t : ℝ≥0) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 t =
      (if a ≤ t then 1 else 0) + (if b ≤ a ∧ b ≤ t then 1 else 0) := by
  classical
  have hu : (Finset.univ : Finset twoEdges.1.edgeSet) = {leftEdge, rightEdge} := by
    ext e
    simpa using edge3_cases e
  have hl := cayleyEffectiveCutCount_edge_iff twoEdges (clock3 a b) 0 leftEdge 0 1 rfl
  have hr := cayleyEffectiveCutCount_edge_iff twoEdges (clock3 a b) 0 rightEdge 1 2 rfl
  have hh : b ≤ a ∨ b ≤ min a b ↔ b ≤ a := by simp
  rw [clock3_left] at hl
  rw [clock3_right] at hr
  have hl' := hl.mpr (Or.inl SimpleGraph.Reachable.rfl)
  have hr' := hr.trans ((or_congr (reach3_left a b b) (reach3_right a b b)).trans hh)
  unfold cayleyEffectiveCutCount
  rw [Finset.card_filter, hu, Finset.sum_insert (by simpa using leftEdge_ne_rightEdge),
    Finset.sum_singleton, clock3_left, clock3_right]
  simp only [hl', hr', and_true]
  congr 1
  exact if_congr and_comm rfl rfl


private theorem sep3 (a b : ℝ≥0) : cayleySeparationTime twoEdges (clock3 a b) 0 2 = min a b := by
  have hn : (0 : Fin 3) ≠ 2 := by decide
  apply le_antisymm
  · exact (reach3_right a b _).mp
      ((reachable_iff_le_cayleySeparationTime twoEdges _ hn _).mpr le_rfl)
  · exact (reachable_iff_le_cayleySeparationTime twoEdges _ hn _).mp
      ((reach3_right a b _).mpr le_rfl)

private theorem count3_peak (a b t : ℝ≥0) (hab : a < b) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 2 t =
      (if a ≤ t then 1 else 0) + (if b ≤ t then 1 else 0) := by
  classical
  have hu : (Finset.univ : Finset twoEdges.1.edgeSet) = {leftEdge, rightEdge} := by
    ext e
    simpa using edge3_cases e
  have hl := cayleyEffectiveCutCount_edge_iff twoEdges (clock3 a b) 2 leftEdge 0 1 rfl
  have hr := cayleyEffectiveCutCount_edge_iff twoEdges (clock3 a b) 2 rightEdge 1 2 rfl
  rw [clock3_left] at hl
  rw [clock3_right] at hr
  have hl' := hl.mpr (Or.inl (((reach3_right a b a).mpr (le_min le_rfl hab.le)).symm))
  have hr' := hr.mpr (Or.inr Reachable.rfl)
  rw [cayleyEffectiveCutCount, Finset.card_filter, hu,
    Finset.sum_insert (by simpa using leftEdge_ne_rightEdge), Finset.sum_singleton,
    clock3_left, clock3_right]
  simp only [hl', hr', and_true]

private def pathMarks : Fin 2 → Fin 3 := Fin.cons 0 (fun _ => 2)

example (a b : ℝ≥0) (hab : a < b) :
    cayleyActualCutMatrix twoEdges (clock3 a b) pathMarks b 1 2 = 1 / Real.sqrt 3 := by
  let N (i : Fin 3) (t : ℝ≥0) :=
    (cayleyEffectiveCutCount twoEdges (clock3 a b) i t : ℝ) / Real.sqrt 3
  let S := cayleySeparationTime twoEdges (clock3 a b) 0 2
  change (if (0 : Fin 3) = 2 then 0 else
    (N 0 b - N 0 (min b S)) + (N 2 b - N 2 (min b S))) = _
  have hn : (0 : Fin 3) ≠ 2 := by decide
  have he : S = a := (sep3 a b).trans (min_eq_left hab.le)
  rw [ite_eq_right hn, he, min_eq_right hab.le]
  simp [N, count3, count3_peak a b _ hab, hab.le, hab.not_ge]
  ring

end

end BGWTest.BrownianCutDistanceLaw

namespace BGWTest.BrownianCutDistanceLaw

open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.MetricMeasure
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

noncomputable section

private def tentExcursion : C(unitInterval, ℝ) :=
  ⟨fun t => min t.val (1 - t.val), by fun_prop⟩

private abbrev tentCode := codedExcursion tentExcursion
private abbrev midTime : unitInterval := ⟨1 / 2, by norm_num⟩
private abbrev quarterTime : unitInterval := ⟨1 / 4, by norm_num⟩
private abbrev thirdQuarterTime : unitInterval := ⟨3 / 4, by norm_num⟩

private def tentTimes : ℕ → unitInterval := fun _ => midTime
private abbrev tentMarks := codedMarks tentExcursion tentTimes
private abbrev tentRoot := tentMarks 0
private abbrev tentPeak := tentMarks 1

private theorem tentCode_apply (s : unitInterval) :
    tentCode s = 2 * min s.val (1 - s.val) := rfl

private theorem tentCode_bounds (s : unitInterval) : 0 ≤ tentCode s ∧ tentCode s ≤ 1 := by
  rw [tentCode_apply]
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  rcases le_total s.val (1 - s.val) with ht | ht
  · rw [min_eq_left ht]
    constructor <;> linarith
  · rw [min_eq_right ht]
    constructor <;> linarith

private theorem tentCodingDist (s t : unitInterval) :
    Coding.codingDist tentCode s t = |tentCode s - tentCode t| := by
  have h : Coding.intervalMin tentCode s t = min (tentCode s) (tentCode t) := by
    refine le_antisymm (le_min (Coding.intervalMin_le_left _ _ _)
      (Coding.intervalMin_le_right _ _ _)) (Coding.le_intervalMin _ _ _ ?_)
    intro r hr
    rw [tentCode_apply, tentCode_apply, tentCode_apply]
    have hm : 2 * min r.val (1 - r.val) = min (2 * r.val) (2 * (1 - r.val)) :=
      mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [hm]
    have h₁ : min s.val t.val ≤ r.val := hr.1
    have h₂ : r.val ≤ max s.val t.val := hr.2
    rcases le_total s.val t.val with hst | hts
    · rw [min_eq_left hst] at h₁
      rw [max_eq_right hst] at h₂
      exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans h₁) (by norm_num : (0 : ℝ) ≤ 2)))
        ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (sub_le_sub_left h₂ _)) (by norm_num : (0 : ℝ) ≤ 2)))
    · rw [min_eq_right hts] at h₁
      rw [max_eq_left hts] at h₂
      exact le_min ((min_le_right _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans h₁) (by norm_num : (0 : ℝ) ≤ 2)))
        ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans (sub_le_sub_left h₂ _)) (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Coding.codingDist, h]
  rcases le_total (tentCode s) (tentCode t) with hst | hts
  · rw [min_eq_left hst, abs_of_nonpos (sub_nonpos.mpr hst)]
    ring
  · rw [min_eq_right hts, abs_of_nonneg (sub_nonneg.mpr hts)]
    ring

private theorem tentRoot_eq : tentRoot = Coding.projection tentCode 0 := codedMarks_zero _ _
private theorem tentPeak_eq : tentPeak = Coding.projection tentCode midTime := codedMarks_succ _ _ _

private theorem tentRoot_dist_proj (t : unitInterval) :
    dist tentRoot (Coding.projection tentCode t) = tentCode t := by
  rw [tentRoot_eq, Coding.dist_projection, tentCodingDist]
  have h0 : tentCode 0 = 0 := by
    rw [tentCode_apply]
    norm_num
  rw [h0, zero_sub, abs_neg, abs_of_nonneg (tentCode_bounds t).1]

private theorem tentRoot_dist_peak : dist tentRoot tentPeak = 1 := by
  rw [tentPeak_eq, tentRoot_dist_proj, tentCode_apply]
  norm_num

private abbrev tentRealize (k : ℕ) (u : ℝ) : Coding.Space tentCode :=
  realizedCutPoint (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks k u

private theorem tent_firstStick : sampledStickSequence tentMarks 0 = 1 := by
  let F := Coding.fourPoint tentCode
  let G a b := (Coding.isRealTree tentCode a b).1
  rw [sampledStickSequence_eq_dist_spanProjection F G]
  have hp := spanProjection_mem F G (fun i : Fin 1 => tentMarks i.val) tentPeak
  have he : (fun i : Fin 1 => tentMarks i.val) = fun _ => tentRoot := by
    funext i
    fin_cases i
    rfl
  rw [he] at hp
  have hm : span (fun _ : Fin 1 => tentRoot) = {tentRoot} := by
    ext x
    simp [span, mem_segment_iff]
    change dist tentRoot x + dist x tentRoot = 0 ↔ x = tentRoot
    rw [_root_.dist_comm tentRoot x, ← two_mul]
    simp
  rw [hm] at hp
  rw [he, Set.mem_singleton_iff.mp hp]
  exact (_root_.dist_comm tentPeak tentRoot).trans tentRoot_dist_peak

private abbrev tentCut := Coding.projection tentCode quarterTime

private theorem tentRealize_cut : tentRealize 0 (1 / 2) = tentCut := by
  have hu : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < sampledStickSequence tentMarks 0 := by
    rw [tent_firstStick]
    norm_num
  have hd := (realizedCutPoint_mem_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks 0 hu).2
  obtain ⟨t, ht⟩ := Coding.projection_surjective tentCode (tentRealize 0 (1 / 2))
  change dist tentPeak (tentRealize 0 (1 / 2)) = (1 / 2 : ℝ) at hd
  rw [← ht, tentPeak_eq, Coding.dist_projection, tentCodingDist,
    show tentCode midTime = 1 by rw [tentCode_apply]; norm_num,
    abs_of_nonneg (sub_nonneg.mpr (tentCode_bounds t).2)] at hd
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  apply dist_eq_zero.mp
  rw [← ht, Coding.dist_projection, tentCodingDist, hq]
  rw [show tentCode t = 1 / 2 by linarith, sub_self, abs_zero]

private def tentPoints (q : RainSlab) : FiniteSlab :=
  if q = (0, 0, 0) then ⟨1, fun _ => (1 / 2, 1 / 2)⟩ else ⟨0, Fin.elim0⟩

private abbrev tentLocations := brownianCutLocations tentExcursion tentTimes tentPoints

private theorem tent_cutLocations (s : ℝ) :
    tentLocations s =
      if (1 / 2 : ℝ) ≤ s then {tentCut} else ∅ := by
  ext z
  change z ∈ geometricRain (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1) tentMarks tentPoints s ↔ _
  rw [mem_geometricRain_iff, geometricRainMeasure_apply]
  · rw [tsum_eq_single (0, 0, 0)]
    · have hSlab : tentPoints (0, 0, 0) = ⟨1, fun _ => (1 / 2, 1 / 2)⟩ := by
        simp [tentPoints]
      have hlen : sampledStickSequence tentMarks 0 = 1 := tent_firstStick
      have ht₀ : 0 < (1 / 2 : ℝ≥0) := by positivity
      have ht₁ : (1 / 2 : ℝ≥0) ≤ 1 := by
        exact_mod_cast (show (1 / 2 : ℝ) ≤ 1 by norm_num)
      have hu₀ : 0 < (1 / 2 : ℝ) := by norm_num
      have hu₁ : (1 / 2 : ℝ) < 1 := by norm_num
      simp only [Nat.cast_zero, zero_add, hlen]
      generalize hc : tentPoints (0, 0, 0) = c
      rw [hSlab] at hc
      subst c
      simp only [Fin.sum_univ_one, ht₀, ht₁, hu₀, hu₁, and_self, ite_true]
      change ({p : ℝ≥0 × Coding.Space tentCode | (p.1 : ℝ) ≤ s ∧ p.2 = z}.indicator
        (fun _ => (1 : ℝ≥0∞)) ((1 / 2 : ℝ≥0), tentRealize 0 (1 / 2))) ≠ 0 ↔ _
      rw [tentRealize_cut]
      let B : Set (ℝ≥0 × Coding.Space tentCode) := {p | (p.1 : ℝ) ≤ s ∧ p.2 = z}
      let p : ℝ≥0 × Coding.Space tentCode := (1 / 2, tentCut)
      change B.indicator (fun _ => (1 : ℝ≥0∞)) p ≠ 0 ↔ _
      have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      have hm : p ∈ B ↔ (1 / 2 : ℝ) ≤ s ∧ tentCut = z := by
        change (((1 / 2 : ℝ≥0) : ℝ) ≤ s ∧ tentCut = z) ↔ _
        rw [hcoe]
      by_cases h : (1 / 2 : ℝ) ≤ s
      · rw [ite_eq_left h]
        by_cases hz : tentCut = z
        · rw [Set.indicator_of_mem (hm.mpr ⟨h, hz⟩)]
          simp [hz.symm]
        · rw [Set.indicator_of_notMem (fun hh => hz (hm.mp hh).2)]
          simp [Ne.symm hz]
      · rw [ite_eq_right h, Set.indicator_of_notMem (fun hh => h (hm.mp hh).1)]
        simp
    · intro q hq
      simp [tentPoints, hq]
  · exact (measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)

private theorem tent_cut_mem_segment_root (z : Coding.Space tentCode) :
    tentCut ∈ RealTree.segment tentRoot z ↔ (1 / 2 : ℝ) ≤ dist tentRoot z := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  rw [mem_segment_iff, tentRoot_dist_proj, tentRoot_dist_proj,
    Coding.dist_projection, tentCodingDist, hq]
  rcases le_total (tentCode t) (1 / 2 : ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> intro hh <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hh <;> linarith

private theorem tent_cut_mem_segment_peak (z : Coding.Space tentCode) :
    tentCut ∈ RealTree.segment tentPeak z ↔ dist tentRoot z ≤ (1 / 2 : ℝ) := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  have hm : tentCode midTime = 1 := by rw [tentCode_apply]; norm_num
  rw [mem_segment_iff, tentRoot_dist_proj, tentPeak_eq,
    Coding.dist_projection, Coding.dist_projection, Coding.dist_projection,
    tentCodingDist, tentCodingDist, tentCodingDist, hq, hm, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 - 1 / 2), abs_of_nonneg (sub_nonneg.mpr (tentCode_bounds t).2)]
  rcases le_total (tentCode t) (1 / 2 : ℝ) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> intro hh <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hh <;> linarith

private abbrev tentMass := (Coding.mass tentCode : Measure (Coding.Space tentCode))

private theorem tentComponent_root (s : ℝ) (hs : 1 / 2 ≤ s) :
    fullComponent tentLocations s tentRoot = {z | dist tentRoot z < 1 / 2} := by
  ext z
  rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_left hs,
    Set.disjoint_singleton_right, tent_cut_mem_segment_root]
  exact not_le

private theorem tentComponent_peak (s : ℝ) (hs : 1 / 2 ≤ s) :
    fullComponent tentLocations s tentPeak = {z | (1 / 2 : ℝ) < dist tentRoot z} := by
  ext z
  rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
    (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_left hs,
    Set.disjoint_singleton_right, tent_cut_mem_segment_peak]
  exact not_le

private theorem tentSeparation :
    firstSeparation tentLocations tentRoot tentPeak = ENNReal.ofReal (1 / 2) := by
  have heq : separationTimes tentLocations tentRoot tentPeak = Ici (1 / 2 : ℝ) := by
    ext s
    change (0 ≤ s ∧ fullComponent tentLocations s tentRoot ≠ fullComponent tentLocations s
      tentPeak) ↔ (1 / 2 : ℝ) ≤ s
    by_cases h : (1 / 2 : ℝ) ≤ s
    · refine ⟨fun _ => h, fun _ => ⟨by linarith, ?_⟩⟩
      rw [tentComponent_root s h, tentComponent_peak s h]
      intro he
      have hr : tentRoot ∈ {z : Coding.Space tentCode | dist tentRoot z < 1 / 2} := by
        simp
      rw [he] at hr
      change (1 / 2 : ℝ) < dist tentRoot tentRoot at hr
      rw [dist_self] at hr
      linarith
    · have hf (x : Coding.Space tentCode) : fullComponent tentLocations s x = univ := by
        ext z
        rw [mem_fullComponent_iff_disjoint_segment (Coding.fourPoint tentCode)
          (fun a b => (Coding.isRealTree tentCode a b).1), tent_cutLocations, ite_eq_right h]
        simp
      rw [hf, hf]
      exact ⟨fun h' => (h'.2 rfl).elim, fun h' => (h h').elim⟩
  rw [firstSeparation, heq]
  refine le_antisymm (sInf_le ⟨1 / 2, le_rfl, rfl⟩) (le_sInf ?_)
  intro x hx
  obtain ⟨u, hu, hEq⟩ := hx
  rw [← hEq]
  exact ENNReal.ofReal_le_ofReal hu

private theorem tentCut_null : tentMass {tentCut} = 0 := by
  rw [Coding.mass_apply tentCode (measurableSet_singleton _)]
  have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
  have hsub : Coding.projection tentCode ⁻¹' {tentCut} ⊆ {quarterTime, thirdQuarterTime} := by
    intro t ht
    have hd := congrArg (dist tentRoot) (Set.mem_singleton_iff.mp ht)
    rw [tentRoot_dist_proj, tentRoot_dist_proj, hq, tentCode_apply] at hd
    rcases le_total t.val (1 - t.val) with h | h
    · rw [min_eq_left h] at hd
      exact Or.inl (Subtype.ext (show t.val = 1 / 4 by linarith))
    · rw [min_eq_right h] at hd
      exact Or.inr (Set.mem_singleton_iff.mpr
        (Subtype.ext (show t.val = 3 / 4 by linarith)))
  apply measure_mono_null hsub
  change volume ({quarterTime} ∪ {thirdQuarterTime}) = 0
  exact measure_union_null (measure_singleton _) (measure_singleton _)

private theorem tentMass_sum (s : ℝ) (hs : 1 / 2 ≤ s) :
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s = 1 := by
  let A : Set (Coding.Space tentCode) := {z | dist tentRoot z < 1 / 2}
  let B : Set (Coding.Space tentCode) := {z | (1 / 2 : ℝ) < dist tentRoot z}
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_const.dist measurable_id)
  have hd : Disjoint A B := Set.disjoint_left.mpr fun z ha hb => by
    change dist tentRoot z < 1 / 2 at ha
    change (1 / 2 : ℝ) < dist tentRoot z at hb
    exact hb.not_gt ha
  have hUnion : A ∪ B = {tentCut}ᶜ := by
    ext z
    obtain ⟨t, rfl⟩ := Coding.projection_surjective tentCode z
    have hq : tentCode quarterTime = 1 / 2 := by rw [tentCode_apply]; norm_num
    have hd' : Coding.projection tentCode t = tentCut ↔ tentCode t = 1 / 2 := by
      rw [← dist_eq_zero, Coding.dist_projection, tentCodingDist, hq, abs_eq_zero, sub_eq_zero]
    simp only [A, B, Set.mem_union, mem_ofPred_eq, tentRoot_dist_proj, mem_compl_iff,
      mem_singleton_iff, hd', ← ne_iff_lt_or_gt]
  change tentMass.real (fullComponent tentLocations s tentRoot) +
    tentMass.real (fullComponent tentLocations s tentPeak) = 1
  rw [tentComponent_root s hs, tentComponent_peak s hs]
  change tentMass.real A + tentMass.real B = _
  rw [← measureReal_union hd hB, hUnion, measureReal_def, measure_compl
    (measurableSet_singleton _) (by rw [tentCut_null]; exact ENNReal.zero_ne_top),
    tentCut_null, tsub_zero, measure_univ, ENNReal.toReal_one]

example : brownianTruncatedCutMatrix 1 (1 / 4) tentExcursion tentTimes tentPoints 1 2 = 0 ∧
    brownianTruncatedCutMatrix 1 1 tentExcursion tentTimes tentPoints 1 2 = 1 / 2 := by
  have hDom (T : ℝ≥0) :
      {s ∈ Ioc (0 : ℝ) (T : ℝ) | firstSeparation tentLocations tentRoot tentPeak ≤
          ENNReal.ofReal s} = Icc (1 / 2) (T : ℝ) := by
    ext s
    simp only [tentSeparation, mem_ofPred_eq, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => ⟨(ENNReal.ofReal_le_ofReal_iff h.1.1.le).mp h.2, h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1], h.2⟩, ENNReal.ofReal_le_ofReal h.1⟩
  change (∫ s in {s ∈ Ioc 0 ((1 / 4 : ℝ≥0) : ℝ) |
    firstSeparation tentLocations tentRoot tentPeak ≤ ENNReal.ofReal s},
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s) = 0 ∧
    (∫ s in {s ∈ Ioc 0 ((1 : ℝ≥0) : ℝ) |
    firstSeparation tentLocations tentRoot tentPeak ≤ ENNReal.ofReal s},
    brownianCutMass tentExcursion tentTimes tentPoints 0 s +
      brownianCutMass tentExcursion tentTimes tentPoints 1 s) = 1 / 2
  rw [hDom, hDom]
  constructor
  · rw [Icc_eq_empty (by norm_num), setIntegral_empty]
  · rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (1 : ℝ))]
    · norm_num [measureReal_def, Real.volume_Icc]
    · exact fun s hs => tentMass_sum s hs.1

example (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval) (points : RainSlab → FiniteSlab) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some (i + 1)
    let g := codedExcursion e
    let μ := (Coding.mass g).toFiniteMeasure
    let cuts := brownianCutLocations e v points
    brownianCutDistanceArray e v points (label 0) (label 1) =
      rootCutDistance μ cuts (Coding.projection g (v 0)) ∧
    brownianCutDistanceArray e v points (label 1) (label 2) =
      pairCutDistance μ cuts (Coding.projection g (v 0)) (Coding.projection g (v 1)) ∧
    brownianShiftedInputMatrix 2 e v 0 1 = Coding.codingDist g (v 0) (v 1) ∧
    brownianShiftedInputMatrix 2 e v 1 2 = Coding.codingDist g (v 1) (v 2) := by
  dsimp only
  exact ⟨rfl, rfl, brownianShiftedInputMatrix_apply _ _ _ _ _,
    brownianShiftedInputMatrix_apply _ _ _ _ _⟩

example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab)
      (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      IsBrownianCutRainSource P e v points ξ ∧
      HasLaw (fun ω => brownianTruncatedCutMatrix 1 0 (e ω) (v ω) (points ω))
        (Measure.dirac 0) (P : Measure Ω) := by
  obtain ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP⟩ := exists_brownianCutRainSource
  let : MeasurableSpace Ω := mΩ
  refine ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP, ?_⟩
  have he : (fun ω => brownianTruncatedCutMatrix 1 0 (e ω) (v ω) (points ω)) =
      (fun _ => 0) := by
    funext ω i j
    exact brownianTruncatedCutMatrix_zero 1 (e ω) (v ω) (points ω) i j
  rw [he]
  exact ⟨measurable_const.aemeasurable, by simp [Measure.map_const]⟩

open Filter Topology BGW.Combinatorics.CayleyPairDistance

private def brownianCutDistanceLawTriple (D : Matrix (Fin 3) (Fin 3) ℝ) : ℝ × ℝ × ℝ :=
  (D 0 1, D 0 2, D 1 2)

private theorem measurable_brownianCutDistanceLawTriple : Measurable brownianCutDistanceLawTriple :=
  (Matrix.measurable_apply (i := 0) (j := 1)).prodMk
    ((Matrix.measurable_apply (i := 0) (j := 2)).prodMk
      (Matrix.measurable_apply (i := 1) (j := 2)))

private def cutDistanceEntries01And12 (D : ℕ → ℕ → ℝ) : ℝ × ℝ := (D 0 1, D 1 2)

private theorem measurable_cutDistanceEntries01And12 : Measurable cutDistanceEntries01And12 :=
  ((measurable_pi_apply 1).comp (measurable_pi_apply 0)).prodMk
    ((measurable_pi_apply 2).comp (measurable_pi_apply 1))

example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ)) (v : Ω → ℕ → unitInterval)
      (points : Ω → RainSlab → FiniteSlab) (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)),
      let D := fun ω => brownianCutDistanceArray (e ω) (v ω) (points ω)
      let triple := fun ω => (D ω none (some 0), D ω none (some 1), D ω (some 0) (some 1))
      let μ := brownianMarkCoordinatesLaw.toMeasure
      IsBrownianCutRainSource P e v points ξ ∧
      HasLaw triple (μ.map (fun z => brownianCutDistanceLawTriple (brownianShiftedInputMatrix 2 z.1 z.2))) P ∧
      HasLaw triple (μ.map (fun z => brownianCutDistanceLawTriple (brownianRootedInputMatrix 2 z.1 z.2))) P ∧
      HasLaw (fun ω => (D ω none (some 1), D ω (some 1) (some 2)))
        (μ.map (fun z =>
          (Coding.codingDist (codedExcursion z.1) (z.2 0) (z.2 1),
           Coding.codingDist (codedExcursion z.1) (z.2 1) (z.2 2)))) P ∧
      (∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ =>
        1 - (scaledCayleyPairDistanceLaw (n + 2) (0 : Fin (n + 2)) (1 : Fin (n + 2))
          {y | x < y}).toReal) atTop
        (𝓝 (((P : Measure Ω).map (fun ω => D ω none (some 1))).real (Iic x)))) ∧
      ((P : Measure Ω).map (fun ω => D ω none (some 1))).real (Iic 0) = 0 := by
  obtain ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP⟩ := exists_brownianCutRainSource
  let : MeasurableSpace Ω := mΩ
  let : StandardBorelSpace Ω := hΩ
  refine ⟨Ω, mΩ, hΩ, P, e, v, points, ξ, hP, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (hasLaw_map measurable_brownianCutDistanceLawTriple.aemeasurable).comp
      (brownianCutDistanceMatrix_hasLaw_shifted hP 1)
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_brownianCutDistanceLawTriple (measurable_brownianShiftedInputMatrix 2)] at h
    exact h
  · have h := (hasLaw_map measurable_brownianCutDistanceLawTriple.aemeasurable).comp
      (brownianCutDistanceMatrix_hasLaw_rooted hP 1)
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_brownianCutDistanceLawTriple (measurable_brownianRootedInputMatrix 2)] at h
    exact h
  · have h := (hasLaw_map measurable_cutDistanceEntries01And12.aemeasurable).comp
      (brownianSampledCutDistance_hasLaw_BM13 hP)
    have hm : Measurable (fun (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j)) := by
      refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
      let k := max i j
      let a : Fin (k + 2) := ⟨i, by omega⟩
      let b : Fin (k + 2) := ⟨j, by omega⟩
      have hentry : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
          brownianShiftedInputMatrix (k + 1) z.1 z.2 a b) :=
        (measurable_brownianShiftedInputMatrix (k + 1)).eval_matrix
      simpa only [brownianShiftedInputMatrix_apply] using hentry
    rw [Measure.map_map measurable_cutDistanceEntries01And12 hm] at h
    exact h
  · intro x hx
    rw [(brownianCutHeight_rayleigh hP 1 x hx).2]
    exact tendsto_const_nhds.sub (tendsto_cayleyPairDistance_rayleigh x hx)
  · rw [(brownianCutHeight_rayleigh hP 1 0 le_rfl).2]
    norm_num

end

end BGWTest.BrownianCutDistanceLaw
