/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.CayleyCutCompensator
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Deterministic fixtures for the left-limit convention and the cut compensator. -/

open Set MeasureTheory ProbabilityTheory SimpleGraph
open scoped NNReal
open BGW.Combinatorics BGW.Fragmentation

namespace BGWTest.CayleyCutCompensator

private theorem sInf_Ioi_nnreal (a : ℝ≥0) : sInf (Ioi a) = a := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_between h
    exact (not_le_of_gt hb') (csInf_le (OrderBot.bddBelow _) hb)
  · exact le_csInf nonempty_Ioi (fun _ hb => le_of_lt hb)

private def oneEdge : LabelledTree 2 :=
  ⟨edge 0 1, isTree_iff_connected_and_card.mpr
    ⟨(show (⊤ : SimpleGraph (Fin 2)).Connected from connected_top).mono (by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp_all [edge_adj]),
      by rw [edgeSet_edge_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp⟩⟩

private def edge01 : oneEdge.1.edgeSet :=
  ⟨s((0 : Fin 2), 1), by
    change s((0 : Fin 2), 1) ∈ (edge (0 : Fin 2) 1).edgeSet
    simp [edgeSet_edge_of_ne (by decide : (0 : Fin 2) ≠ 1)]⟩

open scoped Classical in
private theorem oneEdge_univ : (Finset.univ : Finset oneEdge.1.edgeSet) = {edge01} := by
  classical
  ext e
  simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
  apply Subtype.ext
  have he := e.property
  change e.val ∈ (edge (0 : Fin 2) 1).edgeSet at he
  simpa [edge01, edgeSet_edge_of_ne (by decide : (0 : Fin 2) ≠ 1)] using he

private def clock2 (a : ℝ≥0) : oneEdge.1.edgeSet → ℝ := fun _ => a

private theorem cutGraph2 (a t : ℝ≥0) :
    cayleyCutGraph oneEdge (clock2 a) t = if a < t then ⊥ else ⊤ := by
  classical
  ext u v
  by_cases hat : a < t
  · rw [ite_eq_left hat]
    simp only [cayleyCutGraph, deleteEdges_adj, bot_adj, iff_false, not_and, not_not]
    intro h
    exact ⟨⟨s(u,v), h⟩, by simpa [clock2] using hat, rfl⟩
  · rw [ite_eq_right hat]
    simp only [cayleyCutGraph, deleteEdges_adj, mem_image, mem_ofPred_eq, clock2,
      Real.toNNReal_coe, hat, false_and, exists_false, not_false_eq_true, and_true]
    change (edge (0 : Fin 2) 1).Adj u v ↔ (⊤ : SimpleGraph (Fin 2)).Adj u v
    fin_cases u <;> fin_cases v <;> simp [edge_adj]

private theorem component2 (a t : ℝ≥0) :
    (cayleyComponent oneEdge (clock2 a) t 0).card = if t ≤ a then 2 else 1 := by
  classical
  unfold cayleyComponent
  rw [cutGraph2]
  by_cases h : t ≤ a
  · simp [h, not_lt_of_ge h]
  · simp only [lt_of_not_ge h, ite_true, reachable_bot, h, ite_false]
    have he : (Finset.univ.filter fun j : Fin 2 => 0 = j) = {0} := by
      ext j
      simp [eq_comm]
    rw [he, Finset.card_singleton]

private theorem count2 (a t : ℝ≥0) :
    cayleyEffectiveCutCount oneEdge (clock2 a) 0 t = if a ≤ t then 1 else 0 := by
  classical
  unfold cayleyEffectiveCutCount
  rw [oneEdge_univ]
  simp only [clock2, Real.toNNReal_coe]
  have he := cayleyEffectiveCutCount_edge_iff oneEdge (clock2 a) 0 edge01 0 1 rfl
  simp only [clock2, Real.toNNReal_coe] at he
  have hreach : ∃ v ∈ edge01.val,
      (cayleyCutGraph oneEdge (clock2 a) a).Reachable 0 v :=
    he.mpr (Or.inl SimpleGraph.Reachable.rfl)
  rw [Finset.filter_singleton]
  by_cases h : a ≤ t <;> simp [h, hreach]

private theorem sep2 (a : ℝ≥0) :
    cayleySeparationTime oneEdge (clock2 a) 0 1 = a := by
  unfold cayleySeparationTime
  rw [show {t | ¬ (cayleyCutGraph oneEdge (clock2 a) t).Reachable 0 1} = Ioi a from by
    ext t
    rw [mem_ofPred_eq, cutGraph2, mem_Ioi]
    by_cases h : a < t <;> simp [h]]
  exact sInf_Ioi_nnreal a

private theorem integral_time_indicator (a t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ) (t : ℝ), if s.toNNReal ≤ a then (1 : ℝ) else 0) =
      min (t : ℝ) (a : ℝ) := by
  have h : (fun s : ℝ => if s.toNNReal ≤ a then (1 : ℝ) else 0) =
      (Iic (a : ℝ)).indicator (fun _ => 1) := by
    funext s
    simp [Real.toNNReal_le_iff_le_coe, indicator_apply]
  rw [h, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc_of_le (le_min t.coe_nonneg a.coe_nonneg)]
  simp

private theorem comp2 (a t : ℝ≥0) :
    cayleyCutCompensator oneEdge (clock2 a) 0 t = (min (t : ℝ) (a : ℝ)) / 2 := by
  have he (u : ℝ) :
      (((cayleyComponent oneEdge (clock2 a) u.toNNReal 0).card : ℝ) - 1) / 2 =
        (if u.toNNReal ≤ a then (1 : ℝ) else 0) / 2 := by
    rw [component2]
    split_ifs <;> norm_num
  change (∫ u in Ioc (0 : ℝ) (t : ℝ),
    (((cayleyComponent oneEdge (clock2 a) u.toNNReal 0).card : ℝ) - 1) / 2) = _
  simp_rw [he]
  rw [integral_div, integral_time_indicator]

example (a : ℝ≥0) : (cayleyComponent oneEdge (clock2 a) a 0).card = 2 := by
  simp [component2]

example (a : ℝ≥0) :
    cayleyStoppedCenteredCutCount oneEdge 0 1 a (clock2 a) =
      1 / Real.sqrt 2 - (a : ℝ) / 2 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, sep2, min_self, cayleyCenteredCutCount, count2,
    comp2, min_self]
  simp

-- At a deterministic zero clock, both stopped processes evaluate to `M₀ = 1 / √2`.
example :
    cayleyStoppedCenteredCutCount oneEdge 0 1 0 (clock2 0) = 1 / Real.sqrt 2 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, sep2, min_self, cayleyCenteredCutCount, count2,
    comp2, min_self]
  simp

-- At a deterministic zero clock the diagonal also samples the nonzero initial value.
example :
    cayleyStoppedCenteredCutCount oneEdge 0 0 0 (clock2 0) = 1 / Real.sqrt 2 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, cayleySeparationTime_eq_zero, min_zero,
    cayleyCenteredCutCount, count2, comp2, min_self]
  simp

example : cayleyStoppedCenteredCutCount oneEdge 0 0 0 (clock2 0) ≠ 0 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, cayleySeparationTime_eq_zero, min_zero,
    cayleyCenteredCutCount, count2, comp2, min_self]
  simp only [le_rfl, ite_true, Nat.cast_one, NNReal.coe_zero, zero_div, sub_zero]
  exact ne_of_gt (by positivity)

example (a : ℝ≥0) (ha : 0 < a) :
    cayleyCenteredCutCount oneEdge 0 0 (clock2 a) = 0 := by
  rw [cayleyCenteredCutCount, count2, comp2]
  simp [not_le_of_gt ha]

-- The stopped diagonal vanishes for positive clocks, hence almost surely under the clock law.
example (a : ℝ≥0) (ha : 0 < a) (t : ℝ≥0) :
    cayleyStoppedCenteredCutCount oneEdge 0 0 t (clock2 a) = 0 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, cayleySeparationTime_eq_zero, min_zero,
    cayleyCenteredCutCount, count2, comp2]
  simp [not_le_of_gt ha]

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

private theorem sep3 (a b : ℝ≥0) : cayleySeparationTime twoEdges (clock3 a b) 0 2 = min a b := by
  unfold cayleySeparationTime
  rw [show {t | ¬ (cayleyCutGraph twoEdges (clock3 a b) t).Reachable 0 2} = Ioi (min a b) from
    Set.ext fun t => by
      change ¬ (cayleyCutGraph twoEdges (clock3 a b) t).Reachable 0 2 ↔ min a b < t
      rw [reach3_right, not_le]]
  exact sInf_Ioi_nnreal _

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

private theorem component3 (a b t : ℝ≥0) :
    (cayleyComponent twoEdges (clock3 a b) t 0).card =
      1 + (if t ≤ a then 1 else 0) + (if t ≤ min a b then 1 else 0) := by
  classical
  unfold cayleyComponent
  rw [Finset.card_filter, Fin.sum_univ_three]
  simp [reach3_left, reach3_right]

private theorem comp3 (a b t : ℝ≥0) :
    cayleyCutCompensator twoEdges (clock3 a b) 0 t =
      (min (t : ℝ) (a : ℝ) + min (t : ℝ) (min (a : ℝ) (b : ℝ))) / 3 := by
  have hf (c : ℝ≥0) : IntegrableOn (fun s : ℝ => if s.toNNReal ≤ c then (1 : ℝ) else 0)
      (Ioc (0 : ℝ) (t : ℝ)) := by
    simp only [Real.toNNReal_le_iff_le_coe]
    let _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) := ⟨by
      simp [Measure.restrict_apply, Real.volume_Ioc]⟩
    exact (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have he (s : ℝ) :
      (((cayleyComponent twoEdges (clock3 a b) s.toNNReal 0).card : ℝ) - 1) / 3 =
        ((if s.toNNReal ≤ a then (1 : ℝ) else 0) +
          (if s.toNNReal ≤ min a b then (1 : ℝ) else 0)) / 3 := by
    rw [component3]
    split_ifs <;> norm_num
  change (∫ u in Ioc (0 : ℝ) (t : ℝ),
    (((cayleyComponent twoEdges (clock3 a b) u.toNNReal 0).card : ℝ) - 1) / 3) = _
  simp_rw [he]
  rw [integral_div, integral_add (hf _) (hf _), integral_time_indicator,
    integral_time_indicator]
  rfl

example (a b t : ℝ≥0) (h : a < b) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 t = if a ≤ t then 1 else 0 := by
  simp [count3, not_le_of_gt h]

example (a b t : ℝ≥0) (h : b < a) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 t =
      (if b ≤ t then 1 else 0) + (if a ≤ t then 1 else 0) := by
  simp [count3, h.le, add_comm]

example (a b t : ℝ≥0) (h : a < b) :
    cayleyCutCompensator twoEdges (clock3 a b) 0 t = 2 * min (t : ℝ) (a : ℝ) / 3 := by
  rw [comp3, min_eq_left (show (a : ℝ) ≤ b from h.le)]
  ring

example (a b t : ℝ≥0) (h : b < a) :
    cayleyCutCompensator twoEdges (clock3 a b) 0 t =
      2 * min (t : ℝ) (b : ℝ) / 3 + (min (t : ℝ) (a : ℝ) - min (t : ℝ) (b : ℝ)) / 3 := by
  rw [comp3, min_eq_right (show (b : ℝ) ≤ a from h.le)]
  ring

private theorem stopped3 (a b t : ℝ≥0) (hab : a ≠ b) :
    cayleyStoppedCenteredCutCount twoEdges 0 2 t (clock3 a b) =
      (if min a b ≤ t then 1 else 0) / Real.sqrt 3 -
        2 * min (t : ℝ) (min (a : ℝ) (b : ℝ)) / 3 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, sep3, cayleyCenteredCutCount, count3, comp3]
  have hmin (x : ℝ≥0) : x ≤ min t x ↔ x ≤ t := by simp
  rcases lt_or_gt_of_ne hab with h | h
  · have hnot : ¬b ≤ a := not_le_of_gt h
    simp [min_eq_left h.le, hnot, hmin, Nat.cast_ite, NNReal.coe_min]
    rw [min_eq_left (show (a : ℝ) ≤ b from h.le), min_eq_left (min_le_right _ _)]
    ring
  · have hnot : ¬a ≤ min t b := fun hle => (not_le_of_gt h) (hle.trans (min_le_right _ _))
    simp [h.le, hnot, hmin, Nat.cast_ite, NNReal.coe_min]
    ring

example (a b : ℝ≥0) (hab : a ≠ b) :
    cayleyStoppedCenteredCutCount twoEdges 0 2 (min a b) (clock3 a b) =
      1 / Real.sqrt 3 - 2 * min (a : ℝ) (b : ℝ) / 3 := by
  rw [stopped3 a b (min a b) hab, NNReal.coe_min, min_self]
  simp

example (a t : ℝ≥0) (h : t < a) :
    (cayleyComponent oneEdge (clock2 a) t 0).card = 2 := by
  simp [component2, h.le]

example (a t : ℝ≥0) (h : a < t) :
    (cayleyComponent oneEdge (clock2 a) t 0).card = 1 := by
  simp [component2, not_le_of_gt h]

example (a b t : ℝ≥0) (ha : t < a) (hb : t < b) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 t = 0 := by
  simp [count3, not_le_of_gt ha, not_le_of_gt hb]

example (a b : ℝ≥0) (h : a < b) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 a = 1 ∧
      cayleyEffectiveCutCount twoEdges (clock3 a b) 0 b = 1 := by
  simp [count3, h.le, not_le_of_gt h]

example (a b : ℝ≥0) (h : b < a) :
    cayleyEffectiveCutCount twoEdges (clock3 a b) 0 b = 1 ∧
      cayleyEffectiveCutCount twoEdges (clock3 a b) 0 a = 2 := by
  simp [count3, h.le, not_le_of_gt h]

private def singleton : LabelledTree 1 :=
  ⟨⊥, ⟨⟨fun _ _ => reachable_bot.mpr (Subsingleton.elim _ _)⟩, isAcyclic_bot⟩⟩

private theorem centered_singleton (τ : singleton.1.edgeSet → ℝ) (t : ℝ≥0) :
    cayleyCenteredCutCount singleton 0 t τ = 0 := by
  classical
  have hc (s : ℝ≥0) : (cayleyComponent singleton τ s 0).card = 1 := by
    unfold cayleyComponent
    have hu : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [hu, Finset.filter_singleton]
    simp
  let _ : IsEmpty singleton.1.edgeSet := ⟨fun e => by simpa [singleton] using e.2⟩
  simp [cayleyCenteredCutCount, cayleyEffectiveCutCount, cayleyCutCompensator, hc]

example (τ : singleton.1.edgeSet → ℝ) (t : ℝ≥0) :
    cayleyStoppedCenteredCutCount singleton 0 0 t τ = 0 := by
  rw [cayleyStoppedCenteredCutCount_eq_min, cayleySeparationTime_eq_zero, min_zero]
  exact centered_singleton τ 0

end BGWTest.CayleyCutCompensator
