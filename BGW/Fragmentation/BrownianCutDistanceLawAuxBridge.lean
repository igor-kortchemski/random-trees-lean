/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Discrete bridge between the two common-clock cut observables
-/

@[expose] public section

namespace BGW.Fragmentation

open Set SimpleGraph BGW.Combinatorics
open scoped NNReal

noncomputable section

/-- In a tree, the unique path has length equal to the graph distance. -/
theorem BrownianCutDistanceLaw.path_length_eq_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath) : p.length = G.dist a b := by
  obtain ⟨w, hw, hlen⟩ := hG.connected.exists_path_of_dist a b
  have he := (hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b) ⟨w, hw⟩
  have he' : p = w := congrArg Subtype.val he
  exact he' ▸ hlen

private theorem mem_support_iff_dist {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath) :
    z ∈ p.support ↔ G.dist a z + G.dist z b = G.dist a b := by
  constructor
  · intro hz
    obtain ⟨q, r, hq, hr, hpqr⟩ := hp.mem_support_iff_exists_append.mp hz
    rw [← BrownianCutDistanceLaw.path_length_eq_dist hG q hq, ← BrownianCutDistanceLaw.path_length_eq_dist hG r hr,
      ← Walk.length_append, ← hpqr, BrownianCutDistanceLaw.path_length_eq_dist hG p hp]
  · intro hz
    obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist a z
    obtain ⟨r, hr⟩ := hG.connected.exists_walk_length_eq_dist z b
    have hlen : (q.append r).length = G.dist a b := by rwa [Walk.length_append, hq, hr]
    exact p.mem_support_iff_exists_append.mpr ⟨q, r, congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path a b).elim (⟨p, hp⟩ : G.Path a b)
        ⟨q.append r, (q.append r).isPath_of_length_eq_dist hlen⟩)⟩

/-- An edge of a tree lies on a path exactly when both endpoints do. -/
theorem BrownianCutDistanceLaw.mem_pathEdges_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    {a b u v : α} (p : G.Walk a b) (hp : p.IsPath) :
    s(u, v) ∈ p.edges ↔ G.Adj u v ∧
      (G.dist a u + G.dist u b = G.dist a b) ∧ (G.dist a v + G.dist v b = G.dist a b) := by
  classical
  constructor
  · intro h
    exact ⟨p.adj_of_mem_edges h,
      (mem_support_iff_dist hG p hp).mp (p.fst_mem_support_of_mem_edges h),
      (mem_support_iff_dist hG p hp).mp (p.snd_mem_support_of_mem_edges h)⟩
  · rintro ⟨hadj, hu, hv⟩
    by_contra he
    have reach (x : α) (hx : x ∈ p.support) : (G.deleteEdges {s(u, v)}).Reachable a x := by
      refine ((p.takeUntil x hx).transfer _ (fun e h => ?_)).reachable
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨(p.takeUntil x hx).edges_subset_edgeSet h, ?_⟩
      intro he'
      exact he ((Set.mem_singleton_iff.mp he') ▸ p.edges_takeUntil_subset_edges hx h)
    have hbridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic hadj
    exact hbridge ((reach u ((mem_support_iff_dist hG p hp).mpr hu)).symm.trans
      (reach v ((mem_support_iff_dist hG p hp).mpr hv)))

/-- A tree path connects its endpoints in a subgraph if it stays in it. -/
theorem BrownianCutDistanceLaw.reachable_iff_edges {V : Type*} {G H : SimpleGraph V} (hG : G.IsAcyclic)
    (hHG : H ≤ G) {u v : V} (p : G.Path u v) :
    H.Reachable u v ↔ ∀ e ∈ p.val.edges, e ∈ H.edgeSet := by
  constructor
  · intro h
    refine h.elim_path fun q => ?_
    have he := (hG.subsingleton_path u v).elim p (q.map (.ofLE hHG) Function.injective_id)
    have hwalk : p.val = q.val.mapLe hHG := congrArg Subtype.val he
    rw [hwalk, Walk.edges_mapLe_eq_edges]
    exact q.val.edges_subset_edgeSet
  · intro h
    exact (p.val.transfer H h).reachable

private theorem separatedBy_iff_pathClock {n k : ℕ} (run : CommonClockRun n k)
    {a b : Fin n} (p : run.input.1.Path a b) (t : ℝ) :
    SeparatedBy run a b t ↔ ∃ e ∈ p.val.edges, run.edgeClock e ≤ t := by
  constructor
  · rintro ⟨u, v, hu, hv, hw, htime⟩
    exact ⟨_, (BrownianCutDistanceLaw.mem_pathEdges_iff run.input.2 p.val p.property).mpr ⟨hu, hv, hw⟩, htime⟩
  · rintro ⟨e, he, ht⟩
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hu, hv, hw⟩ := (BrownianCutDistanceLaw.mem_pathEdges_iff run.input.2 p.val p.property).mp he
      exact ⟨u, v, hu, hv, hw, ht⟩

private theorem separatedBefore_iff_not_reachable {n k : ℕ} (run : CommonClockRun n k)
    (a b : Fin n) (t : ℝ) (ht : 0 < t) :
    (∃ s < t, SeparatedBy run a b s) ↔
      ¬ (cayleyCutGraph run.input (fun e => run.edgeClock e.val) t.toNNReal).Reachable a b := by
  obtain ⟨p, hp⟩ := (run.input.2.connected.preconnected a b).exists_isPath
  have hle : cayleyCutGraph run.input (fun e => run.edgeClock e.val) t.toNNReal ≤ run.input.1 :=
    run.input.1.deleteEdges_le _
  rw [BrownianCutDistanceLaw.reachable_iff_edges run.input.2.isAcyclic hle ⟨p, hp⟩]
  simp only [not_forall, separatedBy_iff_pathClock run ⟨p, hp⟩]
  constructor
  · rintro ⟨s, hs, e, he, hec⟩
    refine ⟨e, he, ?_⟩
    let f : run.input.1.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
    rw [cayleyCutGraph_edgeSet_iff _ _ _ f, not_le, Real.toNNReal_lt_toNNReal_iff ht]
    exact hec.trans_lt hs
  · rintro ⟨e, he, h⟩
    let f : run.input.1.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
    rw [cayleyCutGraph_edgeSet_iff _ _ _ f, not_le, Real.toNNReal_lt_toNNReal_iff ht] at h
    exact ⟨run.edgeClock e, h, e, he, le_rfl⟩

private theorem separatedBefore_iff_sep_lt {n k : ℕ} (run : CommonClockRun n k)
    (a b : Fin n) (hab : a ≠ b) (t : ℝ) (ht : 0 < t) :
    (∃ s < t, SeparatedBy run a b s) ↔
      (cayleySeparationTime run.input (fun e => run.edgeClock e.val) a b : ℝ) < t := by
  rw [separatedBefore_iff_not_reachable run a b t ht,
    reachable_iff_le_cayleySeparationTime _ _ hab, not_le, ← NNReal.coe_lt_coe,
    Real.coe_toNNReal _ ht.le]

/-- Separation by a nonnegative horizon is the comparison with the infimum of left-limit
disconnection times. The inequality includes the first firing clock on a nonempty path. -/
theorem separatedBy_iff_cayleySeparationTime_le {n k : ℕ} (run : CommonClockRun n k)
    (a b : Fin n) (hab : a ≠ b) (t : ℝ) (ht : 0 ≤ t) :
    SeparatedBy run a b t ↔
      cayleySeparationTime run.input (fun e => run.edgeClock e.val) a b ≤ t.toNNReal := by
  classical
  obtain ⟨p, hp⟩ := (run.input.2.connected.preconnected a b).exists_isPath
  let S := (cayleySeparationTime run.input (fun e => run.edgeClock e.val) a b : ℝ)
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht]
  change SeparatedBy run a b t ↔ S ≤ t
  constructor
  · intro h
    by_contra! hlt
    have H := (separatedBefore_iff_sep_lt run a b hab S
      (lt_of_le_of_lt ht hlt)).mp ⟨t, hlt, h⟩
    exact (lt_irrefl S) H
  · intro h
    by_contra hsep
    have he (e : Sym2 (Fin n)) (he : e ∈ p.edges) : t < run.edgeClock e :=
      lt_of_not_ge fun hc => hsep ((separatedBy_iff_pathClock run ⟨p, hp⟩ t).mpr ⟨e, he, hc⟩)
    let L := p.edges.toFinset.image run.edgeClock
    have hL : L.Nonempty := by
      cases p with
      | nil => exact (hab rfl).elim
      | @cons _ u _ h q =>
        exact ⟨run.edgeClock s(a, u), Finset.mem_image_of_mem _
          (List.mem_toFinset.mpr List.mem_cons_self)⟩
    have hmin : t < L.min' hL := by
      obtain ⟨e, hem, hval⟩ := Finset.mem_image.mp (Finset.min'_mem L hL)
      rw [← hval]
      exact he e (List.mem_toFinset.mp hem)
    obtain ⟨s, hs, hs'⟩ := exists_between hmin
    obtain ⟨r, hr, hsep'⟩ :=
      (separatedBefore_iff_sep_lt run a b hab s (ht.trans_lt hs)).mpr (h.trans_lt hs)
    obtain ⟨e, hem, hc⟩ := (separatedBy_iff_pathClock run ⟨p, hp⟩ r).mp hsep'
    exact (not_lt_of_ge (Finset.min'_le L _ (Finset.mem_image_of_mem _
      (List.mem_toFinset.mpr hem)))) (hc.trans_lt (hr.trans hs'))

private def orderedEdges {n : ℕ} (tree : LabelledTree n) :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ tree.1.Adj p.1 p.2}

private def orderedEdgeEquiv {n : ℕ} (tree : LabelledTree n) :
    orderedEdges tree ≃ tree.1.edgeSet := by
  classical
  refine Equiv.ofBijective (fun p => ⟨s(p.val.1, p.val.2), p.property.2⟩) ⟨?_, ?_⟩
  · intro p q h
    apply Subtype.ext
    have he := Sym2.mk_eq_mk_iff.mp (congrArg Subtype.val h)
    rcases he with he | he
    · exact he
    · have hp := p.property.1
      have hq := q.property.1
      rw [he] at hp
      exact (lt_asymm hp hq).elim
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      have huv : tree.1.Adj u v := he
      rcases lt_or_gt_of_ne huv.ne with h | h
      · exact ⟨⟨(u, v), h, huv⟩, rfl⟩
      · exact ⟨⟨(v, u), h, huv.symm⟩, Subtype.ext Sym2.eq_swap⟩

private theorem both_unseparatedBefore_iff_effective {n k : ℕ} (run : CommonClockRun n k)
    (i : Fin k) (p : orderedEdges run.input)
    (hclock : 0 < run.edgeClock s(p.val.1, p.val.2)) :
    (∀ before < run.edgeClock s(p.val.1, p.val.2),
      ¬SeparatedBy run (run.targets i) p.val.1 before ∧
        ¬SeparatedBy run (run.targets i) p.val.2 before) ↔
      ∃ v ∈ ((orderedEdgeEquiv run.input p).val : Sym2 (Fin n)),
        (cayleyCutGraph run.input (fun e => run.edgeClock e.val)
          (run.edgeClock s(p.val.1, p.val.2)).toNNReal).Reachable (run.targets i) v := by
  let e := orderedEdgeEquiv run.input p
  let τ (f : run.input.1.edgeSet) := run.edgeClock f.val
  let t := (τ e).toNNReal
  let G := cayleyCutGraph run.input τ t
  have hedge : G.Adj p.val.1 p.val.2 :=
    (cayleyCutGraph_edgeSet_iff run.input τ t e).mpr le_rfl
  change _ ↔ ∃ v ∈ e.val, G.Reachable (run.targets i) v
  rw [cayleyEffectiveCutCount_edge_iff run.input τ (run.targets i) e _ _ rfl]
  have h (u : Fin n) :
      (∀ s < τ e, ¬SeparatedBy run (run.targets i) u s) ↔ G.Reachable (run.targets i) u := by
    simpa only [not_exists, not_and, not_not] using
      not_congr (separatedBefore_iff_not_reachable run (run.targets i) u (τ e) hclock)
  constructor
  · intro hh
    exact Or.inl ((h _).mp fun s hs => (hh s hs).1)
  · intro hh
    have h₁ := hh.elim id fun hu => hu.trans hedge.reachable.symm
    have h₂ := hh.elim (fun hu => hu.trans hedge.reachable) id
    exact fun s hs => ⟨(h _).mpr h₁ s hs, (h _).mpr h₂ s hs⟩

/-- The ordered-endpoint actual-cut count agrees with the effective edge count.
Positivity ensures real clocks agree with their nonnegative coercions. -/
theorem actualCutCount_eq_cayleyEffectiveCutCount {n k : ℕ} (run : CommonClockRun n k)
    (i : Fin k) (t : ℝ) (ht : 0 ≤ t)
    (hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val) :
    actualCutCount run i t =
      cayleyEffectiveCutCount run.input (fun e => run.edgeClock e.val)
        (run.targets i) t.toNNReal := by
  classical
  let τ (e : run.input.1.edgeSet) := run.edgeClock e.val
  let P (p : orderedEdges run.input) :=
    let time := run.edgeClock s(p.val.1, p.val.2)
    time ≤ t ∧ ∀ before < time, ¬SeparatedBy run (run.targets i) p.val.1 before ∧
      ¬SeparatedBy run (run.targets i) p.val.2 before
  let Q (e : run.input.1.edgeSet) :=
    (τ e).toNNReal ≤ t.toNNReal ∧ ∃ v ∈ e.val,
      (cayleyCutGraph run.input τ (τ e).toNNReal).Reachable (run.targets i) v
  let e := orderedEdgeEquiv run.input
  have hPQ (p : orderedEdges run.input) : P p ↔ Q (e p) := by
    dsimp only [P, Q]
    refine and_congr ?_ (both_unseparatedBefore_iff_effective run i p (hclock (e p)))
    change τ (e p) ≤ t ↔ (τ (e p)).toNNReal ≤ t.toNNReal
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hclock _).le, Real.coe_toNNReal _ ht]
  have hcard : actualCutCount run i t = Nat.card {p : orderedEdges run.input // P p} :=
    Nat.card_congr
      { toFun := fun p => ⟨⟨p.val, p.property.1, p.property.2.1⟩, p.property.2.2⟩
        invFun := fun p => ⟨p.val.val, p.val.property.1, p.val.property.2, p.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard, Nat.card_congr (e.subtypeEquiv hPQ)]
  unfold cayleyEffectiveCutCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem natCard_cutDifference {α : Type*} [Fintype α] (c : α → ℝ)
    (Q : α → Prop) (T S : ℝ) :
    Nat.card {x // c x ≤ T ∧ S < c x ∧ Q x} =
      Nat.card {x // c x ≤ T ∧ Q x} - Nat.card {x // c x ≤ min T S ∧ Q x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_sdiff_of_subset]
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      le_min_iff]
    rw [← not_le (a := c x) (b := S)]
    tauto
  · intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_min_iff]
    tauto

private theorem postSeparationCutCount_eq_sub {n k : ℕ} (run : CommonClockRun n k)
    (i j : Fin k) (hij : run.targets i ≠ run.targets j) (T : ℝ≥0)
    (hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val) :
    let S := cayleySeparationTime run.input (fun e => run.edgeClock e.val)
      (run.targets i) (run.targets j)
    Nat.card {e : Fin n × Fin n //
      let time := run.edgeClock s(e.1,e.2)
      e.1 < e.2 ∧ run.input.1.Adj e.1 e.2 ∧ time ≤ (T : ℝ) ∧
        (∃ before < time, SeparatedBy run (run.targets i) (run.targets j) before) ∧
        ∀ before < time, ¬SeparatedBy run (run.targets i) e.1 before ∧
          ¬SeparatedBy run (run.targets i) e.2 before} =
    actualCutCount run i T - actualCutCount run i (min T S : ℝ≥0) := by
  let c (uv : Fin n × Fin n) := run.edgeClock s(uv.1,uv.2)
  let Q (uv : Fin n × Fin n) := uv.1 < uv.2 ∧ run.input.1.Adj uv.1 uv.2 ∧
    ∀ before < c uv, ¬SeparatedBy run (run.targets i) uv.1 before ∧
      ¬SeparatedBy run (run.targets i) uv.2 before
  let S := cayleySeparationTime run.input (fun e => run.edgeClock e.val)
    (run.targets i) (run.targets j)
  have he (t : ℝ) : actualCutCount run i t = Nat.card {x // c x ≤ t ∧ Q x} := by
    unfold actualCutCount
    apply Nat.card_congr (Equiv.subtypeEquivRight _)
    intro uv
    dsimp only [c, Q]
    tauto
  dsimp only
  rw [he, he, NNReal.coe_min, ← natCard_cutDifference c Q]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro uv
  dsimp only [c, Q]
  by_cases h : run.input.1.Adj uv.1 uv.2
  · have hs := separatedBefore_iff_sep_lt run _ _ hij (c uv) (hclock ⟨_, h⟩)
    dsimp only [c] at hs
    rw [hs]
    tauto
  · tauto

private theorem actualCutCount_mono {n k : ℕ} (run : CommonClockRun n k) (i : Fin k) :
    Monotone (actualCutCount run i) := by
  intro t T ht
  unfold actualCutCount
  apply Nat.card_le_card_of_injective
    (fun p => ⟨p.val, p.property.1, p.property.2.1, p.property.2.2.1.trans ht,
      p.property.2.2.2⟩)
  intro x y he
  apply Subtype.ext
  exact congrArg (fun z => z.val) he

/-- The finite comparison uses the same actual horizon matrix, including the convention
at separation and with repeated marks. -/
theorem horizonDistanceMatrix_eq_cayleyActualCutMatrix {n k : ℕ}
    (run : CommonClockRun n (k + 1)) (T : ℝ≥0)
    (hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val) :
    horizonDistanceMatrix run T =
      cayleyActualCutMatrix run.input (fun e => run.edgeClock e.val) run.targets T := by
  have HC (i : Fin (k + 1)) (t : ℝ≥0) :
      actualCutCount run i t =
        cayleyEffectiveCutCount run.input (fun e => run.edgeClock e.val) (run.targets i) t := by
    simpa only [Real.toNNReal_coe] using
      actualCutCount_eq_cayleyEffectiveCutCount run i t t.2 hclock
  funext i j
  refine Fin.cases ?_ (fun a => ?_) i
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [horizonDistanceMatrix, cayleyActualCutMatrix]
    · simp [horizonDistanceMatrix, cayleyActualCutMatrix, HC, Ne.symm (Fin.succ_ne_zero b)]
  · refine Fin.cases ?_ (fun b => ?_) j
    · simp [horizonDistanceMatrix, cayleyActualCutMatrix, HC]
    · by_cases hab : run.targets a = run.targets b
      · simp [horizonDistanceMatrix, cayleyActualCutMatrix, hab]
      · have hne : a ≠ b := fun h => hab (congrArg run.targets h)
        have hne' : a.succ ≠ b.succ := fun he => hne (Fin.succ_inj.mp he)
        simp only [horizonDistanceMatrix, cayleyActualCutMatrix, Fin.cases_succ, hne', hab,
          ite_false]
        rw [postSeparationCutCount_eq_sub run a b hab T hclock,
          postSeparationCutCount_eq_sub run b a (Ne.symm hab) T hclock]
        let S := cayleySeparationTime run.input (fun e => run.edgeClock e.val)
          (run.targets a) (run.targets b)
        have hs : cayleySeparationTime run.input (fun e => run.edgeClock e.val)
            (run.targets b) (run.targets a) = S := by
          unfold S cayleySeparationTime
          simp only [SimpleGraph.reachable_comm (u := run.targets b) (v := run.targets a)]
        rw [hs, Nat.cast_add]
        have hsub (u : Fin (k + 1)) :
            actualCutCount run u (min T S : ℝ≥0) ≤ actualCutCount run u T :=
          actualCutCount_mono run u (NNReal.coe_le_coe.mpr (min_le_left _ _))
        rw [Nat.cast_sub (hsub a), Nat.cast_sub (hsub b), HC, HC, HC, HC]
        ring

end

end BGW.Fragmentation
