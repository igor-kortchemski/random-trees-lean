/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.Conditioning.Basics
public import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
public import BGW.StableTrees.OffspringMean
import BGW.LocallyFinite.Branching
import BGW.StableTrees.LeafConditioning.ForestLaw.Transport
import BGW.StableTrees.LeafConditioning.GeneralAInf.BlockStable
import BGW.StableTrees.LeafConditioning.LocalEstimates.NormRatios
import BGW.StableTrees.LeafConditioning.SpineLocalLimitAux

/-!
# Truncation and forest ratios for leaf conditioning

An exact leaf count on a depth-`k` truncation fibre splits into the leaves at depths less than
`k` and the leaf count in the forest rooted at the frontier. The forest mass is `psi`, including
its value when the frontier is empty.

For critical nondegenerate offspring laws, eventual positivity of the leaf masses forces
arithmetic factor one. With finite variance, the shifted ratio of the leaf mass of a fixed
forest to the leaf mass of one tree tends to the number of trees in the forest.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees.Attraction
open scoped ENNReal Topology

namespace BGW.StableTrees.LeafConditioning

@[expose] public section

private theorem mem_leafCountEvent_iff (u : PlaneTree) (n : ℕ) :
    u.toLocallyFinite ∈ leafCountEvent n ↔ u.degreeCount 0 = n := by
  constructor
  · rintro ⟨t, ht, hn⟩
    rwa [PlaneTree.toLocallyFinite_injective ht] at hn
  · exact fun h => ⟨u, rfl, h⟩

private theorem plane_generationSize_node_list (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).generationSize (n + 1) =
      (ts.map fun t => t.generationSize n).sum :=
  PlaneTree.generationSize_node_succ ts n

private theorem plane_generationSize_node_sum (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).generationSize (n + 1) =
      ∑ i : Fin ts.length, (ts.get i).generationSize n := by
  rw [plane_generationSize_node_list, ← List.sum_ofFn]
  congr 1
  rw [show (fun i : Fin ts.length => (ts.get i).generationSize n) =
    (fun t : PlaneTree => t.generationSize n) ∘ ts.get from rfl, ← List.map_ofFn,
    List.ofFn_get]

private theorem plane_degreeCount_zero_node_list (ts : List PlaneTree) :
    (PlaneTree.node ts).degreeCount 0 = (if ts.length = 0 then 1 else 0) +
      (ts.map fun t => t.degreeCount 0).sum := by
  have hc (us : List PlaneTree) : List.count 0 (List.map PlaneTree.degrees us).flatten =
      (us.map fun t => List.count 0 t.degrees).sum := by
    induction us with
    | nil => simp
    | cons u us ih => simp [List.count_append, ih]
  simp only [PlaneTree.degreeCount, PlaneTree.degrees_node, List.count_cons, hc]
  by_cases hlen : ts.length = 0
  · have hts : ts = [] := List.length_eq_zero_iff.mp hlen
    subst ts
    simp
  · simp [hlen]

private theorem plane_degreeCount_zero_pos (t : PlaneTree) : 0 < t.degreeCount 0 := by
  induction t with
  | node ts ih =>
    cases ts with
    | nil => simp [plane_degreeCount_zero_node_list]
    | cons s ss =>
      rw [plane_degreeCount_zero_node_list]
      simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.map_cons,
        List.sum_cons]
      have hs := ih s (by simp)
      omega

private theorem plane_generationSize_le_degreeCount_zero (t : PlaneTree) (n : ℕ) :
    t.generationSize n ≤ t.degreeCount 0 := by
  induction t generalizing n with
  | node ts ih =>
    cases n with
    | zero =>
      rw [PlaneTree.generationSize_zero]
      have h := plane_degreeCount_zero_pos (PlaneTree.node ts)
      omega
    | succ n =>
      rw [plane_generationSize_node_list, plane_degreeCount_zero_node_list]
      have hsum : (ts.map fun t => t.generationSize n).sum ≤
          (ts.map fun t => t.degreeCount 0).sum := by
        induction ts with
        | nil => simp
        | cons s ss ihss =>
          simp only [List.map_cons, List.sum_cons]
          have hs := ih s (List.mem_cons_self ..) n
          have hss : ∀ u ∈ ss, ∀ m, u.generationSize m ≤ u.degreeCount 0 :=
            fun u hu => ih u (List.mem_cons_of_mem s hu)
          specialize ihss hss
          omega
      omega

private theorem plane_leaves_sub_generationSize (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).degreeCount 0 - (PlaneTree.node ts).generationSize (n + 1) =
      (if ts.length = 0 then 1 else 0) +
        (ts.map fun t => t.degreeCount 0 - t.generationSize n).sum := by
  induction ts with
  | nil => simp [plane_generationSize_node_list, plane_degreeCount_zero_node_list]
  | cons t ts ih =>
    rw [plane_generationSize_node_list, plane_degreeCount_zero_node_list]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_ne_zero,
      ↓reduceIte]
    have ht := plane_generationSize_le_degreeCount_zero t n
    have htail := plane_generationSize_le_degreeCount_zero (PlaneTree.node ts) (n + 1)
    rw [plane_generationSize_node_list, plane_degreeCount_zero_node_list] at htail
    rw [plane_generationSize_node_list, plane_degreeCount_zero_node_list] at ih
    omega

private theorem truncate_toLocallyFinite_succ (us : List PlaneTree) (k : ℕ) :
    truncate (k + 1) (PlaneTree.node us).toLocallyFinite =
      PlaneTree.node (List.ofFn fun i => truncate k (us.get i).toLocallyFinite) := by
  simp only [truncate]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hi' : i < us.length := by simpa using hi'
  have hc : (PlaneTree.node us).children[i]? = some us[i] := by simp [hi']
  simp [PlaneTree.child_toLocallyFinite i hc]

private theorem plane_truncated_leaves_sub_generation_le (u : PlaneTree) (k : ℕ) :
    (truncate k u.toLocallyFinite).degreeCount 0 -
      (truncate k u.toLocallyFinite).generationSize k ≤ u.degreeCount 0 := by
  induction u generalizing k with
  | node us ih =>
    cases k with
    | zero => simp [truncate, PlaneTree.leaf, plane_degreeCount_zero_node_list]
    | succ k =>
      rw [truncate_toLocallyFinite_succ, plane_leaves_sub_generationSize,
        plane_degreeCount_zero_node_list]
      simp only [List.length_ofFn, List.map_ofFn, Function.comp_def]
      apply Nat.add_le_add_left
      have hs : (∑ i : Fin us.length, ((truncate k (us.get i).toLocallyFinite).degreeCount 0 -
          (truncate k (us.get i).toLocallyFinite).generationSize k)) ≤
          ∑ i : Fin us.length, (us.get i).degreeCount 0 := by
        apply Finset.sum_le_sum
        intro i _
        exact ih (us.get i) (List.get_mem us i) k
      have hlist : (us.map fun t => t.degreeCount 0).sum =
          ∑ i : Fin us.length, (us.get i).degreeCount 0 := by
        rw [← List.sum_ofFn]
        congr 1
        rw [show (fun i : Fin us.length => (us.get i).degreeCount 0) =
          (fun t : PlaneTree => t.degreeCount 0) ∘ us.get from rfl,
          ← List.map_ofFn, List.ofFn_get]
      simpa only [List.map_ofFn, List.sum_ofFn, hlist] using hs

private noncomputable def leafForestWeight (w : ℕ → ℝ≥0∞) (j n : ℕ) : ℝ≥0∞ :=
  ∑' ts : PlaneForest, if ts.length = j ∧ forestLeafCount ts = n then
    (ts.map (PlaneTree.weight w)).prod else 0

private theorem leafForestWeight_zero (w : ℕ → ℝ≥0∞) (r : ℕ) :
    leafForestWeight w 0 r = if r = 0 then 1 else 0 := by
  classical
  unfold leafForestWeight
  by_cases hr : r = 0
  · subst r
    rw [tsum_eq_single []]
    · simp [forestLeafCount]
    · intro ts hts
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (List.length_eq_zero_iff.mp h.1) hts
  · rw [ite_eq_right hr]
    apply ENNReal.tsum_eq_zero.mpr
    intro ts
    by_cases hts : ts = []
    · simp [hts, forestLeafCount, Ne.symm hr]
    · have hlen : ts.length ≠ 0 := fun h => hts (List.length_eq_zero_iff.mp h)
      simp [hlen]

private theorem leafForestWeight_append (w : ℕ → ℝ≥0∞) (a b r : ℕ) :
    leafForestWeight w (a + b) r = ∑' mn : ℕ × ℕ,
      if mn.1 + mn.2 = r then leafForestWeight w a mn.1 *
        leafForestWeight w b mn.2 else 0 := by
  classical
  let W : PlaneForest → ℝ≥0∞ := fun ts => (ts.map (PlaneTree.weight w)).prod
  let e : ({us : PlaneForest // us.length = a} × {vs : PlaneForest // vs.length = b}) ≃
      {ts : PlaneForest // ts.length = a + b} :=
    { toFun := fun z => ⟨z.1.1 ++ z.2.1, by simp [z.1.2, z.2.2]⟩
      invFun := fun ts =>
        (⟨ts.1.take a, by simp [List.length_take, ts.2]⟩,
          ⟨ts.1.drop a, by simp [ts.2]⟩)
      left_inv := by
        rintro ⟨⟨us, hu⟩, ⟨vs, hv⟩⟩
        simp [hu]
      right_inv := by
        intro ts
        exact Subtype.ext (List.take_append_drop a ts.1) }
  have hW (us vs : PlaneForest) : W (us ++ vs) = W us * W vs := by
    simp [W, List.map_append]
  let Q : PlaneForest × PlaneForest → ℝ≥0∞ := fun z =>
    if z.1.length = a ∧ z.2.length = b ∧ forestLeafCount z.1 + forestLeafCount z.2 = r
    then W z.1 * W z.2 else 0
  let g : PlaneForest × PlaneForest → ℕ × ℕ := fun z =>
    (forestLeafCount z.1, forestLeafCount z.2)
  calc
    leafForestWeight w (a + b) r = ∑' ts : PlaneForest,
        Set.indicator {ts : PlaneForest | ts.length = a + b}
          (fun ts => if forestLeafCount ts = r then W ts else 0) ts := by
      unfold leafForestWeight
      apply tsum_congr
      intro ts
      by_cases ht : ts.length = a + b <;> simp [Set.indicator, ht, W]
    _ = ∑' ts : {ts : PlaneForest // ts.length = a + b},
        if forestLeafCount ts.1 = r then W ts.1 else 0 :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ {ts : PlaneForest | ts.length = a + b}
        (fun ts => if forestLeafCount ts = r then W ts else 0)).symm
    _ = ∑' z : {us : PlaneForest // us.length = a} × {vs : PlaneForest // vs.length = b},
        if forestLeafCount (z.1.1 ++ z.2.1) = r then W (z.1.1 ++ z.2.1) else 0 := by
      exact (e.tsum_eq (fun ts => if forestLeafCount ts.1 = r then W ts.1 else 0)).symm
    _ = ∑' us : {us : PlaneForest // us.length = a},
        ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us.1 ++ vs.1) = r then W (us.1 ++ vs.1) else 0 :=
      @ENNReal.tsum_prod {us : PlaneForest // us.length = a}
        {vs : PlaneForest // vs.length = b}
        (fun us vs => if forestLeafCount (us.1 ++ vs.1) = r then W (us.1 ++ vs.1) else 0)
    _ = ∑' us : PlaneForest, Set.indicator {us : PlaneForest | us.length = a}
        (fun us => ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us ++ vs.1) = r then W (us ++ vs.1) else 0) us :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ {us : PlaneForest | us.length = a}
        (fun us => ∑' vs : {vs : PlaneForest // vs.length = b},
          if forestLeafCount (us ++ vs.1) = r then W (us ++ vs.1) else 0))
    _ = ∑' us : PlaneForest, ∑' vs : PlaneForest, Q (us, vs) := by
      apply tsum_congr
      intro us
      by_cases hu : us.length = a
      · simp only [Set.indicator, hu, Set.mem_ofPred_eq, ite_true]
        calc
          _ = ∑' vs : PlaneForest, Set.indicator {vs : PlaneForest | vs.length = b}
              (fun vs => if forestLeafCount (us ++ vs) = r then W (us ++ vs) else 0) vs :=
            @tsum_subtype ℝ≥0∞ PlaneForest _ _ {vs : PlaneForest | vs.length = b}
              (fun vs => if forestLeafCount (us ++ vs) = r then W (us ++ vs) else 0)
          _ = _ := by
            apply tsum_congr
            intro vs
            by_cases hv : vs.length = b <;>
              simp [Q, Set.indicator, hu, hv, forestLeafCount, List.map_append, hW]
      · simp only [Set.indicator, hu, Set.mem_ofPred_eq, ite_false]
        symm
        apply ENNReal.tsum_eq_zero.mpr
        intro vs
        simp [Q, hu]
    _ = ∑' z : PlaneForest × PlaneForest, Q z := ENNReal.tsum_prod.symm
    _ = ∑' mn : ℕ × ℕ, ∑' z : g ⁻¹' {mn}, Q z.1 :=
      (ENNReal.tsum_fiberwise Q g).symm
    _ = ∑' mn : ℕ × ℕ, if mn.1 + mn.2 = r then
        leafForestWeight w a mn.1 * leafForestWeight w b mn.2 else 0 := by
      apply tsum_congr
      rintro ⟨m, n⟩
      by_cases hmn : m + n = r
      · rw [tsum_subtype, @ENNReal.tsum_prod PlaneForest PlaneForest
          (fun us vs => Set.indicator (g ⁻¹' {(m, n)}) Q (us, vs))]
        simp only [hmn, ite_true]
        unfold leafForestWeight
        rw [← @ENNReal.tsum_mul_right PlaneForest
          (∑' vs : PlaneForest, if vs.length = b ∧ forestLeafCount vs = n then W vs else 0)
          (fun us => if us.length = a ∧ forestLeafCount us = m then W us else 0)]
        apply tsum_congr
        intro us
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro vs
        by_cases hu : forestLeafCount us = m <;>
          by_cases hv : forestLeafCount vs = n <;>
            by_cases hua : us.length = a <;>
              by_cases hvb : vs.length = b <;>
                simp [Q, g, Set.indicator, hu, hv, hua, hvb, hmn]
      · simp only [hmn, ite_false]
        apply ENNReal.tsum_eq_zero.mpr
        intro z
        simp only [Q, ite_eq_right_iff]
        intro hz
        exfalso
        apply hmn
        have hzsum : forestLeafCount z.1.1 + forestLeafCount z.1.2 = m + n := by
          simpa [g] using congrArg (fun q : ℕ × ℕ => q.1 + q.2) z.2
        exact hzsum.symm.trans hz.2.2

private theorem leafForestWeight_vec (w : ℕ → ℝ≥0∞) {q : ℕ}
    (j : Fin q → ℕ) (r : ℕ) :
    (∑' f : Fin q → ℕ, if ∑ i, f i = r then ∏ i, leafForestWeight w (j i) (f i) else 0) =
      leafForestWeight w (∑ i, j i) r := by
  classical
  induction q generalizing r with
  | zero =>
      simp only [Fin.sum_univ_zero, leafForestWeight_zero]
      by_cases hr : r = 0
      · simp [hr]
      · simp [hr, Ne.symm hr]
  | succ q ih =>
      let e := Fin.consEquiv (fun _ : Fin (q + 1) => ℕ)
      rw [← e.tsum_eq]
      simp only [Fin.sum_univ_succ, Fin.prod_univ_succ]
      change (∑' z : ℕ × (Fin q → ℕ), if z.1 + ∑ i, z.2 i = r then
        leafForestWeight w (j 0) z.1 * ∏ i : Fin q,
          leafForestWeight w (j i.succ) (z.2 i) else 0) = _
      rw [@ENNReal.tsum_prod ℕ (Fin q → ℕ) (fun m f =>
        if m + ∑ i, f i = r then leafForestWeight w (j 0) m *
          ∏ i : Fin q, leafForestWeight w (j i.succ) (f i) else 0)]
      calc
        _ = ∑' m : ℕ, ∑' n : ℕ, if m + n = r then
            leafForestWeight w (j 0) m *
              leafForestWeight w (∑ i : Fin q, j i.succ) n else 0 := by
          apply tsum_congr
          intro m
          let H : (Fin q → ℕ) → ℝ≥0∞ := fun f =>
            if m + ∑ i, f i = r then leafForestWeight w (j 0) m *
              ∏ i : Fin q, leafForestWeight w (j i.succ) (f i) else 0
          change (∑' f, H f) = ∑' n : ℕ, if m + n = r then
            leafForestWeight w (j 0) m * leafForestWeight w (∑ i : Fin q, j i.succ) n else 0
          calc
            _ = ∑' n : ℕ, ∑' f : (fun f : Fin q → ℕ => ∑ i, f i) ⁻¹' {n}, H f.1 :=
              (ENNReal.tsum_fiberwise H (fun f : Fin q → ℕ => ∑ i, f i)).symm
            _ = ∑' n : ℕ, if m + n = r then leafForestWeight w (j 0) m *
                (∑' f : Fin q → ℕ, if ∑ i, f i = n then
                  ∏ i : Fin q, leafForestWeight w (j i.succ) (f i) else 0) else 0 := by
              apply tsum_congr
              intro n
              rw [tsum_subtype]
              by_cases hmn : m + n = r
              · simp only [hmn, ite_true]
                rw [← ENNReal.tsum_mul_left]
                apply tsum_congr
                intro f
                by_cases hf : ∑ i, f i = n <;> simp [H, Set.indicator, hf, hmn]
              · simp only [hmn, ite_false]
                apply ENNReal.tsum_eq_zero.mpr
                intro f
                by_cases hf : ∑ i, f i = n <;> simp [H, Set.indicator, hf, hmn]
            _ = ∑' n : ℕ, if m + n = r then leafForestWeight w (j 0) m *
                leafForestWeight w (∑ i : Fin q, j i.succ) n else 0 := by
              apply tsum_congr
              intro n
              rw [ih (fun i => j i.succ) n]
        _ = leafForestWeight w (j 0 + ∑ i : Fin q, j i.succ) r :=
          (@ENNReal.tsum_prod ℕ ℕ (fun m n => if m + n = r then
            leafForestWeight w (j 0) m *
              leafForestWeight w (∑ i : Fin q, j i.succ) n else 0)).symm.trans
            (leafForestWeight_append w (j 0) (∑ i : Fin q, j i.succ) r).symm

private theorem psi_eq_leafForestWeight (μ : PMF ℕ) (j n : ℕ) :
    psi μ n j = leafForestWeight (fun d => μ d) j n := by
  classical
  have hm (p : ℕ) : MeasurableSet (forestEvent j p n) := by
    let lift : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
      fun ts i => (ts i).toLocallyFinite
    have he : forestEvent j p n = lift ''
        {ts | (∑ i, (ts i).size = p) ∧ (∑ i, (ts i).degreeCount 0 = n)} := by
      ext F
      constructor
      · rintro ⟨ts, hp, hn, rfl⟩
        exact ⟨ts, ⟨hp, hn⟩, rfl⟩
      · rintro ⟨ts, ⟨hp, hn⟩, rfl⟩
        exact ⟨ts, hp, hn, rfl⟩
    rw [he]
    exact ((Set.to_countable _).image _).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun p => forestEvent j p n) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro F hp hq
    obtain ⟨ts, hps, -, hF⟩ := hp
    obtain ⟨us, hqs, -, hG⟩ := hq
    have htu : ts = us := by
      funext i
      exact PlaneTree.toLocallyFinite_injective (congrFun (hF.symm.trans hG) i)
    subst us
    exact hpq (hps.symm.trans hqs)
  unfold psi forestLeafCountEvent
  rw [measure_iUnion hdisj hm]
  simp_rw [ForestLaw.Transport.pi_bienaymeLaw_forestEvent]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
  unfold forestLeafWeight leafForestWeight
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro ts
  by_cases hlen : ts.length = j
  · by_cases hleaf : forestLeafCount ts = n
    · simp [hlen, hleaf]
    · simp [hlen, hleaf]
  · simp [hlen]

private theorem bienaymeLaw_childrenEvent_inter_leafCountEvent (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {q : ℕ} (E : Fin q → Set LocallyFinite.Tree)
    (hE : ∀ i, MeasurableSet (E i)) (a : Fin q → ℕ)
    (ha : ∀ i n (T : LocallyFinite.Tree), T ∈ E i → T ∈ leafCountEvent n → a i ≤ n)
    (N : ℕ) :
    bienaymeLaw μ (childrenEvent q E ∩ leafCountEvent N) =
      μ {q} * ∑' f : Fin q → ℕ, if (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N then
        ∏ i, bienaymeLaw μ (E i ∩ leafCountEvent (a i + f i)) else 0 := by
  classical
  let B : (Fin q → ℕ) → Set LocallyFinite.Tree := fun f =>
    if (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N then
      childrenEvent q (fun i => E i ∩ leafCountEvent (a i + f i)) else ∅
  have hB : ∀ f, MeasurableSet (B f) := by
    intro f
    by_cases hf : (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N
    · simp only [B, hf, ite_true]
      exact measurableSet_childrenEvent q _ fun i =>
        (hE i).inter (measurableSet_finiteTreeEvent _)
    · simp [B, hf]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro f g hfg
    change Disjoint (B f) (B g)
    by_cases hfN : (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N
    · by_cases hgN : (∑ i, (a i + g i)) + (if q = 0 then 1 else 0) = N
      · apply Set.disjoint_left.mpr
        intro T hf hg
        simp only [B, hfN, hgN, ite_true] at hf hg
        apply hfg
        funext i
        have hfi := (hf.2 i).2
        have hgi := (hg.2 i).2
        change ∃ u : PlaneTree, u.toLocallyFinite = child T (i.val + 1) ∧
          u.degreeCount 0 = a i + f i at hfi
        change ∃ v : PlaneTree, v.toLocallyFinite = child T (i.val + 1) ∧
          v.degreeCount 0 = a i + g i at hgi
        obtain ⟨u, hu, huf⟩ := hfi
        obtain ⟨v, hv, hvg⟩ := hgi
        have heq : a i + f i = a i + g i := by
          rw [← huf, ← hvg, PlaneTree.toLocallyFinite_injective (hu.trans hv.symm)]
        omega
      · simp [B, hgN]
    · simp [B, hfN]
  have hUnion : childrenEvent q E ∩ leafCountEvent N = ⋃ f, B f := by
    ext T
    constructor
    · rintro ⟨⟨hd, hc⟩, hleaf⟩
      change ∃ u : PlaneTree, u.toLocallyFinite = T ∧ u.degreeCount 0 = N at hleaf
      obtain ⟨u, rfl, hs⟩ := hleaf
      cases u with
      | node us =>
        have hd' : us.length = q := by simpa [PlaneTree.rootDegree] using hd
        clear hd
        subst q
        let f : Fin us.length → ℕ := fun i => (us.get i).degreeCount 0 - a i
        have hchild_all (i : Fin us.length) :
            child (PlaneTree.node us).toLocallyFinite (i.val + 1) = (us.get i).toLocallyFinite :=
          PlaneTree.child_toLocallyFinite i.val (by simp)
        have hadd (i : Fin us.length) : a i + f i = (us.get i).degreeCount 0 := by
          have hlo := ha i ((us.get i).degreeCount 0)
            (child (PlaneTree.node us).toLocallyFinite (i.val + 1)) (hc i) (by
              rw [hchild_all]
              exact (mem_leafCountEvent_iff (us.get i) _).mpr rfl)
          simp only [f]
          omega
        have hfN : (∑ i, (a i + f i)) + (if us.length = 0 then 1 else 0) = N := by
          simp_rw [hadd]
          rw [plane_degreeCount_zero_node_list] at hs
          have hlist : (us.map fun t => t.degreeCount 0).sum =
              ∑ i : Fin us.length, (us.get i).degreeCount 0 := by
            rw [← List.sum_ofFn]
            congr 1
            rw [show (fun i : Fin us.length => (us.get i).degreeCount 0) =
              (fun t : PlaneTree => t.degreeCount 0) ∘ us.get from rfl,
              ← List.map_ofFn, List.ofFn_get]
          rw [hlist] at hs
          simpa [List.sum_ofFn, Nat.add_comm] using hs
        apply Set.mem_iUnion.mpr
        refine ⟨f, ?_⟩
        simp only [B, hfN, ite_true]
        refine ⟨by simp, fun i => ?_⟩
        refine ⟨hc i, ?_⟩
        rw [hchild_all]
        exact (mem_leafCountEvent_iff (us.get i) _).mpr (hadd i).symm
    · intro hT
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hT
      have hfN : (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N := by
        by_contra hn
        simp [B, hn] at hf
      simp only [B, hfN, ite_true] at hf
      refine ⟨⟨hf.1, fun i => (hf.2 i).1⟩, ?_⟩
      have hmem (i : Fin q) := (hf.2 i).2
      change ∀ i : Fin q, ∃ u : PlaneTree, u.toLocallyFinite = child T (i.val + 1) ∧
        u.degreeCount 0 = a i + f i at hmem
      let u : Fin q → PlaneTree := fun i => Classical.choose (hmem i)
      have hu (i : Fin q) : (u i).toLocallyFinite = child T (i.val + 1) :=
        (Classical.choose_spec (hmem i)).1
      let U := PlaneTree.node (List.ofFn u)
      have hUT : U.toLocallyFinite = T := by
        apply eq_of_degree_child_eq
        · simp [U, PlaneTree.rootDegree, hf.1]
        · intro j hj hjd
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
          have hi : i < q := by simpa [U, PlaneTree.rootDegree] using hjd
          exact (PlaneTree.child_toLocallyFinite i (by simp [U, hi])).trans (hu ⟨i, hi⟩)
      rw [← hUT]
      apply (mem_leafCountEvent_iff U N).mpr
      have hsum : (List.ofFn u).map (fun t => t.degreeCount 0) =
          List.ofFn (fun i => a i + f i) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map, List.getElem_ofFn]
        let fi : Fin q := ⟨i, by simpa using hi⟩
        change (u fi).degreeCount 0 = a fi + f fi
        have he : (u fi).toLocallyFinite ∈ leafCountEvent (a fi + f fi) := by
          rw [hu fi]
          exact (hf.2 fi).2
        exact (mem_leafCountEvent_iff _ _).mp he
      have hN : U.degreeCount 0 = (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) := by
        simp [U, plane_degreeCount_zero_node_list, List.sum_ofFn, hsum, Nat.add_comm]
      omega
  rw [hUnion, measure_iUnion hdisj hB, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro f
  by_cases hf : (∑ i, (a i + f i)) + (if q = 0 then 1 else 0) = N
  · simp only [B, hf, ite_true]
    have hm (i : Fin q) : MeasurableSet (E i ∩ leafCountEvent (a i + f i)) :=
      (hE i).inter (measurableSet_finiteTreeEvent _)
    rw [bienaymeLaw_childrenEvent μ q _ hm]
  · simp [B, hf]

/-- A forest of zero trees has exactly zero leaves with probability one. -/
theorem psi_zero (μ : PMF ℕ) (p : ℕ) : psi μ p 0 = if p = 0 then 1 else 0 := by
  classical
  by_cases hp : p = 0
  · subst p
    have he : forestLeafCountEvent 0 0 = (Set.univ : Set (Fin 0 → LocallyFinite.Tree)) := by
      ext F
      have hF : F = fun _ : Fin 0 => PlaneTree.leaf.toLocallyFinite :=
        Subsingleton.elim _ _
      simp [forestLeafCountEvent, forestEvent, hF]
      exact Subsingleton.elim _ _
    simp [psi, he]
  · have he : forestLeafCountEvent 0 p = (∅ : Set (Fin 0 → LocallyFinite.Tree)) := by
      ext F
      have hF : F = fun _ : Fin 0 => PlaneTree.leaf.toLocallyFinite :=
        Subsingleton.elim _ _
      simp [forestLeafCountEvent, forestEvent, hF]
      exact fun h _ => hp h.symm
    simp [psi, he, hp]

/-- The depth branching identity with an additive residual leaf count. On a genuine fibre,
`degreeCount 0 - generationSize k` counts the leaves of depth `< k`; off-image fibres give `0 = 0`.
No criticality, nondegeneracy, moment, or positivity hypothesis is required. -/
theorem bienaymeLaw_truncate_inter_leafCountEvent (μ : PMF ℕ) (k : ℕ) (t : PlaneTree)
    (m : ℕ) :
    bienaymeLaw μ.toMeasure
        ({T : LocallyFinite.Tree | truncate k T = t} ∩
          leafCountEvent (t.degreeCount 0 - t.generationSize k + m)) =
      bienaymeLaw μ.toMeasure {T : LocallyFinite.Tree | truncate k T = t} *
        psi μ m (t.generationSize k) := by
  classical
  induction k generalizing t m with
  | zero =>
      cases t with
      | node ts =>
        cases ts with
        | nil =>
            have he : {T : LocallyFinite.Tree | truncate 0 T = PlaneTree.node []} = Set.univ := by
              ext T
              simp [truncate, PlaneTree.leaf]
            rw [he, Set.univ_inter]
            simp only [measure_univ, one_mul]
            have hdeg : (PlaneTree.node []).degreeCount 0 = 1 := by
              simp [plane_degreeCount_zero_node_list]
            simp only [hdeg, PlaneTree.generationSize_zero, Nat.sub_self, zero_add]
            exact (Conditioning.Basics.psi_one μ m).symm
        | cons t ts => simp [truncate, PlaneTree.ext_iff, PlaneTree.leaf]
  | succ k ih =>
      cases t with
      | node ts =>
          let E : Fin ts.length → Set LocallyFinite.Tree := fun i =>
            {T | truncate k T = ts.get i}
          let a : Fin ts.length → ℕ := fun i =>
            (ts.get i).degreeCount 0 - (ts.get i).generationSize k
          have hE : ∀ i, MeasurableSet (E i) :=
            fun i => LocallyFinite.measurableSet_truncate_eq k _
          have ha : ∀ i n (T : LocallyFinite.Tree), T ∈ E i → T ∈ leafCountEvent n →
              a i ≤ n := by
            intro i n T htr hleaf
            obtain ⟨u, hu, hun⟩ := hleaf
            have htr' : truncate k u.toLocallyFinite = ts.get i := by
              rw [hu]
              exact htr
            change (ts.get i).degreeCount 0 - (ts.get i).generationSize k ≤ n
            rw [← htr']
            exact (plane_truncated_leaves_sub_generation_le u k).trans_eq hun
          have hN : (PlaneTree.node ts).degreeCount 0 -
              (PlaneTree.node ts).generationSize (k + 1) + m =
                (if ts.length = 0 then 1 else 0) + (∑ i, a i) + m := by
            rw [plane_leaves_sub_generationSize]
            simp only [a]
            rw [← List.sum_ofFn]
            congr 2
            rw [show (fun i : Fin ts.length =>
                (ts.get i).degreeCount 0 - (ts.get i).generationSize k) =
              (fun t : PlaneTree => t.degreeCount 0 - t.generationSize k) ∘ ts.get from rfl,
              ← List.map_ofFn, List.ofFn_get]
          have hguard (f : Fin ts.length → ℕ) :
              (∑ i, (a i + f i)) + (if ts.length = 0 then 1 else 0) =
                  (PlaneTree.node ts).degreeCount 0 -
                    (PlaneTree.node ts).generationSize (k + 1) + m ↔
                (∑ i, f i) = m := by
            rw [hN, Finset.sum_add_distrib]
            omega
          rw [truncate_succ_eq_childrenEvent,
            bienaymeLaw_childrenEvent_inter_leafCountEvent μ.toMeasure E hE a ha]
          have hfac (f : Fin ts.length → ℕ) :
              (if (∑ i, (a i + f i)) + (if ts.length = 0 then 1 else 0) =
                  (PlaneTree.node ts).degreeCount 0 -
                    (PlaneTree.node ts).generationSize (k + 1) + m then
                ∏ i, bienaymeLaw μ.toMeasure (E i ∩ leafCountEvent (a i + f i)) else 0) =
                (∏ i, bienaymeLaw μ.toMeasure (E i)) * (if (∑ i, f i) = m then
                  ∏ i, psi μ (f i) ((ts.get i).generationSize k) else 0) := by
            by_cases hg : (∑ i, (a i + f i)) + (if ts.length = 0 then 1 else 0) =
                (PlaneTree.node ts).degreeCount 0 -
                  (PlaneTree.node ts).generationSize (k + 1) + m
            · rw [ite_eq_left hg, ite_eq_left ((hguard f).mp hg)]
              calc
                _ = ∏ i, bienaymeLaw μ.toMeasure (E i) *
                    psi μ (f i) ((ts.get i).generationSize k) := by
                  apply Finset.prod_congr rfl
                  intro i _
                  exact ih (ts.get i) (f i)
                _ = _ := Finset.prod_mul_distrib
            · rw [ite_eq_right hg, ite_eq_right (fun hr => hg ((hguard f).mpr hr)), mul_zero]
          simp_rw [hfac]
          rw [ENNReal.tsum_mul_left, plane_generationSize_node_sum]
          simp_rw [psi_eq_leafForestWeight]
          rw [leafForestWeight_vec, ← psi_eq_leafForestWeight]
          rw [bienaymeLaw_childrenEvent μ.toMeasure ts.length E hE]
          ac_rfl

/-- Eventual positivity of all exact leaf masses forces arithmetic factor one under criticality
and nondegeneracy. Although `hne` follows from `hc` and `hpos`, it remains explicit as ruled. -/
theorem arithFactor_zero_eq_one_of_eventually_leafProb_pos {μ : PMF ℕ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hpos : ∀ᶠ n in atTop, 0 < leafProb μ n) : arithFactor μ {0} = 1 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  let n := max N 1
  have hn : 1 ≤ n := le_max_right _ _
  have hleaf : 0 < leafProb μ n := hN n (le_max_left _ _)
  have hleaf' : 0 < leafProb μ (n + 1) := hN (n + 1) ((le_max_left _ _).trans (Nat.le_succ n))
  have hd := LeafMass.Arithmetic.leafMonoid_dvd hc hne
    ((LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid hc hne (n - 1)).1
      (by simpa only [Nat.sub_add_cancel hn] using hleaf))
  have hd' := LeafMass.Arithmetic.leafMonoid_dvd hc hne
    ((LeafMass.Arithmetic.leafProb_pos_iff_mem_leafMonoid hc hne n).1 hleaf')
  exact Nat.dvd_one.mp (by
    simpa only [Nat.sub_sub_self hn] using Nat.dvd_sub hd' hd)

/-- For a fixed forest size `j` and additive leaf-count shift `s`, the shifted forest/single-tree
leaf-mass ratio tends to `j`. The ratio is real division of `toReal`s. For `j = 0` the numerator
vanishes for `n ≥ 1` (`psi_zero`) and the limit is `0`. Junk values (`toReal ⊤ = 0`,
`x / 0 = 0`) can occur only for finitely many `n`: `psi μ (n + s) 1` is eventually positive by
`hpos` and
`psi_one`, and `psi ≤ 1`, so `toReal` is faithful. Both `j = 0` and `s = 0` are included. -/
theorem tendsto_psi_div_psi_one {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hfin : MemLp (fun j : ℕ => (j : ℝ)) 2 μ.toMeasure)
    (hpos : ∀ᶠ n in atTop, 0 < leafProb μ n) (j s : ℕ) :
    Tendsto (fun n : ℕ => (psi μ n j).toReal / (psi μ (n + s) 1).toReal) atTop
      (𝓝 (j : ℝ)) := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [psi_zero, ite_eq_right (by omega)]
    simp
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have hDA : ∃ a, StableDomain μ 2 a :=
    ⟨_, Scalar.stableDomain_of_finiteVariance hc hne hfin⟩
  have hg := arithFactor_zero_eq_one_of_eventually_leafProb_pos hc hne hpos
  have hA : μ.toMeasure ({0} : Set ℕ) ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using
      hc.apply_zero_ne_zero hne
  let B : ℕ → ℝ := fun n => normB μ 2 ((n : ℝ) / (μ 0).toReal)
  have hadd : Tendsto (fun n : ℕ => n + s) atTop atTop := tendsto_add_atTop_nat s
  have hnum := tendsto_normed_psi hc hne hDA hg j hj1
  have htree := tendsto_normed_psi hc hne hDA hg 1 (by rfl)
  have hden := htree.comp hadd
  have hdpos := Scalar.stableDensity_zero_pos (α := (2 : ℝ)) (by norm_num)
  have hratio := hnum.div hden (by simpa using hdpos.ne')
  have hnorm_ne : ∀ᶠ n in atTop, B n ≠ 0 := by
    have hlimit : ((1 : ℕ) : ℝ) * Scalar.stableDensity 2 0 ≠ 0 := by
      simpa using hdpos.ne'
    filter_upwards [htree.eventually (eventually_ne_nhds hlimit)] with n hn
    intro hB
    change (n : ℝ) * B n * (psi μ n 1).toReal ≠ 0 at hn
    exact hn (by simp [hB])
  have hnorm_shift_ne : ∀ᶠ n in atTop, B (n + s) ≠ 0 := hadd.eventually hnorm_ne
  have hraw := GeneralAInf.BlockStable.norming_floor_ratio hc hne hDA hA
  have hrawpos : ∀ᶠ n : ℕ in atTop, 0 < normB μ 2 n :=
    eventually_atTop.2 ⟨1, fun n hn => by
      simpa only [normB, Nat.floor_natCast] using
        (Attraction.stableDomain_norming_finiteVariance hc hne hfin).pos n hn⟩
  have hμ0 : 0 < (μ 0).toReal ^ (1 / (2 : ℝ)) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos (hc.apply_zero_ne_zero hne) (μ.apply_ne_top 0)) _
  have hnormraw : Tendsto (fun n : ℕ => normB μ 2 n / B n) atTop
      (𝓝 ((μ 0).toReal ^ (1 / (2 : ℝ)))) := by
    simpa only [B, normB, Nat.floor_natCast,
      PMF.toMeasure_apply_singleton μ 0 (measurableSet_singleton 0)] using hraw
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htime : Tendsto (fun n : ℕ => ((n + s : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hsdiv : Tendsto (fun n : ℕ => (s : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnat
    have h := hsdiv.const_add (1 : ℝ)
    have ht : Tendsto (fun n : ℕ => ((n + s : ℕ) : ℝ) / n) atTop (𝓝 (1 + 0)) := by
      apply h.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      change 1 + (s : ℝ) / n = ((n + s : ℕ) : ℝ) / n
      push_cast
      field_simp [hn0]
    simpa using ht
  have hb : Tendsto (fun n => B n / B (n + s)) atTop (𝓝 1) := by
    have h := (hnormraw.comp hadd).div hnormraw hμ0.ne'
    have hn : Tendsto (fun n : ℕ => normB μ 2 ((n + s : ℕ) : ℝ) / normB μ 2 n) atTop
        (𝓝 1) := by
      simpa only [Real.one_rpow] using
        (LocalEstimates.NormRatios.normB_ratio_tendsto_general hc hne hDA zero_lt_one htime)
    have ht := h.div hn one_ne_zero
    rw [div_self hμ0.ne', div_one] at ht
    apply ht.congr'
    filter_upwards [hnorm_ne, hnorm_shift_ne, hrawpos, hadd.eventually hrawpos]
      with n hn hns hnr hnrs
    simp only [Pi.div_apply, Function.comp_apply]
    change ((normB μ 2 ((n + s : ℕ) : ℝ) / B (n + s)) /
      (normB μ 2 (n : ℝ) / B n)) /
        (normB μ 2 ((n + s : ℕ) : ℝ) / normB μ 2 (n : ℝ)) = B n / B (n + s)
    field_simp [hn, hns, hnr.ne', hnrs.ne']
  have hbs : Tendsto (fun n => B (n + s) / B n) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using hb.inv₀ one_ne_zero
  have hfinal := (hratio.mul hbs).mul htime
  have hdennz : ∀ᶠ n in atTop, (psi μ (n + s) 1).toReal ≠ 0 := by
    filter_upwards [hadd.eventually hpos] with n hn
    rw [Conditioning.Basics.psi_one]
    exact ne_of_gt (by simpa only [leafProb, measureReal_def] using hn)
  have hf : Tendsto (fun n : ℕ => (psi μ n j).toReal / (psi μ (n + s) 1).toReal) atTop
      (𝓝 ((j : ℝ) * Scalar.stableDensity 2 0 /
        (((1 : ℕ) : ℝ) * Scalar.stableDensity 2 0) * 1 * 1)) := by
    apply hfinal.congr'
    filter_upwards [hnorm_ne, hnorm_shift_ne, eventually_ge_atTop 1, hdennz]
      with n hn hns hn1 hden0
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    change ((n : ℝ) * B n * (psi μ n j).toReal /
      (((n + s : ℕ) : ℝ) * B (n + s) * (psi μ (n + s) 1).toReal)) *
        (B (n + s) / B n) * (((n + s : ℕ) : ℝ) / n) = _
    push_cast
    field_simp [hn, hns, hn0, hden0]
  have hval : (j : ℝ) * Scalar.stableDensity 2 0 /
      (((1 : ℕ) : ℝ) * Scalar.stableDensity 2 0) * 1 * 1 = j := by
    field_simp [hdpos.ne']
    norm_num
  rw [hval] at hf
  exact hf

end

end BGW.StableTrees.LeafConditioning
