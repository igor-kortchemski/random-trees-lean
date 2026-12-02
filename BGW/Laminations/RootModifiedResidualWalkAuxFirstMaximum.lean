/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
import Mathlib.Probability.ConditionalProbability

/-!
# First-maximum weighted factorization

Private weighted enumeration helpers for the dominant root subtree of a root-modified tree.
The root-modified and exact-size laws enter only through their atom formulas and setwise
identities, which the importing home supplies.
-/

@[expose] public section

namespace BGW.Laminations.RootModifiedResidualWalk

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.LocallyFinite
open scoped Classical ENNReal BigOperators Topology

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

-- The largest root-child size; the home identifies it with `largestRootSubtreeSize`
-- (`firstMaxSize_eq`, by `rfl`).
private def firstMaxSize (t : PlaneTree) : ℕ :=
  (t.children.map PlaneTree.size).foldr max 0

private theorem firstMaxSize_node (ts : List PlaneTree) :
    firstMaxSize (PlaneTree.node ts) = (ts.map PlaneTree.size).foldr max 0 := by
  simp [firstMaxSize]

-- Finite-weight identities specialized from the public root-modified atom formula.
private noncomputable def rootWeight (μ₀ μ : Measure ℕ) (t : PlaneTree) : ℝ≥0∞ :=
  μ₀ {t.rootDegree} * (t.children.map (PlaneTree.weight (fun d => μ {d}))).prod

-- A measure on finite trees is the sum of its atoms; the home supplies the atom formula.
private theorem measure_eq_tsum_of_atoms (ν : Measure Tree) (w : PlaneTree → ℝ≥0∞)
    (hatom : ∀ t : PlaneTree, ν {t.toLocallyFinite} = w t) (A : Set Tree)
    (hsub : A ⊆ {T | FiniteVertices T}) :
    ν A = ∑' t : PlaneTree, Set.indicator {t | t.toLocallyFinite ∈ A} w t := by
  let S : Set PlaneTree := {t | t.toLocallyFinite ∈ A}
  have hset : A = ⋃ t : S, {t.1.toLocallyFinite} := by
    ext T
    constructor
    · intro hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr (hsub hT)
      exact Set.mem_iUnion.mpr ⟨⟨t, hT⟩, rfl⟩
    · intro hT
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hT
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact t.2
  conv_lhs => rw [hset]
  rw [measure_iUnion]
  · rw [tsum_subtype S (fun t => ν {t.toLocallyFinite})]
    apply tsum_congr
    intro t
    by_cases ht : t.toLocallyFinite ∈ A
    · rw [Set.indicator_of_mem (show t ∈ S from ht),
        Set.indicator_of_mem (show t ∈ {t | t.toLocallyFinite ∈ A} from ht), hatom]
    · rw [Set.indicator_of_notMem (show t ∉ S from ht), Set.indicator_of_notMem
      (show t ∉ {t | t.toLocallyFinite ∈ A} from ht)]
  · intro s t hst
    exact Set.disjoint_singleton.mpr fun heq =>
      hst (Subtype.ext (PlaneTree.toLocallyFinite_injective heq))
  · intro t
    exact measurableSet_singleton _

private noncomputable def forestProductWeight (μ : Measure ℕ) {L : ℕ}
    (ts : Fin L → PlaneTree) : ℝ≥0∞ :=
  ∏ i, PlaneTree.weight (fun d => μ {d}) (ts i)

private theorem exists_succAbove_of_ne {k : ℕ} (i j : Fin (k + 1)) (hji : j ≠ i) :
    ∃ r, j = i.succAbove r := by
  cases h : finSuccEquiv' i j with
  | none =>
    have hij : i = j := (finSuccEquiv'_eq_none (i := i) (j := j)).mp h
    exact absurd hij.symm hji
  | some r => exact ⟨r, (finSuccEquiv'_eq_some (i := i) (j := j) (k := r)).mp h⟩

private def insertTree {k : ℕ} (i : Fin (k + 1)) (t : PlaneTree)
    (ts : Fin k → PlaneTree) : Fin (k + 1) → PlaneTree :=
  fun j => (finSuccEquiv' i j).elim t ts

private def insertTreeEquiv {k : ℕ} (i : Fin (k + 1)) :
    (PlaneTree × (Fin k → PlaneTree)) ≃ (Fin (k + 1) → PlaneTree) where
  toFun p := insertTree i p.1 p.2
  invFun ts := (ts i, fun r => ts (i.succAbove r))
  left_inv p := by
    apply Prod.ext
    · simp [insertTree, finSuccEquiv'_at]
    · funext r
      simp [insertTree, finSuccEquiv'_succAbove]
  right_inv ts := by
    funext j
    cases h : finSuccEquiv' i j with
    | none =>
      have hij : i = j := (finSuccEquiv'_eq_none (i := i) (j := j)).mp h
      subst j
      simp [insertTree, h]
    | some r =>
      have hj : j = i.succAbove r := (finSuccEquiv'_eq_some (i := i) (j := j) (k := r)).mp h
      subst j
      simp [insertTree, h]

private theorem forestProductWeight_insert {k : ℕ} (μ : Measure ℕ) (i : Fin (k + 1))
    (t : PlaneTree) (ts : Fin k → PlaneTree) :
    forestProductWeight μ (insertTree i t ts) =
      PlaneTree.weight (fun d => μ {d}) t * forestProductWeight μ ts := by
  simp only [forestProductWeight]
  rw [Fin.prod_univ_succAbove _ i]
  simp [insertTree, finSuccEquiv'_at, finSuccEquiv'_succAbove]

private def firstMaxSubtree (t : PlaneTree) : PlaneTree :=
  (t.children.find? fun s => s.size = firstMaxSize t).getD PlaneTree.leaf

private theorem exists_mem_eq_foldr_max_nat (xs : List ℕ) (hne : xs ≠ []) :
    ∃ x ∈ xs, x = xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x, by simp, by simp⟩
    | cons y ys =>
      by_cases hle : (y :: ys).foldr max 0 ≤ x
      · refine ⟨x, by simp, ?_⟩
        simp only [List.foldr_cons]
        exact (max_eq_left hle).symm
      · obtain ⟨z, hz, hzx⟩ := ih (by simp)
        refine ⟨z, by simp [hz], ?_⟩
        simp only [List.foldr_cons]
        rw [hzx]
        exact (max_eq_right (Nat.le_of_not_ge hle)).symm

private def GoodFirst {k : ℕ} (i : Fin (k + 1)) (m : ℕ)
    (ts : Fin (k + 1) → PlaneTree) : Prop :=
  (ts i).size = m ∧ (∀ j < i, (ts j).size < m) ∧ ∀ j > i, (ts j).size ≤ m

private def RestGood {k : ℕ} (i : Fin (k + 1)) (m : ℕ)
    (ts : Fin k → PlaneTree) : Prop :=
  ∀ r : Fin k, if i.succAbove r < i then (ts r).size < m else (ts r).size ≤ m

private theorem goodFirst_unique {k m : ℕ} {ts : Fin (k + 1) → PlaneTree}
    {i j : Fin (k + 1)} (hi : GoodFirst i m ts) (hj : GoodFirst j m ts) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt := hj.2.1 i hij
    rw [hi.1] at hlt
    exact (lt_irrefl m hlt)
  · have hlt := hi.2.1 j hji
    rw [hj.1] at hlt
    exact (lt_irrefl m hlt)

private theorem goodFirst_insert {k m : ℕ} (i : Fin (k + 1)) (d : PlaneTree)
    (ts : Fin k → PlaneTree) :
    GoodFirst i m (insertTree i d ts) ↔ d.size = m ∧ RestGood i m ts := by
  constructor
  · rintro ⟨hd, hpre, hpost⟩
    refine ⟨by simpa [insertTree, finSuccEquiv'_at] using hd, fun r => ?_⟩
    by_cases hri : i.succAbove r < i
    · simpa [hri, insertTree, finSuccEquiv'_succAbove] using hpre _ hri
    · have hir : i < i.succAbove r :=
        lt_of_le_of_ne (Fin.not_lt.mp hri) (i.succAbove_ne r).symm
      simpa [hri, insertTree, finSuccEquiv'_succAbove] using hpost _ hir
  · rintro ⟨hd, hrest⟩
    have hd' : (insertTree i d ts i).size = m := by
      simpa [insertTree, finSuccEquiv'_at] using hd
    refine ⟨hd', ?_, ?_⟩
    · intro j hji
      obtain ⟨r, rfl⟩ := exists_succAbove_of_ne i j (by omega)
      have hr := hrest r
      simp only [hji, ↓reduceIte] at hr
      simpa [insertTree, finSuccEquiv'_succAbove] using hr
    · intro j hij
      obtain ⟨r, rfl⟩ := exists_succAbove_of_ne i j (by omega)
      have hr := hrest r
      simp only [show ¬ i.succAbove r < i by omega, ↓reduceIte] at hr
      simpa [insertTree, finSuccEquiv'_succAbove] using hr

private theorem size_le_firstMaxSize {k : ℕ} (ts : Fin k → PlaneTree)
    (j : Fin k) : (ts j).size ≤ firstMaxSize (PlaneTree.node (List.ofFn ts)) := by
  rw [firstMaxSize_node]
  apply List.le_max_of_le
  · exact List.mem_map.mpr ⟨ts j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩
  · exact le_rfl

private theorem goodFirst_all_le {k m : ℕ} {ts : Fin (k + 1) → PlaneTree}
    {i : Fin (k + 1)} (hi : GoodFirst i m ts) (j : Fin (k + 1)) : (ts j).size ≤ m := by
  rcases lt_trichotomy j i with hji | hji | hij
  · exact (hi.2.1 j hji).le
  · subst j
    exact hi.1.le
  · exact hi.2.2 j hij

private theorem largest_eq_of_goodFirst {k m : ℕ} {ts : Fin (k + 1) → PlaneTree}
    {i : Fin (k + 1)} (hi : GoodFirst i m ts) :
    firstMaxSize (PlaneTree.node (List.ofFn ts)) = m := by
  rw [firstMaxSize_node]
  simp only [List.map_ofFn]
  apply le_antisymm
  · apply List.max_le_of_forall_le
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact goodFirst_all_le hi j
  · rw [← hi.1]
    exact List.le_max_of_le (List.mem_ofFn.mpr ⟨i, rfl⟩) le_rfl

private theorem firstMaxSubtree_eq_of_goodFirst {k m : ℕ} {ts : Fin (k + 1) → PlaneTree}
    {i : Fin (k + 1)} (hi : GoodFirst i m ts) :
    firstMaxSubtree (PlaneTree.node (List.ofFn ts)) = ts i := by
  have hmax := largest_eq_of_goodFirst hi
  have hf : (List.ofFn ts).find? (fun s => s.size =
      firstMaxSize (PlaneTree.node (List.ofFn ts))) = some (ts i) := by
    apply List.find?_ofFn_eq_some.mpr
    refine ⟨decide_eq_true (by rw [hmax, hi.1]), ⟨i, rfl, fun j hji => ?_⟩⟩
    simp only [decide_eq_true_eq]
    intro heq
    exact Nat.ne_of_lt (hi.2.1 j hji) (heq.trans hmax)
  simp only [firstMaxSubtree, PlaneTree.children_node, hf, Option.getD_some]

private theorem goodFirst_of_firstMax {k m : ℕ}
    (ts : Fin (k + 1) → PlaneTree)
    (hmax : firstMaxSize (PlaneTree.node (List.ofFn ts)) = m) :
    ∃ i, GoodFirst i m ts := by
  let p : PlaneTree → Bool := fun s => decide (s.size = firstMaxSize
    (PlaneTree.node (List.ofFn ts)))
  have hmem : ∃ s ∈ List.ofFn ts, s.size = m := by
    have hne : (List.ofFn ts).map PlaneTree.size ≠ [] := by simp
    obtain ⟨x, hx, hxmax⟩ := exists_mem_eq_foldr_max_nat _ hne
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hfold : ((List.ofFn ts).map PlaneTree.size).foldr max 0 = m := by
      simpa only [firstMaxSize_node] using hmax
    exact ⟨s, hs, hxmax.trans hfold⟩
  obtain ⟨s, hs, hsm⟩ := hmem
  have hp : p s = true := by
    dsimp [p]
    rw [hmax]
    exact decide_eq_true hsm
  cases hf : (List.ofFn ts).find? p with
  | none => exact ((List.find?_eq_none.mp hf s hs) hp).elim
  | some d =>
    obtain ⟨hd, i, hdi, hpre⟩ := List.find?_ofFn_eq_some.mp hf
    have hd' : d.size = m := by
      have hb := of_decide_eq_true hd
      change d.size = firstMaxSize (PlaneTree.node (List.ofFn ts)) at hb
      rwa [hmax] at hb
    refine ⟨i, by simpa only [hdi] using hd', ?_, ?_⟩
    · intro j hji
      have hj := hpre j hji
      have hne : (ts j).size ≠ m := by
        intro heq
        apply hj
        exact decide_eq_true (heq.trans hmax.symm)
      have hle := size_le_firstMaxSize ts j
      rw [hmax] at hle
      omega
    · intro j hij
      have hle := size_le_firstMaxSize ts j
      rwa [hmax] at hle

private noncomputable def selectedWeight (μ : Measure ℕ) (m : ℕ)
    (Q : PlaneTree → Prop) : ℝ≥0∞ :=
  ∑' d : PlaneTree, if d.size = m ∧ Q d then
    PlaneTree.weight (fun k => μ {k}) d else 0

private noncomputable def restWeight (μ : Measure ℕ) {k : ℕ}
    (i : Fin (k + 1)) (m n : ℕ) : ℝ≥0∞ :=
  ∑' ts : Fin k → PlaneTree,
    if RestGood i m ts ∧ m + (∑ r, (ts r).size) + 1 = n then
      forestProductWeight μ ts else 0

private noncomputable def residualWeight (μ : Measure ℕ) (m n : ℕ) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => ∑' i : Fin (k + 1), restWeight μ i m n

private noncomputable def markedRootWeight (μ₀ μ : Measure ℕ) (n m : ℕ)
    (Q : PlaneTree → Prop) : ℝ≥0∞ :=
  ∑' t : PlaneTree, if t.size = n ∧ firstMaxSize t = m ∧
    Q (firstMaxSubtree t) then rootWeight μ₀ μ t else 0

private theorem marked_node_iff {k n m : ℕ} (Q : PlaneTree → Prop)
    (ts : Fin (k + 1) → PlaneTree) :
    (PlaneTree.node (List.ofFn ts)).size = n ∧
        firstMaxSize (PlaneTree.node (List.ofFn ts)) = m ∧
        Q (firstMaxSubtree (PlaneTree.node (List.ofFn ts))) ↔
      ∃ i : Fin (k + 1), GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧
        Q (ts i) := by
  constructor
  · rintro ⟨hn, hmax, hQ⟩
    obtain ⟨i, hi⟩ := goodFirst_of_firstMax ts hmax
    refine ⟨i, hi, ?_, ?_⟩
    · rw [PlaneTree.size_node] at hn
      simpa only [PlaneForest.size, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
        Nat.add_comm] using hn
    · rwa [← firstMaxSubtree_eq_of_goodFirst hi]
  · rintro ⟨i, hi, hn, hQ⟩
    refine ⟨?_, largest_eq_of_goodFirst hi, ?_⟩
    · rw [PlaneTree.size_node]
      simpa only [PlaneForest.size, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
        Nat.add_comm] using hn
    · rwa [firstMaxSubtree_eq_of_goodFirst hi]

private theorem rootWeight_insert (μ₀ μ : Measure ℕ) {k : ℕ} (i : Fin (k + 1)) (d : PlaneTree)
    (ts : Fin k → PlaneTree) :
    rootWeight μ₀ μ
      (PlaneTree.node (List.ofFn (insertTree i d ts))) =
      μ₀ {k + 1} * (PlaneTree.weight (fun r => μ {r}) d *
        forestProductWeight μ ts) := by
  simp only [rootWeight, PlaneTree.rootDegree_node,
    PlaneTree.children_node, List.length_ofFn, List.map_ofFn, List.prod_ofFn]
  change μ₀ {k + 1} * forestProductWeight μ
    (insertTree i d ts) = _
  rw [forestProductWeight_insert]

private theorem marked_eq_tsum_good (μ₀ μ : Measure ℕ) {k n m : ℕ} (Q : PlaneTree → Prop)
    (ts : Fin (k + 1) → PlaneTree) :
    (if (PlaneTree.node (List.ofFn ts)).size = n ∧
        firstMaxSize (PlaneTree.node (List.ofFn ts)) = m ∧
        Q (firstMaxSubtree (PlaneTree.node (List.ofFn ts))) then
        rootWeight μ₀ μ (PlaneTree.node (List.ofFn ts)) else 0) =
      ∑' i : Fin (k + 1), if GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧
        Q (ts i) then rootWeight μ₀ μ
          (PlaneTree.node (List.ofFn ts)) else 0 := by
  simp only [marked_node_iff Q ts]
  by_cases hex : ∃ i : Fin (k + 1), GoodFirst i m ts ∧
      (∑ j, (ts j).size) + 1 = n ∧ Q (ts i)
  · obtain ⟨i, hi, hn, hQ⟩ := hex
    rw [ite_eq_left ⟨i, hi, hn, hQ⟩, tsum_eq_single i]
    · simp only [hi, hn, hQ, and_self, ite_true]
    · intro j hji
      rw [ite_eq_right]
      intro hj
      exact hji (goodFirst_unique hj.1 hi)
  · rw [ite_eq_right hex]
    apply Eq.symm
    calc
      (∑' i : Fin (k + 1), if GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧
        Q (ts i) then rootWeight μ₀ μ
          (PlaneTree.node (List.ofFn ts)) else 0) = ∑' _ : Fin (k + 1), 0 := by
            apply tsum_congr
            intro i
            exact ite_eq_right (fun hi => hex ⟨i, hi⟩)
      _ = 0 := tsum_zero

private theorem good_insert_tsum_factor (μ₀ μ : Measure ℕ) {k n m : ℕ} (Q : PlaneTree → Prop)
    (i : Fin (k + 1)) :
    (∑' ts : Fin (k + 1) → PlaneTree,
      if GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧ Q (ts i) then
        rootWeight μ₀ μ (PlaneTree.node (List.ofFn ts)) else 0) =
      μ₀ {k + 1} * selectedWeight μ m Q * restWeight μ i m n := by
  rw [← (insertTreeEquiv i).tsum_eq, ENNReal.tsum_prod']
  simp only [insertTreeEquiv, Equiv.coe_fn_mk]
  simp_rw [goodFirst_insert, Fin.sum_univ_succAbove _ i]
  simp only [insertTree, finSuccEquiv'_at, finSuccEquiv'_succAbove, Option.elim]
  simp only [and_assoc]
  simp_rw [rootWeight_insert]
  have hfactor :
      (∑' d : PlaneTree, ∑' ts : Fin k → PlaneTree,
        if d.size = m ∧ RestGood i m ts ∧ d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d
        then PlaneTree.weight (fun r => μ {r}) d *
          forestProductWeight μ ts else 0) =
        selectedWeight μ m Q * restWeight μ i m n := by
    rw [selectedWeight, restWeight, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro d
    by_cases hd : d.size = m ∧ Q d
    · simp only [hd, and_self, ite_true]
      calc
        _ = ∑' ts : Fin k → PlaneTree, PlaneTree.weight (fun r => μ {r}) d *
            (if RestGood i m ts ∧ m + (∑ r, (ts r).size) + 1 = n then
              forestProductWeight μ ts else 0) := by
          apply tsum_congr
          intro ts
          by_cases hts : RestGood i m ts ∧ m + (∑ r, (ts r).size) + 1 = n <;>
            simp [hts]
        _ = _ := ENNReal.tsum_mul_left
    · rw [ite_eq_right hd]
      calc
        (∑' ts : Fin k → PlaneTree,
          if d.size = m ∧ RestGood i m ts ∧ d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d
          then PlaneTree.weight (fun r => μ {r}) d *
            forestProductWeight μ ts else 0) = ∑' _ : Fin k → PlaneTree, 0 := by
          apply tsum_congr
          intro ts
          rw [ite_eq_right]
          rintro ⟨hdm, -, -, hQ⟩
          exact hd ⟨hdm, hQ⟩
        _ = 0 := tsum_zero
        _ = 0 * ∑' ts : Fin k → PlaneTree,
          if RestGood i m ts ∧ m + (∑ r, (ts r).size) + 1 = n then
            forestProductWeight μ ts else 0 := (zero_mul _).symm
  have hterm (d : PlaneTree) (ts : Fin k → PlaneTree) :
      (if d.size = m ∧ RestGood i m ts ∧ d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d
        then μ₀ {k + 1} * (PlaneTree.weight (fun r => μ {r}) d *
          forestProductWeight μ ts) else 0) =
        μ₀ {k + 1} * (if d.size = m ∧ RestGood i m ts ∧
          d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d
        then PlaneTree.weight (fun r => μ {r}) d *
          forestProductWeight μ ts else 0) := by
    by_cases h : d.size = m ∧ RestGood i m ts ∧
        d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d <;> simp [h]
  simp_rw [hterm]
  calc
    _ = ∑' d : PlaneTree, μ₀ {k + 1} * ∑' ts : Fin k → PlaneTree,
        if d.size = m ∧ RestGood i m ts ∧ d.size + (∑ r, (ts r).size) + 1 = n ∧ Q d
        then PlaneTree.weight (fun r => μ {r}) d *
          forestProductWeight μ ts else 0 := by
      apply tsum_congr
      intro d
      exact ENNReal.tsum_mul_left
    _ = μ₀ {k + 1} * (selectedWeight μ m Q * restWeight μ i m n) := by
      rw [ENNReal.tsum_mul_left, hfactor]
    _ = _ := by rw [mul_assoc]

private theorem markedRootWeight_factor (μ₀ μ : Measure ℕ) (n m : ℕ) (hm : 0 < m)
    (Q : PlaneTree → Prop) :
    markedRootWeight μ₀ μ n m Q =
      (∑' L : ℕ, μ₀ {L} * residualWeight μ m n L) * selectedWeight μ m Q := by
  unfold markedRootWeight
  rw [← PlaneTree.equivChildren.symm.tsum_eq, ← List.equivSigmaTuple.symm.tsum_eq,
    ENNReal.tsum_sigma', ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro L
  cases L with
  | zero =>
    have hz : firstMaxSize
        (PlaneTree.equivChildren.symm ([] : List PlaneTree)) = 0 := by
      rfl
    simp [hz, hm.ne, residualWeight]
  | succ k =>
    calc
      _ = ∑' ts : Fin (k + 1) → PlaneTree, ∑' i : Fin (k + 1),
          if GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧ Q (ts i) then
            rootWeight μ₀ μ (PlaneTree.node (List.ofFn ts)) else 0 := by
        apply tsum_congr
        exact marked_eq_tsum_good μ₀ μ Q
      _ = ∑' i : Fin (k + 1), ∑' ts : Fin (k + 1) → PlaneTree,
          if GoodFirst i m ts ∧ (∑ j, (ts j).size) + 1 = n ∧ Q (ts i) then
            rootWeight μ₀ μ (PlaneTree.node (List.ofFn ts)) else 0 :=
        ENNReal.tsum_comm
      _ = μ₀ {k + 1} * residualWeight μ m n (k + 1) * selectedWeight μ m Q := by
        simp_rw [good_insert_tsum_factor]
        simp only [residualWeight, tsum_fintype, ← Finset.mul_sum]
        ac_rfl


private def markedSet (m : ℕ) (Q : PlaneTree → Prop) : Set PlaneTree :=
  {t | firstMaxSize t = m ∧ Q (firstMaxSubtree t)}

private theorem normalize_product {D R W N : ℝ≥0∞}
    (hD0 : D ≠ 0) (hDT : D ≠ ⊤) (hR0 : R ≠ 0) (hRT : R ≠ ⊤) (hWT : W ≠ ⊤) :
    (D * (R * W))⁻¹ * (D * (R * N)) = W⁻¹ * N := by
  have hRWT : R * W ≠ ⊤ := ENNReal.mul_ne_top hRT hWT
  rw [ENNReal.mul_inv (Or.inr hRWT) (Or.inl hDT)]
  rw [ENNReal.mul_inv (Or.inr hWT) (Or.inl hRT)]
  calc
    (D⁻¹ * (R⁻¹ * W⁻¹)) * (D * (R * N)) =
        (D⁻¹ * D) * (R⁻¹ * R) * (W⁻¹ * N) := by ac_rfl
    _ = W⁻¹ * N := by
      rw [ENNReal.inv_mul_cancel hD0 hDT, ENNReal.inv_mul_cancel hR0 hRT, one_mul, one_mul]

/- The conditional first-maximum law, from the setwise identities of the decoded root-modified
law `P` (normalizing factor `D`) and of the exact-size law `E` (normalizing mass `W`), by
measure extensionality on the discrete plane-tree sigma-algebra. -/
private theorem cond_firstMaxSubtree_of_setwise (μ₀ μ : Measure ℕ) {n m : ℕ} (hm : 0 < m)
    (P E : Measure PlaneTree) {D W : ℝ≥0∞} (hD0 : D ≠ 0) (hDT : D ≠ ⊤) (hWT : W ≠ ⊤)
    (hP : ∀ Q : PlaneTree → Prop, P (markedSet m Q) = D * markedRootWeight μ₀ μ n m Q)
    (hW : selectedWeight μ m (fun _ => True) = W)
    (hE : ∀ A : Set PlaneTree, E A = W⁻¹ * selectedWeight μ m (· ∈ A))
    (hpos : P {t | firstMaxSize t = m} ≠ 0) (htop : P {t | firstMaxSize t = m} ≠ ⊤) :
    (P[|{t | firstMaxSize t = m}]).map firstMaxSubtree = E := by
  have hset : {t | firstMaxSize t = m} = markedSet m (fun _ => True) := by
    ext t
    simp [markedSet]
  let R : ℝ≥0∞ := ∑' L : ℕ, μ₀ {L} * residualWeight μ m n L
  have hden : P {t | firstMaxSize t = m} = D * (R * W) := by
    rw [hset, hP, markedRootWeight_factor μ₀ μ n m hm, hW]
  have hRW0 : R * W ≠ 0 := fun h => hpos (by rw [hden, h, mul_zero])
  have hR0 : R ≠ 0 := fun h => hRW0 (by rw [h, zero_mul])
  have hRWT : R * W ≠ ⊤ := fun h => htop (by rw [hden, h, ENNReal.mul_top hD0])
  have hRT : R ≠ ⊤ := by
    intro h
    apply hRWT
    rw [h, ENNReal.top_mul (right_ne_zero_of_mul hRW0)]
  ext A hA
  rw [Measure.map_apply measurable_from_top hA, cond_apply MeasurableSet.of_discrete, hden]
  have hA' : {t | firstMaxSize t = m} ∩ firstMaxSubtree ⁻¹' A = markedSet m (· ∈ A) := by
    ext t
    simp [markedSet]
  rw [hA', hP, markedRootWeight_factor μ₀ μ n m hm, hE]
  exact normalize_product hD0 hDT hR0 hRT hWT

end

end BGW.Laminations.RootModifiedResidualWalk
