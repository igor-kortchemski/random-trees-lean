/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.GenerationSizeBias
public import BGW.StableTrees.LeafConditioning.Conditioning.Defs
import all BGW.Spine.GenerationSizeBias
import all BGW.StableTrees.LeafConditioning.SpineLocalLimit

/-!
# Leaf-count spine cutting

The exact-leaf-count companion of `tsum_pointedWeight_size_eq`, obtained from the same
spinal decomposition and the exact leaf-forest weights.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators
open BGW BGW.PlaneTree BGW.LocallyFinite BGW.StableTrees
open BGW.StableTrees.LeafConditioning

namespace BGW.Spine.HeightTailAux

private theorem tsum_treeVector_leaf (μ : PMF ℕ) (d q : ℕ) :
    (∑' ts : Fin d → PlaneTree,
      if ∑ i, (ts i).degreeCount 0 = q then ∏ i, weight μ (ts i) else 0) =
        leafForestWeight (fun k => μ k) d q := by
  classical
  let F : {ts : PlaneForest // ts.length = d} → ℝ≥0∞ := fun ts =>
    if forestLeafCount ts.1 = q then (ts.1.map (weight μ)).prod else 0
  let A : Set PlaneForest := {ts | ts.length = d}
  unfold leafForestWeight
  calc
    (∑' ts : Fin d → PlaneTree,
        if ∑ i, (ts i).degreeCount 0 = q then ∏ i, weight μ (ts i) else 0) =
      ∑' ts : Fin d → PlaneTree, F (treeVectorEquiv d ts) := by
      apply tsum_congr
      intro ts
      simp only [F, treeVectorEquiv, Equiv.coe_fn_mk, forestLeafCount, List.map_ofFn,
        Function.comp_apply, List.sum_ofFn, List.prod_ofFn]
    _ = ∑' ts : {ts : PlaneForest // ts.length = d}, F ts :=
      (treeVectorEquiv d).tsum_eq F
    _ = ∑' ts : PlaneForest, A.indicator
        (fun ts => if forestLeafCount ts = q then (ts.map (weight μ)).prod else 0) ts :=
      (@tsum_subtype ℝ≥0∞ PlaneForest _ _ A
        (fun ts => if forestLeafCount ts = q then (ts.map (weight μ)).prod else 0))
    _ = ∑' ts : PlaneForest,
        if ts.length = d ∧ forestLeafCount ts = q then (ts.map (weight μ)).prod else 0 := by
      apply tsum_congr
      intro ts
      by_cases hd : ts.length = d <;> simp [A, Set.indicator, hd]

private theorem tsum_offSpine_leaf (μ : PMF ℕ) (g q : ℕ) (d : Fin g → ℕ) :
    (∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
        ∏ i, ∏ j : Fin (d i), weight μ (off i j) else 0) =
      leafForestWeight (fun k => μ k) (∑ i, d i) q := by
  rw [tsum_family_size g q (fun i => Fin (d i) → PlaneTree)
    (fun i off => ∑ j : Fin (d i), (off j).degreeCount 0)
    (fun i off => ∏ j : Fin (d i), weight μ (off j))]
  simp_rw [tsum_treeVector_leaf]
  exact leafForestWeight_vec (fun k => μ k) d q

end BGW.Spine.HeightTailAux

namespace BGW.Spine

private theorem degreeCount_spineTree (c : List SpineData) :
    (spineTree c).degreeCount 0 = 1 +
      (c.map fun z => ∑ j, (z.2.2 j).degreeCount 0).sum := by
  induction c with
  | nil => rfl
  | cons z c ih =>
      rw [spineTree, plane_degreeCount_zero_node_list]
      simp only [List.length_ofFn, List.map_ofFn, List.sum_ofFn]
      rw [Fin.sum_univ_succAbove _ z.2.1]
      simp only [Function.comp_apply, spineStepChildren, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      have hz : z.1 + 1 ≠ 0 := by omega
      rw [ite_eq_right hz, zero_add, ih]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem tsum_index_offSpine_leaf (μ : PMF ℕ) (g q : ℕ) (d : Fin g → ℕ)
    (A B : ℝ≥0∞) :
    (∑' _i : ∀ i, Fin (d i + 1), ∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
        A * (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0) =
      A * ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) *
        (leafForestWeight (fun k => μ k) (∑ i, d i) q * B)) := by
  classical
  have hinner : (∑' off : ∀ i, Fin (d i) → PlaneTree,
      if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
        A * (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0) =
      A * (leafForestWeight (fun k => μ k) (∑ i, d i) q * B) := by
    rw [← HeightTailAux.tsum_offSpine_leaf μ g q d]
    calc
      _ = A * ∑' off : ∀ i, Fin (d i) → PlaneTree,
          if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
            (∏ i, ∏ j : Fin (d i), weight μ (off i j)) * B else 0 := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro off
        by_cases h : ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q <;>
          simp [h, mul_assoc]
      _ = A * ((∑' off : ∀ i, Fin (d i) → PlaneTree,
          if ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q then
            ∏ i, ∏ j : Fin (d i), weight μ (off i j) else 0) * B) := by
        apply congrArg (A * ·)
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro off
        by_cases h : ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = q <;> simp [h]
  simp_rw [hinner]
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_prod]
  ac_rfl

/-- Leaf-count spine/forest decomposition at every depth and every leaf count,
including `g = r = 0`. The distinguished leaf supplies the final `+ 1` in the
leaf count and its offspring mass is omitted by `pointedWeight`. This is the
leaf-count counterpart of `tsum_pointedWeight_size_eq`, using `psi` instead of
`forestWeight`; the empty forest has mass one at `g = r = 0`.

Source: [CurienHaasKortchemski2015], the spine-cutting route to `lem:height`.
Proof reference: the exact-size cutting identity `tsum_pointedWeight_size_eq`. -/
theorem tsum_pointedWeight_leafCount_eq (μ : PMF ℕ) (hμ : IsCritical μ)
    (g r : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' p : LeafPointedAtHeight g,
      if p.1.1.degreeCount 0 = r + 1 then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) =
      ∑' j : ℕ, spineBranchingLaw μ hμ g {j} * psi μ r j * f j := by
  classical
  have hleft : (∑' p : LeafPointedAtHeight g,
      if p.1.1.degreeCount 0 = r + 1 then
        pointedWeight μ p.1.1 p.1.2 * f (branchingOff p.1.1 p.1.2) else 0) =
      ∑' d : Fin g → ℕ, (∏ i, μ (d i + 1)) *
        ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) *
          (leafForestWeight (fun k => μ k) (∑ i, d i) r * f (∑ i, d i))) := by
    rw [← (pointedDepEquiv g).tsum_eq]
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro d
    simp_rw [pointedDepEquiv_tree, pointedDepEquiv_address]
    refine (@ENNReal.tsum_prod (∀ i, Fin (d i + 1)) (∀ i, Fin (d i) → PlaneTree)
      (fun i off => if
        (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData))).degreeCount 0 = r + 1
      then pointedWeight μ (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData)))
          (spineAddress (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData))) *
          f (branchingOff (spineTree (List.ofFn fun k => (⟨d k, i k, off k⟩ : SpineData)))
            (spineAddress (List.ofFn fun k =>
              (⟨d k, i k, off k⟩ : SpineData)))) else 0)).trans ?_
    simp_rw [degreeCount_spineTree, branchingOff_spineTree, pointedWeight_spineTree]
    simp only [List.map_ofFn, List.sum_ofFn, List.prod_ofFn, Function.comp_apply]
    simp_rw [Finset.prod_mul_distrib]
    have hq : ∀ off : ∀ i, Fin (d i) → PlaneTree,
        (1 + ∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = r + 1) ↔
          (∑ i, ∑ j : Fin (d i), (off i j).degreeCount 0 = r) := by
      intro off
      omega
    simp_rw [hq]
    exact tsum_index_offSpine_leaf μ g r d (∏ i, μ (d i + 1)) (f (∑ i, d i))
  have hright : (∑' m : ℕ, spineBranchingLaw μ hμ g {m} * psi μ r m * f m) =
      ∑' d : Fin g → ℕ, (∏ i, μ (d i + 1)) *
        ((∏ i, (d i + 1 : ℕ) : ℝ≥0∞) *
          (leafForestWeight (fun k => μ k) (∑ i, d i) r * f (∑ i, d i))) := by
    simp_rw [psi_eq_leafForestWeight, spineBranchingLaw_singleton]
    calc
      _ = ∑' m : ℕ, ∑' x : Fin g → ℕ,
        (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
          leafForestWeight (fun k => μ k) m r * f m := by
        apply tsum_congr
        intro m
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
      _ = ∑' x : Fin g → ℕ, ∑' m : ℕ,
        (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
          leafForestWeight (fun k => μ k) m r * f m := ENNReal.tsum_comm
      _ = _ := by
        let F : (Fin g → ℕ) → ℝ≥0∞ := fun x =>
          (∏ i, ((x i : ℝ≥0∞) * μ (x i))) *
          leafForestWeight (fun k => μ k) (∑ i, (x i - 1)) r * f (∑ i, (x i - 1))
        have hx (x : Fin g → ℕ) : (∑' m : ℕ,
            (if ∑ i, (x i - 1) = m then ∏ i, ((x i : ℝ≥0∞) * μ (x i)) else 0) *
              leafForestWeight (fun k => μ k) m r * f m) = F x := by
          rw [tsum_eq_single (∑ i, (x i - 1))]
          · simp [F]
          · intro m hm
            rw [ite_eq_right (Ne.symm hm), zero_mul, zero_mul]
        simp_rw [hx]
        have hpos : Function.Injective (fun d : Fin g → ℕ => fun i => d i + 1) := by
          intro d₁ d₂ hd
          funext i
          have hi := congrFun hd i
          exact Nat.succ.inj (by simpa using hi)
        have hrange : Function.support F ⊆
            Set.range (fun d : Fin g → ℕ => fun i => d i + 1) := by
          intro x hx
          by_cases h : ∀ i, 1 ≤ x i
          · exact ⟨fun i => x i - 1, funext fun i => by dsimp; have := h i; omega⟩
          · push Not at h
            obtain ⟨i, hi⟩ := h
            have hxi : x i = 0 := by omega
            exfalso
            apply hx
            simp only [F]
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi]), zero_mul, zero_mul]
        rw [← hpos.tsum_eq hrange]
        apply tsum_congr
        intro d
        simp only [F, Nat.add_sub_cancel, Finset.prod_mul_distrib]
        ac_rfl
  exact hleft.trans hright.symm

end BGW.Spine
