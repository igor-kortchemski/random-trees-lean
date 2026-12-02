/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
public import BGW.Skorokhod.Continuous
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferTimeChangeAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferMassAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import BGW.Tree.Excursion

/-!
# J1 comparison with the dominant graft

The black coding word of a black-rooted tree is its root step followed by the coding words of its
grafts, and the dominant graft occupies a contiguous block of black total `M`. The block time
change aligns the internal jumps of the two coding paths, moves time by at most the non-dominant
black count over the black total, and leaves a spatial error at most that count over the spatial
scale. Both bounds are dominated by the summary size `E`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem blackIncrements_eq_grafts (t : BGW.PlaneTree) :
    blackIncrements t = (((rootGraftData t).graftCount : ℤ) - 1) ::
      ((rootGraftData t).grafts.map fun g => blackIncrements g.tree).flatten := by
  rw [blackIncrements_reduceEvenDepth, reduceEvenDepth_eq_node, BGW.PlaneTree.increments_node]
  simp only [List.length_map, List.map_map, Function.comp_def, blackIncrements_reduceEvenDepth,
    RootGraftData.graftCount]

private theorem isTreeExcursion_blackIncrements (t : BGW.PlaneTree) :
    IsTreeExcursion (blackIncrements t) := by
  rw [blackIncrements_reduceEvenDepth]
  exact BGW.PlaneTree.isTreeExcursion_increments _

private theorem length_blackIncrements (t : BGW.PlaneTree) :
    (blackIncrements t).length = count ⟨t, .even⟩ .even := by
  rw [blackIncrements, List.length_map]
  exact length_evenDepthAddresses
    (⟨⟨t, .even⟩, rfl, rfl, rfl⟩ : CountCell .even (count ⟨t, .even⟩ .even)
      (count ⟨t, .even⟩ .odd))

private theorem length_flatten_grafts (L : List TwoTypeTree)
    (hL : ∀ g ∈ L, g.rootType = .even) :
    ((L.map fun g => blackIncrements g.tree).flatten).length =
      (L.map fun g => count g .even).sum := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have hg : g = ⟨g.tree, .even⟩ := TwoTypeTree.ext rfl (hL g List.mem_cons_self)
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      ih fun h hh => hL h (List.mem_cons_of_mem _ hh)]
    rw [length_blackIncrements, ← hg]

private theorem blackIncrements_leaf : blackIncrements blackLeaf = [-1] := by
  rw [blackIncrements_eq_grafts]
  simp [blackLeaf, BGW.PlaneTree.leaf, rootGraftData, rootGrafts, RootGraftData.graftCount]

/-- The first three properties of the dominant-graft comparison: node alignment, time
displacement and the uniform spatial error. -/
private theorem dominantGraft_timeChange {N A : ℕ} (t : CountCell .even N A)
    (B : ℝ) (hB : 0 < B) :
    let d := rootGraftData t.1.tree
    let E := d.whiteDegree + d.graftCount + (nonDominantCounts d).1 +
      (nonDominantCounts d).2 + 2
    let index := ((dominantGraft d).map Fin.val).getD 0
    let start := 1 + ((d.grafts.take index).map fun u => count u .even).sum
    let M := (dominantGraftCounts d).1
    ∃ σ : BGW.Skorokhod.TimeChange 1,
      (∀ k : ℕ, 0 < k → k < M → ∃ s : Set.Icc (0 : ℝ) 1,
        (s : ℝ) = ((start + k : ℕ) : ℝ) / N ∧ (σ s : ℝ) = (k : ℝ) / M) ∧
      (⨆ s, |((σ s : ℝ)) - s|) ≤ (E : ℝ) / N ∧
      (⨆ s, dist (blackResidualPath t.1.tree B s) (dominantBlackResidualPath d B (σ s))) ≤
        2 * (E : ℝ) / B := by
  intro d E index start M
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hroot : ∀ g ∈ d.grafts, g.rootType = .even := by
    intro g hg
    obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
    rfl
  have hcountN : (blackIncrements t.1.tree).length = N := by
    rw [length_blackIncrements]
    have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
    rw [htroot]
    exact t.2.2.1
  cases hj : dominantGraft d with
  | none =>
    have hg : d.grafts = [] := (dominantGraft_eq_none_iff d).mp hj
    have hM : M = 0 := by
      simp [M, dominantGraftCounts, dominantGraftTree, hj]
    have hpath : ∀ s, blackResidualPath t.1.tree B s =
        dominantBlackResidualPath d B s := by
      intro s
      have h1 : blackIncrements t.1.tree = [-1] := by
        rw [blackIncrements_eq_grafts]
        simp only [d] at hg
        simp [RootGraftData.graftCount, hg]
      have h2 : (dominantGraftTreeOrLeaf d).tree = blackLeaf := by
        simp [dominantGraftTreeOrLeaf, dominantGraftTree, hj]
      simp only [dominantBlackResidualPath, blackResidualPath, h1, h2, blackIncrements_leaf]
    refine ⟨OrderIso.refl _, fun k hk hkM => by omega, ?_, ?_⟩
    · apply ciSup_le
      intro s
      simp only [OrderIso.refl_apply, sub_self, abs_zero]
      positivity
    · apply ciSup_le
      intro s
      simp only [OrderIso.refl_apply, hpath, dist_self]
      positivity
  | some j =>
    have hdecomp : d.grafts = d.grafts.take j.1 ++ d.grafts.get j :: d.grafts.drop (j.1 + 1) := by
      change d.grafts = d.grafts.take j.1 ++ d.grafts[j.1] :: d.grafts.drop (j.1 + 1)
      rw [List.getElem_cons_drop j.isLt, List.take_append_drop]
    have hindex : index = j.1 := by simp [index, hj]
    have hMval : M = count (d.grafts.get j) .even := by
      simp [M, dominantGraftCounts, dominantGraftTree, hj]
    have hV : (nonDominantCounts d).2 = ((d.grafts.take j.1).map fun u => count u .even).sum +
        ((d.grafts.drop (j.1 + 1)).map fun u => count u .even).sum := by
      simp [nonDominantCounts, nonDominantGrafts, hj, RootGraftData.eraseGraft]
    let pre : List ℤ := ((d.graftCount : ℤ) - 1) ::
      ((d.grafts.take j.1).map fun g => blackIncrements g.tree).flatten
    let y : List ℤ := blackIncrements (d.grafts.get j).tree
    let suf : List ℤ := ((d.grafts.drop (j.1 + 1)).map fun g => blackIncrements g.tree).flatten
    have hx : blackIncrements t.1.tree = pre ++ y ++ suf := by
      rw [blackIncrements_eq_grafts]
      change (((d.graftCount : ℤ) - 1) :: (d.grafts.map fun g => blackIncrements g.tree).flatten)
        = _
      conv_lhs => rw [hdecomp]
      simp only [pre, y, suf, List.map_append, List.map_cons, List.flatten_append,
        List.flatten_cons, List.cons_append, List.append_assoc]
    have hpre : pre.length = start := by
      simp only [pre, start, List.length_cons, hindex]
      rw [length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_take hg)]
      ring
    have hylen : y.length = M := by
      rw [hMval, length_blackIncrements]
      have hgj : d.grafts.get j = ⟨(d.grafts.get j).tree, .even⟩ :=
        TwoTypeTree.ext rfl (hroot _ (List.get_mem _ _))
      rw [← hgj]
    have hsuf : suf.length = ((d.grafts.drop (j.1 + 1)).map fun u => count u .even).sum :=
      length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_drop hg)
    have hxlen : (pre ++ y ++ suf).length = N := by rw [← hx, hcountN]
    have hEge : pre.length + suf.length + 2 ≤ E := by
      have : pre.length + suf.length = 1 + (nonDominantCounts d).2 := by
        rw [hV, hsuf]
        simp only [pre, List.length_cons]
        rw [length_flatten_grafts _ fun g hg => hroot g (List.mem_of_mem_take hg)]
        ring
      have hk : d.graftCount = d.grafts.length := rfl
      have hjlt := j.isLt
      simp only [E]
      omega
    have hxe : IsTreeExcursion (pre ++ y ++ suf) := by
      rw [← hx]
      exact isTreeExcursion_blackIncrements _
    obtain ⟨σ, h1, h2, h3⟩ := exists_block_timeChange pre y suf hxe
      (isTreeExcursion_blackIncrements _) (by simp [pre]) B hB
    have hdom : (dominantGraftTreeOrLeaf d).tree = (d.grafts.get j).tree := by
      simp [dominantGraftTreeOrLeaf, dominantGraftTree, hj]
    have hNpos : (0 : ℝ) < N := by
      have h1 : 1 ≤ pre.length := by simp [pre]
      have : 0 < N := by
        rw [← hxlen, List.length_append, List.length_append]
        omega
      exact_mod_cast this
    refine ⟨σ, fun k hk hkM => ?_, ?_, ?_⟩
    · obtain ⟨s, hs1, hs2⟩ := h1 k hk (by rw [hylen]; exact hkM)
      refine ⟨s, ?_, ?_⟩
      · rw [hs1, hxlen, hpre]
      · rw [hs2, hylen]
    · apply ciSup_le
      intro s
      refine (h2 s).trans ?_
      rw [hxlen]
      apply div_le_div_of_nonneg_right _ hNnn
      exact_mod_cast (by omega : pre.length + suf.length + 1 ≤ E)
    · apply ciSup_le
      intro s
      have h := h3 s
      simp only [dominantBlackResidualPath, blackResidualPath, hdom, hx]
      refine h.trans ?_
      have hD : ((pre.length + suf.length : ℕ) : ℝ) ≤ 2 * E := by
        have h4 : ((pre.length + suf.length : ℕ) : ℝ) ≤ E := by
          exact_mod_cast (by omega : pre.length + suf.length ≤ E)
        have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
        linarith
      exact div_le_div_of_nonneg_right hD hB.le

/-- J1 consequence of the constructed graft time change; no arbitrary clock or spatial error is
assumed. -/
theorem dominantGraft_j1Dist_le {N A : ℕ} (t : CountCell .even N A)
    (B : ℝ) (hB : 0 < B) :
    BGW.Skorokhod.j1Dist (blackResidualPath t.1.tree B)
      (dominantBlackResidualPath (rootGraftData t.1.tree) B) ≤
      ((rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
        (nonDominantCounts (rootGraftData t.1.tree)).1 +
        (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 : ℕ) / (N : ℝ) +
      (2 * ((rootGraftData t.1.tree).whiteDegree + (rootGraftData t.1.tree).graftCount +
        (nonDominantCounts (rootGraftData t.1.tree)).1 +
        (nonDominantCounts (rootGraftData t.1.tree)).2 + 2) : ℕ) / B := by
  obtain ⟨σ, -, h1, h2⟩ := dominantGraft_timeChange t B hB
  refine (BGW.Skorokhod.j1Dist_le_timeChange_cost zero_le_one _ _ σ).trans ?_
  have hE0 : (0 : ℝ) ≤ ((rootGraftData t.1.tree).whiteDegree +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2 : ℕ) / (N : ℝ) := by positivity
  have hE1 : (0 : ℝ) ≤ (2 * ((rootGraftData t.1.tree).whiteDegree +
      (rootGraftData t.1.tree).graftCount + (nonDominantCounts (rootGraftData t.1.tree)).1 +
      (nonDominantCounts (rootGraftData t.1.tree)).2 + 2) : ℕ) / B := by positivity
  apply max_le
  · refine h1.trans ?_
    linarith
  · refine h2.trans ?_
    push_cast at h2 hE0 hE1 ⊢
    linarith

end BGW.Multitype.TwoType
