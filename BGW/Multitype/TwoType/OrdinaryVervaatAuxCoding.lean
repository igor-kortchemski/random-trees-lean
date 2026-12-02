/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Multitype.TwoType.JointBridgeLimit
import all BGW.Skorokhod.VervaatStep
import all BGW.Multitype.TwoType.ExceptionalRootTransferExcursionAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPacketAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux

/-! The packet cycle calculation for the ordinary two-type Vervaat transfer. -/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

open BGW.Skorokhod BGW.Probability.BridgeConvergence

private noncomputable def ordinaryVervaatRotateWord (y : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  y.rotate (vervaatIndex (y.map pairCode))

private theorem ordinaryVervaat_bridgeCode {N A : ℕ} (hN : 0 < N) {y : List (ℕ × ℕ)}
    (hy : y ∈ allPairWordSet N A (N - 1)) : y.map pairCode ∈ bridgeWords N := by
  refine ⟨by simpa using hy.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    unfold pairCode
    omega
  · have hs := sum_map_pairCode y
    have hl := hy.1
    have hb := hy.2.2
    omega

private theorem ordinaryVervaatRotateWord_rotate {N A : ℕ} (hN : 0 < N) {y : List (ℕ × ℕ)}
    (hy : y ∈ allPairWordSet N A (N - 1)) (i : ℕ) :
    ordinaryVervaatRotateWord (y.rotate i) = ordinaryVervaatRotateWord y := by
  have hx := ordinaryVervaat_bridgeCode hN hy
  have hx' : (y.map pairCode).rotate i ∈ bridgeWords N :=
    ⟨by simpa using hx.1, fun a ha => hx.2.1 a (List.mem_rotate.mp ha),
      (List.rotate_perm _ _).sum_eq.trans hx.2.2⟩
  have hu := exists_unique_rotate_isTreeExcursion hx
  have hgood := isTreeExcursion_rotate_vervaatIndex hx'
  rw [List.rotate_rotate] at hgood
  have hmod : (i + vervaatIndex ((y.map pairCode).rotate i)) % N =
      vervaatIndex (y.map pairCode) % N := by
    apply hu.unique
    · exact ⟨Nat.mod_lt _ hN, by simpa only [← hx.1, List.rotate_mod] using hgood⟩
    · exact ⟨Nat.mod_lt _ hN, by
        simpa only [← hx.1, List.rotate_mod] using isTreeExcursion_rotate_vervaatIndex hx⟩
  rw [ordinaryVervaatRotateWord, ordinaryVervaatRotateWord, List.map_rotate, List.rotate_rotate]
  calc
    _ = y.rotate ((i + vervaatIndex ((y.map pairCode).rotate i)) % y.length) :=
      (List.rotate_mod _ _).symm
    _ = y.rotate (vervaatIndex (y.map pairCode) % y.length) := by rw [hy.1, hmod]
    _ = _ := List.rotate_mod _ _

private theorem ordinaryVervaat_index_of_forestCode {r : List ℤ}
    (hr : IsForestCode 1 r) : vervaatIndex r = r.length := by
  have hs : r.sum = -1 := by simpa using hr.2.1
  have hlen : 0 < r.length := by
    by_contra! h
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [he] at hs
  obtain ⟨_, hi, hm⟩ := vervaatIndex_spec r hlen
  by_contra hn
  have h := hm _ hlen le_rfl
  rw [List.take_length, hs] at h
  have hh := hr.2.2 _ (lt_of_le_of_ne hi hn)
  omega

private theorem ordinaryVervaatRotateWord_eq_self {y : List (ℕ × ℕ)}
    (hy : IsForestCode 1 (y.map pairCode)) : ordinaryVervaatRotateWord y = y := by
  simp [ordinaryVervaatRotateWord, ordinaryVervaat_index_of_forestCode hy]

private theorem ordinaryVervaat_pairWordSet_eq (N A : ℕ) :
    {y | y ∈ allPairWordSet N A (N - 1) ∧ IsForestCode 1 (y.map pairCode)} =
      pairWordSet 1 N A := by
  ext y
  constructor
  · rintro ⟨⟨hl, ha, -⟩, hc⟩
    exact ⟨hc, hl, ha⟩
  · rintro ⟨hc, hl, ha⟩
    refine ⟨⟨hl, ha, ?_⟩, hc⟩
    have hs := sum_map_pairCode y
    have hb := hc.2.1
    omega

private theorem ordinaryVervaat_tree_mem_wordSet {N A : ℕ} (t : CountCell .even N A) :
    whitePackets t.1.tree ∈ pairWordSet 1 N A := by
  obtain ⟨⟨tr, r⟩, hr, hN, hA⟩ := t
  dsimp only at hr
  subst r
  rw [whitePackets_eq]
  refine ⟨isForestCode_one_evenPackets tr, ?_, ?_⟩
  · rw [List.length_map, ← count_even_packets]
    exact hN
  · rw [List.map_map]
    change ((evenPackets tr).map List.length).sum = A
    rwa [← count_odd_packets]

private theorem ordinaryVervaat_sum_trees (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (S : Set (List (ℕ × ℕ))) :
    (∑' t : CountCell .even N A, S.indicator
        (fun _ => (twoTypeWeight w t.1 : ℝ≥0∞)) (whitePackets t.1.tree)) =
      ∑' y, (pairWordSet 1 N A ∩ S).indicator
        (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod) y := by
  rw [← tsum_tree_eq_tsum_pairs _ _ (fun y hy => hy.1.1)]
  have hinj : Function.Injective (fun t : CountCell .even N A => t.1.tree) := by
    intro t t' h
    exact Subtype.ext (TwoTypeTree.ext h (t.2.1.trans t'.2.1.symm))
  rw [pk_tsum_indicator_comp _ hinj _ ?_]
  · refine tsum_congr fun t => ?_
    have ht := ordinaryVervaat_tree_mem_wordSet t
    have hwt : twoTypeWeight w t.1 = ((evenPackets t.1.tree).map (packetWeight w)).prod :=
      (show (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 from
        TwoTypeTree.ext rfl t.2.1.symm) ▸ twoTypeWeight_packets w t.1.tree
    by_cases hs : whitePackets t.1.tree ∈ S
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show t.1.tree ∈
        {t | (evenPackets t).map packetPair ∈ pairWordSet 1 N A ∩ S} from by
          rw [Set.mem_ofPred_eq, ← whitePackets_eq]
          exact ⟨ht, hs⟩), hwt]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show t.1.tree ∉
        {t | (evenPackets t).map packetPair ∈ pairWordSet 1 N A ∩ S} from fun h =>
          hs (by rw [whitePackets_eq]; exact h.2))]
  · rintro t ⟨⟨-, hlen, hsum⟩, -⟩
    refine ⟨⟨⟨t, .even⟩, rfl, ?_, ?_⟩, rfl⟩
    · rwa [count_even_packets, ← List.length_map (f := packetPair)]
    · rw [count_odd_packets, ← hsum, List.map_map]
      rfl

private theorem ordinaryVervaat_sum_bridges (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (S : Set (List (ℕ × ℕ))) :
    (∑' p : TwoCoordinateBridge N A (N - 1),
      S.indicator (fun _ => (twoCoordinateWeight w p : ℝ≥0∞)) (List.ofFn p.1)) =
      ∑' y, (allPairWordSet N A (N - 1) ∩ S).indicator
        (fun y => (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod) y := by
  have hinj : Function.Injective (fun p : TwoCoordinateBridge N A (N - 1) => List.ofFn p.1) :=
    fun p q h => Subtype.ext (List.ofFn_injective h)
  rw [pk_tsum_indicator_comp _ hinj _ ?_]
  · refine tsum_congr fun p => ?_
    have hp : List.ofFn p.1 ∈ allPairWordSet N A (N - 1) := by
      refine ⟨List.length_ofFn, ?_, ?_⟩
      · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using p.2.1
      · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using p.2.2
    by_cases hs : List.ofFn p.1 ∈ S
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show List.ofFn p.1 ∈
          allPairWordSet N A (N - 1) ∩ S from ⟨hp, hs⟩)]
      simp [List.map_ofFn, List.prod_ofFn, twoCoordinateWeight, Function.comp_def]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun h => hs h.2)]
  · rintro y ⟨⟨rfl, ha, hb⟩, -⟩
    refine ⟨⟨fun i => y[i.1], ?_, ?_⟩, List.ofFn_getElem⟩
    · rw [← ha, ← List.sum_ofFn, List.ofFn_getElem_eq_map y Prod.fst]
    · rw [← hb, ← List.sum_ofFn, List.ofFn_getElem_eq_map y Prod.snd]

private theorem ordinaryVervaat_rotation_weighted (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) (hN : 0 < N)
    (S : Set (List (ℕ × ℕ))) :
    (N : ℝ≥0∞) * (∑' t : CountCell .even N A,
      S.indicator (fun _ => (twoTypeWeight w t.1 : ℝ≥0∞)) (whitePackets t.1.tree)) =
    ∑' p : TwoCoordinateBridge N A (N - 1),
      (ordinaryVervaatRotateWord ⁻¹' S).indicator (fun _ => (twoCoordinateWeight w p : ℝ≥0∞))
        (List.ofFn p.1) := by
  let W (y : List (ℕ × ℕ)) := (y.map fun p => (twoCoordinateStepWeight w p : ℝ≥0∞)).prod
  let Y := allPairWordSet N A (N - 1)
  let F := (ordinaryVervaatRotateWord ⁻¹' S).indicator W
  have hrot (y : List (ℕ × ℕ)) (hy : y ∈ Y) (i : ℕ) : y.rotate i ∈ Y :=
    ⟨by simpa using hy.1,
      by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hy.2.1,
      by rw [List.map_rotate, (List.rotate_perm _ _).sum_eq]; exact hy.2.2⟩
  have hF (y : List (ℕ × ℕ)) (i : ℕ) : (Y.indicator F) (y.rotate i) = Y.indicator F y := by
    by_cases hy : y ∈ Y
    · rw [Set.indicator_of_mem (hrot y hy i), Set.indicator_of_mem hy]
      have hw : W (y.rotate i) = W y := by
        dsimp [W]
        rw [List.map_rotate, (List.rotate_perm _ _).prod_eq]
      have hmem : y.rotate i ∈ ordinaryVervaatRotateWord ⁻¹' S ↔ y ∈ ordinaryVervaatRotateWord ⁻¹' S := by
        simp only [Set.mem_preimage, ordinaryVervaatRotateWord_rotate hN hy i]
      dsimp only [F]
      by_cases hyS : y ∈ ordinaryVervaatRotateWord ⁻¹' S
      · rw [Set.indicator_of_mem (hmem.mpr hyS), Set.indicator_of_mem hyS, hw]
      · rw [Set.indicator_of_notMem (mt hmem.mp hyS), Set.indicator_of_notMem hyS]
    · refine (Set.indicator_of_notMem ?_ _).trans (Set.indicator_of_notMem hy _).symm
      intro hr
      apply hy
      refine ⟨by simpa using hr.1, ?_, ?_⟩
      · have hh := hr.2.1
        simpa only [List.map_rotate, (List.rotate_perm _ _).sum_eq] using hh
      · have hh := hr.2.2
        simpa only [List.map_rotate, (List.rotate_perm _ _).sum_eq] using hh
  have h := pk_cycle pairCode (fun p => by unfold pairCode; omega) Y N 1 le_rfl
    (fun y hy => ⟨hy.1, by simpa using (ordinaryVervaat_bridgeCode hN hy).2.2⟩) hrot _ hF
  change (N : ℝ≥0∞) * (∑' y, {y | y ∈ allPairWordSet N A (N - 1) ∧
    IsForestCode 1 (y.map pairCode)}.indicator (Y.indicator F) y) =
      ((1 : ℕ) : ℝ≥0∞) * ∑' y, Y.indicator (Y.indicator F) y at h
  rw [ordinaryVervaat_pairWordSet_eq N A, Nat.cast_one, one_mul, Set.indicator_indicator Y Y F,
    Set.inter_self] at h
  have hleft : (pairWordSet 1 N A).indicator (Y.indicator F) =
      (pairWordSet 1 N A ∩ S).indicator W := by
    rw [← Set.indicator_indicator]
    funext y
    by_cases hy : y ∈ pairWordSet 1 N A
    · have hyY : y ∈ Y := by
        have hr := hy
        rw [← ordinaryVervaat_pairWordSet_eq N A] at hr
        exact hr.1
      simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hyY]
      have he : y ∈ ordinaryVervaatRotateWord ⁻¹' S ↔ y ∈ S := by
        simp only [Set.mem_preimage, ordinaryVervaatRotateWord_eq_self hy.1]
      unfold F
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem (he.mpr hyS), Set.indicator_of_mem hyS]
      · rw [Set.indicator_of_notMem (mt he.mp hyS), Set.indicator_of_notMem hyS]
    · simp only [Set.indicator_of_notMem hy]
  rw [ordinaryVervaat_sum_trees, ordinaryVervaat_sum_bridges]
  change (N : ℝ≥0∞) * (∑' y, (pairWordSet 1 N A ∩ S).indicator W y) =
    ∑' y, (Y ∩ ordinaryVervaatRotateWord ⁻¹' S).indicator W y
  rw [← hleft, ← Set.indicator_indicator Y (ordinaryVervaatRotateWord ⁻¹' S) W]
  exact h

private theorem ordinaryVervaat_wordLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) (hN : 0 < N)
    (hc : 0 < countNormalizer w .even N A)
    (hb : 0 < twoCoordinateNormalizer w N A (N - 1))
    (hnorm : (N : ℝ≥0) * countNormalizer w .even N A =
      twoCoordinateNormalizer w N A (N - 1)) (S : Set (List (ℕ × ℕ))) :
    (countPMF w .even N A hc).toOuterMeasure {t | whitePackets t.1.tree ∈ S} =
    (twoCoordinateLaw w N A (N - 1) hb).toOuterMeasure
      {p | ordinaryVervaatRotateWord (List.ofFn p.1) ∈ S} := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have ht (t : CountCell .even N A) :
      {t | whitePackets t.1.tree ∈ S}.indicator (countPMF w .even N A hc) t =
        S.indicator (fun _ => (twoTypeWeight w t.1 : ℝ≥0∞)) (whitePackets t.1.tree) *
          (countNormalizer w .even N A : ℝ≥0∞)⁻¹ := by
    by_cases h : whitePackets t.1.tree ∈ S <;>
      simp [h, countPMF_apply, div_eq_mul_inv]
  have hp (p : TwoCoordinateBridge N A (N - 1)) :
      {p | ordinaryVervaatRotateWord (List.ofFn p.1) ∈ S}.indicator
          (twoCoordinateLaw w N A (N - 1) hb) p =
        (ordinaryVervaatRotateWord ⁻¹' S).indicator (fun _ => (twoCoordinateWeight w p : ℝ≥0∞))
          (List.ofFn p.1) * (twoCoordinateNormalizer w N A (N - 1) : ℝ≥0∞)⁻¹ := by
    by_cases h : ordinaryVervaatRotateWord (List.ofFn p.1) ∈ S <;>
      simp [h, div_eq_mul_inv]
  simp_rw [ht, hp, ENNReal.tsum_mul_right]
  rw [← ordinaryVervaat_rotation_weighted w N A hN S, ← hnorm, ENNReal.coe_mul, ENNReal.coe_natCast,
    ← div_eq_mul_inv, ← div_eq_mul_inv]
  exact (ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hN.ne')
    (ENNReal.natCast_ne_top N)).symm

private noncomputable def ordinaryVervaatWordPaths (Dcirc : ℝ) (A : ℕ)
    (y : List (ℕ × ℕ)) : D 1 (ℝ × ℝ) :=
  pairedPath (stepPath (y.map pairCode) Dcirc)
    (stepPath (y.map fun p => (p.1 : ℤ)) A)

private theorem ordinaryVervaat_treeWordPaths (t : BGW.PlaneTree) (Dcirc : ℝ) (A : ℕ) :
    ordinaryVervaatWordPaths Dcirc A (whitePackets t) =
      pairedPath (blackResidualPath t Dcirc) (whiteChildPrefixClock t A) := by
  simp only [ordinaryVervaatWordPaths, whitePackets, blackResidualPath, blackIncrements,
    whiteChildPrefixClock, List.map_map]
  rfl

private theorem ordinaryVervaat_blackIncrements_forestCode (t : BGW.PlaneTree) :
    IsForestCode 1 (blackIncrements t) := by
  have he : (whitePackets t).map pairCode = blackIncrements t := by
    simp only [whitePackets, blackIncrements, List.map_map]
    rfl
  rw [← he, whitePackets_eq]
  exact isForestCode_one_evenPackets t

private theorem ordinaryVervaat_blackResidual_vervaat (t : BGW.PlaneTree) (D : ℝ) (hD : 0 < D) :
    vervaatD (blackResidualPath t D) = blackResidualPath t D := by
  have hc := ordinaryVervaat_blackIncrements_forestCode t
  have hl : 1 ≤ (blackIncrements t).length := by
    by_contra! h
    have he := List.length_eq_zero_iff.mp (show (blackIncrements t).length = 0 by omega)
    have hs := hc.2.1
    simp [he] at hs
  unfold blackResidualPath
  have hs : (blackIncrements t).sum < 0 := by
    have h := hc.2.1
    omega
  rw [vervaatD_stepPath ⟨(blackIncrements t).length, hl, le_rfl, by simpa using hs⟩ hD,
    ordinaryVervaat_index_of_forestCode hc, List.rotate_length]

private theorem ordinaryVervaat_bridgeWord {N A B : ℕ} (p : TwoCoordinateBridge N A B) :
    List.ofFn p.1 = (List.range N).map (fun i =>
      (extendIncrements (fun k => (p.val k).1) i,
        extendIncrements (fun k => (p.val k).2) i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < N := by simpa using hi
  simp [extendIncrements, h]

private theorem ordinaryVervaat_rotatedWordPaths {N A B : ℕ}
    (p : TwoCoordinateBridge N A B) (Dcirc : ℝ) (K : ℕ) :
    let x : ℕ → ℕ × ℕ := fun i =>
      (extendIncrements (fun k => (p.val k).1) i,
        extendIncrements (fun k => (p.val k).2) i)
    let r := (List.range N).map (fun i => ((x i).2 : ℤ) - 1)
    let h := (List.range N).map (fun i => ((x i).1 : ℤ))
    ordinaryVervaatWordPaths Dcirc K (ordinaryVervaatRotateWord (List.ofFn p.1)) =
      pairedPath (stepPath (r.rotate (vervaatIndex r)) Dcirc)
        (stepPath (h.rotate (vervaatIndex r)) K) := by
  simp only [ordinaryVervaatWordPaths, ordinaryVervaatRotateWord, List.map_rotate, ordinaryVervaat_bridgeWord, List.map_map]
  rfl

private theorem ordinaryVervaat_bridgeResidual_sum {N A : ℕ} (hN : 0 < N)
    (p : TwoCoordinateBridge N A (N - 1)) :
    ((List.range N).map fun i =>
      ((extendIncrements (fun k => (p.val k).2) i : ℕ) : ℤ) - 1).sum = -1 := by
  have hy : List.ofFn p.1 ∈ allPairWordSet N A (N - 1) := by
    refine ⟨List.length_ofFn, ?_, ?_⟩
    · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using p.2.1
    · simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using p.2.2
  have hs := (ordinaryVervaat_bridgeCode hN hy).2.2
  rw [ordinaryVervaat_bridgeWord, List.map_map] at hs
  exact hs

private theorem ordinaryVervaat_index_le {x : List ℤ} (hx : 0 < x.length) :
    vervaatIndex x ≤ x.length :=
  (vervaatIndex_spec x hx).2.1

private theorem ordinaryVervaat_bridgeClock_sum {N A B : ℕ} (p : TwoCoordinateBridge N A B) :
    ((List.range N).map fun i => ((extendIncrements (fun k => (p.val k).1) i : ℕ) : ℤ)).sum =
      (A : ℤ) := by
  have h := p.2.1
  have he : ((List.ofFn p.1).map Prod.fst).sum = A := by
    simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h
  have hc := congrArg (fun n : ℕ => (n : ℤ)) he
  rw [Nat.cast_list_sum] at hc
  rw [ordinaryVervaat_bridgeWord, List.map_map, List.map_map] at hc
  exact hc

end BGW.Multitype.TwoType
