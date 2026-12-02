/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferForestAux

import all BGW.Multitype.TwoType.ExceptionalRootTransferForestAux
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Exact conditional laws of the root grafts

Root data on a shifted count cell split into a composition of the grafts among the white root
children and an ordered black forest. Given the white degree and the number of grafts, the forest
has the ordinary ordered-forest law. Given the white-first summary, the first dominant graft has
the ordinary law on its own count cell, and the summary atom factors through the selected forest
weight.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Black-rooted graft lists with prescribed aggregate black and white counts. -/
private def GraftListValid (M K : ℕ) (L : List TwoTypeTree) : Prop :=
  (∀ t ∈ L, t.rootType = .even) ∧ (L.map fun t => count t .even).sum = M ∧
    (L.map fun t => count t .odd).sum = K

/-- Validity of root data on the shifted `(N,A)` count cell. -/
private def ValidRootData (N A : ℕ) (d : RootGraftData) : Prop :=
  d.Realizable ∧ 1 + d.blackCount = N ∧ d.whiteDegree + d.whiteCount = A

private theorem validRootData_rootGraftData {N A : ℕ} (t : CountCell .even N A) :
    ValidRootData N A (rootGraftData t.1.tree) := by
  have htroot : (⟨t.1.tree, .even⟩ : TwoTypeTree) = t.1 := TwoTypeTree.ext rfl t.2.1.symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (t.1.tree.children.map fun u => u.children.length).sum =
      (rootGrafts t.1.tree).length
    simp only [rootGrafts, List.length_flatMap, List.length_map]
  · intro u hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    rfl
  · rw [← count_even_rootGraftData, htroot]
    exact t.2.2.1
  · rw [← count_odd_rootGraftData, htroot]
    exact t.2.2.2

open scoped Classical in
private theorem shiftedRootDataLaw_apply_valid (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (d : RootGraftData) :
    shiftedRootDataLaw w N A h d =
      if ValidRootData N A d then (rootGraftDataWeight w d : ℝ≥0∞) /
        (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A :
          ℝ≥0∞)
      else 0 := by
  rw [rootGraftData_law]
  by_cases hv : ValidRootData N A d
  · rw [ite_eq_left hv]
    obtain ⟨hreal, hN, hA⟩ := hv
    obtain ⟨t0, ht0, huniq⟩ := (rootGraftData_realizable_iff d).1 hreal
    have hc0 : count ⟨t0, .even⟩ .even = N ∧ count ⟨t0, .even⟩ .odd = A := by
      rw [count_even_rootGraftData, count_odd_rootGraftData, ht0]
      exact ⟨hN, hA⟩
    let c0 : CountCell .even N A := ⟨⟨t0, .even⟩, rfl, hc0.1, hc0.2⟩
    congr 2
    rw [Finset.sum_eq_single c0]
    · exact ite_eq_left ht0
    · intro t _ hne
      rw [ite_eq_right]
      intro htd
      apply hne
      apply Subtype.ext
      exact TwoTypeTree.ext (huniq _ htd) t.2.1
    · intro hc
      exact absurd (Finset.mem_univ c0) hc
  · rw [ite_eq_right hv, Finset.sum_eq_zero, ENNReal.coe_zero, ENNReal.zero_div]
    intro t _
    rw [ite_eq_right]
    intro htd
    exact hv (htd ▸ validRootData_rootGraftData t)

/-- Root data are pairs of white-degree and graft lists. -/
private def rootGraftDataEquiv : List ℕ × List TwoTypeTree ≃ RootGraftData where
  toFun p := ⟨p.1, p.2⟩
  invFun d := (d.whiteDegrees, d.grafts)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tsum_rootGraftData (g : RootGraftData → ℝ≥0∞) :
    ∑' d, g d = ∑' (D : List ℕ) (L : List TwoTypeTree), g ⟨D, L⟩ := by
  rw [← rootGraftDataEquiv.tsum_eq g, ENNReal.tsum_prod']
  rfl

private theorem ite_ite_eq_mul_div {α β : Type*} {A1 A2 B0 : Prop} {_ : Decidable A1}
    {_ : Decidable A2} {_ : Decidable B0} (S1 : Set α) (S2 : Set β) (x1 : α) (x2 : β)
    (φ : α → ℝ≥0∞) (ψ : β → ℝ≥0∞) (v Z : ℝ≥0∞)
    (hiff : (A1 ∧ A2) ↔ (B0 ∧ x1 ∈ S1 ∧ x2 ∈ S2))
    (hv : B0 → x1 ∈ S1 → x2 ∈ S2 → v = φ x1 * ψ x2 / Z) :
    (if A1 then (if A2 then v else 0) else 0) =
      (if B0 then 1 else 0) * (S1.indicator φ x1 * S2.indicator ψ x2) / Z := by
  by_cases hA : A1 ∧ A2
  · obtain ⟨h0, h1, h2⟩ := hiff.1 hA
    rw [ite_eq_left hA.1, ite_eq_left hA.2, ite_eq_left h0, Set.indicator_of_mem h1,
      Set.indicator_of_mem h2, one_mul, hv h0 h1 h2]
  · have hB : ¬(B0 ∧ x1 ∈ S1 ∧ x2 ∈ S2) := fun hB => hA (hiff.2 hB)
    have hl : (if A1 then (if A2 then v else 0) else 0) = 0 := by
      by_cases h1 : A1
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hA ⟨h1, h2⟩]
      · rw [ite_eq_right h1]
    rw [hl]
    by_cases h0 : B0
    · by_cases h1 : x1 ∈ S1
      · rw [ite_eq_left h0, Set.indicator_of_mem h1,
          Set.indicator_of_notMem fun h2 => hB ⟨h0, h1, h2⟩, mul_zero, mul_zero,
          ENNReal.zero_div]
      · rw [Set.indicator_of_notMem h1, zero_mul, mul_zero, ENNReal.zero_div]
    · rw [ite_eq_right h0, zero_mul, ENNReal.zero_div]

private theorem tsum_indicator_eq_tsum {X Y : Type*} (κ : X → Y)
    (hκ : Function.Injective κ) (S : Set Y) (hS : ∀ y ∈ S, ∃ x, κ x = y)
    (hS' : ∀ x, κ x ∈ S) (g : Y → ℝ≥0∞) :
    ∑' y, S.indicator g y = ∑' x, g (κ x) := by
  have hsupp : Function.support (S.indicator g) ⊆ Set.range κ := by
    intro y hy
    by_cases hyS : y ∈ S
    · obtain ⟨x, rfl⟩ := hS y hyS
      exact ⟨x, rfl⟩
    · exact absurd (Set.indicator_of_notMem hyS g) hy
  rw [← hκ.tsum_eq hsupp]
  exact tsum_congr fun x => Set.indicator_of_mem (hS' x) g

private theorem tsum_bridgeList (φ : ℕ → ℝ≥0) (a b : ℕ) :
    ∑' D : List ℕ, {D : List ℕ | D.length = a ∧ D.sum = b}.indicator
        (fun D => ((D.map φ).prod : ℝ≥0∞)) D =
      (BGW.Probability.WeightedBridge.normalizer φ a b : ℝ≥0∞) := by
  have hinj : Function.Injective
      (fun p : BGW.Probability.WeightedBridge.Bridge a b => List.ofFn p.1) := by
    intro p q hpq
    exact Subtype.ext (List.ofFn_injective hpq)
  have hS : ∀ D ∈ {D : List ℕ | D.length = a ∧ D.sum = b},
      ∃ p : BGW.Probability.WeightedBridge.Bridge a b, List.ofFn p.1 = D := by
    rintro D ⟨rfl, hD⟩
    refine ⟨⟨fun i => D[i.1], ?_⟩, List.ofFn_getElem⟩
    rw [← List.sum_ofFn, List.ofFn_getElem]
    exact hD
  have hS' : ∀ p : BGW.Probability.WeightedBridge.Bridge a b,
      List.ofFn p.1 ∈ {D : List ℕ | D.length = a ∧ D.sum = b} :=
    fun p => ⟨List.length_ofFn, by rw [List.sum_ofFn]; exact p.2⟩
  rw [tsum_indicator_eq_tsum _ hinj _ hS hS', tsum_fintype,
    BGW.Probability.WeightedBridge.normalizer, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private theorem toList_length {b M K : ℕ} (f : OrderedBlackForest b M K) :
    f.toList.length = b := by
  simp [OrderedBlackForest.toList]

private theorem toList_valid {b M K : ℕ} (f : OrderedBlackForest b M K) :
    GraftListValid M K f.toList := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (f.1 i).2.2.2.1
  · rw [OrderedBlackForest.toList, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_congr rfl fun i _ => (f.1 i).2.2.2.2.1).trans f.2.1
  · rw [OrderedBlackForest.toList, List.map_ofFn, List.sum_ofFn]
    exact (Finset.sum_congr rfl fun i _ => (f.1 i).2.2.2.2.2).trans f.2.2

private theorem boundedBlackTree_ext {M K : ℕ} {x y : BoundedBlackTree M K}
    (h : x.2.2.1 = y.2.2.1) : x = y := by
  obtain ⟨⟨n, hn⟩, ⟨a, ha⟩, ⟨t, ht⟩⟩ := x
  obtain ⟨⟨n', hn'⟩, ⟨a', ha'⟩, ⟨t', ht'⟩⟩ := y
  dsimp only at h
  subst h
  have h1 : n = n' := ht.2.1.symm.trans ht'.2.1
  have h2 : a = a' := ht.2.2.symm.trans ht'.2.2
  subst h1
  subst h2
  rfl

private theorem toList_injective {b M K : ℕ} :
    Function.Injective (OrderedBlackForest.toList : OrderedBlackForest b M K → _) := by
  intro f g h
  unfold OrderedBlackForest.toList at h
  have h' := List.ofFn_injective h
  apply Subtype.ext
  funext i
  exact boundedBlackTree_ext (congrFun h' i)

private theorem exists_toList {b M K : ℕ} (L : List TwoTypeTree) (hlen : L.length = b)
    (hL : GraftListValid M K L) : ∃ f : OrderedBlackForest b M K, f.toList = L := by
  subst hlen
  obtain ⟨hroot, hM, hK⟩ := hL
  have hle (g : TwoTypeTree → ℕ) (i : Fin L.length) : g L[i.1] ≤ (L.map g).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (List.getElem_mem i.2))
  refine ⟨⟨fun i => ⟨⟨count L[i.1] .even, ?_⟩, ⟨count L[i.1] .odd, ?_⟩,
      ⟨L[i.1], hroot _ (List.getElem_mem i.2), rfl, rfl⟩⟩, ?_, ?_⟩, ?_⟩
  · have := hle (fun t => count t .even) i
    omega
  · have := hle (fun t => count t .odd) i
    omega
  · refine Eq.trans ?_ hM
    calc _ = ∑ i : Fin L.length, count L[i.1] .even := rfl
      _ = _ := by
        rw [← List.sum_ofFn, List.ofFn_getElem_eq_map L (fun t => count t .even)]
  · refine Eq.trans ?_ hK
    calc _ = ∑ i : Fin L.length, count L[i.1] .odd := rfl
      _ = _ := by
        rw [← List.sum_ofFn, List.ofFn_getElem_eq_map L (fun t => count t .odd)]
  · exact List.ofFn_getElem

private theorem orderedBlackForestWeight_eq_prod (w : VertexType → ℕ → ℝ≥0) {b M K : ℕ}
    (f : OrderedBlackForest b M K) :
    orderedBlackForestWeight w f = (f.toList.map (twoTypeWeight w)).prod := by
  rw [OrderedBlackForest.toList, List.map_ofFn, List.prod_ofFn]
  rfl

private theorem tsum_forestList (w : VertexType → ℕ → ℝ≥0) (b M K : ℕ) :
    ∑' L : List TwoTypeTree,
        {L : List TwoTypeTree | L.length = b ∧ GraftListValid M K L}.indicator
          (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      (orderedBlackForestNormalizer w b M K : ℝ≥0∞) := by
  rw [tsum_indicator_eq_tsum OrderedBlackForest.toList toList_injective
      {L : List TwoTypeTree | L.length = b ∧ GraftListValid M K L}
      (fun L hL => exists_toList L hL.1 hL.2) (fun f => ⟨toList_length f, toList_valid f⟩),
    tsum_fintype, orderedBlackForestNormalizer, ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [orderedBlackForestWeight_eq_prod]

private theorem orderedBlackForestPMF_apply' (w : VertexType → ℕ → ℝ≥0) (b M K : ℕ)
    (hf : 0 < orderedBlackForestNormalizer w b M K) (f : OrderedBlackForest b M K) :
    orderedBlackForestPMF w b M K hf f =
      (orderedBlackForestWeight w f : ℝ≥0∞) / (orderedBlackForestNormalizer w b M K : ℝ≥0∞) := by
  unfold orderedBlackForestPMF BGW.Probability.weightedFinitePMFNNReal
    orderedBlackForestNormalizer
  rw [BGW.Probability.weightedFinitePMF_apply, ENNReal.ofNNReal_finsetSum]

open scoped Classical in
/-- Pushforward of the root-data law through a statistic determined by the white degree, the
number of grafts and a property of the graft list. -/
private theorem map_shiftedRootDataLaw_apply {β : Type*} (w : VertexType → ℕ → ℝ≥0)
    (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (F : RootGraftData → β) (y : β) (a b : ℕ) (R : Set (List TwoTypeTree))
    (hF : ∀ d, y = F d ↔ d.whiteDegree = a ∧ d.graftCount = b ∧ d.grafts ∈ R) :
    (shiftedRootDataLaw w N A h).map F y =
      (if 1 ≤ N ∧ a ≤ A then
        ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) *
          (BGW.Probability.WeightedBridge.normalizer (w .odd) a b : ℝ≥0∞) *
          ∑' L : List TwoTypeTree,
            ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
              R).indicator (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L
        else 0) /
        (rootCountNormalizer
          (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ≥0∞) := by
  have hstep : ∀ (D : List ℕ) (L : List TwoTypeTree),
      (if y = F ⟨D, L⟩ then shiftedRootDataLaw w N A h ⟨D, L⟩ else 0) =
        (if 1 ≤ N ∧ a ≤ A then 1 else 0) *
          ({D : List ℕ | D.length = a ∧ D.sum = b}.indicator
              (fun D => ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) * ((D.map (w .odd)).prod : ℝ≥0∞))
              D *
            ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
              R).indicator (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L) /
          (rootCountNormalizer
            (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ≥0∞) := by
    intro D L
    rw [shiftedRootDataLaw_apply_valid]
    apply ite_ite_eq_mul_div
    · rw [hF]
      constructor
      · rintro ⟨⟨ha, hb, hR⟩, ⟨hsum, hroot⟩, hN, hA⟩
        change D.length = a at ha
        change L.length = b at hb
        change D.sum = L.length at hsum
        change 1 + (L.map fun t => count t .even).sum = N at hN
        change D.length + (L.map fun t => count t .odd).sum = A at hA
        exact ⟨⟨by omega, by omega⟩, ⟨ha, by omega⟩, ⟨hb, hroot, by omega, by omega⟩, hR⟩
      · rintro ⟨⟨hN1, haA⟩, ⟨ha, hsum⟩, ⟨hb, hroot, hbS, hwS⟩, hR⟩
        refine ⟨⟨ha, hb, hR⟩, ⟨?_, hroot⟩, ?_, ?_⟩
        · change D.sum = L.length
          omega
        · change 1 + (L.map fun t => count t .even).sum = N
          omega
        · change D.length + (L.map fun t => count t .odd).sum = A
          omega
    · rintro - ⟨ha, -⟩ -
      change D.length = a at ha
      simp only [rootGraftDataWeight, RootGraftData.whiteDegree, ENNReal.coe_mul, ha]
  have hφ : ∑' D : List ℕ, {D : List ℕ | D.length = a ∧ D.sum = b}.indicator
      (fun D => ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) * ((D.map (w .odd)).prod : ℝ≥0∞)) D =
      ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (w .odd) a b : ℝ≥0∞) := by
    rw [← tsum_bridgeList, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun D => ?_
    by_cases hD : D ∈ {D : List ℕ | D.length = a ∧ D.sum = b}
    · rw [Set.indicator_of_mem hD, Set.indicator_of_mem hD]
    · rw [Set.indicator_of_notMem hD, Set.indicator_of_notMem hD, mul_zero]
  rw [PMF.map_apply, tsum_rootGraftData]
  refine (tsum_congr fun D => tsum_congr fun L => hstep D L).trans ?_
  calc
    _ = ∑' D : List ℕ, {D : List ℕ | D.length = a ∧ D.sum = b}.indicator
          (fun D => ((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) * ((D.map (w .odd)).prod : ℝ≥0∞)) D *
          ((if 1 ≤ N ∧ a ≤ A then 1 else 0) *
            (rootCountNormalizer
              (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ≥0∞)⁻¹ *
            ∑' L : List TwoTypeTree,
              ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
                R).indicator (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L) := by
      refine tsum_congr fun D => ?_
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun L => ?_
      rw [div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      rw [ENNReal.tsum_mul_right, hφ]
      by_cases hc : 1 ≤ N ∧ a ≤ A
      · rw [ite_eq_left hc, ite_eq_left hc, one_mul, div_eq_mul_inv]
        ac_rfl
      · simp [hc]

private theorem ennreal_cancel (x y c Z u : ℝ≥0∞) (hu0 : u ≠ 0) (hut : u ≠ ⊤) :
    x * (y * c) / Z = x * (u * c) / Z * (y / u) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  calc x * (y * c) * Z⁻¹ = x * (y * c) * Z⁻¹ * (u * u⁻¹) := by
        rw [ENNReal.mul_inv_cancel hu0 hut, mul_one]
    _ = x * (u * c) * Z⁻¹ * (y * u⁻¹) := by ac_rfl

/-- Given `(a,b)`, the flattened root grafts have the ordinary ordered-forest law on
`(N-1,A-a)`. In particular the white total starts at `A`, which is `K+1` in
[FerayKortchemski2018], and only the
`a` white root children are removed. -/
theorem rootGrafts_condLaw (w : VertexType → ℕ → ℝ≥0) (N A a b : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (hf : 0 < orderedBlackForestNormalizer w b (N - 1) (A - a))
    (f : OrderedBlackForest b (N - 1) (A - a)) :
    ((shiftedRootCountLaw w N A h).map fun t =>
        (((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount),
          (rootGraftData t.1.tree).grafts)) ((a, b), f.toList) =
      ((shiftedRootCountLaw w N A h).map fun t =>
        ((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount)) (a, b) *
        orderedBlackForestPMF w b (N - 1) (A - a) hf f := by
  have e1 : ((shiftedRootCountLaw w N A h).map fun t =>
        (((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount),
          (rootGraftData t.1.tree).grafts)) =
      (shiftedRootDataLaw w N A h).map
        (fun d => ((d.whiteDegree, d.graftCount), d.grafts)) := by
    rw [shiftedRootDataLaw, PMF.map_comp]
    rfl
  have e2 : ((shiftedRootCountLaw w N A h).map fun t =>
        ((rootGraftData t.1.tree).whiteDegree, (rootGraftData t.1.tree).graftCount)) =
      (shiftedRootDataLaw w N A h).map (fun d => (d.whiteDegree, d.graftCount)) := by
    rw [shiftedRootDataLaw, PMF.map_comp]
    rfl
  have hF1 : ∀ d : RootGraftData, ((a, b), f.toList) =
      ((d.whiteDegree, d.graftCount), d.grafts) ↔
        d.whiteDegree = a ∧ d.graftCount = b ∧ d.grafts ∈ ({f.toList} : Set _) := by
    intro d
    simp only [Prod.mk.injEq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1.symm, h2.symm, h3.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩
  have hF0 : ∀ d : RootGraftData, (a, b) = (d.whiteDegree, d.graftCount) ↔
      d.whiteDegree = a ∧ d.graftCount = b ∧ d.grafts ∈ (Set.univ : Set (List TwoTypeTree)) := by
    intro d
    simp only [Prod.mk.injEq, Set.mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, h2.symm⟩
  have hsum1 : ∑' L : List TwoTypeTree,
      ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
        ({f.toList} : Set _)).indicator (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      (orderedBlackForestWeight w f : ℝ≥0∞) := by
    rw [tsum_indicator_eq_tsum (fun _ : Unit => f.toList) (fun _ _ _ => rfl)
      ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
        ({f.toList} : Set _))
      (fun L hL => ⟨(), hL.2.symm⟩)
      (fun _ => ⟨⟨toList_length f, toList_valid f⟩, rfl⟩), tsum_fintype,
      Fintype.sum_unique, orderedBlackForestWeight_eq_prod]
  have hsum0 : ∑' L : List TwoTypeTree,
      ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
        (Set.univ : Set (List TwoTypeTree))).indicator
          (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      (orderedBlackForestNormalizer w b (N - 1) (A - a) : ℝ≥0∞) := by
    rw [Set.inter_univ, tsum_forestList]
  rw [e1, e2, map_shiftedRootDataLaw_apply w N A h _ _ a b _ hF1,
    map_shiftedRootDataLaw_apply w N A h _ _ a b _ hF0, hsum1, hsum0,
    orderedBlackForestPMF_apply']
  have hfN0 : (orderedBlackForestNormalizer w b (N - 1) (A - a) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hf.ne'
  by_cases hc : 1 ≤ N ∧ a ≤ A
  · rw [ite_eq_left hc, ite_eq_left hc, ← mul_one (orderedBlackForestWeight w f : ℝ≥0∞),
      ← mul_one (orderedBlackForestNormalizer w b (N - 1) (A - a) : ℝ≥0∞)]
    have := ennreal_cancel
      (((degreeShift (w .even) a : ℝ≥0) : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (w .odd) a b : ℝ≥0∞))
      (orderedBlackForestWeight w f : ℝ≥0∞) 1
      (rootCountNormalizer (Function.update w .even (degreeShift (w .even))) w .even N A :
        ℝ≥0∞)
      (orderedBlackForestNormalizer w b (N - 1) (A - a) : ℝ≥0∞) hfN0 ENNReal.coe_ne_top
    rw [mul_one, mul_one] at this ⊢
    exact this
  · simp [hc]

/-- White-first key of deleting index `i` from a graft list. -/
private def graftKey (L : List TwoTypeTree) (i : ℕ) : ℕ ×ₗ ℕ :=
  toLex (((L.eraseIdx i).map fun t => count t .odd).sum,
    ((L.eraseIdx i).map fun t => count t .even).sum)

private theorem lexKey_eq_graftKey (d : RootGraftData) (i : Fin d.grafts.length) :
    (toLex ((nonDominantCountsAt_BW d i).2, (nonDominantCountsAt_BW d i).1) : ℕ ×ₗ ℕ) =
      graftKey d.grafts i.1 := by
  simp only [graftKey, nonDominantCountsAt_BW, RootGraftData.eraseGraft,
    List.eraseIdx_eq_take_drop_succ]

private theorem dominantGraft_eq_some_of (d : RootGraftData) (j : Fin d.grafts.length)
    (hmin : ∀ i : Fin d.grafts.length, graftKey d.grafts j.1 ≤ graftKey d.grafts i.1)
    (hfirst : ∀ i : Fin d.grafts.length, i < j →
      graftKey d.grafts i.1 ≠ graftKey d.grafts j.1) :
    dominantGraft d = some j := by
  obtain ⟨k, hk⟩ : ∃ k, dominantGraft d = some k := by
    cases hd : dominantGraft d with
    | none =>
        have hg := (dominantGraft_eq_none_iff d).1 hd
        have hj := j.isLt
        simp [hg] at hj
    | some k => exact ⟨k, rfl⟩
  have hk1 := dominantGraft_minimizer d hk
  have hk2 := dominantGraft_first_minimizer d hk
  simp only [lexKey_eq_graftKey] at hk1 hk2
  have heq : graftKey d.grafts k.1 = graftKey d.grafts j.1 := le_antisymm (hk1 j) (hmin k)
  rw [hk]
  congr 1
  rcases lt_trichotomy k j with hlt | heq' | hgt
  · exact absurd heq (hfirst k hlt)
  · exact heq'
  · exact absurd heq.symm (hk2 j hgt)

private theorem graftKey_congr {L L' : List TwoTypeTree}
    (h : L.map (fun t => (count t .even, count t .odd)) =
      L'.map (fun t => (count t .even, count t .odd))) (i : ℕ) :
    graftKey L i = graftKey L' i := by
  have he := congrArg (fun l => ((l.eraseIdx i).map Prod.fst).sum) h
  have ho := congrArg (fun l => ((l.eraseIdx i).map Prod.snd).sum) h
  simp only [List.eraseIdx_map, List.map_map, Function.comp_def] at he ho
  simp only [graftKey, he, ho]

/-- The dominant index depends only on the ordered list of graft colour counts. -/
private theorem domIdx_congr {d d' : RootGraftData}
    (h : d.grafts.map (fun t => (count t .even, count t .odd)) =
      d'.grafts.map (fun t => (count t .even, count t .odd))) :
    (dominantGraft d).map Fin.val = (dominantGraft d').map Fin.val := by
  have hlen : d.grafts.length = d'.grafts.length := by simpa using congrArg List.length h
  have hkey := graftKey_congr h
  cases hd : dominantGraft d with
  | none =>
      have hL : d.grafts = [] := (dominantGraft_eq_none_iff _).1 hd
      have hL' : d'.grafts = [] := by
        rw [hL] at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      rw [(dominantGraft_eq_none_iff _).2 hL']
      rfl
  | some k =>
      have hk1 := dominantGraft_minimizer _ hd
      have hk2 := dominantGraft_first_minimizer _ hd
      simp only [lexKey_eq_graftKey] at hk1 hk2
      have hk' : k.1 < d'.grafts.length := hlen ▸ k.isLt
      have hd' : dominantGraft d' = some ⟨k.1, hk'⟩ := by
        apply dominantGraft_eq_some_of
        · intro i
          have := hk1 ⟨i.1, hlen.symm ▸ i.isLt⟩
          simpa only [hkey] using this
        · intro i hi
          have := hk2 ⟨i.1, hlen.symm ▸ i.isLt⟩ (by simpa only [Fin.lt_def] using hi)
          simpa only [hkey] using this
      rw [hd']
      rfl

private theorem nonDominantCounts_of_dominantGraft {d : RootGraftData}
    {k : Fin d.grafts.length} (hk : dominantGraft d = some k) :
    nonDominantCounts d = (((d.grafts.eraseIdx k.1).map fun t => count t .odd).sum,
      ((d.grafts.eraseIdx k.1).map fun t => count t .even).sum) := by
  simp only [nonDominantCounts, nonDominantGrafts, hk, RootGraftData.eraseGraft,
    List.eraseIdx_eq_take_drop_succ]

private theorem nonDominantCounts_mk (D : List ℕ) (L : List TwoTypeTree) :
    nonDominantCounts ⟨D, L⟩ = nonDominantCounts ⟨[], L⟩ := by
  have hm := domIdx_congr (d := ⟨D, L⟩) (d' := ⟨[], L⟩) rfl
  cases hd : dominantGraft (⟨[], L⟩ : RootGraftData) with
  | none =>
      have hL : L = [] := (dominantGraft_eq_none_iff _).1 hd
      have hd' : dominantGraft (⟨D, L⟩ : RootGraftData) = none :=
        (dominantGraft_eq_none_iff _).2 hL
      simp only [nonDominantCounts, nonDominantGrafts, hd, hd']
  | some k =>
      rw [hd, Option.map_some] at hm
      obtain ⟨k', hk', hkk⟩ := Option.map_eq_some_iff.mp hm
      rw [nonDominantCounts_of_dominantGraft hk', nonDominantCounts_of_dominantGraft hd, hkk]

private theorem dominantGraftTree_mk (D : List ℕ) (L : List TwoTypeTree) :
    dominantGraftTree ⟨D, L⟩ = dominantGraftTree ⟨[], L⟩ := by
  have hm := domIdx_congr (d := ⟨D, L⟩) (d' := ⟨[], L⟩) rfl
  cases hd : dominantGraft (⟨[], L⟩ : RootGraftData) with
  | none =>
      have hL : L = [] := (dominantGraft_eq_none_iff _).1 hd
      have hd' : dominantGraft (⟨D, L⟩ : RootGraftData) = none :=
        (dominantGraft_eq_none_iff _).2 hL
      simp only [dominantGraftTree, hd, hd', Option.map_none]
  | some k =>
      rw [hd, Option.map_some] at hm
      obtain ⟨k', hk', hkk⟩ := Option.map_eq_some_iff.mp hm
      simp only [dominantGraftTree, hd, hk', Option.map_some, List.get_eq_getElem, hkk]

/-- Insert the selected graft at its index in an ordered forest of the other grafts. -/
private def insertGraft {b N' A' V U : ℕ}
    (x : Fin b × CountCell .even N' A' × OrderedBlackForest (b - 1) V U) :
    List TwoTypeTree :=
  x.2.2.toList.insertIdx x.1.1 x.2.1.1

/-- Insertions whose inserted graft is the first white-first dominant graft. -/
private def SelectedInsertion (b N' A' V U : ℕ) :
    Set (Fin b × CountCell .even N' A' × OrderedBlackForest (b - 1) V U) :=
  {x | (dominantGraft ⟨[], insertGraft x⟩).map Fin.val = some x.1.1}

private theorem insertGraft_le {b N' A' V U : ℕ}
    (x : Fin b × CountCell .even N' A' × OrderedBlackForest (b - 1) V U) :
    x.1.1 ≤ x.2.2.toList.length := by
  rw [toList_length]
  have := x.1.isLt
  omega

private theorem sum_map_insertIdx (g : TwoTypeTree → ℕ) (F : List TwoTypeTree)
    (s : TwoTypeTree) {j : ℕ} (hj : j ≤ F.length) :
    ((F.insertIdx j s).map g).sum = g s + (F.map g).sum := by
  rw [((List.perm_insertIdx s F hj).map g).sum_eq, List.map_cons, List.sum_cons]

private theorem prod_map_insertIdx {M : Type*} [CommMonoid M] (g : TwoTypeTree → M)
    (F : List TwoTypeTree) (s : TwoTypeTree) {j : ℕ} (hj : j ≤ F.length) :
    ((F.insertIdx j s).map g).prod = g s * (F.map g).prod := by
  rw [((List.perm_insertIdx s F hj).map g).prod_eq, List.map_cons, List.prod_cons]

private theorem dominantGraft_of_map_val {L : List TwoTypeTree} {j : ℕ}
    (hP : (dominantGraft (⟨[], L⟩ : RootGraftData)).map Fin.val = some j) :
    ∃ k : Fin L.length, dominantGraft (⟨[], L⟩ : RootGraftData) = some k ∧ k.1 = j := by
  obtain ⟨k, hk, hkj⟩ := Option.map_eq_some_iff.mp hP
  exact ⟨k, hk, hkj⟩

private theorem dominantGraftTree_insertGraft {b N' A' V U : ℕ}
    (x : Fin b × CountCell .even N' A' × OrderedBlackForest (b - 1) V U)
    (hP : x ∈ SelectedInsertion b N' A' V U) :
    dominantGraftTree ⟨[], insertGraft x⟩ = some x.2.1.1 := by
  obtain ⟨k, hk, hkj⟩ := dominantGraft_of_map_val hP
  have h1 : (insertGraft x)[x.1.1]? = some (insertGraft x)[k.1] := by
    rw [← hkj]
    exact List.getElem?_eq_getElem k.isLt
  have h2 : (insertGraft x)[x.1.1]? = some x.2.1.1 := by
    simp only [insertGraft, List.getElem?_insertIdx_self, insertGraft_le x, ite_true]
  simp only [dominantGraftTree, hk, Option.map_some, List.get_eq_getElem]
  exact h1.symm.trans h2

private theorem tsum_selected (N A a b U V : ℕ) (hb : 0 < b) (hV : V < N) (hU : a + U ≤ A)
    (g : List TwoTypeTree → ℝ≥0∞) :
    ∑' L : List TwoTypeTree,
        ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
          {L | nonDominantCounts ⟨[], L⟩ = (U, V)}).indicator g L =
      ∑ x : Fin b × CountCell .even (N - 1 - V) (A - a - U) × OrderedBlackForest (b - 1) V U,
        (SelectedInsertion b (N - 1 - V) (A - a - U) V U).indicator
          (fun x => g (insertGraft x)) x := by
  classical
  have hvalid : ∀ x ∈ SelectedInsertion b (N - 1 - V) (A - a - U) V U,
      insertGraft x ∈ ({L : List TwoTypeTree | L.length = b ∧
        GraftListValid (N - 1) (A - a) L} ∩ {L | nonDominantCounts ⟨[], L⟩ = (U, V)}) := by
    rintro ⟨j, s, f⟩ hx
    have hj : j.1 ≤ f.toList.length := insertGraft_le (j, s, f)
    obtain ⟨hroot, hbS, hwS⟩ := toList_valid f
    obtain ⟨hsr, hsb, hsw⟩ := s.2
    have hjb := j.isLt
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · change (f.toList.insertIdx j.1 s.1).length = b
      rw [List.length_insertIdx_of_le_length hj, toList_length]
      omega
    · intro t ht
      change t ∈ f.toList.insertIdx j.1 s.1 at ht
      rcases (List.mem_insertIdx hj).1 ht with rfl | ht
      · exact hsr
      · exact hroot t ht
    · change ((f.toList.insertIdx j.1 s.1).map fun t => count t .even).sum = N - 1
      rw [sum_map_insertIdx _ _ _ hj, hbS, hsb]
      omega
    · change ((f.toList.insertIdx j.1 s.1).map fun t => count t .odd).sum = A - a
      rw [sum_map_insertIdx _ _ _ hj, hwS, hsw]
      omega
    · obtain ⟨k, hk, hkj⟩ := dominantGraft_of_map_val hx
      change nonDominantCounts ⟨[], insertGraft (j, s, f)⟩ = (U, V)
      rw [nonDominantCounts_of_dominantGraft hk, hkj]
      simp only [insertGraft, List.eraseIdx_insertIdx_self, hwS, hbS]
  have hinj : Function.Injective
      (fun x : SelectedInsertion b (N - 1 - V) (A - a - U) V U => insertGraft x.1) := by
    rintro ⟨⟨j, s, f⟩, hx⟩ ⟨⟨j', s', f'⟩, hx'⟩ hxx
    simp only at hxx
    have hx1 : (dominantGraft ⟨[], insertGraft (j, s, f)⟩).map Fin.val = some j.1 := hx
    have hx2 : (dominantGraft ⟨[], insertGraft (j', s', f')⟩).map Fin.val = some j'.1 := hx'
    rw [← hxx] at hx2
    have hjj : j = j' := Fin.ext (Option.some.inj (hx1.symm.trans hx2))
    subst hjj
    have hj : j.1 ≤ f.toList.length := insertGraft_le (j, s, f)
    have hj' : j.1 ≤ f'.toList.length := insertGraft_le (j, s', f')
    have hss : s.1 = s'.1 := by
      have h1 := congrArg (fun l : List TwoTypeTree => l[j.1]?) hxx
      simp only [insertGraft, List.getElem?_insertIdx_self, hj, hj', ite_true] at h1
      exact Option.some.inj h1
    have hff : f.toList = f'.toList := by
      have h1 := congrArg (fun l : List TwoTypeTree => l.eraseIdx j.1) hxx
      simpa only [insertGraft, List.eraseIdx_insertIdx_self] using h1
    obtain rfl : s = s' := Subtype.ext hss
    obtain rfl : f = f' := toList_injective hff
    rfl
  have hsurj : ∀ L ∈ ({L : List TwoTypeTree | L.length = b ∧
      GraftListValid (N - 1) (A - a) L} ∩ {L | nonDominantCounts ⟨[], L⟩ = (U, V)}),
      ∃ x : SelectedInsertion b (N - 1 - V) (A - a - U) V U, insertGraft x.1 = L := by
    rintro L ⟨⟨hlen, hroot, hbS, hwS⟩, hnd⟩
    obtain ⟨k, hk⟩ : ∃ k, dominantGraft (⟨[], L⟩ : RootGraftData) = some k := by
      cases hd : dominantGraft (⟨[], L⟩ : RootGraftData) with
      | none =>
          have hL0 : L = [] := (dominantGraft_eq_none_iff _).1 hd
          subst hL0
          simp at hlen
          omega
      | some k => exact ⟨k, rfl⟩
    have hk' : k.1 < L.length := k.isLt
    change nonDominantCounts ⟨[], L⟩ = (U, V) at hnd
    rw [nonDominantCounts_of_dominantGraft hk, Prod.mk.injEq] at hnd
    change ((L.eraseIdx k.1).map fun t => count t .odd).sum = U ∧
      ((L.eraseIdx k.1).map fun t => count t .even).sum = V at hnd
    obtain ⟨hU', hV'⟩ := hnd
    have hkE : k.1 ≤ (L.eraseIdx k.1).length := by
      rw [List.length_eraseIdx_of_lt hk']
      omega
    have hdecomp : (L.eraseIdx k.1).insertIdx k.1 L[k.1] = L :=
      List.insertIdx_eraseIdx_getElem hk'
    have hse := sum_map_insertIdx (fun t => count t .even) (L.eraseIdx k.1) L[k.1] hkE
    have hso := sum_map_insertIdx (fun t => count t .odd) (L.eraseIdx k.1) L[k.1] hkE
    rw [hdecomp] at hse hso
    simp only at hse hso
    have hcnt_e : count L[k.1] .even = N - 1 - V := by omega
    have hcnt_o : count L[k.1] .odd = A - a - U := by omega
    let s : CountCell .even (N - 1 - V) (A - a - U) :=
      ⟨L[k.1], hroot _ (List.getElem_mem hk'), hcnt_e, hcnt_o⟩
    obtain ⟨f, hf⟩ := exists_toList (b := b - 1) (M := V) (K := U) (L.eraseIdx k.1)
      (by rw [List.length_eraseIdx_of_lt hk']; omega)
      ⟨fun t ht => hroot t (List.mem_of_mem_eraseIdx ht), hV', hU'⟩
    have hjb : k.1 < b := by omega
    have hins : insertGraft ((⟨k.1, hjb⟩ : Fin b), s, f) = L := by
      change f.toList.insertIdx k.1 L[k.1] = L
      rw [hf, hdecomp]
    refine ⟨⟨(⟨k.1, hjb⟩, s, f), ?_⟩, hins⟩
    change (dominantGraft ⟨[], insertGraft ((⟨k.1, hjb⟩ : Fin b), s, f)⟩).map Fin.val =
      some k.1
    rw [hins, hk]
    rfl
  rw [tsum_indicator_eq_tsum _ hinj _ hsurj (fun x => hvalid x.1 x.2),
    tsum_subtype (SelectedInsertion b (N - 1 - V) (A - a - U) V U)
      (fun x => g (insertGraft x)), tsum_fintype]

private theorem tsum_summaryList (w : VertexType → ℕ → ℝ≥0) (N A a b U V : ℕ) (hb : 0 < b)
    (hV : V < N) (hU : a + U ≤ A) :
    ∑' L : List TwoTypeTree,
        ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
          {L | nonDominantCounts ⟨[], L⟩ = (U, V)}).indicator
          (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      (selectedGraftForestWeight w N A a b U V : ℝ≥0∞) := by
  rw [tsum_selected N A a b U V hb hV hU, selectedGraftForestWeight,
    ENNReal.ofNNReal_finsetSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofNNReal_finsetSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofNNReal_finsetSum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hP : (j, s, f) ∈ SelectedInsertion b (N - 1 - V) (A - a - U) V U
  · have hP' : (dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val = some j.1 := hP
    rw [Set.indicator_of_mem hP, ite_eq_left hP']
    change (((f.toList.insertIdx j.1 s.1).map (twoTypeWeight w)).prod : ℝ≥0∞) = _
    rw [prod_map_insertIdx _ _ _ (insertGraft_le (j, s, f)),
      ← orderedBlackForestWeight_eq_prod, ENNReal.coe_mul]
  · have hP' : ¬(dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val = some j.1 := hP
    rw [Set.indicator_of_notMem hP, ite_eq_right hP', ENNReal.coe_zero]

private theorem summary_eq_iff (a b U V : ℕ) (d : RootGraftData) :
    ((a, b), (U, V)) = rootConditioningSummary d ↔
      d.whiteDegree = a ∧ d.graftCount = b ∧
        d.grafts ∈ {L : List TwoTypeTree | nonDominantCounts ⟨[], L⟩ = (U, V)} := by
  obtain ⟨D, L⟩ := d
  simp only [rootConditioningSummary, nonDominantCounts_mk, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1.symm, h2.symm⟩, h3.symm⟩

/-- Exact nonempty-summary atom. The subtraction guards ensure the reconstructed tree has
the original totals. Selection is accounted for by the ordered forest sum. -/
theorem rootConditioningSummaryLaw_apply_factor (w : VertexType → ℕ → ℝ≥0)
    (N A a b U V : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (hb : 0 < b) (hV : V < N) (hU : a + U ≤ A) :
    rootConditioningSummaryLaw w N A h ((a, b), (U, V)) =
      ((degreeShift (w .even) a *
          BGW.Probability.WeightedBridge.normalizer (w .odd) a b *
          selectedGraftForestWeight w N A a b U V : ℝ≥0) : ℝ≥0∞) /
        (rootCountNormalizer
          (Function.update w .even (degreeShift (w .even))) w .even N A : ℝ≥0∞) := by
  rw [rootConditioningSummaryLaw,
    map_shiftedRootDataLaw_apply w N A h _ _ a b _ (summary_eq_iff a b U V),
    ite_eq_left ⟨by omega, by omega⟩, tsum_summaryList w N A a b U V hb hV hU,
    ENNReal.coe_mul, ENNReal.coe_mul]

open scoped Classical in
/-- Weight of the forests completing a fixed selected graft at its dominant index. -/
private noncomputable def completionWeight (w : VertexType → ℕ → ℝ≥0) (b V U : ℕ)
    (s : TwoTypeTree) : ℝ≥0∞ :=
  ∑ j : Fin b, ∑ f : OrderedBlackForest (b - 1) V U,
    if (dominantGraft ⟨[], f.toList.insertIdx j.1 s⟩).map Fin.val = some j.1 then
      (orderedBlackForestWeight w f : ℝ≥0∞) else 0

private theorem completionWeight_congr (w : VertexType → ℕ → ℝ≥0) (b V U : ℕ)
    {s s' : TwoTypeTree} (he : count s .even = count s' .even)
    (ho : count s .odd = count s' .odd) :
    completionWeight w b V U s = completionWeight w b V U s' := by
  unfold completionWeight
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => ?_
  have hmap : (f.toList.insertIdx j.1 s).map (fun t => (count t .even, count t .odd)) =
      (f.toList.insertIdx j.1 s').map (fun t => (count t .even, count t .odd)) := by
    simp only [List.map_insertIdx, he, ho]
  rw [domIdx_congr (d := ⟨[], f.toList.insertIdx j.1 s⟩)
    (d' := ⟨[], f.toList.insertIdx j.1 s'⟩) hmap]

private theorem selectedGraftForestWeight_eq_sum (w : VertexType → ℕ → ℝ≥0)
    (N A a b U V : ℕ) :
    (selectedGraftForestWeight w N A a b U V : ℝ≥0∞) =
      ∑ s : CountCell .even (N - 1 - V) (A - a - U),
        (twoTypeWeight w s.1 : ℝ≥0∞) * completionWeight w b V U s.1 := by
  unfold selectedGraftForestWeight completionWeight
  simp only [ENNReal.ofNNReal_finsetSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  split_ifs <;> simp

private theorem tsum_condList (w : VertexType → ℕ → ℝ≥0) (N A a b U V : ℕ) (hb : 0 < b)
    (hV : V < N) (hU : a + U ≤ A) (s : CountCell .even (N - 1 - V) (A - a - U)) :
    ∑' L : List TwoTypeTree,
        ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
          {L | nonDominantCounts ⟨[], L⟩ = (U, V) ∧
            dominantGraftTree ⟨[], L⟩ = some s.1}).indicator
          (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      (twoTypeWeight w s.1 : ℝ≥0∞) * completionWeight w b V U s.1 := by
  have hset : ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
        {L | nonDominantCounts ⟨[], L⟩ = (U, V) ∧ dominantGraftTree ⟨[], L⟩ = some s.1}) =
      ({L : List TwoTypeTree | L.length = b ∧ GraftListValid (N - 1) (A - a) L} ∩
        {L | nonDominantCounts ⟨[], L⟩ = (U, V)}) ∩
          {L | dominantGraftTree ⟨[], L⟩ = some s.1} := by
    ext L
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  rw [hset, ← Set.indicator_indicator, tsum_selected N A a b U V hb hV hU,
    Fintype.sum_prod_type, completionWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hP : (j, s, f) ∈ SelectedInsertion b (N - 1 - V) (A - a - U) V U
    · have hP' : (dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val = some j.1 := hP
      have hT : insertGraft (j, s, f) ∈
          {L : List TwoTypeTree | dominantGraftTree ⟨[], L⟩ = some s.1} :=
        dominantGraftTree_insertGraft (j, s, f) hP
      rw [Set.indicator_of_mem hP, ite_eq_left hP', Set.indicator_of_mem hT]
      change (((f.toList.insertIdx j.1 s.1).map (twoTypeWeight w)).prod : ℝ≥0∞) = _
      rw [prod_map_insertIdx _ _ _ (insertGraft_le (j, s, f)),
        ← orderedBlackForestWeight_eq_prod, ENNReal.coe_mul]
    · have hP' : ¬(dominantGraft ⟨[], f.toList.insertIdx j.1 s.1⟩).map Fin.val =
          some j.1 := hP
      rw [Set.indicator_of_notMem hP, ite_eq_right hP', mul_zero]
  · intro s' _ hne
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hP : (j, s', f) ∈ SelectedInsertion b (N - 1 - V) (A - a - U) V U
    · rw [Set.indicator_of_mem hP]
      apply Set.indicator_of_notMem
      intro hd
      apply hne
      apply Subtype.ext
      have hT := dominantGraftTree_insertGraft (j, s', f) hP
      exact Option.some.inj (hT.symm.trans hd)
    · exact Set.indicator_of_notMem hP _
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Conditional ordinary law of the first white-first dominant graft. Positive summary mass,
a positive graft count `b`, and a positive ordinary-cell normalizer specify the law on the
selected cell `(N-1-V,A-a-U)`. Positive summary mass gives the subtraction guards. -/
theorem dominantGraft_condLaw (w : VertexType → ℕ → ℝ≥0) (N A a b U V : ℕ)
    (hb : 0 < b)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (hs : 0 < ((shiftedRootCountLaw w N A h).map fun t =>
      rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)))
    (hcell : 0 < countNormalizer w .even (N - 1 - V) (A - a - U))
    (s : CountCell .even (N - 1 - V) (A - a - U)) :
    ((shiftedRootCountLaw w N A h).map fun t =>
        (rootConditioningSummary (rootGraftData t.1.tree),
          dominantGraftTree (rootGraftData t.1.tree))) (((a, b), (U, V)), some s.1) =
      ((shiftedRootCountLaw w N A h).map fun t =>
        rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) *
        countPMF w .even (N - 1 - V) (A - a - U) hcell s := by
  have e0 : ((shiftedRootCountLaw w N A h).map fun t =>
      rootConditioningSummary (rootGraftData t.1.tree)) = rootConditioningSummaryLaw w N A h := by
    rw [rootConditioningSummaryLaw, shiftedRootDataLaw, PMF.map_comp]
    rfl
  rw [e0] at hs ⊢
  have hvalid : V < N ∧ a + U ≤ A := by
    by_contra hcon
    have h0 := rootConditioningSummaryLaw_apply_invalid w N A a b U V h (by omega)
    rw [h0] at hs
    exact lt_irrefl _ hs
  obtain ⟨hV, hU⟩ := hvalid
  have e1 : ((shiftedRootCountLaw w N A h).map fun t =>
      (rootConditioningSummary (rootGraftData t.1.tree),
        dominantGraftTree (rootGraftData t.1.tree))) =
      (shiftedRootDataLaw w N A h).map
        (fun d => (rootConditioningSummary d, dominantGraftTree d)) := by
    rw [shiftedRootDataLaw, PMF.map_comp]
    rfl
  have hF : ∀ d : RootGraftData, (((a, b), (U, V)), some s.1) =
      (rootConditioningSummary d, dominantGraftTree d) ↔
        d.whiteDegree = a ∧ d.graftCount = b ∧
          d.grafts ∈ {L : List TwoTypeTree | nonDominantCounts ⟨[], L⟩ = (U, V) ∧
            dominantGraftTree ⟨[], L⟩ = some s.1} := by
    intro d
    obtain ⟨D, L⟩ := d
    simp only [rootConditioningSummary, nonDominantCounts_mk, dominantGraftTree_mk,
      Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩
  have hcw : ∀ s' : CountCell .even (N - 1 - V) (A - a - U),
      completionWeight w b V U s'.1 = completionWeight w b V U s.1 := fun s' =>
    completionWeight_congr w b V U (s'.2.2.1.trans s.2.2.1.symm)
      (s'.2.2.2.trans s.2.2.2.symm)
  have hsum : ∑ s' : CountCell .even (N - 1 - V) (A - a - U),
      (twoTypeWeight w s'.1 : ℝ≥0∞) * completionWeight w b V U s'.1 =
      (countNormalizer w .even (N - 1 - V) (A - a - U) : ℝ≥0∞) *
        completionWeight w b V U s.1 := by
    rw [Finset.sum_congr rfl fun s' _ => congrArg _ (hcw s'), ← Finset.sum_mul,
      countNormalizer, ENNReal.ofNNReal_finsetSum]
  rw [e1, map_shiftedRootDataLaw_apply w N A h _ _ a b _ hF, ite_eq_left ⟨by omega, by omega⟩,
    tsum_condList w N A a b U V hb hV hU s,
    rootConditioningSummaryLaw_apply_factor w N A a b U V h hb hV hU, countPMF_apply,
    ENNReal.coe_mul, ENNReal.coe_mul, selectedGraftForestWeight_eq_sum, hsum]
  exact ennreal_cancel _ _ _ _ _ (ENNReal.coe_ne_zero.mpr hcell.ne') ENNReal.coe_ne_top

end BGW.Multitype.TwoType
