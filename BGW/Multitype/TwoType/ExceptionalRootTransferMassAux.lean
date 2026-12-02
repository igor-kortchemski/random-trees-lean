/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferLimitAux

import all BGW.Multitype.TwoType.ExceptionalRootTransferCondLawAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferLimitAux
import BGW.LocallyFinite.Normalization
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux
import Mathlib.Data.List.Forall2
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unit mass of the fixed-atom limits

Bypassing the white vertices of a critical alternating tree gives a critical one-type tree whose
offspring law is the black atom mixed with the white compositions. Finite black-rooted trees
therefore have total limiting weight one, and so do finite ordered forests of them. Summing the
size-biased white-block weights over the root data then gives unit total fixed-atom mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem tsum_pi_prod (v : ℕ → ℝ≥0∞) : ∀ n : ℕ,
    ∑' p : Fin n → ℕ, ∏ i, v (p i) = (∑' k, v k) ^ n
  | 0 => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun p hp => absurd (Subsingleton.elim p _) hp]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq (fun p => ∏ i, v (p i)),
        ENNReal.tsum_prod', pow_succ', ← tsum_pi_prod v n, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun q => ?_
      simp [Fin.prod_univ_succ]

private theorem tsum_pi_sum_prod (v : ℕ → ℝ≥0∞) (hv : ∑' k, v k = 1) : ∀ n : ℕ,
    ∑' p : Fin n → ℕ, (∑ i, (p i : ℝ≥0∞)) * ∏ i, v (p i) = n * ∑' k : ℕ, (k : ℝ≥0∞) * v k
  | 0 => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → ℕ) fun p hp => absurd (Subsingleton.elim p _) hp]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).tsum_eq
          (fun p => (∑ i, (p i : ℝ≥0∞)) * ∏ i, v (p i)), ENNReal.tsum_prod']
      have hstep : ∀ (k : ℕ) (q : Fin n → ℕ),
          (∑ i, ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ) (k, q) i : ℝ≥0∞)) *
              ∏ i, v ((Fin.consEquiv fun _ : Fin (n + 1) => ℕ) (k, q) i) =
            ((k : ℝ≥0∞) * v k) * ∏ i, v (q i) + v k * ((∑ i, (q i : ℝ≥0∞)) * ∏ i, v (q i)) := by
        intro k q
        simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        ring
      simp only [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod v n, hv, tsum_pi_sum_prod v hv n, one_pow, one_mul, mul_one]
      push_cast
      ring

/-- Bridges of all endpoints are the natural-valued vectors of the same length. -/
private def bridgeSigmaEquiv (a : ℕ) :
    (Σ b, BGW.Probability.WeightedBridge.Bridge a b) ≃ (Fin a → ℕ) where
  toFun x := x.2.1
  invFun p := ⟨∑ i, p i, p, rfl⟩
  left_inv x := by
    obtain ⟨b, p, hp⟩ := x
    subst hp
    rfl
  right_inv _ := rfl

private theorem tsum_mul_normalizer (v : ℕ → ℝ≥0) (a : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' b, g b * (BGW.Probability.WeightedBridge.normalizer v a b : ℝ≥0∞) =
      ∑' p : Fin a → ℕ, g (∑ i, p i) * ∏ i, (v (p i) : ℝ≥0∞) := by
  rw [← (bridgeSigmaEquiv a).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun b => ?_
  rw [tsum_fintype, BGW.Probability.WeightedBridge.normalizer, ENNReal.ofNNReal_finsetSum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [bridgeSigmaEquiv, Equiv.coe_fn_mk, BGW.Probability.WeightedBridge.weight,
    ENNReal.ofNNReal_finsetProd, p.2]

/-- Offspring masses of the black generation obtained by bypassing the white vertices. -/
private noncomputable def reducedOffspring (w : VertexType → ℕ → ℝ≥0) (d : ℕ) : ℝ≥0∞ :=
  ∑' k, (w .even k : ℝ≥0∞) *
    (BGW.Probability.WeightedBridge.normalizer (w .odd) k d : ℝ≥0∞)

private theorem tsum_normalizer_eq_one (v : ℕ → ℝ≥0) (hv : ∑' k, (v k : ℝ≥0∞) = 1)
    (k : ℕ) : ∑' d, (BGW.Probability.WeightedBridge.normalizer v k d : ℝ≥0∞) = 1 := by
  have h := tsum_mul_normalizer v k (fun _ => 1)
  simp only [one_mul] at h
  rw [h, tsum_pi_prod (fun j => (v j : ℝ≥0∞)) k, hv, one_pow]

private theorem tsum_reducedOffspring (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) : ∑' d, reducedOffspring w d = 1 := by
  unfold reducedOffspring
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, tsum_normalizer_eq_one (w .odd) (hprob .odd), mul_one]
  exact hprob .even

private theorem tsum_mul_reducedOffspring (w : VertexType → ℕ → ℝ≥0)
    (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1) :
    ∑' d : ℕ, (d : ℝ≥0∞) * reducedOffspring w d =
      (∑' k : ℕ, (k : ℝ≥0∞) * w .even k) * ∑' k : ℕ, (k : ℝ≥0∞) * w .odd k := by
  have hM : ∀ k, ∑' d : ℕ, (d : ℝ≥0∞) *
      (BGW.Probability.WeightedBridge.normalizer (w .odd) k d : ℝ≥0∞) =
        k * ∑' j : ℕ, (j : ℝ≥0∞) * w .odd j := by
    intro k
    rw [tsum_mul_normalizer (w .odd) k (fun d => (d : ℝ≥0∞))]
    push_cast
    exact tsum_pi_sum_prod (fun j => (w .odd j : ℝ≥0∞)) (hprob .odd) k
  unfold reducedOffspring
  calc ∑' d : ℕ, (d : ℝ≥0∞) * ∑' k, (w .even k : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (w .odd) k d : ℝ≥0∞) =
      ∑' k, (w .even k : ℝ≥0∞) * ∑' d : ℕ, (d : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (w .odd) k d : ℝ≥0∞) := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun k => tsum_congr fun d => by ring
    _ = _ := by
        simp only [hM]
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun k => by ring

private theorem realizable_rootGraftData (t : BGW.PlaneTree) :
    (rootGraftData t).Realizable := by
  constructor
  · change (t.children.map fun u => u.children.length).sum = (rootGrafts t).length
    simp only [rootGrafts, List.length_flatMap, List.length_map]
  · intro u hu
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    rfl

private theorem rootGraftData_injective : Function.Injective rootGraftData := by
  intro t t' h
  obtain ⟨t0, -, huniq⟩ :=
    (rootGraftData_realizable_iff (rootGraftData t)).1 (realizable_rootGraftData t)
  exact (huniq t rfl).trans (huniq t' h.symm).symm

private theorem reduceEvenDepth_eq_node (t : BGW.PlaneTree) :
    reduceEvenDepth t =
      .node ((rootGraftData t).grafts.map fun g => reduceEvenDepth g.tree) := by
  cases t with
  | node ts =>
    rw [← BGW.PlaneTree.node_children (reduceEvenDepth (.node ts)), reduceEvenDepth_children]
    congr 1
    simp only [rootGraftData, rootGrafts, BGW.PlaneTree.children_node, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def]

private theorem twoTypeWeight_even_rootGraftData (w : VertexType → ℕ → ℝ≥0)
    (t : BGW.PlaneTree) :
    twoTypeWeight w ⟨t, .even⟩ = w .even (rootGraftData t).whiteDegree *
      ((rootGraftData t).whiteDegrees.map (w .odd)).prod *
        ((rootGraftData t).grafts.map (twoTypeWeight w)).prod := by
  cases t with
  | node ts =>
    change (parityWeights (w .even) (w .odd) (.node ts)).1 = _
    rw [parityWeights_even_node]
    simp only [rootGraftData, RootGraftData.whiteDegree, rootGrafts,
      BGW.PlaneTree.children_node, List.length_map, List.flatMap_def, List.map_flatten,
      List.prod_flatten, List.map_map, Function.comp_def]
    rw [mul_assoc, ← List.prod_map_mul]
    congr 1
    apply congrArg List.prod
    apply List.map_congr_left
    intro u _
    cases u with
    | node vs =>
      simp only [parityWeights_odd_node, BGW.PlaneTree.children_node, twoTypeWeight]

private theorem coe_prod_map (f : TwoTypeTree → ℝ≥0) (L : List TwoTypeTree) :
    (((L.map f).prod : ℝ≥0) : ℝ≥0∞) = (L.map fun g => (f g : ℝ≥0∞)).prod := by
  induction L with
  | nil => simp
  | cons g L ih => simp [ih]

private theorem tsum_indicator_comp {X Y : Type*} (κ : X → Y) (hκ : Function.Injective κ)
    (S : Set Y) (hS : ∀ y ∈ S, ∃ x, κ x = y) (g : Y → ℝ≥0∞) :
    ∑' y, S.indicator g y = ∑' x, S.indicator g (κ x) := by
  have hsupp : Function.support (S.indicator g) ⊆ Set.range κ := by
    intro y hy
    by_cases hyS : y ∈ S
    · obtain ⟨x, rfl⟩ := hS y hyS
      exact ⟨x, rfl⟩
    · exact absurd (Set.indicator_of_notMem hyS g) hy
  exact (hκ.tsum_eq hsupp).symm

private theorem tsum_forall₂_prod {β : Type*} (P : β → TwoTypeTree → Prop)
    (f : TwoTypeTree → ℝ≥0∞) : ∀ rs : List β,
    ∑' L : List TwoTypeTree, {L : List TwoTypeTree | List.Forall₂ P rs L}.indicator
        (fun L => (L.map f).prod) L =
      (rs.map fun r => ∑' t, {t | P r t}.indicator f t).prod
  | [] => by
      rw [tsum_indicator_comp (fun _ : Unit => ([] : List TwoTypeTree)) (fun _ _ _ => rfl)
        {L : List TwoTypeTree | List.Forall₂ P [] L}
        (fun L hL => ⟨(), (List.forall₂_nil_left_iff.mp hL).symm⟩), tsum_fintype]
      simp
  | r :: rs => by
      rw [tsum_indicator_comp (fun x : TwoTypeTree × List TwoTypeTree => x.1 :: x.2)
        (fun x y h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)
        {L : List TwoTypeTree | List.Forall₂ P (r :: rs) L}
        (fun L hL => by
          obtain ⟨t, L', -, -, rfl⟩ := List.forall₂_cons_left_iff.mp hL
          exact ⟨(t, L'), rfl⟩), ENNReal.tsum_prod', List.map_cons, List.prod_cons,
        ← tsum_forall₂_prod P f rs, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun t => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun L => ?_
      by_cases ht : P r t <;> by_cases hL : List.Forall₂ P rs L <;>
        simp [ht, hL]

private theorem forall₂_right_mem {β γ : Type*} {R : β → γ → Prop} {Q : γ → Prop}
    (hR : ∀ a b, R a b → Q b) :
    ∀ {l : List β} {u : List γ}, List.Forall₂ R l u → ∀ b ∈ u, Q b
  | _, _, .nil => by simp
  | _, _, .cons h hs => by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hR _ _ h
      · exact forall₂_right_mem hR hs b hb

private theorem forall₂_and_of {β γ : Type*} {R : β → γ → Prop} {Q : γ → Prop} :
    ∀ {l : List β} {u : List γ}, List.Forall₂ R l u → (∀ b ∈ u, Q b) →
      List.Forall₂ (fun a b => Q b ∧ R a b) l u
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hq =>
      .cons ⟨hq _ List.mem_cons_self, h⟩
        (forall₂_and_of hs fun b hb => hq b (List.mem_cons_of_mem _ hb))

private theorem tsum_compositions (w : VertexType → ℕ → ℝ≥0) (n : ℕ) :
    ∑' D : List ℕ, {D : List ℕ | D.sum = n}.indicator
        (fun D => (w .even D.length : ℝ≥0∞) * ((D.map (w .odd)).prod : ℝ≥0∞)) D =
      reducedOffspring w n := by
  unfold reducedOffspring
  simp only [← tsum_bridgeList, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun D => ?_
  rw [tsum_eq_single D.length]
  · by_cases hD : D.sum = n
    · rw [Set.indicator_of_mem (s := {D : List ℕ | D.sum = n}) hD,
        Set.indicator_of_mem (s := {D' : List ℕ | D'.length = D.length ∧ D'.sum = n})
          ⟨rfl, hD⟩]
    · rw [Set.indicator_of_notMem (s := {D : List ℕ | D.sum = n}) hD,
        Set.indicator_of_notMem (s := {D' : List ℕ | D'.length = D.length ∧ D'.sum = n})
          (fun h => hD h.2), mul_zero]
  · intro k hk
    rw [Set.indicator_of_notMem (s := {D' : List ℕ | D'.length = k ∧ D'.sum = n})
      (fun h => hk h.1.symm), mul_zero]

private theorem tsum_reduce_fiber (w : VertexType → ℕ → ℝ≥0) (R : BGW.PlaneTree) :
    ∑' t : BGW.PlaneTree, {t | reduceEvenDepth t = R}.indicator
        (fun t => (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞)) t =
      BGW.PlaneTree.weight (reducedOffspring w) R := by
  induction R with
  | node rs ih =>
    let P : BGW.PlaneTree → TwoTypeTree → Prop := fun r g =>
      g.rootType = .even ∧ r = reduceEvenDepth g.tree
    let S : Set RootGraftData :=
      {d | d.whiteDegrees.sum = d.grafts.length ∧ List.Forall₂ P rs d.grafts}
    let W : RootGraftData → ℝ≥0∞ := fun d => (w .even d.whiteDegree : ℝ≥0∞) *
      ((d.whiteDegrees.map (w .odd)).prod : ℝ≥0∞) *
        (d.grafts.map fun g => (twoTypeWeight w g : ℝ≥0∞)).prod
    have hpt : ∀ t : BGW.PlaneTree, {t | reduceEvenDepth t = .node rs}.indicator
        (fun t => (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞)) t = S.indicator W (rootGraftData t) := by
      intro t
      have hmem : reduceEvenDepth t = .node rs ↔ rootGraftData t ∈ S := by
        rw [reduceEvenDepth_eq_node, BGW.PlaneTree.node_inj]
        have hiff : ((rootGraftData t).grafts.map fun g => reduceEvenDepth g.tree) = rs ↔
            List.Forall₂ (fun r g => r = reduceEvenDepth g.tree) rs (rootGraftData t).grafts := by
          rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
        rw [hiff]
        constructor
        · intro h
          exact ⟨(realizable_rootGraftData t).1, forall₂_and_of h (realizable_rootGraftData t).2⟩
        · rintro ⟨-, h⟩
          exact h.imp fun _ _ hh => hh.2
      by_cases ht : reduceEvenDepth t = .node rs
      · rw [Set.indicator_of_mem (s := {t | reduceEvenDepth t = .node rs}) ht,
          Set.indicator_of_mem (hmem.1 ht)]
        simp only [W, twoTypeWeight_even_rootGraftData, ENNReal.coe_mul, coe_prod_map]
      · rw [Set.indicator_of_notMem (s := {t | reduceEvenDepth t = .node rs}) ht,
          Set.indicator_of_notMem fun h => ht (hmem.2 h)]
    have hS : ∀ d ∈ S, ∃ t, rootGraftData t = d := by
      rintro d ⟨hsum, hP⟩
      have hreal : d.Realizable :=
        ⟨hsum, forall₂_right_mem (fun _ _ h => h.1) hP⟩
      obtain ⟨t, ht, -⟩ := (rootGraftData_realizable_iff d).1 hreal
      exact ⟨t, ht⟩
    have hfac : ∀ (D : List ℕ) (L : List TwoTypeTree), S.indicator W ⟨D, L⟩ =
        {D : List ℕ | D.sum = rs.length}.indicator
          (fun D => (w .even D.length : ℝ≥0∞) * ((D.map (w .odd)).prod : ℝ≥0∞)) D *
        {L : List TwoTypeTree | List.Forall₂ P rs L}.indicator
          (fun L => (L.map fun g => (twoTypeWeight w g : ℝ≥0∞)).prod) L := by
      intro D L
      by_cases hL : List.Forall₂ P rs L
      · have hlen : rs.length = L.length := hL.length_eq
        by_cases hD : D.sum = rs.length
        · rw [Set.indicator_of_mem (show (⟨D, L⟩ : RootGraftData) ∈ S from
              ⟨hD.trans hlen, hL⟩),
            Set.indicator_of_mem (s := {D : List ℕ | D.sum = rs.length}) hD,
            Set.indicator_of_mem (s := {L : List TwoTypeTree | List.Forall₂ P rs L}) hL]
          rfl
        · rw [Set.indicator_of_notMem (show (⟨D, L⟩ : RootGraftData) ∉ S from
              fun h => hD (h.1.trans hlen.symm)),
            Set.indicator_of_notMem (s := {D : List ℕ | D.sum = rs.length}) hD, zero_mul]
      · rw [Set.indicator_of_notMem (show (⟨D, L⟩ : RootGraftData) ∉ S from fun h => hL h.2),
          Set.indicator_of_notMem (s := {L : List TwoTypeTree | List.Forall₂ P rs L}) hL,
          mul_zero]
    have hchild : ∀ r ∈ rs, ∑' g : TwoTypeTree, {g | P r g}.indicator
        (fun g => (twoTypeWeight w g : ℝ≥0∞)) g = BGW.PlaneTree.weight (reducedOffspring w) r := by
      intro r hr
      rw [tsum_indicator_comp (fun t : BGW.PlaneTree => (⟨t, .even⟩ : TwoTypeTree))
        (fun _ _ h => congrArg TwoTypeTree.tree h) _
        (fun g hg => ⟨g.tree, TwoTypeTree.ext rfl hg.1.symm⟩), ← ih r hr]
      refine tsum_congr fun t => ?_
      by_cases ht : reduceEvenDepth t = r
      · rw [Set.indicator_of_mem (show (⟨t, .even⟩ : TwoTypeTree) ∈ {g | P r g} from
            ⟨rfl, ht.symm⟩), Set.indicator_of_mem (s := {t | reduceEvenDepth t = r}) ht]
      · rw [Set.indicator_of_notMem (show (⟨t, .even⟩ : TwoTypeTree) ∉ {g | P r g} from
            fun h => ht h.2.symm), Set.indicator_of_notMem (s := {t | reduceEvenDepth t = r}) ht]
    rw [tsum_congr hpt, ← tsum_indicator_comp rootGraftData rootGraftData_injective S hS,
      tsum_rootGraftData]
    simp only [hfac, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [tsum_compositions, tsum_forall₂_prod, BGW.PlaneTree.weight_node,
      List.map_congr_left hchild]

private theorem tsum_twoTypeWeight_even_eq_one (w : VertexType → ℕ → ℝ≥0)
    (hwpos : ∀ c k, 0 < w c k) (hprob : ∀ c, (∑' k, (w c k : ℝ≥0∞)) = 1)
    (hmean : (∑' k : ℕ, (k : ℝ≥0∞) * w .even k) * (∑' k : ℕ, (k : ℝ≥0∞) * w .odd k) = 1) :
    ∑' t : BGW.PlaneTree, (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞) = 1 := by
  have hsplit : ∀ t : BGW.PlaneTree, (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞) =
      ∑' R, {t | reduceEvenDepth t = R}.indicator
        (fun t => (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞)) t := by
    intro t
    rw [tsum_eq_single (reduceEvenDepth t)]
    · rw [Set.indicator_of_mem (s := {t' | reduceEvenDepth t' = reduceEvenDepth t}) rfl]
    · intro R hR
      exact Set.indicator_of_notMem (s := {t' | reduceEvenDepth t' = R}) (fun h => hR h.symm) _
  rw [tsum_congr hsplit, ENNReal.tsum_comm]
  simp only [tsum_reduce_fiber]
  let μ : PMF ℕ := ⟨reducedOffspring w,
    ENNReal.summable.hasSum_iff.mpr (tsum_reducedOffspring w hprob)⟩
  have hμ : ∀ d, μ.toMeasure {d} = reducedOffspring w d := fun d =>
    PMF.toMeasure_apply_singleton μ d (measurableSet_singleton d)
  have hm : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure ≤ 1 := by
    rw [lintegral_countable']
    simp only [hμ]
    rw [tsum_mul_reducedOffspring w hprob, hmean]
  have hne : μ.toMeasure {1} ≠ 1 := by
    rw [hμ]
    intro h1
    have h0 : (w .even 0 : ℝ≥0∞) ≤ reducedOffspring w 0 := by
      unfold reducedOffspring
      have := ENNReal.le_tsum (f := fun k => (w .even k : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (w .odd) k 0 : ℝ≥0∞)) 0
      simpa [BGW.Probability.WeightedBridge.normalizer_empty] using this
    have hpos : (0 : ℝ≥0∞) < w .even 0 := by exact_mod_cast hwpos .even 0
    have hle : reducedOffspring w 0 + reducedOffspring w 1 ≤ 1 := by
      have := ENNReal.sum_le_tsum (f := reducedOffspring w) {0, 1}
      rw [Finset.sum_pair (by decide), tsum_reducedOffspring w hprob] at this
      exact this
    rw [h1] at hle
    have : reducedOffspring w 0 = 0 := by
      have h' : reducedOffspring w 0 + 1 ≤ 0 + 1 := by simpa using hle
      exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h') zero_le
    exact absurd (h0.trans_eq this) (not_le.mpr hpos)
  have h := BGW.LocallyFinite.tsum_weight_eq_one μ.toMeasure hm hne
  simp only [hμ] at h
  exact h

private theorem forall₂_replicate_iff {Q : TwoTypeTree → Prop} :
    ∀ (n : ℕ) (L : List TwoTypeTree),
      List.Forall₂ (fun (_ : Unit) g => Q g) (List.replicate n ()) L ↔
        L.length = n ∧ ∀ g ∈ L, Q g
  | 0, L => by
      rw [List.replicate_zero, List.forall₂_nil_left_iff]
      constructor
      · rintro rfl
        simp
      · rintro ⟨h, -⟩
        exact List.eq_nil_of_length_eq_zero h
  | n + 1, [] => by
      constructor
      · intro h
        cases h
      · rintro ⟨h, -⟩
        simp at h
  | n + 1, g :: L => by
      rw [List.replicate_succ, List.forall₂_cons, forall₂_replicate_iff n L]
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.forall_mem_cons]
      tauto

private theorem tsum_orderedBlackForestNormalizer (w : VertexType → ℕ → ℝ≥0)
    (hQ : ∑' t : BGW.PlaneTree, (twoTypeWeight w ⟨t, .even⟩ : ℝ≥0∞) = 1) (n : ℕ) :
    ∑' V, ∑' U, (orderedBlackForestNormalizer w n V U : ℝ≥0∞) = 1 := by
  simp only [← tsum_forestList]
  rw [ENNReal.tsum_comm]
  have hinner : ∀ U, ∑' V, ∑' L : List TwoTypeTree,
      {L : List TwoTypeTree | L.length = n ∧ GraftListValid V U L}.indicator
        (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      ∑' L : List TwoTypeTree, ∑' V,
      {L : List TwoTypeTree | L.length = n ∧ GraftListValid V U L}.indicator
        (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L := fun U => ENNReal.tsum_comm
  simp only [hinner]
  rw [ENNReal.tsum_comm]
  have hpt : ∀ L : List TwoTypeTree, ∑' U, ∑' V,
      {L : List TwoTypeTree | L.length = n ∧ GraftListValid V U L}.indicator
        (fun L => ((L.map (twoTypeWeight w)).prod : ℝ≥0∞)) L =
      {L : List TwoTypeTree | List.Forall₂ (fun (_ : Unit) g => g.rootType = .even)
        (List.replicate n ()) L}.indicator
        (fun L => (L.map fun g => (twoTypeWeight w g : ℝ≥0∞)).prod) L := by
    intro L
    rw [tsum_eq_single (L.map fun t => count t .odd).sum, tsum_eq_single
      (L.map fun t => count t .even).sum]
    · by_cases hL : L.length = n ∧ ∀ g ∈ L, g.rootType = .even
      · rw [Set.indicator_of_mem (show L ∈ {L' : List TwoTypeTree | L'.length = n ∧
            GraftListValid (L.map fun t => count t .even).sum
              (L.map fun t => count t .odd).sum L'} from ⟨hL.1, hL.2, rfl, rfl⟩),
          Set.indicator_of_mem (show L ∈ {L : List TwoTypeTree | List.Forall₂
            (fun (_ : Unit) g => g.rootType = .even) (List.replicate n ()) L} from
            (forall₂_replicate_iff n L).2 hL), coe_prod_map]
      · rw [Set.indicator_of_notMem (show L ∉ {L' : List TwoTypeTree | L'.length = n ∧
            GraftListValid (L.map fun t => count t .even).sum
              (L.map fun t => count t .odd).sum L'} from fun h => hL ⟨h.1, h.2.1⟩),
          Set.indicator_of_notMem (show L ∉ {L : List TwoTypeTree | List.Forall₂
            (fun (_ : Unit) g => g.rootType = .even) (List.replicate n ()) L} from
            fun h => hL ((forall₂_replicate_iff n L).1 h))]
    · intro V hV
      exact Set.indicator_of_notMem (fun h => hV h.2.2.1.symm) _
    · intro U hU
      refine ENNReal.tsum_eq_zero.mpr fun V => ?_
      exact Set.indicator_of_notMem (fun h => hU h.2.2.2.symm) _
  simp only [hpt]
  rw [tsum_forall₂_prod, List.map_replicate, List.prod_replicate]
  have hQ' : ∑' g : TwoTypeTree, {g : TwoTypeTree | g.rootType = .even}.indicator
      (fun g => (twoTypeWeight w g : ℝ≥0∞)) g = 1 := by
    rw [tsum_indicator_comp (fun t : BGW.PlaneTree => (⟨t, .even⟩ : TwoTypeTree))
      (fun _ _ h => congrArg TwoTypeTree.tree h) _
      (fun g hg => ⟨g.tree, TwoTypeTree.ext rfl hg.symm⟩), ← hQ]
    exact tsum_congr fun t =>
      Set.indicator_of_mem (show (⟨t, .even⟩ : TwoTypeTree) ∈
        {g : TwoTypeTree | g.rootType = .even} from rfl) _
  rw [hQ', one_pow]

private theorem ennreal_mean_eq {v : ℕ → ℝ≥0} {x : ℝ} (hx : 0 < x)
    (h : (∑' k : ℕ, (k : ℝ) * v k) = x) :
    ∑' k : ℕ, (k : ℝ≥0∞) * v k = ENNReal.ofReal x := by
  have hs : Summable (fun k : ℕ => (k : ℝ) * v k) := by
    by_contra hns
    rw [tsum_eq_zero_of_not_summable hns] at h
    linarith
  rw [← h, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

section Bulk

variable (w : ℕ → VertexType → ℕ → ℝ≥0) (wlim : VertexType → ℕ → ℝ≥0)
  (m K : ℕ → ℕ) (γ : ℝ)

variable
  (hm : Tendsto m atTop atTop)
  (hγ0 : 0 < γ) (hγ1 : γ < 1)
  (hratio : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ))
  (h : ∀ j, 0 < rootCountNormalizer
    (Function.update (w j) .even (degreeShift (w j .even)))
      (w j) .even (m j - K j) (K j + 1))
  (hw : ∀ c k, Tendsto (fun j => w j c k) atTop (𝓝 (wlim c k)))
  (hwpos : ∀ c k, 0 < wlim c k)
  (hprob : ∀ c, (∑' k, (wlim c k : ℝ≥0∞)) = 1)
  (hblack : (∑' k : ℕ, (k : ℝ) * wlim .even k) = γ / (1 - γ))
  (hwhite : (∑' k : ℕ, (k : ℝ) * wlim .odd k) = (1 - γ) / γ)
  (hLLT : ∀ a U V : ℕ, Tendsto (fun j =>
    (countNormalizer (w j) .even (m j - K j - 1 - V) (K j + 1 - a - U) : ℝ) /
      rootCountNormalizer (Function.update (w j) .even (degreeShift (w j .even)))
        (w j) .even (m j - K j) (K j + 1)) atTop (𝓝 γ))

include hγ0 hγ1 hwpos hprob hblack hwhite in
/-- The fixed-atom limits have total mass one. The limiting black grandchildren law is critical
and nondegenerate, so ordinary finite black forests have mass one. Summing over their totals
and then over white blocks gives the size-biased root normalization. -/
theorem rootSummaryLimitMass_sum :
    (∑' s, rootSummaryLimitMass wlim γ s) = 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have he := ennreal_mean_eq (div_pos hγ0 h1γ) hblack
  have ho := ennreal_mean_eq (div_pos h1γ hγ0) hwhite
  have hmean : (∑' k : ℕ, (k : ℝ≥0∞) * wlim .even k) *
      (∑' k : ℕ, (k : ℝ≥0∞) * wlim .odd k) = 1 := by
    rw [he, ho, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have hF := tsum_orderedBlackForestNormalizer wlim
    (tsum_twoTypeWeight_even_eq_one wlim hwpos hprob hmean)
  have hstep : ∀ a b, ∑' U, ∑' V, rootSummaryLimitMass wlim γ ((a, b), (U, V)) =
      ENNReal.ofReal γ * ((degreeShift (wlim .even) a : ℝ≥0) : ℝ≥0∞) *
        (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ≥0∞) * b := by
    intro a b
    have hval : ∀ U V, rootSummaryLimitMass wlim γ ((a, b), (U, V)) =
        ENNReal.ofReal γ * ((degreeShift (wlim .even) a : ℝ≥0) : ℝ≥0∞) *
          (BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ≥0∞) * b *
            (orderedBlackForestNormalizer wlim (b - 1) V U : ℝ≥0∞) := fun _ _ => rfl
    simp only [hval, ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm, hF, mul_one]
  have hb : ∀ a, ∑' b, ((BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ≥0) :
      ℝ≥0∞) * b = a * ∑' k : ℕ, (k : ℝ≥0∞) * wlim .odd k := by
    intro a
    have h1 := tsum_mul_normalizer (wlim .odd) a (fun d => (d : ℝ≥0∞))
    push_cast at h1
    rw [← tsum_pi_sum_prod (fun j => (wlim .odd j : ℝ≥0∞)) (hprob .odd) a, ← h1]
    exact tsum_congr fun b => mul_comm _ _
  have ha : ∑' a : ℕ, ((degreeShift (wlim .even) a : ℝ≥0) : ℝ≥0∞) * a =
      ∑' k : ℕ, (k : ℝ≥0∞) * wlim .even k + 1 := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [degreeShift_zero, degreeShift_succ, ENNReal.coe_zero, zero_mul, zero_add,
      Nat.cast_add, Nat.cast_one, mul_add, mul_one, ENNReal.tsum_add, hprob .even]
    rw [show (∑' k : ℕ, (wlim .even k : ℝ≥0∞) * k) = ∑' k : ℕ, (k : ℝ≥0∞) * wlim .even k from
      tsum_congr fun k => mul_comm _ _]
  calc (∑' s, rootSummaryLimitMass wlim γ s) =
      ∑' a : ℕ, ∑' b : ℕ, ∑' U : ℕ, ∑' V : ℕ, rootSummaryLimitMass wlim γ ((a, b), (U, V)) := by
        rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
        refine tsum_congr fun a => tsum_congr fun b => ?_
        rw [ENNReal.tsum_prod']
    _ = ENNReal.ofReal γ * ∑' a : ℕ, ((degreeShift (wlim .even) a : ℝ≥0) : ℝ≥0∞) *
          ∑' b : ℕ, ((BGW.Probability.WeightedBridge.normalizer (wlim .odd) a b : ℝ≥0) :
            ℝ≥0∞) * b := by
        simp only [hstep, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun a => tsum_congr fun b => by ring
    _ = ENNReal.ofReal γ * (∑' k : ℕ, (k : ℝ≥0∞) * wlim .odd k) *
          (∑' k : ℕ, (k : ℝ≥0∞) * wlim .even k + 1) := by
        simp only [hb]
        rw [← ha, mul_assoc,
          ← ENNReal.tsum_mul_left (a := ∑' k : ℕ, (k : ℝ≥0∞) * wlim .odd k)]
        congr 1
        exact tsum_congr fun a => by ring
    _ = 1 := by
        rw [he, ho, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
          ← ENNReal.ofReal_mul hγ0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring


include hm hγ0 hγ1 hratio hw hwpos hprob hblack hwhite hLLT in
/-- One eventual bound for `a,b,U,V` with a nonempty graft forest in the bulk
[FerayKortchemski2018] regime.
The fixed-atom calculation and unit mass supply tightness. The [FerayKortchemski2018]
square-root regime follows
from the positive limiting ratio and `m → ∞`. -/
theorem shiftedRootData_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℕ, ∀ᶠ j in atTop,
      1 - ENNReal.ofReal ε ≤
        (shiftedRootDataLaw (w j) (m j - K j) (K j + 1) (h j)).toOuterMeasure
          {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
            (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C} := by
  have hsum := rootSummaryLimitMass_sum wlim γ hγ0 hγ1 hwpos hprob hblack hwhite
  have hlt : 1 - ENNReal.ofReal ε < ∑' s, rootSummaryLimitMass wlim γ s := by
    rw [hsum]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hε).ne'
  rw [ENNReal.tsum_eq_iSup_sum] at hlt
  obtain ⟨F, hF⟩ := lt_iSup_iff.mp hlt
  let C : ℕ := F.sup fun s => s.1.1 + s.1.2 + s.2.1 + s.2.2
  let B : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (C + 1) ×ˢ Finset.Icc 1 C) ×ˢ (Finset.range (C + 1) ×ˢ Finset.range (C + 1))
  have hzero : ∀ s : (ℕ × ℕ) × (ℕ × ℕ), s.1.2 = 0 → rootSummaryLimitMass wlim γ s = 0 := by
    rintro ⟨⟨a, b⟩, ⟨U, V⟩⟩ hb
    simp only at hb
    subst hb
    simp [rootSummaryLimitMass]
  have hFB : ∑ s ∈ F, rootSummaryLimitMass wlim γ s ≤
      ∑ s ∈ B, rootSummaryLimitMass wlim γ s := by
    rw [← Finset.sum_filter_of_ne (p := fun s : (ℕ × ℕ) × (ℕ × ℕ) => 0 < s.1.2)
      (fun s _ hs => Nat.pos_of_ne_zero fun h0 => hs (hzero s h0))]
    apply Finset.sum_le_sum_of_subset
    intro s hs
    obtain ⟨hsF, hb⟩ := Finset.mem_filter.mp hs
    have hle : s.1.1 + s.1.2 + s.2.1 + s.2.2 ≤ C :=
      Finset.le_sup (f := fun s : (ℕ × ℕ) × (ℕ × ℕ) => s.1.1 + s.1.2 + s.2.1 + s.2.2) hsF
    simp only [B, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hB : Tendsto (fun j => ∑ s ∈ B,
      rootConditioningSummaryLaw (w j) (m j - K j) (K j + 1) (h j) s) atTop
      (𝓝 (∑ s ∈ B, rootSummaryLimitMass wlim γ s)) :=
    tendsto_finsetSum _ fun s _ =>
      rootConditioningSummaryLaw_tendsto_apply w wlim m K γ hm hγ0 hγ1 hratio h hw hLLT s
  refine ⟨C, ?_⟩
  filter_upwards [hB.eventually (lt_mem_nhds (hF.trans_le hFB))] with j hj
  refine hj.le.trans (le_of_eq ?_)
  have hset : {d : RootGraftData | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
      (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C} =
      rootConditioningSummary ⁻¹' (B : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, B, Finset.mem_product,
      Finset.mem_range, Finset.mem_Icc, rootConditioningSummary]
    constructor
    · intro hd
      omega
    · intro hd
      omega
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_finset]
  rfl

include hm hγ0 hγ1 hratio hw hwpos hprob hblack hwhite hLLT in
/-- The selected black and white counts differ from the full cell by a quantity negligible on
any diverging scale. The same holds for the remainder, jointly with positive graft count. -/
theorem dominantGraft_counts (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j =>
      ((shiftedRootDataLaw (w j) (m j - K j) (K j + 1) (h j)).toOuterMeasure
        {d | 0 < d.graftCount ∧
          |(dominantGraftCounts d).1 - (((m j - K j : ℕ) : ℝ))| ≤ ε * scale j ∧
          |(dominantGraftCounts d).2 - ((K j + 1 : ℕ) : ℝ)| ≤ ε * scale j ∧
          ((nonDominantCounts d).1 + (nonDominantCounts d).2 : ℕ) ≤ ε * scale j}).toReal)
      atTop (𝓝 1) := by
  set P : ℕ → ℝ≥0∞ := fun j =>
    (shiftedRootDataLaw (w j) (m j - K j) (K j + 1) (h j)).toOuterMeasure
      {d | 0 < d.graftCount ∧
        |(dominantGraftCounts d).1 - (((m j - K j : ℕ) : ℝ))| ≤ ε * scale j ∧
        |(dominantGraftCounts d).2 - ((K j + 1 : ℕ) : ℝ)| ≤ ε * scale j ∧
        ((nonDominantCounts d).1 + (nonDominantCounts d).2 : ℕ) ≤ ε * scale j} with hP
  have hP1 : ∀ j, P j ≤ 1 := fun j => (measure_mono (Set.subset_univ _)).trans_eq
    ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
  have hev : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ j in atTop, 1 - δ ≤ (P j).toReal := by
    intro δ hδ hδ1
    obtain ⟨C, hC⟩ := shiftedRootData_tight w wlim m K γ hm hγ0 hγ1 hratio h hw hwpos hprob
      hblack hwhite hLLT hδ
    filter_upwards [hC, hscale.eventually_ge_atTop ((2 * C + 1 : ℝ) / ε)] with j hj hsj
    have hεs : (2 * C + 1 : ℝ) ≤ ε * scale j := by
      rw [div_le_iff₀ hε] at hsj
      linarith
    have hmono : (shiftedRootDataLaw (w j) (m j - K j) (K j + 1) (h j)).toOuterMeasure
        {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
          (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C} ≤ P j := by
      apply PMF.toOuterMeasure_mono
      rintro d ⟨⟨hb, ha, -, hU, hV⟩, hd⟩
      unfold shiftedRootDataLaw at hd
      obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hd
      have hvalid := dominantGraftCounts_eq t hb
      dsimp only at hvalid
      rcases hnd : nonDominantCounts (rootGraftData t.1.tree) with ⟨U, V⟩
      rw [hnd] at hvalid hU hV
      obtain ⟨hVN, haU, hc⟩ := hvalid
      simp only at hU hV hVN haU hc
      refine ⟨hb, ?_, ?_, ?_⟩
      · rw [hc]
        have e1 : (((m j - K j - 1 - V : ℕ)) : ℝ) = ((m j - K j : ℕ) : ℝ) - 1 - V := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          simp
        simp only
        rw [e1, abs_le]
        have hVC : (V : ℝ) ≤ C := by exact_mod_cast hV
        constructor <;> linarith
      · rw [hc]
        have e2 : (((K j + 1 - (rootGraftData t.1.tree).whiteDegree - U : ℕ)) : ℝ) =
            ((K j + 1 : ℕ) : ℝ) - (rootGraftData t.1.tree).whiteDegree - U := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        simp only
        rw [e2, abs_le]
        have hUC : (U : ℝ) ≤ C := by exact_mod_cast hU
        have haC : ((rootGraftData t.1.tree).whiteDegree : ℝ) ≤ C := by exact_mod_cast ha
        constructor <;> linarith
      · have hUC : (U : ℝ) ≤ C := by exact_mod_cast hU
        have hVC : (V : ℝ) ≤ C := by exact_mod_cast hV
        rw [hnd]
        push_cast
        linarith
    have hge := hj.trans hmono
    have hne : P j ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hP1 j)
    calc 1 - δ = (1 - ENNReal.ofReal δ).toReal := by
          rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hδ1) ENNReal.one_ne_top,
            ENNReal.toReal_one, ENNReal.toReal_ofReal hδ.le]
      _ ≤ (P j).toReal := ENNReal.toReal_mono hne hge
  rw [tendsto_order]
  constructor
  · intro a ha
    have hδ : 0 < min ((1 - a) / 2) 1 := lt_min (by linarith) one_pos
    filter_upwards [hev _ hδ (min_le_right _ _)] with j hj
    have := min_le_left ((1 - a) / 2) 1
    linarith
  · intro a ha
    refine Filter.Eventually.of_forall fun j => lt_of_le_of_lt ?_ ha
    have := ENNReal.toReal_mono ENNReal.one_ne_top (hP1 j)
    rwa [ENNReal.toReal_one] at this

end Bulk

end BGW.Multitype.TwoType
