/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.GaussianIdentification
import Mathlib.Data.List.OfFn

/-!
# Narrow checks for the Gaussian trunk identification

The uniform offspring law on `{0,1,2}` supplies exact size-three trunk atoms, deterministic
height and branching checks, finite per-degree defect sums, mirror identities, and a genuine
finite-variance instance of the final averaged-DFS identification.
-/

@[expose] public section

noncomputable section

open BGW BGW.PlaneTree BGW.StableTrees BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Classical ENNReal NNReal

namespace BGWTest

open BGW.Spine BGW.Looptrees BGW.StableTrees.Attraction

private def f012 : ℕ → ℝ≥0∞ := fun k => if k < 3 then (3 : ℝ≥0∞)⁻¹ else 0

private theorem f012_zero {k : ℕ} (hk : k ∉ ({0, 1, 2} : Finset ℕ)) : f012 k = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [f012, show 3 ≤ k by omega]

private theorem three_inv_mul : (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private noncomputable def μ012 : PMF ℕ := PMF.ofFinset f012 {0, 1, 2} (by
  norm_num [f012]
  calc
    _ = (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by ring
    _ = 1 := three_inv_mul)
  (fun k hk => f012_zero hk)

private theorem μ012_apply (k : ℕ) : μ012 k = f012 k := rfl

private theorem μ012_apply_real (k : ℕ) :
    (μ012 k).toReal = if k < 3 then (1 / 3 : ℝ) else 0 := by
  by_cases hk : k < 3 <;> simp [μ012_apply, f012, hk]

private theorem μ012_critical : IsCritical μ012 := by
  change ∑' k : ℕ, (k : ℝ≥0∞) * μ012 k = 1
  rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
  · norm_num [μ012_apply, f012]
    calc
      _ = (3 : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := three_inv_mul
  · intro k hk
    simp [μ012_apply, f012_zero hk]

private theorem μ012_nondegenerate : μ012 1 ≠ 1 := by norm_num [μ012_apply, f012]

private theorem μ012_admissible_one : Admissible μ012 1 := by
  apply (bienaymeLaw_sizeEvent_ne_zero_iff _ _).2
  refine ⟨PlaneTree.leaf, by rfl, ?_⟩
  rw [PlaneTree.weight_leaf, μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  norm_num [μ012_apply, f012]

private def chain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [chain k]

private theorem chain_size (k : ℕ) : (chain k).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chain, ih]; omega

private theorem μ012_admissible (k : ℕ) : Admissible μ012 (k + 1) := by
  apply (bienaymeLaw_sizeEvent_ne_zero_iff _ _).2
  refine ⟨chain k, chain_size k, ?_⟩
  simp_rw [fun d => μ012.toMeasure_apply_singleton d (measurableSet_singleton d)]
  induction k with
  | zero => simp [chain, PlaneTree.weight_leaf, μ012_apply, f012]
  | succ k ih =>
    simpa [chain, PlaneTree.weight_node, μ012_apply, f012] using
      mul_ne_zero (show μ012 1 ≠ 0 by norm_num [μ012_apply, f012]) ih

private theorem μ012_second_moment_integrable :
    Integrable (fun k : ℕ => (k : ℝ) ^ 2) μ012.toMeasure := by
  rw [← Measure.sum_smul_dirac μ012.toMeasure]
  simp_rw [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  apply integrable_sum_dirac (fun k => PMF.apply_ne_top μ012 k)
  have hs : Summable (fun k : ℕ => (μ012 k).toReal * ‖(k : ℝ) ^ 2‖) := by
    apply summable_of_ne_finset_zero (s := ({0, 1, 2} : Finset ℕ))
    intro k hk
    have hk0 : μ012 k = 0 := by simpa [μ012_apply] using f012_zero hk
    simp [hk0]
  convert hs using 1

private theorem μ012_memLp : MemLp (fun k : ℕ => (k : ℝ)) 2 μ012.toMeasure :=
  (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
    μ012_second_moment_integrable

private noncomputable def B012 : ℕ → ℝ := norming (stepLaw μ012) 2

private theorem stable012 : StableDomain μ012 2 B012 :=
  Attraction.stableDomain_norming_finiteVariance μ012_critical μ012_nondegenerate μ012_memLp

private def chain3 : PlaneTree := chain 2
private def fork3 : PlaneTree := PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]

private theorem chain3_size : chain3.size = 3 := by simp [chain3, chain_size]
private theorem fork3_size : fork3.size = 3 := by simp [fork3]

private theorem eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons s ss =>
      have hs := PlaneTree.size_pos s
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem eq_chain2_of_size_eq_two {t : PlaneTree} (ht : t.size = 2) :
    t = chain 1 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 1 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        rw [eq_leaf_of_size_eq_one hs]
        rfl
      | cons u us =>
        have hs := PlaneTree.size_pos s
        have hu := PlaneTree.size_pos u
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega

private theorem size3_cases (t : PlaneTree) (ht : t.size = 3) :
    t = chain3 ∨ t = fork3 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons s ss =>
      cases ss with
      | nil =>
        have hs : s.size = 2 := by
          simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil] at ht
          omega
        exact Or.inl (by rw [chain3, eq_chain2_of_size_eq_two hs]; rfl)
      | cons u us =>
        cases us with
        | nil =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hs1 : s.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          have hu1 : u.size = 1 := by
            simp only [PlaneTree.size_node, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil] at ht
            omega
          exact Or.inr (by rw [eq_leaf_of_size_eq_one hs1, eq_leaf_of_size_eq_one hu1]; rfl)
        | cons v vs =>
          have hs := PlaneTree.size_pos s
          have hu := PlaneTree.size_pos u
          have hv := PlaneTree.size_pos v
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private theorem chain3_ne_fork3 : chain3 ≠ fork3 := by
  intro h
  have hc := congrArg PlaneTree.rootDegree h
  norm_num [chain3, chain, fork3, PlaneTree.rootDegree] at hc

private theorem tsum_size3 (f : {t : PlaneTree // t.size = 3} → ℝ≥0∞) :
    ∑' t, f t = f ⟨chain3, chain3_size⟩ + f ⟨fork3, fork3_size⟩ := by
  classical
  rw [tsum_eq_sum (s := {⟨chain3, chain3_size⟩, ⟨fork3, fork3_size⟩}) ?_]
  · exact Finset.sum_pair (fun h => chain3_ne_fork3 (congrArg Subtype.val h))
  · intro t ht
    rcases size3_cases t.1 t.2 with h | h
    · have heq : t = ⟨chain3, chain3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim
    · have heq : t = ⟨fork3, fork3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim

private theorem chain3_weight : PlaneTree.weight (fun d => μ012 d) chain3 = 1 / 27 := by
  norm_num [chain3, chain, PlaneTree.weight_node, PlaneTree.leaf, μ012_apply, f012,
    PlaneTree.rootDegree, div_eq_mul_inv, ← ENNReal.mul_inv]

private theorem fork3_weight : PlaneTree.weight (fun d => μ012 d) fork3 = 1 / 27 := by
  norm_num [fork3, PlaneTree.weight_node, PlaneTree.leaf, μ012_apply, f012,
    PlaneTree.rootDegree, div_eq_mul_inv, ← ENNReal.mul_inv]

private theorem size3_mass : bienaymeLaw μ012.toMeasure (sizeEvent 3) = 2 / 27 := by
  classical
  rw [bienaymeLaw_sizeEvent]
  simp only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [tsum_eq_sum (s := {chain3, fork3}) ?_]
  · rw [Finset.sum_pair chain3_ne_fork3, chain3_weight, fork3_weight]
    simp [chain3_size, fork3_size]
    norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]
    ring
  · intro t ht
    have hsize : t.size ≠ 3 := by
      intro h
      rcases size3_cases t h with rfl | rfl <;> simp at ht
    simp [hsize]

private theorem size3_admissible : Admissible μ012 3 := μ012_admissible 2

private theorem chain3_addresses (u : List ℕ) (hu : chain3.IsVertex u) :
    u = [] ∨ u = [0] ∨ u = [0, 0] := by
  have hm := (PlaneTree.mem_vertices_iff chain3 u).2 hu
  simpa [chain3, chain, PlaneTree.vertices_node, PlaneTree.leaf] using hm

private theorem fork3_addresses (u : List ℕ) (hu : fork3.IsVertex u) :
    u = [] ∨ u = [0] ∨ u = [1] := by
  have hm := (PlaneTree.mem_vertices_iff fork3 u).2 hu
  simpa [fork3, PlaneTree.vertices_node, PlaneTree.leaf] using hm

private def rootV (τ : PlaneTree) : τ.Vertex := ⟨[], PlaneTree.isVertex_nil _⟩

private theorem trunk_card_one (τ : PlaneTree) (s : List SpineStep)
    (hroot : trunkSteps τ [] = s)
    (hunique : ∀ u : List ℕ, τ.IsVertex u → trunkSteps τ u = s → u = []) :
    (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨rootV τ, Finset.ext ?_⟩
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    apply Subtype.ext
    exact hunique v.1 v.2 hv
  · intro hv
    rw [show v = rootV τ from hv]
    exact hroot

private theorem trunk_card_zero (τ : PlaneTree) (s : List SpineStep)
    (hnone : ∀ u : List ℕ, τ.IsVertex u → trunkSteps τ u ≠ s) :
    (Finset.univ.filter (fun v : τ.Vertex => trunkSteps τ v.1 = s)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv htr
  exact hnone v.1 v.2 (by simpa using htr)

private def sCherry : List SpineStep := [⟨(2, 1), by decide⟩]
private def sUnary : List SpineStep := [⟨(1, 1), by decide⟩]

private theorem chain3_empty_card :
    (Finset.univ.filter (fun v : chain3.Vertex => trunkSteps chain3 v.1 = [])).card = 1 := by
  apply trunk_card_one chain3 [] (by simp [trunkSteps])
  intro u hu htr
  rcases chain3_addresses u hu with rfl | rfl | rfl
  · rfl
  · simp [trunkSteps, chain3, chain, PlaneTree.children_node] at htr
  · simp [trunkSteps, chain3, chain, PlaneTree.children_node] at htr

private theorem fork3_empty_card :
    (Finset.univ.filter (fun v : fork3.Vertex => trunkSteps fork3 v.1 = [])).card = 1 := by
  apply trunk_card_one fork3 [] (by simp [trunkSteps])
  intro u hu htr
  rcases fork3_addresses u hu with rfl | rfl | rfl
  · rfl
  · simp [trunkSteps, fork3, PlaneTree.children_node] at htr
  · simp [trunkSteps, fork3, PlaneTree.children_node] at htr

private theorem chain3_unary_card :
    (Finset.univ.filter (fun v : chain3.Vertex => trunkSteps chain3 v.1 = sUnary)).card = 1 := by
  let child : chain3.Vertex := ⟨[0], by simp [chain3, chain, PlaneTree.IsVertex]⟩
  rw [Finset.card_eq_one]
  refine ⟨child, Finset.ext ?_⟩
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    rcases chain3_addresses v.1 v.2 with h | h | h
    · rw [h] at hv
      simp [trunkSteps, sUnary] at hv
    · exact Subtype.ext h
    · rw [h] at hv
      simp [trunkSteps, chain3, chain, sUnary] at hv
  · intro hv
    rw [show v = child from hv]
    change trunkSteps chain3 [0] = sUnary
    norm_num [trunkSteps, chain3, chain, sUnary]

private theorem fork3_unary_card :
    (Finset.univ.filter (fun v : fork3.Vertex => trunkSteps fork3 v.1 = sUnary)).card = 0 := by
  apply trunk_card_zero
  intro u hu
  rcases fork3_addresses u hu with rfl | rfl | rfl
  · simp [trunkSteps, sUnary, fork3]
  · simp [trunkSteps, sUnary, fork3]
  · simp [trunkSteps, sUnary, fork3]

private theorem chain3_cherry_card :
    (Finset.univ.filter (fun v : chain3.Vertex => trunkSteps chain3 v.1 = sCherry)).card = 0 := by
  apply trunk_card_zero
  intro u hu
  rcases chain3_addresses u hu with rfl | rfl | rfl
  · norm_num [trunkSteps, sCherry, chain3, chain]
  · norm_num [trunkSteps, sCherry, chain3, chain]
  · norm_num [trunkSteps, chain3, chain, sCherry]

private theorem fork3_cherry_card :
    (Finset.univ.filter (fun v : fork3.Vertex => trunkSteps fork3 v.1 = sCherry)).card = 1 := by
  let child : fork3.Vertex := ⟨[0], by simp [fork3, PlaneTree.IsVertex]⟩
  rw [Finset.card_eq_one]
  refine ⟨child, Finset.ext ?_⟩
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hv
    rcases fork3_addresses v.1 v.2 with h | h | h
    · rw [h] at hv
      simp [trunkSteps, fork3, sCherry] at hv
    · exact Subtype.ext h
    · rw [h] at hv
      simp [trunkSteps, fork3, sCherry] at hv
  · intro hv
    rw [show v = child from hv]
    simp [child, trunkSteps, fork3, sCherry]

private theorem size2_mass : bienaymeLaw μ012.toMeasure (sizeEvent 2) = 1 / 9 := by
  classical
  rw [bienaymeLaw_sizeEvent, tsum_eq_single (chain 1)]
  · simp only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [show (chain 1).size = 2 from chain_size 1]
    norm_num [chain, PlaneTree.weight_node, PlaneTree.leaf, μ012_apply, f012,
      PlaneTree.rootDegree, div_eq_mul_inv, ← ENNReal.mul_inv]
  · intro t hne
    by_cases ht : t.size = 2
    · obtain rfl := eq_chain2_of_size_eq_two ht
      exact (hne rfl).elim
    · simp [ht]

private theorem forestWeight_one_two : forestWeight μ012 1 2 = 1 / 9 := by
  simpa only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)] using
    (LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent μ012.toMeasure 2).trans
      (show bienaymeLaw μ012.toMeasure (sizeEvent 2) = 1 / 9 from size2_mass)

private theorem forestWeight_one_three : forestWeight μ012 1 3 = 2 / 27 := by
  simpa only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)] using
    (LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent μ012.toMeasure 3).trans
      (show bienaymeLaw μ012.toMeasure (sizeEvent 3) = 2 / 27 from size3_mass)

private theorem mass_one : bienaymeLaw μ012.toMeasure (sizeEvent 1) = 1 / 3 := by
  rw [bienaymeLaw_sizeEvent, tsum_eq_single PlaneTree.leaf]
  · rw [PlaneTree.weight_leaf, μ012.toMeasure_apply_singleton _ (measurableSet_singleton _),
      μ012_apply]
    norm_num [f012]
  · intro t hne
    by_cases ht : t.size = 1
    · obtain rfl := eq_leaf_of_size_eq_one ht
      exact (hne rfl).elim
    · simp [ht]

private theorem forestWeight_two_two : forestWeight μ012 2 2 = 1 / 9 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, forestWeight_append]
  rw [tsum_eq_sum (s := ({(0, 2), (1, 1), (2, 0)} : Finset (ℕ × ℕ)))]
  · norm_num [forestWeight_one_two, forestWeight_eq_zero_of_lt]
    rw [show forestWeight μ012 1 1 = 1 / 3 from by
      simpa only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _)] using
        (LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent μ012.toMeasure 1).trans
          mass_one]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  · rintro ⟨a, b⟩ hab
    by_cases h : a + b = 2
    · have ha : a ≤ 2 := by omega
      have hb : b ≤ 2 := by omega
      interval_cases a <;> interval_cases b <;> simp_all
    · simp [h]

private theorem weighted_trunk_cherry :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = sCherry)).card) =
      1 / 27 := by
  rw [tsum_size3, chain3_cherry_card, fork3_cherry_card, chain3_weight, fork3_weight]
  simp

private theorem weighted_trunk_unary :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = sUnary)).card) =
      1 / 27 := by
  rw [tsum_size3, chain3_unary_card, fork3_unary_card, chain3_weight, fork3_weight]
  simp

private theorem weighted_trunk_empty :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = [])).card) =
      2 / 27 := by
  rw [tsum_size3, chain3_empty_card, fork3_empty_card, chain3_weight, fork3_weight]
  simp only [Nat.cast_one, one_mul, mul_one, div_eq_mul_inv, two_mul]

private theorem replay_trunk_cherry :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = sCherry)).card) =
      1 / 27 := by
  calc
    _ = trunkWeight (fun k => μ012 k) sCherry *
        forestWeight μ012 (trunkLeaves sCherry) (3 - sCherry.length) :=
      tsum_weight_card_trunkSteps _ _ _
    _ = 1 / 27 := by
      norm_num [trunkWeight, trunkLeaves, sCherry]
      rw [forestWeight_two_two]
      rw [μ012_apply, f012]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]

private theorem replay_trunk_unary :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = sUnary)).card) =
      1 / 27 := by
  calc
    _ = trunkWeight (fun k => μ012 k) sUnary *
        forestWeight μ012 (trunkLeaves sUnary) (3 - sUnary.length) :=
      tsum_weight_card_trunkSteps _ _ _
    _ = 1 / 27 := by
      norm_num [trunkWeight, trunkLeaves, sUnary]
      rw [forestWeight_one_two]
      rw [μ012_apply, f012]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]

private theorem replay_trunk_empty :
    (∑' τ : {τ : PlaneTree // τ.size = 3},
      PlaneTree.weight (fun k => μ012 k) τ.1 *
        (Finset.univ.filter (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = [])).card) =
      2 / 27 := by
  calc
    _ = trunkWeight (fun k => μ012 k) [] *
        forestWeight μ012 (trunkLeaves []) (3 - [].length) :=
      tsum_weight_card_trunkSteps _ _ _
    _ = 2 / 27 := by
      simp [trunkWeight, trunkLeaves, forestWeight_one_three]

private def tauDet : PlaneTree := PlaneTree.node
  [PlaneTree.leaf, PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf]]
private def tauDetIndex : Fin tauDet.size := ⟨3, by decide⟩
private def star4 : PlaneTree := PlaneTree.node
  [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]
private def star4Index : Fin star4.size := ⟨2, by decide⟩

private theorem det_trunk : trunkSteps tauDet (tauDet.dfsEquiv tauDetIndex).1 =
    [⟨(2, 2), by decide⟩, ⟨(2, 1), by decide⟩] := by
  norm_num [tauDet, tauDetIndex, trunkSteps, PlaneTree.dfsEquiv_apply_val, PlaneTree.leaf]

private theorem det_height : tauDet.height tauDetIndex = 2 := by
  rw [height_eq_length_trunkSteps, det_trunk]
  rfl

private theorem det_loopHeight : loopHeight tauDet tauDetIndex = 2 := by
  rw [loopHeight_eq_sum_trunkSteps, det_trunk]
  decide

private theorem det_lukasiewicz : tauDet.lukasiewicz tauDetIndex = 1 := by
  rw [lukasiewicz_eq_sum_trunkSteps, det_trunk]
  decide

private theorem star4_trunk : trunkSteps star4 (star4.dfsEquiv star4Index).1 =
    [⟨(4, 2), by decide⟩] := by
  norm_num [star4, star4Index, trunkSteps, PlaneTree.dfsEquiv_apply_val, PlaneTree.leaf]

private theorem star4_height : star4.height star4Index = 1 := by
  rw [height_eq_length_trunkSteps, star4_trunk]
  rfl

private theorem star4_loopHeight : loopHeight star4 star4Index = 2 := by
  rw [loopHeight_eq_sum_trunkSteps, star4_trunk]
  decide

private theorem star4_lukasiewicz : star4.lukasiewicz star4Index = 2 := by
  rw [lukasiewicz_eq_sum_trunkSteps, star4_trunk]
  decide

private theorem pmf_real_set_eq_tsum (μ : PMF ℕ) (S : Set ℕ) :
    μ.toMeasure.real S = ∑' x, S.indicator (fun x => (μ x).toReal) x := by
  have hsum : Summable (fun k => (μ k).toReal) := by
    apply ENNReal.summable_toReal
    rw [PMF.tsum_coe]
    exact ENNReal.one_ne_top
  have heval : (∑' k, S.indicator (fun k => (μ k).toReal) k) = μ.toMeasure.real S := by
    calc
      _ = ∑' k : S, (μ k.1).toReal :=
        (@tsum_subtype ℝ ℕ _ _ S (fun k => (μ k).toReal)).symm
      _ = ∑' k : S, μ.toMeasure.real {k.1} := by
        apply tsum_congr
        intro k
        change (μ k.1).toReal = (μ.toMeasure {k.1}).toReal
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      _ = ∑' k : S, μ.toMeasure.real {k.1} • (1 : ℝ) := by
        apply tsum_congr
        intro k
        rw [smul_eq_mul, mul_one]
      _ = ∫ _k in S, (1 : ℝ) ∂μ.toMeasure := by
        rw [setIntegral_countable (fun _ : ℕ => (1 : ℝ)) S.to_countable
          (integrable_const (1 : ℝ)).integrableOn]
      _ = _ := by simp
  rw [← heval]

private theorem evenMass012 : evenMass μ012 = 2 / 3 := by
  rw [evenMass, pmf_real_set_eq_tsum, tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
  · norm_num [μ012_apply_real, Set.indicator]
  · intro k hk
    have hk0 : μ012 k = 0 := by simpa [μ012_apply] using f012_zero hk
    simp [hk0]

private theorem degree_defect_three :
    degreeLoopDefectSum μ012 3 = 5 / 2 - 3 * (1 - evenMass μ012 / 4) := by
  rw [degreeLoopDefectSum_eq, ite_eq_left (by decide : Odd 3)]
  ring

private theorem degree_defect_four :
    degreeLoopDefectSum μ012 4 = 3 - 4 * (1 - evenMass μ012 / 4) := by
  rw [degreeLoopDefectSum_eq, ite_eq_right (by decide : ¬Odd 4)]
  ring

private theorem twentyseven_mul_two_inv :
    (27 : ℝ≥0∞) * (2 * (27 : ℝ≥0∞)⁻¹) = 2 := by
  calc
    _ = 2 * ((27 : ℝ≥0∞) * (27 : ℝ≥0∞)⁻¹) := by ring
    _ = 2 * 1 := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    _ = 2 := by norm_num

private noncomputable def finiteStarExpectation (g : SpineStep → ℝ) : ℝ :=
  ∑ k ∈ Finset.range 3, ∑ j : Fin k,
    (μ012 k).toReal * g ⟨(k, j.1 + 1), by omega⟩

private theorem offspringMean012 : offspringMean μ012.toMeasure = 1 :=
  (isCritical_iff_offspringMean_eq_one μ012).mp μ012_critical

private noncomputable def spineStepLaw012 : PMF SpineStep :=
  spineStepLaw μ012.toMeasure
    (by rw [offspringMean012]; exact one_ne_zero)
    (by rw [offspringMean012]; exact ENNReal.one_ne_top)

private theorem spineStepLaw012_apply (st : SpineStep) :
    (spineStepLaw012 st).toReal = (μ012 st.1.1).toReal := by
  simp [spineStepLaw012, spineStepLaw_apply, offspringMean012,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

private theorem finiteStarExpectation_eq_spineStepLaw (g : SpineStep → ℝ) :
    finiteStarExpectation g = ∑ k ∈ Finset.range 3, ∑ j : Fin k,
      (spineStepLaw012 ⟨(k, j.1 + 1), by omega⟩).toReal *
        g ⟨(k, j.1 + 1), by omega⟩ := by
  unfold finiteStarExpectation
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  rw [spineStepLaw012_apply]

private theorem finite_star_right : finiteStarExpectation (fun st => (spineRight st : ℝ)) =
    1 / 3 := by
  norm_num [finiteStarExpectation, Finset.sum_range_succ, Fin.sum_univ_succ,
    μ012_apply_real, spineRight]

private theorem finite_star_loop :
    finiteStarExpectation (fun st => (spineLoopHeight st : ℝ)) = 1 := by
  norm_num [finiteStarExpectation, Finset.sum_range_succ, Fin.sum_univ_succ,
    μ012_apply_real, spineLoopHeight_eq_min]

private theorem finite_star_defect : finiteStarExpectation (loopDefect μ012) = 0 := by
  rw [finiteStarExpectation]
  norm_num [Finset.sum_range_succ, Fin.sum_univ_succ, μ012_apply_real, loopDefect,
    evenMass012, spineLoopHeight_eq_min, spineRight]

private theorem true_probability012 :
    exactUniformVertexProbability μ012 3 (fun _ _ => True) = 1 :=
  exactUniformVertexProbability_true μ012 size3_admissible

private theorem integral_bridge012 :
    letI : MeasurableSpace PlaneTree := BGW.Probability.planeTreeMeasurableSpace
    exactUniformVertexProbability μ012 3 (fun _ _ => True) =
      ∫ τ, (↑3 : ℝ)⁻¹ * ∑ _i : Fin τ.size, (1 : ℝ)
        ∂(exactPlaneTreeLaw μ012 3 : Measure PlaneTree) := by
  simpa using exactUniformVertexProbability_eq_integral μ012 size3_admissible
    (fun _ _ => True)

private theorem tsum_size3_real (f : {t : PlaneTree // t.size = 3} → ℝ) :
    ∑' t, f t = f ⟨chain3, chain3_size⟩ + f ⟨fork3, fork3_size⟩ := by
  classical
  rw [tsum_eq_sum (s := {⟨chain3, chain3_size⟩, ⟨fork3, fork3_size⟩}) ?_]
  · exact Finset.sum_pair (fun h => chain3_ne_fork3 (congrArg Subtype.val h))
  · intro t ht
    rcases size3_cases t.1 t.2 with h | h
    · have heq : t = ⟨chain3, chain3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim
    · have heq : t = ⟨fork3, fork3_size⟩ := Subtype.ext h
      exact (ht (by simp [heq])).elim

private theorem chain3_cond_atom :
    (bienaymeLaw μ012.toMeasure)[|sizeEvent 3] {chain3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left chain3_size, size3_mass]
  simp only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _),
    chain3_weight]
  have hb : (2 / 27 : ℝ≥0∞) ≠ ∞ := by
    rw [div_eq_mul_inv]
    apply ENNReal.mul_ne_top
    · exact ENNReal.natCast_ne_top 2
    · exact (ENNReal.inv_ne_top (a := 27)).mpr (by norm_num)
  apply (ENNReal.div_eq_div_iff (a := 2) (by norm_num) (by norm_num)
    (b := 2 / 27) (by norm_num) hb).2
  simp [one_mul, div_eq_mul_inv, mul_comm]

private theorem fork3_cond_atom :
    (bienaymeLaw μ012.toMeasure)[|sizeEvent 3] {fork3.toLocallyFinite} = 1 / 2 := by
  rw [cond_sizeEvent_singleton, ite_eq_left fork3_size, size3_mass]
  simp only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _),
    fork3_weight]
  have hb : (2 / 27 : ℝ≥0∞) ≠ ∞ := by
    rw [div_eq_mul_inv]
    apply ENNReal.mul_ne_top
    · exact ENNReal.natCast_ne_top 2
    · exact (ENNReal.inv_ne_top (a := 27)).mpr (by norm_num)
  apply (ENNReal.div_eq_div_iff (a := 2) (by norm_num) (by norm_num)
    (b := 2 / 27) (by norm_num) hb).2
  simp [one_mul, div_eq_mul_inv, mul_comm]

private theorem right_singleton_one :
    exactUniformVertexProbability μ012 3 (fun τ i => τ.lukasiewicz i = 1) = 1 / 6 := by
  have hchain (i : Fin chain3.size) : chain3.lukasiewicz i ≠ 1 := by
    rw [lukasiewicz_eq_sum_trunkSteps]
    rcases chain3_addresses (chain3.dfsEquiv i).1 (chain3.dfsEquiv i).2 with h | h | h
    · rw [h]
      simp [trunkSteps]
    · rw [h]
      norm_num [trunkSteps, chain3, chain, spineRight]
    · rw [h]
      norm_num [trunkSteps, chain3, chain, spineRight]
  have hcsum : (∑ i : Fin chain3.size,
      if chain3.lukasiewicz i = 1 then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (hchain i)
  let child : fork3.Vertex := ⟨[0], by simp [fork3, PlaneTree.IsVertex]⟩
  have hfork : (∑ i : Fin fork3.size,
      if fork3.lukasiewicz i = 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single (s := Finset.univ)
      (f := fun i : Fin fork3.size => if fork3.lukasiewicz i = 1 then (1 : ℝ) else 0)
      (fork3.dfsEquiv.symm child)]
    · rw [lukasiewicz_eq_sum_trunkSteps]
      simp only [Equiv.apply_symm_apply]
      simp [child, trunkSteps, fork3, spineRight]
    · intro j hj hne
      rcases fork3_addresses (fork3.dfsEquiv j).1 (fork3.dfsEquiv j).2 with h | h | h
      · rw [lukasiewicz_eq_sum_trunkSteps fork3 j, h]
        simp [trunkSteps]
      · exfalso
        apply hne
        apply fork3.dfsEquiv.injective
        apply Subtype.ext
        rw [h, Equiv.apply_symm_apply]
      · rw [lukasiewicz_eq_sum_trunkSteps fork3 j, h]
        simp [trunkSteps, fork3, spineRight]
    · intro hmem
      exact (hmem (Finset.mem_univ (fork3.dfsEquiv.symm child))).elim
  have hzero (i : Fin chain3.size) :
      (if chain3.lukasiewicz i = 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (hchain i)
  unfold exactUniformVertexProbability
  rw [tsum_size3_real, chain3_cond_atom, fork3_cond_atom]
  dsimp only
  have key : ∀ S1 S2 : ℝ, S1 = 0 → S2 = 1 →
      (1 / 2 : ℝ≥0∞).toReal * (((3 : ℕ) : ℝ)⁻¹ * S1) +
        (1 / 2 : ℝ≥0∞).toReal * (((3 : ℕ) : ℝ)⁻¹ * S2) = 1 / 6 := by
    intro S1 S2 h1 h2
    subst h1 h2
    norm_num [ENNReal.toReal_inv]
  apply key
  · convert hcsum
  · convert hfork

private theorem mirror_singleton_one :
    exactUniformVertexProbability μ012 3 (fun τ i => (leftBranching τ i : ℤ) = 1) = 1 / 6 := by
  rw [exactUniformVertex_leftBranching_eq_singleton, right_singleton_one]

private theorem mirror_tail012 (M : ℝ) :
    exactUniformVertexProbability μ012 3
        (fun τ i => (leftBranching τ i : ℤ) ∈ {z : ℤ | M * B012 3 < (z : ℝ)}) =
      exactUniformVertexProbability μ012 3
        (fun τ i => τ.lukasiewicz i ∈ {z : ℤ | M * B012 3 < (z : ℝ)}) :=
  exactUniformVertex_leftBranching_eq μ012 3 _

private theorem lukasiewicz_le_one_of_size_three {τ : PlaneTree} (hτ : τ.size = 3)
    (i : Fin τ.size) : τ.lukasiewicz i ≤ 1 := by
  rcases size3_cases τ hτ with rfl | rfl
  · rw [lukasiewicz_eq_sum_trunkSteps]
    rcases chain3_addresses (chain3.dfsEquiv i).1 (chain3.dfsEquiv i).2 with h | h | h
    · rw [h]
      simp [trunkSteps]
    · rw [h]
      norm_num [trunkSteps, chain3, chain, spineRight]
    · rw [h]
      norm_num [trunkSteps, chain3, chain, spineRight]
  · rw [lukasiewicz_eq_sum_trunkSteps]
    rcases fork3_addresses (fork3.dfsEquiv i).1 (fork3.dfsEquiv i).2 with h | h | h
    · rw [h]
      simp [trunkSteps]
    · rw [h]
      norm_num [trunkSteps, fork3, spineRight]
    · rw [h]
      norm_num [trunkSteps, fork3, spineRight]

private theorem lukasiewicz_tail_half_iff {τ : PlaneTree} (hτ : τ.size = 3)
    (i : Fin τ.size) :
    (τ.lukasiewicz i : ℤ) ∈ {z : ℤ | (1 / 2 : ℝ) < (z : ℝ)} ↔
      τ.lukasiewicz i = 1 := by
  have hle := lukasiewicz_le_one_of_size_three hτ i
  constructor
  · intro h
    change (1 / 2 : ℝ) < (τ.lukasiewicz i : ℝ) at h
    have hpos : 0 < τ.lukasiewicz i := by
      have hpos' : (0 : ℝ) < (τ.lukasiewicz i : ℝ) := lt_trans (by norm_num) h
      exact_mod_cast hpos'
    omega
  · intro h
    change (1 / 2 : ℝ) < (τ.lukasiewicz i : ℝ)
    rw [h]
    norm_num

private noncomputable def cutoffM012 : ℝ := (2 * B012 3)⁻¹

private theorem cutoffM012_mul : cutoffM012 * B012 3 = 1 / 2 := by
  have hB : B012 3 ≠ 0 := (stable012.pos 3 (by omega)).ne'
  dsimp [cutoffM012]
  field_simp [hB]

private theorem right_tail_cutoff012 :
    exactUniformVertexProbability μ012 3
      (fun τ i => τ.lukasiewicz i ∈ {z : ℤ | cutoffM012 * B012 3 < (z : ℝ)}) = 1 / 6 := by
  rw [cutoffM012_mul]
  calc
    _ = exactUniformVertexProbability μ012 3 (fun τ i => τ.lukasiewicz i = 1) := by
      unfold exactUniformVertexProbability
      apply tsum_congr
      intro τ
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      by_cases heq : τ.1.lukasiewicz i = 1
      · rw [ite_eq_left heq,
          ite_eq_left ((lukasiewicz_tail_half_iff (τ := τ.1) τ.2 i).2 heq)]
      · have htail : ¬(τ.1.lukasiewicz i : ℤ) ∈
          {z : ℤ | (1 / 2 : ℝ) < (z : ℝ)} := by
          intro h
          exact heq ((lukasiewicz_tail_half_iff (τ := τ.1) τ.2 i).1 h)
        rw [ite_eq_right heq, ite_eq_right htail]
    _ = 1 / 6 := right_singleton_one

private theorem mirror_tail012_concrete :
    exactUniformVertexProbability μ012 3
        (fun τ i => (leftBranching τ i : ℤ) ∈
          {z : ℤ | cutoffM012 * B012 3 < (z : ℝ)}) = 1 / 6 ∧
      exactUniformVertexProbability μ012 3
        (fun τ i => τ.lukasiewicz i ∈
          {z : ℤ | cutoffM012 * B012 3 < (z : ℝ)}) = 1 / 6 := by
  rw [mirror_tail012]
  exact ⟨right_tail_cutoff012, right_tail_cutoff012⟩

private theorem leaves_cherry :
    trunkLeaves sCherry - 1 =
      (sCherry.map spineRight).sum + (sCherry.map spineLeft).sum :=
  trunkLeaves_sub_one_eq_right_add_left sCherry

private theorem star_cherry :
    criticalTrunkStarLaw μ012 μ012_critical 1 {List.equivSigmaTuple sCherry |>.2} =
      1 / 3 := by
  change criticalTrunkStarLaw μ012 μ012_critical (List.equivSigmaTuple sCherry).1
    {(List.equivSigmaTuple sCherry).2} = 1 / 3
  rw [criticalTrunkStarLaw_apply_singleton μ012_critical
    (s := (List.equivSigmaTuple sCherry).2)]
  rw [trunkWeight]
  have hs : List.ofFn (List.equivSigmaTuple sCherry).2 = sCherry :=
    List.equivSigmaTuple.symm_apply_apply sCherry
  rw [hs]
  norm_num [sCherry, μ012_apply, f012]

private theorem density_cherry :
    (forestWeight μ012 (trunkLeaves sCherry) (3 - sCherry.length) /
      ((3 : ℝ≥0∞) * bienaymeLaw μ012.toMeasure (sizeEvent 3))).toReal = 1 / 2 := by
  norm_num [trunkLeaves, sCherry]
  rw [forestWeight_two_two, size3_mass]
  norm_num [ENNReal.toReal_div, ENNReal.toReal_mul, div_eq_mul_inv, ← ENNReal.mul_inv]

private theorem replay_exact_cherry :
    (3 : ℝ≥0∞)⁻¹ * ∑' τ : {τ : PlaneTree // τ.size = 3},
      (bienaymeLaw μ012.toMeasure)[|sizeEvent 3] {τ.1.toLocallyFinite} *
        (Finset.univ.filter
          (fun v : τ.1.Vertex => trunkSteps τ.1 v.1 = sCherry)).card = 1 / 6 := by
  have htr := exactUniformVertex_trunkSteps_eq μ012_critical
    (n := 3) (by rw [size3_mass]; norm_num) (List.equivSigmaTuple sCherry).2
  have hs : List.ofFn (List.equivSigmaTuple sCherry).2 = sCherry :=
    List.equivSigmaTuple.symm_apply_apply sCherry
  rw [hs] at htr
  refine htr.trans ?_
  have hstar : criticalTrunkStarLaw μ012 μ012_critical
      (List.equivSigmaTuple sCherry).1 {(List.equivSigmaTuple sCherry).2} = 1 / 3 :=
    star_cherry
  rw [hstar]
  have hdensity : (forestWeight μ012 (trunkLeaves sCherry)
      (3 - (List.equivSigmaTuple sCherry).fst) /
        (((3 : ℕ) : ℝ≥0∞) * bienaymeLaw μ012.toMeasure (sizeEvent 3))).toReal = 1 / 2 :=
    density_cherry
  apply (ENNReal.toReal_eq_toReal_iff' (by
    norm_num [trunkLeaves, sCherry, forestWeight_two_two, size3_mass]
    exact ENNReal.div_ne_top (by finiteness) (by norm_num)) (by norm_num)).mp
  rw [mul_div_assoc, ENNReal.toReal_mul, hdensity]
  norm_num [ENNReal.toReal_inv]

private theorem maxDegree_le_two_of_weight_ne_zero {τ : PlaneTree}
    (hw : PlaneTree.weight (fun d => μ012 d) τ ≠ 0) : τ.maxDegree ≤ 2 := by
  apply BGW.Probability.WordStatistics.listMaxDegree_le_of_forall
  intro d hd
  have hne := (PlaneTree.weight_ne_zero_iff (fun d => μ012 d) τ).1 hw d hd
  by_contra h
  have hd0 : μ012 d = 0 := by
    simp [μ012_apply, f012, show 3 ≤ d by omega]
  exact hne hd0

private theorem final_uniform012 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => exactUniformVertexProbability μ012 (k + 1) (fun τ i =>
      ε * B012 (k + 1) < |(τ.height i : ℝ) / 6 - (τ.lukasiewicz i : ℝ) / 2|))
      atTop (𝓝 0) := by
  have hlim := tendsto_exactLoopHeight_identification stable012
    (q := fun k => k + 1) (tendsto_add_atTop_nat 1)
    (fun k => μ012_admissible k) hε
  apply hlim.congr'
  filter_upwards [] with k
  unfold exactUniformVertexProbability
  apply tsum_congr
  intro τ
  by_cases hw : PlaneTree.weight (fun d => μ012 d) τ.1 = 0
  · have hzero : (bienaymeLaw μ012.toMeasure)[|sizeEvent (k + 1)]
        {τ.1.toLocallyFinite} = 0 := by
      rw [cond_sizeEvent_singleton, τ.2]
      simp only [μ012.toMeasure_apply_singleton _ (measurableSet_singleton _), hw,
        ENNReal.zero_div, ite_true]
    simp [hzero]
  · have hm : τ.1.maxDegree ≤ 2 := maxDegree_le_two_of_weight_ne_zero hw
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have heq : (loopHeight τ.1 i : ℝ) - (τ.1.lukasiewicz i : ℝ) / 2 -
        (1 - evenMass μ012 / 4) * (τ.1.height i : ℝ) =
        (τ.1.height i : ℝ) / 6 - (τ.1.lukasiewicz i : ℝ) / 2 := by
      rw [loopHeight_eq_height_of_maxDegree_le_two hm, evenMass012]
      ring
    simp only [heq]

end BGWTest
