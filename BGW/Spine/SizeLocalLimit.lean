/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.FiniteGeneration
public import BGW.LocallyFinite.ForestWalkLaw
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Size-conditioned fixed-depth local convergence for Poisson(1)

This module proves exact truncation fibre factorizations, exact Poisson size and forest masses,
and convergence of size-conditioned fixed-depth cylinder masses to the Kesten tree.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology
namespace BGW.Spine
private theorem hasSum_poisson_one_natCast :
    HasSum (fun k : ℕ => (poissonMeasure 1 {k}).toReal * (k : ℝ)) 1 := by
  let w : ℕ → ℝ := fun k => Real.exp (-1) * (1 : ℝ) ^ k / Nat.factorial k
  have hw (k : ℕ) : (poissonMeasure 1 {k}).toReal = w k := by
    rw [poissonMeasure_singleton]
    norm_num [w]
    all_goals positivity
  have hshift : HasSum (fun k : ℕ => w (k + 1) * ((k + 1 : ℕ) : ℝ)) 1 := by
    convert hasSum_one_poissonMeasure 1 using 1
    ext k
    simp only [w]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    simp
  have hsum : HasSum (fun k : ℕ => w k * (k : ℝ)) 1 := by
    simpa using (hasSum_nat_add_iff 1 (f := fun k : ℕ => w k * (k : ℝ))).mp hshift
  simpa only [hw] using hsum
private theorem integrable_natCast_poisson_one :
    Integrable (fun k : ℕ => (k : ℝ)) (poissonMeasure 1) := by
  rw [integrable_poissonMeasure_iff]
  convert hasSum_poisson_one_natCast.summable using 1
  ext k
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  simp
/-- The extended nonnegative offspring mean of Poisson(1) is one. In particular, the two guards
required by `treeLaw` follow by rewriting this equality: the mean is neither zero nor infinite. -/
theorem offspringMean_poisson_one : offspringMean (poissonMeasure 1) = 1 := by
  rw [← ENNReal.ofReal_one, offspringMean]
  simp only [← ENNReal.ofReal_natCast]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_natCast_poisson_one]
  · congr 1
    rw [integral_poissonMeasure]
    simp only [smul_eq_mul]
    calc
      _ = ∑' k : ℕ, (poissonMeasure 1 {k}).toReal * (k : ℝ) := by
        apply tsum_congr
        intro k
        rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
      _ = 1 := hasSum_poisson_one_natCast.tsum_eq
  · exact Filter.Eventually.of_forall fun k => by positivity
private theorem map_finSuccAbove_pi_poisson_one (r : ℕ) :
    (Measure.pi (fun _ : Fin (r + 1) => poissonMeasure 1)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℕ) 0) =
        (poissonMeasure 1).prod (Measure.pi (fun _ : Fin r => poissonMeasure 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => poissonMeasure 1) 0).map_eq
/-- The image of `Measure.pi (fun _ : Fin r => poissonMeasure 1)` under
`ω ↦ ∑ i : Fin r, ω i` is `poissonMeasure r`, including `r = 0` (empty product, sum `0`,
`poissonMeasure 0 = dirac 0`). The index type is `Fin r`, so its cardinality is exactly `r`. -/
private theorem map_sum_pi_poisson_one (r : ℕ) :
    (Measure.pi (fun _ : Fin r => poissonMeasure 1)).map
      (fun ω : Fin r → ℕ => ∑ i, ω i) = poissonMeasure r := by
  induction r with
  | zero =>
      rw [Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]
      symm
      apply Measure.ext_of_singleton
      intro n
      cases n <;> simp [poissonMeasure_singleton]
  | succ r ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℕ) 0
      have he : Measurable e := e.measurable
      have hcomp : (fun ω : Fin (r + 1) → ℕ => ∑ i, ω i) =
          (fun p : ℕ × (Fin r → ℕ) => p.1 + ∑ i, p.2 i) ∘ e := by
        funext ω
        simp [e, Fin.sum_univ_succ, Fin.tail]
      rw [hcomp, ← Measure.map_map (by fun_prop) he, map_finSuccAbove_pi_poisson_one]
      have hadd : (fun p : ℕ × (Fin r → ℕ) => p.1 + ∑ i, p.2 i) =
          (fun p : ℕ × ℕ => p.1 + p.2) ∘ Prod.map id (fun ω => ∑ i, ω i) := by
        funext p
        simp
      rw [hadd, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map]
      · simp only [ih, Measure.map_id]
        simpa [Measure.conv, add_comm] using
          (poissonMeasure_conv_poissonMeasure 1 r)
      · exact measurable_id
      · fun_prop
private theorem pi_sum_poisson_one_singleton (r m : ℕ) :
    Measure.pi (fun _ : Fin r => poissonMeasure 1) {ω | ∑ i, ω i = m} =
      poissonMeasure r {m} := by
  rw [← map_sum_pi_poisson_one r, Measure.map_apply (by fun_prop) (measurableSet_singleton m)]
  rfl
/-- Exact real mass of a positive Poisson(1) size class, in multiplied factorial form. -/
theorem bienaymeLaw_poisson_one_sizeEvent_toReal {n : ℕ} (hn : 1 ≤ n) :
    (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal =
      Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n - 1) /
        ((n : ℝ) * (Nat.factorial (n - 1) : ℝ)) := by
  have he : countBridges n = {ω : Fin n → ℕ | ∑ i, ω i = n - 1} := by
    ext ω
    simp only [countBridges, Set.mem_ofPred_eq]
    omega
  have h := LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi (poissonMeasure 1) n
  rw [he, pi_sum_poisson_one_singleton] at h
  have hr := congrArg ENNReal.toReal h
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)] at hr
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  norm_num at hr
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    _ = ((n : ℝ) * (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal) / n := by
      field_simp
    _ = _ := by
      rw [hr]
      field_simp
/-- For `1 ≤ j ≤ r`, the total weight of ordered `j`-tree Poisson(1) forests with `r`
vertices is `(j / r) * exp (-r) * r ^ (r - j) / (r - j)!`. The assumptions rule out division
by zero and make the natural subtraction `r - j` faithful. -/
theorem forestWeight_poisson_one {j r : ℕ} (hj : 1 ≤ j) (hjr : j ≤ r) :
    (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal =
      (j : ℝ) / r * Real.exp (-(r : ℝ)) * (r : ℝ) ^ (r - j) /
        (Nat.factorial (r - j) : ℝ) := by
  have he : countForestBridges j r = {ω : Fin r → ℕ | ∑ i, ω i = r - j} := by
    ext ω
    simp only [countForestBridges, Set.mem_ofPred_eq]
    omega
  have h := natCast_mul_forestWeight_eq_pi (poissonMeasure 1) hj r
  rw [he, pi_sum_poisson_one_singleton] at h
  have hr := congrArg ENNReal.toReal h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hr
  rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)] at hr
  norm_num at hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  calc
    _ = ((r : ℝ) * (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal) / r := by
      field_simp
    _ = _ := by
      rw [hr]
      field_simp
/-- Every positive vertex count has strictly positive mass under the Poisson(1) BGW law. -/
theorem bienaymeLaw_poisson_one_sizeEvent_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < bienaymeLaw (poissonMeasure 1) (sizeEvent n) := by
  have hpos : 0 < (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal := by
    rw [bienaymeLaw_poisson_one_sizeEvent_toReal hn]
    positivity
  exact (ENNReal.toReal_pos_iff.mp hpos).1
/-- Forests with no components have weight one exactly at total size zero. -/
theorem forestWeight_zero (p : ℕ → ℝ≥0∞) (r : ℕ) :
    forestWeight p 0 r = if r = 0 then 1 else 0 :=
  BGW.forestWeight_zero p r

private theorem plane_generationSize_node_sum (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).generationSize (n + 1) =
      ∑ i : Fin ts.length, (ts.get i).generationSize n := by
  rw [PlaneTree.generationSize_node_succ, ← List.sum_ofFn]
  congr 1
  rw [show (fun i : Fin ts.length => (ts.get i).generationSize n) =
    (fun t : PlaneTree => t.generationSize n) ∘ ts.get from rfl, ← List.map_ofFn,
    List.ofFn_get]

private theorem plane_generationSize_node_list (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).generationSize (n + 1) =
      (ts.map fun t => t.generationSize n).sum :=
  PlaneTree.generationSize_node_succ ts n

private theorem plane_size_sub_generationSize (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).size - (PlaneTree.node ts).generationSize (n + 1) =
      1 + (ts.map fun t => t.size - t.generationSize n).sum := by
  induction ts with
  | nil => simp [PlaneTree.size_node, plane_generationSize_node_list]
  | cons t ts ih =>
      rw [PlaneTree.size_node, plane_generationSize_node_list]
      simp only [List.map_cons, List.sum_cons]
      have ht := PlaneTree.generationSize_le_size t n
      rw [PlaneTree.size_node, plane_generationSize_node_list] at ih
      omega

private theorem bienaymeLaw_childrenEvent_inter_sizeEvent (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {q : ℕ} (E : Fin q → Set LocallyFinite.Tree)
    (hE : ∀ i, MeasurableSet (E i)) (a : Fin q → ℕ)
    (ha : ∀ i n (T : LocallyFinite.Tree), T ∈ E i → T ∈ sizeEvent n → a i ≤ n)
    (N : ℕ) :
    bienaymeLaw μ (childrenEvent q E ∩ sizeEvent N) =
      μ {q} * ∑' f : Fin q → ℕ, if (∑ i, (a i + f i)) + 1 = N then
        ∏ i, bienaymeLaw μ (E i ∩ sizeEvent (a i + f i)) else 0 := by
  classical
  let B : (Fin q → ℕ) → Set LocallyFinite.Tree := fun f =>
    if (∑ i, (a i + f i)) + 1 = N then
      childrenEvent q (fun i => E i ∩ sizeEvent (a i + f i)) else ∅
  have hB : ∀ f, MeasurableSet (B f) := by
    intro f
    by_cases hf : (∑ i, (a i + f i)) + 1 = N
    · simp only [B, hf, ite_true]
      exact measurableSet_childrenEvent q _ fun i =>
        (hE i).inter (measurableSet_sizeEvent (a i + f i))
    · simp [B, hf]
  have hdisj : Pairwise (Function.onFun Disjoint B) := by
    intro f g hfg
    change Disjoint (B f) (B g)
    by_cases hfN : (∑ i, (a i + f i)) + 1 = N
    · by_cases hgN : (∑ i, (a i + g i)) + 1 = N
      · apply Set.disjoint_left.mpr
        intro T hf hg
        simp only [B, hfN, hgN, ite_true] at hf hg
        apply hfg
        funext i
        have hfi := (hf.2 i).2
        have hgi := (hg.2 i).2
        obtain ⟨u, hu⟩ := (exists_toLocallyFinite_iff _).mpr hfi.1
        obtain ⟨v, hv⟩ := (exists_toLocallyFinite_iff _).mpr hgi.1
        have huf : u.size = a i + f i := (toLocallyFinite_mem_sizeEvent_iff u _).mp (hu ▸ hfi)
        have hvg : v.size = a i + g i := (toLocallyFinite_mem_sizeEvent_iff v _).mp (hv ▸ hgi)
        have heq : a i + f i = a i + g i := by
          rw [← huf, ← hvg, PlaneTree.toLocallyFinite_injective (hu.trans hv.symm)]
        omega
      · simp [B, hgN]
    · simp [B, hfN]
  have hUnion : childrenEvent q E ∩ sizeEvent N = ⋃ f, B f := by
    ext T
    constructor
    · rintro ⟨⟨hd, hc⟩, hsize⟩
      obtain ⟨u, rfl⟩ := (exists_toLocallyFinite_iff _).mpr hsize.1
      cases u with
      | node us =>
        have hd' : us.length = q := by simpa [PlaneTree.rootDegree] using hd
        clear hd
        subst q
        let f : Fin us.length → ℕ := fun i => (us.get i).size - a i
        have hs := (toLocallyFinite_mem_sizeEvent_iff (PlaneTree.node us) N).mp hsize
        have hchild_all (i : Fin us.length) :
            child (PlaneTree.node us).toLocallyFinite (i.val + 1) = (us.get i).toLocallyFinite :=
          PlaneTree.child_toLocallyFinite i.val (by simp)
        have hadd (i : Fin us.length) : a i + f i = (us.get i).size := by
          have hlo := ha i (us.get i).size (child (PlaneTree.node us).toLocallyFinite (i.val + 1))
            (hc i) (by
            rw [hchild_all]
            exact (toLocallyFinite_mem_sizeEvent_iff (us.get i) _).mpr rfl)
          simp only [f]
          omega
        have hfN : (∑ i, (a i + f i)) + 1 = N := by
          simp_rw [hadd]
          simpa [PlaneTree.size_node, List.sum_ofFn, Nat.add_comm] using hs
        apply Set.mem_iUnion.mpr
        refine ⟨f, ?_⟩
        simp only [B, hfN, ite_true]
        refine ⟨by simp, fun i => ?_⟩
        refine ⟨hc i, ?_⟩
        rw [hchild_all]
        exact (toLocallyFinite_mem_sizeEvent_iff (us.get i) _).mpr (hadd i).symm
    · intro hT
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hT
      have hfN : (∑ i, (a i + f i)) + 1 = N := by
        by_contra hn
        simp [B, hn] at hf
      simp only [B, hfN, ite_true] at hf
      refine ⟨⟨hf.1, fun i => (hf.2 i).1⟩, ?_⟩
      let u : Fin q → PlaneTree := fun i => Classical.choose
        ((exists_toLocallyFinite_iff _).mpr (hf.2 i).2.1)
      have hu (i : Fin q) : (u i).toLocallyFinite = child T (i.val + 1) :=
        Classical.choose_spec ((exists_toLocallyFinite_iff _).mpr (hf.2 i).2.1)
      let U := PlaneTree.node (List.ofFn u)
      have hUT : U.toLocallyFinite = T := by
        apply eq_of_degree_child_eq
        · simp [U, PlaneTree.rootDegree, hf.1]
        · intro j hj hjd
          obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
          have hi : i < q := by simpa [U, PlaneTree.rootDegree] using hjd
          exact (PlaneTree.child_toLocallyFinite i (by simp [U, hi])).trans (hu ⟨i, hi⟩)
      rw [← hUT]
      apply (toLocallyFinite_mem_sizeEvent_iff U N).mpr
      have hsum : (List.ofFn u).map PlaneTree.size = List.ofFn (fun i => a i + f i) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map, List.getElem_ofFn]
        let fi : Fin q := ⟨i, by simpa using hi⟩
        change (u fi).size = a fi + f fi
        have he : (u fi).toLocallyFinite ∈ sizeEvent (a fi + f fi) := by
          rw [hu fi]
          exact (hf.2 fi).2
        exact (toLocallyFinite_mem_sizeEvent_iff _ _).mp he
      have hN : U.size = (∑ i, (a i + f i)) + 1 := by
        simp [U, PlaneTree.size_node, List.sum_ofFn, hsum, Nat.add_comm]
      omega
  rw [hUnion, measure_iUnion hdisj hB, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro f
  by_cases hf : (∑ i, (a i + f i)) + 1 = N
  · simp only [B, hf, ite_true]
    rw [bienaymeLaw_childrenEvent μ q _ fun i =>
      (hE i).inter (measurableSet_sizeEvent (a i + f i))]
  · simp [B, hf]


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

private theorem plane_size_truncate_le (u : PlaneTree) (k : ℕ) :
    (truncate k u.toLocallyFinite).size ≤ u.size := by
  induction u generalizing k with
  | node us ih =>
      cases k with
      | zero => simp [truncate, PlaneTree.leaf]
      | succ k =>
          rw [truncate_toLocallyFinite_succ, PlaneTree.size_node, PlaneTree.size_node]
          have hs : (∑ i : Fin us.length, (truncate k (us.get i).toLocallyFinite).size) ≤
              ∑ i : Fin us.length, (us.get i).size := by
            apply Finset.sum_le_sum
            intro i _
            exact ih (us.get i) (List.get_mem us i) k
          have hs' := Nat.add_le_add_left hs 1
          simpa [List.map_ofFn, List.sum_ofFn] using hs'

/-- For any offspring probability measure, a depth-`k` truncation cylinder intersected with total
size `t.size - t.generationSize k + r` factors into the unrestricted cylinder mass and the weight
of the residual ordered frontier forest. Here `t.generationSize k ≤ t.size` holds for every `t`,
so the natural subtraction `t.size - t.generationSize k` is the true difference. For `t` outside
the image of `truncate k`, both sides are `0`. Empty fibres and empty forests are included. -/
theorem bienaymeLaw_truncate_inter_sizeEvent (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (t : PlaneTree) (r : ℕ) :
    bienaymeLaw μ
        ({T : LocallyFinite.Tree | truncate k T = t} ∩
          sizeEvent (t.size - t.generationSize k + r)) =
      bienaymeLaw μ {T : LocallyFinite.Tree | truncate k T = t} *
        forestWeight (fun d => μ {d}) (t.generationSize k) r := by
  classical
  induction k generalizing t r with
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
            simpa [PlaneTree.leaf] using
              (LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent μ r).symm
        | cons t ts => simp [truncate, PlaneTree.ext_iff, PlaneTree.leaf]
  | succ k ih =>
      cases t with
      | node ts =>
          let E : Fin ts.length → Set LocallyFinite.Tree := fun i =>
            {T | truncate k T = ts.get i}
          let a : Fin ts.length → ℕ := fun i => (ts.get i).size - (ts.get i).generationSize k
          have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_truncate_eq k (ts.get i)
          have ha : ∀ i n (T : LocallyFinite.Tree), T ∈ E i → T ∈ sizeEvent n →
              a i ≤ n := by
            intro i n T htr hsize
            obtain ⟨u, rfl⟩ := (exists_toLocallyFinite_iff _).mpr hsize.1
            have hus : u.size = n := (toLocallyFinite_mem_sizeEvent_iff u n).mp hsize
            have hle := plane_size_truncate_le u k
            rw [show truncate k u.toLocallyFinite = ts.get i from htr] at hle
            exact (Nat.sub_le _ _).trans (hus ▸ hle)
          have hN : (PlaneTree.node ts).size - (PlaneTree.node ts).generationSize (k + 1) + r =
              1 + (∑ i, a i) + r := by
            rw [plane_size_sub_generationSize]
            simp only [a]
            rw [← List.sum_ofFn]
            congr 1
            rw [show (fun i : Fin ts.length =>
                (ts.get i).size - (ts.get i).generationSize k) =
              (fun t : PlaneTree => t.size - t.generationSize k) ∘ ts.get from rfl,
              ← List.map_ofFn, List.ofFn_get]
          have hguard (f : Fin ts.length → ℕ) :
              (∑ i, (a i + f i)) + 1 =
                  (PlaneTree.node ts).size - (PlaneTree.node ts).generationSize (k + 1) + r ↔
                (∑ i, f i) = r := by
            rw [hN, Finset.sum_add_distrib]
            omega
          rw [truncate_succ_eq_childrenEvent,
      bienaymeLaw_childrenEvent_inter_sizeEvent μ E hE a ha]
          have hfac (f : Fin ts.length → ℕ) :
              (if (∑ i, (a i + f i)) + 1 =
                  (PlaneTree.node ts).size - (PlaneTree.node ts).generationSize (k + 1) + r then
                ∏ i, bienaymeLaw μ (E i ∩ sizeEvent (a i + f i)) else 0) =
                (∏ i, bienaymeLaw μ (E i)) * (if (∑ i, f i) = r then
                  ∏ i, forestWeight (fun d => μ {d}) ((ts.get i).generationSize k) (f i)
                  else 0) := by
            by_cases hg : (∑ i, (a i + f i)) + 1 =
                (PlaneTree.node ts).size - (PlaneTree.node ts).generationSize (k + 1) + r
            · rw [ite_eq_left hg, ite_eq_left ((hguard f).mp hg)]
              calc
                _ = ∏ i, bienaymeLaw μ (E i) *
                    forestWeight (fun d => μ {d}) ((ts.get i).generationSize k) (f i) := by
                  apply Finset.prod_congr rfl
                  intro i _
                  exact ih (ts.get i) (f i)
                _ = _ := Finset.prod_mul_distrib
            · rw [ite_eq_right hg, ite_eq_right (fun hr => hg ((hguard f).mpr hr)), mul_zero]
          simp_rw [hfac]
          rw [ENNReal.tsum_mul_left, plane_generationSize_node_sum, forestWeight_vec]
          rw [bienaymeLaw_childrenEvent μ ts.length E hE]
          ac_rfl


private theorem forestWeight_poisson_one_succ {j r : ℕ} (hj : 1 ≤ j) (hr : j + 1 ≤ r) :
    (forestWeight (fun d => poissonMeasure 1 {d}) (j + 1) r).toReal =
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal *
        (((j : ℝ) + 1) / j) * (1 - (j : ℝ) / r) := by
  rw [forestWeight_poisson_one (by omega) hr, forestWeight_poisson_one hj (by omega)]
  let m := r - j - 1
  have hm : r - j = m + 1 := by dsimp [m]; omega
  have hm' : r - (j + 1) = m := by dsimp [m]; omega
  rw [hm, hm', Nat.factorial_succ, pow_succ]
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hrm : r = m + j + 1 := by dsimp [m]; omega
  have hrmreal : (r : ℝ) = (m : ℝ) + (j : ℝ) + 1 := by exact_mod_cast hrm
  push_cast
  field_simp
  nlinarith [hrmreal]

private theorem sizeEvent_poisson_one_ratio_succ {n : ℕ} (hn : 1 ≤ n) :
    (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (n + 1))).toReal =
      Real.exp 1 * ((n : ℝ) / (n + 1)) ^ n * ((n + 1 : ℝ) / n) := by
  rw [bienaymeLaw_poisson_one_sizeEvent_toReal hn,
    bienaymeLaw_poisson_one_sizeEvent_toReal (by omega)]
  have hf : (n.factorial : ℝ) = n * ((n - 1).factorial : ℝ) := by
    rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have he : Real.exp (-(n + 1 : ℕ) : ℝ) = Real.exp (-(n : ℝ)) * Real.exp (-1) := by
    rw [← Real.exp_add]
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  simp only [Nat.add_sub_cancel]
  rw [hf, he]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [div_pow, hpow]
  field_simp [Real.exp_ne_zero, hexp]
  simp only [Nat.cast_add, Nat.cast_one] at *
  linear_combination -(((n : ℝ) + 1) ^ n * ((n : ℝ) + 1)) * hexp

private theorem tendsto_one_sub_one_div_succ_pow :
    Tendsto (fun n : ℕ => (1 - (1 : ℝ) / (n + 1)) ^ n) atTop
      (𝓝 (Real.exp (-1))) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) * (-1 / (n + 1))) atTop (𝓝 (-1)) := by
    convert (tendsto_natCast_div_add_atTop (1 : ℝ)).neg using 1
    ext n
    ring
  convert Real.tendsto_one_add_pow_exp_of_tendsto hg using 1
  ext n
  congr 2
  ring

private theorem tendsto_sizeEvent_poisson_one_ratio_succ :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (n + 1))).toReal) atTop (𝓝 1) := by
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hinv : Tendsto (fun n : ℕ => (n + 1 : ℝ) / n) atTop (𝓝 1) := by
    convert hbase.inv₀ one_ne_zero using 1
    · ext n
      simp [div_eq_mul_inv]
    · simp
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1)) ^ n) atTop
      (𝓝 (Real.exp (-1))) := by
    have heq (n : ℕ) : (n : ℝ) / (n + 1) = 1 - (1 : ℝ) / (n + 1) := by
      have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    simpa only [heq] using tendsto_one_sub_one_div_succ_pow
  have hlim := (tendsto_const_nhds.mul (hpow.mul hinv) :
    Tendsto (fun n : ℕ => Real.exp 1 * (((n : ℝ) / (n + 1)) ^ n * ((n + 1 : ℝ) / n)))
      atTop (𝓝 (Real.exp 1 * (Real.exp (-1) * 1))))
  have heq : ∀ᶠ n : ℕ in atTop,
      (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal /
          (bienaymeLaw (poissonMeasure 1) (sizeEvent (n + 1))).toReal =
        Real.exp 1 * (((n : ℝ) / (n + 1)) ^ n * ((n + 1 : ℝ) / n)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [sizeEvent_poisson_one_ratio_succ hn]
    ring
  have heq' : (fun n : ℕ => Real.exp 1 *
      (((n : ℝ) / (n + 1)) ^ n * ((n + 1 : ℝ) / n))) =ᶠ[atTop]
      (fun n : ℕ => (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (n + 1))).toReal) := Filter.EventuallyEq.symm heq
  have ht := hlim.congr' heq'
  simpa only [mul_one, ← Real.exp_add,
    show (1 : ℝ) + (-1) = 0 by norm_num, Real.exp_zero] using ht

private theorem tendsto_forestWeight_poisson_one_div_size_zero {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun r : ℕ =>
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent r)).toReal) atTop (𝓝 (j : ℝ)) := by
  induction j with
  | zero => omega
  | succ j ih =>
      by_cases hj0 : j = 0
      · subst j
        simp only [Nat.zero_add, Nat.cast_one]
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop 1] with r hr
        rw [LocallyFinite.forestWeight_one_eq_bienaymeLaw_sizeEvent]
        have hp := bienaymeLaw_poisson_one_sizeEvent_pos hr
        exact (div_self (ne_of_gt (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)))).symm
      · have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hrec : ∀ᶠ r : ℕ in atTop,
            (forestWeight (fun d => poissonMeasure 1 {d}) (j + 1) r).toReal /
                (bienaymeLaw (poissonMeasure 1) (sizeEvent r)).toReal =
              ((forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
                (bienaymeLaw (poissonMeasure 1) (sizeEvent r)).toReal) *
              (((j : ℝ) + 1) / j) * (1 - (j : ℝ) / r) := by
          filter_upwards [eventually_ge_atTop (j + 1)] with r hr
          rw [forestWeight_poisson_one_succ hj hr]
          ring
        have hsub : Tendsto (fun r : ℕ => 1 - (j : ℝ) / r) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
        have hconst : Tendsto (fun _ : ℕ => ((j : ℝ) + 1) / j) atTop
            (𝓝 (((j : ℝ) + 1) / j)) := tendsto_const_nhds
        have hlim := (ih hj).mul (hconst.mul hsub)
        have hcast : (j : ℝ) * (((j : ℝ) + 1) / j * 1) = (j + 1 : ℕ) := by
          have hj0' : (j : ℝ) ≠ 0 := by positivity
          field_simp
          norm_cast
        rw [← hcast]
        apply hlim.congr'
        filter_upwards [hrec] with r hr
        simpa only [mul_assoc] using hr.symm

private theorem tendsto_forestWeight_poisson_one_div_sizeEvent_succ (j s : ℕ)
    (h : Tendsto (fun r : ℕ =>
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal) atTop (𝓝 (j : ℝ))) :
    Tendsto (fun r : ℕ =>
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + 1 + r))).toReal) atTop
      (𝓝 (j : ℝ)) := by
  have hrec : ∀ᶠ r : ℕ in atTop,
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
          (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + 1 + r))).toReal =
        ((forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
          (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal) *
        ((bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal /
          (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r + 1))).toReal) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hnew : 0 < (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r + 1))).toReal := by
      rw [bienaymeLaw_poisson_one_sizeEvent_toReal (by omega)]
      positivity
    have hold : 0 < (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal := by
      rw [bienaymeLaw_poisson_one_sizeEvent_toReal (by omega)]
      positivity
    have hsucc : s + 1 + r = s + r + 1 := by omega
    rw [hsucc]
    field_simp [hnew.ne', hold.ne']
  have hrat : Tendsto (fun r : ℕ =>
      (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r + 1))).toReal) atTop (𝓝 1) := by
    simpa [Function.comp_def, Nat.add_comm] using
      tendsto_sizeEvent_poisson_one_ratio_succ.comp (tendsto_add_atTop_nat s)
  have hlim := h.mul hrat
  simp only [mul_one] at hlim
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hrec) hlim

/-- For fixed frontier count `j` and additive below-frontier size `s`, the Poisson(1)
forest-mass/single-tree-size-mass ratio at size `s + r` tends to `j`. The statement includes
`j = 0`, whose numerator vanishes eventually, and `s = 0`. Real division is used throughout.
Both masses converted with `toReal` are finite, and the denominator is eventually positive,
including when `s = 0`. -/
theorem tendsto_forestWeight_poisson_one_div_sizeEvent (j s : ℕ) :
    Tendsto (fun r : ℕ =>
      (forestWeight (fun d => poissonMeasure 1 {d}) j r).toReal /
        (bienaymeLaw (poissonMeasure 1) (sizeEvent (s + r))).toReal) atTop
      (𝓝 (j : ℝ)) := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [forestWeight_zero, ite_eq_right (by omega : r ≠ 0), ENNReal.toReal_zero, zero_div]
  induction s with
  | zero =>
      simpa using tendsto_forestWeight_poisson_one_div_size_zero
        (Nat.one_le_iff_ne_zero.mpr hj)
  | succ s ih =>
      exact tendsto_forestWeight_poisson_one_div_sizeEvent_succ j s ih


/-- Every fixed finite plane truncation fibre has the same limiting mass under Poisson(1)
size conditioning as under the constructed Kesten tree. The conditioned measure is zero at size
zero and a probability measure at every positive size. -/
theorem tendsto_cond_sizeEvent_truncate_poisson_one (k : ℕ) (t : PlaneTree) :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
        {T : LocallyFinite.Tree | truncate k T = t}) atTop
      (𝓝 (treeLaw (poissonMeasure 1)
        (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])
        {T : LocallyFinite.Tree | truncate k T = t})) := by
  let C := bienaymeLaw (poissonMeasure 1) {T : LocallyFinite.Tree | truncate k T = t}
  let K := treeLaw (poissonMeasure 1)
    (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
    {T : LocallyFinite.Tree | truncate k T = t}
  have hK : K = (t.generationSize k : ℝ≥0∞) * C := by
    exact generation_density_critical (poissonMeasure 1)
      (by simp [offspringMean_poisson_one]) (by simp [offspringMean_poisson_one])
      offspringMean_poisson_one k t
  have hKtop : K ≠ ∞ := by
    rw [hK]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) hKtop).mp
  rw [hK, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hratio := (tendsto_forestWeight_poisson_one_div_sizeEvent
    (t.generationSize k) (t.size - t.generationSize k)).comp (tendsto_sub_atTop_nat
      (t.size - t.generationSize k))
  have hlim := hratio.mul_const C.toReal
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [eventually_ge_atTop (t.size - t.generationSize k + 1)] with n hn
  let r := n - (t.size - t.generationSize k)
  have hnr : t.size - t.generationSize k + r = n := by dsimp [r]; omega
  have heq : ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal =
        C.toReal * ((forestWeight (fun d => poissonMeasure 1 {d})
          (t.generationSize k) r).toReal /
          (bienaymeLaw (poissonMeasure 1) (sizeEvent n)).toReal) := by
    rw [cond_apply (measurableSet_sizeEvent n), Set.inter_comm]
    rw [← hnr, bienaymeLaw_truncate_inter_sizeEvent]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
    dsimp [C]
    ring
  change ((forestWeight (fun d => poissonMeasure 1 {d}) (t.generationSize k) r).toReal /
      (bienaymeLaw (poissonMeasure 1) (sizeEvent
        (t.size - t.generationSize k + r))).toReal) * C.toReal =
    ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
      {T : LocallyFinite.Tree | truncate k T = t}).toReal
  rw [hnr, heq]
  ring


private theorem tendsto_measure_iUnion_atoms {ι : Type*} [Countable ι]
    (A : ι → Set LocallyFinite.Tree) (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hcover : (⋃ i, A i) = Set.univ)
    (μ : ℕ → Measure LocallyFinite.Tree) (ν : Measure LocallyFinite.Tree)
    [IsProbabilityMeasure ν] (hatom : ∀ i, Tendsto (fun n => μ n (A i)) atTop (𝓝 (ν (A i))))
    (htotal : ∀ᶠ n in atTop, μ n Set.univ = 1) (S : Set ι) :
    Tendsto (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) atTop
      (𝓝 (ν (⋃ i : {i // i ∈ S}, A i))) := by
  have hmeas (T : Set ι) : MeasurableSet (⋃ i : {i // i ∈ T}, A i) :=
    MeasurableSet.iUnion fun i => hA i
  have hdisj' (T : Set ι) : Pairwise (Function.onFun Disjoint
      fun i : {i // i ∈ T} => A i) := by
    intro i j hij
    exact hdisj (fun h => hij (Subtype.ext h))
  have hunion (ρ : Measure LocallyFinite.Tree) (T : Set ι) :
      ρ (⋃ i : {i // i ∈ T}, A i) = ∑' i : {i // i ∈ T}, ρ (A i) :=
    measure_iUnion (hdisj' T) fun i => hA i
  have hcomp (T : Set ι) :
      (⋃ i : {i // i ∈ Tᶜ}, A i) = (⋃ i : {i // i ∈ T}, A i)ᶜ := by
    ext x
    constructor
    · intro hx hxT
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxT
      have hv : (i : ι) = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hi hj
      exact i.2 (by rw [hv]; exact j.2)
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ (⋃ i, A i) from hcover.symm ▸ trivial)
      apply Set.mem_iUnion.mpr
      refine ⟨⟨i, ?_⟩, hi⟩
      intro hiT
      exact hx (Set.mem_iUnion.mpr ⟨⟨i, hiT⟩, hi⟩)
  have hlower (T : Set ι) : ν (⋃ i : {i // i ∈ T}, A i) ≤
      liminf (fun n => μ n (⋃ i : {i // i ∈ T}, A i)) atTop := by
    rw [hunion, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    have hlim : Tendsto (fun n => ∑ i ∈ F, μ n (A i)) atTop
        (𝓝 (∑ i ∈ F, ν (A i))) := by
      apply tendsto_finsetSum
      intro i hi
      exact hatom i
    calc
      _ = liminf (fun n => ∑ i ∈ F, μ n (A i)) atTop := hlim.liminf_eq.symm
      _ ≤ _ := Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n => by
        rw [hunion]
        exact ENNReal.sum_le_tsum F)
  have hadd (ρ : Measure LocallyFinite.Tree) (T : Set ι) :
      ρ (⋃ i : {i // i ∈ T}, A i) + ρ (⋃ i : {i // i ∈ Tᶜ}, A i) = ρ Set.univ := by
    calc
      _ = ρ (⋃ i : {i // i ∈ T}, A i) + ρ (⋃ i : {i // i ∈ T}, A i)ᶜ := by rw [hcomp T]
      _ = ρ Set.univ := measure_add_measure_compl (hmeas T)
  have heq : (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) =ᶠ[atTop]
      (fun n => 1 - μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) := by
    filter_upwards [htotal] with n hn
    have ha := hadd (μ n) S
    rw [hn] at ha
    exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ha
  have hsup : limsup (fun n => μ n (⋃ i : {i // i ∈ S}, A i)) atTop ≤
      ν (⋃ i : {i // i ∈ S}, A i) := by
    calc
      _ = limsup (fun n => 1 - μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) atTop := limsup_congr heq
      _ = 1 - liminf (fun n => μ n (⋃ i : {i // i ∈ Sᶜ}, A i)) atTop :=
        ENNReal.limsup_const_sub atTop _ ENNReal.one_ne_top
      _ ≤ 1 - ν (⋃ i : {i // i ∈ Sᶜ}, A i) := tsub_le_tsub_left (hlower Sᶜ) 1
      _ = ν (⋃ i : {i // i ∈ S}, A i) := by
        have ha := hadd ν S
        rw [measure_univ] at ha
        exact (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ha).symm
  exact tendsto_of_le_liminf_of_limsup_le (hlower S) hsup

/-- For every set `S` of finite plane trees, the mass of `{T | truncate k T ∈ S}` under Poisson(1)
size conditioning converges to its Kesten-tree mass. This is the fixed-depth unlabelled plane-tree
convergence step used in [FerayKortchemski2019]. Countable fibres, probability normalization, and
finite approximation pass from truncation atoms to arbitrary sets, with no measurable-space
instance on `PlaneTree`. For every `S`, the set `{T | truncate k T ∈ S}` is a countable union of
the measurable fibres `{T | truncate k T = t}` with `t ∈ S`. It is therefore measurable, and
`cond` and `treeLaw` evaluate it by ordinary measure with no outer-measure artefacts. -/
theorem tendsto_cond_sizeEvent_truncate_mem_poisson_one (k : ℕ) (S : Set PlaneTree) :
    Tendsto (fun n : ℕ =>
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n]
        {T : LocallyFinite.Tree | truncate k T ∈ S}) atTop
      (𝓝 (treeLaw (poissonMeasure 1)
        (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])
        {T : LocallyFinite.Tree | truncate k T ∈ S})) := by
  let A : PlaneTree → Set LocallyFinite.Tree := fun t => {T | truncate k T = t}
  have hA : ∀ t, MeasurableSet (A t) := measurableSet_truncate_eq k
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro T hs ht
    exact hst (hs.symm.trans ht)
  have hcover : (⋃ t, A t) = Set.univ := by
    ext T
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨truncate k T, rfl⟩
  have htotal : ∀ᶠ n in atTop,
      (bienaymeLaw (poissonMeasure 1))[|sizeEvent n] Set.univ = 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact @measure_univ _ _ ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n])
      (isProbabilityMeasure_cond_sizeEvent (poissonMeasure 1)
        (ne_of_gt (bienaymeLaw_poisson_one_sizeEvent_pos hn)))
  have heq : (⋃ t : {t // t ∈ S}, A t) = {T | truncate k T ∈ S} := by
    ext T
    simp [A]
  rw [← heq]
  exact tendsto_measure_iUnion_atoms A hA hdisj hcover
    (fun n => (bienaymeLaw (poissonMeasure 1))[|sizeEvent n])
    (treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one]))
    (fun t => by simpa [A] using tendsto_cond_sizeEvent_truncate_poisson_one k t) htotal S

end BGW.Spine
