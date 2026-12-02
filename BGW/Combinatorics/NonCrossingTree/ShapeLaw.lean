/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossingTree.Basic
import all BGW.Combinatorics.NonCrossingTree.ShapeAux
public import BGW.LocallyFinite.RootModified
public import BGW.Probability.WeightedFinite
import BGW.Tree.Finite
import Mathlib.Data.List.GetD

/-!
# Shape laws of weighted noncrossing trees

Weighted embedded noncrossing trees and their root-modified conditioned Bienaymé shape laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Combinatorics.NonCrossingTree

open BGW BGW.Combinatorics.Dissection
open BGW.LocallyFinite

noncomputable section

/-- The weight of a plane-tree shape: root degree at the root, graph degree elsewhere.
The singleton factor is one, so `w 0` is unused. -/
def planeShapeWeight (w : ℕ → ℝ≥0) (t : PlaneTree) : ℝ≥0 :=
  (if t.rootDegree = 0 then 1 else w t.rootDegree) *
    (t.degrees.tail.map fun k => w (k + 1)).prod

/-- The weight of an embedded tree is the weight of its shape. -/
noncomputable def noncrossingTreeWeight (w : ℕ → ℝ≥0) {n : ℕ} (hn : 0 < n)
    (θ : NoncrossingTree n) : ℝ≥0 :=
  planeShapeWeight w (shape hn θ)

/-- At size at least two, embedded weight is the product of weights of all graph degrees. -/
theorem noncrossingTreeWeight_eq_prod_degree (w : ℕ → ℝ≥0) {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    noncrossingTreeWeight w (by omega) θ =
      ∏ v : Fin n, w (by classical exact (chordGraph θ.edges).degree v) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let hpos : 0 < m + 1 := Nat.succ_pos m
  let D := noncrossingTreeEquiv_decoratedPlaneTree hpos θ
  have hθ : leftCornerInverse hpos D = θ := leftCornerInverse_noncrossingTreeEquiv hpos θ
  have hsurj : Function.Surjective (vertexClock hpos D) := by
    have : Nontrivial (Fin (m + 1)) :=
      ⟨⟨⟨0, hpos⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
    intro v
    obtain ⟨u, hu⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial v
    rw [← hθ] at hu
    change (chordGraph (leftCornerEdges hpos D)).Adj v u at hu
    rw [chordGraph, SimpleGraph.fromEdgeSet_adj] at hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu.1
    rcases Sym2.eq_iff.mp hi with hi | hi
    · exact ⟨i.1, hi.1⟩
    · exact ⟨parentIndex D i, hi.2⟩
  let e := Equiv.ofBijective (vertexClock hpos D)
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  rw [← Equiv.prod_comp e]
  change planeShapeWeight w D.1.1 =
    ∏ i : Fin (m + 1), w ((chordGraph θ.edges).degree (vertexClock hpos D i))
  have hd (i : Fin (m + 1)) :
      (chordGraph θ.edges).degree (vertexClock hpos D i) =
        if i.1 = 0 then D.1.1.degrees.getD i.1 0 else D.1.1.degrees.getD i.1 0 + 1 := by
    rw [← hθ]
    exact degree_leftCornerInverse_vertexClock hpos D i
  simp only [hd]
  have hr : D.1.1.rootDegree ≠ 0 := rootDegree_ne_zero_of_size (by
    rw [D.1.2]
    exact hn)
  have hdeg : D.1.1.degrees.getD 0 0 = D.1.1.rootDegree := by
    generalize D.1.1 = t
    cases t with
    | node ts => simp [PlaneTree.degrees_node]
  rw [Fin.prod_univ_succ]
  change planeShapeWeight w D.1.1 = w (D.1.1.degrees.getD 0 0) *
    ∏ i : Fin m, w (D.1.1.degrees.getD (i.1 + 1) 0 + 1)
  rw [prod_degrees_tail D.1.2 (fun k => w (k + 1)), hdeg, planeShapeWeight, ite_eq_right hr]

/-- The total embedded weight at a positive size. -/
noncomputable def partitionFunction (w : ℕ → ℝ≥0) (n : ℕ) (hn : 0 < n) : ℝ≥0 :=
  ∑ θ : NoncrossingTree n, noncrossingTreeWeight w hn θ

/-- The simply generated law proportional to embedded noncrossing-tree weights. -/
noncomputable def simplyGeneratedNoncrossingTreePMF (w : ℕ → ℝ≥0) (n : ℕ) (hn : 0 < n)
    (h : 0 < partitionFunction w n hn) : PMF (NoncrossingTree n) :=
  BGW.Probability.weightedFinitePMFNNReal (noncrossingTreeWeight w hn) h

private def uniformChain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | n + 1 => PlaneTree.node [uniformChain n]

private theorem size_uniformChain (n : ℕ) : (uniformChain n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [uniformChain, ih, Nat.add_comm]

private def uniformDecoratedChain (n : ℕ) (hn : 0 < n) : DecoratedPlaneTree n :=
  ⟨⟨uniformChain (n - 1), (size_uniformChain (n - 1)).trans (by omega)⟩,
    ⟨fun _ => 0, ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩⟩⟩

/-- The partition function for uniform weights is positive at every positive size. -/
theorem partitionFunction_uniform_pos (n : ℕ) (hn : 0 < n) :
    0 < partitionFunction (fun _ => 1) n hn := by
  classical
  let θ := leftCornerInverse hn (uniformDecoratedChain n hn)
  apply Finset.sum_pos' (fun _ _ => zero_le)
  refine ⟨θ, Finset.mem_univ _, ?_⟩
  simp [noncrossingTreeWeight, planeShapeWeight]

/-- The uniform probability law on embedded noncrossing trees of a positive size. -/
noncomputable def uniformNoncrossingTreePMF (n : ℕ) (hn : 0 < n) : PMF (NoncrossingTree n) :=
  simplyGeneratedNoncrossingTreePMF (fun _ => 1) n hn (partitionFunction_uniform_pos n hn)

/-- Weighted shape pushforward is root-modified size conditioning by
[KortchemskiMarzouk2015], Theorem `thm:arbre_SG_presque_GW`. -/
theorem map_shape_eq_rootModifiedCondSize (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (a b c : ℝ≥0∞) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hμ₀ : ∀ k : ℕ, k ≠ 0 → μ₀ {k} = c * (w k : ℝ≥0∞) * b ^ k)
    (hμ : ∀ k : ℕ, μ {k} = a * (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)
    {n : ℕ} (hn : 2 ≤ n) (h : 0 < partitionFunction w n (by omega)) :
    ((simplyGeneratedNoncrossingTreePMF w n (by omega) h).map fun θ =>
      (shape (by omega) θ).toLocallyFinite).toMeasure = rootModifiedCondSize μ₀ μ n := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let p : 0 < m + 1 := Nat.succ_pos m
  let K : ℝ≥0∞ := c * a ^ m * b ^ m
  let ν := rootModifiedLaw μ₀ μ
  let S := {t : PlaneTree // t.size = m + 1}
  let X := NoncrossingTree (m + 1)
  let g (θ : X) := (shape p θ).toLocallyFinite
  let W (θ : X) : ℝ≥0∞ := noncrossingTreeWeight w p θ
  let Z : ℝ≥0∞ := partitionFunction w (m + 1) p
  let _ : ∀ t : S, Fintype (LeftCornerLabels t.1 (m + 1)) :=
    fun t => Fintype.ofEquiv _ (cornerChoices t.1 m).symm
  let _ : Fintype (DecoratedPlaneTree (m + 1)) :=
    inferInstanceAs (Fintype (Σ t : S, LeftCornerLabels t.1 (m + 1)))
  have hZ : ∑ θ : X, W θ = Z := by
    simp only [W, Z, partitionFunction, ENNReal.ofNNReal_finsetSum, X]
  have hZ0 : Z ≠ 0 := ENNReal.coe_ne_zero.mpr h.ne'
  have hK0 : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero _ (ordinary_tilt_ne_zero μ w hμ)))
      (pow_ne_zero _ hb0)
  have hatom (t : S) :
      ν {t.1.toLocallyFinite} = K *
        (((Fintype.card (LeftCornerLabels t.1 (m + 1))) : ℕ) : ℝ≥0∞) *
        (planeShapeWeight w t.1 : ℝ≥0∞) := by
    have ht := t.2
    have hr := rootDegree_ne_zero_of_size (show 2 ≤ t.1.size by omega)
    rw [rootModifiedLaw_atom_of_tilt μ₀ μ w a b c hμ₀ hμ t.1 hr, ht,
      Nat.add_sub_cancel, corner_count ht, planeShapeWeight, ite_eq_right hr, ENNReal.coe_mul,
      coe_prod_weight, List.prod_map_mul]
    dsimp only [K]
    ac_rfl
  have hmass (A : Set Tree) (hA : MeasurableSet A) :
      ν (A ∩ sizeEvent (m + 1)) = K * ∑ θ : X, (if g θ ∈ A then W θ else 0) := by
    rw [measure_inter_sizeEvent ν _ A hA, Finset.mul_sum]
    let e := decoratedPlaneTreeEquivNoncrossingTree p
    rw [← Equiv.sum_comp e]
    change
      (∑ t : S, if t.1.toLocallyFinite ∈ A then ν {t.1.toLocallyFinite} else 0) =
      ∑ D : Σ t : S, LeftCornerLabels t.1 (m + 1),
        K * (if g (e D) ∈ A then W (e D) else 0)
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro t _
    have he (l : LeftCornerLabels t.1 (m + 1)) : shape p (e ⟨t, l⟩) = t.1 :=
      shape_leftCornerInverse p ⟨t, l⟩
    simp only [g, W, noncrossingTreeWeight, he]
    by_cases ht : t.1.toLocallyFinite ∈ A
    · rw [ite_eq_left ht, hatom]
      simp only [ite_eq_left ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ac_rfl
    · simp [ht]
  have hden : ν (sizeEvent (m + 1)) = K * Z := by
    simpa only [Set.univ_inter, Set.mem_univ, ite_true, hZ] using hmass Set.univ MeasurableSet.univ
  have hKtop : K ≠ ∞ := by
    let _ := rootModifiedLaw_probability μ₀ μ
    intro he
    have hν : ν (sizeEvent (m + 1)) ≠ ∞ := measure_ne_top _ _
    exact hν (by rw [hden, he, ENNReal.top_mul hZ0])
  ext A hA
  rw [weighted_pmf_map_apply _ _ _ hA]
  change (∑ θ : X, if g θ ∈ A then simplyGeneratedNoncrossingTreePMF w _ p h θ else 0) =
    rootModifiedCondSize μ₀ μ (m + 1) A
  have hp (θ : X) : simplyGeneratedNoncrossingTreePMF w _ p h θ = W θ / Z := by
    unfold simplyGeneratedNoncrossingTreePMF BGW.Probability.weightedFinitePMFNNReal
    rw [BGW.Probability.weightedFinitePMF_apply, ← hZ]
  calc
    _ = Z⁻¹ * ∑ θ : X, (if g θ ∈ A then W θ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro θ _
      by_cases hg : g θ ∈ A <;> simp [hg, hp, ENNReal.div_eq_inv_mul]
    _ = _ := by
      rw [rootModifiedCondSize, cond_apply (measurableSet_sizeEvent _)]
      change _ = (ν (sizeEvent (m + 1)))⁻¹ * ν (sizeEvent (m + 1) ∩ A)
      rw [Set.inter_comm, hmass _ hA, hden]
      exact ENNReal.div_eq_inv_mul.symm.trans
        ((ENNReal.mul_div_mul_left _ _ hK0 hKtop).symm.trans ENNReal.div_eq_inv_mul)

/-- The reciprocal-sum tilt specialization of the weighted shape law in
[KortchemskiMarzouk2015], with no criticality assumption. The retained hypotheses
specify a finite tilt and positive finite normalizing sums. The supplied atom formulas and the
main law only need the nonzero reciprocal root factor. -/
@[nolint unusedArguments]
theorem map_shape_eq_rootModifiedCondSize_reciprocalTilt (μ₀ μ : Measure ℕ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] (w : ℕ → ℝ≥0)
    (b : ℝ≥0∞) (hb0 : b ≠ 0) (_hbtop : b ≠ ∞)
    (_hroot0 : (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * b ^ k) ≠ 0)
    (hroottop : (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * b ^ k) ≠ ∞)
    (_hord0 : (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k) ≠ 0)
    (_hordtop : (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k) ≠ ∞)
    (hμ₀ : ∀ k : ℕ, k ≠ 0 → μ₀ {k} =
      (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * b ^ k)⁻¹ *
        (w k : ℝ≥0∞) * b ^ k)
    (hμ : ∀ k : ℕ, μ {k} =
      (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)⁻¹ *
        (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)
    {n : ℕ} (hn : 2 ≤ n) (h : 0 < partitionFunction w n (by omega)) :
    ((simplyGeneratedNoncrossingTreePMF w n (by omega) h).map fun θ =>
      (shape (by omega) θ).toLocallyFinite).toMeasure = rootModifiedCondSize μ₀ μ n := by
  exact map_shape_eq_rootModifiedCondSize μ₀ μ w
    (∑' k : ℕ, (k + 1 : ℝ≥0∞) * (w (k + 1) : ℝ≥0∞) * b ^ k)⁻¹ b
    (∑' k : ℕ, if k = 0 then 0 else (w k : ℝ≥0∞) * b ^ k)⁻¹ hb0
    (by simp [hroottop]) hμ₀ hμ hn h

/-- The unnormalized uniform root-shape masses, with zero mass at zero. -/
private def uniformTreeRootWeight (k : ℕ) : ℝ≥0∞ :=
  if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k

/-- The uniform root-shape weights sum to one. -/
private theorem uniformTreeRootWeight_hasSum : HasSum uniformTreeRootWeight 1 := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [tsum_eq_zero_add' ENNReal.summable]
  have hterm (k : ℕ) : uniformTreeRootWeight (k + 1) =
      (2 / 3 : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ k := by
    rw [uniformTreeRootWeight, ite_eq_right (Nat.succ_ne_zero k)]
    simp only [div_eq_mul_inv, ENNReal.inv_pow, one_mul]
    rw [pow_succ', mul_assoc]
  rw [show uniformTreeRootWeight 0 = 0 by rfl, zero_add, tsum_congr hterm,
    ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hlt : (1 / 3 : ℝ≥0∞) < 1 := by norm_num
  have htop : (1 - (1 / 3 : ℝ≥0∞))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hlt))
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by finiteness) htop)
    ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hlt.le ENNReal.one_ne_top]
  norm_num [ENNReal.toReal_div]

/-- The root offspring law for the shape of a uniform noncrossing tree. -/
@[no_expose] def uniformTreeRootOffspring : PMF ℕ :=
  ⟨uniformTreeRootWeight, uniformTreeRootWeight_hasSum⟩

/-- Every root offspring atom has its explicit uniform shape-law mass. -/
theorem uniformTreeRootOffspring_apply (k : ℕ) :
    uniformTreeRootOffspring k = if k = 0 then 0 else 2 / (3 : ℝ≥0∞) ^ k := by
  rfl

/-- The unnormalized uniform ordinary-vertex shape masses. -/
private def uniformTreeOrdinaryWeight (k : ℕ) : ℝ≥0∞ :=
  4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2)

private theorem hasSum_ennreal_ofReal {f : ℕ → ℝ} {x : ℝ}
    (hf : ∀ k, 0 ≤ f k) (h : HasSum f x) :
    HasSum (fun k => ENNReal.ofReal (f k)) (ENNReal.ofReal x) := by
  apply ENNReal.summable.hasSum_iff.mpr
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h.summable, h.tsum_eq]

/-- The uniform ordinary shape weights sum to one. -/
private theorem uniformTreeOrdinaryWeight_hasSum : HasSum uniformTreeOrdinaryWeight 1 := by
  let f : ℕ → ℝ := fun k => 4 * (k + 1) / 3 ^ (k + 2)
  have hr : ‖(1 / 3 : ℝ)‖ < 1 := by norm_num
  have hg : HasSum (fun k : ℕ => (1 / 3 : ℝ) ^ k) (1 - 1 / 3)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hn := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have hres := (hn.add hg).mul_left (4 / 9 : ℝ)
  have hf : HasSum f 1 := by
    convert hres using 1
    · funext k
      simp only [f, div_eq_mul_inv, one_mul, pow_add, mul_inv, inv_pow]
      ring
    · norm_num
  convert hasSum_ennreal_ofReal (f := f) (x := 1) (fun k => by positivity) hf using 1
  · funext k
    unfold f uniformTreeOrdinaryWeight
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_pow (by norm_num)]
    simp
  · norm_num

/-- The ordinary offspring law for nonroot vertices of a noncrossing-tree shape. -/
@[no_expose] def uniformTreeOrdinaryOffspring : PMF ℕ :=
  ⟨uniformTreeOrdinaryWeight, uniformTreeOrdinaryWeight_hasSum⟩

/-- Every ordinary offspring atom has its explicit uniform shape-law mass. -/
theorem uniformTreeOrdinaryOffspring_apply (k : ℕ) :
    uniformTreeOrdinaryOffspring k = 4 * (k + 1 : ℝ≥0∞) / (3 : ℝ≥0∞) ^ (k + 2) := by
  rfl

/-- The root law has no zero-offspring atom. -/
@[simp] theorem uniformTreeRootOffspring_zero : uniformTreeRootOffspring 0 = 0 := by
  rw [uniformTreeRootOffspring_apply]
  rfl

/-- The ordinary law has zero-offspring mass `4/9`. -/
@[simp] theorem uniformTreeOrdinaryOffspring_zero :
    uniformTreeOrdinaryOffspring 0 = 4 / (9 : ℝ≥0∞) := by
  rw [uniformTreeOrdinaryOffspring_apply]
  norm_num

/-- At uniform weights, the shape law is root-modified size conditioning by
[CurienKortchemski2014NonCrossing], Theorem `thm:MarckertPanholzer`, for every `n ≥ 2`. -/
theorem map_uniformNoncrossingTreePMF_shape {n : ℕ} (hn : 2 ≤ n) :
    ((uniformNoncrossingTreePMF n (by omega)).map fun θ =>
      (shape (by omega) θ).toLocallyFinite).toMeasure =
        rootModifiedCondSize uniformTreeRootOffspring.toMeasure
          uniformTreeOrdinaryOffspring.toMeasure n := by
  apply map_shape_eq_rootModifiedCondSize _ _ (fun _ => 1) (4 / 9) (1 / 3) 2
      (by norm_num) (by norm_num)
  · intro k hk
    rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
      uniformTreeRootOffspring_apply]
    simp only [ENNReal.coe_one, mul_one, ite_eq_right hk, div_eq_mul_inv,
      ENNReal.inv_pow, one_mul]
  · intro k
    rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
      uniformTreeOrdinaryOffspring_apply]
    simp only [ENNReal.coe_one, mul_one, div_eq_mul_inv, ENNReal.inv_pow, one_mul]
    rw [pow_add, ← ENNReal.inv_pow (a := 3) (n := 2), show (3 : ℝ≥0∞) ^ 2 = 9 by norm_num]
    ac_rfl
  · exact hn

/-- The singleton uniform shape law is a Dirac measure. -/
theorem map_uniformNoncrossingTreePMF_shape_one :
    ((uniformNoncrossingTreePMF 1 Nat.zero_lt_one).map fun θ =>
      (shape Nat.zero_lt_one θ).toLocallyFinite).toMeasure =
        Measure.dirac PlaneTree.leaf.toLocallyFinite := by
  have hs : ∀ θ : NoncrossingTree 1, shape Nat.zero_lt_one θ = PlaneTree.leaf := by
    intro θ
    have ht := size_shape Nat.zero_lt_one θ
    cases htree : shape Nat.zero_lt_one θ with
    | node ts =>
      rw [htree, PlaneTree.size_node] at ht
      have hle : ts.length ≤ (ts.map PlaneTree.size).sum := by
        simpa only [List.length_map] using
          List.length_le_sum_of_one_le (ts.map PlaneTree.size) (by
            intro m hm
            obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
            exact PlaneTree.size_pos s)
      have hnil : ts = [] := List.length_eq_zero_iff.mp (by omega)
      simp [PlaneTree.leaf, hnil]
  have hfun : (fun θ : NoncrossingTree 1 =>
      (shape Nat.zero_lt_one θ).toLocallyFinite) =
      Function.const _ PlaneTree.leaf.toLocallyFinite := by
    funext θ
    exact congrArg PlaneTree.toLocallyFinite (hs θ)
  rw [hfun, PMF.map_const, PMF.toMeasure_pure]


end

end BGW.Combinatorics.NonCrossingTree
