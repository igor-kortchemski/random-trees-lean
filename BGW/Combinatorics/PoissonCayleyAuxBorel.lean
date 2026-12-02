/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.PoissonCayleyAuxFibre
public import BGW.LocallyFinite.SimplyGenerated
public import BGW.LocallyFinite.WalkLaw
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The Poisson weight identity

Private helper module for `BGW.Combinatorics.PoissonCayley`. The Poisson(1) weight of a plane
tree of size `n` is `e^{-n}` times its inverse-factorial weight. Kemperman's identity and the
Poisson convolution law give the Borel normalization `Σ_{|t| = n} ∏_u 1 / k_u! = n^{n-1} / n!`.
Summed over all bijective labellings, the inverse-factorial weights total `n^{n-1}`, which is the
number of labelled trees with a distinguished root. Since every fibre weight is at most one, each
fibre of the order-forgetting map has weight exactly one.
-/

@[expose] public section

namespace BGW.Combinatorics.PoissonCayleyAux

open BGW BGW.PlaneTree MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private theorem degrees_eq (t : PlaneTree) :
    t.degrees = t.vertices.map (fun u => ((t.fringe? u).map rootDegree).getD 0) := by
  have h := congrArg (List.map fun d : Option ℕ => d.getD 0)
    (map_fringe?_vertices_rootDegree t).symm
  simpa [List.map_map, Function.comp_def] using h

private theorem weight_eq_prod (p : ℕ → ℝ≥0∞) (t : PlaneTree) :
    t.weight p = ∏ u : t.Vertex, p (deg t u) := by
  classical
  rw [PlaneTree.weight, degrees_eq, List.map_map, ← List.prod_toFinset _ (nodup_vertices t)]
  exact Finset.prod_subtype _ (fun a => by rw [List.mem_toFinset, mem_vertices_iff]) _

theorem wt_nonneg (t : PlaneTree) : 0 ≤ wt t :=
  Finset.prod_nonneg fun _ _ => by positivity

theorem weight_poisson (t : PlaneTree) :
    t.weight (fun d => poissonMeasure 1 {d}) =
      ENNReal.ofReal (Real.exp (-1) ^ t.size * wt t) := by
  rw [weight_eq_prod]
  simp_rw [poissonMeasure_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  congr 1
  rw [wt, ← BGW.ContinuumTrees.FiniteTree.card_vertex, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp [div_eq_mul_inv]

theorem poisson_sizeEvent (n : ℕ) :
    LocallyFinite.bienaymeLaw (poissonMeasure 1) (LocallyFinite.sizeEvent n) =
      ENNReal.ofReal (Real.exp (-1) ^ n * ∑ t : {t : PlaneTree // t.size = n}, wt t.1) := by
  have hp : (fun k => (((poissonMeasure 1 {k}).toNNReal : ℝ≥0) : ℝ≥0∞)) =
      fun k => poissonMeasure 1 {k} :=
    funext fun k => ENNReal.coe_toNNReal (measure_ne_top _ _)
  have h := LocallyFinite.bienaymeLaw_sizeEvent_eq_sum_weight_coe (poissonMeasure 1)
    (fun k => (poissonMeasure 1 {k}).toNNReal)
    (fun k => (ENNReal.coe_toNNReal (measure_ne_top _ _)).symm) n
  simp only [hp] at h
  rw [h, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    mul_nonneg (by positivity) (wt_nonneg t.1))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [weight_poisson, t.2]

/- This proof is copied from the private theorem `map_sum_poisson_aux` in
`BGW/Multitype/TwoType/BorelOffspringRowsAuxForest.lean`; the same proof also occurs in
`BorelZeroDensityAuxBorelTanner`. The copy keeps this Cayley supplier independent of the optional
two-type layer. -/
/-- Independent Poisson variables add up to a Poisson variable. -/
private theorem map_sum_poisson (p : ℝ≥0) (r : ℕ) :
    (Measure.pi (fun _ : Fin r => poissonMeasure p)).map
      (fun ω : Fin r → ℕ => ∑ i, ω i) = poissonMeasure ((r : ℝ≥0) * p) := by
  induction r with
  | zero =>
    rw [Measure.pi_of_empty, Measure.map_dirac' (by fun_prop)]
    symm
    apply Measure.ext_of_singleton
    intro n
    cases n <;> simp [poissonMeasure_singleton]
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℕ) 0
    have hcomp : (fun ω : Fin (r + 1) → ℕ => ∑ i, ω i) =
        (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) ∘ e := by
      funext ω
      simp [e, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp, ← Measure.map_map (by fun_prop) e.measurable,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => poissonMeasure p) 0).map_eq]
    have hadd : (fun z : ℕ × (Fin r → ℕ) => z.1 + ∑ i, z.2 i) =
        (fun z : ℕ × ℕ => z.1 + z.2) ∘ Prod.map id (fun ω => ∑ i, ω i) := rfl
    rw [hadd, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map]
    · simp only [ih, Measure.map_id, Nat.cast_succ, add_mul, one_mul]
      simpa [Measure.conv, add_comm] using
        (poissonMeasure_conv_poissonMeasure p ((r : ℝ≥0) * p))
    · exact measurable_id
    · fun_prop

/-- Kemperman's identity for the Poisson(1) tree. -/
private theorem natCast_mul_poisson_sizeEvent (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ≥0∞) * LocallyFinite.bienaymeLaw (poissonMeasure 1) (LocallyFinite.sizeEvent n) =
      ENNReal.ofReal (Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n - 1) / (n - 1).factorial) := by
  rw [LocallyFinite.natCast_mul_bienaymeLaw_sizeEvent_eq_pi]
  have he : countBridges n = (fun ω : Fin n → ℕ => ∑ i, ω i) ⁻¹' {n - 1} := by
    ext ω
    simp only [countBridges, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h <;> omega
  rw [he, ← Measure.map_apply (by fun_prop) (measurableSet_singleton _), map_sum_poisson,
    poissonMeasure_singleton]
  congr 1
  simp

/-- The Borel normalization of inverse-factorial weights. -/
theorem sum_wt_size_mul (n : ℕ) (hn : 1 ≤ n) :
    (∑ t : {t : PlaneTree // t.size = n}, wt t.1) * n.factorial = (n : ℝ) ^ (n - 1) := by
  set S := ∑ t : {t : PlaneTree // t.size = n}, wt t.1
  have hS : 0 ≤ S := Finset.sum_nonneg fun t _ => wt_nonneg t.1
  have h := natCast_mul_poisson_sizeEvent n hn
  rw [poisson_sizeEvent, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity),
    eq_div_iff (by positivity)] at h
  have hexp : Real.exp (-1) ^ n = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hexp] at h
  have hf : (n.factorial : ℝ) = n * (n - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : n ≠ 0), Nat.cast_mul]
  have key : Real.exp (-(n : ℝ)) * (S * n.factorial) =
      Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n - 1) := by
    rw [hf]
    linear_combination h
  exact mul_left_cancel₀ (Real.exp_pos _).ne' key

open Classical in
private theorem sum_wt_RLPT (n : ℕ) (hn : 1 ≤ n) :
    ∑ x : RLPT n, wt x.1.1 = (n : ℝ) ^ (n - 1) := by
  rw [Fintype.sum_sigma]
  have hcard : ∀ t : {t : PlaneTree // t.size = n},
      Fintype.card (t.1.Vertex ≃ Fin n) = n.factorial := fun t => by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq
      ((BGW.ContinuumTrees.FiniteTree.card_vertex t.1).trans t.2)),
      BGW.ContinuumTrees.FiniteTree.card_vertex, t.2]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [← sum_wt_size_mul n hn, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- The order-forgetting map with the root label. -/
noncomputable def fibreMap {n : ℕ} (x : RLPT n) : LabelledTree n × Fin n :=
  (⟨graphOf x, (SimpleGraph.Iso.comap x.2.symm _).isTree_iff.mpr
    (PlaneTree.vertexGraph_isTree _)⟩, rootLabel x)

open Classical in
/-- **Poisson weight identity.** Every fibre of the order-forgetting map has total
inverse-factorial weight one. -/
theorem fibre_sum_eq_one {n : ℕ} (hn : 1 ≤ n) (y : LabelledTree n × Fin n) :
    ∑ x ∈ Finset.univ.filter (fun x : RLPT n => fibreMap x = y), wt x.1.1 = 1 := by
  have hle : ∀ y : LabelledTree n × Fin n,
      ∑ x ∈ Finset.univ.filter (fun x : RLPT n => fibreMap x = y), wt x.1.1 ≤ 1 := by
    intro y
    rw [Finset.sum_subtype _ (p := fun x : RLPT n => graphOf x = y.1.1 ∧ rootLabel x = y.2)
      (fun x => by simp [fibreMap, Prod.ext_iff, Subtype.ext_iff])]
    exact fibre_sum_le_one y.1.1 y.2
  have hT : Nat.card (LabelledTree n) = n ^ (n - 2) := by
    rw [Nat.card_eq_fintype_card]
    convert card_labelledTree hn
  have hsum : ∑ y : LabelledTree n × Fin n,
      ∑ x ∈ Finset.univ.filter (fun x : RLPT n => fibreMap x = y), wt x.1.1 =
      ∑ _y : LabelledTree n × Fin n, (1 : ℝ) := by
    rw [Finset.sum_fiberwise, sum_wt_RLPT n hn, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.card_prod, hT, Nat.card_eq_fintype_card,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      simp
    · rw [show n - 1 = n - 2 + 1 by omega, pow_succ]
      push_cast
      ring
  exact (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).mp hsum y (Finset.mem_univ _)

end BGW.Combinatorics.PoissonCayleyAux
