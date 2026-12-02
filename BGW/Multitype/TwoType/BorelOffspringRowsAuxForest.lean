/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Normalization
import BGW.LocallyFinite.ForestWalkLaw
import BGW.LocallyFinite.GenerationLaw
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
Private finite-product and root-decomposition identities for moments of weighted plane trees.
-/

@[expose] public section

open BGW BGW.LocallyFinite MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.LongCycleFactorization

private theorem map_sum_poisson_aux (p : ℝ≥0) (r : ℕ) :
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

private theorem tsum_pi_prod_aux {α : Type*} (v : α → ℝ≥0∞) : ∀ n : ℕ,
    ∑' p : Fin n → α, ∏ i, v (p i) = (∑' k, v k) ^ n
  | 0 => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → α) fun p hp =>
        absurd (Subsingleton.elim p _) hp]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq (fun p => ∏ i, v (p i)),
        ENNReal.tsum_prod', pow_succ', ← tsum_pi_prod_aux v n, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun q => ?_
      simp [Fin.prod_univ_succ]

private theorem tsum_pi_sum_prod_aux {α : Type*} (v s : α → ℝ≥0∞)
    (hv : ∑' k, v k = 1) : ∀ n : ℕ,
    ∑' p : Fin n → α, (∑ i, s (p i)) * ∏ i, v (p i) =
      n * ∑' k : α, s k * v k
  | 0 => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → α) fun p hp =>
        absurd (Subsingleton.elim p _) hp]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq
          (fun p => (∑ i, s (p i)) * ∏ i, v (p i)), ENNReal.tsum_prod']
      have hstep : ∀ (k : α) (q : Fin n → α),
          (∑ i, s ((Fin.consEquiv fun _ : Fin (n + 1) => α) (k, q) i)) *
              ∏ i, v ((Fin.consEquiv fun _ : Fin (n + 1) => α) (k, q) i) =
            (s k * v k) * ∏ i, v (q i) + v k * ((∑ i, s (q i)) * ∏ i, v (q i)) := by
        intro k q
        simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod_aux v n, hv, tsum_pi_sum_prod_aux v s hv n, one_pow, one_mul,
        mul_one]
      push_cast
      ring

private theorem tsum_pi_sum_sq_prod_aux {α : Type*} (v s : α → ℝ≥0∞)
    (hv : ∑' k, v k = 1) : ∀ n : ℕ,
    ∑' p : Fin n → α, (∑ i, s (p i)) ^ 2 * ∏ i, v (p i) =
      n * (∑' k : α, s k ^ 2 * v k) +
        (n * (n - 1) : ℕ) * (∑' k : α, s k * v k) ^ 2
  | 0 => by
      rw [tsum_eq_single (Fin.elim0 : Fin 0 → α) fun p hp =>
        absurd (Subsingleton.elim p _) hp]
      simp
  | n + 1 => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => α).tsum_eq
          (fun p => (∑ i, s (p i)) ^ 2 * ∏ i, v (p i)), ENNReal.tsum_prod']
      have hstep : ∀ (k : α) (q : Fin n → α),
          (∑ i, s ((Fin.consEquiv fun _ : Fin (n + 1) => α) (k, q) i)) ^ 2 *
              ∏ i, v ((Fin.consEquiv fun _ : Fin (n + 1) => α) (k, q) i) =
            (s k ^ 2 * v k) * ∏ i, v (q i) +
              2 * ((s k * v k) * ((∑ i, s (q i)) * ∏ i, v (q i))) +
              v k * ((∑ i, s (q i)) ^ 2 * ∏ i, v (q i)) := by
        intro k q
        simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ]
        ring
      simp only [hstep, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        tsum_pi_prod_aux v n, hv, tsum_pi_sum_prod_aux v s hv n,
        tsum_pi_sum_sq_prod_aux v s hv n, one_pow, one_mul, mul_one]
      have hn : ((n + 1) * (n + 1 - 1) : ℕ) = n * (n - 1) + 2 * n := by
        cases n with
        | zero => simp
        | succ n => simp only [Nat.add_sub_cancel]; ring
      rw [hn]
      push_cast
      ring

private theorem weightedTree_first_recurrence (v : PlaneTree → ℝ≥0∞) (μ : Measure ℕ)
    (hvw : v = fun t => PlaneTree.weight (fun d => μ {d}) t) (hv : ∑' t, v t = 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
        PlaneTree.weight (fun d => μ {d}) t) =
      ∑' k : ℕ, μ {k} *
        (1 + k * ∑' t : PlaneTree, (t.size : ℝ≥0∞) * v t) := by
  rw [← PlaneTree.equivChildren.symm.tsum_eq]
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  calc
    _ = μ {k} * ∑' p : Fin k → PlaneTree,
        ((1 + (∑ i, ((p i).size : ℝ≥0∞))) * ∏ i, v (p i)) := by
      simp only [show ∀ p : Fin k → PlaneTree,
        PlaneTree.equivChildren.symm (List.equivSigmaTuple.symm ⟨k, p⟩) =
          PlaneTree.node (List.ofFn p) from fun _ => rfl,
        PlaneTree.size_node, PlaneTree.weight_node, List.length_ofFn, List.map_ofFn,
        List.sum_ofFn, List.prod_ofFn, Nat.cast_add, Nat.cast_one]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro p
      simp only [Function.comp_apply]
      push_cast
      rw [hvw]
      ring
    _ = _ := by
      simp only [add_mul, one_mul, ENNReal.tsum_add, tsum_pi_prod_aux v k,
        hv, one_pow, tsum_pi_sum_prod_aux v (fun t => t.size) hv k]

private theorem weightedTree_second_recurrence (v : PlaneTree → ℝ≥0∞) (μ : Measure ℕ)
    (hvw : v = fun t => PlaneTree.weight (fun d => μ {d}) t) (hv : ∑' t, v t = 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
        PlaneTree.weight (fun d => μ {d}) t) =
      ∑' k : ℕ, μ {k} *
        (1 + 2 * (k * ∑' t : PlaneTree, (t.size : ℝ≥0∞) * v t) +
          (k * (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 * v t) +
            (k * (k - 1) : ℕ) *
              (∑' t : PlaneTree, (t.size : ℝ≥0∞) * v t) ^ 2)) := by
  rw [← PlaneTree.equivChildren.symm.tsum_eq]
  rw [← List.equivSigmaTuple.symm.tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro k
  calc
    _ = μ {k} * ∑' p : Fin k → PlaneTree,
        ((1 + 2 * (∑ i, ((p i).size : ℝ≥0∞)) +
          (∑ i, ((p i).size : ℝ≥0∞)) ^ 2) * ∏ i, v (p i)) := by
      simp only [show ∀ p : Fin k → PlaneTree,
        PlaneTree.equivChildren.symm (List.equivSigmaTuple.symm ⟨k, p⟩) =
          PlaneTree.node (List.ofFn p) from fun _ => rfl,
        PlaneTree.size_node, PlaneTree.weight_node, List.length_ofFn, List.map_ofFn,
        List.sum_ofFn, List.prod_ofFn, Nat.cast_add, Nat.cast_one]
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro p
      simp only [Function.comp_apply]
      push_cast
      rw [hvw]
      ring
    _ = _ := by
      simp only [add_mul, one_mul, ENNReal.tsum_add, tsum_pi_prod_aux v k,
        hv, one_pow, ← ENNReal.tsum_mul_left, tsum_pi_sum_sq_prod_aux v (fun t => t.size) hv k]
      have hlin : (∑' p : Fin k → PlaneTree,
          (2 * (∑ i, ((p i).size : ℝ≥0∞))) * ∏ i, v (p i)) =
          2 * (k * ∑' t : PlaneTree, (t.size : ℝ≥0∞) * v t) := by
        calc
          _ = ∑' p : Fin k → PlaneTree,
              2 * (((∑ i, ((p i).size : ℝ≥0∞))) * ∏ i, v (p i)) := by
            apply tsum_congr
            intro p
            rw [mul_assoc]
          _ = 2 * ∑' p : Fin k → PlaneTree,
              ((∑ i, ((p i).size : ℝ≥0∞))) * ∏ i, v (p i) := ENNReal.tsum_mul_left
          _ = _ := by rw [tsum_pi_sum_prod_aux v (fun t => t.size) hv k]
      have hlin2 : (∑' t : PlaneTree, 2 * ((k : ℝ≥0∞) * ((t.size : ℝ≥0∞) * v t))) =
          2 * ((k : ℝ≥0∞) * ∑' t : PlaneTree, (t.size : ℝ≥0∞) * v t) := by
        calc
          _ = 2 * ∑' t : PlaneTree, (k : ℝ≥0∞) * ((t.size : ℝ≥0∞) * v t) :=
            ENNReal.tsum_mul_left
          _ = _ := by rw [ENNReal.tsum_mul_left]
      rw [hlin, hlin2]

private theorem poisson_tsum_one (p : ℝ≥0) :
    (∑' k : ℕ, poissonMeasure p {k}) = 1 := by
  have h : (∫⁻ _ : ℕ, 1 ∂poissonMeasure p) = 1 := by simp
  rw [lintegral_countable'] at h
  simpa using h

private theorem poisson_mean_aux (p : ℝ≥0) :
    (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure p) = p := by
  have hs : HasSum (fun k : ℕ => (k : ℝ) * (poissonMeasure p {k}).toReal) p := by
    have h : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) *
        (poissonMeasure p {k + 1}).toReal) p := by
      convert (hasSum_one_poissonMeasure p).mul_left (p : ℝ) using 1
      · funext k
        rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity),
          Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
      · ring
    simpa using (hasSum_nat_add_iff 1
      (f := fun k : ℕ => (k : ℝ) * (poissonMeasure p {k}).toReal)).mp h
  rw [lintegral_countable', ← ENNReal.ofReal_coe_nnreal, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poisson_tsum_mean (p : ℝ≥0) :
    (∑' k : ℕ, (k : ℝ≥0∞) * poissonMeasure p {k}) = p := by
  have h := poisson_mean_aux p
  rw [lintegral_countable'] at h
  simpa using h

private theorem poisson_tsum_factorial_two (p : ℝ≥0) :
    (∑' k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) * poissonMeasure p {k}) =
      (p : ℝ≥0∞) ^ 2 := by
  have hs : HasSum (fun k : ℕ => ((k * (k - 1) : ℕ) : ℝ) *
      (poissonMeasure p {k}).toReal) ((p : ℝ) ^ 2) := by
    have h : HasSum (fun k : ℕ => (((k + 2) * (k + 1) : ℕ) : ℝ) *
        (poissonMeasure p {k + 2}).toReal) ((p : ℝ) ^ 2) := by
      convert (hasSum_one_poissonMeasure p).mul_left ((p : ℝ) ^ 2) using 1
      · funext k
        rw [poissonMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
        simp only [Nat.factorial_succ, pow_succ]
        push_cast
        field_simp
        ring
      · ring
    convert (hasSum_nat_add_iff 2
      (f := fun k : ℕ => ((k * (k - 1) : ℕ) : ℝ) *
        (poissonMeasure p {k}).toReal)).mp h using 1
    · simp [Finset.sum_range_succ]
  have hp2 : ((p : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((p : ℝ) ^ 2) := by
    simp [ENNReal.ofReal_pow p.coe_nonneg]
  rw [hp2, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1
  funext k
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem poisson_not_one_aux (p : ℝ≥0) : poissonMeasure p {1} ≠ 1 := by
  have h0 : 0 < poissonMeasure p {0} := by
    rw [poissonMeasure_singleton]
    positivity
  intro h
  have hle : poissonMeasure p ({0} ∪ {1}) ≤ 1 := prob_le_one
  rw [measure_union (by simp) (measurableSet_singleton _), h] at hle
  rw [add_comm] at hle
  exact (not_le_of_gt (ENNReal.lt_add_right ENNReal.one_ne_top h0.ne')) hle

private theorem plane_size_eq_tsum_generation_aux (t : PlaneTree) :
    (t.size : ℝ≥0∞) = ∑' n : ℕ, (t.generationSize n : ℝ≥0∞) := by
  induction t with
  | node ts ih =>
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [PlaneTree.generationSize_zero,
      PlaneTree.generationSize_node_succ, PlaneTree.size_node, Nat.cast_add, Nat.cast_one]
    have hsize : (((ts.map PlaneTree.size).sum : ℕ) : ℝ≥0∞) =
        ∑ i : Fin ts.length, (ts[i].size : ℝ≥0∞) := by
      rw [← List.ofFn_getElem_eq_map ts PlaneTree.size, List.sum_ofFn, Nat.cast_sum]
      rfl
    simp_rw [← List.ofFn_getElem_eq_map ts (fun t : PlaneTree => t.generationSize _),
      List.sum_ofFn, Nat.cast_sum]
    have hsum :
        (∑ i : Fin ts.length, ∑' n : ℕ, (ts[i].generationSize n : ℝ≥0∞)) =
          ∑' n : ℕ, ∑ i : Fin ts.length, (ts[i].generationSize n : ℝ≥0∞) :=
        (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
    rw [hsize]
    change 1 + (∑ i : Fin ts.length, (ts[i].size : ℝ≥0∞)) =
      1 + ∑' n : ℕ, ∑ i : Fin ts.length, (ts[i].generationSize n : ℝ≥0∞)
    rw [← hsum]
    apply congrArg (fun x : ℝ≥0∞ => 1 + x)
    exact Finset.sum_congr rfl fun i _ => ih _ (List.getElem_mem i.2)

private theorem poisson_weight_total_size_aux (p : ℝ≥0) (hp : p < 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
      PlaneTree.weight (fun d => poissonMeasure p {d}) t) = (1 - (p : ℝ≥0∞))⁻¹ := by
  let μ := poissonMeasure p
  have hmean := poisson_mean_aux p
  have hae := ae_finiteVertices_bienaymeLaw μ (by rw [hmean]; exact_mod_cast hp.le)
    (poisson_not_one_aux p)
  have hf n : Measurable (fun T : Tree => (generationSize T n : ℝ≥0∞)) :=
    (measurable_of_countable _).comp (measurable_generationSize n)
  have hint : (∫⁻ T, ∑' n, (generationSize T n : ℝ≥0∞) ∂bienaymeLaw μ) =
      (1 - (p : ℝ≥0∞))⁻¹ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    simp_rw [lintegral_generationSize, μ, hmean]
    exact ENNReal.tsum_geometric _
  have hrestrict : (bienaymeLaw μ).restrict {T | FiniteVertices T} = bienaymeLaw μ :=
    Measure.restrict_eq_self_of_ae_mem hae
  rw [← hint, ← hrestrict, bienaymeLaw_restrict_finiteVertices, lintegral_sum_measure]
  apply tsum_congr
  intro t
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.tsum hf)]
  simp only [PlaneTree.generationSize_toLocallyFinite, ← plane_size_eq_tsum_generation_aux,
    smul_eq_mul, mul_comm, μ]

private theorem poisson_tree_second_recurrence_aux (p : ℝ≥0)
    (hprob : ∑' t : PlaneTree,
      PlaneTree.weight (fun d => poissonMeasure p {d}) t = 1) :
    (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
      PlaneTree.weight (fun d => poissonMeasure p {d}) t) =
      1 + 2 * (p : ℝ≥0∞) *
        (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
          PlaneTree.weight (fun d => poissonMeasure p {d}) t) +
        ((p : ℝ≥0∞) * (∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
          PlaneTree.weight (fun d => poissonMeasure p {d}) t) +
        (p : ℝ≥0∞) ^ 2 *
          (∑' t : PlaneTree, (t.size : ℝ≥0∞) *
            PlaneTree.weight (fun d => poissonMeasure p {d}) t) ^ 2) := by
  let M1 := ∑' t : PlaneTree, (t.size : ℝ≥0∞) *
    PlaneTree.weight (fun d => poissonMeasure p {d}) t
  let M2 := ∑' t : PlaneTree, (t.size : ℝ≥0∞) ^ 2 *
    PlaneTree.weight (fun d => poissonMeasure p {d}) t
  change M2 = 1 + 2 * (p : ℝ≥0∞) * M1 +
    ((p : ℝ≥0∞) * M2 + (p : ℝ≥0∞) ^ 2 * M1 ^ 2)
  calc
    M2 = ∑' k : ℕ, poissonMeasure p {k} *
      (1 + 2 * (k * M1) + (k * M2 + (k * (k - 1) : ℕ) * M1 ^ 2)) :=
      weightedTree_second_recurrence _ _ rfl hprob
    _ = _ := by
      have hexpand (k : ℕ) : poissonMeasure p {k} *
          (1 + 2 * (k * M1) + (k * M2 + (k * (k - 1) : ℕ) * M1 ^ 2)) =
          poissonMeasure p {k} + 2 * (((k : ℝ≥0∞) * poissonMeasure p {k}) * M1) +
            ((((k : ℝ≥0∞) * poissonMeasure p {k}) * M2) +
              ((((k * (k - 1) : ℕ) : ℝ≥0∞) * poissonMeasure p {k}) * M1 ^ 2)) := by
        push_cast
        ring
      simp only [hexpand, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
        poisson_tsum_mean, poisson_tsum_one, poisson_tsum_factorial_two]
      ring

end BGW.Multitype.TwoType.LongCycleFactorization
