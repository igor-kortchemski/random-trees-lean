/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.SemigroupConvergence

/-!
# Auxiliary semigroup cylinder estimates

Private recursive forms of ordered cylinders and their convergence under strong convergence of
Feller semigroups. Empty cylinders are normalized to one.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller.PathLawConvergence

variable {E : Type*} [MetricSpace E]

private def factors (S : C0FellerSemigroup E) : List (ℝ≥0 × C₀(E, ℝ)) → C₀(E, ℝ)
  | [] => 0
  | [(_, f)] => f
  | (t, f) :: (s, g) :: rest => f * S.op (s - t) (factors S ((s, g) :: rest))

private def mean (S : C0FellerSemigroup E) (x : E) :
    List (ℝ≥0 × C₀(E, ℝ)) → ℝ
  | [] => 1
  | (t, f) :: rest => S.op t (factors S ((t, f) :: rest)) x

private theorem tendsto_op_eval (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) (t : ℝ≥0) (f : C₀(E, ℝ)) :
    Tendsto (fun n => (S n).op t f (x n)) atTop (𝓝 (Slimit.op t f xlimit)) := by
  have hfun : Tendsto (fun n => (S n).op t f) atTop (𝓝 (Slimit.op t f)) :=
    (hS f t).tendsto_at ⟨zero_le, le_rfl⟩
  have hu := ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hfun
  exact hu.tendsto_comp (by fun_prop) hx

private theorem tendsto_op_of_tendsto (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    (t : ℝ≥0) (f : ℕ → C₀(E, ℝ)) (flimit : C₀(E, ℝ))
    (hf : Tendsto f atTop (𝓝 flimit)) :
    Tendsto (fun n => (S n).op t (f n)) atTop (𝓝 (Slimit.op t flimit)) := by
  have hfixed : Tendsto (fun n => (S n).op t flimit) atTop (𝓝 (Slimit.op t flimit)) :=
    (hS flimit t).tendsto_at ⟨zero_le, le_rfl⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hfixed (ε / 2) (half_pos hε)] with n hn hnf
  calc
    dist ((S n).op t (f n)) (Slimit.op t flimit) ≤
        dist ((S n).op t (f n)) ((S n).op t flimit) +
          dist ((S n).op t flimit) (Slimit.op t flimit) := dist_triangle _ _ _
    _ ≤ dist (f n) flimit + dist ((S n).op t flimit) (Slimit.op t flimit) := by
      gcongr
      calc
        dist ((S n).op t (f n)) ((S n).op t flimit) ≤
            ‖(S n).op t‖ * dist (f n) flimit :=
          ContinuousLinearMap.dist_le_opNorm _ _ _
        _ ≤ 1 * dist (f n) flimit :=
          mul_le_mul_of_nonneg_right ((S n).contractive t) dist_nonneg
        _ = dist (f n) flimit := one_mul _
    _ < ε := by rw [← add_halves ε]; exact add_lt_add hn hnf

private theorem tendsto_op_eval_of_tendsto (S : ℕ → C0FellerSemigroup E)
    (Slimit : C0FellerSemigroup E) (hS : StrongC0ConvergenceOnCompactTime S Slimit)
    {x : ℕ → E} {xlimit : E} (hx : Tendsto x atTop (𝓝 xlimit))
    (t : ℝ≥0) (f : ℕ → C₀(E, ℝ)) (flimit : C₀(E, ℝ))
    (hf : Tendsto f atTop (𝓝 flimit)) :
    Tendsto (fun n => (S n).op t (f n) (x n)) atTop (𝓝 (Slimit.op t flimit xlimit)) := by
  have hval := tendsto_op_of_tendsto S Slimit hS t f flimit hf
  exact (ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mp hval).tendsto_comp
    (by fun_prop) hx

private theorem tendsto_factors (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) :
    ∀ l : List (ℝ≥0 × C₀(E, ℝ)), l ≠ [] →
      Tendsto (fun n => factors (S n) l) atTop (𝓝 (factors Slimit l))
  | [(_, f)], _ => tendsto_const_nhds
  | (t, f) :: (s, g) :: rest, _ => by
      have htail := tendsto_factors S Slimit hS ((s, g) :: rest) (by simp)
      exact tendsto_const_nhds.mul
        (tendsto_op_of_tendsto S Slimit hS (s - t) _ _ htail)
  | [], h => (h rfl).elim

private theorem tendsto_mean (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) (l : List (ℝ≥0 × C₀(E, ℝ))) :
    Tendsto (fun n => mean (S n) (x n) l) atTop (𝓝 (mean Slimit xlimit l)) := by
  cases l with
  | nil => exact tendsto_const_nhds
  | cons q rest =>
      rcases q with ⟨t, f⟩
      exact tendsto_op_eval_of_tendsto S Slimit hS hx t _ _
        (tendsto_factors S Slimit hS ((t, f) :: rest) (by simp))

private theorem fold_eq_some (S : C0FellerSemigroup E) (q : ℝ≥0 × C₀(E, ℝ))
    (l : List (ℝ≥0 × C₀(E, ℝ))) :
    List.foldr (fun q acc => some (q.1,
      match acc with
      | none => q.2
      | some r => q.2 * S.op (r.1 - q.1) r.2)) none (q :: l) =
        some (q.1, factors S (q :: l)) := by
  induction l generalizing q with
  | nil => rfl
  | cons r l ih =>
      change (match List.foldr (fun q acc => some (q.1,
        match acc with
        | none => q.2
        | some r => q.2 * S.op (r.1 - q.1) r.2)) none (r :: l) with
        | none => some (q.1, q.2)
        | some v => some (q.1, q.2 * S.op (v.1 - q.1) v.2)) = _
      rw [ih r]
      rfl

private theorem mean_eq_fold (S : C0FellerSemigroup E) (x : E)
    (l : List (ℝ≥0 × C₀(E, ℝ))) :
    mean S x l = match List.foldr (fun q acc => some (q.1,
      match acc with
      | none => q.2
      | some r => q.2 * S.op (r.1 - q.1) r.2)) none l with
      | none => 1
      | some q => S.op q.1 q.2 x := by
  cases l with
  | nil => rfl
  | cons q rest => rw [fold_eq_some]; rfl

end BGW.Probability.Feller.PathLawConvergence
