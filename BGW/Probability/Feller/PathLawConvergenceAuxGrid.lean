/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxCore
import BGW.Skorokhod.Measurable
import Mathlib.Data.List.Induction

/-!
# Feller cylinder identities on finite time grids

A future payoff can be moved back to a deterministic time after all the observation times.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ZeroAtInfty

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E]

private theorem op_sub_sub (S : C0FellerSemigroup E) (g : C₀(E, ℝ)) {a s t : ℝ≥0}
    (has : a ≤ s) (hst : s ≤ t) :
    S.op (t - a) g = S.op (s - a) (S.op (t - s) g) := by
  rw [← S.op_add]
  apply congrArg (fun t => S.op t g)
  apply Subtype.ext
  change ((t - a : ℝ≥0) : ℝ) = (↑(t - s + (s - a)) : ℝ)
  simp only [NNReal.coe_add, NNReal.coe_sub hst, NNReal.coe_sub has,
    NNReal.coe_sub (has.trans hst)]
  ring

private theorem factors_move_last (S : C0FellerSemigroup E) (g : C₀(E, ℝ))
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ (l : List (ℝ≥0 × C₀(E, ℝ))), l ≠ [] → (∀ q ∈ l, q.1 ≤ s) →
      factors S (l ++ [(t, g)]) = factors S (l ++ [(s, S.op (t - s) g)])
  | [], h, _ => (h rfl).elim
  | [q], _, h => by
      change q.2 * S.op (t - q.1) g = q.2 * S.op (s - q.1) (S.op (t - s) g)
      rw [op_sub_sub S g (h q (by simp)) hst]
  | q :: r :: rest, _, h => by
      change q.2 * S.op (r.1 - q.1) (factors S ((r :: rest) ++ [(t, g)])) =
        q.2 * S.op (r.1 - q.1) (factors S ((r :: rest) ++ [(s, S.op (t - s) g)]))
      rw [factors_move_last S g hst (r :: rest) (by simp) fun p hp =>
        h p (List.mem_cons_of_mem _ hp)]

private theorem mean_move_last (S : C0FellerSemigroup E) (x : E) (g : C₀(E, ℝ))
    {s t : ℝ≥0} (hst : s ≤ t) (l : List (ℝ≥0 × C₀(E, ℝ)))
    (hl : ∀ q ∈ l, q.1 ≤ s) :
    mean S x (l ++ [(t, g)]) = mean S x (l ++ [(s, S.op (t - s) g)]) := by
  cases l with
  | nil =>
      change S.op t g x = S.op s (S.op (t - s) g) x
      simpa only [tsub_zero] using congrArg (fun f : C₀(E, ℝ) => f x)
        (op_sub_sub S g (show 0 ≤ s from zero_le) hst)
  | cons q rest =>
      change S.op q.1 (factors S ((q :: rest) ++ [(t, g)])) x =
        S.op q.1 (factors S ((q :: rest) ++ [(s, S.op (t - s) g)])) x
      rw [factors_move_last S g hst (q :: rest) (by simp) hl]

variable [MeasurableSpace E] [BorelSpace E] {T : ℝ}

private def gridProduct (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) (p : D T E) : ℝ :=
  (l.map fun q => q.2 (p q.1)).prod

omit [BorelSpace E] in
private theorem integral_gridProduct (S : C0FellerSemigroup E) (P : HasFellerPathLaw S (T := T))
    (x : E) (l : List (Icc (0 : ℝ) T × C₀(E, ℝ)))
    (hl : l.Pairwise (fun a b => a.1 ≤ b.1)) :
    (∫ p, gridProduct l p ∂(P.pathLaw x : Measure (D T E))) =
      mean S x (l.map fun q => (q.1.1.toNNReal, q.2)) := by
  have hzip : (l.map Prod.fst).zip (l.map Prod.snd) = l := by
    clear hl
    induction l with
    | nil => rfl
    | cons a l ih =>
        cases a
        simp only [List.map_cons, List.zip_cons_cons, ih]
  rw [mean_eq_fold]
  have hc := (fellerMarkovCompatible_iff_cylinders S P.pathLaw).mp P.markov x
    (l.map Prod.fst) (l.map Prod.snd) (by simp) (hl.map Prod.fst fun _ _ h => h)
  rw [hzip] at hc
  exact hc

omit [BorelSpace E] in
private theorem integral_gridProduct_payoff (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) (g : C₀(E, ℝ))
    {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (l : List (Icc (0 : ℝ) T × C₀(E, ℝ)))
    (hordered : l.Pairwise (fun a b => a.1 ≤ b.1)) (hl : ∀ q ∈ l, q.1 ≤ s) :
    (∫ p, gridProduct l p * g (p t) ∂(P.pathLaw x : Measure (D T E))) =
      ∫ p, gridProduct l p * S.op (t.1.toNNReal - s.1.toNNReal) g (p s)
        ∂(P.pathLaw x : Measure (D T E)) := by
  let f := S.op (t.1.toNNReal - s.1.toNNReal) g
  have hordered' (v : Icc (0 : ℝ) T) (q : C₀(E, ℝ)) (hsv : s ≤ v) :
      (l ++ [(v, q)]).Pairwise (fun a b => a.1 ≤ b.1) := by
    refine List.pairwise_append.mpr ⟨hordered, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact (hl a ha).trans hsv
  have ht := integral_gridProduct S P x (l ++ [(t, g)]) (hordered' t g hst)
  have hs := integral_gridProduct S P x (l ++ [(s, f)]) (hordered' s f le_rfl)
  simp only [gridProduct, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one] at ht hs
  unfold gridProduct
  change (∫ p, (l.map fun q => q.2 (p q.1)).prod * g (p t)
    ∂(P.pathLaw x : Measure (D T E))) = _
  rw [ht, hs]
  refine mean_move_last S x g (Real.toNNReal_mono hst) _ ?_
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  exact Real.toNNReal_mono (hl q hq)


private theorem integrable_eval_test (μ : Measure (D T E)) [IsFiniteMeasure μ]
    (t : Icc (0 : ℝ) T) (g : C₀(E, ℝ)) : Integrable (fun p => g (p t)) μ := by
  apply (BoundedContinuousFunction.integrable (μ.map (fun p : D T E => p t))
    g.toBCF).comp_measurable
  exact measurable_eval t

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gridProduct_nonneg_le_one
    (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) (p : D T E)
    (h : ∀ a ∈ l, ∀ y, a.2 y ∈ Icc (0 : ℝ) 1) :
    gridProduct l p ∈ Icc (0 : ℝ) 1 := by
  induction l with
  | nil => simp [gridProduct]
  | cons a l ih =>
      have ha := h a List.mem_cons_self (p a.1)
      have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      change 0 ≤ a.2 (p a.1) * gridProduct l p ∧ a.2 (p a.1) * gridProduct l p ≤ 1
      exact ⟨mul_nonneg ha.1 hl.1,
        (mul_le_mul_of_nonneg_right ha.2 hl.1).trans (by simpa only [one_mul] using hl.2)⟩

private theorem measurable_gridProduct (l : List (Icc (0 : ℝ) T × C₀(E, ℝ))) :
    Measurable (gridProduct l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
      exact (a.2.continuous.measurable.comp (measurable_eval a.1)).mul ih

private theorem integrable_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ := by
  simpa only [mul_one] using (integrable_const (μ := μ) (1 : ℝ)).bdd_mul
    hf.aestronglyMeasurable (ae_of_all μ hC)

private theorem integral_gridProduct_deficit (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) (g : C₀(E, ℝ))
    {s t : Icc (0 : ℝ) T} (hst : s ≤ t) (l : List (Icc (0 : ℝ) T × C₀(E, ℝ)))
    (hordered : l.Pairwise (fun a b => a.1 ≤ b.1)) (hl : ∀ q ∈ l, q.1 ≤ s)
    (hcut : ∀ a ∈ l, ∀ y, a.2 y ∈ Icc (0 : ℝ) 1) :
    (∫ p, gridProduct l p * (1 - g (p t)) ∂(P.pathLaw x : Measure (D T E))) =
      ∫ p, gridProduct l p * (1 - S.op (t.1.toNNReal - s.1.toNNReal) g (p s))
        ∂(P.pathLaw x : Measure (D T E)) := by
  let μ : Measure (D T E) := P.pathLaw x
  have hf := measurable_gridProduct l
  have hbound (p : D T E) : ‖gridProduct l p‖ ≤ 1 := by
    have h := gridProduct_nonneg_le_one l p hcut
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have hi : Integrable (gridProduct l) μ := integrable_of_bounded hf hbound
  have hip (v : Icc (0 : ℝ) T) (f : C₀(E, ℝ)) :
      Integrable (fun p => gridProduct l p * f (p v)) μ :=
    (integrable_eval_test μ v f).bdd_mul hf.aestronglyMeasurable (ae_of_all μ hbound)
  simp_rw [mul_sub, mul_one]
  rw [integral_sub hi (hip t g), integral_sub hi (hip s _)]
  rw [integral_gridProduct_payoff S P x g hst l hordered hl]


private theorem finite_grid_exit_le (S : C0FellerSemigroup E)
    (P : HasFellerPathLaw S (T := T)) (x : E) (g q : C₀(E, ℝ))
    (hg : ∀ y, g y ∈ Icc (0 : ℝ) 1) (hq : ∀ y, q y ∈ Icc (0 : ℝ) 1)
    (K : Set E) (hK : IsClosed K) (hq0 : ∀ y ∉ K, q y = 0)
    (t : Icc (0 : ℝ) T)
    (hhalf : ∀ s ≤ t, ∀ y, q y < 1 →
      S.op (t.1.toNNReal - s.1.toNNReal) g y ≤ 1 / 2)
    (l : List (Icc (0 : ℝ) T)) (horder : l.Pairwise (· ≤ ·)) (hlt : ∀ s ∈ l, s ≤ t) :
    (P.pathLaw x : Measure (D T E)).real {p | ∃ s ∈ l, p s ∉ K} ≤
      2 * (1 - ∫ p, g (p t) ∂(P.pathLaw x : Measure (D T E))) := by
  let μ : Measure (D T E) := P.pathLaw x
  let A (p : D T E) := 1 - g (p t)
  let pairs (r : List (Icc (0 : ℝ) T)) := r.map (fun s => (s, q))
  let W (r : List (Icc (0 : ℝ) T)) := gridProduct (pairs r)
  have hpairs (r : List (Icc (0 : ℝ) T)) (a) (ha : a ∈ pairs r) (y : E) :
      a.2 y ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
    exact hq y
  have hW (r) (p : D T E) : W r p ∈ Icc (0 : ℝ) 1 :=
    gridProduct_nonneg_le_one _ _ (hpairs r)
  have hmA : Measurable A := measurable_const.sub (g.continuous.measurable.comp (measurable_eval t))
  have hA (p : D T E) : A p ∈ Icc (0 : ℝ) 1 := by
    exact ⟨sub_nonneg.mpr (hg _).2, by dsimp [A]; linarith [(hg (p t)).1]⟩
  have hi01 (f : D T E → ℝ) (hm : Measurable f) (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
      Integrable f μ :=
    integrable_of_bounded hm fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf p).1]
      exact (hf p).2
  have hiW (r) : Integrable (W r) μ := hi01 _ (measurable_gridProduct _) (hW r)
  have hiAW (r) : Integrable (fun p => A p * W r p) μ :=
    hi01 _ (hmA.mul (measurable_gridProduct _)) fun p =>
      ⟨mul_nonneg (hA p).1 (hW r p).1,
        (mul_le_mul_of_nonneg_right (hA p).2 (hW r p).1).trans
          (by simpa only [one_mul] using (hW r p).2)⟩
  have hsnoc (r) (s : Icc (0 : ℝ) T) (p : D T E) : W (r ++ [s]) p = W r p * q (p s) := by
    simp [W, pairs, gridProduct, List.prod_append]
  have hbound (r : List (Icc (0 : ℝ) T)) (hr : r.Pairwise (· ≤ ·))
      (hrt : ∀ s ∈ r, s ≤ t) :
      (1 - ∫ p, W r p ∂μ) ≤ 2 * ((∫ p, A p ∂μ) - ∫ p, A p * W r p ∂μ) := by
    induction r using List.reverseRecOn with
    | nil => simp [W, pairs, gridProduct]
    | append_singleton r s ih =>
        have hr' := List.pairwise_append.mp hr
        have hrt' : ∀ v ∈ r, v ≤ t := fun v hv => hrt v (List.mem_append_left _ hv)
        have hst : s ≤ t := hrt s (by simp)
        have hprev := ih hr'.1 hrt'
        let Y := S.op (t.1.toNNReal - s.1.toNNReal) g
        have hpayoff (u : List (Icc (0 : ℝ) T)) (hu : u.Pairwise (· ≤ ·))
            (hus : ∀ v ∈ u, v ≤ s) :
            (∫ p, A p * W u p ∂μ) = ∫ p, W u p * (1 - Y (p s)) ∂μ := by
          simp_rw [mul_comm (A _)]
          exact integral_gridProduct_deficit S P x g hst (pairs u)
            (hu.map _ fun _ _ h => h)
            (fun a ha => by obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha; exact hus v hv)
            (hpairs u)
        have hrs : ∀ v ∈ r, v ≤ s := fun v hv => hr'.2.2 v hv s (by simp)
        have hnexts : ∀ v ∈ r ++ [s], v ≤ s := by
          intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · exact hrs v hv
          · exact le_of_eq (List.mem_singleton.mp hv)
        have hY (u) : Integrable (fun p => W u p * (1 - Y (p s))) μ := by
          refine ((integrable_const (1 : ℝ)).sub (integrable_eval_test μ s Y)).bdd_mul (c := 1)
            (measurable_gridProduct _).aestronglyMeasurable (ae_of_all μ fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (hW u p).1]
          exact (hW u p).2
        have hstep :
            (∫ p, W r p ∂μ) - ∫ p, W (r ++ [s]) p ∂μ ≤
              2 * ((∫ p, A p * W r p ∂μ) - ∫ p, A p * W (r ++ [s]) p ∂μ) := by
          rw [hpayoff r hr'.1 hrs, hpayoff _ hr hnexts, ← integral_sub (hiW r) (hiW _),
            ← integral_sub (hY r) (hY _), ← integral_const_mul]
          apply integral_mono ((hiW r).sub (hiW _)) (((hY r).sub (hY _)).const_mul 2)
          intro p
          change W r p - W (r ++ [s]) p ≤
            2 * (W r p * (1 - Y (p s)) - W (r ++ [s]) p * (1 - Y (p s)))
          rw [hsnoc]
          by_cases hqs : q (p s) < 1
          · have hle : (1 : ℝ) ≤ 2 * (1 - Y (p s)) := by linarith [hhalf s hst (p s) hqs]
            have hnonneg : 0 ≤ W r p * (1 - q (p s)) :=
              mul_nonneg (hW r p).1 (sub_nonneg.mpr (hq _).2)
            calc
              W r p - W r p * q (p s) = 1 * (W r p * (1 - q (p s))) := by ring
              _ ≤ (2 * (1 - Y (p s))) * (W r p * (1 - q (p s))) :=
                mul_le_mul_of_nonneg_right hle hnonneg
              _ = 2 * (W r p * (1 - Y (p s)) - W r p * q (p s) * (1 - Y (p s))) := by
                ring
          · have heq : q (p s) = 1 := le_antisymm (hq _).2 (le_of_not_gt hqs)
            simp [heq]
        linarith
  let B : Set (D T E) := {p | ∃ s ∈ l, p s ∉ K}
  have hB : MeasurableSet B := by
    rw [show B = ⋃ s ∈ l, (fun p : D T E => p s) ⁻¹' Kᶜ by ext p; simp [B]]
    exact MeasurableSet.biUnion l.finite_toSet.countable fun s _ =>
      (measurable_eval s) hK.measurableSet.compl
  have hexit : μ.real B ≤ 1 - ∫ p, W l p ∂μ := by
    have hone : (∫ _ : D T E, (1 : ℝ) ∂μ) = 1 := by simp
    rw [← integral_indicator_one hB, ← hone, ← integral_sub (integrable_const _) (hiW l)]
    apply integral_mono ((integrable_const (1 : ℝ)).indicator hB)
      ((integrable_const (1 : ℝ)).sub (hiW l))
    intro p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      obtain ⟨s, hs, hsK⟩ := hp
      have hzero : (0 : ℝ) ∈ (pairs l).map (fun a => a.2 (p a.1)) :=
        List.mem_map.mpr ⟨(s, q), List.mem_map.mpr ⟨s, hs, rfl⟩, hq0 _ hsK⟩
      change 1 ≤ 1 - gridProduct (pairs l) p
      rw [gridProduct, List.prod_eq_zero hzero, sub_zero]
    · rw [indicator_of_notMem hp]
      exact sub_nonneg.mpr (hW l p).2
  have hnonnegative : 0 ≤ ∫ p, A p * W l p ∂μ :=
    integral_nonneg fun p => mul_nonneg (hA p).1 (hW l p).1
  have hAeq : (∫ p, A p ∂μ) = 1 - ∫ p, g (p t) ∂μ := by
    exact (integral_sub (integrable_const _) (integrable_eval_test μ t g)).trans (by simp)
  linarith [hbound l horder hlt]

end BGW.Probability.Feller.PathLawConvergence
