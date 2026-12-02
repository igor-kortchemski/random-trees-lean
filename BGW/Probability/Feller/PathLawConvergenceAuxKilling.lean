/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.Feller.SemigroupConvergence
import BGW.Skorokhod.Postcomp
import all BGW.Probability.Feller.Uniformization
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Tactic.NormNum

/-!
# Private path models for the killing test

 Poisson-clocked `ℕ`-valued jump processes and the nonconservative scalar limit.
All declarations are private to this proof-only module.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller

open BGW.Skorokhod UniformizationAux

private noncomputable def scalarSemigroup {E : Type*} [TopologicalSpace E]
    (lam : ℝ) (hL : 0 ≤ lam) : C0FellerSemigroup E where
  op t := Real.exp (-lam * (t : ℝ)) • ContinuousLinearMap.id ℝ C₀(E, ℝ)
  op_zero := by ext f; simp
  op_add s t f := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, NNReal.coe_add]
    rw [show -lam * ((s : ℝ) + (t : ℝ)) = -lam * (t : ℝ) + -lam * (s : ℝ) by ring,
      Real.exp_add]
    module
  contractive t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    have ht : 0 ≤ (t : ℝ) := t.coe_nonneg
    have he : Real.exp (-lam * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-lam * (t : ℝ)), norm_nonneg f]
  stronglyContinuous f := by
    exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      continuous_const

private noncomputable def killingLimit : C0FellerSemigroup ℕ :=
  scalarSemigroup 1 zero_le_one

private noncomputable def natShiftMap (n : ℕ) : CocompactMap ℕ ℕ where
  toFun x := x + n
  continuous_toFun := continuous_of_discreteTopology
  cocompact_tendsto' := by
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using
      (tendsto_atTop_mono (fun x : ℕ => Nat.le_add_right x n) tendsto_id)

private noncomputable def natShiftOp (n : ℕ) : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) :=
  (ZeroAtInftyContinuousMap.compLinearMap (R := ℝ) (natShiftMap n)).mkContinuous 1
    (fun f => by
      change ‖f.toBCF.compContinuous (natShiftMap n).toContinuousMap‖ ≤ 1 * ‖f.toBCF‖
      simpa using BoundedContinuousFunction.norm_compContinuous_le
        f.toBCF (natShiftMap n).toContinuousMap)

private theorem natShiftOp_norm_le (n : ℕ) : ‖natShiftOp n‖ ≤ 1 := by
  unfold natShiftOp
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def jumpSemigroup (n : ℕ) : C0FellerSemigroup ℕ :=
  UniformizationAux.expSemigroup (natShiftOp n) (natShiftOp_norm_le n) 1

private theorem natShiftOp_pow_apply (m k : ℕ) (f : C₀(ℕ, ℝ)) (x : ℕ) :
    (natShiftOp m ^ k) f x = f (x + k * m) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      change (natShiftOp m ^ k) (natShiftOp m f) x = f (x + (k + 1) * m)
      rw [ih]
      change f (x + k * m + m) = f (x + (k + 1) * m)
      simp [Nat.succ_mul, Nat.add_assoc]

private theorem natShiftOp_tendsto (f : C₀(ℕ, ℝ)) :
    Tendsto (fun n => ‖natShiftOp n f‖) atTop (𝓝 0) := by
  have hz : Tendsto (fun x : ℕ => ‖f x‖) atTop (𝓝 0) := by
    change Tendsto (fun x : ℕ => ‖f.toFun x‖) atTop (𝓝 0)
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop, norm_zero] using
      f.zero_at_infty'.norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hz (ε / 2) hε')
  filter_upwards [eventually_ge_atTop M] with n hn
  rw [dist_zero_right, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  rw [norm_norm]
  apply ((BoundedContinuousFunction.norm_le hε'.le).2 fun x => ?_).trans_lt (half_lt_self hε)
  change ‖f (x + n)‖ ≤ ε / 2
  have hx := hM (x + n) (hn.trans (Nat.le_add_left n x))
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_abs] using hx.le

private theorem c0Semigroup_eq_of_op {E : Type*} [TopologicalSpace E]
    {S T : C0FellerSemigroup E} (h : S.op = T.op) : S = T := by
  cases S
  cases T
  simp_all

private theorem killingLimit_eq_exp :
    killingLimit = UniformizationAux.expSemigroup
      (0 : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun f => by simp)) 1 := by
  apply c0Semigroup_eq_of_op
  funext t
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change Real.exp (-1 * (t : ℝ)) * f x =
    (UniformizationAux.jumpExp (0 : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) 1 (t : ℝ) f) x
  rw [UniformizationAux.jumpExp_factor]
  simp only [NNReal.coe_one]
  rw [one_mul]
  have hz : (t : ℝ) • (0 : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) = 0 := by
    ext f x
    simp
  rw [hz, NormedSpace.exp_zero]
  simp only [smul_apply, one_apply_eq_self]
  rfl

private theorem killingLimit_core :
    IsGeneratorCoreOn killingLimit (fun f => -f) ⊤ := by
  have hbase := UniformizationAux.expSemigroup_generator
    (0 : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun f => by simp)) 1
  rw [killingLimit_eq_exp]
  constructor
  · intro f _
    simpa [UniformizationAux.jumpGenerator] using hbase.semigroup_derivative f
      (by simp)
  · intro f g hfg
    let Z : C0FellerSemigroup ℕ := UniformizationAux.expSemigroup
      (0 : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun f => by simp)) 1
    have hf : Tendsto (fun h : ℝ => h⁻¹ • (Z.op h.toNNReal f - f))
        (𝓝[>] 0) (𝓝 (-f)) := by
      simpa [UniformizationAux.jumpGenerator] using hbase.semigroup_derivative f (by simp)
    have heq : g = -f := tendsto_nhds_unique hfg hf
    refine ⟨fun _ => f, fun _ => Submodule.mem_top, tendsto_const_nhds, ?_⟩
    change Tendsto (fun _ : ℕ => -f) atTop (𝓝 g)
    rw [← heq]
    exact tendsto_const_nhds

private theorem jump_semigroup_convergence :
    StrongC0ConvergenceOnCompactTime jumpSemigroup killingLimit := by
  apply strongC0ConvergenceOnCompactTime_of_generator_convergence jumpSemigroup killingLimit
    (fun n => UniformizationAux.jumpGenerator (natShiftOp n) 1) (fun f => -f) ⊤
    (fun n => UniformizationAux.expSemigroup_generator (natShiftOp n)
      (natShiftOp_norm_le n) 1) killingLimit_core
  intro f _
  have heq (n : ℕ) : UniformizationAux.jumpGenerator (natShiftOp n) 1 f - (-f) =
      natShiftOp n f := by
    simp only [UniformizationAux.jumpGenerator, NNReal.coe_one, one_smul]
    change (natShiftOp n f - f) - (-f) = natShiftOp n f
    abel
  simp_rw [heq]
  exact natShiftOp_tendsto f

private theorem natPow_contraction (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    (hL : ‖L‖ ≤ 1) (m : ℕ) : ‖L ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
      change ‖ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
  | succ m ih =>
      rw [pow_succ]
      calc
        ‖L ^ m * L‖ ≤ ‖L ^ m‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 := by nlinarith [norm_nonneg L]

private noncomputable def natNestedCylinder {ι : Type*}
    (op : ι → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) :
    (n : ℕ) → (Fin (n + 1) → ι) → (Fin (n + 1) → C₀(ℕ, ℝ)) → C₀(ℕ, ℝ)
  | 0, d, f => op (d 0) (f 0)
  | n + 1, d, f => op (d 0) (f 0 * natNestedCylinder op n (Fin.tail d) (Fin.tail f))

private theorem natEval_le (f : C₀(ℕ, ℝ)) (x : ℕ) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm x

private theorem norm_natNestedCylinder {ι : Type*}
    (op : ι → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)) (hop : ∀ i, ‖op i‖ ≤ 1)
    (n : ℕ) (d : Fin (n + 1) → ι) (f : Fin (n + 1) → C₀(ℕ, ℝ)) :
    ‖natNestedCylinder op n d f‖ ≤ ∏ i, ‖f i‖ := by
  induction n with
  | zero => simpa [natNestedCylinder] using (op (d 0)).le_of_opNorm_le (hop (d 0)) (f 0)
  | succ n ih =>
      rw [natNestedCylinder, Fin.prod_univ_succ]
      calc
        _ ≤ ‖f 0 * natNestedCylinder op n (Fin.tail d) (Fin.tail f)‖ := by
          simpa only [one_mul] using (op (d 0)).le_of_opNorm_le (hop (d 0)) _
        _ ≤ ‖f 0‖ * ‖natNestedCylinder op n (Fin.tail d) (Fin.tail f)‖ := norm_mul_le _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih (Fin.tail d) (Fin.tail f)) (norm_nonneg _)

private theorem deterministic_nat_chain_cylinder (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    {m : ℕ} (hpow : ∀ k (f : C₀(ℕ, ℝ)) x, (L ^ k) f x = f (x + k * m))
    (x : ℕ) (n : ℕ) (d : Fin (n + 1) → ℕ) (g : Fin (n + 1) → C₀(ℕ, ℝ)) :
    (∏ i, g i (x + Fin.partialSum d i.succ * m)) =
      natNestedCylinder (fun j : ℕ => L ^ j) n d g x := by
  induction n generalizing x with
  | zero =>
      simpa [natNestedCylinder, Fin.partialSum_succ'] using (hpow (d 0) (g 0) x).symm
  | succ n ih =>
      rw [natNestedCylinder, hpow, ZeroAtInftyContinuousMap.mul_apply, Fin.prod_univ_succ]
      simp only [Fin.partialSum_succ', Fin.partialSum_zero, add_zero]
      congr 1
      have hi := ih (x + d 0 * m) (Fin.tail d) (Fin.tail g)
      rw [← hi]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      simp only [Fin.partialSum_succ', Fin.tail_def]
      ring

private theorem integral_poisson_natPow (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    (hL : ‖L‖ ≤ 1) (rate t : ℝ≥0) (f : C₀(ℕ, ℝ)) :
    (∫ j, (L ^ j) f ∂poissonMeasure (rate * t)) = jumpExp L rate t f := by
  have hint : Integrable (fun j : ℕ => (L ^ j) f) (poissonMeasure (rate * t)) :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun j => by
        simpa only [one_mul] using (L ^ j).le_of_opNorm_le (natPow_contraction L hL j) f)
  apply (hasSum_integral_poissonMeasure hint).unique
  simpa only [NNReal.coe_mul, neg_mul] using hasSum_jumpExp_apply L rate t f

private theorem integral_natNestedCylinder (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    (hL : ‖L‖ ≤ 1) (rate : ℝ≥0) (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (f : Fin (n + 1) → C₀(ℕ, ℝ)) :
    (∫ d, natNestedCylinder (fun j : ℕ => L ^ j) n d f
      ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
      natNestedCylinder (fun s : ℝ≥0 => jumpExp L rate s) n t f := by
  induction n with
  | zero =>
      let _ : Unique (Fin 1) := ⟨⟨0⟩, fun i => Fin.ext (by omega)⟩
      have h := (measurePreserving_piUnique (fun i => poissonMeasure (rate * t i))).integral_comp'
        (fun j : ℕ => (L ^ j) (f 0))
      change (∫ d : Fin 1 → ℕ, (L ^ d 0) (f 0)
        ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
        ∫ j, (L ^ j) (f 0) ∂poissonMeasure (rate * t 0) at h
      exact h.trans (integral_poisson_natPow L hL rate (t 0) (f 0))
  | succ n ih =>
      let μ := poissonMeasure (rate * t 0)
      let ν := Measure.pi (fun i => poissonMeasure (rate * Fin.tail t i))
      let H := fun d => natNestedCylinder (fun j : ℕ => L ^ j) n d (Fin.tail f)
      let M (j : ℕ) := (L ^ j).comp (ContinuousLinearMap.mul ℝ _ (f 0))
      have he := (measurePreserving_piFinSuccAbove
        (fun i => poissonMeasure (rate * t i)) 0).symm
      have hsplit : (∫ d, natNestedCylinder (fun j : ℕ => L ^ j) (n + 1) d f
          ∂Measure.pi (fun i => poissonMeasure (rate * t i))) =
          ∫ p : ℕ × (Fin (n + 1) → ℕ), M p.1 (H p.2) ∂μ.prod ν := by
        rw [← he.integral_comp']
        congr 1
      have hnorm := norm_natNestedCylinder (fun j : ℕ => L ^ j) (natPow_contraction L hL)
      have hH : Integrable H ν := Integrable.of_bound
        StronglyMeasurable.of_discrete.aestronglyMeasurable (∏ i, ‖Fin.tail f i‖)
        (ae_of_all _ fun d => hnorm n d (Fin.tail f))
      have hprod : Integrable (fun p : ℕ × (Fin (n + 1) → ℕ) => M p.1 (H p.2))
          (μ.prod ν) := by
        apply Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
          (∏ i, ‖f i‖)
        exact ae_of_all _ fun p => hnorm (n + 1) (Fin.cons p.1 p.2) f
      rw [hsplit, integral_prod _ hprod]
      have hIH : (∫ p, H p ∂ν) =
          natNestedCylinder (fun s : ℝ≥0 => jumpExp L rate s) n (Fin.tail t) (Fin.tail f) :=
        ih (Fin.tail t) (Fin.tail f)
      simp_rw [show ∀ j, (∫ p, M j (H p) ∂ν) = M j (∫ p, H p ∂ν) from
        fun j => (M j).integral_comp_comm hH, hIH]
      exact integral_poisson_natPow L hL rate (t 0) _

private theorem integral_counted_nat_chain (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    (hL : ‖L‖ ≤ 1) {m : ℕ} (hpow : ∀ k (f : C₀(ℕ, ℝ)) x, (L ^ k) f x = f (x + k * m))
    (rate : ℝ≥0) (x : ℕ) (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t)
    (f : Fin (n + 1) → C₀(ℕ, ℝ)) :
    (∫ clock, ∏ i, f i (x + clockCount clock ((rate : ℝ) * (t i : ℝ)) * m) ∂clockLaw) =
      natNestedCylinder (fun s : ℝ≥0 => jumpExp L rate s) n (orderedCylinderGap 0 t) f x := by
  let t' : Fin (n + 1) → ℝ≥0 := fun i => rate * t i
  let Q : (ℕ → ℝ) → Fin (n + 1) → ℕ := fun clock i => clockCount clock (t' i)
  have hQ : Measurable Q := Measurable.of_eval fun i => measurable_clockCount (t' i)
  have hmono : Monotone t' := fun _ _ hij => mul_le_mul_of_nonneg_left (ht hij) zero_le
  let G : (Fin (n + 1) → ℕ) → ℝ := fun q => ∏ i, f i (x + q i * m)
  change (∫ clock, G (Q clock) ∂clockLaw) = _
  rw [← integral_map hQ.aemeasurable (f := G)
    StronglyMeasurable.of_discrete.aestronglyMeasurable]
  rw [show clockLaw.map Q = _ from map_clockCount_cylinder t' hmono,
    poissonCylinderLaw]
  rw [integral_map (measurable_of_countable _).aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable]
  simp_rw [show (fun i => poissonMeasure
      (poissonCylinderTimeGap (fun j => (t' j : ℝ)) i).toNNReal) =
      (fun i => poissonMeasure (rate * orderedCylinderGap 0 t i)) from
    funext fun i => congrArg poissonMeasure (poisson_scaled_timeGap rate t ht i)]
  let ν := Measure.pi (fun i => poissonMeasure (rate * orderedCylinderGap 0 t i))
  change (∫ d, ∏ i, f i (x + Fin.partialSum d i.succ * m) ∂ν) = _
  simp_rw [deterministic_nat_chain_cylinder L hpow]
  let ev : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 fun f => by
        change ‖f x‖ ≤ 1 * ‖f‖
        simpa only [one_mul] using natEval_le f x
  let g := fun d =>
    natNestedCylinder (fun j : ℕ => L ^ j) n d f
  have hg : Integrable g ν :=
    Integrable.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable _
    (ae_of_all _ fun d =>
      norm_natNestedCylinder (fun j : ℕ => L ^ j) (natPow_contraction L hL) n d f)
  change (∫ d, ev (g d) ∂ν) = _
  rw [ev.integral_comp_comm hg]
  exact congrArg ev (integral_natNestedCylinder L hL rate n (orderedCylinderGap 0 t) f)

private abbrev natCylinderFold (S : C0FellerSemigroup ℕ)
    (qs : List (ℝ≥0 × C₀(ℕ, ℝ))) : Option (ℝ≥0 × C₀(ℕ, ℝ)) :=
  qs.foldr (fun q acc => some (q.1, match acc with
    | none => q.2
    | some r => q.2 * S.op (r.1 - q.1) r.2)) none

private theorem natCylinderFold_eq_nested (S : C0FellerSemigroup ℕ) (n : ℕ)
    (t : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → C₀(ℕ, ℝ)) :
    ∃ g, natCylinderFold S (List.ofFn fun i => (t i, f i)) = some (t 0, g) ∧
      ∀ s, S.op (t 0 - s) g = natNestedCylinder S.op n (orderedCylinderGap s t) f := by
  induction n with
  | zero =>
      refine ⟨f 0, by simp [List.ofFn_succ, natCylinderFold], fun s => ?_⟩
      rw [natNestedCylinder, orderedCylinderGap_zero]
  | succ n ih =>
      obtain ⟨g, hg, hopp⟩ := ih (Fin.tail t) (Fin.tail f)
      refine ⟨f 0 * S.op (Fin.tail t 0 - t 0) g, ?_, fun s => ?_⟩
      · rw [List.ofFn_succ]
        change some (t 0, match natCylinderFold S
          (List.ofFn fun i => (Fin.tail t i, Fin.tail f i)) with
          | none => f 0
          | some r => f 0 * S.op (r.1 - t 0) r.2) = _
        rw [hg]
      · rw [natNestedCylinder, orderedCylinderGap_zero, tail_orderedCylinderGap, ← hopp]

private theorem markov_natJump_cylinders (L : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ))
    (hL : ‖L‖ ≤ 1) {m : ℕ} (hpow : ∀ k (f : C₀(ℕ, ℝ)) x, (L ^ k) f x = f (x + k * m))
    (rate T : ℝ≥0) (path : ℕ → (ℕ → ℝ) → D (T : ℝ) ℕ)
    (hpath : ∀ x, Measurable (path x)) (μ : ℕ → ProbabilityMeasure (D (T : ℝ) ℕ))
    (hμ : ∀ x, (μ x : Measure (D (T : ℝ) ℕ)) = clockLaw.map (path x))
    (heval : ∀ x, ∀ᵐ clock ∂clockLaw, ∀ t,
      path x clock t = x + clockCount clock ((rate : ℝ) * (t : ℝ)) * m) :
    FellerMarkovCompatible (expSemigroup L hL rate) μ := by
  let S := expSemigroup L hL rate
  apply (fellerMarkovCompatible_iff_cylinders S μ).2
  intro x times functions hlength hordered
  let q := times.zip functions
  have hq : q.Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [← List.map_fst_zip hlength.le] at hordered
    exact List.pairwise_map.1 hordered
  obtain ⟨k, v, hv⟩ : ∃ k, ∃ v : Fin k → Set.Icc (0 : ℝ) (T : ℝ) × C₀(ℕ, ℝ),
    List.ofFn v = q := ⟨q.length, q.get, List.ofFn_get q⟩
  rw [← hv] at hq
  rw [← show List.ofFn v = times.zip functions from hv]
  cases k with
  | zero => simp
  | succ n =>
      let t : Fin (n + 1) → ℝ≥0 := fun i => (v i).1.1.toNNReal
      let f : Fin (n + 1) → C₀(ℕ, ℝ) := fun i => (v i).2
      have hco (i : Fin (n + 1)) : (t i : ℝ) = (v i).1.1 := Real.coe_toNNReal _ (v i).1.2.1
      have hmono : Monotone t := by
        intro i j hij
        apply Real.toNNReal_mono
        obtain rfl | hij := Fin.eq_or_lt_of_le hij
        · exact le_rfl
        · exact List.pairwise_ofFn.1 hq hij
      obtain ⟨g, hg, hnest⟩ := natCylinderFold_eq_nested S n t f
      simp only [List.map_ofFn, List.prod_ofFn, Function.comp_def]
      dsimp only [natCylinderFold] at hg
      rw [show (fun i => ((v i).1.1.toNNReal, (v i).2)) = fun i => (t i, f i) by rfl]
      conv_rhs =>
        pattern List.foldr _ _ _
        equals some (t 0, g) =>
          convert hg using 2
          funext a acc
          cases acc <;> rfl
      have htest : Measurable (fun p : D (T : ℝ) ℕ => ∏ i, f i (p (v i).1)) :=
        Finset.measurable_prod _ fun i _ =>
          (map_continuous (f i)).measurable.comp (measurable_eval (v i).1)
      rw [hμ x, integral_map (hpath x).aemeasurable htest.aestronglyMeasurable]
      calc
        _ = ∫ clock, ∏ i, f i (x + clockCount clock ((rate : ℝ) * (t i : ℝ)) * m)
            ∂clockLaw := by
          apply integral_congr_ae
          filter_upwards [heval x] with clock hclock
          exact Finset.prod_congr rfl fun i _ => by rw [hco, hclock]
        _ = natNestedCylinder S.op n (orderedCylinderGap 0 t) f x :=
          integral_counted_nat_chain L hL hpow rate x n t hmono f
        _ = _ := by rw [← hnest 0, tsub_zero]

private noncomputable def killingTest (m : ℕ) : C₀(ℕ, ℝ) where
  toFun x := if x ≤ m then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply HasCompactSupport.is_zero_at_infty
    apply HasCompactSupport.intro (Set.finite_Iic m).isCompact
    intro x hx
    simp only [Set.mem_Iic, not_le] at hx
    simp [not_le_of_gt hx]

private theorem killingTest_apply (m x : ℕ) : killingTest m x = if x ≤ m then 1 else 0 := rfl

private theorem killingLimit_no_pathLaw : ¬ Nonempty (HasFellerPathLaw killingLimit (T := 1)) := by
  rintro ⟨P⟩
  let t : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hmean (m : ℕ) :
      (∫ p, killingTest m (p t) ∂(P.pathLaw 0 : Measure (D 1 ℕ))) = Real.exp (-1) := by
    have h := (fellerMarkovCompatible_iff_cylinders killingLimit P.pathLaw).mp P.markov
      0 [t] [killingTest m] rfl (by simp)
    simpa [killingLimit, scalarSemigroup, t, killingTest_apply] using h
  let F : ℕ → D 1 ℕ → ℝ := fun m p => killingTest m (p t)
  have hmeas (m : ℕ) : AEStronglyMeasurable (F m) (P.pathLaw 0 : Measure (D 1 ℕ)) :=
    ((killingTest m).continuous.measurable.comp (measurable_eval t)).aestronglyMeasurable
  have hint (m : ℕ) : Integrable (F m) (P.pathLaw 0 : Measure (D 1 ℕ)) := by
    apply (integrable_const (1 : ℝ)).mono' (hmeas m)
    filter_upwards [] with p
    by_cases h : p t ≤ m <;> simp [F, killingTest_apply, h]
  have htend : Tendsto (fun m => ∫ p, F m p ∂(P.pathLaw 0 : Measure (D 1 ℕ))) atTop
      (𝓝 (∫ _ : D 1 ℕ, (1 : ℝ) ∂(P.pathLaw 0 : Measure (D 1 ℕ)))) := by
    apply integral_tendsto_of_tendsto_of_monotone hint (integrable_const 1)
    · filter_upwards [] with p m n hmn
      by_cases hn : p t ≤ n
      · by_cases hm : p t ≤ m
        · simp [F, killingTest_apply, hm, hn]
        · simp [F, killingTest_apply, hm, hn]
      · have hm : ¬ p t ≤ m := fun hm => hn (hm.trans hmn)
        simp [F, killingTest_apply, hm, hn]
    · filter_upwards [] with p
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (p t)] with m hm
      simp [F, killingTest_apply, hm]
  have hone : Real.exp (-1) = 1 := by
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Eventually.of_forall fun m => (hmean m).symm))
      (by simpa using htend)
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact (ne_of_lt hlt) hone


private theorem tendsto_nat_of_tendsto_real {ι : Type*} {l : Filter ι} {u : ι → ℕ} {m : ℕ}
    (h : Tendsto (fun i => (u i : ℝ)) l (𝓝 (m : ℝ))) : Tendsto u l (𝓝 m) := by
  rw [nhds_discrete, tendsto_pure]
  filter_upwards [h (Ioo_mem_nhds (show (m : ℝ) - 1 < m by linarith)
    (show (m : ℝ) < m + 1 by linarith))] with i hi
  have hi₁ : m < u i + 1 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_one]
    linarith [hi.1]
  have hi₂ : u i < m + 1 := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_one]
    exact hi.2
  omega

private theorem isCadlag_nat_of_real {T : ℝ} {q : Set.Icc (0 : ℝ) T → ℕ}
    (h : IsCadlag fun t => (q t : ℝ)) : IsCadlag q := by
  constructor
  · intro t
    exact tendsto_nat_of_tendsto_real (h.isRightContinuous t)
  · intro t
    obtain ⟨y, hy⟩ := h.2 t
    by_cases hbot : 𝓝[<] t = ⊥
    · refine ⟨q t, ?_⟩
      rw [hbot]
      exact bot_le
    · let _ : (𝓝[<] t).NeBot := ⟨hbot⟩
      have hmem : y ∈ Set.range ((↑) : ℕ → ℝ) :=
        Nat.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hy
          (Eventually.of_forall fun s => ⟨q s, rfl⟩)
      obtain ⟨m, rfl⟩ := hmem
      exact ⟨m, tendsto_nat_of_tendsto_real hy⟩

private noncomputable def jumpRawValue (n : ℕ) (clock : ℕ → ℝ) (t : ℝ) : ℕ :=
  Nat.floor (uniformizedRawValue (fun k => ((k * n : ℕ) : ℝ)) clock 1 t)

private theorem cast_jumpRawValue (n : ℕ) (clock : ℕ → ℝ) (t : ℝ) :
    (jumpRawValue n clock t : ℝ) =
      uniformizedRawValue (fun k => ((k * n : ℕ) : ℝ)) clock 1 t := by
  simp only [jumpRawValue, uniformizedRawValue_eq_chain_count, NNReal.coe_one, one_mul]
  have H := congrArg (fun m : ℕ => (m : ℝ))
    (Nat.floor_natCast (R := ℝ) (clockCount clock t * n))
  simpa only [Nat.cast_mul] using H

private noncomputable def jumpProcessPath (n : ℕ) (clock : ℕ → ℝ) : D 1 ℕ := by
  classical
  exact if hclock : uniformizedGoodClock clock then
    ⟨fun t => jumpRawValue n clock t.1, isCadlag_nat_of_real (by
      have hfun : (fun t : Set.Icc (0 : ℝ) 1 => (jumpRawValue n clock t.1 : ℝ)) =
          fun t => uniformizedRawValue (fun k => ((k * n : ℕ) : ℝ)) clock 1 t.1 :=
        funext fun t => cast_jumpRawValue n clock t.1
      rw [hfun]
      exact isCadlag_uniformizedRawValue 1 (fun k => ((k * n : ℕ) : ℝ)) clock 1 hclock)⟩
  else ⟨fun _ => 0, IsCadlag.const⟩


open scoped Classical in
private theorem jumpProcessPath_apply (n : ℕ) (clock : ℕ → ℝ)
    (t : Set.Icc (0 : ℝ) 1) :
    jumpProcessPath n clock t = if uniformizedGoodClock clock then
      jumpRawValue n clock t.1 else 0 := by
  classical
  unfold jumpProcessPath
  split_ifs <;> rfl

private theorem jumpProcessPath_apply_good (n : ℕ) {clock : ℕ → ℝ}
    (hclock : uniformizedGoodClock clock) (t : Set.Icc (0 : ℝ) 1) :
    jumpProcessPath n clock t = jumpRawValue n clock t.1 := by
  rw [jumpProcessPath, dite_eq_left hclock]
  rfl

private theorem measurable_jumpProcessPath_eval (n : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    Measurable (fun clock => jumpProcessPath n clock t) := by
  classical
  have hr : Measurable (fun clock : ℕ → ℝ =>
      uniformizedRawValue (fun k => ((k * n : ℕ) : ℝ)) clock 1 t.1) :=
    (measurable_uniformizedRawValue_eval 1 t.1).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun clock : ℕ → ℝ => ((fun k => ((k * n : ℕ) : ℝ)), clock)))
  simp_rw [jumpProcessPath_apply]
  exact Measurable.ite measurableSet_goodClock
    (Nat.measurable_floor.comp hr)
    measurable_const

private theorem measurable_jumpProcessPath (n : ℕ) : Measurable (jumpProcessPath n) := by
  apply Measurable.of_comap_le
  have hspace : (inferInstance : MeasurableSpace (D 1 ℕ)) =
      ⨆ t ∈ (Set.univ : Set (Set.Icc (0 : ℝ) 1)),
        MeasurableSpace.comap (fun f : D 1 ℕ => f t) inferInstance :=
    measurableSpace_eq_iSup_comap_eval dense_univ zero_le_one (Set.mem_univ _)
  calc
    MeasurableSpace.comap (jumpProcessPath n) (inferInstance : MeasurableSpace (D 1 ℕ)) =
        MeasurableSpace.comap (jumpProcessPath n)
          (⨆ t ∈ (Set.univ : Set (Set.Icc (0 : ℝ) 1)),
            MeasurableSpace.comap (fun f : D 1 ℕ => f t) inferInstance) :=
      congrArg _ hspace
    _ ≤ _ := by
      simp only [MeasurableSpace.comap_iSup, iSup_le_iff]
      intro t _
      rw [MeasurableSpace.comap_comp]
      exact (measurable_jumpProcessPath_eval n t).comap_le

private noncomputable def jumpProcessProbability (n : ℕ) : ProbabilityMeasure (D 1 ℕ) :=
  ⟨uniformizedClockLaw.map (jumpProcessPath n),
    (Measure.isProbabilityMeasure_map_iff (measurable_jumpProcessPath n).aemeasurable).2
      isProbabilityMeasure_uniformizedClockLaw⟩

private noncomputable def jumpStartPath (n x : ℕ) (clock : ℕ → ℝ) : D 1 ℕ :=
  D.postcomp ⟨fun y => x + y, continuous_of_discreteTopology⟩ (jumpProcessPath n clock)

private theorem measurable_jumpStartPath (n x : ℕ) : Measurable (jumpStartPath n x) :=
  (D.continuous_postcomp _).measurable.comp (measurable_jumpProcessPath n)

private noncomputable def jumpStartProbability (n x : ℕ) : ProbabilityMeasure (D 1 ℕ) :=
  ⟨uniformizedClockLaw.map (jumpStartPath n x),
    (Measure.isProbabilityMeasure_map_iff (measurable_jumpStartPath n x).aemeasurable).2
      isProbabilityMeasure_uniformizedClockLaw⟩

private theorem jumpStartPath_apply_good (n x : ℕ) {clock : ℕ → ℝ}
    (hclock : uniformizedGoodClock clock) (t : Set.Icc (0 : ℝ) 1) :
    jumpStartPath n x clock t = x + clockCount clock t.1 * n := by
  change x + jumpProcessPath n clock t = _
  rw [jumpProcessPath_apply_good n hclock]
  congr 1
  apply Nat.cast_injective (R := ℝ)
  rw [cast_jumpRawValue]
  simpa using uniformizedRawValue_eq_chain_count (fun k => ((k * n : ℕ) : ℝ)) clock 1 t.1

private noncomputable def jumpPathLaw (n : ℕ) : HasFellerPathLaw (jumpSemigroup n) (T := 1) where
  horizon_nonneg := zero_le_one
  pathLaw := jumpStartProbability n
  measurable_pathLaw := measurable_of_countable _
  start_law x := by
    let _ : IsProbabilityMeasure uniformizedClockLaw := isProbabilityMeasure_uniformizedClockLaw
    change (uniformizedClockLaw.map (jumpStartPath n x)).map
      (fun p => p ⟨0, by norm_num⟩) = Measure.dirac x
    rw [Measure.map_map (measurable_eval _) (measurable_jumpStartPath n x)]
    have he : (fun clock => jumpStartPath n x clock ⟨0, by norm_num⟩) =ᵐ[uniformizedClockLaw]
        fun _ => x := by
      filter_upwards [ae_goodClock] with clock hclock
      change x + jumpProcessPath n clock ⟨0, by norm_num⟩ = x
      rw [jumpProcessPath_apply_good n hclock]
      simp [jumpRawValue, uniformizedRawValue_eq_zero_of_good hclock]
    have he' : ((fun p : D 1 ℕ => p ⟨0, by norm_num⟩) ∘ jumpStartPath n x) =ᵐ[
        uniformizedClockLaw] fun _ => x := he
    rw [Measure.map_congr he', Measure.map_const, measure_univ, one_smul]
  markov := markov_natJump_cylinders (natShiftOp n) (natShiftOp_norm_le n)
    (natShiftOp_pow_apply n) 1 1 (jumpStartPath n) (measurable_jumpStartPath n)
    (μ := jumpStartProbability n) (fun _ => rfl) (fun x => by
      filter_upwards [ae_goodClock] with clock hclock t
      convert jumpStartPath_apply_good n x hclock t using 1
      norm_num)

private theorem jumpPathLaw_zero_start (n : ℕ) :
    (jumpPathLaw n).pathLaw 0 = jumpProcessProbability n := by
  apply ProbabilityMeasure.toMeasure_injective
  change uniformizedClockLaw.map (jumpStartPath n 0) = uniformizedClockLaw.map (jumpProcessPath n)
  congr 1
  funext clock
  ext t
  simp [jumpStartPath, D.postcomp_apply]

private theorem jumpProcess_terminal (n : ℕ) {clock : ℕ → ℝ}
    (hclock : uniformizedGoodClock clock) :
    jumpProcessPath n clock ⟨1, by norm_num⟩ = clockCount clock 1 * n := by
  rw [jumpProcessPath_apply_good n hclock]
  apply Nat.cast_injective (R := ℝ)
  rw [cast_jumpRawValue]
  simpa using uniformizedRawValue_eq_chain_count (fun k => ((k * n : ℕ) : ℝ)) clock 1 1

private theorem measureReal_le_map_apply {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω'}
    (hf : Measurable f) (s : Set Ω') :
    μ.real (f ⁻¹' s) ≤ (μ.map f).real s := by
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hle : μ (f ⁻¹' s) ≤ μ.map f s := Measure.le_map_apply (μ := μ) hf.aemeasurable s
  have htop : μ.map f s ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have h := ENNReal.toReal_mono htop hle
  exact h


end BGW.Probability.Feller
