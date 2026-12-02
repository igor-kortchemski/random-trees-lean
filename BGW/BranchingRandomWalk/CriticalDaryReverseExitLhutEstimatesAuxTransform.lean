/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitLhut

/-!
# One positive step of a finite-horizon harmonic transform

Private helpers for the conditional sibling moment of the critical `d`-ary positive marked law.
P1's finite-horizon transform is extended from bounded real test functions to measurable
`ℝ≥0∞`-valued ones; one killed step of the ordinary walk then propagates a transformed row bound.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Classical Topology

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutSibling

open BGW.LocallyFinite BGW.Probability

/-! ## The positive harmonic transform at a fixed horizon -/

section Transform

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} {P : Measure (ℕ → ℝ)} {x : ℝ}

private theorem measurable_killedWeight (hhm : Measurable h) (x : ℝ) (n : ℕ) :
    Measurable (fun ξ : ℕ → ℝ =>
      if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) := by
  refine Measurable.ite ?_ (hhm.comp (measurable_walkPositions x n)) measurable_const
  have hset : {ξ : ℕ → ℝ | ∀ k ≤ n, 0 ≤ walkPositions x ξ k} =
      ⋂ k, ⋂ (_ : k ≤ n), {ξ | 0 ≤ walkPositions x ξ k} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_walkPositions x k)

/-- Lintegral form of the finite-horizon transform for a bounded test function. -/
private theorem lintegral_transform_bdd (hT : IsPositiveWalkTransform μ h P x) (hx : 0 < h x)
    (hh0 : ∀ y, 0 ≤ h y) (hhm : Measurable h) (n N : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) (hN : ∀ V, f V ≤ N) :
    (∫⁻ ξ, f (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂P) * ENNReal.ofReal (h x) =
      ∫⁻ ξ, ENNReal.ofReal (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n)
        else 0) * f (fun i : Fin (n + 1) => walkPositions x ξ i.val)
        ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  have : IsProbabilityMeasure P := hT.1
  have hV : Measurable (fun ξ : ℕ → ℝ => fun i : Fin (n + 1) => walkPositions x ξ i.val) :=
    Measurable.of_eval fun i => measurable_walkPositions x i.val
  have hfV : Measurable (fun ξ : ℕ → ℝ => f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) :=
    hf.comp hV
  have hSm := measurable_killedWeight hhm x n
  have hS0 (ξ : ℕ → ℝ) :
      0 ≤ (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) := by
    split_ifs
    · exact hh0 _
    · exact le_rfl
  have hfin (V : Fin (n + 1) → ℝ) : f V ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (hN V)
  have hSint : Integrable (fun ξ : ℕ → ℝ =>
      if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0)
      (Measure.infinitePi fun _ : ℕ => μ) := by
    by_contra hni
    have h1 := hT.2 n (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simp only [mul_one] at h1
    rw [integral_undef hni, zero_div] at h1
    simp at h1
  have hSfin : ∫⁻ ξ, ENNReal.ofReal
      (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0)
      ∂Measure.infinitePi (fun _ : ℕ => μ) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hSint (ae_of_all _ hS0)]
    exact ENNReal.ofReal_ne_top
  have hg := hT.2 n (fun V => (f V).toReal) hf.ennreal_toReal ⟨N, fun V => by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg N)
      (by rw [ENNReal.ofReal_natCast]; exact hN V)⟩
  rw [integral_toReal hfV.aemeasurable (ae_of_all _ fun ξ => (hfin _).lt_top)] at hg
  have hprod : Measurable (fun ξ : ℕ → ℝ => ENNReal.ofReal
      (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
        f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) :=
    (ENNReal.measurable_ofReal.comp hSm).mul hfV
  have hrhs : ∫ ξ, (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
      (f (fun i : Fin (n + 1) => walkPositions x ξ i.val)).toReal
      ∂Measure.infinitePi (fun _ : ℕ => μ) =
      (∫⁻ ξ, ENNReal.ofReal
        (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
        f (fun i : Fin (n + 1) => walkPositions x ξ i.val)
        ∂Measure.infinitePi (fun _ : ℕ => μ)).toReal := by
    rw [← integral_toReal hprod.aemeasurable (ae_of_all _ fun ξ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin _).lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hS0 ξ)]
  rw [hrhs] at hg
  have hA : (∫⁻ ξ, f (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) ?_
    calc
      _ ≤ ∫⁻ _, (N : ℝ≥0∞) ∂P := lintegral_mono fun ξ => hN _
      _ = N := by simp
  have hB : (∫⁻ ξ, ENNReal.ofReal
      (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
      f (fun i : Fin (n + 1) => walkPositions x ξ i.val)
      ∂Measure.infinitePi (fun _ : ℕ => μ)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hSfin (ENNReal.natCast_ne_top N)) ?_
    calc
      _ ≤ ∫⁻ ξ, ENNReal.ofReal
            (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) * N
            ∂Measure.infinitePi (fun _ : ℕ => μ) :=
        lintegral_mono fun ξ => mul_le_mul_right (hN _) _
      _ = _ := lintegral_mul_const' _ _ (ENNReal.natCast_ne_top N)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top) hB,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le, hg, div_mul_cancel₀ _ hx.ne']

/-- Lintegral form of the finite-horizon transform for every measurable test function. -/
private theorem lintegral_transform (hT : IsPositiveWalkTransform μ h P x) (hx : 0 < h x)
    (hh0 : ∀ y, 0 ≤ h y) (hhm : Measurable h) (n : ℕ)
    {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ξ, f (fun i : Fin (n + 1) => walkPositions x ξ i.val) ∂P) * ENNReal.ofReal (h x) =
      ∫⁻ ξ, ENNReal.ofReal (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n)
        else 0) * f (fun i : Fin (n + 1) => walkPositions x ξ i.val)
        ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  have hV : Measurable (fun ξ : ℕ → ℝ => fun i : Fin (n + 1) => walkPositions x ξ i.val) :=
    Measurable.of_eval fun i => measurable_walkPositions x i.val
  have hSm := measurable_killedWeight hhm x n
  have hfN (N : ℕ) : Measurable (fun V => min (f V) (N : ℝ≥0∞)) := hf.min measurable_const
  have hmono (V : Fin (n + 1) → ℝ) : Monotone (fun N : ℕ => min (f V) (N : ℝ≥0∞)) :=
    fun N M hNM => min_le_min le_rfl (by exact_mod_cast hNM)
  have hsup (V : Fin (n + 1) → ℝ) : ⨆ N : ℕ, min (f V) (N : ℝ≥0∞) = f V := by
    refine le_antisymm (iSup_le fun N => min_le_left _ _) ?_
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hc.ne_top
    exact lt_of_lt_of_le (lt_min hc hN) (le_iSup (fun N : ℕ => min (f V) (N : ℝ≥0∞)) N)
  have hbd (N : ℕ) := lintegral_transform_bdd hT hx hh0 hhm n N (hfN N)
    (fun V => min_le_right _ _)
  have hfNV (N : ℕ) : Measurable (fun ξ : ℕ → ℝ =>
      min (f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) (N : ℝ≥0∞)) := (hfN N).comp hV
  calc
    _ = (⨆ N : ℕ, ∫⁻ ξ, min (f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) (N : ℝ≥0∞)
          ∂P) * ENNReal.ofReal (h x) := by
      rw [← lintegral_iSup hfNV (fun N M hNM ξ => hmono _ hNM)]
      simp_rw [hsup]
    _ = ⨆ N : ℕ, (∫⁻ ξ, min (f (fun i : Fin (n + 1) => walkPositions x ξ i.val))
          (N : ℝ≥0∞) ∂P) * ENNReal.ofReal (h x) := ENNReal.iSup_mul _ _
    _ = ⨆ N : ℕ, ∫⁻ ξ, ENNReal.ofReal
          (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
          min (f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) (N : ℝ≥0∞)
          ∂Measure.infinitePi (fun _ : ℕ => μ) := by
      congr 1
      funext N
      exact hbd N
    _ = ∫⁻ ξ, ⨆ N : ℕ, ENNReal.ofReal
          (if ∀ k ≤ n, 0 ≤ walkPositions x ξ k then h (walkPositions x ξ n) else 0) *
          min (f (fun i : Fin (n + 1) => walkPositions x ξ i.val)) (N : ℝ≥0∞)
          ∂Measure.infinitePi (fun _ : ℕ => μ) :=
      (lintegral_iSup (fun N => (ENNReal.measurable_ofReal.comp hSm).mul (hfNV N))
        (fun N M hNM ξ => mul_le_mul_right (hmono _ hNM) _)).symm
    _ = _ := by
      simp_rw [← ENNReal.mul_iSup, hsup]

private theorem map_prefix_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun ξ => (RealWalk.prefixVec n ξ, ξ n)) =
      (Measure.pi fun _ : Fin n => μ).prod μ := by
  let νp : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have hind := RealWalk.indepFun_prefix_shift νp n
  have hcomp : IndepFun (RealWalk.prefixVec n) (fun ξ : ℕ → ℝ => (RealWalk.shift n ξ) 0)
      (Measure.infinitePi fun _ : ℕ => μ) :=
    hind.comp measurable_id (measurable_pi_apply 0)
  have hprod := hcomp.map_prod_eq_prod_map_map
    (RealWalk.measurable_prefixVec n).aemeasurable
    ((measurable_pi_apply 0).comp (RealWalk.measurable_shift n)).aemeasurable
  have hfirst : (Measure.infinitePi fun _ : ℕ => μ).map ((fun η : ℕ → ℝ => η 0) ∘
      RealWalk.shift n) = μ := by
    have hshift : (Measure.infinitePi fun _ : ℕ => μ).map (RealWalk.shift n) =
        Measure.infinitePi fun _ : ℕ => μ :=
      RealWalk.iidLaw_map_shift νp n
    rw [← Measure.map_map (measurable_pi_apply 0) (RealWalk.measurable_shift n), hshift]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => μ) 0
  rw [hfirst] at hprod
  have hp : (Measure.infinitePi fun _ : ℕ => μ).map (RealWalk.prefixVec n) =
      Measure.pi fun _ : Fin n => μ :=
    RealWalk.iidLaw_map_prefix νp n
  rw [hp] at hprod
  simpa only [Function.comp_apply, RealWalk.shift, Nat.add_zero] using hprod

/-- Extend a finite increment prefix by zeros. -/
private def padPath {k : ℕ} (p : Fin k → ℝ) : ℕ → ℝ := fun i => if hi : i < k then p ⟨i, hi⟩ else 0

private theorem measurable_padPath (k : ℕ) : Measurable (padPath (k := k)) := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i < k
  · have he : (fun p : Fin k → ℝ => padPath p i) = fun p => p ⟨i, hi⟩ :=
      funext fun p => dite_eq_left hi
    rw [he]
    exact measurable_pi_apply _
  · have he : (fun p : Fin k → ℝ => padPath p i) = fun _ => 0 :=
      funext fun p => dite_eq_right hi
    rw [he]
    exact measurable_const

private theorem walkPositions_padPath (x : ℝ) {k : ℕ} (ξ : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    walkPositions x (padPath (RealWalk.prefixVec k ξ)) j = walkPositions x ξ j := by
  induction j with
  | zero => simp [walkPositions_zero]
  | succ j ih =>
      rw [walkPositions_succ, walkPositions_succ, ih (by omega)]
      simp [padPath, RealWalk.prefixVec, show j < k by omega]

/-- One killed step of the ordinary walk against the transformed row bound. -/
private theorem lintegral_killed_step_le (hhm : Measurable h) (hneg : ∀ y < 0, h y = 0)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) {C : ℝ≥0∞}
    (hrow : ∀ y, 0 ≤ y → ∫⁻ z, ENNReal.ofReal (h (y + z)) * G z ∂μ ≤ C * ENNReal.ofReal (h y))
    (k : ℕ) {Ψ : (Fin k → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ξ, ENNReal.ofReal (if ∀ j ≤ k + 1, 0 ≤ walkPositions x ξ j then
        h (walkPositions x ξ (k + 1)) else 0) * (G (ξ k) * Ψ (RealWalk.prefixVec k ξ))
        ∂Measure.infinitePi (fun _ : ℕ => μ) ≤
      C * ∫⁻ ξ, ENNReal.ofReal (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
        h (walkPositions x ξ k) else 0) * Ψ (RealWalk.prefixVec k ξ)
        ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  let surv : (Fin k → ℝ) → Prop := fun p => ∀ j ≤ k, 0 ≤ walkPositions x (padPath p) j
  let Y : (Fin k → ℝ) → ℝ := fun p => walkPositions x (padPath p) k
  have hYm : Measurable Y := (measurable_walkPositions x k).comp (measurable_padPath k)
  have hsurvm : MeasurableSet {p : Fin k → ℝ | surv p} := by
    have hset : {p : Fin k → ℝ | surv p} =
        ⋂ j, ⋂ (_ : j ≤ k), {p | 0 ≤ walkPositions x (padPath p) j} := by
      ext p
      simp only [surv, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hset]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const ((measurable_walkPositions x j).comp (measurable_padPath k))
  let H : (Fin k → ℝ) × ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (if surv q.1 then h (Y q.1 + q.2) else 0) * (G q.2 * Ψ q.1)
  let H0 : (Fin k → ℝ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (if surv p then h (Y p) else 0) * Ψ p
  have hHm : Measurable H := by
    refine (ENNReal.measurable_ofReal.comp (Measurable.ite (measurable_fst hsurvm)
      (hhm.comp ((hYm.comp measurable_fst).add measurable_snd)) measurable_const)).mul
      ((hG.comp measurable_snd).mul (hΨ.comp measurable_fst))
  have hH0m : Measurable H0 :=
    (ENNReal.measurable_ofReal.comp (Measurable.ite hsurvm (hhm.comp hYm) measurable_const)).mul hΨ
  have hsurv (ξ : ℕ → ℝ) : surv (RealWalk.prefixVec k ξ) ↔ ∀ j ≤ k, 0 ≤ walkPositions x ξ j :=
    forall₂_congr fun j hj => by rw [walkPositions_padPath x ξ hj]
  have hY (ξ : ℕ → ℝ) : Y (RealWalk.prefixVec k ξ) = walkPositions x ξ k :=
    walkPositions_padPath x ξ le_rfl
  have hpt1 (ξ : ℕ → ℝ) : ENNReal.ofReal (if ∀ j ≤ k + 1, 0 ≤ walkPositions x ξ j then
        h (walkPositions x ξ (k + 1)) else 0) * (G (ξ k) * Ψ (RealWalk.prefixVec k ξ)) =
      H (RealWalk.prefixVec k ξ, ξ k) := by
    have hif : (if ∀ j ≤ k + 1, 0 ≤ walkPositions x ξ j then
        h (walkPositions x ξ (k + 1)) else 0) =
        (if surv (RealWalk.prefixVec k ξ) then h (Y (RealWalk.prefixVec k ξ) + ξ k) else 0) := by
      rw [hY, ← walkPositions_succ]
      by_cases h1 : ∀ j ≤ k + 1, 0 ≤ walkPositions x ξ j
      · rw [ite_eq_left h1, ite_eq_left ((hsurv ξ).mpr fun j hj => h1 j (by omega))]
      · rw [ite_eq_right h1]
        by_cases h2 : surv (RealWalk.prefixVec k ξ)
        · rw [ite_eq_left h2]
          have hlt : walkPositions x ξ (k + 1) < 0 := by
            by_contra hc
            push Not at hc
            apply h1
            intro j hj
            rcases Nat.lt_or_ge j (k + 1) with hlt | hge
            · exact (hsurv ξ).mp h2 j (by omega)
            · have hjk : j = k + 1 := by omega
              rw [hjk]
              exact hc
          exact (hneg _ hlt).symm
        · rw [ite_eq_right h2]
    exact congrArg (fun t => ENNReal.ofReal t * (G (ξ k) * Ψ (RealWalk.prefixVec k ξ))) hif
  have hpt0 (ξ : ℕ → ℝ) : ENNReal.ofReal (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
        h (walkPositions x ξ k) else 0) * Ψ (RealWalk.prefixVec k ξ) =
      H0 (RealWalk.prefixVec k ξ) := by
    have hif : (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then h (walkPositions x ξ k) else 0) =
        (if surv (RealWalk.prefixVec k ξ) then h (Y (RealWalk.prefixVec k ξ)) else 0) := by
      rw [hY]
      by_cases h1 : ∀ j ≤ k, 0 ≤ walkPositions x ξ j
      · rw [ite_eq_left h1, ite_eq_left ((hsurv ξ).mpr h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((hsurv ξ).mp h2))]
    exact congrArg (fun t => ENNReal.ofReal t * Ψ (RealWalk.prefixVec k ξ)) hif
  have hpm : Measurable (fun ξ : ℕ → ℝ => (RealWalk.prefixVec k ξ, ξ k)) :=
    (RealWalk.measurable_prefixVec k).prodMk (measurable_pi_apply k)
  have hp : (Measure.infinitePi fun _ : ℕ => μ).map (RealWalk.prefixVec k) =
      Measure.pi fun _ : Fin k => μ :=
    RealWalk.iidLaw_map_prefix ⟨μ, inferInstance⟩ k
  calc
    _ = ∫⁻ ξ, H (RealWalk.prefixVec k ξ, ξ k) ∂Measure.infinitePi (fun _ : ℕ => μ) :=
      lintegral_congr fun ξ => hpt1 ξ
    _ = ∫⁻ p, ∫⁻ z, H (p, z) ∂μ ∂Measure.pi (fun _ : Fin k => μ) := by
      rw [← lintegral_map hHm hpm, map_prefix_step, lintegral_prod _ hHm.aemeasurable]
    _ ≤ ∫⁻ p, C * H0 p ∂Measure.pi (fun _ : Fin k => μ) := by
      refine lintegral_mono fun p => ?_
      by_cases hs : surv p
      · have hY0 : 0 ≤ Y p := hs k le_rfl
        have hHp : (fun z => H (p, z)) = fun z => ENNReal.ofReal (h (Y p + z)) * G z * Ψ p := by
          funext z
          simp only [H, ite_eq_left hs]
          ring
        have hm1 : Measurable (fun z => ENNReal.ofReal (h (Y p + z)) * G z) :=
          (ENNReal.measurable_ofReal.comp (hhm.comp (measurable_const.add measurable_id))).mul hG
        rw [hHp, lintegral_mul_const _ hm1]
        calc
          _ ≤ C * ENNReal.ofReal (h (Y p)) * Ψ p := mul_le_mul_left (hrow _ hY0) _
          _ = C * H0 p := by
            simp only [H0, ite_eq_left hs]
            ring
      · have hHp : (fun z => H (p, z)) = fun _ => 0 := by
          funext z
          simp only [H, ite_eq_right hs, ENNReal.ofReal_zero, zero_mul]
        rw [hHp, lintegral_zero]
        exact zero_le
    _ = C * ∫⁻ p, H0 p ∂Measure.pi (fun _ : Fin k => μ) := lintegral_const_mul _ hH0m
    _ = C * ∫⁻ ξ, H0 (RealWalk.prefixVec k ξ) ∂Measure.infinitePi (fun _ : ℕ => μ) := by
      rw [← lintegral_map hH0m (RealWalk.measurable_prefixVec k), hp]
    _ = _ := by
      congr 1
      exact lintegral_congr fun ξ => (hpt0 ξ).symm

/-- The positive transform propagates the transformed row bound by one step. -/
private theorem positive_step_le (hT : IsPositiveWalkTransform μ h P x) (hx : 0 < h x)
    (hh0 : ∀ y, 0 ≤ h y) (hhm : Measurable h) (hneg : ∀ y < 0, h y = 0)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) {C : ℝ≥0∞}
    (hrow : ∀ y, 0 ≤ y → ∫⁻ z, ENNReal.ofReal (h (y + z)) * G z ∂μ ≤ C * ENNReal.ofReal (h y))
    (k : ℕ) {Ψ : (Fin k → ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ξ, G (ξ k) * Ψ (RealWalk.prefixVec k ξ) ∂P ≤
      C * ∫⁻ ξ, Ψ (RealWalk.prefixVec k ξ) ∂P := by
  let D : (n : ℕ) → (Fin (n + 1) → ℝ) → Fin n → ℝ := fun n V i => V i.succ - V i.castSucc
  have hDm (n : ℕ) : Measurable (D n) := Measurable.of_eval fun i =>
    (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hDV (n : ℕ) (ξ : ℕ → ℝ) :
      D n (fun i : Fin (n + 1) => walkPositions x ξ i.val) = RealWalk.prefixVec n ξ := by
    funext i
    simp [D, RealWalk.prefixVec, walkPositions_succ]
  let f1 : (Fin (k + 1 + 1) → ℝ) → ℝ≥0∞ := fun V =>
    G (D (k + 1) V (Fin.last k)) * Ψ (fun i => D (k + 1) V i.castSucc)
  have hf1m : Measurable f1 :=
    (hG.comp ((measurable_pi_apply _).comp (hDm (k + 1)))).mul
      (hΨ.comp (Measurable.of_eval fun i => (measurable_pi_apply _).comp (hDm (k + 1))))
  have hf1 (ξ : ℕ → ℝ) : f1 (fun i : Fin (k + 1 + 1) => walkPositions x ξ i.val) =
      G (ξ k) * Ψ (RealWalk.prefixVec k ξ) := by
    simp only [f1, hDV]
    rfl
  have hf0 (ξ : ℕ → ℝ) : Ψ (D k (fun i : Fin (k + 1) => walkPositions x ξ i.val)) =
      Ψ (RealWalk.prefixVec k ξ) := by
    rw [hDV]
  have e1 := lintegral_transform hT hx hh0 hhm (k + 1) hf1m
  have hf0m : Measurable (fun V : Fin (k + 1) → ℝ => Ψ (D k V)) := hΨ.comp (hDm k)
  have e0 := lintegral_transform hT hx hh0 hhm k hf0m
  have hstep := lintegral_killed_step_le (x := x) hhm hneg hG hrow k hΨ
  have hhx0 : ENNReal.ofReal (h x) ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
  rw [← ENNReal.mul_le_mul_iff_left hhx0 ENNReal.ofReal_ne_top]
  calc
    _ = (∫⁻ ξ, f1 (fun i : Fin (k + 1 + 1) => walkPositions x ξ i.val) ∂P) *
          ENNReal.ofReal (h x) := by simp_rw [hf1]
    _ = ∫⁻ ξ, ENNReal.ofReal (if ∀ j ≤ k + 1, 0 ≤ walkPositions x ξ j then
          h (walkPositions x ξ (k + 1)) else 0) * (G (ξ k) * Ψ (RealWalk.prefixVec k ξ))
          ∂Measure.infinitePi (fun _ : ℕ => μ) := by
      rw [e1]
      simp_rw [hf1]
    _ ≤ C * ∫⁻ ξ, ENNReal.ofReal (if ∀ j ≤ k, 0 ≤ walkPositions x ξ j then
          h (walkPositions x ξ k) else 0) * Ψ (RealWalk.prefixVec k ξ)
          ∂Measure.infinitePi (fun _ : ℕ => μ) := hstep
    _ = C * ((∫⁻ ξ, Ψ (D k (fun i : Fin (k + 1) => walkPositions x ξ i.val)) ∂P) *
          ENNReal.ofReal (h x)) := by
      rw [e0]
      simp_rw [hf0]
    _ = _ := by
      simp_rw [hf0]
      ring

end Transform

end BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutSibling
