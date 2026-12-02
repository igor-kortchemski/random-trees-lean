/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitLhutAuxRestart
import all BGW.BranchingRandomWalk.LaplaceReverseExitCoordinates
import all BGW.BranchingRandomWalk.LaplaceReverseExitLhutAuxWalk
import all BGW.BranchingRandomWalk.LaplaceReverseExitLhutAuxTransform

/-!
# Stopped occupation of the affine positive Laplace walk

The finite-trajectory Lyapunov induction of the binary `LhutWalk` module is restated for the
Laplace step law of a positive rate; together with the strip potential and the per-term
positive-to-ordinary comparison it bounds the stopped occupation of every affine positive
transform.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Classical Topology

namespace BGW.BranchingRandomWalk.LaplaceLhutOcc

open BGW.LocallyFinite BGW.Probability
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open LhutWalk (stripPrefix prefixThrough trajectoryPotential nonnegLastPath trajectoryReward)

variable {a : ℝ} [IsProbabilityMeasure (laplaceLaw a)]

/-- The ordinary Laplace path law. -/
private abbrev lawPath (a : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => laplaceLaw a

/-- The Laplace increment law on a finite prefix. -/
private abbrev lawPrefix (a : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => laplaceLaw a

private theorem laplace_map_prefix_step (n : ℕ) :
    (lawPath a).map (fun ξ => (RealWalk.prefixVec (n) ξ, ξ (n))) =
      (lawPrefix a n).prod (laplaceLaw a) := by
  let νp : ProbabilityMeasure ℝ := ⟨laplaceLaw a, inferInstance⟩
  have hind := RealWalk.indepFun_prefix_shift νp (n)
  have hcomp : IndepFun (RealWalk.prefixVec (n))
      (fun ξ : ℕ → ℝ => (RealWalk.shift (n) ξ) 0) (lawPath a) :=
    hind.comp measurable_id (measurable_pi_apply 0)
  have hprod := hcomp.map_prod_eq_prod_map_map
    (RealWalk.measurable_prefixVec (n)).aemeasurable
    ((measurable_pi_apply 0).comp (RealWalk.measurable_shift (n))).aemeasurable
  have hfirst : (lawPath a).map ((fun η : ℕ → ℝ => η 0) ∘
      RealWalk.shift (n)) = laplaceLaw a := by
    have hshift : (lawPath a).map (RealWalk.shift (n)) = lawPath a :=
      RealWalk.iidLaw_map_shift νp (n)
    rw [← Measure.map_map (measurable_pi_apply 0) (RealWalk.measurable_shift (n)),
      hshift]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => laplaceLaw a) 0
  rw [hfirst] at hprod
  have hp : (lawPath a).map (RealWalk.prefixVec (n)) = lawPrefix a (n) :=
    RealWalk.iidLaw_map_prefix νp (n)
  rw [hp] at hprod
  simpa only [Function.comp_apply, RealWalk.shift, Nat.add_zero] using hprod

/-- Integrate a prefix and the immediately following step against their exact product law. -/
private theorem laplace_lintegral_prefix_step {n : ℕ}
    {H : (Fin (n) → ℝ) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ξ, H (RealWalk.prefixVec (n) ξ, ξ (n)) ∂(lawPath a)) =
      ∫⁻ p, ∫⁻ z, H (p, z) ∂(laplaceLaw a) ∂(lawPrefix a n) := by
  have hp : Measurable (fun ξ : ℕ → ℝ => (RealWalk.prefixVec (n) ξ, ξ (n))) :=
    (RealWalk.measurable_prefixVec (n)).prodMk (measurable_pi_apply (n))
  rw [← lintegral_map hH hp, laplace_map_prefix_step, lintegral_prod _ hH.aemeasurable]

private lemma stripPrefix_init_succ {L : ℝ} {n : ℕ} (V : Fin (n + 2) → ℝ) :
    stripPrefix L (Fin.init V) ∧ V (Fin.last (n + 1)) ∈ Icc 0 L ↔ stripPrefix L V := by
  constructor
  · rintro ⟨h, hlast⟩ j
    exact Fin.lastCases hlast h j
  · intro h
    exact ⟨fun j => h j.castSucc, h (Fin.last (n + 1))⟩

private lemma prefixThrough_last {L : ℝ} {n : ℕ} (V : Fin (n + 2) → ℝ) :
    prefixThrough L V (Fin.last n) ↔ stripPrefix L (Fin.init V) := by
  change (∀ j : Fin (n + 1), V j.castSucc ∈ Icc 0 L) ↔
    (∀ j : Fin (n + 1), V j.castSucc ∈ Icc 0 L)
  rfl

private lemma trajectoryPotential_accum_succ (b L : ℝ) {n : ℕ}
    (V : Fin (n + 2) → ℝ) :
    (∑ i : Fin (n + 1), if prefixThrough L V i then
        ENNReal.ofReal (LhutOcc.reward b L (V i.castSucc)) else 0) =
      (∑ i : Fin n, if prefixThrough L (Fin.init V) i then
        ENNReal.ofReal (LhutOcc.reward b L ((Fin.init V) i.castSucc)) else 0) +
        if stripPrefix L (Fin.init V) then
          ENNReal.ofReal (LhutOcc.reward b L ((Fin.init V) (Fin.last n))) else 0 := by
  rw [Fin.sum_univ_castSucc, prefixThrough_last]
  congr 1

private lemma trajectoryPotential_succ (b L : ℝ) (F : ℝ → ℝ≥0∞) {n : ℕ}
    (V : Fin (n + 2) → ℝ) (hzero : ∀ x ∉ Icc 0 L, F x = 0) :
    trajectoryPotential b L F (n := n + 1) V +
        (if stripPrefix L (Fin.init V) then F ((Fin.init V) (Fin.last n)) else 0) =
      trajectoryPotential b L F (Fin.init V) +
        (if stripPrefix L (Fin.init V) then
          ENNReal.ofReal (LhutOcc.reward b L ((Fin.init V) (Fin.last n))) +
            F (V (Fin.last (n + 1))) else 0) := by
  by_cases h : stripPrefix L (Fin.init V)
  · have hnew : stripPrefix L V ↔ V (Fin.last (n + 1)) ∈ Icc 0 L := by
      rw [← stripPrefix_init_succ (L := L) V]
      simp only [h, true_and]
    unfold trajectoryPotential
    rw [trajectoryPotential_accum_succ]
    simp only [h, hnew, ite_true]
    by_cases hn : V (Fin.last (n + 1)) ∈ Icc 0 L
    · simp only [hn, ite_true]
      ring
    · simp only [hn, ite_false, hzero _ hn]
      ring
  · have hnew : ¬ stripPrefix L V := by
      intro hs
      exact h ((stripPrefix_init_succ (L := L) V).mpr hs).1
    unfold trajectoryPotential
    rw [trajectoryPotential_accum_succ]
    simp only [h, hnew, ite_false]
    ring

private lemma init_nonnegLastPath {n : ℕ} (V : Fin (n + 1) → ℝ) (z : ℝ) :
    Fin.init (nonnegLastPath V z) = V := by
  exact Fin.init_snoc _ _

private lemma last_nonnegLastPath {n : ℕ} (V : Fin (n + 1) → ℝ) (z : ℝ) :
    nonnegLastPath V z (Fin.last (n + 1)) = V (Fin.last n) + z := by
  exact Fin.snoc_last _ _

/-- One-step decrease of the stopped potential for every fixed increment prefix. -/
private theorem laplace_potential_step_fixed_prefix {b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * upperProfile a L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂(laplaceLaw a)) ≤ F x)
    {x : ℝ} {n : ℕ} (p : Fin n → ℝ) :
    (∫⁻ z, trajectoryPotential b L F (nonnegLastPath (pathPositions x p) z) ∂(laplaceLaw a)) ≤
      trajectoryPotential b L F (pathPositions x p) := by
  let V := pathPositions x p
  let y := V (Fin.last n)
  have hrec (z : ℝ) := trajectoryPotential_succ b L F (nonnegLastPath V z) hzero
  simp only [nonnegLastPath, Fin.init_snoc, Fin.snoc_last] at hrec
  by_cases hactive : stripPrefix L V
  · have hy : y ∈ Icc 0 L := hactive (Fin.last n)
    have htop : F y ≠ ∞ := by
      have hb := (hbound y hy).trans_lt ENNReal.ofReal_lt_top
      exact hb.ne
    have hscaled : (∫⁻ z, trajectoryPotential b L F (nonnegLastPath V z) ∂(laplaceLaw a)) +
        F y ≤ trajectoryPotential b L F V + F y := by
      calc
        _ = ∫⁻ z, (trajectoryPotential b L F (nonnegLastPath V z) + F y) ∂(laplaceLaw a) :=
          by simpa only [lintegral_const, measure_univ, mul_one] using
            (lintegral_add_right (μ := laplaceLaw a)
              (fun z => trajectoryPotential b L F (nonnegLastPath V z))
              (g := fun _ => F y) measurable_const).symm
        _ = ∫⁻ z, (trajectoryPotential b L F V + ENNReal.ofReal (LhutOcc.reward b L y) +
            F (y + z)) ∂(laplaceLaw a) := by
          apply lintegral_congr
          intro z
          simpa only [nonnegLastPath, y, hactive, ite_true, add_assoc] using hrec z
        _ = trajectoryPotential b L F V + ENNReal.ofReal (LhutOcc.reward b L y) +
            ∫⁻ z, F (y + z) ∂(laplaceLaw a) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ trajectoryPotential b L F V + F y := by
          simpa only [add_assoc] using
            add_le_add_right (hstep y hy) (trajectoryPotential b L F V)
    exact (ENNReal.add_le_add_iff_right htop).mp hscaled
  · have heq (z : ℝ) : trajectoryPotential b L F (nonnegLastPath V z) =
        trajectoryPotential b L F V := by
      have hz := by simpa only [nonnegLastPath, y] using hrec z
      simp only [hactive, ite_false, add_zero] at hz
      change trajectoryPotential b L F
        (Fin.snoc V (V (Fin.last n) + z)) = _
      simpa using hz
    calc
      _ = ∫⁻ z, trajectoryPotential b L F V ∂(laplaceLaw a) := lintegral_congr heq
      _ = trajectoryPotential b L F V := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := le_rfl

private lemma measurableSet_stripPrefix (L : ℝ) {n : ℕ} :
    MeasurableSet {V : Fin (n + 1) → ℝ | stripPrefix L V} := by
  have heq : {V : Fin (n + 1) → ℝ | stripPrefix L V} =
      ⋂ j : Fin (n + 1), {V | V j ∈ Icc 0 L} := by
    ext V
    simp only [stripPrefix, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_Icc.preimage (measurable_pi_apply j)

private lemma measurableSet_prefixThrough (L : ℝ) {N : ℕ} (i : Fin N) :
    MeasurableSet {V : Fin (N + 1) → ℝ | prefixThrough L V i} := by
  have heq : {V : Fin (N + 1) → ℝ | prefixThrough L V i} =
      ⋂ j : Fin (i.1 + 1), {V | V (Fin.castLE
        (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) j) ∈ Icc 0 L} := by
    ext V
    simp only [prefixThrough, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  apply MeasurableSet.iInter
  intro j
  exact measurableSet_Icc.preimage (measurable_pi_apply _)

private lemma measurable_trajectoryPotential (b L : ℝ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) {n : ℕ} :
    Measurable (trajectoryPotential b L F (n := n)) := by
  apply Measurable.add
  · apply Finset.measurable_fun_sum
    intro i hi
    exact Measurable.ite (measurableSet_prefixThrough L i)
      (by
        change Measurable (fun V : Fin (n + 1) → ℝ =>
          ENNReal.ofReal (Real.exp (-b * (L - V i.castSucc))))
        fun_prop) measurable_const
  · exact Measurable.ite (measurableSet_stripPrefix L)
      (hF.comp (measurable_pi_apply _)) measurable_const

private lemma measurable_nonnegLastPath {n : ℕ} :
    Measurable (fun q : (Fin (n + 1) → ℝ) × ℝ => nonnegLastPath q.1 q.2) := by
  apply Measurable.of_eval
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [nonnegLastPath, Fin.snoc_last]
    exact ((measurable_pi_apply (Fin.last n)).comp measurable_fst).add measurable_snd
  · simp only [nonnegLastPath, Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

private lemma pathPositions_prefixVec (x : ℝ) (n : ℕ) (ξ : ℕ → ℝ)
    (i : Fin (n + 1)) :
    pathPositions x (RealWalk.prefixVec n ξ) i = walkPositions x ξ i.1 := by
  induction i using Fin.induction with
  | zero => simp [pathPositions_zero, walkPositions_zero]
  | succ i ih =>
      change pathPositions x (RealWalk.prefixVec n ξ) i.succ = walkPositions x ξ (i.1 + 1)
      rw [walkPositions_succ]
      have ih' : x + Fin.partialSum (RealWalk.prefixVec n ξ) i.castSucc =
          walkPositions x ξ i.1 := by
        simpa only [pathPositions, Fin.val_castSucc] using ih
      simp only [pathPositions, Fin.partialSum_succ, RealWalk.prefixVec]
      rw [← add_assoc, ih']

private lemma laplace_trajectory_expectation_succ {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * upperProfile a L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂(laplaceLaw a)) ≤ F x)
    (n : ℕ) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin (n + 2) => walkPositions x ξ i.1) ∂(lawPath a)) ≤
      ∫⁻ ξ, trajectoryPotential b L F
        (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂(lawPath a) := by
  let H : (Fin n → ℝ) × ℝ → ℝ≥0∞ := fun q =>
    trajectoryPotential b L F (nonnegLastPath (pathPositions x q.1) q.2)
  have hH : Measurable H :=
    (measurable_trajectoryPotential b L F hF).comp
      (measurable_nonnegLastPath.comp
        ((measurable_pathPositions x n).comp measurable_fst |>.prodMk measurable_snd))
  have hfun : (fun ξ : ℕ → ℝ => trajectoryPotential b L F
      (fun i : Fin (n + 2) => walkPositions x ξ i.1)) = fun ξ =>
      H (RealWalk.prefixVec n ξ, ξ n) := by
    funext ξ
    dsimp only [H]
    apply congrArg (trajectoryPotential b L F (n := n + 1))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [nonnegLastPath, Fin.snoc_last, pathPositions_prefixVec, Fin.val_last,
        walkPositions_succ]
    · simp only [nonnegLastPath, Fin.snoc_castSucc, pathPositions_prefixVec, Fin.val_castSucc]
  rw [hfun, laplace_lintegral_prefix_step hH]
  calc
    _ ≤ ∫⁻ p, trajectoryPotential b L F (pathPositions x p) ∂(lawPrefix a n) :=
      lintegral_mono fun p => laplace_potential_step_fixed_prefix F hzero hbound hstep p
    _ = _ := by
      have hp : (lawPath a).map (RealWalk.prefixVec n) = lawPrefix a n :=
        RealWalk.iidLaw_map_prefix ⟨laplaceLaw a, inferInstance⟩ n
      calc
        (∫⁻ p, trajectoryPotential b L F (pathPositions x p) ∂(lawPrefix a n)) =
            ∫⁻ ξ, trajectoryPotential b L F
              (pathPositions x (RealWalk.prefixVec n ξ)) ∂(lawPath a) := by
          rw [← hp]
          exact lintegral_map
            ((measurable_trajectoryPotential b L F hF).comp (measurable_pathPositions x n))
            (RealWalk.measurable_prefixVec n)
        _ = _ := lintegral_congr fun ξ =>
          congrArg (trajectoryPotential b L F (n := n))
            (funext (pathPositions_prefixVec x n ξ))


private lemma laplace_trajectory_expectation_zero {x b L : ℝ} (F : ℝ → ℝ≥0∞)
    (hzero : ∀ x ∉ Icc 0 L, F x = 0) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin 1 => walkPositions x ξ i.1) ∂(lawPath a)) = F x := by
  unfold trajectoryPotential stripPrefix
  by_cases hx : x ∈ Icc 0 L
  · simp [hx, walkPositions_zero]
  · simp [hx, walkPositions_zero, hzero x hx]

/-- Ordinary killed-strip reward has expectation bounded by the initial potential. -/
private theorem laplace_trajectory_potential_bound {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * upperProfile a L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂(laplaceLaw a)) ≤ F x)
    (n : ℕ) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂(lawPath a)) ≤ F x := by
  induction n with
  | zero => rw [laplace_trajectory_expectation_zero F hzero]
  | succ n ih =>
      exact (laplace_trajectory_expectation_succ F hF hzero hbound hstep n).trans ih

private lemma measurable_trajectoryReward (b L : ℝ) {n : ℕ} :
    Measurable (trajectoryReward b L (n := n)) := by
  apply Finset.measurable_fun_sum
  intro i hi
  exact Measurable.ite (measurableSet_prefixThrough L i)
    (by
      change Measurable (fun V : Fin (n + 1) → ℝ =>
        ENNReal.ofReal (Real.exp (-b * (L - V i.castSucc))))
      fun_prop) measurable_const

private lemma reward_le_trajectoryPotential (b L : ℝ) (F : ℝ → ℝ≥0∞) {n : ℕ}
    (V : Fin (n + 1) → ℝ) :
    trajectoryReward b L V ≤ trajectoryPotential b L F V := by
  unfold trajectoryReward trajectoryPotential
  exact le_self_add

private lemma trajectoryReward_succ (b L : ℝ) {n : ℕ} (V : Fin (n + 2) → ℝ) :
    trajectoryReward b L V = trajectoryReward b L (Fin.init V) +
      if stripPrefix L (Fin.init V) then
        ENNReal.ofReal (LhutOcc.reward b L ((Fin.init V) (Fin.last n))) else 0 := by
  exact trajectoryPotential_accum_succ b L V

private lemma trajectoryReward_mono (x b L : ℝ) :
    Monotone (fun n ξ => trajectoryReward b L
      (fun i : Fin (n + 1) => walkPositions x ξ i.1)) := by
  apply monotone_nat_of_le_succ
  intro n ξ
  change trajectoryReward b L (fun i : Fin (n + 1) => walkPositions x ξ i.1) ≤
    trajectoryReward b L (fun i : Fin (n + 2) => walkPositions x ξ i.1)
  rw [show (fun i : Fin (n + 2) => walkPositions x ξ i.1) =
    Fin.snoc (fun i : Fin (n + 1) => walkPositions x ξ i.1)
      (walkPositions x ξ (n + 1)) by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Fin.snoc_last, Fin.val_last, walkPositions_succ]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]]
  rw [trajectoryReward_succ, Fin.init_snoc]
  exact le_self_add

/-- Ordinary killed-strip expectation bound in `tsum` form. -/
private theorem laplace_ordinary_strip_occupation_le {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * upperProfile a L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂(laplaceLaw a)) ≤ F x) :
    (∫⁻ ξ, ∑' k : ℕ, if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
      ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 ∂(lawPath a)) ≤ F x := by
  let G (x : ℝ) (ξ : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
    if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
      ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0
  let R (n : ℕ) (ξ : ℕ → ℝ) : ℝ≥0∞ :=
    trajectoryReward b L (fun i : Fin (n + 1) => walkPositions x ξ i.1)
  have hRmeas (n : ℕ) : Measurable (R n) := by
    dsimp only [R]
    apply (measurable_trajectoryReward b L).comp
    apply Measurable.of_eval
    intro i
    exact measurable_walkPositions x i.1
  have hRreward (n : ℕ) : R n = fun ξ => ∑ k ∈ Finset.range n, G x ξ k := by
    funext ξ
    dsimp only [R, G, trajectoryReward]
    refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr i.isLt
    · intro i₁ hi₁ i₂ hi₂ heq
      exact Fin.ext heq
    · intro k hk
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
    · intro i hi
      have hiff : prefixThrough L (fun j : Fin (n + 1) => walkPositions x ξ j.1) i ↔
          ∀ j ≤ i.1, walkPositions x ξ j ∈ Icc 0 L := by
        constructor
        · intro h j hj
          have hjk : j < i.1 + 1 := by omega
          have hjn : j < n := by omega
          simpa using h ⟨j, hjk⟩
        · intro h j
          exact h j.1 (by omega)
      by_cases hp : prefixThrough L (fun j : Fin (n + 1) => walkPositions x ξ j.1) i
      · have hg : ∀ j ≤ i.1, walkPositions x ξ j ∈ Icc 0 L := hiff.mp hp
        simp only [hp, ite_true, Fin.val_castSucc]
        split_ifs
        rfl
      · have hg : ¬ ∀ j ≤ i.1, walkPositions x ξ j ∈ Icc 0 L := fun hg => hp (hiff.mpr hg)
        by_cases hfull : ∀ j ≤ i.1, walkPositions x ξ j ∈ Icc 0 L
        · exact (hp (hiff.mpr hfull)).elim
        · simp only [hp, hfull, ite_false, Fin.val_castSucc]
  have hpoint (ξ : ℕ → ℝ) : (⨆ n, R n ξ) = ∑' k, G x ξ k := by
    apply le_antisymm
    · apply iSup_le
      intro n
      rw [hRreward n]
      exact ENNReal.sum_le_tsum _
    · rw [ENNReal.tsum_eq_iSup_nat]
      apply iSup_le
      intro n
      calc
        _ = R n ξ := (congrFun (hRreward n) ξ).symm
        _ ≤ ⨆ m, R m ξ := le_iSup (fun m => R m ξ) n
  have hRi (n : ℕ) : (∫⁻ ξ, R n ξ ∂(lawPath a)) ≤ F x := by
    calc
      _ ≤ ∫⁻ ξ, trajectoryPotential b L F
          (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂(lawPath a) :=
        lintegral_mono fun ξ => reward_le_trajectoryPotential b L F _
      _ ≤ F x := laplace_trajectory_potential_bound F hF hzero hbound hstep n
  calc
    (∫⁻ ξ, ∑' k : ℕ, if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 ∂(lawPath a)) =
        ∫⁻ ξ, ⨆ n, R n ξ ∂(lawPath a) := by
      apply lintegral_congr
      intro ξ
      exact hpoint ξ |>.symm
    _ = ⨆ n, ∫⁻ ξ, R n ξ ∂(lawPath a) :=
      lintegral_iSup (fun n => hRmeas n) (trajectoryReward_mono x b L)
    _ ≤ F x := iSup_le fun n => hRi n

/-- Positions before the strict upper exit stay below the barrier. -/
private theorem le_of_lt_firstStrictAbove_toNat {L : ℝ} {S : ℕ → ℝ} {j : ℕ}
    (hj : j < (firstStrictAbove L S).toNat) : S j ≤ L := by
  by_contra h
  have hle : firstStrictAbove L S ≤ (j : ℕ∞) := by
    rw [firstStrictAbove_eq_hittingAfter]
    exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le j) (lt_of_not_ge h)
  have := ENat.toNat_le_of_le_natCast hle
  omega

/-- Uniform eventual occupation bound for an affine positive transform. -/
private theorem laplace_occupation_bound (ha : 0 < a) {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ)
    (Q : Measure (ℕ → ℝ))
    (hQ : IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ ξ, ∑' k : ℕ, if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
        ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0 ∂Q) ≤ C := by
  let b := min κ a
  have hb : 0 < b := lt_min hκ ha
  have hba : b ≤ a := min_le_right _ _
  have hbκ : b ≤ κ := min_le_left _ _
  obtain ⟨C, hC, hpot⟩ := exists_laplaceStripPotential ha hb hba
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [eventually_ge_atTop (max 0 x)] with L hLlarge
  have hL : 0 ≤ L := (le_max_left 0 x).trans hLlarge
  have hxL : x ∈ Icc 0 L := ⟨hx, (le_max_right 0 x).trans hLlarge⟩
  obtain ⟨F, hF, hzero, hFh⟩ := hpot L hL
  let c : ℝ≥0∞ := ENNReal.ofReal (laplacePositiveWalkWeight a L) /
    ENNReal.ofReal (laplacePositiveWalkWeight a x)
  have hRx : 0 < 1 + a * x := by positivity
  have hden : 0 < 2 + a * L := by positivity
  have hcancel : (laplacePositiveWalkWeight a L / laplacePositiveWalkWeight a x) *
      (C * upperProfile a L x) ≤ C := by
    rw [laplacePositiveWalkWeight_eq hL, laplacePositiveWalkWeight_eq hx]
    unfold upperProfile
    have hfrac : (1 + a * L) / (2 + a * L) ≤ 1 := by
      rw [div_le_one hden]
      nlinarith [mul_nonneg ha.le hL]
    calc
      ((1 + a * L) / (1 + a * x)) * (C * ((1 + a * x) / (2 + a * L))) =
          C * (((1 + a * L) / (1 + a * x)) * ((1 + a * x) / (2 + a * L))) := by ring
      _ = C * ((1 + a * L) / (2 + a * L)) := by rw [div_mul_div_cancel₀ hRx.ne']
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hfrac hC.le
      _ = C := mul_one C
  have hstripMeas (k : ℕ) : Measurable (fun ξ : ℕ → ℝ => ENNReal.ofReal
      (LhutTransform.stripRewardReal b L (fun i : Fin (k + 1) => walkPositions x ξ i.1))) :=
    ENNReal.measurable_ofReal.comp ((laplace_measurable_stripRewardReal b L).comp
      (Measurable.of_eval fun i => measurable_walkPositions x i.1))
  have hordinaryMeas (k : ℕ) : AEMeasurable (fun ξ : ℕ → ℝ =>
      if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0) (lawPath a) := by
    have hset : MeasurableSet
        {ξ : ℕ → ℝ | ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L} := by
      rw [show {ξ : ℕ → ℝ | ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L} =
        ⋂ j, ⋂ (_ : j ≤ k), {ξ | walkPositions x ξ j ∈ Icc 0 L} by ext; simp]
      exact MeasurableSet.iInter fun (j : ℕ) => MeasurableSet.iInter fun (_ : j ≤ k) =>
        measurableSet_Icc.preimage (measurable_walkPositions x j)
    apply Measurable.aemeasurable
    exact Measurable.ite hset (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_walkPositions x k)).const_mul (-b) |>.exp))
      measurable_const
  have hiff (k : ℕ) (ξ : ℕ → ℝ) :
      stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1) ↔
        ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L := by
    constructor
    · intro h j hj
      exact h ⟨j, by omega⟩
    · intro h j
      exact h j.1 (by omega)
  have hordinaryForm (k : ℕ) (ξ : ℕ → ℝ) :
      ENNReal.ofReal (LhutTransform.stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) =
        if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
          ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 := by
    unfold LhutTransform.stripRewardReal
    by_cases hs : stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1)
    · have hfull := (hiff k ξ).mp hs
      rw [ite_eq_left hs, ite_eq_left hfull]
      rfl
    · have hfull : ¬ ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L :=
        fun h => hs ((hiff k ξ).mpr h)
      rw [ite_eq_right hs, ite_eq_right hfull]
      simp
  have hcompare (k : ℕ) (ξ : ℕ → ℝ) (hnon : ∀ n : ℕ, 0 ≤ walkPositions x ξ n) :
      (if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
        ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0) ≤
      ENNReal.ofReal (LhutTransform.stripRewardReal b L
        (fun i : Fin (k + 1) => walkPositions x ξ i.1)) := by
    by_cases hk : k < (firstStrictAbove L (walkPositions x ξ)).toNat
    · have hs : stripPrefix L (fun i : Fin (k + 1) => walkPositions x ξ i.1) := by
        intro j
        exact ⟨hnon j.1, le_of_lt_firstStrictAbove_toNat
          (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hk)⟩
      have htop : walkPositions x ξ k ≤ L := (hs (Fin.last k)).2
      simp only [hk, ite_true, LhutTransform.stripRewardReal, hs]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      calc
        κ * (walkPositions x ξ k - L) ≤ b * (walkPositions x ξ k - L) :=
          mul_le_mul_of_nonpos_right hbκ (sub_nonpos.mpr htop)
        _ = -b * (L - walkPositions x ξ k) := by ring
    · simp [hk]
  have hper (k : ℕ) :
      (∫⁻ ξ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂Q) ≤
      c * ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0) ∂(lawPath a) := by
    calc
      _ ≤ c * ∫⁻ ξ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂(lawPath a) := by
        simpa only [c] using laplace_positive_stripReward_lintegral_le ha hx hb hL Q hQ k
      _ = _ := by
        congr 1
        apply lintegral_congr
        exact hordinaryForm k
  calc
    (∫⁻ ξ, ∑' k : ℕ, (if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
        ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0) ∂Q) ≤
        ∫⁻ ξ, ∑' k : ℕ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [ae_laplacePositive_nonnegative ha Q hQ] with ξ hnon
      exact ENNReal.tsum_le_tsum fun k => hcompare k ξ hnon
    _ = ∑' k : ℕ, ∫⁻ ξ, ENNReal.ofReal (LhutTransform.stripRewardReal b L
          (fun i : Fin (k + 1) => walkPositions x ξ i.1)) ∂Q :=
      lintegral_tsum fun k => (hstripMeas k).aemeasurable
    _ ≤ ∑' k, c * ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0) ∂(lawPath a) :=
      ENNReal.tsum_le_tsum hper
    _ = c * ∑' k, ∫⁻ ξ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0) ∂(lawPath a) :=
      ENNReal.tsum_mul_left
    _ = c * ∫⁻ ξ, ∑' k : ℕ, (if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0) ∂(lawPath a) := by
      rw [lintegral_tsum hordinaryMeas]
    _ ≤ c * F x := mul_le_mul_of_nonneg_left
      (laplace_ordinary_strip_occupation_le F hF hzero
        (fun y hy => (hFh y hy).2) (fun y hy => (hFh y hy).1)) zero_le
    _ ≤ c * ENNReal.ofReal (C * upperProfile a L x) :=
      mul_le_mul_of_nonneg_left (hFh x hxL).2 zero_le
    _ = ENNReal.ofReal ((laplacePositiveWalkWeight a L / laplacePositiveWalkWeight a x) *
        (C * upperProfile a L x)) := by
      dsimp only [c]
      rw [← ENNReal.ofReal_div_of_pos (laplacePositiveWalkWeight_pos ha hx),
        ← ENNReal.ofReal_mul (div_nonneg (laplacePositiveWalkWeight_pos ha hL).le
          (laplacePositiveWalkWeight_pos ha hx).le)]
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hcancel

end BGW.BranchingRandomWalk.LaplaceLhutOcc

namespace BGW.BranchingRandomWalk

open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-- The affine positive-walk stopped occupation has an eventually uniform finite bound. Eventual
a.e. crossing removes the `.toNat` fallback at the occupation barrier; the marked comparison uses
`ae_criticalUpperSpineTime_eq_firstStrictAbove`. Twin: `LhutTransform.occupation_bound`. -/
theorem exists_laplacePositiveOccupation_bound {a : ℝ} (ha : 0 < a)
    {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) (Q : Measure (ℕ → ℝ))
    (hQ : letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
      IsPositiveWalkTransform (laplaceLaw a) (laplacePositiveWalkWeight a) Q x) :
    letI : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ L : ℝ in atTop,
      (∫⁻ ξ, ∑' k : ℕ, if k < (firstStrictAbove L (walkPositions x ξ)).toNat then
        ENNReal.ofReal (Real.exp (κ * (walkPositions x ξ k - L))) else 0 ∂Q) ≤ C := by
  let _ : IsProbabilityMeasure (laplaceLaw a) := laplaceLaw_probability ha
  exact LaplaceLhutOcc.laplace_occupation_bound ha hx hκ Q hQ

end BGW.BranchingRandomWalk
