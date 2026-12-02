/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimatesAuxWalk

/-!
Private finite-trajectory Lyapunov induction for stopped critical walks.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Classical Topology

namespace BGW.BranchingRandomWalk.LhutWalk

open BGW.LocallyFinite BGW.Probability

/-- The critical step law. -/
abbrev StepLaw : Measure ℝ := criticalBinaryStepLaw
/-- The ordinary path law. -/
abbrev PathLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw
/-- The increment law on a finite prefix. -/
abbrev PrefixLaw (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => criticalBinaryStepLaw

private theorem map_prefix_step (n : ℕ) :
    PathLaw.map (fun ξ => (RealWalk.prefixVec (n) ξ, ξ (n))) =
      (PrefixLaw (n)).prod StepLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let νp : ProbabilityMeasure ℝ := ⟨criticalBinaryStepLaw, inferInstance⟩
  have hind := RealWalk.indepFun_prefix_shift νp (n)
  have hcomp : IndepFun (RealWalk.prefixVec (n))
      (fun ξ : ℕ → ℝ => (RealWalk.shift (n) ξ) 0) PathLaw :=
    hind.comp measurable_id (measurable_pi_apply 0)
  have hprod := hcomp.map_prod_eq_prod_map_map
    (RealWalk.measurable_prefixVec (n)).aemeasurable
    ((measurable_pi_apply 0).comp (RealWalk.measurable_shift (n))).aemeasurable
  have hfirst : PathLaw.map ((fun η : ℕ → ℝ => η 0) ∘
      RealWalk.shift (n)) = StepLaw := by
    have hshift : PathLaw.map (RealWalk.shift (n)) = PathLaw :=
      RealWalk.iidLaw_map_shift νp (n)
    rw [← Measure.map_map (measurable_pi_apply 0) (RealWalk.measurable_shift (n)),
      hshift]
    exact Measure.infinitePi_map_eval (fun _ : ℕ => criticalBinaryStepLaw) 0
  rw [hfirst] at hprod
  have hp : PathLaw.map (RealWalk.prefixVec (n)) = PrefixLaw (n) :=
    RealWalk.iidLaw_map_prefix νp (n)
  rw [hp] at hprod
  simpa only [Function.comp_apply, RealWalk.shift, Nat.add_zero] using hprod

/-- Integrate a prefix and the immediately following step against their exact product law. -/
theorem lintegral_prefix_step {n : ℕ}
    {H : (Fin (n) → ℝ) × ℝ → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ ξ, H (RealWalk.prefixVec (n) ξ, ξ (n)) ∂PathLaw) =
      ∫⁻ p, ∫⁻ z, H (p, z) ∂StepLaw ∂PrefixLaw (n) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hp : Measurable (fun ξ : ℕ → ℝ => (RealWalk.prefixVec (n) ξ, ξ (n))) :=
    (RealWalk.measurable_prefixVec (n)).prodMk (measurable_pi_apply (n))
  rw [← lintegral_map hH hp, map_prefix_step, lintegral_prod _ hH.aemeasurable]

/-- Positions in the strip on a finite prefix. -/
def stripPrefix (L : ℝ) {n : ℕ} (V : Fin (n + 1) → ℝ) : Prop :=
  ∀ j : Fin (n + 1), V j ∈ Icc 0 L

/-- The stopped accumulated reward and its terminal potential. -/
def prefixThrough (L : ℝ) {N : ℕ} (V : Fin (N + 1) → ℝ) (i : Fin N) : Prop :=
  ∀ j : Fin (i.1 + 1), V (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt i.isLt)) j) ∈ Icc 0 L

/-- The stopped accumulated reward and its terminal potential. -/
def trajectoryPotential (b L : ℝ) (F : ℝ → ℝ≥0∞) {n : ℕ}
    (V : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  (∑ i : Fin n, if prefixThrough L V i then
      ENNReal.ofReal (LhutOcc.reward b L (V i.castSucc)) else 0) +
    if stripPrefix L V then F (V (Fin.last n)) else 0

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

/-- Extend positions by one new position. -/
def nonnegLastPath {n : ℕ} (V : Fin (n + 1) → ℝ) (z : ℝ) : Fin (n + 2) → ℝ :=
  Fin.snoc V (V (Fin.last n) + z)

private lemma init_nonnegLastPath {n : ℕ} (V : Fin (n + 1) → ℝ) (z : ℝ) :
    Fin.init (nonnegLastPath V z) = V := by
  exact Fin.init_snoc _ _

private lemma last_nonnegLastPath {n : ℕ} (V : Fin (n + 1) → ℝ) (z : ℝ) :
    nonnegLastPath V z (Fin.last (n + 1)) = V (Fin.last n) + z := by
  exact Fin.snoc_last _ _

/-- One-step decrease of the stopped potential for every fixed increment prefix. -/
theorem potential_step_fixed_prefix {b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * LhutOcc.upperProfile L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂StepLaw) ≤ F x)
    {x : ℝ} {n : ℕ} (p : Fin n → ℝ) :
    (∫⁻ z, trajectoryPotential b L F (nonnegLastPath (pathPositions x p) z) ∂StepLaw) ≤
      trajectoryPotential b L F (pathPositions x p) := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let V := pathPositions x p
  let y := V (Fin.last n)
  have hrec (z : ℝ) := trajectoryPotential_succ b L F (nonnegLastPath V z) hzero
  simp only [nonnegLastPath, Fin.init_snoc, Fin.snoc_last] at hrec
  by_cases hactive : stripPrefix L V
  · have hy : y ∈ Icc 0 L := hactive (Fin.last n)
    have htop : F y ≠ ∞ := by
      have hb := (hbound y hy).trans_lt ENNReal.ofReal_lt_top
      exact hb.ne
    have hscaled : (∫⁻ z, trajectoryPotential b L F (nonnegLastPath V z) ∂StepLaw) +
        F y ≤ trajectoryPotential b L F V + F y := by
      calc
        _ = ∫⁻ z, (trajectoryPotential b L F (nonnegLastPath V z) + F y) ∂StepLaw :=
          by simpa only [lintegral_const, measure_univ, mul_one] using
            (lintegral_add_right (μ := StepLaw)
              (fun z => trajectoryPotential b L F (nonnegLastPath V z))
              (g := fun _ => F y) measurable_const).symm
        _ = ∫⁻ z, (trajectoryPotential b L F V + ENNReal.ofReal (LhutOcc.reward b L y) +
            F (y + z)) ∂StepLaw := by
          apply lintegral_congr
          intro z
          simpa only [nonnegLastPath, y, hactive, ite_true, add_assoc] using hrec z
        _ = trajectoryPotential b L F V + ENNReal.ofReal (LhutOcc.reward b L y) +
            ∫⁻ z, F (y + z) ∂StepLaw := by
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
      _ = ∫⁻ z, trajectoryPotential b L F V ∂StepLaw := lintegral_congr heq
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

private lemma trajectory_expectation_succ {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * LhutOcc.upperProfile L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂StepLaw) ≤ F x)
    (n : ℕ) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin (n + 2) => walkPositions x ξ i.1) ∂PathLaw) ≤
      ∫⁻ ξ, trajectoryPotential b L F
        (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂PathLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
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
  rw [hfun, lintegral_prefix_step hH]
  calc
    _ ≤ ∫⁻ p, trajectoryPotential b L F (pathPositions x p) ∂PrefixLaw n :=
      lintegral_mono fun p => potential_step_fixed_prefix F hzero hbound hstep p
    _ = _ := by
      have hp : PathLaw.map (RealWalk.prefixVec n) = PrefixLaw n :=
        RealWalk.iidLaw_map_prefix ⟨criticalBinaryStepLaw, inferInstance⟩ n
      calc
        (∫⁻ p, trajectoryPotential b L F (pathPositions x p) ∂PrefixLaw n) =
            ∫⁻ ξ, trajectoryPotential b L F
              (pathPositions x (RealWalk.prefixVec n ξ)) ∂PathLaw := by
          rw [← hp]
          exact lintegral_map
            ((measurable_trajectoryPotential b L F hF).comp (measurable_pathPositions x n))
            (RealWalk.measurable_prefixVec n)
        _ = _ := lintegral_congr fun ξ =>
          congrArg (trajectoryPotential b L F (n := n))
            (funext (pathPositions_prefixVec x n ξ))


private lemma trajectory_expectation_zero {x b L : ℝ} (F : ℝ → ℝ≥0∞)
    (hzero : ∀ x ∉ Icc 0 L, F x = 0) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin 1 => walkPositions x ξ i.1) ∂PathLaw) = F x := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  unfold trajectoryPotential stripPrefix
  by_cases hx : x ∈ Icc 0 L
  · simp [hx, walkPositions_zero]
  · simp [hx, walkPositions_zero, hzero x hx]

/-- Ordinary killed-strip reward has expectation bounded by the initial potential. -/
theorem trajectory_potential_bound {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * LhutOcc.upperProfile L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂StepLaw) ≤ F x)
    (n : ℕ) :
    (∫⁻ ξ, trajectoryPotential b L F
      (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂PathLaw) ≤ F x := by
  induction n with
  | zero => rw [trajectory_expectation_zero F hzero]
  | succ n ih =>
      exact (trajectory_expectation_succ F hF hzero hbound hstep n).trans ih

/-- The accumulated reward, without the terminal potential. -/
def trajectoryReward (b L : ℝ) {n : ℕ} (V : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, if prefixThrough L V i then
    ENNReal.ofReal (LhutOcc.reward b L (V i.castSucc)) else 0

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
theorem ordinary_strip_occupation_le {x b L C : ℝ} (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (hzero : ∀ x ∉ Icc 0 L, F x = 0)
    (hbound : ∀ x ∈ Icc 0 L, F x ≤ ENNReal.ofReal (C * LhutOcc.upperProfile L x))
    (hstep : ∀ x ∈ Icc 0 L,
      ENNReal.ofReal (LhutOcc.reward b L x) + (∫⁻ u, F (x + u) ∂StepLaw) ≤ F x) :
    (∫⁻ ξ, ∑' k : ℕ, if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
      ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 ∂PathLaw) ≤ F x := by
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
  have hRi (n : ℕ) : (∫⁻ ξ, R n ξ ∂PathLaw) ≤ F x := by
    calc
      _ ≤ ∫⁻ ξ, trajectoryPotential b L F
          (fun i : Fin (n + 1) => walkPositions x ξ i.1) ∂PathLaw :=
        lintegral_mono fun ξ => reward_le_trajectoryPotential b L F _
      _ ≤ F x := trajectory_potential_bound F hF hzero hbound hstep n
  calc
    (∫⁻ ξ, ∑' k : ℕ, if ∀ j ≤ k, walkPositions x ξ j ∈ Icc 0 L then
        ENNReal.ofReal (LhutOcc.reward b L (walkPositions x ξ k)) else 0 ∂PathLaw) =
        ∫⁻ ξ, ⨆ n, R n ξ ∂PathLaw := by
      apply lintegral_congr
      intro ξ
      exact hpoint ξ |>.symm
    _ = ⨆ n, ∫⁻ ξ, R n ξ ∂PathLaw :=
      lintegral_iSup (fun n => hRmeas n) (trajectoryReward_mono x b L)
    _ ≤ F x := iSup_le fun n => hRi n

/-- Canonical walk sum of marked increments telescopes to the marked position. -/
theorem walkPositions_criticalMarkedIncrements (x : ℝ) (m : CriticalMarkedField) (n : ℕ) :
    walkPositions x (criticalMarkedIncrements x m) n = criticalMarkedPosition x m n := by
  rw [walkPositions_eq]
  change x + ∑ i ∈ Finset.range n,
    (criticalMarkedPosition x m (i + 1) - criticalMarkedPosition x m i) = _
  rw [Finset.sum_range_sub]
  simp [criticalMarkedPosition, criticalSpineAddress]

end BGW.BranchingRandomWalk.LhutWalk
