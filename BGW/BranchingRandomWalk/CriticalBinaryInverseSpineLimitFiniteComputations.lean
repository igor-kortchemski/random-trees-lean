/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryHighBarrierBasic
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitFiniteExits
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitWindowFunctionals
import BGW.BranchingRandomWalk.CriticalUndershoot
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Algebra.Support

/-!
# Critical binary inverse-spine limit

Finite high-barrier Laplace transforms and renewal start weights for the critical binary
branching random walk. The overshoot transform uses the all-hit conditioning event, with real
zero division left unmodified in conditional transforms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

private theorem measurable_position_joint_finite (u : Address) :
    Measurable (fun p : ℝ × ReproductionField => position p.1 p.2 u) := by
  induction u with
  | nil => exact measurable_fst
  | cons j u ih =>
    have hd : Measurable (fun p : ℝ × ReproductionField => (p.2 []).2 (j - 1)) :=
      (measurable_pi_apply (j - 1)).comp
        (measurable_snd.comp ((measurable_pi_apply []).comp measurable_snd))
    have hp : Measurable (fun p : ℝ × ReproductionField =>
        (p.1 + (p.2 []).2 (j - 1), subfield p.2 j)) :=
      (measurable_fst.add hd).prodMk ((measurable_subfield j).comp measurable_snd)
    simpa only [position_cons, Function.comp_def] using ih.comp hp

private theorem measurableSet_upperBox_finite (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        L < position p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField |
      (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
        L < position p.1 p.2 u} =
      (⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ∈ Set.Icc 0 L}) ∩
        {p | L < position p.1 p.2 u} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k => hanc k k.isLt, hend⟩
    · rintro ⟨hanc, hend⟩
      exact ⟨fun k hk => hanc ⟨k, hk⟩, hend⟩
  rw [hset]
  exact (MeasurableSet.iInter fun k : Fin u.length =>
    (measurableSet_le measurable_const (measurable_position_joint_finite (u.take k.val))).inter
      (measurableSet_le (measurable_position_joint_finite (u.take k.val)) measurable_const)).inter
        (measurableSet_lt measurable_const (measurable_position_joint_finite u))

/-- Evaluation at a measurable set is jointly measurable in the start and field. -/
theorem measurable_highBarrierOvershootMeasure (L : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun p : ℝ × ReproductionField =>
      highBarrierOvershootMeasure L p.1 p.2 A) := by
  classical
  have hdirac (u : Address) : Measurable (fun p : ℝ × ReproductionField =>
      Measure.dirac (position p.1 p.2 u - L) A) := by
    simp only [Measure.dirac_apply' _ hA]
    exact (Measurable.indicator measurable_const hA).comp
      ((measurable_position_joint_finite u).sub_const L)
  have hmem (n : ℕ) (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ (generation (tree p.2) n).filter (fun u =>
        (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
          L < position p.1 p.2 u)} := by
    have hgen : MeasurableSet {p : ℝ × ReproductionField |
        u ∈ generation (tree p.2) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
    rw [show {p : ℝ × ReproductionField |
        u ∈ (generation (tree p.2) n).filter (fun u =>
          (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
            L < position p.1 p.2 u)} =
        {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} ∩ {p |
          (∀ k < u.length, position p.1 p.2 (u.take k) ∈ Set.Icc 0 L) ∧
            L < position p.1 p.2 u} by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_filter, Set.mem_inter_iff]]
    exact hgen.inter (measurableSet_upperBox_finite L u)
  simp only [highBarrierOvershootMeasure, Measure.sum_apply _ hA,
    Measure.finsetSum_apply]
  convert Measurable.tsum (L := SummationFilter.unconditional _) fun n =>
    Measurable.tsum (L := SummationFilter.unconditional _) fun u =>
    (hdirac u).indicator (hmem n u) using 1
  funext p
  apply tsum_congr
  intro n
  exact sum_eq_tsum_indicator _ _

/-- Above the barrier, the root is the only upper exit. -/
theorem highBarrierOvershootMeasure_of_root_absorbed {L x : ℝ}
    (hLx : L < x) (ω : ReproductionField) :
    highBarrierOvershootMeasure L x ω = Measure.dirac (x - L) := by
  classical
  unfold highBarrierOvershootMeasure
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
        Measure.dirac (position x ω u - L)) =
      if n = 0 then Measure.dirac (x - L) else 0 := by
    split_ifs with hn
    · subst n
      have hfilter : ({[]} : Finset Address).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
            L < position x ω u) = {[]} := by
        apply Finset.filter_eq_self.mpr
        intro u hu
        simp only [Finset.mem_singleton] at hu
        subst u
        simp [hLx]
      rw [generation, hfilter]
      simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hempty : (generation (tree ω) (m + 1)).filter (fun u =>
          (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
            L < position x ω u) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu h
        have hlen := ((mem_generation (tree ω) (m + 1) u).mp hu).2
        have hroot := h.1 0 (by omega)
        exact (not_le_of_gt hLx) hroot.2
      rw [hempty]
      simp
  simp_rw [hterm]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]


/-- The measure-level extended mass integrated by a Laplace transform. `ENNReal.ofReal` clips
negative test values. -/
private def laplaceMassOfMeasure (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (f y) ∂μ

/-- The measure-level Laplace value, zero when the extended mass is infinite. -/
private def laplaceValueOfMeasure (μ : Measure ℝ) (f : ℝ → ℝ) : ℝ :=
  if laplaceMassOfMeasure μ f = ⊤ then 0
  else Real.exp (-(laplaceMassOfMeasure μ f).toReal)

/-- The extended mass integrated by the overshoot Laplace transform. -/
@[no_expose]
def highBarrierLaplaceMass (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  laplaceMassOfMeasure (highBarrierOvershootMeasure L x ω) f

/-- The overshoot Laplace value. -/
@[no_expose]
def highBarrierLaplaceValue (L x : ℝ) (f : ℝ → ℝ) (ω : ReproductionField) : ℝ :=
  laplaceValueOfMeasure (highBarrierOvershootMeasure L x ω) f

/-- At a root-only upper exit, the Laplace value is evaluation at the root overshoot. -/
theorem highBarrierLaplaceValue_of_root_absorbed {L x : ℝ}
    (hLx : L < x) (f : ℝ → ℝ) (hf : 0 ≤ f (x - L))
    (ω : ReproductionField) :
    highBarrierLaplaceValue L x f ω = Real.exp (-f (x - L)) := by
  rw [highBarrierLaplaceValue, laplaceValueOfMeasure, laplaceMassOfMeasure,
    highBarrierOvershootMeasure_of_root_absorbed hLx]
  simp [hf]

/-- The hitting event is strict positivity of the absorbed count. -/
def highBarrierHitEvent (L x : ℝ) : Set ReproductionField :=
  {ω | absorbedAtLevel L x ω ≠ 0}

/-- The extended unconditioned joint transform. -/
private def criticalHighBarrierJointLaplaceENNReal (L x : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω in highBarrierHitEvent L x,
    ENNReal.ofReal (highBarrierLaplaceValue L x f ω)
    ∂fieldLaw sharedShiftCriticalBinaryLaw

/-- The real unconditioned joint transform. -/
@[no_expose]
def criticalHighBarrierJointLaplace (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (criticalHighBarrierJointLaplaceENNReal L x f).toReal

/-- The critical binary probability of at least one first strict upper exit. -/
def criticalHighBarrierHittingProbability (L x : ℝ) : ℝ :=
  (fieldLaw sharedShiftCriticalBinaryLaw (highBarrierHitEvent L x)).toReal

private theorem stepLaw_tail_pos (a : ℝ) :
    0 < (tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2))
      (Set.Ioi a) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by rw [hm]; norm_num
  have hrate : 0 < sharedShiftCriticalRate (2 : ℝ≥0∞) :=
    sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hrate
  have hd := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac (2 : ℕ)) hmean
  simp only [hm] at hd
  change 0 < (tiltedStepLaw (sharedShiftLaw (Measure.dirac (2 : ℕ)) (expMeasure 1)
    (expMeasure (sharedShiftCriticalRate 2))) (sharedShiftCriticalTilt 2)) (Set.Ioi a)
  rw [hd]
  rw [withDensity_apply _ measurableSet_Ioi]
  apply (setLIntegral_pos_iff (by fun_prop)).2
  have hsupp : Function.support (fun u : ℝ => ENNReal.ofReal
      (sharedShiftCriticalRate 2 * (2 : ℝ≥0∞).toReal /
        (1 + sharedShiftCriticalRate 2) *
        Real.exp (-(1 + sharedShiftCriticalRate 2) * |u| / 2))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    norm_num
    positivity
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]
  simp

/-- Every all-barrier hitting probability is strictly positive for a nonnegative start. -/
theorem criticalHighBarrierHittingProbability_pos {L x : ℝ} (hx : 0 ≤ x) :
    0 < criticalHighBarrierHittingProbability L x := by
  by_cases hLx : L < x
  · have hhit : highBarrierHitEvent L x = Set.univ := by
      ext ω
      simp only [highBarrierHitEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [← highBarrierOvershootMeasure_univ,
        highBarrierOvershootMeasure_of_root_absorbed hLx]
      simp
    simp [criticalHighBarrierHittingProbability, hhit]
  have hxL : x ≤ L := le_of_not_gt hLx
  unfold criticalHighBarrierHittingProbability
  apply ENNReal.toReal_pos
  · intro hzero
    have hstep := stepLaw_tail_pos (L - x)
    have hg : Measurable (Set.indicator (Set.Ioi (L - x))
        (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator measurableSet_Ioi
    have hactive := measurable_activeSum hg
    have hLint : (∫⁻ r, ∑ i : Fin r.1,
        Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)
        ∂sharedShiftCriticalBinaryLaw) = 0 := by
      apply (lintegral_eq_zero_iff hactive).2
      have hroot : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω []) =
          sharedShiftCriticalBinaryLaw := fieldLaw_map_root _
      have hBmeas : MeasurableSet {r : Reproduction |
          ∃ i : Fin r.1, L - x < r.2 i} := by
        have hset : {r : Reproduction | ∃ i : Fin r.1, L - x < r.2 i} =
            {r | (0 : ℝ≥0∞) < ∑ i : Fin r.1,
              Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)} := by
          ext r
          simp only [Set.mem_ofPred_eq]
          constructor
          · rintro ⟨i, hi⟩
            have hpos : (0 : ℝ≥0∞) < Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i) := by simp [hi]
            exact hpos.trans_le (Finset.single_le_sum
              (f := fun i : Fin r.1 => Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i)) (fun _ _ => zero_le)
              (Finset.mem_univ i))
          · intro hsum
            by_contra hn
            push Not at hn
            have hz : (∑ i : Fin r.1, Set.indicator (Set.Ioi (L - x))
                (fun _ => (1 : ℝ≥0∞)) (r.2 i)) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              simp [hn i]
            exact (ne_of_gt hsum) hz
        rw [hset]
        exact measurableSet_lt measurable_const hactive
      have hB : sharedShiftCriticalBinaryLaw {r : Reproduction |
          ∃ i : Fin r.1, L - x < r.2 i} = 0 := by
        rw [← hroot, Measure.map_apply (by fun_prop) hBmeas]
        apply measure_mono_null _ hzero
        intro ω hω
        rw [Set.mem_preimage] at hω
        obtain ⟨i, hi⟩ := hω
        let u : Address := [i.val + 1]
        have hmem : u ∈ (generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u) := by
          rw [Finset.mem_filter]
          constructor
          · rw [mem_generation]
            refine ⟨?_, by simp [u]⟩
            simp [u, tree, i.isLt]
          · constructor
            · intro k hk
              have hk0 : k = 0 := by simpa [u] using hk
              subst k
              simp [u, hx, hxL]
            · dsimp [u, position]
              linarith
        change absorbedAtLevel L x ω ≠ 0
        rw [absorbedAtLevel]
        intro hsum
        have hterm : ((generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u)).card = 0 := by
          exact_mod_cast (ENNReal.tsum_eq_zero.mp hsum) 1
        have : u ∉ (generation (tree ω) 1).filter (fun u =>
            (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
              L < position x ω u) := by
          rw [Finset.card_eq_zero.mp hterm]
          simp
        exact this hmem
      filter_upwards [compl_mem_ae_iff.mpr hB] with r hr
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists] at hr
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Set.indicator_apply, Set.mem_Ioi, ite_eq_right_iff]
      intro h
      exact (hr i h).elim
    have hwactive := measurable_activeSum (g := fun y =>
      ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * y)) *
        Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y) (by fun_prop)
    have hW : (∫⁻ r, ∑ i : Fin r.1,
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * r.2 i)) *
          Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) (r.2 i)
        ∂sharedShiftCriticalBinaryLaw) = 0 := by
      apply (lintegral_eq_zero_iff hwactive).2
      filter_upwards [(lintegral_eq_zero_iff hactive).mp hLint] with r hr
      apply Finset.sum_eq_zero
      intro i hi
      have hi0 := (Finset.sum_eq_zero_iff.mp hr) i hi
      simp [hi0]
    have hleft : (∫⁻ y, Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y
        ∂tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)) =
        (tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2))
          (Set.Ioi (L - x)) := by
      simp only [lintegral_indicator_const measurableSet_Ioi, one_mul]
    have htilt := lintegral_tiltedStepLaw sharedShiftCriticalBinaryLaw
      (sharedShiftCriticalTilt 2) (g := Set.indicator (Set.Ioi (L - x))
        (fun _ => (1 : ℝ≥0∞))) hg
    change (∫⁻ y, Set.indicator (Set.Ioi (L - x)) (fun _ => (1 : ℝ≥0∞)) y
      ∂tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2)) = _ at htilt
    rw [hleft, hW, mul_zero] at htilt
    exact (ne_of_gt hstep) htilt
  · exact measure_ne_top _ _


/-- The zero test reduces the joint transform to the hitting probability. -/
theorem criticalHighBarrierJointLaplace_zero (L x : ℝ) :
    criticalHighBarrierJointLaplace L x (0 : ℝ → ℝ) =
      criticalHighBarrierHittingProbability L x := by
  have hvalue (ω : ReproductionField) : highBarrierLaplaceValue L x (0 : ℝ → ℝ) ω = 1 := by
    simp [highBarrierLaplaceValue, laplaceValueOfMeasure, laplaceMassOfMeasure]
  simp [criticalHighBarrierJointLaplace, criticalHighBarrierJointLaplaceENNReal,
    criticalHighBarrierHittingProbability, hvalue]

/-- At a root-only upper exit, the joint transform is the root-overshoot exponential. -/
theorem criticalHighBarrierJointLaplace_of_root_absorbed {L x : ℝ}
    (hLx : L < x) (f : ℝ → ℝ) (hf : 0 ≤ f (x - L)) :
    criticalHighBarrierJointLaplace L x f = Real.exp (-f (x - L)) := by
  have hhit : highBarrierHitEvent L x = Set.univ := by
    ext ω
    simp only [highBarrierHitEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [← highBarrierOvershootMeasure_univ,
      highBarrierOvershootMeasure_of_root_absorbed hLx]
    simp
  have hvalue (ω : ReproductionField) :
      highBarrierLaplaceValue L x f ω = Real.exp (-f (x - L)) :=
    highBarrierLaplaceValue_of_root_absorbed hLx f hf ω
  simp [criticalHighBarrierJointLaplace, criticalHighBarrierJointLaplaceENNReal, hhit,
    hvalue]
  positivity

/-- The conditional full overshoot Laplace transform on the all-hit event, with Lean's real
zero-division convention. -/
def criticalHighBarrierConditionalLaplace (L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  criticalHighBarrierJointLaplace L x f / criticalHighBarrierHittingProbability L x

/-- The extended joint transform for good overshoots on the all-hit event. -/
private def criticalHighBarrierGoodJointLaplaceENNReal (κ L x : ℝ) (f : ℝ → ℝ) :
    ℝ≥0∞ :=
  ∫⁻ ω in highBarrierHitEvent L x,
    ENNReal.ofReal (laplaceValueOfMeasure (highBarrierGoodOvershootMeasure κ L x ω) f)
    ∂fieldLaw sharedShiftCriticalBinaryLaw

/-- The real joint transform for good overshoots. -/
@[no_expose]
def criticalHighBarrierGoodJointLaplace (κ L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  (criticalHighBarrierGoodJointLaplaceENNReal κ L x f).toReal

/-- The zero test also reduces the good joint transform to the all-hit probability. -/
theorem criticalHighBarrierGoodJointLaplace_zero (κ L x : ℝ) :
    criticalHighBarrierGoodJointLaplace κ L x (0 : ℝ → ℝ) =
      criticalHighBarrierHittingProbability L x := by
  have hvalue (ω : ReproductionField) :
      laplaceValueOfMeasure (highBarrierGoodOvershootMeasure κ L x ω) (0 : ℝ → ℝ) = 1 := by
    simp [laplaceValueOfMeasure, laplaceMassOfMeasure]
  simp [criticalHighBarrierGoodJointLaplace, criticalHighBarrierGoodJointLaplaceENNReal,
    criticalHighBarrierHittingProbability, hvalue]

/-- The good conditional transform divides by the probability of all hits, with Lean's real
zero-division convention. -/
def criticalHighBarrierGoodConditionalLaplace (κ L x : ℝ) (f : ℝ → ℝ) : ℝ :=
  criticalHighBarrierGoodJointLaplace κ L x f / criticalHighBarrierHittingProbability L x

/-- Binary exponential intensity at the critical tilt. -/
private theorem exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal :
    exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) =
      (1 : ℝ≥0∞) := by
  have hm : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hmean : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by rw [hm]; norm_num
  simpa only [sharedShiftCriticalBinaryLaw, hm] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac (2 : ℕ)) hmean

/-- The limiting high-barrier Laplace coefficient. Before convergence is proved, `limUnder` is
the standard totalization, not an asserted limit. -/
def criticalHighBarrierLaplace (f : ℝ → ℝ) : ℝ :=
  Filter.limUnder atTop (fun L : ℝ =>
    (L * Real.exp (sharedShiftCriticalTilt 2 * L)) *
      criticalHighBarrierJointLaplace L 0 f)


/-! ## Deterministic finite-exit checks -/

private def acceptanceTwoLeafField : ReproductionField :=
  fun u => if u = [] then (2, fun _ => 1) else (0, fun _ => 0)


private theorem generation_acceptanceOne :
    generation (tree acceptanceTwoLeafField) 1 = {[1], [2]} := by
  simp [generation, degree_tree, acceptanceTwoLeafField]
  decide

private theorem generation_acceptanceLarge (n : ℕ) :
    generation (tree acceptanceTwoLeafField) (n + 2) = ∅ := by
  ext u
  simp only [mem_generation, Finset.notMem_empty, iff_false]
  intro h
  have hu : u.length = n + 2 := h.2
  cases u with
  | nil => simp at hu
  | cons j u =>
    cases u with
    | nil => simp at hu
    | cons k v =>
      have hkdeg := h.1.2.2.2.1
      have hjd : 1 ≤ j ∧ j ≤ (acceptanceTwoLeafField []).1 :=
        ⟨h.1.1, h.1.2.1⟩
      rw [tree, child_prune] at hkdeg
      rw [ite_eq_left hjd] at hkdeg
      simp only [degree_prune] at hkdeg
      have hkpos := h.1.2.2.1
      simp [acceptanceTwoLeafField] at hkdeg
      omega

private theorem acceptanceTwoLeafField_full :
    highBarrierOvershootMeasure 0 0 acceptanceTwoLeafField =
      2 • Measure.dirac 1 := by
  classical
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree acceptanceTwoLeafField) n).filter (fun u =>
        (∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
          0 < position 0 acceptanceTwoLeafField u),
        Measure.dirac (position 0 acceptanceTwoLeafField u - 0)) =
      if n = 1 then Measure.dirac 1 + Measure.dirac 1 else 0 := by
    match n with
    | 0 =>
      have hfilter : ({[]} : Finset Address).filter (fun u =>
          (∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
            0 < position 0 acceptanceTwoLeafField u) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu h
        simp only [Finset.mem_singleton] at hu
        subst u
        simp at h
      have hfilter' : ({[]} : Finset Address).filter (fun u =>
          (∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) = 0) ∧
            0 < position 0 acceptanceTwoLeafField u) = ∅ := by
        simpa only [Set.Icc_self, Set.mem_singleton_iff] using hfilter
      simp [generation, hfilter']
    | 1 =>
      rw [generation_acceptanceOne]
      have hfilter : ({[1], [2]} : Finset Address).filter (fun u =>
          (∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
            0 < position 0 acceptanceTwoLeafField u) = {[1], [2]} := by
        apply Finset.filter_eq_self.mpr
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp [position, acceptanceTwoLeafField]
      rw [hfilter]
      simp [position, acceptanceTwoLeafField]
    | n + 2 => rw [generation_acceptanceLarge]; simp
  unfold highBarrierOvershootMeasure
  simp_rw [hterm]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp [two_smul]
  · intro n hn
    simp [hn]

open scoped Classical in
private theorem acceptance_notGood_one :
    ¬ GoodSiblingPath criticalBinaryTilt 0 0 acceptanceTwoLeafField [1] := by
  intro h
  have h0 := h 0
  have hf : (Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([1] : Address).get 0)) =
        {⟨1, by simp [acceptanceTwoLeafField]⟩} := by decide
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([1] : Address).get 0),
      (1 + Real.exp (criticalBinaryTilt * active (acceptanceTwoLeafField []) i))) ≤
    Real.exp (criticalBinaryTilt * (0 - position 0 acceptanceTwoLeafField []) / 2) at h0
  rw [hf, Finset.sum_singleton] at h0
  have ha : active (acceptanceTwoLeafField [])
      ⟨1, by simp [acceptanceTwoLeafField]⟩ = 1 := rfl
  rw [ha, criticalBinaryTilt, position_nil] at h0
  norm_num only [mul_one, sub_zero, mul_zero, zero_div, Real.exp_zero] at h0
  have hr := sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  have hexp : 1 < Real.exp (sharedShiftCriticalTilt 2) := Real.one_lt_exp_iff.mpr hr
  linarith

open scoped Classical in
private theorem acceptance_good_one : GoodSiblingPath criticalBinaryTilt
    (2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt) 0
    acceptanceTwoLeafField [1] := by
  intro k
  have hk : k = 0 := Fin.eq_zero k
  subst k
  have hf : (Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([1] : Address).get 0)) =
        {⟨1, by simp [acceptanceTwoLeafField]⟩} := by decide
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([1] : Address).get 0),
      (1 + Real.exp (criticalBinaryTilt * active (acceptanceTwoLeafField []) i))) ≤
    Real.exp (criticalBinaryTilt *
      (2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt -
        position 0 acceptanceTwoLeafField []) / 2)
  rw [hf, Finset.sum_singleton]
  have ha : active (acceptanceTwoLeafField [])
      ⟨1, by simp [acceptanceTwoLeafField]⟩ = 1 := rfl
  rw [ha, criticalBinaryTilt, position_nil]
  norm_num only [mul_one, sub_zero, mul_zero, zero_div, Real.exp_zero]
  have hr : 0 < sharedShiftCriticalTilt 2 :=
    sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  have heq : sharedShiftCriticalTilt 2 *
      (2 * Real.log (1 + Real.exp (sharedShiftCriticalTilt 2)) /
        sharedShiftCriticalTilt 2) / 2 =
      Real.log (1 + Real.exp (sharedShiftCriticalTilt 2)) := by
    field_simp
  rw [heq]
  have hexpLog : Real.exp (Real.log (1 + Real.exp (sharedShiftCriticalTilt 2))) =
      1 + Real.exp (sharedShiftCriticalTilt 2) := Real.exp_log (by positivity)
  rw [hexpLog]
private theorem acceptance_notGood_two :
    ¬ GoodSiblingPath criticalBinaryTilt 0 0 acceptanceTwoLeafField [2] := by
  intro h
  have h0 := h 0
  have hf : (Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([2] : Address).get 0)) =
        {⟨0, by simp [acceptanceTwoLeafField]⟩} := by decide
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([2] : Address).get 0),
      (1 + Real.exp (criticalBinaryTilt * active (acceptanceTwoLeafField []) i))) ≤
    Real.exp (criticalBinaryTilt * (0 - position 0 acceptanceTwoLeafField []) / 2) at h0
  rw [hf, Finset.sum_singleton] at h0
  have ha : active (acceptanceTwoLeafField [])
      ⟨0, by simp [acceptanceTwoLeafField]⟩ = 1 := rfl
  rw [ha, criticalBinaryTilt, position_nil] at h0
  norm_num only [mul_one, sub_zero, mul_zero, zero_div, Real.exp_zero] at h0
  have hr := sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  have hexp : 1 < Real.exp (sharedShiftCriticalTilt 2) := Real.one_lt_exp_iff.mpr hr
  linarith


private theorem acceptance_good_two : GoodSiblingPath criticalBinaryTilt
    (2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt) 0
    acceptanceTwoLeafField [2] := by
  intro k
  have hk : k = 0 := Fin.eq_zero k
  subst k
  have hf : (Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([2] : Address).get 0)) =
        {⟨0, by simp [acceptanceTwoLeafField]⟩} := by decide
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (acceptanceTwoLeafField []).1 =>
      (i : ℕ) + 1 ≠ ([2] : Address).get 0),
      (1 + Real.exp (criticalBinaryTilt * active (acceptanceTwoLeafField []) i))) ≤
    Real.exp (criticalBinaryTilt *
      (2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt -
        position 0 acceptanceTwoLeafField []) / 2)
  rw [hf, Finset.sum_singleton]
  have ha : active (acceptanceTwoLeafField [])
      ⟨0, by simp [acceptanceTwoLeafField]⟩ = 1 := rfl
  rw [ha, criticalBinaryTilt, position_nil]
  norm_num only [mul_one, sub_zero, mul_zero, zero_div, Real.exp_zero]
  have hr : 0 < sharedShiftCriticalTilt 2 :=
    sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  have heq : sharedShiftCriticalTilt 2 *
      (2 * Real.log (1 + Real.exp (sharedShiftCriticalTilt 2)) /
        sharedShiftCriticalTilt 2) / 2 =
      Real.log (1 + Real.exp (sharedShiftCriticalTilt 2)) := by
    field_simp
  rw [heq]
  have hexpLog : Real.exp (Real.log (1 + Real.exp (sharedShiftCriticalTilt 2))) =
      1 + Real.exp (sharedShiftCriticalTilt 2) := Real.exp_log (by positivity)
  rw [hexpLog]


private theorem acceptanceTwoLeafField_good_rejection :
    highBarrierGoodOvershootMeasure 1 0 0 acceptanceTwoLeafField = 0 := by
  classical
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree acceptanceTwoLeafField) n).filter (fun u =>
        ((∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
          0 < position 0 acceptanceTwoLeafField u) ∧
        GoodSiblingPath criticalBinaryTilt
          (0 + 2 * Real.log 1 / criticalBinaryTilt) 0 acceptanceTwoLeafField u),
        Measure.dirac (position 0 acceptanceTwoLeafField u - 0)) = 0 := by
    match n with
    | 0 =>
      apply Finset.sum_eq_zero
      intro u hu
      simp only [generation, Finset.mem_filter, Finset.mem_singleton] at hu
      rcases hu with ⟨rfl, h⟩
      simp at h
    | 1 =>
      rw [generation_acceptanceOne]
      have hfilter : ({[1], [2]} : Finset Address).filter (fun u =>
          ((∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
            0 < position 0 acceptanceTwoLeafField u) ∧
          GoodSiblingPath criticalBinaryTilt
            (0 + 2 * Real.log 1 / criticalBinaryTilt) 0 acceptanceTwoLeafField u) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Real.log_one, mul_zero, zero_div, add_zero] at h
        rcases hu with rfl | rfl
        · exact acceptance_notGood_one h.2
        · exact acceptance_notGood_two h.2
      rw [hfilter]
      simp
    | n + 2 => rw [generation_acceptanceLarge]; simp
  unfold highBarrierGoodOvershootMeasure
  simp_rw [hterm]
  simp

private theorem acceptanceTwoLeafField_good_equality :
    highBarrierGoodOvershootMeasure (1 + Real.exp criticalBinaryTilt) 0 0
      acceptanceTwoLeafField = 2 • Measure.dirac 1 := by
  classical
  have hterm (n : ℕ) :
      (∑ u ∈ (generation (tree acceptanceTwoLeafField) n).filter (fun u =>
        ((∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
          0 < position 0 acceptanceTwoLeafField u) ∧
        GoodSiblingPath criticalBinaryTilt
          (0 + 2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt) 0
          acceptanceTwoLeafField u),
        Measure.dirac (position 0 acceptanceTwoLeafField u - 0)) =
      if n = 1 then Measure.dirac 1 + Measure.dirac 1 else 0 := by
    match n with
    | 0 =>
      have hfilter : ({[]} : Finset Address).filter (fun u =>
          ((∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
            0 < position 0 acceptanceTwoLeafField u) ∧
          GoodSiblingPath criticalBinaryTilt
            (0 + 2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt) 0
            acceptanceTwoLeafField u) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro u hu h
        simp only [Finset.mem_singleton] at hu
        subst u
        simp at h
      simp only [generation]
      rw [hfilter]
      simp
    | 1 =>
      rw [generation_acceptanceOne]
      have hfilter : ({[1], [2]} : Finset Address).filter (fun u =>
          ((∀ k < u.length, position 0 acceptanceTwoLeafField (u.take k) ∈ Set.Icc 0 0) ∧
            0 < position 0 acceptanceTwoLeafField u) ∧
          GoodSiblingPath criticalBinaryTilt
            (0 + 2 * Real.log (1 + Real.exp criticalBinaryTilt) / criticalBinaryTilt) 0
            acceptanceTwoLeafField u) = {[1], [2]} := by
        apply Finset.filter_eq_self.mpr
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [zero_add]
        rcases hu with rfl | rfl
        · exact ⟨by simp [position, acceptanceTwoLeafField], acceptance_good_one⟩
        · exact ⟨by simp [position, acceptanceTwoLeafField], acceptance_good_two⟩
      rw [hfilter]
      simp [position, acceptanceTwoLeafField]
    | n + 2 => rw [generation_acceptanceLarge]; simp
  unfold highBarrierGoodOvershootMeasure
  simp_rw [hterm]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single 1]
  · simp [two_smul]
  · intro n hn
    simp [hn]

private def acceptanceTriangularTest (y : ℝ) : ℝ := max (1 - |y - 1|) 0

private theorem acceptanceTwoLeafField_triangular :
    ∫ y, acceptanceTriangularTest y
      ∂highBarrierOvershootMeasure 0 0 acceptanceTwoLeafField = 2 := by
  rw [acceptanceTwoLeafField_full]
  rw [two_smul, integral_add_measure (integrable_dirac _) (integrable_dirac _),
    integral_dirac]
  all_goals norm_num [acceptanceTriangularTest]

/-! ## Explicit sibling-averaged window data -/

/-- At `K = 0`, inactive data are canonical and the denominator keeps its marked atom. -/
private theorem acceptanceZeroWindow_assemble (L t : ℝ)
    (litters : Fin 0 → Reproduction × ℕ)
    (fields : (ℕ × ℕ) → ReproductionField) :
    let z : ℝ × (Fin 0 → ℝ) := (t, fun i => Fin.elim0 i)
    let w := criticalReverseWindowAssemble L 0 z litters fields
    (∀ kj, w.2.1 kj = criticalEmptyField) ∧
      (∀ kj, w.2.2 kj = 0) ∧
      criticalReverseWindowDenominatorMass L 0 z w =
        ENNReal.ofReal (Real.exp (criticalBinaryTilt * t)) := by
  simp [criticalReverseWindowAssemble_def, criticalReverseWindowDataSibling_iff,
    criticalReverseWindowOffSpineSibling_iff, criticalReverseWindowDenominatorMass_def]

end BGW.BranchingRandomWalk
