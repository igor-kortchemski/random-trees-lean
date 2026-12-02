/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalFixedStartAHZAuxExitIndependence
import BGW.Probability.ExponentialResidual
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxLaplace
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxSecond
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxUpper
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxClock

/-!
# The exit weight of the first strict upper exits

For the barriers `0` and `L`, the exit configuration gives each first strict upper exit `u` of
the critical binary walk the weight `exp (ρ (V(u) - L))`, and the exit weight
`W_L = Σ_{u ∈ H(L)} exp (ρ (V(u) - L))` is their sum, with `ρ = criticalBinaryTilt`
([AidekonHuZindy2013], proof of Theorem 2(i), for the exit-subtree argument at finite `L`).
For `0 ≤ x ≤ L` and `a = 1 - ρ = 2 - √2`,

* `E_x W_L ≤ exp (ρ (x - L)) (1 + a x) / (2 + a L)`;
* `E_x W_L² ≤ 2 (2 + √2) exp (ρ (x - L)) (1 + a x) / (2 + a L) + exp (ρ x - 2 ρ L)`.

Both bounds come from supersolutions of the binary first- and second-moment recursions. The
second one uses the residual `∫_{u > t} e^{ρ (u - t)} dQ = (2 + √2) Q(t, ∞)` of the tilted
Laplace step, the exact intensity moment `∫ e^{2 ρ u} = 2`, and the shared-clock identity
`2 E e^{ρ (X₀ + X₁)} = 1` for the two sibling displacements.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

open scoped Classical in
/-- The exit configuration: the weight `exp (ρ (V(u) - L))` of a first strict upper exit `u` of
the barriers `0` and `L` from start `x`, and zero at every other address. -/
def exitConfig (L x : ℝ) (ω : ReproductionField) (u : Address) : ℝ :=
  if ω ∈ upperExitEvent L x u then Real.exp (criticalBinaryTilt * (position x ω u - L)) else 0

/-- The exit weight `W_L = Σ_{u ∈ H(L)} exp (ρ (V(u) - L))`. -/
def exitWeight (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u, ENNReal.ofReal (exitConfig L x ω u)

/-- The exit configuration is nonnegative. -/
theorem exitConfig_nonneg (L x : ℝ) (ω : ReproductionField) (u : Address) :
    0 ≤ exitConfig L x ω u := by
  unfold exitConfig
  split_ifs
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- The exit configuration is measurable as a map into configurations. -/
theorem measurable_exitConfig (L x : ℝ) : Measurable (exitConfig L x) := by
  classical
  refine Measurable.of_eval fun u => ?_
  exact Measurable.ite (measurableSet_upperExitEvent L x u)
    (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_position x u).sub measurable_const))) measurable_const

/-- The exit weight is measurable. -/
theorem measurable_exitWeight (L x : ℝ) : Measurable (exitWeight L x) :=
  Measurable.tsum fun u =>
    ((measurable_pi_apply u).comp (measurable_exitConfig L x)).ennreal_ofReal

namespace CriticalProgenyMoments

local notation "Pb" => fieldLaw sharedShiftCriticalBinaryLaw
local notation "Rb" => sharedShiftCriticalBinaryLaw

/-! ## The weighted upper-exit recursion

A private copy of the weighted upper-exit induction, built on the binary moment
modules. -/

private theorem fixedStartBarrier_ae_binary : ∀ᵐ ω ∂Pb, ∀ u, (ω u).1 = 2 := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => ω u) =
      sharedShiftCriticalBinaryLaw := Measure.infinitePi_map_eval _ u
  have h : (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => (ω u).1) =
      Measure.dirac 2 := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu,
      sharedShiftCriticalBinaryLaw_map_fst]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = 2} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, h, ae_dirac_iff hs]

private theorem fixedStart_measurable_position_joint (u : Address) :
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

/-- The path condition of a first strict upper exit of `[0, L]`. -/
private def fixedStartBarrierExitPred (L x : ℝ) (ω : ReproductionField) (u : Address) : Prop :=
  (∀ j < u.length, position x ω (u.take j) ∈ Icc 0 L) ∧ L < position x ω u

open scoped Classical in
/-- The first strict upper exits in generation `k`. -/
private def fixedStartBarrierExitSet (L x : ℝ) (ω : ReproductionField) (k : ℕ) : Finset Address :=
  (generation (tree ω) k).filter (fixedStartBarrierExitPred L x ω)

private theorem fixedStartBarrierExitPred_cons (L x : ℝ) (ω : ReproductionField) (j : ℕ) (u : Address) :
    fixedStartBarrierExitPred L x ω (j :: u) ↔
      x ∈ Icc 0 L ∧ fixedStartBarrierExitPred L (x + (ω []).2 (j - 1)) (subfield ω j) u := by
  unfold fixedStartBarrierExitPred
  rw [position_cons]
  constructor
  · rintro ⟨hbox, hlast⟩
    refine ⟨by simpa using hbox 0 (by simp), fun k hk => ?_, hlast⟩
    simpa using hbox (k + 1) (by simpa using Nat.succ_lt_succ hk)
  · rintro ⟨hx, hbox, hlast⟩
    refine ⟨fun k hk => ?_, hlast⟩
    cases k with
    | zero => simpa using hx
    | succ k => simpa using hbox k (by simpa using hk)

private theorem fixedStartBarrier_generation_succ (ω : ReproductionField) (n : ℕ) (hbin : (ω []).1 = 2) :
    generation (tree ω) (n + 1) =
      (generation (tree (subfield ω 1)) n).image (List.cons 1) ∪
      (generation (tree (subfield ω 2)) n).image (List.cons 2) := by
  have h₁ := child_tree_eq ω (j := 1) (by simp [hbin])
  have h₂ := child_tree_eq ω (j := 2) (by simp [hbin])
  simp [generation, degree_tree, hbin, Finset.range_add_one, Finset.biUnion_insert,
    h₁, h₂, Finset.union_comm]

private theorem fixedStartBarrierExitSet_succ (L x : ℝ) (ω : ReproductionField) (n : ℕ)
    (hbin : (ω []).1 = 2) (hx : x ∈ Icc 0 L) :
    fixedStartBarrierExitSet L x ω (n + 1) =
      (fixedStartBarrierExitSet L (x + (ω []).2 0) (subfield ω 1) n).image (List.cons 1) ∪
      (fixedStartBarrierExitSet L (x + (ω []).2 1) (subfield ω 2) n).image (List.cons 2) := by
  classical
  have hc (j : ℕ) (u : Address) : fixedStartBarrierExitPred L x ω (j :: u) ↔
      fixedStartBarrierExitPred L (x + (ω []).2 (j - 1)) (subfield ω j) u := by
    rw [fixedStartBarrierExitPred_cons]
    exact and_iff_right hx
  unfold fixedStartBarrierExitSet
  rw [fixedStartBarrier_generation_succ ω n hbin, Finset.filter_union, Finset.filter_image,
    Finset.filter_image, Finset.filter_congr (fun u _ => hc 1 u),
    Finset.filter_congr (fun u _ => hc 2 u)]

private theorem fixedStartBarrierExitSet_succ_eq_empty (L x : ℝ) (ω : ReproductionField) (n : ℕ)
    (hx : x ∉ Icc 0 L) : fixedStartBarrierExitSet L x ω (n + 1) = ∅ := by
  classical
  apply Finset.filter_eq_empty_iff.mpr
  intro u hu h
  have hlen := ((mem_generation (tree ω) (n + 1) u).mp hu).2
  have hroot := h.1 0 (by omega)
  exact hx (by simpa using hroot)

private theorem fixedStartBarrier_disjoint_image (A B : Finset Address) :
    Disjoint (A.image (List.cons 1)) (B.image (List.cons 2)) := by
  rw [Finset.disjoint_left]
  intro u hu hv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, _, h⟩ := Finset.mem_image.mp hv
  have heq := (List.cons.inj h).1
  omega

/-- The weighted count of first strict upper exits through depth `n`. -/
private def fixedStartBarrierExitCount (L : ℝ) (W : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ fixedStartBarrierExitSet L x ω k, W (position x ω u)

private theorem fixedStartBarrierExitCount_zero (L : ℝ) (W : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    fixedStartBarrierExitCount L W 0 x ω = if L < x then W x else 0 := by
  classical
  by_cases hx : L < x <;>
    simp [fixedStartBarrierExitCount, fixedStartBarrierExitSet, fixedStartBarrierExitPred, generation, Finset.filter_singleton, hx]

private theorem fixedStartBarrierExitCount_succ (L : ℝ) (W : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) (hbin : (ω []).1 = 2) :
    fixedStartBarrierExitCount L W (n + 1) x ω =
      (if L < x then W x else 0) +
        if x ∈ Icc 0 L then ∑ i : Fin 2,
          fixedStartBarrierExitCount L W n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
        else 0 := by
  unfold fixedStartBarrierExitCount
  rw [Finset.sum_range_succ']
  have hroot : (∑ u ∈ fixedStartBarrierExitSet L x ω 0, W (position x ω u)) =
      if L < x then W x else 0 := by
    simpa [fixedStartBarrierExitCount] using fixedStartBarrierExitCount_zero L W x ω
  rw [hroot, add_comm]
  by_cases hx : x ∈ Icc 0 L
  · have hnext (k : ℕ) :
        (∑ u ∈ fixedStartBarrierExitSet L x ω (k + 1), W (position x ω u)) =
        ∑ i : Fin 2, ∑ u ∈ fixedStartBarrierExitSet L (x + (ω []).2 i.val) (subfield ω (i.val + 1)) k,
          W (position (x + (ω []).2 i.val) (subfield ω (i.val + 1)) u) := by
      rw [fixedStartBarrierExitSet_succ L x ω k hbin hx, Finset.sum_union (fixedStartBarrier_disjoint_image _ _),
        Finset.sum_image (fun _ _ _ _ h => List.cons_injective h),
        Finset.sum_image (fun _ _ _ _ h => List.cons_injective h), Fin.sum_univ_two]
      rfl
    simp_rw [hnext]
    simp only [hx, ite_true]
    rw [Finset.sum_comm]
  · have hnext (k : ℕ) :
        (∑ u ∈ fixedStartBarrierExitSet L x ω (k + 1), W (position x ω u)) = 0 := by
      rw [fixedStartBarrierExitSet_succ_eq_empty L x ω k hx, Finset.sum_empty]
    simp only [hnext, Finset.sum_const_zero, add_zero, ite_eq_right hx]

private theorem fixedStartBarrierExitCount_mono (L : ℝ) (W : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    Monotone fun n => fixedStartBarrierExitCount L W n x ω := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

private theorem fixedStart_iSup_exitCount (L : ℝ) (W : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    (⨆ n, fixedStartBarrierExitCount L W n x ω) =
      ∑' n, ∑ u ∈ fixedStartBarrierExitSet L x ω n, W (position x ω u) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup (fun m => ∑ k ∈ Finset.range m,
    ∑ u ∈ fixedStartBarrierExitSet L x ω k, W (position x ω u)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp
  | succ n => exact le_iSup (fun n => fixedStartBarrierExitCount L W n x ω) n

private theorem fixedStart_measurableSet_mem_exitSet (L : ℝ) (k : ℕ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField | u ∈ fixedStartBarrierExitSet L p.1 p.2 k} := by
  classical
  have hgen : MeasurableSet {p : ℝ × ReproductionField | u ∈ generation (tree p.2) k} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation k).comp (measurable_tree.comp measurable_snd))
  have hpath : MeasurableSet {p : ℝ × ReproductionField |
      ∀ j < u.length, position p.1 p.2 (u.take j) ∈ Icc 0 L} := by
    rw [show {p : ℝ × ReproductionField |
        ∀ j < u.length, position p.1 p.2 (u.take j) ∈ Icc 0 L} =
        ⋂ j : Fin u.length, {p | position p.1 p.2 (u.take j.val) ∈ Icc 0 L} by
      ext p
      simp [Fin.forall_iff]]
    exact MeasurableSet.iInter fun j =>
      measurableSet_Icc.preimage (fixedStart_measurable_position_joint (u.take j.val))
  have hhit : MeasurableSet {p : ℝ × ReproductionField | L < position p.1 p.2 u} :=
    measurableSet_lt measurable_const (fixedStart_measurable_position_joint u)
  have hset : {p : ℝ × ReproductionField | u ∈ fixedStartBarrierExitSet L p.1 p.2 k} =
      {p : ℝ × ReproductionField | u ∈ generation (tree p.2) k} ∩
        ({p : ℝ × ReproductionField |
          ∀ j < u.length, position p.1 p.2 (u.take j) ∈ Icc 0 L} ∩
          {p : ℝ × ReproductionField | L < position p.1 p.2 u}) := by
    ext p
    simp only [fixedStartBarrierExitSet, fixedStartBarrierExitPred, Finset.mem_filter, mem_ofPred_eq, mem_inter_iff]
  rw [hset]
  exact hgen.inter (hpath.inter hhit)

private theorem fixedStart_measurable_exitCount (L : ℝ) (W : ℝ → ℝ≥0∞) (hW : Measurable W)
    (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => fixedStartBarrierExitCount L W n p.1 p.2) := by
  classical
  unfold fixedStartBarrierExitCount
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  have heq (p : ℝ × ReproductionField) :
      (∑ u ∈ fixedStartBarrierExitSet L p.1 p.2 k, W (position p.1 p.2 u)) =
        ∑' u : Address, if u ∈ fixedStartBarrierExitSet L p.1 p.2 k then W (position p.1 p.2 u) else 0 := by
    rw [tsum_eq_sum (s := fixedStartBarrierExitSet L p.1 p.2 k) (fun u hu => ite_eq_right hu)]
    exact Finset.sum_congr rfl fun u hu => (ite_eq_left hu).symm
  simp_rw [heq]
  exact Measurable.tsum fun u => Measurable.ite (fixedStart_measurableSet_mem_exitSet L k u)
    (hW.comp (fixedStart_measurable_position_joint u)) measurable_const

private theorem fixedStartBarrierExitCount_le (L : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity Rb) ≤ W z)
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField => fixedStartBarrierExitCount L W n p.1 p.2))
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, fixedStartBarrierExitCount L W n x ω ∂Pb) ≤ W x := by
  have hbase (x : ℝ) : (if L < x then W x else 0) ≤ W x := by
    split <;> simp
  induction n generalizing x with
  | zero =>
    simpa only [fixedStartBarrierExitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ Icc 0 L
    · have hnx : ¬ L < x := not_lt.mpr hx.2
      have hC : (fun ω => fixedStartBarrierExitCount L W (n + 1) x ω) =ᵐ[Pb] fun ω =>
          ∑ i : Fin 2, fixedStartBarrierExitCount L W n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [fixedStartBarrier_ae_binary] with ω hω
        simp [fixedStartBarrierExitCount_succ L W n x ω (hω []), hx, hnx]
      have hcs : (∫⁻ ω, ∑ i : Fin 2, fixedStartBarrierExitCount L W n (x + (ω []).2 i.val)
          (subfield ω (i.val + 1)) ∂Pb) =
          ∫⁻ r, ∑ i : Fin 2, (∫⁻ ω, fixedStartBarrierExitCount L W n (x + r.2 i.val) ω ∂Pb) ∂Rb :=
        lintegral_children_sum (C := fixedStartBarrierExitCount L W n) (hm n) x
      rw [lintegral_congr_ae hC, hcs]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ =>
        ih (x + r.2 i.val)).trans ?_
      have hFx : Measurable (fun u => W (x + u)) :=
        hW.comp (measurable_const.add measurable_id)
      have hr2 : (∫⁻ r, ∑ i : Fin 2, W (x + r.2 i.val) ∂Rb) = ∫⁻ u, W (x + u) ∂intensity Rb :=
        lintegral_root_two hFx
      rw [hr2]
      exact hstep x hx
    · have hC : (fun ω => fixedStartBarrierExitCount L W (n + 1) x ω) =ᵐ[Pb]
          fun _ => if L < x then W x else 0 := by
        filter_upwards [fixedStartBarrier_ae_binary] with ω hω
        simp [fixedStartBarrierExitCount_succ L W n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

private theorem fixedStartBarrierExitCount_sq_le (L : ℝ) {W F G : ℝ → ℝ≥0∞}
    (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField => fixedStartBarrierExitCount L W n p.1 p.2))
    (hF : Measurable F) (hG : Measurable G)
    (hmean : ∀ n z, (∫⁻ ω, fixedStartBarrierExitCount L W n z ω ∂Pb) ≤ F z)
    (hterm : ∀ z, L < z → W z ^ 2 ≤ G z)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, G (z + u) ∂intensity Rb) +
      2 * (∫⁻ r, F (z + r.2 0) * F (z + r.2 1) ∂Rb) ≤ G z)
    (n : ℕ) (x : ℝ) :
    (∫⁻ ω, fixedStartBarrierExitCount L W n x ω ^ 2 ∂Pb) ≤ G x := by
  have hbase (z : ℝ) : (if L < z then W z else 0) ^ 2 ≤ G z := by
    by_cases hz : L < z
    · simpa [hz] using hterm z hz
    · simp [hz]
  induction n generalizing x with
  | zero =>
    simpa only [fixedStartBarrierExitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ Icc 0 L
    · have hnx : ¬ L < x := not_lt.mpr hx.2
      have hC : (fun ω => fixedStartBarrierExitCount L W (n + 1) x ω ^ 2) =ᵐ[Pb] fun ω =>
          (fixedStartBarrierExitCount L W n (x + (ω []).2 0) (subfield ω 1) +
            fixedStartBarrierExitCount L W n (x + (ω []).2 1) (subfield ω 2)) ^ 2 := by
        filter_upwards [fixedStartBarrier_ae_binary] with ω hω
        simp [fixedStartBarrierExitCount_succ L W n x ω (hω []), hx, hnx, Fin.sum_univ_two]
      rw [lintegral_congr_ae hC]
      exact (lintegral_two_children_sq_le (C := fixedStartBarrierExitCount L W n) (hm n) hF hG
        (hmean n) ih x).trans (hstep x hx)
    · have hC : (fun ω => fixedStartBarrierExitCount L W (n + 1) x ω ^ 2) =ᵐ[Pb]
          fun _ => (if L < x then W x else 0) ^ 2 := by
        filter_upwards [fixedStartBarrier_ae_binary] with ω hω
        simp [fixedStartBarrierExitCount_succ L W n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

private theorem fixedStartBarrierExit_total_le {L : ℝ} (x : ℝ) {W : ℝ → ℝ≥0∞} (hW : Measurable W)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity Rb) ≤ W z) :
    (∫⁻ ω, ∑' n, ∑ u ∈ fixedStartBarrierExitSet L x ω n, W (position x ω u) ∂Pb) ≤ W x := by
  have hm := fixedStart_measurable_exitCount L W hW
  simp_rw [← fixedStart_iSup_exitCount]
  have hmx (n : ℕ) : Measurable (fixedStartBarrierExitCount L W n x) := by
    have hpair : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (hm n).comp hpair
  rw [lintegral_iSup hmx (fun _ _ hnm ω => fixedStartBarrierExitCount_mono L W x ω hnm)]
  exact iSup_le fun n => fixedStartBarrierExitCount_le L hW hstep hm n x

private theorem fixedStartBarrierExit_total_sq_le {L : ℝ} (x : ℝ) {W G : ℝ → ℝ≥0∞} (hW : Measurable W)
    (hG : Measurable G) (hstep₁ : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity Rb) ≤ W z)
    (hterm : ∀ z, L < z → W z ^ 2 ≤ G z)
    (hstep₂ : ∀ z ∈ Icc 0 L, (∫⁻ u, G (z + u) ∂intensity Rb) +
      2 * (∫⁻ r, W (z + r.2 0) * W (z + r.2 1) ∂Rb) ≤ G z) :
    (∫⁻ ω, (∑' n, ∑ u ∈ fixedStartBarrierExitSet L x ω n, W (position x ω u)) ^ 2 ∂Pb) ≤ G x := by
  have hm := fixedStart_measurable_exitCount L W hW
  have he (ω : ReproductionField) :
      (⨆ n, fixedStartBarrierExitCount L W n x ω) ^ 2 = ⨆ n, fixedStartBarrierExitCount L W n x ω ^ 2 := by
    let f := fun n => fixedStartBarrierExitCount L W n x ω
    have hmono : Monotone f := fixedStartBarrierExitCount_mono L W x ω
    change (⨆ n, f n) ^ 2 = ⨆ n, f n ^ 2
    simp only [pow_two, ENNReal.iSup_mul, ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun n => iSup_le fun m => ?_)
      (iSup_le fun n => (le_iSup (fun m => f m * f n) n).trans
        (le_iSup (fun k => ⨆ m, f m * f k) n))
    exact (mul_le_mul' (hmono (le_max_right n m)) (hmono (le_max_left n m))).trans
      (le_iSup (fun k => f k * f k) (max n m))
  simp_rw [← fixedStart_iSup_exitCount, he]
  have hmx (n : ℕ) : Measurable (fun ω => fixedStartBarrierExitCount L W n x ω ^ 2) := by
    have hpair : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    exact ((hm n).comp hpair).pow_const 2
  rw [lintegral_iSup hmx (fun _ _ hnm ω => pow_le_pow_left' (fixedStartBarrierExitCount_mono L W x ω hnm) 2)]
  exact iSup_le fun n => fixedStartBarrierExitCount_sq_le L hm hW hG
    (fun n z => fixedStartBarrierExitCount_le L hW hstep₁ hm n z) hterm hstep₂ n x

/-! ## Exact one-step computations -/

private theorem fixedStart_lintegral_expMeasure_exp {r t : ℝ} (hr : 0 < r) (ht : t < r) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (t * y)) ∂expMeasure r) =
      ENNReal.ofReal (r / (r - t)) := by
  let _ : IsProbabilityMeasure (expMeasure (r - t)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  have h := congrArg (fun ν : Measure ℝ => ν Set.univ)
    (BGW.Probability.exponential_weighted_law (a := r) (b := -t) hr (by linarith))
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
  simpa only [neg_mul, neg_neg, sub_eq_add_neg] using h

private theorem fixedStart_lintegral_clock {s t₀ t₁ : ℝ} (hs : s < 1)
    (h₀ : -t₀ < sharedShiftCriticalRate 2) (h₁ : -t₁ < sharedShiftCriticalRate 2) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (s * p.1 - t₀ * p.2.1 - t₁ * p.2.2))
      ∂(expMeasure (1 : ℝ)).prod
        ((expMeasure (sharedShiftCriticalRate 2)).prod
          (expMeasure (sharedShiftCriticalRate 2)))) =
      ENNReal.ofReal (1 / (1 - s) *
        (sharedShiftCriticalRate 2 / (sharedShiftCriticalRate 2 + t₀)) *
        (sharedShiftCriticalRate 2 / (sharedShiftCriticalRate 2 + t₁))) := by
  have hlam : 0 < sharedShiftCriticalRate 2 := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure (sharedShiftCriticalRate 2)) :=
    isProbabilityMeasure_expMeasure hlam
  have hpt : (fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (s * p.1 - t₀ * p.2.1 - t₁ * p.2.2))) = fun p =>
      ENNReal.ofReal (Real.exp (s * p.1)) * (ENNReal.ofReal (Real.exp (-t₀ * p.2.1)) *
        ENNReal.ofReal (Real.exp (-t₁ * p.2.2))) := by
    funext p
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  have hE : AEMeasurable (fun e : ℝ => ENNReal.ofReal (Real.exp (s * e)))
      (expMeasure 1) := by fun_prop
  have hI₀ : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-t₀ * y)))
      (expMeasure (sharedShiftCriticalRate 2)) := by fun_prop
  have hI₁ : AEMeasurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-t₁ * y)))
      (expMeasure (sharedShiftCriticalRate 2)) := by fun_prop
  have hpair : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-t₀ * p.1)) *
      ENNReal.ofReal (Real.exp (-t₁ * p.2)))
      ((expMeasure (sharedShiftCriticalRate 2)).prod (expMeasure (sharedShiftCriticalRate 2))) := by
    fun_prop
  rw [hpt, lintegral_prod_mul hE hpair, lintegral_prod_mul hI₀ hI₁,
    fixedStart_lintegral_expMeasure_exp zero_lt_one hs,
    fixedStart_lintegral_expMeasure_exp hlam (by linarith),
    fixedStart_lintegral_expMeasure_exp hlam (by linarith),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by
      have : 0 < 1 - s := by linarith
      positivity)]
  congr 1
  rw [sub_neg_eq_add, sub_neg_eq_add, mul_assoc]

private theorem fixedStart_rho_eq : ρ = Real.sqrt 2 - 1 := criticalBinaryTilt_eq

private theorem fixedStart_rate_eq : sharedShiftCriticalRate 2 = 3 - 2 * Real.sqrt 2 := rate_eq

/-- The shared-clock identity `E e^{ρ (X₀ + X₁)} = 1 / 2`. -/
private theorem fixedStart_lintegral_pair :
    (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * (r.2 0 + r.2 1))) ∂Rb) = ENNReal.ofReal (1 / 2) := by
  have hf : Measurable (fun d : ℝ × ℝ => ENNReal.ofReal (Real.exp (ρ * (d.1 + d.2)))) := by
    fun_prop
  have h := lintegral_root_clocks hf
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hfun : (fun p : ℝ × (ℝ × ℝ) =>
      ENNReal.ofReal (Real.exp (ρ * ((p.1 - p.2.1) + (p.1 - p.2.2))))) = fun p =>
      ENNReal.ofReal (Real.exp ((2 * ρ) * p.1 - ρ * p.2.1 - ρ * p.2.2)) := by
    funext p
    congr 2
    ring
  refine h.trans ?_
  simp only [] at hfun ⊢
  rw [hfun, fixedStart_lintegral_clock (by rw [fixedStart_rho_eq]; linarith)
    (by rw [fixedStart_rate_eq, fixedStart_rho_eq]; linarith)
    (by rw [fixedStart_rate_eq, fixedStart_rho_eq]; linarith)]
  congr 1
  rw [fixedStart_rate_eq, fixedStart_rho_eq]
  have h1 : (1 - 2 * (Real.sqrt 2 - 1)) ≠ 0 := by linarith
  have h2 : (3 - 2 * Real.sqrt 2 + (Real.sqrt 2 - 1)) ≠ 0 := by linarith
  field_simp
  nlinarith

/-- The exact intensity moment `∫ e^{2 ρ u} d intensity = 2`. -/
private theorem fixedStart_lintegral_intensity_two_rho :
    (∫⁻ u, ENNReal.ofReal (Real.exp (2 * ρ * u)) ∂intensity Rb) = 2 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs1 : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hg : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (2 * ρ * u))) := by fun_prop
  have hroot : (∫⁻ r, ∑ i : Fin 2, ENNReal.ofReal (Real.exp (2 * ρ * r.2 i.val)) ∂Rb) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (2 * ρ * u)) ∂intensity Rb := lintegral_root_two hg
  have hval (t₀ t₁ : ℝ) (ht : (t₀ = 2 * ρ ∧ t₁ = 0) ∨ (t₀ = 0 ∧ t₁ = 2 * ρ)) :
      (∫⁻ p, ENNReal.ofReal (Real.exp ((2 * ρ) * p.1 - t₀ * p.2.1 - t₁ * p.2.2))
        ∂(expMeasure (1 : ℝ)).prod
          ((expMeasure (sharedShiftCriticalRate 2)).prod
            (expMeasure (sharedShiftCriticalRate 2)))) = 1 := by
    have hρ := fixedStart_rho_eq
    have hr := fixedStart_rate_eq
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fixedStart_lintegral_clock (by rw [hρ]; linarith) (by rw [hr, hρ]; linarith)
        (by rw [hr]; linarith), ← ENNReal.ofReal_one]
      congr 1
      rw [hr, hρ]
      have h1 : (1 - 2 * (Real.sqrt 2 - 1)) ≠ 0 := by linarith
      have h2 : (3 - 2 * Real.sqrt 2 + 2 * (Real.sqrt 2 - 1)) ≠ 0 := by linarith
      have h3 : (3 - 2 * Real.sqrt 2 + 0) ≠ 0 := by linarith
      field_simp
      ring
    · rw [fixedStart_lintegral_clock (by rw [hρ]; linarith) (by rw [hr]; linarith)
        (by rw [hr, hρ]; linarith), ← ENNReal.ofReal_one]
      congr 1
      rw [hr, hρ]
      have h1 : (1 - 2 * (Real.sqrt 2 - 1)) ≠ 0 := by linarith
      have h2 : (3 - 2 * Real.sqrt 2 + 2 * (Real.sqrt 2 - 1)) ≠ 0 := by linarith
      have h3 : (3 - 2 * Real.sqrt 2 + 0) ≠ 0 := by linarith
      field_simp
      ring
  have hm₀ : Measurable (fun d : ℝ × ℝ => ENNReal.ofReal (Real.exp (2 * ρ * d.1))) := by
    fun_prop
  have hm₁ : Measurable (fun d : ℝ × ℝ => ENNReal.ofReal (Real.exp (2 * ρ * d.2))) := by
    fun_prop
  have hf₀ : (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (Real.exp (2 * ρ * (p.1 - p.2.1)))) =
      fun p => ENNReal.ofReal (Real.exp ((2 * ρ) * p.1 - (2 * ρ) * p.2.1 - 0 * p.2.2)) := by
    funext p
    congr 2
    ring
  have hf₁ : (fun p : ℝ × (ℝ × ℝ) => ENNReal.ofReal (Real.exp (2 * ρ * (p.1 - p.2.2)))) =
      fun p => ENNReal.ofReal (Real.exp ((2 * ρ) * p.1 - 0 * p.2.1 - (2 * ρ) * p.2.2)) := by
    funext p
    congr 2
    ring
  have h₀ : (∫⁻ r, ENNReal.ofReal (Real.exp (2 * ρ * r.2 0)) ∂Rb) = 1 := by
    have h := lintegral_root_clocks hm₀
    simp only [] at h
    rw [hf₀, hval _ _ (Or.inl ⟨rfl, rfl⟩)] at h
    exact h
  have h₁ : (∫⁻ r, ENNReal.ofReal (Real.exp (2 * ρ * r.2 1)) ∂Rb) = 1 := by
    have h := lintegral_root_clocks hm₁
    simp only [] at h
    rw [hf₁, hval _ _ (Or.inr ⟨rfl, rfl⟩)] at h
    exact h
  rw [← hroot]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  rw [lintegral_add_left (by fun_prop)]
  rw [h₀, h₁]
  norm_num

/-- One step of the tilted exponential weight: `∫ e^{ρ (b + u)} d intensity = e^{ρ b}`. -/
private theorem fixedStart_lintegral_intensity_rho (b : ℝ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (b + u))) ∂intensity Rb) =
      ENNReal.ofReal (Real.exp (ρ * b)) := by
  have hQ : IsProbabilityMeasure Q := criticalBinaryStepLaw_probability
  have h := lintegral_tilted_step b (g := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_const, measure_univ] at h
  exact h

/-! ## The second-moment supersolution -/

private theorem fixedStart_rho_lt_a : ρ < a := by
  rw [a_eq]
  linarith [rho_lt_half]

private theorem fixedStartBarrier_c_eq : a / (a - ρ) = 2 + Real.sqrt 2 := by
  rw [a_eq, fixedStart_rho_eq]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hne : 1 - (Real.sqrt 2 - 1) - (Real.sqrt 2 - 1) ≠ 0 := by linarith
  field_simp
  nlinarith

/-- The residual of the tilted Laplace step at rate `ρ`:
`∫_{u > t} e^{ρ (u - t)} dQ = a / (a - ρ) · Q(t, ∞)`. -/
private theorem fixedStart_lintegral_rhoResidual {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (Real.exp (ρ * (u - t))) ∂Q) =
      ENNReal.ofReal (a / (a - ρ)) * Q (Ioi t) := by
  have ha : 0 < a := a_pos
  have hρa : 0 < a - ρ := sub_pos.mpr fixedStart_rho_lt_a
  rw [Q_Ioi ht, Q_eq_density, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have he : (fun u : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
      ENNReal.ofReal (Real.exp (ρ * (u - t)))) =ᵐ[volume.restrict (Ioi t)]
      (fun u => ENNReal.ofReal
        ((a / 2 * Real.exp (-ρ * t)) * Real.exp (-(a - ρ) * u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [abs_of_nonneg (ht.trans hu.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a - ρ) < 0),
    ← ENNReal.ofReal_mul (by positivity)]
  · congr 1
    rw [neg_div_neg_eq]
    have hexp : Real.exp (-a * t) = Real.exp (-ρ * t) * Real.exp (-(a - ρ) * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    field_simp
  · exact (integrableOn_exp_mul_Ioi (by linarith : -(a - ρ) < 0) t).const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- The second-moment harmonic weight: `e^{ρ (z - L)}` times `a / (a - ρ)` times the
upper-exit probability inside the interval, and times `e^{ρ (z - L)}` above it. -/
private def fixedStartBarrierSecondWeight (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * (z - L))) *
    ((Icc 0 L).indicator (fun y => ENNReal.ofReal (a / (a - ρ)) *
        ENNReal.ofReal (upperProfile L y)) z +
      (Ioi L).indicator (fun y => ENNReal.ofReal (Real.exp (ρ * (y - L)))) z)

private theorem measurable_fixedStartSecondWeight (L : ℝ) : Measurable (fixedStartBarrierSecondWeight L) := by
  unfold fixedStartBarrierSecondWeight upperProfile
  exact (by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (ρ * (y - L))))).mul
    (((by fun_prop : Measurable (fun y : ℝ => ENNReal.ofReal (a / (a - ρ)) *
      ENNReal.ofReal ((1 + a * y) / (2 + a * L)))).indicator measurableSet_Icc).add
      ((by fun_prop : Measurable (fun y : ℝ =>
        ENNReal.ofReal (Real.exp (ρ * (y - L))))).indicator measurableSet_Ioi))

private theorem fixedStartBarrierSecondWeight_step {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, fixedStartBarrierSecondWeight L (z + u) ∂intensity Rb) ≤ fixedStartBarrierSecondWeight L z := by
  let f (u : ℝ) := (Icc 0 L).indicator (fun y => ENNReal.ofReal (upperProfile L y)) (z + u)
  have hf : Measurable f :=
    ((by unfold upperProfile; fun_prop : Measurable (fun y =>
      ENNReal.ofReal (upperProfile L y))).indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  have ht : 0 ≤ L - z := sub_nonneg.mpr hz.2
  have hW (u : ℝ) : fixedStartBarrierSecondWeight L (z + u) =
      ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
        (ENNReal.ofReal (a / (a - ρ)) * f u + (Ioi (L - z)).indicator
          (fun v => ENNReal.ofReal (Real.exp (ρ * (v - (L - z))))) u) := by
    have hroot : z + u - L = (z - L) + u := by ring
    have hupper : z + u ∈ Ioi L ↔ u ∈ Ioi (L - z) := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    simp [fixedStartBarrierSecondWeight, f, hroot, indicator_apply, hupper, mul_ite,
      show (z - L) + u = u - (L - z) by ring]
  have hB (u : ℝ) : upperBoundary L (z + u) = f u + (Ioi (L - z)).indicator 1 u := by
    by_cases hb : z + u ∈ Icc 0 L
    · have ht' : u ∉ Ioi (L - z) := fun h => by
        have hu : L - z < u := h
        linarith [hb.2]
      simp [f, upperBoundary, hb, ht']
    · have hiff : L - z < u ↔ L < z + u := by constructor <;> intro h <;> linarith
      dsimp only [f]
      rw [upperBoundary, ite_eq_right hb, indicator_of_notMem hb, zero_add]
      simp [indicator_apply, hiff]
  let g := (Ioi (L - z)).indicator
    (fun u => ENNReal.ofReal (Real.exp (ρ * (u - (L - z)))))
  have hg : Measurable g :=
    (by fun_prop : Measurable (fun u =>
      ENNReal.ofReal (Real.exp (ρ * (u - (L - z)))))).indicator measurableSet_Ioi
  simp_rw [hW]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
      (ENNReal.ofReal (a / (a - ρ)) * f u + g u) ∂intensity Rb) ≤ _
  have hfc : Measurable (fun u => ENNReal.ofReal (a / (a - ρ)) * f u) :=
    measurable_const.mul hf
  have hts : (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
      (ENNReal.ofReal (a / (a - ρ)) * f u + g u) ∂intensity Rb) =
      ENNReal.ofReal (Real.exp (ρ * (z - L))) *
        ∫⁻ u, ENNReal.ofReal (a / (a - ρ)) * f u + g u ∂Q :=
    lintegral_tilted_step (z - L) (g := fun u => ENNReal.ofReal (a / (a - ρ)) * f u + g u)
      (hfc.add hg)
  rw [hts, lintegral_add_left hfc, lintegral_const_mul _ hf]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_Ioi, fixedStart_lintegral_rhoResidual ht, ← mul_add,
    ← lintegral_indicator_one (μ := Q) measurableSet_Ioi, ← lintegral_add_left hf]
  simp_rw [← hB]
  rw [lintegral_upperBoundary hz]
  have hnot : z ∉ Ioi L := not_lt.mpr hz.2
  simp only [fixedStartBarrierSecondWeight, indicator_of_mem hz, indicator_of_notMem hnot, add_zero,
    le_refl]

/-- The real form of the second-moment harmonic weight. -/
private def fixedStartBarrierSecondProfile (L y : ℝ) : ℝ :=
  Real.exp (ρ * (y - L)) * (if y ∈ Icc 0 L then a / (a - ρ) * upperProfile L y
    else if L < y then Real.exp (ρ * (y - L)) else 0)

private theorem fixedStart_upperProfile_nonneg {L y : ℝ} (hy : y ∈ Icc 0 L) :
    0 ≤ upperProfile L y := by
  have ha := a_pos
  have hL : 0 ≤ L := hy.1.trans hy.2
  have := hy.1
  unfold upperProfile
  positivity

private theorem fixedStartBarrier_c_nonneg : 0 ≤ a / (a - ρ) :=
  div_nonneg a_pos.le (sub_pos.mpr fixedStart_rho_lt_a).le

private theorem fixedStartBarrierSecondProfile_nonneg (L y : ℝ) : 0 ≤ fixedStartBarrierSecondProfile L y := by
  unfold fixedStartBarrierSecondProfile
  refine mul_nonneg (Real.exp_nonneg _) ?_
  split_ifs with h₁ h₂
  · exact mul_nonneg fixedStartBarrier_c_nonneg (fixedStart_upperProfile_nonneg h₁)
  · exact Real.exp_nonneg _
  · exact le_rfl

private theorem fixedStartBarrierSecondWeight_eq (L y : ℝ) :
    fixedStartBarrierSecondWeight L y = ENNReal.ofReal (fixedStartBarrierSecondProfile L y) := by
  by_cases hy : y ∈ Icc 0 L
  · have hn : y ∉ Ioi L := not_lt.mpr hy.2
    simp only [fixedStartBarrierSecondWeight, fixedStartBarrierSecondProfile, indicator_of_mem hy,
      indicator_of_notMem hn, add_zero, ite_eq_left hy]
    rw [← ENNReal.ofReal_mul fixedStartBarrier_c_nonneg, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · by_cases hy' : L < y
    · have hm : y ∈ Ioi L := hy'
      simp only [fixedStartBarrierSecondWeight, fixedStartBarrierSecondProfile, indicator_of_notMem hy,
        indicator_of_mem hm, zero_add, ite_eq_right hy, ite_eq_left hy']
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · have hm : y ∉ Ioi L := hy'
      simp [fixedStartBarrierSecondWeight, fixedStartBarrierSecondProfile, hy, hy']

private theorem measurable_fixedStartSecondProfile (L : ℝ) : Measurable (fixedStartBarrierSecondProfile L) := by
  unfold fixedStartBarrierSecondProfile upperProfile
  exact (by fun_prop : Measurable fun y : ℝ => Real.exp (ρ * (y - L))).mul
    (Measurable.ite measurableSet_Icc (by fun_prop)
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
        measurable_const))

/-- The second-moment supersolution `G = 2 W₂ + e^{ρ y - 2 ρ L} - e^{2 ρ (y - L)}`. -/
private def fixedStartBarrierSqProfile (L y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * fixedStartBarrierSecondProfile L y + Real.exp (ρ * y - 2 * ρ * L) -
    Real.exp (2 * ρ * (y - L)))

private theorem measurable_fixedStartSqProfile (L : ℝ) : Measurable (fixedStartBarrierSqProfile L) := by
  unfold fixedStartBarrierSqProfile
  exact (((measurable_const.mul (measurable_fixedStartSecondProfile L)).add
    (by fun_prop)).sub (by fun_prop)).ennreal_ofReal

/-- Inside the interval, `e^{ρ (y - L)} ≤ a / (a - ρ) · (1 + a y) / (2 + a L)`. -/
private theorem fixedStartBarrier_exp_le_profile {L y : ℝ} (hy : y ∈ Icc 0 L) :
    Real.exp (ρ * (y - L)) ≤ a / (a - ρ) * upperProfile L y := by
  have ha := a_pos
  have hρ := rho_pos
  have hy0 := hy.1
  have hyL := hy.2
  have hc : 2 ≤ a / (a - ρ) := by rw [fixedStartBarrier_c_eq]; linarith [Real.sqrt_nonneg 2]
  have ha2 : a ≤ 2 * ρ := by
    rw [a_eq, fixedStart_rho_eq]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hE : Real.exp (ρ * (y - L)) * (1 + ρ * (L - y)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (ρ * (L - y))
    have h2 : Real.exp (ρ * (y - L)) * Real.exp (ρ * (L - y)) = 1 := by
      rw [← Real.exp_add]
      simp [show ρ * (y - L) + ρ * (L - y) = 0 by ring]
    nlinarith [Real.exp_pos (ρ * (y - L))]
  have hD : 0 < 2 + a * L := by nlinarith
  have hkey : 2 + a * L ≤ 2 * (1 + a * y) * (1 + ρ * (L - y)) := by
    have h3 : 0 ≤ a * ρ * y * (L - y) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg ha.le hρ.le) hy0) (sub_nonneg.mpr hyL)
      linarith
    nlinarith
  have hE0 := Real.exp_pos (ρ * (y - L))
  have hle : Real.exp (ρ * (y - L)) * (2 + a * L) ≤ 2 * (1 + a * y) := by
    calc Real.exp (ρ * (y - L)) * (2 + a * L)
        ≤ Real.exp (ρ * (y - L)) * (2 * (1 + a * y) * (1 + ρ * (L - y))) :=
          mul_le_mul_of_nonneg_left hkey hE0.le
      _ = 2 * (1 + a * y) * (Real.exp (ρ * (y - L)) * (1 + ρ * (L - y))) := by ring
      _ ≤ 2 * (1 + a * y) * 1 := by
          apply mul_le_mul_of_nonneg_left hE
          nlinarith
      _ = 2 * (1 + a * y) := mul_one _
  unfold upperProfile
  calc Real.exp (ρ * (y - L)) ≤ 2 * ((1 + a * y) / (2 + a * L)) := by
        rw [mul_div_assoc', le_div_iff₀ hD]
        exact hle
    _ ≤ a / (a - ρ) * ((1 + a * y) / (2 + a * L)) := by
        apply mul_le_mul_of_nonneg_right hc
        positivity

private theorem fixedStartBarrierSqProfile_arg_nonneg (L y : ℝ) :
    0 ≤ 2 * fixedStartBarrierSecondProfile L y + Real.exp (ρ * y - 2 * ρ * L) -
      Real.exp (2 * ρ * (y - L)) := by
  have he1 := Real.exp_pos (ρ * y - 2 * ρ * L)
  have hsq : Real.exp (2 * ρ * (y - L)) = Real.exp (ρ * (y - L)) * Real.exp (ρ * (y - L)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold fixedStartBarrierSecondProfile
  split_ifs with h₁ h₂
  · have hk := fixedStartBarrier_exp_le_profile h₁
    have hE := Real.exp_pos (ρ * (y - L))
    have : Real.exp (ρ * (y - L)) * Real.exp (ρ * (y - L)) ≤
        Real.exp (ρ * (y - L)) * (a / (a - ρ) * upperProfile L y) :=
      mul_le_mul_of_nonneg_left hk hE.le
    nlinarith
  · rw [hsq]
    nlinarith [Real.exp_pos (ρ * (y - L))]
  · have hy : y < 0 := by
      by_contra hy
      exact h₁ ⟨not_lt.mp hy, not_lt.mp h₂⟩
    have hle : Real.exp (2 * ρ * (y - L)) ≤ Real.exp (ρ * y - 2 * ρ * L) := by
      apply Real.exp_le_exp.mpr
      nlinarith [rho_pos]
    linarith

private theorem fixedStartBarrierSqProfile_add (L y : ℝ) :
    fixedStartBarrierSqProfile L y + ENNReal.ofReal (Real.exp (2 * ρ * (y - L))) =
      2 * fixedStartBarrierSecondWeight L y + ENNReal.ofReal (Real.exp (ρ * y - 2 * ρ * L)) := by
  rw [fixedStartBarrierSqProfile, ← ENNReal.ofReal_add (fixedStartBarrierSqProfile_arg_nonneg L y) (Real.exp_nonneg _),
    fixedStartBarrierSecondWeight_eq, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (fixedStartBarrierSecondProfile_nonneg L y))
      (Real.exp_nonneg _)]
  congr 1
  ring

private theorem fixedStart_upperBoundary_le_one (L y : ℝ) : upperBoundary L y ≤ 1 := by
  unfold upperBoundary
  split_ifs with h₁ h₂
  · rw [ENNReal.ofReal_le_one]
    have ha := a_pos
    have hL : 0 ≤ L := h₁.1.trans h₁.2
    unfold upperProfile
    rw [div_le_one (by positivity)]
    nlinarith [h₁.2]
  · exact le_rfl
  · exact zero_le_one

private theorem fixedStart_upperWeight_le_exp (L y : ℝ) :
    upperWeight L y ≤ ENNReal.ofReal (Real.exp (ρ * (y - L))) := by
  unfold upperWeight
  calc ENNReal.ofReal (Real.exp (ρ * (y - L))) * upperBoundary L y
      ≤ ENNReal.ofReal (Real.exp (ρ * (y - L))) * 1 :=
        mul_le_mul' le_rfl (fixedStart_upperBoundary_le_one L y)
    _ = _ := mul_one _

private theorem fixedStart_upperWeight_of_exit {L y : ℝ} (hy : L < y) :
    upperWeight L y = ENNReal.ofReal (Real.exp (ρ * (y - L))) := by
  have hn : y ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hy
  simp [upperWeight, upperBoundary, hn, hy]

private theorem fixedStartBarrierSqProfile_step {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) +
      2 * (∫⁻ r, upperWeight L (z + r.2 0) * upperWeight L (z + r.2 1) ∂Rb) ≤
        fixedStartBarrierSqProfile L z := by
  set e2 := ENNReal.ofReal (Real.exp (2 * ρ * (z - L))) with he2_def
  have he2 : e2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpair : 2 * (∫⁻ r, upperWeight L (z + r.2 0) * upperWeight L (z + r.2 1) ∂Rb) ≤ e2 := by
    have h1 : (∫⁻ r, upperWeight L (z + r.2 0) * upperWeight L (z + r.2 1) ∂Rb) ≤
        ∫⁻ r, e2 * ENNReal.ofReal (Real.exp (ρ * (r.2 0 + r.2 1))) ∂Rb := by
      apply lintegral_mono
      intro r
      dsimp only
      refine (mul_le_mul' (fixedStart_upperWeight_le_exp L _)
        (fixedStart_upperWeight_le_exp L _)).trans (le_of_eq ?_)
      rw [he2_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [lintegral_const_mul _ (by fun_prop), fixedStart_lintegral_pair] at h1
    calc 2 * (∫⁻ r, upperWeight L (z + r.2 0) * upperWeight L (z + r.2 1) ∂Rb)
        ≤ 2 * (e2 * ENNReal.ofReal (1 / 2)) := mul_le_mul' le_rfl h1
      _ = e2 := by
        rw [mul_comm e2, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  have hGm : Measurable (fun u => fixedStartBarrierSqProfile L (z + u)) :=
    (measurable_fixedStartSqProfile L).comp (measurable_const.add measurable_id)
  have h2 : (∫⁻ u, ENNReal.ofReal (Real.exp (2 * ρ * (z + u - L))) ∂intensity Rb) = 2 * e2 := by
    have hfun : (fun u => ENNReal.ofReal (Real.exp (2 * ρ * (z + u - L)))) =
        fun u => e2 * ENNReal.ofReal (Real.exp (2 * ρ * u)) := by
      funext u
      rw [he2_def, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring
    rw [hfun, lintegral_const_mul _ (by fun_prop), fixedStart_lintegral_intensity_two_rho, mul_comm]
  have h1 : (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * (z + u) - 2 * ρ * L)) ∂intensity Rb) =
      ENNReal.ofReal (Real.exp (ρ * z - 2 * ρ * L)) := by
    have hfun : (fun u => ENNReal.ofReal (Real.exp (ρ * (z + u) - 2 * ρ * L))) =
        fun u => ENNReal.ofReal (Real.exp (ρ * ((z - 2 * L) + u))) := by
      funext u
      congr 2
      ring
    rw [hfun, fixedStart_lintegral_intensity_rho]
    congr 2
    ring
  have hsum : (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) + 2 * e2 =
      ∫⁻ u, (2 * fixedStartBarrierSecondWeight L (z + u) +
        ENNReal.ofReal (Real.exp (ρ * (z + u) - 2 * ρ * L))) ∂intensity Rb := by
    rw [← h2, ← lintegral_add_left hGm]
    exact lintegral_congr fun u => fixedStartBarrierSqProfile_add L (z + u)
  have hW2 : Measurable (fun u => fixedStartBarrierSecondWeight L (z + u)) :=
    (measurable_fixedStartSecondWeight L).comp (measurable_const.add measurable_id)
  have hint : (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) + 2 * e2 ≤
      fixedStartBarrierSqProfile L z + e2 := by
    rw [hsum, lintegral_add_left (hW2.const_mul 2), lintegral_const_mul _ hW2, h1,
      fixedStartBarrierSqProfile_add L z]
    gcongr
    exact fixedStartBarrierSecondWeight_step hz
  apply ENNReal.le_of_add_le_add_right he2
  calc (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) +
        2 * (∫⁻ r, upperWeight L (z + r.2 0) * upperWeight L (z + r.2 1) ∂Rb) + e2
      ≤ (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) + e2 + e2 := by gcongr
    _ = (∫⁻ u, fixedStartBarrierSqProfile L (z + u) ∂intensity Rb) + 2 * e2 := by rw [add_assoc, ← two_mul]
    _ ≤ fixedStartBarrierSqProfile L z + e2 := hint

end CriticalProgenyMoments

open CriticalProgenyMoments in
private theorem fixedStartBarrier_exitWeight_eq_tsum (L x : ℝ) (ω : ReproductionField) :
    exitWeight L x ω =
      ∑' n, ∑ u ∈ fixedStartBarrierExitSet L x ω n, upperWeight L (position x ω u) := by
  classical
  unfold fixedStartBarrierExitSet
  rw [tsum_sum_filter_generation_eq_tsum_present]
  unfold exitWeight
  congr 1
  funext u
  by_cases h : ω ∈ upperExitEvent L x u
  · have h' : Present (tree ω) u ∧ fixedStartBarrierExitPred L x ω u := h
    rw [exitConfig, ite_eq_left h, ite_eq_left h', fixedStart_upperWeight_of_exit h.2.2]
    rfl
  · have h' : ¬(Present (tree ω) u ∧ fixedStartBarrierExitPred L x ω u) := h
    rw [exitConfig, ite_eq_right h, ite_eq_right h', ENNReal.ofReal_zero]

/-- First moment of the exit weight: for `0 ≤ x ≤ L`,
`E_x W_L ≤ e^{ρ (x - L)} (1 + a x) / (2 + a L)` with `a = 1 - ρ`. The bound is the supersolution
`e^{ρ (z - L)} P_z(upper exit)` of the binary first-moment recursion. -/
theorem lintegral_exitWeight_le {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∫⁻ ω, exitWeight L x ω ∂fieldLaw sharedShiftCriticalBinaryLaw ≤
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * (x - L)) *
        (1 + (1 - criticalBinaryTilt) * x) / (2 + (1 - criticalBinaryTilt) * L)) := by
  simp_rw [fixedStartBarrier_exitWeight_eq_tsum]
  refine (CriticalProgenyMoments.fixedStartBarrierExit_total_le x
    (CriticalProgenyMoments.measurable_upperWeight L)
    (fun z hz => CriticalProgenyMoments.upperWeight_step hz)).trans (le_of_eq ?_)
  have hxI : x ∈ Icc 0 L := ⟨hx, hxL⟩
  have hρ : criticalBinaryTilt = CriticalProgenyMoments.ρ := rfl
  rw [hρ, ← CriticalProgenyMoments.a_eq]
  simp only [CriticalProgenyMoments.upperWeight, CriticalProgenyMoments.upperBoundary,
    ite_eq_left hxI, CriticalProgenyMoments.upperProfile]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_div_assoc]

/-- Uniform second moment of the exit weight in the critical binary model: for `0 ≤ x ≤ L`,
`E_x W_L² ≤ 2 (2 + √2) e^{ρ (x - L)} (1 + a x) / (2 + a L) + e^{ρ x - 2 ρ L}` with
`a = 1 - ρ`. The proof is a supersolution of the binary second-moment recursion; the sibling
pair term is controlled by the shared-clock identity `2 E e^{ρ (X₀ + X₁)} = 1`. -/
theorem lintegral_exitWeight_sq_le {L x : ℝ} (hx : 0 ≤ x) (hxL : x ≤ L) :
    ∫⁻ ω, exitWeight L x ω ^ 2 ∂fieldLaw sharedShiftCriticalBinaryLaw ≤
      ENNReal.ofReal (2 * (2 + Real.sqrt 2) * Real.exp (criticalBinaryTilt * (x - L)) *
        (1 + (1 - criticalBinaryTilt) * x) / (2 + (1 - criticalBinaryTilt) * L) +
          Real.exp (criticalBinaryTilt * x - 2 * criticalBinaryTilt * L)) := by
  simp_rw [fixedStartBarrier_exitWeight_eq_tsum]
  refine (CriticalProgenyMoments.fixedStartBarrierExit_total_sq_le x
    (CriticalProgenyMoments.measurable_upperWeight L)
    (CriticalProgenyMoments.measurable_fixedStartSqProfile L)
    (fun z hz => CriticalProgenyMoments.upperWeight_step hz) (fun z hz => ?_)
    (fun z hz => CriticalProgenyMoments.fixedStartBarrierSqProfile_step hz)).trans ?_
  · rw [CriticalProgenyMoments.fixedStart_upperWeight_of_exit hz, ← ENNReal.ofReal_pow
      (Real.exp_nonneg _), CriticalProgenyMoments.fixedStartBarrierSqProfile]
    apply ENNReal.ofReal_le_ofReal
    have hn : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
    have hsq : Real.exp (2 * CriticalProgenyMoments.ρ * (z - L)) =
        Real.exp (CriticalProgenyMoments.ρ * (z - L)) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    simp only [CriticalProgenyMoments.fixedStartBarrierSecondProfile, ite_eq_right hn, ite_eq_left hz]
    rw [hsq]
    nlinarith [Real.exp_pos (CriticalProgenyMoments.ρ * z - 2 * CriticalProgenyMoments.ρ * L)]
  · have hxI : x ∈ Icc 0 L := ⟨hx, hxL⟩
    have hρ : criticalBinaryTilt = CriticalProgenyMoments.ρ := rfl
    rw [CriticalProgenyMoments.fixedStartBarrierSqProfile]
    apply ENNReal.ofReal_le_ofReal
    simp only [CriticalProgenyMoments.fixedStartBarrierSecondProfile, ite_eq_left hxI,
      CriticalProgenyMoments.fixedStartBarrier_c_eq, CriticalProgenyMoments.upperProfile]
    rw [hρ, ← CriticalProgenyMoments.a_eq]
    have he := Real.exp_pos (2 * CriticalProgenyMoments.ρ * (x - L))
    have hring : 2 * (Real.exp (CriticalProgenyMoments.ρ * (x - L)) * ((2 + Real.sqrt 2) *
        ((1 + CriticalProgenyMoments.a * x) / (2 + CriticalProgenyMoments.a * L)))) =
        2 * (2 + Real.sqrt 2) * Real.exp (CriticalProgenyMoments.ρ * (x - L)) *
          (1 + CriticalProgenyMoments.a * x) / (2 + CriticalProgenyMoments.a * L) := by ring
    linarith

end BGW.BranchingRandomWalk
