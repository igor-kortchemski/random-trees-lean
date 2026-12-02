/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxUpper

/-!
# Private weighted upper-exit induction

A one-step upper bound controls the expected terminal weight on first strict upper exits.
The exponential residual of the tilted Laplace step supplies the higher terminal weight.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

local notation "R" => sharedShiftCriticalBinaryLawAux

private def weightedUpperExitCount
    (L : ℝ) (W : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ testedGeneration ω
    (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) k,
      W (position x ω u)

private theorem weightedUpperExitCount_zero
    (L : ℝ) (W : ℝ → ℝ≥0∞) (x : ℝ) (ω : ReproductionField) :
    weightedUpperExitCount L W 0 x ω = if L < x then W x else 0 := by
  by_cases hx : L < x <;>
    simp [weightedUpperExitCount, testedGeneration, generation, ExitAt, Finset.filter_singleton, hx]

private theorem upper_testedGeneration_succ_set (ω : ReproductionField) (n : ℕ)
    (hbin : (ω []).1 = 2) (test : Address → Prop) :
    testedGeneration ω test (n + 1) =
      (testedGeneration (subfield ω 1) (fun u => test (1 :: u)) n).image (List.cons 1) ∪
      (testedGeneration (subfield ω 2) (fun u => test (2 :: u)) n).image (List.cons 2) := by
  have h₁ := child_tree_eq ω (j := 1) (by simp [hbin])
  have h₂ := child_tree_eq ω (j := 2) (by simp [hbin])
  have hgen : generation (tree ω) (n + 1) =
      (generation (tree (subfield ω 1)) n).image (List.cons 1) ∪
      (generation (tree (subfield ω 2)) n).image (List.cons 2) := by
    simp [generation, degree_tree, hbin, Finset.range_add_one, Finset.biUnion_insert,
      h₁, h₂, Finset.union_comm]
  unfold testedGeneration
  rw [hgen]
  simp [Finset.filter_union, Finset.filter_image]

private theorem weightedUpperExitCount_succ (L : ℝ) (W : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) (hbin : (ω []).1 = 2) :
    weightedUpperExitCount L W (n + 1) x ω =
      (if L < x then W x else 0) +
        if x ∈ Icc 0 L then ∑ i : Fin 2,
          weightedUpperExitCount L W n (x + (ω []).2 i.val) (subfield ω (i.val + 1))
        else 0 := by
  unfold weightedUpperExitCount
  rw [Finset.sum_range_succ']
  have hroot : (∑ u ∈ testedGeneration ω
      (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) 0,
      W (position x ω u)) = if L < x then W x else 0 := by
    simpa [weightedUpperExitCount] using weightedUpperExitCount_zero L W x ω
  rw [hroot, add_comm]
  have hdisj (k : ℕ) : Disjoint
      ((testedGeneration (subfield ω 1) (fun u =>
        ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω (1 :: u)) k).image
          (List.cons 1))
      ((testedGeneration (subfield ω 2) (fun u =>
        ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω (2 :: u)) k).image
          (List.cons 2)) := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hv
    have heq := (List.cons.inj h).1
    omega
  by_cases hx : x ∈ Icc 0 L
  · have hnext (k : ℕ) :
        (∑ u ∈ testedGeneration ω
          (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) (k + 1),
          W (position x ω u)) =
        ∑ i : Fin 2, ∑ u ∈ testedGeneration (subfield ω (i.val + 1))
          (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True)
            (x + (ω []).2 i.val) (subfield ω (i.val + 1))) k,
          W (position (x + (ω []).2 i.val)
            (subfield ω (i.val + 1)) u) := by
      rw [upper_testedGeneration_succ_set ω k hbin, Finset.sum_union (hdisj k)]
      simp_rw [show ∀ j u, ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω (j :: u) ↔
        x ∈ Icc 0 L ∧ True ∧ ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True)
          (x + (ω []).2 (j - 1)) (subfield ω j) u from
        fun j u => exitAt_cons x ω j u]
      simp only [hx, true_and]
      simp only [Fin.sum_univ_two]
      congr 1 <;> rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)] <;>
        norm_num [position_cons]
    simp_rw [hnext]
    simp only [hx, ite_true]
    rw [Finset.sum_comm]
  · have hnext (k : ℕ) :
        (∑ u ∈ testedGeneration ω
          (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) (k + 1),
          W (position x ω u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      obtain ⟨hgen, htest⟩ := Finset.mem_filter.mp hu
      cases u with
      | nil =>
        have hlen := ((mem_generation (tree ω) (k + 1) []).mp hgen).2
        simp at hlen
      | cons j v =>
        have hprefix := (exitAt_cons x ω j v).mp htest
        exact (hx hprefix.1).elim
    simp only [hnext, Finset.sum_const_zero, add_zero, ite_eq_right hx]

private theorem weightedUpperExitCount_le (L : ℝ) (W : ℝ → ℝ≥0∞) (hW : Measurable W)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity R) ≤ W z)
    (n : ℕ) (x : ℝ) (hm : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      weightedUpperExitCount L W n p.1 p.2)) :
    (∫⁻ ω, weightedUpperExitCount L W n x ω ∂P) ≤ W x := by
  let C := weightedUpperExitCount L W
  have hbase (x : ℝ) : (if L < x then W x else 0) ≤ W x := by
    split <;> simp
  induction n generalizing x with
  | zero =>
    simpa only [weightedUpperExitCount_zero, lintegral_const, measure_univ, mul_one] using hbase x
  | succ n ih =>
    by_cases hx : x ∈ Icc 0 L
    · have hnx : ¬ L < x := not_lt.mpr hx.2
      have hC : (fun ω => C (n + 1) x ω) =ᵐ[P] fun ω =>
          ∑ i : Fin 2, C n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_binary] with ω hω
        simp [C, weightedUpperExitCount_succ L W n x ω (hω []), hx, hnx]
      rw [lintegral_congr_ae hC]
      change (∫⁻ ω, ∑ i : Fin 2, C n (x + (ω []).2 i.val)
        (subfield ω (i.val + 1)) ∂P) ≤ _
      rw [lintegral_children_sum (C := C n) (hm n) x]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ =>
        ih (x + r.2 i.val)).trans ?_
      have hFx : Measurable (fun u => W (x + u)) :=
        hW.comp (measurable_const.add measurable_id)
      rw [lintegral_root_two hFx]
      exact hstep x hx
    · have hC : (fun ω => C (n + 1) x ω) =ᵐ[P]
          fun _ => if L < x then W x else 0 := by
        filter_upwards [ae_binary] with ω hω
        simp [C, weightedUpperExitCount_succ L W n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

private theorem measurable_weightedUpperExitGeneration (L : ℝ) (W : ℝ → ℝ≥0∞)
    (hW : Measurable W) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField =>
      ∑ u ∈ testedGeneration p.2
        (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) p.1 p.2) n,
        W (position p.1 p.2 u)) := by
  let P : ℝ × ReproductionField → Address → Prop := fun p u =>
    ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u
  have hP (u : Address) : MeasurableSet {p | P p u} := by
    have hpath : MeasurableSet {p : ℝ × ReproductionField |
        ∀ k < u.length, position p.1 p.2 (u.take k) ∈ Icc 0 L} := by
      rw [show {p : ℝ × ReproductionField |
          ∀ k < u.length, position p.1 p.2 (u.take k) ∈ Icc 0 L} =
          ⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ∈ Icc 0 L} by
        ext p
        simp [Fin.forall_iff]]
      exact MeasurableSet.iInter fun k =>
        measurableSet_Icc.preimage (measurable_position_joint (u.take k.val))
    let t := {p : ℝ × ReproductionField | L < position p.1 p.2 u}
    have ht : MeasurableSet t :=
      measurableSet_lt measurable_const (measurable_position_joint u)
    have hset : {p | P p u} =
        {p | ∀ k < u.length, position p.1 p.2 (u.take k) ∈ Icc 0 L} ∩ t := by
      ext p
      simp [P, t, ExitAt]
    rw [hset]
    exact hpath.inter ht
  have hmem (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ testedGeneration p.2 (P p) n} := by
    apply measurableSet_setOfPred.mpr
    exact measurable_finset_iff.mp (measurable_filteredGeneration P hP n) u
  have heq (p : ℝ × ReproductionField) :
      (∑ u ∈ testedGeneration p.2 (P p) n, W (position p.1 p.2 u)) =
        ∑' u : Address, if u ∈ testedGeneration p.2 (P p) n then
          W (position p.1 p.2 u) else 0 := by
    symm
    calc
      _ = ∑ u ∈ testedGeneration p.2 (P p) n,
          if u ∈ testedGeneration p.2 (P p) n then
            W (position p.1 p.2 u) else 0 :=
        tsum_eq_sum (by intro u hu; exact ite_eq_right hu)
      _ = _ := by simp
  change Measurable (fun p : ℝ × ReproductionField =>
    ∑ u ∈ testedGeneration p.2 (P p) n, W (position p.1 p.2 u))
  simp_rw [heq]
  exact Measurable.tsum fun u => Measurable.ite (hmem u)
    (hW.comp (measurable_position_joint u)) measurable_const

private theorem measurable_weightedUpperExitCount (L : ℝ) (W : ℝ → ℝ≥0∞)
    (hW : Measurable W) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => weightedUpperExitCount L W n p.1 p.2) := by
  unfold weightedUpperExitCount
  exact Finset.measurable_fun_sum _ fun k _ => measurable_weightedUpperExitGeneration L W hW k

private theorem weightedUpperExit_total_le {L x : ℝ} (W : ℝ → ℝ≥0∞) (hW : Measurable W)
    (hstep : ∀ z ∈ Icc 0 L, (∫⁻ u, W (z + u) ∂intensity R) ≤ W z) :
    (∫⁻ ω, ∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) n,
        W (position x ω u) ∂P) ≤
      W x := by
  have hmono (x : ℝ) (ω : ReproductionField) : Monotone fun n =>
      weightedUpperExitCount L W n x ω := by
    intro n m hnm
    unfold weightedUpperExitCount
    apply Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))
  have hsup (x : ℝ) (ω : ReproductionField) :
      (⨆ n, weightedUpperExitCount L W n x ω) = ∑' n, ∑ u ∈ testedGeneration ω
        (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) n,
          W (position x ω u) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine le_antisymm (iSup_le fun n => le_iSup
      (fun m => ∑ k ∈ Finset.range m, ∑ u ∈ testedGeneration ω
        (ExitAt (Icc 0 L) (Ioi L) (fun _ _ _ => True) x ω) k,
          W (position x ω u)) (n + 1)) ?_
    refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n => exact le_iSup (fun n => weightedUpperExitCount L W n x ω) n
  simp_rw [← hsup]
  have hmx n : Measurable (weightedUpperExitCount L W n x) := by
    have hpair : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_weightedUpperExitCount L W hW n).comp hpair
  rw [lintegral_iSup hmx (fun _ _ hnm ω => hmono x ω hnm)]
  exact iSup_le fun n => weightedUpperExitCount_le L W hW hstep n x
    (measurable_weightedUpperExitCount L W hW)

/-- The tilted Laplace step has an exponential residual above any nonnegative threshold. -/
private theorem lintegral_upperResidual {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ u in Ioi t, ENNReal.ofReal (Real.exp (a / 2 * (u - t))) ∂Q) =
      2 * Q (Ioi t) := by
  have ha : 0 < a := a_pos
  rw [Q_Ioi ht, Q_eq_density, restrict_withDensity measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have he : (fun u : ℝ => ENNReal.ofReal (a / 2 * Real.exp (-a * |u|)) *
      ENNReal.ofReal (Real.exp (a / 2 * (u - t)))) =ᵐ[volume.restrict (Ioi t)]
      (fun u => ENNReal.ofReal
        ((a / 2 * Real.exp (-(a / 2) * t)) * Real.exp (-(a / 2) * u))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [abs_of_nonneg (ht.trans hu.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp only [Pi.mul_apply]
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal,
    integral_const_mul, integral_exp_mul_Ioi (by linarith : -(a / 2) < 0),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  · congr 1
    rw [show 2 * (Real.exp (-a * t) / 2) = Real.exp (-a * t) by ring,
      neg_div_neg_eq]
    calc
      _ = Real.exp (-(a / 2) * t) * Real.exp (-(a / 2) * t) := by
        have h : 1 + sharedShiftCriticalRate 2 ≠ 0 := by
          linarith [sharedShiftCriticalRate_pos (d := 2) (by norm_num)]
        field_simp [h]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  · exact (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) t).const_mul _
  · exact ae_of_all _ fun _ => by positivity

/-- Twice the upper-exit potential inside the interval, with the higher terminal weight. -/
private def higherUpperWeight (L z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ρ * (z - L))) *
    ((Icc 0 L).indicator (fun y => 2 * ENNReal.ofReal (upperProfile L y)) z +
      (Ioi L).indicator (fun y => ENNReal.ofReal (Real.exp (a / 2 * (y - L)))) z)

private theorem measurable_higherUpperWeight (L : ℝ) : Measurable (higherUpperWeight L) := by
  unfold higherUpperWeight upperProfile
  exact (by fun_prop : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (ρ * (z - L))))).mul
    (((by fun_prop : Measurable (fun y : ℝ =>
      2 * ENNReal.ofReal ((1 + a * y) / (2 + a * L)))).indicator measurableSet_Icc).add
      ((by fun_prop : Measurable (fun y : ℝ =>
        ENNReal.ofReal (Real.exp (a / 2 * (y - L))))).indicator measurableSet_Ioi))

private theorem higherUpperWeight_of_mem {L x : ℝ} (hx : x ∈ Icc 0 L) :
    higherUpperWeight L x = 2 * upperWeight L x := by
  have hnot : x ∉ Ioi L := not_lt.mpr hx.2
  simp [higherUpperWeight, upperWeight, upperBoundary, hx, hnot, mul_left_comm]

private theorem higherUpperWeight_of_exit {L z : ℝ} (hz : L < z) :
    higherUpperWeight L z = ENNReal.ofReal (Real.exp ((ρ + a / 2) * (z - L))) := by
  have hbox : z ∉ Icc 0 L := fun h => not_lt_of_ge h.2 hz
  have hupper : z ∈ Ioi L := hz
  simp only [higherUpperWeight, indicator_of_notMem hbox, indicator_of_mem hupper, zero_add]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_mul]

private theorem higherUpperWeight_step {L z : ℝ} (hz : z ∈ Icc 0 L) :
    (∫⁻ u, higherUpperWeight L (z + u) ∂intensity R) ≤ higherUpperWeight L z := by
  let f (u : ℝ) := (Icc 0 L).indicator (fun y => ENNReal.ofReal (upperProfile L y)) (z + u)
  have hf : Measurable f :=
    ((by unfold upperProfile; fun_prop : Measurable (fun y =>
      ENNReal.ofReal (upperProfile L y))).indicator measurableSet_Icc).comp
      (measurable_const.add measurable_id)
  have ht : 0 ≤ L - z := sub_nonneg.mpr hz.2
  have hW (u : ℝ) : higherUpperWeight L (z + u) =
      ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
        (2 * f u + (Ioi (L - z)).indicator
          (fun v => ENNReal.ofReal (Real.exp (a / 2 * (v - (L - z))))) u) := by
    have hroot : z + u - L = (z - L) + u := by ring
    have hupper : z + u ∈ Ioi L ↔ u ∈ Ioi (L - z) := by
      simp only [mem_Ioi]
      constructor <;> intro h <;> linarith
    simp [higherUpperWeight, f, hroot, indicator_apply, hupper, mul_ite,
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
    (fun u => ENNReal.ofReal (Real.exp (a / 2 * (u - (L - z)))))
  have hg : Measurable g :=
    (by fun_prop : Measurable (fun u =>
      ENNReal.ofReal (Real.exp (a / 2 * (u - (L - z)))))).indicator measurableSet_Ioi
  simp_rw [hW]
  change (∫⁻ u, ENNReal.ofReal (Real.exp (ρ * ((z - L) + u))) *
      (2 * f u + g u) ∂intensity R) ≤ _
  have hf₂ : Measurable (fun u => 2 * f u) := measurable_const.mul hf
  rw [lintegral_tilted_step (z - L) (g := fun u => 2 * f u + g u) (hf₂.add hg),
    lintegral_add_left hf₂, lintegral_const_mul _ hf]
  dsimp only [g]
  rw [lintegral_indicator measurableSet_Ioi, lintegral_upperResidual ht, ← mul_add,
    ← lintegral_indicator_one (μ := Q) measurableSet_Ioi, ← lintegral_add_left hf]
  simp_rw [← hB]
  rw [lintegral_upperBoundary hz, higherUpperWeight_of_mem hz]
  simp [upperWeight, upperBoundary, hz, mul_left_comm]

end BGW.BranchingRandomWalk.CriticalProgenyMoments
