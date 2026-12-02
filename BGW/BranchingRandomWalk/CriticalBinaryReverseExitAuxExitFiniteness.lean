/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxWindowRatio
import all BGW.BranchingRandomWalk.CriticalProgenyMomentsAuxBounds

/-!
# Finiteness of nonkilled critical upper exits

The stopped exponential mass is integrable, and dominates bounded upper-exit tests.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem lintegral_nonkilledHighBarrierOvershootMeasure (L x : ℝ)
    (ω : ReproductionField) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂nonkilledHighBarrierOvershootMeasure L x ω) =
      ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
        g (position x ω u - L) := by
  classical
  rw [nonkilledHighBarrierOvershootMeasure_eq_sum, lintegral_sum_measure]
  congr 1
  funext n
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro u hu
  exact lintegral_dirac' _ hg

end BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

private def exitMass (F : ℝ → ℝ≥0∞) (box exit : Set ℝ)
    (edge : ℝ → Reproduction → ℕ → Prop) (n : ℕ) (x : ℝ)
    (ω : ReproductionField) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (n + 1), ∑ u ∈ testedGeneration ω
    (ExitAt box exit edge x ω) k, F (position x ω u)

private theorem exitMass_zero (F : ℝ → ℝ≥0∞) (box exit : Set ℝ)
    (edge : ℝ → Reproduction → ℕ → Prop) (x : ℝ) (ω : ReproductionField) :
    exitMass F box exit edge 0 x ω = if x ∈ exit then F x else 0 := by
  classical
  by_cases hx : x ∈ exit <;>
    simp [exitMass, testedGeneration, generation, ExitAt, Finset.filter_singleton, hx]

private theorem testedGeneration_succ_finset (ω : ReproductionField) (n : ℕ)
    (hbin : (ω []).1 = 2) (test : Address → Prop) :
    testedGeneration ω test (n + 1) =
      (testedGeneration (subfield ω 1) (fun u => test (1 :: u)) n).image
        (List.cons 1) ∪
      (testedGeneration (subfield ω 2) (fun u => test (2 :: u)) n).image
        (List.cons 2) := by
  classical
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

private theorem exitMass_succ {F : ℝ → ℝ≥0∞} {box exit : Set ℝ}
    {edge : ℝ → Reproduction → ℕ → Prop} (n : ℕ) (x : ℝ) (ω : ReproductionField)
    (hbin : (ω []).1 = 2) :
    exitMass F box exit edge (n + 1) x ω =
      (if x ∈ exit then F x else 0) +
        if x ∈ box then ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
          exitMass F box exit edge n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) else 0
        else 0 := by
  classical
  unfold exitMass
  rw [Finset.sum_range_succ']
  have hroot : (∑ u ∈ testedGeneration ω (ExitAt box exit edge x ω) 0,
      F (position x ω u)) = if x ∈ exit then F x else 0 := by
    simpa [exitMass] using exitMass_zero F box exit edge x ω
  rw [hroot, add_comm]
  have hgen (k : ℕ) :
      (∑ u ∈ testedGeneration ω (ExitAt box exit edge x ω) (k + 1),
        F (position x ω u)) =
      if x ∈ box then ∑ i : Fin 2, if edge x (ω []) (i.val + 1) then
        ∑ u ∈ testedGeneration (subfield ω (i.val + 1))
          (ExitAt box exit edge (x + (ω []).2 i.val) (subfield ω (i.val + 1))) k,
          F (position (x + (ω []).2 i.val) (subfield ω (i.val + 1)) u)
      else 0 else 0 := by
    rw [testedGeneration_succ_finset ω k hbin]
    have hdisj : Disjoint
        ((testedGeneration (subfield ω 1)
          (fun u => ExitAt box exit edge x ω (1 :: u)) k).image (List.cons 1))
        ((testedGeneration (subfield ω 2)
          (fun u => ExitAt box exit edge x ω (2 :: u)) k).image (List.cons 2)) := by
      rw [Finset.disjoint_left]
      intro u hu hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, _, h⟩ := Finset.mem_image.mp hv
      have heq := (List.cons.inj h).1
      omega
    rw [Finset.sum_union hdisj]
    simp_rw [show ∀ j u, ExitAt box exit edge x ω (j :: u) ↔
      x ∈ box ∧ edge x (ω []) j ∧
        ExitAt box exit edge (x + (ω []).2 (j - 1)) (subfield ω j) u from
      fun j u => exitAt_cons x ω j u]
    by_cases hb : x ∈ box
    · simp only [hb, ite_true, true_and, Fin.sum_univ_two]
      by_cases h₁ : edge x (ω []) 1 <;> by_cases h₂ : edge x (ω []) 2 <;>
        simp [h₁, h₂, testedGeneration]
    · simp [hb, testedGeneration]
  simp_rw [hgen]
  by_cases hb : x ∈ box <;> simp [hb, Finset.sum_add_distrib]

private theorem iSup_exitMass (F : ℝ → ℝ≥0∞) (box exit : Set ℝ)
    (edge : ℝ → Reproduction → ℕ → Prop) (x : ℝ) (ω : ReproductionField) :
    (⨆ n, exitMass F box exit edge n x ω) =
      ∑' n, ∑ u ∈ testedGeneration ω (ExitAt box exit edge x ω) n,
        F (position x ω u) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_antisymm (iSup_le fun n => le_iSup
    (fun m => ∑ k ∈ Finset.range m, ∑ u ∈ testedGeneration ω
      (ExitAt box exit edge x ω) k, F (position x ω u)) (n + 1)) ?_
  refine iSup_le fun n => ?_
  cases n with
  | zero => simp [exitMass]
  | succ n => exact le_iSup (fun n => exitMass F box exit edge n x ω) n

private theorem exitMass_mono (F : ℝ → ℝ≥0∞) (box exit : Set ℝ)
    (edge : ℝ → Reproduction → ℕ → Prop) (x : ℝ) (ω : ReproductionField) :
    Monotone fun n => exitMass F box exit edge n x ω := by
  intro n m hnm
  unfold exitMass
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hnm))

private theorem measurableSet_nonkilledExit_at (L : ℝ) (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u} := by
  have hset : {p : ℝ × ReproductionField |
      ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u} =
      {p | (∀ k < u.length, position p.1 p.2 (u.take k) ≤ L) ∧
        L < position p.1 p.2 u} := by
    ext p
    simp [ExitAt]
  rw [hset]
  have hm : MeasurableSet {p : ℝ × ReproductionField |
      ∀ k < u.length, position p.1 p.2 (u.take k) ≤ L} := by
    have hall : {p : ℝ × ReproductionField |
        ∀ k < u.length, position p.1 p.2 (u.take k) ≤ L} =
        ⋂ k : Fin u.length, {p | position p.1 p.2 (u.take k.val) ≤ L} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Fin.forall_iff]
    rw [hall]
    exact MeasurableSet.iInter fun k =>
      measurableSet_le (measurable_position_joint (u.take k.val)) measurable_const
  exact hm.inter (measurableSet_lt measurable_const (measurable_position_joint u))

private theorem measurable_exitMass (L : ℝ) (F : ℝ → ℝ≥0∞)
    (hF : Measurable F) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField =>
      exitMass F (Iic L) (Ioi L) (fun _ _ _ => True) n p.1 p.2) := by
  classical
  unfold exitMass
  apply Finset.measurable_fun_sum
  intro k _
  have hgen (u : Address) : MeasurableSet {p : ℝ × ReproductionField |
      u ∈ generation (tree p.2) k} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation k).comp (measurable_tree.comp measurable_snd))
  have hm : Measurable (fun p : ℝ × ReproductionField => ∑' u : Address,
      if u ∈ generation (tree p.2) k ∧
        ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u then
        F (position p.1 p.2 u) else 0) :=
    Measurable.tsum (fun u : Address =>
      Measurable.ite ((hgen u).inter (measurableSet_nonkilledExit_at L u))
        (hF.comp (measurable_position_joint u)) measurable_const)
  have heq : (fun p : ℝ × ReproductionField =>
      (∑ u ∈ testedGeneration p.2 (ExitAt (Iic L) (Ioi L)
        (fun _ _ _ => True) p.1 p.2) k, F (position p.1 p.2 u))) =
      (fun p : ℝ × ReproductionField => ∑' u : Address,
        if u ∈ generation (tree p.2) k ∧
          ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u then
          F (position p.1 p.2 u) else 0) := by
    funext p
    rw [sum_eq_tsum_indicator]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ generation (tree p.2) k ∧
      ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) p.1 p.2 u <;>
      simp [testedGeneration, hu]
  rw [heq]
  exact hm

private theorem lintegral_exitMass_le {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (L : ℝ) (hstep : ∀ x ≤ L, (∫⁻ u, F (x + u) ∂intensity
      sharedShiftCriticalBinaryLawAux) ≤ F x) (n : ℕ) (x : ℝ) :
    (∫⁻ ω, exitMass F (Iic L) (Ioi L) (fun _ _ _ => True) n x ω ∂P) ≤ F x := by
  let C := exitMass F (Iic L) (Ioi L) (fun _ _ _ => True)
  have hdisj : Disjoint (Iic L) (Ioi L) := disjoint_left.mpr fun _ hx hy =>
    not_lt_of_ge hx hy
  have hbase (x : ℝ) : (if x ∈ Ioi L then F x else 0) ≤ F x := by
    by_cases hx : x ∈ Ioi L <;> simp [hx]
  induction n generalizing x with
  | zero =>
    calc
      _ = ∫⁻ _ : ReproductionField, (if x ∈ Ioi L then F x else 0) ∂P := by
        apply lintegral_congr
        intro ω
        exact exitMass_zero F (Iic L) (Ioi L) (fun _ _ _ => True) x ω
      _ = if x ∈ Ioi L then F x else 0 := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := hbase x
  | succ n ih =>
    by_cases hx : x ∈ Iic L
    · have hnx : x ∉ Ioi L := disjoint_left.mp hdisj hx
      have hC : (fun ω => C (n + 1) x ω) =ᵐ[P] fun ω =>
          ∑ i : Fin 2, C n (x + (ω []).2 i.val) (subfield ω (i.val + 1)) := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitMass_succ n x ω (hω []), hx, hnx]
      rw [lintegral_congr_ae hC]
      change (∫⁻ ω, ∑ i : Fin 2, C n (x + (ω []).2 i.val)
        (subfield ω (i.val + 1)) ∂P) ≤ _
      have he := lintegral_children_sum (C := C n) (measurable_exitMass L F hF n) x
      rw [he]
      refine (lintegral_mono fun r => Finset.sum_le_sum fun i _ =>
        ih (x + r.2 i.val)).trans ?_
      have hFx : Measurable (fun u => F (x + u)) := hF.comp
        (measurable_const.add measurable_id)
      rw [lintegral_root_two hFx]
      exact hstep x hx
    · have hC : (fun ω => C (n + 1) x ω) =ᵐ[P]
          fun _ => if x ∈ Ioi L then F x else 0 := by
        filter_upwards [ae_binary] with ω hω
        simp [C, exitMass_succ n x ω (hω []), hx]
      rw [lintegral_congr_ae hC, lintegral_const, measure_univ, mul_one]
      exact hbase x

attribute [irreducible] exitMass

private theorem lintegral_tsum_exitMass_le {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (L x : ℝ) (hstep : ∀ y ≤ L, (∫⁻ u, F (y + u) ∂intensity
      sharedShiftCriticalBinaryLawAux) ≤ F y) :
    (∫⁻ ω, ∑' n, ∑ u ∈ testedGeneration ω
      (ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) x ω) n,
        F (position x ω u) ∂P) ≤ F x := by
  let C := exitMass F (Iic L) (Ioi L) (fun _ _ _ => True)
  have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
    measurable_const.prodMk measurable_id
  have hm (n : ℕ) : Measurable (C n x) := (measurable_exitMass L F hF n).comp hp
  simp_rw [← iSup_exitMass]
  rw [lintegral_iSup hm (fun _ _ hnm ω => by
    dsimp only [C]
    exact exitMass_mono F (Iic L) (Ioi L) (fun _ _ _ => True) x ω hnm)]
  exact iSup_le fun n => lintegral_exitMass_le hF L hstep n x

private theorem nonkilledTestedGeneration (L x : ℝ) (ω : ReproductionField) (n : ℕ) :
    testedGeneration ω (ExitAt (Iic L) (Ioi L) (fun _ _ _ => True) x ω) n =
      (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) := by
  ext u
  simp [testedGeneration, ExitAt]

end BGW.BranchingRandomWalk.CriticalProgenyMoments

namespace BGW.BranchingRandomWalk.CriticalProgenyMoments

open BGW.LocallyFinite

private theorem lintegral_nonkilled_exp_le (L x : ℝ) :
    (∫⁻ ω, ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
      ∂nonkilledHighBarrierOvershootMeasure L x ω
      ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤
    ENNReal.ofReal (Real.exp (criticalBinaryTilt * (x - L))) := by
  let F : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (criticalBinaryTilt * (z - L)))
  have hF : Measurable F := by fun_prop
  have hstep (y : ℝ) (_ : y ≤ L) : (∫⁻ u, F (y + u) ∂intensity
      sharedShiftCriticalBinaryLawAux) ≤ F y := by
    have h := CriticalProgenyMoments.lintegral_tilted_step (y - L)
      (g := fun _ => (1 : ℝ≥0∞)) measurable_const
    let _ : IsProbabilityMeasure CriticalProgenyMoments.Q :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _
        CriticalProgenyMoments.exponentialIntensity_binary
    have hfun : (fun u => F (y + u)) = fun u =>
        ENNReal.ofReal (Real.exp (criticalBinaryTilt * ((y - L) + u))) := by
      funext u
      dsimp only [F]
      congr 2
      ring
    rw [hfun]
    dsimp only [F]
    calc
      _ = ENNReal.ofReal (Real.exp (criticalBinaryTilt * (y - L))) *
          ∫⁻ u, (1 : ℝ≥0∞) ∂CriticalProgenyMoments.Q := by
        simpa only [criticalBinaryTilt, mul_one] using h
      _ ≤ _ := by
        simpa only [lintegral_const, measure_univ, mul_one] using
          (le_refl (ENNReal.ofReal (Real.exp (criticalBinaryTilt * (y - L)))))
  have hb := CriticalProgenyMoments.lintegral_tsum_exitMass_le hF L x hstep
  simp_rw [CriticalProgenyMoments.nonkilledTestedGeneration] at hb
  change (∫⁻ ω, ∑' n, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
    (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
      ENNReal.ofReal (Real.exp (criticalBinaryTilt * (position x ω u - L)))
      ∂fieldLaw sharedShiftCriticalBinaryLaw) ≤ _ at hb
  calc
    _ = ∫⁻ ω, ∑' n, ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
        ENNReal.ofReal (Real.exp (criticalBinaryTilt * (position x ω u - L)))
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
      apply lintegral_congr
      intro ω
      exact lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ (by fun_prop)
    _ ≤ _ := hb

end BGW.BranchingRandomWalk.CriticalProgenyMoments

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

private theorem ae_nonkilledHighBarrier_exp_ne_top (L x : ℝ) :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw,
      (∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω) ≠ ⊤ := by
  have hmeas : AEMeasurable (fun ω : ReproductionField =>
      ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω)
      (fieldLaw sharedShiftCriticalBinaryLaw) := by
    have hp : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    exact ((measurable_nonkilled_integral L
      (fun y => Real.exp (criticalBinaryTilt * y)) (by fun_prop)).comp hp).aemeasurable
  exact (ae_lt_top' hmeas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (CriticalProgenyMoments.lintegral_nonkilled_exp_le L x))).mono fun _ h => h.ne

private theorem lintegral_nonkilled_le_exp_mul (L x : ℝ) (ω : ReproductionField)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y, |f y| ≤ C) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierOvershootMeasure L x ω) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω := by
  have hρ := sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  rw [lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ hf.ennreal_ofReal,
    lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ (by fun_prop),
    ←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  have hy : 0 < position x ω u - L := sub_pos.mpr (Finset.mem_filter.mp hu).2.2
  have he : 1 ≤ Real.exp (criticalBinaryTilt * (position x ω u - L)) :=
    Real.one_le_exp (mul_nonneg hρ.le hy.le)
  calc
    ENNReal.ofReal (f (position x ω u - L)) ≤ ENNReal.ofReal C :=
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfC _))
    _ = ENNReal.ofReal C * 1 := by rw [mul_one]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp
        (criticalBinaryTilt * (position x ω u - L))) :=
      mul_le_mul_of_nonneg_left (by simpa using ENNReal.ofReal_le_ofReal he) (by simp)

private theorem lintegral_nonkilledGood_le_exp_mul (κ L x : ℝ) (ω : ReproductionField)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hfC : ∀ y, |f y| ≤ C) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂nonkilledHighBarrierGoodOvershootMeasure κ L x ω) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (Real.exp (criticalBinaryTilt * y))
        ∂nonkilledHighBarrierOvershootMeasure L x ω := by
  have hρ := sharedShiftCriticalTilt_pos (d := (2 : ℝ≥0∞)) (by norm_num)
  rw [nonkilledGoodOvershoot_eq_sum, lintegral_sum_measure]
  simp_rw [lintegral_finsetSum_measure]
  rw [lintegral_nonkilledHighBarrierOvershootMeasure _ _ _ _ (by fun_prop),
    ←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ u ∈ (generation (tree ω) n).filter (fun u =>
        ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
        GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp
          (criticalBinaryTilt * (position x ω u - L))) := by
      apply Finset.sum_le_sum
      intro u hu
      have hy : 0 < position x ω u - L := sub_pos.mpr (Finset.mem_filter.mp hu).2.1.2
      rw [lintegral_dirac' _ hf.ennreal_ofReal]
      have he : 1 ≤ Real.exp (criticalBinaryTilt * (position x ω u - L)) :=
        Real.one_le_exp (mul_nonneg hρ.le hy.le)
      calc
        ENNReal.ofReal (f (position x ω u - L)) ≤ ENNReal.ofReal C :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfC _))
        _ = ENNReal.ofReal C * 1 := by rw [mul_one]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp
            (criticalBinaryTilt * (position x ω u - L))) :=
          mul_le_mul_of_nonneg_left (by simpa using ENNReal.ofReal_le_ofReal he) (by simp)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩

end BGW.BranchingRandomWalk
