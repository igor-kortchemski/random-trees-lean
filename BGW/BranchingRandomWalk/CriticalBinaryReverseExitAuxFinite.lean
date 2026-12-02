/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalUndershoot
import all BGW.BranchingRandomWalk.CriticalUndershoot
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalProgenyMoments
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure

/-!
# Critical binary finite exits

Finite-exit measures and renewal start weights for the critical binary walk.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- Addresses carry their discrete measurable structure for exit-address point measures. -/
local instance : MeasurableSpace (List ℕ) := ⊤

/-! ## Critical binary walk and finite-exit measures -/


/-- Recover the step law by projecting the first marked generation to its displacement. -/
private theorem binaryReverseExit_criticalBinaryStepLaw_eq :
    criticalBinaryStepLaw =
      tiltedStepLaw sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) := by
  classical
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let R := sharedShiftCriticalBinaryLaw
  let P := fieldLaw R
  let Q := criticalMarkedTiltedFieldLaw 0
  let d (j : ℕ) (r : Reproduction) := r.2 (j - 1)
  have hd (j : ℕ) : Measurable (d j) := (measurable_pi_apply (j - 1)).comp measurable_snd
  let D (m : CriticalMarkedField) := d (m.2 0) (m.1 [])
  have hD : Measurable D := by
    have hpair : Measurable (fun m : CriticalMarkedField => (m.1 [], m.2 0)) :=
      ((measurable_pi_apply []).comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    exact (measurable_from_prod_countable_left
      (f := fun p : Reproduction × ℕ => d p.2 p.1) hd).comp hpair
  have hmarked : (fun m : CriticalMarkedField => criticalMarkedPosition 0 m 1) = D := by
    funext m
    simp [D, d, criticalMarkedPosition, criticalSpineAddress]
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  have hmpos (n : ℕ) :
      Measurable (fun m : CriticalMarkedField => criticalMarkedPosition 0 m n) := by
    have ha (n : ℕ) : Measurable (fun m : CriticalMarkedField => criticalSpineAddress m.2 n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        rw [show (fun m : CriticalMarkedField => criticalSpineAddress m.2 (n + 1)) =
            (fun p : Address × ℕ => p.1 ++ [p.2]) ∘
              (fun m => (criticalSpineAddress m.2 n, m.2 n)) by
          funext m
          exact criticalSpineAddress_succ m.2 n]
        exact (measurable_of_countable _).comp
          (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))
    exact (measurable_from_prod_countable_left
      (f := fun p : ReproductionField × Address => position 0 p.1 p.2)
      (fun u => measurable_position 0 u)).comp (measurable_fst.prodMk (ha n))
  have hmap : Q.map D = criticalBinaryStepLaw := by
    have h := congrArg (fun μ : Measure (ℕ → ℝ) => μ.map (fun S => S 1))
      (criticalMarkedTiltedFieldLaw_map_markedPosition 0)
    rw [Measure.map_map (measurable_pi_apply 1) (Measurable.of_eval hmpos),
      Measure.map_map (measurable_pi_apply 1) (Measurable.of_eval
        (measurable_walkPositions 0))] at h
    have hw : ((fun S : ℕ → ℝ => S 1) ∘ walkPositions 0) = fun ξ => ξ 0 := by
      funext ξ
      exact (walkPositions_succ 0 ξ 0).trans (by rw [walkPositions_zero, zero_add])
    rw [hw, Measure.infinitePi_map_eval] at h
    simpa only [Q, Function.comp_def, hmarked] using h
  have hcount : ∀ᵐ r ∂R, r.1 = 2 := by
    have hs : MeasurableSet {n : ℕ | n = 2} := measurableSet_singleton _
    rw [← ae_map_iff measurable_fst.aemeasurable hs, sharedShiftCriticalBinaryLaw_map_fst,
      ae_dirac_iff hs]
  have hPcount : ∀ᵐ ω ∂P, (ω []).1 = 2 := by
    exact (measurePreserving_eval_infinitePi (fun _ : Address => R)
      []).quasiMeasurePreserving.ae hcount
  have hQcount : ∀ᵐ m ∂Q, m.2 0 = 1 ∨ m.2 0 = 2 := by
    -- Only the first two directions can carry tilted generation-one mass.
    let E (j : ℕ) : Set CriticalMarkedField := {m | m.2 0 = j}
    have hzero (j : ℕ) (hj₁ : j ≠ 1) (hj₂ : j ≠ 2) : Q (E j) = 0 := by
      have h := criticalMarkedTiltedFieldLaw_generation_spine_selection 0 1 [j] Set.univ
        MeasurableSet.univ
      simp only [Set.mem_univ, true_and, criticalSpineAddress, List.nil_append,
        List.cons.injEq, and_true, Measure.restrict_univ] at h
      change Q (E j) = _ at h
      rw [h]
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [hPcount] with ω hω
      have hj : ¬(1 ≤ j ∧ j ≤ 2) := by omega
      simp [criticalTiltedVertexWeight, degree_tree, hω, hj]
    have hbad : {m : CriticalMarkedField | ¬(m.2 0 = 1 ∨ m.2 0 = 2)} =
        ⋃ j : ℕ, if j = 1 ∨ j = 2 then ∅ else E j := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hm
        exact ⟨m.2 0, by simp [hm, E]⟩
      · rintro ⟨j, hj⟩
        split at hj
        · exact (Set.notMem_empty _ hj).elim
        · have he : m.2 0 = j := hj
          simpa [he] using ‹¬(j = 1 ∨ j = 2)›
    rw [ae_iff, hbad]
    exact measure_iUnion_null fun j => by
      by_cases hj : j = 1 ∨ j = 2
      · simp [hj]
      · simpa [hj] using hzero j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by simp [hmean]
  have hnorm : exponentialIntensity R (sharedShiftCriticalTilt 2) = 1 := by
    simpa [R, sharedShiftCriticalBinaryLaw, hmean] using
      exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm
  rw [← hmap, tiltedStepLaw_of_exponentialIntensity_eq_one _ hnorm, weightedIntensity]
  ext A hA
  let g := A.indicator (fun z => ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * z)))
  have hg : Measurable g := (by fun_prop : Measurable (fun z : ℝ =>
    ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * z)))).indicator hA
  rw [Measure.map_apply hD hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_intensity R hg]
  let E (j : ℕ) : Set CriticalMarkedField := {m | D m ∈ A ∧ m.2 0 = j}
  have hE (j : ℕ) : MeasurableSet (E j) := (hD hA).inter
    ((measurableSet_singleton _).preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hsplit : Q (D ⁻¹' A) = Q (E 1) + Q (E 2) := by
    have hunion : D ⁻¹' A =ᵐ[Q] E 1 ∪ E 2 := by
      filter_upwards [hQcount] with m hm
      simp only [Set.mem_preimage, Set.mem_union, E, Set.mem_ofPred_eq]
      exact propext ⟨fun h => hm.elim (fun hj => Or.inl ⟨h, hj⟩)
        (fun hj => Or.inr ⟨h, hj⟩), fun h => h.elim And.left And.left⟩
    have hdis : Disjoint (E 1) (E 2) := by
      rw [Set.disjoint_left]
      intro m h₁ h₂
      exact (by decide : (1 : ℕ) ≠ 2) (h₁.2.symm.trans h₂.2)
    rw [measure_congr hunion, measure_union hdis (hE 2)]
  have hbranch (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2) :
      Q (E j) = ∫⁻ r, g (d j r) ∂R := by
    let B : Set (Address → CriticalObservedReproduction) :=
      {f | f [] ∈ Sum.inl '' (d j ⁻¹' A)}
    have hB : MeasurableSet B :=
      (((hd j) hA).inl_image).preimage (measurable_pi_apply [])
    let C := criticalGenerationRestriction 1 ⁻¹' B
    have hC : MeasurableSet[criticalGenerationMeasurableSpace 1] C := ⟨B, hB, rfl⟩
    have hC' : MeasurableSet C := criticalGenerationMeasurableSpace_le 1 _ hC
    have htest (ω : ReproductionField) (hω : (ω []).1 = 2) :
        ω ∈ C ↔ d j (ω []) ∈ A := by
      have hj : j - 1 < (ω []).1 := by omega
      simp [C, B, criticalGenerationRestriction, d, restrictActive_displacement, hj]
    have hQroot : ∀ᵐ m ∂Q, (m.1 []).1 = 2 := by
      let Z : Set (Address → CriticalObservedReproduction) :=
        {f | f [] ∈ Sum.inl '' {r : Reproduction | r.1 ≠ 2}}
      have hZ : MeasurableSet Z :=
        (((measurableSet_singleton _).compl.preimage measurable_fst).inl_image).preimage
          (measurable_pi_apply [])
      let U := criticalGenerationRestriction 1 ⁻¹' Z
      have hU : MeasurableSet[criticalGenerationMeasurableSpace 1] U := ⟨Z, hZ, rfl⟩
      have hu (i : ℕ) : Q {m | (m.1 []).1 ≠ 2 ∧ m.2 0 = i} = 0 := by
        have h := criticalMarkedTiltedFieldLaw_generation_spine_selection 0 1 [i] U hU
        have hUeq (ω : ReproductionField) : ω ∈ U ↔ (ω []).1 ≠ 2 := by
          simp [U, Z, criticalGenerationRestriction, restrictActive_count]
        simp only [criticalSpineAddress, List.nil_append, List.cons.injEq, and_true, hUeq] at h
        rw [h, ← lintegral_indicator (criticalGenerationMeasurableSpace_le 1 _ hU)]
        apply lintegral_eq_zero_of_ae_eq_zero
        filter_upwards [hPcount] with ω hω
        exact Set.indicator_of_notMem (fun hu => (hUeq ω).mp hu hω) _
      rw [ae_iff, show {m : CriticalMarkedField | ¬ (m.1 []).1 = 2} =
          ⋃ i : ℕ, {m | (m.1 []).1 ≠ 2 ∧ m.2 0 = i} by ext m; simp]
      exact measure_iUnion_null hu
    have heq : E j =ᵐ[Q] {m : CriticalMarkedField | m.1 ∈ C ∧
        criticalSpineAddress m.2 1 = [j]} := by
      filter_upwards [hQroot] with m hroot
      simp only [E, Set.mem_ofPred_eq, criticalSpineAddress, List.nil_append, List.cons.injEq,
        and_true, htest m.1 hroot]
      exact propext (and_congr_left fun h => by simp [D, h])
    have hgj : Measurable (fun r => g (d j r)) := hg.comp (hd j)
    rw [measure_congr heq, criticalMarkedTiltedFieldLaw_generation_spine_selection 0 1 [j] C hC,
      ← lintegral_indicator hC', ← fieldLaw_map_root R, lintegral_map hgj
        (measurable_pi_apply [])]
    apply lintegral_congr_ae
    filter_upwards [hPcount] with ω hω
    have ht := htest ω hω
    dsimp only [g]
    by_cases h : d j (ω []) ∈ A
    · rw [Set.indicator_of_mem (ht.mpr h), Set.indicator_of_mem h]
      simp [criticalTiltedVertexWeight, degree_tree, hω, hj₁, hj₂, criticalBinaryTilt, d]
    · exact (Set.indicator_of_notMem (fun hh => h (ht.mp hh)) _).trans
        (Set.indicator_of_notMem h _).symm
  have hg₁ : Measurable (fun r => g (d 1 r)) := hg.comp (hd 1)
  rw [hsplit, hbranch 1 (by decide) (by decide), hbranch 2 (by decide) (by decide),
    ← lintegral_add_left hg₁]
  apply lintegral_congr_ae
  filter_upwards [hcount] with r hr
  rcases r with ⟨k, z⟩
  change k = 2 at hr
  subst k
  simp [Fin.sum_univ_two, d]

/-- The tilted critical binary walk is centered. -/
private theorem integral_id_criticalBinaryStepLaw :
    ∫ z, z ∂criticalBinaryStepLaw = 0 := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [hmean]
  have h := critical_memLp_mean_nondeg (Measure.dirac 2) hm
  simp only [hmean] at h
  rw [binaryReverseExit_criticalBinaryStepLaw_eq]
  exact h.2.1

/-- The tilted critical binary step law has every finite moment. -/
private theorem memLp_id_criticalBinaryStepLaw (p : ℝ≥0) :
    MemLp (fun z : ℝ => z) p criticalBinaryStepLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  obtain ⟨n, hn⟩ := exists_nat_ge (p : ℝ)
  apply MemLp.mono_exponent (q := (n : ℝ≥0∞)) ?_ (by exact_mod_cast hn)
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [hmean]
  have hlaw := tiltedStepLaw_sharedShiftLaw_critical (Measure.dirac 2) hm
  simp only [hmean] at hlaw
  rw [binaryReverseExit_criticalBinaryStepLaw_eq]
  unfold sharedShiftCriticalBinaryLaw
  rw [hlaw]
  by_cases hn0 : n = 0
  · subst n
    simp only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
    fun_prop
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0
  rw [← memLp_norm_rpow_iff (f := fun x : ℝ => x) (p := (n : ℝ≥0∞))
    (q := (n : ℝ≥0∞)) (by fun_prop) hn' (by simp)]
  rw [ENNReal.div_self hn' (by simp), memLp_one_iff_integrable]
  let c : ℝ := sharedShiftCriticalRate 2 * 2 / (1 + sharedShiftCriticalRate 2)
  let a : ℝ := (1 + sharedShiftCriticalRate 2) / 2
  have ha : 0 < a := by
    have hrate := sharedShiftCriticalRate_pos (d := (2 : ℝ≥0∞)) (by norm_num)
    dsimp [a]
    positivity
  have hrate : 0 ≤ sharedShiftCriticalRate (2 : ℝ≥0∞) :=
    (sharedShiftCriticalRate_pos (by norm_num)).le
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  rw [integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hi := (integrable_doubleExp c a ha n).norm
  convert hi using 1
  ext x
  rw [ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hc,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, Real.rpow_natCast]
  dsimp [a, c]
  ring_nf

open scoped Classical in
/-- The point measure of first strict upper-exit addresses before a lower exit. -/
private abbrev highBarrierExitAddressMeasure
    (L x : ℝ) (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
      Measure.dirac u

open scoped Classical in
/-- The point measure of first strict upper-exit addresses without killing below zero. -/
private abbrev nonkilledHighBarrierExitAddressMeasure (L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good killed first-exit addresses at the source sibling barrier. -/
private abbrev highBarrierGoodExitAddressMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧
        L < position x ω u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
      Measure.dirac u

open scoped Classical in
/-- The good nonkilled first-exit addresses at the source sibling barrier. -/
private abbrev nonkilledHighBarrierGoodExitAddressMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure Address :=
  Measure.sum fun n : ℕ =>
    ∑ u ∈ (generation (tree ω) n).filter (fun u =>
      ((∀ k < u.length, position x ω (u.take k) ≤ L) ∧ L < position x ω u) ∧
      GoodSiblingPath criticalBinaryTilt (L + 2 * Real.log κ / criticalBinaryTilt) x ω u),
      Measure.dirac u

open scoped Classical in
/-- The counting measure of overshoots at first strict upper exits without lower killing. -/
private abbrev nonkilledHighBarrierOvershootMeasure (L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  (nonkilledHighBarrierExitAddressMeasure L x ω).map (fun u => position x ω u - L)

open scoped Classical in
/-- The good killed overshoot measure at sibling parameter `κ ≥ 1`. -/
private abbrev highBarrierGoodOvershootMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  (highBarrierGoodExitAddressMeasure κ L x ω).map (fun u => position x ω u - L)

open scoped Classical in
/-- The good nonkilled overshoot measure at sibling parameter `κ ≥ 1`. -/
private abbrev nonkilledHighBarrierGoodOvershootMeasure (κ L x : ℝ)
    (ω : ReproductionField) : Measure ℝ :=
  (nonkilledHighBarrierGoodExitAddressMeasure κ L x ω).map (fun u => position x ω u - L)

/-- The critical binary reproduction has unit exponential intensity at its critical tilt. -/
private theorem exponentialIntensity_sharedShiftCriticalBinaryLaw_binarySpinal :
    exponentialIntensity sharedShiftCriticalBinaryLaw (sharedShiftCriticalTilt 2) = 1 := by
  have hmean : offspringMean (Measure.dirac (2 : ℕ)) = 2 := by simp [offspringMean]
  have hm : 1 < (offspringMean (Measure.dirac (2 : ℕ))).toReal := by
    simp [hmean]
  simpa only [hmean, sharedShiftCriticalBinaryLaw] using
    exponentialIntensity_sharedShiftLaw_criticalTilt (Measure.dirac 2) hm

end BGW.BranchingRandomWalk
