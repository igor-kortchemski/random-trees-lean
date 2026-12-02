/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase

/-!
# The assembled tilted marked field for a general reproduction law

The one-step law is the original litter law biased by the exponential weight of the selected
child, with counting measure on the child index. Under unit exponential intensity it is a
probability law. Independent marked steps are grafted along the selected ray of an independent
original field.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance tscLawAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscLawAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

/-! ### Raw counterparts of the public densities and attachment laws -/

private def tscVertexWeight (ρ x : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  if u.length = n ∧ Present (tree ω) u then
    ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0

private def tscGenerationDensity (ρ x : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, tscVertexWeight ρ x n ω u

private def tscStoppedDensity (ρ L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, if criticalFirstUpperExit L x ω u then
    ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0

private def tscOffSpineProductLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (d : CriticalStoppedSpineData) : Measure ((ℕ × ℕ) → ReproductionField) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    fieldLaw R else Measure.dirac criticalEmptyField

private def tscOffSpineAttachLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)) :=
  (tscOffSpineProductLaw R d).map (fun fields => (d, fields))

private def tscStoppedOffSpineProductLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure ((ℕ × ℕ) → Address → CriticalObservedReproduction) :=
  Measure.infinitePi fun kj => if criticalOffSpineSibling d kj then
    (fieldLaw R).map (criticalUpperLineRestriction
      (L - criticalStoppedSiblingPosition x d kj) 0)
  else Measure.dirac (fun _ => Sum.inr ())

private def tscStoppedOffSpineAttachLaw (R : Measure Reproduction) [IsProbabilityMeasure R]
    (L x : ℝ) (d : CriticalStoppedSpineData) :
    Measure (CriticalStoppedSpineData ×
      ((ℕ × ℕ) → Address → CriticalObservedReproduction)) :=
  (tscStoppedOffSpineProductLaw R L x d).map (fun fields => (d, fields))

private instance tscOffSpineProductLaw_probability (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (tscOffSpineProductLaw R d) := by
  unfold tscOffSpineProductLaw
  infer_instance

private instance tscStoppedOffSpineProductLaw_probability (L x : ℝ)
    (d : CriticalStoppedSpineData) :
    IsProbabilityMeasure (tscStoppedOffSpineProductLaw R L x d) := by
  unfold tscStoppedOffSpineProductLaw
  infer_instance

/-! ### Measurability of the raw densities and attachment laws -/

private theorem tscProof_measurable_generationDensity (ρ x : ℝ) (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (tscGenerationDensity ρ x n) := by
  refine @measurable_tsc_tsum ReproductionField
    (criticalGenerationMeasurableSpace n)
    (fun u ω => tscVertexWeight ρ x n ω u) (fun u => ?_)
  by_cases hu : u.length = n
  · have hpres : MeasurableSet[criticalGenerationMeasurableSpace n]
        {ω | tscObservedPresent (criticalGenerationRestriction n ω) u} :=
      measurableSet_tsc_preimage_comap _ _ (measurableSet_tscObservedPresent u)
    have hv : Measurable (fun obs : Address → CriticalObservedReproduction =>
        tscObservedPosition x obs u) :=
      (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
    have hpos : Measurable[criticalGenerationMeasurableSpace n]
        (fun ω => tscObservedPosition x (criticalGenerationRestriction n ω) u) :=
      measurable_tsc_comp_comap _ _ hv
    have heq : (fun ω => tscVertexWeight ρ x n ω u) = fun ω =>
        if tscObservedPresent (criticalGenerationRestriction n ω) u then
          ENNReal.ofReal (Real.exp (ρ *
            (tscObservedPosition x (criticalGenerationRestriction n ω) u - x))) else 0 := by
      funext ω
      by_cases hp : Present (tree ω) u
      · have hpobs := (tsc_observedPresent_generation n u hu.le ω).mpr hp
        have hposval := tsc_observedPosition_generation n u hu.le x ω hp
        simp [tscVertexWeight, hu, hp, hpobs, hposval]
      · have hpobs := (tsc_observedPresent_generation n u hu.le ω).not.mpr hp
        simp [tscVertexWeight, hu, hp, hpobs]
    rw [heq]
    exact Measurable.ite hpres (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hpos.sub measurable_const)))) measurable_const
  · simp [tscVertexWeight, hu]

private theorem tscProof_measurable_stoppedDensity (ρ L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (tscStoppedDensity ρ L x) := by
  refine @measurable_tsc_tsum ReproductionField
    (criticalUpperLineMeasurableSpace L x)
    (fun u ω => if criticalFirstUpperExit L x ω u then
      ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0)
    (fun u => ?_)
  let term : (Address → CriticalObservedReproduction) → ℝ≥0∞ := fun obs =>
    if tscObservedFirstUpper L x obs u then ENNReal.ofReal (Real.exp
      (ρ * (tscObservedPosition x obs u - x))) else 0
  have hpos : Measurable (fun obs : Address → CriticalObservedReproduction =>
      tscObservedPosition x obs u) :=
    (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hterm : Measurable term := Measurable.ite
    (measurableSet_tscObservedFirstUpper L x u)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (hpos.sub measurable_const)))) measurable_const
  have hm := measurable_tsc_comp_comap (criticalUpperLineRestriction L x) term hterm
  convert hm using 1
  funext ω
  change (if criticalFirstUpperExit L x ω u then ENNReal.ofReal (Real.exp
    (ρ * (position x ω u - x))) else 0) = term (criticalUpperLineRestriction L x ω)
  by_cases hf : criticalFirstUpperExit L x ω u
  · have ho : tscObservedFirstUpper L x (criticalUpperLineRestriction L x ω) u :=
      (tsc_firstUpper_iff L x ω u).mpr hf
    have hp := tsc_observedPosition_upper L x ω u hf.2.1 ho.1
    simp only [term, hf, ho, hp]
  · have ho : ¬tscObservedFirstUpper L x (criticalUpperLineRestriction L x ω) u := by
      intro h
      exact hf ((tsc_firstUpper_iff L x ω u).mp h)
    simp [term, hf, ho]

private theorem tscProof_measurable_offSpineAttachLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] : Measurable (tscOffSpineAttachLaw R) := by
  have hprod : Measurable (tscOffSpineProductLaw R) := by
    unfold tscOffSpineProductLaw
    apply measurable_tsc_infinitePi
    intro kj
    exact Measurable.ite (tsc_measurableSet_offSpineSibling kj)
      measurable_const measurable_const
  exact measurable_tsc_map_of_joint_kernel _ hprod _ measurable_id

private theorem tscProof_measurable_stoppedOffSpineAttachLaw (R : Measure Reproduction)
    [IsProbabilityMeasure R] (L x : ℝ) : Measurable (tscStoppedOffSpineAttachLaw R L x) := by
  have hprod : Measurable (tscStoppedOffSpineProductLaw R L x) := by
    unfold tscStoppedOffSpineProductLaw
    apply measurable_tsc_infinitePi
    intro kj
    apply Measurable.ite (tsc_measurableSet_offSpineSibling kj) _ measurable_const
    apply measurable_tsc_map_of_joint
    apply Measurable.of_eval
    intro u
    exact tsc_measurable_upperLine_eval
      ((measurable_const.sub (tsc_measurable_stoppedSiblingPosition x kj)).comp
        measurable_fst) measurable_snd u
  exact measurable_tsc_map_of_joint_kernel _ hprod _ measurable_id

private theorem tscGenerationDensity_zero (ρ x : ℝ) (ω : ReproductionField) :
    tscGenerationDensity ρ x 0 ω = 1 := by
  unfold tscGenerationDensity
  rw [tsum_eq_single []]
  · simp [tscVertexWeight]
  · intro u hu
    have hlen : u.length ≠ 0 := by
      cases u with
      | nil => contradiction
      | cons j u => simp
    simp [tscVertexWeight, hlen]

/-! ### The marked step law -/

private abbrev TscMarkedStep := Reproduction × ℕ

private def tscValidMarkedStep (p : Reproduction × ℕ) : Prop :=
  1 ≤ p.2 ∧ p.2 ≤ p.1.1

private def tscMarkedStepWeight (ρ : ℝ) (p : Reproduction × ℕ) : ℝ≥0∞ :=
  if tscValidMarkedStep p then ENNReal.ofReal (Real.exp (ρ * (p.1.2 (p.2 - 1)))) else 0

private def tscMarkedStepLaw (R : Measure Reproduction) (ρ : ℝ) : Measure TscMarkedStep :=
  (R.prod Measure.count).withDensity (tscMarkedStepWeight ρ)

private theorem measurableSet_tscValidMarkedStep :
    MeasurableSet {p : Reproduction × ℕ | tscValidMarkedStep p} := by
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))

private theorem measurable_tscMarkedStepWeight (ρ : ℝ) :
    Measurable (tscMarkedStepWeight ρ) := by
  apply Measurable.ite measurableSet_tscValidMarkedStep _ measurable_const
  have heval : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
    measurable_from_prod_countable_left fun j : ℕ =>
      ((measurable_pi_apply (j - 1)).comp measurable_snd :
      Measurable (fun r : Reproduction => r.2 (j - 1)))
  exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul heval))

private theorem tsc_valid_child_sum_general (r : Reproduction) (g : ℝ → ℝ≥0∞) :
    (∑' j : ℕ, if 1 ≤ j ∧ j ≤ r.1 then g (r.2 (j - 1)) else 0) =
      ∑ i : Fin r.1, g (r.2 i) := by
  let e : Fin r.1 ≃ {j : ℕ // 1 ≤ j ∧ j ≤ r.1} :=
    { toFun := fun i => ⟨i.val + 1, by omega⟩
      invFun := fun j => ⟨j.val - 1, by omega⟩
      left_inv := by intro i; ext; simp
      right_inv := by intro j; ext; simp; omega }
  let w : ℕ → ℝ≥0∞ := fun j => g (r.2 (j - 1))
  calc
    _ = ∑' j : {j : ℕ // 1 ≤ j ∧ j ≤ r.1}, w j := by
      calc
        _ = ∑' j : ℕ, Set.indicator {j : ℕ | 1 ≤ j ∧ j ≤ r.1} w j := by
          apply tsum_congr
          intro j
          by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;> simp [w, hj]
        _ = _ := (tsum_subtype {j : ℕ | 1 ≤ j ∧ j ≤ r.1} w).symm
    _ = ∑' i : Fin r.1, w (e i) := (Equiv.tsum_eq e _).symm
    _ = ∑ i : Fin r.1, g (r.2 i) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i _
      simp [w, e]

private theorem tsc_valid_child_sum (ρ : ℝ) (r : Reproduction) :
    (∑' j : ℕ, tscMarkedStepWeight ρ (r, j)) =
      ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (ρ * r.2 i)) := by
  calc
    _ = ∑' j : ℕ, if 1 ≤ j ∧ j ≤ r.1 then
        ENNReal.ofReal (Real.exp (ρ * r.2 (j - 1))) else 0 := by
      apply tsum_congr
      intro j
      by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;>
        simp [tscMarkedStepWeight, tscValidMarkedStep, hj]
    _ = _ := tsc_valid_child_sum_general r (fun z => ENNReal.ofReal (Real.exp (ρ * z)))

/-- Unit exponential intensity is exactly the normalization of the marked step law. -/
private theorem tscMarkedStepLaw_probability (hI : exponentialIntensity R ρ = 1) :
    IsProbabilityMeasure (tscMarkedStepLaw R ρ) := by
  refine ⟨?_⟩
  have hmeas : Measurable (tscMarkedStepWeight ρ) := measurable_tscMarkedStepWeight ρ
  have htotal :
      ((R.prod Measure.count).withDensity (tscMarkedStepWeight ρ)) Set.univ = 1 := by
    calc
      ((R.prod Measure.count).withDensity (tscMarkedStepWeight ρ)) Set.univ =
          ∫⁻ r : Reproduction, ∑' j : ℕ, tscMarkedStepWeight ρ (r, j) ∂R := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
          lintegral_prod _ hmeas.aemeasurable]
        apply lintegral_congr
        intro r
        exact lintegral_count _
      _ = ∫⁻ r : Reproduction, ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (ρ * r.2 i)) ∂R := by
        apply lintegral_congr
        intro r
        exact tsc_valid_child_sum ρ r
      _ = exponentialIntensity R ρ := by
        rw [exponentialIntensity, lintegral_intensity]
        fun_prop
      _ = 1 := hI
  rw [tscMarkedStepLaw, htotal]

omit [IsProbabilityMeasure R] in
private theorem ae_tscMarkedStepLaw_valid :
    ∀ᵐ p ∂tscMarkedStepLaw R ρ, tscValidMarkedStep p := by
  rw [tscMarkedStepLaw]
  rw [ae_withDensity_iff (measurable_tscMarkedStepWeight ρ)]
  filter_upwards with p hp
  by_cases h : tscValidMarkedStep p
  · exact h
  · exfalso
    apply hp
    simp [tscMarkedStepWeight, h]

/-! ### Assembly along the selected ray -/

private def tscSpinalField (x : ℕ → TscMarkedStep) (f : ReproductionField) :
    ReproductionField :=
  fun u => if u = criticalSpineAddress (fun n => (x n).2) u.length then
    (x u.length).1 else f u

private def tscAssemble (z : (ℕ → TscMarkedStep) × ReproductionField) : CriticalMarkedField :=
  (tscSpinalField z.1 z.2, fun n => (z.1 n).2)

/-- The assembled tilted marked field law. The unit-intensity proof only supplies the
probability instance that `Measure.infinitePi` requires of the marked step law. -/
@[nolint unusedArguments]
private def tscTiltedLaw (R : Measure Reproduction) [IsProbabilityMeasure R] (ρ : ℝ)
    (hI : exponentialIntensity R ρ = 1) : Measure CriticalMarkedField :=
  haveI : IsProbabilityMeasure (tscMarkedStepLaw R ρ) := tscMarkedStepLaw_probability hI
  ((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R)).map tscAssemble

private theorem measurable_tscSpinalField : Measurable (fun z :
    (ℕ → TscMarkedStep) × ReproductionField => tscSpinalField z.1 z.2) := by
  apply Measurable.of_eval
  intro u
  have haddr : Measurable (fun z : (ℕ → TscMarkedStep) × ReproductionField =>
      criticalSpineAddress (fun n => (z.1 n).2) u.length) :=
    (measurable_tscSpineAddress u.length).comp
      (Measurable.of_eval fun n =>
        measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst))
  apply Measurable.ite (measurableSet_eq_fun measurable_const haddr) _ _
  · exact measurable_fst.comp ((measurable_pi_apply u.length).comp measurable_fst)
  · exact (measurable_pi_apply u).comp measurable_snd

private theorem measurable_tscAssemble : Measurable tscAssemble :=
  measurable_tscSpinalField.prodMk
    (Measurable.of_eval fun n =>
      measurable_snd.comp ((measurable_pi_apply n).comp measurable_fst))

private theorem tscSpineAddress_cons (spine : ℕ → ℕ) (n : ℕ) :
    criticalSpineAddress spine (n + 1) =
      spine 0 :: criticalSpineAddress (fun k => spine (k + 1)) n := by
  induction n generalizing spine with
  | zero => rfl
  | succ n ih =>
      rw [criticalSpineAddress_succ, ih]
      rfl

private theorem tsc_subfield_spinalField (x : ℕ → TscMarkedStep)
    (f : ReproductionField) : subfield (tscSpinalField x f) (x 0).2 =
      tscSpinalField (fun n => x (n + 1)) (subfield f (x 0).2) := by
  funext u
  simp only [tscSpinalField, subfield, List.length_cons]
  have haddr : (x 0).2 :: u = criticalSpineAddress (fun n => (x n).2) (u.length + 1) ↔
      u = criticalSpineAddress (fun n => (x (n + 1)).2) u.length := by
    rw [tscSpineAddress_cons]
    simp
  by_cases hu : (x 0).2 :: u = criticalSpineAddress (fun n => (x n).2) (u.length + 1)
  · rw [ite_eq_left hu, ite_eq_left (haddr.mp hu)]
  · rw [ite_eq_right hu, ite_eq_right (fun h => hu (haddr.mpr h))]

private theorem tsc_present_spine (x : ℕ → TscMarkedStep)
    (hx : ∀ n, tscValidMarkedStep (x n)) (f : ReproductionField) (n : ℕ) :
    Present (tree (tscSpinalField x f)) (criticalSpineAddress (fun k => (x k).2) n) := by
  induction n generalizing x f with
  | zero => trivial
  | succ n ih =>
      have hj : 1 ≤ (x 0).2 ∧ (x 0).2 ≤ (tscSpinalField x f []).1 := by
        simpa [tscValidMarkedStep, tscSpinalField, criticalSpineAddress] using hx 0
      rw [tscSpineAddress_cons, present_cons, child_tree_eq _ hj]
      refine ⟨hj.1, hj.2, ?_⟩
      rw [tsc_subfield_spinalField]
      exact ih (fun k => x (k + 1)) (fun k => hx (k + 1)) (subfield f (x 0).2)

private theorem tscTiltedLaw_probability (hI : exponentialIntensity R ρ = 1) :
    IsProbabilityMeasure (tscTiltedLaw R ρ hI) := by
  let _ := tscMarkedStepLaw_probability hI
  unfold tscTiltedLaw
  infer_instance

private theorem measurableSet_tscRay :
    MeasurableSet {m : CriticalMarkedField | ∀ n : ℕ,
      Present (tree m.1) (criticalSpineAddress m.2 n)} := by
  rw [show {m : CriticalMarkedField | ∀ n : ℕ,
      Present (tree m.1) (criticalSpineAddress m.2 n)} =
    ⋂ n : ℕ, {m | Present (tree m.1) (criticalSpineAddress m.2 n)} by ext m; simp]
  apply MeasurableSet.iInter
  intro n
  have hp : MeasurableSet {p : ReproductionField × Address | Present (tree p.1) p.2} := by
    rw [show {p : ReproductionField × Address | Present (tree p.1) p.2} =
      ⋃ u : Address, {p | p.2 = u ∧ Present (tree p.1) u} by
      ext p; simp [eq_comm]]
    apply MeasurableSet.iUnion
    intro u
    exact ((measurableSet_singleton u).preimage measurable_snd).inter
      ((measurableSet_present u).preimage (measurable_tree.comp measurable_fst))
  exact hp.preimage (measurable_fst.prodMk
    ((measurable_tscSpineAddress n).comp measurable_snd))

private theorem ae_tscTiltedLaw_ray (hI : exponentialIntensity R ρ = 1) :
    ∀ᵐ m ∂tscTiltedLaw R ρ hI, ∀ n : ℕ, Present (tree m.1) (criticalSpineAddress m.2 n) := by
  let _ := tscMarkedStepLaw_probability hI
  let P := (Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R)
  have hseq : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ),
      ∀ n, tscValidMarkedStep (x n) := by
    rw [ae_all_iff]
    intro n
    rw [← ae_map_iff (measurable_pi_apply n).aemeasurable
      measurableSet_tscValidMarkedStep, Measure.infinitePi_map_eval]
    exact ae_tscMarkedStepLaw_valid
  have hp : ∀ᵐ z ∂P, ∀ n, tscValidMarkedStep (z.1 n) :=
    (measurePreserving_fst (μ := Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ))
      (ν := fieldLaw R)).quasiMeasurePreserving.ae hseq
  rw [tscTiltedLaw, ae_map_iff measurable_tscAssemble.aemeasurable measurableSet_tscRay]
  exact hp.mono fun z hz n => tsc_present_spine z.1 hz z.2 n

/-! ### Increments and positions along the ray -/

private def tscMarkedIncrement (p : TscMarkedStep) : ℝ := p.1.2 (p.2 - 1)

private theorem measurable_tscMarkedIncrement : Measurable tscMarkedIncrement := by
  exact measurable_from_prod_countable_left fun j : ℕ =>
    ((measurable_pi_apply (j - 1)).comp measurable_snd :
      Measurable (fun r : Reproduction => r.2 (j - 1)))

private theorem tscMarkedStepLaw_map_increment (hI : exponentialIntensity R ρ = 1) :
    (tscMarkedStepLaw R ρ).map tscMarkedIncrement = tiltedStepLaw R ρ := by
  rw [tiltedStepLaw_of_exponentialIntensity_eq_one _ hI, weightedIntensity]
  apply Measure.ext
  intro A hA
  rw [tscMarkedStepLaw, Measure.map_apply measurable_tscMarkedIncrement hA,
    withDensity_apply _ (measurable_tscMarkedIncrement hA), withDensity_apply _ hA]
  let g : ℝ → ℝ≥0∞ := fun z => A.indicator
    (fun z => ENNReal.ofReal (Real.exp (ρ * z))) z
  have hg : Measurable g := (ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).indicator hA
  have hpoint (p : Reproduction × ℕ) :
      (tscMarkedIncrement ⁻¹' A).indicator (tscMarkedStepWeight ρ) p =
        if tscValidMarkedStep p then g (tscMarkedIncrement p) else 0 := by
    by_cases hp : tscValidMarkedStep p
    · by_cases hz : tscMarkedIncrement p ∈ A <;>
        simp [tscMarkedStepWeight, tscMarkedIncrement, g, hp, Set.indicator]
    · simp [tscMarkedStepWeight, hp]
  rw [← lintegral_indicator (measurable_tscMarkedIncrement hA)]
  simp_rw [hpoint]
  let F : Reproduction × ℕ → ℝ≥0∞ := fun p =>
    if tscValidMarkedStep p then g (tscMarkedIncrement p) else 0
  have hF : Measurable F := Measurable.ite measurableSet_tscValidMarkedStep
    (hg.comp measurable_tscMarkedIncrement) measurable_const
  change (∫⁻ p, F p ∂R.prod Measure.count) = _
  rw [lintegral_prod _ hF.aemeasurable]
  simp_rw [F, lintegral_count]
  calc
    (∫⁻ r : Reproduction, ∑' j : ℕ, if tscValidMarkedStep (r, j) then
      g (tscMarkedIncrement (r, j)) else 0 ∂R) =
      ∫⁻ r : Reproduction, ∑ i : Fin r.1, g (r.2 i) ∂R := by
        apply lintegral_congr
        intro r
        have hchild (j : ℕ) : (if tscValidMarkedStep (r, j) then
            g (tscMarkedIncrement (r, j)) else 0) =
            if 1 ≤ j ∧ j ≤ r.1 then g (r.2 (j - 1)) else 0 := by
          by_cases hj : 1 ≤ j ∧ j ≤ r.1 <;>
            simp [tscValidMarkedStep, tscMarkedIncrement, hj]
        simp_rw [hchild]
        exact tsc_valid_child_sum_general r g
    _ = ∫⁻ y, g y ∂intensity R := (lintegral_intensity _ hg).symm
    _ = ∫⁻ y in A, ENNReal.ofReal (Real.exp (ρ * y)) ∂intensity R := by
      rw [lintegral_indicator hA]

private theorem tsc_infinitePi_increments (hI : exponentialIntensity R ρ = 1)
    [IsProbabilityMeasure (tscMarkedStepLaw R ρ)] :
    letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
    (Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).map
      (fun x n => tscMarkedIncrement (x n)) =
      Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R ρ) := by
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => tscMarkedStepLaw R ρ)
    (f := fun _ => tscMarkedIncrement) (fun _ => measurable_tscMarkedIncrement)]
  congr 1
  funext n
  exact tscMarkedStepLaw_map_increment hI

private theorem tsc_position_append_singleton (x : ℝ) (f : ReproductionField)
    (u : Address) (j : ℕ) :
    position x f (u ++ [j]) = position x f u + (f u).2 (j - 1) := by
  induction u generalizing x f with
  | nil => simp [position_cons]
  | cons i u ih =>
      simp only [List.cons_append, position_cons]
      rw [ih]
      rfl

private theorem tsc_position_spine (x : ℝ) (seq : ℕ → TscMarkedStep)
    (f : ReproductionField) (n : ℕ) :
    position x (tscSpinalField seq f) (criticalSpineAddress (fun k => (seq k).2) n) =
      walkPositions x (fun k => tscMarkedIncrement (seq k)) n := by
  induction n with
  | zero => simp [position_nil, criticalSpineAddress]
  | succ n ih =>
      rw [criticalSpineAddress_succ, tsc_position_append_singleton, ih, walkPositions_succ]
      simp [tscSpinalField, tscMarkedIncrement]

private theorem tscTiltedLaw_map_positions (hI : exponentialIntensity R ρ = 1) (x : ℝ) :
    letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
    (tscTiltedLaw R ρ hI).map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R ρ)).map (walkPositions x) := by
  let _ := tscMarkedStepLaw_probability hI
  have hpos := measurable_tscMarkedPositions x
  have hinc : Measurable (fun z : (ℕ → TscMarkedStep) × ReproductionField =>
      fun n => tscMarkedIncrement (z.1 n)) :=
    Measurable.of_eval fun n => measurable_tscMarkedIncrement.comp
      ((measurable_pi_apply n).comp measurable_fst)
  have hwalk : Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ) :=
    Measurable.of_eval fun n => measurable_walkPositions x n
  have hincseq : Measurable (fun z : ℕ → TscMarkedStep =>
      fun n => tscMarkedIncrement (z n)) :=
    Measurable.of_eval fun n => measurable_tscMarkedIncrement.comp (measurable_pi_apply n)
  have hinner :
      (((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R)).map
        (fun z n => tscMarkedIncrement (z.1 n))) =
      (Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).map
        (fun z n => tscMarkedIncrement (z n)) := by
    calc
      _ = ((((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod
        (fieldLaw R)).map Prod.fst)).map (fun z n => tscMarkedIncrement (z n)) :=
        (Measure.map_map hincseq measurable_fst).symm
      _ = _ := by rw [Measure.map_fst_prod]; simp
  calc
    (tscTiltedLaw R ρ hI).map (fun m n => criticalMarkedPosition x m n) =
        (((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod
          (fieldLaw R)).map tscAssemble).map (fun m n => criticalMarkedPosition x m n) := rfl
    _ = ((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R)).map
          (fun z => walkPositions x (fun n => tscMarkedIncrement (z.1 n))) := by
      rw [Measure.map_map hpos measurable_tscAssemble]
      congr 1
      funext z n
      exact tsc_position_spine x z.1 z.2 n
    _ = (((Measure.infinitePi (fun _ : ℕ => tscMarkedStepLaw R ρ)).prod (fieldLaw R)).map
          (fun z n => tscMarkedIncrement (z.1 n))).map (walkPositions x) :=
        (Measure.map_map hwalk hinc).symm
    _ = _ := by rw [hinner, tsc_infinitePi_increments hI]

/-- Crossing of the driving walk transfers to the marked positions of the assembled law. -/
private theorem ae_tscTiltedLaw_crossing (hI : exponentialIntensity R ρ = 1) (x L : ℝ)
    (hcross : letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
        isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
      ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => tiltedStepLaw R ρ),
        ∃ n : ℕ, L < walkPositions x ξ n) :
    ∀ᵐ m ∂tscTiltedLaw R ρ hI, ∃ n : ℕ, L < criticalMarkedPosition x m n := by
  have hpos := measurable_tscMarkedPositions x
  have hset : MeasurableSet {S : ℕ → ℝ | ∃ n, L < S n} := by
    rw [show {S : ℕ → ℝ | ∃ n, L < S n} = ⋃ n : ℕ, {S | L < S n} by ext S; simp]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_pi_apply n)
  have hwalk : Measurable (fun ξ : ℕ → ℝ => walkPositions x ξ) :=
    Measurable.of_eval fun n => measurable_walkPositions x n
  rw [← ae_map_iff hpos.aemeasurable hset, tscTiltedLaw_map_positions hI x,
    ae_map_iff hwalk.aemeasurable hset]
  exact hcross

end BGW.BranchingRandomWalk
