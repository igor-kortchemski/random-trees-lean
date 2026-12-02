/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxObservation

/-!
# First-exit selection and stopped projections for tilted spinal changes

A first upper exit hides the complete subtree at its address, so selection there reduces to
fixed-address selection on the coordinates outside that subtree. The selected exit is the
stopped spine address when the marked spine crosses. Relative-barrier stopped projections
transport conditional raw off-spine laws to stopped ones.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite BGW.Probability

private local instance tscStoppedAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscStoppedAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

/-! ### Paths outside a subtree -/

private theorem tsc_path_congr {ω η : ReproductionField} (v : Address)
    (heq : ∀ k : Fin v.length, ω (tscAncestor v k) = η (tscAncestor v k)) :
    (Present (tree ω) v ↔ Present (tree η) v) ∧ ∀ x, position x ω v = position x η v := by
  induction v generalizing ω η with
  | nil => simp
  | cons j v ih =>
    have hr : ω [] = η [] := heq ⟨0, by simp⟩
    have htail := ih (ω := subfield ω j) (η := subfield η j)
      (fun k => heq k.succ)
    constructor
    · simp only [present_cons, degree_tree, hr]
      by_cases hj : 1 ≤ j ∧ j ≤ (η []).1
      · have hj' : 1 ≤ j ∧ j ≤ (ω []).1 := hr ▸ hj
        rw [child_tree_eq _ hj, child_tree_eq _ hj']
        exact and_congr_right fun _ => and_congr_right fun _ => htail.1
      · tauto
    · intro x
      simp only [position_cons, hr]
      exact htail.2 _

private theorem tsc_path_congr_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: tscAncestor v k) :
    let η := tscExtendOutside u (tscOutsideField u ω)
    (Present (tree η) v ↔ Present (tree ω) v) ∧ ∀ x, position x η v = position x ω v := by
  apply tsc_path_congr
  intro k
  simp [tscExtendOutside, tscOutsideField, hv k]

private theorem tsc_path_congr_prefix_extendOutside (u v : Address) (ω : ReproductionField)
    (hv : ∀ k : Fin v.length, ¬ u <+: tscAncestor v k) (j : ℕ) :
    let η := tscExtendOutside u (tscOutsideField u ω)
    ∀ x, position x η (v.take j) = position x ω (v.take j) := by
  apply (tsc_path_congr_extendOutside u _ ω ?_).2
  intro k
  have hk : k.val < v.length := k.isLt.trans_le (by
    rw [List.length_take]
    exact Nat.min_le_right _ _)
  have hkj : k.val ≤ j := by
    exact k.isLt.le.trans (List.length_take_le j v)
  simpa only [tscAncestor, List.take_take, Nat.min_eq_left hkj] using hv ⟨k.val, hk⟩

private theorem tsc_firstExit_extendOutside (L x : ℝ) (u : Address) (ω : ReproductionField) :
    criticalFirstUpperExit L x (tscExtendOutside u (tscOutsideField u ω)) u ↔
      criticalFirstUpperExit L x ω u := by
  have hu (k : Fin u.length) : ¬ u <+: tscAncestor u k :=
    fun h => (not_le_of_gt k.isLt) (by simpa only [tscAncestor_length] using h.length_le)
  unfold criticalFirstUpperExit
  rw [(tsc_path_congr_extendOutside u u ω hu).1, (tsc_path_congr_extendOutside u u ω hu).2 x]
  simp_rw [tsc_path_congr_prefix_extendOutside u u ω hu]

private theorem tsc_upperLine_extendOutside (L x : ℝ) (u : Address) (ω : ReproductionField)
    (hu : criticalFirstUpperExit L x ω u) :
    criticalUpperLineRestriction L x (tscExtendOutside u (tscOutsideField u ω)) =
      criticalUpperLineRestriction L x ω := by
  let η := tscExtendOutside u (tscOutsideField u ω)
  have hη := (tsc_firstExit_extendOutside L x u ω).mpr hu
  funext v
  change criticalUpperLineRestriction L x η v = _
  by_cases hv : u <+: v
  · have htake := List.prefix_iff_eq_take.mp hv
    have hhidden (ζ : ReproductionField) (hζ : L < position x ζ u) :
        ¬ (Present (tree ζ) v ∧ ∀ k ≤ v.length, position x ζ (v.take k) ≤ L) := by
      intro h
      exact (not_le_of_gt hζ) ((congrArg (position x ζ) htake).le.trans
        (h.2 u.length hv.length_le))
    unfold criticalUpperLineRestriction
    rw [ite_eq_right (hhidden η hη.2.2), ite_eq_right (hhidden ω hu.2.2)]
  · have ha (k : Fin v.length) : ¬ u <+: tscAncestor v k :=
      fun h => hv (h.trans (List.take_prefix _ _))
    have hp := (tsc_path_congr_extendOutside u v ω ha).1
    have hval : η v = ω v := by simp [η, tscExtendOutside, tscOutsideField, hv]
    have hpos (k : ℕ) :
        position x η (v.take k) = position x ω (v.take k) :=
      tsc_path_congr_prefix_extendOutside u v ω ha k x
    have hband : (∀ k ≤ v.length, position x η (v.take k) ≤ L) ↔
        (∀ k ≤ v.length, position x ω (v.take k) ≤ L) :=
      forall_congr' fun k => imp_congr_right fun _ => by rw [hpos]
    unfold criticalUpperLineRestriction
    exact if_congr (and_congr hp hband) (congrArg (fun r => Sum.inl (restrictActive r)) hval)
      rfl

private theorem tsc_exitEvent_outside {L x : ℝ} (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    ∃ B : Set (TscOutside u → Reproduction), MeasurableSet B ∧
      tscOutsideField u ⁻¹' B = A ∩ {ω | criticalFirstUpperExit L x ω u} := by
  obtain ⟨A', hA', rfl⟩ := hA
  let B : Set ReproductionField :=
    criticalUpperLineRestriction L x ⁻¹' A' ∩ {ω | criticalFirstUpperExit L x ω u}
  have hB : MeasurableSet B :=
    (measurable_criticalUpperLineRestriction L x hA').inter (tsc_firstExit_measurableSet L x u)
  refine ⟨tscExtendOutside u ⁻¹' B, measurable_tscExtendOutside u hB, ?_⟩
  ext ω
  change (criticalUpperLineRestriction L x
      (tscExtendOutside u (tscOutsideField u ω)) ∈ A' ∧
      criticalFirstUpperExit L x (tscExtendOutside u (tscOutsideField u ω)) u) ↔
    (criticalUpperLineRestriction L x ω ∈ A' ∧ criticalFirstUpperExit L x ω u)
  rw [tsc_firstExit_extendOutside]
  exact and_congr_left fun hu => by rw [tsc_upperLine_extendOutside L x u ω hu]

/-! ### The stopped address -/

private theorem tsc_stop_eq_iff {L x : ℝ} (m : CriticalMarkedField)
    (hray : ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcross : ∃ n, L < criticalMarkedPosition x m n) (u : Address) :
    criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u ↔
      criticalSpineAddress m.2 u.length = u ∧ criticalFirstUpperExit L x m.1 u := by
  let s : Set ℕ := {n | L < criticalMarkedPosition x m n}
  let t := sInf s
  have heq : criticalUpperSpineTime L x m = t := rfl
  rw [heq]
  have ht : t ∈ s := Nat.sInf_mem hcross
  constructor
  · intro h
    have hlen : u.length = t := h ▸ length_criticalSpineAddress m.2 t
    refine ⟨by rw [hlen, h], h ▸ hray t, ?_, ?_⟩
    · intro k hk
      have hkt : k < t := hlen ▸ hk
      rw [← h, take_criticalSpineAddress m.2 hkt.le]
      exact le_of_not_gt (Nat.notMem_of_lt_sInf hkt)
    · have hhit : L < position x m.1 (criticalSpineAddress m.2 t) := ht
      rwa [h] at hhit
  · rintro ⟨hu, he⟩
    have hhit : u.length ∈ s := by
      change L < position x m.1 (criticalSpineAddress m.2 u.length)
      rw [hu]
      exact he.2.2
    have htle : t ≤ u.length := Nat.sInf_le hhit
    have hlt : ¬ t < u.length := by
      intro hlt
      have hb := he.2.1 t hlt
      rw [← hu, take_criticalSpineAddress m.2 htle] at hb
      exact (not_le_of_gt ht) hb
    have hlen := le_antisymm htle (le_of_not_gt hlt)
    rw [hlen, hu]

private theorem tsc_tiltedLaw_stopped_selection (hI : exponentialIntensity R ρ = 1)
    (L x : ℝ) (hcross : ∀ᵐ m ∂tscTiltedLaw R ρ hI, ∃ n : ℕ, L < criticalMarkedPosition x m n)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    tscTiltedLaw R ρ hI
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, (if criticalFirstUpperExit L x ω u then
        ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0) ∂fieldLaw R := by
  obtain ⟨B, hB, hA'⟩ := tsc_exitEvent_outside u A hA
  have hset : {m | m.1 ∈ A ∧
      criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =ᵐ[tscTiltedLaw R ρ hI]
      {m | tscOutsideField u m.1 ∈ B ∧ criticalSpineAddress m.2 u.length = u} := by
    filter_upwards [ae_tscTiltedLaw_ray hI, hcross] with m hray hcross
    apply propext
    change (_ ∧ _) ↔ (m.1 ∈ tscOutsideField u ⁻¹' B ∧ _)
    simp only [hA', Set.mem_inter_iff, Set.mem_ofPred_eq, tsc_stop_eq_iff m hray hcross]
    tauto
  rw [measure_congr hset, tsc_tiltedLaw_selection_outside hI x u B hB, hA']
  rw [Set.inter_comm A, ← Measure.restrict_restrict (tsc_firstExit_measurableSet L x u),
    ← lintegral_indicator (tsc_firstExit_measurableSet L x u)]
  apply lintegral_congr
  intro ω
  by_cases h : criticalFirstUpperExit L x ω u
  · simp [h, tscVertexWeight, h.1]
  · simp [h]

/-! ### Transfer through observations -/

private def tscUpperLineProjection (L x : ℝ) (o : TscMarkedObservation) :
    Address → CriticalObservedReproduction :=
  fun v => if ∀ k ≤ v.length,
    tscObservedPosition x (o.1 (v.length + 1)) (v.take k) ≤ L then o.1 (v.length + 1) v
  else Sum.inr ()

private theorem measurable_tscUpperLineProjection (L x : ℝ) :
    Measurable (tscUpperLineProjection L x) := by
  apply Measurable.of_eval
  intro v
  let g : TscMarkedObservation → TscObservation := fun o => o.1 (v.length + 1)
  have hg : Measurable g := (measurable_pi_apply _).comp measurable_fst
  have hp (k : ℕ) : Measurable (fun o => tscObservedPosition x (g o) (v.take k)) :=
    (measurable_tscObservedPosition (v.take k)).comp (measurable_const.prodMk hg)
  have hset : MeasurableSet {o : TscMarkedObservation | ∀ k ≤ v.length,
      tscObservedPosition x (g o) (v.take k) ≤ L} := by
    rw [show {o : TscMarkedObservation | ∀ k ≤ v.length,
      tscObservedPosition x (g o) (v.take k) ≤ L} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ v.length), {o | tscObservedPosition x (g o) (v.take k) ≤ L} by
        ext o; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (hp k) measurable_const
  exact Measurable.ite hset ((measurable_pi_apply v).comp hg) measurable_const

private theorem tscUpperLineProjection_eq (L x : ℝ) (m : CriticalMarkedField) :
    tscUpperLineProjection L x (criticalMarkedObservation m) =
      criticalUpperLineRestriction L x m.1 := by
  funext v
  let obs := criticalGenerationRestriction (v.length + 1) m.1
  change (if ∀ k ≤ v.length, tscObservedPosition x obs (v.take k) ≤ L then obs v
    else Sum.inr ()) = _
  by_cases hv : Present (tree m.1) v
  · have hc (k : ℕ) (hk : k ≤ v.length) :
        tscObservedPosition x obs (v.take k) = position x m.1 (v.take k) :=
      tsc_observedPosition_generation (v.length + 1) (v.take k)
        (by rw [List.length_take]; omega) x m.1 (tsc_present_take hv k)
    have he : (∀ k ≤ v.length, tscObservedPosition x obs (v.take k) ≤ L) ↔
        ∀ k ≤ v.length, position x m.1 (v.take k) ≤ L := by
      constructor <;> intro h k hk
      · simpa only [hc k hk] using h k hk
      · simpa only [hc k hk] using h k hk
    simp [he, obs, criticalGenerationRestriction, criticalUpperLineRestriction, hv]
  · simp [obs, criticalGenerationRestriction, criticalUpperLineRestriction, hv]

private theorem tsc_stopped_address_mass_eq_of_observation (L x : ℝ)
    {Q P : Measure CriticalMarkedField}
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hP : ∀ᵐ m ∂P, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcrossQ : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n)
    (hcrossP : ∀ᵐ m ∂P, ∃ n, L < criticalMarkedPosition x m n)
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
    P {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} := by
  obtain ⟨B, hB, rfl⟩ := hA
  let E : Set TscMarkedObservation :=
    {o | tscUpperLineProjection L x o ∈ B ∧ criticalSpineAddress o.2 u.length = u ∧
      tscObservedFirstUpper L x (tscUpperLineProjection L x o) u}
  have hE : MeasurableSet E := (measurable_tscUpperLineProjection L x hB).inter
    ((measurableSet_eq_fun ((measurable_tscSpineAddress u.length).comp measurable_snd)
      measurable_const).inter ((measurableSet_tscObservedFirstUpper L x u).preimage
        (measurable_tscUpperLineProjection L x)))
  have he (M : Measure CriticalMarkedField)
      (hM : ∀ᵐ m ∂M, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
      (hc : ∀ᵐ m ∂M, ∃ n, L < criticalMarkedPosition x m n) :
      M {m | m.1 ∈ criticalUpperLineRestriction L x ⁻¹' B ∧
        criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      (M.map criticalMarkedObservation) E := by
    rw [Measure.map_apply measurable_criticalMarkedObservation hE]
    apply measure_congr
    filter_upwards [hM, hc] with m hm hcross
    apply propext
    change (_ ∧ _) ↔ (tscUpperLineProjection L x (criticalMarkedObservation m) ∈ B ∧
      criticalSpineAddress m.2 u.length = u ∧
      tscObservedFirstUpper L x (tscUpperLineProjection L x (criticalMarkedObservation m)) u)
    have hf : tscObservedFirstUpper L x (criticalUpperLineRestriction L x m.1) u ↔
        criticalFirstUpperExit L x m.1 u := tsc_firstUpper_iff L x m.1 u
    rw [tscUpperLineProjection_eq, tsc_stop_eq_iff m hm hcross, hf]
    rfl
  rw [he Q hQ hcrossQ, he P hP hcrossP, hobs]

/-- Stopped selection for any law with tilted generation selection, under crossing. -/
private theorem tsc_tilted_stopped_selection_of_generation (hI : exponentialIntensity R ρ = 1)
    (L x : ℝ) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n)
    (hcrossT : ∀ᵐ m ∂tscTiltedLaw R ρ hI, ∃ n, L < criticalMarkedPosition x m n)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, (if criticalFirstUpperExit L x ω u then
        ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0) ∂fieldLaw R := by
  rw [tsc_stopped_address_mass_eq_of_observation L x hQ (ae_tscTiltedLaw_ray hI)
    hcross hcrossT (tsc_tiltedLaw_observation_eq hI x Q hsel) u A hA]
  exact tsc_tiltedLaw_stopped_selection hI L x hcrossT u A hA

private theorem tsc_tilted_stopped_density_of_generation (hI : exponentialIntensity R ρ = 1)
    (L x : ℝ) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n)
    (hcrossT : ∀ᵐ m ∂tscTiltedLaw R ρ hI, ∃ n, L < criticalMarkedPosition x m n)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R) :
    (Q.map Prod.fst).trim (criticalUpperLineMeasurableSpace_le L x) =
      ((fieldLaw R).trim (criticalUpperLineMeasurableSpace_le L x)).withDensity
        (tscStoppedDensity ρ L x) := by
  have hle := criticalUpperLineMeasurableSpace_le L x
  refine @Measure.ext ReproductionField (criticalUpperLineMeasurableSpace L x) _ _
    (fun A hA => ?_)
  have hA' := hle A hA
  let addr (m : CriticalMarkedField) :=
    criticalSpineAddress m.2 (criticalUpperSpineTime L x m)
  have haddr : Measurable addr := measurable_tscSpineAddress_joint.comp
    (measurable_snd.prodMk (measurable_criticalUpperSpineTime L x))
  let E (u : Address) : Set CriticalMarkedField := {m | m.1 ∈ A ∧ addr m = u}
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun haddr measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  let w (u : Address) (ω : ReproductionField) : ℝ≥0∞ :=
    if criticalFirstUpperExit L x ω u then
      ENNReal.ofReal (Real.exp (ρ * (position x ω u - x))) else 0
  have hw (u : Address) : Measurable (w u) := Measurable.ite (tsc_firstExit_measurableSet L x u)
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_position x u).sub_const x)))) measurable_const
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (tscProof_measurable_stoppedDensity ρ L x) hA]
  change _ = ∫⁻ ω in A, ∑' u, w u ω ∂fieldLaw R
  rw [lintegral_tsum (fun u => (hw u).aemeasurable)]
  exact tsum_congr fun u =>
    tsc_tilted_stopped_selection_of_generation hI L x Q hQ hcross hcrossT hsel u A hA

/-! ### Relative-barrier stopped projection -/

private def tscStoppedCoordinate (L x : ℝ) (d : CriticalStoppedSpineData)
    (kj : ℕ × ℕ) : ReproductionField → Address → CriticalObservedReproduction :=
  if criticalOffSpineSibling d kj then
    criticalUpperLineRestriction (L - criticalStoppedSiblingPosition x d kj) 0
  else fun _ _ => Sum.inr ()

private def tscStoppedProjection (L x : ℝ)
    (z : CriticalStoppedSpineData × ((ℕ × ℕ) → ReproductionField)) :
    CriticalStoppedSpineData × ((ℕ × ℕ) → Address → CriticalObservedReproduction) :=
  (z.1, fun kj => tscStoppedCoordinate L x z.1 kj (z.2 kj))

private theorem measurable_tscStoppedProjection (L x : ℝ) :
    Measurable (tscStoppedProjection L x) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro kj
  have hbar : Measurable (fun z : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) => L - criticalStoppedSiblingPosition x z.1 kj) :=
    measurable_const.sub ((tsc_measurable_stoppedSiblingPosition x kj).comp measurable_fst)
  have hfields : Measurable (fun z : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) => z.2 kj) :=
    (measurable_pi_apply kj).comp measurable_snd
  have hactive : MeasurableSet {z : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) | criticalOffSpineSibling z.1 kj} :=
    (tsc_measurableSet_offSpineSibling kj).preimage measurable_fst
  have hdefault : Measurable (fun _ : CriticalStoppedSpineData ×
      ((ℕ × ℕ) → ReproductionField) => fun _ : Address =>
      (Sum.inr () : CriticalObservedReproduction)) :=
    Measurable.of_eval fun _ => measurable_const
  simpa only [tscStoppedProjection, tscStoppedCoordinate, ite_apply] using
    (Measurable.ite hactive (Measurable.of_eval
      (tsc_measurable_upperLine_eval hbar hfields)) hdefault)

private theorem tsc_stoppedProjection_product_map (L x : ℝ) (d : CriticalStoppedSpineData) :
    (tscOffSpineProductLaw R d).map (fun fields kj =>
      tscStoppedCoordinate L x d kj (fields kj)) = tscStoppedOffSpineProductLaw R L x d := by
  have hcoord (kj : ℕ × ℕ) : Measurable (tscStoppedCoordinate L x d kj) := by
    by_cases hk : criticalOffSpineSibling d kj
    · simp only [tscStoppedCoordinate, hk, ↓reduceIte]
      exact Measurable.of_eval (tsc_measurable_upperLine_eval
        (show Measurable (fun _ : ReproductionField =>
          L - criticalStoppedSiblingPosition x d kj) from measurable_const)
        (f := fun ω : ReproductionField => ω) measurable_id)
    · simp [tscStoppedCoordinate, hk]
  unfold tscOffSpineProductLaw tscStoppedOffSpineProductLaw
  rw [Measure.infinitePi_map_pi (μ := fun kj : (ℕ × ℕ) =>
      if criticalOffSpineSibling d kj then fieldLaw R
      else Measure.dirac criticalEmptyField) hcoord]
  congr 1
  funext kj
  by_cases hk : criticalOffSpineSibling d kj <;>
    simp [tscStoppedCoordinate, hk]

private theorem tsc_stoppedProjection_attach_map (L x : ℝ) (d : CriticalStoppedSpineData) :
    (tscOffSpineAttachLaw R d).map (tscStoppedProjection L x) =
      tscStoppedOffSpineAttachLaw R L x d := by
  have hp : Measurable (fun fields : (ℕ × ℕ) → ReproductionField => (d, fields)) :=
    measurable_prodMk_left
  have hfields : Measurable (fun fields : (ℕ × ℕ) → ReproductionField =>
      fun kj => tscStoppedCoordinate L x d kj (fields kj)) := by
    apply Measurable.of_eval
    intro kj
    by_cases hk : criticalOffSpineSibling d kj
    · simp only [tscStoppedCoordinate, hk, ↓reduceIte]
      exact Measurable.of_eval (tsc_measurable_upperLine_eval
        (show Measurable (fun _ : (ℕ × ℕ) → ReproductionField =>
          L - criticalStoppedSiblingPosition x d kj) from measurable_const)
        (f := fun fields : (ℕ × ℕ) → ReproductionField => fields kj)
        (measurable_pi_apply kj))
    · simp [tscStoppedCoordinate, hk]
  have hp' : Measurable (fun fields : (ℕ × ℕ) → Address → CriticalObservedReproduction =>
      (d, fields)) := measurable_prodMk_left
  unfold tscOffSpineAttachLaw tscStoppedOffSpineAttachLaw
  rw [Measure.map_map (measurable_tscStoppedProjection L x) hp,
    ← tsc_stoppedProjection_product_map L x d, Measure.map_map hp' hfields]
  congr 1

/-- Raw conditional off-spine independence implies its stopped projection. -/
private theorem tsc_stoppedProjection_independence_of_offspine {L x : ℝ}
    (Q : Measure CriticalMarkedField)
    (hoff : Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      (Q.map (criticalStoppedSpineData L x)).bind (tscOffSpineAttachLaw R)) :
    Q.map (fun m => (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      (Q.map (criticalStoppedSpineData L x)).bind (tscStoppedOffSpineAttachLaw R L x) := by
  have hpair : Measurable (fun m : CriticalMarkedField =>
      (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) :=
    (measurable_criticalStoppedSpineData L x).prodMk (measurable_criticalOffSpineFields L x)
  calc
    Q.map (fun m => (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
        (Q.map (fun m => (criticalStoppedSpineData L x m,
          criticalOffSpineFields L x m))).map (tscStoppedProjection L x) := by
      rw [Measure.map_map (measurable_tscStoppedProjection L x) hpair]
      congr 1
      funext m
      simp only [Function.comp_apply, tscStoppedProjection]
      congr 1
      funext kj u
      by_cases hk : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj <;>
        simp [tscStoppedCoordinate, criticalStoppedOffSpineFields, hk]
    _ = ((Q.map (criticalStoppedSpineData L x)).bind (tscOffSpineAttachLaw R)).map
        (tscStoppedProjection L x) := by rw [hoff]
    _ = (Q.map (criticalStoppedSpineData L x)).bind (fun d =>
        (tscOffSpineAttachLaw R d).map (tscStoppedProjection L x)) := by
      rw [Measure.map_bind (tscProof_measurable_offSpineAttachLaw R).aemeasurable
        (measurable_tscStoppedProjection L x).aemeasurable]
    _ = _ := by
      congr 1
      funext d
      exact tsc_stoppedProjection_attach_map L x d

end BGW.BranchingRandomWalk
