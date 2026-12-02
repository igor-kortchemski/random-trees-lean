/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import BGW.BranchingRandomWalk.TiltedSpinalChangeAuxObservation
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStopped
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxStrict
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBridge
import BGW.BranchingRandomWalk.PositiveSpinalChangeAuxWalk
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxExistence

/-!
# Stopped positive spinal changes

Killed first upper exits are read from the upper-line observation. Under crossing, the stopped
positive spine address has the normalized killed exit weight, the field marginal has the stopped
density on the upper-line σ-field, and setwise stopped selection gives the stopped many-to-one
identity by partitioning over the stopped address.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical Function

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance pscStoppedAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance pscStoppedAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

/-! ### Raw stopped densities -/

private def pscStoppedDensity (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
    ∑' u : Address, if criticalUpperExit L x ω u then
      ENNReal.ofReal (pscStartWeight ρ h (position x ω u)) else 0

private def pscExitWeight (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ) (u : Address)
    (ω : ReproductionField) : ℝ≥0∞ :=
  (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
    (if criticalUpperExit L x ω u then
      ENNReal.ofReal (pscStartWeight ρ h (position x ω u)) else 0)

/-! ### Killed upper exits on the upper line -/

private def pscObservedUpperExit (L x : ℝ) (obs : Address → Reproduction ⊕ Unit)
    (u : Address) : Prop :=
  tscObservedFirstUpper L x obs u ∧ ∀ k < u.length, 0 ≤ tscObservedPosition x obs (u.take k)

private theorem psc_upperExit_iff (L x : ℝ) (ω : ReproductionField) (u : Address) :
    pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u ↔
      criticalUpperExit L x ω u := by
  unfold pscObservedUpperExit
  constructor
  · rintro ⟨hfo, hn⟩
    have hf := (tsc_firstUpper_iff L x ω u).mp hfo
    refine ⟨hf.1, fun k hk => ⟨?_, hf.2.1 k hk⟩, hf.2.2⟩
    have heq := tsc_position_upper_prefix hfo.1 (fun j hj => hf.2.1 j (hj.trans hk)) hk.le
    have hknonneg := hn k hk
    rwa [heq] at hknonneg
  · rintro ⟨hp, hb, he⟩
    have hobs := (tsc_observedPresent_upper L x ω u (fun k hk => (hb k hk).2)).mpr hp
    have hpref (k : ℕ) (hk : k < u.length) :
        tscObservedPosition x (criticalUpperLineRestriction L x ω) (u.take k) =
          position x ω (u.take k) :=
      tsc_position_upper_prefix hobs (fun j hj => (hb j (hj.trans hk)).2) hk.le
    have hend := tsc_observedPosition_upper L x ω u (fun k hk => (hb k hk).2) hobs
    refine ⟨⟨hobs, ?_, ?_⟩, ?_⟩
    · intro k hk
      rw [hpref k hk]
      exact (hb k hk).2
    · rw [hend]
      exact he
    · intro k hk
      rw [hpref k hk]
      exact (hb k hk).1

private theorem measurableSet_pscObservedUpperExit (L x : ℝ) (u : Address) :
    MeasurableSet {obs | pscObservedUpperExit L x obs u} := by
  have hpos (v : Address) : Measurable (fun obs : Address → Reproduction ⊕ Unit =>
      tscObservedPosition x obs v) :=
    (measurable_tscObservedPosition v).comp (measurable_const.prodMk measurable_id)
  have hn : MeasurableSet {obs | ∀ k < u.length,
      0 ≤ tscObservedPosition x obs (u.take k)} := by
    rw [show {obs | ∀ k < u.length, 0 ≤ tscObservedPosition x obs (u.take k)} =
      ⋂ k : ℕ, ⋂ (_ : k < u.length),
        {obs | 0 ≤ tscObservedPosition x obs (u.take k)} by ext obs; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hpos _)
  exact (measurableSet_tscObservedFirstUpper L x u).inter hn

private theorem psc_upperExit_measurableSet (L x : ℝ) (u : Address) :
    MeasurableSet {ω | criticalUpperExit L x ω u} := by
  have hm := measurableSet_pscObservedUpperExit L x u
  convert hm.preimage (measurable_criticalUpperLineRestriction L x) using 1
  ext ω
  exact (psc_upperExit_iff L x ω u).symm

private theorem psc_upperExit_iff_first {L x : ℝ} (hL : 0 ≤ L) (ω : ReproductionField)
    (u : Address) :
    criticalUpperExit L x ω u ↔ criticalFirstUpperExit L x ω u ∧ SurvivesAt x ω u := by
  constructor
  · intro hu
    refine ⟨⟨hu.1, fun k hk => (hu.2.1 k hk).2, hu.2.2⟩, ?_⟩
    intro k
    rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with he | hk
    · simpa [he] using hL.trans hu.2.2.le
    · exact (hu.2.1 k hk).1
  · rintro ⟨hu, hs⟩
    exact ⟨hu.1, fun k hk => ⟨hs ⟨k, Nat.lt_succ_of_lt hk⟩, hu.2.1 k hk⟩, hu.2.2⟩

/-! ### Measurability and hand checks of the densities -/

private theorem psc_measurable_stoppedDensity {h : ℝ → ℝ} (hhm : Measurable h) (L x : ℝ) :
    Measurable[criticalUpperLineMeasurableSpace L x] (pscStoppedDensity ρ h L x) := by
  apply measurable_const.mul
  refine @measurable_tsc_tsum ReproductionField (criticalUpperLineMeasurableSpace L x)
    (fun u ω => if criticalUpperExit L x ω u then
      ENNReal.ofReal (pscStartWeight ρ h (position x ω u)) else 0) (fun u => ?_)
  let term : (Address → CriticalObservedReproduction) → ℝ≥0∞ := fun obs =>
    if pscObservedUpperExit L x obs u then
      ENNReal.ofReal (pscStartWeight ρ h (tscObservedPosition x obs u)) else 0
  have hpos : Measurable (fun obs : Address → CriticalObservedReproduction =>
      tscObservedPosition x obs u) :=
    (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hterm : Measurable term := Measurable.ite (measurableSet_pscObservedUpperExit L x u)
    (ENNReal.measurable_ofReal.comp ((measurable_pscStartWeight hhm).comp hpos))
    measurable_const
  have hm := measurable_tsc_comp_comap (criticalUpperLineRestriction L x) term hterm
  convert hm using 1
  funext ω
  change (if criticalUpperExit L x ω u then ENNReal.ofReal
    (pscStartWeight ρ h (position x ω u)) else 0) = term (criticalUpperLineRestriction L x ω)
  by_cases hf : criticalUpperExit L x ω u
  · have ho : pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u :=
      (psc_upperExit_iff L x ω u).mpr hf
    have hp := tsc_observedPosition_upper L x ω u (fun k hk => (hf.2.1 k hk).2) ho.1.1
    change _ = if pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u then
      ENNReal.ofReal (pscStartWeight ρ h
        (tscObservedPosition x (criticalUpperLineRestriction L x ω) u)) else 0
    rw [ite_eq_left hf, ite_eq_left ho, hp]
  · have ho : ¬pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u := by
      intro hc
      exact hf ((psc_upperExit_iff L x ω u).mp hc)
    change _ = if pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u then
      ENNReal.ofReal (pscStartWeight ρ h
        (tscObservedPosition x (criticalUpperLineRestriction L x ω) u)) else 0
    rw [ite_eq_right hf, ite_eq_right ho]

private theorem psc_stoppedDensity_eq_lintegral (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ)
    (ω : ReproductionField) :
    pscStoppedDensity ρ h L x ω = (ENNReal.ofReal (pscStartWeight ρ h x))⁻¹ *
      ∫⁻ z, ENNReal.ofReal (pscStartWeight ρ h (L + z)) ∂highBarrierOvershootMeasure L x ω := by
  have hpos (u : Address) : L + (position x ω u - L) = position x ω u := by ring
  have hgen (n : ℕ) :
      (∑ u ∈ (generation (tree ω) n).filter (fun u =>
        (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u),
        ENNReal.ofReal (pscStartWeight ρ h (L + (position x ω u - L)))) =
      ∑' u : Address, if u.length = n ∧ criticalUpperExit L x ω u then
        ENNReal.ofReal (pscStartWeight ρ h (position x ω u)) else 0 := by
    rw [tsum_eq_sum (s := (generation (tree ω) n).filter (fun u =>
      (∀ k < u.length, position x ω (u.take k) ∈ Set.Icc 0 L) ∧ L < position x ω u))]
    · apply Finset.sum_congr rfl
      intro u hu
      have hu' := Finset.mem_filter.mp hu
      have hg := (mem_generation (tree ω) n u).mp hu'.1
      have hc : u.length = n ∧ criticalUpperExit L x ω u := ⟨hg.2, hg.1, hu'.2⟩
      rw [ite_eq_left hc, hpos]
    · intro u hu
      have hn : ¬(u.length = n ∧ criticalUpperExit L x ω u) := by
        intro hc
        apply hu
        exact Finset.mem_filter.mpr ⟨(mem_generation (tree ω) n u).mpr
          ⟨hc.2.1, hc.1⟩, hc.2.2⟩
      rw [ite_eq_right hn]
  simp_rw [hpos] at hgen
  unfold pscStoppedDensity highBarrierOvershootMeasure
  congr 1
  rw [lintegral_sum_measure]
  simp only [lintegral_finsetSum_measure, lintegral_dirac, hpos, hgen]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro u
  rw [tsum_eq_single u.length]
  · simp
  · intro n hn
    simp [Ne.symm hn]

private theorem psc_generationDensity_zero {h : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hpos : 0 < h x)
    (ω : ReproductionField) : pscGenerationDensity ρ h x 0 ω = 1 := by
  have hw : ENNReal.ofReal (pscStartWeight ρ h x) ≠ 0 := by
    rw [pscStartWeight, ite_eq_left hx]
    exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hpos (Real.exp_pos _))
  unfold pscGenerationDensity
  rw [tsum_eq_single []]
  · have hv : pscVertexWeight ρ h x ω [] = pscStartWeight ρ h x := by
      rw [pscVertexWeight, ite_eq_left ⟨present_nil _, (survivesAt_nil_iff x ω).mpr hx⟩,
        position_nil]
    rw [ite_eq_left List.length_nil, hv]
    exact ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top
  · intro u hu
    have hlen : u.length ≠ 0 := by
      cases u with
      | nil => contradiction
      | cons j u => simp
    rw [ite_eq_right hlen]

private theorem psc_stoppedDensity_of_root_exit {h : ℝ → ℝ} {L x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < h x) (hLx : L < x) (ω : ReproductionField) :
    pscStoppedDensity ρ h L x ω = 1 := by
  have hw : ENNReal.ofReal (pscStartWeight ρ h x) ≠ 0 := by
    rw [pscStartWeight, ite_eq_left hx]
    exact ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hpos (Real.exp_pos _))
  have hexit (u : Address) : criticalUpperExit L x ω u ↔ u = [] := by
    cases u with
    | nil => simp [criticalUpperExit, hLx]
    | cons j u =>
        constructor
        · intro hu
          have hr := hu.2.1 0 (by simp)
          simp at hr
          linarith [hr.2]
        · intro hu
          contradiction
  unfold pscStoppedDensity
  rw [tsum_eq_single []]
  · rw [ite_eq_left ((hexit []).mpr rfl), position_nil]
    exact ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top
  · intro u hu
    rw [ite_eq_right (fun he => hu ((hexit u).mp he))]

/-! ### Stopped selection and density -/

/-- Under crossing, stopped selection of the assembled law has the killed exit weight. -/
private theorem psc_assembled_stopped_selection (hI : exponentialIntensity R ρ = 1)
    {h : ℝ → ℝ} (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h)
    (hCross : TiltedWalkCrossing R ρ hI) {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (u : Address)
    (A : Set ReproductionField) (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    pscAssembledLaw R ρ hI h hh x
        {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, pscExitWeight ρ h L x u ω ∂fieldLaw R := by
  obtain ⟨B, hB, hA'⟩ := tsc_exitEvent_outside u A hA
  have hset : {m | m.1 ∈ A ∧
      criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =ᵐ[
        pscAssembledLaw R ρ hI h hh x]
      {m | tscOutsideField u m.1 ∈ B ∧ criticalSpineAddress m.2 u.length = u} := by
    filter_upwards [ae_pscAssembledLaw_ray hI hh hx,
      ae_pscAssembledLaw_crossing hI hh hCross hx hxL] with m hray hcross
    apply propext
    change (_ ∧ _) ↔ (m.1 ∈ tscOutsideField u ⁻¹' B ∧ _)
    simp only [hA', Set.mem_inter_iff, Set.mem_ofPred_eq, tsc_stop_eq_iff m hray.1 hcross]
    tauto
  rw [measure_congr hset]
  change (pscAssembledLaw R ρ hI h hh x) (tscStrictOutsideSelectionEvent u B) = _
  rw [psc_selection_outside hI hh hx u B hB, hA']
  rw [Set.inter_comm A, ← Measure.restrict_restrict (tsc_firstExit_measurableSet L x u),
    ← lintegral_indicator (tsc_firstExit_measurableSet L x u)]
  apply lintegral_congr
  intro ω
  have hL : 0 ≤ L := hx.trans hxL.le
  by_cases hf : criticalFirstUpperExit L x ω u
  · by_cases hs : SurvivesAt x ω u
    · simp [hf, hs, hf.1, pscVertexWeight, pscExitWeight, psc_upperExit_iff_first hL]
    · simp [hf, hs, pscVertexWeight, pscExitWeight, psc_upperExit_iff_first hL]
  · simp [hf, pscExitWeight, psc_upperExit_iff_first hL]

/-- Stopped selection transfers to any law with the assembled observation law. -/
private theorem psc_stopped_selection (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n)
    (hobs : Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation)
    (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A) :
    Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
      ∫⁻ ω in A, pscExitWeight ρ h L x u ω ∂fieldLaw R := by
  rw [tsc_stopped_address_mass_eq_of_observation L x hQ
    ((ae_pscAssembledLaw_ray hI hh hx).mono fun _ hm => hm.1) hcross
    (ae_pscAssembledLaw_crossing hI hh hCross hx hxL) hobs u A hA]
  exact psc_assembled_stopped_selection hI hh hCross hx hxL u A hA

private theorem measurable_pscExitWeight {h : ℝ → ℝ} (hhm : Measurable h) (L x : ℝ)
    (u : Address) : Measurable (pscExitWeight ρ h L x u) := by
  unfold pscExitWeight
  exact measurable_const.mul (Measurable.ite (psc_upperExit_measurableSet L x u)
    (ENNReal.measurable_ofReal.comp
      ((measurable_pscStartWeight hhm).comp (measurable_position x u))) measurable_const)

/-- Stopped selection under crossing gives the stopped upper-line density. -/
private theorem psc_stopped_density (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) (hCross : TiltedWalkCrossing R ρ hI)
    {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hcross : ∀ᵐ m ∂Q, ∃ n, L < criticalMarkedPosition x m n)
    (hobs : Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation) :
    criticalMarkedUpperLineMeasure Q L x =
      (originalUpperLineMeasure R L x).withDensity (pscStoppedDensity ρ h L x) := by
  rw [tsc_markedUpperLineMeasure_eq]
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
  change ((Q.map Prod.fst).trim hle) A =
    ((fieldLaw R).trim hle).withDensity (pscStoppedDensity ρ h L x) A
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (psc_measurable_stoppedDensity hh.1 L x) hA]
  have hsum (ω : ReproductionField) : pscStoppedDensity ρ h L x ω =
      ∑' u, pscExitWeight ρ h L x u ω := by
    unfold pscStoppedDensity pscExitWeight
    rw [ENNReal.tsum_mul_left]
  simp_rw [hsum]
  rw [lintegral_tsum (fun u => (measurable_pscExitWeight hh.1 L x u).aemeasurable)]
  exact tsum_congr fun u => psc_stopped_selection hI hh hCross hx hxL Q hQ hcross hobs u A hA

/-- Raw off-spine independence implies its stopped projection. -/
private theorem psc_stoppedProjection_of_offSpine {L x : ℝ} (Q : Measure CriticalMarkedField)
    (hoff : Q.map (fun m => (criticalStoppedSpineData L x m, criticalOffSpineFields L x m)) =
      (Q.map (criticalStoppedSpineData L x)).bind (offSpineAttachLaw R)) :
    Q.map (fun m => (criticalStoppedSpineData L x m, criticalStoppedOffSpineFields L x m)) =
      (Q.map (criticalStoppedSpineData L x)).bind (stoppedOffSpineAttachLaw R L x) :=
  tsc_stoppedProjection_independence_of_offspine Q hoff

/-! ### Stopped many-to-one -/

private def pscObservedPath (x : ℝ) (obs : Address → CriticalObservedReproduction)
    (u : Address) : ℕ → ℝ :=
  fun k => if k ≤ u.length then tscObservedPosition x obs (u.take k) else 0

private theorem measurable_pscAddressPath (x : ℝ) (u : Address) :
    Measurable (fun ω => criticalAddressPath x ω u) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ≤ u.length
  · simpa [criticalAddressPath, hk] using measurable_position x (u.take k)
  · simp [criticalAddressPath, hk]

private theorem measurable_pscObservedPath (x : ℝ) (u : Address) :
    Measurable (fun obs : Address → CriticalObservedReproduction =>
      pscObservedPath x obs u) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ≤ u.length
  · have hp : Measurable (fun obs : Address → CriticalObservedReproduction =>
        tscObservedPosition x obs (u.take k)) :=
      (measurable_tscObservedPosition (u.take k)).comp (measurable_const.prodMk measurable_id)
    simpa [pscObservedPath, hk] using hp
  · simp [pscObservedPath, hk]

private def pscObservedTerm (ρ : ℝ) (h : ℝ → ℝ) (L x : ℝ) (F : (ℕ → ℝ) → ℝ≥0∞)
    (u : Address) (obs : Address → CriticalObservedReproduction) : ℝ≥0∞ :=
  if pscObservedUpperExit L x obs u then
    ENNReal.ofReal (pscStartWeight ρ h x) *
      (ENNReal.ofReal (pscStartWeight ρ h (tscObservedPosition x obs u)))⁻¹ *
      F (pscObservedPath x obs u)
  else 0

private theorem measurable_pscObservedTerm {h : ℝ → ℝ} (hhm : Measurable h) (L x : ℝ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) (u : Address) :
    Measurable (pscObservedTerm ρ h L x F u) := by
  apply Measurable.ite (measurableSet_pscObservedUpperExit L x u) _ measurable_const
  have hp : Measurable (fun obs : Address → CriticalObservedReproduction =>
      tscObservedPosition x obs u) :=
    (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hw : Measurable (fun obs : Address → CriticalObservedReproduction =>
      ENNReal.ofReal (pscStartWeight ρ h (tscObservedPosition x obs u))) :=
    ENNReal.measurable_ofReal.comp ((measurable_pscStartWeight hhm).comp hp)
  exact (measurable_const.mul hw.inv).mul (hF.comp (measurable_pscObservedPath x u))

private theorem psc_measurableTerm {h : ℝ → ℝ} (hhm : Measurable h) (L x : ℝ)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F) (u : Address) :
    Measurable[criticalUpperLineMeasurableSpace L x] (fun ω =>
      if criticalUpperExit L x ω u then
        ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ *
          F (criticalAddressPath x ω u)
      else 0) := by
  have hm := measurable_tsc_comp_comap (criticalUpperLineRestriction L x)
    (pscObservedTerm ρ h L x F u) (measurable_pscObservedTerm hhm L x F hF u)
  have heq : (fun ω =>
      if criticalUpperExit L x ω u then
        ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ *
          F (criticalAddressPath x ω u)
      else 0) = fun ω => pscObservedTerm ρ h L x F u
        (criticalUpperLineRestriction L x ω) := by
    funext ω
    by_cases he : criticalUpperExit L x ω u
    · have ho : pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u :=
        (psc_upperExit_iff L x ω u).mpr he
      have hpath : pscObservedPath x (criticalUpperLineRestriction L x ω) u =
          criticalAddressPath x ω u := by
        funext k
        by_cases hk : k ≤ u.length
        · rw [pscObservedPath, criticalAddressPath, ite_eq_left hk, ite_eq_left hk]
          exact tsc_position_upper_prefix ho.1.1
            (fun j hj => (he.2.1 j (hj.trans_le hk)).2) hk
        · rw [pscObservedPath, criticalAddressPath, ite_eq_right hk, ite_eq_right hk]
      have hend : tscObservedPosition x (criticalUpperLineRestriction L x ω) u =
          position x ω u := by
        have hk := congrFun hpath u.length
        rw [pscObservedPath, criticalAddressPath, ite_eq_left le_rfl, ite_eq_left le_rfl,
          List.take_length] at hk
        exact hk
      unfold pscObservedTerm
      rw [ite_eq_left he, ite_eq_left ho, hpath, hend]
    · have ho : ¬pscObservedUpperExit L x (criticalUpperLineRestriction L x ω) u := by
        intro hc
        exact he ((psc_upperExit_iff L x ω u).mp hc)
      unfold pscObservedTerm
      rw [ite_eq_right he, ite_eq_right ho]
  rw [heq]
  exact hm

/-- A setwise fibre-selection formula integrates every upper-line observable. -/
private theorem psc_fibre_integral {L x : ℝ} (Q : Measure CriticalMarkedField)
    (a : CriticalMarkedField → Address) (ha : Measurable a)
    (d : Address → ReproductionField → ℝ≥0∞) (hd : ∀ u, Measurable (d u))
    (hselection : ∀ (B : Set ReproductionField),
      MeasurableSet[criticalUpperLineMeasurableSpace L x] B → ∀ u : Address,
      Q {m | m.1 ∈ B ∧ a m = u} = ∫⁻ ω in B, d u ω ∂fieldLaw R)
    (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A)
    (g : ReproductionField → ℝ≥0∞)
    (hg : Measurable[criticalUpperLineMeasurableSpace L x] g) (u : Address) :
    (∫⁻ m in {m | m.1 ∈ A ∧ a m = u}, g m.1 ∂Q) =
      ∫⁻ ω in A, d u ω * g ω ∂fieldLaw R := by
  let S : Set CriticalMarkedField := {m | m.1 ∈ A ∧ a m = u}
  let μ := fieldLaw R
  let hle := criticalUpperLineMeasurableSpace_le L x
  have hA' : MeasurableSet A := hle A hA
  have hS : MeasurableSet S := (hA'.preimage measurable_fst).inter
    ((measurableSet_singleton u).preimage ha)
  let ν : @Measure ReproductionField (criticalUpperLineMeasurableSpace L x) :=
    ((Q.restrict S).map Prod.fst).trim hle
  let ν' : @Measure ReproductionField (criticalUpperLineMeasurableSpace L x) :=
    ((μ.restrict A).withDensity (d u)).trim hle
  have hνν' : ν = ν' := by
    dsimp only [ν, ν']
    refine @Measure.ext _ (criticalUpperLineMeasurableSpace L x) _ _ ?_
    intro B hB
    have hB' : MeasurableSet B := hle B hB
    change ((Q.restrict S).map Prod.fst).trim hle B =
      ((μ.restrict A).withDensity (d u)).trim hle B
    rw [trim_measurableSet_eq hle hB, trim_measurableSet_eq hle hB,
      Measure.map_apply measurable_fst hB',
      Measure.restrict_apply (hB'.preimage measurable_fst),
      withDensity_apply _ hB', Measure.restrict_restrict hB']
    calc
      Q (Prod.fst ⁻¹' B ∩ S) = Q {m | m.1 ∈ A ∩ B ∧ a m = u} := by
        congr 1
        ext m
        simp only [Set.mem_inter_iff, Set.mem_preimage, S, Set.mem_ofPred_eq]
        tauto
      _ = ∫⁻ ω in A ∩ B, d u ω ∂μ := hselection (A ∩ B) (hA.inter hB) u
      _ = ∫⁻ ω in B ∩ A, d u ω ∂μ := by rw [Set.inter_comm]
  calc
    (∫⁻ m in S, g m.1 ∂Q) = ∫⁻ ω, g ω ∂(Q.restrict S).map Prod.fst :=
      (lintegral_map (hg.mono hle le_rfl) measurable_fst).symm
    _ = ∫⁻ ω, g ω ∂ν := (lintegral_trim hle hg).symm
    _ = ∫⁻ ω, g ω ∂ν' := by rw [hνν']
    _ = ∫⁻ ω, g ω ∂(μ.restrict A).withDensity (d u) := lintegral_trim hle hg
    _ = ∫⁻ ω in A, d u ω * g ω ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (hd u) (hg.mono hle le_rfl)]
      rfl

private theorem psc_manyToOne_cancel {h : ℝ → ℝ} (hpos : ∀ y, 0 ≤ y → 0 < h y) {L x : ℝ}
    (hx : 0 ≤ x) (hxL : x < L) (F : ℝ≥0∞) (u : Address) (ω : ReproductionField) :
    (ENNReal.ofReal (pscStartWeight ρ h x) *
        (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ * F) *
      pscExitWeight ρ h L x u ω =
      if criticalUpperExit L x ω u then F else 0 := by
  let c := ENNReal.ofReal (pscStartWeight ρ h x)
  let w := ENNReal.ofReal (pscStartWeight ρ h (position x ω u))
  have hc : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (psc_startWeight_pos hpos hx)
  by_cases he : criticalUpperExit L x ω u
  · have hz : 0 ≤ position x ω u := by linarith [he.2.2]
    have hw : w ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (psc_startWeight_pos hpos hz)
    rw [pscExitWeight, ite_eq_left he, ite_eq_left he]
    change (c * w⁻¹ * F) * (c⁻¹ * w) = F
    calc
      (c * w⁻¹ * F) * (c⁻¹ * w) = F * (c * c⁻¹) * (w⁻¹ * w) := by ac_rfl
      _ = F := by
        rw [ENNReal.mul_inv_cancel hc ENNReal.ofReal_ne_top,
          ENNReal.inv_mul_cancel hw ENNReal.ofReal_ne_top]
        simp
  · rw [pscExitWeight, ite_eq_right he, ite_eq_right he, mul_zero, mul_zero]

/-- Stopped many-to-one follows from setwise stopped selection by the address partition. -/
private theorem psc_manyToOne {h : ℝ → ℝ} (hhm : Measurable h)
    (hpos : ∀ y, 0 ≤ y → 0 < h y) {L x : ℝ} (hx : 0 ≤ x) (hxL : x < L)
    (Q : Measure CriticalMarkedField) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalUpperLineMeasurableSpace L x] A)
    (F : (ℕ → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (hstop : ∀ᵐ m ∂Q, criticalUpperExit L x m.1
      (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)))
    (hselection : ∀ (B : Set ReproductionField),
      MeasurableSet[criticalUpperLineMeasurableSpace L x] B → ∀ u : Address,
      Q {m | m.1 ∈ B ∧ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) = u} =
        ∫⁻ ω in B, pscExitWeight ρ h L x u ω ∂fieldLaw R) :
    (∫⁻ ω in A, ∑' u : Address, if criticalUpperExit L x ω u then
        F (criticalAddressPath x ω u) else 0 ∂fieldLaw R) =
      ∫⁻ m in {m | m.1 ∈ A}, ENNReal.ofReal (pscStartWeight ρ h x) *
        (ENNReal.ofReal (pscStartWeight ρ h
          (criticalMarkedPosition x m (criticalUpperSpineTime L x m))))⁻¹ *
        F (criticalAddressPath x m.1
          (criticalSpineAddress m.2 (criticalUpperSpineTime L x m))) ∂Q := by
  let stopAddress : CriticalMarkedField → Address := fun m =>
    criticalSpineAddress m.2 (criticalUpperSpineTime L x m)
  let S : Address → Set CriticalMarkedField := fun u => {m | m.1 ∈ A ∧ stopAddress m = u}
  have hstopAddress : Measurable stopAddress := measurable_tscSpineAddress_joint.comp
    (measurable_snd.prodMk (measurable_criticalUpperSpineTime L x))
  have hdisjoint : Pairwise (Disjoint on S) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro m hmu hmv
    exact huv (hmu.2.symm.trans hmv.2)
  have hcover : (⋃ u, S u) = {m | m.1 ∈ A} := by
    ext m
    simp [S]
  have hA' : MeasurableSet A := criticalUpperLineMeasurableSpace_le L x A hA
  have hS (u : Address) : MeasurableSet (S u) := (hA'.preimage measurable_fst).inter
    ((measurableSet_singleton u).preimage hstopAddress)
  have hper (u : Address) :
      (∫⁻ m in S u, ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x m.1 (stopAddress m))))⁻¹ *
          F (criticalAddressPath x m.1 (stopAddress m)) ∂Q) =
        ∫⁻ ω in A, if criticalUpperExit L x ω u then
          F (criticalAddressPath x ω u) else 0 ∂fieldLaw R := by
    let g : ReproductionField → ℝ≥0∞ := fun ω =>
      if criticalUpperExit L x ω u then
        ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ *
          F (criticalAddressPath x ω u)
      else 0
    have hg : Measurable[criticalUpperLineMeasurableSpace L x] g :=
      psc_measurableTerm hhm L x F hF u
    calc
      _ = ∫⁻ m in S u, g m.1 ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hstop, ae_restrict_mem (hS u)] with m hmexit hm
        change m.1 ∈ A ∧ stopAddress m = u at hm
        have he : criticalUpperExit L x m.1 u := by
          rw [← hm.2]
          exact hmexit
        change _ = if criticalUpperExit L x m.1 u then
          ENNReal.ofReal (pscStartWeight ρ h x) *
            (ENNReal.ofReal (pscStartWeight ρ h (position x m.1 u)))⁻¹ *
            F (criticalAddressPath x m.1 u) else 0
        rw [ite_eq_left he, hm.2]
      _ = ∫⁻ ω in A, pscExitWeight ρ h L x u ω * g ω ∂fieldLaw R :=
        psc_fibre_integral Q stopAddress hstopAddress _
          (fun v => measurable_pscExitWeight hhm L x v) hselection A hA g hg u
      _ = _ := by
        apply lintegral_congr
        intro ω
        rw [mul_comm]
        by_cases he : criticalUpperExit L x ω u
        · have hc := psc_manyToOne_cancel (ρ := ρ) hpos hx hxL
            (F (criticalAddressPath x ω u)) u ω
          rw [ite_eq_left he] at hc
          change (if criticalUpperExit L x ω u then
            ENNReal.ofReal (pscStartWeight ρ h x) *
              (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ *
              F (criticalAddressPath x ω u) else 0) * pscExitWeight ρ h L x u ω = _
          rw [ite_eq_left he, ite_eq_left he, hc]
        · change (if criticalUpperExit L x ω u then
            ENNReal.ofReal (pscStartWeight ρ h x) *
              (ENNReal.ofReal (pscStartWeight ρ h (position x ω u)))⁻¹ *
              F (criticalAddressPath x ω u) else 0) * pscExitWeight ρ h L x u ω = _
          rw [ite_eq_right he, ite_eq_right he, zero_mul]
  calc
    _ = ∑' u : Address, ∫⁻ m in S u, ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x m.1 (stopAddress m))))⁻¹ *
          F (criticalAddressPath x m.1 (stopAddress m)) ∂Q := by
      rw [lintegral_tsum]
      · exact tsum_congr fun u => (hper u).symm
      · intro u
        exact (Measurable.ite (psc_upperExit_measurableSet L x u)
          (hF.comp (measurable_pscAddressPath x u)) measurable_const).aemeasurable
    _ = ∫⁻ m in ⋃ u, S u, ENNReal.ofReal (pscStartWeight ρ h x) *
          (ENNReal.ofReal (pscStartWeight ρ h (position x m.1 (stopAddress m))))⁻¹ *
          F (criticalAddressPath x m.1 (stopAddress m)) ∂Q :=
      (lintegral_iUnion hS hdisjoint _).symm
    _ = _ := by
      rw [hcover]
      rfl

end BGW.BranchingRandomWalk
