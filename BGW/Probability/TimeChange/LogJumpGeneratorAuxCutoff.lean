/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxJump
public import BGW.Probability.TimeChange.LogJumpGeneratorAuxKernel
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxKernelConstruction
import all BGW.Probability.JumpHoldAuxClock
import all BGW.Probability.JumpHoldAuxChain
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxRealTransport

/-!
# Canonical jump realization of the cutoff rates

The cutoff jump measure is obtained from interpolation by disabling the two lattice rates above
`n²`. Its canonical chain-and-clock realization is available without a nonexplosion premise.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace BGW.Probability.TimeChange.LogJumpApproximationCutoff

open BGW.Probability.TimeChange
open BGW.Probability.TimeChange.LogJumpApproximation
open BGW.Probability.Feller
open BGW.Skorokhod

/-- Disable both interpolation rates above the cutoff. -/
private noncomputable def cutoffData (data : LogJumpGeneratorData) (n : ℕ) :
    LogJumpGeneratorData :=
  {data with a := fun j => if j ≤ n ^ 2 then data.a j else 0}

/-- The cutoff interpolation measure is the specified truncated jump kernel. -/
private theorem interpJumpMeasure_cutoffData (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) :
    interpJumpMeasure (cutoffData data n) n x = truncatedJumpKernel data n x := rfl

/-- Disabling rows above `n²` does not change either interpolated jump below the cutoff. -/
private theorem interpJumpMeasure_eq_cutoffData (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (hx : interpFloor n x + 1 ≤ n ^ 2) :
    interpJumpMeasure data n x = interpJumpMeasure (cutoffData data n) n x := by
  have hx' : interpFloor n x ≤ n ^ 2 := (Nat.le_succ _).trans hx
  simp [interpJumpMeasure, cutoffData, hx, hx']

/-- The two cemetery rates agree before the cut-off is crossed. -/
private theorem cemeteryRate_eq_cutoffData (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (hx : interpFloor n x + 1 ≤ n ^ 2) :
    cemeteryRate data n (x : WithTop ℝ) =
      cemeteryRate (cutoffData data n) n (x : WithTop ℝ) := by
  rw [cemeteryRate_coe, cemeteryRate_coe]
  rw [interpJumpMeasure_eq_cutoffData data n x hx]

/-- Total cutoff cemetery rate, computed by the truncated jump kernel. -/
private theorem cemeteryRate_cutoffData (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) :
    cemeteryRate (cutoffData data n) n (x : WithTop ℝ) =
      (truncatedJumpKernel data n x).map (fun y => ((x + y : ℝ) : WithTop ℝ)) univ := by
  rw [cemeteryRate_coe]
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ]
  rw [interpJumpMeasure_cutoffData]

/-- Every valid discrete input has a canonical minimal realization at the cutoff rates. -/
private theorem exists_cutoffMinimalProcess (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) :
    Nonempty (MinimalCemeteryProcess (cutoffData data n) n x) := by
  let _ : IsMarkovKernel data.P := hdata.1
  let d := cutoffData data n
  have hP : IsMarkovKernel d.P := hdata.1
  let _ : IsMarkovKernel d.P := hP
  let K := normalizedCemeteryKernel d n
  have hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b →
      cemeteryRate d n z ≤ C := bounded_cemeteryRate d n
  let _ : IsMarkovKernel K := isMarkovKernel_normalizedCemeteryKernel d n hbounded
  exact LogJumpApproximation.exists_minimalProcess_of_jumpHold d n x K
    (normalizedCemeteryKernel_apply d n) (measurable_cemeteryRate d n)
    (normalizedCemeteryKernel_coe_top d n hbounded) hbounded

/-- The selected canonical cutoff realization. -/
private noncomputable def cutoffMinimalProcess (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) :
    MinimalCemeteryProcess (cutoffData data n) n x :=
  Classical.choice (exists_cutoffMinimalProcess data hdata n x)

/-- A global rate bound prevents accumulation of independent exponential holding times. -/
private theorem cutoff_nonexplosive (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) (T : ℝ≥0) :
    ∀ᵐ p ∂((cutoffMinimalProcess data hdata n x).law T :
      Measure (CemeteryPath (T : ℝ))),
      ∀ t, p.1 t ≠ ⊤ := by
  classical
  let _ : IsMarkovKernel data.P := hdata.1
  let Q := cutoffMinimalProcess data hdata n x
  let d := cutoffData data n
  have hP : IsMarkovKernel d.P := hdata.1
  let _ : IsMarkovKernel d.P := hP
  let _ : IsProbabilityMeasure iidUnitExponentialLaw :=
    JumpHold.isProbabilityMeasure_unitExponentialLaw
  change ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))), ∀ t, p.1 t ≠ ⊤
  obtain ⟨C, hCtop, hC⟩ := truncatedJumpKernel_bounded data n
  have hrate (z : ℕ → WithTop ℝ) (k : ℕ) :
      cemeteryRate d n (z k) ≤ (C.toNNReal : ℝ≥0∞) := by
    induction hz : z k using WithTop.recTopCoe with
    | top =>
        simp [cemeteryRate, cemeteryJumpMeasure]
    | coe y =>
        change cemeteryRate (cutoffData data n) n (y : WithTop ℝ) ≤ _
        rw [cemeteryRate_cutoffData, ENNReal.coe_toNNReal hCtop,
          Measure.map_apply (by fun_prop) MeasurableSet.univ]
        simpa only [preimage_univ] using hC y
  let W := (ℕ → WithTop ℝ) × (ℕ → ℝ)
  let J (z : ℕ → WithTop ℝ) (h : ℕ → ℝ) (k : ℕ) :=
    cemeteryJumpTime z (cemeteryRate d n) h k
  let V (w : W) := minimalCemeteryPathValue w.1 (cemeteryRate d n) w.2 (T : ℝ)
  have hV : Measurable V := by
    let Z (k : ℕ) (w : W) : WithTop ℝ := w.1 k
    have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp measurable_fst
    have hJ (k : ℕ) : Measurable (fun w : W => J w.1 w.2 k) :=
      Finset.measurable_fun_sum _ fun i _ =>
        ((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal.div
          ((measurable_cemeteryRate d n).comp (hZ i))
    let A : Set W := {w | ∃ k, ENNReal.ofReal (T : ℝ) < J w.1 w.2 (k + 1)}
    have hmA : MeasurableSet A := by
      rw [show A = ⋃ k, {w : W | ENNReal.ofReal (T : ℝ) < J w.1 w.2 (k + 1)} by
        ext w
        simp [A]]
      apply MeasurableSet.iUnion
      intro k
      exact measurableSet_lt measurable_const (hJ (k + 1))
    have hfind : Measurable (fun w : A => Z (Nat.find w.2) w) :=
      Measurable.find (fun k => (hZ k).comp measurable_subtype_coe)
        (fun k => measurable_subtype_coe (measurableSet_lt measurable_const (hJ (k + 1))))
        Subtype.property
    exact hfind.dite measurable_const hmA
  have hmin : ∀ᵐ w ∂((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov
      (x : WithTop ℝ)).prod iidUnitExponentialLaw), V w ≠ ⊤ := by
    apply (Measure.ae_prod_iff_ae_ae (hV (measurableSet_singleton ⊤).compl)).mpr
    have hfinite (y : ℝ) : Q.jumpKernel (y : WithTop ℝ) {⊤} = 0 := by
      rw [Q.jumpKernel_apply]
      by_cases hq : cemeteryRate d n (y : WithTop ℝ) = 0
      · change cemeteryRate (cutoffData data n) n (y : WithTop ℝ) = 0 at hq
        rw [ite_eq_left hq]
        simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
      · rw [ite_eq_right hq, Measure.smul_apply, cemeteryJump_coe_top]
        simp
    have hchain : ∀ᵐ z ∂canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov
        (x : WithTop ℝ), ∀ k, z k < ⊤ := by
      let _ : IsMarkovKernel Q.jumpKernel := Q.jumpKernel_markov
      apply JumpHold.ae_all_chainStates Q.jumpKernel (x : WithTop ℝ) measurableSet_Iio
        (WithTop.coe_lt_top x)
      intro z hz
      obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_Iio.mp hz))
      rw [show Iio (⊤ : WithTop ℝ) = ({⊤} : Set (WithTop ℝ))ᶜ by
        ext u
        simp [lt_top_iff_ne_top]]
      exact mem_ae_iff.mpr (by simpa using hfinite y)
    filter_upwards [hchain] with z hz
    filter_upwards [JumpHold.ae_escape_of_finiteHoldingSum (fun _ : ℕ => (0 : WithTop ℝ))
        (fun k => cemeteryRate d n (z k)) 0 (fun k _ => hrate z k)] with hold hescape
    have hdiv (b : ℝ) : ∃ k, ENNReal.ofReal b < J z hold (k + 1) := by
      by_contra! hbound
      have hsum : (∑' k, ENNReal.ofReal (hold k) / cemeteryRate d n (z k)) ≠ ⊤ := by
        apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun k => ?_
        cases k with
        | zero => exact bot_le
        | succ k => exact hbound k
      obtain ⟨k, hk⟩ := Filter.Eventually.exists (hescape hsum)
      simp at hk
    obtain ⟨k, hk⟩ := hdiv T
    change minimalCemeteryPathValue z (cemeteryRate d n) hold (T : ℝ) ≠ ⊤
    unfold minimalCemeteryPathValue
    rw [dite_eq_left (show ∃ k, ENNReal.ofReal (T : ℝ) <
      cemeteryJumpTime z (cemeteryRate d n) hold (k + 1) from ⟨k, hk⟩)]
    exact ne_of_lt (hz (Nat.find _))
  have hsource : ∀ᵐ w ∂((canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov
      (x : WithTop ℝ)).prod iidUnitExponentialLaw), ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      (Q.path T w).1 t ≠ ⊤ := by
    filter_upwards [Q.path_eval T, hmin] with w heval hterminal
    intro t ht
    apply hterminal
    change minimalCemeteryPathValue w.1 (cemeteryRate d n) w.2 (T : ℝ) = ⊤
    rw [← heval ⟨T, T.coe_nonneg, le_rfl⟩]
    exact (Q.path T w).2.2 t ⟨T, T.coe_nonneg, le_rfl⟩ ht t.2.2
  rw [Q.law_eq T]
  have hms : MeasurableSet {p : CemeteryPath (T : ℝ) | ∀ t, p.1 t ≠ ⊤} := by
    rw [show {p : CemeteryPath (T : ℝ) | ∀ t, p.1 t ≠ ⊤} =
      {p | p.1 ⟨T, T.coe_nonneg, le_rfl⟩ ≠ ⊤} by
      ext p
      constructor
      · intro hp
        exact hp _
      · intro hp t ht
        exact hp (p.2.2 t ⟨T, T.coe_nonneg, le_rfl⟩ ht t.2.2)]
    exact ((measurable_pi_apply _).comp measurable_subtype_coe)
      (measurableSet_singleton ⊤).compl
  exact (ae_map_iff (Q.measurable_path T).aemeasurable hms).mpr hsource

/-- Real fixed-horizon laws transported from the canonical cutoff realization. -/
private theorem exists_cutoffRealTransport (data : LogJumpGeneratorData)
    (hdata : data.Valid) (n : ℕ) (x : ℝ) :
    ∃ law : ∀ T : ℝ≥0, ProbabilityMeasure (D (T : ℝ) ℝ),
      (∀ S T : ℝ≥0, ∀ h : (S : ℝ) ≤ (T : ℝ),
        (law T).map (BGW.Skorokhod.restrict h) = law S) ∧
      ∀ T : ℝ≥0, ∃ F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ,
        Measurable F ∧ (law T : Measure _) =
          ((cutoffMinimalProcess data hdata n x).law T : Measure _).map F ∧
          ∀ᵐ p ∂((cutoffMinimalProcess data hdata n x).law T : Measure _),
            ∀ t, F p t = (p.1 t).recTopCoe 0 id := by
  exact LogJumpApproximation.realTransportFamily_of_minimal (cutoffMinimalProcess data hdata n x)
    (fun T => cutoff_nonexplosive data hdata n x T)

end BGW.Probability.TimeChange.LogJumpApproximationCutoff
