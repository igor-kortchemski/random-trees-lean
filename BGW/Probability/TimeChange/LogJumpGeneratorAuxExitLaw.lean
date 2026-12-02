/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LogJumpGeneratorAuxCemeteryEval
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxExit
import BGW.Probability.TimeChange.LogJumpGeneratorAuxContinuity
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxDynkin
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact exit from finite time grids in [BertoinKortchemski2016]

The stopped Dynkin identity controls the exit probability on each finite deterministic grid.
The terminal time is always included.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange

private def exitGridTerminal (T : ℝ≥0) : Icc (0 : ℝ) (T : ℝ) :=
  ⟨T, T.coe_nonneg, le_rfl⟩

private noncomputable def gridExit {T : ℝ≥0} (K : Set (WithTop ℝ))
    (grid : List (Icc (0 : ℝ) (T : ℝ))) (p : CemeteryPath (T : ℝ)) :
    Icc (0 : ℝ) (T : ℝ) := by
  classical
  exact grid.foldr (fun t s => min (if p.1 t ∉ K then t else exitGridTerminal T) s)
    (exitGridTerminal T)

private theorem gridExit_stopping {T : ℝ≥0} (K : Set (WithTop ℝ)) (hK : MeasurableSet K)
    (grid : List (Icc (0 : ℝ) (T : ℝ))) :
    IsStoppingTime (cemeteryFiltration (T : ℝ))
      (fun p => (gridExit K grid p : WithTop (Icc (0 : ℝ) (T : ℝ)))) := by
  classical
  induction grid with
  | nil => exact isStoppingTime_const _ _
  | cons t ts ih =>
      let s : Set (CemeteryPath (T : ℝ)) := {p | p.1 t ∉ K}
      have hs : MeasurableSet[(cemeteryFiltration (T : ℝ)) t] s := by
        have hle : MeasurableSpace.comap
            (fun p : CemeteryPath (T : ℝ) => p.1 t) inferInstance ≤
            (cemeteryFiltration (T : ℝ)) t := by
          change _ ≤ ⨆ u ≤ t, MeasurableSpace.comap
            (fun p : CemeteryPath (T : ℝ) => p.1 u) inferInstance
          exact le_iSup_of_le t (le_iSup_of_le (le_refl t) le_rfl)
        exact hle s ⟨Kᶜ, hK.compl, rfl⟩
      have ht : t ≤ exitGridTerminal T := t.2.2
      have hfirst := isStoppingTime_piecewise_const
        (𝒢 := cemeteryFiltration (T : ℝ)) ht hs
      have heq : (fun p => (gridExit K (t :: ts) p : WithTop (Icc (0 : ℝ) (T : ℝ)))) =
          fun p => min
            (s.piecewise (fun _ => (t : WithTop (Icc (0 : ℝ) (T : ℝ))))
              (fun _ => (exitGridTerminal T : WithTop (Icc (0 : ℝ) (T : ℝ)))) p)
            (gridExit K ts p : WithTop (Icc (0 : ℝ) (T : ℝ))) := by
        funext p
        change ((min (if p.1 t ∉ K then t else exitGridTerminal T)
          (gridExit K ts p) : Icc (0 : ℝ) (T : ℝ)) : WithTop (Icc (0 : ℝ) (T : ℝ))) = _
        rw [WithTop.coe_min]
        by_cases hp : p.1 t ∉ K
        · rw [ite_eq_left hp, Set.piecewise_eq_of_mem s _ _ (show p ∈ s from hp)]
        · rw [ite_eq_right hp, Set.piecewise_eq_of_notMem s _ _ (show p ∉ s from hp)]
      rw [heq]
      exact hfirst.min ih

private theorem measurable_gridExit {T : ℝ≥0} (K : Set (WithTop ℝ)) (hK : MeasurableSet K)
    (grid : List (Icc (0 : ℝ) (T : ℝ))) :
    Measurable (gridExit K grid) := by
  classical
  induction grid with
  | nil => exact measurable_const
  | cons t ts ih =>
      have hval : Measurable (fun p : CemeteryPath (T : ℝ) => p.1 t) :=
        (measurable_pi_apply t).comp measurable_subtype_coe
      have hs : MeasurableSet {p : CemeteryPath (T : ℝ) | p.1 t ∉ K} := hval hK.compl
      have hf : Measurable (fun p : CemeteryPath (T : ℝ) =>
          if p.1 t ∉ K then t else exitGridTerminal T) :=
        measurable_const.piecewise hs measurable_const
      exact hf.min ih

private theorem gridExit_eq_terminal_or_outside {T : ℝ≥0}
    (K : Set (WithTop ℝ)) (grid : List (Icc (0 : ℝ) (T : ℝ)))
    (p : CemeteryPath (T : ℝ)) :
    gridExit K grid p = exitGridTerminal T ∨ p.1 (gridExit K grid p) ∉ K := by
  classical
  induction grid with
  | nil => exact Or.inl rfl
  | cons t ts ih =>
      change min (if p.1 t ∉ K then t else exitGridTerminal T) (gridExit K ts p) =
        exitGridTerminal T ∨
        p.1 (min (if p.1 t ∉ K then t else exitGridTerminal T)
          (gridExit K ts p)) ∉ K
      by_cases ht : p.1 t ∉ K
      · rw [ite_eq_left ht, min_def]
        split
        · exact Or.inr ht
        · exact ih
      · have hle : gridExit K ts p ≤ exitGridTerminal T := (gridExit K ts p).2.2
        rw [ite_eq_right ht, min_eq_right hle]
        exact ih

private theorem gridExit_outside_of_exists {T : ℝ≥0}
    (K : Set (WithTop ℝ)) (grid : List (Icc (0 : ℝ) (T : ℝ)))
    (p : CemeteryPath (T : ℝ))
    (h : ∃ t ∈ exitGridTerminal T :: grid, p.1 t ∉ K) : p.1 (gridExit K grid p) ∉ K := by
  classical
  induction grid with
  | nil =>
      obtain ⟨t, ht, hbad⟩ := h
      have heq : t = exitGridTerminal T := by simpa using ht
      subst t
      exact hbad
  | cons t ts ih =>
      change p.1 (min (if p.1 t ∉ K then t else exitGridTerminal T) (gridExit K ts p)) ∉ K
      by_cases ht : p.1 t ∉ K
      · rw [ite_eq_left ht, min_def]
        split
        · exact ht
        · rename_i hts
          rcases gridExit_eq_terminal_or_outside K ts p with hend | hout
          · rw [hend] at hts
            exact (hts t.2.2).elim
          · exact hout
      · have hle : gridExit K ts p ≤ exitGridTerminal T := (gridExit K ts p).2.2
        rw [ite_eq_right ht, min_eq_right hle]
        apply ih
        obtain ⟨u, hu, hb⟩ := h
        simp only [List.mem_cons] at hu ⊢
        exact ⟨u, hu.elim Or.inl (fun k => k.elim (fun e => (ht (e ▸ hb)).elim) Or.inr), hb⟩

private theorem measurable_exitLawTimeClamp (T : ℝ≥0) : Measurable (cemeteryTimeClamp T) := by
  apply Measurable.subtype_mk
  exact measurable_const.max (measurable_id.min measurable_const)

private theorem cemeteryValue_range {f : ℝ → ℝ} (h01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (z : WithTop ℝ) : 0 ≤ cemeteryValue f z ∧ cemeteryValue f z ≤ 1 := by
  induction z with
  | top => exact ⟨le_rfl, zero_le_one⟩
  | coe z => exact h01 z

private theorem abs_cemeteryGen_le {g : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ z, |g z| ≤ ε) (z : WithTop ℝ) : |z.recTopCoe 0 g| ≤ ε := by
  induction z with
  | top => simpa only [WithTop.recTopCoe_top, abs_zero] using hε
  | coe z => exact hg z

private theorem measurable_integral_to_stop {Ω : Type*} [MeasurableSpace Ω] {T : ℝ≥0}
    {τ : Ω → Icc (0 : ℝ) (T : ℝ)} (hτ : Measurable τ) {G : Ω × ℝ → ℝ}
    (hG : Measurable G) : Measurable (fun p => ∫ r in Icc 0 (τ p).1, G (p, r)) := by
  let S : Set (Ω × ℝ) := {q | q.2 ∈ Icc 0 (τ q.1).1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_subtype_coe.comp (hτ.comp measurable_fst)))
  have hI :=
    (hG.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  convert hI.measurable using 1
  funext p
  rw [← integral_indicator measurableSet_Icc]
  congr 1

private theorem norm_integral_to_stop {T : ℝ≥0} (t : Icc (0 : ℝ) (T : ℝ))
    {G : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hG : ∀ r, ‖G r‖ ≤ ε) :
    ‖∫ r in Icc 0 t.1, G r‖ ≤ ε * (T : ℝ) := by
  have hvol : (volume : Measure ℝ) (Icc 0 t.1) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have h := norm_setIntegral_le_of_norm_le_const hvol (fun r _ => hG r)
  rw [measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal t.2.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left t.2.2 hε)

private theorem stoppedDynkin_test_bound (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (x : ℝ) (T : ℝ≥0) (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDyn : CemeteryStoppedDynkin data n x T μ)
    {τ : CemeteryPath (T : ℝ) → Icc (0 : ℝ) (T : ℝ)}
    (hτ : Measurable τ) (hstop : IsStoppingTime (cemeteryFiltration (T : ℝ))
      (fun p => (τ p : WithTop (Icc (0 : ℝ) (T : ℝ)))))
    {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) (hfx : f x = 1)
    (h01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hgen : ∀ z, |interpGenerator data n f z| ≤ ε) :
    Integrable (fun p : CemeteryPath (T : ℝ) => cemeteryValue f (p.1 (τ p)))
      (μ : Measure (CemeteryPath (T : ℝ))) ∧
      1 - (∫ p, cemeteryValue f (p.1 (τ p)) ∂(μ : Measure (CemeteryPath (T : ℝ)))) ≤
        ε * (T : ℝ) := by
  let m := (μ : Measure (CemeteryPath (T : ℝ)))
  let eval : CemeteryPath (T : ℝ) × Icc (0 : ℝ) (T : ℝ) → WithTop ℝ :=
    fun q => q.1.1 q.2
  let F (p : CemeteryPath (T : ℝ)) : ℝ := cemeteryValue f (eval (p, τ p))
  let G (q : CemeteryPath (T : ℝ) × ℝ) : ℝ :=
    cemeteryGenerator data n f (eval (q.1, cemeteryTimeClamp T q.2))
  have hEval : Measurable eval := measurable_cemeteryEval₂ _ T.coe_nonneg
  have hF : Measurable F :=
    (measurable_cemeteryExtension hf.1.continuous.measurable).comp
      (hEval.comp (measurable_id.prodMk hτ))
  have hFint : Integrable F m := by
    apply (integrable_const 1).mono' hF.aestronglyMeasurable
    exact Eventually.of_forall fun p => by
      have hp := cemeteryValue_range h01 (eval (p, τ p))
      simpa only [F, Real.norm_eq_abs, abs_of_nonneg hp.1] using hp.2
  have hG : Measurable G :=
    (measurable_cemeteryExtension (LogJumpApproximation.interpGenerator_measurable data n f hf)).comp
      (hEval.comp (measurable_fst.prodMk
        ((measurable_exitLawTimeClamp T).comp measurable_snd)))
  have hGB (q : CemeteryPath (T : ℝ) × ℝ) : ‖G q‖ ≤ ε := by
    rw [Real.norm_eq_abs]
    exact abs_cemeteryGen_le hε hgen _
  let J (p : CemeteryPath (T : ℝ)) : ℝ := ∫ r in Icc 0 (τ p).1, G (p, r)
  have hJB (p : CemeteryPath (T : ℝ)) : ‖J p‖ ≤ ε * (T : ℝ) :=
    norm_integral_to_stop (τ p) hε fun r => hGB (p, r)
  have hJint : Integrable J m :=
    (integrable_const (ε * (T : ℝ))).mono'
      (measurable_integral_to_stop hτ hG).aestronglyMeasurable (Eventually.of_forall hJB)
  have hd : (∫ p, F p ∂m) - 1 = ∫ p, J p ∂m := by
    rw [← hfx]
    exact cemeteryStoppedDynkin_apply data n x T μ hDyn τ hτ hstop f hf hFint hJint
  have hJlower : -(ε * (T : ℝ)) ≤ ∫ p, J p ∂m := by
    have hh := integral_mono (integrable_const (-(ε * (T : ℝ)))) hJint (fun p =>
      (abs_le.mp (by simpa only [Real.norm_eq_abs] using hJB p)).1)
    simpa [m] using hh
  exact ⟨hFint, by linarith only [hd, hJlower]⟩

private theorem gridExit_bound (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (n : ℕ) (x : ℝ) (T : ℝ≥0) (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDyn : CemeteryStoppedDynkin data n x T μ)
    {f : ℝ → ℝ} (hf : f ∈ smoothCompactSupportTestSet) (hfx : f x = 1)
    (h01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hgen : ∀ z, |interpGenerator data n f z| ≤ ε)
    (K : Set (WithTop ℝ)) (hK : MeasurableSet K)
    (hout : ∀ z : WithTop ℝ, z ∉ K → cemeteryValue f z = 0)
    (grid : List (Icc (0 : ℝ) (T : ℝ))) :
    (μ : Measure (CemeteryPath (T : ℝ))).real
      {p | ∃ t ∈ exitGridTerminal T :: grid, p.1 t ∉ K} ≤
      ε * (T : ℝ) := by
  let m := (μ : Measure (CemeteryPath (T : ℝ)))
  let F (p : CemeteryPath (T : ℝ)) : ℝ := cemeteryValue f (p.1 (gridExit K grid p))
  have hTest := stoppedDynkin_test_bound data n x T μ hDyn
    (measurable_gridExit K hK grid) (gridExit_stopping K hK grid) hf hfx h01 hε hgen
  have hFint : Integrable F m := hTest.1
  let A : Set (CemeteryPath (T : ℝ)) :=
    {p | ∃ t ∈ exitGridTerminal T :: grid, p.1 t ∉ K}
  have hA : MeasurableSet A := by
    rw [show A = ⋃ t ∈ {u | u ∈ exitGridTerminal T :: grid}, {p | p.1 t ∉ K} by
      ext p
      simp [A]]
    apply MeasurableSet.biUnion (List.finite_toSet _).countable
    intro t _
    have hval : Measurable (fun p : CemeteryPath (T : ℝ) => p.1 t) :=
      (measurable_pi_apply t).comp measurable_subtype_coe
    exact hval hK.compl
  calc
    m.real A = ∫ p, A.indicator (fun _ => (1 : ℝ)) p ∂m := by
      rw [integral_indicator_const (μ := m) (1 : ℝ) hA, smul_eq_mul, mul_one]
    _ ≤ ∫ p, (1 - F p) ∂m := by
      apply integral_mono ((integrable_const 1).indicator hA) ((integrable_const 1).sub hFint)
      intro p
      change A.indicator (fun _ => (1 : ℝ)) p ≤ 1 - F p
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]
        have hZ : F p = 0 := hout _ (gridExit_outside_of_exists K grid p hp)
        rw [hZ, sub_zero]
      · rw [indicator_of_notMem hp]
        exact sub_nonneg.mpr (cemeteryValue_range h01 _).2
    _ = 1 - ∫ p, F p ∂m := by rw [integral_sub (integrable_const 1) hFint]; simp [m]
    _ ≤ ε * (T : ℝ) := hTest.2

private theorem terminalAvoidance_of_stoppedDynkin (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDyn : CemeteryStoppedDynkin data n x T μ)
    (hsmallTests : ∀ ε > 0, ∃ f : ℝ → ℝ, f ∈ smoothCompactSupportTestSet ∧ f x = 1 ∧
      (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧ ∀ z, |interpGenerator data n f z| ≤ ε) :
    (μ : Measure (CemeteryPath (T : ℝ))) {p | p.1 (exitGridTerminal T) = ⊤} = 0 := by
  let m := (μ : Measure (CemeteryPath (T : ℝ)))
  let A : Set (CemeteryPath (T : ℝ)) := {p | p.1 (exitGridTerminal T) = ⊤}
  have hreal : m.real A = 0 := by
    apply le_antisymm _ ENNReal.toReal_nonneg
    by_contra! hpos
    let ε := m.real A / (2 * ((T : ℝ) + 1))
    have hε : 0 < ε := div_pos hpos (by positivity)
    obtain ⟨f, hf, hfx, hrange, hgen⟩ := hsmallTests ε hε
    obtain ⟨B, hB⟩ := hf.2.isBounded.subset_closedBall (0 : ℝ)
    let K : Set (WithTop ℝ) := Icc ((-B : ℝ) : WithTop ℝ) (B : WithTop ℝ)
    have hout : ∀ z : WithTop ℝ, z ∉ K → cemeteryValue f z = 0 := by
      intro z hz
      induction z with
      | top => rfl
      | coe z =>
          change f z = 0
          by_contra hn
          have hz' : |z| ≤ B := by
            simpa [Real.dist_eq] using hB (subset_tsupport f hn)
          exact hz ⟨WithTop.coe_le_coe.mpr (abs_le.mp hz').1,
            WithTop.coe_le_coe.mpr (abs_le.mp hz').2⟩
    have hsub : A ⊆ {p | ∃ t ∈ exitGridTerminal T :: [], p.1 t ∉ K} := by
      intro p hp
      refine ⟨exitGridTerminal T, by simp, ?_⟩
      rw [show p.1 (exitGridTerminal T) = ⊤ from hp]
      simp [K]
    have hb := (measureReal_mono (μ := m) hsub).trans
      (gridExit_bound data n x T μ hDyn hf hfx hrange hε.le hgen
        K measurableSet_Icc hout [])
    have hsmall : ε * (T : ℝ) < m.real A := by
      calc
        ε * (T : ℝ) < ε * (2 * ((T : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left (by linarith [T.coe_nonneg]) hε
        _ = m.real A := div_mul_cancel₀ _ (by positivity)
    exact (not_lt_of_ge hb) hsmall
  exact (measureReal_eq_zero_iff (measure_ne_top m A)).mp hreal

private theorem terminalAvoidance_of_A1_A2_stoppedDynkin (data : LogJumpGeneratorData)
    (hdata : data.Valid) (hA1 : scaledJumpRatioVagueConvergence data) (hA2 : scaledTruncatedLogJumpMomentsConverge data) (n : ℕ) (x : ℝ) (T : ℝ≥0)
    (μ : ProbabilityMeasure (CemeteryPath (T : ℝ)))
    (hDyn : CemeteryStoppedDynkin data n x T μ) :
    (μ : Measure (CemeteryPath (T : ℝ))) {p | p.1 (exitGridTerminal T) = ⊤} = 0 := by
  let _ : IsMarkovKernel data.P := hdata.1
  apply terminalAvoidance_of_stoppedDynkin data n x T μ hDyn
  intro ε hε
  obtain ⟨f, hf, hfx, hrange, hgen⟩ := exists_exitTest_small_interp data hdata hA1 hA2 x hε
  exact ⟨f, hf, hfx, hrange, hgen n⟩

end BGW.Probability.TimeChange
