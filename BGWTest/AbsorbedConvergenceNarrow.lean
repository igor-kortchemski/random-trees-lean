/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorbedConvergence
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Narrow consumer for the canonical crossing estimates and compact-horizon cap removal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGWTest.AbsorbedConvergenceNarrow

open BGW.Probability.TimeChange BGW.Skorokhod

private def down (j : ℕ) : ℕ := max (j - 1) 1

private noncomputable def downKernel : Kernel ℕ ℕ :=
  Kernel.deterministic down (measurable_of_countable _)

private local instance : IsMarkovKernel downKernel := by
  unfold downKernel
  infer_instance

private lemma down_integrable (β : ℝ) (j : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ) ^ β) (downKernel j) := by
  rw [downKernel, Kernel.deterministic_apply]
  exact integrable_dirac (by simp)

private lemma down_drift {β : ℝ} (hβ : 0 ≤ β) (j : ℕ) (hj : 1 < j) :
    ∫ k, (k : ℝ) ^ β ∂downKernel j ≤ (j : ℝ) ^ β := by
  rw [downKernel, Kernel.deterministic_apply, integral_dirac]
  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hβ
  exact_mod_cast (max_le (Nat.sub_le j 1) hj.le : down j ≤ j)

example (i : ℕ) : IsProbabilityMeasure (canonicalChainMeasure downKernel i) := inferInstance

example (i : ℕ) : ∀ᵐ ω ∂canonicalChainMeasure downKernel i, ω 0 = i :=
  ae_apply_zero_canonicalChainMeasure downKernel i

example (i : ℕ) :
    Supermartingale
      (stoppedProcess (fun k ω => (ω k : ℝ) ^ (1 : ℝ))
        (hittingAfter (fun k ω => ω k) (Iic 1) 0))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure downKernel i) :=
  supermartingale_stoppedProcess_rpow_of_kernel 1 i (fun j _ => down_integrable 1 j)
    (down_drift zero_le_one)

example (i : ℕ) :
    Supermartingale
      (stoppedProcess (fun k ω => (ω k : ℝ) ^ (0 : ℝ))
        (hittingAfter (fun k ω => ω k) (Iic 1) 0))
      (Filtration.piLE (X := fun _ : ℕ => ℕ)) (canonicalChainMeasure downKernel i) :=
  supermartingale_stoppedProcess_rpow_of_kernel 1 i (fun j _ => down_integrable 0 j)
    (down_drift le_rfl)

private abbrev Coord (k : ℕ) (ω : ℕ → ℕ) : ℕ := ω k

private lemma first_hit (ω : ℕ → ℕ) (s : Set ℕ) (k : ℕ) (hk : ω k ∈ s)
    (hprev : ∀ l < k, ω l ∉ s) :
    hittingAfter Coord s 0 ω = (k : WithTop ℕ) := by
  apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le k) hk)
  by_contra! hlt
  obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
  have hm := hittingAfter_mem_set_of_ne_top (hlt.trans_le le_top).ne
  rw [← hl] at hm hlt
  exact hprev l (WithTop.coe_lt_coe.mp hlt) hm

private def downPath (i k : ℕ) : ℕ := max (i - k) 1

private lemma downPath_hit (i : ℕ) :
    hittingAfter Coord (Iic 1) 0 (downPath i) = ((i - 1 : ℕ) : WithTop ℕ) := by
  apply first_hit
  · change max (i - (i - 1)) 1 ≤ 1
    omega
  · intro l hl
    change ¬ max (i - l) 1 ≤ 1
    omega

private lemma downPath_no_cross {i N : ℕ} (hi : 1 ≤ i) (hN : i < N) :
    ¬ highBeforeLow Coord 1 N (downPath i) := by
  have htop : hittingAfter Coord (Ici N) 0 (downPath i) = ⊤ := by
    apply hittingAfter_eq_top_iff.mpr
    intro k _
    change ¬ N ≤ max (i - k) 1
    omega
  simp [highBeforeLow, htop]

example (i : ℕ) :
    stoppedProcess Coord (hittingAfter Coord (Iic 1) 0) i (downPath i) = 1 := by
  have hle : hittingAfter Coord (Iic 1) 0 (downPath i) ≤ (i : WithTop ℕ) := by
    rw [downPath_hit]
    exact_mod_cast Nat.sub_le i 1
  rw [stoppedProcess_eq_of_ge (u := Coord) (i := i) hle, downPath_hit]
  change max (i - (i - 1)) 1 = 1
  omega

example (ω : ℕ → ℕ) (h : ω 0 ≤ 3) : hittingAfter Coord (Iic 3) 0 ω = 0 := by
  simpa using first_hit ω (Iic 3) 0 h (fun _ hl => (Nat.not_lt_zero _ hl).elim)

example : ¬ highBeforeLow Coord 1 5 (fun _ => 3) := by
  have hhigh : hittingAfter Coord (Ici 5) 0 (fun _ => 3) = ⊤ :=
    hittingAfter_eq_top_iff.mpr (by simp [Coord])
  have hlow : hittingAfter Coord (Iic 1) 0 (fun _ => 3) = ⊤ :=
    hittingAfter_eq_top_iff.mpr (by simp [Coord])
  simp [highBeforeLow, hhigh, hlow]

private def rebound (k : ℕ) : ℕ :=
  match k with
  | 0 => 4
  | 1 => 2
  | 2 => 5
  | _ => 1

private lemma rebound_low : hittingAfter Coord (Iic 3) 0 rebound = (1 : WithTop ℕ) := by
  apply first_hit (k := 1) _ _ (by decide)
  intro l hl
  have : l = 0 := by omega
  subst l
  decide

private lemma rebound_restart : highBeforeLow (fun n ω => ω (1 + n)) 1 5 rebound := by
  let ω := fun n => rebound (1 + n)
  change highBeforeLow Coord 1 5 ω
  have hhigh : hittingAfter Coord (Ici 5) 0 ω = (1 : WithTop ℕ) := by
    apply first_hit (k := 1) _ _ (by decide)
    intro l hl
    have : l = 0 := by omega
    subst l
    decide
  have hlow : hittingAfter Coord (Iic 1) 0 ω = (2 : WithTop ℕ) := by
    apply first_hit (k := 2) _ _ (by decide)
    intro l hl
    have hl' : l = 0 ∨ l = 1 := by omega
    rcases hl' with rfl | rfl <;> decide
  unfold highBeforeLow
  rw [hhigh, hlow]
  exact_mod_cast (by decide : (1 : ℕ) < 2)

private lemma rebound_crosses : highBeforeLow Coord 1 5 rebound := by
  apply (restart_highBeforeLow Coord (M := 3) (by decide) (by decide) rebound).mpr
  exact Or.inr ⟨1, rebound_low, 2, by decide, by decide, rfl, rebound_restart⟩

example :
    ∃ k : ℕ, hittingAfter Coord (Iic 3) 0 rebound = (k : WithTop ℕ) ∧
      ∃ j : ℕ, 1 < j ∧ j ≤ 3 ∧ rebound k = j ∧
        highBeforeLow (fun n ω => Coord (k + n) ω) 1 5 rebound := by
  have h := (restart_highBeforeLow Coord (K := 1) (M := 3) (N := 5)
    (by decide) (by decide) rebound).mp rebound_crosses
  refine h.resolve_left ?_
  have hfirst : hittingAfter Coord (Ici 5) 0 rebound = (2 : WithTop ℕ) := by
    apply first_hit (k := 2) _ _ (by decide)
    intro l hl
    have hl' : l = 0 ∨ l = 1 := by omega
    rcases hl' with rfl | rfl <;> decide
  unfold highBeforeLow
  rw [hfirst, rebound_low]
  exact_mod_cast (by decide : ¬ (2 : ℕ) < 1)

example : highBeforeLow Coord 1 5 (fun n => rebound (1 + n)) ∧
    ¬ highBeforeLow Coord 2 5 (fun n => rebound (1 + n)) := by
  refine ⟨rebound_restart, ?_⟩
  have hzero := first_hit (fun n => rebound (1 + n)) (Iic 2) 0 (by decide)
    (fun _ hl => (Nat.not_lt_zero _ hl).elim)
  unfold highBeforeLow
  rw [hzero]
  exact not_lt_of_ge bot_le

example : highBeforeLow Coord 1 4 rebound := by
  apply (restart_highBeforeLow Coord (M := 3) (by decide) (by decide) rebound).mpr
  left
  have hhigh := first_hit rebound (Ici 4) 0 (by decide)
    (fun _ hl => (Nat.not_lt_zero _ hl).elim)
  unfold highBeforeLow
  rw [hhigh, rebound_low]
  exact_mod_cast (by decide : (0 : ℕ) < 1)

example (i : ℕ) :
    (canonicalChainMeasure downKernel i).real {ω | highBeforeLow Coord 1 5 ω} ≤
      (canonicalChainMeasure downKernel i).real {ω | highBeforeLow Coord 3 5 ω} +
      ∑ j ∈ Finset.Icc 2 3, (canonicalChainMeasure downKernel j).real
        {ω | highBeforeLow Coord 1 5 ω} :=
  measureReal_highBeforeLow_le_of_markov (by decide) (by decide)

example :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ (1 / 2 : ℝ) ^ 2 * n →
      (canonicalChainMeasure downKernel i).real
        {ω | highBeforeLow Coord 1 (chainHighLevel (1 / 2) n) ω} ≤
          2 * (1 / 2 : ℝ) ^ (2 : ℝ) :=
  eventually_measureReal_highBeforeLow_le_two_rpow (M := 1) (by norm_num) (by norm_num)
    le_rfl (fun j _ => down_integrable 2 j) (down_drift (by norm_num))
    (fun _ hj hj' => (hj.not_ge hj').elim)

private noncomputable def decay : DLoc :=
  ⟨fun u => -(u : ℝ), (continuous_neg.comp continuous_subtype_val).isCadlag⟩

private lemma decay_atBot : Tendsto decay.1 atTop atBot :=
  tendsto_neg_atTop_atBot.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

private lemma decay_integrable : exponentialClockLocallyIntegrable 1 decay.1 :=
  exponentialClockLocallyIntegrable_of_isCadlag decay.2

private lemma decay_clock (u : ℝ≥0) :
    exponentialClock 1 decay.1 u = 1 - Real.exp (-(u : ℝ)) := by
  calc
    exponentialClock 1 decay.1 u =
        ∫ s in 0..(u : ℝ), Real.exp (1 * decay.1 s.toNNReal) :=
      (intervalIntegral.integral_of_le (μ := volume) u.2).symm
    _ = ∫ s in 0..(u : ℝ), Real.exp (-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 := (mem_uIcc.mp hs).elim And.left (fun h => u.2.trans h.1)
      simp [decay, Real.coe_toNNReal _ hs0]
    _ = _ := by rw [intervalIntegral.integral_comp_neg, integral_exp]; simp

private lemma decay_lifetime : exponentialClockLifetime 1 decay.1 = 1 := by
  rw [exponentialClockLifetime]
  have hlim : Tendsto (fun u : ℝ≥0 => ENNReal.ofReal (exponentialClock 1 decay.1 u))
      atTop (𝓝 1) := by
    simp_rw [decay_clock]
    have hconst : Tendsto (fun _ : ℝ≥0 => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hreal : Tendsto (fun u : ℝ≥0 => 1 - Real.exp (-(u : ℝ))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, decay, sub_zero] using
        hconst.sub (Real.tendsto_exp_atBot.comp decay_atBot)
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  apply le_antisymm
  · refine iSup_le fun u => ?_
    rw [decay_clock, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (Real.exp_pos _).le)
  · exact le_of_tendsto' hlim (fun u => le_iSup
      (fun v : ℝ≥0 => ENNReal.ofReal (exponentialClock 1 decay.1 v)) u)

private noncomputable def decayCapped (T : ℝ≥0) (H : ℝ) : D H ℝ :=
  stoppedExpPath decay 1 decay.1 decay_integrable T H

example :
    absorbedExpPath decay 1 decay_atBot 2 ⟨0, le_rfl, by norm_num⟩ = 1 := by
  rw [absorbedExpPath_apply, absorbedExponentialTimeChange_of_nonpos decay_integrable le_rfl]
  simp [decay]

private lemma decay_absorbed_two :
    absorbedExpPath decay 1 decay_atBot 2 ⟨2, by norm_num, le_rfl⟩ = 0 := by
  rw [absorbedExpPath_apply]
  exact absorbedExponentialTimeChange_eq_zero (by rw [decay_lifetime]; norm_num)

example :
    Measurable (fun _ : ℕ => absorbedExpPath decay 1 decay_atBot 2) :=
  measurable_absorbedExpPath measurable_const _ (fun _ => decay_atBot) _

private lemma decay_tail_bound (T u : ℝ≥0) (hu : T ≤ u) :
    Real.exp (decay.1 u) ≤ Real.exp (-(T : ℝ)) :=
  Real.exp_le_exp.mpr (neg_le_neg hu)

example : dist (absorbedExpPath decay 1 decay_atBot 2) (decayCapped 1 2) ≤ Real.exp (-1) := by
  exact dist_absorbedExpPath_stoppedExpPath_le decay 1 decay_atBot 1
    (fun u hu => decay_tail_bound 1 u hu)

example : absorbedExpPath decay 1 decay_atBot 2 ≠ decayCapped 1 2 := by
  intro h
  have h₂ := congrArg (fun p : D 2 ℝ => p ⟨2, by norm_num, le_rfl⟩) h
  rw [decay_absorbed_two] at h₂
  change 0 = Real.exp (decay.1 (boundedExponentialClockInverse 1 decay.1 1 2)) at h₂
  exact (ne_of_gt (Real.exp_pos _)) h₂.symm

example (t : Icc (0 : ℝ) 2) : decayCapped 0 2 t = 1 := by
  change stoppedExponentialTimeChange 1 decay.1 0 t.1 = 1
  rw [stoppedExponentialTimeChange_zero_horizon]
  simp [decay]

example : absorbedExpPath decay 1 decay_atBot (-1) = decayCapped 1 (-1) := by
  ext t
  exfalso
  linarith [t.2.1, t.2.2]

private noncomputable def twoAtoms : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private local instance : IsProbabilityMeasure twoAtoms :=
  ⟨by simpa [twoAtoms, div_eq_mul_inv] using ENNReal.inv_two_add_inv_two⟩

private noncomputable def twoAtomsLaw : ProbabilityMeasure ℝ := ⟨twoAtoms, inferInstance⟩

private lemma twoAtoms_error_one :
    twoAtoms.real {x | (1 / 2 : ℝ) < dist x (min x 1)} = 1 / 2 := by
  have hs : MeasurableSet {x : ℝ | (1 / 2 : ℝ) < dist x (min x 1)} :=
    measurableSet_lt measurable_const
      (measurable_id.dist (measurable_id.min measurable_const))
  rw [measureReal_def, twoAtoms, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  norm_num [Set.indicator, Real.dist_eq]

example :
    twoAtoms.real {x | (1 / 2 : ℝ) < dist x (min x 1)} ≤ 1 / 2 := by
  have h := measureReal_dist_gt_le_two_bad_events (μ := twoAtoms) id (fun x => min x 1)
    (A := {x | (1 / 2 : ℝ) < dist x (min x 1)}) (B := ∅)
    (fun _ hx _ => le_of_not_gt hx)
  simpa only [id_eq, twoAtoms_error_one, measureReal_empty, add_zero] using h

private lemma twoAtoms_error_two (ε : ℝ) (hε : 0 < ε) :
    twoAtoms.real {x | ε < dist x (min x 2)} < ε := by
  have hs : MeasurableSet {x : ℝ | ε < dist x (min x 2)} :=
    measurableSet_lt measurable_const
      (measurable_id.dist (measurable_id.min measurable_const))
  rw [measureReal_def, twoAtoms, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simpa [Set.indicator, Real.dist_eq, not_lt_of_ge hε.le] using hε

example :
    Tendsto (fun _ : ℕ => twoAtomsLaw.map (fun x : ℝ => x)) atTop
      (𝓝 (twoAtomsLaw.map (fun x : ℝ => x))) := by
  apply tendsto_probabilityMap_of_capped (fun _ : ℕ => twoAtomsLaw) twoAtomsLaw
    (fun _ (x : ℝ) => x) (fun x : ℝ => x)
    (fun _ T (x : ℝ) => min x T) (fun T (x : ℝ) => min x T) (fun _ => measurable_id)
    measurable_id (fun _ _ => measurable_id.min measurable_const)
    (fun _ => measurable_id.min measurable_const) (fun _ => tendsto_const_nhds)
  exact fun ε hε => ⟨2, twoAtoms_error_two ε hε, Eventually.of_forall fun _ =>
    twoAtoms_error_two ε hε⟩

example :
    Tendsto (fun _ : ℕ => (diracProba (0 : ℕ)).map
      (fun _ => absorbedExpPath decay 1 decay_atBot 2)) atTop
      (𝓝 ((diracProba (0 : ℕ)).map (fun _ => absorbedExpPath decay 1 decay_atBot 2))) := by
  apply tendsto_absorbedExpPath (fun _ => diracProba (0 : ℕ)) (diracProba (0 : ℕ))
    (by norm_num) (fun _ _ => absorbedExpPath decay 1 decay_atBot 2)
    (fun _ T _ => decayCapped T 2) (fun _ => measurable_const) (fun _ _ => measurable_const)
    measurable_const (fun _ => decay_atBot) (fun _ => tendsto_const_nhds)
  intro ε hε
  have hlim : Tendsto (fun T : ℝ≥0 => Real.exp (-(T : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp decay_atBot
  obtain ⟨T, hT⟩ := (hlim.eventually_le_const hε).exists
  have hd := dist_absorbedExpPath_stoppedExpPath_le (H := 2) decay 1 decay_atBot T
    (fun u hu => decay_tail_bound T u hu)
  have hempty : {_ω : ℕ | ε < dist (absorbedExpPath decay 1 decay_atBot 2)
      (decayCapped T 2)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    exact (not_lt_of_ge (hd.trans hT)) hω
  refine ⟨T, ?_, Eventually.of_forall fun _ => ?_⟩
  all_goals
    change (diracProba (0 : ℕ) : Measure ℕ).real
      {_ω : ℕ | ε < dist (absorbedExpPath decay 1 decay_atBot 2) (decayCapped T 2)} < ε
    rw [hempty, measureReal_empty]
    exact hε

example :
    Tendsto (fun _ : ℕ => diracProba (decayCapped 1 (1 - Real.exp (-1)))) atTop
      (𝓝 (diracProba (decayCapped 1 (1 - Real.exp (-1))))) := by
  have hH : 0 ≤ 1 - Real.exp (-1) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have hlife : ENNReal.ofReal (1 - Real.exp (-1)) < exponentialClockLifetime 1 decay.1 := by
    rw [decay_lifetime, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (sub_lt_self _ (Real.exp_pos _))
  have hpaths : Tendsto (fun _ : ℕ => decayCapped 1 (1 - Real.exp (-1))) atTop
      (𝓝 (decayCapped 1 (1 - Real.exp (-1)))) :=
    tendsto_stoppedExponentialTimeChange_of_j1 1 hH (x := fun _ => decay) tendsto_const_nhds
      hlife (fun _ _ => (continuous_neg.comp continuous_subtype_val).continuousAt)
      (fun _ _ => (continuous_neg.comp continuous_subtype_val).continuousWithinAt)
  exact continuous_diracProba.continuousAt.tendsto.comp hpaths

private lemma diracReal_zero_of_notMem {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω]
    {a : Ω} {s : Set Ω} (ha : a ∉ s) : (Measure.dirac a).real s = 0 := by
  rw [Measure.dirac_real_apply, Set.indicator_of_notMem ha]

private abbrev rawFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℕ) :=
  Filtration.const ℝ≥0 _ le_rfl

private lemma decaySuper (T : ℝ≥0) :
    Supermartingale (fun u (_ : ℕ) => Real.exp ((2 : ℝ) * (decay.1 (T + u) - decay.1 T)))
      rawFiltration (Measure.dirac 0) := by
  refine ⟨fun _ => stronglyMeasurable_const, ?_, fun _ => integrable_const _⟩
  intro u v huv
  rw [condExp_const (rawFiltration.le u)]
  filter_upwards with _
  apply Real.exp_le_exp.mpr
  have hreal : (u : ℝ) ≤ v := huv
  simp only [decay, NNReal.coe_add]
  linarith

example :
    (Measure.dirac (0 : ℕ)).real {_ω : ℕ | (1 / 2 : ℝ) <
      dist (absorbedExpPath decay 1 decay_atBot 2) (decayCapped 3 2)} <
        2 * (1 / 2 : ℝ) ^ (2 : ℝ) := by
  apply measureReal_absorbedPath_dist_gt_lt_two_rpow (x := fun _ : ℕ => decay)
    (by norm_num) (by norm_num) (fun _ => decay_atBot) _ (decaySuper 3)
  have hsmall : Real.exp (-3) < (1 / 2 : ℝ) ^ 2 := by
    have h := Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
    norm_num at h ⊢
    linarith
  rw [diracReal_zero_of_notMem (by exact not_le_of_gt hsmall)]
  positivity

private noncomputable def downLaw : ProbabilityMeasure (ℕ → ℕ) := diracProba (downPath 4)

private noncomputable def stopState : ℕ → (ℕ → ℕ) → ℕ :=
  stoppedProcess Coord (hittingAfter Coord (Iic 1) 0)

private noncomputable def readState (n c : ℕ) (ω : ℕ → ℕ) : D 2 ℝ :=
  ⟨fun _ => (stopState c ω : ℝ) / n, IsCadlag.const⟩

private lemma stopState_down (c : ℕ) : stopState c (downPath 4) = downPath 4 (min c 3) := by
  have h := downPath_hit 4
  change hittingAfter Coord (Iic 1) 0 (downPath 4) = (3 : WithTop ℕ) at h
  unfold stopState
  rcases le_total c 3 with hc | hc
  · have hle : (c : WithTop ℕ) ≤ hittingAfter Coord (Iic 1) 0 (downPath 4) := by
      rw [h]
      exact_mod_cast hc
    rw [stoppedProcess_eq_of_le (u := Coord) (i := c) hle, min_eq_left hc]
  · have hle : hittingAfter Coord (Iic 1) 0 (downPath 4) ≤ (c : WithTop ℕ) := by
      rw [h]
      exact_mod_cast hc
    rw [stoppedProcess_eq_of_ge (u := Coord) (i := c) hle, h, min_eq_right hc]
    have hthree : (3 : WithTop ℕ).untopA = (3 : ℕ) :=
      (congrArg (fun t : WithTop ℕ => t.untopA) (WithTop.coe_ofNat 3)).symm.trans
        (WithTop.untopD_coe _ 3)
    rw [hthree]

private lemma stopState_down_le (c : ℕ) : stopState c (downPath 4) ≤ 4 := by
  rw [stopState_down]
  exact max_le (Nat.sub_le ..) (by decide)

private lemma small_down (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, (downLaw : Measure (ℕ → ℕ)).real
      {ω | (1 / 2 : ℝ) ^ 2 ≤ (stopState c ω : ℝ) / n} < (1 / 2 : ℝ) ^ (2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (17 : ℕ)] with n hn
  have hn' : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hs : (stopState c (downPath 4) : ℝ) / n < (1 / 2 : ℝ) ^ 2 := by
    apply (div_lt_iff₀ hpos).mpr
    have hc : (stopState c (downPath 4) : ℝ) ≤ 4 := by exact_mod_cast stopState_down_le c
    linarith
  change (Measure.dirac (downPath 4)).real _ < _
  rw [diracReal_zero_of_notMem (by exact not_le_of_gt hs)]
  positivity

private lemma post_down (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, (downLaw : Measure (ℕ → ℕ)).real
      {ω | (stopState c ω : ℝ) / n < (1 / 2 : ℝ) ^ 2 ∧
        ((1 : ℕ) : ℝ) < (stopState c ω : ℝ) ∧
        highBeforeLow (fun k ω => ω (c + k)) 1 (chainHighLevel (1 / 2) n) ω} ≤
      2 * (1 / 2 : ℝ) ^ (2 : ℝ) := by
  filter_upwards [eventually_ge_atTop (9 : ℕ)] with n hn
  have hN : 4 < chainHighLevel (1 / 2) n := by
    apply lt_of_lt_of_le (Nat.lt_ceil.mpr _) (le_max_right _ _)
    have hn' : (9 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpost : ∀ j : ℕ, stopState c (downPath 4) = j → 1 < j →
      ¬ highBeforeLow (fun k ω => ω (c + k)) 1 (chainHighLevel (1 / 2) n) (downPath 4) := by
    intro j hj h1j
    have hc : c < 3 := by
      by_contra! hc
      rw [stopState_down, min_eq_right hc] at hj
      have : downPath 4 3 = 1 := rfl
      omega
    have hj' : j = 4 - c := by
      rw [stopState_down, min_eq_left hc.le, downPath] at hj
      omega
    have hshift : (fun k => downPath 4 (c + k)) = downPath j := by
      ext k
      simp [hj', downPath, Nat.sub_sub]
    have hjN : j < chainHighLevel (1 / 2) n :=
      (hj ▸ stopState_down_le c).trans_lt hN
    change ¬ highBeforeLow Coord 1 (chainHighLevel (1 / 2) n) (fun k => downPath 4 (c + k))
    rw [hshift]
    exact downPath_no_cross h1j.le hjN
  change (Measure.dirac (downPath 4)).real _ ≤ _
  rw [diracReal_zero_of_notMem]
  · positivity
  · intro h
    exact hpost _ rfl (by exact_mod_cast h.2.1) h.2.2

private lemma down_cap_error (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, (downLaw : Measure (ℕ → ℕ)).real
      {ω | (1 / 2 : ℝ) < dist (readState n 3 ω) (readState n (min 3 c) ω)} <
        3 * (1 / 2 : ℝ) ^ (2 : ℝ) := by
  exact eventually_measureReal_absorbedPath_dist_gt_lt_three_rpow (T := 1) (K := 1)
    (μ := fun _ => downLaw) (sample := fun _ _ _ => 3) (capIndex := fun _ _ => c)
    (Y := fun n => readState n 3) (Ycap := fun n _ => readState n (min 3 c))
    (by norm_num) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (small_down c) (post_down c)

example (c : {c : ℕ // c = 1 ∨ c = 4}) :
    ∀ᶠ n : ℕ in atTop, (downLaw : Measure (ℕ → ℕ)).real
      {ω | (1 / 2 : ℝ) < dist (readState n 3 ω) (readState n (min 3 c.1) ω)} <
        3 * (1 / 2 : ℝ) ^ (2 : ℝ) := down_cap_error c.1

example (t : Icc (0 : ℝ) 2) :
    readState 10 3 (downPath 4) t = (1 : ℝ) / 10 ∧
    readState 10 1 (downPath 4) t = (3 : ℝ) / 10 := by
  change (stopState 3 (downPath 4) : ℝ) / 10 = _ ∧
    (stopState 1 (downPath 4) : ℝ) / 10 = _
  rw [stopState_down, stopState_down]
  norm_num [downPath]

example (t : Icc (0 : ℝ) 2) : readState 10 4 (downPath 4) t = (1 : ℝ) / 10 := by
  change (stopState 4 (downPath 4) : ℝ) / 10 = _
  rw [stopState_down]
  norm_num [downPath]

end BGWTest.AbsorbedConvergenceNarrow
