/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.JumpHold
import BGW.Probability.ExponentialRace
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase

/-!
# Narrow checks for jump-and-hold processes
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.JumpHold


/-- A source realization used to show that the unregularized path need not be absorbed. -/
private def badChain : ℕ → WithTop ℝ := fun n => if n = 0 then ⊤ else 0

/-- Unit rates and clocks make the first jump occur at time one. -/
private def unitRate : WithTop ℝ → ℝ≥0∞ := fun _ => 1

/-- Unit clocks make the first jump occur at time one. -/
private def unitClock : ℕ → ℝ := fun _ => 1

/-- At time zero the bad realization is at the cemetery. -/
example : minimalPathValue badChain unitRate unitClock 0 = ⊤ := by
  norm_num [minimalPathValue, jumpTime, badChain, unitRate, unitClock, Nat.find_eq_zero]

/-- At time one this realization has left the cemetery, so the raw formula is not absorbed. -/
example : minimalPathValue badChain unitRate unitClock 1 = 0 := by
  let h : ∃ k, ENNReal.ofReal (1 : ℝ) < jumpTime badChain unitRate unitClock (k + 1) := by
    refine ⟨1, ?_⟩
    norm_num [jumpTime, unitRate, unitClock, Finset.sum_range_succ]
  have hfind : Nat.find h = 1 := by
    rw [Nat.find_eq_iff]
    constructor
    · norm_num [jumpTime, unitRate, unitClock]
    · intro n hn
      interval_cases n
      norm_num [jumpTime, unitRate, unitClock, Finset.sum_range_succ]
  rw [minimalPathValue, dite_eq_left h]
  exact (congrArg badChain hfind).trans (by simp [badChain])

/-- The cemetery clamp and the distinguished origin agree. -/
example (T : ℝ≥0) : timeClamp T 0 = zeroTime T := by
  apply Subtype.ext
  simp [timeClamp, zeroTime]

/-- The generator and compensated process vanish for the zero test. -/
example (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (q : WithTop ℝ → ℝ≥0∞) {T : ℝ≥0}
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (p : AbsorbedPath (T : ℝ)) :
    (∀ z, generator κ q (fun _ => 0) z = 0) ∧ compensated κ q (fun _ => 0) t p = 0 := by
  have hExt (z : WithTop ℝ) : extend (fun _ => 0) z = 0 := by
    induction z <;> rfl
  have hGen (z : WithTop ℝ) : generator κ q (fun _ => 0) z = 0 := by
    induction z <;> simp [generator, hExt]
  exact ⟨hGen, by simp [compensated, hExt, hGen]⟩

example (T : ℝ≥0) (t : Icc (0 : ℝ) (T : ℝ)) : timeClamp T t.1 = t := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_left t.2.2)).trans (max_eq_right t.2.1)

example (T : ℝ≥0) (t : ℝ) : timeClamp T t = projIcc (0 : ℝ) (T : ℝ) T.coe_nonneg t := by
  apply Subtype.ext
  change max 0 (min t (T : ℝ)) = max 0 (min (T : ℝ) t)
  rw [min_comm]

example (z : ℕ → WithTop ℝ) (hold : ℕ → ℝ) (h : 0 < hold 0) (t : ℝ) :
    minimalPathValue z (fun _ => 0) hold t = z 0 := by
  have hfirst : ENNReal.ofReal t < jumpTime z (fun _ => 0) hold (0 + 1) := by
    simpa only [jumpTime, zero_add, Finset.sum_range_one,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr h)] using ENNReal.ofReal_lt_top (r := t)
  rw [minimalPathValue, dite_eq_left ⟨0, hfirst⟩, (Nat.find_eq_zero _).mpr hfirst]

example (z : ℕ → WithTop ℝ) (q : WithTop ℝ → ℝ≥0∞) (hold : ℕ → ℝ)
    (x : ℝ) (hz : z 0 = x) (h : 0 < hold 0) (hq : q x ≠ ⊤) (t : Icc (0 : ℝ) 0) :
    minimalPathValue z q hold t.1 = x := by
  have ht : t.1 = 0 := le_antisymm t.2.2 t.2.1
  have hfirst : ENNReal.ofReal t.1 < jumpTime z q hold (0 + 1) := by
    simp only [ht, ENNReal.ofReal_zero, jumpTime, zero_add, Finset.sum_range_one, hz]
    exact ENNReal.div_pos (ENNReal.ofReal_ne_zero_iff.mpr h) hq
  rw [minimalPathValue, dite_eq_left ⟨0, hfirst⟩, (Nat.find_eq_zero _).mpr hfirst, hz]

example (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ) (x : ℝ)
    (T : ℝ≥0) (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ)) :
    IsProbabilityMeasure (canonicalChainLaw κ hκ x) ∧
    IsProbabilityMeasure unitExponentialLaw ∧
    IsProbabilityMeasure (sourceLaw κ hκ x) ∧
    IsProbabilityMeasure (pathLaw κ hκ x F) :=
  ⟨isProbabilityMeasure_canonicalChainLaw κ hκ x,
    isProbabilityMeasure_unitExponentialLaw,
    isProbabilityMeasure_sourceLaw κ hκ x,
    isProbabilityMeasure_pathLaw κ hκ x F⟩

/-- All four compensation statements and the probability law use the same regularization. -/
example (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [hκ : IsMarkovKernel κ]
    (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0) (f : ℝ → ℝ) (hf : IsCompensatedTest f)
    (t : Icc (0 : ℝ) (T : ℝ)) (τ : AbsorbedPath (T : ℝ) → Icc (0 : ℝ) (T : ℝ))
    (hτ : Measurable τ)
    (hstop : IsStoppingTime (filtration (T : ℝ))
      (fun p => (τ p : WithTop (Icc (0 : ℝ) (T : ℝ))))) :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw κ hκ x, ∀ s, (F w).1 s = minimalPathValue w.1 q w.2 s.1) ∧
      ∃ μ : ProbabilityMeasure (AbsorbedPath (T : ℝ)),
        (μ : Measure (AbsorbedPath (T : ℝ))) = pathLaw κ hκ x F ∧
        Integrable (fun w : ℝ × AbsorbedPath (T : ℝ) =>
          generator κ q f (w.2.1 (timeClamp T w.1)))
          ((volume.restrict (Icc 0 t.1)).prod (μ : Measure _)) ∧
        Martingale (compensated κ q f) (filtration (T : ℝ)) μ ∧
        ((∫ p, extend f (p.1 t) ∂(μ : Measure (AbsorbedPath (T : ℝ)))) - f x =
          ∫ r in Icc 0 t.1, ∫ p, generator κ q f (p.1 (timeClamp T r))
            ∂(μ : Measure (AbsorbedPath (T : ℝ)))) ∧
        ((∫ p, extend f (p.1 (τ p)) ∂(μ : Measure (AbsorbedPath (T : ℝ)))) - f x =
          ∫ p, (∫ r in Icc 0 (τ p).1, generator κ q f (p.1 (timeClamp T r)))
            ∂(μ : Measure (AbsorbedPath (T : ℝ)))) := by
  obtain ⟨F, hF, hFeval⟩ := exists_regularized_jumpHold κ q hq hfinite hbounded x T
  let μ : ProbabilityMeasure (AbsorbedPath (T : ℝ)) := by
    letI := isProbabilityMeasure_pathLaw κ hκ x F
    exact ⟨pathLaw κ hκ x F, inferInstance⟩
  exact ⟨F, hF, hFeval, μ, rfl,
    integrable_generator κ q hq hfinite hbounded x T F hF hFeval f hf t,
    martingale_compensated κ q hq hfinite hbounded x T F hF hFeval f hf,
    integral_generator κ q hq hfinite hbounded x T F hF hFeval f hf t,
    integral_generator_stoppingTime κ q hq hfinite hbounded x T F hF hFeval f hf τ hτ hstop⟩

private noncomputable def cemeteryMap (g : ℝ → ℝ) (z : WithTop ℝ) : WithTop ℝ :=
  z.recTopCoe ⊤ fun x => (g x : WithTop ℝ)

private theorem measurable_cemeteryMap {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (cemeteryMap g) :=
  WithTop.measurable_of_measurable_comp_coe hg.withTop_coe

private noncomputable def cemeteryKernel (g : ℝ → ℝ) (hg : Measurable g) :
    Kernel (WithTop ℝ) (WithTop ℝ) :=
  Kernel.deterministic (cemeteryMap g) (measurable_cemeteryMap hg)

local instance (g : ℝ → ℝ) (hg : Measurable g) : IsMarkovKernel (cemeteryKernel g hg) :=
  Kernel.isMarkovKernel_deterministic _

private theorem cemeteryKernel_finite (g : ℝ → ℝ) (hg : Measurable g) (x : ℝ) :
    cemeteryKernel g hg (x : WithTop ℝ) {⊤} = 0 := by
  rw [cemeteryKernel, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  simp [cemeteryMap]

private theorem ae_deterministicChain (a : WithTop ℝ) {d : WithTop ℝ → WithTop ℝ}
    (hd : Measurable d) (z : ℕ → WithTop ℝ) (hz : z 0 = a)
    (hstep : ∀ n, d (z n) = z (n + 1)) :
    ∀ᵐ w ∂canonicalChainLaw (Kernel.deterministic d hd) inferInstance a, ∀ n, w n = z n := by
  let E := WithTop ℝ
  let K (n : ℕ) : Kernel (Finset.Iic n → E) E :=
    (Kernel.deterministic d hd).comap (fun p => p ⟨n, by simp⟩) (measurable_pi_apply _)
  have (n : ℕ) : IsMarkovKernel (K n) := by dsimp only [K]; infer_instance
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac a) K
  change ∀ᵐ w ∂Q, ∀ n, w n = z n
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero =>
    let ev (p : Finset.Iic 0 → E) := p ⟨0, by simp⟩
    have he : Measurable ev := measurable_pi_apply _
    have hmap : Q.map (fun w => w 0) = Measure.dirac a := by
      change Q.map (ev ∘ Preorder.frestrictLe 0) = _
      rw [← Measure.map_map he (Preorder.measurable_frestrictLe 0)]
      have hprefix : Q.map (Preorder.frestrictLe 0) =
          (Measure.dirac a).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm := by
        dsimp only [Q]
        rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
          Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
        simp
      rw [hprefix, Measure.map_map he (MeasurableEquiv.piUnique _).symm.measurable,
        Measure.map_dirac' (he.comp (MeasurableEquiv.piUnique _).symm.measurable)]
      rfl
    apply (mem_ae_map_iff (measurable_pi_apply 0).aemeasurable (measurableSet_singleton _)).mp
    rw [hmap, hz]
    exact (mem_ae_dirac_iff (measurableSet_singleton _)).mpr rfl
  | succ n ih =>
    let pair (w : ℕ → E) := (Preorder.frestrictLe n w, w (n + 1))
    have hp : Measurable pair :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have he : Q.map pair = Q.map (Preorder.frestrictLe n) ⊗ₘ K n :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    apply (ae_map_iff hp.aemeasurable (measurable_snd (measurableSet_singleton (z (n + 1))))).mp
    rw [he]
    apply Measure.ae_compProd_of_ae_ae (measurable_snd (measurableSet_singleton (z (n + 1))))
    have hprev : ∀ᵐ p ∂Q.map (Preorder.frestrictLe n), p ⟨n, by simp⟩ = z n := by
      let ev (p : Finset.Iic n → E) := p ⟨n, by simp⟩
      have hev : Measurable ev := measurable_pi_apply _
      have hm : MeasurableSet {p : Finset.Iic n → E | ev p = z n} :=
        hev (measurableSet_singleton (z n))
      exact (ae_map_iff (Preorder.measurable_frestrictLe n).aemeasurable hm).mpr ih
    filter_upwards [hprev] with p hp
    change ∀ᵐ y ∂K n p, y = z (n + 1)
    rw [show K n p = Measure.dirac (d (p ⟨n, by simp⟩)) from rfl, hp, hstep]
    exact (mem_ae_dirac_iff (measurableSet_singleton _)).mpr rfl

private theorem unitClock_marginal (n : ℕ) :
    unitExponentialLaw.map (fun e => e n) = expMeasure 1 := by
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact Measure.infinitePi_map_eval _ _

private theorem ae_unitClock_pos (n : ℕ) : ∀ᵐ e ∂unitExponentialLaw, 0 < e n := by
  apply (mem_ae_map_iff (measurable_pi_apply n).aemeasurable
    (measurableSet_Ioi (a := (0 : ℝ)))).mp
  rw [unitClock_marginal]
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  exact (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr (by
    rw [expMeasure_Ioi_of_nonneg one_pos le_rfl]
    norm_num)

private noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

private theorem tent_test : IsCompensatedTest tent := by
  apply IsCompensatedTest.of_continuous (by unfold tent; fun_prop)
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) ?_
  intro x hx
  have h : 1 ≤ |x - 1| := by
    rcases lt_or_ge x 0 with h | h
    · have hh : x - 1 ≤ 0 := by linarith
      rw [abs_of_nonpos hh]
      linarith
    · have hh : 2 < x := lt_of_not_ge fun hx' => hx ⟨h, hx'⟩
      rw [abs_of_nonneg (by linarith)]
      linarith
  exact max_eq_left (sub_nonpos.mpr h)

private noncomputable def oneKernel : Kernel (WithTop ℝ) (WithTop ℝ) :=
  cemeteryKernel (fun _ => 1) measurable_const

local instance : IsMarkovKernel oneKernel := by unfold oneKernel; infer_instance

private noncomputable def oneRate (z : WithTop ℝ) : ℝ≥0∞ := if z = 0 then 1 else 0

private theorem oneRate_measurable : Measurable oneRate :=
  measurable_const.piecewise (measurableSet_singleton _) measurable_const

private theorem oneRate_bounded (b : ℝ) : ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → oneRate z ≤ C := by
  refine ⟨1, fun z _ => ?_⟩
  unfold oneRate
  split_ifs <;> simp

private theorem oneKernel_finite (x : ℝ) : oneKernel (x : WithTop ℝ) {⊤} = 0 :=
  cemeteryKernel_finite _ measurable_const x

private def oneChain (n : ℕ) : WithTop ℝ := if n = 0 then 0 else 1

private theorem ae_oneChain :
    ∀ᵐ z ∂canonicalChainLaw oneKernel inferInstance 0, ∀ n, z n = oneChain n := by
  apply ae_deterministicChain _ (measurable_cemeteryMap (g := fun _ => 1) measurable_const)
    oneChain rfl
  intro n
  cases n <;> rfl

private theorem onePath_explicit (z : ℕ → WithTop ℝ) (e : ℕ → ℝ)
    (hz₀ : z 0 = 0) (hz₁ : z 1 = 1) (he₁ : 0 < e 1) (t : ℝ) (ht : 0 ≤ t) :
    minimalPathValue z oneRate e t = if t < e 0 then 0 else 1 := by
  have h01 : (1 : WithTop ℝ) ≠ 0 := by norm_num
  have h₁ : jumpTime z oneRate e 1 = ENNReal.ofReal (e 0) := by simp [jumpTime, hz₀, oneRate]
  have h₂ : jumpTime z oneRate e 2 = ⊤ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, jumpTime, Finset.sum_range_succ]
    simp [oneRate, hz₁, h01, ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr he₁)]
  have hex : ∃ n, ENNReal.ofReal t < jumpTime z oneRate e (n + 1) :=
    ⟨1, by simpa only [h₂] using ENNReal.ofReal_lt_top⟩
  have hlt : ENNReal.ofReal t < jumpTime z oneRate e (0 + 1) ↔ t < e 0 := by
    rw [zero_add, h₁, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
  rw [minimalPathValue, dite_eq_left hex]
  by_cases h : t < e 0
  · rw [ite_eq_left h, (Nat.find_eq_zero hex).mpr (hlt.mpr h), hz₀]
  · have hfind : Nat.find hex = 1 := by
      apply (Nat.find_eq_iff hex).mpr
      refine ⟨by simpa only [h₂] using ENNReal.ofReal_lt_top, ?_⟩
      intro n hn
      interval_cases n
      exact h ∘ hlt.mp
    rw [ite_eq_right h, hfind, hz₁]

example : minimalPathValue oneChain oneRate unitClock (1 / 2) = 0 ∧
    minimalPathValue oneChain oneRate unitClock (3 / 2) = 1 := by
  constructor
  · rw [onePath_explicit oneChain unitClock rfl rfl (by norm_num [unitClock]) _ (by norm_num)]
    norm_num [unitClock]
  · rw [onePath_explicit oneChain unitClock rfl rfl (by norm_num [unitClock]) _ (by norm_num)]
    norm_num [unitClock]

example : generator oneKernel oneRate tent 0 = 1 ∧ generator oneKernel oneRate tent 1 = 0 := by
  have hk (z : ℝ) : oneKernel (z : WithTop ℝ) = Measure.dirac ((1 : ℝ) : WithTop ℝ) := rfl
  have he : extend tent ((1 : ℝ) : WithTop ℝ) = 1 := by
    change tent 1 = 1
    norm_num [tent]
  change
    (oneRate ((0 : ℝ) : WithTop ℝ)).toReal *
      ((∫ y, extend tent y ∂oneKernel ((0 : ℝ) : WithTop ℝ)) - tent 0) = 1 ∧
    (oneRate ((1 : ℝ) : WithTop ℝ)).toReal *
      ((∫ y, extend tent y ∂oneKernel ((1 : ℝ) : WithTop ℝ)) - tent 1) = 0
  simp only [hk, integral_dirac, he]
  norm_num [oneRate, tent]

private noncomputable def halfTime : Icc (0 : ℝ) ((2 : ℝ≥0) : ℝ) :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private def oneTime : Icc (0 : ℝ) ((2 : ℝ≥0) : ℝ) := ⟨1, by norm_num, by norm_num⟩

open scoped Classical in
private noncomputable def oneStop (p : AbsorbedPath ((2 : ℝ≥0) : ℝ)) :=
  if p.1 halfTime = (1 : WithTop ℝ) then halfTime else oneTime

private theorem measurable_oneStop : Measurable oneStop := by
  classical
  exact measurable_const.ite ((measurable_pi_apply halfTime).comp measurable_subtype_coe
    (measurableSet_singleton _)) measurable_const

private theorem oneStop_isStoppingTime :
    IsStoppingTime (filtration ((2 : ℝ≥0) : ℝ))
      (fun p => (oneStop p : WithTop (Icc (0 : ℝ) ((2 : ℝ≥0) : ℝ)))) := by
  classical
  intro t
  have hhalf : halfTime ≤ oneTime := by
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  let S := Icc (0 : ℝ) ((2 : ℝ≥0) : ℝ)
  let D := AbsorbedPath ((2 : ℝ≥0) : ℝ)
  change MeasurableSet[filtration ((2 : ℝ≥0) : ℝ) t] {p : D | (oneStop p : WithTop S) ≤ ↑t}
  by_cases h₁ : oneTime ≤ t
  · have he : {p : D | (oneStop p : WithTop S) ≤ ↑t} = univ := by
      ext p
      by_cases hp : p.1 halfTime = (1 : WithTop ℝ)
      · simp only [mem_ofPred_eq, oneStop, ite_eq_left hp, WithTop.coe_le_coe, mem_univ, iff_true]
        exact hhalf.trans h₁
      · simp only [mem_ofPred_eq, oneStop, ite_eq_right hp, WithTop.coe_le_coe, mem_univ, iff_true]
        exact h₁
    rw [he]
    exact MeasurableSet.univ
  by_cases hh : halfTime ≤ t
  · have he : {p : D | (oneStop p : WithTop S) ≤ ↑t} = {p | p.1 halfTime = 1} := by
      ext p
      by_cases hp : p.1 halfTime = (1 : WithTop ℝ)
      · simp only [mem_ofPred_eq, oneStop, ite_eq_left hp, WithTop.coe_le_coe]
        exact iff_of_true hh hp
      · simp only [mem_ofPred_eq, oneStop, ite_eq_right hp, WithTop.coe_le_coe]
        exact iff_of_false h₁ hp
    rw [he]
    have hm : Measurable[filtration ((2 : ℝ≥0) : ℝ) t] (fun p : D => p.1 halfTime) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le halfTime (le_iSup_of_le hh le_rfl))
    exact hm (measurableSet_singleton _)
  · have he : {p : D | (oneStop p : WithTop S) ≤ ↑t} = ∅ := by
      ext p
      by_cases hp : p.1 halfTime = (1 : WithTop ℝ)
      · simp only [mem_ofPred_eq, oneStop, ite_eq_left hp, WithTop.coe_le_coe, mem_empty_iff_false,
          iff_false]
        exact hh
      · simp only [mem_ofPred_eq, oneStop, ite_eq_right hp, WithTop.coe_le_coe, mem_empty_iff_false,
          iff_false]
        exact h₁
    rw [he]
    exact @MeasurableSet.empty D (filtration ((2 : ℝ≥0) : ℝ) t)

private theorem oneJump_expectation
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((2 : ℝ≥0) : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂sourceLaw oneKernel inferInstance 0,
      ∀ t, (F w).1 t = minimalPathValue w.1 oneRate w.2 t.1) :
    (∫ p, extend tent (p.1 oneTime) ∂pathLaw oneKernel inferInstance 0 F) =
      1 - Real.exp (-1) := by
  classical
  let Q := sourceLaw oneKernel inferInstance 0
  let _ := isProbabilityMeasure_unitExponentialLaw
  let _ := isProbabilityMeasure_canonicalChainLaw oneKernel inferInstance 0
  change (∫ p, extend tent (p.1 oneTime) ∂Q.map F) = _
  have hm : Measurable (fun p : AbsorbedPath ((2 : ℝ≥0) : ℝ) => extend tent (p.1 oneTime)) := by
    apply Measurable.comp _ ((measurable_pi_apply oneTime).comp measurable_subtype_coe)
    apply WithTop.measurable_of_measurable_comp_coe
    change Measurable tent
    unfold tent
    fun_prop
  rw [integral_map hF.aemeasurable hm.aestronglyMeasurable]
  let eval (w : (ℕ → WithTop ℝ) × (ℕ → ℝ)) := w.2 0
  let hEval : Measurable eval := (measurable_pi_apply 0).comp measurable_snd
  let a := (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ))
  have ha : Measurable a := measurable_const.indicator measurableSet_Iic
  calc
    _ = ∫ w, a (eval w) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hFeval, (Measure.quasiMeasurePreserving_fst
        (ν := unitExponentialLaw)).ae ae_oneChain,
        (Measure.quasiMeasurePreserving_snd
          (μ := canonicalChainLaw oneKernel inferInstance 0)).ae (ae_unitClock_pos 1)]
        with w h hz he
      rw [h oneTime, onePath_explicit _ _ (hz 0) (hz 1) he _ oneTime.2.1]
      change extend tent (if (1 : ℝ) < eval w then 0 else 1) = a (eval w)
      by_cases hlt : 1 < eval w
      · have heval : eval w ∉ Iic (1 : ℝ) := not_le.mpr hlt
        rw [ite_eq_left hlt, show a (eval w) = 0 from indicator_of_notMem heval _]
        change tent 0 = 0
        norm_num [tent]
      · have heval : eval w ∈ Iic (1 : ℝ) := le_of_not_gt hlt
        rw [ite_eq_right hlt, show a (eval w) = 1 from indicator_of_mem heval _]
        change tent 1 = 1
        norm_num [tent]
    _ = ∫ r, a r ∂expMeasure 1 := by
      rw [← integral_map hEval.aemeasurable ha.aestronglyMeasurable]
      congr 1
      change Q.map ((fun e : ℕ → ℝ => e 0) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_pi_apply 0) measurable_snd]
      change (((canonicalChainLaw oneKernel inferInstance 0).prod unitExponentialLaw).map
        Prod.snd).map (fun e => e 0) = expMeasure 1
      rw [Measure.map_snd_prod, measure_univ, one_smul, unitClock_marginal]
    _ = _ := by
      let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
      rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
        ← cdf_eq_real, cdf_expMeasure_eq one_pos]
      norm_num

example :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((2 : ℝ≥0) : ℝ),
      Measurable F ∧
      let μ := pathLaw oneKernel inferInstance 0 F
      (∫ p, extend tent (p.1 oneTime) ∂μ) = 1 - Real.exp (-1) ∧
      Integrable (fun w : ℝ × AbsorbedPath ((2 : ℝ≥0) : ℝ) =>
        generator oneKernel oneRate tent (w.2.1 (timeClamp 2 w.1)))
        ((volume.restrict (Icc 0 oneTime.1)).prod μ) ∧
      Martingale (compensated oneKernel oneRate tent) (filtration ((2 : ℝ≥0) : ℝ)) μ ∧
      ((∫ p, extend tent (p.1 oneTime) ∂μ) - tent 0 =
        ∫ r in Icc 0 oneTime.1, ∫ p, generator oneKernel oneRate tent (p.1 (timeClamp 2 r)) ∂μ) ∧
      ((∫ p, extend tent (p.1 (oneStop p)) ∂μ) - tent 0 =
        ∫ p, (∫ r in Icc 0 (oneStop p).1,
          generator oneKernel oneRate tent (p.1 (timeClamp 2 r))) ∂μ) := by
  obtain ⟨F, hF, he⟩ := exists_regularized_jumpHold oneKernel oneRate oneRate_measurable
    oneKernel_finite oneRate_bounded 0 2
  exact ⟨F, hF, oneJump_expectation F hF he,
    integrable_generator _ _ oneRate_measurable oneKernel_finite oneRate_bounded
      0 2 F hF he tent tent_test oneTime,
    martingale_compensated _ _ oneRate_measurable oneKernel_finite oneRate_bounded
      0 2 F hF he tent tent_test,
    integral_generator _ _ oneRate_measurable oneKernel_finite oneRate_bounded
      0 2 F hF he tent tent_test oneTime,
    integral_generator_stoppingTime _ _ oneRate_measurable oneKernel_finite oneRate_bounded
      0 2 F hF he tent tent_test oneStop measurable_oneStop oneStop_isStoppingTime⟩

/-- At zero horizon the selected path starts at zero almost surely and its time integral
vanishes. -/
example :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((0 : ℝ≥0) : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw oneKernel inferInstance 0, (F w).1 (zeroTime 0) = 0) ∧
      (∫ r in Icc (0 : ℝ) 0, ∫ p, generator oneKernel oneRate tent (p.1 (timeClamp 0 r))
        ∂pathLaw oneKernel inferInstance 0 F) = 0 := by
  obtain ⟨F, hF, he⟩ := exists_regularized_jumpHold oneKernel oneRate oneRate_measurable
    oneKernel_finite oneRate_bounded 0 0
  refine ⟨F, hF, ?_, ?_⟩
  · let _ := isProbabilityMeasure_canonicalChainLaw oneKernel inferInstance 0
    let _ := isProbabilityMeasure_unitExponentialLaw
    filter_upwards [he, (Measure.quasiMeasurePreserving_fst
      (ν := unitExponentialLaw)).ae ae_oneChain, (Measure.quasiMeasurePreserving_snd
        (μ := canonicalChainLaw oneKernel inferInstance 0)).ae (ae_unitClock_pos 0)] with w hw hz hp
    rw [hw (zeroTime 0)]
    have hz₀ : w.1 0 = (0 : WithTop ℝ) := by simpa [oneChain] using hz 0
    have hfirst : ENNReal.ofReal (zeroTime 0).1 < jumpTime w.1 oneRate w.2 (0 + 1) := by
      simp only [zeroTime, ENNReal.ofReal_zero, jumpTime, zero_add, Finset.sum_range_one, hz₀]
      exact ENNReal.div_pos (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp [oneRate])
    rw [minimalPathValue, dite_eq_left ⟨0, hfirst⟩, (Nat.find_eq_zero _).mpr hfirst, hz₀]
  · simp [Icc_self]

private noncomputable def advanceKernel : Kernel (WithTop ℝ) (WithTop ℝ) :=
  cemeteryKernel (fun x => x + 1) (measurable_id.add measurable_const)

local instance : IsMarkovKernel advanceKernel := by unfold advanceKernel; infer_instance

private noncomputable def growthRate (z : WithTop ℝ) : ℝ≥0∞ :=
  z.recTopCoe 0 fun x => ENNReal.ofReal ((1 + max x 0) ^ 2)

private theorem growthRate_measurable : Measurable growthRate :=
  WithTop.measurable_of_measurable_comp_coe
    (((measurable_const.add (measurable_id.max measurable_const)).pow_const 2).ennreal_ofReal)

private theorem growthRate_bounded (b : ℝ) :
    ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → growthRate z ≤ C := by
  refine ⟨Real.toNNReal ((1 + max b 0) ^ 2), fun z hz => ?_⟩
  change ENNReal.ofReal ((1 + max z 0) ^ 2) ≤ ENNReal.ofReal ((1 + max b 0) ^ 2)
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (max_le_max_right 0 hz) 1) 2)

private theorem expClock_mean : (∫⁻ e, ENNReal.ofReal e ∂expMeasure 1) = 1 := by
  have hI : (∫ e in Ioi (0 : ℝ), e * Real.exp (-e)) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1)
      (by norm_num) (by norm_num)
    norm_num [show (2 : ℝ) - 1 = 1 by norm_num] at h
    exact h
  have hInt : IntegrableOn (fun e : ℝ => e * Real.exp (-e)) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at hI
    norm_num at hI
  change (∫⁻ e, ENNReal.ofReal e ∂volume.withDensity (exponentialPDF 1)) = 1
  have hm : Measurable (fun e : ℝ => ENNReal.ofReal e) := measurable_id.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume (measurable_exponentialPDF 1) hm]
  calc
    _ = ∫⁻ e in Ioi (0 : ℝ), ENNReal.ofReal (e * Real.exp (-e)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro e
      by_cases h : 0 < e
      · rw [indicator_of_mem (show e ∈ Ioi (0 : ℝ) from h)]
        simp only [Pi.mul_apply]
        rw [exponentialPDF_of_nonneg h.le, ENNReal.ofReal_mul h.le]
        simp [mul_comm]
      · simp [indicator_of_notMem (show e ∉ Ioi (0 : ℝ) from h),
          ENNReal.ofReal_of_nonpos (le_of_not_gt h)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt, hI, ENNReal.ofReal_one]
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with e he
      exact mul_nonneg (mem_Ioi.mp he).le (Real.exp_pos _).le

private theorem inverseSquare_partial_bound (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (1 + (n : ℝ)) ^ 2) ≤ (7 / 4 : ℝ) := by
  suffices h : ∀ M : ℕ, (∑ n ∈ Finset.range (M + 2), 1 / (1 + (n : ℝ)) ^ 2) ≤
      7 / 4 - 1 / ((M : ℝ) + 2) by
    rcases N with _ | _ | N
    · norm_num
    · norm_num
    · exact (h N).trans (sub_le_self _ (by positivity))
  intro M
  induction M with
  | zero => norm_num [Finset.sum_range_succ]
  | succ N ih =>
    rw [show N.succ + 2 = (N + 2) + 1 by omega, Finset.sum_range_succ]
    push_cast
    refine (add_le_add ih le_rfl).trans ?_
    have he : 1 + ((N : ℝ) + 2) = (N : ℝ) + 1 + 2 := by ring
    rw [he]
    have h₀ : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h₁ : (0 : ℝ) < (N : ℝ) + 1 + 2 := by positivity
    have h : 1 / ((N : ℝ) + 1 + 2) ^ 2 ≤
        1 / ((N : ℝ) + 2) - 1 / ((N : ℝ) + 1 + 2) := by
      field_simp [h₀.ne', h₁.ne']
      nlinarith
    linarith

private noncomputable def accumulation (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (e n) / ENNReal.ofReal ((1 + (n : ℝ)) ^ 2)

private theorem accumulation_measurable : Measurable accumulation :=
  Measurable.tsum fun n => (measurable_pi_apply n).ennreal_ofReal.div_const _

private theorem accumulation_mean_bound :
    (∫⁻ e, accumulation e ∂unitExponentialLaw) ≤ ENNReal.ofReal (7 / 4) := by
  change (∫⁻ e, ∑' n : ℕ, ENNReal.ofReal (e n) / ENNReal.ofReal ((1 + (n : ℝ)) ^ 2)
    ∂unitExponentialLaw) ≤ _
  have hm (n : ℕ) : Measurable (fun e : ℕ → ℝ =>
      ENNReal.ofReal (e n) / ENNReal.ofReal ((1 + (n : ℝ)) ^ 2)) :=
    (measurable_pi_apply n).ennreal_ofReal.div_const _
  rw [lintegral_tsum fun n => (hm n).aemeasurable]
  have h (n : ℕ) : (∫⁻ e : ℕ → ℝ,
      ENNReal.ofReal (e n) / ENNReal.ofReal ((1 + (n : ℝ)) ^ 2) ∂unitExponentialLaw) =
      ENNReal.ofReal (1 / (1 + (n : ℝ)) ^ 2) := by
    let d := (1 + (n : ℝ)) ^ 2
    let g (e : ℝ) := ENNReal.ofReal e / ENNReal.ofReal d
    have hg : Measurable g := measurable_id.ennreal_ofReal.div_const _
    change (∫⁻ e : ℕ → ℝ, g (e n) ∂unitExponentialLaw) = ENNReal.ofReal (1 / d)
    rw [← lintegral_map hg (measurable_pi_apply n), unitClock_marginal]
    change (∫⁻ e : ℝ, ENNReal.ofReal e * (ENNReal.ofReal d)⁻¹ ∂expMeasure 1) = _
    have hm' : Measurable (fun e : ℝ => ENNReal.ofReal e) := measurable_id.ennreal_ofReal
    rw [lintegral_mul_const _ hm', expClock_mean, one_mul,
      ENNReal.ofReal_div_of_pos (show 0 < d by positivity), ENNReal.ofReal_one, one_div]

  simp_rw [h]
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity)]
  exact ENNReal.ofReal_le_ofReal (inverseSquare_partial_bound N)

private def fourTime : Icc (0 : ℝ) ((5 : ℝ≥0) : ℝ) := ⟨4, by norm_num, by norm_num⟩

private theorem growthRate_positive_cemetery
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((5 : ℝ≥0) : ℝ))
    (hF : Measurable F)
    (he : ∀ᵐ w ∂sourceLaw advanceKernel inferInstance 0,
      ∀ t, (F w).1 t = minimalPathValue w.1 growthRate w.2 t.1) :
    0 < pathLaw advanceKernel inferInstance 0 F {p | p.1 fourTime = ⊤} := by
  let Q := sourceLaw advanceKernel inferInstance 0
  let _ := isProbabilityMeasure_canonicalChainLaw advanceKernel inferInstance 0
  let _ := isProbabilityMeasure_unitExponentialLaw
  let E := {p : AbsorbedPath ((5 : ℝ≥0) : ℝ) | p.1 fourTime = ⊤}
  have hE : MeasurableSet E :=
    ((measurable_pi_apply fourTime).comp measurable_subtype_coe) (measurableSet_singleton _)
  have hchain : ∀ᵐ z ∂canonicalChainLaw advanceKernel inferInstance 0,
      ∀ n : ℕ, z n = ((n : ℝ) : WithTop ℝ) := by
    apply ae_deterministicChain (0 : WithTop ℝ) (measurable_cemeteryMap (g := fun x => x + 1)
      (measurable_id.add measurable_const)) (fun n : ℕ => ((n : ℝ) : WithTop ℝ)) (by norm_num)
    intro n
    change (((n : ℝ) + 1 : ℝ) : WithTop ℝ) = (((n + 1 : ℕ) : ℝ) : WithTop ℝ)
    rw [Nat.cast_succ]
  by_contra! h
  have hzero : Q (F ⁻¹' E) = 0 := by
    have h' : Q.map F E = 0 := le_antisymm h zero_le
    rw [Measure.map_apply hF hE] at h'
    exact h'
  have hnot : ∀ᵐ w ∂Q, (F w).1 fourTime ≠ ⊤ :=
    show (F ⁻¹' E)ᶜ ∈ ae Q from mem_ae_iff.mpr (by simpa only [compl_compl] using hzero)
  have hlarge : ∀ᵐ w ∂Q, ENNReal.ofReal 4 ≤ accumulation w.2 := by
    filter_upwards [he, hnot, (Measure.quasiMeasurePreserving_fst
      (ν := unitExponentialLaw)).ae hchain] with w hw hn hz
    by_contra! ha
    have hj (k : ℕ) : jumpTime w.1 growthRate w.2 (k + 1) ≤ accumulation w.2 := by
      unfold jumpTime
      simp_rw [hz]
      change (∑ i ∈ Finset.range (k + 1),
        ENNReal.ofReal (w.2 i) / ENNReal.ofReal ((1 + max (i : ℝ) 0) ^ 2)) ≤ _
      simp_rw [max_eq_left (Nat.cast_nonneg (α := ℝ) _)]
      exact ENNReal.sum_le_tsum _
    have hnone : ¬ ∃ k, ENNReal.ofReal fourTime.1 < jumpTime w.1 growthRate w.2 (k + 1) :=
      fun ⟨k, hk⟩ => (hk.trans_le (hj k)).not_ge ha.le
    exact hn (by rw [hw, minimalPathValue, dite_eq_right hnone])
  have hmean : (∫⁻ w, accumulation w.2 ∂Q) ≤ ENNReal.ofReal (7 / 4) := by
    rw [← lintegral_map accumulation_measurable measurable_snd]
    change (∫⁻ e, accumulation e ∂(canonicalChainLaw advanceKernel inferInstance 0
      |>.prod unitExponentialLaw).map Prod.snd) ≤ _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact accumulation_mean_bound
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_sourceLaw advanceKernel inferInstance 0
  have hh := (lintegral_mono_ae hlarge).trans hmean
  rw [lintegral_const, measure_univ, mul_one] at hh
  exact (by norm_num : ¬ (4 : ℝ) ≤ 7 / 4)
    ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hh)

example :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((5 : ℝ≥0) : ℝ),
      Measurable F ∧
      let μ := pathLaw advanceKernel inferInstance 0 F
      0 < μ {p | p.1 fourTime = ⊤} ∧
      ∀ t : Icc (0 : ℝ) ((5 : ℝ≥0) : ℝ), fourTime ≤ t →
        (∀ p : AbsorbedPath ((5 : ℝ≥0) : ℝ), p.1 fourTime = ⊤ → p.1 t = ⊤) ∧
        (∫ p in {p | p.1 fourTime = ⊤}, extend tent (p.1 t) ∂μ) = 0 := by
  obtain ⟨F, hF, he⟩ := exists_regularized_jumpHold advanceKernel growthRate growthRate_measurable
    (cemeteryKernel_finite _ _) growthRate_bounded 0 5
  refine ⟨F, hF, growthRate_positive_cemetery F hF he, fun t ht => ⟨?_, ?_⟩⟩
  · exact fun p hp => p.2.2 fourTime t hp ht
  · calc
      _ = ∫ _ : AbsorbedPath ((5 : ℝ≥0) : ℝ) in {p | p.1 fourTime = ⊤}, (0 : ℝ)
          ∂pathLaw advanceKernel inferInstance 0 F := by
        apply setIntegral_congr_fun
          (((measurable_pi_apply fourTime).comp measurable_subtype_coe) (measurableSet_singleton _))
        intro p hp
        change extend tent (p.1 t) = 0
        rw [p.2.2 fourTime t hp ht]
        rfl
      _ = _ := integral_zero _ _

private noncomputable def alternatingTime (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

private theorem alternatingTime_strictMono : StrictMono alternatingTime := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h : 0 < (1 / 2 : ℝ) ^ n := by positivity
  dsimp only [alternatingTime]
  rw [pow_succ]
  linarith

private theorem alternatingTime_nonneg (n : ℕ) : 0 ≤ alternatingTime n := by
  have h := alternatingTime_strictMono.monotone (Nat.zero_le n)
  simpa [alternatingTime] using h

private theorem alternatingTime_lt_one (n : ℕ) : alternatingTime n < 1 := by
  unfold alternatingTime
  exact sub_lt_self 1 (by positivity)

private theorem alternatingTime_tendsto : Tendsto alternatingTime atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ n) atTop (𝓝 1)
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop) (α := ℕ)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))

private noncomputable def alternatingClock (n : ℕ) : ℝ :=
  alternatingTime (n + 1) - alternatingTime n

private def alternatingChain (n : ℕ) : WithTop ℝ := if n % 2 = 0 then 0 else 1

private theorem alternatingClock_partial (n : ℕ) :
    (∑ i ∈ Finset.range n, alternatingClock i) = alternatingTime n := by
  calc
    _ = alternatingTime n - alternatingTime 0 := Finset.sum_range_sub alternatingTime n
    _ = _ := by rw [show alternatingTime 0 = 0 by norm_num [alternatingTime], sub_zero]

private theorem alternating_jumpTime (n : ℕ) :
    jumpTime alternatingChain unitRate alternatingClock n = ENNReal.ofReal (alternatingTime n) := by
  unfold jumpTime
  simp only [unitRate, div_one]
  have h (i : ℕ) : 0 ≤ alternatingClock i :=
    sub_nonneg.mpr (alternatingTime_strictMono.monotone (Nat.le_succ i))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => h i), alternatingClock_partial]

private theorem alternating_value (n : ℕ) :
    minimalPathValue alternatingChain unitRate alternatingClock (alternatingTime n) =
      alternatingChain n := by
  have he : ∃ k, ENNReal.ofReal (alternatingTime n) <
      jumpTime alternatingChain unitRate alternatingClock (k + 1) := by
    refine ⟨n, ?_⟩
    rw [alternating_jumpTime, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (alternatingTime_nonneg n)]
    exact alternatingTime_strictMono (Nat.lt_succ_self n)
  have hfind : Nat.find he = n := by
    apply (Nat.find_eq_iff he).mpr
    simp only [alternating_jumpTime, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (alternatingTime_nonneg n)]
    exact ⟨alternatingTime_strictMono (Nat.lt_succ_self n),
      fun k hk => not_lt_of_ge (alternatingTime_strictMono.monotone (Nat.succ_le_of_lt hk))⟩
  rw [minimalPathValue, dite_eq_left he, hfind]

example : (∀ n, 0 < alternatingClock n) ∧
    HasSum alternatingClock 1 ∧
    minimalPathValue alternatingChain unitRate alternatingClock 1 = ⊤ ∧
    ¬ ∃ a : WithTop ℝ,
      Tendsto (minimalPathValue alternatingChain unitRate alternatingClock) (𝓝[<] (1 : ℝ))
        (𝓝 a) := by
  classical
  have hpos (n : ℕ) : 0 < alternatingClock n :=
    sub_pos.mpr (alternatingTime_strictMono (Nat.lt_succ_self n))
  refine ⟨hpos, ?_, ?_, ?_⟩
  · apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => (hpos n).le) 1).mpr
    simpa only [alternatingClock_partial] using alternatingTime_tendsto
  · rw [minimalPathValue, dite_eq_right]
    push Not
    intro n
    rw [alternating_jumpTime]
    exact ENNReal.ofReal_le_ofReal (alternatingTime_lt_one _).le
  · rintro ⟨a, ha⟩
    have hwithin : Tendsto alternatingTime atTop (𝓝[<] (1 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨alternatingTime_tendsto, Filter.Eventually.of_forall alternatingTime_lt_one⟩
    have hlim : Tendsto alternatingChain atTop (𝓝 a) :=
      (ha.comp hwithin).congr alternating_value
    have heven : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have hodd : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
    have he : a = (0 : WithTop ℝ) := tendsto_nhds_unique
      ((hlim.comp heven).congr fun n => by
        change alternatingChain (2 * n) = 0
        simp [alternatingChain])
      tendsto_const_nhds
    have ho : a = (1 : WithTop ℝ) := tendsto_nhds_unique
      ((hlim.comp hodd).congr fun n => by
        change alternatingChain (2 * n + 1) = 1
        have hn : (2 * n + 1) % 2 = 1 := by omega
        simp [alternatingChain, hn])
      tendsto_const_nhds
    exact (by norm_num : (0 : WithTop ℝ) ≠ 1) (he.symm.trans ho)

private noncomputable def alternatingKernel : Kernel (WithTop ℝ) (WithTop ℝ) :=
  cemeteryKernel (fun x => 1 - x) (measurable_const.sub measurable_id)

local instance : IsMarkovKernel alternatingKernel := by unfold alternatingKernel; infer_instance

example :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath ((2 : ℝ≥0) : ℝ),
      Measurable F ∧
      (∀ᵐ w ∂sourceLaw alternatingKernel inferInstance 0, ∀ t,
        (F w).1 t = minimalPathValue w.1 unitRate w.2 t.1) ∧
      ∀ w, IsCadlag (F w).1 ∧ ∀ s t, (F w).1 s = ⊤ → s ≤ t → (F w).1 t = ⊤ := by
  obtain ⟨F, hF, he⟩ := exists_regularized_jumpHold alternatingKernel unitRate measurable_const
    (cemeteryKernel_finite _ _) (fun _ => ⟨1, by simp [unitRate]⟩) 0 2
  exact ⟨F, hF, he, fun w => (F w).2⟩

example (T : ℝ≥0) :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧ ∀ᵐ w ∂sourceLaw oneKernel inferInstance 0, ∀ t, (F w).1 t = 0 := by
  obtain ⟨F, hF, he⟩ := exists_regularized_jumpHold oneKernel (fun _ => 0) measurable_const
    oneKernel_finite (fun _ => ⟨0, by simp⟩) 0 T
  refine ⟨F, hF, ?_⟩
  let _ := isProbabilityMeasure_canonicalChainLaw oneKernel inferInstance 0
  let _ := isProbabilityMeasure_unitExponentialLaw
  filter_upwards [he, (Measure.quasiMeasurePreserving_fst (ν := unitExponentialLaw)).ae ae_oneChain,
    (Measure.quasiMeasurePreserving_snd
      (μ := canonicalChainLaw oneKernel inferInstance 0)).ae (ae_unitClock_pos 0)] with w hw hz hp t
  rw [hw]
  have hfirst : ENNReal.ofReal t.1 < jumpTime w.1 (fun _ => 0) w.2 (0 + 1) := by
    simpa only [jumpTime, zero_add, Finset.sum_range_one,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hp)] using ENNReal.ofReal_lt_top
  rw [minimalPathValue, dite_eq_left ⟨0, hfirst⟩, (Nat.find_eq_zero _).mpr hfirst, hz 0]
  rfl

open BGW.Probability.TimeChange in
private noncomputable def logJumpTestGenerator
    (data : LogJumpGeneratorData) (n : ℕ) (f : ℝ → ℝ) (z : WithTop ℝ) : ℝ :=
  z.recTopCoe 0 (interpGenerator data n f)

open BGW.Probability.TimeChange in
/-- The [BertoinKortchemski2016] process record uses the same regularization for its paths and all
its law fields. -/
example (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ)
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [hκ : IsMarkovKernel κ]
    (hnormalized : ∀ z, κ z = if cemeteryRate data n z = 0 then Measure.dirac z
      else (cemeteryRate data n z)⁻¹ • cemeteryJumpMeasure data n z)
    (hq : Measurable (cemeteryRate data n))
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → cemeteryRate data n z ≤ C)
    (hgen : ∀ f ∈ smoothCompactSupportTestSet, generator κ (cemeteryRate data n) f = logJumpTestGenerator data n f) :
    ∃ P : MinimalCemeteryProcess data n x, ∀ T,
      (P.law T : Measure _) = pathLaw κ hκ x (P.path T) ∧
      ∀ f ∈ smoothCompactSupportTestSet,
        let μ : Measure (CemeteryPath (T : ℝ)) := P.law T
        let H (r : ℝ) (p : CemeteryPath (T : ℝ)) :=
          logJumpTestGenerator data n f (p.1 (timeClamp T r))
        Martingale (compensated κ (cemeteryRate data n) f)
          (cemeteryFiltration (T : ℝ)) μ ∧
        (∀ t : Icc (0 : ℝ) (T : ℝ),
          Integrable (fun w : ℝ × CemeteryPath (T : ℝ) => H w.1 w.2)
            ((volume.restrict (Icc 0 t.1)).prod μ) ∧
          (∫ p, extend f (p.1 t) ∂μ) - f x = ∫ r in Icc 0 t.1, ∫ p, H r p ∂μ) ∧
        (∀ τ : CemeteryPath (T : ℝ) → Icc (0 : ℝ) (T : ℝ), Measurable τ →
          IsStoppingTime (cemeteryFiltration (T : ℝ))
            (fun p => (τ p : WithTop (Icc (0 : ℝ) (T : ℝ)))) →
          Integrable (fun p => extend f (p.1 (τ p))) μ →
          Integrable (fun p => ∫ r in Icc 0 (τ p).1, H r p) μ →
          (∫ p, extend f (p.1 (τ p)) ∂μ) - f x =
            ∫ p, (∫ r in Icc 0 (τ p).1, H r p) ∂μ) := by
  classical
  choose F hF he using fun T => exists_regularized_jumpHold κ (cemeteryRate data n) hq
    hfinite hbounded x T
  let law (T : ℝ≥0) : ProbabilityMeasure (CemeteryPath (T : ℝ)) := by
    letI := isProbabilityMeasure_pathLaw κ hκ x (F T)
    exact ⟨pathLaw κ hκ x (F T), inferInstance⟩
  let P : MinimalCemeteryProcess data n x := {
    jumpKernel := κ
    jumpKernel_markov := hκ
    jumpKernel_apply := hnormalized
    path := F
    measurable_path := hF
    path_eval := he
    law := law
    law_eq := fun _ => rfl }
  refine ⟨P, fun T => ⟨rfl, ?_⟩⟩
  intro f hf
  have htest := IsCompensatedTest.of_continuous hf.1.continuous hf.2
  refine ⟨martingale_compensated κ _ hq hfinite hbounded x T (F T) (hF T) (he T) f htest, ?_, ?_⟩
  · intro t
    dsimp only
    rw [← hgen f hf]
    exact ⟨integrable_generator κ _ hq hfinite hbounded x T (F T) (hF T) (he T) f htest t,
      integral_generator κ _ hq hfinite hbounded x T (F T) (hF T) (he T) f htest t⟩
  · intro τ hτ hstop _ _
    dsimp only
    rw [← hgen f hf]
    exact integral_generator_stoppingTime κ _ hq hfinite hbounded x T (F T) (hF T) (he T)
      f htest τ hτ hstop

end BGW.Probability.JumpHold
