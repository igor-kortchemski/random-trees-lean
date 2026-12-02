/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.CompactCadlagLawAuxTightness
import BGW.Probability.WeakConvergence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BGW.Skorokhod.Restrict
import BGW.Skorokhod.MeasurableJumps
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak limits of compact càdlàg approximations

Continuity-time approximation identifies the finite-dimensional increment laws of every
subsequential limit, including all terminal coordinates.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Levy.CompactCadlagLaw

open BGW.Probability.RealWalk BGW.Skorokhod BGW.StableTrees

private theorem ae_continuous_eval_of_no_jump {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T)
    (ht : (P : Measure (D T ℝ)) {f | Function.leftLim f t ≠ f t} = 0) :
    ∀ᵐ f ∂(P : Measure (D T ℝ)), ContinuousAt (fun g : D T ℝ => g t) f := by
  have hj : ∀ᵐ f : D T ℝ ∂(P : Measure (D T ℝ)), Function.leftLim f t = f t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with f hf
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa [hf] using (isCadlag f).tendsto_nhdsLT_leftLim t
  · exact (isCadlag f).isRightContinuous t

private theorem ae_continuous_eval_top {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (hT : 0 ≤ T) :
    ∀ᵐ f ∂(P : Measure (D T ℝ)),
      ContinuousAt (fun g : D T ℝ => g ⟨T, hT, le_rfl⟩) f := by
  have hLip : LipschitzWith 1 (fun g : D T ℝ => g ⟨T, hT, le_rfl⟩) :=
    LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le hT f g
  exact Eventually.of_forall fun _ => hLip.continuous.continuousAt

private theorem exists_good_right {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T) (ht : (t : ℝ) < T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set.Icc (0 : ℝ) T, t < s ∧ (s : ℝ) < (t : ℝ) + ε ∧
      (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} = 0 := by
  let J := {s : Set.Icc (0 : ℝ) T |
    (P : Measure (D T ℝ)) {f | Function.leftLim f s ≠ f s} ≠ 0}
  have hJ : (Subtype.val '' J : Set ℝ).Countable :=
    (countable_setOf_measure_jump_ne_zero P).image Subtype.val
  have hd := hJ.dense_compl ℝ
  obtain ⟨s, hsJ, hs⟩ := hd.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (lt_min ht (by linarith : (t : ℝ) < (t : ℝ) + ε)))
  let u : Set.Icc (0 : ℝ) T := ⟨s, t.property.1.trans hs.1.le,
    (hs.2.trans_le (min_le_left _ _)).le⟩
  refine ⟨u, hs.1, hs.2.trans_le (min_le_right _ _), ?_⟩
  by_contra hu
  exact hsJ ⟨u, hu, rfl⟩

private theorem exists_good_approximation {T : ℝ} (P : ProbabilityMeasure (D T ℝ))
    (t : Set.Icc (0 : ℝ) T) :
    ∃ s : ℕ → Set.Icc (0 : ℝ) T,
      (∀ n, t ≤ s n) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ n, ∀ᵐ f ∂(P : Measure (D T ℝ)),
        ContinuousAt (fun g : D T ℝ => g (s n)) f := by
  by_cases ht : (t : ℝ) = T
  · refine ⟨fun _ => t, fun _ => le_rfl, tendsto_const_nhds, fun _ => ?_⟩
    have heq : t = ⟨T, t.property.1.trans t.property.2, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    exact ae_continuous_eval_top P (t.property.1.trans t.property.2)
  · have htT : (t : ℝ) < T := lt_of_le_of_ne t.property.2 ht
    have hex (n : ℕ) := exists_good_right P t htT
      (show 0 < 1 / (n + 1 : ℝ) by positivity)
    choose s hts hclose hj using hex
    refine ⟨s, fun n => (hts n).le, ?_, fun n =>
      ae_continuous_eval_of_no_jump P (s n) (hj n)⟩
    apply tendsto_subtype_rng.mpr
    have hr : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hr)
      (fun n => (hts n).le) (fun n => (hclose n).le)

private theorem tendsto_eval_of_right {T : ℝ} (f : D T ℝ)
    {s : ℕ → Set.Icc (0 : ℝ) T} {t : Set.Icc (0 : ℝ) T}
    (hs : ∀ n, t ≤ s n) (hlim : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => f (s n)) atTop (𝓝 (f t)) := by
  exact (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous t)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hs⟩)


/-- Tightness gives a weakly convergent subsequence of the step-path approximation. -/
theorem exists_limit_stepPathLaw {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∃ (P : ProbabilityMeasure (D (T : ℝ) ℝ)) (r : ℕ → ℕ), StrictMono r ∧
      Tendsto (fun j => stepPathLaw (ν (1 / (r j : ℝ≥0)))
        (T : ℝ) (fun _ => 1) (r j)) atTop (𝓝 P) := by
  let Q : ℕ → ProbabilityMeasure (D (T : ℝ) ℝ) := fun m =>
    stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure (D (T : ℝ) ℝ)) :
      Measure (D (T : ℝ) ℝ)) | μ ∈ Set.range Q} := by
    convert isTightMeasureSet_stepPathLaw hzero hadd hcont T hT using 1
    ext μ
    simp [Q]
  obtain ⟨P, _, r, hr, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨P, r, hr, hlim⟩

/-- Every weak limit of the step-path laws has the desired monotone increment-vector laws. -/
theorem map_increments_of_tendsto {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) {T : ℝ≥0} {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {P : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (hP : Tendsto (fun j => stepPathLaw (ν (1 / (q j : ℝ≥0)))
      (T : ℝ) (fun _ => 1) (q j)) atTop (𝓝 P))
    {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    P.map (incrementsMap t) = ProbabilityMeasure.pi (fun i : Fin k =>
      ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)) := by
  choose s hs hlim hcontP using fun u : Set.Icc (0 : ℝ) (T : ℝ) =>
    exists_good_approximation P u
  let v : ℕ → Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ) := fun n i => s (t i) n
  have hv : ∀ᶠ n in atTop, Monotone (v n) := by
    have hpair : ∀ i j, ∀ᶠ n in atTop, i ≤ j → v n i ≤ v n j := by
      intro i j
      by_cases hij : t i = t j
      · exact Eventually.of_forall fun n _ => le_of_eq (congrArg (fun u => s u n) hij)
      · by_cases hij' : i ≤ j
        · have hlt : t i < t j := lt_of_le_of_ne (ht hij') hij
          exact ((hlim (t i)).eventually_lt (hlim (t j)) hlt).mono fun _ hn _ => hn.le
        · exact Eventually.of_forall fun _ hh => (hij' hh).elim
    have hh := Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i)
    exact hh.mono fun _ hn i j hij => hn i j hij
  have heq : ∀ᶠ n in atTop, P.map (incrementsMap (v n)) =
      ProbabilityMeasure.pi (fun i : Fin k =>
        ν (⟨v n i.succ, (v n i.succ).2.1⟩ - ⟨v n i.castSucc, (v n i.castSucc).2.1⟩)) := by
    filter_upwards [hv] with n hn
    have hc : ∀ᵐ f ∂(P : Measure (D (T : ℝ) ℝ)),
        ContinuousAt (incrementsMap (v n)) f := by
      have hh := ae_all_iff.mpr fun i => hcontP (t i) n
      filter_upwards [hh] with f hf
      exact continuousAt_pi.mpr fun i => (hf i.succ).sub (hf i.castSucc)
    have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => (measurable_incrementsMap (v n)).aemeasurable) hc
    exact tendsto_nhds_unique hm ((tendsto_stepPathLaw_increments hzero hadd hcont T
      (v n) hn).comp hq)
  have hleft : Tendsto (fun n => P.map (incrementsMap (v n))) atTop
      (𝓝 (P.map (incrementsMap t))) := by
    apply BGW.StableTrees.tendsto_probabilityMeasure_map_of_ae_tendsto P
      (fun _ => measurable_incrementsMap _) (measurable_incrementsMap _)
    exact Eventually.of_forall fun f => tendsto_pi_nhds.mpr fun i =>
      (tendsto_eval_of_right f (hs (t i.succ)) (hlim (t i.succ))).sub
        (tendsto_eval_of_right f (hs (t i.castSucc)) (hlim (t i.castSucc)))
  have hright : Tendsto (fun n => ProbabilityMeasure.pi (fun i : Fin k =>
      ν (⟨v n i.succ, (v n i.succ).2.1⟩ - ⟨v n i.castSucc, (v n i.castSucc).2.1⟩))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin k =>
        ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)))) := by
    apply ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply hcont.continuousAt.tendsto.comp
    rw [← NNReal.tendsto_coe]
    have ht' : (⟨t i.castSucc, (t i.castSucc).2.1⟩ : ℝ≥0) ≤
        ⟨t i.succ, (t i.succ).2.1⟩ := ht (Fin.castSucc_le_succ i)
    rw [NNReal.coe_sub ht']
    have hr := ((continuous_subtype_val.tendsto _).comp (hlim (t i.succ))).sub
      ((continuous_subtype_val.tendsto _).comp (hlim (t i.castSucc)))
    apply hr.congr'
    filter_upwards [hv] with n hn
    have hn' : (⟨v n i.castSucc, (v n i.castSucc).2.1⟩ : ℝ≥0) ≤
        ⟨v n i.succ, (v n i.succ).2.1⟩ := hn (Fin.castSucc_le_succ i)
    simp only [NNReal.coe_sub hn', Function.comp_def, v]
    rfl
  exact tendsto_nhds_unique hleft (hright.congr' (heq.mono fun _ hh => hh.symm))

/-- The initial law is preserved under a weak limit of step paths. -/
theorem map_eval_zero_of_tendsto {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    {T : ℝ≥0} (hT : (0 : ℝ) < T) {q : ℕ → ℕ}
    {P : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (hP : Tendsto (fun j => stepPathLaw (ν (1 / (q j : ℝ≥0)))
      (T : ℝ) (fun _ => 1) (q j)) atTop (𝓝 P)) :
    (P : Measure _).map (fun (p : D (T : ℝ) ℝ) =>
      p ⟨0, le_rfl, hT.le⟩) = Measure.dirac 0 := by
  let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, hT.le⟩
  let Q : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  have hz : Continuous (fun f : D (T : ℝ) ℝ => f z) := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simpa [z] using dist_eval_zero_le hT.le f g
  have hzero (n : ℕ) : (stepPathLaw (ν (1 / (n : ℝ≥0)))
      (T : ℝ) (fun _ => 1) n).map (fun f : D (T : ℝ) ℝ => f z) = Q := by
    apply Subtype.ext
    change Measure.map (fun f : D (T : ℝ) ℝ => f z)
      (Measure.map (realStepPath (T : ℝ) n 1) (iidLaw (ν (1 / (n : ℝ≥0))) :
        Measure (ℕ → ℝ))) = _
    rw [Measure.map_map (measurable_eval z) (measurable_realStepPath (T : ℝ) n 1)]
    have heq : (fun f : D (T : ℝ) ℝ => f z) ∘ realStepPath (T : ℝ) n 1 = fun _ => 0 := by
      funext ω
      exact realStepPath_apply_zero hT.le n 1 ω
    rw [heq]
    simp [Q]
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP hz
  have hPQ : P.map (fun f : D (T : ℝ) ℝ => f z) = Q :=
    tendsto_nhds_unique hm (by simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Q) atTop (𝓝 Q)))
  exact congrArg ProbabilityMeasure.toMeasure hPQ

/-- Product increment-vector laws imply independence of the scalar increments. -/
theorem hasIndepIncrements_of_map_increments {T : ℝ≥0}
    (ν : ℝ≥0 → ProbabilityMeasure ℝ) {P : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (hvec : ∀ {k : ℕ} (t : Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ)), Monotone t →
      P.map (incrementsMap t) = ProbabilityMeasure.pi (fun i : Fin k =>
        ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩))) :
    HasIndepIncrements (fun t (p : D (T : ℝ) ℝ) => p t) (P : Measure _) := by
  intro k t ht
  let inc (i : Fin k) (p : D (T : ℝ) ℝ) := p (t i.succ) - p (t i.castSucc)
  have hm (i : Fin k) : AEMeasurable (inc i) (P : Measure _) :=
    ((measurable_eval (t i.succ)).sub (measurable_eval (t i.castSucc))).aemeasurable
  apply (iIndepFun_iff_map_fun_eq_pi_map hm).mpr
  change (P : Measure _).map (incrementsMap t) = Measure.pi (fun i => (P : Measure _).map (inc i))
  rw [show (P : Measure _).map (incrementsMap t) =
    (P.map (incrementsMap t) : Measure (Fin k → ℝ)) from rfl, hvec t ht]
  change Measure.pi (fun i : Fin k =>
    (ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩) :
      Measure ℝ)) = Measure.pi (fun i => (P : Measure _).map (inc i))
  congr 1
  funext i
  symm
  have hi := congrArg (fun Q : ProbabilityMeasure (Fin k → ℝ) =>
    (Q : Measure _).map (fun (x : Fin k → ℝ) => x i)) (hvec t ht)
  have hi' : Measure.map (fun (x : Fin k → ℝ) => x i)
      ((P.map (incrementsMap t) : ProbabilityMeasure (Fin k → ℝ)) :
        Measure (Fin k → ℝ)) =
      (ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩) :
        Measure ℝ) := by
    simpa [Measure.pi_map_eval] using hi
  change (P : Measure _).map (inc i) = (ν _ : Measure ℝ)
  rw [← hi']
  exact (Measure.map_map (measurable_pi_apply i) (measurable_incrementsMap t)).symm

end BGW.Probability.Levy.CompactCadlagLaw