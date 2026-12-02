/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxBK
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import BGW.BranchingRandomWalk.TiltedSpinalChange
import Mathlib.Probability.Martingale.Convergence

/-!
# Generation densities for the critical `d`-ary derivative martingale

The tilted spinal change at the critical `d`-ary law gives the generation densities of the
tilted and strict upper-barrier marked laws. Summing spine selection over addresses identifies
the field marginals, so these densities are nonnegative mean-one martingales under the original
field law. The tilted martingale vanishes, which bounds the present positions; the killed
renewal martingales converge.

The marked laws come from the private import of `TiltedSpinalChange` (`tiltedMarkedFieldLaw` with
its ray, crossing and generation-selection laws, and `exists_strictUpperMarkedFieldLaw`); crossing
and reflected strict harmonicity at the critical `d`-ary law come from `CriticalDaryField`. The
documented declarations are used by the later proof modules.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux

open BGW.LocallyFinite

set_option hygiene false in
local notation "𝓛" => sharedShiftCriticalDaryLaw d hd

set_option hygiene false in
local notation "μ" => fieldLaw (sharedShiftCriticalDaryLaw d hd)

set_option hygiene false in
local notation "ρ" => sharedShiftCriticalTilt d

/-! ## Crossing and strict harmonicity at the critical `d`-ary law -/

private theorem mean_eq (d : ℕ) : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
  simp [offspringMean]

private theorem one_lt_mean {d : ℕ} (hd : 2 ≤ d) :
    1 < (offspringMean (Measure.dirac d)).toReal := by
  rw [mean_eq, ENNReal.toReal_natCast]
  exact_mod_cast (show 1 < d by omega)

private theorem stepLaw_map_neg {d : ℕ} (hd : 2 ≤ d) :
    (tiltedStepLaw 𝓛 ρ).map (fun z => -z) = tiltedStepLaw 𝓛 ρ := by
  rw [stepLaw_eq hd]
  ext s hs
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((1 - ρ) / 2 * Real.exp (-(1 - ρ) * |u|))
  have hns : MeasurableSet ((fun z : ℝ => -z) ⁻¹' s) := measurable_neg hs
  rw [Measure.map_apply measurable_neg hs]
  change (volume.withDensity f) _ = (volume.withDensity f) s
  rw [withDensity_apply _ hns, withDensity_apply _ hs, ← lintegral_indicator hns,
    ← lintegral_indicator hs]
  calc ∫⁻ u, ((fun z : ℝ => -z) ⁻¹' s).indicator f u
      = ∫⁻ u, s.indicator f (-u) := by
        congr 1
        funext u
        by_cases h : -u ∈ s <;> simp [Set.indicator, h, f, abs_neg]
    _ = ∫⁻ u, s.indicator f u := lintegral_neg_eq_self (s.indicator f)

private theorem walkPositions_neg_shift (L x : ℝ) (ξ : ℕ → ℝ) (n : ℕ) :
    walkPositions (L - x) (fun k => -ξ k) n = L - walkPositions x ξ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkPositions_succ, walkPositions_succ, ih]; ring

private theorem crossing_of_symm (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsym : ν.map (fun z => -z) = ν)
    (hneg : ∀ y : ℝ, 0 ≤ y → ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => ν),
      firstNegative (walkPositions y η) ≠ ⊤) {x L : ℝ} (hxL : x ≤ L) :
    ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ => ν), ∃ n, L < walkPositions x ξ n := by
  have hΦ : Measurable (fun ξ : ℕ → ℝ => fun n => -ξ n) :=
    Measurable.of_eval fun n => (measurable_pi_apply n).neg
  have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun ξ : ℕ → ℝ => fun n => -ξ n) =
      Measure.infinitePi fun _ : ℕ => ν := by
    rw [Measure.infinitePi_map_pi («μ» := fun _ : ℕ => ν) (f := fun _ => fun z : ℝ => -z)
      (fun _ => measurable_neg)]
    congr 1
    funext n
    exact hsym
  have hmp : MeasurePreserving (fun ξ : ℕ → ℝ => fun n => -ξ n)
      (Measure.infinitePi fun _ : ℕ => ν) (Measure.infinitePi fun _ : ℕ => ν) := ⟨hΦ, hmap⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (hneg (L - x) (sub_nonneg.mpr hxL))] with ξ hξ
  by_contra hno
  push Not at hno
  apply hξ
  refine MeasureTheory.hittingAfter_eq_top_iff.mpr fun m _ => ?_
  change ¬ (walkPositions (L - x) (fun k => -ξ k) m < 0)
  rw [walkPositions_neg_shift]
  linarith [hno m]

private theorem firstNegative_ae {d : ℕ} (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    letI : IsProbabilityMeasure (criticalDaryStepLaw d hd) :=
      criticalDaryStepLaw_probability d hd
    ∀ᵐ η ∂Measure.infinitePi (fun _ : ℕ => criticalDaryStepLaw d hd),
      firstNegative (walkPositions y η) ≠ ⊤ := by
  have h := critical_firstNegative_ne_top_ae (Measure.dirac d) (one_lt_mean hd) hy
  simp only [mean_eq] at h
  exact h

/-- Transformed crossing at the critical `d`-ary law, from Laplace symmetry and almost-sure
finiteness of the first strict negative entrance. -/
private theorem crossing {d : ℕ} (hd : 2 ≤ d) :
    TiltedWalkCrossing 𝓛 ρ (unitIntensity hd) := by
  unfold TiltedWalkCrossing WalkCrossesAbove
  intro x L hxL
  let _ : IsProbabilityMeasure (criticalDaryStepLaw d hd) := criticalDaryStepLaw_probability d hd
  exact crossing_of_symm (criticalDaryStepLaw d hd) (stepLaw_map_neg hd)
    (fun y hy => firstNegative_ae hd hy) hxL

private theorem strict {d : ℕ} (hd : 2 ≤ d) :
    IsStrictlyKilledHarmonic ((tiltedStepLaw 𝓛 ρ).map (fun z => -z))
      (fun y => if 0 ≤ y then 1 + (1 - ρ) * y else 0) :=
  criticalDaryStepLaw_strictlyKilledHarmonic_reflected d hd

/-! ## Field marginals and density martingales -/

private def generationFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace ReproductionField) where
  seq := criticalGenerationMeasurableSpace
  mono' := by
    intro i j hij
    classical
    let cut : (Address → CriticalObservedReproduction) →
        Address → CriticalObservedReproduction :=
      fun observations u => if u.length < i then observations u else Sum.inr ()
    have hcut : Measurable cut := by
      apply Measurable.of_eval
      intro u
      by_cases hu : u.length < i
      · simpa only [cut, hu, ite_true] using
          (measurable_pi_apply u :
            Measurable fun f : Address → CriticalObservedReproduction => f u)
      · simpa only [cut, hu, ite_false] using
          (measurable_const : Measurable fun _ : Address → CriticalObservedReproduction =>
            (Sum.inr () : CriticalObservedReproduction))
    have hcomp : criticalGenerationRestriction i = cut ∘ criticalGenerationRestriction j := by
      ext ω u
      by_cases hu : u.length < i
      · simp [cut, criticalGenerationRestriction, hu, hu.trans_le hij]
      · simp [cut, criticalGenerationRestriction, hu]
    unfold criticalGenerationMeasurableSpace
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hcut.comap_le
  le' := criticalGenerationMeasurableSpace_le

section Selection

private local instance : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem measurable_spineAddress (n : ℕ) :
    Measurable (fun s => criticalSpineAddress s n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      exact happ.comp (ih.prodMk (measurable_pi_apply n))

/-- Summing spine selection over the addresses of one generation identifies the field marginal
of a marked law. -/
private theorem map_fst_of_selection {d : ℕ} (hd : 2 ≤ d) {Q : Measure CriticalMarkedField}
    {w : ℕ → ReproductionField → Address → ℝ≥0∞}
    (hw : ∀ n u, Measurable (fun ω => w n ω u))
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, w n ω u ∂μ)
    (n : ℕ) {A : Set ReproductionField}
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    (Q.map Prod.fst) A = ∫⁻ ω in A, ∑' u, w n ω u ∂μ := by
  have hAm := criticalGenerationMeasurableSpace_le n _ hA
  let F (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u}
  have hF (u : Address) : MeasurableSet (F u) :=
    (hAm.preimage measurable_fst).inter
      ((measurableSet_singleton u).preimage
        ((measurable_spineAddress n).comp measurable_snd))
  have hdisj : Pairwise (Disjoint on F) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun m hm hn => huv (hm.2.symm.trans hn.2)
  rw [Measure.map_apply measurable_fst hAm,
    show Prod.fst ⁻¹' A = ⋃ u, F u by ext m; simp [F, Set.mem_iUnion],
    measure_iUnion hdisj hF, lintegral_tsum fun u => (hw n u).aemeasurable]
  exact tsum_congr fun u => hsel n u A hA

end Selection

private theorem density_lintegral {d : ℕ} (hd : 2 ≤ d) {Q : Measure CriticalMarkedField}
    [IsProbabilityMeasure Q] {D : ℕ → ReproductionField → ℝ≥0∞}
    (hQ : ∀ n {A : Set ReproductionField}, MeasurableSet[criticalGenerationMeasurableSpace n] A →
      (Q.map Prod.fst) A = ∫⁻ ω in A, D n ω ∂μ) (n : ℕ) :
    (∫⁻ ω, D n ω ∂μ) = 1 := by
  rw [← setLIntegral_univ,
    ← hQ n (@MeasurableSet.univ _ (criticalGenerationMeasurableSpace n)),
    Measure.map_apply measurable_fst MeasurableSet.univ]
  simp

private theorem density_martingale {d : ℕ} (hd : 2 ≤ d) {Q : Measure CriticalMarkedField}
    [IsProbabilityMeasure Q] {D : ℕ → ReproductionField → ℝ≥0∞}
    (hD : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (D n))
    (hQ : ∀ n {A : Set ReproductionField}, MeasurableSet[criticalGenerationMeasurableSpace n] A →
      (Q.map Prod.fst) A = ∫⁻ ω in A, D n ω ∂μ) :
    Martingale (fun n ω => (D n ω).toReal) generationFiltration μ := by
  have hm (n : ℕ) : Measurable (D n) :=
    (hD n).mono (criticalGenerationMeasurableSpace_le n) le_rfl
  have hfinite (n : ℕ) : (∫⁻ ω, D n ω ∂μ) ≠ ⊤ := by
    rw [density_lintegral hd hQ n]
    exact ENNReal.one_ne_top
  have hset (n : ℕ) {s : Set ReproductionField}
      (hs : MeasurableSet[criticalGenerationMeasurableSpace n] s) :
      (∫ ω in s, (D n ω).toReal ∂μ) = ((Q.map Prod.fst) s).toReal := by
    rw [integral_toReal (hm n).aemeasurable
      (ae_restrict_of_ae (ae_lt_top (hm n) (hfinite n)))]
    exact congrArg ENNReal.toReal (hQ n hs).symm
  refine martingale_of_setIntegral_eq_succ (fun n => (hD n).ennreal_toReal.stronglyMeasurable)
    (fun n => integrable_toReal_of_lintegral_ne_top (hm n).aemeasurable (hfinite n)) ?_
  intro i s hs
  rw [hset i hs, hset (i + 1) (generationFiltration.mono (Nat.le_succ i) _ hs)]

private theorem density_converges {d : ℕ} (hd : 2 ≤ d) {Q : Measure CriticalMarkedField}
    [IsProbabilityMeasure Q] {D : ℕ → ReproductionField → ℝ≥0∞}
    (hD : ∀ n, Measurable[criticalGenerationMeasurableSpace n] (D n))
    (hQ : ∀ n {A : Set ReproductionField}, MeasurableSet[criticalGenerationMeasurableSpace n] A →
      (Q.map Prod.fst) A = ∫⁻ ω in A, D n ω ∂μ) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => (D n ω).toReal) atTop (𝓝 c) := by
  have hsub := (density_martingale hd hD hQ).submartingale
  refine hsub.exists_ae_tendsto_of_bdd (R := 1) fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm (hsub.integrable n).1]
  calc
    (∫⁻ ω, ‖(D n ω).toReal‖ₑ ∂μ) ≤ ∫⁻ ω, D n ω ∂μ := by
      apply lintegral_mono
      intro ω
      change ‖(D n ω).toReal‖ₑ ≤ D n ω
      rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    _ = 1 := density_lintegral hd hQ n

/-! ## The tilted generation density -/

private theorem measurable_tiltedVertexWeight (d : ℕ) (n : ℕ) (u : Address) :
    Measurable (fun ω => tiltedVertexWeight ρ 0 n ω u) := by
  unfold tiltedVertexWeight
  refine Measurable.ite ?_ ?_ measurable_const
  · by_cases hlen : u.length = n
    · have h : {ω : ReproductionField | u.length = n ∧ Present (tree ω) u} =
          tree ⁻¹' {T | Present T u} := by
        ext ω
        simp [hlen]
      rw [h]
      exact (measurableSet_present u).preimage measurable_tree
    · have h : {ω : ReproductionField | u.length = n ∧ Present (tree ω) u} = ∅ := by
        ext ω
        simp [hlen]
      rw [h]
      exact MeasurableSet.empty
  · exact (Real.measurable_exp.comp (measurable_const.mul
      ((measurable_position 0 u).sub measurable_const))).ennreal_ofReal

private theorem tilted_map_fst {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {A : Set ReproductionField}
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    ((tiltedMarkedFieldLaw 𝓛 ρ (unitIntensity hd) 0).map Prod.fst) A =
      ∫⁻ ω in A, tiltedGenerationDensity ρ 0 n ω ∂μ :=
  map_fst_of_selection hd (w := fun n ω u => tiltedVertexWeight ρ 0 n ω u)
    (fun n u => measurable_tiltedVertexWeight d n u)
    (tiltedMarkedFieldLaw_generation_spine_selection 𝓛 ρ (unitIntensity hd) 0) n hA

private theorem ae_tiltedDensity_converges {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => (tiltedGenerationDensity ρ 0 n ω).toReal) atTop (𝓝 c) := by
  let _ := tiltedMarkedFieldLaw_probability 𝓛 ρ (unitIntensity hd) 0
  exact density_converges hd (measurable_tiltedGenerationDensity ρ 0)
    (fun n _ hA => tilted_map_fst hd n hA)

private theorem tiltedDensity_eq_sum (d : ℕ) (n : ℕ) (ω : ReproductionField) :
    tiltedGenerationDensity ρ 0 n ω =
      ENNReal.ofReal (∑ u ∈ generation (tree ω) n, Real.exp (ρ * position 0 ω u)) := by
  unfold tiltedGenerationDensity
  rw [tsum_eq_sum (s := generation (tree ω) n), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
    simp [tiltedVertexWeight, hp, hl]
  · exact fun u _ => (Real.exp_pos _).le
  · intro u hu
    have h : ¬ (u.length = n ∧ Present (tree ω) u) := by
      intro hh
      exact hu ((mem_generation (tree ω) n u).2 ⟨hh.2, hh.1⟩)
    simp [tiltedVertexWeight, h]

private theorem tiltedDensity_ne_top (d : ℕ) (n : ℕ) (ω : ReproductionField) :
    tiltedGenerationDensity ρ 0 n ω ≠ ⊤ := by
  rw [tiltedDensity_eq_sum]
  exact ENNReal.ofReal_ne_top

private theorem vertex_exp_le_tiltedDensity (d : ℕ) {ω : ReproductionField} {u : Address}
    (hu : Present (tree ω) u) :
    ENNReal.ofReal (Real.exp (ρ * position 0 ω u)) ≤ tiltedGenerationDensity ρ 0 u.length ω := by
  unfold tiltedGenerationDensity
  simpa [tiltedVertexWeight, hu] using
    ENNReal.le_tsum u (f := fun v => tiltedVertexWeight ρ 0 u.length ω v)

private def densityCap (d : ℕ) (B : ℝ) (n : ℕ) : Set ReproductionField :=
  {ω | ∀ k ≤ n, tiltedGenerationDensity ρ 0 k ω ≤ ENNReal.ofReal B}

private theorem measurableSet_densityCap (d : ℕ) (B : ℝ) (n : ℕ) :
    MeasurableSet[criticalGenerationMeasurableSpace n] (densityCap d B n) := by
  change MeasurableSet[generationFiltration n] (densityCap d B n)
  have heq : densityCap d B n = ⋂ k : ℕ, ⋂ _ : k ≤ n,
      {ω | tiltedGenerationDensity ρ 0 k ω ≤ ENNReal.ofReal B} := by
    ext ω
    simp [densityCap]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk : k ≤ n =>
    measurableSet_le
      ((measurable_tiltedGenerationDensity ρ 0 k).mono
        (generationFiltration.mono hk) le_rfl) measurable_const

private theorem exists_exp_bound {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ B < Real.exp (ρ * L) := by
  have hρ := tilt_pos hd
  refine ⟨max 0 (Real.log (max 1 B) / ρ + 1), le_max_left _ _, ?_⟩
  have hpos : 0 < max 1 B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog : Real.log (max 1 B) < ρ * max 0 (Real.log (max 1 B) / ρ + 1) := by
    calc
      _ < ρ * (Real.log (max 1 B) / ρ + 1) := by
        rw [mul_add, mul_div_cancel₀ _ hρ.ne', mul_one]
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ.le
  exact (le_max_right 1 B).trans_lt ((Real.log_lt_iff_lt_exp hpos).mp hlog)

private theorem tendsto_tilted_cap_measure {d : ℕ} (hd : 2 ≤ d) (B : ℝ) :
    Tendsto (fun n => ((tiltedMarkedFieldLaw 𝓛 ρ (unitIntensity hd) 0).map Prod.fst)
      (densityCap d B n)) atTop (𝓝 0) := by
  let Q := tiltedMarkedFieldLaw 𝓛 ρ (unitIntensity hd) 0
  let _ := tiltedMarkedFieldLaw_probability 𝓛 ρ (unitIntensity hd) 0
  let F := densityCap d B
  have hF (n : ℕ) : MeasurableSet (F n) :=
    criticalGenerationMeasurableSpace_le n _ (measurableSet_densityCap d B n)
  have hant : Antitone F := fun i j hij _ hj k hk => hj k (hk.trans hij)
  have hρ := tilt_pos hd
  obtain ⟨L, hL, hB⟩ := exists_exp_bound hd B
  have hzero : (Q.map Prod.fst) (⋂ n, F n) = 0 := by
    rw [Measure.map_apply measurable_fst (MeasurableSet.iInter hF)]
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_tiltedMarkedRay 𝓛 ρ (unitIntensity hd) 0,
      ae_tiltedMarkedFieldLaw_crossing 𝓛 ρ (unitIntensity hd) (crossing hd) hL]
      with m hray hcross hm
    obtain ⟨n, hn⟩ := hcross
    have hcap : tiltedGenerationDensity ρ 0 n m.1 ≤ ENNReal.ofReal B :=
      (Set.mem_iInter.mp hm n) n le_rfl
    have hv := vertex_exp_le_tiltedDensity d (hray n)
    rw [length_criticalSpineAddress] at hv
    have hlt : B < Real.exp (ρ * position 0 m.1 (criticalSpineAddress m.2 n)) :=
      hB.trans (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hn hρ))
    have hbad := hv.trans hcap
    exact (not_lt_of_ge hbad) ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr hlt)
  simpa only [Function.comp_def, hzero] using
    (tendsto_measure_iInter_atTop («μ» := Q.map Prod.fst)
      (fun n => (hF n).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩)

private theorem ae_tiltedDensity_zero {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (tiltedGenerationDensity ρ 0 n ω).toReal) atTop (𝓝 0) := by
  let D := tiltedGenerationDensity ρ 0
  let w : ReproductionField → ℝ := fun ω => limUnder atTop (fun n => (D n ω).toReal)
  have hDm (n : ℕ) : Measurable (D n) :=
    (measurable_tiltedGenerationDensity ρ 0 n).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl
  have hw : Measurable w :=
    (StronglyMeasurable.limUnder fun n => (hDm n).ennreal_toReal.stronglyMeasurable).measurable
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => (D n ω).toReal) atTop (𝓝 (w ω)) := by
    filter_upwards [ae_tiltedDensity_converges hd] with ω ⟨c, hc⟩
    change Tendsto (fun n => (D n ω).toReal) atTop (𝓝 c) at hc
    simpa only [w, hc.limUnder_eq] using hc
  have hzero (B : ℕ) :
      ∀ᵐ ω ∂μ, (∀ n, D n ω ≤ ENNReal.ofReal (B : ℝ)) → ENNReal.ofReal (w ω) = 0 := by
    let F := ⋂ n, densityCap d (B : ℝ) n
    have hF : MeasurableSet F := MeasurableSet.iInter fun n =>
      criticalGenerationMeasurableSpace_le n _ (measurableSet_densityCap d _ n)
    have hle : (∫⁻ ω in F, ENNReal.ofReal (w ω) ∂μ) ≤ 0 := by
      calc
        _ = ∫⁻ ω in F, liminf (fun n => D n ω) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hlim] with ω hω
          have ht := ENNReal.tendsto_ofReal hω
          have hfun (n : ℕ) : ENNReal.ofReal (D n ω).toReal = D n ω :=
            ENNReal.ofReal_toReal (tiltedDensity_ne_top d n ω)
          simpa only [Function.comp_def, hfun] using ht.liminf_eq.symm
        _ ≤ liminf (fun n => ∫⁻ ω in F, D n ω ∂μ) atTop :=
          lintegral_liminf_le (fun n => hDm n)
        _ ≤ liminf (fun n => ((tiltedMarkedFieldLaw 𝓛 ρ (unitIntensity hd) 0).map Prod.fst)
          (densityCap d (B : ℝ) n)) atTop := by
          refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
          · rw [tilted_map_fst hd n (measurableSet_densityCap d _ n)]
            exact lintegral_mono_set (Set.iInter_subset _ n)
          · exact isBoundedUnder_of ⟨0, fun _ => bot_le⟩
          · exact isCoboundedUnder_ge_of_le atTop (x := ⊤) fun _ => le_top
        _ = 0 := (tendsto_tilted_cap_measure hd B).liminf_eq
    have hz := (lintegral_eq_zero_iff («μ» := (μ).restrict F) hw.ennreal_ofReal).mp
      (le_antisymm hle bot_le)
    filter_upwards [(ae_restrict_iff' hF).mp hz] with ω hω hbound
    exact hω (Set.mem_iInter.mpr fun n k _ => hbound k)
  filter_upwards [hlim, ae_all_iff.mpr hzero] with ω hω hz
  obtain ⟨b, hb⟩ := (Metric.isBounded_range_of_tendsto _ hω).bddAbove
  obtain ⟨B, hB⟩ := exists_nat_ge b
  have hbound (n : ℕ) : D n ω ≤ ENNReal.ofReal (B : ℝ) := by
    calc
      D n ω = ENNReal.ofReal (D n ω).toReal :=
        (ENNReal.ofReal_toReal (tiltedDensity_ne_top d n ω)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((hb ⟨n, rfl⟩).trans hB)
  have hnonneg : 0 ≤ w ω := ge_of_tendsto hω
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have heq : w ω = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (hz B hbound)) hnonneg
  simpa only [heq] using hω

/-- The additive sums vanish and the present positions are bounded above almost surely, as in
[BigginsKyprianou2004], Lemma 11.1. The proof uses the tilted generation density and
almost-sure crossing under the tilted spine law. -/
theorem tilted_additive_zero_and_upper_bound {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        Real.exp (ρ * position 0 ω u)) atTop (𝓝 0) ∧
      ∃ a : ℕ, ∀ u, Present (tree ω) u → position 0 ω u ≤ a := by
  classical
  have hρ := tilt_pos hd
  filter_upwards [ae_tiltedDensity_zero hd] with ω hω
  constructor
  · simp_rw [tiltedDensity_eq_sum,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)] at hω
    exact hω
  · obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hω).bddAbove
    obtain ⟨L, _, hL⟩ := exists_exp_bound hd B
    obtain ⟨a, ha⟩ := exists_nat_ge L
    refine ⟨a, fun u hu => ?_⟩
    have hv := ENNReal.toReal_mono (tiltedDensity_ne_top d u.length ω)
      (vertex_exp_le_tiltedDensity d hu)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hv
    have hlt := (hv.trans (hB ⟨u.length, rfl⟩)).trans_lt hL
    have hpos := (lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp hlt) hρ.le).le
    exact hpos.trans ha

/-! ## Strict upper-barrier densities -/

private def observedField (n : ℕ) (ω : ReproductionField) : ReproductionField :=
  fun u => (criticalGenerationRestriction n ω u).elim id (fun _ => (0, fun _ => 0))

private theorem measurable_observedField (n : ℕ) :
    Measurable[criticalGenerationMeasurableSpace n] (observedField n) := by
  have hm : Measurable (fun obs : Address → CriticalObservedReproduction =>
      (fun u => (obs u).elim id (fun _ => (0, fun _ => 0)) : ReproductionField)) :=
    Measurable.of_eval fun u =>
      (Measurable.sumElim measurable_id measurable_const).comp (measurable_pi_apply u)
  exact hm.comp (comap_measurable _)

private theorem observedField_root (n : ℕ) (ω : ReproductionField) :
    observedField (n + 1) ω [] = restrictActive (ω []) := by
  simp [observedField, criticalGenerationRestriction]

private theorem observedField_subfield (n j : ℕ) (ω : ReproductionField)
    (hj : 1 ≤ j ∧ j ≤ (ω []).1) :
    subfield (observedField (n + 1) ω) j = observedField n (subfield ω j) := by
  funext u
  have hp : Present (tree ω) (j :: u) ↔ Present (tree (subfield ω j)) u := by
    rw [present_cons, child_tree_eq ω hj]
    simp [hj, degree_tree]
  have hguard : (Present (tree ω) (j :: u) ∧ (j :: u).length < n + 1) ↔
      (Present (tree (subfield ω j)) u ∧ u.length < n) :=
    and_congr hp (by simp)
  simp only [observedField, subfield, criticalGenerationRestriction]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (hguard.mp h₁)).elim
  · exact (h₁ (hguard.mpr h₂)).elim
  · rfl

private theorem observedField_present (n : ℕ) (ω : ReproductionField)
    (u : Address) (hu : u.length ≤ n) :
    Present (tree (observedField n ω)) u ↔ Present (tree ω) u := by
  induction u generalizing n ω with
  | nil => simp
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          have hroot : (observedField (n + 1) ω []).1 = (ω []).1 := by
            rw [observedField_root, restrictActive_count]
          by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
          · have hj' : 1 ≤ j ∧ j ≤ (observedField (n + 1) ω []).1 := by
              rwa [hroot]
            rw [present_cons, present_cons, child_tree_eq _ hj', child_tree_eq _ hj,
              observedField_subfield n j ω hj, ih n _ (by simpa using hu)]
            simp [degree_tree, hroot]
          · simp only [present_cons, degree_tree, hroot]
            tauto

private theorem observedField_position (n : ℕ) (ω : ReproductionField)
    (u : Address) (hu : u.length ≤ n) (hp : Present (tree ω) u) (x : ℝ) :
    position x (observedField n ω) u = position x ω u := by
  induction u generalizing x n ω with
  | nil => rfl
  | cons j u ih =>
      cases n with
      | zero => simp at hu
      | succ n =>
          rw [present_cons, degree_tree] at hp
          have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hp.1, hp.2.1⟩
          rw [child_tree_eq _ hj] at hp
          have hd : (observedField (n + 1) ω []).2 (j - 1) = (ω []).2 (j - 1) := by
            rw [observedField_root, restrictActive_displacement, ite_eq_left (by omega)]
          rw [position_cons, position_cons, hd, observedField_subfield n j ω hj,
            ih n _ (by simpa using hu) hp.2.2]

private def upperVertex (d : ℕ) (a : ℝ) (n : ℕ) (ω : ReproductionField)
    (u : Address) : ℝ≥0∞ :=
  tiltedVertexWeight ρ 0 n ω u *
    (if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      ENNReal.ofReal (barrierRenewal d (a - position 0 ω u) / barrierRenewal d a)
    else 0)

/-- The set of barrier-field pairs whose path to `u` stays strictly below the barrier is
measurable. -/
theorem measurableSet_below (u : Address) :
    MeasurableSet {p : ℝ × ReproductionField |
      ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1} := by
  rw [show {p : ℝ × ReproductionField | ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1} =
    ⋂ k : ℕ, ⋂ _ : k ≤ u.length, {p | position 0 p.2 (u.take k) < p.1} by
      ext p
      simp]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    measurableSet_lt ((measurable_position 0 (u.take k)).comp measurable_snd) measurable_fst

private theorem measurable_upperVertex (d : ℕ) (a : ℝ) (n : ℕ) (u : Address) :
    Measurable[criticalGenerationMeasurableSpace n] (fun ω => upperVertex d a n ω u) := by
  by_cases hlen : u.length = n
  · have hfun : (fun ω => upperVertex d a n ω u) =
        (fun ω => upperVertex d a n ω u) ∘ observedField n := by
      funext ω
      have hp := observedField_present n ω u hlen.le
      by_cases hu : Present (tree ω) u
      · have hpos (k : ℕ) : position 0 (observedField n ω) (u.take k) =
            position 0 ω (u.take k) :=
          observedField_position n ω _ (by simp [List.length_take, hlen])
            (present_take hu k) 0
        have hu' := observedField_position n ω u hlen.le hu 0
        simp [upperVertex, tiltedVertexWeight, hlen, hp.mpr hu, hu, hpos, hu']
      · simp [upperVertex, tiltedVertexWeight, hlen, hp, hu]
    rw [hfun]
    refine Measurable.comp ?_ (measurable_observedField n)
    unfold upperVertex tiltedVertexWeight
    have hposition := measurable_position 0 u
    refine (Measurable.ite ?_ ?_ measurable_const).mul
      (Measurable.ite ?_ ?_ measurable_const)
    · rw [show {ω : ReproductionField | u.length = n ∧ Present (tree ω) u} =
          tree ⁻¹' {T | Present T u} by ext ω; simp [hlen]]
      exact (measurableSet_present u).preimage measurable_tree
    · exact (Real.measurable_exp.comp
        (measurable_const.mul (hposition.sub measurable_const))).ennreal_ofReal
    · exact (measurableSet_below u).preimage (measurable_const.prodMk measurable_id)
    · unfold barrierRenewal
      exact ((measurable_const.add
        (measurable_const.mul (measurable_const.sub hposition))).div_const _).ennreal_ofReal
  · convert (measurable_const : Measurable[criticalGenerationMeasurableSpace n]
      (fun _ : ReproductionField => (0 : ℝ≥0∞))) using 1
    funext ω
    simp [upperVertex, tiltedVertexWeight, hlen]

/-- The strict upper-barrier generation density, the killed sum normalized by the renewal
weight at the barrier. -/
def upperDensity (d : ℕ) (a : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (upperTruncated d a n ω / barrierRenewal d a)

private theorem tsum_upperVertex {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (ω : ReproductionField) : ∑' u, upperVertex d a n ω u = upperDensity d a n ω := by
  classical
  unfold upperDensity upperTruncated
  rw [tsum_eq_sum (s := generation (tree ω) n), Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hp, hl⟩ := (mem_generation (tree ω) n u).mp hu
    simp only [upperVertex, tiltedVertexWeight, hp, hl, and_self, ite_true, sub_zero]
    split
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      ring
    · simp
  · intro u _
    split
    · rename_i h
      have hgap : 0 < a - position 0 ω u := by
        simpa using sub_pos.mpr (h u.length le_rfl)
      exact div_nonneg (mul_nonneg (barrierRenewal_pos hd hgap.le).le
        (Real.exp_pos _).le) (barrierRenewal_pos hd ha.le).le
    · simp
  · intro u hu
    have h : ¬ (u.length = n ∧ Present (tree ω) u) := fun hh =>
      hu ((mem_generation (tree ω) n u).mpr ⟨hh.2, hh.1⟩)
    simp [upperVertex, tiltedVertexWeight, h]

private theorem measurable_upperDensity_gen {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (n : ℕ) : Measurable[criticalGenerationMeasurableSpace n] (upperDensity d a n) := by
  have h : upperDensity d a n = fun ω => ∑' u, upperVertex d a n ω u := by
    funext ω
    exact (tsum_upperVertex hd ha n ω).symm
  rw [h]
  let _ : MeasurableSpace ReproductionField := criticalGenerationMeasurableSpace n
  exact Measurable.tsum (measurable_upperVertex d a n)

private theorem upperDensity_law {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∃ Q : Measure CriticalMarkedField, IsProbabilityMeasure Q ∧
      ∀ n {A : Set ReproductionField}, MeasurableSet[criticalGenerationMeasurableSpace n] A →
        (Q.map Prod.fst) A = ∫⁻ ω in A, upperDensity d a n ω ∂μ := by
  obtain ⟨Q, hprob, hsel⟩ :=
    exists_strictUpperMarkedFieldLaw 𝓛 ρ (unitIntensity hd) _ (strict hd) a ha
  refine ⟨Q, hprob, fun n A hA => ?_⟩
  have hsel' : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, upperVertex d a n ω u ∂μ := by
    intro n u A hA
    rw [hsel n u A hA]
    refine lintegral_congr fun ω => ?_
    unfold upperVertex
    congr 1
    by_cases hg : ∀ k ≤ u.length, position 0 ω (u.take k) < a
    · rw [ite_eq_left hg, ite_eq_left hg]
      have hgap : 0 < a - position 0 ω u := by
        simpa using sub_pos.mpr (hg u.length le_rfl)
      simp only [hgap.le, ha.le, ite_true, barrierRenewal]
    · rw [ite_eq_right hg, ite_eq_right hg]
  rw [map_fst_of_selection hd (w := upperVertex d a)
    (fun n u => (measurable_upperVertex d a n u).mono
      (criticalGenerationMeasurableSpace_le n) le_rfl) hsel' n hA]
  exact lintegral_congr fun ω => tsum_upperVertex hd ha n ω

/-- The strict upper-barrier densities are measurable. -/
theorem measurable_upperDensity {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Measurable (upperDensity d a n) :=
  (measurable_upperDensity_gen hd ha n).mono (criticalGenerationMeasurableSpace_le n) le_rfl

/-- Every strict upper-barrier density has mean one under the original field law. -/
theorem lintegral_upperDensity {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫⁻ ω, upperDensity d a n ω ∂μ) = 1 := by
  obtain ⟨Q, hQ, hden⟩ := upperDensity_law hd ha
  let _ := hQ
  exact density_lintegral hd hden n

/-- The killed sums converge almost surely: their normalization is a nonnegative martingale. -/
theorem ae_upperTruncated_converges {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => upperTruncated d a n ω) atTop (𝓝 l) := by
  obtain ⟨Q, hQ, hden⟩ := upperDensity_law hd ha
  let _ := hQ
  have hpos := barrierRenewal_pos hd ha.le
  filter_upwards [density_converges hd (measurable_upperDensity_gen hd ha) hden]
    with ω ⟨l, hl⟩
  refine ⟨l * barrierRenewal d a, ?_⟩
  have ht := hl.mul_const (barrierRenewal d a)
  simpa only [upperDensity, ENNReal.toReal_ofReal
    (div_nonneg (upperTruncated_nonneg hd a _ _) hpos.le),
    div_mul_cancel₀ _ hpos.ne'] using ht

/-- A uniformly integrable family of strict upper-barrier densities converges almost surely to an
integrable limit of mean one. -/
theorem upperDensity_limit {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a)
    (hUI : UniformIntegrable (fun n ω => (upperDensity d a n ω).toReal) 1 μ) :
    ∃ Y : ReproductionField → ℝ, Integrable Y μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => (upperDensity d a n ω).toReal) atTop (𝓝 (Y ω))) ∧
      (∫ ω, Y ω ∂μ) = 1 := by
  obtain ⟨Q, hQ, hden⟩ := upperDensity_law hd ha
  let _ := hQ
  let f : ℕ → ReproductionField → ℝ := fun n ω => (upperDensity d a n ω).toReal
  let Y := generationFiltration.limitProcess f μ
  have hM : Martingale f generationFiltration μ :=
    density_martingale hd (measurable_upperDensity_gen hd ha) hden
  have hlim := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hUI
  have hYi : Integrable Y μ := hUI.integrable_of_ae_tendsto hlim
  have hmean (n : ℕ) : (∫ ω, f n ω ∂μ) = 1 := by
    have ht : ∀ᵐ ω ∂μ, upperDensity d a n ω < ⊤ :=
      ae_of_all _ fun ω => ENNReal.ofReal_lt_top
    change ∫ ω, (upperDensity d a n ω).toReal ∂μ = _
    rw [integral_toReal (measurable_upperDensity hd ha n).aemeasurable ht,
      lintegral_upperDensity hd ha n, ENNReal.toReal_one]
  have hYmean : (∫ ω, Y ω ∂μ) = 1 :=
    (integral_condExp (f := Y) (generationFiltration.le 0)).symm.trans
      ((integral_congr_ae (hM.ae_eq_condExp_limitProcess hUI 0).symm).trans (hmean 0))
  exact ⟨Y, hYi, hlim, hYmean⟩

end BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux
