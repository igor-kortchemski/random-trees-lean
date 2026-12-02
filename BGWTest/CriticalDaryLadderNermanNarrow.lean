/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalDaryLadderNerman
import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxIntensity
import BGW.Probability.ExponentialRace

/-!
# Narrow consumer of the critical `d`-ary ladder reproduction

The `d = 3` checks use only the public model interface and theorem-only accessors.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite AddressedNermanRatio CriticalDaryLadderNermanAux

example : ∃ hd : 2 ≤ 3, IsProbabilityMeasure (criticalDaryLadderModel 3 hd).law := by
  have hd : 2 ≤ 3 := by norm_num
  exact ⟨hd, isProbabilityMeasure_criticalDaryLadderModel_law 3 hd⟩

example (hd : 2 ≤ 3) :
    (criticalDaryLadderSampleLaw 3 hd).map Prod.fst =
      fieldLaw (sharedShiftCriticalDaryLaw 3 hd) ∧
    (criticalDaryLadderModel 3 hd).RegularCharacteristic
      (criticalDaryAddressedCountCharacteristic 3 hd) ∧
    (criticalDaryLadderModel 3 hd).RegularCharacteristic
      (criticalDaryAddressedExponentialCharacteristic 3 hd) ∧
    (criticalDaryLadderModel 3 hd).RegularCharacteristic
      (criticalDaryAddressedRemainderCharacteristic 3 hd) :=
  ⟨criticalDaryLadderSampleLaw_map_fst 3 hd,
    criticalDaryLadderModel_regularCharacteristic_count 3 hd,
    criticalDaryLadderModel_regularCharacteristic_exponential 3 hd,
    criticalDaryLadderModel_regularCharacteristic_remainder 3 hd⟩

example (hd : 2 ≤ 3) :
    ∀ᵐ ω ∂(criticalDaryLadderModel 3 hd).law,
      (∀ t : ℝ, (criticalDaryLadderModel 3 hd).totalBirths t ω ≠ ⊤) ∧
        ω ∈ (criticalDaryLadderModel 3 hd).survival :=
  (ae_criticalDaryLadder_finite_births 3 hd).and (ae_criticalDaryLadder_survival 3 hd)

example (hd : 2 ≤ 3) :
    (criticalDaryLadderModel 3 hd).HasReproductionIntensity ∧
    (criticalDaryLadderModel 3 hd).PositiveBirths ∧
    (criticalDaryLadderModel 3 hd).NonLattice ∧
    (criticalDaryLadderModel 3 hd).MalthusianOne ∧
    (criticalDaryLadderModel 3 hd).intensity Set.univ ≠ ⊤ ∧
    (criticalDaryLadderModel 3 hd).PositiveFiniteDiscountedMeanAge :=
  ⟨criticalDaryLadderModel_hasReproductionIntensity 3 hd,
    criticalDaryLadderModel_positiveBirths 3 hd,
    criticalDaryLadderModel_nonLattice 3 hd,
    criticalDaryLadderModel_malthusianOne 3 hd,
    criticalDaryLadderModel_finiteExpectedLitter 3 hd,
    criticalDaryLadderModel_positiveFiniteDiscountedMeanAge 3 hd⟩

example (hd : 2 ≤ 3) :
    iIndepFun (criticalDaryLadderModel 3 hd).reproduction
      (criticalDaryLadderModel 3 hd).law ∧
    iIndepFun (fun u ω =>
      ((criticalDaryLadderModel 3 hd).reproduction u ω,
        criticalDaryAddressedCountCharacteristic 3 hd ω u,
        criticalDaryAddressedExponentialCharacteristic 3 hd ω u))
      (criticalDaryLadderModel 3 hd).law ∧
    iIndepFun (fun u ω =>
      ((criticalDaryLadderModel 3 hd).reproduction u ω,
        criticalDaryAddressedCountCharacteristic 3 hd ω u,
        criticalDaryAddressedRemainderCharacteristic 3 hd ω u))
      (criticalDaryLadderModel 3 hd).law ∧
    ∀ u, (criticalDaryLadderModel 3 hd).law.map
      ((criticalDaryLadderModel 3 hd).reproduction u) =
        (criticalDaryLadderModel 3 hd).law.map
          ((criticalDaryLadderModel 3 hd).reproduction []) :=
  ⟨iIndepFun_criticalDaryLadderModel_reproduction 3 hd,
    iIndepFun_criticalDaryLadderModel_count_exponential 3 hd,
    iIndepFun_criticalDaryLadderModel_count_remainder 3 hd,
    sameLaw_criticalDaryLadderModel_reproduction 3 hd⟩

example (hd : 2 ≤ 3) (ω : ReproductionField) (f g : Address → ReproductionField) :
    ((criticalDaryLadderModel 3 hd).totalBirths 1 (ω, f) =
      (criticalDaryLadderModel 3 hd).totalBirths 1 (ω, g)) ∧
    ((criticalDaryLadderModel 3 hd).characteristicSum
      (criticalDaryAddressedCountCharacteristic 3 hd) 1 (ω, f) =
      (criticalDaryLadderModel 3 hd).characteristicSum
        (criticalDaryAddressedCountCharacteristic 3 hd) 1 (ω, g)) ∧
    ((criticalDaryLadderModel 3 hd).characteristicSum
      (criticalDaryAddressedExponentialCharacteristic 3 hd) 1 (ω, f) =
      (criticalDaryLadderModel 3 hd).characteristicSum
        (criticalDaryAddressedExponentialCharacteristic 3 hd) 1 (ω, g)) ∧
    ((criticalDaryLadderModel 3 hd).characteristicSum
      (criticalDaryAddressedRemainderCharacteristic 3 hd) 1 (ω, f) =
      (criticalDaryLadderModel 3 hd).characteristicSum
        (criticalDaryAddressedRemainderCharacteristic 3 hd) 1 (ω, g)) ∧
    ((ω, f) ∈ (criticalDaryLadderModel 3 hd).survival ↔
      (ω, g) ∈ (criticalDaryLadderModel 3 hd).survival) :=
  ⟨criticalDaryLadderModel_totalBirths_filler_invariant 3 hd ω f g 1,
    criticalDaryLadderModel_countSum_filler_invariant 3 hd ω f g 1,
    criticalDaryLadderModel_exponentialSum_filler_invariant 3 hd ω f g 1,
    criticalDaryLadderModel_remainderSum_filler_invariant 3 hd ω f g 1,
    criticalDaryLadderModel_survival_filler_invariant 3 hd ω f g⟩

/-- The three explicit intensity constants and their required estimates at `d = 3`. -/
example (hd : 2 ≤ 3) :
    let a := 1 - sharedShiftCriticalTilt 3
    let ρ := sharedShiftCriticalTilt 3
    let M := criticalDaryLadderModel 3 hd
    let q := ∫⁻ u, ENNReal.ofReal (Real.exp (-2 * u)) ∂M.intensity
    let m := M.intensity Set.univ
    let μ := ∫⁻ u, ENNReal.ofReal u * ENNReal.ofReal (Real.exp (-u)) ∂M.intensity
    q = ENNReal.ofReal (a / (a + ρ)) ∧ q < 1 ∧
      m = ENNReal.ofReal (a / (a - ρ)) ∧ m ≠ ⊤ ∧
      μ = ENNReal.ofReal (ρ / a) ∧ 0 < μ := by
  intro a ρ M q m μ
  have hq : q = ENNReal.ofReal (a / (a + ρ)) := by
    simpa only [q, M, a, ρ, intensity_eq_daryLadderIntensityMeasure, Nat.cast_ofNat] using
      daryLadderIntensityMeasure_secondMoment 3 hd
  have hm : m = ENNReal.ofReal (a / (a - ρ)) := by
    simpa only [m, M, a, ρ, intensity_eq_daryLadderIntensityMeasure, Nat.cast_ofNat] using
      daryLadderIntensityMeasure_mass 3 hd
  have hμ : μ = ENNReal.ofReal (ρ / a) := by
    simpa only [μ, M, a, ρ, intensity_eq_daryLadderIntensityMeasure, Nat.cast_ofNat] using
      daryLadderIntensityMeasure_discountedMean 3 hd
  refine ⟨hq, ?_, hm, ?_, hμ, ?_⟩
  · simpa only [q, M, intensity_eq_daryLadderIntensityMeasure] using
      daryLadderIntensityMeasure_secondMoment_lt_one 3 hd
  · rw [hm]
    exact ENNReal.ofReal_ne_top
  · rw [hμ]
    exact ENNReal.ofReal_pos.mpr (div_pos
      (CriticalDaryDerivativeMartingaleAux.tilt_pos hd)
      (CriticalDaryDerivativeMartingaleAux.laplaceRate_pos hd))

/-- The root first displacement is negative with positive mass for every `d ≥ 2`. -/
private theorem dary_root_negative_pos (d : ℕ) (hd : 2 ≤ d) :
    0 < sharedShiftCriticalDaryLaw d hd {r : Reproduction | r.1 = d ∧ r.2 0 < 0} := by
  let lam := sharedShiftCriticalRate d
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (d := (d : ℝ≥0∞)) (by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega))
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let Q := ((Measure.dirac d).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure lam)
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  let A : Set Reproduction := {r | r.1 = d ∧ r.2 0 < 0}
  let S : Set ((ℕ × ℝ) × (ℕ → ℝ)) :=
    (({d} : Set ℕ) ×ˢ Set.Iic 1) ×ˢ {y | 1 < y 0}
  have hT : Measurable T := by fun_prop
  have hA : MeasurableSet A :=
    ((measurableSet_singleton d).preimage measurable_fst).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hsub : S ⊆ T ⁻¹' A := by
    rintro ⟨⟨n, E⟩, y⟩ ⟨⟨hn, hE⟩, hy⟩
    change n = d at hn
    change E ≤ 1 at hE
    change 1 < y 0 at hy
    change n = d ∧ E - y 0 < 0
    exact ⟨hn, by linarith⟩
  have hclock : expMeasure (1 : ℝ) (Set.Iic 1) =
      ENNReal.ofReal (1 - Real.exp (-1)) := by
    rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hpi : (Measure.infinitePi fun _ : ℕ => expMeasure lam) {y | 1 < y 0} =
      ENNReal.ofReal (Real.exp (-lam)) := by
    rw [show {y : ℕ → ℝ | 1 < y 0} = (fun y => y 0) ⁻¹' Set.Ioi 1 by ext; simp,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      Measure.infinitePi_map_eval, BGW.Probability.expMeasure_Ioi_of_nonneg hlam zero_le_one]
    congr 2
    ring
  have hQS : Q S = ENNReal.ofReal (1 - Real.exp (-1)) *
      ENNReal.ofReal (Real.exp (-lam)) := by
    simp only [Q, S, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton d),
      Set.indicator_of_mem (Set.mem_singleton d), Pi.one_apply, hclock, hpi, one_mul]
  have hSpos : 0 < Q S := by
    rw [hQS]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  change 0 < (Q.map T) A
  rw [Measure.map_apply hT hA]
  exact lt_of_lt_of_le hSpos (measure_mono hsub)

/-- The shared-clock fixture `E ≤ 1 < Y₀` gives the root line positive probability. -/
private theorem dary_single_root_line_event_pos (d : ℕ) (hd : 2 ≤ d) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
    let E := {ω : ReproductionField | ∀ _ : Fin 1, ([1] : Address) ∈ criticalStoppedLine 0 ω}
    0 < P E := by
  intro P E
  let A : Set Reproduction := {r | r.1 = d ∧ r.2 0 < 0}
  let B : Set ReproductionField := {ω | (ω []).1 = d ∧ (ω []).2 0 < 0}
  have hA : MeasurableSet A :=
    ((measurableSet_singleton d).preimage measurable_fst).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hBpos : 0 < P B := by
    change 0 < P ((fun ω => ω []) ⁻¹' A)
    rw [← Measure.map_apply (measurable_pi_apply []) hA, fieldLaw_map_root]
    exact dary_root_negative_pos d hd
  apply lt_of_lt_of_le hBpos (measure_mono _)
  intro ω hω _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, by simp⟩
    simp [degree_tree, hω.1]
    omega
  · intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    norm_num
  · norm_num [position, hω.2]

example (hd : 2 ≤ 3) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw 3 hd)
    let roots : Fin 1 → Address := fun _ => [1]
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IsProbabilityMeasure (ProbabilityTheory.cond P E) ∧
      IndepFun BranchingProcess.firstLineObservation (BranchingProcess.firstLineFreshFields roots)
        (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (BranchingProcess.firstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : Fin 1 => P) ∧
      (P.restrict E).map (fun ω =>
        (BranchingProcess.firstLineObservation ω, BranchingProcess.firstLineFreshFields roots ω)) =
        ((P.restrict E).map BranchingProcess.firstLineObservation).prod
          (Measure.infinitePi fun _ : Fin 1 => P) := by
  intro P roots E
  have hE : 0 < P E := dary_single_root_line_event_pos 3 hd
  have hP := ProbabilityTheory.cond_isProbabilityMeasure hE.ne'
  have hroots : Function.Injective roots := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨hind, hmarg, hjoint⟩ :=
    criticalDaryFirstLine_freshCopies_for_consumer 3 hd roots hroots
  exact ⟨hP, hind, hmarg, hjoint⟩

/-- The empty index gives the unit product convention, with all three clauses intact. -/
example (hd : 2 ≤ 3) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw 3 hd)
    let roots : Empty → Address := fun e => e.elim
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IndepFun BranchingProcess.firstLineObservation (BranchingProcess.firstLineFreshFields roots)
      (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (BranchingProcess.firstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : Empty => P) ∧
      (P.restrict E).map (fun ω =>
        (BranchingProcess.firstLineObservation ω, BranchingProcess.firstLineFreshFields roots ω)) =
        ((P.restrict E).map BranchingProcess.firstLineObservation).prod
          (Measure.infinitePi fun _ : Empty => P) := by
  intro P roots E
  exact criticalDaryFirstLine_freshCopies_for_consumer 3 hd roots (fun e => e.elim)

/-- At zero conditioning mass both restricted fresh-field maps vanish. -/
example (hd : 2 ≤ 3) :
    let P := fieldLaw (sharedShiftCriticalDaryLaw 3 hd)
    let roots : Fin 1 → Address := fun _ => [1]
    let E := {_ω : ReproductionField | False}
    (P.restrict E).map (BranchingProcess.firstLineFreshFields roots) = 0 ∧
      (P.restrict E).map (fun ω =>
        (BranchingProcess.firstLineObservation ω, BranchingProcess.firstLineFreshFields roots ω)) = 0 := by
  intro P roots E
  have hzero : P E = 0 := by simp [E]
  have hrestrict : P.restrict E = 0 := Measure.restrict_eq_zero.mpr hzero
  constructor <;> rw [hrestrict, Measure.map_zero]

end BGW.BranchingRandomWalk
