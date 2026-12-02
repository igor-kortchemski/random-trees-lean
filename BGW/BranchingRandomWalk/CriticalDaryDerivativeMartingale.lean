/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryField
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Support
import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxBarrierLimit

/-!
# The critical `d`-ary derivative martingale

For the critical deterministic `d`-ary shared-shift branching random walk started at zero, the
leading-minus generation sums `-∑ V(u) exp (ρ V(u))`, at `ρ = sharedShiftCriticalTilt d`,
converge almost surely to their real `limUnder`. The limit is almost surely strictly positive
and is not integrable. This module also specifies measurability and the transform derivative.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux
open BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux

/-- The critical `d`-ary derivative martingale at generation `n`, in original positions and at
the actual critical tilt. Generation zero and empty generations contribute zero. The `_hd`
binder fixes the critical probabilistic domain although it is absent from the finite sum. -/
@[nolint unusedArguments]
def criticalDaryDerivativeMartingale (d : ℕ) (_hd : 2 ≤ d) (n : ℕ)
    (ω : ReproductionField) : ℝ :=
  -(∑ u ∈ generation (tree ω) n,
    position 0 ω u * Real.exp (sharedShiftCriticalTilt d * position 0 ω u))

/-- The real `limUnder` of the critical `d`-ary derivative martingale. Outside convergence, this
is the unspecified `Classical.epsilon` value, irrelevant on the almost-sure good event. -/
def criticalDaryDerivativeMartingaleLimit (d : ℕ) (hd : 2 ≤ d)
    (ω : ReproductionField) : ℝ :=
  limUnder atTop (fun n : ℕ => criticalDaryDerivativeMartingale d hd n ω)

/-- Every critical `d`-ary derivative-martingale approximant is measurable. -/
theorem measurable_criticalDaryDerivativeMartingale (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    Measurable (criticalDaryDerivativeMartingale d hd n) := by
  classical
  unfold criticalDaryDerivativeMartingale
  apply Measurable.neg
  have hm : Measurable (fun ω : ReproductionField => ∑' u : Address,
      (↑(generation (tree ω) n) : Set Address).indicator (fun u => position 0 ω u *
        Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) u) := by
    apply Measurable.tsum
    intro u
    apply Measurable.indicator
    · exact (measurable_position 0 u).mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_position 0 u)))
    · exact (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
  convert hm using 1
  funext ω
  rw [sum_eq_tsum_indicator]

/-- The totalized critical `d`-ary derivative-martingale limit is measurable. -/
theorem measurable_criticalDaryDerivativeMartingaleLimit (d : ℕ) (hd : 2 ≤ d) :
    Measurable (criticalDaryDerivativeMartingaleLimit d hd) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (measurable_criticalDaryDerivativeMartingale d hd n).stronglyMeasurable

/-- On the transform domain, the logarithmic intensity has derivative
`1 / (1 - t) - 1 / (λ + t)`, with `λ = sharedShiftCriticalRate d`. The `_hd` hypothesis fixes the
critical probabilistic domain `2 ≤ d` and supplies the rate positivity used in this proof; the
displayed formula also holds at `d = 1`, where `λ = 1`. -/
@[nolint unusedArguments]
theorem hasDerivAt_sharedShiftPsi_criticalDary (d : ℕ) (_hd : 2 ≤ d) {t : ℝ}
    (ht : -sharedShiftCriticalRate d < t ∧ t < 1) :
    HasDerivAt (sharedShiftPsi d (sharedShiftCriticalRate d))
      (1 / (1 - t) - 1 / (sharedShiftCriticalRate d + t)) t := by
  have hd1 : 1 < ((d : ℝ≥0∞)).toReal := by
    rw [ENNReal.toReal_natCast]
    exact_mod_cast (show 1 < d by omega)
  have hlam := sharedShiftCriticalRate_pos hd1
  have h₁ : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
  have h₂ : sharedShiftCriticalRate d + t ≠ 0 := by linarith [ht.1]
  have hq := ((hasDerivAt_const t (sharedShiftCriticalRate d)).div
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul
      ((hasDerivAt_const t (sharedShiftCriticalRate d)).add (hasDerivAt_id t)))
    (mul_ne_zero h₁ h₂)).log (div_ne_zero hlam.ne' (mul_ne_zero h₁ h₂))
  have h := (hasDerivAt_const t (Real.log (d : ℝ))).add hq
  simp only [Pi.add_apply, Pi.sub_apply, id_eq, zero_mul, zero_sub, zero_add, mul_one] at h
  unfold sharedShiftPsi
  simp only [ENNReal.toReal_natCast]
  convert h using 1
  · funext y
    rfl
  · have h₃ : sharedShiftCriticalRate d - sharedShiftCriticalRate d * t + t - t ^ 2 ≠ 0 := by
      rw [show sharedShiftCriticalRate d - sharedShiftCriticalRate d * t + t - t ^ 2 =
        (1 - t) * (sharedShiftCriticalRate d + t) by ring]
      exact mul_ne_zero h₁ h₂
    simp only [Pi.mul_apply, Pi.div_apply, Pi.add_apply, Pi.sub_apply, id_eq]
    field_simp [hlam.ne', h₁, h₂, h₃]
    ring

/-! ## Biggins--Kyprianou proofs -/

private theorem criticalDaryDerivative_limit_of_truncated (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun n : ℕ => criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  have hnext : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd), ∀ a : ℕ,
      ∃ l, Tendsto (fun n => upperTruncated d ((a + 1 : ℕ) : ℝ) n ω) atTop (𝓝 l) :=
    ae_all_iff.mpr fun a => ae_upperTruncated_converges hd (Nat.cast_pos.mpr (Nat.succ_pos a))
  filter_upwards [tilted_additive_zero_and_upper_bound hd, hnext] with ω ⟨hW, a, ha⟩ hH
  obtain ⟨l, hl⟩ := hH a
  have hcap (u : Address) (hu : Present (tree ω) u) : position 0 ω u < ((a + 1 : ℕ) : ℝ) :=
    (ha u hu).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self a))
  have hD : Tendsto (fun n : ℕ => criticalDaryDerivativeMartingale d hd n ω) atTop
      (𝓝 (l / (1 - sharedShiftCriticalTilt d))) :=
    tendsto_of_truncated hd hcap hW hl
  simpa only [criticalDaryDerivativeMartingaleLimit, hD.limUnder_eq] using hD

private theorem criticalDaryDerivative_limit_not_integrable (d : ℕ) (hd : 2 ≤ d) :
    ¬Integrable (criticalDaryDerivativeMartingaleLimit d hd)
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  let μ := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  let c := 1 - sharedShiftCriticalTilt d
  have hc : 0 < c := laplaceRate_pos hd
  have hD := criticalDaryDerivative_limit_of_truncated d hd
  intro hInt
  obtain ⟨a, ha⟩ := exists_nat_gt (max 0 (∫ ω, criticalDaryDerivativeMartingaleLimit d hd ω ∂μ))
  have haPos : 0 < a := Nat.cast_pos.mp ((le_max_left _ _).trans_lt ha)
  obtain ⟨Y, hYi, hY, hMean⟩ := upperTruncated_limit_mean hd (Nat.cast_pos.mpr haPos)
  have hdom : Y ≤ᵐ[μ] fun ω => c * criticalDaryDerivativeMartingaleLimit d hd ω := by
    filter_upwards [hY, hD, tilted_additive_zero_and_upper_bound hd]
      with ω ht hω ⟨hW, _⟩
    have hr := ((tendsto_const_nhds (x := barrierRenewal d a)).mul hW).add
      ((tendsto_const_nhds (x := c)).mul hω)
    have hr' : Tendsto (fun n => barrierRenewal d a *
        (∑ u ∈ generation (tree ω) n, Real.exp (sharedShiftCriticalTilt d * position 0 ω u)) +
        c * criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (c * criticalDaryDerivativeMartingaleLimit d hd ω)) := by
      simpa only [mul_zero, zero_add] using hr
    apply le_of_tendsto_of_tendsto ht hr'
    filter_upwards [eventually_endpoints_nonpos hd hW] with n hn
    exact upperTruncated_le_of_endpoints hd a n ω fun u hu =>
      (hn u hu).trans (Nat.cast_nonneg a)
  have hle := integral_mono_ae hYi (hInt.const_mul c) hdom
  rw [hMean, integral_const_mul] at hle
  have hlt := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt ha) hc
  change 1 + c * (a : ℝ) ≤ c * ∫ ω, criticalDaryDerivativeMartingaleLimit d hd ω ∂μ at hle
  linarith

private theorem criticalDaryDerivative_sum_derivative_cons (d : ℕ) (hd : 2 ≤ d) (ω : ReproductionField)
    (j n : ℕ) :
    -(∑ u ∈ generation (tree (subfield ω j)) n,
      position 0 ω (j :: u) * Real.exp (sharedShiftCriticalTilt d * position 0 ω (j :: u))) =
    Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)) *
      (criticalDaryDerivativeMartingale d hd n (subfield ω j) -
        (ω []).2 (j - 1) * ∑ u ∈ generation (tree (subfield ω j)) n,
          Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) := by
  rw [criticalDaryDerivativeMartingale, sub_eq_add_neg, ← neg_add, mul_neg, neg_inj]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hp : position 0 ω (j :: u) =
      (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
    simp [position_eq_add_sum_increments]
  rw [hp, mul_add, Real.exp_add]
  ring

private theorem criticalDaryDerivative_ae_limit_smoothing (d : ℕ) (hd : 2 ≤ d)
    (hD : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω))) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      criticalDaryDerivativeMartingaleLimit d hd ω =
        ∑ i : Fin d, Real.exp (sharedShiftCriticalTilt d * (ω []).2 i) *
          criticalDaryDerivativeMartingaleLimit d hd (subfield ω (i.val + 1)) := by
  have hsub (j : ℕ) :
      ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
        Tendsto (fun n => criticalDaryDerivativeMartingale d hd n (subfield ω j)) atTop
          (𝓝 (criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))) ∧
        Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
          Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) atTop (𝓝 0) := by
    have h : ∀ᵐ ζ ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).map (fun ω => subfield ω j),
        Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ζ) atTop
          (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ζ)) ∧
        Tendsto (fun n => ∑ u ∈ generation (tree ζ) n,
          Real.exp (sharedShiftCriticalTilt d * position 0 ζ u)) atTop (𝓝 0) := by
      rw [fieldLaw_map_subfield]
      exact hD.and ((tilted_additive_zero_and_upper_bound hd).mono fun _ h => h.1)
    exact ae_of_ae_map (measurable_subfield j).aemeasurable h
  filter_upwards [hD, ae_all_iff.mpr hsub, ae_count hd] with ω hω hj hb
  apply tendsto_nhds_unique (hω.comp (tendsto_add_atTop_nat 1))
  have hlocal (j : ℕ)
      (hdj : Tendsto (fun n => criticalDaryDerivativeMartingale d hd n (subfield ω j)) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))))
      (hw : Tendsto (fun n => ∑ u ∈ generation (tree (subfield ω j)) n,
        Real.exp (sharedShiftCriticalTilt d * position 0 (subfield ω j) u)) atTop (𝓝 0)) :
      Tendsto (fun n => -(∑ u ∈ generation (tree (subfield ω j)) n,
        position 0 ω (j :: u) * Real.exp (sharedShiftCriticalTilt d * position 0 ω (j :: u))))
        atTop (𝓝 (Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)) *
          criticalDaryDerivativeMartingaleLimit d hd (subfield ω j))) := by
    simp_rw [criticalDaryDerivative_sum_derivative_cons d hd]
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := Real.exp (sharedShiftCriticalTilt d * (ω []).2 (j - 1)))).mul
        (hdj.sub ((tendsto_const_nhds (x := (ω []).2 (j - 1))).mul hw))
  have heq (n : ℕ) : criticalDaryDerivativeMartingale d hd (n + 1) ω =
      ∑ i : Fin d, -(∑ u ∈ generation (tree (subfield ω (i.val + 1))) n,
        position 0 ω ((i.val + 1) :: u) *
          Real.exp (sharedShiftCriticalTilt d * position 0 ω ((i.val + 1) :: u))) := by
    rw [criticalDaryDerivativeMartingale, sum_succ (hb []) n, ← Finset.sum_neg_distrib]
  have hlim := tendsto_finsetSum Finset.univ fun (i : Fin d) _ =>
    hlocal (i.val + 1) (hj (i.val + 1)).1 (hj (i.val + 1)).2
  simpa only [Function.comp_def, heq, Nat.add_sub_cancel] using hlim

private theorem criticalDaryDerivative_ae_limit_nonneg (d : ℕ) (hd : 2 ≤ d)
    (hD : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω))) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      0 ≤ criticalDaryDerivativeMartingaleLimit d hd ω := by
  filter_upwards [hD, tilted_additive_zero_and_upper_bound hd] with ω hω ⟨hW, _⟩
  apply ge_of_tendsto hω
  filter_upwards [eventually_endpoints_nonpos hd hW] with n hn
  exact neg_nonneg.mpr <| Finset.sum_nonpos fun u hu =>
    mul_nonpos_of_nonpos_of_nonneg (hn u hu) (Real.exp_pos _).le

private theorem criticalDaryDerivative_limit_pos_of_converges (d : ℕ) (hd : 2 ≤ d)
    (hD : ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun n => criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)))
    (hI : ¬Integrable (criticalDaryDerivativeMartingaleLimit d hd)
      (fieldLaw (sharedShiftCriticalDaryLaw d hd))) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      0 < criticalDaryDerivativeMartingaleLimit d hd ω := by
  let μ := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  let Z : Set ReproductionField := {ω | criticalDaryDerivativeMartingaleLimit d hd ω = 0}
  have hZ : MeasurableSet Z :=
    measurable_criticalDaryDerivativeMartingaleLimit d hd (measurableSet_singleton 0)
  have hn := criticalDaryDerivative_ae_limit_nonneg d hd hD
  have hchild (j : ℕ) :
      ∀ᵐ ω ∂μ, 0 ≤ criticalDaryDerivativeMartingaleLimit d hd (subfield ω j) := by
    have hm : ∀ᵐ η ∂μ.map (fun ω => subfield ω j),
        0 ≤ criticalDaryDerivativeMartingaleLimit d hd η := by
      simpa only [μ, fieldLaw_map_subfield] using hn
    exact ae_of_ae_map (measurable_subfield j).aemeasurable hm
  let G : ReproductionField → Reproduction × (Fin d → ReproductionField) :=
    fun ω => (ω [], fun i => subfield ω (i.val + 1))
  let A : Set (Reproduction × (Fin d → ReproductionField)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => Z)
  have hA : MeasurableSet A := MeasurableSet.univ.prod (MeasurableSet.univ_pi fun _ => hZ)
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hrestrict : μ.restrict {ω | (ω []).1 = d} = μ :=
    Measure.restrict_eq_self_of_ae_mem ((ae_count hd).mono fun _ h => h [])
  have hrestrictL : (sharedShiftCriticalDaryLaw d hd).restrict {r | r.1 = d} =
      sharedShiftCriticalDaryLaw d hd :=
    Measure.restrict_eq_self_of_ae_mem (ae_litter hd)
  have hjoint : μ.map G =
      (sharedShiftCriticalDaryLaw d hd).prod (Measure.pi fun _ : Fin d => μ) := by
    simpa only [μ, G, hrestrict, hrestrictL] using
      fieldLaw_restrict_root (sharedShiftCriticalDaryLaw d hd) d
  have he : Z =ᵐ[μ] G ⁻¹' A := by
    filter_upwards [criticalDaryDerivative_ae_limit_smoothing d hd hD, ae_all_iff.mpr hchild]
      with ω hs hc
    have ha : ω ∈ G ⁻¹' A ↔
        ∀ i : Fin d, criticalDaryDerivativeMartingaleLimit d hd (subfield ω (i.val + 1)) = 0 := by
      simp [G, A, Z]
    change (criticalDaryDerivativeMartingaleLimit d hd ω = 0) = (ω ∈ G ⁻¹' A)
    rw [hs, ha, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (Real.exp_pos _).le (hc _))]
    simp [Real.exp_ne_zero]
  have hfix : μ Z = μ Z ^ d := by
    conv_lhs => rw [measure_congr he, ← Measure.map_apply hG hA, hjoint]
    change (sharedShiftCriticalDaryLaw d hd).prod (Measure.pi fun _ : Fin d => μ)
      (Set.univ ×ˢ Set.pi Set.univ (fun _ => Z)) = μ Z ^ d
    rw [Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hzero : μ Z = 0 := by
    by_contra hne
    have hle1 : μ Z ≤ 1 := prob_le_one
    have hsq : μ Z * μ Z = μ Z := by
      refine le_antisymm ?_ ?_
      · calc μ Z * μ Z ≤ μ Z * 1 := by gcongr
          _ = μ Z := mul_one _
      · calc μ Z = μ Z ^ d := hfix
          _ ≤ μ Z ^ 2 := pow_le_pow_of_le_one zero_le hle1 hd
          _ = μ Z * μ Z := sq _
    have h1 := (ENNReal.mul_eq_left hne (measure_ne_top μ Z)).mp hsq
    have hae : criticalDaryDerivativeMartingaleLimit d hd =ᵐ[μ] 0 :=
      (mem_ae_iff_prob_eq_one hZ).mpr h1
    exact hI ((integrable_zero _ _ μ).congr hae.symm)
  filter_upwards [hn, measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω hne
  exact lt_of_le_of_ne hω (Ne.symm hne)

/-! ## Biggins--Kyprianou conclusions -/

/-- Almost every critical `d`-ary field has its derivative martingale converging to the totalized
limit; this is the Biggins--Kyprianou conclusion used by AHZ. -/
theorem ae_tendsto_criticalDaryDerivativeMartingale (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      Tendsto (fun n : ℕ => criticalDaryDerivativeMartingale d hd n ω) atTop
        (𝓝 (criticalDaryDerivativeMartingaleLimit d hd ω)) := by
  exact criticalDaryDerivative_limit_of_truncated d hd

/-- The critical `d`-ary derivative-martingale limit is almost surely strictly positive. -/
theorem ae_criticalDaryDerivativeMartingaleLimit_pos (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd),
      0 < criticalDaryDerivativeMartingaleLimit d hd ω := by
  exact criticalDaryDerivative_limit_pos_of_converges d hd (ae_tendsto_criticalDaryDerivativeMartingale d hd)
    (criticalDaryDerivative_limit_not_integrable d hd)

/-- The critical `d`-ary derivative-martingale limit has infinite first moment. -/
theorem criticalDaryDerivativeMartingaleLimit_not_integrable (d : ℕ) (hd : 2 ≤ d) :
    ¬Integrable (criticalDaryDerivativeMartingaleLimit d hd)
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)) := by
  exact criticalDaryDerivative_limit_not_integrable d hd

end BGW.BranchingRandomWalk
