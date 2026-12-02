/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
import BGW.StableTrees.Attraction.Norming
import all BGW.StableTrees.Attraction.QuantileAnalysis
import BGW.Analysis.RegularVariation.Bridges
import BGW.Analysis.StableKernel.Power
import BGW.StableTrees.Attraction.GaussianBranch
import all BGW.Probability.OneLargeJump.LocalBigJumpAuxWindows

/-! Private norming helpers for `NongenericFluctuations`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericFluctuations

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.OneLargeJump
open BGW.Probability.WordStatistics
open BGW.Probability.RandomWalk (mean variance)
open BGW.StableTrees.Attraction

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

private lemma direct_summable_sq_of_memLp
    (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) :
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * μ.real {k}) := by
  have hi := hvar.integrable_sq
  rw [← Measure.sum_smul_dirac μ] at hi
  have hs := hi.summable_of_dirac
  simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg _), Measure.real, mul_comm] using hs

/-
private lemma direct_memLp_of_increment_sq
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ)) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ := by
  rw [incrementLaw, integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    at hsq
  have hm : MemLp (fun k : ℕ => (((k : ℤ) - 1 : ℤ) : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  convert hm.add (memLp_const (1 : ℝ)) using 1
  funext k
  simp only [Pi.add_apply]
  push_cast
  ring
-/

private lemma direct_two_le_of_memLp (h : IsNongenericLaw μ θ L)
    (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) : 2 ≤ θ := by
  by_contra hn
  have hlt : θ < 2 := lt_of_not_ge hn
  have hs := direct_summable_sq_of_memLp hvar
  have hgrow := (SlowVariation.slow_rpow_mul_tendsto_atTop h.measurable
    (fun x hx => h.nonneg x hx.le) h.slowlyVarying
    (show 0 < (2 - θ) / 2 by linarith)).comp tendsto_natCast_atTop_atTop
  have hdiv : ¬ Summable (fun k : ℕ => (k : ℝ) ^ (-θ / 2)) := by
    intro hsum
    have := Real.summable_nat_rpow.mp hsum
    linarith
  apply hdiv
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [hgrow.eventually_ge_atTop 1, eventually_gt_atTop 0] with k hk hk0
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hbound : (k : ℝ) ^ (-θ / 2) ≤ (k : ℝ) ^ 2 * μ.real {k} := by
    have he : (k : ℝ) ^ 2 / (k : ℝ) ^ (1 + θ) = (k : ℝ) ^ (1 - θ) := by
      rw [← Real.rpow_two, ← Real.rpow_sub hkR]
      congr 1
      ring
    calc
      (k : ℝ) ^ (-θ / 2) = (k : ℝ) ^ (-θ / 2) * 1 := by ring
      _ ≤ (k : ℝ) ^ (-θ / 2) * ((k : ℝ) ^ ((2 - θ) / 2) * L k) :=
        mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hkR.le _)
      _ = (k : ℝ) ^ (1 - θ) * L k := by
        rw [← mul_assoc, ← Real.rpow_add hkR]
        congr 2
        ring
      _ = (k : ℝ) ^ 2 * (L k / (k : ℝ) ^ (1 + θ)) := by rw [← he]; ring
      _ = (k : ℝ) ^ 2 * μ.real {k} := by rw [h.atom k (by omega)]
  have hnonneg : 0 ≤ (k : ℝ) ^ 2 * μ.real {k} := by positivity
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hkR.le _),
    Real.norm_of_nonneg hnonneg] using hbound

/-
private lemma direct_integrable_positive_rpow_of_local (ν : Measure ℤ)
    {s p : ℝ} {L : ℝ → ℝ} (hp : 0 < p) (hps : p + 1 < s)
    (hL : ∀ x : ℝ, 0 < x → 0 < L x) (hmeas : Measurable L) (hslow : SlowlyVarying L)
    (hlocal : Tendsto (fun k : ℕ => ν.real {(k : ℤ)} / (L k / (k : ℝ) ^ s)) atTop (𝓝 1)) :
    Integrable (fun z : ℤ => (max (z : ℝ) 0) ^ p) ν := by
  let r := (1 + s - p) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hgap : 0 < s - (p + r) := by dsimp [r]; linarith
  have hl := (SlowVariation.slow_rpow_neg_mul_tendsto_zero hmeas
    (fun x hx => (hL x hx).le) hslow hgap).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => 2 * ((k : ℝ) ^ (p + r - s) * L k)) atTop (𝓝 0) := by
    simpa only [neg_sub, Function.comp_def, mul_zero] using hl.const_mul (2 : ℝ)
  have hbound : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ (p + r) * ν.real {(k : ℤ)} ≤ 2 * ((k : ℝ) ^ (p + r - s) * L k) := by
    filter_upwards [eventually_gt_atTop 0,
      hlocal.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with k hk he
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hbase : 0 < L k / (k : ℝ) ^ s := div_pos (hL _ hk') (Real.rpow_pos_of_pos hk' _)
    have hatom : ν.real {(k : ℤ)} ≤ 2 * (L k / (k : ℝ) ^ s) :=
      (div_le_iff₀ hbase).mp he.2.le
    have heq : (k : ℝ) ^ (p + r) * (L k / (k : ℝ) ^ s) =
        (k : ℝ) ^ (p + r - s) * L k := by
      rw [Real.rpow_sub hk']
      ring
    have hmul := mul_le_mul_of_nonneg_left hatom (Real.rpow_nonneg hk'.le (p + r))
    rw [show (k : ℝ) ^ (p + r) * (2 * (L k / (k : ℝ) ^ s)) =
      2 * ((k : ℝ) ^ (p + r) * (L k / (k : ℝ) ^ s)) by ring, heq] at hmul
    exact hmul
  have hnat : Summable (fun k : ℕ => ν.real {(k : ℤ)} * (max (k : ℝ) 0) ^ p) := by
    apply (Real.summable_nat_rpow.mpr (show -r < -1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [hbound, hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0]
      with k he hb hk
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    rw [max_eq_left hk'.le, Real.norm_of_nonneg (by positivity), Real.rpow_neg hk'.le]
    rw [← mul_one ((k : ℝ) ^ r)⁻¹, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hk' r)]
    rw [← mul_assoc, mul_comm ((k : ℝ) ^ r) (ν.real _), mul_assoc, ← Real.rpow_add hk']
    simpa only [mul_comm, add_comm p r] using he.trans hb
  have hneg : Summable (fun k : ℕ => ν.real {(-(k : ℤ))} * (max (-(k : ℝ)) 0) ^ p) := by
    apply (summable_zero : Summable (fun _ : ℕ => (0 : ℝ))).congr
    intro k
    rw [max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg k)), Real.zero_rpow hp.ne', mul_zero]
  have hint : Summable (fun z : ℤ => ν.real {z} * (max (z : ℝ) 0) ^ p) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro hnat hneg
  have hi : IntegrableOn (fun z : ℤ => (max (z : ℝ) 0) ^ p) (⋃ z : ℤ, {z}) ν := by
    apply integrableOn_iUnion_of_summable_integral_norm (s := fun z : ℤ => {z})
    · intro z
      simp
    · convert hint using 1
      ext z
      simp only [integral_singleton, measureReal_def, smul_eq_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  rw [show (⋃ z : ℤ, {z}) = Set.univ by ext; simp, integrableOn_univ] at hi
  exact hi
-/

private lemma direct_memLp_of_two_lt (h : IsNongenericLaw μ θ L) (hθ : 2 < θ) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ := by
  have hlim := (SlowVariation.slow_rpow_neg_mul_tendsto_zero h.measurable
    (fun x hx => h.nonneg x hx.le) h.slowlyVarying
    (show 0 < (θ - 2) / 2 by linarith)).comp tendsto_natCast_atTop_atTop
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 2 * μ.real {k}) := by
    apply (Real.summable_nat_rpow.mpr (show -θ / 2 < -1 by linarith)).of_norm_bounded_eventually_nat
    filter_upwards [hlim.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with k hk hk0
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk0
    have he : (k : ℝ) ^ 2 / (k : ℝ) ^ (1 + θ) = (k : ℝ) ^ (1 - θ) := by
      rw [← Real.rpow_two, ← Real.rpow_sub hkR]
      congr 1
      ring
    have hbound : (k : ℝ) ^ 2 * μ.real {k} ≤ (k : ℝ) ^ (-θ / 2) := by
      calc
        (k : ℝ) ^ 2 * μ.real {k} = (k : ℝ) ^ 2 * (L k / (k : ℝ) ^ (1 + θ)) := by
          rw [h.atom k (by omega)]
        _ = (k : ℝ) ^ (-θ / 2) * ((k : ℝ) ^ (-((θ - 2) / 2)) * L k) := by
          rw [← mul_assoc, ← Real.rpow_add hkR]
          rw [show -θ / 2 + -((θ - 2) / 2) = 1 - θ by ring, ← he]
          ring
        _ ≤ (k : ℝ) ^ (-θ / 2) * 1 :=
          mul_le_mul_of_nonneg_left (show (k : ℝ) ^ (-((θ - 2) / 2)) * L k ≤ 1 by
            simpa only [Function.comp_apply] using hk)
            (Real.rpow_nonneg hkR.le _)
        _ = (k : ℝ) ^ (-θ / 2) := by ring
    have hnonneg : 0 ≤ (k : ℝ) ^ 2 * μ.real {k} := by positivity
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hkR.le _),
      Real.norm_of_nonneg hnonneg] using hbound
  apply (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2
  have hint : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  have hfi := hint.hasFiniteIntegral
  unfold HasFiniteIntegral at hfi
  rw [lintegral_countable'] at hfi
  have hfinite (k : ℕ) (hk : k ≠ 0) : μ {k} < ⊤ := by
    have hterm := ENNReal.ne_top_of_tsum_ne_top hfi.ne k
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop] at hterm
    simp [hk] at hterm
  rw [← integrableOn_univ, show (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} by ext; simp]
  apply integrableOn_iUnion_of_summable_integral_norm (s := fun k : ℕ => {k})
  · intro k
    by_cases hk : k = 0
    · subst k
      simp
    · simp [hfinite k hk]
  · convert hs using 1
    ext k
    simp only [integral_singleton, measureReal_def, smul_eq_mul,
      Real.norm_of_nonneg (sq_nonneg _)]
    ring

private lemma increment_sq_of_memLp [IsProbabilityMeasure μ]
    (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) :
    Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ) := by
  have hm : MemLp (fun k : ℕ => (k : ℝ) - 1) 2 μ :=
    hvar.sub (memLp_const (1 : ℝ))
  rw [incrementLaw, integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  convert hm.integrable_sq using 1
  funext k
  simp only [Function.comp_apply]
  push_cast
  ring

private lemma memLp_of_increment_sq [IsProbabilityMeasure μ]
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ)) :
    MemLp (fun k : ℕ => (k : ℝ)) 2 μ := by
  rw [incrementLaw, integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
    at hsq
  have hm : MemLp (fun k : ℕ => (((k : ℤ) - 1 : ℤ) : ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  convert hm.add (memLp_const (1 : ℝ)) using 1
  funext k
  simp only [Pi.add_apply]
  push_cast
  ring

private lemma increment_mean [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    ∫ z, (z : ℝ) ∂incrementLaw μ = -γ := by
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hintNat : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact lt_irrefl 0 hp
  rw [incrementLaw, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [integral_sub hintNat (integrable_const 1), integral_const, probReal_univ, hγ]
  simp only [smul_eq_mul, one_mul]
  ring

private lemma two_le_of_increment_sq [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ)) : 2 ≤ θ := by
  by_contra hn
  have hlt : θ < 2 := lt_of_not_ge hn
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hatt := CanonicalAttraction.isStableAttracted_of_regVary_tail hL'.skipFree hL'.integrable
    h.one_lt hlt hL'.tail_isRegVaryAtTop
  exact DomainCriterion.not_integrable_sq_of_index_lt_two hatt hL'.integrable hlt hsq

private lemma increment_sq_of_two_lt [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hθ : 2 < θ) : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ) := by
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hi := integrable_positive_rpow_of_local (incrementLaw μ) (by norm_num : (0 : ℝ) < 2)
    (by linarith : 2 + 1 < 1 + θ) hL'.pos hL'.measurable hL'.slowlyVarying hL'.local_asymp
  have hae : ∀ᵐ z : ℤ ∂incrementLaw μ, ¬ z < -1 := by
    rw [ae_iff]
    simpa using hL'.skipFree
  have hp : MemLp (fun z : ℤ => max (z : ℝ) 0) 2 (incrementLaw μ) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    simpa only [Real.rpow_two] using hi
  have hn : MemLp (fun z : ℤ => min (z : ℝ) 0) 2 (incrementLaw μ) := by
    apply MemLp.mono (memLp_const (1 : ℝ)) (by fun_prop)
    filter_upwards [hae] with z hz
    have hz' : -1 ≤ z := le_of_not_gt hz
    by_cases hz0 : 0 ≤ z
    · have hzR : (0 : ℝ) ≤ z := by exact_mod_cast hz0
      simp [min_eq_right hzR]
    · have hz1 : z = -1 := by omega
      subst z
      norm_num
  convert (hp.add hn).integrable_sq using 1
  funext z
  congr 1
  simpa only [Pi.add_apply, add_zero] using (max_add_min (z : ℝ) 0).symm

private lemma walk_variance (ν : Measure ℤ) :
    variance ν = ProbabilityTheory.variance (fun z : ℤ => (z : ℝ)) ν := by
  rw [BGW.Probability.RandomWalk.variance, ProbabilityTheory.variance_eq_integral]
  · rfl
  · exact (measurable_of_countable _).aemeasurable

private lemma variance_pos [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ)) :
    0 < variance (incrementLaw μ) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  rw [walk_variance]
  have hm := increment_mean h hγ
  have hmem : MemLp (fun z : ℤ => (z : ℝ)) 2 (incrementLaw μ) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hsq
  apply lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _)
  intro hv
  have hae := ae_eq_integral_of_variance_eq_zero hmem hv.symm
  obtain ⟨z, hz⟩ := hae.exists
  have hz' : (z : ℝ) = -γ := by simpa [hm] using hz
  have hg0 : 0 < γ := by have := h.mean_lt_one; rw [hγ] at this; linarith
  have hg1 : γ < 1 := by have := h.mean_pos; rw [hγ] at this; linarith
  have : -1 < (z : ℝ) ∧ (z : ℝ) < 0 := by rw [hz']; constructor <;> linarith
  have hi : -1 < z ∧ z < 0 := by exact_mod_cast this
  omega

private lemma canonical [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    IsStableAttracted (incrementLaw μ) (min θ 2) (-γ)
      (norming (incrementLaw μ) (min θ 2)) := by
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  have hm : mean (incrementLaw μ) = -γ := increment_mean h hγ
  by_cases hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (incrementLaw μ)
  · have hθ := two_le_of_increment_sq h hsq
    have ha := CanonicalAttraction.isStableAttracted_of_finiteVariance hL'.integrable hsq
      (variance_pos h hγ hsq)
    simpa [min_eq_right hθ, hm] using ha
  · have hle : θ ≤ 2 := by
      by_contra hn
      exact hsq (increment_sq_of_two_lt h (lt_of_not_ge hn))
    rcases lt_or_eq_of_le hle with hlt | heq
    · have ha := CanonicalAttraction.isStableAttracted_of_regVary_tail hL'.skipFree
        hL'.integrable h.one_lt hlt hL'.tail_isRegVaryAtTop
      simpa [min_eq_left hlt.le, hm] using ha
    · subst θ
      obtain ⟨hK, hKinf⟩ := GaussianBranch.truncSecondMoment_slowlyVarying_of_regVary
        (incrementLaw μ) hL'.skipFree hsq hL'.tail_isRegVaryAtTop
      have ha := CanonicalAttraction.isStableAttracted_of_slowlyVarying_moment hL'.skipFree
        hL'.integrable hK hKinf
      simpa [hm] using ha

private lemma variance_increment [IsProbabilityMeasure μ] :
    variance (incrementLaw μ) = variance (fun k : ℕ => (k : ℝ)) μ := by
  rw [walk_variance, incrementLaw,
    variance_map (by fun_prop) (measurable_of_countable _).aemeasurable]
  simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using
    variance_sub_const (μ := μ) (X := fun k : ℕ => (k : ℝ))
      (measurable_of_countable _).aestronglyMeasurable 1

private lemma finite [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hvar : MemLp (fun k : ℕ => (k : ℝ)) 2 μ) :
    IsStableAttracted (incrementLaw μ) (min θ 2) (-γ) (fun n : ℕ =>
      Real.sqrt (variance (fun k : ℕ => (k : ℝ)) μ) * Real.sqrt ((n : ℝ) / 2)) := by
  have hsq := increment_sq_of_memLp hvar
  have hθ := two_le_of_increment_sq h hsq
  have ha := canonical h hγ
  rw [min_eq_right hθ] at ha
  have heq : norming (incrementLaw μ) 2 = fun n : ℕ =>
      Real.sqrt (variance (fun k : ℕ => (k : ℝ)) μ) * Real.sqrt ((n : ℝ) / 2) := by
    funext n
    rw [norming_of_integrable_sq hsq, variance_increment]
  rw [heq] at ha
  simpa only [min_eq_right hθ] using ha

private lemma floor_extension [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) :
    ∃ L' : ℝ → ℝ, Measurable L' ∧ SlowlyVarying L' ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ L' x) ∧ (∀ᶠ x : ℝ in atTop, 0 < L' x) ∧
      ∀ n : ℕ, 1 ≤ n → norming (incrementLaw μ) (min θ 2) n =
        L' n * (n : ℝ) ^ (1 / min θ 2) := by
  let γ : ℝ := 1 - ∫ k, (k : ℝ) ∂μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ := by dsimp [γ]; ring
  have ha := canonical h hγ
  have hm : mean (incrementLaw μ) = -γ := increment_mean h hγ
  rw [← hm] at ha
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  have hint := hL'.integrable
  obtain ⟨-, hslow⟩ := Norming.locallimit_ii (incrementLaw μ) hL'.skipFree hint
    ⟨_, ha⟩
  refine ⟨fun x => norming (incrementLaw μ) (min θ 2) ⌊x⌋₊ / x ^ (1 / min θ 2),
    measurable_floor_ratio _ _, hslow, ?_, ?_, ?_⟩
  · intro x hx
    apply div_nonneg _ (Real.rpow_nonneg hx _)
    unfold norming
    split_ifs with hsq hlt
    · positivity
    · have hG := BGW.Analysis.StableKernel.Gamma_neg_pos ha.alpha_mem.1 hlt
      have hrec : Real.Gamma (1 - min θ 2) = -min θ 2 * Real.Gamma (-min θ 2) := by
        have hh := Real.Gamma_add_one (s := -min θ 2) (by linarith [ha.alpha_mem.1])
        convert hh using 1
        ring
      have hbase : 0 ≤ -Real.Gamma (1 - min θ 2) := by
        rw [hrec]
        nlinarith [ha.alpha_mem.1]
      apply mul_nonneg (Real.rpow_nonneg hbase _)
      by_cases hn0 : ⌊x⌋₊ = 0
      · rw [hn0, QuantileAnalysis.tailQuantile_zero hL'.skipFree hsq]
      · exact QuantileAnalysis.tailQuantile_nonneg (Nat.pos_of_ne_zero hn0)
    · positivity
  · obtain ⟨N, hN⟩ := ha.pos
    filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually_ge_atTop N,
      eventually_gt_atTop (0 : ℝ)] with x hxN hx
    exact div_pos (hN _ hxN) (Real.rpow_pos_of_pos hx _)
  · intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    simp only [Nat.floor_natCast]
    field_simp [Real.rpow_pos_of_pos hn0 (1 / min θ 2)]

end

end BGW.LocallyFinite.NongenericFluctuations
