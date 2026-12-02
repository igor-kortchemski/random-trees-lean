/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Limit
public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Analysis.RegularVariation.SlowVariation

import BGW.StableTrees.IndexOne.ArmendarizLoulakisAux
import BGW.StableTrees.IndexOne.ArmendarizLoulakisAux2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Index-one Cauchy adapters for Armendáriz–Loulakis

Specializes local-mass, integrated-tail, centering, and normalized-sum estimates for integer
step laws to the scale required by the generic Armendáriz–Loulakis criterion.

The public import of `BGW.Probability.OneLargeJump.ArmendarizLoulakis` is not used by the proofs
here. It is kept deliberately: the adapters below are stated to be fed into that criterion
(`al_criterion`), and importing this module must give clients the criterion as well.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter
open scoped BigOperators Topology
open ArmendarizLoulakisAux ArmendarizLoulakisAux2

noncomputable section

/-- The real law obtained by casting the integer steps and adding a fixed translation `γ`.
For an increment law `X` this is the law of `X + γ`; its body reuses measure pushforward, not a
new walk. -/
noncomputable def translatedStepLaw (ν : Measure ℤ) (γ : ℝ) : Measure ℝ :=
  ν.map (fun z : ℤ => (z : ℝ) + γ)

/-- A translated probability step law is a probability measure. -/
instance isProbabilityMeasure_translatedStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) : IsProbabilityMeasure (translatedStepLaw ν γ) := by
  unfold translatedStepLaw
  infer_instance

/-- The real-argument integrated tail `∑ k ≥ ⌊x⌋₊ L(k)/k`.
Real division totalizes the zero-index term to zero. -/
noncomputable def indexOneIntegratedTail (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, L (⌊x⌋₊ + j) / ((⌊x⌋₊ + j : ℕ) : ℝ)

/-- The Armendáriz–Loulakis scale `c_n = n ℓ*(a_n)`, where `ℓ*` is the integrated tail
`indexOneIntegratedTail L`, parameterized by the local model `L` and the norming `a`.
Quotients by `cauchyALScale` use Lean's `x/0 = 0`; this is never exercised asymptotically, since
`cauchyALScale_pos` gives `0 < cauchyALScale L a n` eventually, and `hsum` follows from
`IsIndexOneStepLaw.summable_localModel` under the local hypothesis. All limits below are therefore
unaffected by the junk value. -/
noncomputable def cauchyALScale (L : ℝ → ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * indexOneIntegratedTail L (a n)

private theorem integratedTail_pos {L : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → 0 < L x) (hsum : Summable (fun k : ℕ => L k / (k : ℝ)))
    (x : ℝ) : 0 < indexOneIntegratedTail L x := by
  unfold indexOneIntegratedTail
  have hs : Summable (fun j : ℕ => L (⌊x⌋₊ + j) / ((⌊x⌋₊ + j : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, add_comm] using (summable_nat_add_iff ⌊x⌋₊).2 hsum
  refine hs.tsum_pos (fun j => ?_) 1 ?_
  · by_cases hj : ⌊x⌋₊ + j = 0
    · simp [hj]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hj)).le
        (Nat.cast_nonneg _)
  · have hk : (0 : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ (by positivity)) hk

private theorem integratedTail_tendsto_zero {L : ℝ → ℝ}
    {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop) :
    Tendsto (fun n => indexOneIntegratedTail L (a n)) atTop (𝓝 0) := by
  have hfloor : Tendsto (fun n => ⌊a n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp haTop
  have htail := (tendsto_sum_nat_add (fun k : ℕ => L k / (k : ℝ))).comp hfloor
  simpa only [Function.comp_def, indexOneIntegratedTail, Nat.cast_add, add_comm] using htail

/-- The local step-mass asymptotic and finite first moment imply summability of `L(k)/k`. -/
theorem IsIndexOneStepLaw.summable_localModel
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) :
    Summable (fun k : ℕ => L k / (k : ℝ)) := by
  have hi := hν.integrable
  rw [← Measure.sum_smul_dirac ν] at hi
  have hsZ : Summable (fun z : ℤ => ν.real {z} * ‖(z : ℝ)‖) :=
    (integrable_sum_dirac_iff (fun z => measure_ne_top ν {z})).1 hi
  have hsN : Summable (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | z = (n : ℤ)}) := by
    have hcomp := hsZ.comp_injective Int.ofNat_injective
    apply hcomp.congr
    intro n
    simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast, Real.norm_natCast]
    rw [show ({(n : ℤ)} : Set ℤ) = {z : ℤ | z = (n : ℤ)} by ext z; simp]
    ring
  have hratio : ∀ᶠ n : ℕ in atTop,
      1 / 2 < ν.real {z : ℤ | z = (n : ℤ)} / (L n / (n : ℝ) ^ 2) :=
    hlocal.eventually (Ioi_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hratio
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (g := fun k : ℕ => L ((k + N : ℕ) : ℝ) / ((k + N : ℕ) : ℝ))
    (f := fun k : ℕ => 2 * (((k + N : ℕ) : ℝ) *
      ν.real {z : ℤ | z = ((k + N : ℕ) : ℤ)})) ?_ ?_ ?_
  · intro k
    let m := k + N
    change 0 ≤ L m / (m : ℝ)
    by_cases hm : m = 0
    · simp [hm]
    · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hm)).le
        (Nat.cast_nonneg _)
  · intro k
    let m := k + N
    have hm : N ≤ m := Nat.le_add_left _ _
    have hmpos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
      have hr := hN m hm
      norm_num [hm0] at hr
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hL : 0 < L m := hpos _ hmR
    have hden : 0 < L m / (m : ℝ) ^ 2 := div_pos hL (by positivity)
    have hr : (1 / 2 : ℝ) * (L m / (m : ℝ) ^ 2) <
        ν.real {z : ℤ | z = (m : ℤ)} := (lt_div_iff₀ hden).1 (hN m hm)
    change L m / (m : ℝ) ≤ 2 * ((m : ℝ) * ν.real {z : ℤ | z = (m : ℤ)})
    rw [div_le_iff₀ hmR]
    calc
      L m = (2 * (m : ℝ) ^ 2) * ((1 / 2 : ℝ) * (L m / (m : ℝ) ^ 2)) := by
        field_simp [hmR.ne']
      _ ≤ (2 * (m : ℝ) ^ 2) * ν.real {z : ℤ | z = (m : ℤ)} :=
        mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ = 2 * ((m : ℝ) * ν.real {z : ℤ | z = (m : ℤ)}) * (m : ℝ) := by ring
  · have hsShift : Summable (fun k : ℕ => ((k + N : ℕ) : ℝ) *
        ν.real {z : ℤ | z = ((k + N : ℕ) : ℤ)}) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) *
        ν.real {z : ℤ | z = (n : ℤ)}) N).2 hsN
    exact hsShift.mul_left 2

/-- The Armendáriz–Loulakis scale `cauchyALScale L a` is eventually positive. -/
theorem cauchyALScale_pos
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ))) (a : ℕ → ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < cauchyALScale L a n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_pos (by exact_mod_cast hn) (integratedTail_pos hpos hsum (a n))

/-- The `hℓc` hypothesis of the Armendáriz–Loulakis criterion at `ℓ_n = εn` and
`c_n = nℓ*(a_n)`: `ℓ_n / c_n → ∞`. The criterion takes it as a hypothesis even though its current
proof does not use it. Consumers with
`hν : IsIndexOneStepLaw ν` derive `haTop` from `IsIndexOneStepLaw.tendsto_scale_atTop`. -/
theorem cauchyAL_hℓc
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hsum : Summable (fun k : ℕ => L k / (k : ℝ)))
    {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (ε * (n : ℝ)) / cauchyALScale L a n)
      atTop atTop := by
  have hzero := integratedTail_tendsto_zero (L := L) haTop
  have hpos' : ∀ᶠ n in atTop, 0 < indexOneIntegratedTail L (a n) :=
    Eventually.of_forall fun n => integratedTail_pos hpos hsum (a n)
  have hwithin : Tendsto (fun n => indexOneIntegratedTail L (a n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hzero, hpos'⟩
  have htop := hwithin.inv_tendsto_nhdsGT_zero.const_mul_atTop hε
  apply htop.congr'
  filter_upwards [eventually_gt_atTop 0, hpos'] with n hn htail
  simp only [Pi.inv_apply]
  unfold cauchyALScale
  field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), htail.ne']

private theorem nat_mul_linear_tail_tendsto_zero {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | δ * (n : ℝ) ≤ (z : ℝ)})
      atTop (𝓝 0) := by
  let s : ℕ → Set ℤ := fun n => {z : ℤ | δ * (n : ℝ) ≤ (z : ℝ)}
  let F : ℕ → ℤ → ℝ := fun n z => (n : ℝ) * (s n).indicator 1 z
  have hmeas : ∀ n, AEStronglyMeasurable (F n) ν := fun n =>
    (measurable_of_countable _).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ z ∂ν, ‖F n z‖ ≤ |(z : ℝ)| / δ := by
    intro n
    filter_upwards [] with z
    by_cases hz : z ∈ s n
    · simp only [F, Set.indicator_of_mem hz, Pi.one_apply, mul_one, norm_natCast]
      have hz' : δ * (n : ℝ) ≤ (z : ℝ) := hz
      have hz0 : 0 ≤ (z : ℝ) := (mul_nonneg hδ.le (Nat.cast_nonneg _)).trans hz'
      rw [abs_of_nonneg hz0, le_div_iff₀ hδ]
      simpa [mul_comm] using hz'
    · simp only [F, Set.indicator_of_notMem hz, mul_zero, norm_zero]
      positivity
  have hlim : ∀ᵐ z ∂ν, Tendsto (fun n => F n z) atTop (𝓝 ((0 : ℤ → ℝ) z)) := by
    filter_upwards [] with z
    have htop : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hδ
    have hev : ∀ᶠ n in atTop, F n z = 0 := by
      filter_upwards [htop.eventually_gt_atTop (z : ℝ)] with n hn
      simp [F, s, Set.indicator_of_notMem, not_le.mpr hn]
    apply tendsto_const_nhds.congr'
    filter_upwards [hev] with n hn
    exact hn.symm
  have hInt := tendsto_integral_of_dominated_convergence
    (fun z : ℤ => |(z : ℝ)| / δ) hmeas (hν.integrable.norm.div_const δ) hbound hlim
  simp only [integral_zero, Pi.zero_apply] at hInt
  apply hInt.congr'
  filter_upwards [] with n
  have hs : MeasurableSet (s n) := MeasurableSet.of_discrete
  simp only [F]
  rw [integral_const_mul, integral_indicator_one hs]


private theorem translatedStepLaw_real (ν : Measure ℤ) (γ : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (translatedStepLaw ν γ).real s = ν.real ((fun z : ℤ => (z : ℝ) + γ) ⁻¹' s) := by
  change ((translatedStepLaw ν γ) s).toReal = (ν _).toReal
  unfold translatedStepLaw
  rw [Measure.map_apply (measurable_of_countable _) hs]


/-- The maximum-tail condition `hmax` of the Armendáriz–Loulakis criterion for a translated
integer law at linear thresholds. Only finite first moment and `c_n/n → 0` are needed. Consumers
with `hν : IsIndexOneStepLaw ν` derive `haTop` from `IsIndexOneStepLaw.tendsto_scale_atTop`.

The hypotheses `_hpos` and `_hsum` are not used by the proof, since the integrated tail tends to
zero without them. They fix `cauchyALScale L a` as the genuine positive scale and keep the
signature uniform with `cauchyAL_hℓc` and `cauchyAL_h32`. -/
@[nolint unusedArguments]
theorem cauchyAL_hmax
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (_hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (_hsum : Summable (fun k : ℕ => L k / (k : ℝ)))
    {a : ℕ → ℝ} (haTop : Tendsto a atTop atTop)
    (γ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ A : ℝ, 0 < A → Tendsto (fun n : ℕ => (n : ℝ) *
      (translatedStepLaw ν γ).real
        (Set.Ioi (ε * (n : ℝ) - A * cauchyALScale L a n))) atTop (𝓝 0) := by
  intro A hA
  have hc : Tendsto (fun n : ℕ => cauchyALScale L a n / (n : ℝ)) atTop (𝓝 0) := by
    have htail : Tendsto (fun n => indexOneIntegratedTail L (a n)) atTop (𝓝 0) :=
      integratedTail_tendsto_zero haTop
    apply htail.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold cauchyALScale
    field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  have hlin := nat_mul_linear_tail_tendsto_zero hν (show 0 < ε / 2 by positivity)
  have hscale : Tendsto (fun n : ℕ => A * cauchyALScale L a n / (n : ℝ)) atTop (𝓝 0) :=
    by simpa only [mul_zero, mul_div_assoc] using hc.const_mul A
  have hev : ∀ᶠ n : ℕ in atTop,
      ε * (n : ℝ) / 2 ≤ ε * (n : ℝ) - A * cauchyALScale L a n - γ := by
    have hev0 := hscale.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
    filter_upwards [hev0, eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (γ * 4 / ε)] with n hn hn0 hnγ
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hnpos] at hn
    have hnγ' : γ < ε * (n : ℝ) / 4 := by
      have hnγ'' := (div_lt_iff₀ hε).1 hnγ
      nlinarith
    nlinarith
  apply squeeze_zero'
    (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
    ?_ hlin
  filter_upwards [hev] with n hn
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [translatedStepLaw_real ν γ measurableSet_Ioi]
  apply measureReal_mono _ (measure_ne_top ν _)
  intro z hz
  change ε / 2 * (n : ℝ) ≤ (z : ℝ)
  change ε * (n : ℝ) - A * cauchyALScale L a n < (z : ℝ) + γ at hz
  linarith

private theorem nonstrictTail_eq_natTail_atoms (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (x : ℝ) (hx : 0 ≤ x) :
    ν.real {z : ℤ | x ≤ (z : ℝ)} =
      ArmendarizLoulakisAux.natTail
        (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)}) ⌈x⌉₊ := by
    have hset : {z : ℤ | x ≤ (z : ℝ)} = {z : ℤ | ((⌈x⌉₊ : ℕ) : ℤ) ≤ z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hz
        have hz0 : 0 ≤ (z : ℝ) := hx.trans hz
        have hzz : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by exact_mod_cast hz0)
        have hznat : x ≤ (z.toNat : ℝ) := by
          rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast hzz]
          exact hz
        have hceil : ⌈x⌉₊ ≤ z.toNat := Nat.ceil_le.2 hznat
        rw [← hzz]
        exact_mod_cast hceil
      · intro hz
        have hxc : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
        exact hxc.trans (by exact_mod_cast hz)
    rw [← setIntegral_one_eq_measureReal]
    rw [hset]
    simpa using setIntegral_int_natTail ν ⌈x⌉₊
      (f := fun _ : ℤ => (1 : ℝ)) (integrable_const (1 : ℝ)).integrableOn

/-- The stable norming is negligible compared with the Armendáriz–Loulakis scale:
`a_n = o(nℓ*(a_n))`. This is a local-mass and Karamata fact, not Berger's theorem. -/
theorem cauchyAL_a_div_scale
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L)
    (hLsv : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => a n / cauchyALScale L a n) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun n => ν.real {z : ℤ | z = (n : ℤ)}
  let q : ℕ → ℝ := fun n => L n / (n : ℝ) ^ 2
  have hsum := hν.summable_localModel hpos hlocal
  have hp : Summable p := by
    have h := summable_int_atoms_norm ν (f := fun _ : ℤ => (1 : ℝ)) (integrable_const 1)
    apply h.comp_injective Int.ofNat_injective |>.congr
    intro n
    simp [p]
  have hq : Summable q := by
    apply Summable.of_nonneg_of_le (g := q) (f := fun k : ℕ => L k / (k : ℝ))
    · intro k
      by_cases hk : k = 0
      · simp [q, hk]
      · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
          (sq_nonneg _)
    · intro k
      by_cases hk : k = 0
      · simp [q, hk]
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
        apply div_le_div_of_nonneg_left (hpos _ hk0).le hk0
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hk)
        nlinarith
    · exact hsum
  have hqpos : ∀ᶠ k in atTop, 0 < q k := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    exact div_pos (hpos _ hk0) (sq_pos_of_pos hk0)
  have hqtail : ∀ r, 0 < natTail q r := by
    intro r
    unfold natTail
    apply (summable_natTail hq r).tsum_pos (fun j => by
      by_cases hk : r + j = 0
      · simp [q, hk]
      · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
          (sq_nonneg _)) 1
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ hk) (sq_pos_of_pos hk)
  have hPQ : Tendsto (fun r => natTail p r / natTail q r) atTop (𝓝 1) := by
    apply tendsto_natTail_div_natTail hp hq hlocal hqpos hqtail
  have hkar := tendsto_nat_mul_natTail_inv_sq_div hpos hLmeas hLsv hsum
  have hPR : Tendsto (fun r : ℕ => natTail p r * (r : ℝ) / L r) atTop (𝓝 1) := by
    have hprod := hPQ.mul hkar
    rw [mul_one] at hprod
    apply hprod.congr'
    filter_upwards [hqpos, Eventually.of_forall hqtail] with r hr hQr
    have hQr0 : natTail q r ≠ 0 := hQr.ne'
    field_simp [hr.ne', hQr0]
    ring
  have haTop := hν.tendsto_scale_atTop ha
  have hceil : Tendsto (fun n : ℕ => (⌈a n⌉₊ : ℝ) / a n) atTop (𝓝 1) :=
    tendsto_nat_ceil_div_atTop.comp haTop
  have hceilTop : Tendsto (fun n : ℕ => ⌈a n⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp haTop
  have hLceil : Tendsto (fun n : ℕ => L ⌈a n⌉₊ / L (a n)) atTop (𝓝 1) := by
    have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hLmeas
      (fun x hx => (hpos x hx).le) hLsv one_pos haTop hceil
    apply h.congr'
    filter_upwards [haTop.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hLaLim : Tendsto (fun n : ℕ => ν.real {z : ℤ | a n ≤ (z : ℝ)} *
      (a n) / L (a n)) atTop (𝓝 1) := by
    have hPRa := hPR.comp hceilTop
    have hprod := hPRa.mul hLceil
    rw [mul_one] at hprod
    have hceilInv := hceil.inv₀ one_ne_zero
    rw [inv_one] at hceilInv
    have hprod2 := hprod.mul hceilInv
    rw [mul_one] at hprod2
    apply hprod2.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, hceilTop.eventually_gt_atTop 0] with n hn hcn
    have htail := nonstrictTail_eq_natTail_atoms ν (a n) hn.le
    dsimp [Function.comp_def] at htail ⊢
    rw [htail]
    have hLa0 : 0 < L (a n) := hpos _ hn
    have hLc0 : 0 < L ⌈a n⌉₊ := hpos _ (by exact_mod_cast hcn)
    field_simp [hn.ne', hLa0.ne', hLc0.ne']
    rfl
  have hnLa : Tendsto (fun n : ℕ => (n : ℝ) * L (a n) / a n) atTop (𝓝 1) := by
    have hdiv := ha.div hLaLim one_ne_zero
    rw [div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hnN
    have ht0 : 0 < ν.real {z : ℤ | a n ≤ (z : ℝ)} := by
      apply (hν.tail_pos (a n)).trans_le
      apply measureReal_mono _ (measure_ne_top ν _)
      intro z hz
      change a n < (z : ℝ) at hz
      exact hz.le
    have ht0' : 0 < (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)} :=
      mul_pos (by exact_mod_cast hnN) ht0
    change ((n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)}) /
      (ν.real {z : ℤ | a n ≤ (z : ℝ)} * (a n) / L (a n)) =
        (n : ℝ) * L (a n) / a n
    field_simp [hn.ne', (hpos _ hn).ne', ht0.ne', ht0'.ne']
  have hfloor : Tendsto (fun n : ℕ => ⌊a n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp haTop
  have hzero := (tendsto_local_div_integratedTail hpos hLmeas hLsv hsum).comp hfloor
  have hzero' : Tendsto (fun n : ℕ => L (a n) / indexOneIntegratedTail L (a n))
      atTop (𝓝 0) := by
    have hfloorRatio : Tendsto (fun n : ℕ => (⌊a n⌋₊ : ℝ) / a n) atTop (𝓝 1) :=
      tendsto_nat_floor_div_atTop.comp haTop
    have hfloorL : Tendsto (fun n : ℕ => L ⌊a n⌋₊ / L (a n)) atTop (𝓝 1) := by
      have h := BGW.StableTrees.Attraction.TailTransfer.slow_ratio_tendsto hLmeas
        (fun x hx => (hpos x hx).le) hLsv one_pos haTop hfloorRatio
      apply h.congr'
      filter_upwards [haTop.eventually_gt_atTop 0] with n hn
      rw [div_mul_cancel₀ _ hn.ne']
    have hdiv := hzero.div hfloorL one_ne_zero
    rw [div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [haTop.eventually_gt_atTop 0, hfloor.eventually_gt_atTop 0] with n hn hfn
    dsimp [Function.comp_def]
    have hInt : indexOneIntegratedTail L (a n) =
        natTail (fun k : ℕ => L k / (k : ℝ)) ⌊a n⌋₊ := by
      unfold indexOneIntegratedTail natTail
      apply tsum_congr
      intro j
      simp only [Nat.cast_add]
    rw [hInt]
    have hLfl0 : 0 < L ⌊a n⌋₊ := hpos _ (by exact_mod_cast hfn)
    have hLa0 : 0 < L (a n) := hpos _ hn
    have hQ0 : 0 < natTail (fun k : ℕ => L k / (k : ℝ)) ⌊a n⌋₊ := by
      unfold natTail
      apply (summable_natTail hsum _).tsum_pos (fun j => by
        by_cases hk : ⌊a n⌋₊ + j = 0
        · simp [hk]
        · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
            (Nat.cast_nonneg _)) 1
      have hk : (0 : ℝ) < ((⌊a n⌋₊ + 1 : ℕ) : ℝ) := by positivity
      exact div_pos (hpos _ hk) hk
    field_simp [hLfl0.ne', hLa0.ne', hQ0.ne']
  have hprod := hnLa.inv₀ one_ne_zero |>.mul hzero'
  rw [inv_one, one_mul] at hprod
  apply hprod.congr'
  filter_upwards [haTop.eventually_gt_atTop 0, eventually_gt_atTop 0,
    cauchyALScale_pos hpos hsum a] with n hn hn0 hc
  have hLa0 : 0 < L (a n) := hpos _ hn
  have hLi0 : 0 < indexOneIntegratedTail L (a n) := by
    unfold cauchyALScale at hc
    nlinarith
  unfold cauchyALScale
  field_simp [hn.ne', hLa0.ne', hLi0.ne']

/-- The centering ratio `(b_n + γn)/c_n → -1` for a translated integer step law, where `b_n` is
`truncCentering ν a n` and `c_n` the Armendáriz–Loulakis scale. `hν` includes integrability of
`z ↦ (z : ℝ)` under `ν` (`IsIndexOneStepLaw.integrable`), so `hmean` is a genuine mean identity,
not the Bochner junk value `0`. -/
theorem cauchyAL_centering_div_scale
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L)
    (hLsv : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ) :
    Tendsto (fun n : ℕ => (truncCentering ν a n + γ * (n : ℝ)) /
      cauchyALScale L a n) atTop (𝓝 (-1)) := by
  let p : ℕ → ℝ := fun n => ν.real {z : ℤ | z = (n : ℤ)}
  let u : ℕ → ℝ := fun n => (n : ℝ) * p n
  let v : ℕ → ℝ := fun n => L n / (n : ℝ)
  have hsum := hν.summable_localModel hpos hlocal
  have hu : Summable u := by
    have h := summable_int_atoms_norm ν hν.integrable
    apply h.comp_injective Int.ofNat_injective |>.congr
    intro n
    simp [u, p, mul_comm]
  have hvpos : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (hpos _ hn0) hn0
  have hvtail : ∀ r, 0 < natTail v r := by
    intro r
    unfold natTail
    apply (summable_natTail hsum r).tsum_pos (fun j => by
      by_cases hk : r + j = 0
      · simp [hk]
      · exact div_nonneg (hpos _ (by exact_mod_cast Nat.pos_of_ne_zero hk)).le
          (Nat.cast_nonneg _)) 1
    have hk : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    exact div_pos (hpos _ hk) hk
  have huv : Tendsto (fun n => u n / v n) atTop (𝓝 1) := by
    apply hlocal.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < L n := hpos _ hn0
    dsimp [u, v, p]
    field_simp [hn0.ne', hL0.ne']
  have hUV := tendsto_natTail_div_natTail hu hsum huv hvpos hvtail
  have hshift : Tendsto (fun r : ℕ => natTail v (r + 1) / natTail v r) atTop (𝓝 1) := by
    have hlocal0 := tendsto_local_div_integratedTail hpos hLmeas hLsv hsum
    have hterm : Tendsto (fun r : ℕ => v r / natTail v r) atTop (𝓝 0) := by
      have hz := hlocal0.div_atTop tendsto_natCast_atTop_atTop
      apply hz.congr'
      filter_upwards [eventually_gt_atTop 0] with r hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      dsimp [v, Function.comp_def]
      field_simp [hr0.ne']
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hterm
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [Eventually.of_forall hvtail] with r hr
    have he : natTail v r = v r + natTail v (r + 1) := natTail_eq_head_add hsum r
    rw [he, add_comm r 1]
    have hr' : 0 < v r + natTail v (1 + r) := by
      rw [← add_comm r 1, ← he]
      exact hr
    field_simp [hr.ne', hr'.ne']
    ring
  have hposInt (x : ℝ) (hx : 0 ≤ x) :
      (∫ z in {z : ℤ | x < (z : ℝ)}, (z : ℝ) ∂ν) = natTail u (⌊x⌋₊ + 1) := by
    have hset : {z : ℤ | x < (z : ℝ)} =
        {z : ℤ | ((⌊x⌋₊ + 1 : ℕ) : ℤ) ≤ z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hz
        have hi : ⌊x⌋ < z := Int.floor_lt.2 hz
        have hi' : ((⌊x⌋₊ : ℕ) : ℤ) < z := by
          rwa [Int.natCast_floor_eq_floor hx]
        omega
      · intro hz
        have hxc : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
          have h := Nat.lt_floor_add_one x
          exact_mod_cast h
        exact hxc.trans_le (by exact_mod_cast hz)
    rw [hset]
    simpa [u, p, mul_comm] using setIntegral_int_natTail ν (⌊x⌋₊ + 1)
      (f := fun z : ℤ => (z : ℝ)) hν.integrable.integrableOn
  have hcenter : Tendsto (fun n : ℕ =>
      (∫ z in {z : ℤ | a n < (z : ℝ)}, (z : ℝ) ∂ν) /
        indexOneIntegratedTail L (a n)) atTop (𝓝 1) := by
    have hUV' := hUV.comp (tendsto_add_atTop_nat 1 |>.comp
      (tendsto_nat_floor_atTop.comp (hν.tendsto_scale_atTop ha)))
    have hshift' := hshift.comp (tendsto_nat_floor_atTop.comp (hν.tendsto_scale_atTop ha))
    have hprod := hUV'.mul hshift'
    rw [mul_one] at hprod
    apply hprod.congr'
    filter_upwards [(hν.tendsto_scale_atTop ha).eventually_ge_atTop 0] with n hn
    have hInt : indexOneIntegratedTail L (a n) = natTail v ⌊a n⌋₊ := by
      unfold indexOneIntegratedTail natTail
      apply tsum_congr
      intro j
      dsimp [v]
      rw [Nat.cast_add, add_comm]
    rw [hposInt (a n) hn, hInt]
    dsimp [Function.comp_def]
    change (natTail u (⌊a n⌋₊ + 1) / natTail v (⌊a n⌋₊ + 1)) *
      (natTail v (⌊a n⌋₊ + 1) / natTail v ⌊a n⌋₊) =
        natTail u (⌊a n⌋₊ + 1) / natTail v ⌊a n⌋₊
    have hV0 := (hvtail ⌊a n⌋₊).ne'
    have hV1 := (hvtail (⌊a n⌋₊ + 1)).ne'
    field_simp [hV0, hV1]
  have hskip : ∀ᵐ z : ℤ ∂ν, (-1 : ℝ) ≤ (z : ℝ) := by
    rw [ae_iff]
    have hset : {z : ℤ | ¬ (-1 : ℝ) ≤ (z : ℝ)} = {z : ℤ | z < -1} := by
      ext z
      norm_cast
      simp
    rw [hset]
    exact hν.skipFree
  have hsplit (x : ℝ) (hx : 1 ≤ x) :
      (∫ z, (z : ℝ) ∂ν) = truncMean ν x +
        ∫ z in {z : ℤ | x < (z : ℝ)}, (z : ℝ) ∂ν := by
    have hcomp : (∫ z in {z : ℤ | x < (z : ℝ)}ᶜ, (z : ℝ) ∂ν) = truncMean ν x := by
      rw [← integral_indicator MeasurableSet.of_discrete.compl]
      unfold truncMean
      apply integral_congr_ae
      filter_upwards [hskip] with z hz
      by_cases hzS : z ∈ {z : ℤ | x < (z : ℝ)}
      · have hz' : x < (z : ℝ) := hzS
        have habs : ¬ |(z : ℝ)| ≤ x := by
          rw [abs_of_nonneg (le_trans (zero_le_one.trans hx) hz'.le)]
          exact not_le.mpr hz'
        rw [Set.indicator_of_notMem (by simpa using hzS)]
        simp only [habs, ↓reduceIte]
      · have hz' : ¬ x < (z : ℝ) := hzS
        have habs : |(z : ℝ)| ≤ x := by
          rw [abs_le]
          constructor <;> linarith
        rw [Set.indicator_of_mem (by simpa using hzS)]
        simp only [habs, ↓reduceIte]
    have hs := integral_add_compl (s := {z : ℤ | x < (z : ℝ)})
      MeasurableSet.of_discrete hν.integrable
    calc
      (∫ z, (z : ℝ) ∂ν) = (∫ z in {z : ℤ | x < (z : ℝ)}, (z : ℝ) ∂ν) +
          ∫ z in {z : ℤ | x < (z : ℝ)}ᶜ, (z : ℝ) ∂ν := hs.symm
      _ = truncMean ν x + ∫ z in {z : ℤ | x < (z : ℝ)}, (z : ℝ) ∂ν := by
        rw [hcomp, add_comm]
  have hneg := hcenter.neg
  apply hneg.congr'
  filter_upwards [(hν.tendsto_scale_atTop ha).eventually_ge_atTop 1,
    eventually_gt_atTop 0, cauchyALScale_pos hpos hsum a] with n hn hn0 hc
  have hs := hsplit (a n) hn
  rw [hmean] at hs
  unfold truncCentering cauchyALScale
  have hrewrite : (n : ℝ) * truncMean ν (a n) + γ * (n : ℝ) =
      -(n : ℝ) * (∫ z in {z : ℤ | a n < (z : ℝ)}, (z : ℝ) ∂ν) := by
    have hs' : truncMean ν (a n) + γ =
        -(∫ z in {z : ℤ | a n < (z : ℝ)}, (z : ℝ) ∂ν) := by linarith
    calc
      (n : ℝ) * truncMean ν (a n) + γ * (n : ℝ) =
          (n : ℝ) * (truncMean ν (a n) + γ) := by ring
      _ = (n : ℝ) * (-(∫ z in {z : ℤ | a n < (z : ℝ)}, (z : ℝ) ∂ν)) := by rw [hs']
      _ = -(n : ℝ) * (∫ z in {z : ℤ | a n < (z : ℝ)}, (z : ℝ) ∂ν) := by ring
  rw [hrewrite]
  field_simp [hc.ne']


/-- Law of `S_n / cauchyALScale L a n`, where `S_n` is the sum of `n` i.i.d.
`translatedStepLaw ν γ` steps (`Measure.pi` over `Fin n`). For every bounded continuous `f`,
`E f(S_n/c_n) → f(-1)`, i.e. weak convergence to `δ_{-1}`. The proof goes through the translated
index-one stable limit `tendsto_pi_sum_truncCentering`, whose shift `1-γ_E` is killed by
`a_n/c_n → 0`, while `(b_n+γn)/c_n → -1` gives the limit. The hypothesis `hmean` is a genuine mean
identity, not the Bochner junk value `0`, since `hν` includes integrability of `z ↦ (z : ℝ)`. -/
theorem cauchyAL_tendsto_normalized_sum
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L)
    (hLsv : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂
      ((Measure.pi fun _ : Fin n => translatedStepLaw ν γ).map
        (fun x : Fin n → ℝ => (∑ i, x i) / cauchyALScale L a n)))
      atTop (𝓝 (f (-1))) := by
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ => ν
  let X : ℕ → (ℕ → ℤ) → ℝ := fun n z =>
    ((∑ i : Fin n, (z (i : ℕ) : ℝ)) - truncCentering ν a n) / a n
  let r : ℕ → ℝ := fun n => a n / cauchyALScale L a n
  let d : ℕ → ℝ := fun n => (truncCentering ν a n + γ * (n : ℝ)) /
    cauchyALScale L a n
  have hprefix (n : ℕ) : P.map (fun z (i : Fin n) => z (i : ℕ)) =
      Measure.pi (fun _ : Fin n => ν) := by
    dsimp [P]
    rw [Measure.map_infinitePi_infinitePi_of_inj
      (f := fun i : Fin n => (i : ℕ)) Fin.val_injective, Measure.infinitePi_eq_pi]
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hXmeas (n : ℕ) : AEMeasurable (X n) P := by
    have hs : Measurable (fun z : ℕ → ℤ => ∑ i : Fin n, (z (i : ℕ) : ℝ)) :=
      Finset.measurable_fun_sum _ fun i _ => hcast.comp (measurable_pi_apply _)
    exact ((hs.sub measurable_const).div_const _).aemeasurable
  have hlim : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ z, g (X n z) ∂P) atTop
        (𝓝 (∫ y, g (y + (1 - Real.eulerMascheroniConstant))
          ∂(stableLawOne : Measure ℝ))) := by
    intro g
    have hstable := tendsto_pi_sum_truncCentering ν hν ha g
    apply hstable.congr'
    filter_upwards [] with n
    rw [← hprefix n]
    simpa only [X] using (integral_map
      (φ := fun z : ℕ → ℤ => fun i : Fin n => z (i : ℕ))
      (μ := P) (f := fun z : Fin n → ℤ =>
        g (((∑ i, (z i : ℝ)) - truncCentering ν a n) / a n))
      (show AEMeasurable (fun z : ℕ → ℤ => fun i : Fin n => z (i : ℕ)) P from
        (Measurable.of_eval (f := fun z : ℕ → ℤ => fun i : Fin n => z (i : ℕ))
          (fun i => measurable_pi_apply (i : ℕ))).aemeasurable)
      (measurable_of_countable _).aestronglyMeasurable)
  have hr : Tendsto r atTop (𝓝 0) :=
    cauchyAL_a_div_scale hν hpos hLmeas hLsv hlocal ha
  have hd : Tendsto d atTop (𝓝 (-1)) :=
    cauchyAL_centering_div_scale hν hpos hLmeas hLsv hlocal ha hmean
  have hmain := tendsto_affine_of_distribution P X
    (fun y : ℝ => y + (1 - Real.eulerMascheroniConstant))
    hXmeas (by fun_prop) hlim r d hr hd f
  apply hmain.congr'
  filter_upwards [cauchyALScale_pos hpos (hν.summable_localModel hpos hlocal) a,
    (hν.tendsto_scale_atTop ha).eventually_gt_atTop 0] with n hc ha0
  dsimp [X, r, d]
  unfold translatedStepLaw
  rw [← Measure.pi_map_pi (fun _ : Fin n => (measurable_of_countable _).aemeasurable)]
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rw [← hprefix n, Measure.map_map (measurable_of_countable _) (by fun_prop)]
  let φ : (ℕ → ℤ) → ℝ := fun z =>
    (∑ i : Fin n, ((z (i : ℕ) : ℝ) + γ)) / cauchyALScale L a n
  have hφ : AEMeasurable φ P := by
    have hs : Measurable (fun z : ℕ → ℤ => ∑ i : Fin n,
        ((z (i : ℕ) : ℝ) + γ)) := Finset.measurable_fun_sum _ fun i _ =>
      (hcast.comp (measurable_pi_apply _)).add_const _
    exact (hs.div_const _).aemeasurable
  change _ = ∫ x, f x ∂P.map φ
  rw [integral_map hφ f.continuous.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with z
  congr 1
  dsimp [φ]
  simp only [Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ha0.ne', hc.ne']
  ring


/-- Tightness of the sum of the first `n-1` translated steps (`Measure.pi` over `Fin (n-1)`, the
predecessor indexing of the Armendáriz–Loulakis criterion), at the scale `cauchyALScale L a n`
indexed by `n`, not `n-1`. For every `τ > 0` there is a real `A`, independent of `n`, such that
eventually `P(|S_{n-1}| > A·c_n) ≤ τ`. The hypothesis `hmean` is a genuine mean identity, as in
`cauchyAL_tendsto_normalized_sum`. -/
theorem cauchyAL_htight
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L)
    (hLsv : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1))
    {γ : ℝ} (hmean : (∫ z, (z : ℝ) ∂ν) = -γ) :
    ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin (n - 1) => translatedStepLaw ν γ).real
        {y | A * cauchyALScale L a n < |∑ i, y i|} ≤ τ := by
  have hr := cauchyAL_a_div_scale hν hpos hLmeas hLsv hlocal ha
  have haTop := hν.tendsto_scale_atTop ha
  have hcTop : Tendsto (cauchyALScale L a) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [haTop.eventually_ge_atTop B,
      cauchyALScale_pos hpos (hν.summable_localModel hpos hlocal) a,
      hr.eventually (Iio_mem_nhds zero_lt_one)] with n hB hc hlt
    exact hB.trans ((div_lt_one hc).1 hlt).le
  let P : Measure (ℕ → ℤ) := Measure.infinitePi fun _ => ν
  let T : (ℕ → ℤ) → ℕ → ℝ := fun z i => (z i : ℝ) + γ
  let S : ℕ → (ℕ → ℤ) → ℝ := fun n z => ∑ i : Fin n, T z (i : ℕ)
  let R : ℕ → (ℕ → ℤ) → ℝ := fun n z => ∑ i : Fin (n - 1), T z ((i : ℕ) + 1)
  let Y : ℕ → (ℕ → ℤ) → ℝ := fun n z => S n z / cauchyALScale L a n
  have hblock (k start : ℕ) : P.map (fun z (i : Fin k) => z (start + (i : ℕ))) =
      Measure.pi (fun _ : Fin k => ν) := by
    dsimp [P]
    rw [Measure.map_infinitePi_infinitePi_of_inj
      (f := fun i : Fin k => start + (i : ℕ))
      (fun _ _ h => Fin.ext (Nat.add_left_cancel h)), Measure.infinitePi_eq_pi]
  have hpi (k start : ℕ) : P.map (fun z (i : Fin k) => T z (start + (i : ℕ))) =
      Measure.pi (fun _ : Fin k => translatedStepLaw ν γ) := by
    unfold translatedStepLaw
    rw [← Measure.pi_map_pi (fun _ : Fin k => (measurable_of_countable _).aemeasurable)]
    rw [← hblock k start, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hcast : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  have hT (i : ℕ) : Measurable (fun z : ℕ → ℤ => T z i) := by
    exact (hcast.comp (measurable_pi_apply i)).add_const _
  have hBT (k start : ℕ) : Measurable (fun z (i : Fin k) => T z (start + (i : ℕ))) :=
    Measurable.of_eval fun i => hT _
  have hS (n : ℕ) : Measurable (S n) := by
    exact Finset.measurable_fun_sum _ fun i _ => hT (i : ℕ)
  have hR (n : ℕ) : Measurable (R n) := by
    exact Finset.measurable_fun_sum _ fun i _ => hT ((i : ℕ) + 1)
  have hY (n : ℕ) : Measurable (Y n) := (hS n).div_const _
  have hYlaw (n : ℕ) : P.map (Y n) =
      (Measure.pi fun _ : Fin n => translatedStepLaw ν γ).map
        (fun x : Fin n → ℝ => (∑ i, x i) / cauchyALScale L a n) := by
    have hb := hpi n 0
    simp only [zero_add] at hb
    have hbT : Measurable (fun z (i : Fin n) => T z (i : ℕ)) := by
      simpa using hBT n 0
    rw [← hb, Measure.map_map (by fun_prop) hbT]
    rfl
  have hlim : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ z, f (Y n z) ∂P) atTop (𝓝 (f (-1))) := by
    intro f
    have h := cauchyAL_tendsto_normalized_sum hν hpos hLmeas hLsv hlocal ha hmean f
    apply h.congr'
    filter_upwards [] with n
    rw [← hYlaw n, integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable]
  intro τ hτ
  obtain ⟨A, hA, hfull⟩ := exists_normalized_tail_bound P Y hY hlim (τ / 2)
    (half_pos hτ)
  refine ⟨2 * A, ?_⟩
  have hc : ∀ᶠ n : ℕ in atTop, 0 < cauchyALScale L a n :=
    cauchyALScale_pos hpos (hν.summable_localModel hpos hlocal) a
  have hfull' : ∀ᶠ n : ℕ in atTop,
      P.real {z | A * cauchyALScale L a n < |S n z|} ≤ τ / 2 := by
    filter_upwards [hfull, hc] with n hn hcn
    have he : {z | A * cauchyALScale L a n < |S n z|} =
        {z | A < |Y n z|} := by
      ext z
      change A * cauchyALScale L a n < |S n z| ↔ A < |S n z / cauchyALScale L a n|
      rw [abs_div, abs_of_pos hcn, lt_div_iff₀ hcn]
    rw [he]
    exact hn
  have hTlaw : P.map (fun z => T z 0) = translatedStepLaw ν γ := by
    dsimp [P, T, translatedStepLaw]
    change (Measure.infinitePi fun _ : ℕ => ν).map
      ((fun z : ℤ => (z : ℝ) + γ) ∘ fun z : ℕ → ℤ => z 0) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval]
  have htail := (tendsto_measureReal_norm_gt (translatedStepLaw ν γ)).comp
    (hcTop.const_mul_atTop hA)
  have hcoord : ∀ᶠ n : ℕ in atTop,
      P.real {z | A * cauchyALScale L a n < |T z 0|} ≤ τ / 2 := by
    filter_upwards [htail.eventually (Iio_mem_nhds (half_pos hτ))] with n hn
    calc
      P.real {z | A * cauchyALScale L a n < |T z 0|} =
          (P.map (fun z => T z 0)).real {x | A * cauchyALScale L a n < |x|} := by
        change (P _).toReal = ((P.map _) _).toReal
        rw [Measure.map_apply (hT 0)
          (measurableSet_lt measurable_const continuous_abs.measurable)]
        congr 1
      _ = (translatedStepLaw ν γ).real {x | A * cauchyALScale L a n < |x|} := by
        rw [hTlaw]
      _ ≤ τ / 2 := hn.le
  filter_upwards [hfull', hcoord, eventually_gt_atTop 0] with n hfn hcn hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hRlaw : P.map (R (m + 1)) =
      (Measure.pi fun _ : Fin ((m + 1) - 1) => translatedStepLaw ν γ).map
        (fun x => ∑ i, x i) := by
    rw [← hpi (m + 1 - 1) 1, Measure.map_map (by fun_prop) (hBT (m + 1 - 1) 1)]
    congr 1
    funext z
    simp only [R, Function.comp_apply, Nat.add_comm]
  let W : Set ℝ := {u | 2 * A * cauchyALScale L a (m + 1) < |u|}
  change ((Measure.pi fun _ : Fin m => translatedStepLaw ν γ)
    ((fun x : Fin m → ℝ => ∑ i, x i) ⁻¹' W)).toReal ≤ τ
  rw [← Measure.map_apply (by fun_prop : Measurable (fun x : Fin m → ℝ => ∑ i, x i))
    (show MeasurableSet W from measurableSet_lt measurable_const continuous_abs.measurable)]
  rw [show (Measure.pi fun _ : Fin m => translatedStepLaw ν γ).map
      (fun x : Fin m → ℝ => ∑ i, x i) W = P.map (R (m + 1)) W from by rw [hRlaw]; rfl]
  rw [Measure.map_apply (hR (m + 1))
    (show MeasurableSet W from measurableSet_lt measurable_const continuous_abs.measurable)]
  let E : Set (ℕ → ℤ) := {z | 2 * A * cauchyALScale L a (m + 1) < |R (m + 1) z|}
  let U : Set (ℕ → ℤ) := {z | A * cauchyALScale L a (m + 1) < |S (m + 1) z|}
  let V : Set (ℕ → ℤ) := {z | A * cauchyALScale L a (m + 1) < |T z 0|}
  have hsum (z : ℕ → ℤ) : S (m + 1) z = T z 0 + R (m + 1) z := by
    dsimp [S, R]
    rw [Fin.sum_univ_succ]
    simp
  have hsub : E ⊆ U ∪ V := by
    intro z hz
    by_cases hzV : z ∈ V
    · exact Set.mem_union_right _ hzV
    · apply Set.mem_union_left
      change A * cauchyALScale L a (m + 1) < |S (m + 1) z|
      have hpre : 2 * A * cauchyALScale L a (m + 1) < |R (m + 1) z| := hz
      have hv : |T z 0| ≤ A * cauchyALScale L a (m + 1) := le_of_not_gt hzV
      have htri : |R (m + 1) z| ≤ |S (m + 1) z| + |T z 0| := by
        rw [hsum z]
        have heq : T z 0 + R (m + 1) z - T z 0 = R (m + 1) z := by ring
        calc
          |R (m + 1) z| = |T z 0 + R (m + 1) z - T z 0| := by rw [heq]
          _ ≤ |T z 0 + R (m + 1) z| + |T z 0| := abs_sub _ _
      change 2 * A * cauchyALScale L a (m + 1) < |R (m + 1) z| at hpre
      nlinarith
  calc
    P.real E ≤ P.real (U ∪ V) := measureReal_mono hsub
    _ ≤ P.real U + P.real V := measureReal_union_le _ _
    _ ≤ τ / 2 + τ / 2 := add_le_add hfn hcn
    _ = τ := by ring


/-- The local-hypothesis uniform window-ratio adapter. Its conclusion is exactly the one-sided
`h32` hypothesis of the Armendáriz–Loulakis criterion; the proof obtains the stronger absolute
estimate. The ratio uses `x/0 = 0`, but the denominator is positive for all large `n` and all
`x ≥ εn`: each window `(x,x+1]` carries exactly one atom `ν{m}` of `translatedStepLaw ν γ`, and
`hlocal` with `hpos` forces `ν{m} > 0` for large `m`. So the degenerate case `1 ≤ τ` never occurs.
`N` is uniform in `x, y` and depends on `γ, ε, A, τ`. -/
theorem cauchyAL_h32
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L)
    (hLsv : BGW.Analysis.RegularVariation.SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | a n ≤ (z : ℝ)})
      atTop (𝓝 1))
    (γ : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ A : ℝ, 0 < A → ∀ τ : ℝ, 0 < τ →
      ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, ε * (n : ℝ) ≤ x →
        |y| ≤ A * cauchyALScale L a n →
          1 - (translatedStepLaw ν γ).real (Set.Ioc (x - y) (x - y + 1)) /
            (translatedStepLaw ν γ).real (Set.Ioc x (x + 1)) ≤ τ := by
  have hsum := hν.summable_localModel hpos hlocal
  have htail := integratedTail_tendsto_zero (L := L) (hν.tendsto_scale_atTop ha)
  have hcdiv : Tendsto (fun n : ℕ => cauchyALScale L a n / (n : ℝ)) atTop (𝓝 0) := by
    apply htail.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold cauchyALScale
    field_simp [(by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]
  simpa only [translatedStepLaw] using cauchyAL_h32_of_local hpos hLmeas hLsv hlocal
    (c := cauchyALScale L a) (cauchyALScale_pos hpos hsum a) hcdiv γ

end

end BGW.StableTrees.IndexOne
