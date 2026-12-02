/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.Norming

/-!
# Integral estimates for the generating-function source adapter

Private supporting lemmas for `GeneratingFunctionSource`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.StableTrees.Attraction.GeneratingFunctionSourceAux

open BGW.Probability.RandomWalk (mean variance)

private theorem ae_natural {ν : Measure ℤ} (hnat : ν {z : ℤ | z < 0} = 0) :
    ∀ᵐ z : ℤ ∂ν, 0 ≤ z := by
  rw [ae_iff]
  have hset : {z : ℤ | ¬0 ≤ z} = {z : ℤ | z < 0} := by
    ext z
    simp
  rwa [hset]

private theorem integrable_zpow_of_natural {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℤ => s ^ z) ν := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [ae_natural hnat] with z hz
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simp only [zpow_natCast, Real.norm_of_nonneg (pow_nonneg hs.1 k)]
  exact pow_le_one₀ hs.1 hs.2

private theorem integral_zpow_mem_Icc {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ z : ℤ, s ^ z ∂ν) ∈ Icc (0 : ℝ) 1 := by
  have hi := integrable_zpow_of_natural hnat hs
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact pow_nonneg hs.1 k
  · have hle : ∀ᵐ z : ℤ ∂ν, s ^ z ≤ (1 : ℝ) := by
      filter_upwards [ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      exact pow_le_one₀ hs.1 hs.2
    have h := integral_mono_ae hi (integrable_const 1) hle
    simpa using h

private theorem remainder_eq_integral {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ z : ℤ, s ^ z ∂ν) - 1 + mean ν * (1 - s) =
      ∫ z : ℤ, (s ^ z - 1 + (1 - s) * (z : ℝ)) ∂ν := by
  have hi := integrable_zpow_of_natural hnat hs
  have hlin : Integrable (fun z : ℤ => (1 - s) * (z : ℝ)) ν := hint.const_mul _
  rw [integral_add (f := fun z : ℤ => s ^ z - 1)
    ((hi.sub (integrable_const 1))) hlin, integral_sub hi (integrable_const 1),
    integral_const_mul]
  simp [mean]
  ring

private theorem remainder_nonneg {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ (∫ z : ℤ, s ^ z ∂ν) - 1 + mean ν * (1 - s) := by
  rw [remainder_eq_integral hnat hint hs]
  apply integral_nonneg_of_ae
  filter_upwards [ae_natural hnat] with z hz
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
  simp only [zpow_natCast, Int.cast_natCast]
  have h := one_add_mul_sub_le_pow (a := s) (by linarith [hs.1]) k
  have heq : s ^ k - 1 + (1 - s) * (k : ℝ) = s ^ k - (1 + k * (s - 1)) := by
    ring
  rw [heq]
  exact sub_nonneg.mpr h

private theorem continuousOn_integral_zpow {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) :
    ContinuousOn (fun s : ℝ => ∫ z : ℤ, s ^ z ∂ν) (Ioo (0 : ℝ) 1) := by
  intro s hs
  rw [ContinuousWithinAt]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℤ => (1 : ℝ))
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [zpow_natCast, Real.norm_of_nonneg (pow_nonneg ht.1.le k)]
    exact pow_le_one₀ ht.1.le ht.2.le
  · exact integrable_const 1
  · filter_upwards [ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact (continuousAt_id.pow k).continuousWithinAt

private theorem mean_nonneg {ν : Measure ℤ} (hnat : ν {z : ℤ | z < 0} = 0) :
    0 ≤ mean ν := by
  unfold mean
  apply integral_nonneg_of_ae
  filter_upwards [ae_natural hnat] with z hz
  change (0 : ℝ) ≤ (z : ℝ)
  exact_mod_cast hz

private theorem centered_real_remainder_error {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hum : u * mean ν ≤ 1) :
    |LaplaceExpansion.centeredLaplace ν u - 1 -
      ((∫ z : ℤ, (1 - u) ^ z ∂ν) - 1 + mean ν * u)| ≤
      (mean ν + 2 * mean ν ^ 2) * u ^ 2 := by
  let a := Real.exp (-u)
  let b := 1 - u
  let c := Real.exp (u * mean ν)
  let ga := ∫ z : ℤ, a ^ z ∂ν
  let gb := ∫ z : ℤ, b ^ z ∂ν
  let m := mean ν
  have hm : 0 ≤ m := mean_nonneg hnat
  have hum0 : 0 ≤ u * m := mul_nonneg hu0 hm
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hu1, by linarith⟩
  have hai := integrable_zpow_of_natural hnat ha
  have hbi := integrable_zpow_of_natural hnat hb
  have hga : ga ∈ Icc (0 : ℝ) 1 := integral_zpow_mem_Icc hnat ha
  have hab0 : 0 ≤ a - b := by dsimp [a, b]; linarith [Real.add_one_le_exp (-u)]
  have hab : a - b ≤ u ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := -u) (by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hu0]
      exact hu1)
    have h' : |a - b| ≤ u ^ 2 := by
      convert h using 1
      · congr 1
        dsimp [a, b]
        ring
      · simp [Real.norm_eq_abs, abs_of_nonneg hu0]
    simpa only [abs_of_nonneg hab0] using h' 
  have hdiff : |ga - gb| ≤ m * u ^ 2 := by
    have hsub : ga - gb = ∫ z : ℤ, (a ^ z - b ^ z) ∂ν := by
      rw [integral_sub hai hbi]
    have hbound : ∀ᵐ z : ℤ ∂ν, ‖a ^ z - b ^ z‖ ≤ (z : ℝ) * u ^ 2 := by
      filter_upwards [ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simp only [zpow_natCast, Int.cast_natCast]
      have hp := abs_pow_sub_pow_le (n := k) (a := a) (b := b)
      have hmax : max |a| |b| ≤ 1 := max_le (by simpa [abs_of_nonneg ha.1] using ha.2)
        (by simpa [abs_of_nonneg hb.1] using hb.2)
      calc
        ‖a ^ k - b ^ k‖ = |a ^ k - b ^ k| := Real.norm_eq_abs _
        _ ≤ |a - b| * k * max |a| |b| ^ (k - 1) := hp
        _ ≤ (u ^ 2) * k * 1 := by
          have hk : max |a| |b| ^ (k - 1) ≤ 1 := pow_le_one₀ (by positivity) hmax
          rw [abs_of_nonneg hab0]
          gcongr
        _ = (k : ℝ) * u ^ 2 := by ring
    have hi : Integrable (fun z : ℤ => ‖a ^ z - b ^ z‖) ν := (hai.sub hbi).norm
    calc
      |ga - gb| = ‖∫ z : ℤ, (a ^ z - b ^ z) ∂ν‖ := by rw [hsub, Real.norm_eq_abs]
      _ ≤ ∫ z : ℤ, ‖a ^ z - b ^ z‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ z : ℤ, (z : ℝ) * u ^ 2 ∂ν := integral_mono_ae hi (hint.mul_const _) hbound
      _ = m * u ^ 2 := by rw [integral_mul_const]; rfl
  have hdef : 1 - ga ≤ m * u := by
    have heq : 1 - ga = ∫ z : ℤ, (1 - a ^ z) ∂ν := by
      dsimp [ga]
      rw [integral_sub (integrable_const 1) hai]
      simp
    have hle : ∀ᵐ z : ℤ ∂ν, 1 - a ^ z ≤ (z : ℝ) * u := by
      filter_upwards [ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simp only [zpow_natCast, Int.cast_natCast]
      have h := Real.add_one_le_exp (-u * (k : ℝ))
      have hpow : a ^ k = Real.exp (-u * (k : ℝ)) := by
        dsimp [a]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hpow]
      linarith
    calc
      1 - ga = ∫ z : ℤ, (1 - a ^ z) ∂ν := heq
      _ ≤ ∫ z : ℤ, (z : ℝ) * u ∂ν :=
        integral_mono_ae ((integrable_const 1).sub hai) (hint.mul_const _) hle
      _ = m * u := by rw [integral_mul_const]; rfl
  have hexp : |c - 1 - u * m| ≤ (u * m) ^ 2 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := u * m) (by
      rw [Real.norm_of_nonneg hum0]
      exact hum)
    rw [Real.norm_of_nonneg hum0] at h
    exact h
  have hcenter : |c * ga - ga - u * m| ≤ 2 * m ^ 2 * u ^ 2 := by
    have hdecomp : c * ga - ga - u * m = (c - 1 - u * m) * ga + u * m * (ga - 1) := by
      ring
    rw [hdecomp]
    calc
      |(c - 1 - u * m) * ga + u * m * (ga - 1)| ≤
          |(c - 1 - u * m) * ga| + |u * m * (ga - 1)| := abs_add_le _ _
      _ = |c - 1 - u * m| * |ga| + |u * m| * |ga - 1| := by
        rw [abs_mul, abs_mul]
      _ ≤ (u * m) ^ 2 * 1 + u * m * (u * m) := by
        have hgna : |ga| ≤ 1 := by simpa [abs_of_nonneg hga.1] using hga.2
        have hgna1 : |ga - 1| ≤ m * u := by
          rw [abs_of_nonpos (by linarith [hga.2]), neg_sub]
          exact hdef
        have hum' : |u * m| = u * m := abs_of_nonneg hum0
        rw [hum']
        gcongr
        simpa only [mul_comm] using hgna1
      _ = 2 * m ^ 2 * u ^ 2 := by ring
  have hrw : LaplaceExpansion.centeredLaplace ν u - 1 - (gb - 1 + m * u) =
      (ga - gb) + (c * ga - ga - u * m) := by
    rw [LaplaceExpansion.centeredLaplace_eq]
    have heq : (∫ z : ℤ, Real.exp (-u * (z : ℝ)) ∂ν) = ga := by
      dsimp [ga, a]
      congr 1
      funext z
      simpa [zsmul_eq_mul, mul_comm] using
        (Real.expMonoidHom.map_zpow (Multiplicative.ofAdd (-u)) z)
    rw [heq]
    dsimp only [c, ga, gb, a, b, m]
    ring
  rw [hrw]
  calc
    |(ga - gb) + (c * ga - ga - u * m)| ≤ |ga - gb| + |c * ga - ga - u * m| := abs_add_le _ _
    _ ≤ m * u ^ 2 + 2 * m ^ 2 * u ^ 2 := add_le_add hdiff hcenter
    _ = (m + 2 * m ^ 2) * u ^ 2 := by ring

private theorem sum_range_natCast_id (k : ℕ) :
    (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private theorem one_sub_pow_remainder_eq (u : ℝ) (k : ℕ) :
    (1 - u) ^ k - 1 + k * u = u * ∑ i ∈ Finset.range k, (1 - (1 - u) ^ i) := by
  have hg (m : ℕ) : 1 - (1 - u) ^ m = u * ∑ j ∈ Finset.range m, (1 - u) ^ j := by
    have h := geom_sum_mul_neg (1 - u) m
    have hu : 1 - (1 - u) = u := by ring
    rw [hu] at h
    linarith
  have hs : (∑ i ∈ Finset.range k, (1 - (1 - u) ^ i)) =
      (k : ℝ) - ∑ i ∈ Finset.range k, (1 - u) ^ i := by
    rw [Finset.sum_sub_distrib]
    simp
  rw [hs, mul_sub, ← hg k]
  ring

private theorem one_sub_pow_ratio (u : ℝ) (hu : u ≠ 0) (k : ℕ) :
    (1 - (1 - u) ^ k) / u = ∑ j ∈ Finset.range k, (1 - u) ^ j := by
  have h := geom_sum_mul_neg (1 - u) k
  have hu' : 1 - (1 - u) = u := by ring
  rw [hu'] at h
  field_simp
  linarith

private theorem tendsto_one_sub_pow_div {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hu0 : ∀ᶠ i in l, u i ≠ 0) (k : ℕ) :
    Tendsto (fun i => (1 - (1 - u i) ^ k) / (u i)) l (𝓝 (k : ℝ)) := by
  have hu' : Tendsto (fun i => 1 - u i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu
  have hlim : Tendsto (fun i => ∑ j ∈ Finset.range k, (1 - u i) ^ j) l
      (𝓝 (∑ j ∈ Finset.range k, (1 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    simpa using hu'.pow j
  have heq : ∀ᶠ i in l, (1 - (1 - u i) ^ k) / u i =
      ∑ j ∈ Finset.range k, (1 - u i) ^ j := by
    filter_upwards [hu0] with i hi
    exact one_sub_pow_ratio (u i) hi k
  simpa using hlim.congr' (heq.mono fun i hi => hi.symm)

private theorem tendsto_one_sub_pow_remainder_div_sq {ι : Type*} {l : Filter ι}
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 0)) (hu0 : ∀ᶠ i in l, u i ≠ 0) (k : ℕ) :
    Tendsto (fun i => ((1 - u i) ^ k - 1 + k * u i) / (u i) ^ 2) l
      (𝓝 ((k : ℝ) * ((k : ℝ) - 1) / 2)) := by
  have hu' : Tendsto (fun i => 1 - u i) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu
  have heq : ∀ᶠ i in l, ((1 - u i) ^ k - 1 + k * u i) / (u i) ^ 2 =
      ∑ a ∈ Finset.range k, (1 - (1 - u i) ^ a) / (u i) := by
    filter_upwards [hu0] with i hi
    rw [one_sub_pow_remainder_eq, Finset.mul_sum, ← Finset.sum_div]
    field_simp
    rw [Finset.mul_sum]
  have hlim : Tendsto (fun i => ∑ a ∈ Finset.range k,
      ∑ j ∈ Finset.range a, (1 - u i) ^ j) l
      (𝓝 (∑ a ∈ Finset.range k, (a : ℝ))) := by
    apply tendsto_finsetSum
    intro a ha
    have ht : Tendsto (fun i => ∑ j ∈ Finset.range a, (1 - u i) ^ j) l
        (𝓝 (∑ j ∈ Finset.range a, (1 : ℝ))) := by
      apply tendsto_finsetSum
      intro j hj
      simpa using hu'.pow j
    simpa using ht
  have ht : Tendsto (fun i => ∑ a ∈ Finset.range k,
      (1 - (1 - u i) ^ a) / (u i)) l (𝓝 (∑ a ∈ Finset.range k, (a : ℝ))) := by
    apply hlim.congr'
    filter_upwards [hu0] with i hi
    apply Finset.sum_congr rfl
    intro a ha
    exact (one_sub_pow_ratio (u i) hi a).symm
  convert ht.congr' (heq.mono fun i hi => hi.symm) using 1
  rw [sum_range_natCast_id]

private theorem one_sub_pow_remainder_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {k : ℕ}
    (hk : 2 ≤ k) : 0 < (1 - u) ^ k - 1 + k * u := by
  have ha0 : 0 < 1 - u := sub_pos.2 hu1
  have ha1 : 1 - u < 1 := sub_lt_self _ hu0
  rw [one_sub_pow_remainder_eq]
  apply mul_pos hu0
  apply Finset.sum_pos' (fun i hi => sub_nonneg.2 (pow_le_one₀ ha0.le ha1.le))
  refine ⟨k - 1, Finset.mem_range.2 (by omega), sub_pos.2 (pow_lt_one₀ ha0.le ha1 (by omega))⟩

private theorem one_sub_pow_remainder_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (k : ℕ) : 0 ≤ (1 - u) ^ k - 1 + k * u ∧
      (1 - u) ^ k - 1 + k * u ≤ (k : ℝ) ^ 2 * u ^ 2 := by
  have ha0 : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have ha1 : 1 - u ≤ 1 := by linarith
  have hb : 1 - k * u ≤ (1 - u) ^ k := by
    have h := one_add_mul_sub_le_pow (a := 1 - u) (by linarith) k
    convert h using 1
    ring
  constructor
  · linarith
  · rw [one_sub_pow_remainder_eq]
    have hg : (∑ i ∈ Finset.range k, (1 - (1 - u) ^ i)) ≤ (k : ℝ) * (k * u) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range k, (k * u) := by
          apply Finset.sum_le_sum
          intro i hi
          have hgeom : 1 - (1 - u) ^ i = u * ∑ j ∈ Finset.range i, (1 - u) ^ j := by
            have h := geom_sum_mul_neg (1 - u) i
            have hu : 1 - (1 - u) = u := by ring
            rw [hu] at h
            linarith
          rw [hgeom]
          have hs : (∑ j ∈ Finset.range i, (1 - u) ^ j) ≤ i := by
            calc
              _ ≤ ∑ _j ∈ Finset.range i, (1 : ℝ) := by
                apply Finset.sum_le_sum
                intro j hj
                exact pow_le_one₀ ha0 ha1
              _ = i := by simp
          have hik : (i : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hi).le
          nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hs)]
        _ = (k : ℝ) * (k * u) := by simp [mul_comm]
    have hnonneg : 0 ≤ u * ∑ i ∈ Finset.range k, (1 - (1 - u) ^ i) := by
      apply mul_nonneg hu0
      apply Finset.sum_nonneg
      intro i hi
      exact sub_nonneg.mpr (pow_le_one₀ ha0 ha1)
    calc
      u * ∑ i ∈ Finset.range k, (1 - (1 - u) ^ i) ≤ u * ((k : ℝ) * (k * u)) :=
        mul_le_mul_of_nonneg_left hg hu0
      _ = (k : ℝ) ^ 2 * u ^ 2 := by ring

private theorem tendsto_integral_remainder_div_sq {ν : Measure ℤ}
    (hnat : ν {z : ℤ | z < 0} = 0)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ}
    (hu : Tendsto u l (𝓝 0))
    (hu0 : ∀ᶠ i in l, 0 < u i) (hu1 : ∀ᶠ i in l, u i ≤ 1) :
    Tendsto (fun i => ∫ z : ℤ,
      (((1 - u i) ^ z - 1 + u i * (z : ℝ)) / (u i) ^ 2) ∂ν) l
      (𝓝 (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) / 2 ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun z : ℤ => (z : ℝ) ^ 2)
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [hu0, hu1] with i hi hi1
    filter_upwards [ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simp only [zpow_natCast, Int.cast_natCast]
    have hb := one_sub_pow_remainder_bounds hi.le hi1 k
    have hb0 : 0 ≤ (1 - u i) ^ k - 1 + u i * (k : ℝ) := by
      simpa only [mul_comm] using hb.1
    have hb2 : (1 - u i) ^ k - 1 + u i * (k : ℝ) ≤ (k : ℝ) ^ 2 * (u i) ^ 2 := by
      simpa only [mul_comm] using hb.2
    rw [Real.norm_of_nonneg (div_nonneg hb0 (sq_nonneg _)), div_le_iff₀ (sq_pos_of_pos hi)]
    exact hb2
  · exact hsq
  · filter_upwards [ae_natural hnat] with z hz
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    simpa only [zpow_natCast, mul_comm, Int.cast_natCast] using
      tendsto_one_sub_pow_remainder_div_sq hu (hu0.mono fun _ h => h.ne') k

private theorem tendsto_integral_zpow_one_sub_one {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hnat : ν {z : ℤ | z < 0} = 0) :
    Tendsto (fun x : ℝ => ∫ z : ℤ, (1 - x⁻¹) ^ z ∂ν) atTop (𝓝 1) := by
  have hu : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hu' : Tendsto (fun x : ℝ => 1 - x⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu
  have h : Tendsto (fun x : ℝ => ∫ z : ℤ, (1 - x⁻¹) ^ z ∂ν) atTop
      (𝓝 (∫ z : ℤ, (1 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℤ => (1 : ℝ))
    · exact Eventually.of_forall fun _ => by fun_prop
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simp only [zpow_natCast]
      have hi : 0 ≤ x⁻¹ := inv_nonneg.2 (by linarith)
      have hi1 : x⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).2 hx.le
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.2 hi1) k)]
      exact pow_le_one₀ (sub_nonneg.2 hi1) (sub_le_self _ hi)
    · exact integrable_const 1
    · filter_upwards [ae_natural hnat] with z hz
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      simpa using hu'.pow k
  simpa using h

private theorem factorialMoment_eq {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) ν) :
    (∫ z : ℤ, (z : ℝ) * ((z : ℝ) - 1) / 2 ∂ν) =
      (variance ν + mean ν ^ 2 - mean ν) / 2 := by
  have hvar : variance ν = (∫ z : ℤ, (z : ℝ) ^ 2 ∂ν) - mean ν ^ 2 := by
    unfold variance
    have heq : (fun z : ℤ => ((z : ℝ) - mean ν) ^ 2) =
        fun z : ℤ => (z : ℝ) ^ 2 - 2 * mean ν * (z : ℝ) + mean ν ^ 2 := by
      funext z
      ring
    rw [heq, integral_add (f := fun z : ℤ => (z : ℝ) ^ 2 - 2 * mean ν * (z : ℝ))
      (hsq.sub (hint.const_mul _)) (integrable_const _),
      integral_sub hsq (hint.const_mul _), integral_const_mul]
    simp [mean]
    ring
  rw [hvar]
  have heq : (fun z : ℤ => (z : ℝ) * ((z : ℝ) - 1) / 2) =
      fun z : ℤ => ((z : ℝ) ^ 2 - (z : ℝ)) / 2 := by
    funext z
    ring
  rw [heq, integral_div, integral_sub hsq hint]
  simp only [mean]
  ring

end BGW.StableTrees.Attraction.GeneratingFunctionSourceAux
