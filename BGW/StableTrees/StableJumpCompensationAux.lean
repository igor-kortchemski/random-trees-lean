/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableProcessLaw
public import BGW.Skorokhod.Jump
import BGW.StableTrees.StableLawAttraction
import BGW.StableTrees.RealAttractionInteger
import BGW.StableTrees.Attraction.CanonicalAttraction
import BGW.StableTrees.Attraction.DomainCriterion
public import BGW.Probability.Stable.Power
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The largest positive jump of the stable process, via attracted iid step paths. -/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal
open BGW.Skorokhod BGW.Probability.RealWalk

namespace BGW.StableTrees

open Attraction Attraction.LaplaceExpansion BGW.Probability.Stable
open BGW.Probability.RandomWalk (mean)

private theorem exists_normalized_step_tail {θ : ℝ} (hθ : 1 < θ ∧ θ < 2) :
    ∃ (ν : ProbabilityMeasure ℝ) (B : ℕ → ℝ), IsRealStableAttracted ν θ B ∧
      ∀ u > 0, Tendsto (fun n : ℕ => (n : ℝ) * (ν : Measure ℝ).real (Ioi (u * B n)))
        atTop (𝓝 (levyConst θ * u ^ (-θ) / θ)) := by
  obtain ⟨μ, b, hb⟩ := exists_stableDomain ⟨hθ.1, hθ.2.le⟩
  let ν := stepLaw μ
  have hint := integrable_stepLaw hb.critical
  have hstep := stepLaw_lt_neg_one μ
  have hatt : IsStableAttracted ν θ (mean ν) b := by
    change IsStableAttracted (stepLaw μ) θ (mean (stepLaw μ)) b
    rw [mean_stepLaw hb.critical]
    exact stableDomain_isStableAttracted hb
  have hT := DomainCriterion.rightTail_regularlyVarying hatt hstep hint
    (fun hs => hθ.2.ne (DomainCriterion.index_eq_two_of_integrable_sq hatt hint hs)) hθ.2
  have hcan := CanonicalAttraction.isStableAttracted_of_regVary_tail hstep hint hθ.1 hθ.2 hT
  rw [mean_stepLaw hb.critical, norming_eq_tailNorming hstep hθ.1 hθ.2 hT] at hcan
  refine ⟨castLaw ν, tailNorming ν θ, hcan.isRealStableAttracted, ?_⟩
  intro u hu
  have hG : Real.Gamma (1 - θ) = -θ * Real.Gamma (-θ) := by
    simpa only [show -θ + 1 = 1 - θ by ring] using
      (Real.Gamma_add_one (s := -θ) (by linarith [hθ.1]))
  have hC : -Real.Gamma (1 - θ) ≠ 0 := by
    rw [hG, neg_mul, neg_neg]
    exact mul_ne_zero (by linarith [hθ.1]) (BGW.Analysis.StableKernel.Gamma_neg_pos hθ.1 hθ.2).ne'
  have hlim := (canonical_mul_tail_tendsto hθ.1 hθ.2 hT (inv_pos.mpr hu)).div_const
    (-Real.Gamma (1 - θ))
  rw [Real.inv_rpow hu.le, ← Real.rpow_neg hu.le] at hlim
  have heq : u ^ (-θ) / (-Real.Gamma (1 - θ)) = levyConst θ * u ^ (-θ) / θ := by
    rw [levyConst, hG, neg_mul, neg_neg]
    ring
  rw [heq] at hlim
  apply hlim.congr
  intro n
  rw [mul_right_comm, mul_div_cancel_right₀ _ hC]
  congr 1
  change ν.real {z : ℤ | tailNorming ν θ n / u⁻¹ < (z : ℝ)} =
    (ν.map (fun z : ℤ => (z : ℝ))).real (Ioi (u * tailNorming ν θ n))
  simp only [Measure.real]
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Ioi,
    div_inv_eq_mul, mul_comm u]
  rfl

private theorem maxJump_le_iff {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (f : D T ℝ) :
    maxJump f ≤ u ↔ ∀ t : Icc (0 : ℝ) T, f t - Function.leftLim f t ≤ u := by
  let : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  exact ⟨fun h t => (le_max_left _ _).trans ((le_ciSup (bddAbove_maxJump f) t).trans h),
    fun h => ciSup_le fun t => max_le (h t) hu⟩

private theorem realStepPath_jump_le_iff {T u B : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hB : 0 < B) {n : ℕ} (hn : 0 < n) (ω : ℕ → ℝ) :
    maxJump (realStepPath T n B ω) ≤ u ↔
      ∀ j < ⌊(n : ℝ) * T⌋₊, ω j ≤ u * B := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [maxJump_le_iff hT hu]
  let f := realStepPath T n B ω
  have hi (t : Icc (0 : ℝ) T) (ht : 0 < (t : ℝ)) :
      Function.leftLim f t = partialSum ω ⌈(n : ℝ) * (t : ℝ) - 1⌉₊ / B := by
    let k := ⌈(n : ℝ) * (t : ℝ) - 1⌉₊
    have hk : (k : ℝ) < (n : ℝ) * (t : ℝ) := by
      rcases le_or_gt ((n : ℝ) * (t : ℝ)) 1 with h | h
      · have hz : k = 0 := Nat.ceil_eq_zero.mpr (sub_nonpos.mpr h)
        simpa [hz] using mul_pos hnR ht
      · have hh := Nat.ceil_lt_add_one (sub_nonneg.mpr h.le)
        change (k : ℝ) < (n : ℝ) * (t : ℝ) - 1 + 1 at hh
        linarith
    have hk' : (n : ℝ) * (t : ℝ) ≤ (k : ℝ) + 1 := by
      linarith [Nat.le_ceil ((n : ℝ) * (t : ℝ) - 1)]
    let : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt
      ⟨⟨0, le_rfl, hT⟩, ht⟩
    apply leftLim_eq_of_tendsto
    have hleft : ∀ᶠ s : Icc (0 : ℝ) T in 𝓝[<] t, (k : ℝ) < (n : ℝ) * (s : ℝ) :=
      ((show Continuous (fun s : Icc (0 : ℝ) T => (n : ℝ) * (s : ℝ)) by fun_prop).tendsto t
        |>.eventually (lt_mem_nhds hk)).filter_mono nhdsWithin_le_nhds
    apply tendsto_const_nhds.congr'
    filter_upwards [hleft, self_mem_nhdsWithin] with s hks hst
    have hfloor : ⌊(n : ℝ) * (s : ℝ)⌋₊ = k :=
      Nat.floor_eq_on_Ico k _ ⟨hks.le, (mul_lt_mul_of_pos_left hst hnR).trans_le hk'⟩
    change partialSum ω k / B = partialSum ω ⌊(n : ℝ) * (s : ℝ)⌋₊ / B
    rw [hfloor]
  constructor
  · intro h j hj
    have hjt : ((j : ℝ) + 1) / n ≤ T := (div_le_iff₀ hnR).2 (by
      have hh := Nat.floor_le (mul_nonneg hnR.le hT)
      have hj' : (j : ℝ) + 1 ≤ (⌊(n : ℝ) * T⌋₊ : ℝ) := by exact_mod_cast hj
      simpa only [mul_comm, Function.comp_def] using hj'.trans hh)
    let t : Icc (0 : ℝ) T := ⟨((j : ℝ) + 1) / n, by positivity, hjt⟩
    have ht : 0 < (t : ℝ) := by dsimp [t]; positivity
    have hnt : (n : ℝ) * (t : ℝ) = (j : ℝ) + 1 := by dsimp [t]; field_simp
    have ht' := h t
    change f t - Function.leftLim f t ≤ u at ht'
    rw [hi t ht] at ht'
    change partialSum ω ⌊(n : ℝ) * (t : ℝ)⌋₊ / B -
      partialSum ω ⌈(n : ℝ) * (t : ℝ) - 1⌉₊ / B ≤ u at ht'
    rw [hnt, add_sub_cancel_right, Nat.ceil_natCast, ← Nat.cast_succ, Nat.floor_natCast,
      ← sub_div, partialSum, Finset.sum_range_succ, ← partialSum] at ht'
    rw [add_sub_cancel_left] at ht'
    exact (div_le_iff₀ hB).mp ht'
  · intro h t
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · have hbot : IsBot t := fun s => by
        change (t : ℝ) ≤ (s : ℝ)
        rw [← ht]
        exact s.2.1
      simpa only [leftLim_eq_of_isBot hbot, sub_self] using hu
    change f t - Function.leftLim f t ≤ u
    rw [hi t ht]
    let k := ⌈(n : ℝ) * (t : ℝ) - 1⌉₊
    let j := ⌊(n : ℝ) * (t : ℝ)⌋₊
    have hj : (j : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le (mul_nonneg hnR.le ht.le)
    have hj' : (n : ℝ) * (t : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkj : k ≤ j := Nat.ceil_le.mpr (by linarith)
    have hjk : j ≤ k + 1 := by
      have hh := Nat.le_ceil ((n : ℝ) * (t : ℝ) - 1)
      exact_mod_cast (show (j : ℝ) ≤ (k : ℝ) + 1 by linarith)
    change partialSum ω j / B - partialSum ω k / B ≤ u
    rcases Nat.eq_or_lt_of_le hkj with he | he
    · rwa [he, sub_self]
    have hkn : k < ⌊(n : ℝ) * T⌋₊ :=
      he.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hnR.le))
    have hsucc : j = k + 1 := by omega
    rw [hsucc, ← sub_div, partialSum, Finset.sum_range_succ, ← partialSum, add_sub_cancel_left]
    exact (div_le_iff₀ hB).mpr (h k hkn)

private theorem measure_maxJump_stepPathLaw {ν : ProbabilityMeasure ℝ} {B : ℕ → ℝ}
    {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) {n : ℕ} (hn : 0 < n) (hB : 0 < B n) :
    (stepPathLaw ν T B n : Measure (D T ℝ)) {f | maxJump f ≤ u} =
      ((ν : Measure ℝ) (Iic (u * B n))) ^ ⌊(n : ℝ) * T⌋₊ := by
  rw [coe_stepPathLaw, Measure.map_apply (measurable_realStepPath T n (B n))
    (measurableSet_le lipschitzWith_two_maxJump.continuous.measurable measurable_const)]
  rw [show realStepPath T n (B n) ⁻¹' {f | maxJump f ≤ u} =
      ⋂ j ∈ Finset.range ⌊(n : ℝ) * T⌋₊, (fun ω : ℕ → ℝ => ω j) ⁻¹' Iic (u * B n) by
    ext ω
    simpa only [mem_preimage, mem_ofPred_eq, mem_iInter, Finset.mem_range, mem_Iic] using
      realStepPath_jump_le_iff hT hu hB hn ω]
  rw [(iIndepFun_coord ν).measure_inter_preimage_eq_mul _
    (fun _ _ => measurableSet_Iic)]
  simp_rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic, map_coord]
  simp

private theorem tendsto_measure_maxJump_stepPathLaw {ν : ProbabilityMeasure ℝ} {B : ℕ → ℝ}
    {T u c : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (htail : Tendsto (fun n : ℕ => (n : ℝ) * (ν : Measure ℝ).real (Ioi (u * B n)))
      atTop (𝓝 c)) :
    Tendsto (fun n => (stepPathLaw ν T B n : Measure (D T ℝ)) {f | maxJump f ≤ u})
      atTop (𝓝 (ENNReal.ofReal (Real.exp (-(T * c))))) := by
  let p (n : ℕ) := (ν : Measure ℝ).real (Ioi (u * B n))
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto
    (show Tendsto (fun n : ℕ => (n : ℝ) * -p n) atTop (𝓝 (-c)) by
      simpa only [mul_neg] using htail.neg)
  have hratio : Tendsto (fun n : ℕ => (⌊(n : ℝ) * T⌋₊ : ℝ) / n) atTop (𝓝 T) := by
    simpa only [mul_comm, Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) hT).comp tendsto_natCast_atTop_atTop
  have hlim := (hpow.rpow hratio (Or.inl (Real.exp_ne_zero _)))
  rw [← Real.exp_mul, show -c * T = -(T * c) by ring] at hlim
  apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).congr'
  filter_upwards [eventually_gt_atTop 0, hB] with n hn hnB
  have he : 1 + -p n = (ν : Measure ℝ).real (Iic (u * B n)) := by
    dsimp [p]
    rw [← compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi, sub_eq_add_neg]
  have hpos : 0 ≤ 1 + -p n := he ▸ measureReal_nonneg
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change ENNReal.ofReal (((1 + -p n) ^ n) ^ ((⌊(n : ℝ) * T⌋₊ : ℝ) / n)) = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos, mul_div_cancel₀ _ hnR,
    Real.rpow_natCast, ENNReal.ofReal_pow hpos, he, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _), measure_maxJump_stepPathLaw hT hu hn hnB]

/-- The law of the largest positive jump on a compact stable path, derived from the
regularly varying right tail of a normalized walk and Skorokhod continuity of the maximum. -/
theorem stableProcessLaw_maxJump_le {θ T u : ℝ} (hθ : 1 < θ ∧ θ < 2)
    (hT : 0 < T) (hu : 0 < u) :
    (stableProcessLaw θ T : Measure (D T ℝ)) {f | maxJump f ≤ u} =
      ENNReal.ofReal (Real.exp (-(T * (levyConst θ * u ^ (-θ) / θ)))) := by
  obtain ⟨ν, B, hB, htail⟩ := exists_normalized_step_tail hθ
  let P : Measure (D T ℝ) := stableProcessLaw θ T
  let F (v : ℝ) : Set (D T ℝ) := {f | maxJump f ≤ v}
  let G (v : ℝ) : Set (D T ℝ) := {f | maxJump f < v}
  let limitCDF (v : ℝ) := ENNReal.ofReal (Real.exp (-(T * (levyConst θ * v ^ (-θ) / θ))))
  have hconv := hB.tendsto_stepPathLaw hT
  have hlim (v : ℝ) (hv : 0 < v) :
      Tendsto (fun n => (stepPathLaw ν T B n : Measure (D T ℝ)) (F v))
        atTop (𝓝 (limitCDF v)) :=
    tendsto_measure_maxJump_stepPathLaw hT.le hv.le hB.pos (htail v hv)
  have hlow : limitCDF u ≤ P (F u) := by
    have hl := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv
      (isClosed_le lipschitzWith_two_maxJump.continuous continuous_const :
        IsClosed (F u))
    rwa [(hlim u hu).limsup_eq] at hl
  refine le_antisymm ?_ hlow
  have hupp (v : ℝ) (huv : u < v) : P (F u) ≤ limitCDF v := by
    have hsub : F u ⊆ G v := fun _ hx => lt_of_le_of_lt hx huv
    have hsub' : G v ⊆ F v := fun f hx => show maxJump f ≤ v from le_of_lt hx
    have hg := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv
      (isOpen_lt lipschitzWith_two_maxJump.continuous continuous_const : IsOpen (G v))
    calc
      P (F u) ≤ P (G v) := measure_mono hsub
      _ ≤ _ := hg
      _ ≤ atTop.liminf (fun n => (stepPathLaw ν T B n : Measure (D T ℝ)) (F v)) :=
        Filter.liminf_le_liminf (Eventually.of_forall fun _ => measure_mono hsub')
      _ = limitCDF v := (hlim v (hu.trans huv)).liminf_eq
  have hc : ContinuousAt limitCDF u := by
    unfold limitCDF
    have hr := Real.continuousAt_rpow_const u (-θ) (Or.inl hu.ne')
    apply ENNReal.continuous_ofReal.continuousAt.comp
    fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt : ContinuousWithinAt limitCDF (Ioi u) u)
  filter_upwards [self_mem_nhdsWithin] with v hv using hupp v hv

end BGW.StableTrees
