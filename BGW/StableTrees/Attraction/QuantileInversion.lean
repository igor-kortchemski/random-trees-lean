/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.MonotoneDensity
public import BGW.StableTrees.Attraction.Defs
public import BGW.Analysis.AsymptoticInverse

/-!
# Inversion of a regularly varying integer tail

Let `ν` be a probability measure on `ℤ` and `T(x) = ν.real {z | x < z}`.  If `T` is regularly
varying of index `-θ`, `θ > 0`, then the tail quantile `q_n = tailQuantile ν n` satisfies
`q_n → ∞`, `n T(q_n) → 1`; the multiplier quantile `q^c_n = inf {x ≥ 0 | T x ≤ c / n}`
satisfies `n T(q^c_n) → c` and `q^c_n / q_n → c ^ (-1/θ)`; and `q_{⌊λ n⌋} / q_n → λ ^ (1/θ)`.
Adapted from `BGWLeaves/StableAnalysis/QuantileInversion.lean` in the formalization
accompanying [Kortchemski2012] (arXiv:1110.2163v4).

The abstract inversion interface now lives in `BGW.Analysis.AsymptoticInverse`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace BGW.StableTrees.Attraction.QuantileInversion

open BGW.StableTrees.Attraction BGW.StableTrees.Attraction.MonotoneDensity
open BGW.Analysis.RegularVariation BGW.Analysis.AsymptoticInverse
section Measure

variable (ν : Measure ℤ) [IsProbabilityMeasure ν]

private theorem rightTail_tendsto_zero :
    Tendsto (fun n : ℕ => ν {z : ℤ | (n : ℤ) < z}) atTop (𝓝 0) := by
  let s : ℕ → Set ℤ := fun n => {z | (n : ℤ) < z}
  have hanti : Antitone s := by
    intro m n hmn z hz
    change (n : ℤ) < z at hz
    change (m : ℤ) < z
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hz
  have hinter : (⋂ n, s n) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hz' := (Set.mem_iInter.mp hz) (z.natAbs + 1)
    change ((z.natAbs + 1 : ℕ) : ℤ) < z at hz'
    omega
  have hfinite : ν (s 0) ≠ ∞ := measure_ne_top _ _
  have h := tendsto_measure_iInter_atTop (μ := ν) (s := s)
    (fun n => (MeasurableSet.of_discrete : MeasurableSet (s n)).nullMeasurableSet)
    hanti ⟨0, hfinite⟩
  simpa [Function.comp_def, s, hinter] using h

theorem tailData_of_regVary {θ : ℝ} (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    TailData (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) θ where
  nonneg x := measureReal_nonneg
  anti := by
    intro x y hxy
    exact measureReal_mono (fun z hz => lt_of_le_of_lt hxy hz)
  rc := by
    intro x
    refine (continuousWithinAt_const (b := ν.real {z : ℤ | x < (z : ℝ)})).congr_of_eventuallyEq
      ?_ rfl
    filter_upwards [Ico_mem_nhdsGE (show x < (⌊x⌋ : ℝ) + 1 from Int.lt_floor_add_one x)] with y hy
    have hfl : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    have hset : {z : ℤ | y < (z : ℝ)} = {z : ℤ | x < (z : ℝ)} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [← Int.floor_lt, ← Int.floor_lt, hfl]
    simp only [hset]
  tendsto_nat := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (rightTail_tendsto_zero ν)
    refine h.congr (fun n => ?_)
    simp only [Function.comp, measureReal_def]
    congr 2
    ext z
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  theta_pos := hθ
  rv := hT

/-- Multiplier quantile `inf {x ≥ 0 | P[W > x] ≤ c / n}`. -/
noncomputable def multQuantile (c : ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ ν.real {z : ℤ | x < (z : ℝ)} ≤ c / n}

omit [IsProbabilityMeasure ν] in
theorem tailQuantile_eq (n : ℕ) :
    tailQuantile ν n = levelQuantile (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (1 / n) := rfl

omit [IsProbabilityMeasure ν] in
theorem multQuantile_eq (c : ℝ) (n : ℕ) :
    multQuantile ν c n = levelQuantile (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (c / n) := rfl

variable {ν}
variable {θ : ℝ}

/-- (a) The tail quantile tends to infinity. -/
theorem tailQuantile_tendsto_atTop (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Tendsto (fun n : ℕ => tailQuantile ν n) atTop atTop := by
  have h := tailData_of_regVary ν hθ hT
  have ha : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < 1 / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  exact (h.level_seq ha hpos).1

/-- (b) `n * T(q_n) → 1`. -/
theorem tailQuantile_mul_tail (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | tailQuantile ν n < (z : ℝ)}) atTop
      (𝓝 1) :=
  (tailData_of_regVary ν hθ hT).level_mul_tail one_pos

/-- (c) The multiplier quantile tends to infinity. -/
theorem multQuantile_tendsto_atTop (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) {c : ℝ}
    (hc : 0 < c) : Tendsto (fun n : ℕ => multQuantile ν c n) atTop atTop := by
  have h := tailData_of_regVary ν hθ hT
  have ha : Tendsto (fun n : ℕ => c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < c / (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  exact (h.level_seq ha hpos).1

/-- (c) `n * T(q^c_n) → c`. -/
theorem multQuantile_mul_tail (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {z : ℤ | multQuantile ν c n < (z : ℝ)}) atTop
      (𝓝 c) :=
  (tailData_of_regVary ν hθ hT).level_mul_tail hc

/-- (c) `q^c_n / q_n → c ^ (-1/θ)`. -/
theorem multQuantile_div_tailQuantile (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun n : ℕ => multQuantile ν c n / tailQuantile ν n) atTop
      (𝓝 (c ^ (-1 / θ))) :=
  (tailData_of_regVary ν hθ hT).ratio_tendsto (tailQuantile_tendsto_atTop hθ hT) hc
    ((tailData_of_regVary ν hθ hT).level_ratio_one hc)

/-- (d) `q_{⌊λ n⌋} / q_n → λ ^ (1/θ)`. -/
theorem tailQuantile_floor_div_tailQuantile (hθ : 0 < θ)
    (hT : IsRegVaryAtTop (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-θ)) {l : ℝ}
    (hl : 0 < l) :
    Tendsto (fun n : ℕ => tailQuantile ν ⌊l * n⌋₊ / tailQuantile ν n) atTop
      (𝓝 (l ^ (1 / θ))) := by
  have h := tailData_of_regVary ν hθ hT
  have hb := h.level_mul_tail one_pos
  have hm : Tendsto (fun n : ℕ => ⌊l * n⌋₊) atTop atTop := tendsto_nat_floor_mul_atTop l hl
  have hb2 := hb.comp hm
  have hfl : Tendsto (fun n : ℕ => ((⌊l * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 l) :=
    (tendsto_nat_floor_mul_div_atTop hl.le).comp tendsto_natCast_atTop_atTop
  have hinv := hfl.inv₀ hl.ne'
  have hlim := (hb2.div hb one_ne_zero).mul hinv
  rw [div_one, one_mul] at hlim
  have hc : 0 < l⁻¹ := inv_pos.2 hl
  have hres := h.ratio_tendsto (tailQuantile_tendsto_atTop hθ hT)
    (r := fun n : ℕ => tailQuantile ν ⌊l * n⌋₊) hc (by
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with n hn hmn
      simp only [Function.comp, Pi.div_apply, tailQuantile_eq]
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have hm' : ((⌊l * n⌋₊ : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 := (h.pos
        (levelQuantile (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)})
          (1 / ((⌊l * n⌋₊ : ℕ) : ℝ)))).ne'
      have h2 := (h.pos
        (levelQuantile (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)})
          (1 / (n : ℝ)))).ne'
      field_simp)
  rw [Real.inv_rpow hl.le, neg_div, Real.rpow_neg hl.le, inv_inv] at hres
  exact hres

end Measure

end BGW.StableTrees.Attraction.QuantileInversion
