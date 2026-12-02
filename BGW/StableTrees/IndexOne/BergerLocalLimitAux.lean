/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.StableTrees.IndexOne.SmallMaximum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Auxiliary estimates for Berger's centered integer local limit
Uniform residual tightness at the common index-one scale and compact-ratio and Potter
comparisons for integer atoms under the local model.
-/
@[expose] public section
namespace BGW.StableTrees.IndexOne
open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open BGW.Probability.OneLargeJump
open BGW.Analysis.RegularVariation.SlowVariation
open BGW.StableTrees.Attraction.TailTransfer (slow_ratio_tendsto)
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
private lemma measureReal_pi_exists_coord_le (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {m : ℕ} (A : ℝ) :
    (Measure.pi fun _ : Fin m => ν).real {y | ∃ i, A < (y i : ℝ)} ≤
      (m : ℝ) * ν.real {z : ℤ | A < (z : ℝ)} := by
  let E : Fin m → Set (Fin m → ℤ) := fun i => {y | A < (y i : ℝ)}
  have hcoord (i : Fin m) : (Measure.pi fun _ : Fin m => ν).real (E i) =
      ν.real {z : ℤ | A < (z : ℝ)} := by
    change (Measure.pi fun _ : Fin m => ν).real
      ((Function.eval i) ⁻¹' {z : ℤ | A < (z : ℝ)}) = _
    rw [← map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
      (measurePreserving_eval (fun _ : Fin m => ν) i).map_eq]
  have hsub : {y : Fin m → ℤ | ∃ i, A < (y i : ℝ)} ⊆ ⋃ i, E i := by
    intro y hy
    obtain ⟨i, hi⟩ := hy
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  calc
    _ ≤ (Measure.pi fun _ : Fin m => ν).real (⋃ i, E i) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ i, (Measure.pi fun _ : Fin m => ν).real (E i) :=
      measureReal_iUnion_fintype_le E
    _ = (m : ℝ) * ν.real {z : ℤ | A < (z : ℝ)} := by
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
/-- Local auxiliary or interface documentation. -/
private lemma truncatedStep_negMgf_le_bennett
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν {z | z < -1} = 0)
    (y β t : ℝ) (hy : 1 ≤ y)
    (hβ : β = ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν) (ht : 0 ≤ t) :
    (∫ z, if (z : ℝ) ≤ y then Real.exp (-t * (((z : ℝ) + 1) - (β + 1)))
        else Real.exp (-t * (1 - (β + 1))) ∂ν) ≤
      1 + ((Real.exp (t * (y + 1)) - 1 - t * (y + 1)) / (y + 1) ^ 2) *
        ((∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
          1 + (β + 1) ^ 2) := by
  let T : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) else 0
  let W : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) + 1 else 1
  let M : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0
  let q : ℝ := β + 1
  let B : ℝ := y + 1; let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let F : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then
    Real.exp (-t * (((z : ℝ) + 1) - (β + 1))) else Real.exp (-t * (1 - (β + 1)))
  let G : ℤ → ℝ := fun z => 1 - t * (W z - q) + A * (M z + 1 + q ^ 2)
  have hFeq (z : ℤ) : F z = Real.exp (-t * (W z - q)) := by
    dsimp [F, W, q]; split_ifs <;> rfl
  change (∫ z, F z ∂ν) ≤ 1 + A * ((∫ z, M z ∂ν) + 1 + q ^ 2)
  have hB : 0 < B := by dsimp [B]; linarith
  have hae : ∀ᵐ (z : ℤ) ∂ν, -1 ≤ (z : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with z hz
    change ¬z < -1 at hz; exact_mod_cast le_of_not_gt hz
  have hWbounds (z : ℤ) (hz : -1 ≤ (z : ℝ)) : 0 ≤ W z ∧ W z ≤ B := by
    dsimp [W, B]; split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith
  have hTbounds (z : ℤ) (hz : -1 ≤ (z : ℝ)) : -1 ≤ T z ∧ T z ≤ y := by
    dsimp [T]; split_ifs with h
    · constructor <;> linarith
    · constructor <;> linarith
  have hWsq (z : ℤ) (hz : -1 ≤ (z : ℝ)) : W z ^ 2 ≤ M z + 1 := by
    dsimp [W, M]; split_ifs with h
    · simp
    · simp
  have hTint : Integrable T ν := by
    apply Integrable.of_bound (by fun_prop) y
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hTbounds z hz
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hWint : Integrable W ν := by
    apply Integrable.of_bound (by fun_prop) B
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hlo]; exact hhi
  have hMint : Integrable M ν := by
    apply Integrable.of_bound (by fun_prop) (B ^ 2)
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    have hM0 : 0 ≤ M z := by dsimp [M]; split_ifs <;> positivity
    have hMW : M z ≤ W z ^ 2 := by dsimp [M, W]; split_ifs <;> simp
    rw [Real.norm_eq_abs, abs_of_nonneg hM0]
    exact hMW.trans ((sq_le_sq₀ hlo (hlo.trans hhi)).2 hhi)
  have hβlow : -1 ≤ β := by
    rw [hβ]; change -1 ≤ ∫ z, T z ∂ν
    have h := integral_mono_ae (integrable_const (-1 : ℝ)) hTint
      (hae.mono fun z hz => (hTbounds z hz).1)
    simpa using h
  have hβhigh : β ≤ y := by
    rw [hβ]; change (∫ z, T z ∂ν) ≤ y
    have h := integral_mono_ae hTint (integrable_const y)
      (hae.mono fun z hz => (hTbounds z hz).2)
    simpa using h
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hqB : q ≤ B := by dsimp [q, B]; linarith
  have hFint : Integrable F ν := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * B))
    filter_upwards [hae] with z hz
    obtain ⟨hlo, hhi⟩ := hWbounds z hz
    rw [hFeq, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
    calc
      -t * (W z - q) = t * (q - W z) := by ring
      _ ≤ t * B := mul_le_mul_of_nonneg_left (by linarith) ht
  have hmean : (∫ z, W z ∂ν) = q := by
    have hpoint : W = fun z => T z + 1 := by
      funext z; dsimp [W, T]; split_ifs <;> simp
    rw [hpoint, integral_add hTint (integrable_const 1)]
    have hT : (∫ z, T z ∂ν) = β := by simpa [T] using hβ.symm
    simp [hT, q]
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B); linarith [Real.add_one_le_exp (t * B)]
  have hGint : Integrable G ν := by
    dsimp [G]; exact ((integrable_const 1).add
      (((hWint.sub (integrable_const q)).const_mul t).neg)).add
      (((hMint.add (integrable_const 1)).add (integrable_const (q ^ 2))).const_mul A)
  calc
    (∫ z, F z ∂ν) ≤ ∫ z, G z ∂ν := by
      apply integral_mono_ae hFint hGint
      filter_upwards [hae] with z hz
      obtain ⟨hlo, hhi⟩ := hWbounds z hz
      have hb := exp_le_bennett (w := q - W z) ht hB (by linarith)
      have hsquare : (q - W z) ^ 2 ≤ M z + 1 + q ^ 2 := by
        have := hWsq z hz
        nlinarith [mul_nonneg hq0 hlo]
      have hmul := mul_le_mul_of_nonneg_right hsquare hA
      rw [hFeq, show -t * (W z - q) = t * (q - W z) by ring]; dsimp [G]; dsimp [A] at hmul ⊢
      linarith
    _ = 1 + A * ((∫ z, M z ∂ν) + 1 + q ^ 2) := by
      calc
        (∫ z, G z ∂ν) = ∫ z, (1 + t * q + A * (1 + q ^ 2)) +
            (-t) * W z + A * M z ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp [G]; ring
        _ = _ := by
          have hc : Integrable (fun _ : ℤ => 1 + t * q + A * (1 + q ^ 2)) ν :=
            integrable_const _
          have htW : Integrable (fun z => (-t) * W z) ν := hWint.const_mul (-t)
          have hAM : Integrable (fun z => A * M z) ν := hMint.const_mul A
          have hadd1 := integral_add (hc.add htW) hAM
          have hadd2 := integral_add hc htW
          have hadd1' : (∫ z, 1 + t * q + A * (1 + q ^ 2) +
              (-t) * W z + A * M z ∂ν) =
              (∫ z, 1 + t * q + A * (1 + q ^ 2) + (-t) * W z ∂ν) +
                ∫ z, A * M z ∂ν := by
            simpa only [Pi.add_apply] using hadd1
          rw [hadd1', hadd2, integral_const_mul, integral_const_mul, hmean, integral_const]
          simp only [probReal_univ, one_smul]; ring
/-- Local auxiliary or interface documentation. -/
private lemma pi_truncatedSum_lower_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν {z | z < -1} = 0)
    (y β s t : ℝ) (j : ℕ) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin j => ν).real
        {x | (∑ i, (x i : ℝ)) - (j : ℝ) * β ≤ -s ∧ ∀ i, (x i : ℝ) ≤ y} ≤
      Real.exp (-t * s) *
        (∫ z, if (z : ℝ) ≤ y then Real.exp (-t * (((z : ℝ) + 1) - (β + 1)))
          else Real.exp (-t * (1 - (β + 1))) ∂ν) ^ j := by
  let μ : Measure (Fin j → ℤ) := Measure.pi fun _ => ν; let E : Set (Fin j → ℤ) :=
    {x | (∑ i, (x i : ℝ)) - (j : ℝ) * β ≤ -s ∧ ∀ i, (x i : ℝ) ≤ y}
  let F : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then
    Real.exp (-t * (((z : ℝ) + 1) - (β + 1))) else Real.exp (-t * (1 - (β + 1)))
  let P : (Fin j → ℤ) → ℝ := fun x => ∏ i, F (x i)
  change μ.real E ≤ Real.exp (-t * s) * (∫ z, F z ∂ν) ^ j
  have hFint : Integrable F ν := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (t * (|β| + 1)))
    have hae : ∀ᵐ (z : ℤ) ∂ν, -1 ≤ (z : ℝ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν] with z hz
      change ¬z < -1 at hz; exact_mod_cast le_of_not_gt hz
    filter_upwards [hae] with z hz
    dsimp [F]; split_ifs with hzy
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        -t * ((z : ℝ) + 1 - (β + 1)) = t * (β - (z : ℝ)) := by ring
        _ ≤ t * (|β| + 1) := mul_le_mul_of_nonneg_left
          (by linarith [le_abs_self β]) ht
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        -t * (1 - (β + 1)) = t * β := by ring
        _ ≤ t * (|β| + 1) := mul_le_mul_of_nonneg_left
          (by linarith [le_abs_self β, abs_nonneg β]) ht
  have hPint : Integrable P μ := by
    exact Integrable.fintype_prod (fun _ => hFint)
  rw [← integral_indicator_one (MeasurableSet.of_discrete (s := E))]
  calc
    (∫ x, E.indicator 1 x ∂μ) ≤ ∫ x, Real.exp (-t * s) * P x ∂μ := by
      apply integral_mono_of_nonneg
      · filter_upwards [] with x
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · exact hPint.const_mul (Real.exp (-t * s))
      · filter_upwards [] with x
        by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx]
          have hx1 : (∑ i, (x i : ℝ)) - (j : ℝ) * β ≤ -s := hx.1
          have hx2 : ∀ i, (x i : ℝ) ≤ y := hx.2
          have hprod : P x = Real.exp (∑ i, -t * ((x i : ℝ) - β)) := by
            dsimp [P]; rw [Real.exp_sum]; apply Finset.prod_congr rfl; intro i hi; dsimp [F]
            simp only [hx2 i, ↓reduceIte]; congr 2; ring
          rw [hprod, ← Real.exp_add]
          have hid : -t * s + ∑ i, -t * ((x i : ℝ) - β) =
              -t * (((∑ i, (x i : ℝ)) - (j : ℝ) * β) + s) := by
            simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          rw [hid]; simpa using Real.one_le_exp (mul_nonneg ht (neg_nonneg.mpr (by linarith)))
        · rw [Set.indicator_of_notMem hx]
          have hP : 0 ≤ P x := by dsimp [P, F]; positivity
          positivity
    _ = Real.exp (-t * s) * (∫ z, F z ∂ν) ^ j := by
      rw [integral_const_mul]; dsimp [P, μ]; rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
/-- Local auxiliary or interface documentation. -/
private lemma fukNagaev_truncated_lower_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν : ν {z | z < -1} = 0)
    (y s V β : ℝ) (m j : ℕ) (hy : 1 ≤ y) (hs : 0 < s) (hm : 1 ≤ m) (hjm : j ≤ m)
    (hV : 0 < V)
    (hβ : β = ∫ z, if (z : ℝ) ≤ y then (z : ℝ) else 0 ∂ν)
    (hVmoment : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (β + 1) ^ 2 ≤ V) :
    (Measure.pi fun _ : Fin j => ν).real
        {x | (∑ i, (x i : ℝ)) - (j : ℝ) * β ≤ -s ∧ ∀ i, (x i : ℝ) ≤ y} ≤
      Real.exp (s / (y + 1)) *
        (1 + s * (y + 1) / ((m : ℝ) * V)) ^ (-(s / (y + 1))) := by
  let B : ℝ := y + 1; let R : ℝ := s * B / ((m : ℝ) * V); let t : ℝ := Real.log (1 + R) / B
  let I : ℝ := ∫ z, if (z : ℝ) ≤ y then Real.exp (-t * (((z : ℝ) + 1) - (β + 1)))
    else Real.exp (-t * (1 - (β + 1))) ∂ν
  let A : ℝ := (Real.exp (t * B) - 1 - t * B) / B ^ 2
  let M : ℝ := (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
    1 + (β + 1) ^ 2
  have hB : 0 < B := by dsimp [B]; linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hR : 0 < R := by dsimp [R]; positivity
  have hlog : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have ht : 0 ≤ t := div_nonneg hlog hB.le
  have hA : 0 ≤ A := by
    apply div_nonneg _ (sq_nonneg B); linarith [Real.add_one_le_exp (t * B)]
  have hI : 0 ≤ I := by
    apply integral_nonneg; intro z; dsimp [I]; split_ifs <;> positivity
  have hbase : I ≤ 1 + A * V := by
    have h := truncatedStep_negMgf_le_bennett ν hν y β t hy hβ ht
    change I ≤ 1 + A * M at h
    have hmul := mul_le_mul_of_nonneg_left hVmoment hA
    change M ≤ V at hVmoment; linarith
  have htB : t * B = Real.log (1 + R) := by dsimp [t]; field_simp [hB.ne']
  have hres : Real.exp (t * B) - 1 - t * B ≤ R := by
    rw [htB, Real.exp_log (by linarith : 0 < 1 + R)]; linarith
  have hAle : A ≤ R / B ^ 2 := by
    exact div_le_div_of_nonneg_right hres (sq_nonneg B)
  have hjcast : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
  have hjexp : (j : ℝ) * R * V / B ^ 2 ≤ s / B := by
    calc
      (j : ℝ) * R * V / B ^ 2 = (j : ℝ) * (R * V / B ^ 2) := by ring
      _ ≤ (m : ℝ) * (R * V / B ^ 2) := by
        apply mul_le_mul_of_nonneg_right hjcast; positivity
      _ = s / B := by
        dsimp [R]; field_simp [hB.ne', hm0.ne', hV.ne']
  have hneg : Real.exp (-t * s) = (1 + R) ^ (-(s / B)) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + R)]; congr 1; dsimp [t]; ring
  calc
    (Measure.pi fun _ : Fin j => ν).real
        {x | (∑ i, (x i : ℝ)) - (j : ℝ) * β ≤ -s ∧ ∀ i, (x i : ℝ) ≤ y} ≤
        Real.exp (-t * s) * I ^ j := pi_truncatedSum_lower_le ν hν y β s t j ht
    _ ≤ Real.exp (-t * s) * (1 + A * V) ^ j := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _); exact pow_le_pow_left₀ hI hbase j
    _ ≤ Real.exp (-t * s) * (Real.exp (A * V)) ^ j := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply pow_le_pow_left₀ (by positivity) _ j; linarith [Real.add_one_le_exp (A * V)]
    _ = Real.exp (-t * s) * Real.exp ((j : ℝ) * (A * V)) := by
      rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (-t * s) * Real.exp ((j : ℝ) * R * V / B ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _); apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hAle
        (mul_nonneg (Nat.cast_nonneg j) hV.le)
      calc
        (j : ℝ) * (A * V) = (j : ℝ) * V * A := by ring
        _ ≤ (j : ℝ) * V * (R / B ^ 2) := hmul
        _ = (j : ℝ) * R * V / B ^ 2 := by ring
    _ ≤ Real.exp (-t * s) * Real.exp (s / B) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hjexp) (Real.exp_nonneg _)
    _ = Real.exp (s / (y + 1)) *
        (1 + s * (y + 1) / ((m : ℝ) * V)) ^ (-(s / (y + 1))) := by
      change Real.exp (-t * s) * Real.exp (s / B) =
        Real.exp (s / B) * (1 + R) ^ (-(s / B))
      rw [hneg, mul_comm]
private noncomputable def bergerStrictTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  ν.real {z : ℤ | x < (z : ℝ)}
private noncomputable def bergerScaledStrictTail (ν : Measure ℤ) (x : ℝ) : ℝ :=
  x * bergerStrictTail ν x
private lemma bergerStrictTail_antitone (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Antitone (bergerStrictTail ν) := by
  intro x y hxy; exact measureReal_mono (fun z hz => hxy.trans_lt hz) (measure_ne_top ν _)
private lemma bergerStrictTail_nonneg (ν : Measure ℤ) (x : ℝ) : 0 ≤ bergerStrictTail ν x :=
  measureReal_nonneg
private lemma bergerScaledStrictTail_pos {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {x : ℝ} (hx : 0 < x) : 0 < bergerScaledStrictTail ν x :=
  mul_pos hx (hν.tail_pos x)
private lemma bergerScaledStrictTail_measurable (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    Measurable (bergerScaledStrictTail ν) :=
  measurable_id.mul (bergerStrictTail_antitone ν).measurable
private lemma bergerScaledStrictTail_mul_self_tendsto {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) :
    Tendsto (fun x : ℝ => x * bergerScaledStrictTail ν x) atTop atTop := by
  have h := BGW.Analysis.RegularVariation.SlowVariation.slow_rpow_mul_tendsto_atTop
    (bergerScaledStrictTail_measurable ν)
    (fun x hx => mul_nonneg hx.le (bergerStrictTail_nonneg ν x))
    hν.scaledTail_slowlyVarying one_pos
  simpa only [Real.rpow_one, bergerScaledStrictTail, bergerStrictTail] using h
/-- Local auxiliary or interface documentation. -/
private lemma berger_truncMean_eq_oneSided {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {r : ℝ} (hr : 1 ≤ r) :
    truncMean ν r = ∫ z, if (z : ℝ) ≤ r then (z : ℝ) else 0 ∂ν := by
  unfold truncMean; apply integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hν.skipFree] with z hz
  have hz' : -1 ≤ z := by exact_mod_cast le_of_not_gt hz
  by_cases hz0 : 0 ≤ z
  · rw [abs_of_nonneg (by exact_mod_cast hz0 : (0 : ℝ) ≤ z)]
  · have hzm1 : z = -1 := by omega
    subst z
    norm_num; simp [show (-1 : ℝ) ≤ r by linarith]; exact hr
private lemma berger_truncMean_abs_le_integral_abs {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {y : ℝ} (hy : 1 ≤ y) :
    |truncMean ν y| ≤ ∫ z, |(z : ℝ)| ∂ν := by
  rw [berger_truncMean_eq_oneSided hν hy]
  let f : ℤ → ℝ := fun z => if (z : ℝ) ≤ y then (z : ℝ) else 0
  have hfint : Integrable (fun z => ‖f z‖) ν := by
    apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
    filter_upwards [] with z
    dsimp [f]; split_ifs <;> simp
  calc
    |∫ z, f z ∂ν| = ‖∫ z, f z ∂ν‖ := Real.norm_eq_abs _
    _ ≤ ∫ z, ‖f z‖ ∂ν := norm_integral_le_integral_norm f
    _ ≤ ∫ z, |(z : ℝ)| ∂ν := by
      apply integral_mono_ae hfint hν.integrable.norm
      filter_upwards [] with z
      dsimp [f]; split_ifs <;> simp
private lemma berger_trunc_envelope_le {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {D₀ A₂ M Cₚ Rₚ : ℝ}
    (hMoment : ∀ y : ℝ, A₂ ≤ y →
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
        D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}))
    (hCₚ : 0 < Cₚ)
    (hPot : ∀ x y : ℝ, Rₚ ≤ x → x ≤ y →
      Cₚ⁻¹ * (y / x) ^ (-(1 / 2 : ℝ)) ≤
        bergerScaledStrictTail ν y / bergerScaledStrictTail ν x ∧
      bergerScaledStrictTail ν y / bergerScaledStrictTail ν x ≤ Cₚ * (y / x) ^ (1 / 2 : ℝ))
    {a y : ℝ} (hyA : A₂ ≤ y) (hRpa : Rₚ ≤ a) (ha0 : 0 < a) (ha1 : 1 ≤ a)
    (hMdef : M = ∫ z, |(z : ℝ)| ∂ν) (hay : a ≤ y)
    (hscaled : 2 * Cₚ ≤ a * bergerScaledStrictTail ν a) :
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
      1 + (truncMean ν y + 1) ^ 2 ≤
        (D₀ + (1 + M) ^ 2 + 2) * y * bergerScaledStrictTail ν y := by
  have hy1 : 1 ≤ y := ha1.trans hay
  have hy0 : 0 < y := ha0.trans_le hay
  have hSaa : 0 < bergerScaledStrictTail ν a := bergerScaledStrictTail_pos hν ha0
  have hβabs : |truncMean ν y| ≤ M := by
    rw [hMdef]; exact berger_truncMean_abs_le_integral_abs hν hy1
  have hβsq : (truncMean ν y + 1) ^ 2 ≤ (1 + M) ^ 2 := by
    have hβlow := neg_le_of_abs_le hβabs
    have hβhigh := le_of_abs_le hβabs
    nlinarith [sq_nonneg (truncMean ν y - M), sq_nonneg (M + 1)]
  have hm := hMoment y hyA
  have hqp : a / y ≤ (y / a) ^ (-(1 / 2 : ℝ)) := by
    have hbase : 1 ≤ y / a := (one_le_div₀ ha0).mpr hay
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase
      (show (-1 : ℝ) ≤ -(1 / 2 : ℝ) by norm_num)
    calc
      a / y = (y / a)⁻¹ := by field_simp [ha0.ne', hy0.ne']
      _ = (y / a) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ (y / a) ^ (-(1 / 2 : ℝ)) := hpow
  have hp := (hPot a y hRpa hay).1
  have hlow : Cₚ⁻¹ * (a / y) ≤ bergerScaledStrictTail ν y / bergerScaledStrictTail ν a :=
    (mul_le_mul_of_nonneg_left hqp (inv_nonneg.mpr hCₚ.le)).trans hp
  have hmul := mul_le_mul_of_nonneg_right hlow (mul_nonneg hy0.le hSaa.le)
  have hEqL : (Cₚ⁻¹ * (a / y)) * (y * bergerScaledStrictTail ν a) =
      Cₚ⁻¹ * (a * bergerScaledStrictTail ν a) := by field_simp [hy0.ne']
  have hEqR : (bergerScaledStrictTail ν y / bergerScaledStrictTail ν a) *
      (y * bergerScaledStrictTail ν a) = y * bergerScaledStrictTail ν y := by
    field_simp [hSaa.ne']
  rw [hEqL, hEqR] at hmul
  have htwo := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hCₚ.le)
  have htwo' : (2 : ℝ) ≤ Cₚ⁻¹ * (a * bergerScaledStrictTail ν a) := by
    calc
      (2 : ℝ) = Cₚ⁻¹ * (2 * Cₚ) := by field_simp [hCₚ.ne']
      _ ≤ _ := htwo
  have htop : (1 : ℝ) ≤ y * bergerScaledStrictTail ν y := by linarith
  have hq : (1 + M) ^ 2 ≤ (1 + M) ^ 2 * (y * bergerScaledStrictTail ν y) := by
    simpa using mul_le_mul_of_nonneg_left htop (sq_nonneg (1 + M))
  have htwoQ : (1 : ℝ) ≤ 2 * (y * bergerScaledStrictTail ν y) := by linarith
  have hm' : (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
      D₀ * (y * bergerScaledStrictTail ν y) := by
    calc
      (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) ≤
          D₀ * y * (y * ν.real {z : ℤ | y < (z : ℝ)}) := hm
      _ = D₀ * (y * bergerScaledStrictTail ν y) := by
        dsimp [bergerScaledStrictTail, bergerStrictTail]; ring
  calc
    (∫ z, if (z : ℝ) ≤ y then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
        1 + (truncMean ν y + 1) ^ 2 ≤
        D₀ * (y * bergerScaledStrictTail ν y) + 1 + (1 + M) ^ 2 :=
      add_le_add (add_le_add hm' le_rfl) hβsq
    _ ≤ D₀ * (y * bergerScaledStrictTail ν y) + 2 * (y * bergerScaledStrictTail ν y) +
        (1 + M) ^ 2 * (y * bergerScaledStrictTail ν y) := by linarith
    _ = (D₀ + (1 + M) ^ 2 + 2) * y * bergerScaledStrictTail ν y := by ring
/-- Uniform residual-maximum tightness at the common index-one scale. For every `κ > 0`, there
are `K > 0` and `N` such that, for every `n ≥ N` and every `m ≤ n`, the `m`-fold product mass of
`∃ i, y i > K * a n` is at most `κ`. The event lives in the `m`-fold product `Fin m → ℤ` for
each `m ≤ n`, hence is empty for `m = 0`. The scale uses `a n`, and all `m ≤ n` share `K` and
`N`. No local model is required. -/
theorem measureReal_pi_max_tight
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, m ≤ n →
      (Measure.pi fun _ : Fin m => ν).real
        {y | ∃ i, K * a n < (y i : ℝ)} ≤ κ := by
  let K := 2 / κ
  have hK : 0 < K := by dsimp [K]; positivity
  have htail := hν.tendsto_rescaled_strictTail ha hK
  have hlim : 1 / K < 2 / K := by rw [div_lt_div_iff_of_pos_right hK]; norm_num
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds hlim))
  refine ⟨K, hK, N, ?_⟩; intro n hn m hmn
  calc
    _ ≤ (m : ℝ) * ν.real {z : ℤ | K * a n < (z : ℝ)} :=
      measureReal_pi_exists_coord_le ν (K * a n)
    _ ≤ (n : ℝ) * ν.real {z : ℤ | K * a n < (z : ℝ)} := by
      gcongr
    _ ≤ κ := by
      have hh := (hN n hn).le
      dsimp [K] at hh ⊢; convert hh using 1; field_simp
private lemma berger_normalized_fuk_le {c K t κ : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hκ : 0 < κ)
    (hKt : 32 * Real.exp 1 ^ 2 / (c * κ ^ 2) ≤ K) (ht0 : 0 < t)
    (ht : t ≤ 2 / K) :
    Real.exp 1 * (1 + c / t) ^ (-1 / 2 : ℝ) ≤ κ / 4 := by
  have hcK : 0 < c * K / 2 := by positivity
  have hinv : c * K / 2 ≤ c / t := by
    calc
      c * K / 2 = c / (2 / K) := by field_simp
      _ ≤ c / t := div_le_div_of_nonneg_left hc.le ht0 ht
  have hb : 1 + c * K / 2 ≤ 1 + c / t := add_le_add_right hinv 1
  have hrw (x : ℝ) (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (√x)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hx,
      ← Real.sqrt_eq_rpow]
  have hp : (1 + c / t) ^ (-1 / 2 : ℝ) ≤ (√(c * K / 2))⁻¹ := by
    calc
      _ ≤ (1 + c * K / 2) ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num)
      _ ≤ (c * K / 2) ^ (-1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = (√(c * K / 2))⁻¹ := hrw _ (by positivity)
  have hmain : Real.exp 1 * (1 + c / t) ^ (-1 / 2 : ℝ) ≤
      Real.exp 1 / √(c * K / 2) := by
    calc
      _ ≤ Real.exp 1 * (√(c * K / 2))⁻¹ :=
        mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
      _ = Real.exp 1 / √(c * K / 2) := by field_simp
  have hKt' : 32 * Real.exp 1 ^ 2 ≤ K * (c * κ ^ 2) :=
    (div_le_iff₀ (by positivity)).mp hKt
  have hs : 4 * Real.exp 1 / κ ≤ √(c * K / 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    rw [show (4 * Real.exp 1 / κ) ^ 2 = 16 * Real.exp 1 ^ 2 / κ ^ 2 by
      field_simp; ring]
    apply (div_le_iff₀ (sq_pos_of_pos hκ)).mpr; nlinarith
  have hlast : Real.exp 1 / √(c * K / 2) ≤ κ / 4 := by
    calc
      _ ≤ Real.exp 1 / (4 * Real.exp 1 / κ) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hs
      _ = κ / 4 := by field_simp [hκ.ne', Real.exp_ne_zero]
  exact hmain.trans hlast
/-- Uniform residual-deviation tightness at the common index-one scale. For every `κ > 0`,
there are `K > 0` and `N` such that, for every `n ≥ N` and every `m ≤ n`, the `m`-fold product
mass of `|∑ y - m * truncMean ν (a n)| > K * a n` is at most `κ`. The sum has exactly `m` terms.
At `m = 0` the event is empty once `a n ≥ 0`. -/
theorem measureReal_pi_deviation_tight
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1))
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, m ≤ n →
      (Measure.pi fun _ : Fin m => ν).real
        {y | K * a n < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν (a n)|} ≤ κ := by
  obtain ⟨cp, hcp, Kp, hKp, Np, hpos⟩ := hν.fukNagaev ha
  obtain ⟨D₀, A₂, hD₀, hA₂, hMoment⟩ := hν.truncSecondMoment_le
  obtain ⟨Cₚ, Rₚ, hCₚ, hRₚ, hPot⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨Kₘ, hKₘ, Nₘ, hmax⟩ := measureReal_pi_max_tight hν ha (κ / 4) (by positivity)
  let M : ℝ := ∫ z, |(z : ℝ)| ∂ν
  let D' : ℝ := D₀ + (1 + M) ^ 2
  let cl : ℝ := 1 / (D' + 2)
  have hM : 0 ≤ M := integral_nonneg fun z => abs_nonneg _
  have hD' : 0 < D' := by dsimp [D']; positivity
  have hcl : 0 < cl := by dsimp [cl]; positivity
  let K := max 2 (max Kp (max Kₘ (max (32 * Real.exp 1 ^ 2 / (cp * κ ^ 2))
    (32 * Real.exp 1 ^ 2 / (cl * κ ^ 2)))))
  have hK : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKpK : Kp ≤ K := (le_max_left Kp _).trans (le_max_right 2 _)
  have hKₘK : Kₘ ≤ K :=
    ((le_max_left Kₘ _).trans (le_max_right Kp _)).trans (le_max_right 2 _)
  have hKcp : 32 * Real.exp 1 ^ 2 / (cp * κ ^ 2) ≤ K :=
    (((le_max_left _ _).trans (le_max_right Kₘ _)).trans
      (le_max_right Kp _)).trans (le_max_right 2 _)
  have hKcl : 32 * Real.exp 1 ^ 2 / (cl * κ ^ 2) ≤ K :=
    (((le_max_right _ _).trans (le_max_right Kₘ _)).trans
      (le_max_right Kp _)).trans (le_max_right 2 _)
  have htail := hν.tendsto_rescaled_strictTail ha hK
  have hhalf : 1 / K < 2 / K := by
    rw [div_lt_div_iff_of_pos_right hK]; norm_num
  have hnorm := htail.eventually (Iio_mem_nhds hhalf)
  have hat := hν.tendsto_scale_atTop ha
  have htop := (bergerScaledStrictTail_mul_self_tendsto hν).comp hat
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ max A₂ 2 ≤ a n ∧ Rₚ ≤ a n ∧
      2 * Cₚ ≤ a n * bergerScaledStrictTail ν (a n) := by
    filter_upwards [eventually_ge_atTop 1, hat.eventually_ge_atTop (max A₂ 2),
      hat.eventually_ge_atTop Rₚ, htop.eventually_ge_atTop (2 * Cₚ)] with
      n hn hna hRp hs
    exact ⟨hn, hna, hRp, by simpa only [Function.comp_apply] using hs⟩
  obtain ⟨Nl, hNl⟩ := eventually_atTop.mp hev
  obtain ⟨Nt, hNt⟩ := eventually_atTop.mp hnorm
  let N := max Np (max Nₘ (max Nl Nt))
  refine ⟨K, hK, N, ?_⟩; intro n hn m hmn
  have hnp : Np ≤ n := (le_max_left Np _).trans hn
  have hnm : Nₘ ≤ n := ((le_max_left Nₘ _).trans (le_max_right Np _)).trans hn
  have hnl : Nl ≤ n :=
    (((le_max_left Nl Nt).trans (le_max_right Nₘ _)).trans (le_max_right Np _)).trans hn
  have hnt : Nt ≤ n :=
    (((le_max_right Nl Nt).trans (le_max_right Nₘ _)).trans (le_max_right Np _)).trans hn
  obtain ⟨hn1, hna, hRp, hscaled⟩ := hNl n hnl
  have ha2 : 2 ≤ a n := (le_max_right A₂ 2).trans hna
  have ha0 : 0 < a n := by linarith
  have ha1 : 1 ≤ a n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hKay : a n ≤ K * a n := by nlinarith
  have hKy : 1 ≤ K * a n := ha1.trans hKay
  have hy0 : 0 < K * a n := mul_pos hK ha0
  let T : ℝ := ν.real {z : ℤ | K * a n < (z : ℝ)}; let t : ℝ := (n : ℝ) * T
  have ht0 : 0 < t := by
    have hT : 0 < T := hν.tail_pos _
    dsimp [t]; positivity
  have ht : t ≤ 2 / K := by
    have hh := (hNt n hnt).le
    simpa only [t, T] using hh
  have hposCap : (Measure.pi fun _ : Fin m => ν).real
      {x | K * a n ≤ (∑ i, (x i : ℝ)) - (m : ℝ) * truncMean ν (a n) ∧
        ∀ i, (x i : ℝ) ≤ K * a n} ≤ κ / 4 := by
    have hh := hpos n hnp m hmn (K * a n) (K * a n)
      ((mul_le_mul_of_nonneg_right hKpK ha0.le).trans_eq (by ring))
      hKay le_rfl
    have heq : Real.exp ((K * a n) / (K * a n)) *
        (1 + cp * (K * a n) / ((n : ℝ) * (K * a n) * T)) ^
          (-((K * a n) / (2 * (K * a n)))) =
        Real.exp 1 * (1 + cp / t) ^ (-1 / 2 : ℝ) := by
      dsimp [t]; field_simp [hy0.ne']
    rw [heq] at hh; exact hh.trans (berger_normalized_fuk_le hcp hK hκ hKcp ht0 ht)
  let β : ℝ := truncMean ν (K * a n); let B : ℝ := K * a n + 1
  let V : ℝ := (D' + 2) * (K * a n) * bergerScaledStrictTail ν (K * a n)
  have hβ : β = ∫ z, if (z : ℝ) ≤ K * a n then (z : ℝ) else 0 ∂ν :=
    berger_truncMean_eq_oneSided hν hKy
  have hV : 0 < V := by
    dsimp [V]
    have hS := bergerScaledStrictTail_pos hν hy0
    positivity
  have hVenv : (∫ z, if (z : ℝ) ≤ K * a n then ((z : ℝ) + 1) ^ 2 else 0 ∂ν) +
      1 + (β + 1) ^ 2 ≤ V := by
    dsimp [V, D', β, M]; exact berger_trunc_envelope_le hν hMoment hCₚ hPot
      (((le_max_left A₂ 2).trans hna).trans hKay) hRp ha0 ha1 rfl hKay hscaled
  have hdiff : 0 ≤ β - truncMean ν (a n) := by
    have hi (r : ℝ) :
        Integrable (fun z : ℤ => if (z : ℝ) ≤ r then (z : ℝ) else 0) ν := by
      apply hν.integrable.norm.mono' Measurable.of_discrete.aestronglyMeasurable
      filter_upwards [] with z
      split_ifs <;> simp
    rw [hβ, berger_truncMean_eq_oneSided hν ha1, ← integral_sub (hi _) (hi _)]
    apply integral_nonneg; intro z; change 0 ≤ (if (z : ℝ) ≤ K * a n then (z : ℝ) else 0) -
      if (z : ℝ) ≤ a n then (z : ℝ) else 0
    by_cases hza : (z : ℝ) ≤ a n
    · have hzy : (z : ℝ) ≤ K * a n := hza.trans hKay
      simp [hza, hzy]
    · by_cases hzy : (z : ℝ) ≤ K * a n
      · simp [hza, hzy]
        have hza' : a n < (z : ℝ) := lt_of_not_ge hza
        exact_mod_cast (ha0.trans hza').le
      · simp [hza, hzy]
  have hlowerCap : (Measure.pi fun _ : Fin m => ν).real
      {x | (∑ i, (x i : ℝ)) - (m : ℝ) * truncMean ν (a n) ≤ -(K * a n) ∧
        ∀ i, (x i : ℝ) ≤ K * a n} ≤ κ / 4 := by
    have hsub : {x : Fin m → ℤ |
        (∑ i, (x i : ℝ)) - (m : ℝ) * truncMean ν (a n) ≤ -(K * a n) ∧
          ∀ i, (x i : ℝ) ≤ K * a n} ⊆
        {x | (∑ i, (x i : ℝ)) - (m : ℝ) * β ≤ -(K * a n) ∧
          ∀ i, (x i : ℝ) ≤ K * a n} := by
      intro x hx; refine ⟨?_, hx.2⟩
      have hh := mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg m)
      dsimp [β] at hh ⊢; linarith [hx.1]
    have hcore := fukNagaev_truncated_lower_le ν hν.skipFree (K * a n)
      (K * a n) V β n m hKy hy0 hn1 hmn hV hβ hVenv
    have hraw := (measureReal_mono hsub (measure_ne_top _ _)).trans hcore
    let r : ℝ := cl * (K * a n) / ((n : ℝ) * (K * a n) * T)
    let R : ℝ := (K * a n) * B / ((n : ℝ) * V)
    have hr0 : 0 < r := by
      dsimp [r]; exact div_pos (mul_pos hcl hy0)
        (mul_pos (mul_pos hn0 hy0) (hν.tail_pos _))
    have hB : 0 < B := by dsimp [B]; positivity
    have hRfactor : R = r * (B / (K * a n)) := by
      have hD2 : D' + 2 ≠ 0 := by positivity
      dsimp [R, r, B, V, bergerScaledStrictTail, bergerStrictTail, cl, T]
      field_simp [hn0.ne', hy0.ne', (hν.tail_pos (K * a n)).ne', hD2]
    have hBy : 1 ≤ B / (K * a n) := by
      dsimp [B]; exact (one_le_div₀ hy0).mpr (by linarith)
    have hrR : r ≤ R := by
      calc
        r = r * 1 := (mul_one r).symm
        _ ≤ r * (B / (K * a n)) := mul_le_mul_of_nonneg_left hBy hr0.le
        _ = R := hRfactor.symm
    have hpow : (1 + R) ^ (-((K * a n) / B)) ≤ (1 + r) ^ (-1 / 2 : ℝ) := by
      calc
        _ ≤ (1 + r) ^ (-((K * a n) / B)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right hrR 1)
            (neg_nonpos.mpr (div_nonneg hy0.le hB.le))
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have hd : (1 / 2 : ℝ) ≤ (K * a n) / B := by
            apply (le_div_iff₀ hB).mpr; dsimp [B]; nlinarith
          linarith)
    calc
      _ ≤ Real.exp ((K * a n) / B) * (1 + R) ^ (-((K * a n) / B)) := hraw
      _ ≤ Real.exp ((K * a n) / B) *
          (1 + r) ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
      _ ≤ Real.exp 1 * (1 + cl / t) ^ (-1 / 2 : ℝ) := by
        have hexp : Real.exp ((K * a n) / B) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr; exact (div_le_one hB).mpr (by dsimp [B]; linarith)
        have heq : (1 + r) ^ (-1 / 2 : ℝ) = (1 + cl / t) ^ (-1 / 2 : ℝ) := by
          dsimp [r, t]; congr 2; field_simp [hy0.ne']
        rw [← heq]; exact mul_le_mul hexp le_rfl (Real.rpow_nonneg (by positivity) _)
          (Real.exp_nonneg _)
      _ ≤ κ / 4 := berger_normalized_fuk_le hcl hK hκ hKcl ht0 ht
  have hmaxK : (Measure.pi fun _ : Fin m => ν).real
      {y | ∃ i, K * a n < (y i : ℝ)} ≤ κ / 4 := by
    apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (hmax n hnm m hmn)
    rintro y ⟨i, hi⟩
    exact ⟨i, (mul_le_mul_of_nonneg_right hKₘK ha0.le).trans_lt hi⟩
  let E : Set (Fin m → ℤ) :=
    {y | K * a n < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν (a n)|}
  let El : Set (Fin m → ℤ) :=
    {x | (∑ i, (x i : ℝ)) - (m : ℝ) * truncMean ν (a n) ≤ -(K * a n) ∧
      ∀ i, (x i : ℝ) ≤ K * a n}
  let Eu : Set (Fin m → ℤ) :=
    {x | K * a n ≤ (∑ i, (x i : ℝ)) - (m : ℝ) * truncMean ν (a n) ∧
      ∀ i, (x i : ℝ) ≤ K * a n}
  let Em : Set (Fin m → ℤ) := {y | ∃ i, K * a n < (y i : ℝ)}
  have hsub : E ⊆ El ∪ (Eu ∪ Em) := by
    intro y hy
    have hdev : K * a n < |(∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν (a n)| := hy
    rcases lt_abs.mp hdev with hu | hl
    · by_cases hc : ∀ i, (y i : ℝ) ≤ K * a n
      · exact Or.inr (Or.inl ⟨hu.le, hc⟩)
      · push Not at hc
        obtain ⟨i, hi⟩ := hc
        exact Or.inr (Or.inr ⟨i, hi⟩)
    · by_cases hc : ∀ i, (y i : ℝ) ≤ K * a n
      · have hl' : (∑ i, (y i : ℝ)) - (m : ℝ) * truncMean ν (a n) ≤
            -(K * a n) := by linarith
        exact Or.inl ⟨hl', hc⟩
      · push Not at hc
        obtain ⟨i, hi⟩ := hc
        exact Or.inr (Or.inr ⟨i, hi⟩)
  change (Measure.pi fun _ : Fin m => ν).real E ≤ κ
  calc
    _ ≤ (Measure.pi fun _ : Fin m => ν).real El +
        ((Measure.pi fun _ : Fin m => ν).real Eu +
          (Measure.pi fun _ : Fin m => ν).real Em) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    _ ≤ κ / 4 + (κ / 4 + κ / 4) := add_le_add hlowerCap (add_le_add hposCap hmaxK)
    _ ≤ κ := by linarith

/-- Singleton mass ratios along integer sequences with a positive limiting ratio. -/
private lemma atom_ratio_nat_tendsto
    (ν : Measure ℤ)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {j k : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atTop)
    (hr : Tendsto (fun n => (k n : ℝ) / (j n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n => ν.real {(k n : ℤ)} / ν.real {(j n : ℤ)})
      atTop (𝓝 ((ρ ^ 2)⁻¹)) := by
  have hjR : Tendsto (fun n => (j n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hLrat : Tendsto (fun n => L (k n) / L (j n)) atTop (𝓝 1) := by
    have h := slow_ratio_tendsto hLmeas (fun x hx => (hpos x hx).le) hLsv hρ hjR hr
    apply h.congr'
    filter_upwards [hjR.eventually_gt_atTop 0] with n hn
    rw [div_mul_cancel₀ _ hn.ne']
  have hratio := (hlocal.comp hk).div (hlocal.comp hj) one_ne_zero
  have hinv := ((tendsto_const_nhds (x := (1 : ℝ))).div hr hρ.ne').pow 2
  have htotal := (hratio.mul hLrat).mul hinv
  have heq : (fun n =>
      (ν.real {(k n : ℤ)} / (L (k n) / (k n : ℝ) ^ 2)) /
        (ν.real {(j n : ℤ)} / (L (j n) / (j n : ℝ) ^ 2)) *
          (L (k n) / L (j n)) * (1 / ((k n : ℝ) / (j n : ℝ))) ^ 2) =ᶠ[atTop]
      (fun n => ν.real {(k n : ℤ)} / ν.real {(j n : ℤ)}) := by
    filter_upwards [hjR.eventually_gt_atTop 0,
      hkR.eventually_gt_atTop 0,
      (hlocal.comp hj).eventually (lt_mem_nhds zero_lt_one)] with n hjn hkn hmass
    have hLjn := (hpos _ hjn).ne'
    have hLkn := (hpos _ hkn).ne'
    have hνjn : ν.real {(j n : ℤ)} ≠ 0 := by
      have hden : 0 < L (j n) / (j n : ℝ) ^ 2 := div_pos (hpos _ hjn) (sq_pos_of_pos hjn)
      exact ((div_pos_iff_of_pos_right hden).mp hmass).ne'
    field_simp [hνjn, hLjn, hLkn, hjn.ne', hkn.ne']
  have hlim := htotal.congr' heq
  convert hlim using 1; field_simp

/-- Uniform upper comparison for singleton masses on a compact ratio interval. -/
private lemma atom_ratio_nat_compact
    (ν : Measure ℤ)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {a b : ℝ} (ha : 0 < a)
    {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j k : ℕ, z n ≤ (j : ℝ) →
      (k : ℝ) / (j : ℝ) ∈ Set.Icc a b →
      ν.real {(k : ℤ)} / ν.real {(j : ℤ)} < (a ^ 2)⁻¹ + η := by
  classical
  by_contra hnot
  have hbad (N : ℕ) : ∃ (n j k : ℕ), N ≤ n ∧ z n ≤ (j : ℝ) ∧
      (k : ℝ) / (j : ℝ) ∈ Set.Icc a b ∧
      (a ^ 2)⁻¹ + η ≤ ν.real {(k : ℤ)} / ν.real {(j : ℤ)} := by
    by_contra hnone
    apply hnot
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn j k hbase hratio
    by_contra herr
    exact hnone ⟨n, j, k, hn, hbase, hratio, le_of_not_gt herr⟩
  choose ns js ks hN hbase hcs herr using hbad
  have hns : Tendsto ns atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hjsN : Tendsto js atTop atTop := tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono hbase (hz.comp hns))
  have hjs : Tendsto (fun n => (js n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hjsN
  obtain ⟨ρ, hρmem, φ, hφ, hρ⟩ := isCompact_Icc.tendsto_subseq hcs
  have hρ0 : 0 < ρ := ha.trans_le hρmem.1
  have hjsSub : Tendsto (fun n => (js (φ n) : ℝ)) atTop atTop := hjs.comp hφ.tendsto_atTop
  have hjsSubN : Tendsto (fun n => js (φ n)) atTop atTop := hjsN.comp hφ.tendsto_atTop
  have hksSub : Tendsto (fun n => (ks (φ n) : ℝ)) atTop atTop := by
    apply (hjsSub.atTop_mul_pos hρ0 hρ).congr'
    filter_upwards [hjsSub.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_def]
    field_simp
  have hksSubN : Tendsto (fun n => ks (φ n)) atTop atTop :=
    tendsto_natCast_atTop_iff.mp hksSub
  have hmass := atom_ratio_nat_tendsto ν hpos hLmeas hLsv hlocal hρ0 hjsSubN hksSubN hρ
  have hρpow : (ρ ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ := by
    apply inv_anti₀ (sq_pos_of_pos ha)
    exact pow_le_pow_left₀ ha.le hρmem.1 2
  have hlt : (ρ ^ 2)⁻¹ < (a ^ 2)⁻¹ + η := by linarith
  obtain ⟨n, hn⟩ := (hmass.eventually (gt_mem_nhds hlt)).exists
  exact (not_lt_of_ge (herr (φ n))) hn

/-- Potter comparison of singleton masses, uniform over all indices above a
fixed positive proportion of the base index. -/
private lemma atom_potter_nat
    (ν : Measure ℤ)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {z : ℕ → ℝ} (hz : Tendsto z atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ j k : ℕ,
      z n ≤ (j : ℝ) → δ * (j : ℝ) ≤ (k : ℝ) →
      ν.real {(k : ℤ)} ≤ C * ν.real {(j : ℤ)} := by
  obtain ⟨P, hP, R, hp⟩ := slow_potter_nat hLmeas
    (fun x hx => (hpos x hx).le) hLsv (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlo := hlocal.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hhi := hlocal.eventually_lt_const (by norm_num : (1 : ℝ) < 2)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlo.and hhi)
  let C := 4 * P * δ ^ (-(5 / 2) : ℝ)
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  let A : ℕ := max R B
  have hbase : ∀ᶠ n : ℕ in atTop,
      max (A : ℝ) 1 ≤ z n ∧ (A : ℝ) ≤ δ * z n :=
    (hz.eventually_ge_atTop _).and ((hz.const_mul_atTop hδ).eventually_ge_atTop _)
  filter_upwards [hbase] with n hn j k hj hjk
  have hjA : (A : ℝ) ≤ (j : ℝ) := (le_max_left _ _).trans (hn.1.trans hj)
  have hkA : (A : ℝ) ≤ (k : ℝ) := hn.2.trans
    ((mul_le_mul_of_nonneg_left hj hδ.le).trans hjk)
  have hj0 : (0 : ℝ) < j := zero_lt_one.trans_le ((le_max_right _ _).trans (hn.1.trans hj))
  have hk0 : (0 : ℝ) < k := (mul_pos hδ hj0).trans_le hjk
  have hjA' : A ≤ j := by exact_mod_cast hjA
  have hkA' : A ≤ k := by exact_mod_cast hkA
  have hLj := hpos (j : ℝ) hj0
  have hLk := hpos (k : ℝ) hk0
  have hMj : 0 < L (j : ℝ) / (j : ℝ) ^ 2 := div_pos hLj (sq_pos_of_pos hj0)
  have hMk : 0 < L (k : ℝ) / (k : ℝ) ^ 2 := div_pos hLk (sq_pos_of_pos hk0)
  have hjloc := hB j ((le_max_right R B).trans hjA')
  have hkloc := hB k ((le_max_right R B).trans hkA')
  simp only [Set.ofPred_eq_eq_singleton] at hjloc hkloc
  have hjk0 : 0 < (k : ℝ) / (j : ℝ) := div_pos hk0 hj0
  have hrδ : δ ≤ (k : ℝ) / (j : ℝ) := (le_div_iff₀ hj0).mpr hjk
  have hpowδ3 : ((k : ℝ) / (j : ℝ)) ^ (-(3 / 2) : ℝ) ≤
      δ ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hδ hrδ (by norm_num)
  have hpowδ5 : ((k : ℝ) / (j : ℝ)) ^ (-(5 / 2) : ℝ) ≤
      δ ^ (-(5 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hδ hrδ (by norm_num)
  have hpowδ35 : δ ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(5 / 2) : ℝ) := by
    calc
      δ ^ (-(3 / 2) : ℝ) = (δ⁻¹) ^ (3 / 2 : ℝ) := by
        rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
      _ ≤ (δ⁻¹) ^ (5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ hδ).mpr hδ1) (by norm_num)
      _ = δ ^ (-(5 / 2) : ℝ) := by
        rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
  have hLratio : L (k : ℝ) / L (j : ℝ) ≤
      P * δ ^ (-(5 / 2) : ℝ) * ((k : ℝ) / (j : ℝ)) ^ 2 := by
    by_cases hkj : (j : ℝ) ≤ (k : ℝ)
    · have hr1 : 1 ≤ (k : ℝ) / (j : ℝ) := (one_le_div₀ hj0).mpr hkj
      have hu := (hp j ((le_max_left R B).trans hjA') _ hr1).2
      rw [mul_div_cancel₀ _ hj0.ne'] at hu
      have hsmall : ((k : ℝ) / (j : ℝ)) ^ (-(3 / 2) : ℝ) ≤ δ ^ (-(5 / 2) : ℝ) :=
        hpowδ3.trans hpowδ35
      have hprof : ((k : ℝ) / (j : ℝ)) ^ (1 / 2 : ℝ) /
          ((k : ℝ) / (j : ℝ)) ^ (2 : ℝ) =
          ((k : ℝ) / (j : ℝ)) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_sub hjk0]
        norm_num
      calc
        L (k : ℝ) / L (j : ℝ) ≤ P * ((k : ℝ) / (j : ℝ)) ^ (1 / 2 : ℝ) := hu
        _ = P * (((k : ℝ) / (j : ℝ)) ^ (-(3 / 2) : ℝ) *
            ((k : ℝ) / (j : ℝ)) ^ 2) := by
          rw [← Real.rpow_two]
          rw [← hprof]
          field_simp
        _ ≤ P * (δ ^ (-(5 / 2) : ℝ) * ((k : ℝ) / (j : ℝ)) ^ 2) := by gcongr
        _ = _ := by ring
    · have hkj' : (k : ℝ) ≤ (j : ℝ) := le_of_not_ge hkj
      have hr1 : 1 ≤ (j : ℝ) / (k : ℝ) := (one_le_div₀ hk0).mpr hkj'
      have hl := (hp k ((le_max_left R B).trans hkA') _ hr1).1
      rw [mul_div_cancel₀ _ hk0.ne', one_div] at hl
      have hq : 0 < ((j : ℝ) / (k : ℝ)) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_pos_of_pos (div_pos hj0 hk0) _
      have hdiv : 0 < L (j : ℝ) / L (k : ℝ) := div_pos hLj hLk
      have hinv := (inv_le_inv₀ hdiv (mul_pos (inv_pos.mpr hP0) hq)).mpr hl
      have hswap : L (k : ℝ) / L (j : ℝ) ≤
          P * ((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) := by
        calc
          L (k : ℝ) / L (j : ℝ) = (L (j : ℝ) / L (k : ℝ))⁻¹ := by field_simp
          _ ≤ (P⁻¹ * ((j : ℝ) / (k : ℝ)) ^ (-(1 / 2) : ℝ))⁻¹ := hinv
          _ = P * ((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [mul_inv, inv_inv, ← Real.rpow_neg (le_of_lt (div_pos hj0 hk0))]
            ring_nf
      have hsmall : ((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) /
          ((k : ℝ) / (j : ℝ)) ^ 2 ≤ δ ^ (-(5 / 2) : ℝ) := by
        have hid : ((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) /
            ((k : ℝ) / (j : ℝ)) ^ 2 =
            ((k : ℝ) / (j : ℝ)) ^ (-(5 / 2) : ℝ) := by
          have hinv : (j : ℝ) / (k : ℝ) = ((k : ℝ) / (j : ℝ))⁻¹ := by
            field_simp
          rw [hinv, Real.inv_rpow hjk0.le, ← Real.rpow_neg hjk0.le,
            ← Real.rpow_two, ← Real.rpow_sub hjk0]
          norm_num
        rw [hid]
        exact hpowδ5
      calc
        L (k : ℝ) / L (j : ℝ) ≤ P * ((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) := hswap
        _ = P * ((((j : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) /
            ((k : ℝ) / (j : ℝ)) ^ 2) * ((k : ℝ) / (j : ℝ)) ^ 2) := by
          field_simp
        _ ≤ P * (δ ^ (-(5 / 2) : ℝ) * ((k : ℝ) / (j : ℝ)) ^ 2) := by gcongr
        _ = _ := by ring
  have hMjile : L (j : ℝ) / (j : ℝ) ^ 2 ≤ 2 * ν.real {(j : ℤ)} := by
    have hh := (lt_div_iff₀ hMj).mp hjloc.1
    linarith
  have hpk : ν.real {(k : ℤ)} ≤ 2 * (L (k : ℝ) / (k : ℝ) ^ 2) :=
    (div_lt_iff₀ hMk).mp hkloc.2 |>.le
  calc
    ν.real {(k : ℤ)} ≤ 2 * (L (k : ℝ) / (k : ℝ) ^ 2) := hpk
    _ = 2 * ((L (k : ℝ) / L (j : ℝ)) / ((k : ℝ) / (j : ℝ)) ^ 2) *
        (L (j : ℝ) / (j : ℝ) ^ 2) := by field_simp
    _ ≤ 2 * (P * δ ^ (-(5 / 2) : ℝ)) * (2 * ν.real {(j : ℤ)}) := by
      have hdiv : L (k : ℝ) / L (j : ℝ) / ((k : ℝ) / (j : ℝ)) ^ 2 ≤
          P * δ ^ (-(5 / 2) : ℝ) := (div_le_iff₀ (sq_pos_of_pos hjk0)).mpr (by
        simpa only [mul_comm] using hLratio)
      gcongr
    _ = C * ν.real {(j : ℤ)} := by dsimp [C]; ring

/-- Compact-ratio comparison for integer atoms under a local model. If `base → ∞`, `0 < r`,
and `η > 0`, then eventually, uniformly in integers `z ≥ base n` and
`(w : ℝ)/(z : ℝ) ∈ [r,s]`, the ratio `ν.real {w} / ν.real {z}` is strictly below
`r⁻² + η`.
The proof chooses the eventual threshold in the positive-atom range and uses the compact interval.
If `r > s`, the interval premise is empty and the statement is vacuous. -/
theorem atom_ratio_compact_of_local
    (ν : Measure ℤ)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {r s : ℝ} (hr : 0 < r)
    {base : ℕ → ℝ} (hbase : Tendsto base atTop atTop) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ z w : ℤ, base n ≤ (z : ℝ) →
      (w : ℝ) / (z : ℝ) ∈ Set.Icc r s →
        ν.real {w} / ν.real {z} < (r ^ 2)⁻¹ + η := by
  filter_upwards [atom_ratio_nat_compact ν hpos hLmeas hLsv hlocal hr hbase η hη,
    hbase.eventually_gt_atTop 0] with n hn hb z w hz hratio
  have hz0 : (0 : ℝ) < z := hb.trans_le hz
  have hw0 : (0 : ℝ) < w := by
    have hh := (le_div_iff₀ hz0).mp hratio.1
    nlinarith [mul_pos hr hz0]
  have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by exact_mod_cast hz0.le)
  have hwNat : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by exact_mod_cast hw0.le)
  have hjcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hzNat
  have hkcast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast hwNat
  have hbase' : base n ≤ ((z.toNat : ℕ) : ℝ) := by rwa [hjcast]
  have hratio' : ((w.toNat : ℕ) : ℝ) / ((z.toNat : ℕ) : ℝ) ∈ Set.Icc r s := by
    rwa [hjcast, hkcast]
  have h := hn z.toNat w.toNat hbase' hratio'
  rwa [hzNat, hwNat] at h

/-- Potter comparison for integer atoms under a local model. If `base → ∞` and `0 < δ`, there
is a positive `C` such that eventually, uniformly in integers `z ≥ base n` and
`δ * z ≤ w`, the atom at `w` is at most `C` times the atom at `z`. No offspring shift or natural
number conversion occurs in either the ratio premise or the atoms. -/
theorem atom_potter_of_local
    (ν : Measure ℤ)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    {base : ℕ → ℝ} (hbase : Tendsto base atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ z w : ℤ,
      base n ≤ (z : ℝ) → δ * (z : ℝ) ≤ (w : ℝ) →
        ν.real {w} ≤ C * ν.real {z} := by
  by_cases hδ1 : δ ≤ 1
  · obtain ⟨C, hC, hbound⟩ := atom_potter_nat ν hpos hLmeas hLsv hlocal hbase hδ hδ1
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, hbase.eventually_gt_atTop 0] with n hn hb z w hz hδw
    have hz0 : (0 : ℝ) < z := hb.trans_le hz
    have hw0 : (0 : ℝ) < w := (mul_pos hδ hz0).trans_le hδw
    have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by exact_mod_cast hz0.le)
    have hwNat : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by exact_mod_cast hw0.le)
    have hjcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hzNat
    have hkcast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast hwNat
    have h := hn z.toNat w.toNat (by rwa [hjcast]) (by rwa [hjcast, hkcast])
    rwa [hzNat, hwNat] at h
  · obtain ⟨C, hC, hbound⟩ :=
      atom_potter_nat ν hpos hLmeas hLsv hlocal hbase zero_lt_one le_rfl
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound, hbase.eventually_gt_atTop 0] with n hn hb z w hz hδw
    have hz0 : (0 : ℝ) < z := hb.trans_le hz
    have hδgt : 1 < δ := lt_of_not_ge hδ1
    have hδw' : (1 : ℝ) * (z : ℝ) ≤ (w : ℝ) := by
      have hh : (z : ℝ) ≤ δ * (z : ℝ) := by nlinarith
      simpa using hh.trans hδw
    have hw0 : (0 : ℝ) < w := by linarith
    have hzNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by exact_mod_cast hz0.le)
    have hwNat : (w.toNat : ℤ) = w := Int.toNat_of_nonneg (by exact_mod_cast hw0.le)
    have hjcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hzNat
    have hkcast : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast hwNat
    have h := hn z.toNat w.toNat (by rwa [hjcast]) (by rwa [hjcast, hkcast])
    rwa [hzNat, hwNat] at h
end
end BGW.StableTrees.IndexOne
