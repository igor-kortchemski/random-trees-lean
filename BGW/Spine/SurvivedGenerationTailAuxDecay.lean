/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.FiniteGeneration
import BGW.StableTrees.Survival
import BGW.StableTrees.OffspringMean
import all BGW.Spine.SurvivedGenerationTailAux
import all BGW.Spine.SurvivedGenerationTailAuxTime
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Uniform Kesten Laplace bound

Private bounds for the size-biased generating-function factors and their product.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.StableTrees BGW.StableTrees.Survival
open scoped ENNReal Topology BigOperators

namespace BGW.Spine.SurvivedGenerationTailDecay

open SurvivedGenerationTailTime

private def biasedPGF (μ : PMF ℕ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    (s : ℝ) : ℝ :=
  ∫ k : ℕ, s ^ (k - 1) ∂(sizeBiased μ.toMeasure hm0 hmfin).toMeasure

private theorem biasedPGF_nonneg {μ : PMF ℕ}
    {hm0 : offspringMean μ.toMeasure ≠ 0} {hmfin : offspringMean μ.toMeasure ≠ ⊤}
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ biasedPGF μ hm0 hmfin s :=
  integral_nonneg fun _ => pow_nonneg hs _

private theorem pow_secant (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (k : ℝ) * a ^ (k - 1) * (b - a) ≤ b ^ k - a ^ k := by
  cases k with
  | zero => simp
  | succ l =>
    simp only [Nat.add_one_sub_one]
    induction l with
    | zero => simp
    | succ l ih =>
      simp only [Nat.cast_succ] at ih ⊢
      have hmul := mul_le_mul_of_nonneg_left ih (ha.trans hab)
      have hlow := mul_le_mul_of_nonneg_right hab
        (show 0 ≤ ((l : ℝ) + 1) * a ^ l * (b - a) by positivity)
      calc
        _ = a * (((l : ℝ) + 1) * a ^ l * (b - a)) + a ^ (l + 1) * (b - a) := by
          rw [pow_succ a l]
          ring
        _ ≤ b * (b ^ (l + 1) - a ^ (l + 1)) + a ^ (l + 1) * (b - a) :=
          add_le_add (hlow.trans hmul) le_rfl
        _ = _ := by
          simp only [pow_succ _ (l + 1)]
          ring

private theorem biasedPGF_secant {μ : PMF ℕ} (hc : IsCritical μ)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    biasedPGF μ hm0 hmfin a * (b - a) ≤ realGF μ b - realGF μ a := by
  let Q := sizeBiased μ.toMeasure hm0 hmfin
  have hA : Integrable (fun k : ℕ => a ^ (k - 1)) Q.toMeasure :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun k => by
        rw [Real.norm_of_nonneg (pow_nonneg ha _)]
        exact pow_le_one₀ ha (hab.trans hb))
  have hs : Summable (fun k : ℕ => (μ k).toReal) :=
    ENNReal.summable_toReal (PMF.tsum_coe_ne_top μ)
  have hgf {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Summable (fun k : ℕ => (μ k).toReal * s ^ k) :=
    hs.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 k))
      (fun k => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs0 hs1))
  have hmean : Summable (fun k : ℕ => (k : ℝ) * (μ k).toReal) := by
    refine ENNReal.summable_toReal (f := fun k : ℕ => (k : ℝ≥0∞) * μ k)
      (by rw [hc]; exact ENNReal.one_ne_top) |>.congr ?_
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hQ (k : ℕ) : (Q k).toReal = (k : ℝ) * (μ k).toReal := by
    have hm := (isCritical_iff_offspringMean_eq_one μ).mp hc
    simp [Q, sizeBiased_apply, hm, PMF.toMeasure_apply_singleton, ENNReal.toReal_mul]
  change (∫ k : ℕ, a ^ (k - 1) ∂Q.toMeasure) * (b - a) ≤ _
  rw [PMF.integral_eq_tsum _ _ hA, ← tsum_mul_right, realGF, realGF,
    ← (hgf (ha.trans hab) hb).tsum_sub (hgf ha (hab.trans hb))]
  simp only [hQ, smul_eq_mul]
  apply Summable.tsum_le_tsum _ _ ((hgf (ha.trans hab) hb).sub (hgf ha (hab.trans hb)))
  · intro k
    have h := mul_le_mul_of_nonneg_left (pow_secant k ha hab)
      (show 0 ≤ (μ k).toReal from ENNReal.toReal_nonneg)
    simpa only [mul_sub, mul_left_comm (μ k).toReal, mul_assoc] using h
  · apply Summable.mul_right
    exact hmean.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha (hab.trans hb)))

private theorem exists_biasedPGF_le_step {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {b : ℝ} (hb1 : 1 ≤ b) (hbα : b < α) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x : ℝ, 0 < x → x ≤ δ →
      biasedPGF μ hm0 hmfin (1 - x) ≤
        ((x - offspringDefect μ x) / x) ^ b := by
  have hder : HasDerivAt (fun c : ℝ => c ^ α) α 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := α) (Or.inl one_ne_zero)
  have hsource : 𝓝[<] (1 : ℝ) ≤ 𝓝[≠] (1 : ℝ) :=
    nhdsWithin_mono _ fun _ hc => ne_of_lt hc
  have hcEv := ((hasDerivAt_iff_tendsto_slope.mp hder).mono_left hsource).eventually
    (lt_mem_nhds hbα)
  have hpos : ∀ᶠ c : ℝ in 𝓝[<] 1, 0 < c :=
    (lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
  obtain ⟨c, hc, hc1, hbc⟩ := (hpos.and (hlt.and hcEv)).exists
  have hbc' : c ^ α < 1 - b * (1 - c) := by
    have hpos : 0 < 1 - c := sub_pos.mpr hc1
    have he : (1 - c ^ α) / (1 - c) > b := by
      convert hbc using 1
      simp only [slope_fun_def_field, Real.one_rpow]
      field_simp [(sub_ne_zero.mpr hc1.ne), hpos.ne']
      ring
    have ht := (lt_div_iff₀ hpos).mp he
    linarith
  have hEv := (tendsto_offspringDefect_ratio_nhdsGT h hc).eventually (gt_mem_nhds hbc')
  obtain ⟨δ, hδ, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hEv
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, ?_⟩
  intro x hx hxδ
  have hx1 : x ≤ 1 := (hxδ.trans (min_le_right _ _)).trans (by norm_num)
  have hcx : c * x ≤ x := mul_le_of_le_one_left hx.le hc1.le
  have hD := offspringDefect_pos h.critical h.nondegenerate hx hx1
  have hDsmall := (div_lt_iff₀ hD).mp (he ⟨hx, hxδ.trans (min_le_left _ _)⟩)
  have hsec := biasedPGF_secant h.critical hm0 hmfin (a := 1 - x) (b := 1 - c * x)
    (by linarith) (by linarith) (sub_le_self _ (mul_nonneg hc.le hx.le))
  have hsec' : biasedPGF μ hm0 hmfin (1 - x) * ((1 - c) * x) ≤
      (1 - c) * x + offspringDefect μ (c * x) - offspringDefect μ x := by
    unfold offspringDefect
    convert hsec using 1 <;> ring
  have hcoef : 0 < (1 - c) * x := mul_pos (sub_pos.mpr hc1) hx
  have hlin : biasedPGF μ hm0 hmfin (1 - x) ≤ 1 - b * (offspringDefect μ x / x) := by
    apply le_of_mul_le_mul_right ?_ hcoef
    calc
      _ ≤ (1 - c) * x + offspringDefect μ (c * x) - offspringDefect μ x := hsec'
      _ ≤ (1 - c) * x + (1 - b * (1 - c)) * offspringDefect μ x -
          offspringDefect μ x := by linarith
      _ = _ := by field_simp; ring
  have hs := SurvivedGenerationTailTime.step_pos h.critical h.nondegenerate ⟨hx, hx1⟩
  rw [SurvivedGenerationTailTime.step_eq] at hs
  have ht : offspringDefect μ x / x ≤ 1 :=
    (div_le_one hx).mpr (by linarith)
  have hbern := one_add_mul_self_le_rpow_one_add (s := -(offspringDefect μ x / x))
    (by linarith) hb1
  refine hlin.trans ?_
  rw [sub_div, div_self hx.ne']
  simpa only [mul_neg, ← sub_eq_add_neg] using hbern

private theorem product_biasedPGF_le {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {b δ : ℝ} (hb : 0 ≤ b) (hδ : δ ≤ 1)
    (hlocal : ∀ x : ℝ, 0 < x → x ≤ δ → biasedPGF μ hm0 hmfin (1 - x) ≤
      ((x - offspringDefect μ x) / x) ^ b)
    {x : ℝ} (hx : 0 < x) (hxδ : x ≤ δ) (n : ℕ) :
    (∏ i ∈ Finset.range n,
      biasedPGF μ hm0 hmfin
        ((offspringGF μ.toMeasure)^[i] (ENNReal.ofReal (1 - x))).toReal) ≤
      (survivalProb μ n / x) ^ b := by
  let y := fun n => (step μ)^[n] x
  have hbound (i : ℕ) := iterate_step_pos_le h.critical h.nondegenerate ⟨hx, hxδ.trans hδ⟩ i
  have heq (i : ℕ) := iterate_step_eq μ ⟨hx.le, hxδ.trans hδ⟩ i
  have hterms (i : ℕ) :
      biasedPGF μ hm0 hmfin
        ((offspringGF μ.toMeasure)^[i] (ENNReal.ofReal (1 - x))).toReal =
        biasedPGF μ hm0 hmfin (1 - y i) := by
    rw [show y i = _ from heq i, sub_sub_cancel]
  simp_rw [hterms]
  have hprod (m : ℕ) :
      (∏ i ∈ Finset.range m, biasedPGF μ hm0 hmfin (1 - y i)) ≤ (y m / x) ^ b := by
    induction m with
    | zero => simp [y, hx.ne']
    | succ m ih =>
      have hym : 0 < y m := (hbound m).1
      have hsym : 0 ≤ 1 - y m :=
        sub_nonneg.mpr ((hbound m).2.trans (hxδ.trans hδ))
      have hsucc : y (m + 1) = y m - offspringDefect μ (y m) := by
        rw [show y (m + 1) = step μ (y m) from Function.iterate_succ_apply' .., step_eq]
      have ht := hlocal (y m) hym ((hbound m).2.trans hxδ)
      rw [← hsucc] at ht
      rw [Finset.prod_range_succ]
      calc
        _ ≤ (y m / x) ^ b * (y (m + 1) / y m) ^ b :=
          mul_le_mul ih ht (biasedPGF_nonneg hsym) (by positivity)
        _ = _ := by
          rw [← Real.mul_rpow (by positivity : 0 ≤ y m / x)
            (div_nonneg (hbound (m + 1)).1.le hym.le)]
          congr 1
          change (y m / x) * (y (m + 1) / y m) = y (m + 1) / x
          field_simp
  refine (hprod n).trans (Real.rpow_le_rpow (div_nonneg (hbound n).1.le hx.le) ?_ hb)
  apply div_le_div_of_nonneg_right _ hx.le
  rw [show y n = _ from heq n, survivalProb_eq_one_sub_iterate]
  apply sub_le_sub_left
  have hg : Monotone (offspringGF μ.toMeasure) := fun _ _ hl => offspringGF_mono _ hl
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (iterate_pgf_mem μ (by
      have hs : 1 - x ≤ 1 := by linarith
      simpa using ENNReal.ofReal_le_ofReal hs) n)
  · exact (hg.iterate n) bot_le

private theorem kesten_laplace_le_of_product {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a)
    (hm0 : offspringMean μ.toMeasure ≠ 0) (hmfin : offspringMean μ.toMeasure ≠ ⊤)
    {β : ℝ} (hβ : 0 < β) (hβα : β < α)
    (hprod : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → s ≤ 1 →
      (∫ T, s ^ generationSize T n ∂treeLaw μ.toMeasure hm0 hmfin) =
        s * ∏ i ∈ Finset.range n, biasedPGF μ hm0 hmfin
          (∫ U, s ^ generationSize U i ∂bienaymeLaw μ.toMeasure)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (lam : ℝ), 1 ≤ lam →
      lam ≤ (survivalProb μ n)⁻¹ →
      (∫ T, Real.exp (-lam * (survivalProb μ n * (generationSize T n : ℝ)))
        ∂treeLaw μ.toMeasure hm0 hmfin) ≤ C / lam ^ β := by
  let b := max 1 β
  have hb : 1 ≤ b := le_max_left _ _
  have hb0 : 0 < b := hβ.trans_le (le_max_right _ _)
  have hbα : b < α := max_lt h.alpha_mem.1 hβα
  obtain ⟨δ, hδ, hδ₂, hlocal⟩ := exists_biasedPGF_le_step h hm0 hmfin hb hbα
  refine ⟨(1 / δ) ^ b, by positivity, ?_⟩
  intro n lam hlam hlam'
  let p := survivalProb μ n
  let z := lam * p
  let s := 1 - δ * z
  let ν := treeLaw μ.toMeasure hm0 hmfin
  have hp : 0 < p := survivalProb_pos h.critical h.nondegenerate n
  have hlam0 := zero_lt_one.trans_le hlam
  have hz : 0 < z := mul_pos hlam0 hp
  have hz1 : z ≤ 1 :=
    (le_mul_inv_iff₀ hp).mp (by simpa only [one_mul] using hlam')
  have hx : 0 < δ * z := mul_pos hδ hz
  have hxδ : δ * z ≤ δ := mul_le_of_le_one_right hδ.le hz1
  have hs0 : 0 ≤ s := sub_nonneg.mpr (hxδ.trans (hδ₂.trans (by norm_num)))
  have hs1 : s ≤ 1 := sub_le_self _ hx.le
  have hses : Real.exp (-z) ≤ s := by
    rw [Real.exp_neg]
    have hexp : 1 + z ≤ Real.exp z := by simpa [add_comm] using Real.add_one_le_exp z
    refine (inv_anti₀ (by positivity : 0 < 1 + z) hexp).trans ?_
    rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < 1 + z)]
    dsimp [s]
    have hδz : δ * (1 + z) ≤ 1 := by
      calc
        _ ≤ (1 / 2 : ℝ) * (1 + z) := mul_le_mul_of_nonneg_right hδ₂ (by positivity)
        _ ≤ 1 := by linarith
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hδz)]
  have hI (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      Integrable (fun T : Tree => r ^ generationSize T n) ν :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_of_countable (fun k : ℕ => r ^ k)).comp
        (measurable_generationSize n)).aestronglyMeasurable
      (Eventually.of_forall fun T => by
        rw [Real.norm_of_nonneg (pow_nonneg hr _)]
        exact pow_le_one₀ hr hr1)
  have heq (T : Tree) : Real.exp (-lam * (p * (generationSize T n : ℝ))) =
      Real.exp (-z) ^ generationSize T n := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [z]
    ring
  have hleft := hI (Real.exp (-z)) (Real.exp_pos _).le (hses.trans hs1)
  calc
    _ = ∫ T, Real.exp (-z) ^ generationSize T n ∂ν :=
      integral_congr_ae (Eventually.of_forall heq)
    _ ≤ ∫ T, s ^ generationSize T n ∂ν :=
      integral_mono hleft (hI s hs0 hs1) (fun T => pow_le_pow_left₀ (Real.exp_pos _).le hses _)
    _ = s * ∏ i ∈ Finset.range n,
        biasedPGF μ hm0 hmfin
          ((offspringGF μ.toMeasure)^[i] (ENNReal.ofReal s)).toReal := by
      rw [hprod n hs0 hs1]
      simp_rw [SurvivedGenerationTailAux.ordinary_generation_pgf μ _ hs0 hs1]
    _ ≤ (p / (δ * z)) ^ b := by
      have hbound := product_biasedPGF_le h hm0 hmfin
        hb0.le (hδ₂.trans (by norm_num)) hlocal hx hxδ n
      have hn : 0 ≤ (p / (δ * z)) ^ b := Real.rpow_nonneg (div_nonneg hp.le hx.le) _
      exact (mul_le_mul_of_nonneg_left hbound hs0).trans (mul_le_of_le_one_left hn hs1)
    _ = (1 / δ) ^ b / lam ^ b := by
      rw [show p / (δ * z) = (1 / δ) / lam by dsimp [z]; field_simp]
      exact Real.div_rpow (by positivity) hlam0.le b
    _ ≤ _ := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hlam (le_max_right _ _))

end BGW.Spine.SurvivedGenerationTailDecay
