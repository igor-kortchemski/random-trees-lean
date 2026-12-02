/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Decay and exponential marginal identities force a negative interior exponent. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange.FosterEstimates

private theorem tendsto_measureReal_gt_of_decay {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ) (hX : ∀ s, Measurable (X s))
    (hdecay : ∀ᵐ x ∂μ, Tendsto (fun s => X s x) atTop atBot) (a : ℝ) :
    Tendsto (fun s => μ.real {x | a < X s x}) atTop (𝓝 0) := by
  let E (s : ℝ≥0) := {x | a < X s x}
  have hE (s : ℝ≥0) : MeasurableSet (E s) := measurableSet_lt measurable_const (hX s)
  let I (s : ℝ≥0) := (E s).indicator (fun _ => (1 : ℝ))
  have hI (s : ℝ≥0) : Integrable (I s) μ := (integrable_const 1).indicator (hE s)
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := I) (f := fun _ => (0 : ℝ)) (l := atTop) (fun _ => 1)
    (Eventually.of_forall fun s => (hI s).aestronglyMeasurable)
    (Eventually.of_forall fun s => ae_of_all _ fun x => by
      by_cases hx : x ∈ E s <;> simp [I, hx])
    (integrable_const 1) (by
      filter_upwards [hdecay] with x hx
      refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
      filter_upwards [(tendsto_atBot.1 hx a)] with s hs
      have hnot : x ∉ E s := not_lt.mpr hs
      exact (indicator_of_notMem hnot _).symm)
  simpa only [I, integral_indicator_const _ (hE _), smul_eq_mul, mul_one, integral_zero]
    using hconv

private theorem exists_doubling_bound (ψ : ℝ → ℝ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hlower : ∀ q, 0 < q → q ≤ δ → c * q ^ 2 ≤ ψ q) :
    ∃ q, 0 < q ∧ 2 * q ≤ δ ∧ ψ (2 * q) ≤ 8 * ψ q := by
  by_contra! h
  let q (n : ℕ) := δ / 2 ^ n
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  have hqle (n : ℕ) : q n ≤ δ :=
    div_le_self hδ.le (one_le_pow₀ (by norm_num))
  have hqsucc (n : ℕ) : 2 * q (n + 1) = q n := by
    dsimp [q]
    rw [pow_succ]
    field_simp
  have hupper (n : ℕ) : (8 : ℝ) ^ n * ψ (q n) ≤ ψ δ := by
    induction n with
    | zero => simp [q]
    | succ n ih =>
      have hh := h (q (n + 1)) (hq _) (hqsucc n ▸ hqle n)
      rw [hqsucc n] at hh
      -- A failed doubling estimate makes the next exponent at most one eighth.
      have hr : 8 * ψ (q (n + 1)) ≤ ψ (q n) := hh.le
      rw [pow_succ, mul_assoc]
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ψ δ / (c * δ ^ 2)) (by norm_num : (1 : ℝ) < 2)
  have h := mul_le_mul_of_nonneg_left (hlower (q n) (hq n) (hqle n))
    (show 0 ≤ (8 : ℝ) ^ n by positivity)
  have heq : (8 : ℝ) ^ n * (c * q n ^ 2) = (2 : ℝ) ^ n * (c * δ ^ 2) := by
    have h8 : (8 : ℝ) ^ n = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      rw [show n + n * 2 = 3 * n by omega, pow_mul]
      norm_num
    rw [h8]
    dsimp [q]
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge (h.trans (hupper n))) ((div_lt_iff₀ (by positivity)).mp hn)

/-- A decaying family with exponential marginals has a negative interior Laplace exponent. -/
public theorem exists_negative_exponent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ s, Measurable (X s)) (ψ : ℝ → ℝ) {β : ℝ} (hβ : 0 < β)
    (hdecay : ∀ᵐ x ∂μ, Tendsto (fun s => X s x) atTop atBot)
    (hexp : ∀ q, 0 < q → q ≤ β → ∀ s : ℝ≥0,
      (∫⁻ x, ENNReal.ofReal (Real.exp (q * X s x)) ∂μ) =
        ENNReal.ofReal (Real.exp ((s : ℝ) * ψ q))) :
    ∃ q, 0 < q ∧ q < β ∧ ψ q < 0 := by
  by_contra! hn
  let f (s : ℝ≥0) (q : ℝ) (x : Ω) := Real.exp (q * X s x)
  have hi (s : ℝ≥0) (q : ℝ) (hq : 0 < q) (hqβ : q ≤ β) : Integrable (f s q) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (((hX s).const_mul q).exp.aestronglyMeasurable)
      (ae_of_all _ fun x => (Real.exp_pos (q * X s x)).le)).mp
    exact (hexp q hq hqβ s).trans_ne ENNReal.ofReal_ne_top
  have hI (s : ℝ≥0) (q : ℝ) (hq : 0 < q) (hqβ : q ≤ β) :
      (∫ x, f s q x ∂μ) = Real.exp ((s : ℝ) * ψ q) := by
    have h := hexp q hq hqβ s
    change (∫⁻ x, ENNReal.ofReal (f s q x) ∂μ) = _ at h
    rw [← ofReal_integral_eq_lintegral_ofReal (hi s q hq hqβ)
      (ae_of_all _ fun x => (Real.exp_pos (q * X s x)).le)] at h
    have hnonneg : 0 ≤ ∫ x, f s q x ∂μ :=
      integral_nonneg fun x => (Real.exp_pos (q * X s x)).le
    simpa only [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      using congrArg ENNReal.toReal h
  have hPneg := tendsto_measureReal_gt_of_decay μ X hX hdecay (-1)
  obtain ⟨s, hs, hprob⟩ := ((eventually_ge_atTop (1 : ℝ≥0)).and
    (hPneg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast zero_lt_one.trans_le hs
  let E := {x | X s x ≤ -1}
  have hmE : MeasurableSet E := measurableSet_le (hX s) measurable_const
  have hE : 0 < μ.real E := by
    have heq : E = {x | -1 < X s x}ᶜ := by
      ext x
      change X s x ≤ -1 ↔ ¬ -1 < X s x
      exact not_lt.symm
    rw [heq, measureReal_compl (measurableSet_lt measurable_const (hX s)),
      probReal_univ]
    linarith
  let C := max 1 ((Real.exp (s * ψ β) - 1) / ((s : ℝ) * β))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hup (q : ℝ) (hq : 0 < q) (hqβ : q ≤ β) : ψ q ≤ C * q := by
    let t := q / β
    have ht : 0 ≤ t := (div_pos hq hβ).le
    have ht1 : t ≤ 1 := (div_le_one hβ).mpr hqβ
    have hqt : t * β = q := by dsimp [t]; field_simp
    have hpoint (x : Ω) : f s q x ≤ (1 - t) + t * f s β x := by
      have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (β * X s x))
        (sub_nonneg.mpr ht1) ht (by ring)
      simpa only [f, smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
        ← mul_assoc, hqt] using hc
    have him := integral_mono (hi s q hq hqβ)
      ((integrable_const (1 - t)).add ((hi s β hβ le_rfl).const_mul t)) hpoint
    change (∫ x, f s q x ∂μ) ≤
      ∫ x, (fun _ : Ω => 1 - t) x + (fun y => t * f s β y) x ∂μ at him
    rw [integral_add (integrable_const (1 - t)) ((hi s β hβ le_rfl).const_mul t),
      integral_const_mul, hI s q hq hqβ, hI s β hβ le_rfl] at him
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at him
    have hlinear : ψ q ≤ ((Real.exp (s * ψ β) - 1) / ((s : ℝ) * β)) * q := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (mul_pos hs0 hβ)).mpr
      have he := (Real.add_one_le_exp ((s : ℝ) * ψ q)).trans him
      have he' : (s : ℝ) * ψ q ≤ (q / β) * (Real.exp (s * ψ β) - 1) := by
        dsimp [t] at he
        linarith
      have hm := mul_le_mul_of_nonneg_right he' hβ.le
      rw [mul_assoc (q / β), mul_comm (Real.exp (s * ψ β) - 1),
        ← mul_assoc, div_mul_cancel₀ _ hβ.ne'] at hm
      linarith [hm]
    exact hlinear.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
  let δ := min 1 (β / 2)
  have hδ : 0 < δ := lt_min zero_lt_one (half_pos hβ)
  have hδβ : δ < β := (min_le_right _ _).trans_lt (half_lt_self hβ)
  have hd1 : δ ≤ 1 := min_le_left _ _
  let c := μ.real E / (16 * ((s : ℝ) * Real.exp ((s : ℝ) * (C * β))))
  have hc : 0 < c := by dsimp [c]; positivity
  have hlo (q : ℝ) (hq : 0 < q) (hqδ : q ≤ δ) : c * q ^ 2 ≤ ψ q := by
    let r := q / 2
    have hr : 0 < r := half_pos hq
    have hrβ : r < β := (half_lt_self hq).trans (hqδ.trans_lt hδβ)
    have hqr : r + r = q := by dsimp [r]; ring
    have hsquare (x : Ω) : (f s r x - 1) ^ 2 = f s q x - 2 * f s r x + 1 := by
      have hmul : f s r x * f s r x = f s q x := by
        change Real.exp (r * X s x) * Real.exp (r * X s x) = Real.exp (q * X s x)
        rw [← Real.exp_add, ← add_mul, hqr]
      nlinarith
    have hint : Integrable (fun x => (f s r x - 1) ^ 2) μ := by
      apply ((hi s q hq (hqδ.trans hδβ.le)).sub
        ((hi s r hr hrβ.le).const_mul 2) |>.add (integrable_const 1)).congr
      exact ae_of_all _ fun x => (hsquare x).symm
    have hmoment : (∫ x, (f s r x - 1) ^ 2 ∂μ) ≤ Real.exp ((s : ℝ) * ψ q) - 1 := by
      simp_rw [hsquare]
      have hsI := (hi s q hq (hqδ.trans hδβ.le)).sub ((hi s r hr hrβ.le).const_mul 2)
      change (∫ x, (f s q - (fun y => 2 * f s r y)) x + (fun _ : Ω => (1 : ℝ)) x ∂μ) ≤ _
      rw [integral_add hsI (integrable_const 1)]
      change ((∫ x, f s q x - (fun y => 2 * f s r y) x ∂μ) + ∫ _x, (1 : ℝ) ∂μ) ≤ _
      rw [integral_sub (hi s q hq (hqδ.trans hδβ.le)) ((hi s r hr hrβ.le).const_mul 2),
        integral_const_mul, hI s q hq (hqδ.trans hδβ.le), hI s r hr hrβ.le]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have he : 1 ≤ Real.exp ((s : ℝ) * ψ r) :=
        Real.one_le_exp_iff.mpr (mul_nonneg hs0.le (hn r hr hrβ))
      linarith
    have hsmall : r / 2 ≤ 1 - Real.exp (-r) := by
      have hre : r ≤ 1 := (half_lt_self hq).le.trans (hqδ.trans hd1)
      have he := Real.add_one_le_exp r
      rw [Real.exp_neg]
      have hrec : (Real.exp r)⁻¹ ≤ (1 + r)⁻¹ := by
        exact inv_anti₀ (by positivity) (by linarith)
      have hbr : (1 + r)⁻¹ ≤ 1 - r / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity : 0 < 1 + r)]
        nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hre)]
      linarith
    have hl : (q ^ 2 / 16) * μ.real E ≤ ∫ x, (f s r x - 1) ^ 2 ∂μ := by
      have h := integral_mono ((integrable_const (q ^ 2 / 16)).indicator hmE) hint (fun x => by
        by_cases hx : x ∈ E
        · rw [indicator_of_mem hx]
          have hf : f s r x ≤ Real.exp (-r) :=
            Real.exp_le_exp.mpr (by simpa using
              mul_le_mul_of_nonneg_left (show X s x ≤ -1 from hx) hr.le)
          have hdiff : q / 4 ≤ 1 - f s r x := by dsimp [r] at hsmall; linarith
          nlinarith [sq_nonneg (1 - f s r x - q / 4),
            mul_nonneg hq.le (sub_nonneg.mpr hdiff)]
        · rw [indicator_of_notMem hx]
          exact sq_nonneg _)
      simpa only [integral_indicator_const _ hmE, smul_eq_mul, mul_comm (μ.real E)] using h
    have hu := Real.add_one_le_exp (-((s : ℝ) * ψ q))
    have hgap : Real.exp ((s : ℝ) * ψ q) - 1 ≤
        Real.exp ((s : ℝ) * (C * β)) * ((s : ℝ) * ψ q) := by
      have hpos := mul_nonneg hs0.le (hn q hq (hqδ.trans_lt hδβ))
      have hbnd := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((hup q hq (hqδ.trans hδβ.le)).trans
          (mul_le_mul_of_nonneg_left (hqδ.trans hδβ.le) hC.le)) hs0.le)
      rw [Real.exp_neg] at hu
      have hmul := mul_le_mul_of_nonneg_right hu (Real.exp_pos ((s : ℝ) * ψ q)).le
      rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at hmul
      exact (by nlinarith : Real.exp ((s : ℝ) * ψ q) - 1 ≤
        Real.exp ((s : ℝ) * ψ q) * ((s : ℝ) * ψ q)).trans
        (mul_le_mul_of_nonneg_right hbnd hpos)
    have h := hl.trans (hmoment.trans hgap)
    dsimp [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let W := 2 * Real.exp 8 / (Real.exp 1 - 1)
  have hW : 0 < W := div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  let ε := (Real.exp 1 - 1) / (2 * W)
  have hε : 0 < ε := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)) (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.1
    ((tendsto_measureReal_gt_of_decay μ X hX hdecay 0).eventually (Iio_mem_nhds hε))
  let η := min δ (1 / (C * ((S : ℝ) + 1)))
  have hη : 0 < η := lt_min hδ (by positivity)
  obtain ⟨q, hq, hqη, hdouble⟩ := exists_doubling_bound ψ hc hη
    (fun q hq h => hlo q hq (h.trans ((min_le_left _ _) : η ≤ δ)))
  have hqδ : 2 * q ≤ δ := hqη.trans (min_le_left _ _)
  have hq₁ : q ≤ δ := (by linarith : q ≤ 2 * q).trans hqδ
  have hψq : 0 < ψ q := (mul_pos hc (sq_pos_of_pos hq)).trans_le (hlo q hq hq₁)
  let t : ℝ≥0 := ⟨(ψ q)⁻¹, (inv_pos.mpr hψq).le⟩
  have ht : (t : ℝ) * ψ q = 1 := inv_mul_cancel₀ hψq.ne'
  have htS : S ≤ t := by
    change (S : ℝ) ≤ (ψ q)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ hψq]
    have hq' : q ≤ 1 / (C * ((S : ℝ) + 1)) :=
      (by linarith : q ≤ 2 * q).trans (hqη.trans (min_le_right _ _))
    have hcq := (le_div_iff₀ (by positivity : 0 < C * ((S : ℝ) + 1))).mp hq'
    have hle : (S : ℝ) * ψ q ≤ (S : ℝ) * (C * q) :=
      mul_le_mul_of_nonneg_left (hup q hq (hq₁.trans hδβ.le)) S.2
    have hcq' : (S : ℝ) * (C * q) + C * q ≤ 1 := by linarith only [hcq]
    exact hle.trans ((le_add_of_nonneg_right (mul_nonneg hC.le hq.le)).trans hcq')
  have h2q : 0 < 2 * q := by positivity
  have h2qβ := hqδ.trans hδβ.le
  let H := {x | 0 < X t x}
  have hH : MeasurableSet H := measurableSet_lt measurable_const (hX t)
  have hpoint (x : Ω) : f t q x ≤ 1 + f t (2 * q) x / W + H.indicator (fun _ => W) x := by
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx]
      have he : f t (2 * q) x = (f t q x) ^ 2 := by
        simp only [f, pow_two, ← Real.exp_add]
        ring_nf
      rw [he]
      have hn := sq_nonneg (f t q x - W)
      have hm : (f t q x - (1 + W)) * W ≤ f t q x ^ 2 := by
        nlinarith [mul_nonneg (Real.exp_pos (q * X t x)).le hW.le]
      have h := (le_div_iff₀ hW).mpr hm
      linarith
    · rw [indicator_of_notMem hx, add_zero]
      have hf : f t q x ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hx))
      exact hf.trans (le_add_of_nonneg_right (div_nonneg (Real.exp_pos _).le hW.le))
  have bound := integral_mono (hi t q hq (hq₁.trans hδβ.le))
    (((integrable_const 1).add ((hi t (2 * q) h2q h2qβ).div_const W)).add
      ((integrable_const W).indicator hH)) hpoint
  have hdiv := (hi t (2 * q) h2q h2qβ).div_const W
  change (∫ x, f t q x ∂μ) ≤
    ∫ x, (((fun _ : Ω => (1 : ℝ)) + (fun y => f t (2 * q) y / W)) x) +
      H.indicator (fun _ => W) x ∂μ at bound
  rw [integral_add ((integrable_const 1).add hdiv) ((integrable_const W).indicator hH)] at bound
  change (∫ x, f t q x ∂μ) ≤
    (∫ x, (fun _ : Ω => (1 : ℝ)) x + (fun y => f t (2 * q) y / W) x ∂μ) +
      ∫ x, H.indicator (fun _ => W) x ∂μ at bound
  rw [integral_add (integrable_const 1) hdiv, integral_const, integral_div,
    integral_indicator_const W hH, hI t q hq (hq₁.trans hδβ.le),
    hI t (2 * q) h2q h2qβ, ht] at bound
  simp only [probReal_univ, smul_eq_mul, one_mul] at bound
  have hm2 : Real.exp ((t : ℝ) * ψ (2 * q)) ≤ Real.exp 8 := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hdouble t.2).trans_eq
      (by
        calc
          (t : ℝ) * (8 * ψ q) = 8 * ((t : ℝ) * ψ q) := by ring
          _ = 8 := by rw [ht, mul_one])
  have hHt : μ.real H < ε := hS t htS
  have hcontr := bound.trans_lt
    (add_lt_add_of_le_of_lt (add_le_add_right (div_le_div_of_nonneg_right hm2 hW.le) _)
      (mul_lt_mul_of_pos_right hHt hW))
  have he1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hWratio : Real.exp 8 / W = (Real.exp 1 - 1) / 2 := by
    dsimp [W]
    field_simp [sub_ne_zero.mpr he1.ne']
  have hεW : ε * W = (Real.exp 1 - 1) / 2 := by dsimp [ε]; field_simp
  rw [hWratio, hεW] at hcontr
  linarith

end BGW.Probability.TimeChange.FosterEstimates
