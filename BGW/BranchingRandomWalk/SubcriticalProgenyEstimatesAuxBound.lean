/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxTree
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Field.GeomSum

/-!
# Exponential supersolutions and the uniform subcritical progeny tail

Implementation helpers for the subcritical deterministic d-ary progeny estimates, for a
reproduction law with deterministic litters and two exponents `0 < ρ₋ < ρ₊` with unit-or-smaller
exponential intensity, strictly smaller between them. A kinked exponential
`min (exp (θ₁ (y - s))) (exp (θ₂ (y - s)))` with `θ₁ < θ₂` is a supersolution of the one-step
intensity operator with a uniform deficit on `[s - 1, s)`. Sums of such kinks give the sharp
first moment `C exp (ρ₋ y)` and the sharp top moment `C exp (ρ₊ y) exp ((k ρ₋ - ρ₊) L)` of the
number of particles staying in the box `[0, L)`, with `k = ⌊ρ₊ / ρ₋⌋ + 1`; the intermediate
moments use plain exponential supersolutions. With the `ρ₊`-tilted bound `exp (ρ₊ (x - L))` on the
expected number of exits above `L` and `L = log n / ρ₋`, this gives the tail bound
`C exp (ρ₊ x) n ^ (-ρ₊ / ρ₋)` of [Kortchemski2013], Proposition `prop:tails`(ii), following the
structure of its proof (an upper-exit bound and a `k`-th moment bound, [AidekonHuZindy2013],
Proposition 3 and Lemmas 19–20). The `k`-th moment is taken for all particles staying in the box,
without the good/bad split of [AidekonHuZindy2013], and the count is the surviving progeny itself,
without the transfer through first negative particles.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux

open BGW.LocallyFinite

/-! ## Exponential integrals against the intensity -/

private theorem lintegral_ofReal_mul_exp (R : Measure Reproduction) [IsProbabilityMeasure R]
    {a : ℝ} (ha : 0 ≤ a) (θ x : ℝ) :
    (∫⁻ u, ENNReal.ofReal (a * Real.exp (θ * (x + u))) ∂intensity R) =
      ENNReal.ofReal (a * Real.exp (θ * x)) * exponentialIntensity R θ := by
  rw [exponentialIntensity, ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro u
  rw [← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_pos _).le), mul_assoc, ← Real.exp_add,
    mul_add]

private theorem exp_mix_le {θa θb : ℝ} (hθa : 0 ≤ θa) (hθb : 0 ≤ θb) (u v : ℝ) :
    Real.exp (θa * u + θb * v) ≤ Real.exp ((θa + θb) * u) + Real.exp ((θa + θb) * v) := by
  rcases le_total u v with h | h
  · calc Real.exp (θa * u + θb * v) ≤ Real.exp ((θa + θb) * v) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := le_add_of_nonneg_left (Real.exp_pos _).le
  · calc Real.exp (θa * u + θb * v) ≤ Real.exp ((θa + θb) * u) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ _ := le_add_of_nonneg_right (Real.exp_pos _).le

/-- Cross terms over ordered pairs of distinct root children, for exponential weights. -/
private theorem lintegral_cross_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {a₁ a₂ θa θb : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hθa : 0 ≤ θa) (hθb : 0 ≤ θb) (x : ℝ) :
    (∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      ENNReal.ofReal (a₁ * Real.exp (θa * (x + r.2 i.val))) *
        ENNReal.ofReal (a₂ * Real.exp (θb * (x + r.2 i'.val))) ∂R) ≤
      ENNReal.ofReal (a₁ * a₂ * Real.exp ((θa + θb) * x)) * (2 * d) *
        exponentialIntensity R (θa + θb) := by
  let K₀ := ENNReal.ofReal (a₁ * a₂ * Real.exp ((θa + θb) * x))
  let g : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp ((θa + θb) * u))
  have hg : Measurable g := by fun_prop
  have hpt (u v : ℝ) : ENNReal.ofReal (a₁ * Real.exp (θa * (x + u))) *
      ENNReal.ofReal (a₂ * Real.exp (θb * (x + v))) ≤ K₀ * (g u + g v) := by
    have h0 : 0 ≤ a₁ * a₂ * Real.exp ((θa + θb) * x) := by positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg ha₁ (Real.exp_pos _).le),
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul h0]
    apply ENNReal.ofReal_le_ofReal
    have hsplit : a₁ * Real.exp (θa * (x + u)) * (a₂ * Real.exp (θb * (x + v))) =
        a₁ * a₂ * Real.exp ((θa + θb) * x) * Real.exp (θa * u + θb * v) := by
      rw [mul_mul_mul_comm, ← Real.exp_add]
      rw [show a₁ * a₂ * Real.exp ((θa + θb) * x) * Real.exp (θa * u + θb * v) =
        a₁ * a₂ * (Real.exp ((θa + θb) * x) * Real.exp (θa * u + θb * v)) by ring,
        ← Real.exp_add]
      ring_nf
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (exp_mix_le hθa hθb u v) h0
  have hsum (r : Reproduction) : (∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      ENNReal.ofReal (a₁ * Real.exp (θa * (x + r.2 i.val))) *
        ENNReal.ofReal (a₂ * Real.exp (θb * (x + r.2 i'.val)))) ≤
      K₀ * (2 * d) * ∑ i : Fin d, g (r.2 i.val) := by
    calc _ ≤ ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i, K₀ * (g (r.2 i.val) + g (r.2 i'.val)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => hpt _ _
      _ ≤ ∑ i : Fin d, ∑ i' : Fin d, K₀ * (g (r.2 i.val) + g (r.2 i'.val)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.erase_subset i _)
      _ = K₀ * (2 * d) * ∑ i : Fin d, g (r.2 i.val) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc _ ≤ ∫⁻ r, K₀ * (2 * d) * ∑ i : Fin d, g (0 + r.2 i.val) ∂R := by
        refine lintegral_mono fun r => (hsum r).trans_eq ?_
        simp only [zero_add]
    _ = K₀ * (2 * d) * ∫⁻ r, ∑ i : Fin d, g (0 + r.2 i.val) ∂R :=
        lintegral_const_mul _ (Finset.measurable_fun_sum _ fun i _ => hg.comp (by fun_prop))
    _ = K₀ * (2 * d) * exponentialIntensity R (θa + θb) := by
        rw [lintegral_root_sum hR 0 hg, exponentialIntensity]
        simp only [zero_add, g]

/-! ## Kinked exponentials -/

/-- The kinked exponential `min (exp (θ₁ (y - s))) (exp (θ₂ (y - s)))`. -/
private def kink (θ₁ θ₂ s y : ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (Real.exp (θ₁ * (y - s)))) (ENNReal.ofReal (Real.exp (θ₂ * (y - s))))

private theorem measurable_kink (θ₁ θ₂ s : ℝ) : Measurable (kink θ₁ θ₂ s) := by
  unfold kink
  exact (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (θ₁ * (y - s)))).min
    (by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (θ₂ * (y - s))))

private theorem lintegral_exp_shift_le (R : Measure Reproduction) [IsProbabilityMeasure R]
    {θ : ℝ} (hE : exponentialIntensity R θ ≤ 1) (s y : ℝ) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y + u - s))) ∂intensity R) ≤
      ENNReal.ofReal (Real.exp (θ * (y - s))) := by
  have h := lintegral_ofReal_mul_exp R zero_le_one θ (y - s)
  simp only [one_mul] at h
  calc (∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y + u - s))) ∂intensity R) =
        ∫⁻ u, ENNReal.ofReal (Real.exp (θ * (y - s + u))) ∂intensity R := by
        congr 1
        funext u
        ring_nf
    _ = ENNReal.ofReal (Real.exp (θ * (y - s))) * exponentialIntensity R θ := h
    _ ≤ ENNReal.ofReal (Real.exp (θ * (y - s))) * 1 := mul_le_mul_right hE _
    _ = _ := mul_one _

/-- The kinked exponential is a supersolution of the one-step intensity operator, with a uniform
deficit on `[s - 1, s)` coming from the intensity of `[2, ∞)`. -/
private theorem kink_step (R : Measure Reproduction) [IsProbabilityMeasure R] {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₁₂ : θ₁ < θ₂) (hE₁ : exponentialIntensity R θ₁ ≤ 1)
    (hE₂ : exponentialIntensity R θ₂ ≤ 1) (s y : ℝ) :
    (∫⁻ u, kink θ₁ θ₂ s (y + u) ∂intensity R) +
      (Ico (s - 1) s).indicator
        (fun _ => ENNReal.ofReal (Real.exp (θ₂ - θ₁) - 1) * intensity R (Ici 2)) y ≤
      kink θ₁ θ₂ s y := by
  by_cases hy : y ∈ Ico (s - 1) s
  · rw [indicator_of_mem hy]
    have hneg : y - s < 0 := by linarith [hy.2]
    have hkink : kink θ₁ θ₂ s y = ENNReal.ofReal (Real.exp (θ₂ * (y - s))) := by
      unfold kink
      apply min_eq_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [hkink]
    refine le_trans ?_ (lintegral_exp_shift_le R hE₂ s y)
    have hkm : Measurable (fun u => kink θ₁ θ₂ s (y + u)) :=
      (measurable_kink θ₁ θ₂ s).comp (measurable_const.add measurable_id)
    rw [← lintegral_indicator_const (measurableSet_Ici (a := (2 : ℝ)))
      (ENNReal.ofReal (Real.exp (θ₂ - θ₁) - 1)), ← lintegral_add_left hkm]
    apply lintegral_mono
    intro u
    dsimp only
    by_cases hu : u ∈ Ici (2 : ℝ)
    · rw [indicator_of_mem hu]
      have hu2 : (2 : ℝ) ≤ u := hu
      have ht : 1 ≤ y + u - s := by linarith [hy.1]
      have hk : kink θ₁ θ₂ s (y + u) = ENNReal.ofReal (Real.exp (θ₁ * (y + u - s))) := by
        unfold kink
        apply min_eq_left
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        nlinarith
      have hb0 : 1 ≤ Real.exp (θ₂ - θ₁) := Real.one_le_exp (by linarith)
      rw [hk, ← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
      apply ENNReal.ofReal_le_ofReal
      have ha : 1 ≤ Real.exp (θ₁ * (y + u - s)) := Real.one_le_exp (by nlinarith)
      have hb : Real.exp (θ₂ - θ₁) ≤ Real.exp ((θ₂ - θ₁) * (y + u - s)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsplit : Real.exp (θ₂ * (y + u - s)) =
          Real.exp (θ₁ * (y + u - s)) * Real.exp ((θ₂ - θ₁) * (y + u - s)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hb0.trans hb))]
    · rw [indicator_of_notMem hu, add_zero]
      exact min_le_right _ _
  · rw [indicator_of_notMem hy, add_zero]
    exact le_min
      ((lintegral_mono fun u => min_le_left _ _).trans (lintegral_exp_shift_le R hE₁ s y))
      ((lintegral_mono fun u => min_le_right _ _).trans (lintegral_exp_shift_le R hE₂ s y))

/-- A weighted sum of kinks at the integer levels `0, …, J` is a supersolution absorbing the
weights on the unit intervals below the levels. -/
private theorem kinkSum_step (R : Measure Reproduction) [IsProbabilityMeasure R] {θ₁ θ₂ : ℝ}
    (h₁ : 0 ≤ θ₁) (h₁₂ : θ₁ < θ₂) (hE₁ : exponentialIntensity R θ₁ ≤ 1)
    (hE₂ : exponentialIntensity R θ₂ ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hc : c ≤ ENNReal.ofReal (Real.exp (θ₂ - θ₁) - 1) * intensity R (Ici 2))
    (J : ℕ) (w : ℕ → ℝ≥0∞) (y : ℝ) :
    (∫⁻ u, c⁻¹ * ∑ i ∈ Finset.range (J + 1), w i * kink θ₁ θ₂ i (y + u) ∂intensity R) +
      ∑ i ∈ Finset.range (J + 1), (Ico ((i : ℝ) - 1) i).indicator (fun _ => w i) y ≤
      c⁻¹ * ∑ i ∈ Finset.range (J + 1), w i * kink θ₁ θ₂ i y := by
  have hkm (i : ℕ) : Measurable (fun u => kink θ₁ θ₂ i (y + u)) :=
    (measurable_kink θ₁ θ₂ i).comp (measurable_const.add measurable_id)
  have hsm : Measurable (fun u => ∑ i ∈ Finset.range (J + 1), w i * kink θ₁ θ₂ i (y + u)) :=
    Finset.measurable_fun_sum _ fun i _ => (hkm i).const_mul _
  have hint : ∑ i ∈ Finset.range (J + 1), ∫⁻ u, w i * kink θ₁ θ₂ i (y + u) ∂intensity R =
      ∑ i ∈ Finset.range (J + 1), w i * ∫⁻ u, kink θ₁ θ₂ i (y + u) ∂intensity R :=
    Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hkm i)
  have hind : ∑ i ∈ Finset.range (J + 1), (Ico ((i : ℝ) - 1) i).indicator (fun _ => w i) y =
      c⁻¹ * ∑ i ∈ Finset.range (J + 1),
        w i * (Ico ((i : ℝ) - 1) i).indicator (fun _ => c) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hy : y ∈ Ico ((i : ℝ) - 1) i
    · rw [indicator_of_mem hy, indicator_of_mem hy, mul_comm (w i) c, ← mul_assoc,
        ENNReal.inv_mul_cancel hc0 hct, one_mul]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero, mul_zero]
  rw [lintegral_const_mul _ hsm, lintegral_finsetSum _ (fun i _ => (hkm i).const_mul _), hint,
    hind, ← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_right
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  apply mul_le_mul_right
  calc (∫⁻ u, kink θ₁ θ₂ i (y + u) ∂intensity R) +
        (Ico ((i : ℝ) - 1) i).indicator (fun _ => c) y ≤
      (∫⁻ u, kink θ₁ θ₂ i (y + u) ∂intensity R) + (Ico ((i : ℝ) - 1) i).indicator
        (fun _ => ENNReal.ofReal (Real.exp (θ₂ - θ₁) - 1) * intensity R (Ici 2)) y :=
        add_le_add le_rfl (indicator_le_indicator hc)
    _ ≤ _ := kink_step R h₁ h₁₂ hE₁ hE₂ (i : ℝ) y

private theorem sum_kink_le_left {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (J : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (J + 1), kink θ₁ θ₂ i x ≤
      ENNReal.ofReal (Real.exp (θ₁ * x) / (1 - Real.exp (-θ₁))) := by
  have hq0 : 0 ≤ Real.exp (-θ₁) := (Real.exp_pos _).le
  have hq1 : Real.exp (-θ₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑ i ∈ Finset.range (J + 1), Real.exp (-θ₁) ^ i ≤ 1 / (1 - Real.exp (-θ₁)) := by
    rw [Finset.range_eq_Ico]
    calc _ ≤ Real.exp (-θ₁) ^ 0 / (1 - Real.exp (-θ₁)) := geom_sum_Ico_le_of_lt_one hq0 hq1
      _ = _ := by rw [pow_zero]
  have hreal : ∑ i ∈ Finset.range (J + 1), Real.exp (θ₁ * (x - i)) ≤
      Real.exp (θ₁ * x) / (1 - Real.exp (-θ₁)) := by
    have heq (i : ℕ) : Real.exp (θ₁ * (x - i)) = Real.exp (θ₁ * x) * Real.exp (-θ₁) ^ i := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp_rw [heq]
    rw [← Finset.mul_sum, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
  calc ∑ i ∈ Finset.range (J + 1), kink θ₁ θ₂ i x ≤
        ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (Real.exp (θ₁ * (x - i))) :=
        Finset.sum_le_sum fun i _ => min_le_left _ _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (J + 1), Real.exp (θ₁ * (x - i))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => (Real.exp_pos _).le).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

private theorem sum_weighted_kink_le_right {θ₁ θ₂ β W : ℝ} (hW : 0 ≤ W) (hβ : θ₂ < β) (J : ℕ)
    (x : ℝ) :
    ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (W * Real.exp (β * i)) * kink θ₁ θ₂ i x ≤
      ENNReal.ofReal (W * Real.exp (θ₂ * x) * (Real.exp ((β - θ₂) * (J + 1)) /
        (Real.exp (β - θ₂) - 1))) := by
  have hr : 1 < Real.exp (β - θ₂) := Real.one_lt_exp_iff.mpr (by linarith)
  have heq (i : ℕ) : W * Real.exp (β * i) * Real.exp (θ₂ * (x - i)) =
      W * Real.exp (θ₂ * x) * Real.exp (β - θ₂) ^ i := by
    rw [← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hgeom : ∑ i ∈ Finset.range (J + 1), Real.exp (β - θ₂) ^ i ≤
      Real.exp ((β - θ₂) * (J + 1)) / (Real.exp (β - θ₂) - 1) := by
    rw [geom_sum_eq hr.ne']
    have hpow : Real.exp (β - θ₂) ^ (J + 1) = Real.exp ((β - θ₂) * (J + 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hpow]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (W * Real.exp (β * i)) * kink θ₁ θ₂ i x ≤
        ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (W * Real.exp (β * i)) *
          ENNReal.ofReal (Real.exp (θ₂ * (x - i))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_right (min_le_right _ _) _
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (J + 1),
          W * Real.exp (θ₂ * x) * Real.exp (β - θ₂) ^ i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hW (Real.exp_pos _).le), heq]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hgeom (by positivity)

/-! ## Moment bounds in a box -/

/-- The indicator of the box `[0, L)` times `C exp (b y) exp (γ L)`. -/
private def expBound (L C b γ y : ℝ) : ℝ≥0∞ :=
  (Ico 0 L).indicator (fun y => ENNReal.ofReal (C * Real.exp (b * y) * Real.exp (γ * L))) y

private theorem measurable_expBound (L C b γ : ℝ) : Measurable (expBound L C b γ) := by
  unfold expBound
  exact (by fun_prop : Measurable fun y : ℝ =>
    ENNReal.ofReal (C * Real.exp (b * y) * Real.exp (γ * L))).indicator measurableSet_Ico

private theorem expBound_le (L C b γ y : ℝ) :
    expBound L C b γ y ≤ ENNReal.ofReal (C * Real.exp (γ * L) * Real.exp (b * y)) := by
  unfold expBound
  refine (Set.indicator_le_self' (fun _ _ => zero_le) y).trans_eq ?_
  congr 1
  ring

private theorem index_mem {L y : ℝ} (hy : y ∈ Ico 0 L) :
    ⌊y⌋₊ + 1 ∈ Finset.range (⌈L⌉₊ + 1) ∧
      y ∈ Ico (((⌊y⌋₊ + 1 : ℕ) : ℝ) - 1) ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy.1
  have h2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h3 : L ≤ ⌈L⌉₊ := Nat.le_ceil L
  refine ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
  · have h4 : (⌊y⌋₊ : ℝ) < ⌈L⌉₊ := by linarith [hy.2]
    have h5 : ⌊y⌋₊ < ⌈L⌉₊ := by exact_mod_cast h4
    omega
  · push_cast
    linarith
  · push_cast
    linarith

/-- The constant term, the `m`-th moments and the cross terms of the moment recursion, for
exponential bounds `C₁ exp (ρ₋ y)` on the first moment and `Cm exp (bm y) exp (γm L)` on the
`m`-th moment. -/
private theorem source_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {L ρm C₁ Cm bm γm : ℝ} (hL : 0 ≤ L)
    (hρm : 0 ≤ ρm) (hC₁ : 0 ≤ C₁) (hCm : 0 ≤ Cm) (hbm : 0 ≤ bm) (hγm : 0 ≤ γm)
    (hfm : exponentialIntensity R bm ≠ ⊤) (hfs : exponentialIntensity R (bm + ρm) ≠ ⊤)
    {x : ℝ} (hx : x ∈ Ico 0 L) :
    1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
      (∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
        expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
      ENNReal.ofReal ((1 + Cm * (exponentialIntensity R bm).toReal +
        Cm * C₁ * (2 * d) * (exponentialIntensity R (bm + ρm)).toReal) *
          Real.exp ((bm + ρm) * x) * Real.exp (γm * L)) := by
  have hx0 : 0 ≤ x := hx.1
  have hA0 : 0 ≤ Cm * Real.exp (γm * L) := mul_nonneg hCm (Real.exp_pos _).le
  have h1 : (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) ≤
      ENNReal.ofReal (Cm * Real.exp (γm * L) * Real.exp (bm * x) *
        (exponentialIntensity R bm).toReal) := by
    calc _ ≤ ∫⁻ u, ENNReal.ofReal (Cm * Real.exp (γm * L) * Real.exp (bm * (x + u)))
          ∂intensity R := lintegral_mono fun u => expBound_le L Cm bm γm (x + u)
      _ = ENNReal.ofReal (Cm * Real.exp (γm * L) * Real.exp (bm * x)) *
          exponentialIntensity R bm := lintegral_ofReal_mul_exp R hA0 bm x
      _ = _ := by
          rw [← ENNReal.ofReal_toReal hfm, ← ENNReal.ofReal_mul (mul_nonneg hA0
            (Real.exp_pos _).le), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have h2 : (∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
      ENNReal.ofReal (Cm * Real.exp (γm * L) * C₁ * Real.exp ((bm + ρm) * x) * (2 * d) *
        (exponentialIntensity R (bm + ρm)).toReal) := by
    calc _ ≤ ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          ENNReal.ofReal (Cm * Real.exp (γm * L) * Real.exp (bm * (x + r.2 i.val))) *
            ENNReal.ofReal (C₁ * Real.exp (ρm * (x + r.2 i'.val))) ∂R := by
          refine lintegral_mono fun r => Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun i' _ => mul_le_mul' (expBound_le _ _ _ _ _) ?_
          refine (expBound_le _ _ _ _ _).trans_eq ?_
          simp
      _ ≤ ENNReal.ofReal (Cm * Real.exp (γm * L) * C₁ * Real.exp ((bm + ρm) * x)) * (2 * d) *
          exponentialIntensity R (bm + ρm) := lintegral_cross_le hR hA0 hC₁ hbm hρm x
      _ = _ := by
          have h2d : ((2 : ℝ≥0∞) * d) = ENNReal.ofReal (2 * d) := by
            rw [ENNReal.ofReal_mul zero_le_two]
            simp
          rw [← ENNReal.ofReal_toReal hfs, h2d, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hE1 : 1 ≤ Real.exp ((bm + ρm) * x) * Real.exp (γm * L) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (by positivity))
  have hbx : Real.exp (bm * x) ≤ Real.exp ((bm + ρm) * x) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have he₁ : 0 ≤ (exponentialIntensity R bm).toReal := ENNReal.toReal_nonneg
  have he₂ : 0 ≤ (exponentialIntensity R (bm + ρm)).toReal := ENNReal.toReal_nonneg
  calc 1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
        (∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
      ENNReal.ofReal 1 + ENNReal.ofReal (Cm * Real.exp (γm * L) * Real.exp (bm * x) *
          (exponentialIntensity R bm).toReal) +
        ENNReal.ofReal (Cm * Real.exp (γm * L) * C₁ * Real.exp ((bm + ρm) * x) * (2 * d) *
          (exponentialIntensity R (bm + ρm)).toReal) := by
        rw [ENNReal.ofReal_one]
        exact add_le_add (add_le_add le_rfl h1) h2
    _ = ENNReal.ofReal (1 + Cm * Real.exp (γm * L) * Real.exp (bm * x) *
          (exponentialIntensity R bm).toReal +
        Cm * Real.exp (γm * L) * C₁ * Real.exp ((bm + ρm) * x) * (2 * d) *
          (exponentialIntensity R (bm + ρm)).toReal) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add zero_le_one (by positivity)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hγ : 0 ≤ Real.exp (γm * L) := (Real.exp_pos _).le
        have hmid : Cm * Real.exp (γm * L) * Real.exp (bm * x) *
            (exponentialIntensity R bm).toReal ≤
            Cm * (exponentialIntensity R bm).toReal * (Real.exp ((bm + ρm) * x) *
              Real.exp (γm * L)) := by
          have := mul_le_mul_of_nonneg_left hbx (mul_nonneg (mul_nonneg hCm he₁) hγ)
          nlinarith
        nlinarith

private theorem exp_shift_le {b b' γ γ' x L : ℝ} (hx : x ≤ L) (hb : b' ≤ b)
    (hsum : b + γ = b' + γ') :
    Real.exp (b * x) * Real.exp (γ * L) ≤ Real.exp (b' * x) * Real.exp (γ' * L) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hγ' : γ' = γ + b - b' := by linarith
  rw [hγ']
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hx)]

/-! ## The first, intermediate and top moments -/

private theorem measurable_exitCount_apply {box exit : Set ℝ} (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (n : ℕ) (x : ℝ) :
    Measurable (fun ω : ReproductionField => exitCount box exit n x ω) := by
  have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
    measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (measurable_exitCount hbox hexit n).comp hmx

private theorem first_moment {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {ρm θ : ℝ} (hρm : 0 < ρm) (hθ : ρm < θ)
    (hEm : exponentialIntensity R ρm ≤ 1) (hEθ : exponentialIntensity R θ ≤ 1)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hc : c ≤ ENNReal.ofReal (Real.exp (θ - ρm) - 1) * intensity R (Ici 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ∂fieldLaw R) ≤ expBound L C ρm 0 z := by
  have hq : Real.exp (-ρm) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨c⁻¹.toReal / (1 - Real.exp (-ρm)), div_nonneg ENNReal.toReal_nonneg (by linarith),
    ?_⟩
  intro L n z
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈L⌉₊ := ⟨_, rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ≥0∞,
      F = fun y => c⁻¹ * ∑ i ∈ Finset.range (J + 1), 1 * kink ρm θ i y := ⟨_, rfl⟩
  have hF : Measurable F := by
    rw [hFdef]
    exact (Finset.measurable_fun_sum _ fun (i : ℕ) _ =>
      (measurable_kink ρm θ (i : ℝ)).const_mul _).const_mul _
  have hmeas : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount (Ico 0 L) (Ico 0 L) n p.1 p.2) :=
    measurable_exitCount measurableSet_Ico measurableSet_Ico
  have hstep : ∀ x ∈ Ico 0 L, 1 + (∫⁻ u, F (x + u) ∂intensity R) ≤ F x := by
    intro x hx
    have h := kinkSum_step R hρm.le hθ hEm hEθ hc0 hct hc J (fun _ => 1) x
    obtain ⟨hmem, hxi⟩ := index_mem hx
    rw [← hJ] at hmem
    have hone : (1 : ℝ≥0∞) ≤ ∑ i ∈ Finset.range (J + 1),
        (Ico ((i : ℝ) - 1) i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      calc (1 : ℝ≥0∞) = (Ico (((⌊x⌋₊ + 1 : ℕ) : ℝ) - 1) ((⌊x⌋₊ + 1 : ℕ) : ℝ)).indicator
            (fun _ => (1 : ℝ≥0∞)) x := (indicator_of_mem hxi (fun _ => (1 : ℝ≥0∞))).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ =>
            (Ico ((i : ℝ) - 1) i).indicator (fun _ => (1 : ℝ≥0∞)) x) (fun _ _ => zero_le) hmem
    simp only [hFdef]
    calc 1 + ∫⁻ u, c⁻¹ * ∑ i ∈ Finset.range (J + 1), 1 * kink ρm θ i (x + u) ∂intensity R
        ≤ (∫⁻ u, c⁻¹ * ∑ i ∈ Finset.range (J + 1), 1 * kink ρm θ i (x + u) ∂intensity R) +
          ∑ i ∈ Finset.range (J + 1), (Ico ((i : ℝ) - 1) i).indicator
            (fun _ => (1 : ℝ≥0∞)) x := by
          rw [add_comm]
          exact add_le_add le_rfl hone
      _ ≤ c⁻¹ * ∑ i ∈ Finset.range (J + 1), 1 * kink ρm θ i x := h
  have hbound := lintegral_exitCount_self_le hR hmeas hF hstep n z
  by_cases hz : z ∈ Ico 0 L
  · refine hbound.trans ?_
    unfold expBound
    rw [indicator_of_mem hz]
    simp only [zero_mul, Real.exp_zero, mul_one]
    have hinv : c⁻¹ = ENNReal.ofReal c⁻¹.toReal :=
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc0)).symm
    calc F z = c⁻¹ * ∑ i ∈ Finset.range (J + 1), kink ρm θ i z := by simp only [hFdef, one_mul]
      _ ≤ c⁻¹ * ENNReal.ofReal (Real.exp (ρm * z) / (1 - Real.exp (-ρm))) :=
          mul_le_mul_right (sum_kink_le_left hρm J z) _
      _ = ENNReal.ofReal c⁻¹.toReal *
          ENNReal.ofReal (Real.exp (ρm * z) / (1 - Real.exp (-ρm))) := by rw [← hinv]
      _ = _ := by
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1
          ring
  · simp [exitCount_self_eq_zero hz, expBound, hz]

private theorem moment_step {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {ρm C₁ Cm bm γm b' : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hρm : 0 ≤ ρm) (hC₁ : 0 ≤ C₁) (hCm : 0 ≤ Cm) (hbm : 0 ≤ bm) (hγm : 0 ≤ γm)
    (hfm : exponentialIntensity R bm ≠ ⊤) (hfs : exponentialIntensity R (bm + ρm) ≠ ⊤)
    (hb' : b' ≤ bm + ρm) (hE' : exponentialIntensity R b' < 1)
    (h₁ : ∀ L : ℝ, ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ∂fieldLaw R) ≤ expBound L C₁ ρm 0 z)
    (hmom : ∀ L : ℝ, 0 ≤ L → ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ^ m ∂fieldLaw R) ≤ expBound L Cm bm γm z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ^ (m + 1) ∂fieldLaw R) ≤
        expBound L C b' (bm + γm + ρm - b') z := by
  have hE'fin : exponentialIntensity R b' ≠ ⊤ := (hE'.trans ENNReal.one_lt_top).ne
  obtain ⟨e', he'0, he'1, hEe⟩ : ∃ e' : ℝ, 0 ≤ e' ∧ e' < 1 ∧
      exponentialIntensity R b' = ENNReal.ofReal e' := by
    refine ⟨(exponentialIntensity R b').toReal, ENNReal.toReal_nonneg, ?_,
      (ENNReal.ofReal_toReal hE'fin).symm⟩
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top hE'
    simpa using h
  obtain ⟨K, hK0, hKr⟩ : ∃ K : ℝ, 0 ≤ K ∧ momentConstant d m = ENNReal.ofReal K :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (momentConstant_ne_top d m)).symm⟩
  obtain ⟨B, hB0, hBdef⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = 1 + Cm * (exponentialIntensity R bm).toReal +
      Cm * C₁ * (2 * d) * (exponentialIntensity R (bm + ρm)).toReal :=
    ⟨_, by positivity, rfl⟩
  have h1e : 0 < 1 - e' := by linarith
  refine ⟨K * B / (1 - e'), by positivity, ?_⟩
  intro L hL n z
  have hA0 : 0 ≤ K * B / (1 - e') * Real.exp ((bm + γm + ρm - b') * L) := by positivity
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun y => ENNReal.ofReal (K * B / (1 - e') *
      Real.exp ((bm + γm + ρm - b') * L) * Real.exp (b' * y)) := ⟨_, rfl⟩
  have hG : Measurable G := by
    rw [hGdef]
    fun_prop
  have hmeas : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount (Ico 0 L) (Ico 0 L) n p.1 p.2) :=
    measurable_exitCount measurableSet_Ico measurableSet_Ico
  have hstep : ∀ x ∈ Ico 0 L, (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
      (1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
        ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
      G x := by
    intro x hx
    have hsrc := source_le hR hL hρm hC₁ hCm hbm hγm hfm hfs hx
    rw [← hBdef] at hsrc
    have hh : Real.exp ((bm + ρm) * x) * Real.exp (γm * L) ≤
        Real.exp (b' * x) * Real.exp ((bm + γm + ρm - b') * L) :=
      exp_shift_le hx.2.le hb' (by ring)
    simp only [hGdef]
    calc (∫⁻ u, ENNReal.ofReal (K * B / (1 - e') * Real.exp ((bm + γm + ρm - b') * L) *
            Real.exp (b' * (x + u))) ∂intensity R) + momentConstant d m *
          (1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
            ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
              expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
        ENNReal.ofReal (K * B / (1 - e') * Real.exp ((bm + γm + ρm - b') * L) *
            Real.exp (b' * x)) * ENNReal.ofReal e' +
          ENNReal.ofReal K * ENNReal.ofReal (B * Real.exp ((bm + ρm) * x) *
            Real.exp (γm * L)) := by
          rw [lintegral_ofReal_mul_exp R hA0 b' x, hEe, hKr]
          exact add_le_add le_rfl (mul_le_mul_right hsrc _)
      _ = ENNReal.ofReal (K * B / (1 - e') * Real.exp ((bm + γm + ρm - b') * L) *
            Real.exp (b' * x) * e' + K * (B * Real.exp ((bm + ρm) * x) *
              Real.exp (γm * L))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK0,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (K * B / (1 - e') * Real.exp ((bm + γm + ρm - b') * L) *
            Real.exp (b' * x)) := by
          apply ENNReal.ofReal_le_ofReal
          have hA : K * B / (1 - e') * (1 - e') = K * B := div_mul_cancel₀ _ h1e.ne'
          have h3 : K * B * (Real.exp ((bm + ρm) * x) * Real.exp (γm * L)) ≤
              K * B * (Real.exp (b' * x) * Real.exp ((bm + γm + ρm - b') * L)) :=
            mul_le_mul_of_nonneg_left hh (mul_nonneg hK0 hB0)
          have h4 : K * B / (1 - e') * (1 - e') *
              (Real.exp (b' * x) * Real.exp ((bm + γm + ρm - b') * L)) =
              K * B * (Real.exp (b' * x) * Real.exp ((bm + γm + ρm - b') * L)) := by
            rw [hA]
          nlinarith [h3, h4]
  have hbound := lintegral_exitCount_pow_le hR hmeas hm (measurable_expBound L C₁ ρm 0)
    (measurable_expBound L Cm bm γm) hG (h₁ L) (hmom L hL) hstep n z
  by_cases hz : z ∈ Ico 0 L
  · refine hbound.trans_eq ?_
    simp only [hGdef]
    unfold expBound
    rw [indicator_of_mem hz]
    congr 1
    ring
  · simp [exitCount_self_eq_zero hz, expBound, hz, zero_pow (Nat.succ_ne_zero m)]

private theorem top_moment {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {ρm ρp θ C₁ Cm bm γm : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hρm : 0 ≤ ρm) (hθ0 : 0 ≤ θ) (hθp : θ < ρp) (hEθ : exponentialIntensity R θ ≤ 1)
    (hEp : exponentialIntensity R ρp ≤ 1) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hc : c ≤ ENNReal.ofReal (Real.exp (ρp - θ) - 1) * intensity R (Ici 2))
    (hC₁ : 0 ≤ C₁) (hCm : 0 ≤ Cm) (hbm : 0 ≤ bm) (hγm : 0 ≤ γm)
    (hfm : exponentialIntensity R bm ≠ ⊤) (hfs : exponentialIntensity R (bm + ρm) ≠ ⊤)
    (hβ : ρp < bm + ρm)
    (h₁ : ∀ L : ℝ, ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ∂fieldLaw R) ≤ expBound L C₁ ρm 0 z)
    (hmom : ∀ L : ℝ, 0 ≤ L → ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ^ m ∂fieldLaw R) ≤ expBound L Cm bm γm z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L → ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ^ (m + 1) ∂fieldLaw R) ≤
        expBound L C ρp (bm + γm + ρm - ρp) z := by
  obtain ⟨K, hK0, hKr⟩ : ∃ K : ℝ, 0 ≤ K ∧ momentConstant d m = ENNReal.ofReal K :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (momentConstant_ne_top d m)).symm⟩
  obtain ⟨B, hB0, hBdef⟩ : ∃ B : ℝ, 0 ≤ B ∧ B = 1 + Cm * (exponentialIntensity R bm).toReal +
      Cm * C₁ * (2 * d) * (exponentialIntensity R (bm + ρm)).toReal :=
    ⟨_, by positivity, rfl⟩
  have hr1 : 0 < Real.exp (bm + ρm - ρp) - 1 := by
    have := Real.one_lt_exp_iff.mpr (show 0 < bm + ρm - ρp by linarith)
    linarith
  have hinv : c⁻¹ = ENNReal.ofReal c⁻¹.toReal :=
    (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc0)).symm
  refine ⟨c⁻¹.toReal * (K * B) * Real.exp (2 * (bm + ρm - ρp)) /
    (Real.exp (bm + ρm - ρp) - 1), by positivity, ?_⟩
  intro L hL n z
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈L⌉₊ := ⟨_, rfl⟩
  have hW0 : 0 ≤ K * B * Real.exp (γm * L) := by positivity
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun y => c⁻¹ * ∑ i ∈ Finset.range (J + 1),
      ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * i)) * kink θ ρp i y :=
    ⟨_, rfl⟩
  have hG : Measurable G := by
    rw [hGdef]
    exact (Finset.measurable_fun_sum _ fun (i : ℕ) _ =>
      (measurable_kink θ ρp (i : ℝ)).const_mul _).const_mul _
  have hmeas : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount (Ico 0 L) (Ico 0 L) n p.1 p.2) :=
    measurable_exitCount measurableSet_Ico measurableSet_Ico
  have hstep : ∀ x ∈ Ico 0 L, (∫⁻ u, G (x + u) ∂intensity R) + momentConstant d m *
      (1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
        ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
          expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
      G x := by
    intro x hx
    have hsrc := source_le hR hL hρm hC₁ hCm hbm hγm hfm hfs hx
    rw [← hBdef] at hsrc
    have h := kinkSum_step R hθ0 hθp hEθ hEp hc0 hct hc J
      (fun i : ℕ => ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * i))) x
    obtain ⟨hmem, hxi⟩ := index_mem hx
    rw [← hJ] at hmem
    have hw : momentConstant d m *
        (1 + (∫⁻ u, expBound L Cm bm γm (x + u) ∂intensity R) +
          ∫⁻ r, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
            expBound L Cm bm γm (x + r.2 i.val) * expBound L C₁ ρm 0 (x + r.2 i'.val) ∂R) ≤
        ∑ i ∈ Finset.range (J + 1), (Ico ((i : ℝ) - 1) i).indicator (fun _ =>
          ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * i))) x := by
      calc _ ≤ ENNReal.ofReal K * ENNReal.ofReal (B * Real.exp ((bm + ρm) * x) *
            Real.exp (γm * L)) := by
            rw [hKr]
            exact mul_le_mul_right hsrc _
        _ = ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * x)) := by
            rw [← ENNReal.ofReal_mul hK0]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (K * B * Real.exp (γm * L) *
            Real.exp ((bm + ρm) * ((⌊x⌋₊ + 1 : ℕ) : ℝ))) := by
            apply ENNReal.ofReal_le_ofReal
            apply mul_le_mul_of_nonneg_left _ hW0
            apply Real.exp_le_exp.mpr
            have hxlt : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := hxi.2
            nlinarith
        _ = (Ico (((⌊x⌋₊ + 1 : ℕ) : ℝ) - 1) ((⌊x⌋₊ + 1 : ℕ) : ℝ)).indicator
            (fun _ => ENNReal.ofReal (K * B * Real.exp (γm * L) *
              Real.exp ((bm + ρm) * ((⌊x⌋₊ + 1 : ℕ) : ℝ)))) x :=
            (indicator_of_mem hxi (fun _ => ENNReal.ofReal (K * B * Real.exp (γm * L) *
              Real.exp ((bm + ρm) * ((⌊x⌋₊ + 1 : ℕ) : ℝ))))).symm
        _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ =>
            (Ico ((i : ℝ) - 1) i).indicator (fun _ =>
              ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * i))) x)
            (fun _ _ => zero_le) hmem
    rw [hGdef]
    exact (add_le_add le_rfl hw).trans h
  have hbound := lintegral_exitCount_pow_le hR hmeas hm (measurable_expBound L C₁ ρm 0)
    (measurable_expBound L Cm bm γm) hG (h₁ L) (hmom L hL) hstep n z
  by_cases hz : z ∈ Ico 0 L
  · refine hbound.trans ?_
    unfold expBound
    rw [indicator_of_mem hz]
    have hJ' : (J : ℝ) + 1 ≤ L + 2 := by
      have := Nat.ceil_lt_add_one hL
      rw [hJ]
      linarith
    have hsum := sum_weighted_kink_le_right (θ₁ := θ) hW0 hβ J z
    simp only [hGdef]
    calc c⁻¹ * ∑ i ∈ Finset.range (J + 1),
          ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp ((bm + ρm) * i)) *
            kink θ ρp i z ≤ c⁻¹ * ENNReal.ofReal (K * B * Real.exp (γm * L) * Real.exp (ρp * z) *
          (Real.exp ((bm + ρm - ρp) * (J + 1)) / (Real.exp (bm + ρm - ρp) - 1))) :=
          mul_le_mul_right hsum _
      _ = ENNReal.ofReal (c⁻¹.toReal * (K * B * Real.exp (γm * L) * Real.exp (ρp * z) *
          (Real.exp ((bm + ρm - ρp) * (J + 1)) / (Real.exp (bm + ρm - ρp) - 1)))) := by
          rw [hinv, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← hinv]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hexp : Real.exp ((bm + ρm - ρp) * (J + 1)) ≤
              Real.exp (2 * (bm + ρm - ρp)) * Real.exp ((bm + ρm - ρp) * L) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            nlinarith
          have hsplit : Real.exp ((bm + γm + ρm - ρp) * L) =
              Real.exp (γm * L) * Real.exp ((bm + ρm - ρp) * L) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hsplit]
          have hc' : 0 ≤ c⁻¹.toReal := ENNReal.toReal_nonneg
          have hpos : 0 ≤ c⁻¹.toReal * (K * B) * Real.exp (γm * L) * Real.exp (ρp * z) /
              (Real.exp (bm + ρm - ρp) - 1) := by positivity
          calc c⁻¹.toReal * (K * B * Real.exp (γm * L) * Real.exp (ρp * z) *
                (Real.exp ((bm + ρm - ρp) * (J + 1)) / (Real.exp (bm + ρm - ρp) - 1))) =
              c⁻¹.toReal * (K * B) * Real.exp (γm * L) * Real.exp (ρp * z) /
                (Real.exp (bm + ρm - ρp) - 1) * Real.exp ((bm + ρm - ρp) * (J + 1)) := by
                ring
            _ ≤ c⁻¹.toReal * (K * B) * Real.exp (γm * L) * Real.exp (ρp * z) /
                (Real.exp (bm + ρm - ρp) - 1) *
                (Real.exp (2 * (bm + ρm - ρp)) * Real.exp ((bm + ρm - ρp) * L)) :=
                mul_le_mul_of_nonneg_left hexp hpos
            _ = _ := by ring
  · simp [exitCount_self_eq_zero hz, expBound, hz, zero_pow (Nat.succ_ne_zero m)]

/-- The `ρ₊`-tilted bound on the expected number of exits above `L` from the box `[0, L)`
([AidekonHuZindy2013], Proposition 3). -/
private theorem upper_exit_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {ρp : ℝ} (hρp : 0 ≤ ρp)
    (hEp : exponentialIntensity R ρp ≤ 1) (L x : ℝ) :
    (∫⁻ ω, ∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k).card : ℝ≥0∞)
      ∂fieldLaw R) ≤ ENNReal.ofReal (Real.exp (ρp * (x - L))) := by
  have hmeas : ∀ n, Measurable (fun p : ℝ × ReproductionField =>
      exitCount (Ico 0 L) (Ici L) n p.1 p.2) :=
    measurable_exitCount measurableSet_Ico measurableSet_Ici
  have hdisj : Disjoint (Ico 0 L) (Ici L) :=
    Set.disjoint_left.mpr fun y hy hy' => absurd hy.2 (not_lt.mpr hy')
  have hb : ∀ n, (∫⁻ ω, exitCount (Ico 0 L) (Ici L) n x ω ^ 1 ∂fieldLaw R) ≤
      ENNReal.ofReal (Real.exp (ρp * (x - L))) := by
    intro n
    simp only [pow_one]
    exact lintegral_exitCount_le hR hdisj hmeas
      (F := fun y => ENNReal.ofReal (Real.exp (ρp * (y - L)))) (by fun_prop)
      (fun y hy => ENNReal.one_le_ofReal.mpr
        (Real.one_le_exp (mul_nonneg hρp (sub_nonneg.mpr hy))))
      (fun y _ => lintegral_exp_shift_le R hEp L y) n x
  have h := lintegral_tsum_exit_pow_le (μ := fieldLaw R) (Ico 0 L) (Ici L) x 1
    (fun n => measurable_exitCount_apply measurableSet_Ico measurableSet_Ici n x) hb
  simpa only [pow_one] using h

/-! ## The uniform tail bound -/

/-- The exponent `min (j ρ₋) θ` of the intermediate moments. -/
private def bExp (ρm θ : ℝ) (j : ℕ) : ℝ := min ((j : ℝ) * ρm) θ

private theorem measurable_tsum_card (box exit : Set ℝ) (hbox : MeasurableSet box)
    (hexit : MeasurableSet exit) (x : ℝ) :
    Measurable (fun ω : ReproductionField =>
      ∑' k, ((testedGeneration ω (ExitAt box exit x ω) k).card : ℝ≥0∞)) := by
  simp_rw [← iSup_exitCount]
  exact Measurable.iSup fun n => measurable_exitCount_apply hbox hexit n x

/-- The uniform subcritical progeny tail for a reproduction law with deterministic litters, from
the exponential intensities at two exponents `0 < ρ₋ < ρ₊` with `ρ₋ + ρ₊ < 1`
([Kortchemski2013], Proposition `prop:tails`(ii)). -/
theorem progeny_tail_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {ρm ρp : ℝ} (hρm : 0 < ρm) (hlt : ρm < ρp)
    (hsum : ρm + ρp < 1)
    (hEm : exponentialIntensity R ρm ≤ 1) (hEp : exponentialIntensity R ρp ≤ 1)
    (hinner : ∀ θ, ρm < θ → θ < ρp → exponentialIntensity R θ < 1)
    (hfin : ∀ θ, 0 ≤ θ → θ < 1 → exponentialIntensity R θ ≠ ⊤)
    (hdef : intensity R (Ici 2) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → ∀ n : ℕ, 1 ≤ n →
      (fieldLaw R {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω}).toReal ≤
        C * Real.exp (ρp * x) * (n : ℝ) ^ (-ρp / ρm) := by
  -- Parameters.
  have hμ0 : 0 < min ρm (ρp - ρm) := lt_min hρm (by linarith)
  have hμ1 : min ρm (ρp - ρm) ≤ ρm := min_le_left _ _
  have hμ2 : min ρm (ρp - ρm) ≤ ρp - ρm := min_le_right _ _
  obtain ⟨θ, hθm, hθp, hθs⟩ : ∃ θ : ℝ, ρm < θ ∧ θ < ρp ∧ ρp < θ + ρm :=
    ⟨ρp - min ρm (ρp - ρm) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨m, hm1, hmlo, hmhi⟩ : ∃ m : ℕ, 1 ≤ m ∧ ρp < ((m : ℝ) + 1) * ρm ∧
      ((m : ℝ) + 1) * ρm < 1 := by
    refine ⟨⌊ρp / ρm⌋₊, Nat.le_floor ?_, ?_, ?_⟩
    · rw [Nat.cast_one]
      exact (one_le_div hρm).mpr hlt.le
    · have h := Nat.lt_floor_add_one (ρp / ρm)
      rwa [div_lt_iff₀ hρm] at h
    · have h := Nat.floor_le (div_nonneg (hρm.le.trans hlt.le) hρm.le)
      rw [le_div_iff₀ hρm] at h
      linarith
  have hm0 : m ≠ 0 := by omega
  have hE_le : ∀ t, ρm ≤ t → t ≤ ρp → exponentialIntensity R t ≤ 1 := by
    intro t h1 h2
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hinner t h1 h2).le
      · rw [h2]
        exact hEp
    · rw [← h1]
      exact hEm
  -- Deficit constants.
  have hItop : intensity R (Ici 2) ≠ ⊤ := by
    have huniv : intensity R univ = d := by
      rw [intensity_univ, hR]
      simp [offspringMean]
    exact ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.natCast_ne_top d)
      (measure_mono (subset_univ _))
  have hdefc (a b : ℝ) (hab : a < b) :
      ENNReal.ofReal (Real.exp (b - a) - 1) * intensity R (Ici 2) ≠ 0 ∧
        ENNReal.ofReal (Real.exp (b - a) - 1) * intensity R (Ici 2) ≠ ⊤ := by
    have h1 : 1 < Real.exp (b - a) := Real.one_lt_exp_iff.mpr (by linarith)
    refine ⟨mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne' hdef,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop⟩
  -- The first moment.
  obtain ⟨C₁, hC₁, h₁⟩ := first_moment hR hρm hθm hEm (hE_le θ hθm.le hθp.le)
    (hdefc ρm θ hθm).1 (hdefc ρm θ hθm).2 le_rfl
  -- The intermediate moments.
  have hb_pos (j : ℕ) (hj : 1 ≤ j) : ρm ≤ bExp ρm θ j := by
    unfold bExp
    refine le_min ?_ hθm.le
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hb_le (j : ℕ) : bExp ρm θ j ≤ θ := min_le_right _ _
  have hb_le' (j : ℕ) : bExp ρm θ j ≤ (j : ℝ) * ρm := min_le_left _ _
  have hlower : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 ≤ L →
      ∀ (n : ℕ) (z : ℝ), (∫⁻ ω, exitCount (Ico 0 L) (Ico 0 L) n z ω ^ j ∂fieldLaw R) ≤
        expBound L C (bExp ρm θ j) ((j : ℝ) * ρm - bExp ρm θ j) z := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨C₁, hC₁, fun L _ n z => ?_⟩
      have hb1 : bExp ρm θ 1 = ρm := by
        unfold bExp
        rw [Nat.cast_one, one_mul]
        exact min_eq_left hθm.le
      simp only [hb1, pow_one, Nat.cast_one, one_mul, sub_self]
      exact h₁ L n z
    | succ j hj ih =>
      intro hjm
      obtain ⟨Cj, hCj, hj'⟩ := ih (by omega)
      have hbj := hb_pos j hj
      have hfm : exponentialIntensity R (bExp ρm θ j) ≠ ⊤ :=
        hfin _ (by linarith) (by linarith [hb_le j])
      have hfs : exponentialIntensity R (bExp ρm θ j + ρm) ≠ ⊤ := by
        refine hfin _ (by linarith) ?_
        have h1 := hb_le' j
        have h2 : (j : ℝ) + 1 ≤ m := by exact_mod_cast hjm
        nlinarith
      have hb' : bExp ρm θ (j + 1) ≤ bExp ρm θ j + ρm := by
        unfold bExp
        rw [← min_add_add_right]
        push_cast
        exact min_le_min (by linarith) (by linarith)
      have hE' : exponentialIntensity R (bExp ρm θ (j + 1)) < 1 := by
        apply hinner
        · unfold bExp
          refine lt_min ?_ hθm
          have : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ j := by exact_mod_cast hj
            push_cast
            linarith
          nlinarith
        · exact lt_of_le_of_lt (hb_le _) hθp
      obtain ⟨C, hC, hbound⟩ := moment_step hR (Nat.one_le_iff_ne_zero.mp hj) hρm.le hC₁ hCj
        (by linarith) (sub_nonneg.mpr (hb_le' j)) hfm hfs hb' hE' h₁ hj'
      have hγ' : bExp ρm θ j + ((j : ℝ) * ρm - bExp ρm θ j) + ρm - bExp ρm θ (j + 1) =
          ((j + 1 : ℕ) : ℝ) * ρm - bExp ρm θ (j + 1) := by
        push_cast
        ring
      rw [hγ'] at hbound
      exact ⟨C, hC, hbound⟩
  -- The top moment.
  obtain ⟨Cm, hCm, hm'⟩ := hlower m hm1 le_rfl
  have hbm := hb_pos m hm1
  have hfm : exponentialIntensity R (bExp ρm θ m) ≠ ⊤ :=
    hfin _ (by linarith) (by linarith [hb_le m])
  have hfs : exponentialIntensity R (bExp ρm θ m + ρm) ≠ ⊤ :=
    hfin _ (by linarith) (by linarith [hb_le' m])
  have hβ : ρp < bExp ρm θ m + ρm := by
    unfold bExp
    rw [← min_add_add_right]
    exact lt_min (by linarith) (by linarith)
  obtain ⟨Ck, hCk, htop⟩ := top_moment hR hm0 hρm.le (by linarith) hθp
    (hE_le θ hθm.le hθp.le) hEp (hdefc θ ρp hθp).1 (hdefc θ ρp hθp).2 le_rfl hC₁ hCm
    (by linarith) (sub_nonneg.mpr (hb_le' m)) hfm hfs hβ h₁ hm'
  have hγ : bExp ρm θ m + ((m : ℝ) * ρm - bExp ρm θ m) + ρm - ρp = ((m : ℝ) + 1) * ρm - ρp := by
    ring
  rw [hγ] at htop
  -- Assembly.
  refine ⟨1 + Ck, by linarith, fun x hx n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L : ℝ := Real.log n / ρm with hLdef
  have hL : 0 ≤ L := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hρm.le
  have hlogn : Real.log n = ρm * L := by
    rw [hLdef]
    field_simp
  have hpow : (n : ℝ) ^ (-ρp / ρm) = Real.exp (-(ρp * L)) := by
    rw [Real.rpow_def_of_pos hn0, hlogn]
    congr 1
    field_simp
  have hnk : Real.exp (((m : ℝ) + 1) * ρm * L) = (n : ℝ) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) * ρm * L = ((m + 1 : ℕ) : ℝ) * Real.log n by rw [hlogn]; push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hn0]
  let H : ReproductionField → ℝ≥0∞ := fun ω =>
    ∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ici L) x ω) k).card : ℝ≥0∞)
  let N : ReproductionField → ℝ≥0∞ := fun ω =>
    ∑' k, ((testedGeneration ω (ExitAt (Ico 0 L) (Ico 0 L) x ω) k).card : ℝ≥0∞)
  have hHm : Measurable H := measurable_tsum_card _ _ measurableSet_Ico measurableSet_Ici x
  have hNm : Measurable N := measurable_tsum_card _ _ measurableSet_Ico measurableSet_Ico x
  have hH : fieldLaw R {ω | (1 : ℝ≥0∞) ≤ H ω} ≤ ENNReal.ofReal (Real.exp (ρp * (x - L))) := by
    have h := mul_meas_ge_le_lintegral₀ (hHm.aemeasurable (μ := fieldLaw R)) (1 : ℝ≥0∞)
    rw [one_mul] at h
    exact h.trans (upper_exit_le hR (by linarith) hEp L x)
  have hNk : (∫⁻ ω, N ω ^ (m + 1) ∂fieldLaw R) ≤
      ENNReal.ofReal (Ck * Real.exp ((((m : ℝ) + 1) * ρm - ρp) * L) * Real.exp (ρp * x)) := by
    apply lintegral_tsum_exit_pow_le (Ico 0 L) (Ico 0 L) x (m + 1)
      (fun n => measurable_exitCount_apply measurableSet_Ico measurableSet_Ico n x)
    intro n'
    exact (htop L hL n' x).trans (expBound_le _ _ _ _ _)
  have hn' : n ≠ 0 := by omega
  have hnk0 : ((n : ℝ≥0∞) ^ (m + 1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hn')
  have hnkt : ((n : ℝ≥0∞) ^ (m + 1)) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top n)
  have hN : fieldLaw R {ω | (n : ℝ≥0∞) < N ω} ≤
      ENNReal.ofReal (Ck * Real.exp (ρp * x) * Real.exp (-(ρp * L))) := by
    calc fieldLaw R {ω | (n : ℝ≥0∞) < N ω} ≤
          fieldLaw R {ω | (n : ℝ≥0∞) ^ (m + 1) ≤ N ω ^ (m + 1)} :=
          measure_mono fun ω hω => by
            simp only [Set.mem_ofPred_eq] at hω ⊢
            exact pow_le_pow_left' hω.le _
      _ ≤ (∫⁻ ω, N ω ^ (m + 1) ∂fieldLaw R) / (n : ℝ≥0∞) ^ (m + 1) :=
          meas_ge_le_lintegral_div (hNm.pow_const _).aemeasurable hnk0 hnkt
      _ ≤ ENNReal.ofReal (Ck * Real.exp ((((m : ℝ) + 1) * ρm - ρp) * L) *
            Real.exp (ρp * x)) / (n : ℝ≥0∞) ^ (m + 1) := by
          gcongr
      _ = ENNReal.ofReal (Ck * Real.exp (ρp * x) * Real.exp (-(ρp * L))) := by
          have heq : Ck * Real.exp ((((m : ℝ) + 1) * ρm - ρp) * L) * Real.exp (ρp * x) =
              Ck * Real.exp (ρp * x) * Real.exp (-(ρp * L)) * (n : ℝ) ^ (m + 1) := by
            rw [← hnk, show (((m : ℝ) + 1) * ρm - ρp) * L = -(ρp * L) + ((m : ℝ) + 1) * ρm * L
              by ring, Real.exp_add]
            ring
          rw [heq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hn0.le,
            ENNReal.ofReal_natCast, ENNReal.mul_div_cancel_right hnk0 hnkt]
  have htotal : fieldLaw R {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
      ENNReal.ofReal ((1 + Ck) * Real.exp (ρp * x) * (n : ℝ) ^ (-ρp / ρm)) := by
    calc fieldLaw R {ω | (n : ℝ≥0∞) < totalSurvivingProgeny x ω} ≤
          fieldLaw R ({ω | (1 : ℝ≥0∞) ≤ H ω} ∪ {ω | (n : ℝ≥0∞) < N ω}) :=
          measure_mono (setOf_lt_totalSurvivingProgeny_subset L x n)
      _ ≤ fieldLaw R {ω | (1 : ℝ≥0∞) ≤ H ω} + fieldLaw R {ω | (n : ℝ≥0∞) < N ω} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (ρp * (x - L))) +
          ENNReal.ofReal (Ck * Real.exp (ρp * x) * Real.exp (-(ρp * L))) := add_le_add hH hN
      _ = _ := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity), hpow]
          congr 1
          rw [show ρp * (x - L) = ρp * x + -(ρp * L) by ring, Real.exp_add]
          ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

end BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAux
