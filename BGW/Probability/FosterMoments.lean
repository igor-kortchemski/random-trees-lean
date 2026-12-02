/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Foster moments

Exponent-pair constructors and a stopped-process moment estimate under a modulated drift
condition. The estimate concerns extended moments of an adapted entrance time.

For `1 ≤ p = β`, the time-space power `(n + (p / c) * X n) ^ p` is a supermartingale before
entrance; the one-step inequality combines convexity of `x ↦ x ^ p` with the set-integral drift,
extended to adapted weights. For `β < p ≤ 1`, the process is also stopped at its first visit
above a level `t`: the stopped power bounds the upper exit by `A ^ p / t ^ p`, below `t` each
step pays at least `c * t ^ (p - 1)`, and a dyadic summation of the resulting tail gives the
`β`-moment.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability

/-- An admissible drift/output exponent pair: equality for drift power at least one, and strict
slack for drift power at most one. The boundary `p = 1` permits both forms. -/
def IsFosterExponentPair (p β : ℝ) : Prop :=
  0 < p ∧ 0 < β ∧ ((1 ≤ p ∧ β = p) ∨ (p ≤ 1 ∧ β < p))

/-- The equality branch of an admissible exponent pair when `1 ≤ p`. -/
theorem IsFosterExponentPair.of_one_le {p : ℝ} (h : 1 ≤ p) :
    IsFosterExponentPair p p := by
  exact ⟨zero_lt_one.trans_le h, zero_lt_one.trans_le h, Or.inl ⟨h, rfl⟩⟩

/-- The strict-slack branch of an admissible exponent pair when `p ≤ 1`. -/
theorem IsFosterExponentPair.of_lt {p β : ℝ} (hβ : 0 < β) (hβp : β < p) (hp : p ≤ 1) :
    IsFosterExponentPair p β := by
  exact ⟨hβ.trans hβp, hβ, Or.inr ⟨hp, hβp⟩⟩

section FosterProof

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### Elementary facts on entrance times -/

private theorem natCast_lt_toENNReal_iff {n : ℕ} {a : WithTop ℕ} :
    (n : ℝ≥0∞) < ENat.toENNReal a ↔ (n : WithTop ℕ) < a := by
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_lt

private theorem toENNReal_le_natCast {n : ℕ} {a : WithTop ℕ} (h : ¬(n : WithTop ℕ) < a) :
    ENat.toENNReal a ≤ n :=
  le_of_not_gt fun h' => h (natCast_lt_toENNReal_iff.mp h')

private theorem natCast_lt_natCast_succ (n : ℕ) :
    (n : WithTop ℕ) < ((n + 1 : ℕ) : WithTop ℕ) := by
  exact_mod_cast Nat.lt_succ_self n

private theorem toENNReal_eq_succ {n : ℕ} {a : WithTop ℕ} (h : (n : WithTop ℕ) < a)
    (h' : ¬((n + 1 : ℕ) : WithTop ℕ) < a) : ENat.toENNReal a = ((n + 1 : ℕ) : ℝ≥0∞) := by
  cases a with
  | top => exact absurd (WithTop.coe_lt_top _) h'
  | coe m =>
    have h1 : n < m := WithTop.coe_lt_coe.mp h
    have h2 : ¬n + 1 < m := fun h2 => h' (WithTop.coe_lt_coe.mpr h2)
    have hm : m = n + 1 := by omega
    subst hm
    exact ENat.toENNReal_coe (n + 1)

private theorem measurableSet_natCast_lt {ℱ : Filtration ℕ m0} {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) : MeasurableSet[ℱ n] {ω | (n : WithTop ℕ) < τ ω} :=
  (hτ.measurableSet_le n).compl.congr (by ext ω; simp)

private theorem measurable_toENNReal_of_isStoppingTime {ℱ : Filtration ℕ m0}
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable fun ω => ENat.toENNReal (τ ω) := by
  have hτm : @Measurable Ω ℕ∞ m0 _ (fun ω => τ ω) :=
    ENat.measurable_iff.mpr fun n => ℱ.le n _ (hτ.measurableSet_eq_of_countable n)
  exact (measurable_of_countable ENat.toENNReal).comp hτm

/-- Monotone convergence through the truncations `min T n`. -/
private theorem lintegral_toENNReal_rpow_le_of_min {τ : Ω → WithTop ℕ}
    (hT : Measurable fun ω => ENat.toENNReal (τ ω)) {β : ℝ} (hβ : 0 < β) {K : ℝ≥0∞}
    (hK : ∀ n : ℕ, ∫⁻ ω, min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) ^ β ∂μ ≤ K) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ ≤ K := by
  have hsup (x : ℝ≥0∞) : x ^ β = ⨆ n : ℕ, min x (n : ℝ≥0∞) ^ β := by
    have h1 : (⨆ n : ℕ, min x (n : ℝ≥0∞)) = x := by
      apply le_antisymm (iSup_le fun n => min_le_left _ _)
      rcases eq_or_ne x ⊤ with rfl | hx
      · simp [ENNReal.iSup_natCast]
      · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hx
        exact le_iSup_of_le n (le_min le_rfl hn.le)
    have h2 := (ENNReal.orderIsoRpow β hβ).map_iSup fun n : ℕ => min x (n : ℝ≥0∞)
    simpa only [ENNReal.orderIsoRpow_apply, h1] using h2
  calc
    ∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ =
        ∫⁻ ω, ⨆ n : ℕ, min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) ^ β ∂μ :=
      lintegral_congr fun ω => hsup _
    _ = ⨆ n : ℕ, ∫⁻ ω, min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) ^ β ∂μ :=
      lintegral_iSup (fun n => (hT.min measurable_const).pow_const β)
        (fun m n hmn ω => ENNReal.rpow_le_rpow
          (min_le_min_left _ (by exact_mod_cast hmn)) hβ.le)
    _ ≤ K := iSup_le hK

/-- Set-integral domination on all `ℱ n`-measurable subsets of `s₀` extends to every
`ℱ n`-measurable weight. -/
private theorem setLIntegral_mul_le_of_forall {ℱ : Filtration ℕ m0} {n : ℕ} {s₀ : Set Ω}
    (hs₀ : MeasurableSet[ℱ n] s₀) {f h : Ω → ℝ≥0∞} (hf : Measurable f) (hh : Measurable h)
    (hfh : ∀ s, MeasurableSet[ℱ n] s → s ⊆ s₀ →
      ∫⁻ ω in s, f ω ∂μ ≤ ∫⁻ ω in s, h ω ∂μ)
    {g : Ω → ℝ≥0∞} (hg : Measurable[ℱ n] g) :
    ∫⁻ ω in s₀, g ω * f ω ∂μ ≤ ∫⁻ ω in s₀, g ω * h ω ∂μ := by
  have hle : ((μ.restrict s₀).withDensity f).trim (ℱ.le n) ≤
      ((μ.restrict s₀).withDensity h).trim (ℱ.le n) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    have hs' : MeasurableSet s := ℱ.le n s hs
    rw [trim_measurableSet_eq (ℱ.le n) hs, trim_measurableSet_eq (ℱ.le n) hs,
      withDensity_apply _ hs', withDensity_apply _ hs',
      Measure.restrict_restrict hs']
    exact hfh (s ∩ s₀) (hs.inter hs₀) inter_subset_right
  have hgm : Measurable g := hg.mono (ℱ.le n) le_rfl
  have h1 := lintegral_mono' hle (le_refl g)
  rw [lintegral_trim (ℱ.le n) hg, lintegral_trim (ℱ.le n) hg,
    lintegral_withDensity_eq_lintegral_mul _ hf hgm,
    lintegral_withDensity_eq_lintegral_mul _ hh hgm] at h1
  simpa only [Pi.mul_apply, mul_comm] using h1

/-! ### The equality branch `1 ≤ p = β` -/

/-- The convexity weight of the time-space power step. -/
private noncomputable def stepWeight (p l w x : ℝ) : ℝ :=
  l * x / (w + l * x) * ((w + l * x) / x) ^ p

private theorem stepWeight_nonneg {p l w x : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hx : 0 ≤ x) :
    0 ≤ stepWeight p l w x := by
  unfold stepWeight
  positivity

private theorem stepWeight_le {p l w x r : ℝ} (hp : 0 ≤ p) (hl : 0 < l) (hw : 0 ≤ w)
    (hr : 0 < r) (hrx : r ≤ x) : stepWeight p l w x ≤ (w / r + l) ^ p := by
  unfold stepWeight
  have hx : 0 < x := hr.trans_le hrx
  have hz : 0 < w + l * x := by positivity
  have hθ : l * x / (w + l * x) ≤ 1 := by
    rw [div_le_one hz]
    linarith
  have hzx : (w + l * x) / x ≤ w / r + l := by
    rw [add_div, mul_div_assoc, div_self hx.ne', mul_one]
    gcongr
  calc
    l * x / (w + l * x) * ((w + l * x) / x) ^ p ≤ 1 * ((w + l * x) / x) ^ p := by
      gcongr
    _ ≤ (w / r + l) ^ p := by
      rw [one_mul]
      exact Real.rpow_le_rpow (by positivity) hzx hp

/-- One step of the time-space power: convexity of `x ↦ x ^ p` at the two points `w + l x`
and `(w + l x) y / x`, followed by Bernoulli's inequality. -/
private theorem rpow_time_step_real {p c l x y w : ℝ} (hp : 1 ≤ p) (hc : 0 < c)
    (hl : l * c = p) (hx : 0 < x) (hy : 0 ≤ y) (hw : 1 ≤ w) :
    (w + l * y) ^ p + stepWeight p l w x * x ^ p ≤
      (w - 1 + l * x) ^ p + stepWeight p l w x * (y ^ p + c * x ^ (p - 1)) := by
  unfold stepWeight
  have hl0 : 0 < l := by
    rcases lt_or_ge 0 l with h | h
    · exact h
    · have : l * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hc.le
      linarith
  have hlx : 0 < l * x := mul_pos hl0 hx
  set z := w + l * x with hz
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  set θ := l * x / z with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hz0]
    linarith
  have hzy : (0 : ℝ) ≤ z * y / x := by positivity
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hz0.le) (Set.mem_Ici.mpr hzy)
    (sub_nonneg.mpr hθ1) hθ0 (by ring : 1 - θ + θ = 1)
  simp only [smul_eq_mul] at hconv
  have hcomb : (1 - θ) * z + θ * (z * y / x) = w + l * y := by
    rw [hθ, hz]
    field_simp
    ring
  rw [hcomb] at hconv
  have hA : (z / x) ^ p * x ^ p = z ^ p := by
    rw [← Real.mul_rpow (by positivity) hx.le, div_mul_cancel₀ _ hx.ne']
  have hB : (z / x) ^ p * y ^ p = (z * y / x) ^ p := by
    rw [← Real.mul_rpow (by positivity) hy]
    congr 1
    ring
  have hC : (z / x) ^ p * x ^ (p - 1) = z ^ p / x := by
    rw [Real.rpow_sub_one hx.ne', ← hA]
    field_simp
  have hD : θ * c * (z ^ p / x) = p * z ^ p / z := by
    rw [hθ, ← hl]
    field_simp
  have hbern : z ^ p - p * z ^ p / z ≤ (z - 1) ^ p := by
    have hs : -1 ≤ -1 / z := by
      rw [neg_div, neg_le_neg_iff, div_le_one hz0]
      exact hz1
    have h1 := one_add_mul_self_le_rpow_one_add hs hp
    have hbase : 0 ≤ 1 + -1 / z := by linarith
    have h2 : (z - 1) ^ p = (1 + -1 / z) ^ p * z ^ p := by
      rw [← Real.mul_rpow hbase hz0.le]
      congr 1
      field_simp
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hz0.le p)
    calc
      z ^ p - p * z ^ p / z = (1 + p * (-1 / z)) * z ^ p := by
        field_simp
        ring
      _ ≤ _ := h3
  have hE : w - 1 + l * x = z - 1 := by
    rw [hz]
    ring
  rw [hE]
  calc
    (w + l * y) ^ p + θ * (z / x) ^ p * x ^ p = (w + l * y) ^ p + θ * z ^ p := by
      rw [mul_assoc, hA]
    _ ≤ (1 - θ) * z ^ p + θ * (z * y / x) ^ p + θ * z ^ p := by linarith
    _ = z ^ p + θ * (z * y / x) ^ p := by ring
    _ ≤ (z - 1) ^ p + p * z ^ p / z + θ * (z * y / x) ^ p := by linarith
    _ = (z - 1) ^ p + θ * ((z / x) ^ p * y ^ p) + θ * c * ((z / x) ^ p * x ^ (p - 1)) := by
      rw [hB, hC, hD]
      ring
    _ = (z - 1) ^ p + θ * (z / x) ^ p * (y ^ p + c * x ^ (p - 1)) := by ring

private theorem rpow_time_step {p c l x y : ℝ} {n : ℕ} (hp : 1 ≤ p) (hc : 0 < c)
    (hl : l * c = p) (hx : 0 < x) (hy : 0 ≤ y) :
    ENNReal.ofReal (((n : ℝ) + 1 + l * y) ^ p) +
        ENNReal.ofReal (stepWeight p l ((n : ℝ) + 1) x) * ENNReal.ofReal (x ^ p) ≤
      ENNReal.ofReal (((n : ℝ) + l * x) ^ p) +
        ENNReal.ofReal (stepWeight p l ((n : ℝ) + 1) x) *
          (ENNReal.ofReal (y ^ p) + ENNReal.ofReal c * ENNReal.ofReal (x ^ (p - 1))) := by
  have hl0 : 0 ≤ l := by
    rcases le_or_gt 0 l with h | h
    · exact h
    · have : l * c < 0 := mul_neg_of_neg_of_pos h hc
      linarith
  have hα : 0 ≤ stepWeight p l ((n : ℝ) + 1) x :=
    stepWeight_nonneg hl0 (by positivity) hx.le
  have h := rpow_time_step_real (w := (n : ℝ) + 1) hp hc hl hx hy
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  rw [show (n : ℝ) + 1 - 1 + l * x = n + l * x by ring] at h
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy p
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
  have hxp' : 0 ≤ x ^ (p - 1) := Real.rpow_nonneg hx.le _
  calc
    ENNReal.ofReal (((n : ℝ) + 1 + l * y) ^ p) +
        ENNReal.ofReal (stepWeight p l ((n : ℝ) + 1) x) * ENNReal.ofReal (x ^ p) =
        ENNReal.ofReal (((n : ℝ) + 1 + l * y) ^ p +
          stepWeight p l ((n : ℝ) + 1) x * x ^ p) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hα]
    _ ≤ ENNReal.ofReal (((n : ℝ) + l * x) ^ p +
          stepWeight p l ((n : ℝ) + 1) x * (y ^ p + c * x ^ (p - 1))) :=
      ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hα,
        ENNReal.ofReal_add hyp (by positivity), ENNReal.ofReal_mul hc.le]

private theorem lintegral_time_rpow_le_of_one_le [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {p c r A : ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) (hr : 0 < r) (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ) (hX0 : ∀ k ω, 0 ≤ X k ω)
    (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = A) (hA0 : 0 ≤ A)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
        (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
          ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) :
    (∫⁻ ω, ENat.toENNReal (τ ω) ^ p ∂μ) ≤ ENNReal.ofReal ((p / c) ^ p * A ^ p) := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < p / c := div_pos hp0 hc
  have hl : p / c * c = p := div_mul_cancel₀ p hc.ne'
  have hXm : ∀ k, Measurable (X k) := fun k => (hX k).measurable.mono (ℱ.le k) le_rfl
  have hs : ∀ n : ℕ, MeasurableSet[ℱ n] {ω | (n : WithTop ℕ) < τ ω} :=
    measurableSet_natCast_lt hτ
  have hsm : ∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < τ ω} := fun n => ℱ.le n _ (hs n)
  have hF : ∀ (k : ℕ) (q : ℝ), Measurable fun ω => ENNReal.ofReal (X k ω ^ q) :=
    fun k q => ((hXm k).pow_const q).ennreal_ofReal
  -- Finiteness of the powers before entrance.
  have hfin : ∀ n : ℕ, ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, ENNReal.ofReal (X n ω ^ p) ∂μ ≤
      ENNReal.ofReal (A ^ p) := by
    intro n
    induction n with
    | zero =>
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ p) ∂μ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ _, ENNReal.ofReal (A ^ p) ∂μ :=
          lintegral_congr_ae (hA.mono fun ω h => by simp only [h])
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    | succ n ih =>
      calc
        _ ≤ ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, ENNReal.ofReal (X (n + 1) ω ^ p) ∂μ :=
          lintegral_mono_set fun ω hω => lt_trans (natCast_lt_natCast_succ n) hω
        _ ≤ _ := le_self_add
        _ ≤ _ := hdrift n _ (hs n) subset_rfl
        _ ≤ _ := ih
  -- The supermartingale step of the time-space power.
  have hstep : ∀ n : ℕ,
      ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
          ENNReal.ofReal (((n : ℝ) + 1 + p / c * X (n + 1) ω) ^ p) ∂μ ≤
        ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
          ENNReal.ofReal (((n : ℝ) + p / c * X n ω) ^ p) ∂μ := by
    intro n
    have hgm : Measurable[ℱ n] fun ω =>
        ENNReal.ofReal (stepWeight p (p / c) ((n : ℝ) + 1) (X n ω)) := by
      have hw : Measurable fun x : ℝ => stepWeight p (p / c) ((n : ℝ) + 1) x := by
        unfold stepWeight
        fun_prop
      exact ENNReal.measurable_ofReal.comp (hw.comp (hX n).measurable)
    have hfh : ∀ t, MeasurableSet[ℱ n] t → t ⊆ {ω | (n : WithTop ℕ) < τ ω} →
        ∫⁻ ω in t, (ENNReal.ofReal (X (n + 1) ω ^ p) +
            ENNReal.ofReal c * ENNReal.ofReal (X n ω ^ (p - 1))) ∂μ ≤
          ∫⁻ ω in t, ENNReal.ofReal (X n ω ^ p) ∂μ := by
      intro t ht hts
      rw [lintegral_add_left (hF _ _), lintegral_const_mul _ (hF _ _)]
      exact hdrift n t ht hts
    have hweighted := setLIntegral_mul_le_of_forall (hs n)
      ((hF (n + 1) p).add (measurable_const.mul (hF n (p - 1)))) (hF n p) hfh hgm
    have hK : ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
        ENNReal.ofReal (stepWeight p (p / c) ((n : ℝ) + 1) (X n ω)) *
          ENNReal.ofReal (X n ω ^ p) ∂μ ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      calc
        _ ≤ ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
            ENNReal.ofReal ((((n : ℝ) + 1) / r + p / c) ^ p) * ENNReal.ofReal (X n ω ^ p) ∂μ := by
          apply setLIntegral_mono' (hsm n)
          intro ω hω
          gcongr
          exact stepWeight_le hp0.le hl0 (by positivity) hr (hrX n ω hω)
        _ = ENNReal.ofReal ((((n : ℝ) + 1) / r + p / c) ^ p) *
            ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, ENNReal.ofReal (X n ω ^ p) ∂μ :=
          lintegral_const_mul _ (hF n p)
        _ ≤ ENNReal.ofReal ((((n : ℝ) + 1) / r + p / c) ^ p) * ENNReal.ofReal (A ^ p) := by
          gcongr
          exact hfin n
    have hZ1 : Measurable fun ω => ENNReal.ofReal (((n : ℝ) + 1 + p / c * X (n + 1) ω) ^ p) := by
      have := hXm (n + 1)
      fun_prop
    have hZ0 : Measurable fun ω => ENNReal.ofReal (((n : ℝ) + p / c * X n ω) ^ p) := by
      have := hXm n
      fun_prop
    apply ENNReal.le_of_add_le_add_right hK
    calc
      _ = ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
          (ENNReal.ofReal (((n : ℝ) + 1 + p / c * X (n + 1) ω) ^ p) +
            ENNReal.ofReal (stepWeight p (p / c) ((n : ℝ) + 1) (X n ω)) *
              ENNReal.ofReal (X n ω ^ p)) ∂μ := (lintegral_add_left hZ1 _).symm
      _ ≤ ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
          (ENNReal.ofReal (((n : ℝ) + p / c * X n ω) ^ p) +
            ENNReal.ofReal (stepWeight p (p / c) ((n : ℝ) + 1) (X n ω)) *
              (ENNReal.ofReal (X (n + 1) ω ^ p) +
                ENNReal.ofReal c * ENNReal.ofReal (X n ω ^ (p - 1)))) ∂μ :=
        setLIntegral_mono' (hsm n) fun ω hω =>
          rpow_time_step hp hc hl (hr.trans_le (hrX n ω hω)) (hX0 _ _)
      _ = _ := lintegral_add_left hZ0 _
      _ ≤ _ := add_le_add le_rfl hweighted
  -- The truncated potential.
  let V : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    if (n : WithTop ℕ) < τ ω then ENNReal.ofReal (((n : ℝ) + p / c * X n ω) ^ p)
    else ENat.toENNReal (τ ω) ^ p
  have hV : ∀ n : ℕ, ∫⁻ ω, V n ω ∂μ ≤ ENNReal.ofReal ((p / c * A) ^ p) := by
    intro n
    induction n with
    | zero =>
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((p / c * X 0 ω) ^ p) ∂μ := by
          apply lintegral_mono
          intro ω
          simp only [V]
          split_ifs with h
          · simp
          · calc
              ENat.toENNReal (τ ω) ^ p ≤ ((0 : ℕ) : ℝ≥0∞) ^ p :=
                ENNReal.rpow_le_rpow (toENNReal_le_natCast h) hp0.le
              _ = 0 := by simp [ENNReal.zero_rpow_of_pos hp0]
              _ ≤ _ := zero_le
        _ = ∫⁻ _, ENNReal.ofReal ((p / c * A) ^ p) ∂μ :=
          lintegral_congr_ae (hA.mono fun ω h => by simp only [h])
        _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    | succ n ih =>
      calc
        _ = (∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, V (n + 1) ω ∂μ) +
            ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}ᶜ, V (n + 1) ω ∂μ :=
          (lintegral_add_compl _ (hsm n)).symm
        _ ≤ (∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}, V n ω ∂μ) +
            ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω}ᶜ, V n ω ∂μ := by
          gcongr ?_ + ?_
          · calc
              _ ≤ ∫⁻ ω in {ω | (n : WithTop ℕ) < τ ω},
                  ENNReal.ofReal (((n : ℝ) + 1 + p / c * X (n + 1) ω) ^ p) ∂μ := by
                apply setLIntegral_mono' (hsm n)
                intro ω hω
                simp only [V]
                split_ifs with h
                · push_cast
                  exact le_rfl
                · rw [toENNReal_eq_succ hω h, ← ENNReal.ofReal_natCast,
                    ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp0.le]
                  apply ENNReal.ofReal_le_ofReal
                  apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hp0.le
                  push_cast
                  have := mul_nonneg hl0.le (hX0 (n + 1) ω)
                  linarith
              _ ≤ _ := hstep n
              _ = _ := by
                apply setLIntegral_congr_fun (hsm n)
                intro ω hω
                simp only [V, ite_eq_left (show (n : WithTop ℕ) < τ ω from hω)]
          · apply le_of_eq
            apply setLIntegral_congr_fun (hsm n).compl
            intro ω hω
            have h1 : ¬(n : WithTop ℕ) < τ ω := hω
            have h2 : ¬((n + 1 : ℕ) : WithTop ℕ) < τ ω := fun h =>
              h1 (lt_trans (natCast_lt_natCast_succ n) h)
            simp only [V, ite_eq_right h1, ite_eq_right h2]
        _ = _ := lintegral_add_compl _ (hsm n)
        _ ≤ _ := ih
  have hmin : ∀ n : ℕ, ∫⁻ ω, min (ENat.toENNReal (τ ω)) (n : ℝ≥0∞) ^ p ∂μ ≤
      ENNReal.ofReal ((p / c * A) ^ p) := by
    intro n
    refine le_trans (lintegral_mono fun ω => ?_) (hV n)
    simp only [V]
    split_ifs with h
    · rw [min_eq_right (natCast_lt_toENNReal_iff.mpr h).le, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hp0.le]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hp0.le
      have := mul_nonneg hl0.le (hX0 n ω)
      linarith
    · rw [min_eq_left (toENNReal_le_natCast h)]
  calc
    _ ≤ ENNReal.ofReal ((p / c * A) ^ p) :=
      lintegral_toENNReal_rpow_le_of_min (measurable_toENNReal_of_isStoppingTime hτ) hp0 hmin
    _ = _ := by rw [Real.mul_rpow hl0.le hA0]

/-! ### The strict-slack branch `β < p ≤ 1` -/

/-- Alive at time `n`, and below the level `L` at every earlier time. -/
private def belowBefore (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (L : ℝ) (n : ℕ) : Set Ω :=
  {ω | (n : WithTop ℕ) < τ ω ∧ ∀ k < n, X k ω < L}

/-- Some time before `n`, and before entrance, has the process at level at least `L`. -/
private def exitBefore (X : ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (L : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k < n, (k : WithTop ℕ) < τ ω ∧ L ≤ X k ω}

private theorem measurableSet_belowBefore {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : StronglyAdapted ℱ X) (hτ : IsStoppingTime ℱ τ) (L : ℝ)
    (n : ℕ) : MeasurableSet[ℱ n] (belowBefore X τ L n) := by
  have h : belowBefore X τ L n =
      {ω | (n : WithTop ℕ) < τ ω} ∩ ⋂ k, ⋂ (_ : k < n), {ω | X k ω < L} := by
    ext ω
    simp [belowBefore]
  rw [h]
  exact (measurableSet_natCast_lt hτ n).inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun hk => ℱ.mono hk.le _ ((hX k).measurable measurableSet_Iio))

/-- The stopped power, the upper exits at level `L`, and the drift payments below `L`. -/
private theorem exit_potential_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {p c r A L : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hL : 0 < L) (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ)
    (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = A)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
        (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
          ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) (n : ℕ) :
    (∫⁻ ω in belowBefore X τ L n, ENNReal.ofReal (X n ω ^ p) ∂μ) +
        ENNReal.ofReal (L ^ p) * μ (exitBefore X τ L n) +
        ENNReal.ofReal (c * L ^ (p - 1)) *
          ∑ k ∈ Finset.range n, μ (belowBefore X τ L k ∩ {ω | X k ω < L}) ≤
      ENNReal.ofReal (A ^ p) := by
  have hXm : ∀ k, Measurable (X k) := fun k => (hX k).measurable.mono (ℱ.le k) le_rfl
  have hF : ∀ (k : ℕ) (q : ℝ), Measurable fun ω => ENNReal.ofReal (X k ω ^ q) :=
    fun k q => ((hXm k).pow_const q).ennreal_ofReal
  induction n with
  | zero =>
    have hE : exitBefore X τ L 0 = ∅ := by
      ext ω
      simp [exitBefore]
    rw [hE, measure_empty, mul_zero, add_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      add_zero]
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal (X 0 ω ^ p) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ _, ENNReal.ofReal (A ^ p) ∂μ :=
        lintegral_congr_ae (hA.mono fun ω h => by simp only [h])
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hHm : MeasurableSet[ℱ n] (belowBefore X τ L n) := measurableSet_belowBefore hX hτ L n
    have hBm : MeasurableSet[ℱ n] {ω | X n ω < L} := (hX n).measurable measurableSet_Iio
    have hGsub : belowBefore X τ L n ∩ {ω | X n ω < L} ⊆ {ω | (n : WithTop ℕ) < τ ω} :=
      fun ω hω => hω.1.1
    have hf1 : belowBefore X τ L (n + 1) ⊆ belowBefore X τ L n ∩ {ω | X n ω < L} := by
      rintro ω ⟨hτω, hlt⟩
      exact ⟨⟨lt_trans (natCast_lt_natCast_succ n) hτω,
        fun k hk => hlt k (Nat.lt_succ_of_lt hk)⟩, hlt n (Nat.lt_succ_self n)⟩
    have hf2 : exitBefore X τ L (n + 1) ⊆
        exitBefore X τ L n ∪ (belowBefore X τ L n \ {ω | X n ω < L}) := by
      rintro ω ⟨k, hk, hkτ, hLk⟩
      by_cases hω : ω ∈ exitBefore X τ L n
      · exact Or.inl hω
      · right
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact absurd ⟨k, h, hkτ, hLk⟩ hω
        · refine ⟨⟨hkτ, fun j hj => ?_⟩, fun h => (not_lt.mpr hLk) h⟩
          by_contra hj'
          exact hω ⟨j, hj, lt_trans (by exact_mod_cast hj) hkτ, not_lt.mp hj'⟩
    have hf4 : ENNReal.ofReal (L ^ p) * μ (belowBefore X τ L n \ {ω | X n ω < L}) ≤
        ∫⁻ ω in belowBefore X τ L n \ {ω | X n ω < L}, ENNReal.ofReal (X n ω ^ p) ∂μ := by
      rw [← setLIntegral_const]
      apply setLIntegral_mono (hF n p)
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hL.le (not_lt.mp hω.2) hp0.le)
    have hf5 : ENNReal.ofReal (c * L ^ (p - 1)) *
          μ (belowBefore X τ L n ∩ {ω | X n ω < L}) ≤
        ENNReal.ofReal c * ∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L},
          ENNReal.ofReal (X n ω ^ (p - 1)) ∂μ := by
      rw [ENNReal.ofReal_mul hc.le, mul_assoc, ← setLIntegral_const]
      refine mul_le_mul_right ?_ _
      apply setLIntegral_mono (hF n (p - 1))
      intro ω hω
      have hxr : 0 < X n ω := hr.trans_le (hrX n ω hω.1.1)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hxr hω.2.le (by linarith))
    have hf6 := hdrift n _ (hHm.inter hBm) hGsub
    have hf7 := lintegral_inter_add_sdiff (μ := μ) (fun ω => ENNReal.ofReal (X n ω ^ p))
      (belowBefore X τ L n) (ℱ.le n _ hBm)
    have hf8 : μ (exitBefore X τ L (n + 1)) ≤
        μ (exitBefore X τ L n) + μ (belowBefore X τ L n \ {ω | X n ω < L}) :=
      (measure_mono hf2).trans (measure_union_le _ _)
    calc
      _ ≤ (∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L},
            ENNReal.ofReal (X (n + 1) ω ^ p) ∂μ) +
          ENNReal.ofReal (L ^ p) * (μ (exitBefore X τ L n) +
            μ (belowBefore X τ L n \ {ω | X n ω < L})) +
          ENNReal.ofReal (c * L ^ (p - 1)) *
            (∑ k ∈ Finset.range n, μ (belowBefore X τ L k ∩ {ω | X k ω < L}) +
              μ (belowBefore X τ L n ∩ {ω | X n ω < L})) :=
        add_le_add (add_le_add (lintegral_mono_set hf1) (mul_le_mul_right hf8 _)) le_rfl
      _ = ((∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L},
            ENNReal.ofReal (X (n + 1) ω ^ p) ∂μ) +
          ENNReal.ofReal (c * L ^ (p - 1)) * μ (belowBefore X τ L n ∩ {ω | X n ω < L})) +
          ENNReal.ofReal (L ^ p) * μ (belowBefore X τ L n \ {ω | X n ω < L}) +
          (ENNReal.ofReal (L ^ p) * μ (exitBefore X τ L n) +
            ENNReal.ofReal (c * L ^ (p - 1)) *
              ∑ k ∈ Finset.range n, μ (belowBefore X τ L k ∩ {ω | X k ω < L})) := by ring
      _ ≤ ((∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L},
            ENNReal.ofReal (X (n + 1) ω ^ p) ∂μ) +
          ENNReal.ofReal c * ∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L},
            ENNReal.ofReal (X n ω ^ (p - 1)) ∂μ) +
          (∫⁻ ω in belowBefore X τ L n \ {ω | X n ω < L}, ENNReal.ofReal (X n ω ^ p) ∂μ) +
          (ENNReal.ofReal (L ^ p) * μ (exitBefore X τ L n) +
            ENNReal.ofReal (c * L ^ (p - 1)) *
              ∑ k ∈ Finset.range n, μ (belowBefore X τ L k ∩ {ω | X k ω < L})) :=
        add_le_add (add_le_add (add_le_add le_rfl hf5) hf4) le_rfl
      _ ≤ (∫⁻ ω in belowBefore X τ L n ∩ {ω | X n ω < L}, ENNReal.ofReal (X n ω ^ p) ∂μ) +
          (∫⁻ ω in belowBefore X τ L n \ {ω | X n ω < L}, ENNReal.ofReal (X n ω ^ p) ∂μ) +
          (ENNReal.ofReal (L ^ p) * μ (exitBefore X τ L n) +
            ENNReal.ofReal (c * L ^ (p - 1)) *
              ∑ k ∈ Finset.range n, μ (belowBefore X τ L k ∩ {ω | X k ω < L})) :=
        add_le_add (add_le_add hf6 le_rfl) le_rfl
      _ = _ := by
        rw [hf7]
        ring
      _ ≤ _ := ih

/-- The polynomial tail of the entrance time in the strict-slack branch. -/
private theorem measure_lt_toENNReal_le [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {p c r A : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hc : 0 < c) (hr : 0 < r) (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ)
    (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = A) (hA0 : 0 ≤ A)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
        (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
          ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) {t : ℝ} (ht : 0 < t) :
    μ {ω | ENNReal.ofReal t < ENat.toENNReal (τ ω)} ≤
      ENNReal.ofReal ((1 + c⁻¹) * A ^ p / t ^ p) := by
  set N := ⌊t⌋₊ with hN
  have hpot := exit_potential_le hp0 hp1 hc hr ht hX hτ hrX hA hdrift (N + 1)
  have hanti : ∀ k ≤ N, μ (belowBefore X τ t N ∩ {ω | X N ω < t}) ≤
      μ (belowBefore X τ t k ∩ {ω | X k ω < t}) := by
    intro k hk
    apply measure_mono
    rintro ω ⟨⟨hτω, hlt⟩, hNt⟩
    rcases hk.lt_or_eq with hk | rfl
    · exact ⟨⟨lt_of_le_of_lt (by exact_mod_cast hk.le) hτω, fun j hj => hlt j (hj.trans hk)⟩,
        hlt k hk⟩
    · exact ⟨⟨hτω, hlt⟩, hNt⟩
  have hsum : ((N + 1 : ℕ) : ℝ≥0∞) * μ (belowBefore X τ t N ∩ {ω | X N ω < t}) ≤
      ∑ k ∈ Finset.range (N + 1), μ (belowBefore X τ t k ∩ {ω | X k ω < t}) := by
    have := Finset.card_nsmul_le_sum (Finset.range (N + 1))
      (fun k => μ (belowBefore X τ t k ∩ {ω | X k ω < t}))
      (μ (belowBefore X τ t N ∩ {ω | X N ω < t}))
      (fun k hk => hanti k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simpa [nsmul_eq_mul] using this
  have hkey : ENNReal.ofReal (t ^ p) * μ (exitBefore X τ t (N + 1)) +
      ENNReal.ofReal (c * t ^ (p - 1)) *
        (((N + 1 : ℕ) : ℝ≥0∞) * μ (belowBefore X τ t N ∩ {ω | X N ω < t})) ≤
      ENNReal.ofReal (A ^ p) := by
    refine le_trans ?_ hpot
    rw [add_assoc]
    exact le_add_left (add_le_add le_rfl (mul_le_mul_right hsum _))
  set e := μ (exitBefore X τ t (N + 1)) with he_def
  set g := μ (belowBefore X τ t N ∩ {ω | X N ω < t}) with hg_def
  have he : e ≠ ⊤ := measure_ne_top _ _
  have hg : g ≠ ⊤ := measure_ne_top _ _
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have htp' : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  have hAp : 0 ≤ A ^ p := Real.rpow_nonneg hA0 p
  have hct : 0 ≤ c * t ^ (p - 1) := by positivity
  have hreal : t ^ p * e.toReal + c * t ^ (p - 1) * (((N : ℝ) + 1) * g.toReal) ≤ A ^ p := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkey
    rw [ENNReal.toReal_ofReal hAp,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top he)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hg)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal htp.le, ENNReal.toReal_ofReal hct, ENNReal.toReal_natCast] at h1
    push_cast at h1
    exact h1
  have hsub : {ω | ENNReal.ofReal t < ENat.toENNReal (τ ω)} ⊆
      exitBefore X τ t (N + 1) ∪ (belowBefore X τ t N ∩ {ω | X N ω < t}) := by
    intro ω hω
    have hNτ : (N : WithTop ℕ) < τ ω := by
      apply natCast_lt_toENNReal_iff.mp
      refine lt_of_le_of_lt ?_ hω
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le ht.le)
    by_cases hall : ∀ k ≤ N, X k ω < t
    · exact Or.inr ⟨⟨hNτ, fun k hk => hall k hk.le⟩, hall N le_rfl⟩
    · push Not at hall
      obtain ⟨k, hk, hkt⟩ := hall
      exact Or.inl ⟨k, Nat.lt_succ_of_le hk, lt_of_le_of_lt (by exact_mod_cast hk) hNτ, hkt⟩
  have hN1 : t ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have htt : t ^ (p - 1) * t = t ^ p := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp
  have he0 : 0 ≤ e.toReal := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ g.toReal := ENNReal.toReal_nonneg
  have h2 : c * t ^ p * g.toReal ≤ c * t ^ (p - 1) * (((N : ℝ) + 1) * g.toReal) := by
    have h' : t * g.toReal ≤ ((N : ℝ) + 1) * g.toReal := mul_le_mul_of_nonneg_right hN1 hg0
    calc
      c * t ^ p * g.toReal = c * t ^ (p - 1) * (t * g.toReal) := by
        rw [← htt]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h' hct
  have h3 : 0 ≤ c * t ^ (p - 1) * (((N : ℝ) + 1) * g.toReal) := by positivity
  have h4 : 0 ≤ t ^ p * e.toReal := by positivity
  have h5 : t ^ p * e.toReal ≤ A ^ p := by linarith
  have h6 : c * t ^ p * g.toReal ≤ A ^ p := by linarith
  have hbound : e.toReal + g.toReal ≤ (1 + c⁻¹) * A ^ p / t ^ p := by
    rw [le_div_iff₀ htp]
    have h7 : g.toReal * t ^ p ≤ c⁻¹ * A ^ p := by
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    nlinarith
  calc
    μ {ω | ENNReal.ofReal t < ENat.toENNReal (τ ω)} ≤ e + g :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (e.toReal + g.toReal) := by
      rw [ENNReal.ofReal_add he0 hg0, ENNReal.ofReal_toReal he, ENNReal.ofReal_toReal hg]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbound

/-- A dyadic decomposition of the power of an extended time. -/
private theorem rpow_le_dyadic_tsum {T : Ω → ℝ≥0∞} {A β : ℝ} (hA : 0 < A) (hβ : 0 < β)
    (ω : Ω) :
    T ω ^ β ≤ ENNReal.ofReal (A ^ β) +
      ∑' m : ℕ, {ω | ENNReal.ofReal (A * 2 ^ m) < T ω}.indicator
        (fun _ => ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β)) ω := by
  by_cases h0 : T ω ≤ ENNReal.ofReal A
  · calc
      T ω ^ β ≤ ENNReal.ofReal A ^ β := ENNReal.rpow_le_rpow h0 hβ.le
      _ = ENNReal.ofReal (A ^ β) := ENNReal.ofReal_rpow_of_nonneg hA.le hβ.le
      _ ≤ _ := le_self_add
  rw [not_le] at h0
  refine le_add_left ?_
  rcases eq_or_ne (T ω) ⊤ with htop | htop
  · have hterm : ∀ m : ℕ, ENNReal.ofReal (A ^ β) ≤
        {ω | ENNReal.ofReal (A * 2 ^ m) < T ω}.indicator
          (fun _ => ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β)) ω := by
      intro m
      have hmem : ENNReal.ofReal (A * 2 ^ m) < T ω := by
        rw [htop]
        exact ENNReal.ofReal_lt_top
      rw [Set.indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal (A * 2 ^ m) < T ω} from hmem)]
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow hA.le _ hβ.le
      have : (1 : ℝ) ≤ 2 ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    have hsum := ENNReal.tsum_le_tsum hterm
    rw [ENNReal.tsum_const_eq_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hA β)).ne'] at hsum
    rw [htop, ENNReal.top_rpow_of_pos hβ]
    exact hsum
  · have hu : A < (T ω).toReal := (ENNReal.ofReal_lt_iff_lt_toReal hA.le htop).mp h0
    have hex : ∃ j : ℕ, (T ω).toReal ≤ A * 2 ^ j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((T ω).toReal / A) one_lt_two
      refine ⟨j, ?_⟩
      rw [div_lt_iff₀ hA] at hj
      linarith
    classical
    have hj0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h, pow_zero, mul_one] at this
      linarith
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hup : (T ω).toReal ≤ A * 2 ^ (m + 1) := by
      rw [← hm]
      exact Nat.find_spec hex
    have hlow : A * 2 ^ m < (T ω).toReal := by
      exact not_le.mp (Nat.find_min hex (show m < Nat.find hex by omega))
    have hmem : ENNReal.ofReal (A * 2 ^ m) < T ω :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mpr hlow
    calc
      T ω ^ β = ENNReal.ofReal ((T ω).toReal ^ β) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hβ.le,
          ENNReal.ofReal_toReal htop]
      _ ≤ ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ENNReal.toReal_nonneg hup hβ.le)
      _ = {ω | ENNReal.ofReal (A * 2 ^ m) < T ω}.indicator
          (fun _ => ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β)) ω := by
        rw [Set.indicator_of_mem (show ω ∈ {ω | ENNReal.ofReal (A * 2 ^ m) < T ω} from hmem)]
      _ ≤ _ := ENNReal.le_tsum (f := fun m : ℕ => {ω | ENNReal.ofReal (A * 2 ^ m) < T ω}.indicator
          (fun _ => ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β)) ω) m

/-- A polynomial tail of order `p` gives every smaller moment by dyadic summation. -/
private theorem lintegral_rpow_le_of_tail [IsProbabilityMeasure μ] {T : Ω → ℝ≥0∞}
    (hT : Measurable T) {A β p K : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβp : β < p) (hK : 0 ≤ K)
    (htail : ∀ t : ℝ, 0 < t →
      μ {ω | ENNReal.ofReal t < T ω} ≤ ENNReal.ofReal (K * A ^ p / t ^ p)) :
    ∫⁻ ω, T ω ^ β ∂μ ≤ ENNReal.ofReal ((1 + K * 2 ^ β / (1 - 2 ^ (β - p))) * A ^ β) := by
  have hρ0 : (0 : ℝ) ≤ 2 ^ (β - p) := by positivity
  have hρ1 : (2 : ℝ) ^ (β - p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hmeas : ∀ m : ℕ, MeasurableSet {ω | ENNReal.ofReal (A * 2 ^ m) < T ω} :=
    fun m => measurableSet_lt measurable_const hT
  have hterm : ∀ m : ℕ, (A * 2 ^ (m + 1)) ^ β * (K * A ^ p / (A * 2 ^ m) ^ p) =
      K * 2 ^ β * A ^ β * ((2 : ℝ) ^ (β - p)) ^ m := by
    intro m
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have hAp : 0 < A ^ p := Real.rpow_pos_of_pos hA p
    have h2p : 0 < ((2 : ℝ) ^ m) ^ p := Real.rpow_pos_of_pos h2m p
    rw [pow_succ, Real.mul_rpow hA.le (by positivity), Real.mul_rpow h2m.le (by norm_num),
      Real.mul_rpow hA.le h2m.le, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_sub h2m]
    field_simp
  have h1ρ : 0 < 1 - (2 : ℝ) ^ (β - p) := by linarith
  calc
    ∫⁻ ω, T ω ^ β ∂μ ≤ ∫⁻ ω, (ENNReal.ofReal (A ^ β) +
        ∑' m : ℕ, {ω | ENNReal.ofReal (A * 2 ^ m) < T ω}.indicator
          (fun _ => ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β)) ω) ∂μ :=
      lintegral_mono fun ω => rpow_le_dyadic_tsum hA hβ ω
    _ = ENNReal.ofReal (A ^ β) + ∑' m : ℕ, ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β) *
        μ {ω | ENNReal.ofReal (A * 2 ^ m) < T ω} := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun m => (measurable_const.indicator (hmeas m)).aemeasurable]
      congr 1
      exact tsum_congr fun m => lintegral_indicator_const (hmeas m) _
    _ ≤ ENNReal.ofReal (A ^ β) +
        ∑' m : ℕ, ENNReal.ofReal (K * 2 ^ β * A ^ β * ((2 : ℝ) ^ (β - p)) ^ m) := by
      refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun m => ?_)
      calc
        ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β) * μ {ω | ENNReal.ofReal (A * 2 ^ m) < T ω} ≤
            ENNReal.ofReal ((A * 2 ^ (m + 1)) ^ β) *
              ENNReal.ofReal (K * A ^ p / (A * 2 ^ m) ^ p) :=
          mul_le_mul_right (htail _ (by positivity)) _
        _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), hterm m]
    _ = ENNReal.ofReal (A ^ β) +
        ENNReal.ofReal (K * 2 ^ β * A ^ β * (1 - (2 : ℝ) ^ (β - p))⁻¹) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _),
        tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1]
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (inv_nonneg.mpr h1ρ.le))]
      congr 1
      ring

private theorem lintegral_toENNReal_rpow_eq_zero {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ}
    {r β : ℝ} (hr : 0 < r) (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = 0) (hβ : 0 < β) :
    ∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ = 0 := by
  have h : ∀ᵐ ω ∂μ, ENat.toENNReal (τ ω) ^ β = 0 := by
    filter_upwards [hA] with ω hω
    have hτ0 : ¬((0 : ℕ) : WithTop ℕ) < τ ω := fun h => by
      have := hrX 0 ω h
      linarith
    have h0 := toENNReal_le_natCast hτ0
    rw [Nat.cast_zero, nonpos_iff_eq_zero] at h0
    rw [h0, ENNReal.zero_rpow_of_pos hβ]
  rw [lintegral_congr_ae h, lintegral_zero]

private theorem lintegral_time_rpow_le_of_lt [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {p β c r A : ℝ} (hp1 : p ≤ 1) (hβ : 0 < β)
    (hβp : β < p) (hc : 0 < c) (hr : 0 < r) (hX : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ)
    (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = A) (hA0 : 0 ≤ A)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
        (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
          ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) :
    (∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ) ≤
      ENNReal.ofReal ((1 + (1 + c⁻¹) * 2 ^ β / (1 - 2 ^ (β - p))) * A ^ β) := by
  rcases hA0.eq_or_lt with rfl | hApos
  · rw [lintegral_toENNReal_rpow_eq_zero hr hrX hA hβ]
    exact zero_le
  · exact lintegral_rpow_le_of_tail (measurable_toENNReal_of_isStoppingTime hτ) hApos hβ hβp
      (by positivity) fun t ht =>
        measure_lt_toENNReal_le (hβ.trans hβp) hp1 hc hr hX hτ hrX hA hApos.le hdrift ht

/-! ### The combined estimate -/

/-- The explicit constant of the Foster moment estimate for an admissible exponent pair. -/
private noncomputable def fosterConstant (p β c : ℝ) : ℝ :=
  if 1 ≤ p ∧ β = p then (p / c) ^ p else 1 + (1 + c⁻¹) * 2 ^ β / (1 - 2 ^ (β - p))

private theorem fosterConstant_pos {p β c : ℝ} (hpβ : IsFosterExponentPair p β) (hc : 0 < c) :
    0 < fosterConstant p β c := by
  obtain ⟨hp, hβ, h⟩ := hpβ
  unfold fosterConstant
  split_ifs with h'
  · positivity
  · have hlt : β < p := by
      rcases h with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact absurd ⟨h1, h2⟩ h'
      · exact h2
    have hρ : (2 : ℝ) ^ (β - p) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h1ρ : 0 < 1 - (2 : ℝ) ^ (β - p) := by linarith
    positivity

private theorem lintegral_time_rpow_le_fosterConstant {p β c : ℝ}
    (hpβ : IsFosterExponentPair p β) (hc : 0 < c) [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} {r A : ℝ} (hr : 0 < r)
    (hX : StronglyAdapted ℱ X) (hτ : IsStoppingTime ℱ τ) (hX0 : ∀ k ω, 0 ≤ X k ω)
    (hrX : ∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω)
    (hA : ∀ᵐ ω ∂μ, X 0 ω = A)
    (hdrift : ∀ k s, MeasurableSet[ℱ k] s →
      s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
        (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
          ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) :
    (∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ) ≤ ENNReal.ofReal (fosterConstant p β c * A ^ β) := by
  have hA0 : 0 ≤ A := by
    obtain ⟨ω, hω⟩ := hA.exists
    exact hω ▸ hX0 0 ω
  obtain ⟨hp, hβ, h⟩ := hpβ
  rcases h with ⟨hp1, rfl⟩ | ⟨hp1, hβp⟩
  · rw [fosterConstant, ite_eq_left ⟨hp1, rfl⟩]
    exact lintegral_time_rpow_le_of_one_le hp1 hc hr hX hτ hX0 hrX hA hA0 hdrift
  · have h' : ¬(1 ≤ p ∧ β = p) := fun h => (ne_of_lt hβp) h.2
    rw [fosterConstant, ite_eq_right h']
    exact lintegral_time_rpow_le_of_lt hp1 hβ hβp hc hr hX hτ hrX hA hA0 hdrift

end FosterProof

/-- Stopped-process power estimate: strict set-integral drift before an adapted entrance time
bounds the extended `β`-moment by a constant times the initial `β`-power of the scale. The
constant depends only on `p`, `β`, and `c`, hence is uniform over processes and initial values.
The strict-slack branch `β < p ≤ 1` uses the additional upper exit at scale `t`. The equality
branch permits `p = β = 1`; [BertoinKortchemski2016] needs only some positive output
exponent, so its drift power can supply a smaller moment exponent. In the drift, `s` is
`ℱ k`-measurable and contained in
`{ω | (k : WithTop ℕ) < τ ω}`. The next power plus the payment is bounded by the current
power, with no truncated subtraction. -/
theorem exists_lintegral_stoppedProcess_time_rpow_le_of_modulated_drift
    {p β c : ℝ} (hpβ : IsFosterExponentPair p β) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
      [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
      {τ : Ω → WithTop ℕ} {r A : ℝ},
      0 < r → StronglyAdapted ℱ X → IsStoppingTime ℱ τ →
      (∀ k ω, 0 ≤ X k ω) →
      (∀ (k : ℕ) (ω : Ω), (k : WithTop ℕ) < τ ω → r ≤ X k ω) →
      (∀ᵐ ω ∂μ, X 0 ω = A) →
      (∀ k, Integrable (stoppedProcess (fun k ω => X k ω ^ p) τ k) μ) →
      (∀ k s, MeasurableSet[ℱ k] s →
        s ⊆ {ω | (k : WithTop ℕ) < τ ω} →
          (∫⁻ ω in s, ENNReal.ofReal (X (k + 1) ω ^ p) ∂μ) +
              ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ (p - 1)) ∂μ ≤
            ∫⁻ ω in s, ENNReal.ofReal (X k ω ^ p) ∂μ) →
      (∫⁻ ω, ENat.toENNReal (τ ω) ^ β ∂μ) ≤ ENNReal.ofReal (C * A ^ β) := by
  exact ⟨fosterConstant p β c, fosterConstant_pos hpβ hc,
    fun hr hX hτ hX0 hrX hA _ hdrift =>
      lintegral_time_rpow_le_fosterConstant hpβ hc hr hX hτ hX0 hrX hA hdrift⟩

end BGW.Probability
