/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.NNReal
import Mathlib.Data.NNRat.Encodable
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential additive clock and its inverse

For a path `ξ : ℝ≥0 → ℝ`, the exponential additive clock integrates
`s ↦ exp (γ * ξ s.toNNReal)` over `(0, u]`. Its strict right inverse is valued in `ℝ≥0∞`,
with `⊤` when there is no crossing. The bounded inverse is capped before applying `toNNReal`.
The absorbed transform uses zero as its cemetery value at and after the lifetime.

When the density is locally integrable, the clock is continuous and strictly increasing. Its
inverse recovers nonnegative levels below the lifetime, is continuous on every real level, and
is strictly increasing on nonnegative levels when the lifetime is infinite. The bounded inverse
instead remains finite at every level, which gives continuous stopped transforms for continuous
paths. Measurability of the random inverse is reduced to nonnegative rational times.
-/
@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange

/-- The standing local-integrability hypothesis that fences the clock's junk-value regime. -/
abbrev exponentialClockLocallyIntegrable (γ : ℝ) (ξ : ℝ≥0 → ℝ) : Prop :=
  LocallyIntegrable (fun s : ℝ => Real.exp (γ * ξ s.toNNReal)) volume

/-- A continuous path has a locally integrable exponential clock density. -/
theorem exponentialClockLocallyIntegrable_of_continuous {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : Continuous ξ) :
    exponentialClockLocallyIntegrable γ ξ := by
  exact (Real.continuous_exp.comp
    (continuous_const.mul (hξ.comp continuous_real_toNNReal))).locallyIntegrable

/-- The additive clock `A u = ∫ s in Ioc 0 u, exp (γ * ξ s)`. The Bochner integral is zero
on an interval where the density is not integrable. -/
noncomputable def exponentialClock (γ : ℝ) (ξ : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ :=
  ∫ s in Ioc (0 : ℝ) (u : ℝ), Real.exp (γ * ξ s.toNNReal)

/-- The strict right inverse, with `⊤` when there is no crossing. Under local integrability
it is zero for `t ≤ 0`; outside that hypothesis its values are junk. -/
noncomputable def exponentialClockInverse (γ : ℝ) (ξ : ℝ≥0 → ℝ) (t : ℝ) :
    ℝ≥0∞ :=
  sInf ((fun u : ℝ≥0 => (u : ℝ≥0∞)) '' {u : ℝ≥0 | t < exponentialClock γ ξ u})

/-- A countable rational representative used only to establish inverse measurability. -/
private noncomputable def rationalExponentialClockInverse
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ≥0,
    if t < exponentialClock γ ξ (q : ℝ≥0) then ((q : ℝ≥0) : ℝ≥0∞) else ⊤

/-- The total clock lifetime, retaining `⊤`; outside local integrability this is a junk value. -/
noncomputable def exponentialClockLifetime (γ : ℝ) (ξ : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ⨆ u : ℝ≥0, ENNReal.ofReal (exponentialClock γ ξ u)

/-- The inverse capped before the finite reading. The cap sends `⊤` to `T`, including `T = 0`;
outside local integrability it inherits the strict inverse's junk-value convention. -/
noncomputable def boundedExponentialClockInverse
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (T : ℝ≥0) (t : ℝ) : ℝ≥0 :=
  (min (exponentialClockInverse γ ξ t) (T : ℝ≥0∞)).toNNReal

/-- The time-changed path stopped at the bounded inverse and evaluated by `exp ∘ ξ`; it
inherits the bounded inverse's junk-value convention outside local integrability. -/
noncomputable def stoppedExponentialTimeChange
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (T : ℝ≥0) (t : ℝ) : ℝ :=
  Real.exp (ξ (boundedExponentialClockInverse γ ξ T t))

/-- The live exponential time change, with cemetery value zero from the lifetime on. Under
local integrability, a negative level is live with value `exp (ξ 0)`; outside that hypothesis the
transform has junk values. -/
noncomputable def absorbedExponentialTimeChange
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  if ENNReal.ofReal t < exponentialClockLifetime γ ξ then
    Real.exp (ξ (exponentialClockInverse γ ξ t).toNNReal)
  else 0

private lemma exponentialClock_zero_aux (γ : ℝ) (ξ : ℝ≥0 → ℝ) :
    exponentialClock γ ξ 0 = 0 := by
  simp [exponentialClock]

private lemma exponentialClock_intervalIntegrable {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => Real.exp (γ * ξ s.toNNReal)) volume a b := by
  exact (hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma exponentialClock_strictMono_aux {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    StrictMono (exponentialClock γ ξ) := by
  intro u v huv
  have huv' : (u : ℝ) < v := by exact_mod_cast huv
  have hpos : 0 < ∫ s in (u : ℝ)..v, Real.exp (γ * ξ s.toNNReal) :=
    intervalIntegral.intervalIntegral_pos_of_pos
      (exponentialClock_intervalIntegrable hloc _ _) (fun s => Real.exp_pos _) huv'
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (exponentialClock_intervalIntegrable hloc 0 (u : ℝ))
    (exponentialClock_intervalIntegrable hloc (u : ℝ) (v : ℝ))
  rw [intervalIntegral.integral_of_le huv'.le] at hpos
  simp only [exponentialClock]
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (u : ℝ) by positivity),
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (v : ℝ) by positivity),
    intervalIntegral.integral_of_le huv'.le] at hadd
  linarith

private lemma exponentialClock_continuous_aux {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    Continuous (exponentialClock γ ξ) := by
  have hcont := intervalIntegral.continuous_primitive
    (exponentialClock_intervalIntegrable hloc) 0
  apply (hcont.comp continuous_subtype_val).congr
  intro u
  change (∫ x in 0..(u : ℝ), Real.exp (γ * ξ x.toNNReal)) = exponentialClock γ ξ u
  rw [intervalIntegral.integral_of_le u.2]
  rfl

/-- Under local integrability, the infimum over nonnegative rationals `q : ℚ≥0` of `q`
(if `t < A q`, else `⊤`) equals the `sInf` inverse. -/
private theorem exponentialClockInverse_eq_rational
    {γ : ℝ} {ξ : ℝ≥0 → ℝ} (hloc : exponentialClockLocallyIntegrable γ ξ) (t : ℝ) :
    exponentialClockInverse γ ξ t = rationalExponentialClockInverse γ ξ t := by
  apply le_antisymm
  · rw [exponentialClockInverse, rationalExponentialClockInverse]
    refine le_iInf fun q => ?_
    by_cases hq : t < exponentialClock γ ξ (q : ℝ≥0)
    · simp only [hq, ite_true]
      exact sInf_le ⟨(q : ℝ≥0), hq, rfl⟩
    · simp [hq]
  · rw [rationalExponentialClockInverse, exponentialClockInverse]
    refine le_sInf ?_
    rintro _ ⟨u, hu, rfl⟩
    refine le_of_forall_gt_imp_ge_of_dense fun a hua => ?_
    obtain ⟨v, huv, hva⟩ := WithTop.lt_iff_exists_coe_btwn.mp hua
    obtain ⟨q, huq, hqv⟩ := BGW.Probability.exists_nnrat_btwn
      (ENNReal.coe_lt_coe.mp huv)
    have hq : t < exponentialClock γ ξ (q : ℝ≥0) :=
      hu.trans_le ((exponentialClock_strictMono_aux hloc).monotone huq.le)
    have hqa : (((q : ℝ≥0) : ℝ≥0∞)) < a :=
      (ENNReal.coe_lt_coe.mpr hqv).trans hva
    have hqle : (⨅ r : ℚ≥0, if t < exponentialClock γ ξ (r : ℝ≥0) then
        (((r : ℝ≥0) : ℝ≥0∞)) else ⊤) ≤ (((q : ℝ≥0) : ℝ≥0∞)) :=
      iInf_le_of_le q (by simp only [hq, ite_true]; exact le_rfl)
    exact (hqle.trans_lt hqa).le

/-! ## Deterministic clock -/

/-- The clock starts at zero, including outside the local-integrability domain. -/
theorem exponentialClock_zero (γ : ℝ) (ξ : ℝ≥0 → ℝ) :
    exponentialClock γ ξ 0 = 0 := by
  exact exponentialClock_zero_aux γ ξ

/-- The clock is nonnegative, including outside the local-integrability domain. -/
theorem exponentialClock_nonneg (γ : ℝ) (ξ : ℝ≥0 → ℝ) (u : ℝ≥0) :
    0 ≤ exponentialClock γ ξ u := by
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le

/-- Local integrability makes the additive clock monotone. -/
theorem monotone_exponentialClock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    Monotone (exponentialClock γ ξ) := by
  exact (exponentialClock_strictMono_aux hloc).monotone

/-- Local integrability makes the additive clock strictly increasing. -/
theorem strictMono_exponentialClock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    StrictMono (exponentialClock γ ξ) := by
  exact exponentialClock_strictMono_aux hloc

/-- Local integrability makes the additive clock continuous. -/
theorem continuous_exponentialClock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    Continuous (exponentialClock γ ξ) := by
  exact exponentialClock_continuous_aux hloc

/-- The strict inverse is monotone, with no regularity hypothesis. -/
theorem monotone_exponentialClockInverse (γ : ℝ) (ξ : ℝ≥0 → ℝ) :
    Monotone (exponentialClockInverse γ ξ) := by
  intro a b hab
  apply sInf_le_sInf
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hab.trans_lt hu, rfl⟩

/-- The totalized strict inverse is zero at every nonpositive level. -/
theorem exponentialClockInverse_of_nonpos {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) {t : ℝ} (ht : t ≤ 0) :
    exponentialClockInverse γ ξ t = 0 := by
  apply le_antisymm _ bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨u, hu, hua⟩ := WithTop.lt_iff_exists_coe_btwn.mp ha
  have hu0 : 0 < u := ENNReal.coe_pos.mp hu
  have hAu : 0 < exponentialClock γ ξ u := by
    rw [← exponentialClock_zero_aux γ ξ]
    exact exponentialClock_strictMono_aux hloc hu0
  have hle : exponentialClockInverse γ ξ t ≤ (u : ℝ≥0∞) :=
    sInf_le ⟨u, ht.trans_lt hAu, rfl⟩
  exact (hle.trans_lt hua).le

/-- Lifetime is the lower Lebesgue integral of the positive clock density on `(0, ∞)`. -/
theorem exponentialClockLifetime_eq_lintegral {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    exponentialClockLifetime γ ξ =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal)) := by
  let f : ℝ → ℝ := fun s => Real.exp (γ * ξ s.toNNReal)
  let G : ℝ≥0 → ℝ≥0∞ := fun u =>
    ∫⁻ s in Ioc (0 : ℝ) (u : ℝ), ENNReal.ofReal (f s)
  have hof (u : ℝ≥0) : ENNReal.ofReal (exponentialClock γ ξ u) = G u := by
    apply ofReal_integral_eq_lintegral_ofReal
    · exact (hloc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall fun s => (Real.exp_pos _).le
  have hf : AEMeasurable (fun s => ENNReal.ofReal (f s)) volume :=
    hloc.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc
    exponentialClockLifetime γ ξ = ⨆ u, G u := iSup_congr hof
    _ = ⨆ n : ℕ, G n := by
      apply le_antisymm
      · refine iSup_le fun u => ?_
        obtain ⟨n, hn⟩ := exists_nat_ge (u : ℝ)
        refine (lintegral_mono_set (f := fun s => ENNReal.ofReal (f s)) ?_).trans
          (le_iSup (fun n : ℕ => G n) n)
        intro s hs
        exact ⟨hs.1, hs.2.trans (by exact_mod_cast hn)⟩
      · exact iSup_le fun n => le_iSup_of_le (n : ℝ≥0) le_rfl
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (γ * ξ s.toNNReal)) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      have hfun : (Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (f s)) =
          fun s => ⨆ n : ℕ, (Ioc (0 : ℝ) (n : ℝ)).indicator
            (fun s => ENNReal.ofReal (f s)) s := by
        funext s
        by_cases hs : 0 < s
        · obtain ⟨n, hn⟩ := exists_nat_ge s
          apply le_antisymm
          · rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
            rw [← show (Ioc (0 : ℝ) (n : ℝ)).indicator
              (fun s => ENNReal.ofReal (f s)) s = ENNReal.ofReal (f s) by
                simp [Set.indicator_of_mem, hs, hn]]
            exact le_iSup (fun n : ℕ => (Ioc (0 : ℝ) (n : ℝ)).indicator
              (fun s => ENNReal.ofReal (f s)) s) n
          · rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs)]
            refine iSup_le fun n => ?_
            by_cases hsn : s ∈ Ioc (0 : ℝ) (n : ℝ)
            · simp [Set.indicator_of_mem, hsn]
            · simp [Set.indicator_of_notMem, hsn]
        · simp [Set.indicator, hs]
      rw [hfun, lintegral_iSup']
      · simp_rw [lintegral_indicator measurableSet_Ioc]
        rfl
      · exact fun n => hf.indicator measurableSet_Ioc
      · filter_upwards with s
        intro n m hnm
        apply Set.indicator_le_indicator_of_subset
        · intro x hx
          exact ⟨hx.1, hx.2.trans (by exact_mod_cast hnm)⟩
        · exact zero_le

/-- A locally integrable exponential clock has positive lifetime. -/
theorem exponentialClockLifetime_pos {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    0 < exponentialClockLifetime γ ξ := by
  have hpos : 0 < exponentialClock γ ξ 1 := by
    rw [← exponentialClock_zero_aux γ ξ]
    exact exponentialClock_strictMono_aux hloc zero_lt_one
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le
    (le_iSup (fun u => ENNReal.ofReal (exponentialClock γ ξ u)) 1)

/-! ## Inverse and bounded-horizon identities -/

/-- Inverting the continuous strictly increasing clock at its own value returns the time. -/
theorem exponentialClockInverse_clock {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (u : ℝ≥0) :
    exponentialClockInverse γ ξ (exponentialClock γ ξ u) = (u : ℝ≥0∞) := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun a hua => ?_
    obtain ⟨v, huv, hva⟩ := WithTop.lt_iff_exists_coe_btwn.mp hua
    have hcross := exponentialClock_strictMono_aux hloc (ENNReal.coe_lt_coe.mp huv)
    have hle : exponentialClockInverse γ ξ (exponentialClock γ ξ u) ≤ (v : ℝ≥0∞) :=
      sInf_le ⟨v, hcross, rfl⟩
    exact (hle.trans_lt hva).le
  · refine le_sInf ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ENNReal.coe_le_coe.mpr
      ((exponentialClock_strictMono_aux hloc).lt_iff_lt.mp hv).le

/-- A finite time lies strictly below the inverse exactly when its clock value lies strictly
below the level. -/
theorem coe_lt_exponentialClockInverse_iff {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (u : ℝ≥0) (t : ℝ) :
    (u : ℝ≥0∞) < exponentialClockInverse γ ξ t ↔ exponentialClock γ ξ u < t := by
  constructor
  · intro hut
    have hle : exponentialClock γ ξ u ≤ t := by
      apply le_of_not_gt
      intro ht
      exact (not_le_of_gt hut) (sInf_le ⟨u, ht, rfl⟩)
    apply lt_of_le_of_ne hle
    intro heq
    rw [← heq, exponentialClockInverse_clock hloc] at hut
    exact (lt_irrefl _ hut)
  · intro hut
    have hcont := (exponentialClock_continuous_aux hloc).continuousAt (x := u).tendsto
    have hev : ∀ᶠ v in 𝓝[Ioi u] u,
        exponentialClock γ ξ v < t :=
      (hcont.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds hut)
    obtain ⟨v, hv, huv⟩ := (hev.and self_mem_nhdsWithin).exists
    have hvle : (v : ℝ≥0∞) ≤ exponentialClockInverse γ ξ t := by
      rw [exponentialClockInverse]
      refine le_sInf ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ENNReal.coe_le_coe.mpr
        ((exponentialClock_strictMono_aux hloc).lt_iff_lt.mp (hv.trans hw)).le
    exact (ENNReal.coe_lt_coe.mpr huv).trans_le hvle

/-- The inverse lies below a finite time exactly when the level lies below its clock value. -/
theorem exponentialClockInverse_le_coe_iff {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (u : ℝ≥0) (t : ℝ) :
    exponentialClockInverse γ ξ t ≤ (u : ℝ≥0∞) ↔ t ≤ exponentialClock γ ξ u := by
  constructor
  · intro h
    apply le_of_not_gt
    intro ht
    exact (not_le_of_gt ((coe_lt_exponentialClockInverse_iff hloc u t).mpr ht)) h
  · intro ht
    rcases eq_or_lt_of_le ht with heq | ht
    · rw [heq, exponentialClockInverse_clock hloc]
    · exact sInf_le ⟨u, ht, rfl⟩

/-- Local integrability makes the strict inverse continuous at every real level. -/
theorem continuous_exponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    Continuous (exponentialClockInverse γ ξ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨u, hau, hut⟩ := WithTop.lt_iff_exists_coe_btwn.mp ha
    have hut' := (coe_lt_exponentialClockInverse_iff hloc u t).mp hut
    filter_upwards [Ioi_mem_nhds hut'] with x hx
    exact hau.trans ((coe_lt_exponentialClockInverse_iff hloc u x).mpr hx)
  · intro a ha
    obtain ⟨_, ⟨u, hu, rfl⟩, hua⟩ := sInf_lt_iff.mp ha
    filter_upwards [Iio_mem_nhds hu] with x hx
    have hle : exponentialClockInverse γ ξ x ≤ (u : ℝ≥0∞) := sInf_le ⟨u, hx, rfl⟩
    exact hle.trans_lt hua

/-- At a level `t ≥ 0` where the strict inverse is finite, the clock at its finite reading
equals `t`: `A (τ t).toNNReal = t`. -/
theorem exponentialClock_exponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) {t : ℝ} (ht : 0 ≤ t)
    (hfin : exponentialClockInverse γ ξ t ≠ ⊤) :
    exponentialClock γ ξ (exponentialClockInverse γ ξ t).toNNReal = t := by
  let u := (exponentialClockInverse γ ξ t).toNNReal
  have hu : (u : ℝ≥0∞) = exponentialClockInverse γ ξ t := ENNReal.coe_toNNReal hfin
  have ht_le : t ≤ exponentialClock γ ξ u :=
    (exponentialClockInverse_le_coe_iff hloc u t).mp hu.ge
  apply le_antisymm _ ht_le
  by_contra! h
  have hu0 : 0 < u := by
    apply pos_of_ne_zero
    intro hu0
    rw [hu0, exponentialClock_zero_aux] at h
    exact (not_lt_of_ge ht) h
  let _ : (𝓝[Iio u] u).NeBot :=
    nhdsWithin_Iio_neBot' ⟨0, hu0⟩ le_rfl
  have hcont := (exponentialClock_continuous_aux hloc).continuousAt (x := u).tendsto
  have hev : ∀ᶠ v in 𝓝[Iio u] u, t < exponentialClock γ ξ v :=
    (hcont.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds h)
  obtain ⟨v, hv, hvu⟩ := (hev.and self_mem_nhdsWithin).exists
  have hle : exponentialClockInverse γ ξ t ≤ (v : ℝ≥0∞) := sInf_le ⟨v, hv, rfl⟩
  exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr hvu)) (hu.trans_le hle)

/-- For every real `t` (including `t ≤ 0`), `ofReal t < lifetime` implies `τ t ≠ ⊤`, so
`toNNReal` of it is not a junk reading. -/
theorem exponentialClockInverse_ne_top {γ : ℝ} {ξ : ℝ≥0 → ℝ} {t : ℝ}
    (ht : ENNReal.ofReal t < exponentialClockLifetime γ ξ) :
    exponentialClockInverse γ ξ t ≠ ⊤ := by
  by_cases ht0 : 0 ≤ t
  · rw [exponentialClockLifetime, lt_iSup_iff] at ht
    obtain ⟨u, hu⟩ := ht
    have hcross : t < exponentialClock γ ξ u :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).mp hu
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (sInf_le ⟨u, hcross, rfl⟩)
  · have htneg : t < 0 := lt_of_not_ge ht0
    have hcross : t < exponentialClock γ ξ 0 := by
      rw [exponentialClock_zero_aux]
      exact htneg
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (sInf_le ⟨0, hcross, rfl⟩)

/-- With infinite lifetime, the strict inverse is strictly increasing on nonnegative levels. -/
theorem strictMonoOn_exponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ)
    (hlife : exponentialClockLifetime γ ξ = ⊤) :
    StrictMonoOn (exponentialClockInverse γ ξ) (Ici 0) := by
  intro a ha b _ hab
  have hfa : exponentialClockInverse γ ξ a ≠ ⊤ :=
    exponentialClockInverse_ne_top (by simp [hlife])
  have hfb : exponentialClockInverse γ ξ b ≠ ⊤ :=
    exponentialClockInverse_ne_top (by simp [hlife])
  have hca := exponentialClock_exponentialClockInverse hloc ha hfa
  have hcb := exponentialClock_exponentialClockInverse hloc (ha.trans hab.le) hfb
  rw [← ENNReal.coe_toNNReal hfa, ← ENNReal.coe_toNNReal hfb]
  exact_mod_cast (exponentialClock_strictMono_aux hloc).lt_iff_lt.mp (hca ▸ hcb ▸ hab)

/-- The strict inverse is continuous on nonnegative levels, including at finite lifetime. -/
theorem continuousOn_exponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) :
    ContinuousOn (exponentialClockInverse γ ξ) (Ici 0) := by
  exact (continuous_exponentialClockInverse hloc).continuousOn

/-- The bounded inverse never exceeds its horizon, with no regularity hypothesis. -/
theorem boundedExponentialClockInverse_le (γ : ℝ) (ξ : ℝ≥0 → ℝ) (T : ℝ≥0)
    (t : ℝ) :
    boundedExponentialClockInverse γ ξ T t ≤ T := by
  rw [boundedExponentialClockInverse]
  exact ENNReal.toNNReal_mono ENNReal.coe_ne_top (min_le_right _ _)

/-- At zero horizon the bounded inverse is zero, with no regularity hypothesis. -/
theorem boundedExponentialClockInverse_zero_horizon
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (t : ℝ) :
    boundedExponentialClockInverse γ ξ 0 t = 0 := by
  exact bot_unique (boundedExponentialClockInverse_le γ ξ 0 t)

/-- For `t ≥ 0`, the clock at the bounded inverse is capped by the clock at the horizon:
`A (B_T t) = min t (A T)`. -/
theorem exponentialClock_boundedExponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    exponentialClock γ ξ (boundedExponentialClockInverse γ ξ T t) =
      min t (exponentialClock γ ξ T) := by
  by_cases hτ : exponentialClockInverse γ ξ t ≤ (T : ℝ≥0∞)
  · have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hτ
    rw [boundedExponentialClockInverse, min_eq_left hτ,
      exponentialClock_exponentialClockInverse hloc ht hfin]
    exact (min_eq_left ((exponentialClockInverse_le_coe_iff hloc T t).mp hτ)).symm
  · have hT : (T : ℝ≥0∞) ≤ exponentialClockInverse γ ξ t := le_of_not_ge hτ
    have htT : exponentialClock γ ξ T ≤ t := by
      by_contra! h
      have hle := (exponentialClockInverse_le_coe_iff hloc T t).mpr h.le
      have heq : exponentialClockInverse γ ξ t = (T : ℝ≥0∞) := le_antisymm hle hT
      have hclock := exponentialClock_exponentialClockInverse hloc ht
        (heq.trans_ne ENNReal.coe_ne_top)
      rw [heq, ENNReal.toNNReal_coe] at hclock
      exact (ne_of_lt h) hclock.symm
    rw [boundedExponentialClockInverse, min_eq_right hT, ENNReal.toNNReal_coe,
      min_eq_right htT]

/-- The bounded inverse is monotone in its level, with no regularity hypothesis. -/
theorem monotone_boundedExponentialClockInverse (γ : ℝ) (ξ : ℝ≥0 → ℝ) (T : ℝ≥0) :
    Monotone (boundedExponentialClockInverse γ ξ T) := by
  intro a b hab
  apply ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  exact min_le_min_right _ (monotone_exponentialClockInverse γ ξ hab)

/-- The bounded inverse is continuous through finite lifetime and at its saturation level. -/
theorem continuous_boundedExponentialClockInverse {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) (T : ℝ≥0) :
    Continuous (boundedExponentialClockInverse γ ξ T) := by
  rw [continuous_iff_continuousAt]
  intro t
  let f : ℝ → ℝ≥0∞ := fun t => min (exponentialClockInverse γ ξ t) (T : ℝ≥0∞)
  have hf : Continuous f := (continuous_exponentialClockInverse hloc).min continuous_const
  have hfin : f t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have hto : ContinuousAt ENNReal.toNNReal (f t) :=
    ENNReal.continuousOn_toNNReal.continuousAt (ENNReal.isOpen_ne_top.mem_nhds hfin)
  exact hto.comp hf.continuousAt

/-- At zero horizon the stopped transform evaluates the path at time zero, with no regularity
hypothesis. -/
theorem stoppedExponentialTimeChange_zero_horizon
    (γ : ℝ) (ξ : ℝ≥0 → ℝ) (t : ℝ) :
    stoppedExponentialTimeChange γ ξ 0 t = Real.exp (ξ 0) := by
  rw [stoppedExponentialTimeChange, boundedExponentialClockInverse_zero_horizon]

/-- The stopped time change is continuous when the original path is continuous. -/
theorem continuous_stoppedExponentialTimeChange {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hξ : Continuous ξ) (T : ℝ≥0) :
    Continuous (stoppedExponentialTimeChange γ ξ T) := by
  exact Real.continuous_exp.comp (hξ.comp
    (continuous_boundedExponentialClockInverse
      (exponentialClockLocallyIntegrable_of_continuous hξ) T))

/-- Live specification: below lifetime the inverse is finite, so `toNNReal` never converts `⊤`.
No regularity hypothesis is needed; outside local integrability this concerns junk values. -/
theorem absorbedExponentialTimeChange_eq_exp {γ : ℝ} {ξ : ℝ≥0 → ℝ} {t : ℝ}
    (ht : ENNReal.ofReal t < exponentialClockLifetime γ ξ) :
    absorbedExponentialTimeChange γ ξ t =
      Real.exp (ξ (exponentialClockInverse γ ξ t).toNNReal) := by
  simp [absorbedExponentialTimeChange, ht]

/-- Under local integrability, every nonpositive level has absorbed value `exp (ξ 0)`. -/
theorem absorbedExponentialTimeChange_of_nonpos {γ : ℝ} {ξ : ℝ≥0 → ℝ}
    (hloc : exponentialClockLocallyIntegrable γ ξ) {t : ℝ} (ht : t ≤ 0) :
    absorbedExponentialTimeChange γ ξ t = Real.exp (ξ 0) := by
  have h : ENNReal.ofReal t < exponentialClockLifetime γ ξ := by
    rw [ENNReal.ofReal_of_nonpos ht]
    exact exponentialClockLifetime_pos hloc
  rw [absorbedExponentialTimeChange_eq_exp h, exponentialClockInverse_of_nonpos hloc ht]
  simp

/-- Cemetery specification at and after absorption, with no regularity hypothesis. Outside local
integrability this is a statement about junk values. -/
theorem absorbedExponentialTimeChange_eq_zero {γ : ℝ} {ξ : ℝ≥0 → ℝ} {t : ℝ}
    (ht : exponentialClockLifetime γ ξ ≤ ENNReal.ofReal t) :
    absorbedExponentialTimeChange γ ξ t = 0 := by
  simp [absorbedExponentialTimeChange, not_lt_of_ge ht]

/-! ## Joint and fixed-time measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]
variable {γ : ℝ} {ξ : Ω → ℝ≥0 → ℝ}

/-- Joint measurability of the clock under joint path measurability. -/
theorem measurable_exponentialClock
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2)) :
    Measurable (fun p : Ω × ℝ≥0 => exponentialClock γ (ξ p.1) p.2) := by
  let F : (Ω × ℝ≥0) × ℝ → ℝ := fun p =>
    (Ioc (0 : ℝ) (p.1.2 : ℝ)).indicator
      (fun s => Real.exp (γ * ξ p.1.1 s.toNNReal)) p.2
  have hmem : MeasurableSet {p : (Ω × ℝ≥0) × ℝ |
      p.2 ∈ Ioc (0 : ℝ) (p.1.2 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_coe_nnreal_real.comp
        (measurable_snd.comp measurable_fst)))
  have hd : Measurable (fun p : (Ω × ℝ≥0) × ℝ =>
      Real.exp (γ * ξ p.1.1 p.2.toNNReal)) := by
    apply Real.measurable_exp.comp
    exact measurable_const.mul (hξ.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd.real_toNNReal))
  have hF : Measurable F := hd.indicator hmem
  have heq : (fun p : Ω × ℝ≥0 => exponentialClock γ (ξ p.1) p.2) =
      fun p => ∫ s, F (p, s) := by
    funext p
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioc]
    rfl
  rw [heq]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

/-- Joint measurability of the extended strict inverse under joint path measurability and pathwise
local integrability on all of `ℝ`. -/
theorem measurable_exponentialClockInverse
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) :
    Measurable (fun p : Ω × ℝ => exponentialClockInverse γ (ξ p.1) p.2) := by
  have htarget : (fun p : Ω × ℝ => exponentialClockInverse γ (ξ p.1) p.2) =
      fun p => ⨅ q : ℚ≥0, if p.2 < exponentialClock γ (ξ p.1) (q : ℝ≥0) then
        (((q : ℝ≥0) : ℝ≥0∞)) else ⊤ := by
    funext p
    exact exponentialClockInverse_eq_rational (hloc p.1) p.2
  rw [htarget]
  refine Measurable.iInf fun q => ?_
  have hc : Measurable (fun p : Ω × ℝ => exponentialClock γ (ξ p.1) (q : ℝ≥0)) :=
    (measurable_exponentialClock hξ).comp (measurable_fst.prodMk measurable_const)
  exact Measurable.ite (measurableSet_lt measurable_snd hc) measurable_const measurable_const

/-- Lifetime measurability under joint path measurability and pathwise local integrability on all
of `ℝ`. -/
theorem measurable_exponentialClockLifetime
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) :
    Measurable (fun ω => exponentialClockLifetime γ (ξ ω)) := by
  have hd : Measurable (fun p : Ω × ℝ => Real.exp (γ * ξ p.1 p.2.toNNReal)) := by
    apply Real.measurable_exp.comp
    exact measurable_const.mul (hξ.comp (measurable_fst.prodMk measurable_snd.real_toNNReal))
  have hi : Measurable (fun p : Ω × ℝ => (Ioi (0 : ℝ)).indicator
      (fun s => ENNReal.ofReal (Real.exp (γ * ξ p.1 s.toNNReal))) p.2) :=
    (hd.ennreal_ofReal.indicator (measurableSet_Ioi.preimage measurable_snd))
  have hm : Measurable (fun ω => ∫⁻ s, (Ioi (0 : ℝ)).indicator
      (fun s => ENNReal.ofReal (Real.exp (γ * ξ ω s.toNNReal))) s ∂volume) :=
    hi.lintegral_prod_right'
  have heq : (fun ω => exponentialClockLifetime γ (ξ ω)) = fun ω =>
      ∫⁻ s, (Ioi (0 : ℝ)).indicator
        (fun s => ENNReal.ofReal (Real.exp (γ * ξ ω s.toNNReal))) s ∂volume := by
    funext ω
    rw [lintegral_indicator measurableSet_Ioi]
    exact exponentialClockLifetime_eq_lintegral (hloc ω)
  rw [heq]
  exact hm

/-- Joint bounded-inverse measurability under pathwise local integrability on all of `ℝ`. -/
theorem measurable_boundedExponentialClockInverse
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (T : ℝ≥0) :
    Measurable (fun p : Ω × ℝ => boundedExponentialClockInverse γ (ξ p.1) T p.2) := by
  exact ENNReal.measurable_toNNReal.comp
    ((measurable_exponentialClockInverse hξ hloc).min measurable_const)

/-- Joint stopped-transform measurability under pathwise local integrability on all of `ℝ`. -/
theorem measurable_stoppedExponentialTimeChange
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (T : ℝ≥0) :
    Measurable (fun p : Ω × ℝ => stoppedExponentialTimeChange γ (ξ p.1) T p.2) := by
  apply Real.measurable_exp.comp
  exact hξ.comp (measurable_fst.prodMk (measurable_boundedExponentialClockInverse hξ hloc T))

/-- Joint absorbed-transform measurability under pathwise local integrability on all of `ℝ`. -/
theorem measurable_absorbedExponentialTimeChange
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) :
    Measurable (fun p : Ω × ℝ => absorbedExponentialTimeChange γ (ξ p.1) p.2) := by
  have hl : Measurable (fun p : Ω × ℝ => exponentialClockLifetime γ (ξ p.1)) :=
    (measurable_exponentialClockLifetime hξ hloc).comp measurable_fst
  have ht : Measurable (fun p : Ω × ℝ => ENNReal.ofReal p.2) :=
    ENNReal.continuous_ofReal.measurable.comp measurable_snd
  have hi : Measurable (fun p : Ω × ℝ =>
      exponentialClockInverse γ (ξ p.1) p.2) := measurable_exponentialClockInverse hξ hloc
  have he : Measurable (fun p : Ω × ℝ =>
      Real.exp (ξ p.1 (exponentialClockInverse γ (ξ p.1) p.2).toNNReal)) :=
    Real.measurable_exp.comp
      (hξ.comp (measurable_fst.prodMk (ENNReal.measurable_toNNReal.comp hi)))
  exact Measurable.ite (measurableSet_lt ht hl) he measurable_const

/-- Fixed-time clock measurability by composition with the joint interface. -/
theorem measurable_exponentialClock_apply
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2)) (u : ℝ≥0) :
    Measurable (fun ω => exponentialClock γ (ξ ω) u) := by
  exact (measurable_exponentialClock hξ).comp (measurable_id.prodMk measurable_const)

/-- Fixed-level inverse measurability, using pathwise local integrability on all of `ℝ`. -/
theorem measurable_exponentialClockInverse_apply
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (t : ℝ) :
    Measurable (fun ω => exponentialClockInverse γ (ξ ω) t) := by
  exact (measurable_exponentialClockInverse hξ hloc).comp
    (measurable_id.prodMk measurable_const)

/-- Fixed-level bounded-inverse measurability, using local integrability on all of `ℝ`. -/
theorem measurable_boundedExponentialClockInverse_apply
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (T : ℝ≥0) (t : ℝ) :
    Measurable (fun ω => boundedExponentialClockInverse γ (ξ ω) T t) := by
  have hp : Measurable (fun ω : Ω => (ω, t)) := measurable_id.prodMk measurable_const
  simpa only [Function.comp_def] using
    (measurable_boundedExponentialClockInverse hξ hloc T).comp hp

/-- Fixed-level stopped-transform measurability, using local integrability on all of `ℝ`. -/
theorem measurable_stoppedExponentialTimeChange_apply
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (T : ℝ≥0) (t : ℝ) :
    Measurable (fun ω => stoppedExponentialTimeChange γ (ξ ω) T t) := by
  have hp : Measurable (fun ω : Ω => (ω, t)) := measurable_id.prodMk measurable_const
  simpa only [Function.comp_def] using
    (measurable_stoppedExponentialTimeChange hξ hloc T).comp hp

/-- Fixed-level absorbed-transform measurability, using local integrability on all of `ℝ`. -/
theorem measurable_absorbedExponentialTimeChange_apply
    (hξ : Measurable (fun p : Ω × ℝ≥0 => ξ p.1 p.2))
    (hloc : ∀ ω, exponentialClockLocallyIntegrable γ (ξ ω)) (t : ℝ) :
    Measurable (fun ω => absorbedExponentialTimeChange γ (ξ ω) t) := by
  exact (measurable_absorbedExponentialTimeChange hξ hloc).comp
    (measurable_id.prodMk measurable_const)

end Measurability

/-! ## Concrete path cases -/

/-- The zero path satisfies the standing local-integrability hypothesis for every `γ`. -/
theorem exponentialClockLocallyIntegrable_zero_path (γ : ℝ) :
    exponentialClockLocallyIntegrable γ (fun _ => 0) := by
  exact exponentialClockLocallyIntegrable_of_continuous continuous_const

/-- Zero-path evaluation: the clock is elapsed time for every exponential parameter. -/
theorem exponentialClock_zero_path (γ : ℝ) (u : ℝ≥0) :
    exponentialClock γ (fun _ => 0) u = (u : ℝ) := by
  simp [exponentialClock]

/-- Zero-path evaluation: the lifetime is infinite. -/
theorem exponentialClockLifetime_zero_path (γ : ℝ) :
    exponentialClockLifetime γ (fun _ => 0) = ⊤ := by
  rw [exponentialClockLifetime]
  simp_rw [exponentialClock_zero_path]
  simp only [ENNReal.ofReal, Real.toNNReal_coe]
  rw [ENNReal.iSup_coe_eq_top]
  rintro ⟨b, hb⟩
  have h : b + 1 ≤ b := hb ⟨b + 1, rfl⟩
  exact (not_le_of_gt (lt_add_one b)) h

/-- Zero-path evaluation: the strict inverse agrees with `ofReal` at every real level. -/
theorem exponentialClockInverse_zero_path (γ : ℝ) (t : ℝ) :
    exponentialClockInverse γ (fun _ => 0) t = ENNReal.ofReal t := by
  have hloc := exponentialClockLocallyIntegrable_zero_path γ
  by_cases ht : 0 ≤ t
  · apply le_antisymm
    · apply (exponentialClockInverse_le_coe_iff hloc t.toNNReal t).mpr
      simp [exponentialClock_zero_path, Real.coe_toNNReal t ht]
    · refine le_of_forall_lt fun a ha => ?_
      obtain ⟨u, hau, hut⟩ := WithTop.lt_iff_exists_coe_btwn.mp ha
      have hut' : exponentialClock γ (fun _ => 0) u < t := by
        rw [exponentialClock_zero_path]
        exact ENNReal.coe_lt_ofReal.mp hut
      exact hau.trans ((coe_lt_exponentialClockInverse_iff hloc u t).mpr hut')
  · rw [exponentialClockInverse_of_nonpos hloc (le_of_not_ge ht),
      ENNReal.ofReal_of_nonpos (le_of_not_ge ht)]

end BGW.Probability.TimeChange
