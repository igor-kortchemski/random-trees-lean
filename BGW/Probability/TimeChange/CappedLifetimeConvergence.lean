/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.JumpEnumeration

/-!
# Capped exponential paths across the clock lifetime

Constant extension turns a compact-path convergence theorem into capped-law convergence on every
nonnegative output horizon, including horizons at and beyond the exponential-clock lifetime. The
fixed-cap argument is equation `cvtronquee` in the proof of Theorem 2 of [BertoinKortchemski2016].
-/
@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod

private theorem extend_restrict_apply (x : DLoc) (T : ℝ≥0) {u : ℝ≥0} (hu : u ≤ T) :
    (extendToDLoc T (DLoc.restrict T x)).1 u = x.1 u := by
  exact DFunLike.congr_fun (restrict_extendToDLoc T (DLoc.restrict T x))
    (⟨u, u.2, hu⟩ : Set.Icc (0 : ℝ) (T : ℝ))

private theorem extend_restrict_clock (γ : ℝ) (x : DLoc) (T : ℝ≥0)
    {u : ℝ≥0} (hu : u ≤ T) :
    exponentialClock γ (extendToDLoc T (DLoc.restrict T x)).1 u =
      exponentialClock γ x.1 u := by
  unfold exponentialClock
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  have hsu : s.toNNReal ≤ u :=
    (Real.toNNReal_le_toNNReal (by exact_mod_cast hs.2)).trans_eq Real.toNNReal_coe
  change Real.exp (γ * (extendToDLoc T (DLoc.restrict T x)).1 s.toNNReal) =
    Real.exp (γ * x.1 s.toNNReal)
  rw [extend_restrict_apply x T (hsu.trans hu)]

private theorem extend_restrict_boundedInverse (γ : ℝ) (x : DLoc) (T : ℝ≥0)
    (t : ℝ) :
    boundedExponentialClockInverse γ (extendToDLoc T (DLoc.restrict T x)).1 T t =
      boundedExponentialClockInverse γ x.1 T t := by
  let a : DLoc := extendToDLoc T (DLoc.restrict T x)
  have ha : exponentialClockLocallyIntegrable γ a.1 :=
    exponentialClockLocallyIntegrable_of_isCadlag a.2
  have hx : exponentialClockLocallyIntegrable γ x.1 :=
    exponentialClockLocallyIntegrable_of_isCadlag x.2
  by_cases ht : t ≤ 0
  · calc
      boundedExponentialClockInverse γ (extendToDLoc T (DLoc.restrict T x)).1 T t = 0 := by
        unfold boundedExponentialClockInverse
        rw [exponentialClockInverse_of_nonpos
          (exponentialClockLocallyIntegrable_of_isCadlag
            (extendToDLoc T (DLoc.restrict T x)).2) ht]
        simp
      _ = boundedExponentialClockInverse γ x.1 T t := by
        unfold boundedExponentialClockInverse
        rw [exponentialClockInverse_of_nonpos hx ht]
        simp
  · have ht0 : 0 ≤ t := le_of_not_ge ht
    have heq : exponentialClock γ x.1 (boundedExponentialClockInverse γ a.1 T t) =
        exponentialClock γ x.1 (boundedExponentialClockInverse γ x.1 T t) := by
      rw [← extend_restrict_clock γ x T
        (boundedExponentialClockInverse_le γ a.1 T t),
        exponentialClock_boundedExponentialClockInverse ha T ht0,
        exponentialClock_boundedExponentialClockInverse hx T ht0,
        extend_restrict_clock γ x T le_rfl]
    exact (strictMono_exponentialClock hx).injective heq

/-- Apply the self-clock stopped-path construction to the constant extension of a compact path.
For `H < 0` this is the unique empty path. At `T = 0` it is constant on its output domain; at
`H = 0` only the initial value remains. Saturation retains the terminal value. The
local-integrability certificate is obtained from càdlàgness and is proof-only. -/
noncomputable def stoppedExpPathOn (γ : ℝ) (T : ℝ≥0) (H : ℝ)
    (f : D (T : ℝ) ℝ) : D H ℝ :=
  stoppedExpPath (extendToDLoc T f) γ (extendToDLoc T f).1
    (exponentialClockLocallyIntegrable_of_isCadlag (extendToDLoc T f).2) T H

/-- Evaluate `stoppedExpPathOn` through the constant extension and the capped clock inverse. -/
theorem stoppedExpPathOn_apply (γ : ℝ) (T : ℝ≥0) (H : ℝ)
    (f : D (T : ℝ) ℝ) (t : Set.Icc (0 : ℝ) H) :
    stoppedExpPathOn γ T H f t = Real.exp ((extendToDLoc T f).1
      (boundedExponentialClockInverse γ (extendToDLoc T f).1 T t.1)) := by
  rfl

/-- The compact stopped-path transform is Borel measurable for the J1 topologies on its source and
target. Its proof reuses the existing self-clock measurability theorem and
`measurable_extendToDLoc`. -/
theorem measurable_stoppedExpPathOn (γ : ℝ) (T : ℝ≥0) (H : ℝ) :
    Measurable (stoppedExpPathOn γ T H) := by
  exact measurable_stoppedExpPath (measurable_extendToDLoc T) γ T H

/-- Continuity of the compact stopped-path transform at `f₀` uses only the two conditional
endpoint hypotheses for its constant extension. There is no lifetime condition and no
condition above the cap. -/
theorem continuousAt_stoppedExpPathOn {γ : ℝ} (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    (f₀ : D (T : ℝ) ℝ)
    (hendpoint : 0 < H → H < exponentialClock γ (extendToDLoc T f₀).1 T →
      ContinuousAt (extendToDLoc T f₀).1
        (boundedExponentialClockInverse γ (extendToDLoc T f₀).1 T H))
    (hcap : 0 < H → H = exponentialClock γ (extendToDLoc T f₀).1 T →
      ContinuousWithinAt (extendToDLoc T f₀).1 (Iio T) T) :
    ContinuousAt (stoppedExpPathOn γ T H) f₀ := by
  change Tendsto (stoppedExpPathOn γ T H) (𝓝 f₀) (𝓝 (stoppedExpPathOn γ T H f₀))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro f hf
  apply tendsto_stoppedExponentialTimeChange_of_j1_acrossLifetime T hH ?_ hendpoint hcap
  simpa only [restrict_extendToDLoc] using hf

/-- Cap locality: restricting a local path before applying the compact stopped transform returns
exactly the original self-clock stopped path. All output horizons are allowed in this total
identity. -/
theorem stoppedExpPathOn_restrict (x : DLoc) (γ : ℝ) (T : ℝ≥0) (H : ℝ) :
    stoppedExpPathOn γ T H (DLoc.restrict T x) =
      stoppedExpPath x γ x.1 (exponentialClockLocallyIntegrable_of_isCadlag x.2) T H := by
  ext t
  change Real.exp ((extendToDLoc T (DLoc.restrict T x)).1
    (boundedExponentialClockInverse γ (extendToDLoc T (DLoc.restrict T x)).1 T t.1)) = _
  rw [extend_restrict_boundedInverse,
    extend_restrict_apply x T (boundedExponentialClockInverse_le γ x.1 T t.1)]
  rfl

/-- Extended continuous mapping for compact stopped paths. The limit law's two almost-sure endpoint
conditions are stated for each fixed raw cap `T` and require no lifetime inequality. -/
theorem tendsto_probabilityMap_stoppedExpPathOn {γ : ℝ} (T : ℝ≥0) {H : ℝ} (hH : 0 ≤ H)
    {P : ℕ → ProbabilityMeasure (D (T : ℝ) ℝ)} {Q : ProbabilityMeasure (D (T : ℝ) ℝ)}
    (hPQ : Tendsto P atTop (𝓝 Q))
    (hendpoint : ∀ᵐ f ∂(Q : Measure (D (T : ℝ) ℝ)),
      0 < H → H < exponentialClock γ (extendToDLoc T f).1 T →
        ContinuousAt (extendToDLoc T f).1
          (boundedExponentialClockInverse γ (extendToDLoc T f).1 T H))
    (hcap : ∀ᵐ f ∂(Q : Measure (D (T : ℝ) ℝ)),
      0 < H → H = exponentialClock γ (extendToDLoc T f).1 T →
        ContinuousWithinAt (extendToDLoc T f).1 (Iio T) T) :
    Tendsto (fun n => (P n).map (stoppedExpPathOn γ T H)) atTop
      (𝓝 (Q.map (stoppedExpPathOn γ T H))) := by
  apply BGW.Probability.tendsto_map_of_ae_continuousAt hPQ
  · intro n
    exact (measurable_stoppedExpPathOn γ T H).aemeasurable
  · filter_upwards [hendpoint, hcap] with f hf hc
    exact continuousAt_stoppedExpPathOn T hH f hf hc

/-- Varying-space capped convergence in law. The hypothesis `hrestricted` assumes convergence of
the restricted compact-path laws; restriction measurability only justifies their pushforwards and
composition in the proof. Cap locality makes the conclusion the syntactic `hcapped` target for
the identified approximants. -/
theorem tendsto_probabilityMap_stoppedExpPath_of_j1
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀)
    {γ H : ℝ} (T : ℝ≥0) (hH : 0 ≤ H)
    {x : (n : ℕ) → Ω n → DLoc} {x₀ : Ω₀ → DLoc}
    (hx : ∀ n, Measurable (x n)) (hx₀ : Measurable x₀)
    (hrestricted : Tendsto (fun n => (μ n).map (fun ω => DLoc.restrict T (x n ω))) atTop
      (𝓝 (ν.map (fun ω => DLoc.restrict T (x₀ ω)))))
    (hendpoint : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H < exponentialClock γ (x₀ ω).1 T →
        ContinuousAt (x₀ ω).1 (boundedExponentialClockInverse γ (x₀ ω).1 T H))
    (hcap : ∀ᵐ ω ∂(ν : Measure Ω₀),
      0 < H → H = exponentialClock γ (x₀ ω).1 T →
        ContinuousWithinAt (x₀ ω).1 (Iio T) T) :
    Tendsto (fun n => (μ n).map (fun ω => stoppedExpPath (x n ω) γ (x n ω).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x n ω).2) T H)) atTop
      (𝓝 (ν.map (fun ω => stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H))) := by
  let hrestrict₀ : Measurable (fun ω => DLoc.restrict T (x₀ ω)) :=
    (DLoc.measurable_restrict T).comp hx₀
  have hcont₀ : ∀ᵐ ω ∂(ν : Measure Ω₀),
      ContinuousAt (stoppedExpPathOn γ T H) (DLoc.restrict T (x₀ ω)) := by
    filter_upwards [hendpoint, hcap] with ω he hc
    apply continuousAt_stoppedExpPathOn T hH
    · intro hpos hlt
      rw [extend_restrict_clock γ (x₀ ω) T le_rfl] at hlt
      rw [extend_restrict_boundedInverse]
      have hBT : boundedExponentialClockInverse γ (x₀ ω).1 T H < T := by
        apply (strictMono_exponentialClock
          (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2)).lt_iff_lt.mp
        rw [exponentialClock_boundedExponentialClockInverse
          (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T hH,
          min_eq_left hlt.le]
        exact hlt
      apply (he hpos hlt).congr
      filter_upwards [eventually_lt_nhds hBT] with u hu
      exact (extend_restrict_apply (x₀ ω) T hu.le).symm
    · intro hpos heq
      rw [extend_restrict_clock γ (x₀ ω) T le_rfl] at heq
      exact (hc hpos heq).congr
        (fun u hu => extend_restrict_apply (x₀ ω) T hu.le)
        (extend_restrict_apply (x₀ ω) T le_rfl)
  have hcont : ∀ᵐ f ∂((ν.map (fun ω => DLoc.restrict T (x₀ ω))) :
      Measure (D (T : ℝ) ℝ)), ContinuousAt (stoppedExpPathOn γ T H) f := by
    change ∀ᵐ f ∂(ν : Measure Ω₀).map (fun ω => DLoc.restrict T (x₀ ω)), _
    exact (ae_map_iff hrestrict₀.aemeasurable
      (IsGδ.setOfPred_continuousAt (stoppedExpPathOn γ T H)).measurableSet).mpr hcont₀
  have hlim := BGW.Probability.tendsto_map_of_ae_continuousAt hrestricted
    (fun _ => (measurable_stoppedExpPathOn γ T H).aemeasurable) hcont
  have hcomp (n : ℕ) :
      ((μ n).map (fun ω => DLoc.restrict T (x n ω))).map (stoppedExpPathOn γ T H) =
        (μ n).map (fun ω => stoppedExpPathOn γ T H (DLoc.restrict T (x n ω))) := by
    apply Subtype.ext
    exact Measure.map_map (measurable_stoppedExpPathOn γ T H)
      ((DLoc.measurable_restrict T).comp (hx n))
  have hcomp₀ : (ν.map (fun ω => DLoc.restrict T (x₀ ω))).map
      (stoppedExpPathOn γ T H) =
        ν.map (fun ω => stoppedExpPathOn γ T H (DLoc.restrict T (x₀ ω))) := by
    apply Subtype.ext
    exact Measure.map_map (measurable_stoppedExpPathOn γ T H) hrestrict₀
  simp only [hcomp, hcomp₀, stoppedExpPathOn_restrict] at hlim
  exact hlim

end BGW.Probability.TimeChange
