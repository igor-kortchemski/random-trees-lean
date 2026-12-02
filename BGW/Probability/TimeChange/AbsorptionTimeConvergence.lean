/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.CappedLifetimeConvergence
public import BGW.Probability.TimeChange.FosterLifetime
import all BGW.Probability.TimeChange.CappedLifetimeConvergence
import all BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import BGW.Probability.WeakConvergence
import BGW.MetricMeasure.WeakPerturbation

/-!
# Joint convergence of absorbed paths and absorption times

The raw capped exponential clock of a compact path is continuous for the `J₁` topology, so the
stopped exponential path and its capped clock converge jointly in law on `D H ℝ × ℝ` under the
endpoint conditions of the capped path alone. Removing the cap on the product gives joint
convergence of an absorbed path and its real lifetime once the limiting lifetime is finite almost
surely: the limit-side path and clock remainders vanish in probability automatically, and only
the pre-limit remainders are premises. For canonical chains, a strong-Markov restart at a
stopping-time cap bounds the post-cap absorption remainder by a uniform small-start tail. On a
product coupling of the chain with an independent counting clock, this yields the continuous
post-cap remainder consumed by the joint theorem. A counting clock close to the identity replaces
a continuous absorption time by a normalized count on the pair, and a change of absorption level
is invisible on the pair after normalization. These are the steps of Theorem 2.5(i) of
[BertoinKortchemski2016].
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Analysis.RegularVariation AbsorbedConvergenceAux

/-! ## The raw capped clock of a compact path -/

/-- The raw capped exponential clock of a compact path: the exponential clock of its constant
extension, read at the cap `T`. It is nonnegative and vanishes at `T = 0`. -/
noncomputable def exponentialClockOn (γ : ℝ) (T : ℝ≥0) (f : D (T : ℝ) ℝ) : ℝ :=
  exponentialClock γ (extendToDLoc T f).1 T

/-- Cap locality: on the restriction of a local path, the capped clock is the clock of the
original path at the cap. -/
theorem exponentialClockOn_restrict (x : DLoc) (γ : ℝ) (T : ℝ≥0) :
    exponentialClockOn γ T (DLoc.restrict T x) = exponentialClock γ x.1 T := by
  exact extend_restrict_clock γ x T le_rfl

/-- The raw capped clock is continuous on `D T ℝ` with its `J₁` topology, with no endpoint or
lifetime condition. -/
theorem continuous_exponentialClockOn (γ : ℝ) (T : ℝ≥0) :
    Continuous (exponentialClockOn γ T) := by
  rw [continuous_iff_continuousAt]
  intro f₀
  change Tendsto (exponentialClockOn γ T) (𝓝 f₀) (𝓝 (exponentialClockOn γ T f₀))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro f hf
  have hr : Tendsto (fun n => DLoc.restrict T (extendToDLoc T (f n))) atTop
      (𝓝 (DLoc.restrict T (extendToDLoc T f₀))) := by
    simpa only [restrict_extendToDLoc] using hf
  exact (tendstoUniformlyOn_exponentialClock_of_j1 (γ := γ) T hr).tendsto_at
    ⟨zero_le, le_rfl⟩

/-- The raw capped clock is Borel measurable on `D T ℝ`. -/
theorem measurable_exponentialClockOn (γ : ℝ) (T : ℝ≥0) :
    Measurable (exponentialClockOn γ T) := by
  exact (continuous_exponentialClockOn γ T).measurable

/-! ## The joint capped pair -/

/-- The stopped compact path and the raw capped clock are jointly continuous at `f₀` under
the two conditional endpoint hypotheses only. -/
theorem continuousAt_stoppedExpPathOn_and_exponentialClockOn {γ : ℝ} (T : ℝ≥0) {H : ℝ}
    (hH : 0 ≤ H) (f₀ : D (T : ℝ) ℝ)
    (hendpoint : 0 < H → H < exponentialClock γ (extendToDLoc T f₀).1 T →
      ContinuousAt (extendToDLoc T f₀).1
        (boundedExponentialClockInverse γ (extendToDLoc T f₀).1 T H))
    (hcap : 0 < H → H = exponentialClock γ (extendToDLoc T f₀).1 T →
      ContinuousWithinAt (extendToDLoc T f₀).1 (Iio T) T) :
    ContinuousAt (fun f => (stoppedExpPathOn γ T H f, exponentialClockOn γ T f)) f₀ := by
  exact (continuousAt_stoppedExpPathOn T hH f₀ hendpoint hcap).prodMk
    (continuous_exponentialClockOn γ T).continuousAt

/-- Varying-space joint capped convergence in law on `D H ℝ × ℝ`: convergence of the restricted
compact-path laws gives convergence of the stopped path paired with the raw clock at the cap,
under the two almost-sure endpoint conditions. The conclusion has exactly the shape of the
`hcapped` premise of `tendsto_probabilityMap_path_and_lifetime` for the identified approximants.
This is the joint form of the fixed-cap step (cvtronquee) of [BertoinKortchemski2016]. -/
theorem tendsto_probabilityMap_cappedPath_and_clock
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
    Tendsto (fun n => (μ n).map (fun ω => (stoppedExpPath (x n ω) γ (x n ω).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x n ω).2) T H,
        exponentialClock γ (x n ω).1 T))) atTop
      (𝓝 (ν.map (fun ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
          exponentialClock γ (x₀ ω).1 T)))) := by
  let F := fun f => (stoppedExpPathOn γ T H f, exponentialClockOn γ T f)
  have hF : Measurable F :=
    (measurable_stoppedExpPathOn γ T H).prodMk (measurable_exponentialClockOn γ T)
  have hr₀ : Measurable (fun ω => DLoc.restrict T (x₀ ω)) :=
    (DLoc.measurable_restrict T).comp hx₀
  have hcont : ∀ᵐ f ∂((ν.map (fun ω => DLoc.restrict T (x₀ ω))) :
      Measure (D (T : ℝ) ℝ)), ContinuousAt F f := by
    change ∀ᵐ f ∂(ν : Measure Ω₀).map (fun ω => DLoc.restrict T (x₀ ω)), _
    rw [ae_map_iff hr₀.aemeasurable (IsGδ.setOfPred_continuousAt F).measurableSet]
    filter_upwards [hendpoint, hcap] with ω he hc
    apply continuousAt_stoppedExpPathOn_and_exponentialClockOn T hH
    · intro hpos hlt
      rw [extend_restrict_clock γ (x₀ ω) T le_rfl] at hlt
      rw [extend_restrict_boundedInverse]
      have hBT : boundedExponentialClockInverse γ (x₀ ω).1 T H < T := by
        apply (strictMono_exponentialClock
          (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2)).lt_iff_lt.mp
        rwa [exponentialClock_boundedExponentialClockInverse
          (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T hH, min_eq_left hlt.le]
      apply (he hpos hlt).congr
      filter_upwards [eventually_lt_nhds hBT] with u hu
      exact (extend_restrict_apply (x₀ ω) T hu.le).symm
    · intro hpos heq
      rw [extend_restrict_clock γ (x₀ ω) T le_rfl] at heq
      exact (hc hpos heq).congr (fun u hu => extend_restrict_apply (x₀ ω) T hu.le)
        (extend_restrict_apply (x₀ ω) T le_rfl)
  have hcomp (n : ℕ) :
      ((μ n).map (fun ω => DLoc.restrict T (x n ω))).map F =
        (μ n).map (fun ω => F (DLoc.restrict T (x n ω))) :=
    Subtype.ext (Measure.map_map hF ((DLoc.measurable_restrict T).comp (hx n)))
  have hcomp₀ : (ν.map (fun ω => DLoc.restrict T (x₀ ω))).map F =
      ν.map (fun ω => F (DLoc.restrict T (x₀ ω))) :=
    Subtype.ext (Measure.map_map hF hr₀)
  have hlim := BGW.Probability.tendsto_map_of_ae_continuousAt hrestricted
    (fun _ => hF.aemeasurable) hcont
  simpa only [hcomp, hcomp₀, F, stoppedExpPathOn_restrict, exponentialClockOn_restrict] using hlim

/-! ## Limit-side cap remainders -/

private theorem tendsto_clock_toReal_lifetime (x : DLoc) (γ : ℝ)
    (hfin : exponentialClockLifetime γ x.1 ≠ ⊤) :
    Tendsto (exponentialClock γ x.1) atTop (𝓝 (exponentialClockLifetime γ x.1).toReal) := by
  have hm := monotone_exponentialClock (γ := γ)
    (exponentialClockLocallyIntegrable_of_isCadlag x.2)
  have hlim := tendsto_atTop_iSup (ENNReal.ofReal_mono.comp hm)
  simpa only [Function.comp_def, ENNReal.toReal_ofReal (exponentialClock_nonneg _ _ _)] using
    (ENNReal.continuousAt_toReal hfin).tendsto.comp hlim

private theorem lifetime_clock_le (x : DLoc) (γ : ℝ) (T : ℝ≥0)
    (hfin : exponentialClockLifetime γ x.1 ≠ ⊤) :
    exponentialClock γ x.1 T ≤ (exponentialClockLifetime γ x.1).toReal := by
  simpa only [ENNReal.toReal_ofReal (exponentialClock_nonneg _ _ _)] using
    ENNReal.toReal_mono hfin (le_iSup (fun u => ENNReal.ofReal (exponentialClock γ x.1 u)) T)

private theorem measurable_localPath_eval {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → DLoc} (hx : Measurable x) :
    Measurable (fun p : Ω × ℝ≥0 => (x p.1).1 p.2) :=
  DLoc.measurable_eval₂.comp ((hx.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_localPath_lifetime {Ω : Type*} [MeasurableSpace Ω]
    {x : Ω → DLoc} (hx : Measurable x) (γ : ℝ) :
    Measurable (fun ω => exponentialClockLifetime γ (x ω).1) :=
  measurable_exponentialClockLifetime (measurable_localPath_eval hx)
    (fun ω => exponentialClockLocallyIntegrable_of_isCadlag (x ω).2)

private theorem tendsto_measureReal_tail_of_ae {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ T, Measurable (f T)) (hlim : ∀ᵐ ω ∂ν, Tendsto (fun T => f T ω) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => ν.real {ω | ε < f T ω}) atTop (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]
  intro T hT
  have hmeas := tendstoInMeasure_of_tendsto_ae (μ := ν)
    (f := fun n => f (T n)) (g := fun _ => (0 : ℝ))
    (fun n => (hf (T n)).aestronglyMeasurable)
    (hlim.mono fun ω hω => hω.comp hT)
  have ht := (tendstoInMeasure_iff_measureReal_dist.mp hmeas) ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) ht
  intro ω hω
  change ε ≤ dist (f (T n) ω) 0
  rw [Real.dist_eq, sub_zero]
  exact hω.le.trans (le_abs_self _)

/-- Limit-side clock remainder: if the lifetime is finite almost surely, the post-cap remainder
`I∞ - I(T)` exceeds a positive `ε` with probability tending to zero as the raw cap grows. This is
the second inequality of (check1) in [BertoinKortchemski2016]. -/
theorem tendsto_measureReal_lifetime_sub_exponentialClock
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsFiniteMeasure ν] {γ : ℝ}
    {x₀ : Ω₀ → DLoc} (hx₀ : Measurable x₀)
    (hfin₀ : ∀ᵐ ω ∂ν, exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ≥0 => ν.real {ω | ε <
      (exponentialClockLifetime γ (x₀ ω).1).toReal - exponentialClock γ (x₀ ω).1 T})
      atTop (𝓝 0) := by
  refine tendsto_measureReal_tail_of_ae ν ?_ ?_ hε
  · intro T
    exact (measurable_localPath_lifetime hx₀ γ).ennreal_toReal.sub
      (measurable_exponentialClock_apply (measurable_localPath_eval hx₀) T)
  · filter_upwards [hfin₀] with ω hω
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (exponentialClockLifetime γ (x₀ ω).1).toReal)).sub
        (tendsto_clock_toReal_lifetime (x₀ ω) γ hω)

/-- Limit-side path remainder: for paths decaying to `-∞`, the distance between the absorbed
path and the path stopped at raw cap `T` exceeds a positive `ε` with probability tending to zero
as `T` grows. No lifetime condition is needed. -/
theorem tendsto_measureReal_dist_absorbedExpPath_stoppedExpPath
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsFiniteMeasure ν] {γ H : ℝ}
    {x₀ : Ω₀ → DLoc} (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℝ≥0 => ν.real {ω | ε < dist (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H)
      (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H)}) atTop (𝓝 0) := by
  refine tendsto_measureReal_tail_of_ae ν ?_ ?_ hε
  · intro T
    exact (measurable_absorbedExpPath hx₀ γ hdecay₀ H).dist
      (measurable_stoppedExpPath hx₀ γ T H)
  · filter_upwards with ω
    rw [Metric.tendsto_nhds]
    intro η hη
    have hexp : Tendsto (fun u => Real.exp ((x₀ ω).1 u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hdecay₀ ω)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hexp.eventually_lt_const (half_pos hη))
    filter_upwards [eventually_ge_atTop R] with T hT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact (dist_absorbedExpPath_stoppedExpPath_le (x₀ ω) γ (hdecay₀ ω) T
      (fun u hu => (hR u (hT.trans hu)).le)).trans_lt (half_lt_self hη)

private theorem measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) :
    μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-! ## Joint path and lifetime convergence -/

/-- Conditional cap removal on the pair `D H ℝ × ℝ`: the Billingsley approximation step
(Theorem 3.2 of [Billingsley1999]) on the product, as used in the proof of Theorem 2.5(i) of
[BertoinKortchemski2016]. Joint capped convergence for every raw cap, and pre-limit path and
clock errors that are small, eventually in `n`, at arbitrarily large caps (both at the same
cap), give convergence of the pair `(Y n, A n)` to the absorbed path paired with the real
lifetime, when the limiting paths decay to `-∞` and their lifetime is finite almost surely. The
limit-side remainders are proved (`tendsto_measureReal_lifetime_sub_exponentialClock`,
`tendsto_measureReal_dist_absorbedExpPath_stoppedExpPath`), not assumed, and `ENNReal.toReal` is
applied under the finiteness hypothesis only. The capped objects, their convergence and the
pre-limit errors are premises; the Lamperti process, Poisson clock and regular-variation
comparison of [BertoinKortchemski2016] are not built here. Decay is required for every `ω`: a
limit that decays only almost surely must first be modified on a null set. The hypothesis `_hH`
is the nonnegative-horizon domain condition for `tendsto_absorbedExpPath`; the proof does not
use it. -/
@[nolint unusedArguments]
theorem tendsto_probabilityMap_path_and_lifetime
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) (ν : ProbabilityMeasure Ω₀) {γ H : ℝ}
    (_hH : 0 ≤ H) (Y : (n : ℕ) → Ω n → D H ℝ) (A : (n : ℕ) → Ω n → ℝ)
    (Ycap : (n : ℕ) → ℝ≥0 → Ω n → D H ℝ) (Acap : (n : ℕ) → ℝ≥0 → Ω n → ℝ)
    {x₀ : Ω₀ → DLoc}
    (hY : ∀ n, Measurable (Y n)) (hA : ∀ n, Measurable (A n))
    (hYcap : ∀ n T, Measurable (Ycap n T)) (hAcap : ∀ n T, Measurable (Acap n T))
    (hx₀ : Measurable x₀) (hdecay₀ : ∀ ω, Tendsto (x₀ ω).1 atTop atBot)
    (hfin₀ : ∀ᵐ ω ∂(ν : Measure Ω₀), exponentialClockLifetime γ (x₀ ω).1 ≠ ⊤)
    (hcapped : ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (fun ω => (Ycap n T ω, Acap n T ω)))
      atTop (𝓝 (ν.map (fun ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
        (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
          exponentialClock γ (x₀ ω).1 T)))))
    (hcapErr : ∀ ε > 0, ∃ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure (Ω n)).real {ω | ε < dist (Y n ω) (Ycap n T ω)} < ε ∧
        (μ n : Measure (Ω n)).real {ω | ε < dist (A n ω) (Acap n T ω)} < ε) :
    Tendsto (fun n => (μ n).map (fun ω => (Y n ω, A n ω))) atTop
      (𝓝 (ν.map (fun ω => (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H,
        (exponentialClockLifetime γ (x₀ ω).1).toReal)))) := by
  refine tendsto_probabilityMap_of_capped μ ν
    (fun n ω => (Y n ω, A n ω))
    (fun ω => (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H,
      (exponentialClockLifetime γ (x₀ ω).1).toReal))
    (fun n T ω => (Ycap n T ω, Acap n T ω))
    (fun T ω => (stoppedExpPath (x₀ ω) γ (x₀ ω).1
      (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
      exponentialClock γ (x₀ ω).1 T))
    (fun n => (hY n).prodMk (hA n)) ?_ (fun n T => (hYcap n T).prodMk (hAcap n T)) ?_
    hcapped ?_
  · exact (measurable_absorbedExpPath hx₀ γ hdecay₀ H).prodMk
      (measurable_localPath_lifetime hx₀ γ).ennreal_toReal
  · intro T
    exact (measurable_stoppedExpPath hx₀ γ T H).prodMk
      (measurable_exponentialClock_apply (measurable_localPath_eval hx₀) T)
  · intro ε hε
    let d := ε / 2
    have hd : 0 < d := half_pos hε
    have hp := tendsto_measureReal_dist_absorbedExpPath_stoppedExpPath
      (H := H) (γ := γ) (ν : Measure Ω₀) hx₀ hdecay₀ hd
    have hc := tendsto_measureReal_lifetime_sub_exponentialClock (ν : Measure Ω₀) hx₀ hfin₀ hd
    have hev := (hp.eventually_lt_const hd).and (hc.eventually_lt_const hd)
    obtain ⟨T, hn, hpath, hclock⟩ := ((hcapErr d hd).and_eventually hev).exists
    refine ⟨T, ?_, ?_⟩
    · let P := {ω | d < dist (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H)
          (stoppedExpPath (x₀ ω) γ (x₀ ω).1
            (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H)}
      let C := {ω | d < (exponentialClockLifetime γ (x₀ ω).1).toReal -
        exponentialClock γ (x₀ ω).1 T}
      have hsub : ∀ᵐ ω ∂(ν : Measure Ω₀), ε <
          dist (absorbedExpPath (x₀ ω) γ (hdecay₀ ω) H,
            (exponentialClockLifetime γ (x₀ ω).1).toReal)
            (stoppedExpPath (x₀ ω) γ (x₀ ω).1
              (exponentialClockLocallyIntegrable_of_isCadlag (x₀ ω).2) T H,
              exponentialClock γ (x₀ ω).1 T) → ω ∈ P ∪ C := by
        filter_upwards [hfin₀] with ω hfin
        rw [Prod.dist_eq, lt_max_iff, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (lifetime_clock_le (x₀ ω) γ T hfin))]
        exact fun h => h.imp ((half_lt_self hε).trans) ((half_lt_self hε).trans)
      have hbound := (measureReal_mono_ae hsub).trans (measureReal_union_le P C)
      have h₁ : (ν : Measure Ω₀).real P < d := hpath
      have h₂ : (ν : Measure Ω₀).real C < d := hclock
      exact hbound.trans_lt (by dsimp [d] at h₁ h₂; linarith)
    · filter_upwards [hn] with n ⟨hy, ha⟩
      refine (measureReal_mono (s₂ := {ω | d < dist (Y n ω) (Ycap n T ω)} ∪
        {ω | d < dist (A n ω) (Acap n T ω)}) ?_).trans_lt ?_
      · intro ω hω
        have h := (lt_max_iff.mp (by simpa only [mem_ofPred_eq, Prod.dist_eq] using hω :
          ε < max (dist (Y n ω) (Ycap n T ω)) (dist (A n ω) (Acap n T ω))))
        exact h.imp ((half_lt_self hε).trans) ((half_lt_self hε).trans)
      · exact (measureReal_union_le _ _).trans_lt (by dsimp [d] at hy ha; linarith)

/-! ## The [BertoinKortchemski2016] adapter: restart, counting clock and level change -/

private abbrev chainCoord (k : ℕ) (ω : ℕ → ℕ) : ℕ := ω k

private noncomputable abbrev chainAbsorption (L : ℕ) := extendedAbsorptionTime chainCoord L

private theorem measurable_chainAbsorption (L : ℕ) : Measurable (chainAbsorption L) :=
  measurable_extendedAbsorptionTime _ measurable_pi_apply L

private theorem chainAbsorption_shift (L k : ℕ) (ω : ℕ → ℕ)
    (hbefore : ∀ l < k, L < ω l) :
    chainAbsorption L ω = (k : ℝ≥0∞) + chainAbsorption L (fun n => ω (k + n)) := by
  have hshift := hittingAfter_shift_of_notMem chainCoord (Iic L) k ω
    (fun l hl hm => (not_le_of_gt (hbefore l hl)) hm)
  let τ : ℕ∞ := hittingAfter chainCoord (Iic L) 0 (fun n => ω (k + n))
  calc
    _ = ENat.toENNReal (τ + (k : ℕ∞)) := congrArg ENat.toENNReal hshift
    _ = ENat.toENNReal τ + ENat.toENNReal (k : ℕ∞) := ENat.toENNReal_add τ k
    _ = _ := by rw [ENat.toENNReal_coe, add_comm]; rfl

/-- Strong-Markov restart of an absorption remainder at a stopping-time cap. If every live state
`j ∈ S` above `L` has absorption tail `P_j(s < A_L) ≤ b`, then under the canonical chain from any
start, the probability that the cap is finite, `σ = k`, the state at the cap lies in `S`, and
`k + s < A_L` is at most `b`. A failed entrance is encoded as `A_L = ⊤`, so it is included for
finite `s`, and the event is empty at `s = ⊤`. -/
theorem measureReal_absorptionTime_restart_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {σ : (ℕ → ℕ) → WithTop ℕ} (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) σ)
    (i L : ℕ) (S : Set ℕ) (s : ℝ≥0∞) {b : ℝ} (hb₀ : 0 ≤ b)
    (hb : ∀ j ∈ S, L < j → (canonicalChainMeasure P j).real
      {ω | s < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) L ω} ≤ b) :
    (canonicalChainMeasure P i).real {ω | ∃ k : ℕ, σ ω = k ∧ ω k ∈ S ∧
      (k : ℝ≥0∞) + s < extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) L ω} ≤ b := by
  classical
  let μ := canonicalChainMeasure P i
  let B : Set (ℕ → ℕ) := {ω | s < chainAbsorption L ω}
  let C (k j : ℕ) : Set (ℕ → ℕ) := {ω | σ ω = k ∧ ω k = j}
  let A (q : ℕ × ℕ) : Set (ℕ → ℕ) := if q.2 ∈ S ∩ Ioi L then C q.1 q.2 else ∅
  let R (q : ℕ × ℕ) := A q ∩ (fun (ω : ℕ → ℕ) n => ω (q.1 + n)) ⁻¹' B
  have hB : MeasurableSet B := (measurable_chainAbsorption L) measurableSet_Ioi
  have hA (q : ℕ × ℕ) : MeasurableSet[(Filtration.piLE (X := fun _ : ℕ => ℕ)) q.1] (A q) := by
    dsimp [A]
    split_ifs
    · exact (hσ.measurableSet_eq q.1).inter
        ((stronglyAdapted_chain q.1).measurable (MeasurableSet.singleton q.2))
    · exact @MeasurableSet.empty _ ((Filtration.piLE (X := fun _ : ℕ => ℕ)) q.1)
  have hmem (q : ℕ × ℕ) (ω : ℕ → ℕ) (hω : ω ∈ A q) : σ ω = q.1 ∧ ω q.1 = q.2 :=
    ((mem_ite_empty_right (q.2 ∈ S ∩ Ioi L) (C q.1 q.2) ω).mp hω).2
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro q r hqr
    refine Set.disjoint_left.mpr fun ω hq hr => hqr ?_
    obtain ⟨hq₁, hq₂⟩ := hmem q ω hq
    obtain ⟨hr₁, hr₂⟩ := hmem r ω hr
    have hk := WithTop.coe_injective (hq₁.symm.trans hr₁)
    exact Prod.ext hk (hq₂.symm.trans ((congrArg ω hk).trans hr₂))
  have hsub : {ω | ∃ k : ℕ, σ ω = k ∧ ω k ∈ S ∧
      (k : ℝ≥0∞) + s < chainAbsorption L ω} ⊆ ⋃ q, R q := by
    rintro ω ⟨k, hk, hm, ht⟩
    have hka : (k : ℝ≥0∞) < chainAbsorption L ω :=
      (le_add_of_nonneg_right zero_le).trans_lt ht
    have hhit : (k : WithTop ℕ) < hittingAfter chainCoord (Iic L) 0 ω := by
      exact (ENat.natCast_lt_toENNReal (m := k)
        (n := hittingAfter chainCoord (Iic L) 0 ω)).mp hka
    have hbefore (l : ℕ) (hl : l ≤ k) : L < ω l :=
      lt_of_not_ge (notMem_of_lt_hittingAfter
        ((WithTop.coe_le_coe.mpr hl).trans_lt hhit) (Nat.zero_le l))
    have hj : (k, ω k).2 ∈ S ∩ Ioi L := ⟨hm, hbefore k le_rfl⟩
    rw [chainAbsorption_shift L k ω (fun l hl => hbefore l hl.le)] at ht
    refine mem_iUnion.mpr ⟨(k, ω k), ?_⟩
    refine ⟨(mem_ite_empty_right (ω k ∈ S ∩ Ioi L) (C k (ω k)) ω).mpr ⟨hj, hk, rfl⟩, ?_⟩
    exact (ENNReal.add_lt_add_iff_left (ENNReal.natCast_ne_top k)).mp ht
  have hbound (q : ℕ × ℕ) : μ (R q) ≤ μ (A q) * ENNReal.ofReal b := by
    change μ (A q ∩ (fun ω n => ω (q.1 + n)) ⁻¹' B) ≤ _
    rw [canonicalChain_shift_inter i q.1 q.2 (hA q) (fun ω hω => (hmem q ω hω).2) hB]
    by_cases h : q.2 ∈ S ∩ Ioi L
    · refine mul_le_mul_right ?_ _
      have htail := ENNReal.ofReal_le_ofReal (hb q.2 h.1 h.2)
      change ENNReal.ofReal ((canonicalChainMeasure P q.2 B).toReal) ≤ _ at htail
      rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at htail
    · have hA0 : A q = ∅ := ite_eq_right h
      simp only [hA0, measure_empty, zero_mul, le_refl]
  have hle : μ (⋃ q, R q) ≤ ENNReal.ofReal b := calc
    _ ≤ ∑' q, μ (R q) := measure_iUnion_le _
    _ ≤ ∑' q, μ (A q) * ENNReal.ofReal b := ENNReal.tsum_le_tsum hbound
    _ = μ (⋃ q, A q) * ENNReal.ofReal b := by
      rw [ENNReal.tsum_mul_right, measure_iUnion hdisj (fun q => Filtration.le _ _ _ (hA q))]
    _ ≤ ENNReal.ofReal b := by
      simpa only [one_mul] using
        mul_le_mul_left (prob_le_one (μ := μ) (s := ⋃ q, A q)) (ENNReal.ofReal b)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hb₀] at hreal
  exact (measureReal_mono (μ := μ) hsub).trans hreal

/-- Post-cap absorption remainder from a small state, by Markov restart and the small-start
estimate. The constant is uniform in the start, the stopping-time cap, `t > 0`, `0 < η ≤ 1` and
`n ≥ 1`; the event bounds the remainder after the cap beyond `t * a n / 2` when the state at the
cap is at most `η n`. This is the reduction (ch) in the proof of Lemma 4.8 (`lem:add`, §4.4)
of [BertoinKortchemski2016], with exponent `β * (γ - δ)`. -/
theorem exists_measureReal_absorptionTime_postCap_le {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {β C₂ γ δ : ℝ} {M : ℕ}
    (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal (C₂ * a i ^ β))
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hδ : 0 < δ) (hδγ : δ < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t η : ℝ) (n i : ℕ) (σ : (ℕ → ℕ) → WithTop ℕ),
      IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ)) σ →
      0 < t → 0 < η → η ≤ 1 → 1 ≤ n →
        (canonicalChainMeasure P i).real {ω | ∃ k : ℕ, σ ω = k ∧ (ω k : ℝ) ≤ η * n ∧
          (k : ℝ≥0∞) + ENNReal.ofReal (t * a n / 2) <
            extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω} ≤
          C * t ^ (-β) * η ^ (β * (γ - δ)) := by
  obtain ⟨C, hC, htail⟩ :=
    smallStart_absorptionTime_tail_bound (P := P) hβ hC₂ hmoment hrv hmono hpos hδ hδγ
  refine ⟨C, hC, fun t η n i σ hσ ht hη hη1 hn => ?_⟩
  exact measureReal_absorptionTime_restart_le hσ i M {j | (j : ℝ) ≤ η * n}
    (ENNReal.ofReal (t * a n / 2)) (by positivity)
    (fun j hj hjM => htail t η n j ht hη hη1 hn hjM hj)

private theorem measureReal_prod_le_of_sections {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure Ω') [IsProbabilityMeasure ν] {S : Set (Ω × Ω')}
    (hS : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ y, μ.real ((fun x => (x, y)) ⁻¹' S) ≤ b) :
    (μ.prod ν).real S ≤ b := by
  have hbound : μ.prod ν S ≤ ENNReal.ofReal b := by
    rw [Measure.prod_apply_symm hS]
    calc
      _ ≤ ∫⁻ _y, ENNReal.ofReal b ∂ν := by
        apply lintegral_mono
        intro y
        have hy := ENNReal.ofReal_le_ofReal (h y)
        rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hy
      _ = _ := by simp
  simpa only [measureReal_def, ENNReal.toReal_ofReal hb] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private theorem count_gap_of_clock {F : ℝ → ℝ} (hF : Monotone F)
    {a B ε c α : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hc₀ : 0 ≤ c) (hcB : c ≤ B) (hgap : ε < α - c)
    (hgood : ∀ t ∈ Icc 0 (B + ε), |F t / a - t| ≤ ε / 4) :
    F c + (ε / 2) * a / 2 < F α := by
  have h₁ := (abs_le.mp (hgood c ⟨hc₀, by linarith⟩)).2
  have h₂ := (abs_le.mp (hgood (c + ε) ⟨by linarith, by linarith⟩)).1
  have hle := hF (show c + ε ≤ α by linarith)
  apply (lt_of_lt_of_le _ hle)
  have h : F c / a + ε / 4 < F (c + ε) / a := by linarith
  calc
    F c + (ε / 2) * a / 2 = (F c / a + ε / 4) * a := by field_simp; ring
    _ < (F (c + ε) / a) * a := mul_lt_mul_of_pos_right h ha
    _ = F (c + ε) := div_mul_cancel₀ _ ha.ne'

/-- Continuous post-cap absorption remainder on a product counting-clock coupling. The law
`μ n` is the product of the canonical chain law from `start n` with an independent clock law
`ν' n`. The counting clock `N n` is monotone and `N n t / a n → t` uniformly on every `[0, R]` in
outer probability. The continuous absorption time `α n` satisfies `A_M = N n (α n)` almost
surely, the capped clock `Acap n T` lies in `[0, α n]` and is tight for every cap, and the count
at the cap `σ n T = N n (Acap n T)` is, for every clock value, a `Filtration.piLE` stopping time
of the chain. If, for every `η > 0`, eventually in the cap and in `n`, the chain is alive above
`η n` at the cap with probability below `η`, then the remainder `α n - Acap n T` vanishes in
probability eventually in the cap. This is the clock half of the `hcapErr` premise of
`tendsto_probabilityMap_path_and_lifetime`. The proof applies
`exists_measureReal_absorptionTime_postCap_le` on each clock section at `t = ε / 2`. It is the
first inequality of (check1) in the proof of Lemma 4.8 (`lem:add`, §4.4) of
[BertoinKortchemski2016], obtained there from the restart (ch) and elementary Poisson
estimates. -/
theorem eventually_measureReal_dist_absorptionTime_cap_lt
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    (μ : (n : ℕ) → ProbabilityMeasure ((ℕ → ℕ) × Ω' n))
    (ν' : (n : ℕ) → ProbabilityMeasure (Ω' n))
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {β C₂ γ δ : ℝ} {M : ℕ}
    {start : ℕ → ℕ}
    (hμ : ∀ n, (μ n : Measure ((ℕ → ℕ) × Ω' n)) =
      (canonicalChainMeasure P (start n)).prod (ν' n : Measure (Ω' n)))
    (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal (C₂ * a i ^ β))
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hδ : 0 < δ) (hδγ : δ < γ)
    {N : (n : ℕ) → Ω' n → ℝ → ℝ} {α : (n : ℕ) → (ℕ → ℕ) × Ω' n → ℝ}
    {Acap : (n : ℕ) → ℝ≥0 → (ℕ → ℕ) × Ω' n → ℝ}
    {σ : (n : ℕ) → ℝ≥0 → (ℕ → ℕ) × Ω' n → ℕ}
    (hN : ∀ n ω', Monotone (N n ω'))
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n => (ν' n : Measure (Ω' n)).real
      {ω' | ∃ t ∈ Icc 0 R, ε < |N n ω' t / a n - t|}) atTop (𝓝 0))
    (hcount : ∀ n, ∀ᵐ p ∂(μ n : Measure ((ℕ → ℕ) × Ω' n)),
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M p.1 =
        ENNReal.ofReal (N n p.2 (α n p)))
    (hcap₀ : ∀ n T p, 0 ≤ Acap n T p) (hcapα : ∀ n T p, Acap n T p ≤ α n p)
    (hσ : ∀ n T p, (σ n T p : ℝ) = N n p.2 (Acap n T p))
    (hσmeas : ∀ n T, Measurable (σ n T))
    (hσstop : ∀ n T (ω' : Ω' n), IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (fun x : ℕ → ℕ => ((σ n T (x, ω') : ℕ) : WithTop ℕ)))
    (htight : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∃ B : ℝ, ∀ᶠ n in atTop,
      (μ n : Measure ((ℕ → ℕ) × Ω' n)).real {p | B < Acap n T p} < ε)
    (hstate : ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure ((ℕ → ℕ) × Ω' n)).real
        {p | ((σ n T p : ℕ) : ℝ≥0∞) <
            extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M p.1 ∧
          η * n < (p.1 (σ n T p) : ℝ)} < η) :
    ∀ ε > 0, ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop,
      (μ n : Measure ((ℕ → ℕ) × Ω' n)).real {p | ε < dist (α n p) (Acap n T p)} < ε := by
  obtain ⟨C, hC, hrestart⟩ :=
    exists_measureReal_absorptionTime_postCap_le (P := P) hβ hC₂ hmoment hrv hmono hpos hδ hδγ
  intro ε hε
  let e := β * (γ - δ)
  have he : 0 < e := mul_pos hβ (sub_pos.mpr hδγ)
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have hsmall : Tendsto (fun η : ℝ => C * t ^ (-β) * η ^ e) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.const_mul
      (C * t ^ (-β))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [Real.zero_rpow he.ne', mul_zero] using h
  have hηsmall := hsmall.eventually_lt_const (show 0 < ε / 4 by positivity)
  have hηbounds : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo 0 (min 1 (ε / 4)) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (by positivity))
  obtain ⟨η, hηC, hηpos, hηmax⟩ := (hηsmall.and hηbounds).exists
  have hη1 : η ≤ 1 := hηmax.le.trans (min_le_left _ _)
  have hηε : η < ε / 4 := hηmax.trans_le (min_le_right _ _)
  filter_upwards [hstate η hηpos] with T hstateT
  obtain ⟨B, hB⟩ := htight T (ε / 4) (by positivity)
  filter_upwards [hstateT, hB, eventually_ge_atTop (1 : ℕ),
    (hclock (B + ε) (ε / 4) (by positivity)).eventually_lt_const
      (show 0 < ε / 4 by positivity)] with n hbig hcapB hn hbadclock
  let S := {p : (ℕ → ℕ) × Ω' n | (p.1 (σ n T p) : ℝ) ≤ η * n ∧
    (σ n T p : ℝ≥0∞) + ENNReal.ofReal (t * a n / 2) < chainAbsorption M p.1}
  let V := {p : (ℕ → ℕ) × Ω' n | (σ n T p : ℝ≥0∞) < chainAbsorption M p.1 ∧
    η * n < (p.1 (σ n T p) : ℝ)}
  let U := {p | B < Acap n T p}
  let W := (univ : Set (ℕ → ℕ)) ×ˢ
    {w | ∃ u ∈ Icc 0 (B + ε), ε / 4 < |N n w u / a n - u|}
  have hW : (μ n : Measure _).real W < ε / 4 := by
    rw [hμ n, measureReal_prod_prod, probReal_univ, one_mul]
    exact hbadclock
  have hS : MeasurableSet S := by
    have hev : Measurable (fun q : (ℕ → ℕ) × ℕ => q.1 q.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    exact (measurableSet_le
      ((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
        (hev.comp (measurable_fst.prodMk (hσmeas n T)))) measurable_const).inter
      (measurableSet_lt (((measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
        (hσmeas n T)).add_const _)
        ((measurable_chainAbsorption M).comp measurable_fst))
  have hSbound : (μ n : Measure _).real S ≤ C * t ^ (-β) * η ^ e := by
    rw [hμ n]
    refine measureReal_prod_le_of_sections _ _ hS (by positivity) (fun w => ?_)
    have hle := hrestart t η n (start n) (fun x => (σ n T (x, w) : WithTop ℕ))
      (hσstop n T w) ht hηpos hη1 hn
    refine (measureReal_mono ?_).trans hle
    rintro x ⟨hs, hx⟩
    exact ⟨σ n T (x, w), rfl, hs, hx⟩
  have hsub : ∀ᵐ p ∂(μ n : Measure _), p ∈ {p | ε < dist (α n p) (Acap n T p)} →
      p ∈ (U ∪ W) ∪ (V ∪ S) := by
    filter_upwards [hcount n] with p hp herr
    by_cases hB' : p ∈ U ∪ W
    · exact Or.inl hB'
    right
    have hgood : ∀ u ∈ Icc 0 (B + ε), |N n p.2 u / a n - u| ≤ ε / 4 := by
      intro u hu
      exact le_of_not_gt fun h => hB' (Or.inr ⟨mem_univ _, u, hu, h⟩)
    have hgap : ε < α n p - Acap n T p := by
      simpa only [mem_ofPred_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hcapα n T p))]
        using herr
    have hlt := count_gap_of_clock (hN n p.2) (hpos n hn) hε (hcap₀ n T p)
      (le_of_not_gt fun h => hB' (Or.inl h)) hgap hgood
    rw [← hσ n T p] at hlt
    have hlt' : (σ n T p : ℝ≥0∞) + ENNReal.ofReal (t * a n / 2) <
        chainAbsorption M p.1 := by
      have hd : 0 ≤ t * a n / 2 :=
        div_nonneg (mul_nonneg ht.le (hpos n hn).le) (by norm_num)
      have hs₀ : 0 ≤ (σ n T p : ℝ) := Nat.cast_nonneg _
      rw [show chainAbsorption M p.1 = _ from hp, ← ENNReal.ofReal_natCast (σ n T p),
        ← ENNReal.ofReal_add hs₀ hd]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg hs₀ hd)).mpr hlt
    by_cases hs : (p.1 (σ n T p) : ℝ) ≤ η * n
    · exact Or.inr ⟨hs, hlt'⟩
    · exact Or.inl ⟨(le_add_of_nonneg_right zero_le).trans_lt hlt', lt_of_not_ge hs⟩
  calc
    _ ≤ (μ n : Measure _).real ((U ∪ W) ∪ (V ∪ S)) := measureReal_mono_ae hsub
    _ ≤ ((μ n : Measure _).real U + (μ n : Measure _).real W) +
        ((μ n : Measure _).real V + (μ n : Measure _).real S) :=
      (measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ < ε := by
      change (μ n : Measure _).real U < ε / 4 at hcapB
      change (μ n : Measure _).real V < η at hbig
      linarith

/-- Counting-clock replacement on the pair. If `(Y n, α n)` converges in law, `A n = N n (α n)`
almost surely, with `α n ≥ 0` almost surely, and `N n t / a n → t` uniformly on every compact
`[0, R]` in probability, then `(Y n, A n / a n)` has the same limit. With a Poisson clock of
intensity `a n`, this is the replacement of `α_n^(M)` by `A_n^(M) / a_n` in the proof of
Theorem 2.5(i) of [BertoinKortchemski2016], performed jointly with the first coordinate. The
event in `hclock` is an uncountable union and need not be measurable; `Measure.real` is the outer
measure, so `hclock`
is concentration in outer probability. It forces `a n ≠ 0` for large `n`, so no sign hypothesis
on `a` is needed. -/
theorem tendsto_probabilityMap_of_countingClock_replacement
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {E : Type*} [MeasurableSpace E]
    [PseudoMetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : (n : ℕ) → ProbabilityMeasure (Ω n)) {a : ℕ → ℝ}
    {Y : (n : ℕ) → Ω n → E} {α A : (n : ℕ) → Ω n → ℝ} {N : (n : ℕ) → Ω n → ℝ → ℝ}
    {ρ : ProbabilityMeasure (E × ℝ)}
    (hY : ∀ n, Measurable (Y n)) (hα : ∀ n, Measurable (α n)) (hA : ∀ n, Measurable (A n))
    (hα₀ : ∀ n, ∀ᵐ ω ∂(μ n : Measure (Ω n)), 0 ≤ α n ω)
    (hcount : ∀ n, ∀ᵐ ω ∂(μ n : Measure (Ω n)), A n ω = N n ω (α n ω))
    (hclock : ∀ R ε : ℝ, 0 < ε → Tendsto (fun n => (μ n : Measure (Ω n)).real
      {ω | ∃ t ∈ Icc 0 R, ε < |N n ω t / a n - t|}) atTop (𝓝 0))
    (hlim : Tendsto (fun n => (μ n).map (fun ω => (Y n ω, α n ω))) atTop (𝓝 ρ)) :
    Tendsto (fun n => (μ n).map (fun ω => (Y n ω, A n ω / a n))) atTop (𝓝 ρ) := by
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (fun n => (hY n).prodMk ((hA n).div_const (a n))) (fun n => (hY n).prodMk (hα n))
    (fun ε hε => ?_) hlim
  have hlimα := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_snd : Continuous (Prod.snd : E × ℝ → ℝ))
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  let ν := (ρ.map (Prod.snd : E × ℝ → ℝ) : Measure ℝ)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ν (Ici (R : ℝ)) < ENNReal.ofReal (b / 2) := by
    have htail := tendsto_measure_iInter_atTop (μ := ν)
      (s := fun R : ℕ => Ici (R : ℝ)) (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr (by exact_mod_cast h)) ⟨0, measure_ne_top _ _⟩
    have hz : (⋂ R : ℕ, Ici (R : ℝ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨R, hR⟩ := exists_nat_gt x
      exact hR.not_ge (mem_iInter.mp hx R)
    rw [hz, measure_empty] at htail
    exact (htail.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hb))).exists
  have htail := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlimα
      (isClosed_Ici (a := (R : ℝ)))).trans_lt hR)
  have hev : ∀ᶠ n in atTop, (μ n : Measure (Ω n)).real {ω | (R : ℝ) < α n ω} < b / 2 := by
    filter_upwards [htail] with n hn
    have he : (((μ n).map (fun ω => (Y n ω, α n ω))).map
        (Prod.snd : E × ℝ → ℝ) : Measure ℝ) (Ici (R : ℝ)) =
        (μ n : Measure (Ω n)) {ω | (R : ℝ) ≤ α n ω} := by
      change (((μ n : Measure (Ω n)).map _).map Prod.snd) _ = _
      rw [Measure.map_map measurable_snd ((hY n).prodMk (hα n))]
      exact Measure.map_apply (hα n) measurableSet_Ici
    rw [he] at hn
    have hsub : {ω | (R : ℝ) < α n ω} ⊆ {ω | (R : ℝ) ≤ α n ω} :=
      fun ω (h : (R : ℝ) < α n ω) => h.le
    exact (measureReal_mono hsub).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hn)
  filter_upwards [hev, (hclock R ε hε).eventually_lt_const (half_pos hb)] with n hn hc
  let B := {ω | ∃ t ∈ Icc 0 (R : ℝ), ε < |N n ω t / a n - t|}
  let C := {ω | (R : ℝ) < α n ω}
  have hsub : ∀ᵐ ω ∂(μ n : Measure (Ω n)),
      ε < dist (Y n ω, A n ω / a n) (Y n ω, α n ω) → ω ∈ C ∪ B := by
    filter_upwards [hα₀ n, hcount n] with ω h₀ hAω hω
    by_cases hRω : (R : ℝ) < α n ω
    · exact Or.inl hRω
    · refine Or.inr ⟨α n ω, ⟨h₀, le_of_not_gt hRω⟩, ?_⟩
      simpa only [Prod.dist_eq, dist_self, lt_max_iff, hε.not_gt, false_or, Real.dist_eq,
        hAω] using hω
  exact ((measureReal_mono_ae hsub).trans (measureReal_union_le C B)).trans_lt
    (by change (μ n : Measure (Ω n)).real C + (μ n : Measure (Ω n)).real B < b; linarith)

private noncomputable abbrev chainHit (L : ℕ) := hittingAfter chainCoord (Iic L) 0

private theorem dist_cadlag_le_of_eval {H d : ℝ} (f g : D H ℝ) (hd : 0 ≤ d)
    (h : ∀ t, dist (f t) (g t) ≤ d) : dist f g ≤ d := by
  by_cases hH : 0 ≤ H
  · let _ : Nonempty (Icc (0 : ℝ) H) := ⟨⟨0, le_rfl, hH⟩⟩
    exact (dist_le_iSup_dist _ _).trans (ciSup_le h)
  · rw [dist_eq_j1Dist]
    simpa [j1Dist, lt_of_not_ge hH] using hd

private theorem untopA_natCast (k : ℕ) : (↑k : WithTop ℕ).untopA = k := by
  have hk : (↑k : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
  exact (WithTop.untopA_eq_untop hk).trans ((WithTop.untop_eq_iff hk).2 rfl)

private theorem stopped_chain_dist_le {K M k N n s : ℕ} {ω : ℕ → ℕ} (hKM : K ≤ M)
    (hk : chainHit M ω = k) (hN : M < N) (hn : 0 < n)
    (hno : ¬highBeforeLow chainCoord K N (fun l => ω (k + l))) :
    dist (stoppedProcess (fun l x => (x l : ℝ) / n) (chainHit K) s ω)
      (stoppedProcess (fun l x => (x l : ℝ) / n) (chainHit M) s ω) ≤ (N : ℝ) / n := by
  have hKk : (k : WithTop ℕ) ≤ chainHit K ω := by
    rw [← hk]
    exact hittingAfter_apply_anti chainCoord 0 ω (Iic_subset_Iic.mpr hKM)
  by_cases hs : s ≤ k
  · have hsk : (s : WithTop ℕ) ≤ k := WithTop.coe_le_coe.mpr hs
    have hMs : (s : WithTop ℕ) ≤ chainHit M ω := hk.symm ▸ hsk
    rw [stoppedProcess_eq_of_le (i := s) (hsk.trans hKk),
      stoppedProcess_eq_of_le (i := s) hMs, dist_self]
    positivity
  have hks : (k : WithTop ℕ) ≤ s := WithTop.coe_le_coe.mpr (Nat.le_of_not_ge hs)
  have hMmem : ω k ≤ M := by
    have hm := hittingAfter_mem_set_of_ne_top
      (u := chainCoord) (s := Iic M) (n := 0) (ω := ω) (hk.trans_ne WithTop.coe_ne_top)
    change ω (chainHit M ω).untopA ≤ M at hm
    rwa [hk, untopA_natCast] at hm
  have hMs : chainHit M ω ≤ (s : WithTop ℕ) := hk.symm ▸ hks
  rw [stoppedProcess_eq_of_ge (i := s) hMs, hk, untopA_natCast]
  have hbound : ω (min (s : WithTop ℕ) (chainHit K ω)).untopA ≤ N := by
    by_cases ht : chainHit K ω ≤ (s : WithTop ℕ)
    · rw [min_eq_right ht]
      exact (show ω (chainHit K ω).untopA ≤ K from
        hittingAfter_mem_set_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top ht)).trans
          (hKM.trans hN.le)
    · rw [min_eq_left (le_of_not_ge ht), untopA_natCast]
      by_contra! hbig
      have hb : ∀ l < k, chainCoord l ω ∉ Iic K := fun l hl =>
        notMem_of_lt_hittingAfter ((WithTop.coe_lt_coe.mpr hl).trans_le hKk) (Nat.zero_le l)
      have hshift := hittingAfter_shift_of_notMem chainCoord (Iic K) k ω hb
      have hsum : k + (s - k) = s := Nat.add_sub_of_le (WithTop.coe_le_coe.mp hks)
      have hbefore : ((s - k : ℕ) : WithTop ℕ) <
          chainHit K (fun l => ω (k + l)) := by
        have hsum' : ((s - k : ℕ) : WithTop ℕ) + (k : WithTop ℕ) = (s : WithTop ℕ) :=
          (WithTop.coe_add (s - k) k).symm.trans
            (congrArg (fun l : ℕ => (l : WithTop ℕ)) ((Nat.add_comm (s - k) k).trans hsum))
        have ht' : (s : WithTop ℕ) < chainHit K (fun l => ω (k + l)) + (k : WithTop ℕ) :=
          (lt_of_not_ge ht).trans_eq hshift
        exact (WithTop.add_lt_add_iff_right (show (k : WithTop ℕ) ≠ ⊤ from
          WithTop.coe_ne_top)).mp (hsum'.trans_lt ht')
      apply hno
      exact (hittingAfter_le_of_mem (u := chainCoord) (s := Ici N) (Nat.zero_le (s - k))
        (ω := fun l => ω (k + l)) (by
          change N ≤ ω (k + (s - k))
          rw [hsum]
          exact hbig.le)).trans_lt hbefore
  rw [Real.dist_eq]
  change |(ω (min (s : WithTop ℕ) (chainHit K ω)).untopA : ℝ) / n - (ω k : ℝ) / n| ≤ _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ : (ω (min (s : WithTop ℕ) (chainHit K ω)).untopA : ℝ) ≤ N := by exact_mod_cast hbound
  have h₂ : (ω k : ℝ) ≤ N := by exact_mod_cast hMmem.trans hN.le
  rw [← sub_div, abs_div, abs_of_pos hn']
  apply (div_le_div_iff_of_pos_right hn').mpr
  have hx₁ : 0 ≤ (ω (min (s : WithTop ℕ) (chainHit K ω)).untopA : ℝ) := by positivity
  have hx₂ : 0 ≤ (ω k : ℝ) := by positivity
  rw [abs_le]
  constructor <;> linarith

/-- Change of absorption level on the pair. Let `X n` be a chain with the canonical law started at
`start n`, sampled at indices `sample n t`, and let `YK n`, `YM n` be its path divided by `n` and
stopped at entrance into `Iic K`, resp. `Iic M`. For `K ≤ M`, if every state in `(K, M]` enters
`Iic K` almost surely and `a n → ∞`, joint convergence at level `M` of the stopped path and the
normalized absorption time implies the same joint convergence at level `K`. The time error is a
restart from the entrance state at level `M`; for `N > M` and `n > 0` the path error is at most
`N / n` outside the event of reaching `Ici N` before `Iic K` after the entrance at `M`. Absorption
times use entrance from time zero, failure `⊤`, and real junk value `0`: if entrance
into `Iic M` fails, so does entrance into `Iic K`, both stopped paths are unstopped and the two
pairs coincide; failure at `K` after entrance at `M` is null by `hlow`. For starts above `M` the
entrance time equals the formula `inf {k ≥ 1; X(k) ≤ L}` of [BertoinKortchemski2016]. For
`H < 0` the path space is a point, and the finitely many `n` with `a n ≤ 0`, as well as the
junk scaling `/ 0` at `n = 0`, do not affect the limits. This is the step `M ↦ K` in the proof
of Theorem 2.5(i) of [BertoinKortchemski2016]. -/
theorem tendsto_probabilityMap_of_absorptionLevel_change
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → ProbabilityMeasure (Ω n))
    {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {H : ℝ} {K M : ℕ} (hKM : K ≤ M)
    {start : ℕ → ℕ} {X : (n : ℕ) → Ω n → ℕ → ℕ} (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, (μ n : Measure (Ω n)).map (X n) = canonicalChainMeasure P (start n))
    {sample : (n : ℕ) → ℝ → Ω n → ℕ} {YK YM : (n : ℕ) → Ω n → D H ℝ}
    (hYK : ∀ n, Measurable (YK n)) (hYM : ∀ n, Measurable (YM n))
    (hevalK : ∀ n ω t, YK n ω t = stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic K) 0) (sample n t.1 ω) (X n ω))
    (hevalM : ∀ n ω t, YM n ω t = stoppedProcess (fun k (x : ℕ → ℕ) => (x k : ℝ) / n)
      (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0) (sample n t.1 ω) (X n ω))
    (ha : Tendsto a atTop atTop)
    (hlow : ∀ j, K < j → j ≤ M → ∀ᵐ x ∂canonicalChainMeasure P j,
      extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K x ≠ ⊤)
    {ρ : ProbabilityMeasure (D H ℝ × ℝ)}
    (hM : Tendsto (fun n => (μ n).map (fun ω => (YM n ω,
      (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) M (X n ω)).toReal / a n)))
      atTop (𝓝 ρ)) :
    Tendsto (fun n => (μ n).map (fun ω => (YK n ω,
      (extendedAbsorptionTime (fun k (x : ℕ → ℕ) => x k) K (X n ω)).toReal / a n)))
      atTop (𝓝 ρ) := by
  have hmeasTime (L n : ℕ) : Measurable (fun ω => (chainAbsorption L (X n ω)).toReal / a n) :=
    (((measurable_chainAbsorption L).comp (hX n)).ennreal_toReal).div_const _
  refine BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability μ
    (fun n => (hYK n).prodMk (hmeasTime K n)) (fun n => (hYM n).prodMk (hmeasTime M n))
    (fun ε hε => ?_) hM
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg, ?_⟩
  intro b hb
  let J := Finset.Icc (K + 1) M
  let d := b / (2 * ((J.card : ℝ) + 1))
  have hd : 0 < d := by positivity
  obtain ⟨R, hR⟩ := (finiteStart_absorptionTime_tight (P := P) hlow).2 d hd
  have hNevent : ∀ᶠ N : ℕ in atTop, M + 1 ≤ N ∧ ∀ j ∈ J,
      (canonicalChainMeasure P j).real {x | highBeforeLow chainCoord K N x} < d := by
    refine (eventually_ge_atTop (M + 1)).and (J.finite_toSet.eventually_all.mpr ?_)
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hf : ∀ᵐ x ∂canonicalChainMeasure P j, chainHit K x ≠ ⊤ := by
      filter_upwards [hlow j (by omega) hj'.2] with x hx
      exact ENat.toENNReal_ne_top.mp hx
    exact (tendsto_chain_crossing_measureReal hf).eventually_lt_const hd
  obtain ⟨N, hNM, hN⟩ := hNevent.exists
  let B : Set (ℕ → ℕ) := {x | (R : ℝ≥0∞) < chainAbsorption K x} ∪
    {x | highBeforeLow chainCoord K N x}
  have hB : MeasurableSet B := ((measurable_chainAbsorption K) measurableSet_Ioi).union
    (measurableSet_chain_crossing K N)
  let Q (j : ℕ) := ⋃ k, entranceAt M k j ∩ (fun (ω : ℕ → ℕ) n => ω (k + n)) ⁻¹' B
  have hQ (j : ℕ) : MeasurableSet (Q j) := by
    apply MeasurableSet.iUnion
    intro k
    apply MeasurableSet.inter
    · exact (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _
        ((isStoppingTime_chain_hit (B := Iic M)).measurableSet_eq k |>.inter
          ((stronglyAdapted_chain k).measurable (MeasurableSet.singleton j)))
    · exact hB.preimage (Measurable.of_eval fun l => measurable_pi_apply (k + l))
  let U := ⋃ j ∈ J, Q j
  have hU : MeasurableSet U := J.measurableSet_biUnion fun j _ => hQ j
  have hprob (i : ℕ) : (canonicalChainMeasure P i).real U < b := by
    calc
      _ ≤ ∑ j ∈ J, (canonicalChainMeasure P i).real (Q j) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ j ∈ J, (2 * d) := Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_Icc.mp hj
        exact (measureReal_restart_at_state_le i M j hB).trans
          ((measureReal_union_le _ _).trans (by
            have h₁ := hR j (by omega) hj'.2
            have h₂ := hN j hj
            linarith))
      _ = (J.card : ℝ) * (2 * d) := by simp [nsmul_eq_mul]
      _ < b := by
        dsimp [d]
        have hJ : 0 < 2 * ((J.card : ℝ) + 1) := by positivity
        rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hJ]
        nlinarith
  have hnLarge : ∀ᶠ n : ℕ in atTop, max 1 ((N : ℝ) / ε) ≤ (n : ℝ) :=
    tendsto_atTop.mp tendsto_natCast_atTop_atTop _
  have haLarge : ∀ᶠ n in atTop, max 1 ((R : ℝ) / ε) ≤ a n := tendsto_atTop.mp ha _
  filter_upwards [hnLarge, haLarge] with n hn ha'
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hn)
  have ha₀ : 0 < a n := zero_lt_one.trans_le ((le_max_left _ _).trans ha')
  have hnN : (N : ℝ) / n ≤ ε := by
    have hn' := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hn)
    exact (div_le_iff₀ hn₀).mpr (by linarith)
  have haR : (R : ℝ) / a n ≤ ε := by
    have ha'' := (div_le_iff₀ hε).mp ((le_max_right _ _).trans ha')
    exact (div_le_iff₀ ha₀).mpr (by linarith)
  refine (measureReal_mono (s₂ := X n ⁻¹' U) ?_).trans_lt ?_
  · intro ω hω
    by_contra hωU
    let x := X n ω
    change x ∉ U at hωU
    have hKM' : chainHit M x ≤ chainHit K x :=
      hittingAfter_apply_anti chainCoord 0 x (Iic_subset_Iic.mpr hKM)
    have heq (hh : chainHit K x = chainHit M x) :
        YK n ω = YM n ω ∧ chainAbsorption K x = chainAbsorption M x := by
      constructor
      · ext t
        rw [hevalK, hevalM]
        change stoppedProcess _ (chainHit K) _ x = stoppedProcess _ (chainHit M) _ x
        simp only [stoppedProcess, hh]
      · exact congrArg ENat.toENNReal hh
    have hsame (hh : chainHit K x = chainHit M x) : False := by
      obtain ⟨hy, ht⟩ := heq hh
      change ε < dist (YK n ω, (chainAbsorption K x).toReal / a n)
        (YM n ω, (chainAbsorption M x).toReal / a n) at hω
      rw [hy, ht, dist_self] at hω
      exact hε.not_gt hω
    by_cases htop : chainHit M x = ⊤
    · have hKtop : chainHit K x = ⊤ := top_unique (htop ▸ hKM')
      exact hsame (hKtop.trans htop.symm)
    obtain ⟨k, hk'⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk : chainHit M x = k := hk'.symm
    have hxM : x k ≤ M := by
      have hm := hittingAfter_mem_set_of_ne_top
        (u := chainCoord) (s := Iic M) (n := 0) (ω := x) htop
      change x (chainHit M x).untopA ≤ M at hm
      rwa [hk, untopA_natCast] at hm
    by_cases hxK : x k ≤ K
    · have hhit := hittingAfter_le_of_mem (u := chainCoord) (s := Iic K) (ω := x)
        (Nat.zero_le k) hxK
      exact hsame (le_antisymm (hhit.trans_eq hk.symm) hKM')
    let z : ℕ → ℕ := fun l => x (k + l)
    have hz : z ∉ B := fun hbz => hωU (mem_iUnion₂.mpr
      ⟨x k, Finset.mem_Icc.mpr ⟨by omega, hxM⟩, mem_iUnion.mpr ⟨k, ⟨hk, rfl⟩, hbz⟩⟩)
    have htime : chainAbsorption K z ≤ (R : ℝ≥0∞) :=
      le_of_not_gt fun h => hz (Or.inl h)
    have hshift : chainAbsorption K x = (k : ℝ≥0∞) + chainAbsorption K z := by
      apply chainAbsorption_shift
      intro l hl
      have hkl : (l : WithTop ℕ) < chainHit M x := hk.symm ▸ WithTop.coe_lt_coe.mpr hl
      exact lt_of_not_ge fun hh => notMem_of_lt_hittingAfter hkl (Nat.zero_le _) (hh.trans hKM)
    have hclock : dist ((chainAbsorption K x).toReal / a n)
        ((chainAbsorption M x).toReal / a n) ≤ ε := by
      have hMtime : chainAbsorption M x = (k : ℝ≥0∞) := by
        exact (congrArg (fun m : WithTop ℕ => ENat.toENNReal m) hk).trans (ENat.toENNReal_coe k)
      have hf := ne_top_of_le_ne_top (ENNReal.natCast_ne_top R) htime
      rw [hshift, hMtime, ENNReal.toReal_add (ENNReal.natCast_ne_top k) hf, Real.dist_eq,
        ← sub_div, add_sub_cancel_left, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ha₀.le)]
      exact (div_le_div_of_nonneg_right (by
        simpa only [ENNReal.toReal_natCast] using
          ENNReal.toReal_mono (ENNReal.natCast_ne_top R) htime)
        ha₀.le).trans haR
    have hpath : dist (YK n ω) (YM n ω) ≤ ε := by
      apply dist_cadlag_le_of_eval _ _ hε.le
      intro t
      rw [hevalK, hevalM]
      exact (stopped_chain_dist_le hKM hk (by omega)
        (by exact_mod_cast hn₀) (fun hh => hz (Or.inr hh))).trans hnN
    exact hω.not_ge (show dist _ _ ≤ ε from by rw [Prod.dist_eq]; exact max_le hpath hclock)
  · rw [measureReal_def, ← Measure.map_apply (hX n) hU, hlaw n]
    exact hprob (start n)

end BGW.Probability.TimeChange
