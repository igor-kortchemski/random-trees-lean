/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Probability.Martingale.Basic

import all BGW.Probability.JumpHoldAuxPath
import all BGW.Probability.JumpHoldAuxClock
import all BGW.Probability.JumpHoldAuxChain
import all BGW.Probability.JumpHoldAuxTest
import all BGW.Probability.JumpHoldAuxStopping
import all BGW.Probability.JumpHoldAuxCount
import all BGW.Probability.JumpHoldAuxTrace
import all BGW.Probability.JumpHoldAuxWindow
import all BGW.Probability.JumpHoldAuxSigned
import all BGW.Probability.JumpHoldAuxTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularized jump-and-hold processes and compensation

The canonical source is a `Kernel.trajMeasure` jump chain on `WithTop ℝ`, independent unit
exponential clocks, and state-dependent holding rates. The minimal path holds each chain value
until its scaled clock rings; positive clocks at zero rate give absorption, and jump accumulation
gives the cemetery value `⊤`. The generic construction is applied to [BertoinKortchemski2016] in
[BertoinKortchemski2016], §3.1.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.JumpHold

/-- Canonical trajectory law with one-step kernel `κ`. -/
noncomputable def canonicalChainLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : WithTop ℝ) : Measure (ℕ → WithTop ℝ) := by
  letI := hκ
  exact Kernel.trajMeasure (Measure.dirac x) (fun n =>
    κ.comap (fun u : Π _i : Finset.Iic n, WithTop ℝ => u ⟨n, by simp⟩)
      (measurable_pi_apply _))

/-- The canonical jump-chain trajectory law is a probability measure. -/
theorem isProbabilityMeasure_canonicalChainLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : WithTop ℝ) : IsProbabilityMeasure (canonicalChainLaw κ hκ x) := by
  let _ := hκ
  unfold canonicalChainLaw
  infer_instance

/-- Independent unit-rate exponential holding clocks. -/
noncomputable def unitExponentialLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- The independent exponential clock law is a probability measure. -/
theorem isProbabilityMeasure_unitExponentialLaw :
    IsProbabilityMeasure unitExponentialLaw := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    fun _ => isProbabilityMeasure_expMeasure zero_lt_one
  unfold unitExponentialLaw
  infer_instance

/-- Canonical product law of the jump chain and independent clocks. -/
noncomputable def sourceLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : ℝ) : Measure ((ℕ → WithTop ℝ) × (ℕ → ℝ)) :=
  (canonicalChainLaw κ hκ (x : WithTop ℝ)).prod unitExponentialLaw

/-- The canonical chain-and-clock source is a probability measure. -/
theorem isProbabilityMeasure_sourceLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : ℝ) : IsProbabilityMeasure (sourceLaw κ hκ x) := by
  let _ := isProbabilityMeasure_canonicalChainLaw κ hκ (x : WithTop ℝ)
  let _ := isProbabilityMeasure_unitExponentialLaw
  unfold sourceLaw
  infer_instance

/-- Accumulated holding time before jump `k`. A strictly positive clock at zero rate gives `⊤`;
zero clocks give `0 / 0 = 0`, and `ENNReal.ofReal` clips negative clocks. A rate of `⊤` gives a
zero holding increment. In the process theorems, the lower-half-line bound rules out this rate at
finite states. -/
noncomputable def jumpTime (z : ℕ → WithTop ℝ) (q : WithTop ℝ → ℝ≥0∞)
    (hold : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, ENNReal.ofReal (hold i) / q (z i)

/-- Pre-regularized jump-and-hold value. Jump accumulation itself gives `⊤`; negative times are
clipped by `ENNReal.ofReal`, and zero rates require the positive-clock guard in `jumpTime`.
Arbitrary inputs can yield irregular paths, which the process construction regularizes almost
surely. -/
noncomputable def minimalPathValue (z : ℕ → WithTop ℝ) (q : WithTop ℝ → ℝ≥0∞)
    (hold : ℕ → ℝ) (t : ℝ) : WithTop ℝ := by
  classical
  exact if h : ∃ k, ENNReal.ofReal t < jumpTime z q hold (k + 1) then
    z (Nat.find h)
  else ⊤

/-- Measurable càdlàg paths on a bounded horizon, absorbed at the cemetery. If `T < 0`, the time
index `Set.Icc 0 T` is empty. -/
abbrev AbsorbedPath (T : ℝ) :=
  {p : Set.Icc (0 : ℝ) T → WithTop ℝ // IsCadlag p ∧
    ∀ s t, p s = ⊤ → s ≤ t → p t = ⊤}

/-- Raw, unaugmented coordinate filtration on absorbed cemetery paths. -/
noncomputable def filtration (T : ℝ) :
    Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (AbsorbedPath T)) where
  seq t := ⨆ s ≤ t, MeasurableSpace.comap (fun p : AbsorbedPath T => p.1 s) inferInstance
  mono' _ _ hst := biSup_mono fun _ hs => hs.trans hst
  le' _ := iSup₂_le fun s _ =>
    ((measurable_pi_apply s).comp measurable_subtype_coe).comap_le

/-- Clamp a real time to a nonnegative bounded horizon. This is the identity on `[0,T]` and agrees
propositionally with `Set.projIcc 0 T T.coe_nonneg` by commutation of `min`. -/
def timeClamp (T : ℝ≥0) (t : ℝ) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨max 0 (min t T), le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩

/-- The origin of a nonnegative bounded horizon, propositionally equal to `timeClamp T 0`. -/
def zeroTime (T : ℝ≥0) : Set.Icc (0 : ℝ) (T : ℝ) :=
  ⟨0, le_rfl, T.coe_nonneg⟩

/-- Extend a real test function by zero at the cemetery, so `extend f ⊤ = 0`. -/
def extend (f : ℝ → ℝ) (z : WithTop ℝ) : ℝ := z.recTopCoe 0 f

/-- Bounded continuous compactly supported tests for the compensation formula. -/
def IsCompensatedTest (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Continuous compactly supported functions are compensated tests; compact support supplies the
explicit norm bound. -/
theorem IsCompensatedTest.of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : IsCompensatedTest f := by
  exact ⟨hf, hfc, hf.bounded_above_of_compact_support hfc⟩

/-- Jump generator at finite states, extended by zero at the cemetery. Totalized `q.toReal` is zero
when `q = ⊤`, and the Bochner row integral is zero for a nonintegrable test. The finite-state rate
bound and bounded measurable tests in the theorems exclude these unintended interpretations. -/
noncomputable def generator (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (q : WithTop ℝ → ℝ≥0∞) (f : ℝ → ℝ) (z : WithTop ℝ) : ℝ :=
  z.recTopCoe 0 fun x : ℝ =>
    (q (x : WithTop ℝ)).toReal * ((∫ y, extend f y ∂κ (x : WithTop ℝ)) - f x)

/-- Totalized `Measure.map` of the canonical source through a path map. It is the genuine
pushforward under a.e. measurability, in particular `hF`; otherwise this nonzero source yields
Mathlib's arbitrary Dirac fallback. -/
noncomputable def pathLaw (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκ : IsMarkovKernel κ) (x : ℝ) {T : ℝ≥0}
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ)) :
    Measure (AbsorbedPath (T : ℝ)) :=
  (sourceLaw κ hκ x).map F

/-- The totalized path law is a probability measure, without any measurability premise. -/
theorem isProbabilityMeasure_pathLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : ℝ) {T : ℝ≥0}
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ)) :
    IsProbabilityMeasure (pathLaw κ hκ x F) := by
  let _ := isProbabilityMeasure_sourceLaw κ hκ x
  unfold pathLaw
  infer_instance

/-- Compensated test-function process on its bounded path carrier. Its restricted-time Bochner
integral is zero on paths where the generator is not integrable. Under the regularization premises,
`integrable_generator` and Fubini give the intended integrable interpretation almost everywhere. -/
noncomputable def compensated (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (q : WithTop ℝ → ℝ≥0∞) (f : ℝ → ℝ) {T : ℝ≥0}
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (p : AbsorbedPath (T : ℝ)) : ℝ :=
  extend f (p.1 t) - extend f (p.1 (zeroTime T)) -
    ∫ r in Icc 0 t.1, generator κ q f (p.1 (timeClamp T r))

/-- Construct a measurable absorbed càdlàg regularization with simultaneous almost-sure holding
evaluation at all times. No nonexplosion premise is made. -/
theorem exists_regularized_jumpHold
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [hκ : IsMarkovKernel κ]
    (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0) :
    ∃ F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ),
      Measurable F ∧
      ∀ᵐ w ∂sourceLaw κ hκ x,
        ∀ t, (F w).1 t = minimalPathValue w.1 q w.2 t.1 := by
  classical
  let W := (ℕ → WithTop ℝ) × (ℕ → ℝ)
  let J (w : W) := jumpTime w.1 q w.2
  let Z (n : ℕ) (w : W) := w.1 n
  have hZ (n : ℕ) : Measurable (Z n) := (measurable_pi_apply n).comp measurable_fst
  have hJ (k : ℕ) : Measurable (fun w => J w k) := by
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal.div (hq.comp (hZ i))
  let G : Set W := {w | (∀ n, Z n w < ⊤) ∧
    ((∃ M : ℕ, ∀ k, J w k ≤ M) →
      ∀ b : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((b : ℝ) : WithTop ℝ) < Z n w)}
  have hmG : MeasurableSet G := by
    apply measurableSet_setOfPred.mpr
    apply Measurable.and
    · exact Measurable.forall fun n => measurableSet_setOfPred.mp
        (measurableSet_lt (hZ n) (measurable_const (a := (⊤ : WithTop ℝ))))
    · apply Measurable.imp
      · exact Measurable.exists fun M : ℕ => Measurable.forall fun k =>
          measurableSet_setOfPred.mp (measurableSet_le (hJ k) measurable_const)
      · refine Measurable.forall fun b : ℕ => Measurable.exists fun N : ℕ =>
          Measurable.forall fun n : ℕ =>
            (measurable_const (a := N ≤ n)).imp (measurableSet_setOfPred.mp ?_)
        exact measurableSet_lt (measurable_const (a := ((b : ℝ) : WithTop ℝ))) (hZ n)
  have hchain : ∀ᵐ z ∂canonicalChainLaw κ hκ (x : WithTop ℝ), ∀ n, z n < ⊤ := by
    apply ae_all_chainStates κ (x : WithTop ℝ) (S := Iio ⊤) measurableSet_Iio
      (WithTop.coe_lt_top x)
    intro y hy
    obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_Iio.mp hy))
    rw [show Iio (⊤ : WithTop ℝ) = ({⊤} : Set (WithTop ℝ))ᶜ by
      ext u
      simp [lt_top_iff_ne_top]]
    exact mem_ae_iff.mpr (by simpa using hfinite v)
  have hG : ∀ᵐ w ∂sourceLaw κ hκ x, w ∈ G := by
    let _ := isProbabilityMeasure_unitExponentialLaw
    apply (Measure.ae_prod_iff_ae_ae hmG).mpr
    filter_upwards [hchain] with z hz
    have he (b : ℕ) : ∀ᵐ h ∂unitExponentialLaw,
        (∑' i, ENNReal.ofReal (h i) / q (z i)) ≠ ⊤ →
          ∀ᶠ n in atTop, ((b : ℝ) : WithTop ℝ) < z n := by
      obtain ⟨C, hC⟩ := hbounded b
      apply ae_escape_of_finiteHoldingSum z (fun i => q (z i)) b
      intro n hn
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hz n))
      rw [← hy] at hn ⊢
      exact hC _ (WithTop.coe_le_coe.mp hn)
    filter_upwards [ae_all_iff.mpr he] with h hh
    refine ⟨hz, ?_⟩
    rintro ⟨M, hM⟩ b
    apply eventually_atTop.mp (hh b ?_)
    apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hM
  let p (w : W) (t : Set.Icc (0 : ℝ) (T : ℝ)) := minimalPathValue w.1 q w.2 t.1
  have hp (t : Set.Icc (0 : ℝ) (T : ℝ)) : Measurable (fun w => p w t) := by
    let A : Set W := {w | ∃ k, ENNReal.ofReal (t : ℝ) < J w (k + 1)}
    have hm (k : ℕ) : MeasurableSet {w : W | ENNReal.ofReal (t : ℝ) < J w (k + 1)} :=
      measurableSet_lt measurable_const (hJ _)
    have hmA : MeasurableSet A := by
      simpa only [A, Set.ofPred_exists] using MeasurableSet.iUnion hm
    have hfind : Measurable (fun w : A => Z (Nat.find w.2) w) :=
      Measurable.find (fun k => (hZ k).comp measurable_subtype_coe)
        (fun k => measurable_subtype_coe (hm k)) Subtype.property
    exact hfind.dite measurable_const hmA
  have hregular (w : G) : IsCadlag (p w) ∧
      ∀ s t, p w s = ⊤ → s ≤ t → p w t = ⊤ := by
    constructor
    · apply cadlag_holdingIntervals (Z · w) (J w) (by simp [J, jumpTime])
      · exact monotone_nat_of_le_succ fun k => by simp [J, jumpTime, Finset.sum_range_succ]
      · intro h
        apply (WithTop.tendsto_nhds_top_iff _).mpr
        intro b
        obtain ⟨m, hm⟩ := exists_nat_ge b
        exact (eventually_atTop.mpr (w.2.2 h m)).mono fun _ hn =>
          (WithTop.coe_le_coe.mpr hm).trans_lt hn
    · intro s t hs hst
      unfold p minimalPathValue at hs ⊢
      split at hs
      · exact ((w.2.1 _).ne hs).elim
      · rename_i h
        apply dite_eq_right
        rintro ⟨k, hk⟩
        exact h ⟨k, (ENNReal.ofReal_le_ofReal hst).trans_lt hk⟩
  let pG (w : G) : AbsorbedPath (T : ℝ) := ⟨p w, hregular w⟩
  let F (w : W) : AbsorbedPath (T : ℝ) :=
    if hw : w ∈ G then pG ⟨w, hw⟩ else
      ⟨fun _ => ⊤, IsCadlag.const, fun _ _ _ _ => rfl⟩
  refine ⟨F, ?_, ?_⟩
  · have hm : Measurable pG :=
      (Measurable.of_eval fun t => (hp t).comp measurable_subtype_coe).subtype_mk
    exact hm.dite measurable_const hmG
  · filter_upwards [hG] with w hw
    intro t
    exact congrArg (fun p : AbsorbedPath (T : ℝ) => p.1 t)
      (show F w = pG ⟨w, hw⟩ by exact dite_eq_left (show w ∈ G from hw))

/-- Joint time-and-path integrability of the jump generator along any supplied regularization.
The regularization premises are used by the proof to identify the canonical law. -/
theorem integrable_generator (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    [hκ : IsMarkovKernel κ] (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂sourceLaw κ hκ x,
      ∀ t, (F w).1 t = minimalPathValue w.1 q w.2 t.1)
    (f : ℝ → ℝ) (hf : IsCompensatedTest f) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Integrable (fun w : ℝ × AbsorbedPath (T : ℝ) =>
      generator κ q f (w.2.1 (timeClamp T w.1)))
      ((volume.restrict (Icc 0 t.1)).prod (pathLaw κ hκ x F)) := by
  classical
  let Q := sourceLaw κ hκ x
  let ν := volume.restrict (Icc 0 t.1)
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_sourceLaw κ hκ x
  let _ : IsProbabilityMeasure (canonicalChainLaw κ hκ (x : WithTop ℝ)) :=
    isProbabilityMeasure_canonicalChainLaw κ hκ x
  let _ : IsProbabilityMeasure unitExponentialLaw := isProbabilityMeasure_unitExponentialLaw
  let W := (ℕ → WithTop ℝ) × (ℕ → ℝ)
  let E := WithTop ℝ
  let ρ (z : E) := if z = ⊤ then 0 else q z
  have hρ : Measurable ρ :=
    measurable_const.piecewise (measurableSet_singleton ⊤) hq
  have hρcoe (y : ℝ) : ρ (y : WithTop ℝ) = q y :=
    ite_eq_right WithTop.coe_ne_top
  have hρf (z : E) : ρ z ≠ ⊤ := by
    induction z using WithTop.recTopCoe with
    | top => simp [ρ]
    | coe y =>
      obtain ⟨C, hC⟩ := hbounded y
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hρcoe y ▸ hC y le_rfl)
  obtain ⟨b, hb⟩ := hf.2.1.bddAbove
  obtain ⟨C, hC⟩ := hbounded b
  obtain ⟨K, hK⟩ := hf.2.2
  let V (z : E) : ℝ≥0∞ := (Iic (b : E)).indicator (fun _ => 1) z
  have hV : Measurable V := measurable_const.indicator measurableSet_Iic
  have hv (z : E) : V z ≤ 1 := by
    by_cases hz : z ∈ Iic (b : E) <;> simp [V, hz]
  have hcap (z : E) : ρ z * V z ≤ C := by
    induction z using WithTop.recTopCoe with
    | top => simp [ρ]
    | coe y =>
      by_cases hy : y ≤ b
      · simpa [V, hρcoe, hy] using hC y hy
      · simp [V, hy]
  let J (w : W) := jumpTime w.1 ρ w.2
  have hJ (n : ℕ) : Measurable (fun w => J w n) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal.div
        (hρ.comp ((measurable_pi_apply i).comp measurable_fst))
  have hmono (w : W) : Monotone (J w) :=
    monotone_nat_of_le_succ fun n => by simp [J, jumpTime, Finset.sum_range_succ]
  let X (r : ℝ) (w : W) := minimalPathValue w.1 ρ w.2 r
  let jump (n : ℕ) (w : W) := J w (n + 1) ≤ ENNReal.ofReal t.1
  have hJump (n : ℕ) : MeasurableSet {w | jump n w} :=
    measurableSet_le (hJ (n + 1)) measurable_const
  let count (g : E × E → ℝ≥0∞) (n : ℕ) (w : W) :=
    if jump n w then g (w.1 n, w.1 (n + 1)) else 0
  have hcount {g : E × E → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
      Measurable (count g n) :=
    (hg.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_pi_apply (n + 1)).comp measurable_fst))).ite (hJump n) measurable_const
  let avg (g : E × E → ℝ≥0∞) (z : E) := ∫⁻ y, g (z, y) ∂κ z
  let occ (g : E × E → ℝ≥0∞) (r : ℝ) (w : W) := ρ (X r w) * avg g (X r w)
  have hOcc {g : E × E → ℝ≥0∞} (hg : Measurable g) :
      (∫⁻ w, ∫⁻ r, occ g r w ∂ν ∂Q) = ∫⁻ w, ∑' n, count g n w ∂Q := by
    let H (n : ℕ) (w : W) (r : ℝ) :=
      if J w n ≤ ENNReal.ofReal r ∧ ENNReal.ofReal r < J w (n + 1)
      then ρ (w.1 n) * avg g (w.1 n) else 0
    have hm (n : ℕ) : Measurable (Function.uncurry (H n)) := by
      dsimp only [Function.uncurry, H]
      let z (w : W × ℝ) := w.1.1 n
      have hz : Measurable z :=
        (measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)
      exact (hρ.comp hz |>.mul (hg.lintegral_kernel_prod_right'.comp hz)).ite
        ((measurableSet_le ((hJ n).comp measurable_fst) measurable_snd.ennreal_ofReal).inter
          (measurableSet_lt measurable_snd.ennreal_ofReal
            ((hJ (n + 1)).comp measurable_fst))) measurable_const
    have hx (w : W) (r : ℝ) : occ g r w = ∑' n, H n w r := by
      by_cases he : ∃ n, ENNReal.ofReal r < J w (n + 1)
      · let n := Nat.find he
        have hl : J w n ≤ ENNReal.ofReal r :=
          prev_holdTime_le (by simp [J, jumpTime]) he
        have hr : ENNReal.ofReal r < J w (n + 1) := Nat.find_spec he
        rw [tsum_eq_single n]
        · simp [occ, X, minimalPathValue, J, he, H, n, hl, hr]
        · intro k hk
          by_cases hkn : k < n
          · have hu := (hmono w (by omega : k + 1 ≤ n)).trans hl
            simp [H, not_lt_of_ge hu]
          · have hu := hr.trans_le (hmono w (by omega : n + 1 ≤ k))
            simp [H, not_le_of_gt hu]
      · have hle (n : ℕ) : ¬ ENNReal.ofReal r < J w (n + 1) := fun h => he ⟨n, h⟩
        simp [occ, X, minimalPathValue, J, H, hle, ρ]
    calc
      _ = ∫⁻ w, ∑' n, ∫⁻ r, H n w r ∂ν ∂Q := by
        apply lintegral_congr
        intro w
        simp_rw [hx w]
        exact lintegral_tsum fun n => ((hm n).comp measurable_prodMk_left).aemeasurable
      _ = ∑' n, ∫⁻ w, ∫⁻ r, H n w r ∂ν ∂Q :=
        lintegral_tsum fun n => ((hm n).lintegral_prod_right').aemeasurable
      _ = ∑' n, ∫⁻ w, count g n w ∂Q := by
        congr 1
        funext n
        exact (lintegral_markedJump_eq κ (x : WithTop ℝ) n ρ hρ hρf t.2.1 hg).symm
      _ = _ := (lintegral_tsum fun n => (hcount hg n).aemeasurable).symm
  let g₀ (z : E × E) := V z.1
  let g₁ (z : E × E) := V z.2
  have hg₀ : Measurable g₀ := hV.comp measurable_fst
  have hg₁ : Measurable g₁ := hV.comp measurable_snd
  have hAvg₀ (z : E) : avg g₀ z = V z := by simp [avg, g₀]
  have hν : ν univ ≠ ⊤ := by
    simp [ν, Real.volume_Icc]
  have hdep : (∫⁻ w, ∑' n, count g₀ n w ∂Q) ≤ (C : ℝ≥0∞) * ν univ := by
    rw [← hOcc hg₀]
    calc
      _ ≤ ∫⁻ _ : W, (C : ℝ≥0∞) * ν univ ∂Q := by
        apply lintegral_mono
        intro w
        rw [← lintegral_const (μ := ν) (C : ℝ≥0∞)]
        exact lintegral_mono fun r => by simpa only [occ, hAvg₀] using hcap (X r w)
      _ = (C : ℝ≥0∞) * ν univ := by
        rw [lintegral_const, show Q univ = 1 from measure_univ, mul_one]
  have harr : (∫⁻ w, ∑' n, count g₁ n w ∂Q) ≤ (C : ℝ≥0∞) * ν univ + 1 := by
    calc
      _ ≤ ∫⁻ w, (∑' n, count g₀ n w) + 1 ∂Q := by
        apply lintegral_mono
        intro w
        exact tsum_arrivals_le_departures
          (fun _ _ h hn => (hmono w (Nat.succ_le_succ h)).trans hn) (fun n => V (w.1 n))
          (fun n => hv (w.1 n))
      _ = (∫⁻ w, ∑' n, count g₀ n w ∂Q) + 1 := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ _ := add_le_add hdep le_rfl
  have hgcont : Continuous (extend f) := continuous_recTopCoe_zero hf.1 hf.2.1
  have hmGen : Measurable (generator κ q f) := by
    have hrow : Measurable (fun z => ∫ y, extend f y ∂κ z) :=
      (hgcont.measurable.stronglyMeasurable.integral_kernel).measurable
    have he : generator κ q f = ({⊤} : Set E).piecewise (fun _ => 0)
        (fun z => (q z).toReal * ((∫ y, extend f y ∂κ z) - extend f z)) := by
      funext z
      induction z using WithTop.recTopCoe with
      | top => simp [generator]
      | coe y =>
        have hn : (y : WithTop ℝ) ∉ ({⊤} : Set (WithTop ℝ)) :=
          fun h => WithTop.coe_ne_top (mem_singleton_iff.mp h)
        rw [Set.piecewise_eq_of_notMem _ _ _ hn]
        rfl
    rw [he]
    exact measurable_const.piecewise (measurableSet_singleton _)
      (hq.ennreal_toReal.mul (hrow.sub hgcont.measurable))
  have hEn (z : E) : ‖extend f z‖ₑ ≤ ENNReal.ofReal K * V z := by
    induction z using WithTop.recTopCoe with
    | top => simp [extend]
    | coe y =>
      by_cases hy : y ≤ b
      · calc
          ‖extend f (y : WithTop ℝ)‖ₑ = ENNReal.ofReal ‖f y‖ := (ofReal_norm (f y)).symm
          _ ≤ _ := by simpa [V, hy] using ENNReal.ofReal_le_ofReal (hK y)
      · have hz := image_eq_zero_of_notMem_tsupport (fun hs => hy (hb hs))
        simp [extend, hz]
  have hGenBound (z : E) :
      ‖generator κ q f z‖ₑ ≤ ENNReal.ofReal K * (ρ z * V z + ρ z * avg g₁ z) := by
    induction z using WithTop.recTopCoe with
    | top => simp [generator]
    | coe y =>
      let z : E := (y : WithTop ℝ)
      have hρy : ρ z = q z := hρcoe y
      have hrow : ‖∫ u, extend f u ∂κ z‖ₑ ≤ ENNReal.ofReal K * avg g₁ z := by
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        change _ ≤ ENNReal.ofReal K * ∫⁻ u, V u ∂κ z
        rw [← lintegral_const_mul _ hV]
        exact lintegral_mono hEn
      change ‖(q z).toReal * ((∫ u, extend f u ∂κ z) - extend f z)‖ₑ ≤ _
      rw [← hρy, enorm_mul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hρf z)]
      calc
        _ ≤ ρ z * (ENNReal.ofReal K * avg g₁ z + ENNReal.ofReal K * V z) :=
          mul_le_mul' le_rfl (enorm_sub_le.trans (add_le_add hrow (hEn z)))
        _ = _ := by simp only [mul_add]; ac_rfl
  have hcover : ∀ᵐ w ∂Q, ∀ r, minimalPathValue w.1 q w.2 r = X r w := by
    have hchain : ∀ᵐ z ∂canonicalChainLaw κ hκ x, ∀ n, z n < ⊤ := by
      apply ae_all_chainStates κ (x : WithTop ℝ) (S := Iio ⊤) measurableSet_Iio
        (WithTop.coe_lt_top x)
      intro z hz
      obtain ⟨y, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_Iio.mp hz))
      have he : Iio (⊤ : E) = ({⊤} : Set E)ᶜ := by
        ext u
        change u < ⊤ ↔ u ≠ ⊤
        exact lt_top_iff_ne_top
      exact mem_ae_iff.mpr (by simpa [he] using hfinite y)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := unitExponentialLaw)).ae hchain]
      with w hw r
    have hj : jumpTime w.1 q w.2 = jumpTime w.1 ρ w.2 := by
      funext k
      unfold jumpTime
      exact Finset.sum_congr rfl fun i _ => by simp [ρ, (hw i).ne]
    simp [minimalPathValue, X, hj]
  have hclamp : Measurable (timeClamp T) :=
    (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
  have hPathEval : Measurable (fun w : ℝ × AbsorbedPath (T : ℝ) => w.2.1 (timeClamp T w.1)) :=
    measurable_sample_withTop (X := fun s (w : ℝ × AbsorbedPath (T : ℝ)) => w.2.1 s)
      T.coe_nonneg (hclamp.comp measurable_fst)
      (fun s => ((measurable_pi_apply s).comp measurable_subtype_coe).comp measurable_snd)
      (fun w => w.2.2.1.isRightContinuous)
  refine ⟨(hmGen.comp hPathEval).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  have hmap : ν.prod (pathLaw κ hκ x F) = (ν.prod Q).map (Prod.map id F) := by
    simpa only [Measure.map_id, pathLaw, Q] using Measure.map_prod_map ν Q measurable_id hF
  have hm : Measurable (fun w : ℝ × AbsorbedPath (T : ℝ) =>
      ‖generator κ q f (w.2.1 (timeClamp T w.1))‖ₑ) := (hmGen.comp hPathEval).enorm
  rw [hmap, lintegral_map hm (measurable_id.prodMap hF)]
  have hEq : ∀ᵐ w ∂ν.prod Q, (F w.2).1 (timeClamp T w.1) = X w.1 w.2 := by
    have hv' := (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hFeval
    have hc' := (Measure.quasiMeasurePreserving_snd (μ := ν)).ae hcover
    have hr' := (Measure.quasiMeasurePreserving_fst (ν := Q)).ae (ae_restrict_mem measurableSet_Icc
      (μ := volume) (s := Icc 0 t.1))
    filter_upwards [hv', hc', hr'] with w hw hc hr
    have hrt : (timeClamp T w.1).1 = w.1 := by
      simp [timeClamp, min_eq_left (hr.2.trans t.2.2), max_eq_right hr.1]
    rw [hw (timeClamp T w.1), hrt, hc w.1]
  have hOcc₀ (w : ℝ × W) : occ g₀ w.1 w.2 = ρ (X w.1 w.2) * V (X w.1 w.2) := by
    simp only [occ, hAvg₀]
  have hmOcc (g : E × E → ℝ≥0∞) (hg : Measurable g) :
      AEMeasurable (fun w : ℝ × W => occ g w.1 w.2) (ν.prod Q) := by
    have hm : Measurable (fun w : ℝ × W => ρ ((F w.2).1 (timeClamp T w.1)) *
        avg g ((F w.2).1 (timeClamp T w.1))) :=
      (hρ.mul hg.lintegral_kernel_prod_right').comp
        (hPathEval.comp (measurable_id.prodMap hF))
    refine hm.aemeasurable.congr ?_
    filter_upwards [hEq] with w hw
    exact congrArg (fun z => ρ z * avg g z) hw
  have hfin₀ : (∫⁻ w : ℝ × W, occ g₀ w.1 w.2 ∂ν.prod Q) < ⊤ := by
    rw [lintegral_prod_symm _ (hmOcc _ hg₀), hOcc hg₀]
    exact hdep.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hν.lt_top)
  have hfin₁ : (∫⁻ w : ℝ × W, occ g₁ w.1 w.2 ∂ν.prod Q) < ⊤ := by
    rw [lintegral_prod_symm _ (hmOcc _ hg₁), hOcc hg₁]
    exact harr.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hν.lt_top, ENNReal.one_lt_top⟩)
  refine (lintegral_mono_ae (g := fun w => ENNReal.ofReal K *
    (occ g₀ w.1 w.2 + occ g₁ w.1 w.2)) ?_).trans_lt ?_
  · filter_upwards [hEq] with w hw
    change ‖generator κ q f ((F w.2).1 (timeClamp T w.1))‖ₑ ≤ _
    rw [hw, hOcc₀]
    exact hGenBound _
  · have hmul := lintegral_const_mul'' (ENNReal.ofReal K) ((hmOcc _ hg₀).add (hmOcc _ hg₁))
    simp only [Pi.add_apply] at hmul
    rw [hmul, lintegral_add_right' _ (hmOcc _ hg₁)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hfin₀, hfin₁⟩)

/-- The compensated test-function process is a true martingale for the raw coordinate
filtration, not merely a family with constant expectations. -/
theorem martingale_compensated (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    [hκ : IsMarkovKernel κ] (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂sourceLaw κ hκ x,
      ∀ t, (F w).1 t = minimalPathValue w.1 q w.2 t.1)
    (f : ℝ → ℝ) (hf : IsCompensatedTest f) :
    Martingale (compensated κ q f) (filtration (T : ℝ)) (pathLaw κ hκ x F) := by
  let Ω := AbsorbedPath (T : ℝ)
  let μ := pathLaw κ hκ x F
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw κ hκ x F
  have hExt : Continuous (extend f) := continuous_recTopCoe_zero hf.1 hf.2.1
  have hGen : Measurable (generator κ q f) := by
    have hrow : Measurable (fun z => ∫ y, extend f y ∂κ z) :=
      (hExt.measurable.stronglyMeasurable.integral_kernel).measurable
    have he : generator κ q f = ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => 0)
        (fun z => (q z).toReal * ((∫ y, extend f y ∂κ z) - extend f z)) := by
      funext z
      induction z <;> simp [generator, extend]
    rw [he]
    exact measurable_const.piecewise (measurableSet_singleton _)
      (hq.ennreal_toReal.mul (hrow.sub hExt.measurable))
  have had : StronglyAdapted (filtration (T : ℝ)) (compensated κ q f) := by
    intro t
    have hcoord (s : Icc (0 : ℝ) (T : ℝ)) (hs : s ≤ t) :
        Measurable[filtration (T : ℝ) t] (fun p : Ω => p.1 s) :=
      measurable_iff_comap_le.mpr (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
    let lift (r : Icc (0 : ℝ) (t : ℝ)) : Icc (0 : ℝ) (T : ℝ) :=
      ⟨r.1, r.2.1, r.2.2.trans t.2.2⟩
    have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
    have hright (p : Ω) : IsRightContinuous (fun r => p.1 (lift r)) := by
      intro r
      exact (p.2.1.isRightContinuous (lift r)).comp hlift.continuousWithinAt (fun _ h => h)
    have hint :
        StronglyMeasurable[filtration (T : ℝ) t] (fun p : Ω =>
          ∫ r in Icc 0 t.1, generator κ q f (p.1 (lift (projIcc 0 t.1 t.2.1 r)))) :=
      @stronglyMeasurable_integral_sample Ω (filtration (T : ℝ) t) t.1 t.2.1
        (fun r p => p.1 (lift r)) (fun r => hcoord (lift r) r.2.2) hright _ hGen
    have hi (p : Ω) :
        (∫ r in Icc 0 t.1, generator κ q f (p.1 (lift (projIcc 0 t.1 t.2.1 r)))) =
        ∫ r in Icc 0 t.1, generator κ q f (p.1 (timeClamp T r)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      have htime : lift (projIcc 0 t.1 t.2.1 r) = timeClamp T r := by
        apply Subtype.ext
        simp only [lift, coe_projIcc, timeClamp]
        rw [min_eq_right hr.2, min_eq_left (hr.2.trans t.2.2)]
      exact congrArg (fun s => generator κ q f (p.1 s)) htime
    rw [funext hi] at hint
    exact ((hExt.measurable.comp (hcoord t le_rfl)).stronglyMeasurable.sub
      (hExt.measurable.comp (hcoord (zeroTime T) t.2.1)).stronglyMeasurable).sub hint
  obtain ⟨C, hC⟩ := hf.2.2
  have hvalue (s : Icc (0 : ℝ) (T : ℝ)) : Integrable (fun p : Ω => extend f (p.1 s)) μ := by
    have hm : Measurable (fun p : Ω => extend f (p.1 s)) :=
      hExt.measurable.comp ((measurable_pi_apply s).comp measurable_subtype_coe)
    refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
    induction p.1 s with
    | top => simpa [extend] using (norm_nonneg (f x)).trans (hC x)
    | coe y => exact hC y
  have hint (s : Icc (0 : ℝ) (T : ℝ)) : Integrable (compensated κ q f s) μ :=
    ((hvalue s).sub (hvalue (zeroTime T))).sub
      (integrable_generator κ q hq hfinite hbounded x T F hF hFeval f hf s).integral_prod_right
  refine ⟨had, fun s u hsu => ?_⟩
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' ((filtration (T : ℝ)).le s)
    (fun _ _ _ => integrable_condExp.integrableOn)
    (fun _ _ _ => (hint s).integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable (had s).aestronglyMeasurable
  intro A hA _
  rw [setIntegral_condExp ((filtration (T : ℝ)).le s) (hint u) hA]
  classical
  obtain ⟨B, hB, hBA⟩ := exists_rawPastEvent (X := fun t (p : Ω) => p.1 t) hA
  let W := (ℕ → WithTop ℝ) × (ℕ → ℝ)
  let prefixData (n : ℕ) (w : W) :=
    (Preorder.frestrictLe n w.1, (Iio n).domRestrict w.2)
  let J (w : W) := jumpTime w.1 q w.2
  -- Before jump n + 1, the observations through s depend only on the chain through n
  -- and the clocks strictly before n.
  have htrace (n : ℕ) : ∃ C : Set ((Finset.Iic n → WithTop ℝ) × (Iio n → ℝ)),
      MeasurableSet C ∧ ∀ᵐ w ∂sourceLaw κ hκ x,
        ENNReal.ofReal s.1 < J w (n + 1) → (F w ∈ A ↔ prefixData n w ∈ C) := by
    let P := (Finset.Iic n → WithTop ℝ) × (Iio n → ℝ)
    let Z (v : P) (k : ℕ) := if hk : k ≤ n then v.1 ⟨k, Finset.mem_Iic.mpr hk⟩
      else v.1 ⟨n, by simp⟩
    let H (v : P) (k : ℕ) := if hk : k < n then v.2 ⟨k, hk⟩ else 0
    have hZ (k : ℕ) : Measurable (fun v => Z v k) := by
      by_cases hk : k ≤ n
      · simpa only [Z, dite_eq_left hk, Function.comp_def] using
          (measurable_pi_apply (⟨k, Finset.mem_Iic.mpr hk⟩ : Finset.Iic n)).comp measurable_fst
      · simpa only [Z, dite_eq_right hk, Function.comp_def] using
          (measurable_pi_apply (⟨n, by simp⟩ : Finset.Iic n)).comp measurable_fst
    have hH (k : ℕ) : Measurable (fun v => H v k) := by
      by_cases hk : k < n
      · simpa only [H, dite_eq_left hk, Function.comp_def] using
          (measurable_pi_apply (⟨k, hk⟩ : Iio n)).comp measurable_snd
      · simpa only [H, dite_eq_right hk] using (measurable_const (a := (0 : ℝ)))
    let J' (v : P) := jumpTime (Z v) q (H v)
    have hJ' (k : ℕ) : Measurable (fun v => J' v k) :=
      Finset.measurable_fun_sum _ fun i _ => (hH i).ennreal_ofReal.div (hq.comp (hZ i))
    let V (v : P) (r : Iic s) :=
      Z v (prefixHoldIndex (J' v) (ENNReal.ofReal r.1.1) n)
    have hV : Measurable V := Measurable.of_eval fun r =>
      measurable_prefixHeldValue hJ' hZ (ENNReal.ofReal r.1.1) n
    refine ⟨V ⁻¹' B, hV hB, ?_⟩
    filter_upwards [hFeval] with w hw hs
    have hz (k : ℕ) (hk : k ≤ n) : Z (prefixData n w) k = w.1 k := by
      simp only [Z, prefixData, dite_eq_left hk, Preorder.frestrictLe_apply]
    have hj (k : ℕ) (hk : k ≤ n) : J' (prefixData n w) k = J w k := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := (Finset.mem_range.mp hi).trans_le hk
      rw [hz i hin.le]
      simp only [H, prefixData, dite_eq_left hin, domRestrict_apply]
    have hVeq : V (prefixData n w) = fun r : Iic s => (F w).1 r.1 := by
      funext r
      have hr : ENNReal.ofReal r.1.1 < J w (n + 1) :=
        (ENNReal.ofReal_le_ofReal r.2).trans_lt hs
      let he : ∃ k, ENNReal.ofReal r.1.1 < J w (k + 1) := ⟨n, hr⟩
      change Z (prefixData n w) (prefixHoldIndex (J' (prefixData n w)) (ENNReal.ofReal r.1.1) n) = _
      rw [prefixHoldIndex_eq hr hj, hz _ (Nat.find_min' he hr), hw r.1]
      rw [minimalPathValue, dite_eq_left (show
        ∃ k, ENNReal.ofReal r.1.1 < jumpTime w.1 q w.2 (k + 1) from he)]
    rw [← hBA]
    exact (congrArg (fun v => v ∈ B) hVeq).symm.to_iff
  obtain ⟨b, hb⟩ := hf.2.1.bddAbove
  obtain ⟨m, hm⟩ := exists_nat_ge b
  let Good (w : W) := (∃ M : ℕ, ∀ k, J w k ≤ M) →
    ∃ N : ℕ, ∀ n ≥ N, ((m : ℝ) : WithTop ℝ) < w.1 n
  have hmJ (k : ℕ) : Measurable (fun w => J w k) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal.div
        (hq.comp ((measurable_pi_apply i).comp measurable_fst))
  have hmGood : MeasurableSet {w | Good w} := by
    apply measurableSet_setOfPred.mpr
    apply Measurable.imp
    · exact Measurable.exists fun M : ℕ => Measurable.forall fun k =>
        measurableSet_setOfPred.mp (measurableSet_le (hmJ k) measurable_const)
    · refine Measurable.exists fun N : ℕ => Measurable.forall fun n : ℕ =>
        (measurable_const (a := N ≤ n)).imp (measurableSet_setOfPred.mp ?_)
      exact measurableSet_lt measurable_const ((measurable_pi_apply n).comp measurable_fst)
  have haGood : ∀ᵐ w ∂sourceLaw κ hκ x, Good w := by
    let _ := isProbabilityMeasure_unitExponentialLaw
    apply (Measure.ae_prod_iff_ae_ae hmGood).mpr
    apply Filter.Eventually.of_forall
    intro z
    obtain ⟨K, hK⟩ := hbounded m
    have hK' (n : ℕ) (hn : z n ≤ ((m : ℝ) : WithTop ℝ)) : q (z n) ≤ K := by
      obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top WithTop.coe_ne_top hn)
      rw [← hy] at hn ⊢
      exact hK y (WithTop.coe_le_coe.mp hn)
    filter_upwards [ae_escape_of_finiteHoldingSum z (fun n => q (z n)) m hK'] with h hh
    rintro ⟨M, hM⟩
    apply eventually_atTop.mp (hh ?_)
    apply ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hM
  let incSum (r : Icc (0 : ℝ) (T : ℝ)) (w : W) (N : ℕ) :=
    ∑ n ∈ Finset.range N, if J w (n + 1) ≤ ENNReal.ofReal r.1 then
      extend f (w.1 (n + 1)) - extend f (w.1 n) else 0
  have htelescopes (r : Icc (0 : ℝ) (T : ℝ)) : ∀ᵐ w ∂sourceLaw κ hκ x,
      Tendsto (incSum r w) atTop (𝓝 (extend f ((F w).1 r) - extend f (w.1 0))) := by
    filter_upwards [haGood, hFeval] with w hw heval
    have hmono : Monotone (J w) :=
      monotone_nat_of_le_succ fun n => by simp [J, jumpTime, Finset.sum_range_succ]
    have hclosed (h : ¬ ∃ k, ENNReal.ofReal r.1 < J w (k + 1)) :
        Tendsto (fun n => extend f (w.1 n)) atTop (𝓝 0) := by
      obtain ⟨M, hM⟩ := exists_nat_ge r.1
      have hbounded' : ∃ M : ℕ, ∀ k, J w k ≤ M :=
        ⟨M, fun k => ((hmono (Nat.le_succ k)).trans
          (le_of_not_gt fun hk => h ⟨k, hk⟩)).trans (by
            simpa using ENNReal.ofReal_le_ofReal hM)⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_atTop.mpr (hw hbounded')] with n hn
      generalize w.1 n = z at hn ⊢
      induction z using WithTop.recTopCoe with
      | top => rfl
      | coe y =>
        have hy : b < y := hm.trans_lt (WithTop.coe_lt_coe.mp hn)
        exact (image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge (hb h))).symm
    have hlim := tendsto_jumpIncrementSums (J w) hmono (ENNReal.ofReal r.1)
      (fun n => extend f (w.1 n)) hclosed
    rw [heval r]
    by_cases h : ∃ k, ENNReal.ofReal r.1 < J w (k + 1)
    · simpa only [dite_eq_left h, incSum, minimalPathValue, J] using hlim
    · have htop : extend f (⊤ : WithTop ℝ) = 0 := rfl
      simpa only [dite_eq_right h, incSum, minimalPathValue, J, htop] using hlim
  let D := F ⁻¹' A
  let ρ (z : WithTop ℝ) := if z = ⊤ then 0 else q z
  have hAm : MeasurableSet A := (filtration (T : ℝ)).le s _ hA
  have hD : MeasurableSet D := hF hAm
  obtain ⟨hρ, hρfin⟩ := cemeteryRate_measurable_finite hq hbounded
  have hJρ : ∀ᵐ w ∂sourceLaw κ hκ x, holdingTimes ρ w = J w :=
    ae_holdingTimes_cemeteryRate κ x hfinite q
  let I := Ioc s.1 u.1
  have hI₀ : I ⊆ Ici 0 := fun _ ht => s.2.1.trans ht.1.le
  have htrace' (n : ℕ) : ∃ B : Set (HoldingPrefix (WithTop ℝ) n), MeasurableSet B ∧
      ∀ᵐ w ∂holdingSourceLaw κ (x : WithTop ℝ), ∀ t ∈ I,
        ENNReal.ofReal t ≤ holdingTimes ρ w (n + 1) → (w ∈ D ↔ holdingPrefix n w ∈ B) := by
    obtain ⟨B, hB, htr⟩ := htrace n
    refine ⟨B, hB, ?_⟩
    filter_upwards [hJρ, htr] with w hj hw t ht h
    rw [hj] at h
    exact hw ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg s.2.1 |>.mpr ht.1).trans_le h)
  let g (p : WithTop ℝ × WithTop ℝ) := extend f p.2 - extend f p.1
  have hg : Measurable g := (hExt.measurable.comp measurable_snd).sub
    (hExt.measurable.comp measurable_fst)
  have hvbd (z : WithTop ℝ) : ‖extend f z‖ ≤ C := by
    induction z using WithTop.recTopCoe with
    | top => simpa [extend] using (norm_nonneg (f x)).trans (hC x)
    | coe y => exact hC y
  have hrow (z : WithTop ℝ) : Integrable (extend f) (κ z) :=
    Integrable.of_bound hExt.measurable.aestronglyMeasurable C (ae_of_all _ hvbd)
  have habs := integrable_holdingIncrement κ x q hq hbounded (v := extend f) rfl hC
    (fun y hy => show f y = 0 from image_eq_zero_of_notMem_tsupport (fun h => hy.not_ge (hb h)))
    u.2.1 (I := I) (fun r hr => ⟨hI₀ hr, hr.2⟩) D
  let Δ := D.indicator (fun w => extend f ((F w).1 u) - extend f ((F w).1 s))
  have hΔ : ∀ᵐ w ∂sourceLaw κ hκ x,
      Tendsto (fun N => ∑ n ∈ Finset.range N, markedHoldingJump ρ I D g n w) atTop (𝓝 (Δ w)) := by
    filter_upwards [htelescopes s, htelescopes u, hJρ] with w hls hlu hj
    by_cases hd : w ∈ D
    · change Tendsto _ atTop (𝓝 (D.indicator _ w))
      rw [indicator_of_mem hd]
      have hlim := hlu.sub hls
      rw [sub_sub_sub_cancel_right] at hlim
      refine hlim.congr fun N => ?_
      simp only [incSum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      rw [markedHoldingJump_Ioc ρ s.2.1 hsu, ite_eq_left hd, hj]
    · simp [Δ, markedHoldingJump, hd]
  have heq := integral_windowMarks_eq κ (x : WithTop ℝ) ⊤ ρ hρ hρfin (by simp [ρ])
    (I := I) measurableSet_Ioc hI₀ hD htrace' hg
    (fun z => (hrow z).sub (integrable_const (extend f z)))
    habs hΔ
  let H (r : ℝ × Ω) := generator κ q f (r.2.1 (timeClamp T r.1))
  have hτ : Measurable (timeClamp T) :=
    (measurable_const.max (measurable_id.min measurable_const)).subtype_mk
  have hH : Measurable H := hGen.comp
    (measurable_sample_withTop (X := fun r (p : ℝ × Ω) => p.2.1 r) T.coe_nonneg
      (hτ.comp measurable_fst)
      (fun r => ((measurable_pi_apply r).comp measurable_subtype_coe).comp measurable_snd)
      (fun p => p.2.2.1.isRightContinuous))
  have hV (r : Icc (0 : ℝ) (T : ℝ)) :
      Measurable (fun p : Ω => extend f (p.1 r)) :=
    hExt.measurable.comp ((measurable_pi_apply r).comp measurable_subtype_coe)
  apply setIntegral_balance_of_window μ s.2.1 hsu
    (integrable_generator κ q hq hfinite hbounded x T F hF hFeval f hf u)
    (hvalue s) (hvalue u) (hint s).integrableOn
  have hmv : Measurable (fun p : Ω => extend f (p.1 u) - extend f (p.1 s)) :=
    (hV u).sub (hV s)
  have hmi : StronglyMeasurable (fun p => ∫ t in I, H (t, p)) :=
    hH.stronglyMeasurable.integral_prod_left'
  change (∫ p in A, extend f (p.1 u) - extend f (p.1 s) ∂(sourceLaw κ hκ x).map F) =
    ∫ p in A, (∫ t in I, H (t, p)) ∂(sourceLaw κ hκ x).map F
  rw [setIntegral_map hAm hmv.aestronglyMeasurable hF.aemeasurable,
    setIntegral_map hAm hmi.aestronglyMeasurable hF.aemeasurable,
    ← integral_indicator hD, ← integral_indicator hD]
  change (∫ w, Δ w ∂sourceLaw κ hκ x) =
    ∫ w, D.indicator (fun w => ∫ t in I, H (t, F w)) w ∂sourceLaw κ hκ x
  refine heq.trans (integral_congr_ae ?_)
  filter_upwards [hJρ, hFeval] with w hj hw
  by_cases hd : w ∈ D
  · rw [indicator_of_mem hd]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [ite_eq_left hd]
    have htime : (timeClamp T t).1 = t := by
      simp [timeClamp, min_eq_left (ht.2.trans u.2.2), max_eq_right (hI₀ ht)]
    have hv : holdingValue (⊤ : WithTop ℝ) ρ w t = (F w).1 (timeClamp T t) := by
      rw [hw, htime]
      simp only [holdingValue, hj, minimalPathValue, J]
    rw [hv]
    simp only [g, integral_sub (hrow _) (integrable_const _), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul, H]
    induction (F w).1 (timeClamp T t) using WithTop.recTopCoe <;> simp [ρ, generator, extend]
  · simp [hd, indicator_of_notMem]

/-- Fixed-time signed Dynkin formula for every bounded continuous compactly supported test. -/
theorem integral_generator (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    [hκ : IsMarkovKernel κ] (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂sourceLaw κ hκ x,
      ∀ t, (F w).1 t = minimalPathValue w.1 q w.2 t.1)
    (f : ℝ → ℝ) (hf : IsCompensatedTest f) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    (∫ p, extend f (p.1 t) ∂pathLaw κ hκ x F) - f x =
      ∫ r in Icc 0 t.1, ∫ p, generator κ q f (p.1 (timeClamp T r))
        ∂pathLaw κ hκ x F := by
  classical
  let μ := pathLaw κ hκ x F
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw κ hκ x F
  have hmart := martingale_compensated κ q hq hfinite hbounded x T F hF hFeval f hf
  have hjoint := integrable_generator κ q hq hfinite hbounded x T F hF hFeval f hf t
  have hqfin : q (x : WithTop ℝ) ≠ ⊤ := by
    obtain ⟨C, hC⟩ := hbounded x
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x le_rfl)
  have hstart : ∀ᵐ p ∂μ, p.1 (zeroTime T) = (x : WithTop ℝ) := by
    apply (ae_map_iff hF.aemeasurable ?_).mpr
    · let _ := isProbabilityMeasure_unitExponentialLaw
      have hchain : ∀ᵐ z ∂canonicalChainLaw κ hκ (x : WithTop ℝ), z 0 = (x : WithTop ℝ) := by
        apply (mem_ae_map_iff (f := fun z : ℕ → WithTop ℝ => z 0)
          (measurable_pi_apply _).aemeasurable (measurableSet_singleton _)).mp
        rw [show (canonicalChainLaw κ hκ (x : WithTop ℝ)).map (fun z => z 0) =
            Measure.dirac (x : WithTop ℝ) from map_initialState κ _]
        exact (mem_ae_dirac_iff (measurableSet_singleton _)).mpr rfl
      have hchain' := (Measure.quasiMeasurePreserving_fst (ν := unitExponentialLaw)).ae hchain
      have hclock := (Measure.quasiMeasurePreserving_snd
        (μ := canonicalChainLaw κ hκ (x : WithTop ℝ))).ae ae_expClocks_pos
      filter_upwards [hFeval, hchain', hclock] with w hw hz hh
      rw [hw (zeroTime T)]
      have hfirst : ENNReal.ofReal (zeroTime T).1 < jumpTime w.1 q w.2 (0 + 1) := by
        simp only [zeroTime, ENNReal.ofReal_zero, jumpTime, zero_add, Finset.sum_range_one, hz]
        exact ENNReal.div_pos (ENNReal.ofReal_ne_zero_iff.mpr (hh 0)) hqfin
      rw [minimalPathValue, dite_eq_left ⟨0, hfirst⟩, (Nat.find_eq_zero _).mpr hfirst]
      exact hz
    · exact ((measurable_pi_apply (zeroTime T)).comp measurable_subtype_coe)
        (measurableSet_singleton _)
  obtain ⟨C, hC⟩ := hf.2.2
  have hExt : Continuous (extend f) := continuous_recTopCoe_zero hf.1 hf.2.1
  have hvalue (s : Set.Icc (0 : ℝ) (T : ℝ)) :
      Integrable (fun p : AbsorbedPath (T : ℝ) => extend f (p.1 s)) μ := by
    have hm : Measurable (fun p : AbsorbedPath (T : ℝ) => extend f (p.1 s)) :=
      hExt.measurable.comp ((measurable_pi_apply s).comp measurable_subtype_coe)
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    apply Filter.Eventually.of_forall
    intro p
    induction p.1 s with
    | top => simpa [extend] using (norm_nonneg (f x)).trans (hC x)
    | coe z => exact hC z
  have hm : (∫ p, compensated κ q f t p ∂μ) = 0 := by
    have h := hmart.setIntegral_eq (i := zeroTime T) (j := t) (show zeroTime T ≤ t from t.2.1)
      (s := Set.univ) MeasurableSet.univ
    have hzero (p : AbsorbedPath (T : ℝ)) : compensated κ q f (zeroTime T) p = 0 := by
      simp [compensated, zeroTime, Icc_self]
    simpa only [Measure.restrict_univ, hzero, integral_zero] using h.symm
  have hinitial : (∫ p, extend f (p.1 (zeroTime T)) ∂μ) = f x := by
    calc
      _ = ∫ _ : AbsorbedPath (T : ℝ), f x ∂μ := integral_congr_ae (hstart.mono fun p hp => by
        rw [hp]
        rfl)
      _ = _ := by simp
  have hinner : Integrable (fun p : AbsorbedPath (T : ℝ) =>
      ∫ r in Icc 0 t.1, generator κ q f (p.1 (timeClamp T r))) μ :=
    hjoint.integral_prod_right
  unfold compensated at hm
  have hsplit := integral_sub ((hvalue t).sub (hvalue (zeroTime T))) hinner
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit, integral_sub (hvalue t) (hvalue (zeroTime T)), hinitial] at hm
  have hs := integral_integral_swap
    (f := fun r (p : AbsorbedPath (T : ℝ)) => generator κ q f (p.1 (timeClamp T r))) hjoint
  exact (sub_eq_zero.mp hm).trans hs.symm

/-- Bounded-stopping signed Dynkin identity for a measurable raw-coordinate stopping time. -/
theorem integral_generator_stoppingTime (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    [hκ : IsMarkovKernel κ] (q : WithTop ℝ → ℝ≥0∞) (hq : Measurable q)
    (hfinite : ∀ z : ℝ, κ (z : WithTop ℝ) {⊤} = 0)
    (hbounded : ∀ b : ℝ, ∃ C : ℝ≥0, ∀ z : ℝ, z ≤ b → q z ≤ C)
    (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂sourceLaw κ hκ x,
      ∀ t, (F w).1 t = minimalPathValue w.1 q w.2 t.1)
    (f : ℝ → ℝ) (hf : IsCompensatedTest f)
    (τ : AbsorbedPath (T : ℝ) → Set.Icc (0 : ℝ) (T : ℝ)) (hτ : Measurable τ)
    (hstop : IsStoppingTime (filtration (T : ℝ))
      (fun p => (τ p : WithTop (Set.Icc (0 : ℝ) (T : ℝ))))) :
    (∫ p, extend f (p.1 (τ p)) ∂pathLaw κ hκ x F) - f x =
      ∫ p, (∫ r in Icc 0 (τ p).1, generator κ q f (p.1 (timeClamp T r)))
        ∂pathLaw κ hκ x F := by
  let μ := pathLaw κ hκ x F
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_pathLaw κ hκ x F
  let terminal : Set.Icc (0 : ℝ) (T : ℝ) := ⟨T, T.coe_nonneg, le_rfl⟩
  let g (r : ℝ) (p : AbsorbedPath (T : ℝ)) := generator κ q f (p.1 (timeClamp T r))
  let V (s : Set.Icc (0 : ℝ) (T : ℝ)) (p : AbsorbedPath (T : ℝ)) := extend f (p.1 s)
  let D (s : Set.Icc (0 : ℝ) (T : ℝ)) (p : AbsorbedPath (T : ℝ)) := ∫ r in Icc 0 s.1, g r p
  have hM := martingale_compensated κ q hq hfinite hbounded x T F hF hFeval f hf
  have hjoint : Integrable (fun w : ℝ × AbsorbedPath (T : ℝ) => g w.1 w.2)
      ((volume.restrict (Icc 0 (T : ℝ))).prod μ) :=
    integrable_generator κ q hq hfinite hbounded x T F hF hFeval f hf terminal
  have hExt : Continuous (extend f) := continuous_recTopCoe_zero hf.1 hf.2.1
  obtain ⟨C, hC⟩ := hf.2.2
  have hV (s : Set.Icc (0 : ℝ) (T : ℝ)) (p : AbsorbedPath (T : ℝ)) : ‖V s p‖ ≤ C := by
    change ‖extend f (p.1 s)‖ ≤ C
    induction p.1 s with
    | top => simpa [extend] using (norm_nonneg (f x)).trans (hC x)
    | coe y => exact hC y
  have hVr (p : AbsorbedPath (T : ℝ)) : IsRightContinuous (fun t => V t p) :=
    p.2.1.isRightContinuous.continuous_comp hExt
  have hVm (s : Set.Icc (0 : ℝ) (T : ℝ)) : Measurable (V s) :=
    hExt.measurable.comp ((measurable_pi_apply s).comp measurable_subtype_coe)
  have hMr : ∀ᵐ p ∂μ, IsRightContinuous (fun t => compensated κ q f t p) := by
    filter_upwards [hjoint.prod_left_ae] with p hp
    have hD : Continuous (fun t => D t p) :=
      (intervalIntegral.continuousOn_primitive_Icc hp).domRestrict
    intro t
    exact ((hVr p t).sub continuousWithinAt_const).sub hD.continuousWithinAt
  let B (p : AbsorbedPath (T : ℝ)) := 2 * C + ∫ r in Icc 0 (T : ℝ), ‖g r p‖
  have hB : Integrable B μ := (integrable_const _).add hjoint.norm.integral_prod_right
  have hdom : ∀ᵐ p ∂μ, ∀ t, ‖compensated κ q f t p‖ ≤ B p := by
    filter_upwards [hjoint.prod_left_ae] with p hp
    intro t
    let S := Icc (0 : ℝ) (t : ℝ)
    have hD : ‖D t p‖ ≤ ∫ r in Icc 0 (T : ℝ), ‖g r p‖ :=
      (norm_integral_le_integral_norm (μ := volume.restrict S) _).trans
        (setIntegral_mono_set hp.norm (ae_of_all _ fun r => norm_nonneg (g r p))
          (ae_of_all _ (Icc_subset_Icc_right t.2.2)))
    change ‖V t p - V (zeroTime T) p - D t p‖ ≤ _
    calc
      _ ≤ (‖V t p‖ + ‖V (zeroTime T) p‖) + ‖D t p‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by
        dsimp only [B]
        rw [two_mul]
        exact add_le_add (add_le_add (hV t p) (hV (zeroTime T) p)) hD
  obtain ⟨hiM, hsample⟩ :=
    integral_sample_of_rightContinuous T.coe_nonneg hM hstop hMr hB hdom
  have hMs : (∫ p, compensated κ q f (τ p) p ∂μ) = 0 := by
    rw [hsample]
    have hh := hM.setIntegral_eq (i := zeroTime T) (j := terminal)
      (show zeroTime T ≤ terminal from T.coe_nonneg) (s := Set.univ) MeasurableSet.univ
    simpa [compensated, zeroTime, Icc_self] using hh.symm
  have hv : Integrable (fun p => V (τ p) p) μ :=
    Integrable.of_bound
      (measurable_sample_of_rightContinuous T.coe_nonneg hτ hVm hVr).aestronglyMeasurable
      C (ae_of_all _ fun p => hV (τ p) p)
  have hv0 : Integrable (V (zeroTime T)) μ :=
    Integrable.of_bound (hVm _).aestronglyMeasurable C (ae_of_all _ (hV (zeroTime T)))
  have hiD : Integrable (fun p => D (τ p) p) μ := by
    refine ((hv.sub hv0).sub hiM).congr (ae_of_all _ fun p => ?_)
    change V (τ p) p - V (zeroTime T) p - (V (τ p) p - V (zeroTime T) p - D (τ p) p) = _
    ring
  have hinit : (∫ p, V (zeroTime T) p ∂μ) = f x := by
    apply sub_eq_zero.mp
    have hz := integral_generator κ q hq hfinite hbounded x T F hF hFeval f hf (zeroTime T)
    simpa [zeroTime, Icc_self, V, μ] using hz
  change (∫ p, V (τ p) p ∂μ) - f x = ∫ p, D (τ p) p ∂μ
  change (∫ p, V (τ p) p - V (zeroTime T) p - D (τ p) p ∂μ) = 0 at hMs
  have hsplit := integral_sub (hv.sub hv0) hiD
  simp only [Pi.sub_apply] at hsplit
  rw [hsplit, integral_sub hv hv0, hinit] at hMs
  exact sub_eq_zero.mp hMs

end BGW.Probability.JumpHold
