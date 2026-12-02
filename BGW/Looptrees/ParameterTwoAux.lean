/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableLaw
import all BGW.StableTrees.StableLaw
public import BGW.StableTrees.StraddlingExcursionBasic
import all BGW.StableTrees.StraddlingExcursionBasic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.Linarith

/-!
# Parameter-two auxiliary convergence lemmas

Characteristic-function continuity for the time-rescaled stable marginals. These are proof
components of `BGW.Looptrees.ParameterTwo`, not a second public interface.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

/-- Continuity at index two of the stable characteristic-function power. -/
public theorem stableCpow_pair_continuousAt_two (u : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => (-((p.2 : ℂ) * Complex.I)) ^ (p.1 : ℂ)) (2, u) := by
  have h := Complex.continuousAt_cpow_of_re_pos
    (p := (-((u : ℂ) * Complex.I), (2 : ℂ)))
    (Or.inl (by simp)) (by norm_num)
  have hf : ContinuousAt (fun p : ℝ × ℝ =>
      ((-((p.2 : ℂ) * Complex.I)), (p.1 : ℂ))) (2, u) := by fun_prop
  exact ContinuousAt.comp (f := fun p : ℝ × ℝ =>
    ((-((p.2 : ℂ) * Complex.I)), (p.1 : ℂ)))
    (g := fun x : ℂ × ℂ => x.1 ^ x.2) h hf

/-- Characteristic function of a positive-time stable marginal in the source index range. -/
public theorem stableLawAt_charFun {θ d : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (hd : 0 < d)
    (u : ℝ) :
    charFun (stableLawAt θ d : Measure ℝ) u =
      Complex.exp ((d : ℂ) * (-((u : ℂ) * Complex.I)) ^ (θ : ℂ)) :=
  charFun_stableLawAt_aux hθ hd u

/-- Left continuity at index two of every positive-time stable marginal. -/
public theorem tendsto_stableLawAt_two {d : ℝ} (hd : 0 < d) :
    Tendsto (fun θ => stableLawAt θ d) (𝓝[<] 2) (𝓝 (stableLawAt 2 d)) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro q hq
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  have hq' : Tendsto q atTop (𝓝 2) := hq.mono_right nhdsWithin_le_nhds
  have hpow : Tendsto (fun n => (-((u : ℂ) * Complex.I)) ^ (q n : ℂ)) atTop
      (𝓝 ((-((u : ℂ) * Complex.I)) ^ (2 : ℂ))) := by
    exact (((stableCpow_pair_continuousAt_two u).tendsto.comp (by fun_prop : ContinuousAt
      (fun θ : ℝ => (θ, u)) 2)).comp hq')
  have hlim : Tendsto (fun n =>
      Complex.exp ((d : ℂ) * (-((u : ℂ) * Complex.I)) ^ (q n : ℂ))) atTop
      (𝓝 (Complex.exp ((d : ℂ) * (-((u : ℂ) * Complex.I)) ^ (2 : ℂ)))) :=
    (tendsto_const_nhds.mul hpow).cexp
  rw [stableLawAt_charFun (by norm_num) hd u]
  apply hlim.congr'
  filter_upwards [hq.eventually self_mem_nhdsWithin,
    hq.eventually ((eventually_gt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono
      nhdsWithin_le_nhds)] with n hn2 hn1
  exact (stableLawAt_charFun ⟨hn1, hn2.le⟩ hd u).symm


/-- Measurability of the real-valued endpoints of the excursion straddling a fixed time. -/
public theorem measurable_straddlingEndpoints_aux (t : ℝ≥0) :
    Measurable (fun f : DLoc => ((straddleStart t f : ℝ), (straddleEnd t f : ℝ))) :=
  (measurable_coe_nnreal_real.comp (measurable_straddleStart t)).prodMk
    (measurable_coe_nnreal_real.comp (measurable_straddleEnd t))
end BGW.Looptrees.LooptreeBrownianLimit
