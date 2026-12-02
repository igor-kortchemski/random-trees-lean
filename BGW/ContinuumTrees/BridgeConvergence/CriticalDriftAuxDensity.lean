/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
public import BGW.StableTrees.Scalar.DensityPositive

/-!
# Private stable endpoint-density estimates

The uniform attracted local limit theorem gives both strict-prefix density convergence and an
eventual uniform bound for the moving weighted bridge.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk
open BGW.StableTrees
open BGW.StableTrees.Attraction

private theorem fullEndpoint_tendsto_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    (m : ℕ → ℕ)
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam)) :
    Tendsto (fun n => r n * (sumMeasureZ ν n {(m n : ℤ)}).toReal) atTop
      (𝓝 (Scalar.stableDensity α lam)) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have hk : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp [hn]
  have hz : Tendsto (fun n => (((m n : ℤ) : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam) := by
    simpa only [Int.cast_natCast] using hend
  have h := llt_proportional hint hspan hmono hatt (k := fun n => n)
    (z := fun n => (m n : ℤ)) (c := 1) (w := lam) one_pos hk hz
  have hone : (1 : ℝ) ^ (-1 / α) = 1 := Real.one_rpow _
  rw [stableDensityAt, hone] at h
  simpa using h

private theorem residualEndpoint_tendsto_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n =>
      ((((m n : ℤ) - round (endValue a (x n) * r n + (m n : ℝ) * (a : ℝ)) : ℤ) : ℝ) -
        ((n - ⌊(a : ℝ) * n⌋₊ : ℕ) : ℝ) * stepMean ν) / r n) atTop
      (𝓝 (lam * (1 - (a : ℝ)) - endValue a y)) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have htop : Tendsto r atTop atTop := TransformConvergence.tendsto_atTop _ hatt
  have hmean : Tendsto (fun n => stepMean ν / r n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have he : Tendsto (fun n => endValue a (x n)) atTop (𝓝 (endValue a y)) :=
    ((lipschitzWith_one_eval_right (E := ℝ) a.coe_nonneg).continuous.tendsto y).comp hx
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  have h := tendsto_residualEndpoint_scaled (σ := 1) one_pos r htop hmean hend ha1 he
  simpa only [one_mul, div_one] using h

private theorem movingPrefixDensity_tendsto_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    {x : ℕ → D (a : ℝ) ℝ} {y : D (a : ℝ) ℝ} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => movingPrefixDensity (fun _ => ν) m r n a (x n)) atTop
      (𝓝 (stableDensityAt α (1 - (a : ℝ)) (lam * (1 - (a : ℝ)) - endValue a y) /
        Scalar.stableDensity α lam)) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have haR : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have ha1 : 0 < 1 - (a : ℝ) := by linarith
  have hnum := llt_proportional hint hspan hmono hatt
    (k := fun n => n - ⌊(a : ℝ) * n⌋₊)
    (z := fun n => (m n : ℤ) - round (endValue a (x n) * r n + (m n : ℝ) * (a : ℝ)))
    ha1 (tendsto_remaining_div ha) (residualEndpoint_tendsto_stable hatt hend ha hx)
  have hden := fullEndpoint_tendsto_stable hint hspan hmono hatt m hend
  have hpos : 0 < Scalar.stableDensity α lam := BGW.StableTrees.stableDensity_pos hatt.alpha_mem _
  refine (hnum.div hden hpos.ne').congr' ?_
  filter_upwards [eventually_pos_attracted hatt] with n hn
  simp only [movingPrefixDensity, Pi.div_apply]
  rw [mul_div_mul_left _ _ hn.ne']

private theorem movingPrefixDensity_bounded_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      0 ≤ movingPrefixDensity (fun _ => ν) m r n a x ∧
        movingPrefixDensity (fun _ => ν) m r n a x ≤ C := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have haR : (a : ℝ) < 1 := by exact_mod_cast ha.2
  have ha1 : 0 < 1 - (a : ℝ) := by linarith
  have hden := fullEndpoint_tendsto_stable hint hspan hmono hatt m hend
  apply exists_movingPrefixDensity_bound_of_scaledLLT r r
    (TransformConvergence.tendsto_atTop _ hatt |>.eventually_gt_atTop 0)
    (BGW.StableTrees.stableDensity_pos hatt.alpha_mem lam) hden
  obtain ⟨M, hM⟩ := proportional_uniform_bound hint hspan hmono hatt ha1
  refine ⟨M, ?_⟩
  filter_upwards [hM] with n hn z
  exact hn (n - ⌊(a : ℝ) * n⌋₊) (remaining_bounds haR.le n).1 z

end BGW.Probability.BridgeConvergence
