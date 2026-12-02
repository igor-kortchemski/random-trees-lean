/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.RealWalkExitCount

/-!
# Semigroup laws for the compact càdlàg approximation

Finite block sums of the dyadic-style approximation have the exact semigroup laws. Their
finite-dimensional increment distributions converge to the required product laws.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Levy.CompactCadlagLaw

open BGW.Probability.RealWalk BGW.Skorokhod BGW.StableTrees

/-- The convolution hypothesis written with `Measure.conv`. -/
theorem semigroup_conv {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (s t : ℝ≥0) :
    (ν (s + t) : Measure ℝ) = (ν s : Measure ℝ) ∗ (ν t : Measure ℝ) :=
  hadd s t

/-- A sum of `k` independent steps of law `ν δ` has law `ν (k • δ)`. -/
theorem sumLaw_semigroup {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (δ : ℝ≥0) (k : ℕ) :
    (sumLaw (ν δ) k : Measure ℝ) = (ν (k • δ) : Measure ℝ) := by
  induction k with
  | zero => simpa using (sumLaw_zero (ν δ)).trans hzero.symm
  | succ k ih =>
      rw [sumLaw_succ, ih, succ_nsmul]
      exact (semigroup_conv hadd (k • δ) δ).symm

/-- The increment vectors of the approximating step paths converge to the product of the
semigroup laws determined by the durations between the supplied monotone times. -/
theorem tendsto_stepPathLaw_increments {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) {k : ℕ}
    (t : Fin (k + 1) → Set.Icc (0 : ℝ) (T : ℝ)) (ht : Monotone t) :
    Tendsto
      (fun (m : ℕ) => (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m).map
        (incrementsMap t))
      atTop
      (𝓝 (ProbabilityMeasure.pi (fun i : Fin k =>
        ν (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)))) := by
  let duration (i : Fin k) (m : ℕ) : ℝ≥0 :=
    (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊ : ℕ) •
      ((1 : ℝ≥0) / m)
  have hduration (i : Fin k) : Tendsto (duration i) atTop
      (𝓝 (⟨t i.succ, (t i.succ).2.1⟩ - ⟨t i.castSucc, (t i.castSucc).2.1⟩)) := by
    rw [← NNReal.tendsto_coe]
    have htime : (⟨t i.castSucc, (t i.castSucc).2.1⟩ : ℝ≥0) ≤
        ⟨t i.succ, (t i.succ).2.1⟩ := ht (Fin.castSucc_le_succ i)
    have hfloor (m : ℕ) : ⌊(m : ℝ) * (t i.castSucc : ℝ)⌋₊ ≤
        ⌊(m : ℝ) * (t i.succ : ℝ)⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left
        (ht (Fin.castSucc_le_succ i)) (Nat.cast_nonneg m))
    have hs := (tendsto_nat_floor_mul_div_atTop
      (a := ((t i.succ : ℝ))) (t i.succ).2.1)
    have hp := (tendsto_nat_floor_mul_div_atTop
      (a := ((t i.castSucc : ℝ))) (t i.castSucc).2.1)
    simp only [mul_comm ((t i.succ : ℝ))] at hs
    simp only [mul_comm ((t i.castSucc : ℝ))] at hp
    have hlim := (hs.sub hp).comp tendsto_natCast_atTop_atTop
    rw [NNReal.coe_sub htime]
    change Tendsto (fun m => (duration i m : ℝ)) atTop
      (𝓝 ((t i.succ : ℝ) - (t i.castSucc : ℝ)))
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    change (⌊(m : ℝ) * (t i.succ : ℝ)⌋₊ : ℝ) / (m : ℝ) -
      (⌊(m : ℝ) * (t i.castSucc : ℝ)⌋₊ : ℝ) / (m : ℝ) = (duration i m : ℝ)
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp only [duration, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
      Nat.cast_sub (hfloor m)]
    field_simp
    simp
  have hμ (i : Fin k) : Tendsto (fun (m : ℕ) => sumLaw (ν (1 / (m : ℝ≥0)))
      (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊)) atTop
      (𝓝 (ν (⟨t i.succ, (t i.succ).2.1⟩ -
        ⟨t i.castSucc, (t i.castSucc).2.1⟩))) := by
    have heq (m : ℕ) : sumLaw (ν (1 / (m : ℝ≥0)))
        (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊) =
      ν (duration i m) := by
      apply Subtype.ext
      exact sumLaw_semigroup hzero hadd _ _
    rw [show (fun (m : ℕ) => sumLaw (ν (1 / (m : ℝ≥0)))
        (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊)) =
        (fun m : ℕ => ν (duration i m)) from funext heq]
    exact hcont.continuousAt.tendsto.comp (hduration i)
  have hprod := ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr hμ)
  simpa only [Function.comp_def] using hprod.congr' (show
    ((fun μ => ProbabilityMeasure.pi μ) ∘ fun (m : ℕ) i => sumLaw (ν (1 / (m : ℝ≥0)))
        (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊)) =ᶠ[atTop]
      (fun (m : ℕ) => (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ)
        (fun _ => 1) m).map (incrementsMap t)) from by
    filter_upwards [eventually_gt_atTop 0] with m hm
    symm
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (incrementsMap t)
        (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m : Measure _) =
      Measure.pi (fun i : Fin k => (sumLaw (ν (1 / (m : ℝ≥0)))
        (⌊(m : ℝ) * t i.succ⌋₊ - ⌊(m : ℝ) * t i.castSucc⌋₊) : Measure ℝ))
    simpa only [ProbabilityMeasure.toMeasure_map, one_div, div_one, Measure.map_id'] using
      (map_stepPathLaw_incrementsMap (ν (1 / (m : ℝ≥0))) (T : ℝ)
        (fun _ => 1) m t ht))

end BGW.Probability.Levy.CompactCadlagLaw
