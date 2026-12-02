/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxLLT
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftSquaresAuxMoments
import BGW.StableTrees.Attraction.Defs
import Mathlib.Probability.StrongLaw

/-!
# Weak laws for squared increments

The finite-variance argument uses only integrability of the squared step. A scalar
convergence lemma transports the strong law to proportional-time blocks.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Function

namespace BGW.Probability.BridgeConvergence.CriticalDriftSquares

open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction

private theorem tendsto_measureReal_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {a : ℕ → ℝ}
    {u v : ℝ} (hF : TendstoInMeasure P F atTop (fun _ => u))
    (ha : Tendsto a atTop (𝓝 v)) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => P.real {ω | ε < dist (a n * F (k n) ω) (v * u)}) atTop (𝓝 0) := by
  intro ε hε
  let A : ℝ := |v| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let δ : ℝ := ε / (2 * A)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hreal : Tendsto (fun n => P.real {ω | δ ≤ dist (F (k n) ω) u}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_measureReal_dist.mp hF δ hδ).comp hk
  have haA : ∀ᶠ n in atTop, |a n| ≤ A := by
    filter_upwards [(Metric.tendsto_nhds.mp ha 1 one_pos)] with n hn
    rw [Real.dist_eq] at hn
    calc
      |a n| = |v + (a n - v)| := by congr 1; ring
      _ ≤ |v| + |a n - v| := abs_add_le _ _
      _ ≤ A := by dsimp [A]; linarith
  let η : ℝ := min 1 (ε / (2 * (|u| + 1)))
  have hη : 0 < η := by dsimp [η]; positivity
  have haη : ∀ᶠ n in atTop, |a n - v| < η := by
    filter_upwards [(Metric.tendsto_nhds.mp ha η hη)] with n hn
    simpa [Real.dist_eq] using hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [haA, haη] with n hnA hnη
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hηε : η * |u| ≤ ε / 2 := by
    have he : η ≤ ε / (2 * (|u| + 1)) := min_le_right _ _
    calc
      η * |u| ≤ (ε / (2 * (|u| + 1))) * |u| := by gcongr
      _ ≤ ε / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (|u| + 1))]
        nlinarith [abs_nonneg u]
  have heq : a n * F (k n) ω - v * u =
      a n * (F (k n) ω - u) + (a n - v) * u := by ring
  change ε < dist (a n * F (k n) ω) (v * u) at hω
  change δ ≤ dist (F (k n) ω) u
  rw [Real.dist_eq] at hω ⊢
  rw [heq] at hω
  by_contra! hnot
  have htri := abs_add_le (a n * (F (k n) ω - u)) ((a n - v) * u)
  rw [abs_mul, abs_mul] at htri
  have hfirst : |a n| * |F (k n) ω - u| < ε / 2 := by
    calc
      |a n| * |F (k n) ω - u| ≤ A * |F (k n) ω - u| := by gcongr
      _ < A * δ := by gcongr
      _ = ε / 2 := by dsimp [δ]; field_simp [hA.ne']
  have hsecond : |a n - v| * |u| < ε / 2 := by
    by_cases hu : u = 0
    · simp [hu, hε]
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hnη (abs_pos.mpr hu)) hηε
  have hfinal : |a n * (F (k n) ω - u) + (a n - v) * u| < ε := by
    linarith
  exact (not_lt_of_ge hω.le) hfinal

private theorem finite_norming_inv_sq (μ : PMF ℕ)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ))
    (hvar : 0 < variance (stepIntegerMeasure μ)) :
    Tendsto (fun n : ℕ => (n : ℝ) /
      (norming (stepIntegerMeasure μ) 2 n) ^ 2) atTop
      (𝓝 (2 / variance (stepIntegerMeasure μ))) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [norming_of_integrable_sq hsq, mul_pow, Real.sq_sqrt hvar.le,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hvar.ne']

private theorem finite_block_tail (μ : PMF ℕ)
    (hsq : Integrable (fun z : ℤ => (z : ℝ) ^ 2) (stepIntegerMeasure μ))
    {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 c))
    (hvar : 0 < variance (stepIntegerMeasure μ)) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => (Measure.pi fun _ : Fin (k n) => μ.toMeasure).real
        {u | ε < dist ((∑ i, (u i : ℝ) ^ 2) /
          (norming (stepIntegerMeasure μ) 2 n) ^ 2)
          (c * (2 + 2 * mean (stepIntegerMeasure μ) ^ 2 /
            variance (stepIntegerMeasure μ)))}) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ.toMeasure
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) ^ 2
  let u : ℝ := ∫ j : ℕ, (j : ℝ) ^ 2 ∂μ.toMeasure
  have htop : Tendsto k atTop atTop := nat_tendsto_of_ratio hc hk
  have hindep : Pairwise ((· ⟂ᵢ[P] ·) on Y) := by
    have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → ℕ) => ω i) P :=
      iIndepFun_infinitePi (X := fun _ (x : ℕ) => x) (by fun_prop)
    intro i j hij
    exact (hi.indepFun hij).comp (φ := fun j : ℕ => (j : ℝ) ^ 2)
      (ψ := fun j : ℕ => (j : ℝ) ^ 2) (by fun_prop) (by fun_prop)
  have hident : ∀ i, IdentDistrib (Y i) (Y 0) P P := by
    intro i
    have hc : IdentDistrib (fun ω : ℕ → ℕ => ω i) (fun ω : ℕ → ℕ => ω 0) P P := by
      refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
      change Measure.map (fun ω : ℕ → ℕ => ω i)
        (Measure.infinitePi fun _ : ℕ => μ.toMeasure) =
        Measure.map (fun ω : ℕ → ℕ => ω 0) (Measure.infinitePi fun _ : ℕ => μ.toMeasure)
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    exact hc.comp (by fun_prop : Measurable (fun j : ℕ => (j : ℝ) ^ 2))
  have hintY : Integrable (Y 0) P := by
    change Integrable ((fun j : ℕ => (j : ℝ) ^ 2) ∘ fun ω : ℕ → ℕ => ω 0) P
    exact (measurePreserving_eval_infinitePi
      (fun _ : ℕ => μ.toMeasure) 0).integrable_comp_of_integrable
      (integrable_nat_sq_of_integer hsq)
  have hae := strong_law_ae Y hintY hindep hident
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω) P := by
    fun_prop
  have hInt0 : (∫ ω, Y 0 ω ∂P) = u := by
    have hd : IdentDistrib (fun ω : ℕ → ℕ => ω 0) id P μ.toMeasure := by
      refine ⟨(measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable, ?_⟩
      change Measure.map (fun ω : ℕ → ℕ => ω 0)
        (Measure.infinitePi fun _ : ℕ => μ.toMeasure) = _
      rw [Measure.infinitePi_map_eval, Measure.map_id]
    exact (hd.comp (by fun_prop : Measurable (fun j : ℕ => (j : ℝ) ^ 2))).integral_eq
  have hF : TendstoInMeasure P
    (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i ω)
      atTop (fun _ => u) := tendstoInMeasure_of_tendsto_ae hmeas (by
    filter_upwards [hae] with ω hω
    simpa [Y, hInt0] using hω)
  let a : ℕ → ℝ := fun n => (k n : ℝ) / (norming (stepIntegerMeasure μ) 2 n) ^ 2
  have ha : Tendsto a atTop (𝓝 (c * (2 / variance (stepIntegerMeasure μ)))) := by
    have hprod := hk.mul (finite_norming_inv_sq μ hsq hvar)
    apply hprod.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    dsimp [a]
    field_simp
  have hu : u = variance (stepIntegerMeasure μ) + mean (stepIntegerMeasure μ) ^ 2 := by
    rw [show u = ∫ z, (z : ℝ) ^ 2 ∂stepIntegerMeasure μ by
      dsimp [u]
      rw [stepIntegerMeasure, integral_map (by fun_prop) (by fun_prop)]
      simp]
    exact integral_sq_eq_variance_add_mean_sq hsq
  have hmain := tendsto_measureReal_mul hF ha htop
  intro ε hε
  have hlim : c * (2 / variance (stepIntegerMeasure μ)) * u =
      c * (2 + 2 * mean (stepIntegerMeasure μ) ^ 2 / variance (stepIntegerMeasure μ)) := by
    rw [hu]
    field_simp [hvar.ne']
  rw [← hlim]
  apply (hmain ε hε).congr'
  filter_upwards with n
  let e : (ℕ → ℕ) → (Fin (k n) → ℕ) := fun ω i => ω i
  have hmap : Measure.map e P = Measure.pi fun _ : Fin (k n) => μ.toMeasure := by
    change Measure.map (fun (ω : ℕ → ℕ) (i : Fin (k n)) => ω (i : ℕ))
      (Measure.infinitePi fun _ : ℕ => μ.toMeasure) = _
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin (k n) => (i : ℕ))
      Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [show (Measure.pi fun _ : Fin (k n) => μ.toMeasure) = Measure.map e P by rw [hmap]]
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.of_discrete)]
  apply congrArg (fun s : Set (ℕ → ℕ) => (P s).toReal)
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, e, a, Y]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (ω i : ℝ) ^ 2) (k n)]
  simp [smul_eq_mul, div_eq_mul_inv, mul_assoc, Finset.mul_sum]
  by_cases hkn : k n = 0
  · simp [hkn]
  · have hkR : (k n : ℝ) ≠ 0 := by exact_mod_cast hkn
    have heq : (∑ x : Fin (k n), (k n : ℝ) *
        ((norming (stepIntegerMeasure μ) 2 n ^ 2)⁻¹ *
          ((k n : ℝ)⁻¹ * (ω x : ℝ) ^ 2))) =
        ∑ x : Fin (k n), (ω x : ℝ) ^ 2 * (norming (stepIntegerMeasure μ) 2 n ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hkR]
    rw [heq, Finset.sum_mul]

end BGW.Probability.BridgeConvergence.CriticalDriftSquares
