/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularDonsker
public import BGW.ContinuumTrees.BridgeConvergence.TriangularMoments
public import BGW.ContinuumTrees.BridgeConvergence.TriangularDensity
import BGW.StableTrees.StableProcessLimits
import BGW.Probability.SkorokhodRepresentation

/-!
# From centered triangular walks to moving endpoint-centered walks

The moving endpoint-centered path of a tilted row is an affine image of the centered step path:
a fixed rescaling plus a deterministic càdlàg path. The deterministic paths converge uniformly to a
linear drift, so the centered functional limit theorem transfers to the moving paths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees BGW.ContinuumTrees.BrownianD

/-- The path `t ↦ κ f(t) + g(t)`. -/
noncomputable def shiftScale (κ : ℝ) (g f : D 1 ℝ) : D 1 ℝ :=
  ⟨fun t => κ * f t + g t,
    ((isCadlag f).continuous_comp (continuous_const_mul κ)).add (isCadlag g)⟩

/-- Evaluation of `shiftScale`: its value at `t` is `κ f(t) + g(t)`. -/
theorem shiftScale_apply (κ : ℝ) (g f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    shiftScale κ g f t = κ * f t + g t := rfl

/-- A map into unit-interval paths is measurable as soon as all its evaluations are. -/
private theorem measurable_D_one_of_eval {α : Type*} [MeasurableSpace α] {F : α → D 1 ℝ}
    (hF : ∀ t, Measurable (fun x => F x t)) : Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (inferInstance : MeasurableSpace (D 1 ℝ)) ≤
    (inferInstance : MeasurableSpace α)
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
      dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (hF t).comap_le

/-- For fixed `κ` and `g`, the affine path map `f ↦ κ f + g` is measurable for the Borel
σ-algebra of the Skorokhod space `D 1 ℝ`. -/
theorem measurable_shiftScale (κ : ℝ) (g : D 1 ℝ) : Measurable (shiftScale κ g) :=
  measurable_D_one_of_eval fun t =>
    ((measurable_eval t).const_mul κ).add_const _

/-- **Affine transfer.** Weak convergence to a law carried by continuous paths survives the
rescaling `f ↦ κ f + g_n` when the deterministic paths `g_n` converge uniformly. -/
theorem tendsto_map_shiftScale {P : ℕ → ProbabilityMeasure (D 1 ℝ)}
    {Q : ProbabilityMeasure (D 1 ℝ)} (hPQ : Tendsto P atTop (𝓝 Q))
    (hQ : ∀ᵐ x ∂(Q : Measure (D 1 ℝ)),
      x ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) 1, ℝ) → D 1 ℝ))
    (κ : ℝ) {g : ℕ → D 1 ℝ} {g₀ : D 1 ℝ}
    (hg : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, |g n t - g₀ t| ≤ ε) :
    Tendsto (fun n => (P n).map (shiftScale κ (g n))) atTop
      (𝓝 (Q.map (shiftScale κ g₀))) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hPQ
  let V : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  have hYc : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Y ω ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) 1, ℝ) → D 1 ℝ) := by
    rw [← hYlaw] at hQ
    exact ae_of_ae_map hYm.aemeasurable hQ
  have hlim := tendsto_probabilityMeasure_map_of_ae_tendsto V
    (g := fun n ω => shiftScale κ (g n) (X n ω)) (f := fun ω => shiftScale κ g₀ (Y ω))
    (fun n => (measurable_shiftScale κ (g n)).comp (hXm n))
    ((measurable_shiftScale κ g₀).comp hYm) (by
      filter_upwards [hXY, hYc] with ω hω hωc
      obtain ⟨φ, hφ⟩ := hωc
      rw [← hφ] at hω ⊢
      have hsup := tendsto_iSup_dist_of_tendsto_ofContinuous hω
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (4 * (|κ| + 1))
      have hδ : 0 < δ := by positivity
      have hsupδ : ∀ᶠ n in atTop, (⨆ t, dist (X n ω t) (φ t)) < δ := by
        have h := Metric.tendsto_nhds.mp hsup δ hδ
        filter_upwards [h] with n hn
        rw [Real.dist_eq, sub_zero] at hn
        exact (le_abs_self _).trans_lt hn
      filter_upwards [hsupδ, hg (ε / 4) (by positivity)] with n hn hgn
      have hpt (t : Set.Icc (0 : ℝ) 1) : dist (X n ω t) (φ t) ≤ δ := by
        have hb := bddAbove_range_dist (X n ω) (ofContinuous φ) (OrderIso.refl _)
        exact (le_ciSup hb t).trans hn.le
      calc
        dist (shiftScale κ (g n) (X n ω)) (shiftScale κ g₀ (ofContinuous φ)) ≤
            ⨆ t, dist (shiftScale κ (g n) (X n ω) t)
              (shiftScale κ g₀ (ofContinuous φ) t) := dist_le_iSup_dist _ _
        _ ≤ |κ| * δ + ε / 4 := by
          apply ciSup_le
          intro t
          rw [shiftScale_apply, shiftScale_apply, Real.dist_eq]
          have h1 := hpt t
          rw [Real.dist_eq] at h1
          have h2 := hgn t
          change |κ * X n ω t + g n t - (κ * φ t + g₀ t)| ≤ _
          calc
            |κ * X n ω t + g n t - (κ * φ t + g₀ t)| =
                |κ * (X n ω t - φ t) + (g n t - g₀ t)| := by ring_nf
            _ ≤ |κ * (X n ω t - φ t)| + |g n t - g₀ t| := abs_add_le _ _
            _ = |κ| * |X n ω t - φ t| + |g n t - g₀ t| := by rw [abs_mul]
            _ ≤ |κ| * δ + ε / 4 := by gcongr
        _ < ε := by
          have hκδ : |κ| * δ ≤ ε / 4 := by
            have : |κ| * δ = ε / 4 * (|κ| / (|κ| + 1)) := by
              simp only [δ]
              field_simp
            rw [this]
            have hfrac : |κ| / (|κ| + 1) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            nlinarith
          linarith)
  have hleft (n : ℕ) : V.map (fun ω => shiftScale κ (g n) (X n ω)) =
      (P n).map (shiftScale κ (g n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hXlaw n, Measure.map_map (measurable_shiftScale κ (g n)) (hXm n)]
    rfl
  have hright : V.map (fun ω => shiftScale κ g₀ (Y ω)) = Q.map (shiftScale κ g₀) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [← hYlaw, Measure.map_map (measurable_shiftScale κ g₀) hYm]
    rfl
  simpa only [hleft, hright] using hlim

private theorem measurable_smul_brownianPath (c : ℝ≥0) (T : ℝ) :
    Measurable (fun ω => (c : ℝ) • brownianPath T ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (fun ω : ℝ≥0 → ℝ => brownian ⟨(t : ℝ), t.property.1⟩ ω -
      brownian 0 ω) := by fun_prop
  change Measurable (fun ω => (c : ℝ) * brownianPath T ω t)
  simpa [brownianPath] using hτ.const_mul (c : ℝ)

/-- Rescaling `√2 · B` by `1/√2` and adding the drift `t ↦ -c t` gives Brownian motion with
drift `-c`. -/
theorem map_shiftScale_wienerD_sqrt_two (c : ℝ) :
    (wienerD (NNReal.sqrt 2) 1).map (shiftScale (Real.sqrt 2)⁻¹ (linearPath (-c))) =
      (wienerD 1 1).map (driftPath c) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [coe_wienerD, coe_wienerD]
  change Measure.map (shiftScale (Real.sqrt 2)⁻¹ (linearPath (-c))) (Measure.map ofContinuous
      (Measure.map (fun ω => ((NNReal.sqrt 2 : ℝ≥0) : ℝ) • brownianPath 1 ω) gaussianLimit)) =
    Measure.map (driftPath c) (Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath 1 ω) gaussianLimit))
  rw [Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_smul_brownianPath _ 1),
    Measure.map_map (measurable_shiftScale _ _)
      (BGW.Skorokhod.measurable_ofContinuous.comp (measurable_smul_brownianPath _ 1)),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous (measurable_smul_brownianPath _ 1),
    Measure.map_map (measurable_driftPath c)
      (BGW.Skorokhod.measurable_ofContinuous.comp (measurable_smul_brownianPath _ 1))]
  congr 1
  funext ω
  ext t
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  change (Real.sqrt 2)⁻¹ * (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * brownianPath 1 ω t) + -c * (t : ℝ) =
    ((1 : ℝ≥0) : ℝ) * brownianPath 1 ω t - c * (t : ℝ)
  rw [Real.coe_sqrt, NNReal.coe_ofNat, NNReal.coe_one]
  field_simp
  ring

private theorem partialSum_sub_const (x : ℕ → ℝ) (c : ℝ) (K : ℕ) :
    partialSum (fun i => x i - c) K = partialSum x K - K * c := by
  simp [partialSum, Finset.sum_sub_distrib]

private theorem partialSum_const (c : ℝ) (K : ℕ) :
    partialSum (fun _ => c) K = K * c := by
  simp [partialSum]

private theorem bulkNorm_eq {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    bulkNorm σ n = σ * Real.sqrt n := by
  rw [bulkNorm, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hσ.le, mul_comm]

/-- The deterministic part of the moving path in row `n`. -/
noncomputable def movingDrift (m : ℕ) (B : ℝ) (n : ℕ) (mean : ℝ) : D 1 ℝ :=
  driftPath ((m : ℝ) / B) (realStepPath 1 n B (fun _ => mean))

/-- Pathwise decomposition of the moving endpoint-centered path. -/
private theorem movingWalkPath_eq_shiftScale (m : ℕ) {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    (mean : ℝ) (ω : ℕ → ℕ) :
    movingWalkPath m (bulkNorm σ n) n ω =
      shiftScale (Real.sqrt 2)⁻¹ (movingDrift m (bulkNorm σ n) n mean)
        (realStepPath 1 n (σ / Real.sqrt 2 * Real.sqrt n) (fun i => (ω i : ℝ) - mean)) := by
  ext t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [shiftScale_apply]
  change partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * t⌋₊ / bulkNorm σ n -
      (m : ℝ) / bulkNorm σ n * (t : ℝ) =
    (Real.sqrt 2)⁻¹ * (partialSum (fun i => (ω i : ℝ) - mean) ⌊(n : ℝ) * t⌋₊ /
      (σ / Real.sqrt 2 * Real.sqrt n)) +
      (partialSum (fun _ => mean) ⌊(n : ℝ) * t⌋₊ / bulkNorm σ n -
        (m : ℝ) / bulkNorm σ n * (t : ℝ))
  rw [partialSum_sub_const, partialSum_const, bulkNorm_eq hσ]
  field_simp
  ring

/-- Uniform convergence of the deterministic parts to the linear drift `t ↦ -(lambda/σ) t`. -/
theorem movingDrift_uniform {m : ℕ → ℕ} {mean : ℕ → ℝ} {σ lambda : ℝ} (hσ : 0 < σ)
    (hmean0 : ∀ n, 0 ≤ mean n) {L : ℝ} (hmean : Tendsto mean atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * mean n) / Real.sqrt (n : ℝ)) atTop
      (𝓝 lambda)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ t,
      |movingDrift (m n) (bulkNorm σ n) n (mean n) t - linearPath (-(lambda / σ)) t| ≤ ε := by
  intro ε hε
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he1 : Tendsto (fun n => mean n / σ * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (hmean.div_const σ).mul hinv
  have he2 : Tendsto (fun n => |lambda - ((m n : ℝ) - (n : ℝ) * mean n) /
      Real.sqrt (n : ℝ)| / σ) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := lambda)).sub hend).abs.div_const σ
    simpa using h
  have he := he1.add he2
  rw [add_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds hε), eventually_ge_atTop 1] with n hn hn1 t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := hsqpos.ne'
  set x : ℝ := (t : ℝ) with hx
  have hx0 : 0 ≤ x := t.property.1
  have hx1 : x ≤ 1 := t.property.2
  set K : ℕ := ⌊(n : ℝ) * x⌋₊ with hK
  have hKle : (K : ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hKgt : (n : ℝ) * x - 1 < K := Nat.sub_one_lt_floor _
  set h : ℝ := ((m n : ℝ) - (n : ℝ) * mean n) / Real.sqrt (n : ℝ) with hh
  have hm : (m n : ℝ) = h * Real.sqrt n + n * mean n := by
    rw [hh]; field_simp; ring
  have hdiff : movingDrift (m n) (bulkNorm σ n) n (mean n) t - linearPath (-(lambda / σ)) t =
      ((K : ℝ) - n * x) * (mean n / σ * (Real.sqrt (n : ℝ))⁻¹) + (lambda - h) * x / σ := by
    change partialSum (fun _ => mean n) K / bulkNorm σ n - (m n : ℝ) / bulkNorm σ n * x -
        (-(lambda / σ) * x) = _
    rw [partialSum_const, bulkNorm_eq hσ, hm]
    have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn'.le).symm
    field_simp
    rw [hnsq]
    ring
  rw [hdiff]
  have hA : |((K : ℝ) - n * x) * (mean n / σ * (Real.sqrt (n : ℝ))⁻¹)| ≤
      mean n / σ * (Real.sqrt (n : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (by have := hmean0 n; positivity : (0 : ℝ) ≤
      mean n / σ * (Real.sqrt (n : ℝ))⁻¹)]
    have : |(K : ℝ) - n * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hpos : (0 : ℝ) ≤ mean n / σ * (Real.sqrt (n : ℝ))⁻¹ := by
      have := hmean0 n; positivity
    nlinarith
  have hB : |(lambda - h) * x / σ| ≤ |lambda - h| / σ := by
    rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_nonneg hx0]
    apply div_le_div_of_nonneg_right _ hσ.le
    nlinarith [abs_nonneg (lambda - h)]
  calc
    _ ≤ |((K : ℝ) - n * x) * (mean n / σ * (Real.sqrt (n : ℝ))⁻¹)| +
        |(lambda - h) * x / σ| := abs_add_le _ _
    _ ≤ mean n / σ * (Real.sqrt (n : ℝ))⁻¹ + |lambda - h| / σ := add_le_add hA hB
    _ ≤ ε := hn

/-- The tilted iid law, centered coordinatewise, is the iid law of the centered real row. -/
private theorem map_natIidLaw_center (ν : PMF ℕ) :
    Measure.map (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) - stepMean ν)
        (natIidLaw ν : Measure (ℕ → ℕ)) =
      (iidLaw (centeredRealLaw ν) : Measure (ℕ → ℝ)) := by
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν.toMeasure)
    (f := fun _ (k : ℕ) => (k : ℝ) - stepMean ν) (fun _ => measurable_of_countable _)

/-- In every row `n ≥ 1`, the moving law is the affine image of the centered step-path law. -/
theorem movingWalkLaw_eq_map_shiftScale (ν : ℕ → PMF ℕ) (m : ℕ → ℕ) {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 1 ≤ n) :
    movingWalkLaw ν m (bulkNorm σ) n =
      (stepPathLaw (centeredRealLaw (ν n)) 1 (fun n => σ / Real.sqrt 2 * Real.sqrt n) n).map
        (shiftScale (Real.sqrt 2)⁻¹
          (movingDrift (m n) (bulkNorm σ n) n (stepMean (ν n)))) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [movingWalkLaw, ProbabilityMeasure.toMeasure_map]
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i => (ω i : ℝ) - stepMean (ν n)
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (ν n))).comp
      (measurable_pi_apply i)
  have hfun : movingWalkPath (m n) (bulkNorm σ n) n =
      shiftScale (Real.sqrt 2)⁻¹ (movingDrift (m n) (bulkNorm σ n) n (stepMean (ν n))) ∘
        realStepPath 1 n (σ / Real.sqrt 2 * Real.sqrt n) ∘ ctr := by
    funext ω
    exact movingWalkPath_eq_shiftScale (m n) hσ hn _ ω
  rw [hfun, coe_stepPathLaw, ← map_natIidLaw_center,
    Measure.map_map (measurable_realStepPath 1 n _) hctr,
    Measure.map_map (measurable_shiftScale _ _)
      ((measurable_realStepPath 1 n _).comp hctr)]

end BGW.Probability.BridgeConvergence
