/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux

/-!
# Prefix density of the Brownian bridge with respect to drifted Brownian motion

The bridge prefix density with respect to standard Brownian motion is transported to Brownian
motion with a linear drift. On a finite set of times the path splits into the endpoint-adjusted
residual, which the drift does not change, and the independent Gaussian endpoint; the drift only
shifts the endpoint law, which is compensated by an explicit Gaussian tilt (a Cameron–Martin
identity on the prefix).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.ContinuumTrees.BrownianD

private theorem withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.map g).withDensity f = (μ.withDensity (fun x => f (g x))).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs),
    setLIntegral_map hs hf hg]

/-- A probability law on `D T ℝ` equals any measure with the same finite-dimensional laws. -/
private theorem eq_of_map_eval_eq {T : ℝ} (hT : 0 ≤ T) (μ ν : Measure (D T ℝ))
    [IsProbabilityMeasure μ]
    (h : ∀ s : Finset (Set.Icc (0 : ℝ) T),
      μ.map (fun f : D T ℝ => fun t : s => f t) = ν.map (fun f : D T ℝ => fun t : s => f t)) :
    μ = ν := by
  have hev (s : Finset (Set.Icc (0 : ℝ) T)) :
      Measurable (fun f : D T ℝ => fun t : s => f t) :=
    Measurable.of_eval fun t => measurable_eval t.val
  have hν : IsProbabilityMeasure ν := by
    constructor
    have h0 := congrArg (fun m : Measure _ => m Set.univ) (h ∅)
    simp only [Measure.map_apply (hev ∅) MeasurableSet.univ, Set.preimage_univ,
      measure_univ] at h0
    exact h0.symm
  let P : ProbabilityMeasure (D T ℝ) := ⟨μ, inferInstance⟩
  let Q : ProbabilityMeasure (D T ℝ) := ⟨ν, hν⟩
  have hPQ : P = Q := by
    apply ext_of_finiteDimensional (S := Set.univ) dense_univ hT (by simp)
    intro s _
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact h s
  exact congrArg (fun R : ProbabilityMeasure (D T ℝ) => (R : Measure (D T ℝ))) hPQ

private theorem measurable_unitScaledBrownianPath (T : ℝ) :
    Measurable (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath T ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hτ : Measurable (fun ω : ℝ≥0 → ℝ => brownian ⟨(t : ℝ), t.property.1⟩ ω -
      brownian 0 ω) := by fun_prop
  change Measurable (fun ω => ((1 : ℝ≥0) : ℝ) * brownianPath T ω t)
  simpa [brownianPath] using hτ

/-- Standard Brownian motion on `[0,1]` restricts to standard Brownian motion on `[0,A]`. -/
private theorem map_restrict_wienerD_one {A : ℝ} (hA : A ≤ 1) :
    (wienerD 1 1 : Measure (D 1 ℝ)).map (restrict (E := ℝ) hA) =
      (wienerD 1 A : Measure (D A ℝ)) := by
  rw [coe_wienerD, coe_wienerD]
  change Measure.map (restrict (E := ℝ) hA) (Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath 1 ω) gaussianLimit)) =
    Measure.map ofContinuous
      (Measure.map (fun ω => ((1 : ℝ≥0) : ℝ) • brownianPath A ω) gaussianLimit)
  rw [Measure.map_map BGW.Skorokhod.measurable_ofContinuous
      (measurable_unitScaledBrownianPath 1),
    Measure.map_map (BGW.Skorokhod.measurable_restrict hA)
      (BGW.Skorokhod.measurable_ofContinuous.comp (measurable_unitScaledBrownianPath 1)),
    Measure.map_map BGW.Skorokhod.measurable_ofContinuous
      (measurable_unitScaledBrownianPath A)]
  congr 1

/-- The value of standard Brownian motion at time `A` is centered Gaussian with variance `A`. -/
private theorem map_eval_wienerD_one {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) :
    (wienerD 1 1 : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f ⟨A, hA0, hA1⟩) =
      gaussianReal 0 A.toNNReal := by
  let e : Set.Icc (0 : ℝ) 1 := ⟨A, hA0, hA1⟩
  have hEval : Measurable (fun f : D 1 ℝ => f e) := measurable_eval e
  have hvar : Var[fun f : D 1 ℝ => f e; (wienerD 1 1 : Measure (D 1 ℝ))] = A := by
    rw [← covariance_self hEval.aemeasurable, covariance_eval_wienerD, min_self]
    simp [e]
  have hmap := (isGaussianProcess_eval_wienerD 1 1).hasGaussianLaw_eval e
    |>.map_eq_gaussianReal
  rw [integral_eval_wienerD, hvar] at hmap
  exact hmap

private theorem indepFun_residual_endpoint_wienerD_one {A : ℝ} (hA : 0 < A) (hA1 : A ≤ 1)
    (s : Finset (Set.Icc (0 : ℝ) A)) :
    IndepFun
      (fun f : D 1 ℝ => fun t : s =>
        f ⟨t.val, t.val.2.1, t.val.2.2.trans hA1⟩ - ((t.val : ℝ) / A) * f ⟨A, hA.le, hA1⟩)
      (fun f : D 1 ℝ => f ⟨A, hA.le, hA1⟩) (wienerD 1 1 : Measure (D 1 ℝ)) := by
  refine indepFun_residual_endpoint (X := fun t : Set.Icc (0 : ℝ) 1 => fun f : D 1 ℝ => f t)
    (isGaussianProcess_eval_wienerD 1 1) (fun t => measurable_eval t)
    (fun t : s => (⟨t.val, t.val.2.1, t.val.2.2.trans hA1⟩ : Set.Icc (0 : ℝ) 1))
    ⟨A, hA.le, hA1⟩ (fun t => (t.val : ℝ) / A) ?_
  intro t
  rw [covariance_eval_wienerD, covariance_eval_wienerD]
  have ht : ((t.val : ℝ)) ≤ A := t.val.2.2
  simp only [NNReal.coe_one, one_pow, one_mul, min_self]
  rw [min_eq_left ht]
  field_simp

/-- The drift tilt of the Gaussian endpoint density. -/
private theorem gaussianPDFReal_mul_tilt {A : ℝ} (hA : 0 < A) (hA1 : A < 1) (c x : ℝ) :
    gaussianPDFReal 0 A.toNNReal x * prefixDensity 1 A x =
      gaussianPDFReal (-(c * A)) A.toNNReal x *
        (normalDensity (1 ^ 2 * (1 - A)) (c * (1 - A) - x) / normalDensity (1 ^ 2) c) := by
  have hq : 0 < 1 - A := by linarith
  have hv1 : ((BGW.ContinuumTrees.BrownianD.variance 1 (1 - A) : ℝ≥0) : ℝ) = 1 - A := by
    simp [BGW.ContinuumTrees.BrownianD.variance, Real.coe_toNNReal _ hq.le]
  have hv2 : ((BGW.ContinuumTrees.BrownianD.variance 1 1 : ℝ≥0) : ℝ) = 1 := by
    simp [BGW.ContinuumTrees.BrownianD.variance]
  simp only [prefixDensity, normalDensity, gaussianPDFReal_def, hv1, hv2,
    Real.coe_toNNReal _ hA.le, sub_zero, one_pow, one_mul, mul_one, sub_neg_eq_add, neg_sq,
    zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
  have e1 : Real.exp (-(x + c * A) ^ 2 / (2 * A)) =
      Real.exp (-x ^ 2 / (2 * A)) * Real.exp (-(c * x) - c ^ 2 * A / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have e2 : Real.exp (-(c * (1 - A) - x) ^ 2 / (2 * (1 - A))) =
      Real.exp (-x ^ 2 / (2 * (1 - A))) * Real.exp (c * x - c ^ 2 * (1 - A) / 2) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have e3 : Real.exp (-c ^ 2 / 2) =
      Real.exp (-(c * x) - c ^ 2 * A / 2) * Real.exp (c * x - c ^ 2 * (1 - A) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e1, e2, e3]
  have h1 : √(2 * Real.pi * A) ≠ 0 := by positivity
  have h2 : √(2 * Real.pi * (1 - A)) ≠ 0 := by positivity
  have h3 : √(2 * Real.pi) ≠ 0 := by positivity
  have h4 := Real.exp_pos (-(c * x) - c ^ 2 * A / 2)
  have h5 := Real.exp_pos (c * x - c ^ 2 * (1 - A) / 2)
  field_simp

/-- The endpoint weights of the bridge with respect to Brownian motion, and with respect to
Brownian motion with drift `-c`, produce the same endpoint law. -/
private theorem gaussian_endpoint_tilt {A : ℝ} (hA : 0 < A) (hA1 : A < 1) (c : ℝ) :
    (gaussianReal 0 A.toNNReal).withDensity
        (fun x => ENNReal.ofReal (prefixDensity 1 A x)) =
      (gaussianReal (-(c * A)) A.toNNReal).withDensity
        (fun x => ENNReal.ofReal
          (normalDensity (1 ^ 2 * (1 - A)) (c * (1 - A) - x) / normalDensity (1 ^ 2) c)) := by
  have hv : A.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hA).ne'
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal (prefixDensity 1 A x)) := by
    fun_prop [prefixDensity]
  have hm2 : Measurable (fun x : ℝ => ENNReal.ofReal
      (normalDensity (1 ^ 2 * (1 - A)) (c * (1 - A) - x) / normalDensity (1 ^ 2) c)) := by
    fun_prop [normalDensity]
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm1,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hm2]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_mul_tilt hA hA1]

/-- Cameron–Martin form of the bridge prefix density, for an arbitrary linear drift. -/
theorem prefixLaw_bridgeD_eq_withDensity_drift (c : ℝ) {a : ℝ≥0}
    (ha : a ∈ Ioo (0 : ℝ≥0) 1) :
    ((prefixLaw (bridgeD 1) a ha.2.le : ProbabilityMeasure (D (a : ℝ) ℝ)) :
        Measure (D (a : ℝ) ℝ)) =
      ((prefixLaw ((wienerD 1 1).map (driftPath c)) a ha.2.le :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).withDensity
        (fun x => ENNReal.ofReal (gaussianPrefixDensity 1 c a x)) := by
  set A : ℝ := (a : ℝ) with hAdef
  have hA : 0 < A := ha.1
  have hA1 : A < 1 := by exact_mod_cast ha.2
  have hle : A ≤ 1 := hA1.le
  have hr : Measurable (restrict (E := ℝ) hle) := BGW.Skorokhod.measurable_restrict hle
  have hd : Measurable (driftPath c) := measurable_driftPath c
  let e₀ : Set.Icc (0 : ℝ) A := ⟨A, hA.le, le_rfl⟩
  let e₁ : Set.Icc (0 : ℝ) 1 := ⟨A, hA.le, hle⟩
  let h : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (prefixDensity 1 A x)
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal
    (normalDensity (1 ^ 2 * (1 - A)) (c * (1 - A) - x) / normalDensity (1 ^ 2) c)
  have hh : Measurable h := by fun_prop [prefixDensity]
  have hg : Measurable g := by fun_prop [normalDensity]
  have hLHS : ((prefixLaw (bridgeD 1) a ha.2.le : ProbabilityMeasure (D A ℝ)) :
      Measure (D A ℝ)) =
      ((wienerD 1 1 : Measure (D 1 ℝ)).map (restrict (E := ℝ) hle)).withDensity
        (fun f => h (f e₀)) := by
    simp only [prefixLaw, ProbabilityMeasure.toMeasure_map]
    rw [map_restrict_bridgeD_eq_withDensity one_ne_zero hA.le hA1,
      map_restrict_wienerD_one hle]
  have hRHS : ((prefixLaw ((wienerD 1 1).map (driftPath c)) a ha.2.le :
      ProbabilityMeasure (D A ℝ)) : Measure (D A ℝ)).withDensity
        (fun x => ENNReal.ofReal (gaussianPrefixDensity 1 c a x)) =
      ((wienerD 1 1 : Measure (D 1 ℝ)).map (restrict (E := ℝ) hle ∘ driftPath c)).withDensity
        (fun f => g (f e₀)) := by
    simp only [prefixLaw, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hr hd]
    rfl
  rw [hLHS, hRHS, withDensity_map_eq _ hr (fun f => h (f e₀)) (hh.comp (measurable_eval e₀)),
    withDensity_map_eq _ (hr.comp hd) (fun f => g (f e₀)) (hg.comp (measurable_eval e₀))]
  have : IsProbabilityMeasure (((wienerD 1 1 : Measure (D 1 ℝ)).withDensity
      (fun x => h (restrict (E := ℝ) hle x e₀))).map (restrict (E := ℝ) hle)) := by
    rw [← withDensity_map_eq _ hr (fun f => h (f e₀)) (hh.comp (measurable_eval e₀)),
      map_restrict_wienerD_one hle, ← map_restrict_bridgeD_eq_withDensity one_ne_zero hA.le hA1]
    infer_instance
  apply eq_of_map_eval_eq hA.le
  intro s
  have hev : Measurable (fun f : D A ℝ => fun t : s => f t) :=
    Measurable.of_eval fun t => measurable_eval t.val
  let R : D 1 ℝ → s → ℝ := fun f t =>
    f ⟨t.val, t.val.2.1, t.val.2.2.trans hle⟩ - ((t.val : ℝ) / A) * f e₁
  let X : D 1 ℝ → ℝ := fun f => f e₁
  let Y : D 1 ℝ → ℝ := fun f => f e₁ - c * A
  let comb : (s → ℝ) × ℝ → s → ℝ := fun p t => p.1 t + ((t.val : ℝ) / A) * p.2
  have hR : Measurable R := Measurable.of_eval fun t =>
    (measurable_eval _).sub ((measurable_eval e₁).const_mul _)
  have hX : Measurable X := measurable_eval e₁
  have hY : Measurable Y := hX.sub_const _
  have hcomb : Measurable comb := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add (measurable_snd.const_mul _)
  have hindX : IndepFun R X (wienerD 1 1 : Measure (D 1 ℝ)) :=
    indepFun_residual_endpoint_wienerD_one hA hle s
  have hindY : IndepFun R Y (wienerD 1 1 : Measure (D 1 ℝ)) :=
    hindX.comp measurable_id (measurable_id.sub_const _)
  have hfunL : (fun f : D A ℝ => fun t : s => f t) ∘ restrict (E := ℝ) hle =
      comb ∘ fun f => (R f, X f) := by
    funext f t
    exact (sub_add_cancel _ _).symm
  have hfunR : (fun f : D A ℝ => fun t : s => f t) ∘ (restrict (E := ℝ) hle ∘ driftPath c) =
      comb ∘ fun f => (R f, Y f) := by
    funext f t
    calc _ = f ⟨(t.val : ℝ), t.val.2.1, t.val.2.2.trans hle⟩ - c * (t.val : ℝ) := rfl
      _ = _ := by
        simp only [Function.comp_apply, comb, R, Y]
        field_simp
        ring
  have hwL : (fun x : D 1 ℝ => h (restrict (E := ℝ) hle x e₀)) = fun f => h (X f) := rfl
  have hwR : (fun x : D 1 ℝ => g ((restrict (E := ℝ) hle ∘ driftPath c) x e₀)) =
      fun f => g (Y f) := rfl
  rw [Measure.map_map hev hr, Measure.map_map hev (hr.comp hd), hfunL, hfunR, hwL, hwR,
    ← Measure.map_map hcomb (hR.prodMk hX), ← Measure.map_map hcomb (hR.prodMk hY),
    map_withDensity_pair_indep R X hR hX hindX h hh,
    map_withDensity_pair_indep R Y hR hY hindY g hg]
  congr 2
  have hXlaw : (wienerD 1 1 : Measure (D 1 ℝ)).map X = gaussianReal 0 A.toNNReal :=
    map_eval_wienerD_one hA.le hle
  have hYlaw : (wienerD 1 1 : Measure (D 1 ℝ)).map Y =
      gaussianReal (-(c * A)) A.toNNReal := by
    have hY' : Y = (fun x => x - c * A) ∘ X := rfl
    rw [hY', ← Measure.map_map (measurable_id'.sub_const (c * A)) hX, hXlaw,
      gaussianReal_map_sub_const]
    simp
  rw [hXlaw, hYlaw]
  exact gaussian_endpoint_tilt hA hA1 c

end BGW.Probability.BridgeConvergence
