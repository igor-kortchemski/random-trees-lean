/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridge
public import BGW.ContinuumTrees.VervaatBridge
public import BGW.ContinuumTrees.StandardBrownianExcursionAuxDefs

import BGW.ContinuumTrees.StandardBrownianExcursionAuxGrid
import BGW.ContinuumTrees.StandardBrownianExcursionAuxRadial
import BGW.ContinuumTrees.StandardBrownianExcursionAuxIdentification
import BGW.ContinuumTrees.BrownianPathRegularity
import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum

/-!
# Standard Brownian excursion and the Brownian CRT

The standard duration-one excursion is the pointwise Euclidean radius of three independent
standard Brownian bridges from zero to zero. A uniform circular shift, centered at its new
origin, recovers the bridge law. The Vervaat transform gives the forward law identity.
The CRT codes twice the excursion, with root at time zero and Lebesgue pushforward mass.

The grid densities `Identification.bridgeGridDensity` and `Identification.radialGridDensity`
and the rotation `Identification.centeredRotate` live in `StandardBrownianExcursionAuxDefs`,
which this module re-exports, so that the auxiliary Stage C proof can use them.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory BGW.MetricMeasure
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion

/-- The continuous path of Euclidean radii of three real paths. -/
noncomputable def radialPath (b : Fin 3 → C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun t := Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2)
  continuous_toFun := by fun_prop

/-- The radius evaluates pointwise to the Euclidean norm of its three coordinates. -/
@[simp] theorem radialPath_apply (b : Fin 3 → C(unitInterval, ℝ)) (t : unitInterval) :
    radialPath b t = Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2) := rfl

/-- The radius construction is continuous for the uniform topology on paths. -/
@[fun_prop] theorem continuous_radialPath : Continuous radialPath := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h (i : Fin 3) : Continuous
      (fun p : (Fin 3 → C(unitInterval, ℝ)) × unitInterval => p.1 i p.2) :=
    continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  change Continuous (fun p : (Fin 3 → C(unitInterval, ℝ)) × unitInterval =>
    Real.sqrt ((p.1 0 p.2) ^ 2 + (p.1 1 p.2) ^ 2 + (p.1 2 p.2) ^ 2))
  fun_prop

/-- The Euclidean radius construction is measurable on triples of continuous paths. -/
@[fun_prop] theorem measurable_radialPath : Measurable radialPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h (i : Fin 3) : Measurable (fun b : Fin 3 → C(unitInterval, ℝ) => b i t) :=
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  change Measurable (fun b : Fin 3 → C(unitInterval, ℝ) =>
    Real.sqrt ((b 0 t) ^ 2 + (b 1 t) ^ 2 + (b 2 t) ^ 2))
  fun_prop

/-- The duration-one BES(3) bridge law from zero to zero, constructed as the radius of three
independent scalar bridges. Its support property is `ae_endpoints_nonneg` and its identification
with the Vervaat law is `law_eq_vervaatBridge`. -/
noncomputable def law : ProbabilityMeasure C(unitInterval, ℝ) :=
  let bridges : ProbabilityMeasure (Fin 3 → C(unitInterval, ℝ)) :=
    ⟨Measure.pi (fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))),
      inferInstance⟩
  bridges.map radialPath

/-- The excursion measure is the radial image of the product of three bridge measures. -/
@[simp] theorem coe_law :
    (law : Measure C(unitInterval, ℝ)) =
      (Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ))).map
        radialPath := rfl

/-- The standard excursion starts and ends at zero and is nonnegative at all times a.s. -/
theorem ae_endpoints_nonneg :
    ∀ᵐ e ∂(law : Measure C(unitInterval, ℝ)),
      e 0 = 0 ∧ e 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ e t := by
  have hclosed : IsClosed {e : C(unitInterval, ℝ) |
      e 0 = 0 ∧ e 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ e t} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      ((isClosed_eq (continuous_eval_const 1) continuous_const).inter
        (isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)))
  rw [coe_law, ae_map_iff measurable_radialPath.aemeasurable hclosed.measurableSet]
  have hcoord (i : Fin 3) : ∀ᵐ b ∂(Measure.pi fun _ : Fin 3 =>
      (BrownianBridge.law : Measure C(unitInterval, ℝ))), b i 0 = 0 ∧ b i 1 = 0 :=
    (measurePreserving_eval (fun _ : Fin 3 =>
      (BrownianBridge.law : Measure C(unitInterval, ℝ))) i).quasiMeasurePreserving.ae
      BrownianBridge.ae_endpoints
  filter_upwards [hcoord 0, hcoord 1, hcoord 2] with b h0 h1 h2
  refine ⟨?_, ?_, fun t => Real.sqrt_nonneg _⟩
  · simp [h0.1, h1.1, h2.1]
  · simp [h0.2, h1.2, h2.2]

/-- The midpoint of the unit interval. -/
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩

private theorem integral_bridge_eval_sq (t : unitInterval) :
    ∫ f : C(unitInterval, ℝ), f t ^ 2 ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)) =
      (t : ℝ) - (t : ℝ) ^ 2 := by
  have hm : AEMeasurable (fun f : C(unitInterval, ℝ) => f t)
      (BrownianBridge.law : Measure C(unitInterval, ℝ)) :=
    (ContinuousMap.measurable_eval t).aemeasurable
  have hcov := BrownianBridge.covariance_eval t t
  rw [covariance_self hm, variance_eq_integral hm, BrownianBridge.integral_eval,
    min_self] at hcov
  simpa only [sub_zero, pow_two] using hcov

private theorem memLp_bridge_eval (t : unitInterval) :
    MemLp (fun f : C(unitInterval, ℝ) => f t) 2
      (BrownianBridge.law : Measure C(unitInterval, ℝ)) :=
  (BrownianBridge.isGaussianProcess_eval.hasGaussianLaw_eval t).memLp_two

private theorem integral_pi_eval_sq (i : Fin 3) (t : unitInterval) :
    ∫ b : Fin 3 → C(unitInterval, ℝ), b i t ^ 2 ∂(Measure.pi fun _ : Fin 3 =>
      (BrownianBridge.law : Measure C(unitInterval, ℝ))) = (t : ℝ) - (t : ℝ) ^ 2 := by
  have hp := measurePreserving_eval (fun _ : Fin 3 =>
    (BrownianBridge.law : Measure C(unitInterval, ℝ))) i
  have hint := integral_map (f := fun f : C(unitInterval, ℝ) => f t ^ 2)
    (μ := Measure.pi fun _ : Fin 3 => (BrownianBridge.law : Measure C(unitInterval, ℝ)))
    hp.measurable.aemeasurable
    ((ContinuousMap.measurable_eval t).pow_const 2).aestronglyMeasurable
  rw [hp.map_eq, integral_bridge_eval_sq t] at hint
  exact hint.symm

private theorem integrable_pi_eval_sq (i : Fin 3) (t : unitInterval) :
    Integrable (fun b : Fin 3 → C(unitInterval, ℝ) => b i t ^ 2) (Measure.pi fun _ : Fin 3 =>
      (BrownianBridge.law : Measure C(unitInterval, ℝ))) := by
  have hp := measurePreserving_eval (fun _ : Fin 3 =>
    (BrownianBridge.law : Measure C(unitInterval, ℝ))) i
  have h := (memLp_bridge_eval t).integrable_sq
  rw [← hp.map_eq] at h
  exact h.comp_measurable hp.measurable

private theorem integral_law_eval_sq (t : unitInterval) :
    ∫ e, e t ^ 2 ∂(law : Measure C(unitInterval, ℝ)) = 3 * ((t : ℝ) - (t : ℝ) ^ 2) := by
  rw [coe_law, integral_map measurable_radialPath.aemeasurable
    ((ContinuousMap.measurable_eval t).pow_const 2).aestronglyMeasurable]
  have hsq (b : Fin 3 → C(unitInterval, ℝ)) : radialPath b t ^ 2 =
      b 0 t ^ 2 + b 1 t ^ 2 + b 2 t ^ 2 := by
    rw [radialPath_apply, Real.sq_sqrt (by positivity)]
  simp_rw [hsq]
  rw [integral_add (f := fun b : Fin 3 → C(unitInterval, ℝ) => b 0 t ^ 2 + b 1 t ^ 2)
      ((integrable_pi_eval_sq 0 t).add (integrable_pi_eval_sq 1 t))
      (integrable_pi_eval_sq 2 t),
    integral_add (integrable_pi_eval_sq 0 t) (integrable_pi_eval_sq 1 t),
    integral_pi_eval_sq, integral_pi_eval_sq, integral_pi_eval_sq]
  ring

/-- The squared midpoint radius is integrable under the standard excursion law. -/
theorem integrable_eval_half_sq :
    Integrable (fun e : C(unitInterval, ℝ) =>
      e (⟨1 / 2, by norm_num⟩ : unitInterval) ^ 2)
      (law : Measure C(unitInterval, ℝ)) := by
  apply Integrable.of_integral_ne_zero
  change ∫ e, e half ^ 2 ∂(law : Measure C(unitInterval, ℝ)) ≠ 0
  rw [integral_law_eval_sq]
  norm_num [half]

/-- The squared midpoint radius has mean `3/4`. -/
theorem integral_eval_half_sq :
    (∫ e, e (⟨1 / 2, by norm_num⟩ : unitInterval) ^ 2
      ∂(law : Measure C(unitInterval, ℝ))) = 3 / 4 := by
  change ∫ e, e half ^ 2 ∂(law : Measure C(unitInterval, ℝ)) = 3 / 4
  rw [integral_law_eval_sq]
  norm_num [half]

namespace Identification

open GridAux Radial

section StageA

/-!
### Stage A: the scalar bridge on a grid

The grid values of the bridge are an invertible linear image of the Gaussian increments of the
constructed Brownian motion (`GridAux`). The Gaussian product density splits off a standard
Gaussian factor in the terminal sum, which integrates to one.
-/

variable {n : ℕ}

private theorem bridgeGridDensity_eq (t : Fin n → unitInterval) (x : Fin n → ℝ) :
    bridgeGridDensity t x = ENNReal.ofReal ((∏ k : Fin (n + 1),
      gaussianPDFReal 0 (gridTime t (k + 1) - gridTime t k).toNNReal
        (gridValue x (k + 1) - gridValue x k)) / gaussianPDFReal 0 1 0) := by
  unfold bridgeGridDensity
  simp only [times_eq, values_eq, Fin.val_succ, Fin.val_castSucc]

private theorem shear_density (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (z : (Fin n → ℝ) × ℝ) :
    (∏ k : Fin (n + 1), gaussianPDF 0 (gridTime t (k + 1) - gridTime t k).toNNReal
      (gridShear t z k)) = bridgeGridDensity t z.1 * gaussianPDF 0 1 z.2 := by
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _]
  simp_rw [gridShear_apply]
  rw [prod_pdf_shift t ht hint, bridgeGridDensity_eq, ENNReal.ofReal_mul]
  exact div_nonneg (Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _)
    (gaussianPDFReal_nonneg _ _ _)

end StageA

/-- Stage A. The standard scalar bridge has Gaussian transition-product density on a
strictly increasing grid of interior times. -/
theorem map_eval_brownianBridge_eq_withDensity {n : ℕ} (t : Fin n → unitInterval)
    (ht : StrictMono t) (hinterior : ∀ i, 0 < t i ∧ t i < 1) :
    (BrownianBridge.law : Measure C(unitInterval, ℝ)).map (fun b i => b (t i)) =
      (volume : Measure (Fin n → ℝ)).withDensity (bridgeGridDensity t) := by
  set ρ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun y =>
    ∏ k : Fin (n + 1), gaussianPDF 0 (gridTime t (k + 1) - gridTime t k).toNNReal (y k)
  have hρ : Measurable ρ := Finset.measurable_prod _ fun k _ =>
    (measurable_gaussianPDF _ _).comp (measurable_pi_apply k)
  have heval : Measurable (fun (b : C(unitInterval, ℝ)) (i : Fin n) => b (t i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
  have hN := measurePreserving_gridShear t
  have hlaw : gaussianLimit.map (gridIncr t) =
      (Measure.pi fun _ => (volume : Measure ℝ)).withDensity ρ := by
    rw [map_gridIncr t ht hinterior, pi_gaussianReal_eq _ (gridVar_ne_zero t ht hinterior)]
  have hcomp : (fun (b : C(unitInterval, ℝ)) (i : Fin n) => b (t i)) ∘ BrownianBridge.path =
      Prod.fst ∘ gridInv t ∘ gridIncr t := funext fun ω => bridge_eval_eq t ω
  calc (BrownianBridge.law : Measure C(unitInterval, ℝ)).map (fun b i => b (t i))
      = ((gaussianLimit.map (gridIncr t)).map (gridInv t)).map Prod.fst := by
        rw [BrownianBridge.coe_law, Measure.map_map heval BrownianBridge.measurable_path, hcomp,
          Measure.map_map (measurable_gridInv t) (measurable_gridIncr t),
          Measure.map_map measurable_fst ((measurable_gridInv t).comp (measurable_gridIncr t))]
    _ = (((Measure.pi fun _ => (volume : Measure ℝ)).prod (volume : Measure ℝ)).withDensity
          (ρ ∘ gridShear t)).map Prod.fst := by
        rw [hlaw, ← hN.map_eq, map_withDensity_comp _ hN.measurable hρ,
          Measure.map_map (measurable_gridInv t) hN.measurable]
        congr 1
        have hid : gridInv t ∘ gridShear t = id := funext (gridInv_gridShear t)
        rw [hid, Measure.map_id]
    _ = (((volume : Measure (Fin n → ℝ)).withDensity (bridgeGridDensity t)).prod
          (gaussianReal 0 1)).map Prod.fst := by
        rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
          prod_withDensity (measurable_bridgeGridDensity t) (measurable_gaussianPDF 0 1)]
        congr 2
        funext z
        exact shear_density t ht hinterior z
    _ = (volume : Measure (Fin n → ℝ)).withDensity (bridgeGridDensity t) := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]

section StageB

/-!
### Stage B: the radial bridge on a grid

By stage A applied to each coordinate, the three bridges on the grid have the product of three
scalar bridge densities. In time-major coordinates this is the three-dimensional Gaussian chain
from the origin, weighted at the last point by a radial terminal factor. Lumping the chain to
its radii (`Radial.lump`) and telescoping gives the radial grid density.
-/

variable {n : ℕ}

/-- Grid gaps, extended by `1` beyond the grid so that all are positive. -/
private noncomputable def gap (t : Fin (n + 1) → unitInterval) (k : ℕ) : ℝ :=
  if k ≤ n + 1 then gridTime t (k + 1) - gridTime t k else 1

private theorem gap_pos (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (k : ℕ) : 0 < gap t k := by
  unfold gap
  split_ifs with hk
  · exact sub_pos.mpr (gridTime_lt t ht hint k (by omega))
  · exact zero_lt_one

/-- The terminal weight in the radius of the last grid point. -/
private noncomputable def terminal (t : Fin (n + 1) → unitInterval) (ρ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * Real.pi * gap t (n + 1)))⁻¹ ^ 3 *
    Real.exp (-ρ ^ 2 / (2 * gap t (n + 1))) / gaussianPDFReal 0 1 0 ^ 3)

private theorem measurable_terminal (t : Fin (n + 1) → unitInterval) :
    Measurable (terminal t) := by
  unfold terminal
  fun_prop

private theorem cons_apply_comm (Y : Fin (n + 1) → Fin 3 → ℝ) (c : Fin 3) (i : Fin (n + 2)) :
    (Fin.cons (0 : Fin 3 → ℝ) Y : Fin (n + 2) → Fin 3 → ℝ) i c =
      (Fin.cons 0 (fun j => Y j c) : Fin (n + 2) → ℝ) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem gridValue_eq_cons (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    gridValue x k = (Fin.cons 0 x : Fin (n + 2) → ℝ) k.castSucc := by
  rcases k with ⟨_ | j, hk⟩
  · simp [gridValue]
  · have hj : j < n + 1 := by omega
    have he : (Fin.castSucc ⟨j + 1, hk⟩ : Fin (n + 2)) = Fin.succ ⟨j, hj⟩ := Fin.ext (by simp)
    rw [he, Fin.cons_succ]
    simp [gridValue, hj]

private theorem bridgeGridDensity_eq_pdf {m : ℕ} (t : Fin m → unitInterval) (x : Fin m → ℝ) :
    bridgeGridDensity t x = ENNReal.ofReal ((∏ k : Fin (m + 1),
      Radial.pdf (gridTime t (k + 1) - gridTime t k) (gridValue x (k + 1) - gridValue x k)) /
        gaussianPDFReal 0 1 0) :=
  bridgeGridDensity_eq t x

/-- The coordinatewise bridge densities factor through the spatial chain weight. -/
private theorem prod_bridgeGridDensity (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (Y : Fin (n + 1) → Fin 3 → ℝ) :
    ∏ c : Fin 3, bridgeGridDensity t (fun k => Y k c) =
      spatialW (gap t) 0 Y * terminal t (√(nsq (Y (Fin.last n)))) := by
  simp_rw [bridgeGridDensity_eq_pdf]
  rw [← ENNReal.ofReal_prod_of_nonneg fun c _ => div_nonneg
    (Finset.prod_nonneg fun k _ => (show 0 ≤ Radial.pdf _ _ from gaussianPDFReal_nonneg _ _ _))
    (gaussianPDFReal_nonneg _ _ _)]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_comm, Fin.prod_univ_castSucc]
  have hlast : ∏ c : Fin 3, Radial.pdf
      (gridTime t (↑(Fin.last (n + 1)) + 1) - gridTime t ↑(Fin.last (n + 1)))
      (gridValue (fun k => Y k c) (↑(Fin.last (n + 1)) + 1) -
        gridValue (fun k => Y k c) ↑(Fin.last (n + 1))) =
      (√(2 * Real.pi * gap t (n + 1)))⁻¹ ^ 3 * Real.exp (-√(nsq (Y (Fin.last n))) ^ 2 /
        (2 * gap t (n + 1))) := by
    have hg : gridTime t (↑(Fin.last (n + 1)) + 1) - gridTime t ↑(Fin.last (n + 1)) =
        gap t (n + 1) := by
      simp [gap]
    have hΔ (x : Fin (n + 1) → ℝ) :
        gridValue x (↑(Fin.last (n + 1)) + 1) - gridValue x ↑(Fin.last (n + 1)) =
          -x (Fin.last n) := by
      simp only [Fin.val_last]
      rw [gridValue_of_le x (n + 1 + 1) (by omega), gridValue_succ x n (by omega), zero_sub]
      rfl
    rw [Fin.prod_univ_three, hg, hΔ, hΔ, hΔ, Real.sq_sqrt (nsq_nonneg _)]
    have := prod_pdf_three (gap_pos t ht hint (n + 1)) (fun c => - Y (Fin.last n) c)
    rw [show nsq (fun c => -Y (Fin.last n) c) = nsq (Y (Fin.last n)) by simp [nsq]] at this
    exact this
  have hbody : ∏ k : Fin (n + 1), ∏ c : Fin 3,
      Radial.pdf (gridTime t (↑(Fin.castSucc k) + 1) - gridTime t ↑(Fin.castSucc k))
        (gridValue (fun k => Y k c) (↑(Fin.castSucc k) + 1) -
          gridValue (fun k => Y k c) ↑(Fin.castSucc k)) =
      ∏ k : Fin (n + 1), P3 (gap t k) (Y k - (Fin.cons 0 Y : Fin (n + 2) → Fin 3 → ℝ)
        k.castSucc) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hg : gridTime t (↑(Fin.castSucc k) + 1) - gridTime t ↑(Fin.castSucc k) = gap t k := by
      have hk : (k : ℕ) ≤ n + 1 := by omega
      simp only [gap, Fin.val_castSucc, hk, ↓reduceIte]
    rw [Fin.prod_univ_three, hg]
    simp only [P3, Pi.sub_apply, Fin.val_castSucc, cons_apply_comm, gridValue_succ _ k k.isLt,
      gridValue_eq_cons]
  rw [hlast, hbody, spatialW, ← ENNReal.ofReal_prod_of_nonneg fun k _ => P3_nonneg _ _,
    terminal, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => P3_nonneg _ _)]
  congr 1
  ring

/-- The radial chain weight with the terminal weight is the radial grid density. -/
private theorem radialW_terminal (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i) :
    radialW (gap t) 0 r * terminal t (r (Fin.last n)) = radialGridDensity t r := by
  have hg0 : gap t 0 = t 0 := by
    simp only [gap, zero_le, ↓reduceIte, zero_add]
    rw [gridTime_succ t 0 (by omega), gridTime_zero, sub_zero]
    rfl
  have hgs (i : Fin n) : gap t (i + 1) = (t i.succ : ℝ) - t i.castSucc := by
    have hi : (i : ℕ) + 1 ≤ n + 1 := by omega
    simp only [gap, hi, ↓reduceIte]
    rw [gridTime_succ t (i + 1) (by omega), gridTime_succ t i (by omega)]
    rfl
  have hgl : gap t (n + 1) = 1 - (t (Fin.last n) : ℝ) := by
    simp only [gap, le_refl, ↓reduceIte]
    rw [gridTime_of_le t (n + 1 + 1) (by omega), gridTime_succ t n (by omega)]
    rfl
  have hHpos := gap_pos t ht hint (n + 1)
  have ht0 : 0 < (t 0 : ℝ) := hint 0 |>.1
  have hK (k : Fin (n + 1)) : 0 ≤ radialKernel (gap t k)
      ((Fin.cons 0 r : Fin (n + 2) → ℝ) k.castSucc) (r k) := by
    refine radialKernel_nonneg (gap_pos t ht hint k) ?_ (hr k).le
    refine Fin.cases ?_ (fun j => ?_) k.castSucc
    · simp
    · simp only [Fin.cons_succ]; exact (hr j).le
  rw [radialW, ← ENNReal.ofReal_prod_of_nonneg fun k _ => hK k, terminal,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun k _ => hK k)]
  simp only [radialGridDensity, hr, implies_true, ↓reduceIte]
  congr 1
  have hone : ((1 : ℝ)).toNNReal = 1 := Real.toNNReal_one
  rw [hone, Fin.prod_univ_succ]
  have h0K : radialKernel (gap t ↑(0 : Fin (n + 1)))
      ((Fin.cons 0 r : Fin (n + 2) → ℝ) (Fin.castSucc 0)) (r 0) =
      2 * r 0 ^ 2 * gaussianPDFReal 0 (t 0 : ℝ).toNNReal (r 0) / (t 0 : ℝ) := by
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.val_zero, radialKernel, ↓reduceIte, hg0]
    rfl
  have hsucc (i : Fin n) : radialKernel (gap t ↑(Fin.succ i))
      ((Fin.cons 0 r : Fin (n + 2) → ℝ) (Fin.succ i).castSucc) (r i.succ) =
      r i.succ / r i.castSucc * (gaussianPDFReal 0 ((t i.succ : ℝ) - t i.castSucc).toNNReal
        (r i.succ - r i.castSucc) - gaussianPDFReal 0 ((t i.succ : ℝ) - t i.castSucc).toNNReal
        (r i.succ + r i.castSucc)) := by
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.val_succ, hgs i]
    simp only [radialKernel, (hr i.castSucc).ne', ↓reduceIte]
    rfl
  rw [h0K, Finset.prod_congr rfl (fun i _ => hsucc i), Finset.prod_mul_distrib,
    prod_succ_div_castSucc n r fun i => (hr i).ne', hgl]
  set H := 1 - (t (Fin.last n) : ℝ)
  have hH : 0 < H := hgl ▸ hHpos
  set s := √(2 * Real.pi * H) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (mul_pos (by positivity) hH)
  have hs2 : s ^ 2 = 2 * Real.pi * H := Real.sq_sqrt (mul_pos (by positivity) hH).le
  set p1 := gaussianPDFReal 0 1 0
  have hp1 : p1 = (√(2 * Real.pi))⁻¹ := by simp [p1, gaussianPDFReal]
  have hp10 : 0 < p1 := by rw [hp1]; positivity
  have hp12 : p1 ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [hp1, inv_pow, Real.sq_sqrt (by positivity)]
  have hPH : gaussianPDFReal 0 H.toNNReal (r (Fin.last n)) =
      s⁻¹ * Real.exp (-r (Fin.last n) ^ 2 / (2 * H)) := by
    have := pdf_eq hHpos (r (Fin.last n))
    rw [hgl] at this
    exact this
  have hkey : s⁻¹ ^ 3 / p1 ^ 3 = s⁻¹ / (H * p1) := by
    rw [show s⁻¹ ^ 3 = s⁻¹ * (s ^ 2)⁻¹ by field_simp, hs2, show p1 ^ 3 = p1 * p1 ^ 2 by ring,
      hp12]
    field_simp
  rw [hPH]
  have hr0 := (hr 0).ne'
  have hrl := (hr (Fin.last n)).ne'
  have hH0 := hH.ne'
  calc 2 * r 0 ^ 2 * gaussianPDFReal 0 (t 0 : ℝ).toNNReal (r 0) / (t 0 : ℝ) *
        (r (Fin.last n) / r 0 * ∏ i : Fin n, (gaussianPDFReal 0
          ((t i.succ : ℝ) - t i.castSucc).toNNReal (r i.succ - r i.castSucc) -
          gaussianPDFReal 0 ((t i.succ : ℝ) - t i.castSucc).toNNReal
            (r i.succ + r i.castSucc))) *
        (s⁻¹ ^ 3 * Real.exp (-r (Fin.last n) ^ 2 / (2 * H)) / p1 ^ 3)
      = 2 * r 0 ^ 2 * gaussianPDFReal 0 (t 0 : ℝ).toNNReal (r 0) / (t 0 : ℝ) *
        (r (Fin.last n) / r 0 * ∏ i : Fin n, (gaussianPDFReal 0
          ((t i.succ : ℝ) - t i.castSucc).toNNReal (r i.succ - r i.castSucc) -
          gaussianPDFReal 0 ((t i.succ : ℝ) - t i.castSucc).toNNReal
            (r i.succ + r i.castSucc))) *
        (Real.exp (-r (Fin.last n) ^ 2 / (2 * H)) * (s⁻¹ ^ 3 / p1 ^ 3)) := by ring
    _ = _ := by
      rw [hkey]
      field_simp

end StageB

/-- Stage B. The positive-orthant density of the radial law on a strictly increasing,
nonempty grid of interior times. -/
theorem map_eval_law_eq_withDensity {n : ℕ} (t : Fin (n + 1) → unitInterval)
    (ht : StrictMono t) (hinterior : ∀ i, 0 < t i ∧ t i < 1) :
    (law : Measure C(unitInterval, ℝ)).map (fun e i => e (t i)) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity (radialGridDensity t) := by
  set D := bridgeGridDensity t
  have hD : Measurable D := measurable_bridgeGridDensity t
  have : IsProbabilityMeasure ((volume : Measure (Fin (n + 1) → ℝ)).withDensity D) := by
    rw [← map_eval_brownianBridge_eq_withDensity t ht hinterior]
    infer_instance
  have hev : Measurable (fun (e : C(unitInterval, ℝ)) (i : Fin (n + 1)) => e (t i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i)
  set Rad : (Fin 3 → Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y i => √((y 0 i) ^ 2 + (y 1 i) ^ 2 + (y 2 i) ^ 2)
  have hRad : Measurable Rad := Measurable.of_eval fun i => by fun_prop
  have hstep1 : (law : Measure C(unitInterval, ℝ)).map (fun e i => e (t i)) =
      (Measure.pi fun _ : Fin 3 => (volume : Measure (Fin (n + 1) → ℝ)).withDensity D).map
        Rad := by
    rw [coe_law, Measure.map_map hev measurable_radialPath]
    have hcomp : (fun (e : C(unitInterval, ℝ)) (i : Fin (n + 1)) => e (t i)) ∘ radialPath =
        Rad ∘ (fun (b : Fin 3 → C(unitInterval, ℝ)) (c : Fin 3) =>
          (fun (e : C(unitInterval, ℝ)) (i : Fin (n + 1)) => e (t i)) (b c)) := rfl
    have hmeas3 : Measurable (fun (b : Fin 3 → C(unitInterval, ℝ)) (c : Fin 3) =>
        (fun (e : C(unitInterval, ℝ)) (i : Fin (n + 1)) => e (t i)) (b c)) :=
      Measurable.of_eval fun c => hev.comp (measurable_pi_apply c)
    rw [hcomp, ← Measure.map_map hRad hmeas3,
      Measure.pi_map_pi (f := fun _ => fun (e : C(unitInterval, ℝ)) (i : Fin (n + 1)) => e (t i))
        (fun _ => hev.aemeasurable)]
    congr 2
    funext c
    exact map_eval_brownianBridge_eq_withDensity t ht hinterior
  set Pr3 : (Fin 3 → Fin (n + 1) → ℝ) → ℝ≥0∞ := fun y => ∏ c, D (y c)
  have hPr : Measurable Pr3 :=
    Finset.measurable_prod _ fun c _ => hD.comp (measurable_pi_apply c)
  have hT := measurePreserving_transpose (n + 1) 3
  rw [hstep1, pi_withDensity_eq _ D hD 3, ← hT.map_eq, map_withDensity_comp _ hT.measurable hPr,
    Measure.map_map hRad hT.measurable]
  ext A hA
  have hRT := hRad.comp hT.measurable
  rw [Measure.map_apply hRT hA, withDensity_apply _ (hRT hA), withDensity_apply _ hA,
    ← lintegral_indicator (hRT hA), ← lintegral_indicator hA]
  set G : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun r => A.indicator 1 r * terminal t (r (Fin.last n))
  have hG : Measurable G := (measurable_one.indicator hA).mul
    ((measurable_terminal t).comp (measurable_pi_apply _))
  have hL (Y : Fin (n + 1) → Fin 3 → ℝ) :
      ((Rad ∘ fun Y c k => Y k c) ⁻¹' A).indicator (Pr3 ∘ fun Y c k => Y k c) Y =
        spatialW (gap t) 0 Y * G (fun k => √(nsq (Y k))) := by
    have hR : (Rad ∘ fun Y c k => Y k c) Y = fun k => √(nsq (Y k)) := rfl
    have hP : (Pr3 ∘ fun Y c k => Y k c) Y =
        spatialW (gap t) 0 Y * terminal t (√(nsq (Y (Fin.last n)))) :=
      prod_bridgeGridDensity t ht hinterior Y
    by_cases h : (fun k => √(nsq (Y k))) ∈ A
    · rw [Set.indicator_of_mem (show Y ∈ (Rad ∘ fun Y c k => Y k c) ⁻¹' A by
        rw [Set.mem_preimage, hR]; exact h), hP]
      simp only [G, Set.indicator_of_mem h, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (show Y ∉ (Rad ∘ fun Y c k => Y k c) ⁻¹' A by
        rw [Set.mem_preimage, hR]; exact h)]
      simp only [G, Set.indicator_of_notMem h, zero_mul, mul_zero]
  rw [lintegral_congr hL, ← volume_pi, lump (n + 1) (gap t) (gap_pos t ht hinterior) 0 G hG]
  have h0 : √(nsq (0 : Fin 3 → ℝ)) = 0 := by simp [nsq]
  rw [h0, ← Measure.restrict_pi_pi (μ := fun _ : Fin (n + 1) => (volume : Measure ℝ))
    (fun _ => Set.Ioi (0 : ℝ)), ← lintegral_indicator
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioi), ← volume_pi]
  refine lintegral_congr fun r => ?_
  by_cases hr : ∀ i, 0 < r i
  · have hmem : r ∈ Set.univ.pi fun _ => Set.Ioi (0 : ℝ) := fun i _ => hr i
    rw [Set.indicator_of_mem hmem]
    by_cases hrA : r ∈ A
    · simp only [G, Set.indicator_of_mem hrA, Pi.one_apply, one_mul]
      exact radialW_terminal t ht hinterior r hr
    · simp only [G, Set.indicator_of_notMem hrA, zero_mul, mul_zero]
  · have hnot : r ∉ Set.univ.pi fun _ => Set.Ioi (0 : ℝ) := fun h =>
      hr fun i => h i (Set.mem_univ i)
    rw [Set.indicator_of_notMem hnot]
    have hz : radialGridDensity t r = 0 := by simp only [radialGridDensity, hr, ↓reduceIte]
    by_cases hrA : r ∈ A
    · rw [Set.indicator_of_mem hrA, hz]
    · rw [Set.indicator_of_notMem hrA]

/-- Stage C, finite grids. Averaging the centered rotation under independent uniform time
recovers the scalar bridge density on every nonempty increasing interior grid. This is the
finite-dimensional form of `[Biane1986]`, Théorème 2. -/
theorem map_eval_centeredRotate_eq_withDensity {n : ℕ} (t : Fin (n + 1) → unitInterval)
    (ht : StrictMono t) (hinterior : ∀ i, 0 < t i ∧ t i < 1) :
    ((law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval)).map
        (fun z i => centeredRotate z (t i)) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity (bridgeGridDensity t) :=
  Rotation.map_eval_centeredRotate_eq_withDensity_of_loop (law : Measure C(unitInterval, ℝ))
    (ae_endpoints_nonneg.mono fun _ he => he.1.trans he.2.1.symm)
    (fun _ r hr hi => map_eval_law_eq_withDensity r hr hi) t ht hinterior

/-- Stage C, path law. Centered circular rotation of the excursion at an independent uniform
time has the standard bridge law: `[Biane1986]`, Théorème 2. -/
theorem map_centeredRotate_eq_brownianBridge :
    ((law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval)).map
        centeredRotate = (BrownianBridge.law : Measure C(unitInterval, ℝ)) := by
  apply Rotation.eq_of_map_grid
  · have hP : ∀ z, centeredRotate z 0 = 0 ∧ centeredRotate z 1 = 0 := by
      intro z
      by_cases hz : z.1 0 = z.1 1
      · simp [centeredRotate, hz, Vervaat.rotate_zero z.1 hz, Vervaat.rotate_one z.1 hz]
      · simp [centeredRotate, hz]
    rw [ae_map_iff measurable_centeredRotate.aemeasurable]
    · exact ae_of_all _ hP
    · exact ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
        (isClosed_eq (continuous_eval_const 1) continuous_const)).measurableSet
  · exact BrownianBridge.ae_endpoints
  · intro n t ht hint
    rw [map_eval_brownianBridge_eq_withDensity t ht hint,
      ← map_eval_centeredRotate_eq_withDensity t ht hint,
      Measure.map_map (Measurable.of_eval fun i => ContinuousMap.measurable_eval (t i))
        measurable_centeredRotate]
    rfl

end Identification

open Identification in
/-- Rotating a nonnegative loop based at zero, then applying the Vervaat transform, recovers it
as soon as the rotated path has a unique minimizer. -/
private theorem vervaatTotal_centeredRotate (E : C(unitInterval, ℝ)) (S : unitInterval)
    (h0 : E 0 = 0) (h1 : E 1 = 0) (hnn : ∀ t, 0 ≤ E t)
    (huniq : ∃! t : unitInterval, ∀ s, centeredRotate (E, S) t ≤ centeredRotate (E, S) s) :
    BrownianAux.vervaatTotal (centeredRotate (E, S)) = E := by
  have hloop : E 0 = E 1 := h0.trans h1.symm
  set B := centeredRotate (E, S) with hB
  have hBapply (t : unitInterval) : B t = E (Coding.circularShift S t) - E S := by
    simp [hB, centeredRotate, hloop]
  have hBloop : B 0 = B 1 := by
    rw [hBapply, hBapply, Vervaat.rotate_zero E hloop, Vervaat.rotate_one E hloop]
  let t₀ : unitInterval := unitInterval.symm S
  have ht₀ : B t₀ = - E S := by
    rw [hBapply]
    have : E (Coding.circularShift S t₀) = 0 := by
      have hx : Int.fract ((S : ℝ) + (t₀ : ℝ)) = Int.fract ((0 : unitInterval) : ℝ) := by
        simp [t₀, unitInterval.coe_symm_eq]
      exact (Rotation.loop_value_fract E hloop _ 0 hx).trans h0
    rw [this, zero_sub]
  have hmin₀ : ∀ s, B t₀ ≤ B s := by
    intro s
    rw [ht₀, hBapply]
    linarith [hnn (Coding.circularShift S s)]
  have hfirst : ∀ s, B (Vervaat.firstMinimum B) ≤ B s := by
    intro s
    rw [(Vervaat.isLeast_firstMinimum B).1]
    exact Coding.intervalMin_le B 0 1
      (by simp only [Set.uIcc_of_le (show (0 : unitInterval) ≤ 1 from zero_le_one),
        Set.mem_Icc]; exact ⟨bot_le, le_top⟩)
  have hm : Vervaat.firstMinimum B = t₀ := huniq.unique hfirst hmin₀
  have hval : Coding.intervalMin B 0 1 = - E S := by
    rw [← (Vervaat.isLeast_firstMinimum B).1, hm, ht₀]
  ext u
  rw [BrownianAux.vervaatTotal_apply hBloop, hval, hm, hBapply]
  have hx : Int.fract ((S : ℝ) + (Coding.circularShift t₀ u : ℝ)) = Int.fract (u : ℝ) := by
    change Int.fract ((S : ℝ) + Int.fract ((t₀ : ℝ) + u)) = Int.fract (u : ℝ)
    rw [Int.fract_add_fract, unitInterval.coe_symm_eq,
      show (S : ℝ) + ((1 - S) + u) = u + 1 by ring, Int.fract_add_one]
  have := Rotation.loop_value_fract E hloop _ u hx
  change E ⟨Int.fract ((S : ℝ) + (Coding.circularShift t₀ u : ℝ)), _⟩ - E S - - E S = E u
  rw [this]
  ring

open Identification in
/-- Stage D. Vervaat's transform of the standard bridge has the standard duration-one
excursion law: `[Vervaat1979]`, restated as `[LupuPitmanTang2015]`, Theorem 1.1. -/
theorem law_eq_vervaatBridge : law = VervaatBridge.law := by
  apply ProbabilityMeasure.toMeasure_injective
  have H := map_centeredRotate_eq_brownianBridge
  set P := (law : Measure C(unitInterval, ℝ)).prod (volume : Measure unitInterval)
  have hfst : P.map Prod.fst = (law : Measure C(unitInterval, ℝ)) := by
    simp [P, Measure.map_fst_prod]
  have hE : ∀ᵐ z ∂P, z.1 0 = 0 ∧ z.1 1 = 0 ∧ ∀ t : unitInterval, 0 ≤ z.1 t :=
    (measurePreserving_fst (μ := (law : Measure C(unitInterval, ℝ)))
      (ν := (volume : Measure unitInterval))).quasiMeasurePreserving.ae ae_endpoints_nonneg
  have hU : ∀ᵐ z ∂P, ∃! t : unitInterval, ∀ s, centeredRotate z t ≤ centeredRotate z s :=
    ae_of_ae_map measurable_centeredRotate.aemeasurable
      (p := fun f : C(unitInterval, ℝ) => ∃! t : unitInterval, ∀ s, f t ≤ f s)
      (by rw [H]; exact BrownianBridge.ae_existsUnique_isMin)
  have hae : (BrownianAux.vervaatTotal ∘ centeredRotate) =ᵐ[P] Prod.fst := by
    filter_upwards [hE, hU] with z hz hu
    obtain ⟨E, S⟩ := z
    exact vervaatTotal_centeredRotate E S hz.1 hz.2.1 hz.2.2 hu
  rw [BrownianAux.vervaatBridge_law_eq_map, ← H, ← hfst,
    Measure.map_map BrownianAux.measurable_vervaatTotal measurable_centeredRotate]
  exact (Measure.map_congr hae).symm

/-- The standard rooted measured Brownian CRT law, coded by twice the standard duration-one
excursion, rooted at time zero and with Lebesgue pushforward mass. The input path is a
nonnegative loop based at zero almost surely by `ae_endpoints_nonneg`. -/
noncomputable def treeLaw : ProbabilityMeasure RootedMeasuredGHSpace.{0} :=
  law.map (fun e => Coding.rootedMeasuredGHSpace ((2 : ℝ) • e))

/-- The Vervaat-coded tree has the standard rooted measured Brownian CRT law. -/
theorem treeLaw_eq_vervaatBridge : treeLaw = VervaatBridge.treeLaw := by
  rw [VervaatBridge.treeLaw_eq_map, ← law_eq_vervaatBridge]
  rfl

end BGW.ContinuumTrees.StandardBrownianExcursion
