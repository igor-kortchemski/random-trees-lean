/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.StandardBrownianExcursionAuxDefs

import BGW.ContinuumTrees.StandardBrownianExcursionAuxConv
import BGW.ContinuumTrees.StandardBrownianExcursionAuxGrid
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Order.Interval.Set.Union

/-!
# Centered rotation at a uniform time

Let `μ` be a law on continuous paths that is almost surely a loop and whose values on every
strictly increasing interior grid have the radial grid density. Rotating a `μ`-distributed
path at an independent uniform time and centering it gives, on every strictly increasing
interior grid, the scalar Brownian bridge density.

For a rotation time in a given gap of the circle grid, the rotated grid sorted in time is again
strictly increasing and interior, so its law has the radial density. The centered values and the
height at the rotation time are a volume-preserving reparameterization. Integrating the
rotation time over the gap is the first-passage convolution identity, and summing the gaps
gives the derivative in the height of a product of killed Gaussian factors, whose integral is
the scalar bridge density. This is the finite-grid form of `[Biane1986]`, Théorème 2.

The densities and the rotation are the declarations `Identification.radialGridDensity`,
`Identification.bridgeGridDensity` and `Identification.centeredRotate` of
`StandardBrownianExcursionAuxDefs`, which the home module re-exports.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion.Rotation

open GridAux Radial Identification

/-! ### The circle grid and the gap containing the rotation time

The cyclic grid starts at the original zero coordinate. Cutting gap `j` makes `next j` the
first coordinate and `j` the last in the increasing radial grid. -/

variable {n : ℕ}

private noncomputable def gapLength (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2)) : ℝ :=
  gridTime t (j + 1) - gridTime t j

private def next (j : Fin (n + 2)) : Fin (n + 2) := finRotate _ j

private def rotateAfter (j : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.addRight (next j)

@[simp] private theorem rotateAfter_zero (j : Fin (n + 2)) : rotateAfter j 0 = next j := by
  simp [rotateAfter]

@[simp] private theorem rotateAfter_last (j : Fin (n + 2)) :
    rotateAfter j (Fin.last (n + 1)) = j := by
  change Fin.last (n + 1) + next j = j
  have h := Fin.neg_last (n + 1)
  have he : Fin.last (n + 1) = -(1 : Fin (n + 2)) := neg_eq_iff_eq_neg.mp h
  simp [he, next, add_comm]

private theorem rotateAfter_succ (j : Fin (n + 2)) (i : Fin (n + 1)) :
    rotateAfter j i.succ = next (rotateAfter j i.castSucc) := by
  have he : finRotate (n + 2) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
    rfl
  change i.succ + next j = next (i.castSucc + next j)
  calc
    _ = (i.castSucc + 1) + next j :=
      congrArg (· + next j) (he.symm.trans (finRotate_apply i.castSucc))
    _ = _ := by
      change _ = finRotate _ _
      rw [finRotate_apply]
      ac_rfl

private theorem rotateAfter_castSucc_ne (j : Fin (n + 2)) (i : Fin (n + 1)) :
    rotateAfter j i.castSucc ≠ j := by
  intro h
  exact Fin.castSucc_ne_last i ((rotateAfter j).injective (h.trans (rotateAfter_last j).symm))

private noncomputable def cutTime (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2))
    (u : ℝ) (k : Fin (n + 2)) : ℝ :=
  if k ≤ j then 1 - u + gridTime t k else gridTime t k - u

private theorem cutTime_mem (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {u : ℝ}
    (hu : u ∈ Ioo (gridTime t j) (gridTime t (j + 1))) (k : Fin (n + 2)) :
    cutTime t j u k ∈ Ioo (0 : ℝ) 1 := by
  have hu0 := (gridTime_nonneg t j).trans_lt hu.1
  have hu1 : u < 1 := hu.2.trans_le (by
    simpa [gridTime_of_le t (n + 2) le_rfl] using
      gridTime_mono t ht hi (show (j : ℕ) + 1 ≤ n + 2 by omega))
  unfold cutTime
  split_ifs with hk
  · have h₀ := gridTime_nonneg t k
    have h₁ := gridTime_mono t ht hi (Fin.le_iff_val_le_val.mp hk)
    constructor <;> linarith [hu.1]
  · have h₀ := gridTime_mono t ht hi (show (j : ℕ) + 1 ≤ k by
      exact Nat.succ_le_of_lt (Fin.lt_def.mp (lt_of_not_ge hk)))
    have h₁ : gridTime t k ≤ 1 := by
      simpa [gridTime_of_le t (n + 2) le_rfl] using
        gridTime_mono t ht hi (show (k : ℕ) ≤ n + 2 by omega)
    constructor <;> linarith [hu.2]

private theorem cutTime_next (t : Fin (n + 1) → unitInterval) (j k : Fin (n + 2))
    (u : ℝ) (hk : k ≠ j) : cutTime t j u (next k) - cutTime t j u k = gapLength t k := by
  by_cases hlast : k = Fin.last (n + 1)
  · subst k
    have hnj : ¬Fin.last (n + 1) ≤ j := fun h => hk (le_antisymm h j.le_last)
    simp [cutTime, next, hnj, gapLength, gridTime_zero,
      gridTime_of_le t (n + 1 + 1) (by omega)]
  · have hnext : (next k : ℕ) = (k : ℕ) + 1 := coe_finRotate_of_ne_last hlast
    have hle : next k ≤ j ↔ k ≤ j := by
      simp only [Fin.le_iff_val_le_val, hnext]
      have hne : (k : ℕ) ≠ j := fun h => hk (Fin.ext h)
      omega
    by_cases h : k ≤ j
    <;> simp [cutTime, h, hle, hnext, gapLength]

private theorem cutTime_first (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2)) (u : ℝ) :
    cutTime t j u (next j) = gridTime t (j + 1) - u := by
  by_cases hlast : j = Fin.last (n + 1)
  · subst j
    simp [cutTime, next, gridTime_zero,
      gridTime_of_le t (n + 1 + 1) (by omega)]
  · have hnext : (next j : ℕ) = (j : ℕ) + 1 := coe_finRotate_of_ne_last hlast
    have hle : ¬next j ≤ j := by simp [Fin.le_iff_val_le_val, hnext]
    simp [cutTime, hle, hnext]

private theorem cutTime_last (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2)) (u : ℝ) :
    1 - cutTime t j u j = u - gridTime t j := by
  simp [cutTime]
  ring

private noncomputable def sortedGrid (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {u : ℝ}
    (hu : u ∈ Ioo (gridTime t j) (gridTime t (j + 1))) (i : Fin (n + 2)) : unitInterval :=
  ⟨cutTime t j u (rotateAfter j i), Ioo_subset_Icc_self (cutTime_mem t ht hi j hu _)⟩

private theorem sortedGrid_strict (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {u : ℝ}
    (hu : u ∈ Ioo (gridTime t j) (gridTime t (j + 1))) :
    StrictMono (sortedGrid t ht hi j hu) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  change cutTime t j u (rotateAfter j i.castSucc) < cutTime t j u (rotateAfter j i.succ)
  rw [← sub_pos, rotateAfter_succ, cutTime_next _ _ _ _ (rotateAfter_castSucc_ne j i)]
  exact sub_pos.mpr (gridTime_lt t ht hi _ (Fin.isLt _))

private theorem sortedGrid_interior (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {u : ℝ}
    (hu : u ∈ Ioo (gridTime t j) (gridTime t (j + 1))) (i : Fin (n + 2)) :
    0 < sortedGrid t ht hi j hu i ∧ sortedGrid t ht hi j hu i < 1 :=
  cutTime_mem t ht hi j hu _

private noncomputable def cycleValue (z : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := Fin.cons 0 z

private theorem cycleValue_eq (z : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
    cycleValue z j = gridValue z j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [cycleValue, gridValue]
  · exact (gridValue_succ z _ i.isLt).symm

private theorem cycleValue_next (z : Fin (n + 1) → ℝ) (j : Fin (n + 2)) :
    cycleValue z (next j) = gridValue z (j + 1) := by
  by_cases h : j = Fin.last (n + 1)
  · subst j
    simp [next, cycleValue, gridValue_of_le z (n + 1 + 1) (by omega)]
  · rw [cycleValue_eq, show (next j : ℕ) = (j : ℕ) + 1 from coe_finRotate_of_ne_last h]

private noncomputable def position (a : ℝ) (z : Fin (n + 1) → ℝ) (k : Fin (n + 2)) :=
  a + cycleValue z k

private noncomputable def killed (h x y : ℝ) := Radial.pdf h (y - x) - Radial.pdf h (y + x)

private theorem killed_nonneg {h x y : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ killed h x y :=
  pdf_sub_pdf_nonneg hh hx hy

private theorem killed_zero_left (h y : ℝ) : killed h 0 y = 0 := by simp [killed]

private noncomputable def normalizer : ℝ := 2 / Radial.pdf 1 0

private theorem pdf_one_pos : 0 < Radial.pdf 1 0 := by
  apply gaussianPDFReal_pos
  norm_num

private theorem normalizer_nonneg : 0 ≤ normalizer := div_nonneg (by norm_num) pdf_one_pos.le

private noncomputable def gapKernel (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2))
    (u a : ℝ) (z : Fin (n + 1) → ℝ) : ℝ≥0∞ :=
  if ∀ k, 0 < position a z k then
    ENNReal.ofReal (normalizer *
      (∏ k ∈ Finset.univ.erase j,
        killed (gapLength t k) (position a z k) (position a z (next k))) *
      (fp (u - gridTime t j) (position a z j) *
        fp (gridTime t (j + 1) - u) (position a z (next j))))
  else 0

private theorem sortedDensity (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {u : ℝ}
    (hu : u ∈ Ioo (gridTime t j) (gridTime t (j + 1))) (a : ℝ) (z : Fin (n + 1) → ℝ) :
    radialGridDensity (sortedGrid t ht hi j hu) (fun i => position a z (rotateAfter j i)) =
      gapKernel t j u a z := by
  classical
  have hpos : (∀ i, 0 < position a z (rotateAfter j i)) ↔ ∀ k, 0 < position a z k :=
    ⟨fun h k => by simpa using h ((rotateAfter j).symm k), fun h i => h _⟩
  simp only [radialGridDensity, gapKernel, hpos]
  split_ifs
  swap
  · rfl
  congr 1
  have hprod :
      (∏ i : Fin (n + 1), killed
        ((sortedGrid t ht hi j hu i.succ : ℝ) - sortedGrid t ht hi j hu i.castSucc)
        (position a z (rotateAfter j i.castSucc)) (position a z (rotateAfter j i.succ))) =
      ∏ k ∈ Finset.univ.erase j,
        killed (gapLength t k) (position a z k) (position a z (next k)) := by
    refine Finset.prod_bij (fun i _ => rotateAfter j i.castSucc) ?_ ?_ ?_ ?_
    · intro i _
      simp [rotateAfter_castSucc_ne]
    · intro i _ k _ h
      exact Fin.castSucc_injective _ ((rotateAfter j).injective h)
    · intro k hk
      let l := (rotateAfter j).symm k
      have hl : l ≠ Fin.last (n + 1) := by
        intro he
        have hkl : rotateAfter j l = k := (rotateAfter j).apply_symm_apply k
        rw [he, rotateAfter_last] at hkl
        exact (Finset.mem_erase.mp hk).1 hkl.symm
      refine ⟨l.castLT (Fin.val_lt_last hl), Finset.mem_univ _, ?_⟩
      exact (rotateAfter j).apply_symm_apply k
    · intro i _
      change killed (cutTime t j u (rotateAfter j i.succ) -
          cutTime t j u (rotateAfter j i.castSucc)) _ _ = _
      rw [rotateAfter_succ, cutTime_next _ _ _ _ (rotateAfter_castSucc_ne j i)]
  change normalizer *
      fp (cutTime t j u (rotateAfter j 0)) (position a z (rotateAfter j 0)) *
      (∏ i : Fin (n + 1), killed
        ((sortedGrid t ht hi j hu i.succ : ℝ) - sortedGrid t ht hi j hu i.castSucc)
        (position a z (rotateAfter j i.castSucc)) (position a z (rotateAfter j i.succ))) *
      fp (1 - cutTime t j u (rotateAfter j (Fin.last (n + 1))))
        (position a z (rotateAfter j (Fin.last (n + 1)))) = _
  rw [hprod, rotateAfter_zero, rotateAfter_last, cutTime_first, cutTime_last]
  ring

private theorem cutTime_zero (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2)) (u : ℝ) :
    cutTime t j u 0 = 1 - u := by simp [cutTime, gridTime_zero]

private theorem cutTime_shift (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) (u : unitInterval)
    (hu : (u : ℝ) ∈ Ioo (gridTime t j) (gridTime t (j + 1))) (i : Fin (n + 1)) :
    Int.fract ((unitInterval.symm u : ℝ) + (t i : ℝ)) = cutTime t j u i.succ := by
  have hm := cutTime_mem t ht hi j hu i.succ
  rw [unitInterval.coe_symm_eq]
  unfold cutTime at hm ⊢
  simp only [Fin.val_succ, gridTime_succ t i i.isLt] at hm ⊢
  split_ifs at hm ⊢ with h
  · exact Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩
  · rw [show 1 - (u : ℝ) + t i = ((t i : ℝ) - u) + 1 by ring, Int.fract_add_one]
    exact Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩

private abbrev Grid (n : ℕ) := Fin (n + 1) → ℝ

/-! Translation in each height slice and a permutation give the volume-preserving
parameterization by centered values and the height. -/

private noncomputable def addHeight (p : Grid n × ℝ) : Grid n × ℝ :=
  (p.1 + fun _ => p.2, p.2)

private theorem addHeight_preserving :
    MeasurePreserving (addHeight (n := n))
      ((volume : Measure (Grid n)).prod (volume : Measure ℝ))
      ((volume : Measure (Grid n)).prod (volume : Measure ℝ)) := by
  have hm : Measurable (addHeight (n := n)) :=
    (measurable_fst.add (Measurable.of_eval fun _ => measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply_symm (hm hA), Measure.prod_apply_symm hA]
  apply lintegral_congr
  intro a
  exact measure_preimage_add_right (volume : Measure (Grid n)) (fun _ => a)
    ((fun x : Grid n => (x, a)) ⁻¹' A)

private noncomputable def parameterize (j : Fin (n + 2)) (p : Grid n × ℝ) :
    Fin (n + 2) → ℝ := fun i => position p.2 p.1 (rotateAfter j i)

private theorem parameterize_preserving (j : Fin (n + 2)) :
    MeasurePreserving (parameterize j)
      ((volume : Measure (Grid n)).prod (volume : Measure ℝ)) volume := by
  have hcons : MeasurePreserving (fun p : ℝ × Grid n => (Fin.cons p.1 p.2 : Fin (n + 2) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Grid n))) volume := by
    have := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) 0).symm
    convert this using 1
    funext p
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  have hperm := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => ℝ)
    (rotateAfter j)).symm
  have h := hperm.comp (hcons.comp (Measure.measurePreserving_swap.comp addHeight_preserving))
  convert h using 1
  funext p i
  change position p.2 p.1 (rotateAfter j i) =
    (Equiv.piCongrLeft (fun _ : Fin (n + 2) => ℝ) (rotateAfter j)).symm
      (@Fin.cons (n + 1) (fun _ => ℝ) p.2 (p.1 + fun _ => p.2)) i
  rw [Equiv.piCongrLeft_symm_apply]
  generalize rotateAfter j i = k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp [position, cycleValue]
  · simp [position, cycleValue, add_comm]

private noncomputable def readCentered (j : Fin (n + 2)) (y : Fin (n + 2) → ℝ) :
    Grid n := fun i => y ((rotateAfter j).symm i.succ) - y ((rotateAfter j).symm 0)

private theorem measurable_readCentered (j : Fin (n + 2)) : Measurable (readCentered j) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)

private theorem readCentered_parameterize (j : Fin (n + 2)) (p : Grid n × ℝ) :
    readCentered j (parameterize j p) = p.1 := by
  funext i
  simp [readCentered, parameterize, position, cycleValue]

private theorem eval_centered_on_gap (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) (u : unitInterval)
    (hu : (u : ℝ) ∈ Ioo (gridTime t j) (gridTime t (j + 1)))
    (e : C(unitInterval, ℝ)) (he : e 0 = e 1) :
    (fun i => centeredRotate (e, unitInterval.symm u) (t i)) =
      readCentered j (fun i => e (sortedGrid t ht hi j hu i)) := by
  have hzero : sortedGrid t ht hi j hu ((rotateAfter j).symm 0) = unitInterval.symm u := by
    apply Subtype.ext
    simp [sortedGrid, cutTime_zero, unitInterval.coe_symm_eq]
  have hsucc (i : Fin (n + 1)) :
      sortedGrid t ht hi j hu ((rotateAfter j).symm i.succ) =
        Coding.circularShift (unitInterval.symm u) (t i) := by
    apply Subtype.ext
    simpa [sortedGrid, Coding.circularShift] using (cutTime_shift t ht hi j u hu i).symm
  funext i
  simp [centeredRotate, he, readCentered, hzero, hsucc]

private theorem lintegral_centered_on_gap (μ : Measure C(unitInterval, ℝ))
    (hloop : ∀ᵐ e ∂μ, e 0 = e 1)
    (hB : ∀ (m : ℕ) (r : Fin (m + 1) → unitInterval), StrictMono r →
      (∀ i, 0 < r i ∧ r i < 1) →
      μ.map (fun e i => e (r i)) =
        (volume : Measure (Fin (m + 1) → ℝ)).withDensity (radialGridDensity r))
    (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) (u : unitInterval)
    (hu : (u : ℝ) ∈ Ioo (gridTime t j) (gridTime t (j + 1)))
    (F : Grid n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ e, F (fun i => centeredRotate (e, unitInterval.symm u) (t i)) ∂μ) =
      ∫⁻ p, gapKernel t j u p.2 p.1 * F p.1
        ∂(volume : Measure (Grid n)).prod (volume : Measure ℝ) := by
  let r := sortedGrid t ht hi j hu
  let E : C(unitInterval, ℝ) → Fin (n + 2) → ℝ := fun e i => e (r i)
  have hE : Measurable E := Measurable.of_eval fun i => ContinuousMap.measurable_eval (r i)
  have hkeep : Measurable (fun y => F (readCentered j y)) :=
    hF.comp (measurable_readCentered j)
  calc
    _ = ∫⁻ e, F (readCentered j (E e)) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hloop] with e he
      rw [eval_centered_on_gap t ht hi j u hu e he]
    _ = ∫⁻ y, F (readCentered j y) ∂(volume : Measure (Fin (n + 2) → ℝ)).withDensity
          (radialGridDensity r) := by
      rw [← hB (n + 1) r (sortedGrid_strict t ht hi j hu) (sortedGrid_interior t ht hi j hu),
        lintegral_map hkeep hE]
    _ = _ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_radialGridDensity r) hkeep]
      rw [← (parameterize_preserving j).lintegral_comp
        ((measurable_radialGridDensity r).mul hkeep)]
      apply lintegral_congr
      intro p
      change radialGridDensity r (parameterize j p) * F (readCentered j (parameterize j p)) = _
      rw [readCentered_parameterize]
      exact congrArg (· * F p.1) (sortedDensity t ht hi j hu p.2 p.1)

private theorem measurable_position (k : Fin (n + 2)) :
    Measurable (fun p : Grid n × ℝ => position p.2 p.1 k) := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simpa [position, cycleValue] using
      (measurable_snd : Measurable (Prod.snd : Grid n × ℝ → ℝ))
  · exact measurable_snd.add ((measurable_pi_apply i).comp measurable_fst)

private theorem measurable_fp_joint : Measurable (fun p : ℝ × ℝ => fp p.1 p.2) := by
  unfold fp Radial.pdf
  fun_prop

private theorem measurable_gapKernel (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2)) :
    Measurable (fun p : ℝ × (Grid n × ℝ) => gapKernel t j p.1 p.2.2 p.2.1) := by
  unfold gapKernel
  have hp (k : Fin (n + 2)) :
      Measurable (fun p : ℝ × (Grid n × ℝ) => position p.2.2 p.2.1 k) :=
    (measurable_position k).comp measurable_snd
  apply Measurable.ite
  · have hs : {p : ℝ × (Grid n × ℝ) | ∀ k, 0 < position p.2.2 p.2.1 k} =
        ⋂ k, {p : ℝ × (Grid n × ℝ) | 0 < position p.2.2 p.2.1 k} := by ext; simp
    rw [hs]
    exact MeasurableSet.iInter fun k => measurableSet_lt measurable_const (hp k)
  · apply Measurable.ennreal_ofReal
    refine (measurable_const.mul (Finset.measurable_prod _ fun k _ => ?_)).mul ?_
    · exact ((Radial.measurable_pdf _).comp ((hp _).sub (hp _))).sub
        ((Radial.measurable_pdf _).comp ((hp _).add (hp _)))
    · exact (measurable_fp_joint.comp ((measurable_fst.sub_const _).prodMk (hp j))).mul
        (measurable_fp_joint.comp ((measurable_const.sub measurable_fst).prodMk (hp (next j))))
  · exact measurable_const

/-! The minimum over the cyclic grid determines the lower integration endpoint for the height.
A killed factor based at a minimizing coordinate vanishes at this endpoint. -/

private noncomputable def lowerHeight (z : Grid n) : ℝ :=
  -((Finset.univ.image (cycleValue z)).min' (Finset.univ_nonempty.image _))

private theorem lowerHeight_spec (z : Grid n) :
    (∀ k, 0 ≤ position (lowerHeight z) z k) ∧ ∃ k, position (lowerHeight z) z k = 0 := by
  classical
  let S := Finset.univ.image (cycleValue z)
  have hn : S.Nonempty := Finset.univ_nonempty.image _
  have hmin (k : Fin (n + 2)) : S.min' hn ≤ cycleValue z k :=
    S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  constructor
  · exact fun k => by simpa [position, lowerHeight, S] using (sub_nonneg.mpr (hmin k))
  · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem S hn)
    exact ⟨k, by change -(S.min' hn) + cycleValue z k = 0; rw [hk]; ring⟩

private theorem positive_positions (z : Grid n) (a : ℝ) :
    (∀ k, 0 < position a z k) ↔ lowerHeight z < a := by
  obtain ⟨hn, k, hk⟩ := lowerHeight_spec z
  constructor
  · intro h
    have := h k
    unfold position at hk this
    linarith
  · intro ha k
    have := hn k
    unfold position at this ⊢
    linarith

private theorem nonnegative_positions (z : Grid n) {a : ℝ} (ha : lowerHeight z ≤ a)
    (k : Fin (n + 2)) : 0 ≤ position a z k := by
  have h := (lowerHeight_spec z).1 k
  unfold position at h ⊢
  linarith

private theorem fp_nonneg {h x : ℝ} (hh : 0 ≤ h) (hx : 0 ≤ x) : 0 ≤ fp h x :=
  div_nonneg (mul_nonneg hx (gaussianPDFReal_nonneg _ _ _)) hh

private noncomputable def killedProd (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2))
    (a : ℝ) (z : Grid n) :=
  ∏ k ∈ Finset.univ.erase j, killed (gapLength t k) (position a z k) (position a z (next k))

private theorem killedProd_nonneg (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {a : ℝ} (z : Grid n)
    (ha : lowerHeight z ≤ a) : 0 ≤ killedProd t j a z :=
  Finset.prod_nonneg fun k _ => killed_nonneg (sub_pos.mpr (gridTime_lt t ht hi _ k.isLt))
    (nonnegative_positions z ha k) (nonnegative_positions z ha (next k))

private theorem lintegral_fp_gap {l r x y : ℝ} (hlr : l < r) (hx : 0 < x) (hy : 0 < y) :
    ∫⁻ u in Ioo l r, ENNReal.ofReal (fp (u - l) x * fp (r - u) y) =
      ENNReal.ofReal (fp (r - l) (x + y)) := by
  let f : ℝ → ℝ := fun v => v + l
  have him : f '' Ioo 0 (r - l) = Ioo l r := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro hu
      exact ⟨u - l, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [f]⟩
  have hd (v : ℝ) (_ : v ∈ Ioo 0 (r - l)) : HasDerivWithinAt f 1 (Ioo 0 (r - l)) v :=
    ((hasDerivAt_id v).add_const l).hasDerivWithinAt
  have hinj : InjOn f (Ioo 0 (r - l)) := fun _ _ _ _ h => add_right_cancel h
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hd hinj]
  simpa [f, show ∀ v : ℝ, r - (v + l) = r - l - v by intro; ring] using
    (lintegral_fp_conv (sub_pos.mpr hlr) hx hy)

private noncomputable def gapTerm (t : Fin (n + 1) → unitInterval) (j : Fin (n + 2))
    (a : ℝ) (z : Grid n) :=
  killedProd t j a z *
    (2 * fp (gapLength t j) (position a z j + position a z (next j)))

private theorem gapTerm_nonneg (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) {a : ℝ} (z : Grid n)
    (ha : lowerHeight z ≤ a) : 0 ≤ gapTerm t j a z :=
  mul_nonneg (killedProd_nonneg t ht hi j z ha) (mul_nonneg zero_le_two
    (fp_nonneg (sub_nonneg.mpr (gridTime_lt t ht hi _ j.isLt).le)
      (add_nonneg (nonnegative_positions z ha _) (nonnegative_positions z ha _))))

private theorem lintegral_gapKernel (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (j : Fin (n + 2)) (a : ℝ) (z : Grid n) :
    ∫⁻ u in Ioo (gridTime t j) (gridTime t (j + 1)), gapKernel t j u a z =
      if lowerHeight z < a then ENNReal.ofReal ((Radial.pdf 1 0)⁻¹ * gapTerm t j a z)
      else 0 := by
  by_cases ha : lowerHeight z < a
  · have hpos := (positive_positions z a).2 ha
    have hprod := killedProd_nonneg t ht hi j z ha.le
    have hc : 0 ≤ normalizer * killedProd t j a z := mul_nonneg normalizer_nonneg hprod
    simp only [gapKernel, ite_eq_left hpos, ite_eq_left ha]
    change (∫⁻ u in Ioo (gridTime t j) (gridTime t (j + 1)),
        ENNReal.ofReal ((normalizer * killedProd t j a z) *
          (fp (u - gridTime t j) (position a z j) *
            fp (gridTime t (j + 1) - u) (position a z (next j))))) = _
    simp_rw [ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_fp_gap (gridTime_lt t ht hi _ j.isLt) (hpos _) (hpos _),
      ← ENNReal.ofReal_mul hc]
    congr 1
    unfold normalizer gapTerm gapLength
    ring
  · simp [gapKernel, positive_positions, ha]

private theorem bridgeGridDensity_eq_cycle (t : Fin (n + 1) → unitInterval) (z : Grid n) :
    bridgeGridDensity t z = ENNReal.ofReal ((Radial.pdf 1 0)⁻¹ *
      ∏ k : Fin (n + 2), Radial.pdf (gapLength t k)
        (cycleValue z (next k) - cycleValue z k)) := by
  unfold bridgeGridDensity
  simp only [times_eq, values_eq, Fin.val_succ, Fin.val_castSucc]
  simp only [cycleValue_next]
  simp only [gapLength, Radial.pdf, cycleValue_eq]
  norm_num [div_eq_mul_inv, mul_comm]

private theorem lintegral_sum_gapKernel (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (z : Grid n) :
    ∫⁻ a : ℝ, ∑ j : Fin (n + 2),
      ∫⁻ u in Ioo (gridTime t j) (gridTime t (j + 1)), gapKernel t j u a z =
        bridgeGridDensity t z := by
  classical
  let a₀ := lowerHeight z
  let d : Fin (n + 2) → ℝ := fun k => cycleValue z (next k) - cycleValue z k
  let c : Fin (n + 2) → ℝ := fun k => cycleValue z k + cycleValue z (next k)
  have hp (a : ℝ) (k : Fin (n + 2)) :
      2 * a + c k = position a z k + position a z (next k) := by
    unfold c position
    ring
  have hk (a : ℝ) (k : Fin (n + 2)) :
      qa (gapLength t k) (d k) (c k) a =
        killed (gapLength t k) (position a z k) (position a z (next k)) := by
    unfold qa killed
    rw [hp]
    congr 2 <;> simp only [d, position] <;> ring
  have hq a (ha : a₀ ≤ a) k : 0 ≤ qa (gapLength t k) (d k) (c k) a := by
    rw [hk]
    exact killed_nonneg (sub_pos.mpr (gridTime_lt t ht hi _ k.isLt))
      (nonnegative_positions z ha _) (nonnegative_positions z ha _)
  have hc a (ha : a₀ ≤ a) k : 0 ≤ 2 * a + c k := by
    rw [hp]
    exact add_nonneg (nonnegative_positions z ha _) (nonnegative_positions z ha _)
  have hzero : (∏ k, qa (gapLength t k) (d k) (c k) a₀) = 0 := by
    obtain ⟨k, h₀⟩ := (lowerHeight_spec z).2
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, h₀, killed_zero_left])
  have hFTC := lintegral_Ioi_deriv_prod_qa (gapLength t) d c
    (fun k => sub_pos.mpr (gridTime_lt t ht hi _ k.isLt)) a₀ hq hc
  rw [hzero, sub_zero] at hFTC
  simp_rw [hk, hp] at hFTC
  change (∫⁻ a in Ioi a₀, ENNReal.ofReal (∑ j, gapTerm t j a z)) = _ at hFTC
  let B : ℝ → ℝ≥0∞ := fun a => ENNReal.ofReal (∑ j, gapTerm t j a z)
  have hN : 0 ≤ (Radial.pdf 1 0)⁻¹ := inv_nonneg.mpr pdf_one_pos.le
  calc
    _ = ∫⁻ a, (Ioi a₀).indicator
          (fun a => ENNReal.ofReal ((Radial.pdf 1 0)⁻¹) * B a) a := by
      apply lintegral_congr
      intro a
      simp_rw [lintegral_gapKernel t ht hi]
      by_cases ha : a₀ < a
      · simp only [a₀] at ha
        simp only [ha, ite_true, B, Set.indicator_of_mem (show a ∈ Ioi a₀ from ha)]
        simp_rw [ENNReal.ofReal_mul hN]
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          gapTerm_nonneg t ht hi j z ha.le]
      · simp [a₀] at ha
        simp [not_lt.mpr ha, B, Set.indicator_of_notMem
          (show a ∉ Ioi a₀ from not_lt.mpr ha)]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioi,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      change ENNReal.ofReal ((Radial.pdf 1 0)⁻¹) *
        (∫⁻ a in Ioi a₀, ENNReal.ofReal (∑ j, gapTerm t j a z)) = _
      rw [hFTC, ← ENNReal.ofReal_mul hN]
      exact (bridgeGridDensity_eq_cycle t z).symm

private theorem split_gaps (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (F : ℝ → ℝ≥0∞) :
    ∫⁻ u in Icc (0 : ℝ) 1, F u =
      ∑ j : Fin (n + 2), ∫⁻ u in Ioo (gridTime t j) (gridTime t (j + 1)), F u := by
  let G (j : Fin (n + 2)) := Ioc (gridTime t j) (gridTime t (j + 1))
  have hm := gridTime_mono t ht hi
  have hcover : (⋃ j, G j) = Ioc 0 1 := by
    refine le_antisymm ?_ ?_
    · apply iUnion_subset
      intro j u hu
      exact ⟨(gridTime_nonneg t j).trans_lt hu.1, hu.2.trans (by
        simpa [gridTime_of_le t (n + 2) le_rfl] using
          hm (show (j : ℕ) + 1 ≤ n + 2 by omega))⟩
    · intro u hu
      have hh := Ioc_subset_biUnion_Ioc (n + 2) (gridTime t)
      rw [gridTime_zero, gridTime_of_le t (n + 2) le_rfl] at hh
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hh hu)
      obtain ⟨hj, hju⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hju⟩
  have hd : Pairwise (fun i j => Disjoint (G i) (G j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Ioc_disjoint_Ioc_of_le (hm (Nat.succ_le_of_lt (Fin.lt_def.mp h)))
    · exact (Ioc_disjoint_Ioc_of_le (hm (Nat.succ_le_of_lt (Fin.lt_def.mp h)))).symm
  rw [← restrict_Ioc_eq_restrict_Icc, ← hcover,
    lintegral_iUnion (fun _ => measurableSet_Ioc) hd, tsum_fintype]
  simp only [restrict_Ioo_eq_restrict_Ioc]

private theorem lintegral_rotate_test (μ : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure μ]
    (hloop : ∀ᵐ e ∂μ, e 0 = e 1)
    (hB : ∀ (m : ℕ) (r : Fin (m + 1) → unitInterval), StrictMono r →
      (∀ i, 0 < r i ∧ r i < 1) →
      μ.map (fun e i => e (r i)) =
        (volume : Measure (Fin (m + 1) → ℝ)).withDensity (radialGridDensity r))
    (t : Fin (n + 1) → unitInterval) (ht : StrictMono t)
    (hi : ∀ i, 0 < t i ∧ t i < 1) (F : Grid n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (fun i => centeredRotate p (t i)) ∂μ.prod (volume : Measure unitInterval)) =
      ∫⁻ z, bridgeGridDensity t z * F z := by
  let J (s : unitInterval) := ∫⁻ e, F (fun i => centeredRotate (e, s) (t i)) ∂μ
  have hR : Measurable (fun (p : C(unitInterval, ℝ) × unitInterval) (i : Fin (n + 1)) =>
      centeredRotate p (t i)) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp measurable_centeredRotate
  have hJ : Measurable J := (hF.comp hR).lintegral_prod_left'
  let P := (volume : Measure (Grid n)).prod (volume : Measure ℝ)
  let G (j : Fin (n + 2)) := Ioo (gridTime t j) (gridTime t (j + 1))
  let D (j : Fin (n + 2)) (p : Grid n × ℝ) := ∫⁻ u in G j, gapKernel t j u p.2 p.1
  have hD (j : Fin (n + 2)) : Measurable (D j) :=
    (measurable_gapKernel t j).lintegral_prod_left'
  let d (p : Grid n × ℝ) := ∑ j, D j p
  have hd : Measurable d := Finset.measurable_sum _ fun j _ => hD j
  let project : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hproject : Measurable project := continuous_projIcc.measurable
  calc
    _ = ∫⁻ s, J s := lintegral_prod_symm' _ (hF.comp hR)
    _ = ∫⁻ u in Icc (0 : ℝ) 1, J (unitInterval.symm (project u)) := by
      have h := unitInterval.measurePreserving_coe.lintegral_comp
        (f := fun u : ℝ => J (unitInterval.symm (project u)))
        (hJ.comp (unitInterval.measurePreserving_symm.measurable.comp hproject))
      rw [← h]
      simpa only [project, projIcc_val] using
        (unitInterval.measurePreserving_symm.lintegral_comp hJ).symm
    _ = ∑ j : Fin (n + 2), ∫⁻ u in G j, J (unitInterval.symm (project u)) :=
      split_gaps t ht hi _
    _ = ∑ j : Fin (n + 2), ∫⁻ p, D j p * F p.1 ∂P := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∫⁻ u in G j, ∫⁻ p, gapKernel t j u p.2 p.1 * F p.1 ∂P := by
          apply setLIntegral_congr_fun measurableSet_Ioo
          intro u hu
          have huI : u ∈ Icc (0 : ℝ) 1 := by
            refine ⟨(gridTime_nonneg t j).trans hu.1.le, hu.2.le.trans ?_⟩
            simpa [gridTime_of_le t (n + 2) le_rfl] using
              gridTime_mono t ht hi (show (j : ℕ) + 1 ≤ n + 2 by omega)
          simpa only [J, project, projIcc_of_mem zero_le_one huI, P] using
            lintegral_centered_on_gap μ hloop hB t ht hi j ⟨u, huI⟩ hu F hF
        _ = ∫⁻ p, (∫⁻ u in G j, gapKernel t j u p.2 p.1 * F p.1) ∂P :=
          lintegral_lintegral_swap (μ := volume.restrict (G j)) (ν := P)
            (f := fun u p => gapKernel t j u p.2 p.1 * F p.1)
            ((measurable_gapKernel t j).mul
              (hF.comp (measurable_fst.comp measurable_snd))).aemeasurable
        _ = _ := by
          apply lintegral_congr
          intro p
          exact lintegral_mul_const _ ((measurable_gapKernel t j).comp
            (measurable_id.prodMk measurable_const))
    _ = ∫⁻ p, d p * F p.1 ∂P := by
      simp only [d, Finset.sum_mul]
      exact (lintegral_finsetSum _ (fun j _ => (hD j).mul (hF.comp measurable_fst))).symm
    _ = _ := by
      have hdf : Measurable (fun p : Grid n × ℝ => d p * F p.1) :=
        hd.mul (hF.comp measurable_fst)
      rw [show P = (volume : Measure (Grid n)).prod (volume : Measure ℝ) from rfl,
        lintegral_prod _ hdf.aemeasurable]
      apply lintegral_congr
      intro z
      have hm : Measurable (fun a : ℝ => d (z, a)) :=
        hd.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const (F z) hm]
      exact congrArg (· * F z) (lintegral_sum_gapKernel t ht hi z)

/-- Rotating a path at an independent uniform time and centering it: if the path is almost
surely a loop and has the radial grid density on every strictly increasing interior grid, the
rotated path has the scalar bridge grid density on every such grid. This is the finite-grid
form of `[Biane1986]`, Théorème 2, for any law with the radial grid densities. -/
theorem map_eval_centeredRotate_eq_withDensity_of_loop (μ : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure μ] (hloop : ∀ᵐ e ∂μ, e 0 = e 1)
    (hB : ∀ (m : ℕ) (r : Fin (m + 1) → unitInterval), StrictMono r →
      (∀ i, 0 < r i ∧ r i < 1) →
      μ.map (fun e i => e (r i)) =
        (volume : Measure (Fin (m + 1) → ℝ)).withDensity (radialGridDensity r))
    (t : Fin (n + 1) → unitInterval) (ht : StrictMono t) (hinterior : ∀ i, 0 < t i ∧ t i < 1) :
    (μ.prod (volume : Measure unitInterval)).map (fun z i => centeredRotate z (t i)) =
      (volume : Measure (Fin (n + 1) → ℝ)).withDensity (bridgeGridDensity t) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hR : Measurable (fun (p : C(unitInterval, ℝ) × unitInterval) (i : Fin (n + 1)) =>
      centeredRotate p (t i)) :=
    Measurable.of_eval fun i => (ContinuousMap.measurable_eval _).comp measurable_centeredRotate
  rw [lintegral_map hF hR,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_bridgeGridDensity t) hF]
  exact lintegral_rotate_test μ hloop hB t ht hinterior F hF

/-! ### Cylinders and loops -/

private theorem map_eq_of_subsingleton {β : Type*} [MeasurableSpace β] [Subsingleton β]
    (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : μ = ν := by
  ext s _
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hs : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    simp [hs]

private theorem map_grid_eq (μ₁ μ₂ : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hgrid : ∀ (n : ℕ) (t : Fin (n + 1) → unitInterval), StrictMono t →
      (∀ i, 0 < t i ∧ t i < 1) →
        μ₁.map (fun f i => f (t i)) = μ₂.map (fun f i => f (t i)))
    (m : ℕ) (t : Fin m → unitInterval) (ht : StrictMono t) (hint : ∀ i, 0 < t i ∧ t i < 1) :
    μ₁.map (fun f i => f (t i)) = μ₂.map (fun f i => f (t i)) := by
  cases m with
  | zero => exact map_eq_of_subsingleton _ _
  | succ n => exact hgrid n t ht hint

/-- Two path laws with zero endpoints agree once all interior grid laws agree. -/
theorem eq_of_map_grid (μ₁ μ₂ : Measure C(unitInterval, ℝ))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : ∀ᵐ f ∂μ₁, f 0 = 0 ∧ f 1 = 0) (h₂ : ∀ᵐ f ∂μ₂, f 0 = 0 ∧ f 1 = 0)
    (hgrid : ∀ (n : ℕ) (t : Fin (n + 1) → unitInterval), StrictMono t →
      (∀ i, 0 < t i ∧ t i < 1) →
        μ₁.map (fun f i => f (t i)) = μ₂.map (fun f i => f (t i))) :
    μ₁ = μ₂ := by
  classical
  have hfin : ∀ I : Finset unitInterval,
      μ₁.map (fun (f : C(unitInterval, ℝ)) (i : I) => f i) =
        μ₂.map (fun (f : C(unitInterval, ℝ)) (i : I) => f i) := by
    intro I
    let J := I.filter (fun i => 0 < i ∧ i < 1)
    let e := J.orderEmbOfFin rfl
    let g : C(unitInterval, ℝ) → Fin J.card → ℝ := fun f k => f (e k)
    let Φ : (Fin J.card → ℝ) → (I → ℝ) := fun x i =>
      if h : (i : unitInterval) ∈ J then x ((J.orderIsoOfFin rfl).symm ⟨i, h⟩) else 0
    have hg : Measurable g := Measurable.of_eval fun k => ContinuousMap.measurable_eval _
    have hΦ : Measurable Φ := by
      refine Measurable.of_eval fun i => ?_
      by_cases h : (i : unitInterval) ∈ J
      · simpa only [Φ, h, dite_true] using measurable_pi_apply _
      · simpa only [Φ, h, dite_false] using measurable_const
    have hcomp (μ : Measure C(unitInterval, ℝ)) (hμ : ∀ᵐ f ∂μ, f 0 = 0 ∧ f 1 = 0) :
        μ.map (fun (f : C(unitInterval, ℝ)) (i : I) => f i) = (μ.map g).map Φ := by
      rw [Measure.map_map hΦ hg]
      apply Measure.map_congr
      filter_upwards [hμ] with f hf
      funext i
      simp only [Function.comp_apply, Φ, g]
      split_ifs with h
      · congr 1
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      · have hi : ¬ (0 < (i : unitInterval) ∧ (i : unitInterval) < 1) := fun hi =>
          h (Finset.mem_filter.mpr ⟨i.2, hi⟩)
        rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ i from unitInterval.nonneg') with
          h0 | h0
        · rw [← h0]; exact hf.1
        · have h1 : (i : unitInterval) = 1 :=
            le_antisymm le_top (not_lt.mp fun h1 => hi ⟨h0, h1⟩)
          rw [h1]; exact hf.2
    rw [hcomp μ₁ h₁, hcomp μ₂ h₂, map_grid_eq μ₁ μ₂ hgrid J.card e e.strictMono
      fun k => (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl k)).2]
  let values : C(unitInterval, ℝ) → (unitInterval → ℝ) := fun f => f
  let cylinders := {s : Set C(unitInterval, ℝ) |
    ∃ t ∈ measurableCylinders (fun _ : unitInterval => ℝ), values ⁻¹' t = s}
  have hgen : (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.generateFrom cylinders := by
    rw [show (inferInstance : MeasurableSpace C(unitInterval, ℝ)) =
      MeasurableSpace.comap values MeasurableSpace.pi by
        rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
        simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup,
          MeasurableSpace.comap_comp]
        rfl]
    rw [generateFrom_measurableCylinders.symm, MeasurableSpace.comap_generateFrom]
    rfl
  apply ext_of_generate_finite cylinders hgen
    (IsPiSystem.comap isPiSystem_measurableCylinders values)
  · rintro s ⟨t, ht, rfl⟩
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have heval : Measurable (fun (f : C(unitInterval, ℝ)) (i : I) => f i) :=
      Measurable.of_eval fun i => ContinuousMap.measurable_eval (i : unitInterval)
    have h := congrArg (fun μ : Measure (I → ℝ) => μ S) (hfin I)
    simp only [Measure.map_apply heval hS] at h
    exact h
  · simp

/-- On a loop, a value at a time read modulo one is the value at that time. -/
theorem loop_value_fract (E : C(unitInterval, ℝ)) (hloop : E 0 = E 1) (x : ℝ)
    (u : unitInterval) (hx : Int.fract x = Int.fract (u : ℝ)) :
    E ⟨Int.fract x, unitInterval.fract_mem x⟩ = E u := by
  by_cases hu : (u : ℝ) = 1
  · have hu' : u = 1 := Subtype.ext hu
    subst hu'
    have hz : (⟨Int.fract x, unitInterval.fract_mem x⟩ : unitInterval) = 0 := by
      ext
      simp [hx]
    rw [hz, hloop]
  · have hlt : (u : ℝ) < 1 := lt_of_le_of_ne (unitInterval.le_one u) hu
    congr 1
    ext
    change Int.fract x = (u : ℝ)
    rw [hx]
    exact Int.fract_eq_self.mpr ⟨unitInterval.nonneg u, hlt⟩

end BGW.ContinuumTrees.StandardBrownianExcursion.Rotation
