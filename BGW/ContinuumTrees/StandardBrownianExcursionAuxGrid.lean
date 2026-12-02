/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridge

/-!
# Grid values of the Brownian bridge

On a strictly increasing grid of interior times, the bridge values are partial sums of the
independent Gaussian increments of the constructed Brownian motion, corrected by the terminal
sum. The inverse transform, from grid values and terminal sum to increments, is a composition of
two unipotent linear maps, hence preserves Lebesgue measure. The Gaussian product density of the
increments splits off a standard Gaussian factor in the terminal sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.StandardBrownianExcursion.GridAux

variable {n : ℕ}

/-- Grid times indexed by `ℕ`: `0`, the interior times, then `1`. -/
noncomputable def gridTime (t : Fin n → unitInterval) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if h : k - 1 < n then (t ⟨k - 1, h⟩ : ℝ) else 1

/-- Grid values indexed by `ℕ`: `0`, the interior values, then `0`. -/
noncomputable def gridValue (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if h : k - 1 < n then x ⟨k - 1, h⟩ else 0

theorem times_eq (t : Fin n → unitInterval) (k : Fin (n + 2)) :
    (Fin.cons 0 (Fin.snoc (fun i => (t i : ℝ)) 1) : Fin (n + 2) → ℝ) k = gridTime t k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [gridTime]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [gridTime]
    · simp [gridTime]

theorem values_eq (x : Fin n → ℝ) (k : Fin (n + 2)) :
    (Fin.cons 0 (Fin.snoc x 0) : Fin (n + 2) → ℝ) k = gridValue x k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [gridValue]
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [gridValue]
    · simp [gridValue]

theorem gridTime_zero (t : Fin n → unitInterval) : gridTime t 0 = 0 := by
  simp [gridTime]

theorem gridTime_succ (t : Fin n → unitInterval) (i : ℕ) (hi : i < n) :
    gridTime t (i + 1) = t ⟨i, hi⟩ := by simp [gridTime, hi]

theorem gridTime_of_le (t : Fin n → unitInterval) (k : ℕ) (hk : n + 1 ≤ k) :
    gridTime t k = 1 := by
  have h0 : k ≠ 0 := by omega
  have h1 : ¬ k - 1 < n := by omega
  simp [gridTime, h0, h1]

private theorem gridValue_zero (x : Fin n → ℝ) : gridValue x 0 = 0 := by simp [gridValue]

theorem gridValue_succ (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
    gridValue x (i + 1) = x ⟨i, hi⟩ := by simp [gridValue, hi]

theorem gridValue_of_le (x : Fin n → ℝ) (k : ℕ) (hk : n + 1 ≤ k) :
    gridValue x k = 0 := by
  have h0 : k ≠ 0 := by omega
  have h1 : ¬ k - 1 < n := by omega
  simp [gridValue, h0, h1]

theorem gridTime_nonneg (t : Fin n → unitInterval) (k : ℕ) : 0 ≤ gridTime t k := by
  unfold gridTime
  split_ifs
  · exact le_rfl
  · exact unitInterval.nonneg _
  · exact zero_le_one

theorem gridTime_lt (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (k : ℕ) (hk : k < n + 1) :
    gridTime t k < gridTime t (k + 1) := by
  rcases k with _ | m
  · rw [gridTime_zero]
    by_cases h0 : 0 < n
    · rw [gridTime_succ t 0 h0]; exact (hint _).1
    · rw [gridTime_of_le t 1 (by omega)]; exact zero_lt_one
  · have hm : m < n := by omega
    rw [gridTime_succ t m hm]
    by_cases h1 : m + 1 < n
    · rw [gridTime_succ t (m + 1) h1]
      exact ht (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, h1⟩ from Fin.mk_lt_mk.mpr (by omega))
    · rw [gridTime_of_le t (m + 1 + 1) (by omega)]; exact (hint _).2

theorem gridTime_mono (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) : Monotone (gridTime t) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < n + 1
  · exact (gridTime_lt t ht hint k hk).le
  · rw [gridTime_of_le t k (by omega), gridTime_of_le t (k + 1) (by omega)]

/-- Telescoping over the `n + 1` grid gaps. -/
private theorem sum_fin_sub (f : ℕ → ℝ) :
    ∑ k : Fin (n + 1), (f (k + 1) - f k) = f (n + 1) - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) (n + 1), Finset.sum_range_sub]

private theorem pdf_shift (h a w : ℝ) (hh : 0 < h) :
    gaussianPDFReal 0 h.toNNReal (a + h * w) =
      gaussianPDFReal 0 h.toNNReal a * Real.exp (-(a * w) - h * w ^ 2 / 2) := by
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hh.le, sub_zero]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem pdf_one (w : ℝ) :
    gaussianPDFReal 0 1 w = gaussianPDFReal 0 1 0 * Real.exp (-(w ^ 2 / 2)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The Gaussian shear identity behind the bridge density. -/
theorem prod_pdf_shift (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (x : Fin n → ℝ) (w : ℝ) :
    ∏ k : Fin (n + 1), gaussianPDFReal 0 (gridTime t (k + 1) - gridTime t k).toNNReal
        (gridValue x (k + 1) - gridValue x k + (gridTime t (k + 1) - gridTime t k) * w) =
      (∏ k : Fin (n + 1), gaussianPDFReal 0 (gridTime t (k + 1) - gridTime t k).toNNReal
        (gridValue x (k + 1) - gridValue x k)) / gaussianPDFReal 0 1 0 *
        gaussianPDFReal 0 1 w := by
  have hpos (k : Fin (n + 1)) : 0 < gridTime t (k + 1) - gridTime t k :=
    sub_pos.mpr (gridTime_lt t ht hint k k.isLt)
  simp_rw [pdf_shift _ _ w (hpos _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum : ∑ k : Fin (n + 1), (-((gridValue x (k + 1) - gridValue x k) * w) -
      (gridTime t (k + 1) - gridTime t k) * w ^ 2 / 2) = -(w ^ 2 / 2) := by
    have h1 := sum_fin_sub (n := n) (gridValue x)
    have h2 := sum_fin_sub (n := n) (gridTime t)
    rw [gridValue_of_le x (n + 1) le_rfl, gridValue_zero] at h1
    rw [gridTime_of_le t (n + 1) le_rfl, gridTime_zero] at h2
    have : ∑ k : Fin (n + 1), (-((gridValue x (k + 1) - gridValue x k) * w) -
        (gridTime t (k + 1) - gridTime t k) * w ^ 2 / 2) =
        -w * (∑ k : Fin (n + 1), (gridValue x (k + 1) - gridValue x k)) +
          -(w ^ 2 / 2) * (∑ k : Fin (n + 1), (gridTime t (k + 1) - gridTime t k)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this, h1, h2]
    ring
  rw [hsum, pdf_one w]
  have hp : gaussianPDFReal 0 1 0 ≠ 0 := (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
  field_simp

/-- Lebesgue integral of a coordinatewise product on `Fin m → ℝ`. -/
private theorem lintegral_pi_prod {m : ℕ} (f : Fin m → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → ℝ, ∏ i, f i (x i) ∂(Measure.pi fun _ => (volume : Measure ℝ)) =
      ∏ i, ∫⁻ y, f i y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ))
      0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ i : Fin m, f i.succ (y i))
      (hf 0).aemeasurable (Finset.measurable_prod Finset.univ fun (i : Fin m) _ =>
        (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      ih (fun i => f i.succ) fun i => hf i.succ]

/-- A finite product of nondegenerate centered Gaussians has the product density. -/
theorem pi_gaussianReal_eq {m : ℕ} (v : Fin m → ℝ≥0) (hv : ∀ i, v i ≠ 0) :
    Measure.pi (fun i => gaussianReal 0 (v i)) =
      (Measure.pi fun _ => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF 0 (v i) (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
      (fun x : Fin m → ℝ => ∏ i, gaussianPDF 0 (v i) (x i)) =
      fun x => ∏ i, (s i).indicator (gaussianPDF 0 (v i)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod _ fun i => (measurable_gaussianPDF 0 (v i)).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero 0 (hv i), withDensity_apply _ (hs i),
    lintegral_indicator (hs i)]

/-- Pushing a measure with density forward is the same as weighting the source. -/
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {N : α → β} (hN : Measurable N) {ρ : β → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.map N).withDensity ρ = (μ.withDensity (ρ ∘ N)).map N := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hN hs, withDensity_apply _ (hN hs),
    setLIntegral_map hs hρ hN]
  rfl

/-- Zero extension to `ℕ` of a vector indexed by `Fin (n + 1)`. -/
private noncomputable def extN (y : Fin (n + 1) → ℝ) (m : ℕ) : ℝ :=
  if h : m < n + 1 then y ⟨m, h⟩ else 0

private theorem extN_add (y z : Fin (n + 1) → ℝ) (m : ℕ) :
    extN (y + z) m = extN y m + extN z m := by
  unfold extN; split_ifs <;> simp

private theorem extN_smul (c : ℝ) (y : Fin (n + 1) → ℝ) (m : ℕ) :
    extN (c • y) m = c * extN y m := by
  unfold extN; split_ifs <;> simp

private theorem measurable_extN (m : ℕ) :
    Measurable (fun y : Fin (n + 1) → ℝ => extN y m) := by
  unfold extN
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Successive differences, with a zero before the first coordinate. -/
private noncomputable def diffLin : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y k := y k - (if (k : ℕ) = 0 then 0 else extN y (k - 1))
  map_add' y z := by
    funext k
    simp only [Pi.add_apply, extN_add]
    split_ifs <;> ring
  map_smul' c y := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, extN_smul, RingHom.id_apply]
    split_ifs <;> ring

private theorem diffLin_apply (y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    diffLin y k = y k - (if (k : ℕ) = 0 then 0 else extN y (k - 1)) := rfl

/-- Add multiples of the last coordinate to the earlier ones. -/
private noncomputable def shearLin (c : ℕ → ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y k := y k + (if k = Fin.last n then 0 else c (k + 1) * y (Fin.last n))
  map_add' y z := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' a y := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private theorem shearLin_apply (c : ℕ → ℝ) (y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    shearLin c y k = y k + (if k = Fin.last n then 0 else c (k + 1) * y (Fin.last n)) := rfl

private theorem extN_single (j : Fin (n + 1)) (m : ℕ) :
    extN (Pi.single j (1 : ℝ)) m = if m = j then 1 else 0 := by
  unfold extN
  by_cases h : m < n + 1
  · simp [h, Pi.single_apply, Fin.ext_iff]
  · have hm : m ≠ j := by omega
    simp [h, hm]

private theorem det_diffLin : LinearMap.det (diffLin (n := n)) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · refine Finset.prod_eq_one fun k _ => ?_
    rw [LinearMap.toMatrix'_apply, diffLin_apply, extN_single]
    by_cases hk : (k : ℕ) = 0
    · simp [hk]
    · have hk' : (k : ℕ) - 1 ≠ k := by omega
      simp [hk, hk']
  · intro i j hij
    have hij' : i < j := hij
    have h1 : i ≠ j := ne_of_lt hij'
    rw [Fin.lt_def] at hij'
    have h2 : (i : ℕ) - 1 ≠ j := by omega
    rw [LinearMap.toMatrix'_apply, diffLin_apply, extN_single]
    simp [h1, h2]

private theorem det_shearLin (c : ℕ → ℝ) : LinearMap.det (shearLin (n := n) c) = 1 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun k _ => ?_
    rw [LinearMap.toMatrix'_apply, shearLin_apply]
    by_cases hk : k = Fin.last n
    · simp [hk]
    · have hk' : Fin.last n ≠ k := Ne.symm hk
      simp [hk, hk']
  · intro i j hij
    have hij' : j < i := hij
    have h1 : i ≠ j := (ne_of_lt hij').symm
    rw [Fin.lt_def] at hij'
    have h2 : Fin.last n ≠ j := fun e => by
      have := congrArg Fin.val e
      rw [Fin.val_last] at this
      have := i.isLt
      omega
    rw [LinearMap.toMatrix'_apply, shearLin_apply]
    simp [h1, h2]

private theorem measurePreserving_of_det_one
    (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) (h : LinearMap.det L = 1) :
    MeasurePreserving L (Measure.pi fun _ => (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) := by
  refine ⟨L.continuous_of_finiteDimensional.measurable, ?_⟩
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi (f := L) (by rw [h]; norm_num)
  rw [h] at this
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
  rw [← volume_pi]
  exact this

private theorem measurePreserving_snoc :
    MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => (Fin.snoc z.1 z.2 : Fin (n + 1) → ℝ))
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) := by
  have h1 := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℝ)) (Fin.last n)).symm
  have h2 := Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  convert h1.comp h2 using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

/-- The inverse bridge transform: grid values and terminal sum to Gaussian increments. Its
body uses private linear maps and is not exposed; use `gridShear_apply`. -/
@[no_expose] noncomputable def gridShear (t : Fin n → unitInterval) (z : (Fin n → ℝ) × ℝ) :
    Fin (n + 1) → ℝ :=
  diffLin (shearLin (gridTime t) (Fin.snoc z.1 z.2))

theorem measurePreserving_gridShear (t : Fin n → unitInterval) :
    MeasurePreserving (gridShear t)
      ((Measure.pi fun _ => (volume : Measure ℝ)).prod (volume : Measure ℝ))
      (Measure.pi fun _ => (volume : Measure ℝ)) :=
  (measurePreserving_of_det_one _ det_diffLin).comp
    ((measurePreserving_of_det_one _ (det_shearLin _)).comp measurePreserving_snoc)

private theorem shear_snoc (t : Fin n → unitInterval) (x : Fin n → ℝ) (w : ℝ)
    (k : Fin (n + 1)) :
    shearLin (gridTime t) (Fin.snoc x w : Fin (n + 1) → ℝ) k =
      gridValue x (k + 1) + gridTime t (k + 1) * w := by
  obtain ⟨m, hm⟩ := k
  rw [shearLin_apply, Fin.snoc_last]
  by_cases h : m < n
  · have hne : (⟨m, hm⟩ : Fin (n + 1)) ≠ Fin.last n := fun e => by
      have := congrArg Fin.val e
      simp only [Fin.val_last] at this
      omega
    have hs : (Fin.snoc x w : Fin (n + 1) → ℝ) ⟨m, hm⟩ = x ⟨m, h⟩ := by simp [Fin.snoc, h]
    simp only [hne, ↓reduceIte]
    rw [hs, gridValue_succ x m h]
  · have he : (⟨m, hm⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [he]
    simp only [↓reduceIte, Fin.snoc_last, Fin.val_last]
    rw [gridValue_of_le x (n + 1) le_rfl, gridTime_of_le t (n + 1) le_rfl]
    ring

theorem gridShear_apply (t : Fin n → unitInterval) (z : (Fin n → ℝ) × ℝ)
    (k : Fin (n + 1)) :
    gridShear t z k = gridValue z.1 (k + 1) - gridValue z.1 k +
      (gridTime t (k + 1) - gridTime t k) * z.2 := by
  rw [gridShear, diffLin_apply, shear_snoc]
  split_ifs with hk
  · rw [hk, gridValue_zero, gridTime_zero]; ring
  · unfold extN
    have hk' : (k : ℕ) - 1 < n + 1 := by omega
    simp only [hk', ↓reduceDIte]
    rw [shear_snoc]
    have hk1 : (k : ℕ) - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
    simp only [hk1]
    ring

/-- Partial sums of a vector indexed by `Fin (n + 1)`. -/
private noncomputable def gridSum (g : Fin (n + 1) → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, extN g k

/-- Partial sums of increments give the bridge grid values and the terminal sum. Its body
uses private partial sums and is not exposed; use `gridInv_gridShear` and `bridge_eval_eq`. -/
@[no_expose] noncomputable def gridInv (t : Fin n → unitInterval) (g : Fin (n + 1) → ℝ) :
    (Fin n → ℝ) × ℝ :=
  (fun i => gridSum g (i + 1) - (t i : ℝ) * gridSum g (n + 1), gridSum g (n + 1))

private theorem measurable_gridSum (m : ℕ) :
    Measurable (fun g : Fin (n + 1) → ℝ => gridSum g m) :=
  Finset.measurable_sum _ fun k _ => measurable_extN k

theorem measurable_gridInv (t : Fin n → unitInterval) : Measurable (gridInv t) :=
  (Measurable.of_eval fun _ => (measurable_gridSum _).sub
    (measurable_const.mul (measurable_gridSum _))).prodMk (measurable_gridSum _)

private theorem gridSum_of_le (g : Fin (n + 1) → ℝ) (f : ℕ → ℝ)
    (hg : ∀ k : Fin (n + 1), g k = f (k + 1) - f k) (m : ℕ) (hm : m ≤ n + 1) :
    gridSum g m = f m - f 0 := by
  rw [gridSum, ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
  simp only [extN, hk', ↓reduceDIte]
  exact hg ⟨k, hk'⟩

theorem gridInv_gridShear (t : Fin n → unitInterval) (z : (Fin n → ℝ) × ℝ) :
    gridInv t (gridShear t z) = z := by
  have hs (m : ℕ) (hm : m ≤ n + 1) : gridSum (gridShear t z) m =
      gridValue z.1 m + gridTime t m * z.2 := by
    rw [gridSum_of_le _ (fun k => gridValue z.1 k + gridTime t k * z.2)
      (fun k => by rw [gridShear_apply]; ring) m hm, gridValue_zero, gridTime_zero]
    ring
  obtain ⟨x, w⟩ := z
  simp only [gridInv]
  rw [hs (n + 1) le_rfl, gridValue_of_le x (n + 1) le_rfl, gridTime_of_le t (n + 1) le_rfl]
  refine Prod.ext (funext fun i => ?_) (by simp only; ring)
  simp only
  rw [hs (i + 1) (by omega), gridValue_succ x i i.isLt, gridTime_succ t i i.isLt]
  ring

/-- Grid times as Brownian times. -/
private noncomputable def gridNN (t : Fin n → unitInterval) (m : ℕ) : ℝ≥0 :=
  ⟨gridTime t m, gridTime_nonneg t m⟩

/-- The Gaussian increments of the constructed Brownian motion along the grid. Its body uses
private grid times and is not exposed; use `map_gridIncr` and `bridge_eval_eq`. -/
@[no_expose] noncomputable def gridIncr (t : Fin n → unitInterval) (ω : ℝ≥0 → ℝ) :
    Fin (n + 1) → ℝ :=
  fun k => brownian (gridNN t (k + 1)) ω - brownian (gridNN t k) ω

theorem measurable_gridIncr (t : Fin n → unitInterval) : Measurable (gridIncr t) :=
  Measurable.of_eval fun _ => (measurable_brownian _).sub (measurable_brownian _)

theorem gridVar_ne_zero (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) (k : Fin (n + 1)) :
    (gridTime t (k + 1) - gridTime t k).toNNReal ≠ 0 := by
  rw [Ne, Real.toNNReal_eq_zero, not_le]
  exact sub_pos.mpr (gridTime_lt t ht hint k k.isLt)

theorem map_gridIncr (t : Fin n → unitInterval) (ht : StrictMono t)
    (hint : ∀ i, 0 < t i ∧ t i < 1) :
    gaussianLimit.map (gridIncr t) = Measure.pi (fun k : Fin (n + 1) =>
      gaussianReal 0 (gridTime t (k + 1) - gridTime t k).toNNReal) := by
  have hmono : Monotone (fun k : Fin (n + 2) => gridNN t k) := fun a b hab =>
    show gridTime t a ≤ gridTime t b from gridTime_mono t ht hint (Fin.le_def.mp hab)
  have hind := hasIndepIncrements_brownian (n + 1) _ hmono
  have hmap := hind.map_fun_eq_pi_map fun k =>
    ((measurable_brownian _).sub (measurable_brownian _)).aemeasurable
  refine hmap.trans (congrArg Measure.pi (funext fun k => ?_))
  have hlaw := (hasLaw_brownian_sub (s := gridNN t (k + 1)) (t := gridNN t k)).map_eq
  refine (Eq.trans ?_ hlaw).trans (congrArg (gaussianReal 0) ?_)
  · rfl
  · apply NNReal.eq
    rw [coe_nndist, NNReal.dist_eq, Real.coe_toNNReal _
      (sub_pos.mpr (gridTime_lt t ht hint k k.isLt)).le]
    exact abs_of_pos (sub_pos.mpr (gridTime_lt t ht hint k k.isLt))

theorem bridge_eval_eq (t : Fin n → unitInterval) (ω : ℝ≥0 → ℝ) :
    (fun i => BrownianBridge.path ω (t i)) = (gridInv t (gridIncr t ω)).1 := by
  have hs (m : ℕ) (hm : m ≤ n + 1) : gridSum (gridIncr t ω) m =
      brownian (gridNN t m) ω - brownian (gridNN t 0) ω :=
    gridSum_of_le _ (fun k => brownian (gridNN t k) ω) (fun _ => rfl) m hm
  have h0 : gridNN t 0 = 0 := NNReal.eq (gridTime_zero t)
  have h1 : gridNN t (n + 1) = 1 := NNReal.eq (gridTime_of_le t (n + 1) le_rfl)
  funext i
  have hi : gridNN t (i + 1) = BrownianBridge.time (t i) :=
    NNReal.eq (gridTime_succ t i i.isLt)
  simp only [gridInv]
  rw [hs (i + 1) (by omega), hs (n + 1) le_rfl, h0, h1, hi, BrownianBridge.path_apply]

end BGW.ContinuumTrees.StandardBrownianExcursion.GridAux
