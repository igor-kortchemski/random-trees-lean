/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Truncation estimates for independent daughter processes

Nerman's condition (4.2) bounds the cumulative number of samples by a constant times
the size of the current row. Under this condition a single integrable envelope pays for
all truncated second moments, even when the row sizes are not monotone.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem clipped_sq_step {a n C y : ℝ} (ha : 0 ≤ a) (hn : 0 < n) (hy : 0 < y)
    (hC : 0 ≤ C) (h : a + n ≤ C * n) :
    min y n ^ 2 / n ≤
      ((C + 1) * y) ^ 2 * (1 / (a + y) - 1 / (a + n + y)) := by
  let m := min y n
  have hm : 0 ≤ m := le_min hy.le hn.le
  have hb : (a + n + y) * m ≤ ((C + 1) * y) * n := by
    calc
      _ = (a + n) * m + y * m := add_mul _ _ _
      _ ≤ (C * n) * y + y * n := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _
      _ = _ := by ring
  have hb' : (a + y) * m ≤ ((C + 1) * y) * n :=
    (mul_le_mul_of_nonneg_right (by linarith : a + y ≤ a + n + y) hm).trans hb
  have hh := mul_le_mul hb' hb (by positivity : 0 ≤ (a + n + y) * m)
    (by positivity : 0 ≤ ((C + 1) * y) * n)
  have ha' : 0 < a + y := by positivity
  have han : 0 < a + n + y := by positivity
  change m ^ 2 / n ≤ _
  field_simp
  nlinarith only [hh]

private theorem clipped_sq_sum_le (n : ℕ → ℝ) (hn : ∀ k, 0 < n k)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ∑ j ∈ range (k + 1), n j ≤ C * n k)
    {y : ℝ} (hy : 0 ≤ y) (K : ℕ) :
    ∑ k ∈ range K, min y (n k) ^ 2 / n k ≤ (C + 1) ^ 2 * y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [min_eq_left (hn _).le]
  let a (k : ℕ) := ∑ j ∈ range k, n j
  have ha (k) : 0 ≤ a k := sum_nonneg fun j _ => (hn j).le
  have hs (k) : a (k + 1) = a k + n k := sum_range_succ _ _
  have hbound (k) := clipped_sq_step (ha k) (hn k) hy hC (hs k ▸ hg k)
  calc
    _ ≤ ∑ k ∈ range K, ((C + 1) * y) ^ 2 *
          (1 / (a k + y) - 1 / (a (k + 1) + y)) :=
      sum_le_sum fun k _ => hs k ▸ hbound k
    _ = ((C + 1) * y) ^ 2 * (1 / y - 1 / (a K + y)) := by
      rw [← mul_sum, sum_range_sub' (fun k => 1 / (a k + y))]
      simp [a]
    _ ≤ ((C + 1) * y) ^ 2 * (1 / y) := by
      gcongr
      exact sub_le_self _ (div_nonneg zero_le_one (add_nonneg (ha K) hy.le))
    _ = _ := by field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem memLp_clip (Y : Ω → ℝ) (hm : AEStronglyMeasurable Y P)
    (hy : 0 ≤ᵐ[P] Y) {n : ℝ} (hn : 0 ≤ n) :
    MemLp (fun ω => min (Y ω) n) 2 P := by
  refine MemLp.of_bound (hm.inf aestronglyMeasurable_const) n ?_
  filter_upwards [hy] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω hn)]
  exact min_le_right _ _

/-- Under (4.2), the clipped second moments divided by row size have finite sum for
every nonnegative integrable envelope. -/
theorem tsum_clipped_moment_ne_top (Y : Ω → ℝ) (hi : Integrable Y P) (hy : 0 ≤ᵐ[P] Y)
    (n : ℕ → ℝ) (hn : ∀ k, 0 < n k)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ∑ j ∈ range (k + 1), n j ≤ C * n k) :
    (∑' k, ENNReal.ofReal ((∫ ω, min (Y ω) (n k) ^ 2 ∂P) / n k)) ≠ ⊤ := by
  apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  apply le_of_tendsto_of_tendsto' (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds
  intro K
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (hn k).le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ ω, ∑ k ∈ range K, min (Y ω) (n k) ^ 2 / n k ∂P := by
      rw [integral_finsetSum]
      · simp_rw [integral_div]
      · exact fun k _ => ((memLp_clip Y hi.1 hy (hn k).le).integrable_sq).div_const _
    _ ≤ ∫ ω, (C + 1) ^ 2 * Y ω ∂P := by
      apply integral_mono_ae
      · exact integrable_finsetSum _ fun k _ =>
          ((memLp_clip Y hi.1 hy (hn k).le).integrable_sq).div_const _
      · exact hi.const_mul _
      · exact hy.mono fun ω hω => clipped_sq_sum_le n hn hC hg hω K
    _ = _ := integral_const_mul _ _

/-- Chebyshev bound for a row of independent, possibly differently marked daughters whose
values are bounded by the same clipped envelope. The row lives on the product of fresh laws. -/
theorem clipped_daughter_row_deviation {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ)
    (hY : Integrable Y P) (hy : 0 ≤ᵐ[P] Y) (f : Fin n → Ω → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, |f i ω| ≤ min (Y ω) n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P)
      {x | ε * n ≤ |(∑ i, f i (x i)) - ∑ i, ∫ ω, f i ω ∂P|} ≤
      ENNReal.ofReal (1 / ε ^ 2 * ((∫ ω, min (Y ω) n ^ 2 ∂P) / n)) := by
  let Q := Measure.pi fun _ : Fin n => P
  let S : (Fin n → Ω) → ℝ := ∑ i, fun x => f i (x i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL (i) : MemLp (f i) 2 P :=
    MemLp.of_bound (hf i) n ((hb i).mono fun _ h => h.trans (min_le_right _ _))
  have hX (i) : MemLp (fun x : Fin n → Ω => f i (x i)) 2 Q :=
    (hL i).comp_measurePreserving (measurePreserving_eval _ i)
  have hS : MemLp S 2 Q := memLp_finsetSum' _ fun i _ => hX i
  have hE : ∫ x, S x ∂Q = ∑ i, ∫ ω, f i ω ∂P := by
    rw [show S = fun x => ∑ i, f i (x i) by funext x; simp [S], integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      have he := measurePreserving_eval (fun _ : Fin n => P) i
      calc
        _ = ∫ ω, f i ω ∂Q.map (Function.eval i) :=
          (integral_map he.measurable.aemeasurable (he.map_eq ▸ hf i)).symm
        _ = _ := by rw [he.map_eq]
    · exact fun i _ => (hX i).integrable (by norm_num)
  have hV : variance S Q ≤ n * ∫ ω, min (Y ω) n ^ 2 ∂P := by
    rw [show variance S Q = _ from variance_sum_pi hL]
    calc
      _ ≤ ∑ _ : Fin n, ∫ ω, min (Y ω) n ^ 2 ∂P := by
        apply sum_le_sum
        intro i _
        refine (variance_le_expectation_sq (hf i)).trans ?_
        apply integral_mono_ae (hL i).integrable_sq
          (memLp_clip Y hY.1 hy hn'.le).integrable_sq
        filter_upwards [hb i] with ω h
        exact (sq_abs (f i ω)) ▸ pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by simp
  have htail := meas_ge_le_variance_div_sq hS (mul_pos hε hn')
  rw [hE] at htail
  simp only [S, Finset.sum_apply] at htail
  refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (n * ∫ ω, min (Y ω) n ^ 2 ∂P) / (ε * n) ^ 2 := by gcongr
    _ = _ := by field_simp

private theorem row_envelope_exceedance {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ)
    (hY : Measurable Y) (hy : 0 ≤ᵐ[P] Y) :
    (Measure.pi fun _ : Fin n => P) {x | ∃ i, (n : ℝ) < Y (x i)} ≤
      ENNReal.ofReal ((∫ ω, min (Y ω) n ^ 2 ∂P) / n) := by
  let Q := Measure.pi fun _ : Fin n => P
  let A := {ω : Ω | (n : ℝ) < Y ω}
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmono : A ⊆ {ω : Ω | (n : ℝ) ^ 2 ≤ min (Y ω) n ^ 2} := by
    intro ω h
    change (n : ℝ) < Y ω at h
    change _ ≤ min (Y ω) n ^ 2
    rw [min_eq_right h.le]
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sq_nonneg (min (Y ω) n))
    (memLp_clip Y hY.aestronglyMeasurable hy hn'.le).integrable_sq ((n : ℝ) ^ 2)
  have hb : n * P.real A ≤ (∫ ω, min (Y ω) n ^ 2 ∂P) / n := by
    rw [le_div_iff₀ hn']
    calc
      _ = (n : ℝ) ^ 2 * P.real A := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (measureReal_mono hmono) (sq_nonneg _)).trans h
  have he (i : Fin n) : Q {x | n < Y (x i)} = P A := by
    change Q (Function.eval i ⁻¹' A) = P A
    exact (measurePreserving_eval (fun _ : Fin n => P) i).measure_preimage
      (measurableSet_lt measurable_const hY).nullMeasurableSet
  calc
    _ = Q (⋃ i : Fin n, {x | (n : ℝ) < Y (x i)}) := by congr 1; ext; simp
    _ ≤ ∑ i : Fin n, Q {x | (n : ℝ) < Y (x i)} := measure_iUnion_fintype_le _ _
    _ = ENNReal.ofReal (n * P.real A) := by
      simp [he, ENNReal.ofReal_mul (Nat.cast_nonneg n), ofReal_measureReal]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

omit [IsProbabilityMeasure P] in
private theorem tendsto_clipping_bias (Y : Ω → ℝ) (hi : Integrable Y P) (hy : 0 ≤ᵐ[P] Y) :
    Tendsto (fun r : ℝ => ∫ ω, Y ω - min (Y ω) r ∂P) atTop (𝓝 0) := by
  convert_to Tendsto _ atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P))
  · rw [integral_zero]
  apply tendsto_integral_filter_of_dominated_convergence Y
  · exact .of_forall fun r => hi.1.sub (hi.1.inf aestronglyMeasurable_const)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [hy] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    exact sub_le_self _ (le_min hω hr)
  · exact hi
  · exact .of_forall fun ω => tendsto_const_nhds.congr'
      ((eventually_ge_atTop (Y ω)).mono fun r hr => by simp [min_eq_left hr])

private theorem daughter_row_deviation {n : ℕ} (hn : 0 < n) (Y : Ω → ℝ) (hY : Measurable Y)
    (hi : Integrable Y P) (hy : ∀ ω, 0 ≤ Y ω) (f : Fin n → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i ω, 0 ≤ f i ω ∧ f i ω ≤ Y ω)
    {ε : ℝ} (hε : 0 < ε) (hbias : (∫ ω, Y ω - min (Y ω) n ∂P) < ε / 2) :
    (Measure.pi fun _ : Fin n => P)
      {x | ε * n ≤ |(∑ i, f i (x i)) - ∑ i, ∫ ω, f i ω ∂P|} ≤
        ENNReal.ofReal (1 / (ε / 2) ^ 2 + 1) *
          ENNReal.ofReal ((∫ ω, min (Y ω) n ^ 2 ∂P) / n) := by
  let A := {x : Fin n → Ω | ε * n ≤ |(∑ i, f i (x i)) - ∑ i, ∫ ω, f i ω ∂P|}
  let B := 1 / (ε / 2) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hY' : 0 ≤ᵐ[P] Y := .of_forall hy
  let N := (n : ℝ)
  let g (i : Fin n) (ω : Ω) := min (f i ω) N
  have hm (i) : Measurable (g i) := (hf i).min measurable_const
  have hgb (i) : ∀ ω, |g i ω| ≤ min (Y ω) N := fun ω => by
    rw [abs_of_nonneg (le_min (hb i ω).1 hn'.le)]
    exact min_le_min_right _ (hb i ω).2
  have hclip := clipped_daughter_row_deviation hn Y hi hY' g
    (fun i => (hm i).aestronglyMeasurable) (fun i => .of_forall (hgb i)) (half_pos hε)
  have hdiff (i : Fin n) :
      |(∫ ω, g i ω ∂P) - ∫ ω, f i ω ∂P| ≤ ε / 2 := by
    have hfi : Integrable (f i) P := hi.mono' (hf i).aestronglyMeasurable
      (.of_forall fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hb i ω).1]
        using (hb i ω).2)
    have hgi : Integrable (g i) P := hi.mono' (hm i).aestronglyMeasurable
      (.of_forall fun ω => (hgb i ω).trans (min_le_left _ _))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (integral_mono hgi hfi fun ω => min_le_left _ _)), ← integral_sub hfi hgi]
    refine (integral_mono_ae (hfi.sub hgi)
      (hi.sub ((memLp_clip Y hi.1 hY' hn'.le).integrable (by norm_num))) ?_).trans
        hbias.le
    exact .of_forall fun ω => by dsimp [g]; grind [hb i ω]
  have hs : A ⊆ {x | ε / 2 * N ≤
        |(∑ i, g i (x i)) - ∑ i, ∫ ω, g i ω ∂P|} ∪
      {x | ∃ i, N < Y (x i)} := by
    intro x hx
    by_cases h : ∃ i, N < Y (x i)
    · exact Or.inr h
    left
    have heq (i) : g i (x i) = f i (x i) :=
      min_eq_left ((hb i _).2.trans (le_of_not_gt (fun hg => h ⟨i, hg⟩)))
    have hd : |(∑ i, ∫ ω, g i ω ∂P) - ∑ i, ∫ ω, f i ω ∂P| ≤ N * (ε / 2) := by
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun i _ => hdiff i).trans_eq (by simp [N]))
    change ε * N ≤ _ at hx
    change ε / 2 * N ≤ _
    simp_rw [heq]
    linarith [abs_sub_le (∑ i, f i (x i)) (∑ i, ∫ ω, g i ω ∂P)
      (∑ i, ∫ ω, f i ω ∂P)]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  have htail := row_envelope_exceedance hn Y hY hY'
  refine (add_le_add hclip htail).trans_eq ?_
  change ENNReal.ofReal (B * _) + _ = _
  rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_add hB zero_le_one, ENNReal.ofReal_one,
    add_mul, one_mul]

private theorem row_size_tendsto (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ∑ j ∈ range (k + 1), (n j : ℝ) ≤ C * n k) :
    Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) / (C + 1)) ?_
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity))
  intro k
  rw [div_le_iff₀ (by positivity)]
  have hk : (k : ℝ) ≤ ∑ j ∈ range (k + 1), (n j : ℝ) := by
    have hi' := sum_le_sum (s := range (k + 1)) (f := fun _ => (1 : ℝ))
      (g := fun j => (n j : ℝ)) (fun j _ => by exact_mod_cast hn j)
    simpa using (show (k : ℝ) ≤ k + 1 by linarith).trans (by simpa using hi')
  nlinarith [hg k, hn k]

private theorem tsum_ne_top_of_eventually_le_mul {a b : ℕ → ℝ≥0∞}
    (ha : ∀ k, a k ≠ ⊤) (hb : (∑' k, b k) ≠ ⊤) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    {K : ℕ} (h : ∀ k ≥ K, a k ≤ D * b k) : (∑' k, a k) ≠ ⊤ := by
  have he : (∑ k ∈ range K, a k) + (∑' j, a (j + K)) = ∑' k, a k :=
    ENNReal.summable.sum_add_tsum_nat_add' (f := a) (k := K)
  apply he ▸ ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.sum_ne_top.mpr (fun k _ => ha k), ?_⟩
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => h (k + K) (by omega))
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top hD (ne_top_of_le_ne_top hb
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective K) b))

/-- Nerman's row law (Proposition 4.1) for nonnegative, differently marked copies from
one daughter law. Only independence within a row is used. The probability bound is summable,
so it can be applied after conditioning on the past, with the row sizes and marks frozen. -/
theorem daughter_rows_complete_convergence (Y : Ω → ℝ) (hY : Measurable Y)
    (hi : Integrable Y P) (hy : ∀ ω, 0 ≤ Y ω) (n : ℕ → ℕ) (hn : ∀ k, 0 < n k)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ∑ j ∈ range (k + 1), (n j : ℝ) ≤ C * n k)
    (f : (k : ℕ) → Fin (n k) → Ω → ℝ) (hf : ∀ k i, Measurable (f k i))
    (hb : ∀ k i ω, 0 ≤ f k i ω ∧ f k i ω ≤ Y ω) {ε : ℝ} (hε : 0 < ε) :
    (∑' k, (Measure.pi fun _ : Fin (n k) => P)
      {x | ε * n k ≤ |(∑ i, f k i (x i)) - ∑ i, ∫ ω, f k i ω ∂P|}) ≠ ⊤ := by
  let b (k : ℕ) := (∫ ω, min (Y ω) (n k) ^ 2 ∂P) / n k
  let Q (k : ℕ) := Measure.pi fun _ : Fin (n k) => P
  let A (k : ℕ) := {x : Fin (n k) → Ω |
    ε * n k ≤ |(∑ i, f k i (x i)) - ∑ i, ∫ ω, f k i ω ∂P|}
  have hn' (k) : 0 < (n k : ℝ) := by exact_mod_cast hn k
  have hY' : 0 ≤ᵐ[P] Y := .of_forall hy
  have he := tsum_clipped_moment_ne_top Y hi hY' (fun k => (n k : ℝ)) hn' hC hg
  have hsize := row_size_tendsto n hn hC hg
  obtain ⟨K, hK⟩ := eventually_atTop.mp (((tendsto_clipping_bias Y hi hY').comp hsize).eventually
    (Iio_mem_nhds (half_pos hε)))
  let B := 1 / (ε / 2) ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound (k : ℕ) (hk : K ≤ k) :
      Q k (A k) ≤ ENNReal.ofReal (B + 1) * ENNReal.ofReal (b k) := by
    exact daughter_row_deviation (hn k) Y hY hi hy (f k) (hf k) (hb k) hε (hK k hk)
  exact tsum_ne_top_of_eventually_le_mul (a := fun k => Q k (A k))
    (b := fun k => ENNReal.ofReal (b k)) (fun _ => measure_ne_top _ _) he
    ENNReal.ofReal_ne_top hbound

/-- Eventual growth is enough. In particular the first rows may be empty before the
growth estimate on survival takes effect. -/
theorem daughter_rows_complete_convergence_eventually (Y : Ω → ℝ) (hY : Measurable Y)
    (hi : Integrable Y P) (hy : ∀ ω, 0 ≤ Y ω) (n : ℕ → ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᶠ k : ℕ in atTop, 0 < n k ∧ ∑ j ∈ range (k + 1), (n j : ℝ) ≤ C * n k)
    (f : (k : ℕ) → Fin (n k) → Ω → ℝ) (hf : ∀ k i, Measurable (f k i))
    (hb : ∀ k i ω, 0 ≤ f k i ω ∧ f k i ω ≤ Y ω) {ε : ℝ} (hε : 0 < ε) :
    (∑' k, (Measure.pi fun _ : Fin (n k) => P)
      {x | ε * n k ≤ |(∑ i, f k i (x i)) - ∑ i, ∫ ω, f k i ω ∂P|}) ≠ ⊤ := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hg
  let a (k : ℕ) := (Measure.pi fun _ : Fin (n k) => P)
    {x | ε * n k ≤ |(∑ i, f k i (x i)) - ∑ i, ∫ ω, f k i ω ∂P|}
  have htail : (∑' k, a (k + K)) ≠ ⊤ := by
    apply daughter_rows_complete_convergence Y hY hi hy (fun k => n (k + K))
      (fun k => (hK _ (by omega)).1) hC _ (fun k => f (k + K))
      (fun k => hf (k + K)) (fun k => hb (k + K)) hε
    intro k
    refine le_trans ?_ (hK (k + K) (by omega)).2
    rw [show k + K + 1 = K + (k + 1) by omega, sum_range_add (fun j => (n j : ℝ)) K (k + 1)]
    simp_rw [Nat.add_comm K]
    have hp : 0 ≤ ∑ j ∈ range K, (n j : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_add_of_nonneg_left hp
  have he : (∑ k ∈ range K, a k) + (∑' k, a (k + K)) = ∑' k, a k :=
    ENNReal.summable.sum_add_tsum_nat_add' (f := a) (k := K)
  exact he ▸ ENNReal.add_ne_top.mpr
    ⟨ENNReal.sum_ne_top.mpr (fun k _ => measure_ne_top _ _), htail⟩

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
