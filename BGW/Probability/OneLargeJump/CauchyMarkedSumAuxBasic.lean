/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Marked sums with fixed weights: finite reduction and product events

Implementation helpers for `BGW.Probability.OneLargeJump.CauchyMarkedSum`. A finitely
supported nonnegative weight configuration turns the marked sum into a finite sum of
`y i * max (g i) 0`; coordinate events of the infinite product of a probability law on `ℝ`
have their single, pair and box probabilities; a Cauchy-type tail gives a uniform bound
`γ (u, ∞) ≤ C / u`; and an elementary inclusion-exclusion inequality for products.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.CauchyMarkedSumAux

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*}

/-- The marked-sum tail with its body written out and no instance argument; it is
definitionally the public `weightedMarkTail`. -/
def markTail (γ : Measure ℝ) (y : ι → ℝ) (s : ℝ) : ℝ :=
  (Measure.infinitePi fun _ : ι => γ).real
    {g | ENNReal.ofReal s < ∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i)}

/-- The marked sum of a finitely supported nonnegative configuration is a finite real sum of
weights times positive parts of the marks. -/
theorem tsum_ofReal_mul_eq (y g : ι → ℝ) (F : Finset ι) (hF : ∀ i ∉ F, y i = 0)
    (hy : ∀ i ∈ F, 0 ≤ y i) :
    ∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i) =
      ENNReal.ofReal (∑ i ∈ F, y i * max (g i) 0) := by
  rw [tsum_eq_sum (s := F) (fun i hi => by simp [hF i hi]),
    ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hy i hi) (le_max_right _ _))]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ENNReal.ofReal_mul (hy i hi)]
  congr 1
  rcases le_total (g i) 0 with h | h
  · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
  · simp [max_eq_left h]

/-- At a nonnegative threshold, the marked tail of a finitely supported nonnegative
configuration is the tail of a finite real sum. -/
theorem markTail_eq (γ : Measure ℝ) (y : ι → ℝ) (F : Finset ι) (hF : ∀ i ∉ F, y i = 0)
    (hy : ∀ i ∈ F, 0 ≤ y i) {t : ℝ} (ht : 0 ≤ t) :
    markTail γ y t = (Measure.infinitePi fun _ : ι => γ).real
      {g | t < ∑ i ∈ F, y i * max (g i) 0} := by
  unfold markTail
  congr 1
  ext g
  simp only [mem_ofPred_eq, tsum_ofReal_mul_eq y g F hF hy, ENNReal.ofReal_lt_ofReal_iff']
  exact ⟨fun h => h.1, fun h => ⟨h, ht.trans_lt h⟩⟩

/-- The marked tail is a probability. -/
theorem markTail_nonneg (γ : Measure ℝ) (y : ι → ℝ) (s : ℝ) : 0 ≤ markTail γ y s :=
  measureReal_nonneg

/-- The marked tail is at most one. -/
theorem markTail_le_one (γ : Measure ℝ) [IsProbabilityMeasure γ] (y : ι → ℝ) (s : ℝ) :
    markTail γ y s ≤ 1 :=
  measureReal_le_one

/-- Measurability of the finite weighted sum of positive parts. -/
theorem measurable_sum_mul_max (F : Finset ι) (y : ι → ℝ) :
    Measurable (fun g : ι → ℝ => ∑ i ∈ F, y i * max (g i) 0) := by
  fun_prop

section Product

variable (γ : Measure ℝ) [IsProbabilityMeasure γ]

/-- A coordinate event of the infinite product has the probability of its one-dimensional
event. -/
theorem measureReal_coord (i : ι) {A : Set ℝ} (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ι => γ).real {g | g i ∈ A} = γ.real A :=
  (measurePreserving_eval_infinitePi (fun _ : ι => γ) i).measureReal_preimage
    hA.nullMeasurableSet

/-- A finite box of coordinate events has the product of the one-dimensional probabilities. -/
theorem measureReal_box (F : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    (Measure.infinitePi fun _ : ι => γ).real {g | ∀ i ∈ F, g i ∈ A i} =
      ∏ i ∈ F, γ.real (A i) := by
  have hset : {g : ι → ℝ | ∀ i ∈ F, g i ∈ A i} = Set.pi (F : Set ι) A := by
    ext g
    simp [Set.mem_pi]
  rw [hset, measureReal_def, Measure.infinitePi_pi _ (fun i _ => hA i), ENNReal.toReal_prod]
  rfl

/-- Two coordinate events with distinct indices are independent. -/
theorem measureReal_coord_pair {i j : ι} (hij : i ≠ j) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ι => γ).real ({g | g i ∈ A} ∩ {g | g j ∈ B}) =
      γ.real A * γ.real B := by
  classical
  let C : ι → Set ℝ := fun k => if k = i then A else B
  have hC : ∀ k, MeasurableSet (C k) := fun k => by
    by_cases hk : k = i
    · simp [C, hk, hA]
    · simp [C, hk, hB]
  have hji : j ≠ i := fun h => hij h.symm
  have hset : {g : ι → ℝ | g i ∈ A} ∩ {g | g j ∈ B} =
      {g | ∀ k ∈ ({i, j} : Finset ι), g k ∈ C k} := by
    ext g
    simp [C, hji]
  rw [hset, measureReal_box γ _ C hC, Finset.prod_pair hij]
  simp [C, hji]

/-- For a nonnegative level and a positive weight, a weighted positive-part exceedance is a
coordinate tail event. -/
theorem setOf_lt_mul_max_eq {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (i : ι) :
    {g : ι → ℝ | c < w * max (g i) 0} = {g | g i ∈ Ioi (c / w)} := by
  ext g
  simp only [mem_ofPred_eq, mem_Ioi]
  rw [← div_lt_iff₀' hw, lt_max_iff]
  have : ¬ c / w < 0 := not_lt.2 (div_nonneg hc hw.le)
  tauto

/-- The probability of a weighted positive-part exceedance is a tail of `γ`. -/
theorem measureReal_lt_mul_max {c w : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (i : ι) :
    (Measure.infinitePi fun _ : ι => γ).real {g | c < w * max (g i) 0} =
      γ.real (Ioi (c / w)) := by
  rw [setOf_lt_mul_max_eq hc hw i, measureReal_coord γ i measurableSet_Ioi]

end Product

/-- A limit of `t * γ (t, ∞)` is nonnegative. -/
theorem nonneg_of_tendsto_tail (γ : Measure ℝ) {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) : 0 ≤ a := by
  refine ge_of_tendsto htail ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact mul_nonneg ht measureReal_nonneg

/-- A Cauchy-type tail is uniformly bounded by `C / u` on `(0, ∞)`, with `C ≥ 1`. -/
theorem exists_tail_le (γ : Measure ℝ) [IsProbabilityMeasure γ] {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ C / u := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds (lt_add_one a)))
  refine ⟨max (max (a + 1) t₁) 1, le_max_right _ _, fun u hu => ?_⟩
  rcases le_or_gt t₁ u with h | h
  · have h1 : γ.real (Ioi u) < (a + 1) / u := by
      rw [lt_div_iff₀ hu, mul_comm]
      exact ht₁ u h
    refine h1.le.trans (div_le_div_of_nonneg_right ?_ hu.le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h1 : γ.real (Ioi u) ≤ 1 := measureReal_le_one
    have h2 : (1 : ℝ) ≤ max (max (a + 1) t₁) 1 / u := by
      rw [le_div_iff₀ hu, one_mul]
      exact h.le.trans ((le_max_right _ _).trans (le_max_left _ _))
    exact h1.trans h2

/-- The tail bound `min 1 (C / u) ≤ 2 C / (1 + u)`. -/
theorem tail_le_two_mul_div {γ : Measure ℝ} [IsProbabilityMeasure γ] {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ C / u) {u : ℝ} (hu : 0 < u) :
    γ.real (Ioi u) ≤ 2 * C / (1 + u) := by
  rcases le_total u 1 with h | h
  · have h1 : γ.real (Ioi u) ≤ 1 := measureReal_le_one
    refine h1.trans ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · refine (hC u hu).trans ?_
    rw [div_le_div_iff₀ hu (by linarith)]
    nlinarith

/-- The Weierstrass product inequality `1 - ∑ p ≤ ∏ (1 - p)` for probabilities. -/
theorem one_sub_sum_le_prod (F : Finset ι) (p : ι → ℝ) (h0 : ∀ i ∈ F, 0 ≤ p i)
    (h1 : ∀ i ∈ F, p i ≤ 1) : 1 - ∑ i ∈ F, p i ≤ ∏ i ∈ F, (1 - p i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have hs0 : 0 ≤ ∑ i ∈ s, p i :=
      Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 hj1), mul_nonneg hj0 hs0]

/-- The second-order inclusion-exclusion lower bound
`∑ p - (∑ p) ^ 2 / 2 ≤ 1 - ∏ (1 - p)` for probabilities. -/
theorem sum_sub_sq_div_two_le (F : Finset ι) (p : ι → ℝ) (h0 : ∀ i ∈ F, 0 ≤ p i)
    (h1 : ∀ i ∈ F, p i ≤ 1) :
    ∑ i ∈ F, p i - (∑ i ∈ F, p i) ^ 2 / 2 ≤ 1 - ∏ i ∈ F, (1 - p i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0' : ∀ i ∈ s, 0 ≤ p i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, p i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih h0' h1'
    have hQ := one_sub_sum_le_prod s p h0' h1'
    have hj0 := h0 j (Finset.mem_insert_self j s)
    nlinarith [mul_le_mul_of_nonneg_left hQ hj0, sq_nonneg (p j)]

end

end BGW.Probability.OneLargeJump.CauchyMarkedSumAux
