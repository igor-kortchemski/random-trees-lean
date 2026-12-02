/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSumAuxBasic

/-!
# Marked sums with fixed weights: one big jump, uniformly on bounded total weight

Implementation helpers for `BGW.Probability.OneLargeJump.CauchyMarkedSum`. For independent
marks with a Cauchy-type tail `t * γ (t, ∞) → a` and finitely many weights at least one, the
tail of the weighted sum is bounded below by the union of the single exceedances and above by
one large exceedance or two moderate ones. Both bounds are uniform when the total weight is
bounded, which gives the fixed-configuration limit `t * P (S > t) → a * W`.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.CauchyMarkedSumAux

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

noncomputable section

variable {ι : Type*} (γ : Measure ℝ) [IsProbabilityMeasure γ]

/-- One-big-jump lower bound: the marked-sum tail dominates the second-order
inclusion-exclusion bound of the single exceedances. -/
theorem sum_tail_sub_le_measureReal (F : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ F, 0 < y i)
    (t : ℝ) :
    ∑ i ∈ F, γ.real (Ioi (t / y i)) - (∑ i ∈ F, γ.real (Ioi (t / y i))) ^ 2 / 2 ≤
      (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} := by
  have hE : MeasurableSet {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} :=
    measurableSet_lt measurable_const (measurable_sum_mul_max F y)
  have hbox : (Measure.infinitePi fun _ : ι => γ).real {g | ∀ i ∈ F, g i ∈ Iic (t / y i)} =
      ∏ i ∈ F, (1 - γ.real (Ioi (t / y i))) := by
    rw [measureReal_box γ F (fun i => Iic (t / y i)) (fun i => measurableSet_Iic)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ]
  have hsub : {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0}ᶜ ⊆
      {g | ∀ i ∈ F, g i ∈ Iic (t / y i)} := by
    intro g hg i hi
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hg
    have hterm : y i * max (g i) 0 ≤ t :=
      (Finset.single_le_sum (f := fun i => y i * max (g i) 0)
        (fun j hj => mul_nonneg (hy j hj).le (le_max_right _ _)) hi).trans hg
    have hmax : max (g i) 0 ≤ t / y i := by
      rw [le_div_iff₀ (hy i hi)]
      linarith [mul_comm (y i) (max (g i) 0)]
    exact (le_max_left _ _).trans hmax
  have hcompl := measureReal_compl (μ := Measure.infinitePi fun _ : ι => γ) hE
  rw [probReal_univ] at hcompl
  calc _ ≤ 1 - ∏ i ∈ F, (1 - γ.real (Ioi (t / y i))) :=
        sum_sub_sq_div_two_le F _ (fun i _ => measureReal_nonneg)
          (fun i _ => measureReal_le_one)
    _ ≤ 1 - (Measure.infinitePi fun _ : ι => γ).real
          {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0}ᶜ := by
        rw [← hbox]
        exact sub_le_sub_left (measureReal_mono hsub) 1
    _ = _ := by rw [hcompl]; ring

/-- Two-big-jump upper bound: if the weighted sum exceeds `t`, then one term exceeds
`(1 - ε) t` or two distinct terms exceed `ε t / K`, where `K` bounds the number of terms. -/
theorem measureReal_le_sum_tail_add_sq (F : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ F, 0 < y i)
    {t ε K : ℝ} (ht : 0 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 0 < K)
    (hcard : (F.card : ℝ) ≤ K) :
    (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} ≤
      ∑ i ∈ F, γ.real (Ioi ((1 - ε) * t / y i)) +
        (∑ i ∈ F, γ.real (Ioi (ε * t / K / y i))) ^ 2 := by
  classical
  have hd0 : 0 ≤ ε * t / K := by positivity
  have hct : 0 ≤ (1 - ε) * t := mul_nonneg (by linarith) ht
  let A : ι → Set (ι → ℝ) := fun i => {g | (1 - ε) * t < y i * max (g i) 0}
  let B : ι → Set (ι → ℝ) := fun i => {g | ε * t / K < y i * max (g i) 0}
  have hsub : {g : ι → ℝ | t < ∑ i ∈ F, y i * max (g i) 0} ⊆
      (⋃ i ∈ F, A i) ∪ ⋃ p ∈ F.offDiag, (B p.1 ∩ B p.2) := by
    intro g hg
    simp only [mem_ofPred_eq] at hg
    by_cases hA : ∃ i ∈ F, (1 - ε) * t < y i * max (g i) 0
    · obtain ⟨i, hi, h⟩ := hA
      exact Or.inl (mem_iUnion₂.2 ⟨i, hi, h⟩)
    by_cases hB : ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ ε * t / K < y i * max (g i) 0 ∧
        ε * t / K < y j * max (g j) 0
    · obtain ⟨i, hi, j, hj, hij, h1, h2⟩ := hB
      exact Or.inr (mem_iUnion₂.2 ⟨(i, j), Finset.mem_offDiag.2 ⟨hi, hj, hij⟩, h1, h2⟩)
    exfalso
    push Not at hA hB
    set G := F.filter (fun i => ε * t / K < y i * max (g i) 0) with hGdef
    have hG : G.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      by_contra hij
      rw [Finset.mem_filter] at hi hj
      exact absurd hj.2 (not_lt.2 (hB i hi.1 j hj.1 hij hi.2))
    have h1 : ∑ i ∈ G, y i * max (g i) 0 ≤ (1 - ε) * t := by
      calc _ ≤ G.card • ((1 - ε) * t) :=
            Finset.sum_le_card_nsmul _ _ _ fun i hi => hA i (Finset.mem_filter.1 hi).1
        _ ≤ (1 - ε) * t := by
          rw [nsmul_eq_mul]
          have : (G.card : ℝ) ≤ 1 := by exact_mod_cast hG
          nlinarith
    have h2 : ∑ i ∈ F.filter (fun i => ¬ ε * t / K < y i * max (g i) 0),
        y i * max (g i) 0 ≤ ε * t := by
      calc _ ≤ (F.filter (fun i => ¬ ε * t / K < y i * max (g i) 0)).card • (ε * t / K) :=
            Finset.sum_le_card_nsmul _ _ _ fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
        _ ≤ ε * t := by
          rw [nsmul_eq_mul]
          have hc : ((F.filter (fun i => ¬ ε * t / K < y i * max (g i) 0)).card : ℝ) ≤ K :=
            le_trans (by exact_mod_cast Finset.card_filter_le _ _) hcard
          calc _ ≤ K * (ε * t / K) := mul_le_mul_of_nonneg_right hc hd0
            _ = ε * t := by field_simp
    have hsplit := Finset.sum_filter_add_sum_filter_not F
      (fun i => ε * t / K < y i * max (g i) 0) (fun i => y i * max (g i) 0)
    rw [← hGdef] at hsplit
    linarith
  have hAi : ∀ i ∈ F, (Measure.infinitePi fun _ : ι => γ).real (A i) =
      γ.real (Ioi ((1 - ε) * t / y i)) := fun i hi =>
    measureReal_lt_mul_max γ hct (hy i hi) i
  have hBij : ∀ p ∈ F.offDiag, (Measure.infinitePi fun _ : ι => γ).real (B p.1 ∩ B p.2) =
      γ.real (Ioi (ε * t / K / y p.1)) * γ.real (Ioi (ε * t / K / y p.2)) := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.1 hp
    simp only [B]
    rw [setOf_lt_mul_max_eq hd0 (hy _ h1), setOf_lt_mul_max_eq hd0 (hy _ h2),
      measureReal_coord_pair γ h12 measurableSet_Ioi measurableSet_Ioi]
  have hprod : ∑ p ∈ F.offDiag, γ.real (Ioi (ε * t / K / y p.1)) *
      γ.real (Ioi (ε * t / K / y p.2)) ≤ (∑ i ∈ F, γ.real (Ioi (ε * t / K / y i))) ^ 2 := by
    calc _ ≤ ∑ p ∈ F ×ˢ F, γ.real (Ioi (ε * t / K / y p.1)) *
          γ.real (Ioi (ε * t / K / y p.2)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg measureReal_nonneg measureReal_nonneg
          intro p hp
          obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.1 hp
          exact Finset.mem_product.2 ⟨h1, h2⟩
      _ = _ := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  calc _ ≤ (Measure.infinitePi fun _ : ι => γ).real
        ((⋃ i ∈ F, A i) ∪ ⋃ p ∈ F.offDiag, (B p.1 ∩ B p.2)) := measureReal_mono hsub
    _ ≤ (Measure.infinitePi fun _ : ι => γ).real (⋃ i ∈ F, A i) +
        (Measure.infinitePi fun _ : ι => γ).real (⋃ p ∈ F.offDiag, (B p.1 ∩ B p.2)) :=
        measureReal_union_le _ _
    _ ≤ ∑ i ∈ F, (Measure.infinitePi fun _ : ι => γ).real (A i) +
        ∑ p ∈ F.offDiag, (Measure.infinitePi fun _ : ι => γ).real (B p.1 ∩ B p.2) :=
        add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
    _ = ∑ i ∈ F, γ.real (Ioi ((1 - ε) * t / y i)) +
        ∑ p ∈ F.offDiag, γ.real (Ioi (ε * t / K / y p.1)) *
          γ.real (Ioi (ε * t / K / y p.2)) := by
        rw [Finset.sum_congr rfl hAi, Finset.sum_congr rfl hBij]
    _ ≤ _ := add_le_add le_rfl hprod

/-- If `0 ≤ s`, `t * s ≤ M` and `M ^ 2 / η ≤ t`, then `t * s ^ 2 ≤ η`. -/
theorem mul_sq_le_of_mul_le {t s M η : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hM : t * s ≤ M)
    (hη : 0 < η) (htM : M ^ 2 / η ≤ t) : t * s ^ 2 ≤ η := by
  rw [div_le_iff₀ hη] at htM
  have h0 : 0 ≤ t * s := mul_nonneg ht.le hs
  have h1 : (t * s) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hM 2
  have h2 : t * (t * s ^ 2) ≤ t * η := by nlinarith
  exact le_of_mul_le_mul_left h2 ht

/-- A configuration with weights at least one has at most its total weight many terms, and
each weight is at most the total weight. -/
theorem card_le_sum_and_le_sum (F : Finset ι) (y : ι → ℝ) (hy : ∀ i ∈ F, 1 ≤ y i) :
    (F.card : ℝ) ≤ ∑ i ∈ F, y i ∧ ∀ i ∈ F, y i ≤ ∑ j ∈ F, y j := by
  refine ⟨?_, fun i hi => Finset.single_le_sum (fun j hj => by linarith [hy j hj]) hi⟩
  have := Finset.card_nsmul_le_sum F y 1 hy
  simpa using this

/-- The lower one-big-jump estimate, uniform over configurations of bounded total weight. -/
theorem exists_lower_uniform {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∀ (F : Finset ι) (y : ι → ℝ), (∀ i ∈ F, 1 ≤ y i) →
      ∑ i ∈ F, y i ≤ K →
      a * ∑ i ∈ F, y i - δ ≤
        t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} := by
  obtain ⟨C, hC1, hC⟩ := exists_tail_le γ htail
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  set δ₁ := δ / (2 * K') with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  obtain ⟨u₀, hu₀⟩ := Metric.tendsto_atTop.1 htail δ₁ hδ₁0
  set u₁ := max u₀ 0 with hu₁
  have hu₁0 : 0 ≤ u₁ := le_max_right _ _
  refine ⟨max (max (K' * u₁) ((C * K') ^ 2 / δ)) 1, by positivity, ?_⟩
  intro t ht F y hy hW
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htu : K' * u₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htM : (C * K') ^ 2 / δ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  obtain ⟨_, hyW⟩ := card_le_sum_and_le_sum F y hy
  set W := ∑ i ∈ F, y i with hWdef
  have hWK : W ≤ K' := hW.trans (le_max_left _ _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => by linarith [hy i hi]
  have hy0 : ∀ i ∈ F, 0 < y i := fun i hi => by linarith [hy i hi]
  set s := ∑ i ∈ F, γ.real (Ioi (t / y i)) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  -- each scaled tail is close to `a`
  have hterm : ∀ i ∈ F, y i * (a - δ₁) ≤ t * γ.real (Ioi (t / y i)) := by
    intro i hi
    have hu : u₁ ≤ t / y i := by
      rw [le_div_iff₀ (hy0 i hi)]
      nlinarith [mul_le_mul_of_nonneg_left ((hyW i hi).trans hWK) hu₁0]
    have hclose := hu₀ (t / y i) ((le_max_left _ _).trans hu)
    rw [Real.dist_eq, abs_lt] at hclose
    have heq : t * γ.real (Ioi (t / y i)) = y i * (t / y i * γ.real (Ioi (t / y i))) := by
      field_simp [(hy0 i hi).ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (hy0 i hi).le
  have hts : W * (a - δ₁) ≤ t * s := by
    rw [hs, Finset.mul_sum, hWdef, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have htsC : t * s ≤ C * K' := by
    have : ∀ i ∈ F, t * γ.real (Ioi (t / y i)) ≤ C * y i := by
      intro i hi
      have h := hC (t / y i) (div_pos ht0 (hy0 i hi))
      calc t * γ.real (Ioi (t / y i)) ≤ t * (C / (t / y i)) :=
            mul_le_mul_of_nonneg_left h ht0.le
        _ = C * y i := by field_simp [(hy0 i hi).ne', ht0.ne']
    calc t * s = ∑ i ∈ F, t * γ.real (Ioi (t / y i)) := by rw [hs, Finset.mul_sum]
      _ ≤ ∑ i ∈ F, C * y i := Finset.sum_le_sum this
      _ = C * W := by rw [hWdef, Finset.mul_sum]
      _ ≤ C * K' := mul_le_mul_of_nonneg_left hWK (by linarith)
  have hsq : t * s ^ 2 ≤ δ := mul_sq_le_of_mul_le ht0 hs0 htsC hδ htM
  have hlow := sum_tail_sub_le_measureReal γ F y hy0 t
  rw [← hs] at hlow
  have hδW : δ₁ * W ≤ δ / 2 := by
    calc δ₁ * W ≤ δ₁ * K' := mul_le_mul_of_nonneg_left hWK hδ₁0.le
      _ = δ / 2 := by rw [hδ₁]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hlow ht0.le]

/-- The upper two-big-jump estimate, uniform over configurations of bounded total weight. -/
theorem exists_upper_uniform {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∀ (F : Finset ι) (y : ι → ℝ), (∀ i ∈ F, 1 ≤ y i) →
      ∑ i ∈ F, y i ≤ K →
      t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} ≤
        a * ∑ i ∈ F, y i + δ := by
  obtain ⟨C, hC1, hC⟩ := exists_tail_le γ htail
  have ha := nonneg_of_tendsto_tail γ htail
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := by linarith
  set ε := min (1 / 2) (δ / (8 * (a + 1) * K')) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hεa : ε * (8 * (a + 1) * K') ≤ δ := by
    have : ε ≤ δ / (8 * (a + 1) * K') := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set δ₁ := δ / (8 * K') with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  obtain ⟨u₀, hu₀⟩ := Metric.tendsto_atTop.1 htail δ₁ hδ₁0
  set u₁ := max u₀ 0 with hu₁
  have hu₁0 : 0 ≤ u₁ := le_max_right _ _
  set M := C * K' ^ 2 / ε with hM
  refine ⟨max (max (2 * K' * u₁) (M ^ 2 / (δ / 2))) 1, by positivity, ?_⟩
  intro t ht F y hy hW
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have htu : 2 * K' * u₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have htM : M ^ 2 / (δ / 2) ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  obtain ⟨hcardW, hyW⟩ := card_le_sum_and_le_sum F y hy
  set W := ∑ i ∈ F, y i with hWdef
  have hWK : W ≤ K' := hW.trans (le_max_left _ _)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => by linarith [hy i hi]
  have hy0 : ∀ i ∈ F, 0 < y i := fun i hi => by linarith [hy i hi]
  have hup := measureReal_le_sum_tail_add_sq γ F y hy0 ht0.le hε0 (by linarith) hK'0
    (hcardW.trans hWK)
  set q := ∑ i ∈ F, γ.real (Ioi (ε * t / K' / y i)) with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have h1ε : 0 < 1 - ε := by linarith
  -- the single large jump
  have hterm : ∀ i ∈ F, t * γ.real (Ioi ((1 - ε) * t / y i)) ≤
      y i * ((a + δ₁) / (1 - ε)) := by
    intro i hi
    have hu : u₁ ≤ (1 - ε) * t / y i := by
      rw [le_div_iff₀ (hy0 i hi)]
      have h1 := mul_le_mul_of_nonneg_left ((hyW i hi).trans hWK) hu₁0
      have h2 : (1 / 2) * t ≤ (1 - ε) * t := mul_le_mul_of_nonneg_right (by linarith) ht0.le
      nlinarith
    have hclose := hu₀ _ ((le_max_left _ _).trans hu)
    rw [Real.dist_eq, abs_lt] at hclose
    have heq : t * γ.real (Ioi ((1 - ε) * t / y i)) =
        y i / (1 - ε) * ((1 - ε) * t / y i * γ.real (Ioi ((1 - ε) * t / y i))) := by
      field_simp [(hy0 i hi).ne', h1ε.ne']
    rw [heq, mul_div_assoc', div_mul_eq_mul_div, mul_comm (y i) (a + δ₁)]
    rw [div_le_div_iff_of_pos_right h1ε, mul_comm (y i)]
    exact mul_le_mul_of_nonneg_right (by linarith) (hy0 i hi).le
  have hsum1 : t * ∑ i ∈ F, γ.real (Ioi ((1 - ε) * t / y i)) ≤ W * ((a + δ₁) / (1 - ε)) := by
    rw [Finset.mul_sum, hWdef, Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hmain : W * ((a + δ₁) / (1 - ε)) ≤ a * W + δ / 2 := by
    rw [mul_div_assoc', div_le_iff₀ h1ε]
    have h1 : δ₁ * W ≤ δ / 8 := by
      calc δ₁ * W ≤ δ₁ * K' := mul_le_mul_of_nonneg_left hWK hδ₁0.le
        _ = δ / 8 := by rw [hδ₁]; field_simp
    have h2 : a * ε * W ≤ δ / 8 := by
      have : a * ε * W ≤ (a + 1) * ε * K' := by
        have := mul_le_mul (le_add_of_nonneg_right zero_le_one : a ≤ a + 1) hWK hW0 (by linarith)
        nlinarith
      nlinarith
    have h3 : ε * δ ≤ δ / 2 := by nlinarith
    nlinarith
  -- two moderate jumps
  have htq : t * q ≤ M := by
    have : ∀ i ∈ F, t * γ.real (Ioi (ε * t / K' / y i)) ≤ C * K' / ε * y i := by
      intro i hi
      have h := hC (ε * t / K' / y i) (by have := hy0 i hi; positivity)
      calc t * γ.real (Ioi (ε * t / K' / y i)) ≤ t * (C / (ε * t / K' / y i)) :=
            mul_le_mul_of_nonneg_left h ht0.le
        _ = C * K' / ε * y i := by field_simp [(hy0 i hi).ne', ht0.ne', hε0.ne', hK'0.ne']
    calc t * q = ∑ i ∈ F, t * γ.real (Ioi (ε * t / K' / y i)) := by rw [hq, Finset.mul_sum]
      _ ≤ ∑ i ∈ F, C * K' / ε * y i := Finset.sum_le_sum this
      _ = C * K' / ε * W := by rw [hWdef, Finset.mul_sum]
      _ ≤ C * K' / ε * K' := mul_le_mul_of_nonneg_left hWK (by positivity)
      _ = M := by rw [hM]; ring
  have hsq : t * q ^ 2 ≤ δ / 2 := mul_sq_le_of_mul_le ht0 hq0 htq (by positivity) htM
  have := mul_le_mul_of_nonneg_left hup ht0.le
  rw [mul_add] at this
  linarith

/-- Uniform fixed-configuration convergence on configurations of bounded total weight. -/
theorem exists_abs_sub_le_uniform {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ≥ t₀, ∀ (F : Finset ι) (y : ι → ℝ), (∀ i ∈ F, 1 ≤ y i) →
      ∑ i ∈ F, y i ≤ K →
      |t * (Measure.infinitePi fun _ : ι => γ).real {g | t < ∑ i ∈ F, y i * max (g i) 0} -
        a * ∑ i ∈ F, y i| ≤ δ := by
  obtain ⟨t₁, ht₁, hlow⟩ := exists_lower_uniform (ι := ι) γ htail K hδ
  obtain ⟨t₂, ht₂, hup⟩ := exists_upper_uniform (ι := ι) γ htail K hδ
  refine ⟨max t₁ t₂, lt_max_of_lt_left ht₁, fun t ht F y hy hW => ?_⟩
  rw [abs_le]
  constructor
  · linarith [hlow t ((le_max_left _ _).trans ht) F y hy hW]
  · linarith [hup t ((le_max_right _ _).trans ht) F y hy hW]

/-- The fixed-configuration Cauchy limit `t * P (S > t) → a * W`. -/
theorem tendsto_mul_measureReal_sum {a : ℝ}
    (htail : Tendsto (fun t => t * γ.real (Ioi t)) atTop (𝓝 a)) (F : Finset ι) (y : ι → ℝ)
    (hy : ∀ i ∈ F, 1 ≤ y i) :
    Tendsto (fun t => t * (Measure.infinitePi fun _ : ι => γ).real
      {g | t < ∑ i ∈ F, y i * max (g i) 0}) atTop (𝓝 (a * ∑ i ∈ F, y i)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨t₀, _, h⟩ := exists_abs_sub_le_uniform γ htail (∑ i ∈ F, y i) (half_pos hδ)
  refine ⟨t₀, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact (h t ht F y hy le_rfl).trans_lt (half_lt_self hδ)

end

end BGW.Probability.OneLargeJump.CauchyMarkedSumAux
