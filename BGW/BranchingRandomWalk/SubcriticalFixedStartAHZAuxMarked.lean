/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Marked sums with regularly varying marks of index `p > 1`

Implementation helpers for the subcritical fixed-start AHZ asymptotic: [AidekonHuZindy2013],
Lemma 16(ii). For independent marks with
`P(Γ > t) ~ a t^{-p}`, `p > 1`, and a finite law of finitely supported nonnegative weight
configurations with `E (Σ_i Y_i)^p < ∞`, `t^p P(Σ_i Y_i Γ_i > t) → a E Σ_i Y_i^p`.

The proof is the route study's conditional argument. For one configuration, the union of the
single-mark events gives the lower bound and two large marks cost `O(t^{-2p})` in the upper bound.
For domination, the layer-cake formula and `P(Γ > s) ≤ K s^{-p}` give
`E[Γ 1_A] ≤ (1 + K/(p-1)) P(A)^{1-1/p}`; summing over the marks on
`A = {Σ_i y_i Γ_i > t}` yields `t^p P(A) ≤ ((1 + K/(p-1)) Σ_i y_i)^p`, and dominated convergence
concludes. This argument uses `p > 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.Probability.OneLargeJump

variable {ι : Type*}

/-! ## One configuration -/

private theorem set_eq_Ioi {z c : ℝ} (hz : 0 < z) (hc : 0 ≤ c) :
    {x : ℝ | c < z * max x 0} = Ioi (c / z) := by
  ext x
  simp only [mem_ofPred_eq, mem_Ioi]
  rw [← div_lt_iff₀' hz]
  constructor
  · intro h
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx] at h
      exact absurd h (not_lt.mpr (div_nonneg hc hz.le))
    · rwa [max_eq_left hx] at h
  · intro h
    exact lt_of_lt_of_le h (le_max_left _ _)

private theorem weightedMarkTail_eq (γ : Measure ℝ) [IsProbabilityMeasure γ] {y : ι → ℝ}
    (hfin : (Function.support y).Finite) (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 ≤ t) :
    weightedMarkTail γ y t = (Measure.infinitePi fun _ : ι => γ).real
      {g | t < ∑ i ∈ hfin.toFinset, y i * max (g i) 0} := by
  unfold weightedMarkTail weightedMarkSum
  congr 1
  ext g
  simp only [mem_ofPred_eq]
  have hsum : ∑' i, ENNReal.ofReal (y i) * ENNReal.ofReal (g i) =
      ENNReal.ofReal (∑ i ∈ hfin.toFinset, y i * max (g i) 0) := by
    rw [tsum_eq_sum (s := hfin.toFinset) (fun i hi => by
      have hyi : y i = 0 := by
        by_contra h
        exact hi ((Set.Finite.mem_toFinset hfin).mpr h)
      simp [hyi])]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hy i) (le_max_right _ _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (hy i)]
    congr 1
    rcases le_total (g i) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
    · rw [max_eq_left h]
  rw [hsum, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

private theorem measureReal_single (γ : Measure ℝ) [IsProbabilityMeasure γ] {y : ι → ℝ} {i : ι}
    (hyi : 0 < y i) {c : ℝ} (hc : 0 ≤ c) :
    (Measure.infinitePi fun _ : ι => γ).real {g | c < y i * max (g i) 0} =
      γ.real (Ioi (c / y i)) := by
  have h : {g : ι → ℝ | c < y i * max (g i) 0} = Function.eval i ⁻¹' Ioi (c / y i) := by
    rw [← set_eq_Ioi hyi hc]
    rfl
  rw [h, measureReal_def, measureReal_def,
    (measurePreserving_eval_infinitePi (fun _ : ι => γ) i).measure_preimage
      measurableSet_Ioi.nullMeasurableSet]

private theorem measureReal_pair (γ : Measure ℝ) [IsProbabilityMeasure γ] {y : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hyi : 0 < y i) (hyj : 0 < y j) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    (Measure.infinitePi fun _ : ι => γ).real
        ({g | c < y i * max (g i) 0} ∩ {g | c' < y j * max (g j) 0}) =
      γ.real (Ioi (c / y i)) * γ.real (Ioi (c' / y j)) := by
  have h : {g : ι → ℝ | c < y i * max (g i) 0} ∩ {g | c' < y j * max (g j) 0} =
      (fun g : ι → ℝ => (g i, g j)) ⁻¹' (Ioi (c / y i) ×ˢ Ioi (c' / y j)) := by
    rw [← set_eq_Ioi hyi hc, ← set_eq_Ioi hyj hc']
    rfl
  rw [h, measureReal_def, measureReal_def, measureReal_def,
    ← Measure.map_apply (f := fun g : ι → ℝ => (g i, g j)) (by fun_prop)
      (measurableSet_Ioi.prod measurableSet_Ioi),
    Measure.infinitePi_map_eval_prod hij, Measure.prod_prod, ENNReal.toReal_mul]

private theorem tendsto_tail_mul_div {γ : Measure ℝ} {p a : ℝ}
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a)) {c z : ℝ} (hc : 0 < c)
    (hz : 0 < z) :
    Tendsto (fun t => t ^ p * γ.real (Ioi (c * t / z))) atTop (𝓝 (a * (z / c) ^ p)) := by
  have hcz : 0 < c / z := div_pos hc hz
  have h1 : Tendsto (fun t : ℝ => c * t / z) atTop atTop := by
    have := (tendsto_id (α := ℝ)).const_mul_atTop hcz
    refine this.congr fun t => ?_
    simp only [id]
    ring
  have h2 := (htail.comp h1).mul_const ((z / c) ^ p)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply]
  rw [show c * t / z = c / z * t by ring, Real.mul_rpow hcz.le ht.le]
  have h1' : (c / z) ^ p * (z / c) ^ p = 1 := by
    rw [← Real.mul_rpow hcz.le (div_pos hz hc).le, show c / z * (z / c) = 1 by field_simp,
      Real.one_rpow]
  calc (c / z) ^ p * t ^ p * γ.real (Ioi (c / z * t)) * (z / c) ^ p =
        ((c / z) ^ p * (z / c) ^ p) * (t ^ p * γ.real (Ioi (c / z * t))) := by ring
    _ = t ^ p * γ.real (Ioi (c / z * t)) := by rw [h1', one_mul]

private theorem tendsto_tail_pair {γ : Measure ℝ} {p a : ℝ} (hp : 0 < p)
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a)) {c z c' z' : ℝ}
    (hc : 0 < c) (hz : 0 < z) (hc' : 0 < c') (hz' : 0 < z') :
    Tendsto (fun t => t ^ p * (γ.real (Ioi (c * t / z)) * γ.real (Ioi (c' * t / z'))))
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop hp).mul ((tendsto_tail_mul_div htail hc hz).mul
    (tendsto_tail_mul_div htail hc' hz'))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  rw [Real.rpow_neg ht.le]
  generalize γ.real (Ioi (c * t / z)) = F₁
  generalize γ.real (Ioi (c' * t / z')) = F₂
  calc (t ^ p)⁻¹ * (t ^ p * F₁ * (t ^ p * F₂)) = ((t ^ p)⁻¹ * t ^ p) * (t ^ p * (F₁ * F₂)) := by
        ring
    _ = t ^ p * (F₁ * F₂) := by rw [inv_mul_cancel₀ htp.ne', one_mul]

private theorem tendsto_fixed (γ : Measure ℝ) [IsProbabilityMeasure γ] {p a : ℝ} (hp : 1 < p)
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a)) {y : ι → ℝ}
    (hfin : (Function.support y).Finite) (hy : ∀ i, 0 ≤ y i) :
    Tendsto (fun t => t ^ p * weightedMarkTail γ y t) atTop (𝓝 (a * ∑' i, y i ^ p)) := by
  classical
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set S := hfin.toFinset with hS
  have hp0 : 0 < p := by linarith
  have hyS (i : ι) (hi : i ∈ S) : 0 < y i :=
    lt_of_le_of_ne (hy i) (Ne.symm ((Set.Finite.mem_toFinset hfin).mp hi))
  have htsum : ∑' i, y i ^ p = ∑ i ∈ S, y i ^ p := tsum_eq_sum (fun i hi => by
    have hyi : y i = 0 := by
      by_contra h
      exact hi ((Set.Finite.mem_toFinset hfin).mpr h)
    rw [hyi, Real.zero_rpow hp0.ne'])
  rw [htsum]
  have hW (t : ℝ) (ht : 0 ≤ t) : weightedMarkTail γ y t =
      μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0} := weightedMarkTail_eq γ hfin hy ht
  have hZm (i : ι) : Measurable fun g : ι → ℝ => y i * max (g i) 0 :=
    measurable_const.mul ((measurable_pi_apply i).max measurable_const)
  have hZ0 (i : ι) (g : ι → ℝ) : 0 ≤ y i * max (g i) 0 := mul_nonneg (hy i) (le_max_right _ _)
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · -- no weights
    rw [Finset.card_eq_zero.mp hS0, Finset.sum_empty, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hW t ht.le, Finset.card_eq_zero.mp hS0]
    simp only [Finset.sum_empty]
    have : {g : ι → ℝ | t < 0} = ∅ := by
      ext g
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact ht.le
    rw [this, measureReal_empty, mul_zero]
  -- the lower bound
  have hlower (t : ℝ) (ht : 0 < t) :
      ∑ i ∈ S, γ.real (Ioi (t / y i)) -
        ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j)) ≤
      weightedMarkTail γ y t := by
    rw [hW t ht.le]
    set A : ι → Set (ι → ℝ) := fun i => {g | t < y i * max (g i) 0} with hA
    have hAm (i : ι) : MeasurableSet (A i) := measurableSet_lt measurable_const (hZm i)
    set B : ι → Set (ι → ℝ) := fun i => A i \ ⋃ j ∈ S.erase i, A j with hB
    have hBm (i : ι) : MeasurableSet (B i) :=
      (hAm i).diff (Finset.measurableSet_biUnion _ fun j _ => hAm j)
    have hBdisj : (↑S : Set ι).PairwiseDisjoint B := by
      intro i hi j hj hij
      refine Set.disjoint_left.mpr fun g hgi hgj => ?_
      exact hgj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, hgi.1⟩)
    have hBsub : (⋃ i ∈ S, B i) ⊆ {g | t < ∑ i ∈ S, y i * max (g i) 0} := by
      intro g hg
      obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp hg
      have hgA : t < y i * max (g i) 0 := hgi.1
      exact lt_of_lt_of_le hgA (Finset.single_le_sum (f := fun i => y i * max (g i) 0)
        (fun j _ => hZ0 j g) hi)
    have hAi (i : ι) : μ.real (A i) ≤ μ.real (B i) + ∑ j ∈ S.erase i, μ.real (A i ∩ A j) := by
      have hsub : A i ⊆ B i ∪ ⋃ j ∈ S.erase i, (A i ∩ A j) := by
        intro g hg
        by_cases h : g ∈ ⋃ j ∈ S.erase i, A j
        · right
          obtain ⟨j, hj, hgj⟩ := Set.mem_iUnion₂.mp h
          exact Set.mem_iUnion₂.mpr ⟨j, hj, hg, hgj⟩
        · left
          exact ⟨hg, h⟩
      calc μ.real (A i) ≤ μ.real (B i ∪ ⋃ j ∈ S.erase i, (A i ∩ A j)) := measureReal_mono hsub
        _ ≤ μ.real (B i) + μ.real (⋃ j ∈ S.erase i, (A i ∩ A j)) := measureReal_union_le _ _
        _ ≤ μ.real (B i) + ∑ j ∈ S.erase i, μ.real (A i ∩ A j) :=
            add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
    calc ∑ i ∈ S, γ.real (Ioi (t / y i)) -
          ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j))
        = ∑ i ∈ S, μ.real (A i) - ∑ i ∈ S, ∑ j ∈ S.erase i, μ.real (A i ∩ A j) := by
          congr 1
          · exact Finset.sum_congr rfl fun i hi => (measureReal_single γ (hyS i hi) ht.le).symm
          · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
              (measureReal_pair γ (Finset.ne_of_mem_erase hj).symm (hyS i hi)
                (hyS j (Finset.mem_of_mem_erase hj)) ht.le ht.le).symm
      _ ≤ ∑ i ∈ S, μ.real (B i) := by
          have := Finset.sum_le_sum fun i (_ : i ∈ S) => hAi i
          rw [Finset.sum_add_distrib] at this
          linarith
      _ = μ.real (⋃ i ∈ S, B i) := (measureReal_biUnion_finset hBdisj fun i _ => hBm i).symm
      _ ≤ μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0} := measureReal_mono hBsub
  -- the upper bound
  have hupper (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) (ht : 0 < t) :
      weightedMarkTail γ y t ≤ ∑ i ∈ S, γ.real (Ioi ((1 - ε) * t / y i)) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (ε / S.card * t / y i)) *
          γ.real (Ioi (ε / S.card * t / y j)) := by
    rw [hW t ht.le]
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    set A' : ι → Set (ι → ℝ) := fun i => {g | (1 - ε) * t < y i * max (g i) 0} with hA'
    set A'' : ι → Set (ι → ℝ) := fun i => {g | ε / S.card * t < y i * max (g i) 0} with hA''
    have hsub : {g | t < ∑ i ∈ S, y i * max (g i) 0} ⊆
        (⋃ i ∈ S, A' i) ∪ ⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j) := by
      intro g hg
      by_contra hcon
      have h1 : ∀ i ∈ S, y i * max (g i) 0 ≤ (1 - ε) * t := fun i hi =>
        not_lt.mp fun h => hcon (Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩))
      have h2 : ∀ i ∈ S, ∀ j ∈ S.erase i,
          ¬ (ε / S.card * t < y i * max (g i) 0 ∧ ε / S.card * t < y j * max (g j) 0) :=
        fun i hi j hj h => hcon (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi,
          Set.mem_iUnion₂.mpr ⟨j, hj, h⟩⟩))
      have hgt : t < ∑ i ∈ S, y i * max (g i) 0 := hg
      have hεt : 0 < ε * t := mul_pos hε0 ht
      by_cases hex : ∃ i₀ ∈ S, ε / S.card * t < y i₀ * max (g i₀) 0
      · obtain ⟨i₀, hi₀, hbig⟩ := hex
        have hrest : ∀ j ∈ S.erase i₀, y j * max (g j) 0 ≤ ε / S.card * t := fun j hj =>
          not_lt.mp fun h => h2 i₀ hi₀ j hj ⟨hbig, h⟩
        have hsplit := Finset.add_sum_erase S (fun i => y i * max (g i) 0) hi₀
        have hcard : ((S.erase i₀).card : ℝ) = S.card - 1 := by
          rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
        have hle : ∑ j ∈ S.erase i₀, y j * max (g j) 0 ≤ (S.card - 1) * (ε / S.card * t) := by
          calc ∑ j ∈ S.erase i₀, y j * max (g j) 0 ≤ ∑ _j ∈ S.erase i₀, ε / S.card * t :=
                Finset.sum_le_sum hrest
            _ = (S.card - 1) * (ε / S.card * t) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
        have e1 : (S.card : ℝ) * (ε / S.card * t) = ε * t := by field_simp
        have hlt : ((S.card : ℝ) - 1) * (ε / S.card * t) < ε * t := by
          have h3 : 0 < ε / S.card * t := mul_pos (div_pos hε0 hn0) ht
          nlinarith [e1]
        have := h1 i₀ hi₀
        linarith
      · simp only [not_exists, not_and, not_lt] at hex
        have hle : ∑ i ∈ S, y i * max (g i) 0 ≤ S.card * (ε / S.card * t) := by
          calc ∑ i ∈ S, y i * max (g i) 0 ≤ ∑ _i ∈ S, ε / S.card * t := Finset.sum_le_sum hex
            _ = S.card * (ε / S.card * t) := by rw [Finset.sum_const, nsmul_eq_mul]
        have e : (S.card : ℝ) * (ε / S.card * t) = ε * t := by field_simp
        rw [e] at hle
        nlinarith [mul_pos (sub_pos.mpr hε1) ht]
    calc μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0}
        ≤ μ.real ((⋃ i ∈ S, A' i) ∪ ⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j)) :=
          measureReal_mono hsub
      _ ≤ μ.real (⋃ i ∈ S, A' i) + μ.real (⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j)) :=
          measureReal_union_le _ _
      _ ≤ ∑ i ∈ S, μ.real (A' i) + ∑ i ∈ S, ∑ j ∈ S.erase i, μ.real (A'' i ∩ A'' j) := by
          refine add_le_add (measureReal_biUnion_finset_le _ _) ?_
          exact (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _)
      _ = _ := by
          have hc1 : 0 ≤ (1 - ε) * t := mul_nonneg (by linarith) ht.le
          have hc2 : 0 ≤ ε / S.card * t := mul_nonneg (div_nonneg hε0.le hn0.le) ht.le
          congr 1
          · exact Finset.sum_congr rfl fun i hi => measureReal_single γ (hyS i hi) hc1
          · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
              measureReal_pair γ (Finset.ne_of_mem_erase hj).symm (hyS i hi)
                (hyS j (Finset.mem_of_mem_erase hj)) hc2 hc2
  -- limits
  have ha0 : 0 ≤ a := ge_of_tendsto htail ((eventually_ge_atTop 0).mono fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht _) measureReal_nonneg)
  rw [tendsto_order]
  constructor
  · intro l hl
    have hlim : Tendsto (fun t => t ^ p * (∑ i ∈ S, γ.real (Ioi (t / y i)) -
        ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j))))
        atTop (𝓝 (a * ∑ i ∈ S, y i ^ p)) := by
      have h1 : Tendsto (fun t => ∑ i ∈ S, t ^ p * γ.real (Ioi (t / y i))) atTop
          (𝓝 (∑ i ∈ S, a * (y i / 1) ^ p)) :=
        tendsto_finsetSum _ fun i hi =>
          (tendsto_tail_mul_div htail one_pos (hyS i hi)).congr fun t => by rw [one_mul]
      have h2 : Tendsto (fun t => ∑ i ∈ S, ∑ j ∈ S.erase i,
          t ^ p * (γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j)))) atTop (𝓝 0) := by
        have := tendsto_finsetSum S fun i hi =>
          tendsto_finsetSum (a := fun _ => (0 : ℝ)) (S.erase i) fun j hj =>
            ((tendsto_tail_pair hp0 htail one_pos (hyS i hi) one_pos
              (hyS j (Finset.mem_of_mem_erase hj))).congr fun t => by simp :
              Tendsto (fun t => t ^ p * (γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j))))
                atTop (𝓝 0))
        simpa using this
      have h3 := h1.sub h2
      have hv : ∑ i ∈ S, a * (y i / 1) ^ p - 0 = a * ∑ i ∈ S, y i ^ p := by
        simp [Finset.mul_sum]
      rw [hv] at h3
      refine h3.congr fun t => ?_
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    filter_upwards [hlim.eventually (lt_mem_nhds hl), eventually_gt_atTop 0] with t h1 ht
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left (hlower t ht) (Real.rpow_nonneg ht.le _))
  · intro u hu
    have hcont : Tendsto (fun ε : ℝ => a * ∑ i ∈ S, (y i / (1 - ε)) ^ p) (𝓝[>] 0)
        (𝓝 (a * ∑ i ∈ S, y i ^ p)) := by
      refine (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)).mono_left
        nhdsWithin_le_nhds
      have h1 : Tendsto (fun ε : ℝ => y i / (1 - ε)) (𝓝 0) (𝓝 (y i)) := by
        have := (tendsto_const_nhds (x := y i)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
          (by norm_num : (1 : ℝ) - 0 ≠ 0)
        rw [sub_zero, div_one] at this
        exact this
      exact (Real.continuousAt_rpow_const (y i) p (Or.inr hp0.le)).tendsto.comp h1
    obtain ⟨ε, hεu, hε⟩ := ((hcont.eventually (gt_mem_nhds hu)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := by linarith [hε.2]
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    have hcε : 0 < ε / S.card := div_pos hε0 hn0
    have hlim : Tendsto (fun t => t ^ p * (∑ i ∈ S, γ.real (Ioi ((1 - ε) * t / y i)) +
        ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (ε / S.card * t / y i)) *
          γ.real (Ioi (ε / S.card * t / y j)))) atTop
        (𝓝 (a * ∑ i ∈ S, (y i / (1 - ε)) ^ p)) := by
      have h1 : Tendsto (fun t => ∑ i ∈ S, t ^ p * γ.real (Ioi ((1 - ε) * t / y i))) atTop
          (𝓝 (∑ i ∈ S, a * (y i / (1 - ε)) ^ p)) :=
        tendsto_finsetSum _ fun i hi => tendsto_tail_mul_div htail (by linarith) (hyS i hi)
      have h2 : Tendsto (fun t => ∑ i ∈ S, ∑ j ∈ S.erase i,
          t ^ p * (γ.real (Ioi (ε / S.card * t / y i)) * γ.real (Ioi (ε / S.card * t / y j))))
          atTop (𝓝 0) := by
        have := tendsto_finsetSum S fun i hi =>
          tendsto_finsetSum (a := fun _ => (0 : ℝ)) (S.erase i) fun j hj =>
            (tendsto_tail_pair hp0 htail hcε (hyS i hi) hcε
              (hyS j (Finset.mem_of_mem_erase hj)) :
              Tendsto (fun t => t ^ p * (γ.real (Ioi (ε / S.card * t / y i)) *
                γ.real (Ioi (ε / S.card * t / y j)))) atTop (𝓝 0))
        simpa using this
      have h3 := h1.add h2
      have hv : ∑ i ∈ S, a * (y i / (1 - ε)) ^ p + 0 = a * ∑ i ∈ S, (y i / (1 - ε)) ^ p := by
        rw [add_zero, Finset.mul_sum]
      rw [hv] at h3
      refine h3.congr fun t => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    filter_upwards [hlim.eventually (gt_mem_nhds hεu), eventually_gt_atTop 0] with t h1 ht
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hupper ε hε0 hε1 t ht)
      (Real.rpow_nonneg ht.le _)) h1

/-! ## Domination -/

private theorem exists_tail_bound {γ : Measure ℝ} [IsProbabilityMeasure γ] {p a : ℝ}
    (hp : 0 < p) (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ K * u ^ (-p) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (lt_add_one a)))
  have hpos : 0 < max T 1 ^ p := Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  refine ⟨max (a + 1) (max T 1 ^ p), lt_max_of_lt_right hpos, fun u hu => ?_⟩
  have hF1 : γ.real (Ioi u) ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have key : u ^ p * γ.real (Ioi u) ≤ max (a + 1) (max T 1 ^ p) := by
    rcases le_or_gt T u with h | h
    · exact (hT u h).le.trans (le_max_left _ _)
    · calc u ^ p * γ.real (Ioi u) ≤ u ^ p * 1 :=
            mul_le_mul_of_nonneg_left hF1 (Real.rpow_nonneg hu.le _)
        _ ≤ max T 1 ^ p := by
            rw [mul_one]
            exact Real.rpow_le_rpow hu.le (h.le.trans (le_max_left _ _)) hp.le
        _ ≤ _ := le_max_right _ _
  rw [Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu p), mul_comm]
  exact key

private theorem lintegral_mark_restrict_le {γ : Measure ℝ} [IsProbabilityMeasure γ] {p K : ℝ}
    (hp : 1 < p) (hK : 0 < K) (hKF : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ K * u ^ (-p)) (i : ι)
    (E : Set (ι → ℝ)) :
    ∫⁻ g in E, ENNReal.ofReal (max (g i) 0) ∂(Measure.infinitePi fun _ : ι => γ) ≤
      ENNReal.ofReal ((1 + K / (p - 1)) *
        ((Measure.infinitePi fun _ : ι => γ).real E) ^ (1 - 1 / p)) := by
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set m := μ.real E with hm
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ m) with hm0 | hmpos
  · have hE0 : μ E = 0 := by
      have h := hm0.symm
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right (measure_ne_top _ _)
    rw [setLIntegral_measure_zero _ _ hE0]
    exact zero_le
  set s₀ := m ^ (-(1 / p)) with hs₀
  have hs₀pos : 0 < s₀ := Real.rpow_pos_of_pos hmpos _
  have hlayer := lintegral_eq_lintegral_meas_lt (μ.restrict E) (f := fun g => max (g i) 0)
    (ae_of_all _ fun g => le_max_right _ _)
    ((measurable_pi_apply i).max measurable_const).aemeasurable
  rw [hlayer]
  have hbound (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      μ.restrict E {g | s < max (g i) 0} ≤
        min (ENNReal.ofReal m) (ENNReal.ofReal (K * s ^ (-p))) := by
    have hs' : (0 : ℝ) < s := hs
    have hset : {g : ι → ℝ | s < max (g i) 0} = Function.eval i ⁻¹' Ioi s := by
      ext g
      simp only [mem_ofPred_eq, mem_preimage, Function.eval, mem_Ioi]
      constructor
      · intro h
        rcases le_total (g i) 0 with hg | hg
        · rw [max_eq_right hg] at h
          linarith
        · rwa [max_eq_left hg] at h
      · intro h
        exact lt_of_lt_of_le h (le_max_left _ _)
    rw [Measure.restrict_apply (measurableSet_lt measurable_const
      ((measurable_pi_apply i).max measurable_const))]
    refine le_min ?_ ?_
    · rw [hm, ofReal_measureReal]
      exact measure_mono inter_subset_right
    · calc μ ({g | s < max (g i) 0} ∩ E) ≤ μ {g | s < max (g i) 0} :=
            measure_mono inter_subset_left
        _ = γ (Ioi s) := by
            rw [hset, (measurePreserving_eval_infinitePi (fun _ : ι => γ) i).measure_preimage
              measurableSet_Ioi.nullMeasurableSet]
        _ = ENNReal.ofReal (γ.real (Ioi s)) := (ofReal_measureReal).symm
        _ ≤ ENNReal.ofReal (K * s ^ (-p)) := ENNReal.ofReal_le_ofReal (hKF s hs')
  calc ∫⁻ s in Ioi 0, μ.restrict E {g | s < max (g i) 0}
      ≤ ∫⁻ s in Ioi 0, min (ENNReal.ofReal m) (ENNReal.ofReal (K * s ^ (-p))) :=
        setLIntegral_mono' measurableSet_Ioi hbound
    _ = (∫⁻ s in Ioc 0 s₀, min (ENNReal.ofReal m) (ENNReal.ofReal (K * s ^ (-p)))) +
          ∫⁻ s in Ioi s₀, min (ENNReal.ofReal m) (ENNReal.ofReal (K * s ^ (-p))) := by
        rw [← Ioc_union_Ioi_eq_Ioi hs₀pos.le, lintegral_union measurableSet_Ioi
          (Ioc_disjoint_Ioi le_rfl)]
    _ ≤ (∫⁻ s in Ioc 0 s₀, ENNReal.ofReal m) + ∫⁻ s in Ioi s₀, ENNReal.ofReal (K * s ^ (-p)) :=
        add_le_add (lintegral_mono fun s => min_le_left _ _)
          (lintegral_mono fun s => min_le_right _ _)
    _ = ENNReal.ofReal (m * s₀) + ENNReal.ofReal (K * (s₀ ^ (1 - p) / (p - 1))) := by
        congr 1
        · rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            ← ENNReal.ofReal_mul hmpos.le]
        · rw [← ofReal_integral_eq_lintegral_ofReal
            (((integrableOn_Ioi_rpow_of_lt (by linarith) hs₀pos)).const_mul K)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs =>
              mul_nonneg hK.le (Real.rpow_nonneg (hs₀pos.trans hs).le _))),
            integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs₀pos]
          congr 2
          rw [show -p + 1 = 1 - p by ring, neg_div, ← div_neg, neg_sub]
    _ = ENNReal.ofReal ((1 + K / (p - 1)) * m ^ (1 - 1 / p)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hmpos.le hs₀pos.le)
          (mul_nonneg hK.le (div_nonneg (Real.rpow_nonneg hs₀pos.le _) (by linarith)))]
        congr 1
        have hlt1 : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
        have hne : (1 : ℝ) + -(1 / p) ≠ 0 := by
          have : (0 : ℝ) < 1 + -(1 / p) := by linarith
          exact this.ne'
        have e1 : m * s₀ = m ^ (1 - 1 / p) := by
          rw [hs₀, ← Real.rpow_one_add' hmpos.le hne, show 1 + -(1 / p) = 1 - 1 / p by ring]
        have e2 : s₀ ^ (1 - p) = m ^ (1 - 1 / p) := by
          rw [hs₀, ← Real.rpow_mul hmpos.le]
          congr 1
          rw [mul_sub, mul_one, neg_mul, one_div_mul_cancel hp0.ne']
          ring
        rw [e1, e2]
        ring

private theorem rpow_mul_weightedMarkTail_le (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {p K : ℝ} (hp : 1 < p) (hK : 0 < K)
    (hKF : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ K * u ^ (-p)) {y : ι → ℝ}
    (hfin : (Function.support y).Finite) (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 < t) :
    t ^ p * weightedMarkTail γ y t ≤ ((1 + K / (p - 1)) * ∑' i, y i) ^ p := by
  classical
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set S := hfin.toFinset with hS
  have hp0 : 0 < p := by linarith
  set C := 1 + K / (p - 1) with hC
  have hC0 : 0 < C := by
    have : 0 < K / (p - 1) := div_pos hK (by linarith)
    linarith
  have htsum : ∑' i, y i = ∑ i ∈ S, y i := tsum_eq_sum (fun i hi => by
    by_contra h
    exact hi ((Set.Finite.mem_toFinset hfin).mpr h))
  rw [htsum, weightedMarkTail_eq γ hfin hy ht.le]
  set E := {g : ι → ℝ | t < ∑ i ∈ S, y i * max (g i) 0} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const
    (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul ((measurable_pi_apply i).max measurable_const))
  set m := μ.real E with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hY0 : 0 ≤ ∑ i ∈ S, y i := Finset.sum_nonneg fun i _ => hy i
  -- the first moment on `E`
  have hmain : t * m ≤ C * m ^ (1 - 1 / p) * ∑ i ∈ S, y i := by
    have h1 : ENNReal.ofReal t * μ E ≤
        ∫⁻ g in E, ENNReal.ofReal (∑ i ∈ S, y i * max (g i) 0) ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hEm fun g hg => ENNReal.ofReal_le_ofReal (le_of_lt hg)
    have hmi (i : ι) : Measurable fun g : ι → ℝ => ENNReal.ofReal (max (g i) 0) :=
      ((measurable_pi_apply i).max measurable_const).ennreal_ofReal
    have h2 : ∫⁻ g in E, ENNReal.ofReal (∑ i ∈ S, y i * max (g i) 0) ∂μ =
        ∑ i ∈ S, ENNReal.ofReal (y i) * ∫⁻ g in E, ENNReal.ofReal (max (g i) 0) ∂μ := by
      calc ∫⁻ g in E, ENNReal.ofReal (∑ i ∈ S, y i * max (g i) 0) ∂μ
          = ∫⁻ g in E, ∑ i ∈ S, ENNReal.ofReal (y i) * ENNReal.ofReal (max (g i) 0) ∂μ := by
            refine lintegral_congr fun g => ?_
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hy i) (le_max_right _ _))]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ENNReal.ofReal_mul (hy i)]
        _ = ∑ i ∈ S, ∫⁻ g in E, ENNReal.ofReal (y i) * ENNReal.ofReal (max (g i) 0) ∂μ :=
            lintegral_finsetSum _ fun i _ => (hmi i).const_mul _
        _ = _ := Finset.sum_congr rfl fun i _ => lintegral_const_mul _ (hmi i)
    have h3 : ∑ i ∈ S, ENNReal.ofReal (y i) * ∫⁻ g in E, ENNReal.ofReal (max (g i) 0) ∂μ ≤
        ∑ i ∈ S, ENNReal.ofReal (y i) * ENNReal.ofReal (C * m ^ (1 - 1 / p)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (lintegral_mark_restrict_le hp hK hKF i E) zero_le
    have h4 : ∑ i ∈ S, ENNReal.ofReal (y i) * ENNReal.ofReal (C * m ^ (1 - 1 / p)) =
        ENNReal.ofReal (C * m ^ (1 - 1 / p) * ∑ i ∈ S, y i) := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hy i),
        ← ENNReal.ofReal_mul hY0, mul_comm]
    have h5 := (h1.trans (h2.trans_le h3)).trans h4.le
    have h6 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h5
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, ENNReal.toReal_ofReal
      (mul_nonneg (mul_nonneg hC0.le (Real.rpow_nonneg hm0 _)) hY0)] at h6
    exact h6
  rcases eq_or_lt_of_le hm0 with h0 | hmpos
  · rw [← h0, mul_zero]
    exact Real.rpow_nonneg (mul_nonneg hC0.le hY0) _
  · -- divide by `m ^ (1 - 1/p)` and raise to the power `p`
    have hmq : 0 < m ^ (1 - 1 / p) := Real.rpow_pos_of_pos hmpos _
    have e : m = m ^ (1 / p) * m ^ (1 - 1 / p) := by
      rw [← Real.rpow_add hmpos, show 1 / p + (1 - 1 / p) = (1 : ℝ) by ring, Real.rpow_one]
    have h1 : t * m ^ (1 / p) ≤ C * ∑ i ∈ S, y i := by
      have h2 : t * m ^ (1 / p) * m ^ (1 - 1 / p) ≤ C * (∑ i ∈ S, y i) * m ^ (1 - 1 / p) := by
        calc t * m ^ (1 / p) * m ^ (1 - 1 / p) = t * m := by rw [mul_assoc, ← e]
          _ ≤ C * m ^ (1 - 1 / p) * ∑ i ∈ S, y i := hmain
          _ = C * (∑ i ∈ S, y i) * m ^ (1 - 1 / p) := by ring
      exact le_of_mul_le_mul_right h2 hmq
    have h3 : (t * m ^ (1 / p)) ^ p = t ^ p * m := by
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0,
        one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [← h3]
    exact Real.rpow_le_rpow (mul_nonneg ht.le (Real.rpow_nonneg hm0 _)) h1 hp0.le

/-! ## The mixture limit -/

/-- [AidekonHuZindy2013], Lemma 16(ii), in its conditional mixture form: for independent marks with
`t^p P(Γ > t) → a`, `p > 1`, and
a finite law `ν` of finitely supported nonnegative weight configurations with
`E (Σ_i Y_i)^p < ∞`, `t^p P(Σ_i Y_i Γ_i > t) → a E Σ_i Y_i^p`.
The unused hypothesis `_hγ` states the intended domain (marks supported on `[0, ∞)`), but marks
enter the sum through `ofReal`, so this conclusion holds without it. Countability of `ι` is used
only for measurability. -/
@[nolint unusedArguments]
private theorem tendsto_rpow_mul_integral_weightedMarkTail [Countable ι] (γ : Measure ℝ)
    [IsProbabilityMeasure γ]
    (_hγ : γ (Iio 0) = 0) {p a : ℝ} (hp : 1 < p)
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hadm : ∀ᵐ y ∂ν, (Function.support y).Finite ∧ ∀ i, 0 ≤ y i)
    (hmom : Integrable (fun y : ι → ℝ => (∑' i, y i) ^ p) ν) :
    Tendsto (fun t => t ^ p * ∫ y, weightedMarkTail γ y t ∂ν) atTop
      (𝓝 (a * ∫ y, ∑' i, y i ^ p ∂ν)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKF⟩ := exists_tail_bound (γ := γ) hp0 htail
  have hC0 : 0 < 1 + K / (p - 1) := by
    have : 0 < K / (p - 1) := div_pos hK (by linarith)
    linarith
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => (1 + K / (p - 1)) ^ p * (∑' i, y i) ^ p)
    (Eventually.of_forall fun t =>
      ((measurable_weightedMarkTail γ t).const_mul _).aestronglyMeasurable) ?_
    (hmom.const_mul _) ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    filter_upwards [hadm] with y hy
    have hW0 : 0 ≤ weightedMarkTail γ y t := by
      unfold weightedMarkTail
      exact measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) hW0),
      ← Real.mul_rpow hC0.le (tsum_nonneg fun i => hy.2 i)]
    exact rpow_mul_weightedMarkTail_le γ hp hK hKF hy.1 hy.2 ht
  · filter_upwards [hadm] with y hy
    exact tendsto_fixed γ hp htail hy.1 hy.2

/-- [AidekonHuZindy2013], Lemma 16(ii), with the printed moment hypothesis
`E (ξ + Σ_i Y_i)^{p + δ} < ∞`, `ξ` the number of points, here bounded below by the number of
nonzero weights. As in `tendsto_rpow_mul_integral_weightedMarkTail`, `_hγ` records the support
domain but is not needed for the conclusion. -/
@[nolint unusedArguments]
private theorem tendsto_rpow_mul_integral_weightedMarkTail_of_moment [Countable ι] (γ : Measure ℝ)
    [IsProbabilityMeasure γ] (_hγ : γ (Iio 0) = 0) {p a : ℝ} (hp : 1 < p)
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a))
    {ν : Measure (ι → ℝ)} [IsFiniteMeasure ν]
    (hadm : ∀ᵐ y ∂ν, (Function.support y).Finite ∧ ∀ i, 0 ≤ y i) {δ : ℝ} (hδ : 0 < δ)
    (hmom : Integrable (fun y : ι → ℝ =>
      (((Function.support y).ncard : ℝ) + ∑' i, y i) ^ (p + δ)) ν) :
    Tendsto (fun t => t ^ p * ∫ y, weightedMarkTail γ y t ∂ν) atTop
      (𝓝 (a * ∫ y, ∑' i, y i ^ p ∂ν)) := by
  have hp0 : 0 < p := by linarith
  refine tendsto_rpow_mul_integral_weightedMarkTail γ _hγ hp htail hadm ?_
  have hmeas : Measurable fun y : ι → ℝ => (∑' i, y i) ^ p :=
    (Measurable.tsum fun i => measurable_pi_apply i).pow_const p
  refine Integrable.mono' (hmom.add (integrable_const 1)) hmeas.aestronglyMeasurable ?_
  filter_upwards [hadm] with y hy
  have hx : 0 ≤ ∑' i, y i := tsum_nonneg fun i => hy.2 i
  have hN : (0 : ℝ) ≤ (Function.support y).ncard := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx _)]
  rcases le_total (∑' i, y i) 1 with h | h
  · have h1 := Real.rpow_le_one hx h hp0.le
    have h2 := Real.rpow_nonneg (add_nonneg hN hx) (p + δ)
    simp only [Pi.add_apply]
    linarith
  · have h1 : (∑' i, y i) ^ p ≤ (∑' i, y i) ^ (p + δ) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have h2 : (∑' i, y i) ^ (p + δ) ≤ ((Function.support y).ncard + ∑' i, y i) ^ (p + δ) :=
      Real.rpow_le_rpow hx (by linarith) (by linarith)
    simp only [Pi.add_apply]
    linarith

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
