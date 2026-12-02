/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.RandomStartProgenyTailAuxConvolution

/-!
# Product and finite-family heavy-tail asymptotics
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.RandomStartProgenyTail

private def tail (μ : Measure ℝ≥0∞) (n : ℕ) : ℝ := (μ {z | (n : ℝ≥0∞) < z}).toReal

private def lowerEvent (n : ℕ) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  ({z | (n : ℝ≥0∞) < z} ×ˢ Set.Iic (n : ℝ≥0∞)) ∪
    (Set.Iic (n : ℝ≥0∞) ×ˢ {z | (n : ℝ≥0∞) < z})

private def upperEvent (c : ℝ) (n : ℕ) : Set (ℝ≥0∞ × ℝ≥0∞) :=
  (({z | (⌊c * n⌋₊ : ℝ≥0∞) < z} ×ˢ Set.univ) ∪
    (Set.univ ×ˢ {z | (⌊c * n⌋₊ : ℝ≥0∞) < z})) ∪
    ({z | (⌊(1 - c) * n⌋₊ : ℝ≥0∞) < z} ×ˢ
      {z | (⌊(1 - c) * n⌋₊ : ℝ≥0∞) < z})

private theorem measureReal_Iic (μ : Measure ℝ≥0∞) [IsProbabilityMeasure μ] (n : ℕ) :
    μ.real (Set.Iic (n : ℝ≥0∞)) = 1 - tail μ n := by
  have hset : Set.Iic (n : ℝ≥0∞) = {z | (n : ℝ≥0∞) < z}ᶜ := by ext; simp
  calc
    _ = μ.real {z | (n : ℝ≥0∞) < z}ᶜ := congrArg μ.real hset
    _ = μ.real Set.univ - μ.real {z | (n : ℝ≥0∞) < z} :=
      measureReal_compl (s := {z | (n : ℝ≥0∞) < z})
        (measurableSet_lt measurable_const measurable_id)
    _ = _ := by simp [tail, Measure.real]

private theorem lower_disjoint (n : ℕ) :
    Disjoint ({z | (n : ℝ≥0∞) < z} ×ˢ Set.Iic (n : ℝ≥0∞))
      (Set.Iic (n : ℝ≥0∞) ×ˢ {z | (n : ℝ≥0∞) < z}) := by
  rw [Set.disjoint_left]
  rintro z ⟨hzx, _⟩ ⟨hzy, _⟩
  change (n : ℝ≥0∞) < z.1 at hzx
  change z.1 ≤ (n : ℝ≥0∞) at hzy
  exact (not_lt_of_ge hzy) hzx

private theorem lower_subset_sum (n : ℕ) :
    lowerEvent n ⊆ {z : ℝ≥0∞ × ℝ≥0∞ | (n : ℝ≥0∞) < z.1 + z.2} := by
  rintro z (⟨hzx, _⟩ | ⟨_, hzy⟩)
  · change (n : ℝ≥0∞) < z.1 at hzx
    exact lt_of_lt_of_le hzx le_self_add
  · change (n : ℝ≥0∞) < z.2 at hzy
    exact lt_of_lt_of_le hzy le_add_self

private theorem lower_measure (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (n : ℕ) :
    (μ.prod ν).real (lowerEvent n) = tail μ n * (1 - tail ν n) +
      tail ν n * (1 - tail μ n) := by
  rw [lowerEvent, measureReal_union (lower_disjoint n)
    (measurableSet_Iic.prod measurableSet_Ioi)]
  simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [show (μ (Set.Iic (n : ℝ≥0∞))).toReal = 1 - tail μ n from measureReal_Iic μ n,
    show (ν (Set.Iic (n : ℝ≥0∞))).toReal = 1 - tail ν n from measureReal_Iic ν n]
  simp only [tail]
  ring_nf

private theorem tendsto_lower (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {κ₁ κ₂ : ℝ}
    (h₁ : Tendsto (fun n => weight n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight n * tail ν n) atTop (𝓝 κ₂))
    (hfin₀ : ∀ᵐ z ∂μ, z ≠ ⊤) (hfin₁ : ∀ᵐ z ∂ν, z ≠ ⊤) :
    Tendsto (fun n => weight n * (μ.prod ν).real (lowerEvent n))
      atTop (𝓝 (κ₁ + κ₂)) := by
  have hz₁ := tendsto_tail_zero_of_finite μ hfin₀
  have hz₂ := tendsto_tail_zero_of_finite ν hfin₁
  have hlim := (h₁.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz₂)).add
    (h₂.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hz₁))
  convert hlim using 1
  · ext n
    rw [lower_measure]
    dsimp [tail]
    ring
  · ring_nf

private theorem floor_two_parts_le (c : ℝ) (hc : 0 < c) (hc₁ : c < 1) (n : ℕ) :
    ⌊c * (n : ℝ)⌋₊ + ⌊(1 - c) * (n : ℝ)⌋₊ ≤ n := by
  have hreal : ((⌊c * (n : ℝ)⌋₊ + ⌊(1 - c) * (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ n := by
    rw [Nat.cast_add]
    calc
      _ ≤ c * n + (1 - c) * n :=
        add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
      _ = n := by ring
  exact_mod_cast hreal

private theorem upper_subset (c : ℝ) (hc : 0 < c) (hc₁ : c < 1) (n : ℕ) :
    {z : ℝ≥0∞ × ℝ≥0∞ | (n : ℝ≥0∞) < z.1 + z.2} ⊆ upperEvent c n := by
  intro z hz
  by_cases hx : (⌊c * n⌋₊ : ℝ≥0∞) < z.1
  · exact Or.inl (Or.inl ⟨hx, Set.mem_univ _⟩)
  by_cases hy : (⌊c * n⌋₊ : ℝ≥0∞) < z.2
  · exact Or.inl (Or.inr ⟨Set.mem_univ _, hy⟩)
  apply Or.inr
  have hx' : z.1 ≤ (⌊c * n⌋₊ : ℝ≥0∞) := le_of_not_gt hx
  have hy' : z.2 ≤ (⌊c * n⌋₊ : ℝ≥0∞) := le_of_not_gt hy
  constructor
  · by_contra hsmall
    have hs : z.1 ≤ (⌊(1 - c) * n⌋₊ : ℝ≥0∞) := le_of_not_gt hsmall
    have hadd := add_le_add hs hy'
    have hle := (floor_two_parts_le c hc hc₁ n)
    have hle' : (⌊(1 - c) * n⌋₊ : ℝ≥0∞) + (⌊c * n⌋₊ : ℝ≥0∞) ≤ n := by
      exact_mod_cast (by simpa [Nat.add_comm] using hle)
    exact (not_lt_of_ge (hadd.trans hle')) hz
  · by_contra hsmall
    have hs : z.2 ≤ (⌊(1 - c) * n⌋₊ : ℝ≥0∞) := le_of_not_gt hsmall
    have hadd := add_le_add hx' hs
    have hle := (floor_two_parts_le c hc hc₁ n)
    have hle' : (⌊c * n⌋₊ : ℝ≥0∞) + (⌊(1 - c) * n⌋₊ : ℝ≥0∞) ≤ n := by
      exact_mod_cast hle
    exact (not_lt_of_ge (hadd.trans hle')) hz

private theorem upper_measure_le (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : ℝ) (n : ℕ) :
    (μ.prod ν).real (upperEvent c n) ≤ tail μ ⌊c * n⌋₊ + tail ν ⌊c * n⌋₊ +
      tail μ ⌊(1 - c) * n⌋₊ * tail ν ⌊(1 - c) * n⌋₊ := by
  unfold upperEvent
  refine (measureReal_union_le _ _).trans ?_
  refine add_le_add ((measureReal_union_le _ _).trans ?_) ?_
  · simp [Measure.real, Measure.prod_prod, tail]
  · simp [Measure.real, Measure.prod_prod, tail]

private theorem tendsto_upper (μ ν : Measure ℝ≥0∞) {κ₁ κ₂ c : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    (h₁ : Tendsto (fun n => weight n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight n * tail ν n) atTop (𝓝 κ₂)) :
    Tendsto (fun n => weight n * (tail μ ⌊c * n⌋₊ + tail ν ⌊c * n⌋₊ +
      tail μ ⌊(1 - c) * n⌋₊ * tail ν ⌊(1 - c) * n⌋₊))
      atTop (𝓝 (c⁻¹ * (κ₁ + κ₂))) := by
  have hq := floor_linear_equivalent hc
  have hqt := tendsto_natFloor_mul_atTop hc
  have hr := floor_linear_equivalent (sub_pos.mpr hc₁)
  have hrt := tendsto_natFloor_mul_atTop (sub_pos.mpr hc₁)
  have ht₁ := tendsto_weight_mul_tail_rescaled μ hc hq hqt h₁
  have ht₂ := tendsto_weight_mul_tail_rescaled ν hc hq hqt h₂
  have hcross :=
    tendsto_weight_mul_tail_mul_tail_rescaled μ ν (sub_pos.mpr hc₁) hr hrt h₁ h₂
  have hlim := (ht₁.add ht₂).add hcross
  convert hlim using 1
  · ext n
    dsimp [tail]
    ring
  · ring_nf

private theorem tendsto_weight_mul_prod_add_tail
    (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ₁ κ₂ : ℝ}
    (h₁ : Tendsto (fun n => weight n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight n * tail ν n) atTop (𝓝 κ₂))
    (hfin₀ : ∀ᵐ z ∂μ, z ≠ ⊤) (hfin₁ : ∀ᵐ z ∂ν, z ≠ ⊤) :
    Tendsto (fun n : ℕ => weight n *
      ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal) atTop (𝓝 (κ₁ + κ₂)) := by
  have hw (n : ℕ) : 0 ≤ weight n := by dsimp [weight]; positivity
  have hk₁ : 0 ≤ κ₁ := ge_of_tendsto h₁ (Eventually.of_forall fun n =>
    show (0 : ℝ) ≤ weight n * tail μ n by
      exact mul_nonneg (hw n) ENNReal.toReal_nonneg)
  have hk₂ : 0 ≤ κ₂ := ge_of_tendsto h₂ (Eventually.of_forall fun n =>
    show (0 : ℝ) ≤ weight n * tail ν n by
      exact mul_nonneg (hw n) ENNReal.toReal_nonneg)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let S := κ₁ + κ₂
  let d := min (1 / 2 : ℝ) (ε / (4 * (S + 1)))
  let c := 1 - d
  have hS : 0 ≤ S := add_nonneg hk₁ hk₂
  have hd : 0 < d := lt_min (by norm_num) (div_pos hε (by positivity))
  have hd₂ : d ≤ 1 / 2 := min_le_left _ _
  have hdε : d ≤ ε / (4 * (S + 1)) := min_le_right _ _
  have hc : 0 < c := by dsimp [c]; linarith
  have hc₁ : c < 1 := by dsimp [c]; linarith
  have hc_half : (1 / 2 : ℝ) ≤ c := by dsimp [c]; linarith
  have hU := tendsto_upper μ ν hc hc₁ h₁ h₂
  have hL := tendsto_lower μ ν h₁ h₂ hfin₀ hfin₁
  have hexcess : c⁻¹ * S - S ≤ ε / 2 := by
    have hceq : c⁻¹ * S - S = d * S / c := by
      dsimp [c]
      have hcne := hc.ne'
      dsimp [c] at hcne ⊢
      field_simp [hcne]
      ring
    rw [hceq]
    have hbound : d * S / c ≤ 2 * d * (S + 1) := by
      calc
        _ ≤ d * S / (1 / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg hd.le hS) (by norm_num) hc_half
        _ = 2 * d * S := by ring
        _ ≤ 2 * d * (S + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
    refine hbound.trans ?_
    have hde : 2 * d * (S + 1) ≤ ε / 2 := by
      calc
        _ ≤ 2 * (ε / (4 * (S + 1))) * (S + 1) := by gcongr
        _ = ε / 2 := by field_simp; ring
    exact hde
  obtain ⟨NL, hNL⟩ := (Metric.tendsto_atTop.mp hL (ε / 2) (by positivity))
  obtain ⟨NU, hNU⟩ := (Metric.tendsto_atTop.mp hU (ε / 2) (by positivity))
  refine ⟨max NL NU, fun n hn => ?_⟩
  have hnL := hNL n (le_trans (le_max_left _ _) hn)
  have hnU := hNU n (le_trans (le_max_right _ _) hn)
  have hle : weight n * (μ.prod ν).real (lowerEvent n) ≤
      weight n * ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal := by
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact measureReal_mono (lower_subset_sum n)
  have hup : weight n * ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal ≤
      weight n * (tail μ ⌊c * n⌋₊ + tail ν ⌊c * n⌋₊ +
      tail μ ⌊(1 - c) * n⌋₊ * tail ν ⌊(1 - c) * n⌋₊) := by
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact (measureReal_mono (upper_subset c hc hc₁ n)).trans (upper_measure_le μ ν c n)
  rw [Real.dist_eq] at hnL hnU ⊢
  have hLn := abs_lt.mp hnL
  have hUn := abs_lt.mp hnU
  apply abs_lt.mpr
  dsimp [S] at hexcess
  constructor <;> linarith [hLn.1, hLn.2, hUn.1, hUn.2, hle, hup, hexcess]

private theorem tendsto_fin_pi_sum_tail {n : ℕ} (μ : Fin n → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : Fin n → ℝ)
    (htail : ∀ i, Tendsto (fun m : ℕ => weight m * tail (μ i) m) atTop (𝓝 (κ i))) :
    Tendsto (fun m : ℕ => weight m *
      (Measure.pi μ {z | (m : ℝ≥0∞) < ∑ i, z i}).toReal) atTop (𝓝 (∑ i, κ i)) := by
  induction n with
  | zero =>
      apply Tendsto.congr' ?_ (tendsto_const_nhds (x := (0 : ℝ)))
      filter_upwards [eventually_gt_atTop 0] with m hm
      have hset : {z : Fin 0 → ℝ≥0∞ | (m : ℝ≥0∞) < ∑ i, z i} = ∅ := by
        ext z
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge (by exact_mod_cast (Nat.zero_le m))
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ≥0∞) 0
      let R := Measure.pi (fun i : Fin n => μ i.succ)
      let T : (Fin n → ℝ≥0∞) → ℝ≥0∞ := fun z => ∑ i, z i
      let Q := R.map T
      have hrest := ih (fun i : Fin n => μ i.succ) (fun i => hfin i.succ)
        (fun i => κ i.succ) (fun i => htail i.succ)
      have hT : Measurable T := by fun_prop
      have hrest' : Tendsto (fun m : ℕ => weight m * tail Q m)
          atTop (𝓝 (∑ i : Fin n, κ i.succ)) := by
        apply Tendsto.congr' ?_ hrest
        filter_upwards with m
        simp only [tail, Q]
        rw [Measure.map_apply hT (s := {z : ℝ≥0∞ | (m : ℝ≥0∞) < z})
          (measurableSet_lt measurable_const measurable_id)]
        rfl
      let _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
      have hQfin : ∀ᵐ z ∂Q, z ≠ ⊤ := by
        apply (ae_map_iff hT.aemeasurable
          (measurableSet_singleton (⊤ : ℝ≥0∞)).compl).mpr
        exact ae_pi_ne_top (fun i : Fin n => μ i.succ) (fun i => hfin i.succ)
      have hp := tendsto_weight_mul_prod_add_tail (μ 0) Q (htail 0) hrest' (hfin 0) hQfin
      have hprod : (μ 0).prod Q = ((μ 0).prod R).map (fun z => (z.1, T z.2)) := by
        dsimp [Q]
        calc
          _ = ((μ 0).map id).prod (R.map T) := by rw [Measure.map_id]
          _ = _ := Measure.map_prod_map (μ 0) R measurable_id hT
          _ = _ := rfl
      have hset (m : ℕ) : MeasurableSet {z : ℝ≥0∞ × ℝ≥0∞ |
          (m : ℝ≥0∞) < z.1 + z.2} :=
        measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
      simp_rw [hprod] at hp
      have hmapprod : Measurable (fun z : ℝ≥0∞ × (Fin n → ℝ≥0∞) =>
          (z.1, T z.2)) :=
        measurable_fst.prodMk (hT.comp measurable_snd)
      simp_rw [Measure.map_apply hmapprod (hset _)] at hp
      have hmap : Measure.map e (Measure.pi μ) =
          (μ 0).prod (Measure.pi (fun i : Fin n => μ i.succ)) := by
        simpa only [Fin.zero_succAbove] using (measurePreserving_piFinSuccAbove μ 0).map_eq
      apply Tendsto.congr' ?_ (by simpa [Fin.sum_univ_succ] using hp)
      filter_upwards with m
      dsimp [R, T]
      rw [← hmap, Measure.map_apply e.measurable]
      · congr 3
        ext z
        simp [e, Fin.sum_univ_succ]
        have ht : (∑ x : Fin n, Fin.tail z x) = ∑ i : Fin n, z i.succ := by
          apply Finset.sum_congr rfl
          intro (i : Fin n) _
          rfl
        rw [ht]
      · exact measurableSet_lt measurable_const (by fun_prop)

private theorem tendsto_pi_sum_tail {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : ι → ℝ)
    (htail : ∀ i, Tendsto (fun m : ℕ => weight m * tail (μ i) m) atTop (𝓝 (κ i))) :
    Tendsto (fun m : ℕ => weight m *
      (Measure.pi μ {z | (m : ℝ≥0∞) < ∑ i, z i}).toReal) atTop (𝓝 (∑ i, κ i)) := by
  let e := Fintype.equivFin ι
  let ν : Fin (Fintype.card ι) → Measure ℝ≥0∞ := fun j => μ (e.symm j)
  have h := tendsto_fin_pi_sum_tail ν (fun j => hfin (e.symm j))
    (fun j => κ (e.symm j)) (fun j => htail (e.symm j))
  have hmap := (measurePreserving_piCongrLeft μ e.symm).map_eq
  apply Tendsto.congr' ?_ (by simpa [e, ν, Equiv.sum_comp] using h)
  filter_upwards with m
  rw [← hmap, Measure.map_apply (MeasurableEquiv.piCongrLeft _ e.symm).measurable]
  · congr 3
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hs : (∑ i : ι, (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ≥0∞) e.symm) z i) =
        ∑ j : Fin (Fintype.card ι), z j := by
      apply Fintype.sum_equiv e
      intro i
      simpa using (MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : ι => ℝ≥0∞) e.symm z (e i))
    change (m : ℝ≥0∞) < ∑ j : Fin (Fintype.card ι), z j ↔ _
    rw [← hs]
  · exact measurableSet_lt measurable_const (by fun_prop)

end BGW.BranchingRandomWalk.RandomStartProgenyTail
