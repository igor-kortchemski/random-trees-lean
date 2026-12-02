/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.RandomStartProgenyTail
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Power-normalized finite sums of heavy-tailed counts

Implementation helpers for subcritical chase--escape tails.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux


variable {α : ℝ} (hα : 1 < α)

private def weight (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ α

include hα in
private theorem weight_top : Tendsto (weight α) atTop atTop := by
  exact (tendsto_rpow_atTop (by linarith : 0 < α)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))

include hα in
private theorem weight_eventually_pos : ∀ᶠ n in atTop, 0 < weight α n :=
  weight_top hα |>.eventually_gt_atTop 0

omit hα in
private theorem weight_equivalent {q : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n)) :
    Tendsto (fun n : ℕ => weight α (q n) / weight α n) atTop (𝓝 (c ^ α)) := by
  have hratio : Tendsto (fun n : ℕ => (q n : ℝ) / n) atTop (𝓝 c) := by
    have h := isEquivalent_iff_tendsto_one (v := fun n : ℕ => c * (n : ℝ))
      (by filter_upwards [eventually_gt_atTop 0] with n hn
          positivity) |>.mp hq
    have h' := h.const_mul c
    apply Tendsto.congr' ?_ (by simpa using h')
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
  have hpow := (Real.continuousAt_rpow_const c α (Or.inl hc.ne')).tendsto.comp hratio
  apply Tendsto.congr' ?_ (by simpa using hpow)
  filter_upwards [eventually_gt_atTop 0,
    (hq.symm.tendsto_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).eventually
      (eventually_gt_atTop 0)] with n hn hqn
  have hn0 : (0 : ℝ) < n := by positivity
  have hqn0 : (0 : ℝ) < q n := by exact_mod_cast hqn
  change ((q n : ℝ) / (n : ℝ)) ^ α = _
  rw [Real.div_rpow hqn0.le hn0.le]
  rfl

include hα in
private theorem tendsto_tail_zero_of_normalized
    (μ : Measure ℝ≥0∞) {κ : ℝ}
    (htail : Tendsto (fun n : ℕ => weight α n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => (μ {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (weight α n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (weight_top hα)
  have hprod := htail.mul hinv
  have hprod' : Tendsto (fun n => (weight α n * (μ {z | (n : ℝ≥0∞) < z}).toReal) *
      (weight α n)⁻¹) atTop (𝓝 0) := by simpa using hprod
  refine Tendsto.congr' ?_ hprod'
  filter_upwards [weight_eventually_pos hα] with n hn
  field_simp [hn.ne']

include hα in
private theorem tendsto_weight_mul_tail_rescaled {q : ℕ → ℕ} {c κ : ℝ}
    (μ : Measure ℝ≥0∞) (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n))
    (hqtop : Tendsto q atTop atTop)
    (htail : Tendsto (fun n : ℕ => weight α n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => weight α n * (μ {z | (q n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 ((c ^ α)⁻¹ * κ)) := by
  have hratio := weight_equivalent (α := α) hc hq
  have hscaled := (htail.comp hqtop)
  have hinv := hratio.inv₀ (Real.rpow_pos_of_pos hc α).ne'
  have hprod := hinv.mul hscaled
  simp only [Function.comp_def] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [(hqtop.eventually (weight_eventually_pos hα)),
      weight_eventually_pos hα] with n hqn hn
  field_simp [hqn.ne', hn.ne']

include hα in
private theorem tendsto_weight_mul_tail_mul_tail_rescaled {q : ℕ → ℕ} {c κ₁ κ₂ : ℝ}
    (μ ν : Measure ℝ≥0∞) (hc : 0 < c)
    (hq : (fun n : ℕ => (q n : ℝ)) ~[atTop] (fun n : ℕ => c * n))
    (hqtop : Tendsto q atTop atTop)
    (h₁ : Tendsto (fun n : ℕ => weight α n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n : ℕ => weight α n * (ν {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ₂)) :
    Tendsto (fun n : ℕ => weight α n * ((μ {z | (q n : ℝ≥0∞) < z}).toReal *
      (ν {z | (q n : ℝ≥0∞) < z}).toReal)) atTop (𝓝 0) := by
  have hratio := weight_equivalent (α := α) hc hq
  have hscaled := h₁.comp hqtop
  simp only [Function.comp_def] at hscaled
  have hzero := (tendsto_tail_zero_of_normalized hα ν h₂).comp hqtop
  have hlim := ((hratio.inv₀ (Real.rpow_pos_of_pos hc α).ne').mul hscaled).mul hzero
  simp only [Function.comp_def, inv_div] at hlim
  have heq : (fun n => (weight α n / weight α (q n)) *
      (weight α (q n) * (μ {z | (q n : ℝ≥0∞) < z}).toReal) *
        (ν {z | (q n : ℝ≥0∞) < z}).toReal) =ᶠ[atTop]
      (fun n => weight α n * ((μ {z | (q n : ℝ≥0∞) < z}).toReal *
        (ν {z | (q n : ℝ≥0∞) < z}).toReal)) := by
    filter_upwards [(hqtop.eventually (weight_eventually_pos hα)),
      weight_eventually_pos hα] with n hqn hn
    field_simp [hqn.ne', hn.ne']
  have hfinal := hlim.congr' heq
  simpa only [mul_zero] using hfinal

include hα in
private theorem tendsto_weight_mul_add_const_tail (a : ℕ) (μ : Measure ℝ≥0∞) {κ : ℝ}
    (htail : Tendsto (fun n : ℕ => weight α n * (μ {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 κ)) :
    Tendsto (fun n : ℕ => weight α n *
      (μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z}).toReal) atTop (𝓝 κ) := by
  have hratio : Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop (a + 1)] with n hn
    have ha : a ≤ n := by omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [Nat.cast_sub ha]
    field_simp
  have hq : (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (1 : ℝ) * n) := by
    apply Asymptotics.isEquivalent_of_tendsto_one
    change Tendsto (fun n : ℕ => ((n - a : ℕ) : ℝ) / (1 * (n : ℝ))) atTop (𝓝 1)
    simpa only [one_mul] using hratio
  have hshift := tendsto_weight_mul_tail_rescaled hα μ zero_lt_one hq
    (tendsto_sub_atTop_nat a) htail
  apply Tendsto.congr' ?_ (by simpa using hshift)
  filter_upwards [eventually_ge_atTop a] with n hn
  have hset : {z : ℝ≥0∞ | (n : ℝ≥0∞) - (a : ℝ≥0∞) < z} =
      {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z} := by
    have hrep : (n : ℝ≥0∞) - (a : ℝ≥0∞) + (a : ℝ≥0∞) = n := by
      rw [tsub_add_cancel_of_le]
      exact_mod_cast hn
    ext z
    change (n : ℝ≥0∞) - (a : ℝ≥0∞) < z ↔ (n : ℝ≥0∞) < (a : ℝ≥0∞) + z
    constructor
    · intro h
      have h' : (n : ℝ≥0∞) - (a : ℝ≥0∞) + a < z + a :=
        (ENNReal.add_lt_add_iff_right (ENNReal.natCast_ne_top a)).mpr h
      rw [hrep] at h'
      simpa [add_comm] using h'
    · intro h
      apply (ENNReal.add_lt_add_iff_right (ENNReal.natCast_ne_top a)).mp
      rw [hrep]
      simpa [add_comm] using h
  rw [hset]

private theorem floor_linear_equivalent {c : ℝ} (hc : 0 < c) :
    (fun n : ℕ => (⌊c * (n : ℝ)⌋₊ : ℝ)) ~[atTop] (fun n : ℕ => c * n) := by
  have htop : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  exact Asymptotics.isEquivalent_nat_floor.comp_tendsto htop

private theorem tendsto_natFloor_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)


private theorem nat_sub_equivalent (a : ℕ) :
    (fun n : ℕ => ((n - a : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => 1 - (a : ℝ) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop (a + 1)] with n hn
  have ha : a ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change 1 - (a : ℝ) / n = ((n - a : ℕ) : ℝ) / n
  rw [Nat.cast_sub ha]
  field_simp

omit hα in
private theorem weight_ratio_sub_div (a K : ℕ) (hK : 0 < K) :
    Tendsto (fun n : ℕ => weight α n / weight α ((n - a) / K))
      atTop (𝓝 ((K : ℝ) ^ α)) := by
  let c : ℝ := 1 / K
  have hc : 0 < c := by dsimp [c]; positivity
  have hsub := nat_sub_equivalent a
  have hq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => c * n) := by
    have hfloor : (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) :=
      (floor_linear_equivalent hc).comp_tendsto (tendsto_sub_atTop_nat a)
    have heq : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ)) := by
      filter_upwards with n
      rw [show c * ((n - a : ℕ) : ℝ) = ((n - a : ℕ) : ℝ) / K by dsimp [c]; ring]
      rw [Nat.floor_div_natCast, Nat.floor_natCast]
    have hfloor' : (fun n : ℕ => (((n - a) / K : ℕ) : ℝ)) ~[atTop]
        (fun n : ℕ => c * ((n - a : ℕ) : ℝ)) := by
      apply hfloor.congr'
      · filter_upwards [heq] with n hn
        change (⌊c * ((n - a : ℕ) : ℝ)⌋₊ : ℝ) - c * ((n - a : ℕ) : ℝ) =
          (((n - a) / K : ℕ) : ℝ) - c * ((n - a : ℕ) : ℝ)
        rw [hn]
      · exact EventuallyEq.rfl
    exact hfloor'.trans ((IsEquivalent.refl (u := fun _ : ℕ => c)).mul hsub)
  have hw := weight_equivalent (α := α) hc hq
  have hi := hw.inv₀ (Real.rpow_pos_of_pos hc α).ne'
  have hcform : (c ^ α)⁻¹ = (K : ℝ) ^ α := by
    rw [show c = (K : ℝ)⁻¹ by simp [c],
      Real.inv_rpow (by positivity : (0 : ℝ) ≤ K), inv_inv]
  rw [← hcform]
  simpa only [inv_div] using hi

omit hα in
private theorem exists_weight_ratio_sub_div_bound (a K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, weight α n / weight α ((n - a) / K) ≤ D := by
  obtain ⟨D, hD⟩ := (weight_ratio_sub_div a K hK).bddAbove_range
  have hnonneg (n : ℕ) : 0 ≤ weight α n / weight α ((n - a) / K) := by
    apply div_nonneg <;> dsimp [weight] <;> positivity
  exact ⟨D, (hnonneg 0).trans (hD ⟨0, rfl⟩), fun n => hD ⟨n, rfl⟩⟩

private theorem tendsto_tail_zero_of_finite (μ : Measure ℝ≥0∞) [IsFiniteMeasure μ]
    (hfin : ∀ᵐ z ∂μ, z ≠ ⊤) :
    Tendsto (fun n : ℕ => (μ {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 0) := by
  let s : ℕ → Set ℝ≥0∞ := fun n => {z | (n : ℝ≥0∞) < z}
  have hs (n : ℕ) : NullMeasurableSet (s n) μ :=
    (measurableSet_lt measurable_const measurable_id).nullMeasurableSet
  have hanti : Antitone s := by
    intro m n hmn z hz
    change (n : ℝ≥0∞) < z at hz
    change (m : ℝ≥0∞) < z
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hz
  have hinter : (⋂ n, s n) = {z | ¬z ≠ ⊤} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_not]
    constructor
    · intro hz
      by_contra hne
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
      exact (lt_asymm hn) (hz n)
    · intro hz n
      rw [hz]
      exact ENNReal.natCast_lt_top n
  have hm := tendsto_measure_iInter_atTop hs hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter, ae_iff.mp hfin] at hm
  have hr := ENNReal.tendsto_toReal ENNReal.zero_ne_top
  exact hr.comp hm

private theorem ae_pi_ne_top {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) :
    ∀ᵐ z ∂Measure.pi μ, (∑ i, z i) ≠ ⊤ := by
  have hi (i : ι) : ∀ᵐ z ∂Measure.pi μ, z i ≠ ⊤ :=
    (Measure.quasiMeasurePreserving_eval μ i).ae (hfin i)
  filter_upwards [ae_all_iff.mpr hi] with z hz
  exact ENNReal.sum_ne_top.mpr (fun i _ => hz i)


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

omit hα in
private theorem tendsto_lower (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {κ₁ κ₂ : ℝ}
    (h₁ : Tendsto (fun n => weight α n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight α n * tail ν n) atTop (𝓝 κ₂))
    (hfin₀ : ∀ᵐ z ∂μ, z ≠ ⊤) (hfin₁ : ∀ᵐ z ∂ν, z ≠ ⊤) :
    Tendsto (fun n => weight α n * (μ.prod ν).real (lowerEvent n))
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

include hα in
private theorem tendsto_upper (μ ν : Measure ℝ≥0∞) {κ₁ κ₂ c : ℝ} (hc : 0 < c)
    (hc₁ : c < 1)
    (h₁ : Tendsto (fun n => weight α n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight α n * tail ν n) atTop (𝓝 κ₂)) :
    Tendsto (fun n => weight α n * (tail μ ⌊c * n⌋₊ + tail ν ⌊c * n⌋₊ +
      tail μ ⌊(1 - c) * n⌋₊ * tail ν ⌊(1 - c) * n⌋₊))
      atTop (𝓝 ((c ^ α)⁻¹ * (κ₁ + κ₂))) := by
  have hq := floor_linear_equivalent hc
  have hqt := tendsto_natFloor_mul_atTop hc
  have hr := floor_linear_equivalent (sub_pos.mpr hc₁)
  have hrt := tendsto_natFloor_mul_atTop (sub_pos.mpr hc₁)
  have ht₁ := tendsto_weight_mul_tail_rescaled hα μ hc hq hqt h₁
  have ht₂ := tendsto_weight_mul_tail_rescaled hα ν hc hq hqt h₂
  have hcross :=
    tendsto_weight_mul_tail_mul_tail_rescaled hα μ ν (sub_pos.mpr hc₁) hr hrt h₁ h₂
  have hlim := (ht₁.add ht₂).add hcross
  convert hlim using 1
  · ext n
    dsimp [tail]
    ring
  · ring_nf

include hα in
private theorem tendsto_weight_mul_prod_add_tail
    (μ ν : Measure ℝ≥0∞) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ₁ κ₂ : ℝ}
    (h₁ : Tendsto (fun n => weight α n * tail μ n) atTop (𝓝 κ₁))
    (h₂ : Tendsto (fun n => weight α n * tail ν n) atTop (𝓝 κ₂))
    (hfin₀ : ∀ᵐ z ∂μ, z ≠ ⊤) (hfin₁ : ∀ᵐ z ∂ν, z ≠ ⊤) :
    Tendsto (fun n : ℕ => weight α n *
      ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal) atTop (𝓝 (κ₁ + κ₂)) := by
  have hw (n : ℕ) : 0 ≤ weight α n := by dsimp [weight]; positivity
  have hk₁ : 0 ≤ κ₁ := ge_of_tendsto h₁ (Eventually.of_forall fun n =>
    show (0 : ℝ) ≤ weight α n * tail μ n by
      exact mul_nonneg (hw n) ENNReal.toReal_nonneg)
  have hk₂ : 0 ≤ κ₂ := ge_of_tendsto h₂ (Eventually.of_forall fun n =>
    show (0 : ℝ) ≤ weight α n * tail ν n by
      exact mul_nonneg (hw n) ENNReal.toReal_nonneg)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let S := κ₁ + κ₂
  have hS : 0 ≤ S := add_nonneg hk₁ hk₂
  have hcont : ContinuousAt (fun c : ℝ => (c ^ α)⁻¹ * S) 1 := by
    apply ContinuousAt.mul _ continuousAt_const
    apply ContinuousAt.inv₀ _ (by norm_num)
    exact Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
  have ht : Tendsto (fun c : ℝ => (c ^ α)⁻¹ * S) (𝓝 1) (𝓝 S) := by
    simpa using hcont.tendsto
  let T : Set ℝ := Set.Ioo (1 / 2 : ℝ) 1
  have hclose : ∀ᶠ c : ℝ in 𝓝[T] 1, |(c ^ α)⁻¹ * S - S| < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp ht (ε / 2) (by positivity)).filter_mono
      (inf_le_left : 𝓝[T] (1 : ℝ) ≤ 𝓝 1)
    filter_upwards [h] with c hc
    simpa [Real.dist_eq] using hc
  have hne : (𝓝[T] (1 : ℝ)).NeBot := by
    dsimp [T]
    exact right_nhdsWithin_Ioo_neBot
      (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨c, hclosec, hcT⟩ :=
    @Filter.Eventually.exists ℝ _ (𝓝[T] (1 : ℝ)) hne
      (hclose.and self_mem_nhdsWithin)
  have hc_half : (1 / 2 : ℝ) ≤ c := hcT.1.le
  have hc₁ : c < 1 := hcT.2
  have hc : 0 < c := by linarith
  have hexcess : (c ^ α)⁻¹ * S - S ≤ ε / 2 := (le_abs_self _).trans hclosec.le
  have hU := tendsto_upper hα μ ν hc hc₁ h₁ h₂
  have hL := tendsto_lower μ ν h₁ h₂ hfin₀ hfin₁
  obtain ⟨NL, hNL⟩ := (Metric.tendsto_atTop.mp hL (ε / 2) (by positivity))
  obtain ⟨NU, hNU⟩ := (Metric.tendsto_atTop.mp hU (ε / 2) (by positivity))
  refine ⟨max NL NU, fun n hn => ?_⟩
  have hnL := hNL n (le_trans (le_max_left _ _) hn)
  have hnU := hNU n (le_trans (le_max_right _ _) hn)
  have hle : weight α n * (μ.prod ν).real (lowerEvent n) ≤
      weight α n * ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal := by
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact measureReal_mono (lower_subset_sum n)
  have hup : weight α n * ((μ.prod ν) {z | (n : ℝ≥0∞) < z.1 + z.2}).toReal ≤
      weight α n * (tail μ ⌊c * n⌋₊ + tail ν ⌊c * n⌋₊ +
      tail μ ⌊(1 - c) * n⌋₊ * tail ν ⌊(1 - c) * n⌋₊) := by
    apply mul_le_mul_of_nonneg_left _ (hw n)
    exact (measureReal_mono (upper_subset c hc hc₁ n)).trans (upper_measure_le μ ν c n)
  rw [Real.dist_eq] at hnL hnU ⊢
  have hLn := abs_lt.mp hnL
  have hUn := abs_lt.mp hnU
  apply abs_lt.mpr
  dsimp [S] at hexcess
  constructor <;> linarith [hLn.1, hLn.2, hUn.1, hUn.2, hle, hup, hexcess]

include hα in
private theorem tendsto_fin_pi_sum_tail {n : ℕ} (μ : Fin n → Measure ℝ≥0∞)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : Fin n → ℝ)
    (htail : ∀ i, Tendsto (fun m : ℕ => weight α m * tail (μ i) m) atTop (𝓝 (κ i))) :
    Tendsto (fun m : ℕ => weight α m *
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
      have hrest' : Tendsto (fun m : ℕ => weight α m * tail Q m)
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
      have hp := tendsto_weight_mul_prod_add_tail hα (μ 0) Q (htail 0) hrest' (hfin 0) hQfin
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

include hα in
private theorem tendsto_pi_sum_tail {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)]
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : ι → ℝ)
    (htail : ∀ i, Tendsto (fun m : ℕ => weight α m * tail (μ i) m) atTop (𝓝 (κ i))) :
    Tendsto (fun m : ℕ => weight α m *
      (Measure.pi μ {z | (m : ℝ≥0∞) < ∑ i, z i}).toReal) atTop (𝓝 (∑ i, κ i)) := by
  let e := Fintype.equivFin ι
  let ν : Fin (Fintype.card ι) → Measure ℝ≥0∞ := fun j => μ (e.symm j)
  have h := tendsto_fin_pi_sum_tail hα ν (fun j => hfin (e.symm j))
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



/-- A uniform bound for the power-normalization ratio at a deterministic subsequence. -/
theorem exists_rpow_ratio_sub_div_bound (α : ℝ) (a K : ℕ) (hK : 0 < K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
      (n : ℝ) ^ α / (((n - a) / K : ℕ) : ℝ) ^ α ≤ D :=
  exists_weight_ratio_sub_div_bound a K hK

/-- For independent almost-surely finite counts with power-normalized tail limits, a natural
offset plus their finite sum has the sum of the marginal limits. -/
theorem tendsto_rpow_mul_pi_add_sum_tail {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ≥0∞) [∀ i, IsProbabilityMeasure (μ i)] (α : ℝ) (hα : 1 < α)
    (hfin : ∀ i, ∀ᵐ z ∂μ i, z ≠ ⊤) (κ : ι → ℝ)
    (htail : ∀ i, Tendsto
      (fun n : ℕ => (n : ℝ) ^ α * (μ i {z | (n : ℝ≥0∞) < z}).toReal)
      atTop (𝓝 (κ i))) (a : ℕ) :
    Tendsto
      (fun n : ℕ => (n : ℝ) ^ α *
        (Measure.pi μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i}).toReal)
      atTop (𝓝 (∑ i, κ i)) := by
  have ht (i : ι) : Tendsto (fun n : ℕ => weight α n *
      (μ i {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 (κ i)) := by
    simpa only [weight] using htail i
  have hzero := tendsto_pi_sum_tail hα μ hfin κ ht
  let S := (Measure.pi μ).map (fun z => ∑ i, z i)
  have hsum : Measurable (fun z : (ι → ℝ≥0∞) => ∑ i, z i) := by fun_prop
  have hmap (n : ℕ) : S {z | (n : ℝ≥0∞) < z} =
      Measure.pi μ {z | (n : ℝ≥0∞) < ∑ i, z i} := by
    exact Measure.map_apply (μ := Measure.pi μ) hsum (by measurability)
  have hzero' : Tendsto (fun n : ℕ => weight α n *
      (S {z | (n : ℝ≥0∞) < z}).toReal) atTop (𝓝 (∑ i, κ i)) := by
    apply Tendsto.congr' ?_ hzero
    filter_upwards with n
    exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) ^ α * p.toReal) (hmap n).symm
  have hmap_shift (n : ℕ) : S {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + z} =
      Measure.pi μ {z | (n : ℝ≥0∞) < (a : ℝ≥0∞) + ∑ i, z i} := by
    exact Measure.map_apply (μ := Measure.pi μ) hsum (by measurability)
  have hshift := tendsto_weight_mul_add_const_tail hα a S hzero'
  apply Tendsto.congr' ?_ (by simpa only [weight] using hshift)
  filter_upwards with n
  exact congrArg (fun p : ℝ≥0∞ => (n : ℝ) ^ α * p.toReal) (hmap_shift n)

end BGW.BranchingRandomWalk.SubcriticalChaseEscapeAux
