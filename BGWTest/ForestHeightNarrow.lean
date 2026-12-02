/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestHeight
public import BGW.Probability.TailMoments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Narrow checks for forest heights and common-tail moments

This file checks the finite-product Bernoulli maximum example for the common-tail moment theorem.
The construction and its supporting lemmas are private to this consumer.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory
open scoped BoundedContinuousFunction

/-- The law of `k` independent natural-valued samples, using a finite product. -/
private noncomputable def finiteIIDLaw (q : PMF ℕ) (k : ℕ) :
    ProbabilityMeasure (Fin k → ℕ) :=
  ⟨Measure.pi (fun _ : Fin k => q.toMeasure), inferInstance⟩

/-- Maximum of `k` natural-valued samples; the empty maximum is zero. -/
private def finiteMax (k : ℕ) (ω : Fin k → ℕ) : ℕ :=
  Finset.univ.sup ω

/-- The finite-sample maximum is measurable, including when `k = 0`. -/
private theorem measurable_finiteMax (k : ℕ) : Measurable (finiteMax k) := by
  classical
  change Measurable fun ω => (Finset.univ : Finset (Fin k)).sup ω
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [Finset.sup_insert, hi] using (measurable_pi_apply i).max ih

/-- The empty maximum has the stipulated value zero. -/
private theorem finiteMax_zero (ω : Fin 0 → ℕ) : finiteMax 0 ω = 0 := by
  rfl

/-- The law on `ℝ` of the maximum of `k` independent natural-valued samples. -/
private noncomputable def finiteMaxLaw (q : PMF ℕ) (k : ℕ) : ProbabilityMeasure ℝ :=
  (finiteIIDLaw q k).map (fun ω => (finiteMax k ω : ℝ))

/-- A Boolean Bernoulli law represented on `{0,1} ⊂ ℕ`, with mass `p` at one. -/
private noncomputable def bernoulliNat (p : ℝ≥0) (hp : p ≤ 1) : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b 1 0)

/-- The real-valued law of the maximum of `k` independent `{0,1}` Bernoulli samples. -/
private noncomputable def bernoulliMaxLaw (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    ProbabilityMeasure ℝ :=
  finiteMaxLaw (bernoulliNat p hp) k

private theorem bernoulliNat_zero (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliNat p hp 0 = 1 - p := by
  simp [bernoulliNat, PMF.map_apply]

private theorem bernoulliNat_one (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliNat p hp 1 = p := by
  simp [bernoulliNat, PMF.map_apply]

private theorem bernoulli_support (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliNat p hp).toMeasure {n | n ≤ 1} = 1 := by
  apply ((bernoulliNat p hp).toMeasure_apply_eq_one_iff (by measurability)).mpr
  intro n hn
  rw [bernoulliNat, PMF.mem_support_map_iff] at hn
  obtain ⟨b, _, rfl⟩ := hn
  cases b <;> simp

private theorem bernoulli_ae_le_one (p : ℝ≥0) (hp : p ≤ 1) :
    ∀ᵐ n ∂(bernoulliNat p hp).toMeasure, n ≤ 1 := by
  rw [ae_iff]
  have hset : {n | ¬n ≤ 1} = {n | n ≤ 1}ᶜ := by ext; simp
  rw [hset, measure_compl (by measurability) (measure_ne_top _ _)]
  simp [bernoulli_support p hp]

private theorem finiteMax_ae_le_one (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    ∀ᵐ ω ∂(finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ)),
      finiteMax k ω ≤ 1 := by
  have h := Measure.ae_le_pi (μ := fun _ : Fin k => (bernoulliNat p hp).toMeasure)
    (fun _ => bernoulli_ae_le_one p hp)
  filter_upwards [h] with ω hω
  exact Finset.sup_le fun i _ => hω i

/-- The Bernoulli maximum satisfies the explicit strict-tail majorant used in the layer-cake
integral. -/
private theorem bernoulliMax_tail (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ)
    (t : ℝ) (_ht : 0 ≤ t) :
    (bernoulliMaxLaw p hp k : Measure ℝ) {x | t < |x|} ≤
      if t < 1 then 1 else 0 := by
  by_cases ht1 : t < 1
  · simpa [ht1] using (prob_le_one :
      (bernoulliMaxLaw p hp k : Measure ℝ) {x | t < |x|} ≤ 1)
  · simp only [ht1, ↓reduceIte]
    have hcast : Measurable (fun n : ℕ => (n : ℝ)) := by fun_prop
    have hm : Measurable (fun ω => (finiteMax k ω : ℝ)) :=
      hcast.comp (measurable_finiteMax k)
    rw [bernoulliMaxLaw, finiteMaxLaw]
    change (Measure.map (fun ω => (finiteMax k ω : ℝ))
      (finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ))) {x | t < |x|} ≤ 0
    rw [Measure.map_apply hm (by measurability)]
    have heq : {ω | t < |(finiteMax k ω : ℝ)|} =ᵐ[
      (finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ))] ∅ := by
      filter_upwards [finiteMax_ae_le_one p hp k] with ω hω
      have hreal : (finiteMax k ω : ℝ) ≤ 1 := by exact_mod_cast hω
      have habs : |(finiteMax k ω : ℝ)| ≤ 1 := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact hreal
      simp only [Set.mem_empty_iff_false]
      exact eq_false (not_lt_of_ge (habs.trans (le_of_not_gt ht1)))
    change (finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ))
      {ω | t < |(finiteMax k ω : ℝ)|} ≤ 0
    rw [measure_congr heq, measure_empty]

private theorem finiteMax_zero_event (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    (finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ)) {ω | finiteMax k ω = 0} =
      (1 - (p : ℝ≥0∞)) ^ k := by
  have heq : {ω | finiteMax k ω = 0} = Set.univ.pi (fun _ => {0}) := by
    ext ω
    simp [finiteMax]
  change (Measure.pi (fun _ : Fin k => (bernoulliNat p hp).toMeasure)) _ = _
  rw [heq, Measure.pi_pi]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0), bernoulliNat_zero]
  simp

private theorem bernoulliMax_bad_mass (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    (finiteIIDLaw (bernoulliNat p hp) k : Measure (Fin k → ℕ))
      {ω | (finiteMax k ω : ℝ) ≠ 1} = (1 - (p : ℝ≥0∞)) ^ k := by
  rw [← finiteMax_zero_event p hp k]
  apply measure_congr
  filter_upwards [finiteMax_ae_le_one p hp k] with ω hω
  have hreal : (finiteMax k ω : ℝ) ≤ 1 := by exact_mod_cast hω
  by_cases hz : finiteMax k ω = 0
  · simp [hz]
  · have hone : 1 ≤ finiteMax k ω := Nat.one_le_iff_ne_zero.mpr hz
    have heq : finiteMax k ω = 1 := le_antisymm hω hone
    simp [heq]

/-- If sampling has positive success probability and the sample size diverges, the real pushed
maximum laws converge weakly to the Dirac law at one. -/
private theorem bernoulliMax_weak_tendsto
    (p : ℝ≥0) (hp : p ≤ 1) (hp0 : 0 < p)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => bernoulliMaxLaw p hp (k n)) atTop
      (𝓝 (MeasureTheory.diracProba 1)) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro f
  have hpE : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
  have hp0real : 0 < (p : ℝ≥0∞).toReal :=
    ENNReal.toReal_pos (by exact_mod_cast hp0.ne') (by finiteness)
  have hp1real : (p : ℝ≥0∞).toReal ≤ 1 :=
    (ENNReal.toReal_le_toReal (by finiteness) ENNReal.one_ne_top).2 hpE
  have hprod : Tendsto (fun n => (k n : ℝ) * (p : ℝ≥0∞).toReal) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hk).atTop_mul_const hp0real
  have hpow := tendsto_one_sub_pow_of_mul_tendsto_atTop
    (q := fun _ => (p : ℝ≥0∞).toReal) (k := k) (fun _ => hp1real) hprod
  have hpow0 : Tendsto (fun n => ((1 - (p : ℝ≥0∞)) ^ k n).toReal) atTop (𝓝 0) := by
    simpa [ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hpE ENNReal.one_ne_top] using hpow
  have hm (j : ℕ) : Measurable (fun ω => (finiteMax j ω : ℝ)) := by
    have hcast : Measurable (fun n : ℕ => (n : ℝ)) := by fun_prop
    exact hcast.comp (measurable_finiteMax j)
  let a : ℕ → ℝ := fun n => ∫ ω, f (finiteMax (k n) ω : ℝ)
    ∂(finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ))
  have ha_sub (n : ℕ) : a n - f 1 =
      ∫ ω, f (finiteMax (k n) ω : ℝ) - f 1
        ∂(finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)) := by
    have hint : Integrable (fun ω => f (finiteMax (k n) ω : ℝ) - f 1)
        (finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)) := by
      apply Integrable.of_bound ((f.continuous.measurable.comp (hm (k n))).sub
        measurable_const).aestronglyMeasurable (2 * ‖f‖)
      apply Eventually.of_forall
      intro ω
      exact (BoundedContinuousFunction.dist_le_two_norm' f.norm_coe_le_norm _ _).trans_eq (by rfl)
    have hmint : Integrable (fun ω => f (finiteMax (k n) ω : ℝ))
        (finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)) := by
      apply Integrable.of_bound (f.continuous.measurable.comp (hm (k n))).aestronglyMeasurable
        ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    have hsub := integral_sub hmint (integrable_const (f 1))
    dsimp [a]
    rw [hsub]
    simp
  have ha_bound (n : ℕ) : |a n - f 1| ≤
      2 * ‖f‖ * ((1 - (p : ℝ≥0∞)) ^ k n).toReal := by
    rw [ha_sub]
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hmono := integral_mono_of_nonneg
      (μ := (finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)))
      (f := fun ω => ‖f (finiteMax (k n) ω : ℝ) - f 1‖)
      (g := fun ω => 2 * ‖f‖ * {ω | (finiteMax (k n) ω : ℝ) ≠ 1}.indicator 1 ω)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · apply hmono.trans_eq
      rw [integral_const_mul, integral_indicator_one (by measurability)]
      change 2 * ‖f‖ *
        (finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)).real
          {ω | (finiteMax (k n) ω : ℝ) ≠ 1} = _
      rw [show (finiteIIDLaw (bernoulliNat p hp) (k n) : Measure (Fin (k n) → ℕ)).real
        {ω | (finiteMax (k n) ω : ℝ) ≠ 1} =
        (((1 - (p : ℝ≥0∞)) ^ k n).toReal) by
          rw [Measure.real, bernoulliMax_bad_mass]]
    · apply Integrable.const_mul _ _
      exact (integrable_const (1 : ℝ)).indicator (by measurability)
    · apply Eventually.of_forall
      intro ω
      dsimp only
      by_cases hω : (finiteMax (k n) ω : ℝ) = 1
      · have hnat : finiteMax (k n) ω = 1 := by exact_mod_cast hω
        simp [hnat]
      · rw [Set.indicator_of_mem hω]
        simpa [Real.dist_eq] using BoundedContinuousFunction.dist_le_two_norm'
          f.norm_coe_le_norm (finiteMax (k n) ω : ℝ) 1
  have hnorm0 : Tendsto (fun n => |a n - f 1|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall ha_bound)
    simpa using hpow0.const_mul (2 * ‖f‖)
  have ha : Tendsto a atTop (𝓝 (f 1)) := by
    have hd : Tendsto (fun n => a n - f 1) atTop (𝓝 0) := by
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using hnorm0)
    simpa using hd.const_add (f 1)
  have hmap (n : ℕ) : a n = ∫ x, f x ∂(bernoulliMaxLaw p hp (k n) : Measure ℝ) := by
    dsimp [a]
    rw [bernoulliMaxLaw, finiteMaxLaw]
    exact (integral_map (hm (k n)).aemeasurable
      f.continuous.measurable.aestronglyMeasurable).symm
  simp only [MeasureTheory.diracProba, ProbabilityMeasure.coe_mk, integral_dirac]
  exact ha.congr' (Eventually.of_forall hmap)

/-- Every positive integer absolute moment of an increasingly large Bernoulli maximum with
positive success probability tends to one, by application of
`tendsto_integral_abs_pow_of_common_tail`. -/
private theorem bernoulli_nat_max_moment_tendsto
    (p : ℝ≥0) (hp : p ≤ 1) (hp0 : 0 < p)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n => ∫ x, |x| ^ r ∂(bernoulliMaxLaw p hp (k n) : Measure ℝ))
      atTop (𝓝 1) := by
  let G : ℝ → ℝ≥0∞ := fun t => if t < 1 then 1 else 0
  have hGmeas : AEMeasurable G (volume.restrict (Set.Ioi 0)) := by
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aemeasurable
  have hG : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((r : ℝ) - 1)) * G t < ∞ := by
    have hle :
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((r : ℝ) - 1)) * G t) ≤ 1 := by
      calc
        (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ ((r : ℝ) - 1)) * G t) =
            ∫⁻ t, (Set.Ioi 0).indicator
              (fun t => ENNReal.ofReal (t ^ ((r : ℝ) - 1)) * G t) t :=
          (lintegral_indicator measurableSet_Ioi _).symm
        _ ≤ ∫⁻ t, (Set.Ioc (0 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht0 : 0 < t
          · by_cases ht1 : t < 1
            · have htmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
              simp only [Set.indicator_apply, Set.mem_Ioi, ht0, htmem, ↓reduceIte]
              simp only [G, ht1, ↓reduceIte, mul_one]
              rw [← ENNReal.ofReal_one]
              apply ENNReal.ofReal_le_ofReal
              exact Real.rpow_le_one ht0.le ht1.le (sub_nonneg.mpr (by exact_mod_cast hr))
            · simp [Set.indicator_apply, ht0, G, ht1]
          · simp [ht0]
        _ = 1 := by rw [lintegral_indicator measurableSet_Ioc]; simp
    exact lt_of_le_of_lt hle ENNReal.one_lt_top
  have hweak : Tendsto (fun n => (bernoulliMaxLaw p hp (k n)).map (fun x => x)) atTop
      (𝓝 ((MeasureTheory.diracProba 1).map (fun x => x))) := by
    have hmap (μ : ProbabilityMeasure ℝ) : μ.map (fun x => x) = μ := by
      apply Subtype.ext
      exact Measure.map_id
    simpa only [hmap] using bernoulliMax_weak_tendsto p hp hp0 k hk
  have h := tendsto_integral_abs_pow_of_common_tail
    (fun n => bernoulliMaxLaw p hp (k n)) (MeasureTheory.diracProba 1)
    (fun _ x => x) (fun x => x) (fun _ => measurable_id) measurable_id hweak r hr G hGmeas
    (fun n t ht => bernoulliMax_tail p hp (k n) t ht) hG
  simpa [MeasureTheory.diracProba, ProbabilityMeasure.coe_mk, integral_dirac] using h.2.2

/-- Concrete half-success Bernoulli maximum test example. -/
example (r : ℕ) (hr : 0 < r) :
    Tendsto
      (fun n => ∫ x, |x| ^ r
        ∂(bernoulliMaxLaw (1 / 2 : ℝ≥0) (by norm_num) n : Measure ℝ)) atTop (𝓝 1) := by
  exact bernoulli_nat_max_moment_tendsto (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
    id tendsto_id r hr

/-- Empty-maximum test example. -/
example (ω : Fin 0 → ℕ) : finiteMax 0 ω = 0 := finiteMax_zero ω

end BGW.Probability

namespace BGW.LocallyFinite

open MeasureTheory

/-- The leaf has height zero. -/
theorem treeHeight_leaf : PlaneTree.leaf.treeHeight = 0 := by
  simp [PlaneTree.treeHeight_eq_vertices_sup]

/-- The unary chain with two vertices has height one. -/
theorem treeHeight_unary_chain :
    (PlaneTree.node [PlaneTree.leaf]).treeHeight = 1 := by
  simp [PlaneTree.treeHeight_eq_vertices_sup]

/-- The three-leaf star has height one. -/
theorem treeHeight_star :
    (PlaneTree.node [PlaneTree.leaf, PlaneTree.leaf, PlaneTree.leaf]).treeHeight = 1 := by
  simp [PlaneTree.treeHeight_eq_vertices_sup]

/-- An empty forest lies below every height threshold. -/
example (n : ℕ) : forestBelow 0 n = Set.univ := forestBelow_zero_components n

/-- A nonempty forest cannot lie below threshold zero. -/
example {k : ℕ} (hk : 0 < k) : forestBelow k 0 = ∅ := forestBelow_zero_threshold hk

/-- The height tail at threshold zero is one. -/
example (μ : Measure ℕ) [IsProbabilityMeasure μ] : heightTail μ 0 = 1 := heightTail_zero μ

/-- The embedded leaf is extinct by generation one, but not by generation zero. -/
example : PlaneTree.leaf.toLocallyFinite ∈ extinctBy 1 ∧
    PlaneTree.leaf.toLocallyFinite ∉ extinctBy 0 := by
  constructor
  · exact (toLocallyFinite_mem_extinctBy_iff PlaneTree.leaf 1).2 (by simp [treeHeight_leaf])
  · intro h
    have := (toLocallyFinite_mem_extinctBy_iff PlaneTree.leaf 0).1 h
    simp [treeHeight_leaf] at this

end BGW.LocallyFinite
