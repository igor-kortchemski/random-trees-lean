/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExactContourAperiodic

/-!
# Narrow checks for aperiodic exact-contour limits

Finite-support critical laws test the all-large-size aperiodic wrappers, their arbitrary
attracted-norming companions, and preservation of the subsequence interface for a periodic law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
open BGW.StableTrees

namespace BGW.StableTrees.ExactContour

open BGW.StableTrees.DiscreteForest

/-- The critical finite-variance law with masses `1/4, 1/2, 1/4` on `{0,1,2}`. This is private
test data, not a proposed public definition. -/
private noncomputable def critical012Law : PMF ℕ :=
  PMF.ofFinset
    (fun n => if n = 0 then (1 / 4 : ℝ≥0∞) else if n = 1 then (1 / 2 : ℝ≥0∞) else
      if n = 2 then (1 / 4 : ℝ≥0∞) else 0)
    {0, 1, 2} (by
      norm_num
      have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 := by
        rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
        norm_num
      rw [h4]
      calc
        (2 : ℝ≥0∞)⁻¹ / 2 + ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ / 2) =
            ((2 : ℝ≥0∞)⁻¹ / 2 + (2 : ℝ≥0∞)⁻¹ / 2) + (2 : ℝ≥0∞)⁻¹ := by
              ac_rfl
        _ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.add_halves]
        _ = 1 := ENNReal.inv_two_add_inv_two)
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rcases ha with ⟨ha0, ha1, ha2⟩
      simp [ha0, ha1, ha2])

/-- The concrete `{0,1,2}` offspring law supplies the stable-domain and aperiodicity data used by
the consumer examples below. (F; aperiodic test test) -/
private lemma critical012_isCritical : IsCritical critical012Law := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 1, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb1 : b ≠ 1 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [critical012Law, hb0, hb1, hb2])]
  norm_num [critical012Law]
  have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 := by
    rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have h2 : (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [h4, div_eq_mul_inv, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    simp
  rw [h2]
  exact ENNReal.inv_two_add_inv_two

private lemma critical012_nondegenerate : critical012Law 1 ≠ 1 := by
  norm_num [critical012Law]

private lemma critical012_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 critical012Law.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := critical012Law)] with n hn
  have hn2 : n ≤ 2 := by
    by_contra hle
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    exact hn (by simp [critical012Law, hn0, hn1, hn2])
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast hn2

private lemma critical012_aperiodic : Attraction.Aperiodic critical012Law := by
  have hμ1 : critical012Law 1 ≠ 0 := by norm_num [critical012Law]
  rw [Attraction.Aperiodic, eq_top_iff]
  intro z _
  let G := AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | critical012Law j ≠ 0})
  have h1 : (1 : ℤ) ∈ G := AddSubgroup.subset_closure ⟨1, hμ1, rfl⟩
  have hle : AddSubgroup.zmultiples (1 : ℤ) ≤ G := by
    rw [AddSubgroup.zmultiples_le]
    exact h1
  apply hle
  rw [Int.zmultiples_one]
  trivial

private lemma critical012_spec : InStableDomain critical012Law ∧
    Attraction.Aperiodic critical012Law := by
  exact ⟨Scalar.inStableDomain_of_finiteVariance critical012_isCritical
    critical012_nondegenerate critical012_memLp, critical012_aperiodic⟩

/-- The critical finite-variance binary law with masses `1/2, 1/2` on `{0,2}`. This is private
test data, not a proposed public definition. -/
private noncomputable def critical02Law : PMF ℕ :=
  PMF.ofFinset
    (fun n => if n = 0 then (1 / 2 : ℝ≥0∞) else if n = 2 then (1 / 2 : ℝ≥0∞) else 0)
    {0, 2} (by norm_num; exact ENNReal.inv_two_add_inv_two)
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rcases ha with ⟨ha0, ha2⟩
      simp [ha0, ha2])

/-- The right-leaning binary chain with `2 * k + 1` vertices. -/
private def binaryChain : ℕ → PlaneTree
  | 0 => PlaneTree.leaf
  | k + 1 => PlaneTree.node [PlaneTree.leaf, binaryChain k]

private lemma binaryChain_size (k : ℕ) : (binaryChain k).size = 2 * k + 1 := by
  induction k with
  | zero => simp [binaryChain]
  | succ k ih =>
    simp [binaryChain, ih, Nat.mul_succ]
    omega

private lemma binaryChain_weight_ne_zero (k : ℕ) (h0 : critical02Law 0 ≠ 0)
    (h2 : critical02Law 2 ≠ 0) :
    PlaneTree.weight (fun d => critical02Law d) (binaryChain k) ≠ 0 := by
  induction k with
  | zero => simpa [binaryChain, PlaneTree.leaf, PlaneTree.weight_node] using h0
  | succ k ih =>
    simpa [binaryChain, PlaneTree.leaf, PlaneTree.weight_node] using
      mul_ne_zero h2 (mul_ne_zero h0 ih)

private lemma critical02_isCritical : IsCritical critical02Law := by
  unfold IsCritical
  rw [tsum_eq_sum (s := {0, 2}) (fun b hb => by
    have hb0 : b ≠ 0 := by intro h; subst b; simp at hb
    have hb2 : b ≠ 2 := by intro h; subst b; simp at hb
    simp [critical02Law, hb0, hb2])]
  norm_num [critical02Law]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma critical02_nondegenerate : critical02Law 1 ≠ 1 := by
  norm_num [critical02Law]

private lemma critical02_memLp : MemLp (fun j : ℕ => (j : ℝ)) 2 critical02Law.toMeasure := by
  apply MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 2
  filter_upwards [Scalar.ae_toMeasure_ne_zero (μ := critical02Law)] with n hn
  have hn2 : n ≤ 2 := by
    by_contra hle
    have hn0 : n ≠ 0 := by omega
    have hn2 : n ≠ 2 := by omega
    exact hn (by simp [critical02Law, hn0, hn2])
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast hn2

private lemma critical02_not_aperiodic : ¬ Attraction.Aperiodic critical02Law := by
  intro hap
  rw [Attraction.Aperiodic] at hap
  let G := AddSubgroup.closure (((↑) : ℕ → ℤ) '' {j : ℕ | critical02Law j ≠ 0})
  have hle : G ≤ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj02 : j = 0 ∨ j = 2 := by
      by_contra h
      push Not at h
      exact hj (by simp [critical02Law, h.1, h.2])
    rcases hj02 with rfl | rfl <;> simp
  have h1 : (1 : ℤ) ∈ G := by
    change (1 : ℤ) ∈ AddSubgroup.closure (((↑) : ℕ → ℤ) ''
      {j : ℕ | critical02Law j ≠ 0})
    rw [hap]
    trivial
  have hdiv : (2 : ℤ) ∣ 1 := Int.mem_zmultiples_iff.1 (hle h1)
  norm_num at hdiv

private lemma critical02_admissible (k : ℕ) : Admissible critical02Law (2 * k + 1) := by
  let t := binaryChain k
  have hsize : t.size = 2 * k + 1 := binaryChain_size k
  have hμ0 : critical02Law 0 ≠ 0 := by norm_num [critical02Law]
  have hμ2 : critical02Law 2 ≠ 0 := by norm_num [critical02Law]
  have hweight : PlaneTree.weight (fun d => critical02Law.toMeasure {d}) t ≠ 0 := by
    simpa only [PMF.toMeasure_apply_singleton critical02Law _ (measurableSet_singleton _)] using
      binaryChain_weight_ne_zero k hμ0 hμ2
  have hatom : BGW.LocallyFinite.bienaymeLaw critical02Law.toMeasure {t.toLocallyFinite} ≠ 0 := by
    rw [BGW.LocallyFinite.bienaymeLaw_toLocallyFinite]
    exact hweight
  apply ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hatom) (measure_mono ?_))
  intro τ hτ
  obtain rfl := Set.mem_singleton_iff.mp hτ
  exact (BGW.LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t _).2 hsize

/-- The critical binary law is in a stable domain but is not aperiodic. Its odd sizes form an
unbounded admissible subsequence, so the original subsequence theorem applies even though the
all-large-`n` wrappers do not. (F; periodic test test) -/
private lemma critical02_spec : InStableDomain critical02Law ∧
    ¬ Attraction.Aperiodic critical02Law ∧
    Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop ∧
    ∀ k : ℕ, Admissible critical02Law (2 * k + 1) := by
  refine ⟨Scalar.inStableDomain_of_finiteVariance critical02_isCritical
    critical02_nondegenerate critical02_memLp, critical02_not_aperiodic, ?_,
    critical02_admissible⟩
  exact StrictMono.tendsto_atTop (fun a b hab => by omega)

example : ∃ θ : ℝ, ∃ B : ℕ → ℝ, ∃ N : ℕ,
    (∀ n : ℕ, N ≤ n → Admissible critical012Law n) ∧
      Tendsto (fun k => (exactTreeLaw critical012Law (N + k)).map (treeContourPath B (N + k) 1))
        atTop (𝓝 ((excLaw θ).map Prod.snd)) := by
  obtain ⟨⟨θ, B, h⟩, hap⟩ := critical012_spec
  exact ⟨θ, B, tendsto_exactContourLaw_of_aperiodic h hap⟩

example : ∃ θ : ℝ, ∃ B : ℕ → ℝ, ∃ N : ℕ,
    ∃ hn : ∀ n : ℕ, N ≤ n → Admissible critical012Law n,
      Tendsto (fun k => exactHeightContourLaw critical012Law B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨⟨θ, B, h⟩, hap⟩ := critical012_spec
  exact ⟨θ, B, tendsto_exactHeightContourLaw_of_aperiodic h hap⟩

example : ∃ θ : ℝ, ∃ B : ℕ → ℝ, ∃ N : ℕ,
    ∃ hn : ∀ n : ℕ, N ≤ n → Admissible critical012Law n,
      Tendsto (fun k => exactHeightLibContourLaw critical012Law B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨⟨θ, B, h⟩, hap⟩ := critical012_spec
  exact ⟨θ, B, tendsto_exactHeightLibContourLaw_of_aperiodic h hap⟩

example {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw critical012Law) θ B) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible critical012Law n,
      Tendsto (fun k => exactHeightContourLaw critical012Law B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨⟨_, _, h⟩, hap⟩ := critical012_spec
  exact tendsto_exactHeightContourLaw_of_attracted_of_aperiodic
    h.critical h.nondegenerate hB hap

example {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw critical012Law) θ B) :
    ∃ N : ℕ, ∃ hn : ∀ n : ℕ, N ≤ n → Admissible critical012Law n,
      Tendsto (fun k => exactHeightLibContourLaw critical012Law B (N + k)
        (hn (N + k) (Nat.le_add_right N k))) atTop
        (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨⟨_, _, h⟩, hap⟩ := critical012_spec
  exact tendsto_exactHeightLibContourLaw_of_attracted_of_aperiodic
    h.critical h.nondegenerate hB hap

example : ∃ θ : ℝ, ∃ B : ℕ → ℝ,
    ∃ hq : ∀ k : ℕ, Admissible critical02Law (2 * k + 1),
      Tendsto (fun k => exactHeightContourLaw critical02Law B (2 * k + 1) (hq k))
        atTop (𝓝 ((excLaw θ).map (fun p => (p.2, p.2)))) := by
  obtain ⟨⟨θ, B, h⟩, hnot, hqtop, hq⟩ := critical02_spec
  exact ⟨θ, B, hq, tendsto_exactHeightContourLaw h hqtop hq⟩


end BGW.StableTrees.ExactContour
