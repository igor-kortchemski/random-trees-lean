/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Geometry.Dimension.MassDistribution

/-!
# Local mass-distribution bounds

An almost-everywhere bound on the masses of sufficiently small closed balls gives a uniform
restricted-measure bound on a positive-mass stratum, and hence a Hausdorff-dimension lower bound.
The arguments use outer measures and do not require measurability of the underlying sets.
-/

@[expose] public section

namespace BGW.Geometry.Dimension

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {μ : Measure X} {d : ℝ≥0}

/-! ## Explicit stratification and restricted-measure estimates -/

/-- A common positive-radius bound at every point of an arbitrary stratum gives a uniform bound
for its restricted measure on every sufficiently small-diameter set. The statement includes
nonmeasurable sets, disjoint sets, and zero diameter; in the last case the required singleton
bound is obtained from positive radii tending to zero. -/
private theorem restrict_le_ediam_rpow_of_small_closedBall_mass_bound
    {ε : ℝ} (hε : 0 < ε) {t : Set X}
    (ht : ∀ x ∈ t, ∀ r : ℝ, 0 < r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    (u : Set X) (hu : Metric.ediam u ≤ ENNReal.ofReal ε) :
    μ.restrict t u ≤ Metric.ediam u ^ (d : ℝ) := by
  have hu_top : Metric.ediam u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have huv : μ.restrict t u ≤ μ (closure u ∩ t) := by
    calc
      μ.restrict t u ≤ μ.restrict t (closure u) := measure_mono subset_closure
      _ = μ (closure u ∩ t) := Measure.restrict_apply isClosed_closure.measurableSet
  by_cases hvt : closure u ∩ t = ∅
  · rw [hvt, measure_empty] at huv
    exact huv.trans bot_le
  obtain ⟨x, hxu, hxt⟩ := nonempty_iff_ne_empty.mpr hvt
  by_cases hu0 : Metric.ediam u = 0
  · have hsub : (closure u).Subsingleton := Metric.ediam_eq_zero_iff.mp <| by
      simpa only [Metric.ediam_closure] using hu0
    have hv : closure u ⊆ {x} := fun y hy => hsub hy hxu
    have hsingle : μ {x} ≤ (0 : ℝ≥0∞) ^ (d : ℝ) := by
      have hr : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ => ε) atTop (𝓝 ε) := tendsto_const_nhds
        simpa only [div_eq_mul_inv, one_div, one_mul, mul_zero] using
          hconst.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hpow : Tendsto (fun n : ℕ => ENNReal.ofReal (ε / ((n : ℝ) + 1)) ^ (d : ℝ))
          atTop (𝓝 ((0 : ℝ≥0∞) ^ (d : ℝ))) := by
        have hofReal : Tendsto (fun n : ℕ => ENNReal.ofReal (ε / ((n : ℝ) + 1)))
            atTop (𝓝 (ENNReal.ofReal 0)) := ENNReal.tendsto_ofReal hr
        simpa only [ENNReal.ofReal_zero] using hofReal.ennrpow_const (d : ℝ)
      apply ge_of_tendsto' hpow
      intro n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hrn : 0 < ε / ((n : ℝ) + 1) := div_pos hε (by positivity)
      calc
        μ {x} ≤ μ (Metric.closedBall x (ε / ((n : ℝ) + 1))) :=
          measure_mono (singleton_subset_iff.mpr (Metric.mem_closedBall_self hrn.le))
        _ ≤ ENNReal.ofReal (ε / ((n : ℝ) + 1)) ^ (d : ℝ) :=
          ht x hxt _ hrn ((div_le_self hε.le hn1))
    rw [hu0]
    exact huv.trans <| (measure_mono (inter_subset_left.trans hv)).trans hsingle
  · have hr : 0 < (Metric.ediam u).toReal := ENNReal.toReal_pos hu0 hu_top
    have hrε : (Metric.ediam u).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hu
    have hv_top : Metric.ediam (closure u) ≠ ⊤ := by
      rwa [Metric.ediam_closure]
    have hv : closure u ⊆ Metric.closedBall x (Metric.ediam u).toReal := by
      intro y hy
      simpa only [Metric.mem_closedBall, Metric.diam, Metric.ediam_closure] using
        (Metric.dist_le_diam_of_mem' (s := closure u) hv_top hy hxu)
    calc
      μ.restrict t u ≤ μ (closure u ∩ t) := huv
      _ ≤ μ (Metric.closedBall x (Metric.ediam u).toReal) :=
        measure_mono (inter_subset_left.trans hv)
      _ ≤ ENNReal.ofReal (Metric.ediam u).toReal ^ (d : ℝ) := ht x hxt _ hr hrε
      _ = Metric.ediam u ^ (d : ℝ) := by rw [ENNReal.ofReal_toReal hu_top]

/-- Positive mass and an almost-everywhere eventual small-ball estimate yield a positive-mass
stratum of `s` with one common threshold and an explicit uniform restricted-measure bound.
This is the uniform restricted-measure interface for local mass estimates. Neither `s` nor the
stratum is required to be measurable, and the bound includes zero-diameter sets. -/
theorem exists_pos_measure_stratum_restrict_le_ediam_rpow
    {s : Set X}
    (hbound : ∀ᵐ x ∂μ.restrict s, ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ ε →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    (hμ : 0 < μ s) :
    ∃ (ε : ℝ) (t : Set X), 0 < ε ∧ t ⊆ s ∧ 0 < μ t ∧
      ∀ u : Set X, Metric.ediam u ≤ ENNReal.ofReal ε →
        μ.restrict t u ≤ Metric.ediam u ^ (d : ℝ) := by
  let A : ℕ → Set X := fun n => {x | ∀ r : ℝ, 0 < r → r ≤ ((n : ℝ) + 1)⁻¹ →
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ)}
  let t : ℕ → Set X := fun n => s ∩ A n
  have hbad : μ ({x | ¬∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ)} ∩ s) = 0 :=
    Measure.measure_inter_eq_zero_of_restrict (ae_iff.mp hbound)
  have hcover : s ⊆ ({x | ¬∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ)} ∩ s) ∪ ⋃ n, t n := by
    intro x hxs
    by_cases hx : ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ)
    · obtain ⟨ε, hε, hx⟩ := hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hxA : x ∈ A n := by
        intro r hr hrn
        exact hx r hr (hrn.trans (by simpa only [one_div] using hn.le))
      exact mem_union_right _ (mem_iUnion.mpr ⟨n, hxs, hxA⟩)
    · exact mem_union_left _ ⟨hx, hxs⟩
  have hex : ∃ n, 0 < μ (t n) := by
    by_contra h
    have hz : ∀ n, μ (t n) = 0 := fun n =>
      nonpos_iff_eq_zero.mp (le_of_not_gt (fun hn => h ⟨n, hn⟩))
    exact hμ.ne' (measure_mono_null hcover (measure_union_null hbad (measure_iUnion_null hz)))
  obtain ⟨n, hn⟩ := hex
  have hε : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  refine ⟨((n : ℝ) + 1)⁻¹, t n, hε, inter_subset_left, hn, fun u hu => ?_⟩
  apply restrict_le_ediam_rpow_of_small_closedBall_mass_bound hε _ u hu
  intro x hx
  exact hx.2

/-- If almost every point of `s` admits a positive threshold below which **every** positive-radius
closed ball has mass at most its radius to the power `d`, with coefficient one, and `μ s` is
positive, then `s` has Hausdorff dimension at least `d`. No measurability assumption on `s` is
needed; the proof obtains a positive-outer-mass stratum with a uniform restricted-measure bound
and then applies the small-diameter mass-distribution theorem. -/
theorem le_dimH_of_ae_small_closedBall_mass_bound
    {s : Set X}
    (hbound : ∀ᵐ x ∂μ.restrict s, ∃ ε : ℝ, 0 < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ ε →
        μ (Metric.closedBall x r) ≤ ENNReal.ofReal r ^ (d : ℝ))
    (hμ : 0 < μ s) :
    (d : ℝ≥0∞) ≤ dimH s := by
  obtain ⟨ε, t, hε, hts, ht, hbound⟩ :=
    exists_pos_measure_stratum_restrict_le_ediam_rpow hbound hμ
  have ht' : 0 < μ.restrict t t := by simpa only [Measure.restrict_apply_self] using ht
  exact (le_dimH_of_small_ediam_mass_bound (ENNReal.ofReal_pos.mpr hε) hbound ht').trans
    (dimH_mono hts)

end BGW.Geometry.Dimension
