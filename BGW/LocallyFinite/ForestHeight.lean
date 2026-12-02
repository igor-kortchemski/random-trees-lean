/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.Extinction
public import BGW.LocallyFinite.Survival
public import BGW.Tree.Height
public import BGW.Tree.Width
public import BGW.Tree.LocallyFinite
public import BGW.Probability.TailMoments
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Independent finite forests and height tails

This module defines the height tail of a Bienaymé tree, the finite-product law of a forest, and
its componentwise strict-height event. It proves exact non-exceedance masses, real-valued union
and exponential bounds, and their two limiting formulations.

The declarations `forestLaw`, `forestLaw_isProbability`, `forestBelow`, and
`measurableSet_forestBelow` are adapted from `SubcriticalCauchy/BienaymeForestHeight.lean` in the
read-only donor project `arXiv-2503.07530v2`, revision
`a406f0387164ec7ce22108a97aa634c129b6b8c8`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal MeasureTheory

/-- Probability that a Bienaymé tree has a vertex at height at least `n`. -/
noncomputable def heightTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) : ℝ≥0∞ :=
  bienaymeLaw μ (extinctBy n)ᶜ

/-- Extinction before generation `n` is complementary to the height tail. -/
theorem one_sub_heightTail (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    1 - heightTail μ n = bienaymeLaw μ (extinctBy n) := by
  rw [heightTail, prob_compl_eq_one_sub (measurableSet_extinctBy n),
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]

/-- The measure-based height tail is at most one. -/
theorem heightTail_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    heightTail μ n ≤ 1 := by
  exact prob_le_one

/-- For a PMF offspring law, the real height tail is exactly the PMF survival probability. -/
theorem heightTail_toReal (μ : PMF ℕ) (n : ℕ) :
    (heightTail μ.toMeasure n).toReal = BGW.StableTrees.Survival.survivalProb μ n := by
  rfl

/-- At threshold zero the height tail is one. -/
theorem heightTail_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    heightTail μ 0 = 1 := by
  rw [heightTail, extinctBy_zero]
  simp

/-- A forest with `k` independent components, each with the constructed tree law. -/
noncomputable def forestLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    Measure (Fin k → Tree) :=
  Measure.pi (fun _ => bienaymeLaw μ)

/-- The finite-product forest law is a probability measure. -/
instance forestLaw_isProbability (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    IsProbabilityMeasure (forestLaw μ k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin k => bienaymeLaw μ)))

/-- Every forest component has height strictly below `n`. -/
def forestBelow (k n : ℕ) : Set (Fin k → Tree) :=
  Set.univ.pi (fun _ => extinctBy n)

/-- The componentwise forest event is measurable. -/
theorem measurableSet_forestBelow (k n : ℕ) : MeasurableSet (forestBelow k n) := by
  exact MeasurableSet.univ_pi fun _ => measurableSet_extinctBy n

/-- Exact independent-forest non-exceedance mass `(1-q_h)^k`, including zero components. -/
theorem forestBelow_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (k n : ℕ) :
    forestLaw μ k (forestBelow k n) = (1 - heightTail μ n) ^ k := by
  rw [forestLaw, forestBelow, Measure.pi_pi]
  simp [one_sub_heightTail]

/-- Real-valued form of the exact independent-forest non-exceedance mass. -/
theorem forestBelow_mass_toReal (μ : Measure ℕ) [IsProbabilityMeasure μ] (k n : ℕ) :
    (forestLaw μ k (forestBelow k n)).toReal =
      (1 - (heightTail μ n).toReal) ^ k := by
  rw [forestBelow_mass, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (heightTail_le_one μ n) ENNReal.one_ne_top]
  simp

/-- The real exceedance mass is `1-(1-q_h)^k`. -/
theorem forestAbove_mass_toReal (μ : Measure ℕ) [IsProbabilityMeasure μ] (k n : ℕ) :
    (forestLaw μ k (forestBelow k n)ᶜ).toReal =
      1 - (1 - (heightTail μ n).toReal) ^ k := by
  change (forestLaw μ k).real (forestBelow k n)ᶜ = _
  rw [probReal_compl_eq_one_sub (measurableSet_forestBelow k n)]
  change 1 - (forestLaw μ k (forestBelow k n)).toReal = _
  rw [forestBelow_mass_toReal]

/-- The actual independent forest satisfies both the union and exponential bounds. -/
theorem forest_height_bounds (μ : Measure ℕ) [IsProbabilityMeasure μ] (k n : ℕ) :
    (forestLaw μ k (forestBelow k n)ᶜ).toReal ≤
        (k : ℝ) * (heightTail μ n).toReal ∧
      (forestLaw μ k (forestBelow k n)).toReal ≤
        Real.exp (-((k : ℝ) * (heightTail μ n).toReal)) := by
  rw [forestAbove_mass_toReal, forestBelow_mass_toReal]
  exact ⟨(BGW.Probability.one_sub_pow_bounds ENNReal.toReal_nonneg
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
      (heightTail_le_one μ n)) k).2,
    BGW.Probability.one_sub_pow_le_exp
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
        (heightTail_le_one μ n)) k⟩

/-- Vanishing expected exceedance makes all forest heights below threshold likely. -/
theorem forestBelow_tendsto_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k h : ℕ → ℕ)
    (hprod : Tendsto (fun n : ℕ => (k n : ℝ) * (heightTail μ (h n)).toReal)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (forestLaw μ (k n) (forestBelow (k n) (h n))).toReal)
      atTop (𝓝 1) := by
  simp_rw [forestBelow_mass_toReal]
  exact BGW.Probability.tendsto_one_sub_pow_of_mul_tendsto_zero
    (fun _ => ENNReal.toReal_nonneg) (fun n => (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      ENNReal.one_ne_top).2 (heightTail_le_one μ (h n))) hprod

/-- Diverging expected exceedance makes a high forest component likely. -/
theorem forestBelow_tendsto_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k h : ℕ → ℕ)
    (hprod : Tendsto (fun n : ℕ => (k n : ℝ) * (heightTail μ (h n)).toReal)
      atTop atTop) :
    Tendsto (fun n : ℕ => (forestLaw μ (k n) (forestBelow (k n) (h n))).toReal)
      atTop (𝓝 0) := by
  simp_rw [forestBelow_mass_toReal]
  exact BGW.Probability.tendsto_one_sub_pow_of_mul_tendsto_atTop
    (fun n => (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      ENNReal.one_ne_top).2 (heightTail_le_one μ (h n))) hprod

/-- The empty forest satisfies every componentwise height event. -/
theorem forestBelow_zero_components (n : ℕ) : forestBelow 0 n = Set.univ := by
  ext F
  simp [forestBelow]

/-- A nonempty forest cannot have every component strictly below threshold zero. -/
theorem forestBelow_zero_threshold {k : ℕ} (hk : 0 < k) : forestBelow k 0 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro F hF
  let i : Fin k := ⟨0, hk⟩
  have hi := hF i (Set.mem_univ i)
  rw [extinctBy_zero] at hi
  exact hi

/-- Even at threshold zero, the empty-forest event has mass one. The long name distinguishes the
zero-component and zero-threshold special cases. -/
theorem forestBelow_zero_components_zero_threshold_mass
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    forestLaw μ 0 (forestBelow 0 0) = 1 := by
  rw [forestBelow_zero_components]
  exact measure_univ

end BGW.LocallyFinite

namespace BGW.LocallyFinite

/-- A finite embedded tree is extinct by `n` exactly when its `treeHeight` is below `n`. -/
theorem toLocallyFinite_mem_extinctBy_iff (t : PlaneTree) (n : ℕ) :
    t.toLocallyFinite ∈ extinctBy n ↔ t.treeHeight < n := by
  constructor
  · intro h
    have hn : 0 < n := by
      simpa using h [] (present_nil t.toLocallyFinite)
    rw [PlaneTree.treeHeight_eq_vertices_sup]
    apply (Finset.sup_lt_iff hn).2
    intro u hu
    have hp : Present t.toLocallyFinite (PlaneTree.positiveAddress u) :=
      (PlaneTree.present_toLocallyFinite t u).2
        ((PlaneTree.mem_vertices_iff t u).1 (List.mem_toFinset.mp hu))
    simpa [PlaneTree.positiveAddress] using h _ hp
  · intro ht u hu
    obtain ⟨v, rfl⟩ := PlaneTree.exists_positiveAddress_of_present hu
    have hv : v ∈ t.vertices := (PlaneTree.mem_vertices_iff t v).2
      ((PlaneTree.present_toLocallyFinite t v).1 hu)
    have hle : v.length ≤ t.treeHeight := by
      rw [PlaneTree.treeHeight_eq_vertices_sup]
      exact Finset.le_sup (f := List.length) (List.mem_toFinset.mpr hv)
    simpa [PlaneTree.positiveAddress] using hle.trans_lt ht

/-- On finite embedded trees the forest event is the componentwise strict height event. -/
theorem finite_forestBelow_iff (k n : ℕ) (F : Fin k → PlaneTree) :
    (fun i => (F i).toLocallyFinite) ∈ forestBelow k n ↔
      ∀ i, (F i).treeHeight < n := by
  constructor
  · intro h i
    exact (toLocallyFinite_mem_extinctBy_iff (F i) n).mp (h i (Set.mem_univ i))
  · intro h i _
    exact (toLocallyFinite_mem_extinctBy_iff (F i) n).mpr (h i)

end BGW.LocallyFinite

namespace BGW.LocallyFinite

open Filter
open scoped Topology

/-- If a BGW survival probability tends to zero, then the forest with threshold `n` and
`⌊sqrt ((survivalProb μ n)⁻¹)⌋₊` independent components has all heights strictly below `n` with
probability tending to one. The expected exceedance is at most `sqrt (survivalProb μ n)`, so the
product-limit hypothesis of the forest-height laws holds without any subcritical survival estimate.
-/
theorem forestBelow_tendsto_one_of_survivalProb_tendsto_zero
    (μ : PMF ℕ)
    (hμ : Tendsto (BGW.StableTrees.Survival.survivalProb μ) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ =>
        (forestLaw μ.toMeasure
          ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb μ n)⁻¹)⌋₊
          (forestBelow
            ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb μ n)⁻¹)⌋₊ n)).toReal)
      atTop (𝓝 1) := by
  apply forestBelow_tendsto_one μ.toMeasure
    (fun n => ⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb μ n)⁻¹)⌋₊) (fun n => n)
  simp_rw [heightTail_toReal]
  have hbound (n : ℕ) :
      0 ≤ (⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb μ n)⁻¹)⌋₊ : ℝ) *
          BGW.StableTrees.Survival.survivalProb μ n ∧
        (⌊Real.sqrt ((BGW.StableTrees.Survival.survivalProb μ n)⁻¹)⌋₊ : ℝ) *
          BGW.StableTrees.Survival.survivalProb μ n ≤
        Real.sqrt (BGW.StableTrees.Survival.survivalProb μ n) := by
    let q := BGW.StableTrees.Survival.survivalProb μ n
    change 0 ≤ (⌊Real.sqrt q⁻¹⌋₊ : ℝ) * q ∧
      (⌊Real.sqrt q⁻¹⌋₊ : ℝ) * q ≤ Real.sqrt q
    have hq0 : 0 ≤ q := (BGW.StableTrees.Survival.survivalProb_mem_Icc μ n).1
    have hnonneg : 0 ≤ (⌊Real.sqrt q⁻¹⌋₊ : ℝ) * q :=
      mul_nonneg (Nat.cast_nonneg _) hq0
    refine ⟨hnonneg, ?_⟩
    by_cases hq : q = 0
    · simp [hq]
    · have hqpos : 0 < q := hq0.lt_of_ne' hq
      have hk : (⌊Real.sqrt q⁻¹⌋₊ : ℝ) ≤ Real.sqrt q⁻¹ :=
        Nat.floor_le (Real.sqrt_nonneg _)
      calc
        (⌊Real.sqrt q⁻¹⌋₊ : ℝ) * q ≤ Real.sqrt q⁻¹ * q :=
          mul_le_mul_of_nonneg_right hk hq0
        _ = (Real.sqrt q)⁻¹ * (Real.sqrt q * Real.sqrt q) := by
          rw [Real.sqrt_inv, Real.mul_self_sqrt hq0]
        _ = Real.sqrt q := by
          field_simp [ne_of_gt (Real.sqrt_pos.2 hqpos)]
  apply squeeze_zero' (Eventually.of_forall fun n => (hbound n).1)
    (Eventually.of_forall fun n => (hbound n).2)
  simpa using hμ.sqrt

end BGW.LocallyFinite
