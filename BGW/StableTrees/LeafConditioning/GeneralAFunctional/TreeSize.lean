/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreePrefix
public import BGW.StableTrees.TailPairBasic
public import BGW.StableTrees.LeafConditioning.Coding.Defs
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs

/-!
# Random-size paths and deterministic size adapters

Admissible marked conditioning almost surely produces a finite tree whose size dominates its
mark count. The pair path uses that shared random size in both coordinates, and deterministic
convergence transfers to `f (treeSize)` by eventual vanishing of each exceptional event.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.Skorokhod
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open scoped ENNReal NNReal Topology BigOperators Classical

noncomputable section

/-- The number of marked vertices is at most the total number of vertices. -/
theorem treeACount_le_size (A : Set ℕ) (t : PlaneTree) : treeACount A t ≤ t.size := by
  classical
  exact (List.countP_le_length).trans_eq t.length_degrees

/-- A tree under admissible marked conditioning almost surely decodes to a finite plane tree with
exactly the prescribed number of marks. -/
theorem ae_finite_marks {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : ZetaAAdmissible μ A n) :
    ∀ᵐ τ ∂(zetaATreeLaw μ A n).toMeasure, ∃ t : PlaneTree,
      t.toLocallyFinite = τ ∧ treeACount A t = n := by
  rw [coe_zetaATreeLaw hn]
  filter_upwards [ae_cond_mem (measurableSet_zetaAEvent A n)] with τ hτ
  rw [zetaAEvent_eq_finiteVertices] at hτ
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ.1
  exact ⟨t, rfl, ENat.natCast_inj.mp (by simpa only [zetaA_toLocallyFinite] using hτ.2)⟩

/-- The walk and height pair on `[0,a]`, with shared size `z = treeSize τ`, walk scale `1 / B z`,
and height scale `B z / z`. At `z = 0` the `ncard` convention and real zero division apply; at
`a = 0` the time domain is the singleton `[0,0]`. -/
noncomputable def sizePair (B : ℕ → ℝ) (a : ℝ≥0) (τ : LocallyFinite.Tree) :
    D (a : ℝ) ℝ × C(Set.Icc (0 : ℝ) (a : ℝ), ℝ) :=
  TailPair.treePairPath B (treeSize τ) a τ

/-- The random-size pair path is measurable. -/
theorem measurable_sizePair (B : ℕ → ℝ) (a : ℝ≥0) : Measurable (sizePair B a) := by
  exact measurable_comp_nat measurable_treeSize
    (fun n => TailPair.measurable_treePairPath B n a)

/-- Deterministic convergence of `f` implies concentration of `f (treeSize)` along every
admissible marked-count sequence that tends to infinity. -/
theorem probability_size_tendsto {μ : PMF ℕ} {A : Set ℕ} {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {f : ℕ → ℝ} {c : ℝ} (hf : Tendsto f atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {τ | ε < dist (f (treeSize τ)) c}) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hf) ε hε)
  filter_upwards [hqtop.eventually_ge_atTop N] with k hk
  have hmem := ae_finite_marks (hq k)
  have hz : (zetaATreeLaw μ A (q k)).toMeasure
      {τ | ε < dist (f (treeSize τ)) c} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hmem] with τ hτ
    obtain ⟨t, rfl, ht⟩ := hτ
    rw [treeSize_toLocallyFinite]
    exact not_lt_of_ge (hN t.size (hk.trans (ht ▸ treeACount_le_size A t))).le
  simp only [Measure.real, hz, ENNReal.toReal_zero]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
