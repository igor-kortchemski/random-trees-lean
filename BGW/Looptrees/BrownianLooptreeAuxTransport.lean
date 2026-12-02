/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Transport of GH limits through a common observation law
-/

public section

open Filter Topology Set MeasureTheory GromovHausdorff
open scoped Topology

namespace BGW.Looptrees.BrownianLooptreeGluing

/-- The Borel measurable structure on the Gromov–Hausdorff space, local to this module. -/
noncomputable local instance : MeasurableSpace GHSpace := borel GHSpace
local instance : BorelSpace GHSpace := ⟨rfl⟩

/-- The measurable sequential GH limit and its law transport with the law of the observations. -/
theorem exists_measurable_limit_of_map_eq
    {A Ω Γ : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure A) (ν : Measure Ω) (p : A → Γ) (q : Ω → Γ)
    (F : Γ → ℕ → GHSpace) (W : Ω → GHSpace)
    (hp : Measurable p) (hq : Measurable q) (hF : ∀ n, Measurable (fun g => F g n))
    (hlaw : μ.map p = ν.map q)
    (hconv : ∀ᵐ ω ∂ν, Tendsto (F (q ω)) atTop (𝓝 (W ω))) :
    ∃ Z : A → GHSpace, Measurable Z ∧ μ.map Z = ν.map W ∧
      ∀ᵐ a ∂μ, Tendsto (F (p a)) atTop (𝓝 (Z a)) := by
  let L : Γ → GHSpace := fun g => limUnder atTop (F g)
  have hL : Measurable L :=
    (StronglyMeasurable.limUnder (l := atTop) (fun n => (hF n).stronglyMeasurable)).measurable
  refine ⟨L ∘ p, hL.comp hp, ?_, ?_⟩
  · rw [← Measure.map_map hL hp, hlaw, Measure.map_map hL hq]
    apply Measure.map_congr
    filter_upwards [hconv] with ω hω
    exact hω.limUnder_eq
  · have hm : MeasurableSet {g | ∃ t, Tendsto (F g) atTop (𝓝 t)} :=
      StronglyMeasurable.measurableSet_exists_tendsto (l := atTop)
        (fun n => (hF n).stronglyMeasurable)
    have hgood : ∀ᵐ g ∂ν.map q, ∃ t, Tendsto (F g) atTop (𝓝 t) := by
      rw [ae_map_iff hq.aemeasurable hm]
      filter_upwards [hconv] with ω hω
      exact ⟨W ω, hω⟩
    rw [← hlaw, ae_map_iff hp.aemeasurable hm] at hgood
    filter_upwards [hgood] with a ha
    exact tendsto_nhds_limUnder ha

end BGW.Looptrees.BrownianLooptreeGluing
