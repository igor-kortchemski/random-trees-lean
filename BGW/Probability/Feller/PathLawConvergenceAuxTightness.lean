/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.PolishTightness
import all BGW.Probability.Feller.PathLawConvergenceAuxProperMetric
import BGW.Skorokhod.Postcomp

/-!
# Tightness from compact containment

The transport to a proper state metric reduces to Billingsley's càdlàg-modulus criterion.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] {T : ℝ}

section Transport

variable [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]

private noncomputable def forwardStateMap : C(E, ProperState E) :=
  ⟨properStateHomeomorph.symm, properStateHomeomorph.symm.continuous⟩

private noncomputable def backwardStateMap : C(ProperState E, E) :=
  ⟨properStateHomeomorph, properStateHomeomorph.continuous⟩

private noncomputable def pathStateHomeomorph (T : ℝ) :
    D T E ≃ₜ D T (ProperState E) where
  toFun := D.postcomp (forwardStateMap (E := E))
  invFun := D.postcomp (backwardStateMap (E := E))
  left_inv p := by ext t; rfl
  right_inv p := by ext t; rfl
  continuous_toFun := D.continuous_postcomp _
  continuous_invFun := D.continuous_postcomp _

private noncomputable def pushPathLaw (μ : ProbabilityMeasure (D T E)) :
    ProbabilityMeasure (D T (ProperState E)) :=
  μ.map (pathStateHomeomorph (E := E) T)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem pushPathLaw_toMeasure (μ : ProbabilityMeasure (D T E)) :
    (pushPathLaw (E := E) (T := T) μ : Measure (D T (ProperState E))) =
      Measure.map (pathStateHomeomorph (E := E) T) (μ : Measure (D T E)) := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private theorem path_modulus_le {K : Set E} {δ a ε : ℝ}
    (hclose : ∀ {x y : E}, dist x y < a → x ∈ K →
      dist (properStateHomeomorph.symm x : ProperState E)
        (properStateHomeomorph.symm y : ProperState E) < ε)
    (p : D T E) (hp : ∀ t, p t ∈ K) (hδ : 0 < δ) (hδT : δ < T)
    (hmod : cadlagModulus p δ < a) :
    cadlagModulus (pathStateHomeomorph (E := E) T p) δ ≤ ε := by
  have ha : 0 < a := (cadlagModulus_nonneg p δ).trans_lt hmod
  let t0 : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, (hδ.trans hδT).le⟩
  have heps : 0 < ε := by
    have h := hclose (x := p t0) (y := p t0) (by simpa using ha) (hp t0)
    simpa using h
  obtain ⟨n, q, hq0, hqT, hqmono, hgap, hosc⟩ :=
    exists_partition_of_cadlagModulus_lt p hδ hδT hmod
  apply cadlagModulus_le_of_partition _ heps.le q hq0 hqT hqmono hgap
  intro i s u hs hs' hu hu'
  exact (hclose (hosc i s u hs hs' hu hu') (hp s)).le

omit [MeasurableSpace E] [BorelSpace E] in
/-- Compact containment and short-time control give tightness without completeness in the
original metric. -/
private theorem isTightMeasureSet_of_compact_modulus_transport {T : ℝ}
    (μ : ℕ → ProbabilityMeasure (D T E))
    (hcompact : ∀ η > 0, ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop,
      ((μ n : Measure (D T E)) {p | ∃ t, p t ∉ K}) ≤ ENNReal.ofReal η)
    (hmod : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, δ < T ∧ ∀ᶠ n in atTop,
      ((μ n : Measure (D T E)) {p | ε < cadlagModulus p δ}) ≤ ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun n => (μ n : Measure (D T E))) := by
  let ν : ℕ → ProbabilityMeasure (D T (ProperState E)) := fun n => pushPathLaw (μ n)
  let e := (pathStateHomeomorph (E := E) T).toMeasurableEquiv
  have hbdd : ∀ η > 0, ∃ K : Set (ProperState E), Bornology.IsBounded K ∧
      ∃ N, ∀ n ≥ N, (ν n : Measure (D T (ProperState E)))
        {p | ∃ t, p t ∉ K} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K, hK, hevent⟩ := hcompact η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
    refine ⟨properStateHomeomorph.symm '' K,
      (hK.image properStateHomeomorph.symm.continuous).isBounded, N, fun n hn => ?_⟩
    calc
      (ν n : Measure (D T (ProperState E))) {p | ∃ t, p t ∉ properStateHomeomorph.symm '' K} =
          (μ n : Measure (D T E)) (e ⁻¹'
            {p | ∃ t, p t ∉ properStateHomeomorph.symm '' K}) := by
        rw [pushPathLaw_toMeasure]
        exact MeasurableEquiv.map_apply e _
      _ = (μ n : Measure (D T E)) {p | ∃ t, p t ∉ K} := by
        congr 1
        ext p
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨t, fun hp => ht ⟨(p t : E), hp, rfl⟩⟩
        · rintro ⟨t, ht⟩
          refine ⟨t, fun hp => ?_⟩
          obtain ⟨y, hy, heq⟩ := hp
          exact ht (heq ▸ hy)
      _ ≤ ENNReal.ofReal η := hN n hn
  have hnewmod : ∀ ε > 0, ∀ η > 0, ∃ δ, 0 < δ ∧ δ < T ∧
      ∃ N, ∀ n ≥ N, (ν n : Measure (D T (ProperState E)))
        {p | ε < cadlagModulus p δ} ≤ ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨K, hK, hKevent⟩ := hcompact (η / 2) (half_pos hη)
    obtain ⟨a, ha, hclose⟩ := Metric.mem_uniformity_dist.mp
      (hK.uniformContinuousAt_of_continuousAt properStateHomeomorph.symm
        (fun _ _ => properStateHomeomorph.symm.continuous.continuousAt)
        (Metric.dist_mem_uniformity (half_pos hε)))
    obtain ⟨δ, hδ, hδT, hmodevent⟩ := hmod (a / 2) (half_pos ha) (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hKevent.and hmodevent)
    refine ⟨δ, hδ, hδT, N, fun n hn => ?_⟩
    have hnK := (hN n hn).1
    have hnmod := (hN n hn).2
    calc
      (ν n : Measure (D T (ProperState E))) {p | ε < cadlagModulus p δ} =
          (μ n : Measure (D T E)) (e ⁻¹' {p | ε < cadlagModulus p δ}) := by
        rw [pushPathLaw_toMeasure]
        exact MeasurableEquiv.map_apply e _
      _ ≤ (μ n : Measure (D T E)) ({p | ∃ t, p t ∉ K} ∪
          {p | a / 2 < cadlagModulus p δ}) := by
        apply measure_mono
        intro p hp
        by_cases hpK : ∃ t, p t ∉ K
        · exact Or.inl hpK
        · apply Or.inr
          by_contra hmodbad
          have hpvalues : ∀ t, p t ∈ K := by
            intro t
            by_contra ht
            exact hpK ⟨t, ht⟩
          have hmodlt : cadlagModulus p δ < a :=
            (le_of_not_gt hmodbad).trans_lt (half_lt_self ha)
          have hclose' : ∀ {x y : E}, dist x y < a → x ∈ K →
              dist (properStateHomeomorph.symm x : ProperState E)
                (properStateHomeomorph.symm y : ProperState E) < ε / 2 := by
            intro x y hxy hx
            exact hclose hxy hx
          have hle := path_modulus_le (E := E) hclose' p hpvalues hδ hδT hmodlt
          exact (not_lt_of_ge (hle.trans (half_le_self hε.le))) hp
      _ ≤ (μ n : Measure (D T E)) {p | ∃ t, p t ∉ K} +
          (μ n : Measure (D T E)) {p | a / 2 < cadlagModulus p δ} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hnK hnmod
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le]
        congr 1
        ring
  have htight : IsTightMeasureSet (Set.range fun n => (ν n : Measure (D T (ProperState E)))) :=
    BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus_eventually
      (fun n => (ν n : Measure (D T (ProperState E))))
      (fun _ => isTightMeasureSet_singleton) hbdd hnewmod
  have hback := htight.map (pathStateHomeomorph (E := E) T).symm.continuous
  apply hback.subset
  rintro m ⟨n, rfl⟩
  refine ⟨(ν n : Measure (D T (ProperState E))), ⟨n, rfl⟩, ?_⟩
  change Measure.map (pathStateHomeomorph (E := E) T).symm
      (Measure.map (pathStateHomeomorph (E := E) T) (μ n : Measure (D T E))) = μ n
  exact MeasurableEquiv.map_symm_map e

end Transport

end BGW.Probability.Feller.PathLawConvergence

