/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Convergence
public import BGW.Laminations.ContinuousCodingMeasurable

/-!
# Measurability of countable coded ranges

Singleton chord relations vary continuously for the Hausdorff topology. Consequently a countable
range of measurable chord pairs codes a measurable nonempty compact subset of the closed disk.
-/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace

namespace BGW.Laminations

noncomputable section

private noncomputable def codedRangeChordPoint
    (x : (unitInterval × unitInterval) × unitInterval) : ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

private theorem continuous_codedRangeChordPoint : Continuous codedRangeChordPoint := by
  unfold codedRangeChordPoint
  fun_prop

private noncomputable def codedSingletonAux (p : unitInterval × unitInterval) :
    NonemptyCompacts ClosedDisk :=
  {boundaryPoint 0} ⊔ (({p} : NonemptyCompacts (unitInterval × unitInterval)) ×ˢ
    (⊤ : NonemptyCompacts unitInterval)).map codedRangeChordPoint
      continuous_codedRangeChordPoint

private theorem continuous_codedSingletonAux : Continuous codedSingletonAux := by
  unfold codedSingletonAux
  apply Continuous.sup continuous_const
  exact continuous_codedRangeChordPoint.nonemptyCompacts_map.comp
    (NonemptyCompacts.continuous_prod.comp
      (NonemptyCompacts.continuous_singleton.prodMk continuous_const))

private theorem coe_codedSingletonAux (p : unitInterval × unitInterval) :
    (codedSingletonAux p : Set ClosedDisk) = codedSet {p} := by
  ext z
  constructor
  · rintro (hz | ⟨⟨q, u⟩, ⟨hq, -⟩, rfl⟩)
    · exact Or.inl (by simpa [chord] using congrArg Subtype.val hz)
    · have hqp : q = p := by simpa using hq
      subst q
      exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨rfl,
        show codedRangeChordPoint (p, u) ∈ chord p.1 p.2 from
          ⟨1 - (u : ℝ), (u : ℝ), sub_nonneg.mpr u.2.2, u.2.1,
            sub_add_cancel _ _, rfl⟩⟩⟩)
  · intro hz
    rcases hz with hz | hz
    · exact Or.inl (Subtype.ext (by simpa [chord] using hz))
    · obtain ⟨q, hq, hz⟩ := Set.mem_iUnion₂.mp hz
      have hqp : q = p := by simpa using hq
      subst q
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
      rw [segment_eq_image] at hz
      obtain ⟨v, hv, hzu⟩ := hz
      let u : unitInterval := ⟨v, hv.1, hv.2⟩
      have hz' : z = codedRangeChordPoint (p, u) := Subtype.ext hzu.symm
      subst z
      exact Or.inr ⟨(p, u), ⟨by simp, Set.mem_univ _⟩, rfl⟩

/-- Singleton relation coding is continuous for the Hausdorff topology. -/
theorem continuous_codedSingleton :
    Continuous (fun p : unitInterval × unitInterval =>
      codedCompactsOfRelation ({p} : Set (unitInterval × unitInterval))) := by
  rw [show (fun p : unitInterval × unitInterval => codedCompactsOfRelation {p}) =
      codedSingletonAux by
    funext p
    apply NonemptyCompacts.ext
    change closure (codedSet {p}) = (codedSingletonAux p : Set ClosedDisk)
    rw [coe_codedSingletonAux]
    exact (isCompact_codedSet_of_isClosed isClosed_singleton).isClosed.closure_eq]
  exact continuous_codedSingletonAux

/-- Distance to a nonempty indexed coded range is the infimum of distances to singleton
codings. -/
theorem infDist_codedRange {ι : Type*} [Nonempty ι]
    (p : ι → unitInterval × unitInterval) (z : ClosedDisk) :
    Metric.infDist z (codedCompactsOfRelation (range p) : Set ClosedDisk) =
      ⨅ i, Metric.infDist z (codedCompactsOfRelation {p i} : Set ClosedDisk) := by
  have hne (E : Set (unitInterval × unitInterval)) : (codedSet E).Nonempty :=
    ⟨boundaryPoint 0, Or.inl (by simp [chord])⟩
  have hset : codedSet (range p) = ⋃ i, codedSet {p i} := by
    ext w
    constructor
    · rintro (hw | hw)
      · let i : ι := Classical.choice inferInstance
        exact Set.mem_iUnion.mpr ⟨i, Or.inl hw⟩
      · obtain ⟨q, hq, hw⟩ := Set.mem_iUnion₂.mp hw
        obtain ⟨i, hi⟩ := hq
        exact Set.mem_iUnion.mpr ⟨i, Or.inr (Set.mem_iUnion.mpr
          ⟨q, Set.mem_iUnion.mpr ⟨hi.symm, hw⟩⟩)⟩
    · intro hw
      obtain ⟨i, hw⟩ := Set.mem_iUnion.mp hw
      rcases hw with hw | hw
      · exact Or.inl hw
      · obtain ⟨q, hq, hw⟩ := Set.mem_iUnion₂.mp hw
        have hqp : q = p i := by simpa using hq
        subst q
        exact Or.inr (Set.mem_iUnion.mpr ⟨p i, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hw⟩⟩)
  change Metric.infDist z (closure (codedSet (range p))) =
    ⨅ i, Metric.infDist z (closure (codedSet {p i}))
  simp_rw [Metric.infDist_closure]
  rw [hset]
  simp only [Metric.infDist, Metric.infEDist_iUnion]
  exact ENNReal.toReal_iInf fun i => Metric.infEDist_ne_top (hne {p i})

/-- A countable range of measurable coded pairs gives a measurable nonempty compact. -/
theorem measurable_codedRange {α ι : Type*} [MeasurableSpace α] [Countable ι]
    [Nonempty ι] {p : ι → α → unitInterval × unitInterval}
    (hp : ∀ i, Measurable (p i)) :
    @Measurable α (NonemptyCompacts ClosedDisk) _ (borel _)
      (fun a => codedCompactsOfRelation (range (fun i => p i a))) := by
  let _ : MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _
  let _ : BorelSpace (NonemptyCompacts ClosedDisk) := ⟨rfl⟩
  apply BrownianAux.measurable_of_measurable_infDist
  intro z
  simp_rw [infDist_codedRange]
  apply Measurable.iInf
  intro i
  have hi : @Measurable α (NonemptyCompacts ClosedDisk) _ (borel _)
      (fun a => codedCompactsOfRelation {p i a}) :=
    continuous_codedSingleton.measurable.comp (hp i)
  exact (NonemptyCompacts.lipschitz_infDist_const z).continuous.measurable.comp
    hi

end

end BGW.Laminations
