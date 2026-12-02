/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Four-point inequalities for distances defined by tail integrals

The integrals before separation give symmetric shared lengths. Their minimum inequality
uses the transitivity of agreement up to each time, so separation need not persist.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BGW.Fragmentation.SampledCutDistances

private theorem sharedLength_pair_of_le {I : Type*} (g : I → I → ℝ)
    (hs : ∀ i j, g i j = g j i) (ht : ∀ i j k, min (g i j) (g j k) ≤ g i k)
    {a b c d : I} (hab : g a b ≤ g c d) :
    min (g a c + g b d) (g a d + g b c) ≤ g a b + g c d := by
  have hc : g a c ≤ g a b ∨ g b c ≤ g a b := by
    simpa only [hs c b, min_le_iff] using ht a c b
  have hd : g a d ≤ g a b ∨ g b d ≤ g a b := by
    simpa only [hs d b, min_le_iff] using ht a d b
  have ha : g a c ≤ g c d ∨ g a d ≤ g c d := by
    simpa only [hs c a, min_le_iff] using ht c a d
  have hb : g b c ≤ g c d ∨ g b d ≤ g c d := by
    simpa only [hs c b, min_le_iff] using ht c b d
  apply min_le_iff.mpr
  rcases hc with hac | hbc
  · rcases hb with hbc | hbd
    · rcases hd with had | hbd
      · exact Or.inr (add_le_add had hbc)
      · exact Or.inl (add_le_add hac (hbd.trans hab))
    · exact Or.inl (add_le_add hac hbd)
  · rcases ha with hac | had
    · rcases hd with had | hbd
      · exact Or.inr (add_le_add had (hbc.trans hab))
      · exact Or.inl (by linarith only [hac, hbd])
    · exact Or.inr (by linarith only [had, hbc])

private theorem sharedLength_pair {I : Type*} (g : I → I → ℝ)
    (hs : ∀ i j, g i j = g j i) (ht : ∀ i j k, min (g i j) (g j k) ≤ g i k)
    (a b c d : I) :
    min (g a c + g b d) (g a d + g b c) ≤ g a b + g c d := by
  rcases le_total (g a b) (g c d) with h | h
  · exact sharedLength_pair_of_le g hs ht h
  · simpa only [hs c a, hs d b, hs c b, hs d a, add_comm (g b c) (g a d),
      add_comm (g c d) (g a b)] using
      sharedLength_pair_of_le g hs ht (a := c) (b := d) (c := a) (d := b) h

private def before (t : ℝ≥0∞) : Set ℝ :=
  {s | 0 ≤ s ∧ ENNReal.ofReal s < t}

private theorem measurableSet_before (t : ℝ≥0∞) : MeasurableSet (before t) :=
  measurableSet_Ici.inter (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

private theorem before_subset (t : ℝ≥0∞) : before t ⊆ Set.Ici 0 :=
  fun _ hs => hs.1

/-- Symmetric first-disagreement times with transitive common prefixes give a four-point
inequality by integrating the sum of the two masses from first disagreement onwards. -/
private theorem fourPoint_of_tailIntegral {I : Type*}
    (m : I → ℝ → ℝ) (τ : I → I → ℝ≥0∞)
    (hm : ∀ i, IntegrableOn (m i) (Set.Ici 0)) (hnonneg : ∀ i s, 0 ≤ m i s)
    (hs : ∀ i j, τ i j = τ j i) (ht : ∀ i j k, min (τ i j) (τ j k) ≤ τ i k)
    (heq : ∀ i j s, 0 ≤ s → ENNReal.ofReal s < τ i j → m i s = m j s)
    (D : I → I → ℝ) (hD : ∀ i j, D i j =
      ∫ s in {s : ℝ | 0 ≤ s ∧ τ i j ≤ ENNReal.ofReal s}, m i s + m j s)
    (a b c d : I) : D a b + D c d ≤ max (D a c + D b d) (D a d + D b c) := by
  let height i := ∫ s in Set.Ici 0, m i s
  let partialHeight i t := ∫ s in before t, m i s
  let g i j := partialHeight i (τ i j)
  have hprefix : ∀ i, Monotone (partialHeight i) := by
    intro i t u htu
    apply setIntegral_mono_set ((hm i).mono_set (before_subset u))
      (Filter.Eventually.of_forall (hnonneg i))
    exact Filter.Eventually.of_forall fun s (hs : s ∈ before t) =>
      show s ∈ before u from ⟨hs.1, hs.2.trans_le htu⟩
  have hsymm i j : g i j = g j i := by
    change partialHeight i (τ i j) = partialHeight j (τ j i)
    rw [← hs i j]
    exact setIntegral_congr_fun (measurableSet_before _) fun s h => heq i j s h.1 h.2
  have hmin i j k : min (g i j) (g j k) ≤ g i k := by
    have hh := ht i j k
    rcases le_total (τ i j) (τ j k) with h | h
    · exact (min_le_left _ _).trans (hprefix i (by rwa [min_eq_left h] at hh))
    · apply (min_le_right _ _).trans
      rw [hsymm j k, hsymm i k]
      apply hprefix k
      rw [hs k j, hs k i]
      rwa [min_eq_right h] at hh
  have hdist i j : D i j = height i + height j - 2 * g i j := by
    have hset : Set.Ici 0 \ before (τ i j) =
        {s : ℝ | 0 ≤ s ∧ τ i j ≤ ENNReal.ofReal s} := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_Ici, before, Set.mem_ofPred_eq]
      exact and_congr_right fun h => by simp [h]
    have hadd : IntegrableOn (fun s => m i s + m j s) (Set.Ici 0) := (hm i).add (hm j)
    rw [hD, ← hset, setIntegral_sdiff (measurableSet_before _) hadd
      (before_subset _), integral_add (hm i) (hm j),
      integral_add ((hm i).mono_set (before_subset _)) ((hm j).mono_set (before_subset _))]
    have hp : (∫ s in before (τ i j), m j s) = g i j := by
      apply setIntegral_congr_fun (measurableSet_before _)
      intro s h
      exact (heq i j s h.1 h.2).symm
    rw [hp]
    change height i + height j - (g i j + g i j) = _
    ring
  simp only [hdist, le_max_iff]
  rcases min_le_iff.mp (sharedLength_pair g hsymm hmin a b c d) with h | h
  · left
    linarith only [h]
  · right
    linarith only [h]


end BGW.Fragmentation.SampledCutDistances

namespace BGW.Fragmentation

section Distances

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Four-point inequality for integrable target masses, including coincident and
never-separated targets. The rooted products integrate common mass before separation.
[KortchemskiThevenin2023]:371--374. -/
theorem sampledCutDistance_fourPoint {ι : Type*} (μ : FiniteMeasure X)
    (P : ℝ → Set X) (U : ι → X)
    (hfin : ∀ i, IntegrableOn (fun s => fullComponentMass μ P s (U i)) (Set.Ici 0))
    (a b c d : Option ι) :
    sampledCutDistance μ P U a b + sampledCutDistance μ P U c d ≤
      max (sampledCutDistance μ P U a c + sampledCutDistance μ P U b d)
        (sampledCutDistance μ P U a d + sampledCutDistance μ P U b c) := by
  let m : Option ι → ℝ → ℝ
    | none => fun _ => 0
    | some i => fun s => fullComponentMass μ P s (U i)
  let τ : Option ι → Option ι → ℝ≥0∞
    | some i, some j => firstSeparation P (U i) (U j)
    | _, _ => 0
  have hτ i j : τ i j = τ j i := by
    cases i <;> cases j <;> simp [τ, firstSeparation_comm]
  have hmin (i j k : ι) :
      min (firstSeparation P (U i) (U j)) (firstSeparation P (U j) (U k)) ≤
        firstSeparation P (U i) (U k) := by
    apply le_sInf
    rintro _ ⟨s, ⟨hs, hne⟩, rfl⟩
    by_contra h
    obtain ⟨hij, hjk⟩ := lt_min_iff.mp (lt_of_not_ge h)
    exact hne ((fullComponent_eq_of_lt_firstSeparation hs hij).trans
      (fullComponent_eq_of_lt_firstSeparation hs hjk))
  refine SampledCutDistances.fourPoint_of_tailIntegral m τ ?_ ?_ hτ ?_ ?_ _ ?_
    a b c d
  · intro i
    cases i with
    | none => exact integrableOn_zero
    | some i => exact hfin i
  · intro i s
    cases i with
    | none => exact le_rfl
    | some i => exact measureReal_nonneg
  · intro i j k
    have hleft (t : ℝ≥0∞) : min 0 t = 0 := min_eq_left zero_le
    have hright (t : ℝ≥0∞) : min t 0 = 0 := min_eq_right zero_le
    cases i <;> cases j <;> cases k <;> simp only [τ, hleft, hright, zero_le]
    exact hmin _ _ _
  · intro i j s hs hlt
    cases i <;> cases j <;> simp only [τ, ENNReal.not_lt_zero] at hlt
    exact fullComponentMass_eq_of_lt_firstSeparation μ hs hlt
  · intro i j
    cases i <;> cases j <;>
      simp [m, τ, sampledCutDistance, rootCutDistance, pairCutDistance] <;> rfl

end Distances

end BGW.Fragmentation
