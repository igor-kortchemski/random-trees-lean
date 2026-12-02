/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRaw
public import BGW.BranchingRandomWalk.CriticalDaryLadderNermanAuxRecords
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxBounds

/-!
# Path regularity of the selected critical `d`-ary characteristics

Almost surely every original and every filler strict-record litter is finite. On that event each
selected weighted crossing path has one-sided limits and is right-continuous, and a weight with
values in `[0, 1]` before the crossing bounds the root envelope by the root litter size.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace BGW.BranchingRandomWalk
open BGW.LocallyFinite
open AddressedNermanRatio
open AddressedNermanRatio.BranchingProcess
namespace CriticalDaryLadderNermanAux

/-- Almost surely every original litter and every filler litter is finite. -/
theorem darySample_ae_finite (d : ℕ) (hd : 2 ≤ d) :
    ∀ᵐ p ∂(fieldLaw (sharedShiftCriticalDaryLaw d hd)).prod
        (Measure.infinitePi fun _ : Address => fieldLaw (sharedShiftCriticalDaryLaw d hd)),
      (∀ u, (ladderChildren p.1 u).Finite) ∧ ∀ v u, (ladderChildren (p.2 v) u).Finite := by
  let P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  let Q := Measure.infinitePi (fun _ : Address => P)
  have hf : ∀ᵐ w ∂P, ∀ u, (ladderChildren w u).Finite := ae_daryLadderChildren_finite d hd
  have h₁ : ∀ᵐ p ∂P.prod Q, ∀ u, (ladderChildren p.1 u).Finite := by
    have hfst : (P.prod Q).map Prod.fst = P := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hfst] at hf
    exact ae_of_ae_map measurable_fst.aemeasurable hf
  have h₂ : ∀ᵐ p ∂P.prod Q, ∀ v u, (ladderChildren (p.2 v) u).Finite := by
    rw [ae_all_iff]
    intro v
    have hmap : (P.prod Q).map (fun p => p.2 v) = P := by
      change (P.prod Q).map ((fun f => f v) ∘ Prod.snd) = P
      rw [← Measure.map_map (measurable_pi_apply v) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval _ _
    rw [← hmap] at hf
    exact ae_of_ae_map ((measurable_pi_apply v).comp measurable_snd).aemeasurable hf
  exact h₁.and h₂

/-- Each selected datum is a raw datum of the original field or of one filler, and it reads a
finite litter on the event where all original and filler litters are finite. -/
theorem darySelectedJointDatum_exists_raw (d : ℕ) (p : LadderSample) (u : Address) :
    ∃ r a, darySelectedJointDatum d p u = daryRawJointDatum d r a ∧
      (((∀ v, (ladderChildren p.1 v).Finite) ∧ ∀ i v, (ladderChildren (p.2 i) v).Finite) →
        (ladderChildren r a).Finite) := by
  classical
  by_cases hp : Present (tree (daryRawJointField d p.1)) u
  · refine ⟨p.1, rawAddress p.1 u, ?_, fun h => h.1 _⟩
    unfold darySelectedJointDatum
    rw [ite_eq_left hp]
  · refine ⟨p.2 u, [], ?_, fun h => h.2 _ _⟩
    unfold darySelectedJointDatum
    rw [ite_eq_right hp]

/-- At the root the selected datum is the raw root datum of the original field. -/
theorem darySelectedJointDatum_nil (d : ℕ) (p : LadderSample) :
    darySelectedJointDatum d p [] = daryRawJointDatum d p.1 [] := by
  simp [darySelectedJointDatum, rawAddress, address]

/-- On finite litters every selected weighted crossing path is a right-continuous D-path. -/
theorem darySelected_paths (d : ℕ) (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (daryRawJointDatum d r a) = daryWeightedCrossing d r K a)
    (hK : Continuous K) (p : LadderSample)
    (hp : (∀ v, (ladderChildren p.1 v).Finite) ∧ ∀ i v, (ladderChildren (p.2 i) v).Finite)
    (u : Address) :
    DPath (F (darySelectedJointDatum d p u)) ∧ ∀ t : ℝ,
      Tendsto (F (darySelectedJointDatum d p u)) (𝓝[>] t)
        (𝓝 (F (darySelectedJointDatum d p u) t)) := by
  obtain ⟨r, a, he, hfin⟩ := darySelectedJointDatum_exists_raw d p u
  rw [he, hF]
  exact daryWeightedCrossing_limits d r K a hK (hfin hp)

/-- A weight in `[0, 1]` before crossing bounds the root envelope by the root litter size. -/
theorem darySelected_envelope_le (d : ℕ) (F : LadderDatum → ℝ → ℝ) (K : ℝ → ℝ)
    (hF : ∀ r a, F (daryRawJointDatum d r a) = daryWeightedCrossing d r K a)
    (h0 : ∀ x < 0, 0 ≤ K x) (h1 : ∀ x < 0, K x ≤ 1) (p : LadderSample)
    (hp : (ladderChildren p.1 []).Finite) :
    (⨆ t : ℝ, ENNReal.ofReal (F (darySelectedJointDatum d p []) t)) ≤
      ((darySelectedJointDatum d p []).1.1 : ℝ≥0∞) := by
  classical
  have hcard : (darySelectedJointDatum d p []).1.1 = hp.toFinset.card := by
    rw [darySelectedJointDatum_nil]
    simp [daryRawJointDatum, daryLadderReproduction, ladderChildrenList, hp]
  have he : (⨆ x : ℝ, ENNReal.ofReal (daryWeightedCrossing d p.1 K [] x)) ≤
      ENNReal.ofReal (1 * (hp.toFinset.card : ℝ)) :=
    crossing_envelope_le hp (fun v => daryLadderAge d [] v p.1)
      (fun t v => K (t - daryLadderAge d [] v p.1)) zero_le_one
      (fun _ _ _ h => h0 _ (sub_neg.mpr h)) (fun _ _ _ h => h1 _ (sub_neg.mpr h))
  rw [hcard, darySelectedJointDatum_nil, hF, ← ENNReal.ofReal_natCast]
  simpa only [one_mul] using he

/-- The total mass of a litter measure is its litter size. -/
theorem daryLitterMeasure_univ (r : Reproduction) :
    AddressedReproduction.litterMeasure r Set.univ = (r.1 : ℝ≥0∞) := by
  rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply]
  simp

end CriticalDaryLadderNermanAux
end BGW.BranchingRandomWalk
