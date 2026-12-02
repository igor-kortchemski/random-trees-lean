/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.WalkCyclic
import BGW.StableTrees.LeafConditioning.LeafLimits.VervaatLaw
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs

/-!
# Arbitrary-mark bridge paths and the Vervaat identity

The first-`n`-mark stopping word determines a step path normalized by its own random length. Its
Vervaat transform agrees, at a first hit ending at `-1`, with the step path of the transformed
word. The conditional word laws then give the corresponding arbitrary-mark path law.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter BGW BGW.LocallyFinite
open BGW.StableTrees BGW.StableTrees.LeafConditioning.Vervaat.Cyclic
open scoped ENNReal NNReal Topology

noncomputable section

/-- The walk step path at the first `n`-th `A`-mark, normalized by its own random stopping time.
If that time is absent, the clock takes its junk value zero and the stopped word is empty; the
path is then identically zero on `[0, 1]`, as it is at the genuine zero hit for `n = 0`. The value
`B 0` is unrestricted, and division by `B k = 0` gives the zero path. -/
def aBridgeWalkPath (A : Set ℕ) (B : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℕ) :
    Skorokhod.D 1 ℝ :=
  Skorokhod.stepPath (walkWord ω (aMarkTime A n ω)) (B (aMarkTime A n ω))

/-- The random-length arbitrary-mark bridge path is measurable. -/
theorem measurable_aBridgeWalkPath (A : Set ℕ) (B : ℕ → ℝ) (n : ℕ) :
    Measurable (aBridgeWalkPath A B n) := by
  exact measurable_comp_nat (G := fun k ω => Skorokhod.stepPath (walkWord ω k) (B k))
    (measurable_aMarkTime A n) (fun k => measurable_stepPath_walkWord k (B k))

/-- The complete Vervaat word stopped at the first `n`-th `A`-mark. When the natural-valued clock
is zero, whether because no hit exists or at the genuine zero hit for `n = 0`, the stopped word is
empty, and so is its Vervaat transform. -/
def aWalkVWord (A : Set ℕ) (n : ℕ) (ω : ℕ → ℕ) : List ℤ :=
  vervaat (walkWord ω (aMarkTime A n ω))

/-- A first-hit witness identifies the stopped Vervaat word and distinguishes it from the clock's
junk branch. -/
theorem aWalkVWord_eq_of_isAMarkTime {A : Set ℕ} {n : ℕ} {ω : ℕ → ℕ} {k : ℕ}
    (hk : IsAMarkTime A n ω k) :
    aWalkVWord A n ω = vervaat (walkWord ω k) := by
  simp only [aWalkVWord, aMarkTime_eq hk]

/-- A first-hit witness retains the actual random length through the Vervaat transform. -/
theorem length_aWalkVWord_of_isAMarkTime {A : Set ℕ} {n : ℕ} {ω : ℕ → ℕ} {k : ℕ}
    (hk : IsAMarkTime A n ω k) :
    (aWalkVWord A n ω).length = k := by
  rw [aWalkVWord_eq_of_isAMarkTime hk, length_vervaat]
  simp [walkWord]

private theorem measurable_vervaat_walkWord [MeasurableSpace (List ℤ)] (k : ℕ) :
    Measurable (fun ω : ℕ → ℕ => vervaat (walkWord ω k)) := by
  let R : (ℕ → ℕ) → (Fin k → ℕ) := fun ω i => ω i
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (i : ℕ)
  let F : (Fin k → ℕ) → List ℤ := fun x =>
    vervaat (walkWord (fun i => if h : i < k then x ⟨i, h⟩ else 0) k)
  have hFR : (fun ω : ℕ → ℕ => vervaat (walkWord ω k)) = F ∘ R := by
    funext ω
    simp only [Function.comp_apply, F, R]
    congr 1
    unfold walkWord
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    simp [hi]
  rw [hFR]
  exact (measurable_of_countable F).comp hR

/-- The stopped Vervaat word is measurable for any measurable structure on integer words. -/
theorem measurable_aWalkVWord [MeasurableSpace (List ℤ)] (A : Set ℕ) (n : ℕ) :
    Measurable (aWalkVWord A n) := by
  exact measurable_comp_nat (G := fun k ω => vervaat (walkWord ω k))
    (measurable_aMarkTime A n) measurable_vervaat_walkWord

/-- At an actual first hit ending at `-1`, continuous-time Vervaat transformation of the
random-length walk path is the step path of the stopped Vervaat word at the same scale `B k`.
This is the deterministic adapter behind Corollary 6.7 of [Kortchemski2012], with the first-hit
witness retained. Positivity of `B` is needed only at the actual length `k`. -/
theorem vervaatD_aBridgeWalkPath_eq_stepPath_aWalkVWord
    (B : ℕ → ℝ) {A : Set ℕ} {n : ℕ} {ω : ℕ → ℕ} {k : ℕ}
    (hk : IsAMarkTime A n ω k) (hs : walkSum ω k = -1) (hBk : 0 < B k) :
    Skorokhod.vervaatD (aBridgeWalkPath A B n ω) =
      Skorokhod.stepPath (aWalkVWord A n ω) (B k) := by
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp [walkSum] at hs
    · exact h
  have hlen : (walkWord ω k).length = k := by simp [walkWord]
  have hneg : ∃ j, 1 ≤ j ∧ j ≤ (walkWord ω k).length ∧
      ((walkWord ω k).take j).sum < 0 :=
    ⟨k, hk1, hlen.ge, by rw [List.take_of_length_le hlen.le, sum_walkWord, hs]; norm_num⟩
  simp only [aBridgeWalkPath, aWalkVWord, aMarkTime_eq hk]
  exact LeafLimits.VervaatLaw.vervaatD_stepPath_vervaat hneg hBk

private theorem measurable_treeIncrements [MeasurableSpace (List ℤ)] :
    Measurable PathTail.treeIncrements := by
  exact measurable_of_eq_of_not_finiteVertices fun τ τ' h h' => by
    simp [PathTail.treeIncrements, h, h']

private theorem treeIncrements_toLocallyFinite (t : PlaneTree) :
    PathTail.treeIncrements t.toLocallyFinite = t.increments := by
  rw [PathTail.treeIncrements, dite_eq_left t.finiteVertices_toLocallyFinite]
  change (PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t)).increments = _
  rw [Equiv.symm_apply_apply]

/-- Under positive admissible arbitrary-mark conditioning, the complete tree increment-word law is
the conditional law of the stopped Vervaat word, where `(iidWalk μ)[|bridgeAtAMark A n]` is the
normalized conditional law (Mathlib `cond`; positive mass by admissibility). The first-hit bridge
event remains on the right; no fixed-length or last-mark condition is imposed on the rotated
word. -/
theorem zetaATreeLaw_map_treeIncrements_eq_iidWalk_cond_map_aWalkVWord
    [MeasurableSpace (List ℤ)] [DiscreteMeasurableSpace (List ℤ)]
    (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hadm : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map PathTail.treeIncrements =
      ((iidWalk μ)[|bridgeAtAMark A n]).map (aWalkVWord A n) := by
  rw [coe_zetaATreeLaw hadm, zetaAEvent_eq_finiteVertices]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply measurable_treeIncrements (measurableSet_singleton x),
    Measure.map_apply (measurable_aWalkVWord A n) (measurableSet_singleton x)]
  have e1 : ((bienaymeLaw μ.toMeasure)[|{T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)}])
      (PathTail.treeIncrements ⁻¹' {x}) =
      ((bienaymeLaw μ.toMeasure)[|{T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)}])
        (treeWordAMarks A n x) := by
    have hm : MeasurableSet {T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)} := by
      rw [← zetaAEvent_eq_finiteVertices]
      exact measurableSet_zetaAEvent A n
    rw [cond_apply hm, cond_apply hm]
    congr 2
    ext τ
    constructor
    · rintro ⟨⟨hτ, hnτ⟩, hx⟩
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff τ).mpr hτ
      refine ⟨⟨t.finiteVertices_toLocallyFinite, hnτ⟩, t, rfl, ?_, ?_⟩
      · change PathTail.treeIncrements t.toLocallyFinite = x at hx
        simpa only [treeIncrements_toLocallyFinite] using hx
      · change GeneralA.Marked.treeACount A t = n
        simpa only [GeneralA.MarkedLaw.zetaA_toLocallyFinite, ENat.natCast_inj] using hnτ
    · rintro ⟨hT, t, rfl, hx, -⟩
      refine ⟨hT, ?_⟩
      change PathTail.treeIncrements t.toLocallyFinite = x
      simpa only [treeIncrements_toLocallyFinite] using hx
  have e2 : ((iidWalk μ)[|bridgeAtAMark A n]) (aWalkVWord A n ⁻¹' {x}) =
      ((iidWalk μ)[|bridgeAtAMark A n]) (vervaatAtAMark A n x) := by
    rw [cond_apply (measurableSet_bridgeAtAMark A n),
      cond_apply (measurableSet_bridgeAtAMark A n)]
    congr 2
    ext ω
    constructor
    · rintro ⟨⟨k, hk, hs⟩, hx⟩
      exact ⟨⟨k, hk, hs⟩, k, hk, hs, (aWalkVWord_eq_of_isAMarkTime hk).symm.trans hx⟩
    · rintro ⟨hb, k, hk, hs, hx⟩
      exact ⟨hb, (aWalkVWord_eq_of_isAMarkTime hk).trans hx⟩
  rw [e1, e2]
  simpa only [coe_zetaATreeLaw hadm, zetaAEvent_eq_finiteVertices] using
    (iidWalk_cond_vervaatAtAMark_eq_zetaATreeLaw_treeWordAMarks μ A hn hadm x).symm

/-- The conditional full-word identity retains the actual random total size, with the normalized
conditional law `(iidWalk μ)[|bridgeAtAMark A n]` (Mathlib `cond`; positive mass by admissibility).
On the tree side the size is the length of the complete increment word; on the walk side it is the
witnessed first-hit time `aMarkTime`. -/
theorem zetaATreeLaw_map_treeIncrements_treeSize_eq_cond_aWalkVWord_aMarkTime
    [MeasurableSpace (List ℤ)] [DiscreteMeasurableSpace (List ℤ)]
    (μ : PMF ℕ) (A : Set ℕ) {n : ℕ} (hn : 1 ≤ n)
    (hadm : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map
        (fun τ => (PathTail.treeIncrements τ, treeSize τ)) =
      ((iidWalk μ)[|bridgeAtAMark A n]).map
        (fun ω => (aWalkVWord A n ω, aMarkTime A n ω)) := by
  have hT : ∀ᵐ τ ∂(zetaATreeLaw μ A n : Measure LocallyFinite.Tree),
      (PathTail.treeIncrements τ, treeSize τ) =
        (PathTail.treeIncrements τ, (PathTail.treeIncrements τ).length) := by
    rw [coe_zetaATreeLaw hadm]
    filter_upwards [ae_cond_mem (measurableSet_zetaAEvent A n)] with τ hτ
    obtain ⟨t, rfl, -⟩ := hτ
    simp [treeIncrements_toLocallyFinite, treeSize_toLocallyFinite, PlaneTree.length_increments]
  have hW : ∀ᵐ ω ∂((iidWalk μ)[|bridgeAtAMark A n]),
      (aWalkVWord A n ω, aMarkTime A n ω) =
        (aWalkVWord A n ω, (aWalkVWord A n ω).length) := by
    exact Filter.Eventually.of_forall fun ω => by simp [aWalkVWord, length_vervaat, walkWord]
  rw [Measure.map_congr hT, Measure.map_congr hW]
  calc
    _ = ((zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map
        PathTail.treeIncrements).map (fun x => (x, x.length)) :=
      (Measure.map_map (measurable_of_countable (fun x : List ℤ => (x, x.length)))
        measurable_treeIncrements).symm
    _ = (((iidWalk μ)[|bridgeAtAMark A n]).map (aWalkVWord A n)).map
        (fun x => (x, x.length)) := by
      rw [zetaATreeLaw_map_treeIncrements_eq_iidWalk_cond_map_aWalkVWord μ A hn hadm]
    _ = _ := Measure.map_map (measurable_of_countable (fun x : List ℤ => (x, x.length)))
      (measurable_aWalkVWord A n)

private local instance wordMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private local instance wordDiscreteMeasurableSpace : DiscreteMeasurableSpace (List ℤ) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private noncomputable def wordPath (B : ℕ → ℝ) (x : List ℤ) : Skorokhod.D 1 ℝ :=
  Skorokhod.stepPath x (B x.length)

/-- Arbitrary-mark Corollary 6.7 of [Kortchemski2012]: the Łukasiewicz path under the packaged
marked-tree law, normalized at the random total tree size, is the Vervaat transform of the bridge
walk path normalized at the actual first-hit time, under the normalized conditional law
`(iidWalk μ)[|bridgeAtAMark A n]` (Mathlib `cond`; positive mass by admissibility). -/
theorem zetaATreeLaw_map_rescaledLuka_eq_cond_vervaatD_aBridgeWalkPath
    (μ : PMF ℕ) (A : Set ℕ) (B : ℕ → ℝ) (hBpos : ∀ m, 1 ≤ m → 0 < B m)
    {n : ℕ} (hn : 1 ≤ n) (hadm : ZetaAAdmissible μ A n) :
    (zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map
        (fun τ => rescaledLuka (treeSize τ) (B (treeSize τ)) τ) =
      ((iidWalk μ)[|bridgeAtAMark A n]).map
        (fun ω => Skorokhod.vervaatD (aBridgeWalkPath A B n ω)) := by
  have hT : ∀ᵐ τ ∂(zetaATreeLaw μ A n : Measure LocallyFinite.Tree),
      rescaledLuka (treeSize τ) (B (treeSize τ)) τ = wordPath B (PathTail.treeIncrements τ) := by
    rw [coe_zetaATreeLaw hadm]
    filter_upwards [ae_cond_mem (measurableSet_zetaAEvent A n)] with τ hτ
    obtain ⟨t, rfl, -⟩ := hτ
    rw [rescaledLuka_eq_stepPath _ t.finiteVertices_toLocallyFinite]
    simp [wordPath, treeIncrements_toLocallyFinite, treeSize_toLocallyFinite,
      PlaneTree.length_increments]
  have hW : ∀ᵐ ω ∂((iidWalk μ)[|bridgeAtAMark A n]),
      Skorokhod.vervaatD (aBridgeWalkPath A B n ω) = wordPath B (aWalkVWord A n ω) := by
    filter_upwards [ae_cond_mem (measurableSet_bridgeAtAMark A n)] with ω hω
    obtain ⟨k, hk, hs⟩ := hω
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp [walkSum] at hs
      · exact h
    rw [vervaatD_aBridgeWalkPath_eq_stepPath_aWalkVWord B hk hs (hBpos k hk1)]
    simp [wordPath, length_aWalkVWord_of_isAMarkTime hk]
  have hwords := zetaATreeLaw_map_treeIncrements_eq_iidWalk_cond_map_aWalkVWord μ A hn hadm
  calc
    _ = (zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map
        (wordPath B ∘ PathTail.treeIncrements) := Measure.map_congr hT
    _ = ((zetaATreeLaw μ A n : Measure LocallyFinite.Tree).map
        PathTail.treeIncrements).map (wordPath B) :=
      (Measure.map_map measurable_from_top measurable_treeIncrements).symm
    _ = (((iidWalk μ)[|bridgeAtAMark A n]).map (aWalkVWord A n)).map (wordPath B) := by
      rw [hwords]
    _ = ((iidWalk μ)[|bridgeAtAMark A n]).map (wordPath B ∘ aWalkVWord A n) :=
      Measure.map_map measurable_from_top (measurable_aWalkVWord A n)
    _ = _ := (Measure.map_congr hW).symm

/-- Marking exactly the leaves recovers the original leaf clock, including its zero junk value when
no first hit exists. -/
theorem aMarkTime_singleton_zero (n : ℕ) (ω : ℕ → ℕ) :
    aMarkTime {0} n ω = markTime n ω := by
  have h (k : ℕ) : walkLeafCount (markIndicator {0} ω) k = walkLeafCount ω k := by
    rw [walkLeafCount_markIndicator]
    simp [walkACount, walkLeafCount]
  unfold aMarkTime markTime walkLeafTime
  simp only [h]

/-- Marking exactly the leaves recovers the existing random-length leaf bridge path. -/
theorem aBridgeWalkPath_singleton_zero (B : ℕ → ℝ) (n : ℕ) (ω : ℕ → ℕ) :
    aBridgeWalkPath {0} B n ω = bridgeWalkPath B n ω := by
  simp [aBridgeWalkPath, bridgeWalkPath, aMarkTime_singleton_zero]

/-- Marking exactly the leaves recovers the existing leaf stopped Vervaat word formula. -/
theorem aWalkVWord_singleton_zero (n : ℕ) (ω : ℕ → ℕ) :
    aWalkVWord {0} n ω = vervaat (walkWord ω (markTime n ω)) := by
  simp [aWalkVWord, aMarkTime_singleton_zero]

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
