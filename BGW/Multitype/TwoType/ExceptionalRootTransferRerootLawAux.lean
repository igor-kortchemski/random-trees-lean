/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferRerootPathAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferRerootAux
public import BGW.Skorokhod.Measurable

public import Mathlib.Probability.IdentDistrib

/-!
# Transported rerooted path laws

First-white-corner rerooting is an equivalence between positive count cells. The exact transported
weights therefore identify the reduced path law with the white residual path law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

/-- Pushforward from a discrete finite cell to the càdlàg path space. -/
@[no_expose]
noncomputable def finiteTreePathLaw {Ω : Type*} (μ : PMF Ω)
    (f : Ω → BGW.Skorokhod.D 1 ℝ) : ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  let _ : MeasurableSpace Ω := ⊤
  ⟨μ.toMeasure.map f, inferInstance⟩

/-- White coding-path law with the exact transported weights on the white-rooted cell. -/
@[no_expose]
noncomputable def ordinaryWhiteResidualPathLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rerootedWhiteRootNormalizer w N A) (B : ℝ) :
    ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  finiteTreePathLaw (rerootedWhiteRootPMF w N A h) fun t => whiteResidualPath t.1.tree B

/-- Law of the Łukasiewicz path of the reduced white subtree after rerooting, on the original
black-rooted cell. The hypothesis `_hA` excludes `A=0`, when the fallback encodes a leaf even
though there is no white vertex. -/
@[no_expose, nolint unusedArguments] noncomputable def ordinaryRerootedWhitePathLaw
    (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (_hA : 0 < A) (h : 0 < countNormalizer w .even N A) (B : ℝ) :
    ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  finiteTreePathLaw (countPMF w .even N A h) fun t =>
    BGW.Skorokhod.stepPath (reducedWhiteSubtree t.1.tree).increments B

private noncomputable def rerootCountCellEquiv (N A : ℕ) (hN : 0 < N) (hA : 0 < A) :
    CountCell .even N A ≃ CountCell .odd N A :=
  { toFun := fun t => ⟨⟨rerootFirstWhiteCorner t.1.tree, .odd⟩, rfl,
      (count_rerootFirstWhiteCorner t hA).1, (count_rerootFirstWhiteCorner t hA).2⟩
    invFun := fun t => ⟨⟨unrerootFirstWhiteCorner t.1.tree, .even⟩, rfl,
      (count_unrerootFirstWhiteCorner t hN).1, (count_unrerootFirstWhiteCorner t hN).2⟩
    left_inv := by
      intro t
      apply Subtype.ext
      apply TwoTypeTree.ext
      · exact unreroot_rerootFirstWhiteCorner t.1.tree
      · exact t.2.1.symm
    right_inv := by
      intro t
      apply Subtype.ext
      apply TwoTypeTree.ext
      · exact reroot_unrerootFirstWhiteCorner t.1.tree
      · exact t.2.1.symm }

private theorem map_rerootedWhiteRootPMF (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) (h : 0 < countNormalizer w .even N A) :
    (countPMF w .even N A h).map (rerootCountCellEquiv N A hN hA) =
      rerootedWhiteRootPMF w N A (rerootedWhiteRootNormalizer_pos w N A hN hA h) := by
  classical
  apply PMF.ext
  intro t
  rw [PMF.map_apply, tsum_fintype]
  simp only [← Equiv.symm_apply_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [countPMF_apply, rerootedWhiteRootPMF_apply, rerootedWhiteRootNormalizer_eq w N A hN hA]
  have he : rerootCountCellEquiv N A hN hA ((rerootCountCellEquiv N A hN hA).symm t) = t :=
    Equiv.apply_symm_apply _ _
  have hw := rerootedWhiteRootWeight_reroot w ((rerootCountCellEquiv N A hN hA).symm t)
  congr 1

/-- Identification with the white-rooted path law under the exactly transported weights.
Domination by the ordinary white-rooted law gives tail control from ordinary `prop:final` of
[FerayKortchemski2018] after colour exchange. -/
theorem ordinaryRerootedWhitePathLaw_eq (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hN : 0 < N) (hA : 0 < A) (h : 0 < countNormalizer w .even N A) (B : ℝ) :
    ordinaryRerootedWhitePathLaw w N A hA h B =
      ordinaryWhiteResidualPathLaw w N A
        (rerootedWhiteRootNormalizer_pos w N A hN hA h) B := by
  let _ : MeasurableSpace (CountCell .even N A) := ⊤
  let _ : MeasurableSpace (CountCell .odd N A) := ⊤
  apply Subtype.ext
  change (countPMF w .even N A h).toMeasure.map
      (fun t => BGW.Skorokhod.stepPath (reducedWhiteSubtree t.1.tree).increments B) =
    (rerootedWhiteRootPMF w N A
      (rerootedWhiteRootNormalizer_pos w N A hN hA h)).toMeasure.map
        (fun t => whiteResidualPath t.1.tree B)
  calc
    _ = ((countPMF w .even N A h).map
        (fun t => BGW.Skorokhod.stepPath (reducedWhiteSubtree t.1.tree).increments B)).toMeasure :=
      PMF.toMeasure_map _ _ (Measurable.of_discrete)
    _ = ((rerootedWhiteRootPMF w N A
        (rerootedWhiteRootNormalizer_pos w N A hN hA h)).map
          (fun t => whiteResidualPath t.1.tree B)).toMeasure := by
      apply congrArg PMF.toMeasure
      rw [← map_rerootedWhiteRootPMF w N A hN hA h, PMF.map_comp]
      apply congrArg (fun f : CountCell .even N A → BGW.Skorokhod.D 1 ℝ =>
        (countPMF w .even N A h).map f)
      funext t
      symm
      exact whiteResidualPath_reroot t B
    _ = _ := (PMF.toMeasure_map _ _ (Measurable.of_discrete)).symm

/-- Path law of the actual black residual coding path on an ordinary count cell. -/
@[no_expose]
noncomputable def ordinaryResidualPathLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < countNormalizer w .even N A) (B : ℝ) :
    ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  finiteTreePathLaw (countPMF w .even N A h) fun t => blackResidualPath t.1.tree B

/-- Path law of the actual black residual coding path on a shifted-root count cell. -/
@[no_expose]
noncomputable def shiftedResidualPathLaw (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) (B : ℝ) :
    ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) :=
  finiteTreePathLaw (shiftedRootCountLaw w N A h) fun t => blackResidualPath t.1.tree B

end BGW.Multitype.TwoType
