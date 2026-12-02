/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.LocallyFinite.RootModified
public import BGW.Probability.BridgeConvergence.TiltedA2

/-!
# The attached-size path and its exact conditioned law

The order of the components and the terminal jump are retained in the floor-step realization.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Classical
open BGW.Skorokhod (D realStepPath)
open BGW.Probability.BridgeConvergence (driftPath)

noncomputable section

variable {μ : Measure ℕ}

/-! ## Ordered attached sizes -/

/-- The size of the `(j+1)`-st attached child, or zero when no such child exists. -/
def attachedSize (t : PlaneTree) (j : ℕ) : ℕ :=
  (((PlaneTree.attachedForest t)[j]?).map PlaneTree.size).getD 0

/-- The ordered sum `Z_j = ξ_1 + ⋯ + ξ_j`, using the attached-forest size. -/
-- Past the forest length these sums saturate at the total size of the attached forest.
def attachedSizeSum (t : PlaneTree) (j : ℕ) : ℕ :=
  PlaneForest.size ((PlaneTree.attachedForest t).take j)

/-- The largest ordered attached-component size, with maximum zero on the empty forest. -/
def attachedSizeMax (t : PlaneTree) : ℕ :=
  largestRootSubtreeSize (PlaneTree.maxDegreeFringe t)

/-- The ordered attached-size path, centered by `Δ(t)s/γ` and normalized by `b`.
At `b = 0` this is the zero path; at `γ = 0` the drift is zero. -/
noncomputable def attachedSizeProcess (γ b : ℝ) (t : PlaneTree) : D 1 ℝ :=
  driftPath ((PlaneTree.maxDegree t : ℝ) / (γ * b))
    (realStepPath 1 (PlaneTree.maxDegree t) b (fun j => (attachedSize t j : ℝ)))

/-- Source formula at every time, including the terminal time `s = 1`. -/
theorem attachedSizeProcess_apply (γ b : ℝ) (t : PlaneTree) (s : Set.Icc (0 : ℝ) 1) :
    attachedSizeProcess γ b t s =
      ((attachedSizeSum t ⌊(PlaneTree.maxDegree t : ℝ) * (s : ℝ)⌋₊ : ℝ) -
        (PlaneTree.maxDegree t : ℝ) * (s : ℝ) / γ) / b := by
  have hlist : ∀ (ts : PlaneForest) (j : ℕ),
      (∑ i ∈ Finset.range j, ((((ts[i]?).map PlaneTree.size).getD 0 : ℕ) : ℝ)) =
        ((PlaneForest.size (ts.take j) : ℕ) : ℝ) := by
    intro ts j
    induction j generalizing ts with
    | zero => simp [PlaneForest.size]
    | succ j ih =>
      cases ts with
      | nil => simp [PlaneForest.size]
      | cons r ts =>
        rw [Finset.sum_range_succ']
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
          List.take_succ_cons, PlaneForest.size, List.map_cons, List.sum_cons,
          Nat.cast_add]
        simpa only [List.getElem?_cons_succ, PlaneForest.size] using
          (congrArg (fun x : ℝ => x + (r.size : ℝ)) (ih (ts := ts))).trans
            (add_comm _ _)
  have hsum (j : ℕ) :
      BGW.Probability.RealWalk.partialSum (fun i => (attachedSize t i : ℝ)) j =
        (attachedSizeSum t j : ℝ) := by
    simpa only [BGW.Probability.RealWalk.partialSum, attachedSize, attachedSizeSum] using
      hlist (PlaneTree.attachedForest t) j
  change BGW.Probability.RealWalk.partialSum (fun i => (attachedSize t i : ℝ))
      ⌊(PlaneTree.maxDegree t : ℝ) * (s : ℝ)⌋₊ / b -
    (PlaneTree.maxDegree t : ℝ) / (γ * b) * (s : ℝ) = _
  rw [hsum]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact atomic law of the size-conditioned attached-size path. -/
-- The atomic sum is the zero measure at a null size class and has mass one otherwise.
noncomputable def attachedSizeProcessLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    Measure (D 1 ℝ) :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    ((bienaymeLaw μ)[|sizeEvent n]) {t.1.toLocallyFinite} •
      Measure.dirac (attachedSizeProcess γ (B n) t.1)

private theorem decode_toLocallyFinite (t : PlaneTree) :
    (if h : FiniteVertices t.toLocallyFinite then
      PlaneTree.equivFiniteVertices.symm ⟨t.toLocallyFinite, h⟩ else PlaneTree.leaf) = t := by
  rw [dite_eq_left t.finiteVertices_toLocallyFinite]
  change PlaneTree.equivFiniteVertices.symm (PlaneTree.equivFiniteVertices t) = t
  rw [Equiv.symm_apply_apply]

private theorem measurable_attachedSizeProcess_decode (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    Measurable (fun T : LocallyFinite.Tree => attachedSizeProcess γ (B n)
      (if h : FiniteVertices T then
        PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf)) := by
  apply (measurable_const
    (a := attachedSizeProcess γ (B n) PlaneTree.leaf)).measurable_of_countable_ne
  apply (Set.countable_range PlaneTree.toLocallyFinite).mono
  intro T hT
  by_contra h
  have hi : ¬ FiniteVertices T := by
    simpa only [LocallyFinite.range_toLocallyFinite, Set.mem_ofPred_eq] using h
  exact hT (by simp [hi])

/-- The atomic path law is the pushforward of the actual size-conditioned tree law by measurable
finite-tree decoding. The proof checks every measurable path set using
`cond_sizeEvent_image_eq_tsum`; at a null size class both sides are zero. -/
theorem attachedSizeProcessLaw_eq_map [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    attachedSizeProcessLaw μ γ B n =
      ((bienaymeLaw μ)[|sizeEvent n]).map
        (fun T => attachedSizeProcess γ (B n)
          (if h : FiniteVertices T then
            PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf)) := by
  classical
  let F : LocallyFinite.Tree → D 1 ℝ := fun T => attachedSizeProcess γ (B n)
    (if h : FiniteVertices T then PlaneTree.equivFiniteVertices.symm ⟨T, h⟩ else PlaneTree.leaf)
  have hF : Measurable F := measurable_attachedSizeProcess_decode γ B n
  ext A hA
  have hpre : ((bienaymeLaw μ)[|sizeEvent n]) (F ⁻¹' A) =
      ((bienaymeLaw μ)[|sizeEvent n])
        (PlaneTree.toLocallyFinite '' {t | attachedSizeProcess γ (B n) t ∈ A}) := by
    simp only [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
    congr 2
    ext T
    constructor
    · rintro ⟨hsize, hTA⟩
      obtain ⟨t, rfl⟩ : ∃ t : PlaneTree, t.toLocallyFinite = T := by
        have hfin : T ∈ Set.range PlaneTree.toLocallyFinite := by
          rw [LocallyFinite.range_toLocallyFinite]
          exact hsize.1
        exact hfin
      refine ⟨hsize, t, ?_, rfl⟩
      simpa only [F, Set.mem_preimage, decode_toLocallyFinite, Set.mem_ofPred_eq] using hTA
    · rintro ⟨hsize, t, htA, rfl⟩
      refine ⟨hsize, ?_⟩
      simpa only [F, decode_toLocallyFinite, Set.mem_preimage, Set.mem_ofPred_eq] using htA
  rw [attachedSizeProcessLaw, Measure.sum_apply _ hA, Measure.map_apply hF hA, hpre,
    cond_sizeEvent_image_eq_tsum]
  apply tsum_congr
  intro t
  by_cases ht : attachedSizeProcess γ (B n) t.1 ∈ A <;>
    simp [Measure.dirac_apply' _ hA, Set.indicator, ht]

/-- At a nonnull size class, the exact atomic path law has total mass one. -/
theorem attachedSizeProcessLaw_mass_one [IsProbabilityMeasure μ]
    (γ : ℝ) (B : ℕ → ℝ) {n : ℕ}
    (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) :
    attachedSizeProcessLaw μ γ B n Set.univ = 1 := by
  rw [attachedSizeProcessLaw_eq_map, Measure.map_apply
    (measurable_attachedSizeProcess_decode γ B n) MeasurableSet.univ]
  let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
    isProbabilityMeasure_cond_sizeEvent μ hn
  simp

end

end BGW.LocallyFinite
