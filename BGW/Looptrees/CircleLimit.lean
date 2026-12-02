/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.TailTreeMaximum
public import BGW.Looptrees.DominantCycle
import BGW.MetricMeasure.ScaledGHDist
import BGW.MetricMeasure.WeakPerturbation

/-!
# The circle scaling limit of a subcritical heavy-tailed BGW looptree

The vertex-carrier looptree of a BGW tree conditioned on size at least `n`, suitably normalized,
converges to a circle whose circumference has a Pareto law. This is Theorem 1.1 of
[KortchemskiRichier2020].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

-- Local discrete tree sigma-algebra.
attribute [local instance] _root_.planeTreeMeasurableSpace

/-- Local Borel structure on GH classes; consumers install the same local structures. -/
local instance : MeasurableSpace GromovHausdorff.GHSpace :=
  borel GromovHausdorff.GHSpace

/-- The local GH measurable structure is its metric Borel structure. -/
local instance : BorelSpace GromovHausdorff.GHSpace := ⟨rfl⟩

namespace BGW.Looptrees

open BGW.Analysis.RegularVariation
open BGW.LocallyFinite (offspringMean)
open BGW.Probability.RandomWalk
open BGW.StableTrees (stepLaw)
open BGW.MetricMeasure GromovHausdorff

/-- The GH class of the circle of circumference `r` for `r > 0`, represented by the unit circle
with distances multiplied by `r`; the singleton GH class for `r ≤ 0`. The nonpositive singleton
branch is a totalization used to obtain a globally Lipschitz map; the deterministic comparison and
the Pareto limit use only positive circumferences. -/
noncomputable def circleGH (r : ℝ) : GHSpace :=
  if h : 0 < r then
    toGHSpace (ScaledMetric (⟨r, h⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ)))
  else toGHSpace PUnit.{1}

/-- For positive `r`, `circleGH r` is the `r`-scaled unit circle. -/
theorem circleGH_of_pos {r : ℝ} (hr : 0 < r) :
    circleGH r =
      toGHSpace
        (ScaledMetric (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ))) := by
  simp [circleGH, hr]

/-- For nonpositive `r`, `circleGH r` is the singleton GH class. -/
theorem circleGH_of_nonpos {r : ℝ} (hr : r ≤ 0) : circleGH r = toGHSpace PUnit.{1} := by
  simp [circleGH, not_lt.mpr hr]

private theorem diam_unit_addCircle_le_one :
    Metric.diam (Set.univ : Set (AddCircle (((1 : ℕ) : ℝ)))) ≤ 1 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num : (0 : ℝ) ≤ 1)
  intro x _ y _
  obtain ⟨i, hi⟩ := exists_cycle_grid_dist_le (m := 1) zero_lt_one x
  obtain ⟨j, hj⟩ := exists_cycle_grid_dist_le (m := 1) zero_lt_one y
  have hi0 : i = 0 := Subsingleton.elim _ _
  have hj0 : j = 0 := Subsingleton.elim _ _
  simp only [hi0] at hi
  simp only [hj0] at hj
  calc
    dist x y ≤ dist x (((((0 : Fin 1) : ℕ) : ℝ)) : AddCircle (((1 : ℕ) : ℝ))) +
        dist (((((0 : Fin 1) : ℕ) : ℝ)) : AddCircle (((1 : ℕ) : ℝ))) y :=
      dist_triangle _ _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hi (by simpa only [dist_comm] using hj)
    _ = 1 := by norm_num

private theorem dist_circleGH_punit_le {r : ℝ} (hr : 0 < r) :
    dist (circleGH r) (toGHSpace PUnit.{1}) ≤ r := by
  let w : PlaneTree.leaf.Vertex := ⟨[], PlaneTree.isVertex_nil _⟩
  let c : Set.Ioi (0 : ℝ) := ⟨r, hr⟩
  have hs : Subsingleton PlaneTree.leaf.Vertex :=
    Fintype.card_le_one_iff_subsingleton.mp (by simp)
  let _ : Subsingleton PlaneTree.leaf.Vertex := hs
  let _ : Unique PlaneTree.leaf.Vertex := uniqueOfSubsingleton w
  have hsi : Subsingleton (LoopPrimePoint PlaneTree.leaf) :=
    ⟨fun x y => LoopPrimePoint.ext (Subsingleton.elim _ _)⟩
  let _ : Subsingleton (LoopPrimePoint PlaneTree.leaf) := hsi
  let _ : Unique (LoopPrimePoint PlaneTree.leaf) :=
    { default := ⟨w⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  let _ : Subsingleton (ScaledMetric c (LoopPrimePoint PlaneTree.leaf)) :=
    ⟨fun x y => LoopPrimePoint.ext (Subsingleton.elim x.val y.val)⟩
  let _ : Unique (ScaledMetric c (LoopPrimePoint PlaneTree.leaf)) :=
    { default := ScaledMetric.toScaled c ⟨w⟩
      uniq := fun _ => Subsingleton.elim _ _ }
  have hpoint : toGHSpace (ScaledMetric c (LoopPrimePoint PlaneTree.leaf)) =
      toGHSpace PUnit.{1} := by
    apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
    exact ⟨{ toEquiv := Equiv.equivPUnit _, isometry_toFun := isometry_subsingleton }⟩
  have h := ghDist_scaled_loopPrime_unitCircle_le PlaneTree.leaf w c
  change dist (toGHSpace (ScaledMetric c (LoopPrimePoint PlaneTree.leaf)))
    (toGHSpace (ScaledMetric _ (AddCircle (1 : ℝ)))) ≤ _ at h
  rw [hpoint] at h
  have hr0 : PlaneTree.leaf.rootDegree = 0 := rfl
  have hcval : (⟨(c : ℝ) * ((childCount PlaneTree.leaf w.1 : ℝ) + 1),
      mul_pos c.2 (Nat.cast_add_one_pos _)⟩ : Set.Ioi (0 : ℝ)) =
      (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) := by
    apply Subtype.ext
    simp [c, w, childCount, hr0]
  rw [hcval] at h
  have hA : largestDetachedSize PlaneTree.leaf w = 0 := by
    simp [w, largestDetachedSize, childCount, hr0]
  rw [hA] at h
  rw [circleGH_of_pos hr, dist_comm]
  calc
    dist (toGHSpace PUnit.{1})
        (toGHSpace (ScaledMetric (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) (AddCircle (1 : ℝ)))) ≤
        r / 2 := by
      convert h using 1
      dsimp [c]
      ring
    _ ≤ r := by linarith

/-- The total circle construction is `1`-Lipschitz in circumference. -/
theorem lipschitzWith_circleGH : LipschitzWith 1 circleGH := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  by_cases hr : 0 < r
  · by_cases hs : 0 < s
    · rw [circleGH_of_pos hr, circleGH_of_pos hs]
      have h := ghDist_scaledMetric_scaledMetric_le_half
        (X := AddCircle (1 : ℝ)) (⟨r, hr⟩ : Set.Ioi (0 : ℝ))
        (⟨s, hs⟩ : Set.Ioi (0 : ℝ))
      have hdiam : Metric.diam (Set.univ : Set (AddCircle (1 : ℝ))) ≤ 1 := by
        have hper : (((1 : ℕ) : ℝ)) = (1 : ℝ) := Nat.cast_one
        exact hper ▸ diam_unit_addCircle_le_one
      calc
        dist (toGHSpace _) (toGHSpace _) ≤
            |r - s| * Metric.diam (Set.univ : Set (AddCircle (1 : ℝ))) / 2 := h
        _ ≤ |r - s| := by
          have habs : 0 ≤ |r - s| := abs_nonneg _
          nlinarith [mul_nonneg habs (sub_nonneg.mpr hdiam)]
    · have hs' : s ≤ 0 := le_of_not_gt hs
      rw [circleGH_of_nonpos hs']
      have hdist := dist_circleGH_punit_le hr
      rw [abs_of_pos (sub_pos.mpr (lt_of_le_of_lt hs' hr))]
      linarith
  · have hr' : r ≤ 0 := le_of_not_gt hr
    by_cases hs : 0 < s
    · rw [circleGH_of_nonpos hr', dist_comm]
      have hdist := dist_circleGH_punit_le hs
      rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hr' hs)), neg_sub]
      linarith
    · have hs' : s ≤ 0 := le_of_not_gt hs
      rw [circleGH_of_nonpos hr', circleGH_of_nonpos hs']
      simp

/-- The total circle construction is Borel measurable. -/
theorem measurable_circleGH : Measurable circleGH := by
  exact lipschitzWith_circleGH.continuous.measurable

/-- The source vertex-carrier looptree `LoopPrimePoint τ`, with distances divided by `max(n, 1)`.
The value at `n = 0` uses scale one; this total convention does not affect the limit. -/
noncomputable def tailLoopPrimeGH (n : ℕ) (τ : PlaneTree) : GHSpace :=
  toGHSpace (ScaledMetric
    (⟨1 / max (n : ℝ) 1,
      one_div_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩ : Set.Ioi (0 : ℝ))
    (LoopPrimePoint τ))

/-- For each fixed `n`, the normalized discrete looptree is measurable for the discrete sigma-
algebra on plane trees and the Borel sigma-algebra on GH classes. -/
theorem measurable_tailLoopPrimeGH (n : ℕ) : Measurable (tailLoopPrimeGH n) := by
  exact measurable_from_top

/-- Let `A` be the largest component left by deleting the first DFS maximum-degree vertex, with
the upward component included. For `n > 0`, normalized `LoopPrimePoint τ` is within
`(A + 1/2) / n` in GH distance of the circle of circumference `(maxDegree τ + 1) / n`. This is
the vertex-carrier estimate of [KortchemskiRichier2020], Theorem 1.1, and remains valid
on ties. -/
theorem dist_tailLoopPrimeGH_circleGH_le (τ : PlaneTree) {n : ℕ} (hn : 0 < n) :
    dist (tailLoopPrimeGH n τ)
        (circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) ≤
      ((largestDetachedSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) +
        1 / 2) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnmax : max (n : ℝ) 1 = n := max_eq_left (by exact_mod_cast hn)
  have hc : 0 < ((τ.maxDegree : ℝ) + 1) / (n : ℝ) := div_pos (by positivity) hnR
  rw [circleGH_of_pos hc]
  have h := ghDist_scaled_loopPrime_unitCircle_le τ
    ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩
    (⟨1 / max (n : ℝ) 1,
      one_div_pos.mpr (lt_max_of_lt_right zero_lt_one)⟩ : Set.Ioi (0 : ℝ))
  change dist (toGHSpace _) (toGHSpace _) ≤ _ at h
  rw [show (⟨1 / max (n : ℝ) 1 *
      ((childCount τ τ.maxDegreeVertex : ℝ) + 1),
      mul_pos (one_div_pos.mpr (lt_max_of_lt_right zero_lt_one))
        (Nat.cast_add_one_pos _)⟩ : Set.Ioi (0 : ℝ)) =
      (⟨((τ.maxDegree : ℝ) + 1) / (n : ℝ), hc⟩ : Set.Ioi (0 : ℝ)) by
    apply Subtype.ext
    dsimp only
    rw [hnmax, childCount_eq_degreeAt, PlaneTree.degreeAt_maxDegreeVertex]
    field_simp] at h
  rw [tailLoopPrimeGH]
  convert h using 1
  simp only [hnmax, div_eq_mul_inv]
  ring

/-- Under mean `m_μ < 1` and a closed step tail regularly varying with index `-β`, `β > 1`, the
law of normalized `LoopPrimePoint τ` for the BGW tree conditioned on size at least `n` converges
to `J 𝕊₁`, where `J` has Pareto scale `1 - m_μ` and exponent `β`. The normalization is
`1 / max(n, 1)`, and the target is the Pareto law pushed forward by `circleGH`. Theorem 1.1 of
[KortchemskiRichier2020]. The premise `hreg` concerns the closed right tail of `stepLaw μ`;
The offspring-tail hypothesis of [KortchemskiRichier2020] implies it through
`isRegVaryAtTop_rightTail_stepLaw`. Under these
hypotheses, the conditioning event has positive mass, so the Dirac-leaf fallback of
`tailPlaneTreeLaw`
is not used. -/
theorem tendsto_tailPlaneTreeLaw_loop_gh (μ : PMF ℕ) {β : ℝ} (hβ : 1 < β)
    (hm : offspringMean μ.toMeasure < 1)
    (hreg : IsRegVaryAtTop (rightTail (stepLaw μ)) (-β)) :
    Tendsto (fun n : ℕ => (tailPlaneTreeLaw μ n).map (tailLoopPrimeGH n)) atTop
      (𝓝 ((paretoJumpLaw (zero_lt_one.trans hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
  let G : ℕ → PlaneTree → GHSpace := fun n τ =>
    circleGH ((τ.maxDegree : ℝ) / (n : ℝ))
  have hlim0 := tendsto_tailPlaneTreeLaw_maxDegree_div μ hβ hm hreg
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim0
    lipschitzWith_circleGH.continuous
  have hmap_eq (n : ℕ) : ((tailPlaneTreeLaw μ n).map
      (fun τ : PlaneTree => (τ.maxDegree : ℝ) / (n : ℝ))).map circleGH =
      (tailPlaneTreeLaw μ n).map (G n) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_circleGH measurable_from_top]
    rfl
  have hlim : Tendsto (fun n => (tailPlaneTreeLaw μ n).map (G n)) atTop
      (𝓝 ((paretoJumpLaw (zero_lt_one.trans hβ)
        (one_sub_toReal_offspringMean_pos hm)).map circleGH)) := by
    simpa only [hmap_eq] using hmap
  apply tendsto_probabilityMap_of_error_probability (tailPlaneTreeLaw μ)
    (fun n => measurable_tailLoopPrimeGH n)
    (fun n => measurable_circleGH.comp measurable_from_top) ?_ hlim
  intro ε hε
  have hsmall : Tendsto (fun n : ℕ => 3 / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_inv_rev, Nat.cast_ofNat, mul_assoc, one_mul,
      mul_zero, zero_mul, mul_comm] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 2 : ℝ)
  have hev : ∀ᶠ n : ℕ in atTop, 3 / (2 * (n : ℝ)) < ε / 2 :=
    hsmall.eventually_lt_const (by linarith)
  have hdet := tendsto_tailPlaneTreeLaw_largestDetachedSize_div μ hβ hm hreg
    (show 0 < ε / 2 by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdet
  · exact Eventually.of_forall fun n => measureReal_nonneg
  · filter_upwards [hev, eventually_gt_atTop 0] with n hn hnpos
    apply measureReal_mono _ (measure_ne_top _ _)
    intro τ hτ
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hcc : dist (circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) (G n τ) ≤
        1 / (n : ℝ) := by
      calc
        dist (circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) (G n τ) ≤
            |((τ.maxDegree : ℝ) + 1) / (n : ℝ) - (τ.maxDegree : ℝ) / (n : ℝ)| := by
          simpa only [G, NNReal.coe_one, one_mul, Real.dist_eq] using
            lipschitzWith_circleGH.dist_le_mul (((τ.maxDegree : ℝ) + 1) / (n : ℝ))
              ((τ.maxDegree : ℝ) / (n : ℝ))
        _ = 1 / (n : ℝ) := by
          have heq : ((τ.maxDegree : ℝ) + 1) / (n : ℝ) -
              (τ.maxDegree : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
            field_simp
            ring
          rw [heq, abs_of_pos (one_div_pos.mpr hnR)]
    have hbound : dist (tailLoopPrimeGH n τ) (G n τ) ≤
        ((largestDetachedSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) +
          3 / 2) / (n : ℝ) := by
      calc
        dist (tailLoopPrimeGH n τ) (G n τ) ≤
            dist (tailLoopPrimeGH n τ)
              (circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) +
            dist (circleGH (((τ.maxDegree : ℝ) + 1) / (n : ℝ))) (G n τ) :=
          dist_triangle _ _ _
        _ ≤ ((largestDetachedSize τ
              ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) +
              1 / 2) / (n : ℝ) + 1 / (n : ℝ) :=
          add_le_add (dist_tailLoopPrimeGH_circleGH_le τ hnpos) hcc
        _ = _ := by field_simp; ring
    have hsum : ε <
        (largestDetachedSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) /
          (n : ℝ) + 3 / (2 * (n : ℝ)) := by
      calc
        ε < dist (tailLoopPrimeGH n τ) (G n τ) := hτ
        _ ≤ _ := hbound
        _ = _ := by ring
    exact (by linarith :
      ε / 2 <
        (largestDetachedSize τ ⟨τ.maxDegreeVertex, τ.maxDegreeVertex_isVertex⟩ : ℝ) /
          (n : ℝ))

end BGW.Looptrees
