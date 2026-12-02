/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Attraction.Defs
public import BGW.Probability.RandomWalk.NegativeDriftPathTV
public import BGW.Tree.Excursion

/-!
# Finite-tree cylinders under the Łukasiewicz step law

Their product masses are the usual plane-tree weights. This module is private to
`BGW.Looptrees.TailTreeMaximum`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace BGW.Looptrees.TailTreeMaximumAtoms

open BGW BGW.Probability.RandomWalk BGW.StableTrees

private theorem list_map_prod_eq_range (x : List ℤ) (f : ℤ → ℝ≥0∞) :
    (x.map f).prod = ∏ i ∈ Finset.range x.length, f (x[i]?.getD 0) := by
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [Finset.prod_range_succ']
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ih]
    ring

private theorem stepLaw_singleton {μ : PMF ℕ} {x : ℤ} (hx : -1 ≤ x) :
    stepLaw μ {x} = μ.toMeasure {(x + 1).toNat} := by
  rw [stepLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  congr 1
  ext k
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hx' : 0 ≤ x + 1 := by omega
  have hcast : (((x + 1).toNat : ℕ) : ℤ) = x + 1 := Int.toNat_of_nonneg hx'
  constructor
  · intro h
    have hk : (k : ℤ) = (((x + 1).toNat : ℕ) : ℤ) := by omega
    exact_mod_cast hk
  · intro h
    subst k
    omega

/-- The increment cylinder of a finite tree has its BGW weight under the iid step law. -/
private theorem measure_infinitePi_treeCylinder (μ : PMF ℕ) (t : PlaneTree) :
    (Measure.infinitePi fun _ : ℕ => stepLaw μ)
      {ω | (List.range t.size).map ω = t.increments} =
        PlaneTree.weight (fun d => μ d) t := by
  have hset : {ω : ℕ → ℤ | (List.range t.size).map ω = t.increments} =
      Set.pi (Finset.range t.size) (fun i => {t.increments[i]?.getD 0}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_singleton_iff]
    constructor
    · intro h i hi
      have hik : i < t.size := Finset.mem_range.mp hi
      have hxi : i < t.increments.length := by simpa using hik
      have hg := congrArg (fun ys : List ℤ => ys[i]?) h
      simpa [List.getElem?_eq_getElem (by simp [hik] : i < ((List.range t.size).map ω).length),
        List.getElem?_eq_getElem hxi] using hg
    · intro hcoords
      apply List.ext_getElem (by simp)
      intro i hi hj
      have hc := hcoords i (Finset.mem_range.mpr (by simpa using hi : i < t.size))
      simpa [List.getElem?_eq_getElem hj] using hc
  rw [hset, Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ Finset.range t.size, stepLaw μ {t.increments[i]?.getD 0}) =
        ∏ i ∈ Finset.range t.size,
          μ.toMeasure {((t.increments[i]?.getD 0 + 1).toNat)} := by
      apply Finset.prod_congr rfl
      intro i hi
      apply stepLaw_singleton
      have hik : i < t.size := Finset.mem_range.mp hi
      have hxi : i < t.increments.length := by simpa using hik
      simpa [List.getElem?_eq_getElem hxi] using PlaneTree.neg_one_le_increment t
        (List.getElem_mem hxi)
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] at hprod
    rw [hprod, ← PlaneTree.length_increments]
    calc
      _ = (t.increments.map fun a => μ (a + 1).toNat).prod :=
        (list_map_prod_eq_range t.increments (fun a => μ (a + 1).toNat)).symm
      _ = _ := PlaneTree.walkWeight_increments (fun d => μ d) t
  · intro i hi
    exact measurableSet_singleton _

end BGW.Looptrees.TailTreeMaximumAtoms
