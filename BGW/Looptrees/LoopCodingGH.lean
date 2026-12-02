/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.LoopHeight
public import BGW.Looptrees.DiscreteComparison
public import BGW.ContinuumTrees.CodingGH

import BGW.ContinuumTrees.ContourComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Coding a discrete looptree by a continuous path

This module proves the LCA form of the discrete looptree distance, selects a DFS rank from
normalized contour time, and transfers a uniform distortion estimate along those ranks to a
Gromov--Hausdorff estimate for the scaled looptree.
-/

@[expose] public section

open BGW BGW.PlaneTree
open Set Topology Metric
open scoped Classical

namespace BGW.Looptrees

open BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open BGW.MetricMeasure GromovHausdorff

private theorem dist_loopPrime_eq_lca_of_prefix (τ : PlaneTree) (i j : Fin τ.size)
    (hij : (τ.dfsEquiv i).1 <+: (τ.dfsEquiv j).1) :
    (loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ =
      cycleDist (childCount τ (τ.dfsEquiv i).1 + 1) 0
          (lukasiewiczCoord τ i j).toNat +
        ∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧ l ≠ i ∧
          (τ.dfsEquiv l).1 <+: (τ.dfsEquiv j).1 ∧ l ≠ j,
        cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
          (lukasiewiczCoord τ l j).toNat := by
  have hm : (τ.dfsEquiv i).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 :=
    (lca_eq_left_iff _ _).mpr hij |>.symm
  rw [dist_loopPrime_eq_lca τ i j i hm]
  have hzero : (∑ l : Fin τ.size with (τ.dfsEquiv i).1 <+: (τ.dfsEquiv l).1 ∧
      l ≠ i ∧ (τ.dfsEquiv l).1 <+: (τ.dfsEquiv i).1 ∧ l ≠ i,
      cycleDist (childCount τ (τ.dfsEquiv l).1 + 1) 0
        (lukasiewiczCoord τ l i).toNat) = 0 := by
    apply Finset.sum_eq_zero
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact (hl.2.1 (τ.dfsEquiv.injective (Subtype.ext
      (hl.1.eq_of_length (hl.1.length_le.antisymm hl.2.2.1.length_le)).symm))).elim
  rw [hzero, add_zero]
  simp [lukasiewiczCoord]

private theorem cycleDist_two_zero_le (k a b : ℕ) (ha : a < k) (hb : b < k)
    (hab : a ≠ b) :
    cycleDist (k + 1) 0 (k - a) + cycleDist (k + 1) 0 (k - b) ≤
      cycleDist (k + 1) (k - a) (k - b) + k := by
  simp only [cycleDist, Nat.dist]
  omega

/-- For DFS indices `i,j` with most recent common ancestor `m`, the `Loop′` distance differs
from `Hc_i + Hc_j - 2 Hc_m` by at most the maximum outdegree. This is the LCA consequence of
`dist_loopPrime_eq_lca` and ancestral additivity, before any quotient transfer. -/
theorem abs_dist_loopPrime_sub_loopHeight_lca_le_maxDegree
    (τ : PlaneTree) (i j m : Fin τ.size)
    (hm : (τ.dfsEquiv m).1 = lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1) :
    |((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℝ) -
      ((loopHeight τ i : ℝ) + (loopHeight τ j : ℝ) -
        2 * (loopHeight τ m : ℝ))| ≤ (τ.maxDegree : ℝ) := by
  have hmi : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv i).1 := by
    rw [hm]
    exact lca_prefix_left _ _
  have hmj : (τ.dfsEquiv m).1 <+: (τ.dfsEquiv j).1 := by
    rw [hm]
    exact lca_prefix_right _ _
  have hdeg : childCount τ (τ.dfsEquiv m).1 ≤ τ.maxDegree := by
    rw [childCount_dfsEquiv]
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem _))
  by_cases hmi_eq : m = i
  · subst i
    rw [loopHeight_eq_add_dist_of_prefix τ m j hmj]
    push_cast
    ring_nf
    simp
  by_cases hmj_eq : m = j
  · subst j
    rw [SimpleGraph.dist_comm]
    rw [loopHeight_eq_add_dist_of_prefix τ m i hmi]
    push_cast
    ring_nf
    simp
  have hi := loopHeight_eq_add_dist_of_prefix τ m i hmi
  have hj := loopHeight_eq_add_dist_of_prefix τ m j hmj
  have hdi := dist_loopPrime_eq_lca_of_prefix τ m i hmi
  have hdj := dist_loopPrime_eq_lca_of_prefix τ m j hmj
  have hdij := dist_loopPrime_eq_lca τ i j m hm
  obtain ⟨taili, htaili⟩ := hmi
  obtain ⟨tailj, htailj⟩ := hmj
  cases taili with
  | nil => exact (hmi_eq (τ.dfsEquiv.injective (Subtype.ext (by simpa using htaili)))).elim
  | cons a s =>
    cases tailj with
    | nil => exact (hmj_eq (τ.dfsEquiv.injective (Subtype.ext (by simpa using htailj)))).elim
    | cons b t =>
      have hiaddr : (τ.dfsEquiv i).1 = (τ.dfsEquiv m).1 ++ a :: s := htaili.symm
      have hjaddr : (τ.dfsEquiv j).1 = (τ.dfsEquiv m).1 ++ b :: t := htailj.symm
      have hab : a ≠ b := by
        intro heq
        subst b
        have hchild : (τ.dfsEquiv m).1 ++ [a] <+:
            lca (τ.dfsEquiv i).1 (τ.dfsEquiv j).1 := by
          apply (prefix_lca_iff _ _ _).mpr
          constructor
          · rw [hiaddr]
            simpa only [List.append_assoc, List.singleton_append] using
              List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) s
          · rw [hjaddr]
            simpa only [List.append_assoc, List.singleton_append] using
              List.prefix_append ((τ.dfsEquiv m).1 ++ [a]) t
        rw [← hm] at hchild
        have hlen := hchild.length_le
        simp only [List.length_append, List.length_singleton] at hlen
        omega
      have hivert : τ.IsVertex ((τ.dfsEquiv m).1 ++ a :: s) := by
        rw [← hiaddr]
        exact (τ.dfsEquiv i).2
      have hjvert : τ.IsVertex ((τ.dfsEquiv m).1 ++ b :: t) := by
        rw [← hjaddr]
        exact (τ.dfsEquiv j).2
      obtain ⟨ha, hacoord⟩ := ancestorCoord_append_cons τ (τ.dfsEquiv m).1 s a hivert
      obtain ⟨hb, hbcoord⟩ := ancestorCoord_append_cons τ (τ.dfsEquiv m).1 t b hjvert
      have hxi : (lukasiewiczCoord τ m i).toNat =
          childCount τ (τ.dfsEquiv m).1 - a := by
        rw [lukasiewiczCoord_eq_ancestorCoord τ m i
          (by rw [hiaddr]; exact List.prefix_append _ _) hmi_eq, hiaddr, hacoord]
        simp
      have hyj : (lukasiewiczCoord τ m j).toNat =
          childCount τ (τ.dfsEquiv m).1 - b := by
        rw [lukasiewiczCoord_eq_ancestorCoord τ m j
          (by rw [hjaddr]; exact List.prefix_append _ _) hmj_eq, hjaddr, hbcoord]
        simp
      have hnat : cycleDist (childCount τ (τ.dfsEquiv m).1 + 1) 0
            (lukasiewiczCoord τ m i).toNat +
          cycleDist (childCount τ (τ.dfsEquiv m).1 + 1) 0
            (lukasiewiczCoord τ m j).toNat ≤
          cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
            (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat +
            childCount τ (τ.dfsEquiv m).1 := by
        rw [hxi, hyj]
        exact cycleDist_two_zero_le _ _ _ ha hb hab
      have hcycle : cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat ≤
          childCount τ (τ.dfsEquiv m).1 := by
        simp only [cycleDist, Nat.dist]
        omega
      have hnat' : ((cycleDist (childCount τ (τ.dfsEquiv m).1 + 1) 0
            (lukasiewiczCoord τ m i).toNat : ℝ) +
          (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1) 0
            (lukasiewiczCoord τ m j).toNat : ℝ)) ≤
          (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
            (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat : ℝ) +
            (τ.maxDegree : ℝ) := by
        exact_mod_cast hnat.trans (Nat.add_le_add_left hdeg _)
      have hcycle' : (cycleDist (childCount τ (τ.dfsEquiv m).1 + 1)
          (lukasiewiczCoord τ m i).toNat (lukasiewiczCoord τ m j).toNat : ℝ) ≤
          (τ.maxDegree : ℝ) := by
        exact_mod_cast hcycle.trans hdeg
      rw [hdij, hi, hj, hdi, hdj]
      push_cast
      ring_nf
      rw [abs_le]
      simp only [Nat.add_comm] at hnat' hcycle'
      constructor <;> linarith

/-- Natural DFS rank selected by contour time `s`, using the `(n-1)s` clock and terminal clamp.
This index is total also for a singleton. -/
noncomputable def loopCodingIndex (τ : PlaneTree) (s : unitInterval) : Fin τ.size :=
  ⟨min (Nat.floor (((τ.size - 1 : ℕ) : ℝ) * (s : ℝ))) (τ.size - 1), by
    have h := τ.size_pos
    omega⟩

private noncomputable def loopCodingTime (τ : PlaneTree) (i : Fin τ.size) : unitInterval :=
  if h : τ.size = 1 then 0 else
    ⟨(i : ℝ) / ((τ.size - 1 : ℕ) : ℝ), by
      have hn : 0 < ((τ.size - 1 : ℕ) : ℝ) := by
        have hpos := τ.size_pos
        exact_mod_cast (show 0 < τ.size - 1 by omega)
      exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
        (div_le_one hn).mpr (by exact_mod_cast (show (i : ℕ) ≤ τ.size - 1 by omega))⟩⟩

private theorem loopCodingIndex_loopCodingTime (τ : PlaneTree) (i : Fin τ.size) :
    loopCodingIndex τ (loopCodingTime τ i) = i := by
  apply Fin.ext
  by_cases h : τ.size = 1
  · have hi : (i : ℕ) = 0 := by
      have := i.isLt
      omega
    simp [loopCodingTime, loopCodingIndex, h, hi]
  · have hn : ((τ.size - 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos := τ.size_pos
      exact_mod_cast (show τ.size - 1 ≠ 0 by omega)
    simp only [loopCodingTime, h, dite_false, loopCodingIndex]
    change min (Nat.floor (((τ.size - 1 : ℕ) : ℝ) *
      ((i : ℝ) / ((τ.size - 1 : ℕ) : ℝ)))) (τ.size - 1) = (i : ℕ)
    rw [mul_div_cancel₀ _ hn, Nat.floor_natCast]
    exact min_eq_left (by omega)

/-- Quantitative GH comparison of scaled `Loop(τ)` with the tree coded by `g`. The single
bound `δ` combines the scaled LCA, uniform path, and first-visit clock/contour-minimum/
oscillation errors. The proof constructs a total `Loop′` correspondence locally, then adds the
existing `Loop′`/`Loop` quotient cost `c`. -/
theorem ghDist_loop_codedTree_le
    (τ : PlaneTree) (c : Set.Ioi (0 : ℝ)) (g : C(unitInterval, ℝ)) (δ : ℝ)
    (hdist : ∀ s t : unitInterval,
      |(c : ℝ) * ((loopPrimeGraph τ).dist
        ⟨τ.dfsEquiv (loopCodingIndex τ s)⟩
        ⟨τ.dfsEquiv (loopCodingIndex τ t)⟩ : ℝ) -
        Coding.codingDist g s t| ≤ δ) :
    GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ)) (Coding.Space g) ≤
      δ / 2 + c := by
  let p : unitInterval → ScaledMetric c (LoopPrimePoint τ) := fun s =>
    ScaledMetric.toScaled c ⟨τ.dfsEquiv (loopCodingIndex τ s)⟩
  let q : unitInterval → Coding.Space g := Coding.projection g
  have hp : Function.Surjective p := by
    intro x
    let i : Fin τ.size := τ.dfsEquiv.symm (ScaledMetric.ofScaled c x).val
    refine ⟨loopCodingTime τ i, ?_⟩
    change ScaledMetric.toScaled c
      ⟨τ.dfsEquiv (loopCodingIndex τ (loopCodingTime τ i))⟩ = x
    rw [loopCodingIndex_loopCodingTime]
    change ScaledMetric.toScaled c
      ⟨τ.dfsEquiv (τ.dfsEquiv.symm (ScaledMetric.ofScaled c x).val)⟩ = x
    rw [τ.dfsEquiv.apply_symm_apply]
    rfl
  have hdis (s t : unitInterval) :
      |dist (p s) (p t) - dist (q s) (q t)| ≤ δ := by
    simpa only [p, q, ScaledMetric.dist_toScaled, dist_loopPrime_eq,
      Coding.dist_projection] using hdist s t
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdis 0 0)
  have hprime : GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
      (Coding.Space g) ≤ δ / 2 := by
    apply le_of_forall_pos_le_add
    intro η hη
    let _ : MetricSpace (ScaledMetric c (LoopPrimePoint τ) ⊕ Coding.Space g) :=
      Metric.glueMetricApprox p q (δ / 2 + η) (by linarith)
        (fun s t => (hdis s t).trans (by linarith))
    let Fl : ScaledMetric c (LoopPrimePoint τ) →
        ScaledMetric c (LoopPrimePoint τ) ⊕ Coding.Space g := Sum.inl
    let Fr : Coding.Space g → ScaledMetric c (LoopPrimePoint τ) ⊕ Coding.Space g := Sum.inr
    have hFl : Isometry Fl := Isometry.of_dist_eq fun _ _ => rfl
    have hFr : Isometry Fr := Isometry.of_dist_eq fun _ _ => rfl
    have hhaus : hausdorffDist (Set.range Fl) (Set.range Fr) ≤ δ / 2 + η := by
      apply hausdorffDist_le_of_mem_dist (by linarith)
      · intro x hx
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨s, rfl⟩ := hp x
        refine ⟨Fr (q s), Set.mem_range_self _, ?_⟩
        exact le_of_eq (Metric.glueDist_glued_points p q (δ / 2 + η) s)
      · intro x hx
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨s, rfl⟩ := Coding.projection_surjective g x
        refine ⟨Fl (p s), Set.mem_range_self _, ?_⟩
        rw [dist_comm]
        exact le_of_eq (Metric.glueDist_glued_points p q (δ / 2 + η) s)
    exact (GromovHausdorff.ghDist_le_hausdorffDist hFl hFr).trans hhaus
  calc
    GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ)) (Coding.Space g) ≤
        GromovHausdorff.ghDist (ScaledMetric c (LoopPoint τ))
          (ScaledMetric c (LoopPrimePoint τ)) +
        GromovHausdorff.ghDist (ScaledMetric c (LoopPrimePoint τ))
          (Coding.Space g) := by
      rw [GromovHausdorff.ghDist, GromovHausdorff.ghDist, GromovHausdorff.ghDist]
      exact dist_triangle _ _ _
    _ ≤ c + δ / 2 := by
      exact add_le_add (by
        simpa only [GromovHausdorff.ghDist, dist_comm] using
          ghDist_loopPrime_loop_le τ c) hprime
    _ = δ / 2 + c := by ring

end BGW.Looptrees
