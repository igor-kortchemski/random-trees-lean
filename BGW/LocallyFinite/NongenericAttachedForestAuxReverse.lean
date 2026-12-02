/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import BGW.LocallyFinite.MirrorSizeLaw

/-!
# Reversing the ordered components at a unique maximum

Tree mirroring preserves the conditional law and reverses the list of component sizes when
the maximum-degree vertex is unique.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open MeasureTheory ProbabilityTheory
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

noncomputable section

private def mirrorAddress (t : PlaneTree) : List ℕ → List ℕ
  | [] => []
  | i :: u => (t.children.length - 1 - i) ::
      mirrorAddress (t.children[i]?.getD PlaneTree.leaf) u

private theorem children_mirror (t : PlaneTree) :
    t.mirror.children = (t.children.map PlaneTree.mirror).reverse := by
  cases t with
  | node ts => simp [PlaneTree.mirror_node]

private theorem rootDegree_mirror (t : PlaneTree) : t.mirror.rootDegree = t.rootDegree := by
  simp [PlaneTree.rootDegree, children_mirror]

private theorem mirror_child {t r : PlaneTree} {i : ℕ} (hi : t.children[i]? = some r) :
    t.mirror.children[t.children.length - 1 - i]? = some r.mirror := by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  rw [children_mirror, List.getElem?_reverse']
  · rw [List.getElem?_map, hi]
    rfl
  · simp only [List.length_map]
    omega

private theorem mirrorAddress_spec {t s : PlaneTree} {u : List ℕ}
    (hu : t.fringe? u = some s) :
    t.mirror.fringe? (mirrorAddress t u) = some s.mirror := by
  induction u generalizing t s with
  | nil =>
    have heq : t = s := by simpa using hu
    subst s
    rfl
  | cons i u ih =>
    rw [PlaneTree.fringe?_cons] at hu
    cases hi : t.children[i]? with
    | none => simp [hi] at hu
    | some r =>
      simp only [hi, Option.bind_some] at hu
      rw [mirrorAddress, hi, Option.getD_some, PlaneTree.fringe?_cons, mirror_child hi,
        Option.bind_some, ih hu]

private theorem maxDegree_mirror_le (t : PlaneTree) : t.mirror.maxDegree ≤ t.maxDegree := by
  obtain ⟨s, hs⟩ := t.mirror.maxDegreeVertex_isVertex
  have hmirror := mirrorAddress_spec hs
  rw [PlaneTree.mirror_mirror] at hmirror
  have hdeg := PlaneTree.degreeAt_of_fringe hs
  rw [PlaneTree.degreeAt_maxDegreeVertex, ← rootDegree_mirror s,
    ← PlaneTree.degreeAt_of_fringe hmirror] at hdeg
  rw [hdeg]
  exact PlaneTree.degreeAt_le_maxDegree ⟨_, hmirror⟩

private theorem maxDegree_mirror (t : PlaneTree) : t.mirror.maxDegree = t.maxDegree := by
  have h := maxDegree_mirror_le t.mirror
  rw [PlaneTree.mirror_mirror] at h
  exact (maxDegree_mirror_le t).antisymm h

/-- At a unique maximum-degree vertex the mirrored fringe is the mirror of the original fringe. -/
private lemma maxDegreeFringe_mirror (t : PlaneTree) (ht : t.maximalVertices.card = 1) :
    t.mirror.maxDegreeFringe = t.maxDegreeFringe.mirror := by
  have hfr := PlaneTree.fringe_maxDegreeVertex t.mirror
  let u := mirrorAddress t.mirror t.mirror.maxDegreeVertex
  have hu : t.fringe? u = some t.mirror.maxDegreeFringe.mirror := by
    simpa only [u, PlaneTree.mirror_mirror] using mirrorAddress_spec hfr
  have hdeg : t.degreeAt u = t.maxDegree := by
    rw [PlaneTree.degreeAt_of_fringe hu, rootDegree_mirror, PlaneTree.rootDegree_maxDegreeFringe,
      maxDegree_mirror]
  have humem : u ∈ t.maximalVertices := by
    simp only [PlaneTree.maximalVertices, Finset.mem_filter, List.mem_toFinset,
      PlaneTree.mem_vertices_iff]
    exact ⟨⟨_, hu⟩, hdeg⟩
  have heq := Finset.card_le_one_iff.mp ht.le humem t.maxDegreeVertex_mem
  rw [heq, PlaneTree.fringe_maxDegreeVertex] at hu
  simpa only [PlaneTree.mirror_mirror] using
    (congrArg PlaneTree.mirror (Option.some.inj hu)).symm

/-- The list of attached sizes on the unique-maximum event is reversed by mirroring. -/
lemma attachedForest_sizes_mirror (t : PlaneTree) (ht : t.maximalVertices.card = 1) :
    (t.mirror.attachedForest.map PlaneTree.size) =
      (t.attachedForest.map PlaneTree.size).reverse := by
  simp only [PlaneTree.attachedForest, maxDegreeFringe_mirror t ht, children_mirror,
    List.map_reverse, List.map_map, Function.comp_def, PlaneTree.size_mirror]

/-- The probability of a finite-tree event evaluated after mirroring equals its original mass. -/
lemma cond_sizeEvent_finiteTreeEvent_mirror (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q : PlaneTree → Prop) :
    ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent fun t => Q t.mirror) =
      ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent Q) := by
  have hset : {t : PlaneTree | Q t.mirror} = PlaneTree.mirror '' {t : PlaneTree | Q t} := by
    ext t
    constructor
    · intro ht
      exact ⟨t.mirror, ht, PlaneTree.mirror_mirror t⟩
    · rintro ⟨s, hs, rfl⟩
      simpa only [Set.mem_ofPred_eq, PlaneTree.mirror_mirror] using hs
  apply congrArg ENNReal.toReal
  have heq (P : PlaneTree → Prop) :
      finiteTreeEvent P = PlaneTree.toLocallyFinite '' {t | P t} := by
    ext T
    simp only [finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_image]
    exact exists_congr fun _ => and_comm
  rw [heq, hset, cond_sizeEvent_mirror, ← heq]

/-- The exact difference of the sums at the endpoint and an earlier index is the reversed
prefix sum with complementary index. -/
private lemma sum_take_reverse_complement (x : List ℕ) (j : ℕ) (hj : j ≤ x.length) :
    (x.reverse.take (x.length - j)).sum + (x.take j).sum = x.sum := by
  rw [List.take_reverse, show x.length - (x.length - j) = j by omega, List.sum_reverse,
    add_comm, ← List.sum_append, List.take_append_drop]

/-- A terminal increment of a linearly centered path on an evenly spaced grid is a reversed
prefix increment plus at most one grid interval of linear centering. -/
lemma terminal_reversal_bound (x : List ℕ) (γ b a t : ℝ) (hγ : 0 < γ) (hb : 0 < b)
    (hx : 0 < x.length) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hat : a ≤ t)
    (hgrid : 1 / (x.length : ℝ) ≤ 1 - a) :
    ∃ r : Set.Icc (0 : ℝ) 1, (r : ℝ) ≤ 2 * (1 - a) ∧
      |(((x.sum : ℝ) - (x.length : ℝ) / γ) / b) -
        (((x.take ⌊(x.length : ℝ) * t⌋₊).sum : ℝ) - (x.length : ℝ) * t / γ) / b| ≤
      |(((x.reverse.take ⌊(x.length : ℝ) * (r : ℝ)⌋₊).sum : ℝ) -
        (x.length : ℝ) * (r : ℝ) / γ) / b| + 1 / (γ * b) := by
  let d := x.length
  let j := ⌊(d : ℝ) * t⌋₊
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr hx
  have hj : j ≤ d := by
    simpa only [mul_one, Nat.floor_natCast] using (Nat.floor_mono
      (mul_le_mul_of_nonneg_left ht₁ hd.le) : j ≤ ⌊(d : ℝ) * 1⌋₊)
  have hsub : ((d - j : ℕ) : ℝ) = (d : ℝ) - j := Nat.cast_sub hj
  let r : Set.Icc (0 : ℝ) 1 := ⟨(d - j : ℕ) / (d : ℝ),
    div_nonneg (Nat.cast_nonneg _) hd.le,
    (div_le_one hd).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))⟩
  have hdr : (d : ℝ) * (r : ℝ) = ((d - j : ℕ) : ℝ) := by
    dsimp only [r]
    field_simp
  have hfloor := Nat.floor_le (mul_nonneg hd.le ht₀)
  have hlt := Nat.lt_floor_add_one ((d : ℝ) * t)
  have hround : 0 ≤ (d : ℝ) * t - j ∧ (d : ℝ) * t - j ≤ 1 := by
    change (j : ℝ) ≤ (d : ℝ) * t at hfloor
    change (d : ℝ) * t < (j : ℝ) + 1 at hlt
    constructor <;> linarith
  have hr : (r : ℝ) ≤ 2 * (1 - a) := by
    have hq : (r : ℝ) ≤ 1 - t + 1 / (d : ℝ) := by
      dsimp only [r]
      rw [div_le_iff₀ hd, hsub]
      have heq : (1 - t + 1 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - d * t + 1 := by
        field_simp
      rw [heq]
      linarith [hround.2]
    exact hq.trans (by change 1 / (d : ℝ) ≤ 1 - a at hgrid; linarith)
  refine ⟨r, hr, ?_⟩
  change |((x.sum : ℝ) - (d : ℝ) / γ) / b -
    (((x.take j).sum : ℝ) - (d : ℝ) * t / γ) / b| ≤
      |(((x.reverse.take ⌊(d : ℝ) * (r : ℝ)⌋₊).sum : ℝ) -
        (d : ℝ) * (r : ℝ) / γ) / b| + 1 / (γ * b)
  rw [hdr, Nat.floor_natCast]
  have hs := congrArg (fun i : ℕ => (i : ℝ)) (sum_take_reverse_complement x j hj)
  simp only [Nat.cast_add] at hs
  rw [← hs, hsub]
  have heq : (((x.reverse.take (d - j)).sum : ℝ) + ((x.take j).sum : ℝ) -
      (d : ℝ) / γ) / b - (((x.take j).sum : ℝ) - (d : ℝ) * t / γ) / b =
      (((x.reverse.take (d - j)).sum : ℝ) - ((d : ℝ) - j) / γ) / b +
        (((d : ℝ) * t - j) / (γ * b)) := by ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_of_nonneg (div_nonneg hround.1 (mul_nonneg hγ.le hb.le))]
  exact div_le_div_of_nonneg_right hround.2 (mul_nonneg hγ.le hb.le)

end

end BGW.LocallyFinite.NongenericAttachedForest
