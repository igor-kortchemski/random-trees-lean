/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.ContourEmbedding
public import BGW.ContinuumTrees.CodingRealTree
import all BGW.ContinuumTrees.ContourDensity
public import BGW.ContinuumTrees.DiscreteGluing
import all BGW.ContinuumTrees.DiscreteGluing
public import BGW.Tree.GraphMetric
import all BGW.Tree.GraphRecoveryAux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Auxiliary finite-tree realizations for infinite gluing limits

A finite graph tree is planarized by its recovered ordered children. The contour realization is
scaled by one half, so adjacent unit-edge contour endpoints provide the required half-net.
-/

@[expose] public section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical

namespace FiniteTreeGluingRealization

open BGW BGW.PlaneTree BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open BGW.ContinuumTrees.FiniteTree BGW.MetricMeasure
open BGW.Combinatorics.NonCrossingTree

universe u v

open IdentificationQuotient

/-- An isometry carrying both prescribed-pair families preserves quotient distances on its
image. The reverse inequality uses a scalar McShane extension, avoiding any discontinuous
nearest-vertex retraction. -/
theorem dist_proj_of_isometry {ι V X : Type*} [MetricSpace V]
    [MetricSpace X] (f : V → X) (hf : Isometry f) (a b : ι → V) (a' b' : ι → X)
    (ha : ∀ i, f (a i) = a' i) (hb : ∀ i, f (b i) = b' i) (u v : V) :
    dist (proj a' b' (f u)) (proj a' b' (f v)) = dist (proj a b u) (proj a b v) := by
  apply le_antisymm
  · exact dist_proj_map_le f hf.lipschitzWith
      (fun i => Or.inl ⟨i, Or.inl ⟨ha i, hb i⟩⟩) u v
  · let D : V → ℝ := fun z => dist (proj a b z) (proj a b v)
    let L : X → ℝ := Function.extend f D (fun _ => 0)
    have hL (z : V) : L (f z) = D z := hf.injective.extend_apply D _ z
    have hLip : LipschitzOnWith 1 L (Set.range f) := by
      apply LipschitzOnWith.mk_one
      rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
      rw [hL, hL, Real.dist_eq]
      exact (abs_dist_sub_le _ _ _).trans
        ((dist_proj_le a b z w).trans_eq (hf.dist_eq z w).symm)
    obtain ⟨M, hM, hML⟩ := hLip.extend_real
    have heq (z : V) : M (f z) = D z :=
      (hML (Set.mem_range_self z)).symm.trans (hL z)
    have hbnd := le_dist_proj a' b' M hM (fun i => by
      change dist (M (a' i)) (M (b' i)) = 0
      rw [← ha i, ← hb i, heq, heq]
      dsimp only [D]
      rw [proj_left_eq_right a b i, dist_self]) (f u) (f v)
    rw [heq, heq] at hbnd
    simpa [D, Real.dist_eq, abs_of_nonneg dist_nonneg] using hbnd
section

variable {V : Type u} {G : SimpleGraph V} [Fintype V] [LinearOrder V]

private theorem exists_address_append_of_down {hG : G.IsTree} {r : V} {a b : List ℕ}
    (ha : (graphShape hG r).IsVertex a) (hb : (graphShape hG r).IsVertex b)
    (h : Down hG r (graphLabel hG r a) (graphLabel hG r b)) :
    ∃ i, b = a ++ [i] := by
  have hfa := graphLabel_spec ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (mem_orderedKids.mpr h)
  have hf : follow (orderedKids hG r) r (a ++ [i]) = some (graphLabel hG r b) := by
    rw [follow_append, hfa]
    simp [follow, hi]
  have hc : (graphShape hG r).IsVertex (a ++ [i]) := by
    refine ⟨recoverTree (orderedKids hG r) (fun _ _ => mem_orderedKids)
      (graphLabel hG r b), ?_⟩
    rw [graphShape, recoverTree_fringe, hf]
    rfl
  have hlabel : graphLabel hG r (a ++ [i]) = graphLabel hG r b := by
    have hspec := graphLabel_spec hc
    rw [hf] at hspec
    exact (Option.some.inj hspec).symm
  have hv : (⟨a ++ [i], hc⟩ : (graphShape hG r).Vertex) = ⟨b, hb⟩ :=
    (graphLabelEquiv hG r).injective hlabel
  exact ⟨i, (congrArg Subtype.val hv).symm⟩

private theorem planar_adj_iff {hG : G.IsTree} (r : V) (a b : (graphShape hG r).Vertex) :
    (vertexGraph (graphShape hG r)).Adj a b ↔
      G.Adj (graphLabel hG r a.1) (graphLabel hG r b.1) := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  constructor
  · intro hab
    have hab' := (vertexGraph_adj_iff (graphShape hG r) ⟨a, ha⟩ ⟨b, hb⟩).mp hab
    rcases hab'.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · change b = a ++ [i] at hi
      subst b
      exact down_adj (graphLabel_child hb)
    · change a = b ++ [i] at hi
      subst a
      exact down_adj (graphLabel_child ha) |>.symm
  · intro hab
    apply (vertexGraph_adj_iff (graphShape hG r) ⟨a, ha⟩ ⟨b, hb⟩).mpr
    have hne : (⟨a, ha⟩ : (graphShape hG r).Vertex) ≠ ⟨b, hb⟩ := by
      intro he
      have heq : a = b := congrArg Subtype.val he
      subst b
      exact hab.ne rfl
    refine ⟨hne, ?_⟩
    rcases down_or_down_of_adj hab with h | h
    · exact Or.inl (exists_address_append_of_down ha hb h)
    · exact Or.inr (exists_address_append_of_down hb ha h)

private noncomputable def planarGraphIso {hG : G.IsTree} (r : V) :
    vertexGraph (graphShape hG r) ≃g G where
  toEquiv := graphLabelEquiv hG r
  map_rel_iff' := by intro a b; exact (planar_adj_iff (hG := hG) r a b).symm

private theorem dist_planarGraphIso {hG : G.IsTree} (r : V)
    (u v : (graphShape hG r).Vertex) :
    G.dist (planarGraphIso (hG := hG) r u) (planarGraphIso (hG := hG) r v) =
      (vertexGraph (graphShape hG r)).dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := (vertexGraph_connected (graphShape hG r)).exists_walk_length_eq_dist u v
    rw [← hp]
    simpa using SimpleGraph.dist_le (p.map (planarGraphIso (hG := hG) r).toHom)
  · obtain ⟨p, hp⟩ := hG.connected.exists_walk_length_eq_dist
      (planarGraphIso (hG := hG) r u) (planarGraphIso (hG := hG) r v)
    have h := SimpleGraph.dist_le (p.map (planarGraphIso (hG := hG) r).symm.toHom)
    rw [SimpleGraph.Walk.length_map, hp] at h
    change (vertexGraph (graphShape hG r)).dist
      ((planarGraphIso (hG := hG) r).symm (planarGraphIso (hG := hG) r u))
      ((planarGraphIso (hG := hG) r).symm (planarGraphIso (hG := hG) r v)) ≤
        G.dist (planarGraphIso (hG := hG) r u) (planarGraphIso (hG := hG) r v) at h
    rw [(planarGraphIso (hG := hG) r).symm_apply_apply,
      (planarGraphIso (hG := hG) r).symm_apply_apply] at h
    exact h

private theorem isometry_planar_vertexEmbedding {hG : G.IsTree} (r : V) :
    letI := hG.connected.metricSpace
    Isometry (fun v => vertexEmbedding (graphShape hG r)
      ((planarGraphIso (hG := hG) r).symm v)) := by
  let _ := hG.connected.metricSpace
  apply Isometry.of_dist_eq
  intro u v
  calc
    dist (vertexEmbedding (graphShape hG r) ((planarGraphIso (hG := hG) r).symm u))
        (vertexEmbedding (graphShape hG r) ((planarGraphIso (hG := hG) r).symm v)) =
        dist ((planarGraphIso (hG := hG) r).symm u)
          ((planarGraphIso (hG := hG) r).symm v) :=
      (isometry_vertexEmbedding (graphShape hG r)).dist_eq _ _
    _ = ((vertexGraph (graphShape hG r)).dist ((planarGraphIso (hG := hG) r).symm u)
        ((planarGraphIso (hG := hG) r).symm v) : ℝ) :=
      (vertexGraph_dist_cast (graphShape hG r) _ _).symm
    _ = (G.dist u v : ℝ) := by
      have hdist := dist_planarGraphIso (hG := hG) r
        ((planarGraphIso (hG := hG) r).symm u) ((planarGraphIso (hG := hG) r).symm v)
      simpa using congrArg (fun n : ℕ => (n : ℝ)) hdist.symm
    _ = dist u v := rfl

end

private theorem exists_vertex_dist_le_half (t : PlaneTree)
    (z : Coding.Space t.contourFunction) :
    ∃ u : Vertex t, dist z (vertexEmbedding t u) ≤ 1 / 2 := by
  obtain ⟨s, rfl⟩ := Coding.projection_surjective t.contourFunction z
  by_cases hN : t.contour.length - 1 = 0
  · have hsame : t.contourFunction s = t.contourFunction 0 := by
      change (∑ i : Fin t.contour.length, _) = ∑ i : Fin t.contour.length, _
      simp only [hN, Nat.cast_zero, zero_mul]
    have hs0 : t.contourFunction s = 0 := hsame.trans (contourFunction_zero t)
    refine ⟨root t, ?_⟩
    rw [vertexEmbedding_root, dist_comm, Coding.dist_root_projection _
      (contourFunction_nonneg t) (contourFunction_zero t), hs0]
    norm_num
  · by_cases hs1 : s = 1
    · subst s
      have heq : Coding.projection t.contourFunction 1 = Coding.root t.contourFunction :=
        (Coding.projection_zero_eq_one _ (contourFunction_nonneg t)
          (contourFunction_zero t) (contourFunction_one t)).symm
      refine ⟨root t, ?_⟩
      rw [vertexEmbedding_root, heq, dist_self]
      norm_num
    · have hNR : (0 : ℝ) < ((t.contour.length - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < t.contour.length - 1 by omega)
      have hslt : (s : ℝ) < 1 := by
        apply lt_of_le_of_ne s.property.2
        intro h
        apply hs1
        exact Subtype.ext h
      let x : ℝ := ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ)
      have hx0 : 0 ≤ x := mul_nonneg hNR.le s.property.1
      have hxN : x < ((t.contour.length - 1 : ℕ) : ℝ) := by
        have h := mul_lt_mul_of_pos_left hslt hNR
        simpa only [mul_one] using h
      let k : ℕ := Nat.floor x
      have hkN : k < t.contour.length - 1 := (Nat.floor_lt hx0).mpr hxN
      have hk : k + 1 < t.contour.length := by omega
      have hxlo : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hxhi : x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      let a : Fin t.contour.length := ⟨k, by omega⟩
      let b : Fin t.contour.length := ⟨k + 1, hk⟩
      have has : t.contourTime a ≤ s := by
        change (t.contourTime a : ℝ) ≤ (s : ℝ)
        apply (mul_le_mul_iff_right₀ hNR).mp
        rw [duration_mul_contourTime]
        exact hxlo
      have hsb : s ≤ t.contourTime b := by
        change (s : ℝ) ≤ (t.contourTime b : ℝ)
        apply (mul_le_mul_iff_right₀ hNR).mp
        rw [duration_mul_contourTime]
        simpa only [b, Fin.val_mk, Nat.cast_add, Nat.cast_one] using hxhi
      let A : ℝ := t.contour[k]'(by omega)
      let B : ℝ := t.contour[k + 1]'hk
      let d : ℝ := min A B
      have hbounds (r : unitInterval)
          (hr : r ∈ Set.Icc (t.contourTime a) (t.contourTime b)) :
          d ≤ t.contourFunction r ∧
            t.contourFunction r ≤ max A B :=
        by
          apply FiniteTree.contour_cell_bounds t k hk r
          · have har : t.contourTime a ≤ r := hr.1
            have hmul := mul_le_mul_of_nonneg_left (show (t.contourTime a : ℝ) ≤ r from har)
              hNR.le
            rw [duration_mul_contourTime] at hmul
            exact hmul
          · have hrb : r ≤ t.contourTime b := hr.2
            have hmul := mul_le_mul_of_nonneg_left (show (r : ℝ) ≤ t.contourTime b from hrb)
              hNR.le
            rw [duration_mul_contourTime] at hmul
            simpa only [b, Fin.val_mk, Nat.cast_add, Nat.cast_one] using hmul
      have hlinear (r : unitInterval)
          (hr : r ∈ Set.Icc (t.contourTime a) (t.contourTime b)) :
          t.contourFunction r =
            (1 - (((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) - k)) * A +
              (((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) - k) * B := by
        apply contourFunction_on_segment t k r hk
        · have har : t.contourTime a ≤ r := hr.1
          have hmul := mul_le_mul_of_nonneg_left
            (show (t.contourTime a : ℝ) ≤ r from har) hNR.le
          rw [duration_mul_contourTime] at hmul
          exact hmul
        · have hrb : r ≤ t.contourTime b := hr.2
          have hmul := mul_le_mul_of_nonneg_left
            (show (r : ℝ) ≤ t.contourTime b from hrb) hNR.le
          rw [duration_mul_contourTime] at hmul
          simpa only [b, Fin.val_mk, Nat.cast_add, Nat.cast_one] using hmul
      have hdist_lower (q : Fin t.contour.length)
          (hqcell : t.contourTime q ∈ Set.Icc (t.contourTime a) (t.contourTime b))
          (hqheight : t.contourFunction (t.contourTime q) = d) :
          dist (Coding.projection t.contourFunction s)
            (Coding.projection t.contourFunction (t.contourTime q)) =
              t.contourFunction s - d := by
        have hmin : Coding.intervalMin t.contourFunction s (t.contourTime q) = d := by
          apply le_antisymm
          · exact (Coding.intervalMin_le_right _ _ _).trans_eq hqheight
          · apply Coding.le_intervalMin
            intro r hr
            exact (hbounds r (Set.uIcc_subset_Icc ⟨has, hsb⟩ hqcell hr)).1
        rw [Coding.dist_projection, Coding.codingDist, hmin, hqheight]
        ring
      have hforward (hAB : A ≤ B) (r : unitInterval)
          (hr : r ∈ Set.Icc s (t.contourTime b)) :
          t.contourFunction s ≤ t.contourFunction r := by
        have hrc : r ∈ Set.Icc (t.contourTime a) (t.contourTime b) :=
          ⟨has.trans hr.1, hr.2⟩
        rw [hlinear s ⟨has, hsb⟩, hlinear r hrc]
        have hmul : ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) ≤
            ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) :=
          mul_le_mul_of_nonneg_left hr.1 hNR.le
        have hθs0 : 0 ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - k := by
          dsimp [x] at hxlo
          linarith
        have hθr1 : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) - k ≤ 1 := by
          have hrb := hrc.2
          have hmulr : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) ≤
              ((t.contour.length - 1 : ℕ) : ℝ) * (t.contourTime b : ℝ) :=
            mul_le_mul_of_nonneg_left hrb hNR.le
          rw [duration_mul_contourTime] at hmulr
          dsimp [b, Fin.val_mk] at hmulr
          norm_num at hmulr ⊢
          linarith
        nlinarith
      have hbackward (hBA : B ≤ A) (r : unitInterval)
          (hr : r ∈ Set.Icc (t.contourTime a) s) :
          t.contourFunction s ≤ t.contourFunction r := by
        have hrc : r ∈ Set.Icc (t.contourTime a) (t.contourTime b) :=
          ⟨hr.1, hr.2.trans hsb⟩
        rw [hlinear s ⟨has, hsb⟩, hlinear r hrc]
        have hmul : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) ≤
            ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hr.2 hNR.le
        have hθs0 : 0 ≤ ((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - k := by
          dsimp [x] at hxlo
          linarith
        have hθr1 : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) - k ≤ 1 := by
          have hrb := hrc.2
          have hmulr : ((t.contour.length - 1 : ℕ) : ℝ) * (r : ℝ) ≤
              ((t.contour.length - 1 : ℕ) : ℝ) * (t.contourTime b : ℝ) :=
            mul_le_mul_of_nonneg_left hrb hNR.le
          rw [duration_mul_contourTime] at hmulr
          dsimp [b, Fin.val_mk] at hmulr
          norm_num at hmulr ⊢
          linarith
        nlinarith
      have hsa : t.contourFunction s = (1 -
          (((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - k)) * A +
          (((t.contour.length - 1 : ℕ) : ℝ) * (s : ℝ) - k) * B :=
        hlinear s ⟨has, hsb⟩
      rcases (isChain_contour t).getElem k hk with hup | hdown
      · have hup' : A + 1 = B := by
          dsimp [A, B]
          exact_mod_cast hup
        have hd : d = A := min_eq_left (by dsimp [A, B] at *; linarith)
        have hlow : dist (Coding.projection t.contourFunction s)
            (Coding.projection t.contourFunction (t.contourTime a)) =
              t.contourFunction s - A := by
          rw [← hd]
          apply hdist_lower a ⟨le_rfl, has.trans hsb⟩
          rw [contourFunction_contourTime, hd]
        have hhighmin : Coding.intervalMin t.contourFunction s (t.contourTime b) =
            t.contourFunction s := by
          apply le_antisymm
          · exact Coding.intervalMin_le_left _ _ _
          · apply Coding.le_intervalMin
            intro r hr
            apply hforward (by linarith)
            exact Set.uIcc_of_le hsb ▸ hr
        have hhigh : dist (Coding.projection t.contourFunction s)
            (Coding.projection t.contourFunction (t.contourTime b)) =
              B - t.contourFunction s := by
          rw [Coding.dist_projection, Coding.codingDist, hhighmin,
            contourFunction_contourTime]
          change t.contourFunction s + B - 2 * t.contourFunction s = _
          ring
        by_cases hh : t.contourFunction s - A ≤ 1 / 2
        · obtain ⟨u, hu⟩ := FiniteTree.exists_vertex_at_contourTime t a
          exact ⟨u, by rw [← hu, hlow]; exact hh⟩
        · obtain ⟨u, hu⟩ := FiniteTree.exists_vertex_at_contourTime t b
          refine ⟨u, ?_⟩
          rw [← hu, hhigh]
          have hfs := (hbounds s ⟨has, hsb⟩).2
          rw [max_eq_right (show A ≤ B by linarith)] at hfs
          linarith
      · have hdown' : B + 1 = A := by
          dsimp [A, B]
          exact_mod_cast hdown
        have hd : d = B := min_eq_right (by dsimp [A, B] at *; linarith)
        have hlow : dist (Coding.projection t.contourFunction s)
            (Coding.projection t.contourFunction (t.contourTime b)) =
              t.contourFunction s - B := by
          rw [← hd]
          apply hdist_lower b ⟨has.trans hsb, le_rfl⟩
          rw [contourFunction_contourTime, hd]
        have hhighmin : Coding.intervalMin t.contourFunction s (t.contourTime a) =
            t.contourFunction s := by
          apply le_antisymm
          · exact Coding.intervalMin_le_left _ _ _
          · apply Coding.le_intervalMin
            intro r hr
            apply hbackward (by linarith)
            exact Set.uIcc_of_ge has ▸ hr
        have hhigh : dist (Coding.projection t.contourFunction s)
            (Coding.projection t.contourFunction (t.contourTime a)) =
              A - t.contourFunction s := by
          rw [Coding.dist_projection, Coding.codingDist, hhighmin,
            contourFunction_contourTime]
          change t.contourFunction s + A - 2 * t.contourFunction s = _
          ring
        by_cases hh : t.contourFunction s - B ≤ 1 / 2
        · obtain ⟨u, hu⟩ := FiniteTree.exists_vertex_at_contourTime t b
          exact ⟨u, by rw [← hu, hlow]; exact hh⟩
        · obtain ⟨u, hu⟩ := FiniteTree.exists_vertex_at_contourTime t a
          refine ⟨u, ?_⟩
          rw [← hu, hhigh]
          have hfs := (hbounds s ⟨has, hsb⟩).2
          rw [max_eq_left (show B ≤ A by linarith)] at hfs
          linarith

private theorem dist_le_of_path_gate {X : Type u} [MetricSpace X] (h4 : FourPoint X)
    {z p a b q : X} (hpa : dist z p + dist p a = dist z a)
    (hpb : dist z p + dist p b = dist z b)
    (hq : dist a q + dist q b = dist a b) :
    dist z p + dist p q = dist z q := by
  by_cases hpq : p = q
  · subst q
    simp
  have hpqpos : 0 < dist p q := dist_pos.mpr hpq
  rw [dist_comm q b] at hq
  have htri := dist_triangle z p q
  apply le_antisymm ?_ htri
  by_contra! hbad
  have h₁ := h4 z a p q
  have h₂ := h4 z b p q
  have h₃ := h4 a b q p
  simp only [dist_comm] at h₁ h₂ h₃
  rcases le_max_iff.mp h₁ with h₁ | h₁
  swap
  · rcases le_max_iff.mp h₂ with h₂ | h₂ <;> linarith
  rcases le_max_iff.mp h₂ with h₂ | h₂
  swap
  · rcases le_max_iff.mp h₃ with h₃ | h₃ <;> linarith
  rcases le_max_iff.mp h₃ with h₃ | h₃
  · have ha : dist p a + dist p q ≤ dist a q := by linarith
    have hb : dist p b + dist p q ≤ dist b q := by linarith
    linarith
  · have ha : dist p a + dist p q ≤ dist a q := by linarith
    have hb : dist p b + dist p q ≤ dist b q := by linarith
    linarith

/-- Compatibility of the discrete preceding-span attachment with its isometric continuum
realization. -/
private theorem isometry_discreteAttachment_aux {V : Type u} {X : Type v} [MetricSpace X]
    {G : SimpleGraph V} (hG : G.IsTree) (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X)
    (hι : letI := hG.connected.metricSpace
      Isometry ι)
    (x : ℕ → V) (i : ℕ) :
    ι (discreteAttachment G x i) = attachmentPoint h4 hseg (ι ∘ x) i := by
  let _ := hG.connected.metricSpace
  let p : V := discreteAttachment G x i
  let z : X := ι (x (i + 1))
  have hadd {w : V} (hw : w ∈ discreteSpan G x i) :
      dist z (ι p) + dist (ι p) (ι w) = dist z (ι w) := by
    have hdist := discreteSpanProjection_dist_add hG x i (x (i + 1)) hw
    have hdistR : (G.dist (x (i + 1)) p : ℝ) + (G.dist p w : ℝ) =
        (G.dist (x (i + 1)) w : ℝ) := by
      exact_mod_cast hdist
    dsimp only [z]
    rw [hι.dist_eq (x (i + 1)) p, hι.dist_eq p w, hι.dist_eq (x (i + 1)) w]
    exact hdistR
  have hp_span : ι p ∈ span (fun j : Fin (i + 1) => ι (x j)) := by
    obtain ⟨j, k, hjk⟩ := discreteSpanProjection_mem G x i (x (i + 1))
    refine Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem k ?_)
    rw [mem_segment_iff]
    change dist (ι (x j)) (ι p) + dist (ι p) (ι (x k)) = dist (ι (x j)) (ι (x k))
    rw [hι.dist_eq (x j) p, hι.dist_eq p (x k), hι.dist_eq (x j) (x k)]
    change (G.dist (x j) p : ℝ) + (G.dist p (x k) : ℝ) =
      (G.dist (x j) (x k) : ℝ)
    have hjkR : (G.dist (x j) (discreteSpanProjection G x i (x (i + 1))) : ℝ) +
        (G.dist (discreteSpanProjection G x i (x (i + 1))) (x k) : ℝ) =
          (G.dist (x j) (x k) : ℝ) := by
      exact_mod_cast hjk
    exact hjkR
  apply eq_spanProjection h4 hseg (fun j : Fin (i + 1) => ι (x j)) z (ι p) hp_span
  intro q hq
  simp only [span, Set.mem_iUnion] at hq
  obtain ⟨j, k, hq⟩ := hq
  rw [mem_segment_iff] at hq
  have hj : x j ∈ discreteSpan G x i := ⟨j, j, by simp⟩
  have hk : x k ∈ discreteSpan G x i := ⟨k, k, by simp⟩
  have hle := dist_le_of_path_gate h4 (hadd hj) (hadd hk) hq
  have hpq_nonneg : 0 ≤ dist (ι p) q := dist_nonneg
  linarith

/-- A finite graph tree has a compact real-tree realization with an isometric half-net of
vertices. This helper keeps planarization and scaled-segment details out of the public module. -/
private theorem exists_halfNet_realization {V : Type u} [Finite V]
    (G : SimpleGraph V) (hG : G.IsTree) :
    ∃ (X : Type u) (_ : MetricSpace X) (_ : CompactSpace X)
      (_h4 : FourPoint X) (_hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : V → X),
      letI := hG.connected.metricSpace
      Isometry ι ∧ ∀ z : X, ∃ v : V, dist z (ι v) ≤ 1 / 2 := by
  classical
  let _ := Fintype.ofFinite V
  let _ := LinearOrder.lift' (Finite.equivFin V) (Finite.equivFin V).injective
  let r : V := Classical.choice hG.nonempty
  let t : PlaneTree := graphShape hG r
  let X := ULift.{u} (Coding.Space t.contourFunction)
  let ι : V → X := fun v => ULift.up
    (vertexEmbedding t ((planarGraphIso (hG := hG) r).symm v))
  refine ⟨X, inferInstance, inferInstance, ?_, ?_, ι, ?_, ?_⟩
  · intro a b z w
    exact Coding.fourPoint t.contourFunction a.down b.down z.down w.down
  · intro a b
    obtain ⟨γ, hγ⟩ := (Coding.isRealTree t.contourFunction a.down b.down).1
    refine ⟨fun r => ULift.up (γ r), ?_⟩
    exact ⟨congrArg ULift.up hγ.1, congrArg ULift.up hγ.2.1,
      fun _ ha _ hb => hγ.2.2 _ ha _ hb⟩
  · let _ := hG.connected.metricSpace
    apply Isometry.of_dist_eq
    intro u v
    exact (isometry_planar_vertexEmbedding (hG := hG) r).dist_eq u v
  · intro z
    obtain ⟨u, hu⟩ := exists_vertex_dist_le_half t z.down
    refine ⟨planarGraphIso (hG := hG) r u, ?_⟩
    change dist z.down (vertexEmbedding t ((planarGraphIso (hG := hG) r).symm
      (planarGraphIso (hG := hG) r u))) ≤ 1 / 2
    rw [(planarGraphIso (hG := hG) r).symm_apply_apply]
    exact hu

end FiniteTreeGluingRealization
