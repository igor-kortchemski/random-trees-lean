/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Looptrees.BrownianLooptree
import BGW.Looptrees.BrownianLooptreeAuxScaling
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Narrow consumer for infinite gluing limits and the Brownian looptree
-/

open BGW BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.Looptrees
open BGW.MetricMeasure BGW.RandomGrowth BGW.StableTrees
open Set Filter Topology Metric MeasureTheory GromovHausdorff
open scoped Classical ENNReal NNReal Topology BGW.RandomGrowth

attribute [local instance]
  BGW.RandomGrowth.planeTreeMeasurableSpace
  BGW.RandomGrowth.remyStateMeasurableSpace

namespace BGWTest.GluingLimitNarrow

noncomputable local instance : MeasurableSpace GHSpace := borel GHSpace
local instance : BorelSpace GHSpace := ⟨rfl⟩

/-- The second limit label in the diagonal test fixture. -/
private noncomputable def acceptanceDiagonalYOne : ℝ := 1 / 4

/-- Diameter of the cutoff-two circle with its terminal segment. -/
private noncomputable def acceptanceCutoffTwoDiameter : ℝ := 7 / 8

/-- Upper bound for the diameter of the infinite bouquet in the diagonal fixture. -/
private noncomputable def acceptanceInfiniteBouquetDiameterBound : ℝ := 1 / 2

/-- The positive diameter gap makes the diagonal GH-error test non-vacuous. -/
private theorem acceptanceDiagonalDiameterGap_pos :
    0 < acceptanceCutoffTwoDiameter - acceptanceInfiniteBouquetDiameterBound := by
  norm_num [acceptanceCutoffTwoDiameter, acceptanceInfiniteBouquetDiameterBound]

private theorem edge_tree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [← SimpleGraph.pathGraph_two_eq_top]
  exact SimpleGraph.isTree_pathGraph_add_one 1

private def edgeLabels (i : ℕ) : Fin 2 := if i = 0 then 0 else 1

example : Subsingleton (DiscreteGlu edge_tree edgeLabels 2) := by
  have he := discreteGluProj_label_eq edge_tree edgeLabels (N := 2) ⟨0, by norm_num⟩
  rw [discreteAttachment_zero _ edge_tree] at he
  change discreteGluProj edge_tree edgeLabels 2 1 =
    discreteGluProj edge_tree edgeLabels 2 0 at he
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := discreteGluProj_surjective edge_tree edgeLabels 2 x
  obtain ⟨b, rfl⟩ := discreteGluProj_surjective edge_tree edgeLabels 2 y
  fin_cases a <;> fin_cases b
  · rfl
  · exact he.symm
  · exact he
  · rfl

private def starLabels (i : ℕ) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 2 else 3

private theorem starGraph_dist (a b : Fin 4) :
    (SimpleGraph.starGraph 0).dist a b =
      if a = b then 0 else if a = 0 ∨ b = 0 then 1 else 2 := by
  by_cases hab : a = b
  · subst b
    simp
  by_cases ha : a = 0
  · subst a
    rw [ite_eq_right hab, ite_eq_left (Or.inl rfl)]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [SimpleGraph.starGraph_adj, hab])
  by_cases hb : b = 0
  · subst b
    rw [ite_eq_right hab, ite_eq_left (Or.inr rfl)]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [SimpleGraph.starGraph_adj, hab])
  rw [ite_eq_right hab, ite_eq_right (by simp [ha, hb])]
  change ((SimpleGraph.starGraph 0).edist a b).toNat = 2
  rw [SimpleGraph.edist_eq_two_iff.mpr ⟨hab, by simp [SimpleGraph.starGraph_adj, ha, hb],
    ⟨0, by simp [SimpleGraph.mem_commonNeighbors, SimpleGraph.starGraph_adj, ha, hb]⟩⟩]
  rfl

example :
    let G := SimpleGraph.starGraph (0 : Fin 4)
    let hG := SimpleGraph.isTree_starGraph (0 : Fin 4)
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (h4 : FourPoint X)
      (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (ι : Fin 4 → X),
      ∃ hι : letI := hG.connected.metricSpace; Isometry ι,
      discreteAttachment G starLabels 1 = 0 ∧
      ι (discreteAttachment G starLabels 1) =
        attachmentPoint h4 hseg (ι ∘ starLabels) 1 ∧
      attachmentPoint h4 hseg (ι ∘ starLabels) 1 = ι 0 ∧
      discreteAttachment G starLabels 0 = 1 ∧
      Isometry (discreteGluRealization hG h4 hseg ι
        hι starLabels 3) := by
  let G := SimpleGraph.starGraph (0 : Fin 4)
  have hG := SimpleGraph.isTree_starGraph (0 : Fin 4)
  have h0mem : (0 : Fin 4) ∈ discreteSpan G starLabels 1 := by
    refine ⟨0, 1, ?_⟩
    norm_num [G, starLabels, starGraph_dist]
  have hthird : discreteAttachment G starLabels 1 = 0 := by
    symm
    apply eq_discreteSpanProjection_of_forall_le hG _ _ h0mem
    intro w hw
    rcases hw with ⟨j, k, hw⟩
    fin_cases w <;> fin_cases j <;> fin_cases k <;>
      norm_num [G, starLabels, starGraph_dist] at hw <;>
      norm_num [G, starLabels, starGraph_dist]
  have hfirst : discreteAttachment G starLabels 0 = 1 := by
    rw [discreteAttachment_zero G hG]
    rfl
  obtain ⟨X, mX, cX, h4, hseg, ι, hi, _⟩ := exists_isometric_halfNet_realization G hG
  let _ : MetricSpace X := mX
  let _ : CompactSpace X := cX
  have hcompat := isometry_discreteAttachment hG h4 hseg ι hi starLabels 1
  refine ⟨X, mX, cX, h4, hseg, ι, hi, hthird, hcompat, ?_, hfirst, ?_⟩
  · rw [← hcompat, hthird]
  · exact isometry_discreteGluRealization hG h4 hseg ι hi _ _

private def intervalCode : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

private abbrev ITree := Coding.Space intervalCode
private noncomputable abbrev atTime := Coding.projection intervalCode
private abbrev intervalFour := Coding.fourPoint intervalCode

private theorem intervalSegments (a b : ITree) : ∃ γ, IsSegment a b γ :=
  (Coding.isRealTree intervalCode a b).1

private theorem intervalDist (s t : unitInterval) :
    dist (atTime s) (atTime t) = |(s : ℝ) - (t : ℝ)| := by
  have h (a b : unitInterval) (hab : a ≤ b) :
      dist (atTime a) (atTime b) = |(a : ℝ) - (b : ℝ)| := by
    have hm : Coding.intervalMin intervalCode a b = (a : ℝ) := by
      apply le_antisymm (Coding.intervalMin_le_left intervalCode a b)
      apply Coding.le_intervalMin
      intro q hq
      rw [uIcc_of_le hab] at hq
      exact hq.1
    rw [Coding.dist_projection, Coding.codingDist, hm]
    change (a : ℝ) + (b : ℝ) - 2 * (a : ℝ) = |(a : ℝ) - (b : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ (b : ℝ) from hab))]
    ring
  rcases le_total s t with hst | hts
  · exact h s t hst
  · rw [dist_comm, h t s hts, abs_sub_comm]

private noncomputable def edgeEmbedding : Fin 2 → ITree
  | 0 => atTime 0
  | 1 => atTime 1

private theorem isometry_edgeEmbedding :
    letI := edge_tree.connected.metricSpace
    Isometry edgeEmbedding := by
  let _ := edge_tree.connected.metricSpace
  apply Isometry.of_dist_eq
  intro u v
  change dist (edgeEmbedding u) (edgeEmbedding v) =
    (((⊤ : SimpleGraph (Fin 2)).dist u v : ℕ) : ℝ)
  fin_cases u <;> fin_cases v
  · simp [edgeEmbedding]
  · change dist (atTime (0 : unitInterval)) (atTime (1 : unitInterval)) =
      (((⊤ : SimpleGraph (Fin 2)).dist 0 1 : ℕ) : ℝ)
    rw [intervalDist]
    norm_num [SimpleGraph.dist_top]
  · change dist (atTime (1 : unitInterval)) (atTime (0 : unitInterval)) =
      (((⊤ : SimpleGraph (Fin 2)).dist 1 0 : ℕ) : ℝ)
    rw [intervalDist]
    norm_num [SimpleGraph.dist_top]
  · simp [edgeEmbedding]

private theorem edgeEmbedding_halfNet (z : ITree) :
    ∃ v : Fin 2, dist z (edgeEmbedding v) ≤ 1 / 2 := by
  obtain ⟨t, rfl⟩ := Coding.projection_surjective intervalCode z
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · refine ⟨0, ?_⟩
    change dist (atTime t) (atTime (0 : unitInterval)) ≤ 1 / 2
    rw [intervalDist]
    change |(t : ℝ) - 0| ≤ 1 / 2
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
    simpa using ht
  · refine ⟨1, ?_⟩
    change dist (atTime t) (atTime (1 : unitInterval)) ≤ 1 / 2
    rw [intervalDist]
    change |(t : ℝ) - 1| ≤ 1 / 2
    rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    have ht' : 1 / 2 < (t : ℝ) := lt_of_not_ge ht
    linarith

example :
    letI := edge_tree.connected.metricSpace
    markedGHDist 1 edgeLabels (edgeEmbedding ∘ edgeLabels) ≤ 1 / 2 ∧
      ghDist (DiscreteGlu edge_tree edgeLabels 2)
        (Glu intervalFour intervalSegments (edgeEmbedding ∘ edgeLabels) 2) ≤ 1 / 2 := by
  let _ := edge_tree.connected.metricSpace
  exact ⟨markedGHDist_vertices_le_half edge_tree edgeEmbedding isometry_edgeEmbedding
      edgeEmbedding_halfNet _ _,
    ghDist_discreteGlu_glu_le_half edge_tree intervalFour intervalSegments edgeEmbedding
      isometry_edgeEmbedding _ _ edgeEmbedding_halfNet⟩

private abbrev intervalGlu (u : ℕ → unitInterval) (N : ℕ∞) :=
  Glu intervalFour intervalSegments (atTime ∘ u) N

private noncomputable def intervalProj (u : ℕ → unitInterval) (N : ℕ∞)
    (t : unitInterval) : intervalGlu u N :=
  gluProj intervalFour intervalSegments (atTime ∘ u) N (atTime t)

private theorem intervalProj_le (u : ℕ → unitInterval) (N : ℕ∞) (s t : unitInterval) :
    dist (intervalProj u N s) (intervalProj u N t) ≤ |(s : ℝ) - (t : ℝ)| :=
  (IdentificationQuotient.dist_proj_le _ _ _ _).trans_eq (intervalDist s t)

private theorem intervalProj_surj (u : ℕ → unitInterval) (N : ℕ∞) :
    Function.Surjective (intervalProj u N) :=
  (IdentificationQuotient.proj_surjective _ _).comp (Coding.projection_surjective _)

private noncomputable def runningMax (u : ℕ → unitInterval) : ℕ → unitInterval
  | 0 => u 0
  | n + 1 => max (runningMax u n) (u (n + 1))

private theorem runningMax_spec (u : ℕ → unitInterval) (n : ℕ) :
    (∃ i ≤ n, runningMax u n = u i) ∧ (∀ i ≤ n, u i ≤ runningMax u n) := by
  induction n with
  | zero => simp [runningMax]
  | succ n ih =>
    constructor
    · rcases le_total (runningMax u n) (u (n + 1)) with h | h
      · exact ⟨n + 1, le_rfl, max_eq_right h⟩
      · obtain ⟨i, hi, he⟩ := ih.1
        exact ⟨i, by omega, (max_eq_left h).trans he⟩
    · intro i hi
      by_cases h : i = n + 1
      · subst i
        exact le_max_right _ _
      · exact (ih.2 i (by omega)).trans (le_max_left _ _)

private theorem record_attachment (u : ℕ → unitInterval) (n : ℕ)
    (h : runningMax u n ≤ u (n + 1)) :
    attachmentPoint intervalFour intervalSegments (atTime ∘ u) n =
      atTime (runningMax u n) := by
  symm
  apply eq_spanProjection
  · obtain ⟨i, hi, he⟩ := (runningMax_spec u n).1
    rw [he]
    exact sample_mem_span _ ⟨i, Nat.lt_succ_of_le hi⟩
  · intro q hq
    obtain ⟨t, rfl⟩ := Coding.projection_surjective intervalCode q
    obtain ⟨i, hiq⟩ := mem_iUnion.mp hq
    obtain ⟨j, hij⟩ := mem_iUnion.mp hiq
    change atTime t ∈ segment (atTime (u i)) (atTime (u j)) at hij
    rw [mem_segment_iff, intervalDist, intervalDist, intervalDist] at hij
    have hi := (runningMax_spec u n).2 i (Nat.le_of_lt_succ i.isLt)
    have hj := (runningMax_spec u n).2 j (Nat.le_of_lt_succ j.isLt)
    have ht : t ≤ runningMax u n := by
      by_contra! hn
      have hi' : (u i : ℝ) ≤ (runningMax u n : ℝ) := hi
      have hj' : (u j : ℝ) ≤ (runningMax u n : ℝ) := hj
      have hn' : (runningMax u n : ℝ) < (t : ℝ) := hn
      change |(u i : ℝ) - (t : ℝ)| + |(t : ℝ) - (u j : ℝ)| =
        |(u i : ℝ) - (u j : ℝ)| at hij
      rw [abs_of_nonpos (by linarith : (u i : ℝ) - (t : ℝ) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - (u j : ℝ))] at hij
      rcases abs_cases ((u i : ℝ) - (u j : ℝ)) with ⟨he, _⟩ | ⟨he, _⟩ <;>
        rw [he] at hij <;> linarith
    change dist (atTime (u (n + 1))) (atTime (runningMax u n)) ≤
      dist (atTime (u (n + 1))) (atTime t)
    have hmax : (runningMax u n : ℝ) ≤ u (n + 1) := h
    rw [intervalDist, intervalDist, abs_of_nonneg (sub_nonneg.mpr hmax),
      abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ u (n + 1) from ht.trans h))]
    exact sub_le_sub_left (show (t : ℝ) ≤ runningMax u n from ht) _

private theorem runningMax_base (u : ℕ → unitInterval) (n : ℕ) :
    intervalProj u ⊤ (runningMax u n) = intervalProj u ⊤ (u 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases le_total (runningMax u n) (u (n + 1)) with h | h
    · rw [runningMax, max_eq_right h, ← ih]
      have he := gluProj_label_eq intervalFour intervalSegments (atTime ∘ u)
        (N := ⊤) ⟨n, ENat.natCast_lt_top _⟩
      rw [record_attachment u n h] at he
      exact he
    · rw [runningMax, max_eq_left h, ih]

private theorem endpoint_base (u : ℕ → unitInterval) (hu : DenseRange u) :
    intervalProj u ⊤ 1 = intervalProj u ⊤ (u 0) := by
  rw [← dist_eq_zero]
  apply le_antisymm _ dist_nonneg
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hu 1 ε hε
  rw [← runningMax_base u i]
  apply (intervalProj_le u ⊤ _ _).trans
  have hnear : |(1 : ℝ) - (u i : ℝ)| < ε := hi
  change |1 - (runningMax u i : ℝ)| ≤ 0 + ε
  rw [abs_of_nonneg (sub_nonneg.mpr (runningMax u i).property.2)]
  rw [abs_of_nonneg (sub_nonneg.mpr (u i).property.2)] at hnear
  have hh : (u i : ℝ) ≤ (runningMax u i : ℝ) := (runningMax_spec u i).2 i le_rfl
  linarith

private noncomputable def quarter : unitInterval :=
  ⟨acceptanceDiagonalYOne, by norm_num [acceptanceDiagonalYOne]⟩
private noncomputable def half : unitInterval := ⟨1 / 2, by norm_num⟩
private noncomputable def threeQuarter : unitInterval := ⟨3 / 4, by norm_num⟩
private noncomputable def eighth : unitInterval := ⟨1 / 8, by norm_num⟩

private theorem prefixTwo_lower (u : ℕ → unitInterval)
    (h0 : u 0 = 0) (h1 : u 1 = quarter) :
    acceptanceCutoffTwoDiameter ≤ dist (intervalProj u 2 eighth) (intervalProj u 2 1) := by
  let i : unitInterval ≃ᵢ ITree :=
    let hi := Isometry.of_dist_eq (fun s t => intervalDist s t)
    ⟨Equiv.ofBijective atTime ⟨hi.injective, Coding.projection_surjective intervalCode⟩, hi⟩
  let F : ℝ → ℝ := fun t => max (-t) (t - 1 / 4)
  have hF : LipschitzWith 1 F := by
    have hsub : LipschitzWith 1 (fun t : ℝ => t - 1 / 4) :=
      LipschitzWith.mk_one fun a b => by rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
    have hneg : LipschitzWith 1 (fun t : ℝ => -t) := by
      exact LipschitzWith.mk_one fun a b => by
        rw [Real.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    exact (hneg.max hsub).weaken (by norm_num)
  let f : ITree → ℝ := F ∘ Subtype.val ∘ i.symm
  have hf : LipschitzWith 1 f := by
    exact (hF.comp (isometry_subtype_coe.lipschitzWith.comp i.symm.isometry.lipschitzWith)).weaken
      (by norm_num)
  have feq (t : unitInterval) : f (atTime t) = F t := by
    change F ((i.symm (i t) : unitInterval) : ℝ) = F t
    rw [i.symm_apply_apply]
  have hc (j : GluIndex 2) :
      dist (f (gluLeft (atTime ∘ u) 2 j))
        (f (gluRight intervalFour intervalSegments (atTime ∘ u) 2 j)) = 0 := by
    have hj : j.val = 0 := by
      have h : j.val + 1 < 2 := by exact_mod_cast j.property
      omega
    rw [gluLeft, gluRight, hj, attachmentPoint_zero]
    simp only [Function.comp_apply, h0, h1, feq]
    norm_num [F, quarter, acceptanceDiagonalYOne, Real.dist_eq]
  have hb := IdentificationQuotient.le_dist_proj _ _ f hf hc (atTime eighth) (atTime 1)
  rw [feq, feq] at hb
  have hd : dist (F eighth) (F (1 : unitInterval)) = acceptanceCutoffTwoDiameter := by
    norm_num [F, eighth, Real.dist_eq, acceptanceCutoffTwoDiameter]
  exact hd ▸ hb

private theorem infinite_upper (u : ℕ → unitInterval) (hu : DenseRange u)
    (h0 : u 0 = 0) (h1 : u 1 = quarter) (h2 : u 2 = half) (h3 : u 3 = threeQuarter)
    (a b : intervalGlu u ⊤) :
    dist a b ≤ acceptanceInfiniteBouquetDiameterBound := by
  have hbase (t : unitInterval) (ht : t = 0 ∨ t = quarter ∨ t = half ∨
      t = threeQuarter ∨ t = 1) : intervalProj u ⊤ t = intervalProj u ⊤ 0 := by
    have hm1 : runningMax u 1 = quarter := by
      simp only [runningMax, h0, h1]
      exact max_eq_right (by change (0 : ℝ) ≤ 1 / 4; norm_num)
    have hm2 : runningMax u 2 = half := by
      rw [runningMax, hm1, h2]
      exact max_eq_right (by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num)
    have hm3 : runningMax u 3 = threeQuarter := by
      rw [runningMax, hm2, h3]
      exact max_eq_right (by change (1 / 2 : ℝ) ≤ 3 / 4; norm_num)
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · rfl
    · simpa only [hm1, h0] using runningMax_base u 1
    · simpa only [hm2, h0] using runningMax_base u 2
    · simpa only [hm3, h0] using runningMax_base u 3
    · simpa only [h0] using endpoint_base u hu
  have hrad (t : unitInterval) : dist (intervalProj u ⊤ t) (intervalProj u ⊤ 0) ≤ 1 / 4 := by
    have hnear : ∃ r : unitInterval, (r = 0 ∨ r = quarter ∨ r = half ∨
        r = threeQuarter ∨ r = 1) ∧ |(t : ℝ) - (r : ℝ)| ≤ 1 / 4 := by
      by_cases hq : (t : ℝ) ≤ 1 / 4
      · refine ⟨0, Or.inl rfl, abs_le.mpr ⟨?_, ?_⟩⟩
        · change -(1 / 4) ≤ (t : ℝ) - 0
          linarith [t.property.1]
        · change (t : ℝ) - 0 ≤ 1 / 4
          linarith
      by_cases hh : (t : ℝ) ≤ 1 / 2
      · refine ⟨quarter, Or.inr (Or.inl rfl), abs_le.mpr ⟨?_, ?_⟩⟩
        · change -(1 / 4) ≤ (t : ℝ) - 1 / 4
          linarith
        · change (t : ℝ) - 1 / 4 ≤ 1 / 4
          linarith
      by_cases ht : (t : ℝ) ≤ 3 / 4
      · refine ⟨half, Or.inr (Or.inr (Or.inl rfl)), abs_le.mpr ⟨?_, ?_⟩⟩
        · change -(1 / 4) ≤ (t : ℝ) - 1 / 2
          linarith
        · change (t : ℝ) - 1 / 2 ≤ 1 / 4
          linarith
      · refine ⟨threeQuarter, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
          abs_le.mpr ⟨?_, ?_⟩⟩
        · change -(1 / 4) ≤ (t : ℝ) - 3 / 4
          linarith
        · change (t : ℝ) - 3 / 4 ≤ 1 / 4
          linarith [t.property.2]
    obtain ⟨r, hr, hclose⟩ := hnear
    rw [← hbase r hr]
    exact (intervalProj_le u ⊤ t r).trans hclose
  obtain ⟨s, rfl⟩ := intervalProj_surj u ⊤ a
  obtain ⟨t, rfl⟩ := intervalProj_surj u ⊤ b
  refine (dist_triangle _ (intervalProj u ⊤ 0) _).trans ?_
  rw [dist_comm (intervalProj u ⊤ 0)]
  unfold acceptanceInfiniteBouquetDiameterBound
  linarith [hrad s, hrad t]

private theorem diagonal_limit (u : ℕ → unitInterval) (hu : DenseRange u)
    (h0 : u 0 = 0) (h1 : u 1 = quarter) (h2 : u 2 = half) (h3 : u 3 = threeQuarter) :
    0 < ghDist (intervalGlu u 2) (intervalGlu u ⊤) ∧
      Tendsto (fun n : ℕ => ghDist (intervalGlu u (n : ℕ∞)) (intervalGlu u ⊤))
        atTop (𝓝 0) := by
  constructor
  · apply lt_of_le_of_ne dist_nonneg
    intro he
    have hc : toGHSpace (intervalGlu u 2) = toGHSpace (intervalGlu u ⊤) :=
      dist_eq_zero.mp he.symm
    obtain ⟨i⟩ := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp hc
    have hbound := infinite_upper u hu h0 h1 h2 h3
      (i (intervalProj u 2 eighth)) (i (intervalProj u 2 1))
    rw [i.isometry.dist_eq] at hbound
    exact (not_lt_of_ge ((prefixTwo_lower u h0 h1).trans hbound))
      (sub_pos.mp acceptanceDiagonalDiameterGap_pos)
  · have hd : DenseRange (atTime ∘ u) :=
      (Coding.projection_surjective intervalCode).denseRange.comp hu
        (Coding.continuous_projection intervalCode)
    apply tendsto_ghDist_glu_of_pointed_of_dense (fun _ => intervalFour)
      (fun _ => intervalSegments) intervalFour intervalSegments
      (fun _ => atTime ∘ u) (atTime ∘ u) (fun n => (n : ℕ∞)) _ _ hd
    · intro k
      exact (eventually_ge_atTop (k + 1)).mono fun n hn => by exact_mod_cast hn
    · intro k
      have hz : markedGHDist k (atTime ∘ u) (atTime ∘ u) = 0 := by
        let C : GHPCoupling ITree ITree :=
          ⟨ITree, inferInstance, id, id, isometry_id, isometry_id⟩
        refine le_antisymm ((markedGHDist_le k C _ _).trans ?_) (markedGHDist_nonneg _ _ _)
        exact (markedCouplingCost_le_iff _ _ _ _).2
          ⟨by
              change hausdorffDist (range id) (range id : Set ITree) ≤ 0
              simp,
            fun _ => (dist_self _).le⟩
      simpa only [hz] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))

private theorem exists_diagonal_labels :
    ∃ u : ℕ → unitInterval, DenseRange u ∧
      u 0 = 0 ∧ u 1 = quarter ∧ u 2 = half ∧ u 3 = threeQuarter ∧
      ∀ n : ℕ, 0 < n → u n ∈ Ioo (0 : unitInterval) 1 := by
  let U := Ioo (0 : ℝ) 1
  let inc (r : U) : unitInterval := ⟨r.1, Ioo_subset_Icc_self r.2⟩
  have hd : DenseRange inc := by
    have he : Subtype.val '' range inc = U := by
      ext r
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
        exact q.property
      · intro hr
        exact ⟨inc ⟨r, hr⟩, mem_range_self _, rfl⟩
    intro r
    apply closure_subtype.mpr
    rw [he, show closure U = Icc (0 : ℝ) 1 from closure_Ioo (by norm_num)]
    exact r.property
  let _ : Nonempty U := ⟨⟨1 / 2, by norm_num [U]⟩⟩
  let v : ℕ → unitInterval := inc ∘ TopologicalSpace.denseSeq U
  have hv : DenseRange v :=
    hd.comp (TopologicalSpace.denseRange_denseSeq U) (continuous_subtype_val.subtype_mk _)
  let u : ℕ → unitInterval
    | 0 => 0
    | 1 => quarter
    | 2 => half
    | 3 => threeQuarter
    | n + 4 => v n
  refine ⟨u, Dense.mono ?_ hv, rfl, rfl, rfl, rfl, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 4, rfl⟩
  · intro n hn
    match n with
    | 0 => exact (Nat.lt_irrefl 0 hn).elim
    | 1 => change (1 / 4 : ℝ) ∈ Ioo 0 1; norm_num
    | 2 => change (1 / 2 : ℝ) ∈ Ioo 0 1; norm_num
    | 3 => change (3 / 4 : ℝ) ∈ Ioo 0 1; norm_num
    | n + 4 => exact (TopologicalSpace.denseSeq U n).property

example :
    ∃ u : ℕ → unitInterval, u 0 = 0 ∧ u 1 = quarter ∧
      (∀ n : ℕ, 0 < n → u n ∈ Ioo (0 : unitInterval) 1) ∧
      0 < ghDist (intervalGlu u 2) (intervalGlu u ⊤) ∧
      Tendsto (fun n : ℕ => ghDist (intervalGlu u (n : ℕ∞)) (intervalGlu u ⊤))
        atTop (𝓝 0) := by
  obtain ⟨u, hd, h0, h1, h2, h3, hI⟩ := exists_diagonal_labels
  exact ⟨u, h0, h1, hI, diagonal_limit u hd h0 h1 h2 h3⟩

private def endpoints (n : ℕ) : unitInterval := if n = 0 then 0 else 1

private theorem endpoints_identified : intervalProj endpoints 2 1 = intervalProj endpoints 2 0 := by
  have h := gluProj_label_eq intervalFour intervalSegments (atTime ∘ endpoints)
    (N := 2) ⟨0, by norm_num⟩
  rw [attachmentPoint_zero] at h
  exact h

private theorem endpoints_circle_dist (s t : unitInterval) :
    dist (intervalProj endpoints 2 s) (intervalProj endpoints 2 t) =
      min |(s : ℝ) - (t : ℝ)| (1 - |(s : ℝ) - (t : ℝ)|) := by
  have hupper (a b : unitInterval) (hab : a ≤ b) :
      dist (intervalProj endpoints 2 a) (intervalProj endpoints 2 b) ≤
        1 - |(a : ℝ) - (b : ℝ)| := by
    have ha := intervalProj_le endpoints 2 a 0
    have hb := intervalProj_le endpoints 2 1 b
    change dist (intervalProj endpoints 2 a) (intervalProj endpoints 2 0) ≤ |(a : ℝ) - 0| at ha
    change dist (intervalProj endpoints 2 1) (intervalProj endpoints 2 b) ≤ |1 - (b : ℝ)| at hb
    rw [sub_zero, abs_of_nonneg a.property.1] at ha
    rw [abs_of_nonneg (sub_nonneg.mpr b.property.2), endpoints_identified] at hb
    rw [abs_of_nonpos (sub_nonpos.mpr (show (a : ℝ) ≤ b from hab))]
    have h := dist_triangle (intervalProj endpoints 2 a) (intervalProj endpoints 2 0)
      (intervalProj endpoints 2 b)
    linarith
  apply le_antisymm
  · apply le_min (intervalProj_le endpoints 2 s t)
    rcases le_total s t with h | h
    · exact hupper s t h
    · rw [dist_comm, abs_sub_comm]
      exact hupper t s h
  · let f : ITree → ℝ := fun r => min (dist r (atTime s)) (1 - dist r (atTime s))
    have hflip : LipschitzWith 1 (fun r : ℝ => 1 - r) := by
      apply LipschitzWith.mk_one
      intro a b
      rw [Real.dist_eq, Real.dist_eq]
      rw [show 1 - a - (1 - b) = b - a by ring, abs_sub_comm]
    have hd := LipschitzWith.dist_left (atTime s)
    have hf : LipschitzWith 1 f := (hd.min (hflip.comp hd)).weaken (by norm_num)
    have hends : f (atTime (1 : unitInterval)) = f (atTime (0 : unitInterval)) := by
      dsimp only [f]
      rw [intervalDist, intervalDist]
      change min |1 - (s : ℝ)| (1 - |1 - (s : ℝ)|) = min |0 - (s : ℝ)| (1 - |0 - (s : ℝ)|)
      rw [abs_of_nonneg (sub_nonneg.mpr s.property.2),
        abs_of_nonpos (sub_nonpos.mpr s.property.1), min_comm (1 - (s : ℝ))]
      congr 1 <;> ring
    have hpair (j : GluIndex 2) :
        dist (f (gluLeft (atTime ∘ endpoints) 2 j))
          (f (gluRight intervalFour intervalSegments (atTime ∘ endpoints) 2 j)) = 0 := by
      have hj : j.val = 0 := by
        have h : j.val + 1 < 2 := by exact_mod_cast j.property
        omega
      rw [gluLeft, gluRight, hj, attachmentPoint_zero]
      change dist (f (atTime (1 : unitInterval))) (f (atTime (0 : unitInterval))) = 0
      rw [hends, dist_self]
    have h := IdentificationQuotient.le_dist_proj _ _ f hf hpair (atTime s) (atTime t)
    have hs : f (atTime s) = 0 := by simp [f]
    have ht : f (atTime t) = min |(s : ℝ) - (t : ℝ)| (1 - |(s : ℝ) - (t : ℝ)|) := by
      dsimp only [f]
      rw [intervalDist, abs_sub_comm]
    have hnonneg : 0 ≤ f (atTime t) := by
      rw [ht]
      refine le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr ⟨?_, ?_⟩))
      · linarith [s.property.1, t.property.2]
      · linarith [s.property.2, t.property.1]
    rw [dist_comm, Real.dist_eq, hs, sub_zero, abs_of_nonneg hnonneg, ht] at h
    exact h

private theorem endpoints_dist_le_half (a b : intervalGlu endpoints 2) :
    dist a b ≤ 1 / 2 := by
  obtain ⟨s, rfl⟩ := intervalProj_surj endpoints 2 a
  obtain ⟨t, rfl⟩ := intervalProj_surj endpoints 2 b
  rw [endpoints_circle_dist]
  by_cases h : |(s : ℝ) - (t : ℝ)| ≤ 1 / 2
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

example : dist (intervalProj endpoints 2 0) (intervalProj endpoints 2 half) = 1 / 2 := by
  rw [endpoints_circle_dist]
  change min |0 - (1 / 2 : ℝ)| (1 - |0 - (1 / 2 : ℝ)|) = 1 / 2
  norm_num

example : ghDist (intervalGlu endpoints 2) PUnit.{1} ≤ 1 / 4 := by
  have hquarter : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  simpa only [zero_add, add_zero, hquarter] using
    (ghDist_le_of_approx_subsets (s := Set.univ) (fun _ => PUnit.unit)
      (ε₁ := 0) (ε₂ := 1 / 2) (ε₃ := 0)
      (fun x => ⟨x, Set.mem_univ x, (dist_self x).le⟩)
      (fun x => ⟨⟨intervalProj endpoints 2 0, Set.mem_univ _⟩, by cases x; simp⟩)
      (fun x y => by
        change |dist x.1 y.1 - dist (PUnit.unit : PUnit.{1}) PUnit.unit| ≤ 1 / 2
        rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg]
        exact endpoints_dist_le_half x.1 y.1))

private theorem singleton_tree : (SimpleGraph.pathGraph 1).IsTree :=
  SimpleGraph.isTree_pathGraph_add_one 0

example :
    letI := singleton_tree.connected.metricSpace
    let x : ℕ → Fin 1 := fun _ => 0
    ∃ (h4 : FourPoint (Fin 1)) (hs : ∀ a b : Fin 1, ∃ γ, IsSegment a b γ),
      markedGHDist 1 x x = 0 ∧
      ghDist (DiscreteGlu singleton_tree x 2) (Glu h4 hs x 2) = 0 := by
  let _ := singleton_tree.connected.metricSpace
  let x : ℕ → Fin 1 := fun _ => 0
  have h4 : FourPoint (Fin 1) := by
    intro a b c d
    rw [Subsingleton.elim a b, Subsingleton.elim c b, Subsingleton.elim d b]
    simp
  have hs (a b : Fin 1) : ∃ γ, IsSegment a b γ := by
    rw [Subsingleton.elim b a]
    refine ⟨fun _ => a, rfl, rfl, ?_⟩
    intro s hs t ht
    rw [dist_self, Icc_self] at hs ht
    simp_all
  refine ⟨h4, hs, ?_, ?_⟩
  · let C : GHPCoupling (Fin 1) (Fin 1) :=
      ⟨Fin 1, inferInstance, id, id, isometry_id, isometry_id⟩
    refine le_antisymm ((markedGHDist_le 1 C x x).trans ?_) (markedGHDist_nonneg _ _ _)
    exact (markedCouplingCost_le_iff _ _ _ _).2
      ⟨by change hausdorffDist (range id) (range id : Set (Fin 1)) ≤ 0; simp,
        fun _ => (dist_self _).le⟩
  · let F := discreteGluRealization singleton_tree h4 hs id isometry_id x 2
    have hi : Isometry F := isometry_discreteGluRealization singleton_tree h4 hs _ _ _ _
    have hsurj : Function.Surjective F := by
      intro z
      obtain ⟨v, rfl⟩ := IdentificationQuotient.proj_surjective _ _ z
      exact ⟨discreteGluProj singleton_tree x 2 v, discreteGluRealization_proj _ _ _ _ _ _ _ _⟩
    have he := toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨⟨Equiv.ofBijective F ⟨hi.injective, hsurj⟩, hi⟩⟩
    unfold ghDist
    rw [he]
    exact dist_self _

example (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
    scaledBrownianLooptreeGH ⟨1, by norm_num⟩ z = brownianLooptreeGH z :=
  scaledBrownianLooptreeGH_one z

example : scaledBrownianLooptreeLaw ⟨1, by norm_num⟩ = brownianLooptreeLaw :=
  scaledBrownianLooptreeLaw_one

example :
    ∀ᵐ z ∂brownianSampleLaw, ∀ a b : Coding.Space z.1,
      gluProj (Coding.fourPoint z.1) (fun u v => (Coding.isRealTree z.1 u v).1)
        (fun i => Coding.projection z.1 (z.2 i)) ⊤ a =
      gluProj (Coding.fourPoint z.1) (fun u v => (Coding.isRealTree z.1 u v).1)
        (fun i => Coding.projection z.1 (z.2 i)) ⊤ b ↔
      Relation.EqvGen
        (IdentificationQuotient.IsPrescribedPair
          (gluLeft (fun i => Coding.projection z.1 (z.2 i)) ⊤)
          (gluRight (Coding.fourPoint z.1) (fun u v => (Coding.isRealTree z.1 u v).1)
            (fun i => Coding.projection z.1 (z.2 i)) ⊤)) a b := by
  filter_upwards [ae_brownianSample_gluSeparated] with z hz a b
  obtain ⟨hinj, hdegree, hbinary⟩ := hz
  exact gluProj_eq_iff (Coding.fourPoint z.1)
    (fun u v => (Coding.isRealTree z.1 u v).1)
    (fun i => Coding.projection z.1 (z.2 i)) hinj hdegree hbinary a b

example (e : C(unitInterval, ℝ)) (u : ℕ → unitInterval) (c : Ioi (0 : ℝ)) :
    let h4 := Coding.fourPoint e
    let hs := fun a b => (Coding.isRealTree e a b).1
    let x := fun i => Coding.projection e (u i)
    ∃ F : ScaledMetric c (Glu h4 hs x ⊤) ≃ᵢ
        Glu (BrownianLooptreeGluing.scaled_fourPoint c h4) (BrownianLooptreeGluing.scaled_segments c hs)
          (ScaledMetric.toScaled c ∘ x) ⊤,
      ∀ a, F (ScaledMetric.toScaled c (gluProj h4 hs x ⊤ a)) =
        gluProj (BrownianLooptreeGluing.scaled_fourPoint c h4) (BrownianLooptreeGluing.scaled_segments c hs)
          (ScaledMetric.toScaled c ∘ x) ⊤ (ScaledMetric.toScaled c a) :=
  BrownianLooptreeGluing.exists_isometryEquiv_scaled_glu c _ _ _ _

example (c : Ioi (0 : ℝ)) : (c : ℝ) ≠ 0 ∧ ¬ (c : ℝ) < 0 :=
  ⟨ne_of_gt c.property, not_lt_of_ge c.property.le⟩

example (e : C(unitInterval, ℝ)) (hpos : 0 < 1 / Real.sqrt 2) :
    Coding.rootedMeasuredGHSpace (Real.sqrt 2 • e) =
      RootedMeasuredGHSpace.scale (1 / Real.sqrt 2) hpos
        (Coding.rootedMeasuredGHSpace ((2 : ℝ) • e)) :=
  BrownianIdentification.rootedMeasuredGHSpace_sqrt_two_smul hpos e

example (e : C(unitInterval, ℝ)) (hpos : 0 < Real.sqrt 2) :
    Coding.rootedMeasuredGHSpace ((brownianCRTScale : ℝ) • e) =
      RootedMeasuredGHSpace.scale (Real.sqrt 2) hpos
        (Coding.rootedMeasuredGHSpace ((2 : ℝ) • e)) := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  have h := congrArg (RootedMeasuredGHSpace.scale 2 htwo)
    (BrownianIdentification.rootedMeasuredGHSpace_sqrt_two_smul (one_div_pos.mpr hpos) e)
  simp only [Coding.rootedMeasuredGHSpace_smul, smul_smul] at h
  have hscalar : 2 * (1 / Real.sqrt 2 * 2) = Real.sqrt 2 * 2 := by
    have hs := Real.mul_self_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    field_simp
    nlinarith
  rw [Coding.rootedMeasuredGHSpace_smul, smul_smul]
  change Coding.rootedMeasuredGHSpace ((2 * Real.sqrt 2) • e) =
    Coding.rootedMeasuredGHSpace ((Real.sqrt 2 * 2) • e)
  simpa only [smul_smul, hscalar] using h

example {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (B : Ω → (n : ℕ) → Marchal.State (n + 1))
    (e : Ω → C(unitInterval, ℝ)) (u : Ω → ℕ → unitInterval)
    (hBmeas : Measurable B) (heUmeas : Measurable (fun ω => (e ω, u ω)))
    (hB : ν.map B = remyProcessLaw)
    (heU : ν.map (fun ω => (e ω, u ω)) = brownianSampleLaw)
    (hpoint : ∀ k : ℕ, ∀ᵐ ω ∂ν, Tendsto (fun n =>
      letI := (remyRep (B ω n)).tree.connected.metricSpace
      markedGHDist k
        (fun i => ScaledMetric.toScaled (remyScale n) (remyLabels (remyRep (B ω n)) i))
        (fun i => ScaledMetric.toScaled brownianCRTScale (Coding.projection (e ω) (u ω i))))
      atTop (𝓝 0)) :
    ∃ Z : (ℕ → PlaneTree) → GHSpace, Measurable Z ∧
      planeProcessLaw.map Z = scaledBrownianLooptreeLaw brownianCRTScale ∧
      ∀ᵐ ω ∂planeProcessLaw, Tendsto (plantedLoopGHSequence ω) atTop (𝓝 (Z ω)) :=
  tendsto_remyLoop_brownianLooptree_of_remyPointed ν B e u hBmeas heUmeas hB heU hpoint

end BGWTest.GluingLimitNarrow
