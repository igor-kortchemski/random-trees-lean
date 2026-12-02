/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.NoncrossingTreeCodingAux
import all BGW.Laminations.NoncrossingTreeCodingAuxConvergence2
import all BGW.Laminations.NoncrossingTreeCodingAuxCadlag
import all BGW.Laminations.NoncrossingTreeCodingAuxJumpGrid
import BGW.Laminations.BrownianWalkApproximationAux
import BGW.Laminations.CadlagApproximationAux
import BGW.Laminations.CadlagAux

/-!
# Compact-lamination convergence for embedded noncrossing trees

Forward chord approximation and the two compact-valued convergence criteria.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Skorokhod BGW.Combinatorics.NonCrossingTree

namespace BGW.Laminations

noncomputable section

/-- Add the two representations of the root point and the degenerate chords at tree
vertices. These pairs allow approximation in the time square. -/
private def treeRelationWithVertices {n : ℕ} (θ : NoncrossingTree n) :
    Set (unitInterval × unitInterval) :=
  noncrossingTreeChordRelation θ ∪
    (Set.range (fun j : Fin n => (clockTime j, clockTime j)) ∪
      {(0, 1), (1, 0)})

private theorem treeRelationWithVertices_compacts {n : ℕ} (hn : 2 ≤ n)
    (θ : NoncrossingTree n) :
    codedCompactsOfRelation (treeRelationWithVertices θ) = noncrossingTreeCompacts θ := by
  apply NonemptyCompacts.ext
  change closure (codedSet (treeRelationWithVertices θ)) =
    closure (codedSet (noncrossingTreeChordRelation θ))
  congr 1
  ext z
  simp only [codedSet, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl hz
    rcases hp with hp | hp
    · exact Or.inr ⟨p, hp, hz⟩
    rcases hp with ⟨i, rfl⟩ | hp
    · let _ : n.AtLeastTwo := ⟨hn⟩
      obtain ⟨j, hj⟩ := θ.isTree.connected.preconnected.exists_adj_of_nontrivial i
      have he : s(i, j) ∈ θ.edges :=
        ((SimpleGraph.fromEdgeSet_adj (↑θ.edges : Set (Sym2 (Fin n)))).mp hj).1
      have hz' : z = boundaryPoint (clockTime i) := by
        apply Subtype.ext
        simpa [chord] using hz
      refine Or.inr ⟨(clockTime i, clockTime j), ⟨i, j, he, rfl⟩, ?_⟩
      rw [hz']
      exact left_mem_segment ℝ _ _
    · have hp' : p = ((0 : unitInterval), 1) ∨ p = (1, 0) := by simpa using hp
      rcases hp' with rfl | rfl
      · exact Or.inl (by simpa only [chord, ← boundaryPoint_zero_eq_one] using hz)
      · exact Or.inl (by simpa only [chord, ← boundaryPoint_zero_eq_one] using hz)
  · rintro (hz | ⟨p, hp, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨p, Or.inl hp, hz⟩

private theorem nonCrossingFamily_treeRelationWithVertices {n : ℕ} (θ : NoncrossingTree n) :
    NonCrossingFamily (treeRelationWithVertices θ) := by
  have hdegenerate {p : unitInterval × unitInterval}
      (hp : p ∈ Set.range (fun j : Fin n => (clockTime j, clockTime j)) ∪
        ({(0, 1), (1, 0)} : Set (unitInterval × unitInterval)))
      (q : unitInterval × unitInterval) :
      NonCrossingPair p q := by
    rcases hp with ⟨j, rfl⟩ | hp
    · exact nonCrossingPair_diagonal_left (clockTime j) q
    · have hp' : p = ((0 : unitInterval), 1) ∨ p = (1, 0) := by simpa using hp
      rcases hp' with rfl | rfl <;>
        simpa only [NonCrossingPair, chord, openChord, ← boundaryPoint_zero_eq_one] using
          nonCrossingPair_diagonal_left 0 q
  intro p hp q hq
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · exact nonCrossingFamily_noncrossingTreeChordRelation θ p hp q hq
    · exact (hdegenerate hq p).symm
  · exact hdegenerate hp q

private theorem treeHeight_pos_of_one_lt_size (t : PlaneTree) (ht : 1 < t.size) :
    0 < t.treeHeight := by
  let i : Fin t.size := ⟨1, ht⟩
  have hi : 0 < t.height i := by
    rw [PlaneTree.height_eq_card_recordMin]
    refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp [i], ?_⟩⟩
    intro k _ hki
    have hk : k < t.increments.length := by
      rw [PlaneTree.length_increments]
      exact hki.trans_lt ht
    simpa [PlaneTree.lukasiewicz] using PlaneTree.sum_take_increments_nonneg t hk
  exact hi.trans_le (Finset.le_sup (f := t.height) (Finset.mem_univ i))

private theorem tendsto_size_atTop_of_continuous_walk (f : C(unitInterval, ℝ))
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k) (θ : (k : ℕ) → NoncrossingTree (q k))
    (B : ℕ → ℝ)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) : Tendsto q atTop atTop := by
  have hsome : ∃ s : unitInterval, s < 1 ∧ f s ≠ 0 := by
    by_contra! h
    have hfzero (u : unitInterval) : f u = 0 := by
      rcases eq_or_lt_of_le u.2.2 with hu | hu
      · rw [show u = 1 from Subtype.ext hu, ← hloop]
        exact h 0 zero_lt_one
      · exact h _ hu
    have hlocal (u : unitInterval) : IsLocalMin f u :=
      Eventually.of_forall (fun v => by rw [hfzero u, hfzero v])
    let u : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    let v : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    have heq := hf (s := u) (t := v)
      (show u ∈ Ioo (0 : unitInterval) 1 from
        ⟨show (0 : ℝ) < 1 / 3 by norm_num, show (1 / 3 : ℝ) < 1 by norm_num⟩)
      (show v ∈ Ioo (0 : unitInterval) 1 from
        ⟨show (0 : ℝ) < 2 / 3 by norm_num, show (2 / 3 : ℝ) < 1 by norm_num⟩)
      (hlocal u) (hlocal v) (by rw [hfzero u, hfzero v])
    have hreal := congrArg Subtype.val heq
    norm_num [u, v] at hreal
  obtain ⟨s, hs, hnz⟩ := hsome
  let w := fun k => stepPath (shape (hq k) (θ k)).increments (B k)
  have htwo : ∀ᶠ k in atTop, 2 ≤ q k := by
    filter_upwards [(tendsto_iSup_dist_of_tendsto_ofContinuous hwalk).eventually
      (Iio_mem_nhds (abs_pos.mpr hnz))] with k hk
    by_contra! h
    have heq : q k = 1 := by have := hq k; omega
    have hw : w k s = 0 := by
      have hfloor : treeGridIndex (q k) s = 0 := by
        rw [heq, treeGridIndex, Nat.cast_one, one_mul]
        exact Nat.floor_eq_zero.mpr hs
      have hh : (shape (hq k) (θ k)).increments.length = q k := by simp
      change (((shape (hq k) (θ k)).increments.take
        ⌊((shape (hq k) (θ k)).increments.length : ℝ) * (s : ℝ)⌋₊).sum : ℝ) / B k = 0
      rw [hh, ← treeGridIndex, hfloor]
      simp
    have hdist : dist (w k s) (f s) ≤ ⨆ u, dist (w k u) (f u) :=
      le_ciSup (by
        simpa [ofContinuous] using
          bddAbove_comp_dist (T := 1) zero_le_one (w k) (ofContinuous (T := 1) f)
            (OrderIso.refl _)) s
    rw [hw, Real.dist_eq, zero_sub, abs_neg] at hdist
    exact (lt_irrefl _) (hdist.trans_lt hk)
  apply tendsto_atTop.2
  intro N
  have hN : (0 : ℝ) < N + 1 := by positivity
  filter_upwards [htwo, hheight.eventually (Iio_mem_nhds (one_div_pos.mpr hN))] with k htwo hk
  by_contra! hlt
  have hh : 1 ≤ (shape (hq k) (θ k)).treeHeight := treeHeight_pos_of_one_lt_size _
    (by rw [size_shape]; exact htwo)
  have hqR : (0 : ℝ) < q k := by exact_mod_cast hq k
  have hqN : (q k : ℝ) ≤ (N : ℝ) + 1 := by
    exact (show (q k : ℝ) ≤ N by exact_mod_cast hlt.le).trans (by linarith)
  have hsmall : 1 / ((N : ℝ) + 1) ≤
      ((shape (hq k) (θ k)).treeHeight : ℝ) / q k :=
    (one_div_le_one_div_of_le hqR hqN).trans
      ((div_le_div_iff_of_pos_right hqR).2 (by exact_mod_cast hh))
  exact (lt_irrefl _) (hsmall.trans_lt hk)

private theorem approximates_tree_vertex_diagonal {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (hqtop : Tendsto q atTop atTop) (θ : (k : ℕ) → NoncrossingTree (q k))
    (u : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ z ∈ treeRelationWithVertices (θ k), dist (u, u) z < ε := by
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  filter_upwards [hmesh.eventually (Iio_mem_nhds hε)] with k hk
  let n := q k
  let i : Fin n := ⟨min (treeGridIndex n u) (n - 1), by
    have := hq k
    exact (min_le_right _ _).trans_lt (by omega)⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast hq k
  have hu : (u : ℝ) - 1 / n ≤ (i.1 : ℝ) / n ∧ (i.1 : ℝ) / n ≤ u := by
    have hF := treeGridIndex_div_bounds (hq k) u
    by_cases hi : treeGridIndex n u ≤ n - 1
    · have hv : i.1 = treeGridIndex n u := min_eq_left hi
      rw [hv]
      exact ⟨by linarith [hF.2], hF.1⟩
    · have hFn : treeGridIndex n u = n := by
        have := treeGridIndex_le n u
        omega
      have hi' : i.1 = n - 1 := min_eq_right (by omega)
      rw [hi']
      have hne : (n : ℝ) ≠ 0 := hn.ne'
      have heq : ((n - 1 : ℕ) : ℝ) / n = 1 - 1 / (n : ℝ) := by
        rw [Nat.cast_sub (hq k), Nat.cast_one, sub_div, div_self hne]
      have hu1 : (u : ℝ) = 1 := by
        rw [hFn, div_self hne] at hF
        exact le_antisymm u.2.2 hF.1
      rw [heq, hu1]
      exact ⟨le_rfl, sub_le_self _ (by positivity)⟩
  have hdist : dist u (clockTime i) < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, coe_clockTime, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact (show (u : ℝ) - i.1 / (n : ℝ) ≤ 1 / (n : ℝ) by linarith [hu.1]).trans_lt hk
  exact ⟨(clockTime i, clockTime i), Or.inr (Or.inl ⟨i, rfl⟩),
    by rw [Prod.dist_eq]; exact max_lt hdist hdist⟩

private theorem approximatesRelation_noncrossingTreeChordRelation_continuous
    (f : C(unitInterval, ℝ))
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t)
    (hqtop : Tendsto q atTop atTop) :
    ApproximatesRelation (continuousChordRelation f)
      (fun k => treeRelationWithVertices (θ k)) := by
  have hOrdered (s t : unitInterval) (hst : s < t) (hp : (s, t) ∈ continuousChordRelation f)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, ∃ z ∈ treeRelationWithVertices (θ k), dist (s, t) z < ε := by
    by_cases hroot : (s, t) = ((0 : unitInterval), 1)
    · exact Eventually.of_forall fun k =>
        ⟨(s, t), Or.inr (Or.inr (by simp [hroot])), by simpa using hε⟩
    · obtain ⟨a, b, c, d, hab, hbc, hcd, hs, ht, L, ha, hd, hmid⟩ :=
        ConditionedDissection.chord_windows f hf hmin
          (fun u => hloop ▸ hmin u) hst hroot hp (half_pos hε)
      filter_upwards [approximates_continuous_walk_window f hq hqtop θ B hB hheight hwalk
        hε hab hbc hcd hs ht ha hd hmid] with k hk
      obtain ⟨z, hz, hdist⟩ := hk
      exact ⟨z, Or.inl hz, hdist⟩
  rintro ⟨s, t⟩ hp ε hε
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hOrdered s t hst hp ε hε
  · exact approximates_tree_vertex_diagonal hq hqtop θ s hε
  · filter_upwards [hOrdered t s hts ((continuousChordRelation_symm f).mp hp) ε hε]
      with k hk
    obtain ⟨⟨u, v⟩, hz, hdist⟩ := hk
    refine ⟨(v, u), ?_, ?_⟩
    · rcases hz with ⟨a, b, hab, h⟩ | ⟨j, h⟩ | hz
      · cases h
        exact Or.inl ⟨b, a, Sym2.eq_swap ▸ hab, rfl⟩
      · cases h
        exact Or.inr (Or.inl ⟨j, rfl⟩)
      · have heq : (u, v) = ((0 : unitInterval), 1) ∨ (u, v) = (1, 0) := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
        rcases heq with h | h <;> cases h <;> exact Or.inr (Or.inr (by simp))
    · simpa only [Prod.dist_eq, max_comm] using hdist

private theorem approximatesRelation_noncrossingTreeChordRelation_cadlag
    (Z : D 1 ℝ)
    (ℓ : unitInterval → unitInterval) {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k : ℕ) : ℝ) / q k) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / childCount (hq k) (θ k) (i k))
        atTop (𝓝 (ℓ s : ℝ)))
    (hlabel : ∀ u, 0 < pathJump Z u → ¬ IsLocalMin Z (jumpLabelPoint Z u (ℓ u)))
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z) :
    Tendsto q atTop atTop ∧ ApproximatesRelation (triangulatedChordRelation Z ℓ)
      (fun k => treeRelationWithVertices (θ k)) := by
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  have hparent (u : unitInterval) (hu : 0 < pathJump Z u) :
      ∃ i : (k : ℕ) → Fin (q k), Tendsto q atTop atTop ∧ Tendsto B atTop atTop ∧
        (∀ᶠ k in atTop, walkVertexTime (i k) = σ k u) ∧
        Tendsto (fun k =>
          clockTime (vertexClock (hq k) (noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k))
            (i k))) atTop (𝓝 (jumpLabelPoint Z u (ℓ u))) := by
    have hu0 := pos_of_pathJump_pos Z hu
    have hu1 : u < 1 := by
      by_contra! h
      have heq : u = 1 := top_unique h
      rw [heq, pathJump, cadlag_leftLim_one_eq Z hZ1 hZpos hjump, sub_self] at hu
      exact (lt_irrefl _) hu
    exact cadlag_matched_parent_clock Z ℓ hq θ B hB hheight hwalk hZ1 hZpos hjump
      hafter hbefore σ hσ u hu hu1 (hlabel u hu) (hleft u hu0 hu1)
  have hqtop : Tendsto q atTop atTop := by
    obtain ⟨u, _, hu⟩ := (dense_iff_inter_open.mp hdense)
      (Ioo (0 : unitInterval) 1) isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
    obtain ⟨_, hqtop, _, _, _⟩ := hparent u
      (lt_of_le_of_ne (sub_nonneg.mpr (hjump u)) hu.symm)
    exact hqtop
  have hfan : ApproximatesRelation (faceFanRelation Z ℓ)
      (fun k => treeRelationWithVertices (θ k)) := by
    rintro p ⟨u, hu, r, hr, hpair⟩ ε hε
    obtain ⟨i, _, hBtop, hi, hc⟩ := hparent u hu
    obtain ⟨a, c, hua, hac, hra, hrc, H, hH, hlow, hhigh⟩ :=
      exists_faceBoundary_drop_window Z hZ1 hZpos hjump hmin hafter hbefore hu hr
        (half_pos hε)
    filter_upwards [eventually_child_clock_of_face_window Z hq hqtop θ B hB hBtop
      hheight σ hσ i hi hu hZ1 hZpos hjump hbefore hε hua hac hra hrc hH hlow hhigh,
      Metric.tendsto_nhds.mp hc ε hε] with k hk hp
    let D := noncrossingTreeEquiv_decoratedPlaneTree (hq k) (θ k)
    obtain ⟨j, hj, hdistj⟩ := hk
    have hedge : s(vertexClock (hq k) D j.1, vertexClock (hq k) D (parentIndex D j)) ∈
        (leftCornerInverse (hq k) D).edges :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    rw [hj] at hedge
    have he : s(vertexClock (hq k) D j.1, vertexClock (hq k) D (i k)) ∈ (θ k).edges := by
      simpa only [D, leftCornerInverse_noncrossingTreeEquiv] using hedge
    rw [dist_comm] at hp
    rcases hpair with rfl | rfl
    · exact ⟨_, Or.inl ⟨_, _, Sym2.eq_swap ▸ he, rfl⟩, max_lt hp hdistj⟩
    · exact ⟨_, Or.inl ⟨_, _, he, rfl⟩, max_lt hdistj hp⟩
  have hfanClosure : ApproximatesRelation (closure (faceFanRelation Z ℓ))
      (fun k => treeRelationWithVertices (θ k)) :=
    hfan.mono_of_subset_closure Subset.rfl
  have hsymmetric {s t : unitInterval} (h : (s, t) ∈ closure (faceFanRelation Z ℓ)) :
      (t, s) ∈ closure (faceFanRelation Z ℓ) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨⟨u, v⟩, hp, hdist⟩ := Metric.mem_closure_iff.mp h ε hε
    refine ⟨(v, u), (faceFanRelation_symm Z ℓ).mp hp, ?_⟩
    simpa only [Prod.dist_eq, max_comm] using hdist
  have hJump : ApproximatesRelation (jumpCadlagChordRelation Z)
      (fun k => treeRelationWithVertices (θ k)) := by
    rintro ⟨s, t⟩ (h | ⟨hs, hfr⟩ | ⟨ht, hfr⟩) ε hε
    · change s = t at h
      subst t
      exact approximates_tree_vertex_diagonal hq hqtop θ s hε
    · exact hfanClosure _ (positive_return_mem_closure_faceFan Z ℓ hZ1 hZpos hjump hdense
        hafter hbefore hlocal hs hfr) ε hε
    · exact hfanClosure _ (hsymmetric (positive_return_mem_closure_faceFan Z ℓ hZ1 hZpos
        hjump hdense hafter hbefore hlocal ht hfr)) ε hε
  have hbase : ApproximatesRelation (cadlagChordRelation Z)
      (fun k => treeRelationWithVertices (θ k)) := by
    apply hJump.mono_of_subset_closure
    rw [closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal]
  refine ⟨hqtop, ?_⟩
  intro p hp
  rcases hp with hp | hp
  · exact hbase p hp
  · exact hfan p hp

/-- [KortchemskiMarzouk2015], Proposition `prop:invcontinu`: sublinear shape height and
convergence of the rescaled Łukasiewicz path to a continuous excursion with distinct local
minima give Hausdorff convergence to the triangulation coded by that excursion, whatever the
embeddings. -/
theorem tendsto_noncrossingTreeCompacts_continuous (f : C(unitInterval, ℝ))
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (hf : DistinctLocalMinima f) (hloop : f 0 = f 1) (hmin : ∀ t, f 0 ≤ f t) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop (𝓝 (continuousCompacts f)) := by
  have hqtop : Tendsto q atTop atTop :=
    tendsto_size_atTop_of_continuous_walk f hq θ B hheight hwalk hf hloop
  have hlim := tendsto_codedCompactsOfRelation_of_maximal
    (fun k => treeRelationWithVertices (θ k)) (continuousChordRelation f)
    (approximatesRelation_noncrossingTreeChordRelation_continuous
      f hq θ B hB hheight hwalk hf hloop hmin hqtop)
    (fun k => nonCrossingFamily_treeRelationWithVertices (θ k))
    (continuousCompacts_maximal f hloop hmin)
  apply hlim.congr'
  filter_upwards [hqtop.eventually_ge_atTop 2] with k hk
  exact treeRelationWithVertices_compacts hk (θ k)

/-- The dense-jump specialization of [KortchemskiMarzouk2015], Proposition `prop:invcadlag`,
used by the stable client: sublinear shape height, Skorokhod convergence of the rescaled
Łukasiewicz path, convergence of the normalized left counts at every macroscopic jump, and
absence of a local minimum at every special vertex give convergence to the decorated
triangulation. The proof applies `tendsto_vertexClock_div_jumpLabelPoint` at each jump. -/
theorem tendsto_noncrossingTreeCompacts_cadlag (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    {q : ℕ → ℕ} (hq : ∀ k, 0 < q k)
    (θ : (k : ℕ) → NoncrossingTree (q k)) (B : ℕ → ℝ)
    (hB : ∀ k, 0 < B k)
    (hheight : Tendsto (fun k => ((shape (hq k) (θ k)).treeHeight : ℝ) / q k) atTop (𝓝 0))
    (hwalk : Tendsto (fun k => stepPath (shape (hq k) (θ k)).increments (B k)) atTop (𝓝 Z))
    (hleft : ∀ s : unitInterval, 0 < s → s < 1 →
      ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
      Tendsto (fun k => ((i k : ℕ) : ℝ) / q k) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun k => (childCount (hq k) (θ k) (i k) : ℝ) / B k) atTop (𝓝 c) →
      Tendsto (fun k => (leftCount (hq k) (θ k) (i k) : ℝ) / childCount (hq k) (θ k) (i k))
        atTop (𝓝 (ℓ s : ℝ)))
    (hlabel : ∀ u, 0 < pathJump Z u → ¬ IsLocalMin Z (jumpLabelPoint Z u (ℓ u)))
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z) :
    Tendsto (fun k => noncrossingTreeCompacts (θ k)) atTop
      (𝓝 (triangulatedCompacts Z ℓ)) := by
  obtain ⟨hqtop, happrox⟩ :=
    approximatesRelation_noncrossingTreeChordRelation_cadlag Z ℓ hq θ B hB hheight hwalk
      hleft hlabel hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal
  have hlim := tendsto_codedCompactsOfRelation_of_maximal
    (fun k => treeRelationWithVertices (θ k)) (triangulatedChordRelation Z ℓ) happrox
    (fun k => nonCrossingFamily_treeRelationWithVertices (θ k))
    (triangulatedCompacts_maximal Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal ℓ)
  apply hlim.congr'
  filter_upwards [hqtop.eventually_ge_atTop 2] with k hk
  exact treeRelationWithVertices_compacts hk (θ k)

end

end BGW.Laminations
