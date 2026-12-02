/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Brownian
public import BGW.Laminations.FactorizationBrownianReductionsAuxBoundary
public import BGW.Laminations.FactorizationBrownianReductionsAuxChords
public import BGW.Laminations.FactorizationBrownianReductionsAuxLaw
public import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning

/-!
# Factorization chords near coding-excursion laminations

The factorization chords of a prefix of a minimal factorization of the long cycle and the dotted
chords of its prefix partition, written with the bodies of the home module's relations. The
sequential reduction `tendsto_fact_of_tendsto_dotted` (source `lem:reduction_FtoK`, for an
arbitrary sequence of sizes) gives a uniform form: near a coding-excursion lamination, the two
compacts are uniformly close, and the joint law of the two compacts converges to the diagonal
image of the limit law of the dotted compacts. All statements are implementation support for the
[FerayKortchemski2018] factorization and joint-law reductions.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory
open BGW BGW.Combinatorics BGW.Combinatorics.NonCrossingPartition
open scoped BGW.Laminations

namespace BGW.Laminations.LongCycleFactorization.AuxFactorization

open BGW.Laminations BGW.Combinatorics.NonCrossing LongCycleFactorization.AuxSpanning
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

/-- The dotted compact of the `K`-prefix partition. -/
abbrev dottedC (n K : ℕ) (g : MinimalFactorization (finRotate n)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (dottedRel (prefixPartition n K g))

/-- The compact of the first `K` factorization chords. -/
abbrev factC (n K : ℕ) (g : MinimalFactorization (finRotate n)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (factRel n K g)

/-! ### Hausdorff limits of compacts and of finite relations -/

/-- Points of a Hausdorff limit are approached by points of the approximants. -/
private theorem exists_near_of_tendsto {X : Type*} [MetricSpace X] {C : ℕ → NonemptyCompacts X}
    {C₀ : NonemptyCompacts X} (h : Tendsto C atTop (𝓝 C₀)) {x : X} (hx : x ∈ C₀) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ y ∈ C j, dist y x < ε := by
  filter_upwards [(tendsto_iff_dist_tendsto_zero.mp h).eventually (gt_mem_nhds hε)] with j hj
  rw [NonemptyCompacts.dist_eq] at hj
  exact Metric.exists_dist_lt_of_hausdorffDist_lt' hx hj
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C j).nonempty C₀.nonempty
      (C j).isCompact.isBounded C₀.isCompact.isBounded)

/-- A point frequently approached by points of the approximants lies in the Hausdorff limit. -/
private theorem mem_of_frequently_near {X : Type*} [MetricSpace X] {C : ℕ → NonemptyCompacts X}
    {C₀ : NonemptyCompacts X} (h : Tendsto C atTop (𝓝 C₀)) {x : X}
    (hfr : ∀ ε > 0, ∃ᶠ j in atTop, ∃ y ∈ C j, dist y x < ε) : x ∈ C₀ := by
  suffices hx : x ∈ closure (C₀ : Set X) by
    rwa [C₀.isCompact.isClosed.closure_eq] at hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, ⟨y, hy, hyx⟩, hj⟩ := ((hfr (ε / 2) (half_pos hε)).and_eventually
    ((tendsto_iff_dist_tendsto_zero.mp h).eventually (gt_mem_nhds (half_pos hε)))).exists
  rw [NonemptyCompacts.dist_eq] at hj
  obtain ⟨z, hz, hyz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hj
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C j).nonempty C₀.nonempty
      (C j).isCompact.isBounded C₀.isCompact.isBounded)
  refine ⟨z, hz, ?_⟩
  have := dist_triangle x y z
  rw [dist_comm x y] at this
  linarith

/-- The compact relation of a finite relation, with the zero fallback pair. -/
private def relC (A : Set (unitInterval × unitInterval)) (hA : A.Finite) :
    NonemptyCompacts (unitInterval × unitInterval) :=
  ⟨⟨insert (0, 0) A, (hA.insert _).isCompact⟩, Set.insert_nonempty _ _⟩

/-- Adding the zero pair does not change a coded compact. -/
private theorem codedCompactsOfRelation_insert (A : Set (unitInterval × unitInterval)) :
    codedCompactsOfRelation (insert (0, 0) A) = codedCompactsOfRelation A := by
  apply NonemptyCompacts.ext
  change closure (codedSet (insert (0, 0) A)) = closure (codedSet A)
  congr 1
  ext z
  simp only [codedSet, Set.mem_union, Set.biUnion_insert]
  tauto

/-- Hausdorff convergence of finite relations gives convergence of their coded compacts. -/
private theorem tendsto_coded_of_tendsto_relC {A : ℕ → Set (unitInterval × unitInterval)}
    (hA : ∀ j, (A j).Finite) {R : NonemptyCompacts (unitInterval × unitInterval)}
    (h : Tendsto (fun j => relC (A j) (hA j)) atTop (𝓝 R)) :
    Tendsto (fun j => codedCompactsOfRelation (A j)) atTop
      (𝓝 (codedCompactsOfRelation (R : Set (unitInterval × unitInterval)))) := by
  have h2 := tendsto_codedCompactsOfRelation (fun j => insert (0, 0) (A j)) R ?_ ?_
  · simpa only [codedCompactsOfRelation_insert] using h2
  · intro p hp ε hε
    filter_upwards [exists_near_of_tendsto h hp hε] with j ⟨y, hy, hyp⟩
    exact ⟨y, hy, by rwa [dist_comm]⟩
  · rintro p ⟨φ, hφ, q, hq, hqlim⟩
    apply mem_of_frequently_near h
    intro ε hε
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk1, hk2⟩ := ((hqlim.eventually (Metric.ball_mem_nhds p hε)).and
      (eventually_ge_atTop N)).exists
    exact ⟨φ k, hk2.trans (hφ.id_le k), q k, hq k, hk1⟩

/-- Compatible pairs form a closed set. -/
private theorem isClosed_nonCrossing :
    IsClosed {z : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
      NonCrossingPair z.1 z.2} := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  exact NonCrossingPair.of_tendsto ((continuous_fst.tendsto _).comp hux)
    ((continuous_snd.tendsto _).comp hux) hu

/-- Compatibility passes to Hausdorff limits of finite relations along the same sequence. -/
private theorem nonCrossing_of_limits {X Y : ℕ → Set (unitInterval × unitInterval)}
    (hX : ∀ j, (X j).Finite) (hY : ∀ j, (Y j).Finite)
    {RX RY : NonemptyCompacts (unitInterval × unitInterval)}
    (hRX : Tendsto (fun j => relC (X j) (hX j)) atTop (𝓝 RX))
    (hRY : Tendsto (fun j => relC (Y j) (hY j)) atTop (𝓝 RY))
    (hnc : ∀ j, ∀ a ∈ insert (0, 0) (X j), ∀ b ∈ insert (0, 0) (Y j), NonCrossingPair a b) :
    ∀ p ∈ RX, ∀ q ∈ RY, NonCrossingPair p q := by
  intro p hp q hq
  suffices hpq : (p, q) ∈ closure {z : (unitInterval × unitInterval) ×
      (unitInterval × unitInterval) | NonCrossingPair z.1 z.2} by
    rw [isClosed_nonCrossing.closure_eq] at hpq
    exact hpq
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j, ⟨a, ha, hap⟩, ⟨b, hb, hbq⟩⟩ := ((exists_near_of_tendsto hRX hp hε).and
    (exists_near_of_tendsto hRY hq hε)).exists
  refine ⟨(a, b), hnc j a ha b hb, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_comm p a, dist_comm q b]
  exact ⟨hap, hbq⟩

/-! ### Finite-stage facts -/

/-- The dotted relation is finite. -/
private theorem dottedRel_finite {n : ℕ} (P : NonCrossingPartition n) : (dottedRel P).Finite :=
  (Set.finite_range fun i : Fin n =>
    (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))).subset
    (by rintro p ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)

/-- The factorization relation is finite. -/
private theorem factRel_finite (n K : ℕ) (g : MinimalFactorization (finRotate n)) :
    (factRel n K g).Finite :=
  (Set.finite_range fun ab : Fin n × Fin n => (labelTime ab.1, labelTime ab.2)).subset
    (by rintro p ⟨a, b, -, -, rfl⟩; exact ⟨(a, b), rfl⟩)

/-- Dotted chords, with the zero pair, are pairwise compatible. -/
private theorem nonCrossing_dotted_dotted {n : ℕ} (P : NonCrossingPartition n) :
    ∀ a ∈ insert (0, 0) (dottedRel P), ∀ b ∈ insert (0, 0) (dottedRel P),
      NonCrossingPair a b := by
  rintro a (rfl | ⟨i, -, rfl⟩) b (rfl | ⟨j, -, rfl⟩)
  · exact nonCrossingPair_diagonal_left 0 _
  · exact nonCrossingPair_diagonal_left 0 _
  · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left 0 _)
  · exact nonCrossingFamily_finiteChordRelation P _ ⟨i, rfl⟩ _ ⟨j, rfl⟩

/-- Factorization chords and dotted chords, with the zero pair, are compatible. -/
private theorem nonCrossing_fact_dotted {n K : ℕ} (g : MinimalFactorization (finRotate n)) :
    ∀ b ∈ insert (0, 0) (factRel n K g),
      ∀ a ∈ insert (0, 0) (dottedRel (prefixPartition n K g)), NonCrossingPair b a := by
  rintro b (rfl | ⟨x, y, hxy, hsw, rfl⟩) a (rfl | ⟨i, hi, rfl⟩)
  · exact nonCrossingPair_diagonal_left 0 _
  · exact nonCrossingPair_diagonal_left 0 _
  · exact NonCrossingPair.symm (nonCrossingPair_diagonal_left 0 _)
  · apply NonCrossingPair.symm
    rcases dChord_of_dotted _ i hi with h | h
    · exact nonCrossing_dotted_fact g h hxy hsw
    · exact BrownianAux.nonCrossingPair_swap_left (nonCrossing_dotted_fact g h hxy hsw)

/-- A boundary point of a factorization chord lies in the factorization compact. -/
private theorem bp_mem_factC {n K : ℕ} (g : MinimalFactorization (finRotate n)) {i y : Fin n}
    (hiy : i ≠ y) (hsw : Equiv.swap i y ∈ g.1.1.take K) :
    boundaryPoint (labelTime i) ∈ factC n K g :=
  subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime i, labelTime y),
    Set.mem_iUnion.mpr ⟨⟨i, y, hiy, hsw, rfl⟩, left_mem_segment ℝ _ _⟩⟩))

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_fst_le_dist' {x y : unitInterval} (r : unitInterval × unitInterval) :
    |(x : ℝ) - r.1| ≤ dist (x, y) r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]
  exact le_max_left _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_snd_le_dist' {x y : unitInterval} (r : unitInterval × unitInterval) :
    |(y : ℝ) - r.2| ≤ dist (x, y) r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact le_max_right _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_fst_le_dist (a r : unitInterval × unitInterval) :
    |(a.1 : ℝ) - r.1| ≤ dist a r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] at *
  exact le_max_left _ _

/-- Time distance is bounded by the distance of pairs. -/
private theorem abs_snd_le_dist (a r : unitInterval × unitInterval) :
    |(a.2 : ℝ) - r.2| ≤ dist a r := by
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  exact le_max_right _ _

/-- The endpoints of a limit dotted chord lie in the limit factorization compact. -/
private theorem endpoints_mem (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA : NonemptyCompacts (unitInterval × unitInterval)} {C : NonemptyCompacts ClosedDisk}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop (𝓝 C))
    {r : unitInterval × unitInterval} (hr : r ∈ RA) :
    boundaryPoint r.1 ∈ C ∧ boundaryPoint r.2 ∈ C := by
  have hpi := Real.pi_pos
  have key : ∀ ε > 0, ∀ᶠ j in atTop, ∃ a ∈ insert (0, 0)
      (dottedRel (prefixPartition (N j) (K j) (g j))), dist a r < ε / (2 * Real.pi + 1) :=
    fun ε hε => exists_near_of_tendsto hRA hr (by positivity)
  have hbound (ε : ℝ) (hε : 0 < ε) (x y : unitInterval)
      (h : |(x : ℝ) - y| < ε / (2 * Real.pi + 1)) :
      dist (boundaryPoint x) (boundaryPoint y) < ε := by
    calc dist (boundaryPoint x) (boundaryPoint y) ≤ 2 * Real.pi * |(x : ℝ) - y| :=
          AuxComplement.dist_boundaryPoint_le x y
      _ ≤ 2 * Real.pi * (ε / (2 * Real.pi + 1)) := by gcongr
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  constructor
  · apply mem_of_frequently_near hFB
    intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [key ε hε] with j ⟨a, ha, har⟩
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · refine ⟨boundaryPoint 0, subset_closure (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      exact hbound ε hε _ _ (lt_of_le_of_lt (abs_fst_le_dist' r) har)
    · obtain ⟨y, hiy, hsw⟩ := exists_swap_of_two_le (g j) hi
      exact ⟨_, bp_mem_factC (g j) hiy hsw,
        hbound ε hε _ _ (lt_of_le_of_lt (abs_fst_le_dist' r) har)⟩
  · apply mem_of_frequently_near hFB
    intro ε hε
    apply Filter.Eventually.frequently
    filter_upwards [key ε hε] with j ⟨a, ha, har⟩
    rcases ha with rfl | ⟨i, hi, rfl⟩
    · refine ⟨boundaryPoint 0, subset_closure (Or.inl (left_mem_segment ℝ _ _)), ?_⟩
      exact hbound ε hε _ _ (lt_of_le_of_lt (abs_snd_le_dist' r) har)
    · have hc := (dotted_cases _ i hi).1
      have hci : 2 ≤ ((prefixPartition (N j) (K j) (g j)).1.part
          (cyclicSuccessor ((prefixPartition (N j) (K j) (g j)).1.part i) i)).card := by
        rw [part_eq_of_mem_part hc]
        exact hi
      obtain ⟨y, hiy, hsw⟩ := exists_swap_of_two_le (g j) hci
      exact ⟨_, bp_mem_factC (g j) hiy hsw,
        hbound ε hε _ _ (lt_of_le_of_lt (abs_snd_le_dist' r) har)⟩

/-- Three pairwise distinct elements outside any two-element cover. -/
private theorem exists_three_of_not_cover {S : Set (unitInterval × unitInterval)}
    (h : ¬ ∃ c₁ c₂ : unitInterval × unitInterval, ∀ x ∈ S,
      x = c₁ ∨ x = c₂ ∨ x = c₁.swap ∨ x = c₂.swap) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, (x₁ ≠ x₂ ∧ x₁ ≠ x₂.swap) ∧ (x₁ ≠ x₃ ∧ x₁ ≠ x₃.swap) ∧
      (x₂ ≠ x₃ ∧ x₂ ≠ x₃.swap) := by
  push Not at h
  obtain ⟨x₁, h₁, -⟩ := h (0, 0) (0, 0)
  obtain ⟨x₂, h₂, a1, -, a2, -⟩ := h x₁ x₁
  obtain ⟨x₃, h₃, b1, b2, b3, b4⟩ := h x₁ x₂
  have sw {u v : unitInterval × unitInterval} (huv : u ≠ v.swap) : v ≠ u.swap := fun e => huv (by
    rw [e, Prod.swap_swap])
  exact ⟨x₁, h₁, x₂, h₂, x₃, h₃, ⟨a1.symm, sw a2⟩, ⟨b1.symm, sw b3⟩, ⟨b2.symm, sw b4⟩⟩

/-- Closeness transfers nearness, with the sum of the radii. -/
private theorem near_of_near {x y r : unitInterval × unitInterval} {ε₁ ε₂ : ℝ} (hn : Near x r ε₁)
    (hd : dist y x < ε₂) : Near y r (ε₂ + ε₁) := by
  rcases hn with hn | hn
  · exact Or.inl (lt_of_le_of_lt (dist_triangle y x r) (add_lt_add hd hn))
  · refine Or.inr (lt_of_le_of_lt (dist_triangle y.swap x.swap r) (add_lt_add ?_ hn))
    rwa [AuxChords.dist_swap_swap]

/-- Nearness does not depend on the orientation of the reference pair. -/
private theorem near_swap {x r : unitInterval × unitInterval} {ε : ℝ} (hn : Near x r ε) :
    Near x r.swap ε := by
  have h1 : dist x r.swap = dist x.swap r := by
    rw [← AuxChords.dist_swap_swap x.swap r, Prod.swap_swap]
  have h2 : dist x.swap r.swap = dist x r := AuxChords.dist_swap_swap x r
  rcases hn with hn | hn
  · exact Or.inr (h2 ▸ hn)
  · exact Or.inl (h1 ▸ hn)

/-- The midpoint of a chord depends only on its boundary points, up to orientation. -/
private theorem dist_mid_le (q r : unitInterval × unitInterval) :
    dist (BrownianAux.chordPoint (q, AuxChords.half)) (BrownianAux.chordPoint (r, AuxChords.half))
      ≤ (dist (boundaryPoint q.1) (boundaryPoint r.1) +
        dist (boundaryPoint q.2) (boundaryPoint r.2)) / 2 := by
  rw [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq,
    dist_eq_norm]
  simp only [BrownianAux.chordPoint, AuxChords.half]
  have e : (1 - (1 / 2 : ℝ)) • (boundaryPoint q.1 : ℂ) + (1 / 2 : ℝ) • (boundaryPoint q.2 : ℂ) -
      ((1 - (1 / 2 : ℝ)) • (boundaryPoint r.1 : ℂ) + (1 / 2 : ℝ) • (boundaryPoint r.2 : ℂ)) =
      (1 / 2 : ℝ) • ((boundaryPoint q.1 : ℂ) - boundaryPoint r.1) +
        (1 / 2 : ℝ) • ((boundaryPoint q.2 : ℂ) - boundaryPoint r.2) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-- The midpoint of a chord does not depend on the orientation or on the representative. -/
private theorem chordPoint_half_eq {q r : unitInterval × unitInterval}
    (h : (boundaryPoint q.1 = boundaryPoint r.1 ∧ boundaryPoint q.2 = boundaryPoint r.2) ∨
      (boundaryPoint q.1 = boundaryPoint r.2 ∧ boundaryPoint q.2 = boundaryPoint r.1)) :
    BrownianAux.chordPoint (q, AuxChords.half) = BrownianAux.chordPoint (r, AuxChords.half) := by
  apply Subtype.ext
  simp only [BrownianAux.chordPoint, AuxChords.half]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    module

/-- Lower inclusion, by contradiction: a limit dotted chord whose interior misses the limit
factorization compact would leave at most two limit chords near each of its representatives,
which `AuxChords.false_of_cover` excludes. -/
private theorem count_false {f : C(unitInterval, ℝ)} (hf : AuxBoundary.CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA RB : NonemptyCompacts (unitInterval × unitInterval)}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop
      (𝓝 (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)))))
    (hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (ncAA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q)
    {r : unitInterval × unitInterval} (hr : r ∈ RA)
    (hdeg : boundaryPoint r.1 ≠ boundaryPoint r.2)
    (hw : ∀ w ∈ openChord r.1 r.2, w ∉ codedSet (RB : Set (unitInterval × unitInterval))) :
    False := by
  set C := codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) with hCdef
  have hCset : (C : Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  set m := BrownianAux.chordPoint (r, AuxChords.half) with hmdef
  have hm := AuxChords.chordPoint_half_mem_openChord r
  have hmC : m ∉ (C : Set ClosedDisk) := by
    rw [hCset]
    exact hw m hm
  have hρ : 0 < Metric.infDist m (C : Set ClosedDisk) :=
    (C.isCompact.isClosed.notMem_iff_infDist_pos C.nonempty).mp hmC
  set ρ := Metric.infDist m (C : Set ClosedDisk) with hρdef
  have hfar : ∀ᶠ j in atTop, ∀ y ∈ factC (N j) (K j) (g j), ρ / 2 < dist y m := by
    filter_upwards [(tendsto_iff_dist_tendsto_zero.mp hFB).eventually
      (gt_mem_nhds (half_pos hρ))] with j hj y hy
    rw [NonemptyCompacts.dist_eq] at hj
    have h1 := Metric.infDist_le_hausdorffDist_of_mem hy
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (factC (N j) (K j) (g j)).nonempty
        C.nonempty (factC (N j) (K j) (g j)).isCompact.isBounded C.isCompact.isBounded)
    have h2 := Metric.infDist_le_infDist_add_dist (x := m) (y := y) (s := (C : Set ClosedDisk))
    rw [dist_comm] at h2
    linarith
  let d : Fin 4 → ℝ := fun k => |((AuxChords.reps r k).1 : ℝ) - (AuxChords.reps r k).2|
  have hd : ∀ k, 0 < d k := fun k => by
    have hb := AuxChords.bp_reps r k
    have hne : ((AuxChords.reps r k).1 : ℝ) ≠ (AuxChords.reps r k).2 := fun e => hdeg (by
      rw [← hb.1, ← hb.2, Subtype.ext e])
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hpi := Real.pi_pos
  set ε := min (min (min (d 0) (d 1)) (min (d 2) (d 3)) / 4) (ρ / (8 * Real.pi)) with hεdef
  have hεpos : 0 < ε := lt_min (div_pos (lt_min (lt_min (hd 0) (hd 1)) (lt_min (hd 2) (hd 3)))
    (by norm_num)) (by positivity)
  have hmin_le : ∀ k, min (min (d 0) (d 1)) (min (d 2) (d 3)) ≤ d k := by
    intro k
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hεd : ∀ k, 4 * ε ≤ d k := fun k => by
    have h1 : ε ≤ min (min (d 0) (d 1)) (min (d 2) (d 3)) / 4 := min_le_left _ _
    have := hmin_le k
    linarith
  have hερ : 4 * Real.pi * ε ≤ ρ / 2 := by
    have h1 : ε ≤ ρ / (8 * Real.pi) := min_le_right _ _
    calc 4 * Real.pi * ε ≤ 4 * Real.pi * (ρ / (8 * Real.pi)) := by gcongr
      _ = ρ / 2 := by field_simp; ring
  apply AuxChords.false_of_cover hf hLset ncAA hr hdeg (half_pos hεpos)
  intro k
  by_contra hno
  obtain ⟨r₁, ⟨hr₁, n₁⟩, r₂, ⟨hr₂, n₂⟩, r₃, ⟨hr₃, n₃⟩, d₁₂, d₁₃, d₂₃⟩ :=
    exists_three_of_not_cover (S := {r' | r' ∈ RA ∧ Near r' (AuxChords.reps r k) (ε / 2)})
      (by
        rintro ⟨c₁, c₂, hc⟩
        exact hno ⟨c₁, c₂, fun r' hr' hn => hc r' ⟨hr', hn⟩⟩)
  have pos2 {x y : unitInterval × unitInterval} (h : x ≠ y ∧ x ≠ y.swap) :
      0 < min (dist x y) (dist x y.swap) :=
    lt_min (dist_pos.mpr h.1) (dist_pos.mpr h.2)
  set ε₀ := min (ε / 2) (min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
    (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) / 2)
    with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min (half_pos hεpos)
    (div_pos (lt_min (lt_min (pos2 d₁₂) (pos2 d₁₃)) (pos2 d₂₃)) two_pos)
  have hε₀1 : ε₀ ≤ ε / 2 := min_le_left _ _
  have hε₀2 : 2 * ε₀ ≤ min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
      (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) := by
    have := min_le_right (ε / 2) (min (min (min (dist r₁ r₂) (dist r₁ r₂.swap))
      (min (dist r₁ r₃) (dist r₁ r₃.swap))) (min (dist r₂ r₃) (dist r₂ r₃.swap)) / 2)
    linarith
  obtain ⟨j, ⟨⟨⟨a₁, ha₁, e₁⟩, ⟨a₂, ha₂, e₂⟩⟩, ⟨a₃, ha₃, e₃⟩⟩, hfj⟩ :=
    ((((exists_near_of_tendsto hRA hr₁ hε₀pos).and (exists_near_of_tendsto hRA hr₂ hε₀pos)).and
      (exists_near_of_tendsto hRA hr₃ hε₀pos)).and hfar).exists
  have hn {a x : unitInterval × unitInterval} (hx : Near x (AuxChords.reps r k) (ε / 2))
      (ha : dist a x < ε₀) : Near a (AuxChords.reps r k) ε := by
    have := near_of_near hx ha
    rcases this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hnz {a : unitInterval × unitInterval} (hna : Near a (AuxChords.reps r k) ε) :
      a ≠ (0, 0) := by
    rintro rfl
    have h0 : dist ((0 : unitInterval), (0 : unitInterval)) (AuxChords.reps r k) < ε := by
      rcases hna with h | h
      · exact h
      · exact h
    have h1 := lt_of_le_of_lt (abs_fst_le_dist _ _) h0
    have h2 := lt_of_le_of_lt (abs_snd_le_dist _ _) h0
    have h3 := hεd k
    simp only [Set.Icc.coe_zero, zero_sub, abs_neg] at h1 h2
    have : d k ≤ |((AuxChords.reps r k).1 : ℝ)| + |((AuxChords.reps r k).2 : ℝ)| := by
      simp only [d]
      exact abs_sub _ _
    linarith
  have hdot {a : unitInterval × unitInterval}
      (ha : a ∈ insert (0, 0) (dottedRel (prefixPartition (N j) (K j) (g j))))
      (hna : Near a (AuxChords.reps r k) ε) :
      a ∈ dottedRel (prefixPartition (N j) (K j) (g j)) := by
    rcases ha with ha | ha
    · exact absurd ha (hnz hna)
    · exact ha
  have hdist {a b x y : unitInterval × unitInterval} (hax : dist a x < ε₀) (hby : dist b y < ε₀)
      (hxy : 2 * ε₀ ≤ min (dist x y) (dist x y.swap)) : a ≠ b ∧ a ≠ b.swap := by
    constructor
    · intro hab
      rw [← hab] at hby
      have := dist_triangle x a y
      rw [dist_comm x a] at this
      linarith [min_le_left (dist x y) (dist x y.swap)]
    · intro hab
      rw [hab] at hax
      have := dist_triangle x b.swap y.swap
      rw [dist_comm x b.swap, AuxChords.dist_swap_swap] at this
      linarith [min_le_right (dist x y) (dist x y.swap)]
  have m12 : 2 * ε₀ ≤ min (dist r₁ r₂) (dist r₁ r₂.swap) :=
    hε₀2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have m13 : 2 * ε₀ ≤ min (dist r₁ r₃) (dist r₁ r₃.swap) :=
    hε₀2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have m23 : 2 * ε₀ ≤ min (dist r₂ r₃) (dist r₂ r₃.swap) := hε₀2.trans (min_le_right _ _)
  have na₁ := hn n₁ e₁
  have na₂ := hn n₂ e₂
  have na₃ := hn n₃ e₃
  have hmid : ∀ q : unitInterval × unitInterval, ∀ x₀ y₀ : unitInterval,
      ((x₀, y₀) = AuxChords.reps r k ∨ (x₀, y₀) = (AuxChords.reps r k).swap) →
      dist q (x₀, y₀) < ε → dist (BrownianAux.chordPoint (q, AuxChords.half)) m ≤ ρ / 2 := by
    intro q x₀ y₀ hrep hq
    have hb := AuxChords.bp_reps r k
    have hmeq : BrownianAux.chordPoint ((x₀, y₀), AuxChords.half) = m := by
      apply chordPoint_half_eq
      rcases hrep with h | h
      · rw [h]
        exact Or.inl hb
      · rw [h]
        exact Or.inr ⟨hb.2, hb.1⟩
    rw [← hmeq]
    refine (dist_mid_le _ _).trans ?_
    have k1 := AuxComplement.dist_boundaryPoint_le q.1 x₀
    have k2 := AuxComplement.dist_boundaryPoint_le q.2 y₀
    have k3 := abs_fst_le_dist q (x₀, y₀)
    have k4 := abs_snd_le_dist q (x₀, y₀)
    simp only at k3 k4
    have : 2 * Real.pi * |(q.1 : ℝ) - x₀| ≤ 2 * Real.pi * ε := by gcongr; linarith
    have : 2 * Real.pi * |(q.2 : ℝ) - y₀| ≤ 2 * Real.pi * ε := by gcongr; linarith
    simp only
    linarith
  rcases lt_or_gt_of_ne (show ((AuxChords.reps r k).1 : ℝ) ≠ (AuxChords.reps r k).2 from
      sub_ne_zero.mp (abs_pos.mp (hd k))) with hlt | hgt
  · have hsep : ((AuxChords.reps r k).1 : ℝ) + 3 * ε ≤ (AuxChords.reps r k).2 := by
      have := hεd k
      have e : d k = ((AuxChords.reps r k).2 : ℝ) - (AuxChords.reps r k).1 := by
        simp only [d]
        rw [abs_of_neg (sub_neg.mpr hlt)]
        ring
      linarith
    obtain ⟨q, hq, hqd⟩ := exists_fact_near_of_three (g j) hsep
      (hdot ha₁ na₁) (hdot ha₂ na₂) (hdot ha₃ na₃) na₁ na₂ na₃
      (hdist e₁ e₂ m12) (hdist e₁ e₃ m13) (hdist e₂ e₃ m23)
    obtain ⟨x, y, hxy, hsw, rfl⟩ := hq
    have h1 := hmid _ _ _ (Or.inl rfl) hqd
    have h2 := hfj (BrownianAux.chordPoint ((labelTime x, labelTime y), AuxChords.half))
      (subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime x, labelTime y),
        Set.mem_iUnion.mpr ⟨⟨x, y, hxy, hsw, rfl⟩,
          AuxChords.chordPoint_mem_chord (labelTime x, labelTime y) AuxChords.half⟩⟩)))
    linarith
  · have hsep : ((AuxChords.reps r k).2 : ℝ) + 3 * ε ≤ (AuxChords.reps r k).1 := by
      have := hεd k
      simp only [d, abs_of_pos (sub_pos.mpr hgt)] at this
      linarith
    obtain ⟨q, hq, hqd⟩ := exists_fact_near_of_three (g j)
      (x₀ := (AuxChords.reps r k).2) (y₀ := (AuxChords.reps r k).1) hsep
      (hdot ha₁ na₁) (hdot ha₂ na₂) (hdot ha₃ na₃) (near_swap na₁) (near_swap na₂)
      (near_swap na₃) (hdist e₁ e₂ m12) (hdist e₁ e₃ m13) (hdist e₂ e₃ m23)
    obtain ⟨x, y, hxy, hsw, rfl⟩ := hq
    have h1 := hmid _ _ _ (Or.inr rfl) hqd
    have h2 := hfj (BrownianAux.chordPoint ((labelTime x, labelTime y), AuxChords.half))
      (subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨(labelTime x, labelTime y),
        Set.mem_iUnion.mpr ⟨⟨x, y, hxy, hsw, rfl⟩,
          AuxChords.chordPoint_mem_chord (labelTime x, labelTime y) AuxChords.half⟩⟩)))
    linarith

/-- The lamination is contained in the limit factorization compact. -/
private theorem lower_inclusion {f : C(unitInterval, ℝ)} (hf : AuxBoundary.CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    {RA RB : NonemptyCompacts (unitInterval × unitInterval)}
    (hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N j) (K j) (g j)))
      (dottedRel_finite _)) atTop (𝓝 RA))
    (hFB : Tendsto (fun j => factC (N j) (K j) (g j)) atTop
      (𝓝 (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)))))
    (hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (ncAA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q)
    (ncBA : ∀ p ∈ RB, ∀ q ∈ RA, NonCrossingPair p q) :
    codedSet (RA : Set (unitInterval × unitInterval)) ⊆ codedSet RB := by
  have hCset : (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) :
      Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  intro z hz
  rcases hz with h0 | hz
  · exact Or.inl h0
  obtain ⟨r, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hr, hz⟩ := Set.mem_iUnion.mp hz
  have hend := endpoints_mem N K g hRA hFB hr
  by_cases hdeg : boundaryPoint r.1 = boundaryPoint r.2
  · have hz' : z = boundaryPoint r.1 := by
      apply Subtype.ext
      change (z : ℂ) ∈ segment ℝ _ _ at hz
      rw [hdeg, segment_same] at hz
      rw [Set.mem_singleton_iff.mp hz, hdeg]
    rw [← hCset, hz']
    exact hend.1
  by_cases hw : ∃ w ∈ openChord r.1 r.2, w ∈ codedSet (RB : Set (unitInterval × unitInterval))
  · obtain ⟨w, hw, hwB⟩ := hw
    obtain ⟨q, hq, hqr⟩ := AuxChords.exists_chord_eq_of_mem
      (fun q hq => NonCrossingPair.symm (ncBA q hq r hr)) hdeg hw hwB
    rw [← hqr] at hz
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hz⟩⟩)
  · push Not at hw
    exact (count_false hf N K g hRA hFB hLset ncAA hr hdeg hw).elim

/-- Along a subsequence, the factorization compacts converge to the lamination. -/
private theorem exists_subseq_tendsto {f : C(unitInterval, ℝ)} (hf : AuxBoundary.CodingConditions f)
    (N K : ℕ → ℕ) (g : ∀ j, MinimalFactorization (finRotate (N j)))
    (h : Tendsto (fun j => dottedC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f))) :
    ∃ ψ : ℕ → ℕ, Tendsto (fun j => factC (N (ψ j)) (K (ψ j)) (g (ψ j))) atTop
      (𝓝 (continuousCompacts f)) := by
  obtain ⟨⟨RA, RB⟩, ψ, hψ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun j =>
    (relC (dottedRel (prefixPartition (N j) (K j) (g j))) (dottedRel_finite _),
      relC (factRel (N j) (K j) (g j)) (factRel_finite _ _ _)))
  have hRA : Tendsto (fun j => relC (dottedRel (prefixPartition (N (ψ j)) (K (ψ j)) (g (ψ j))))
      (dottedRel_finite _)) atTop (𝓝 RA) := (continuous_fst.tendsto _).comp hlim
  have hRB : Tendsto (fun j => relC (factRel (N (ψ j)) (K (ψ j)) (g (ψ j)))
      (factRel_finite _ _ _)) atTop (𝓝 RB) := (continuous_snd.tendsto _).comp hlim
  refine ⟨ψ, ?_⟩
  have hDA := tendsto_coded_of_tendsto_relC (fun j => dottedRel_finite _) hRA
  have hFB := tendsto_coded_of_tendsto_relC (fun j => factRel_finite _ _ _) hRB
  have hLA : continuousCompacts f = codedCompactsOfRelation (RA : Set _) :=
    tendsto_nhds_unique (h.comp hψ.tendsto_atTop) hDA
  have hLset : (continuousCompacts f : Set ClosedDisk) = codedSet RA := by
    rw [hLA]
    exact (isCompact_codedSet_of_isClosed RA.isCompact.isClosed).isClosed.closure_eq
  have hCset : (codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) :
      Set ClosedDisk) = codedSet RB :=
    (isCompact_codedSet_of_isClosed RB.isCompact.isClosed).isClosed.closure_eq
  have ncAA := nonCrossing_of_limits (fun j => dottedRel_finite _) (fun j => dottedRel_finite _)
    hRA hRA (fun j => nonCrossing_dotted_dotted _)
  have ncBA := nonCrossing_of_limits (fun j => factRel_finite _ _ _)
    (fun j => dottedRel_finite _) hRB hRA (fun j => nonCrossing_fact_dotted (g (ψ j)))
  suffices hKL : codedCompactsOfRelation (RB : Set (unitInterval × unitInterval)) =
      continuousCompacts f by
    rw [hKL] at hFB
    exact hFB
  apply NonemptyCompacts.ext
  rw [hCset]
  apply subset_antisymm (AuxChords.codedSet_subset hf hLset ncBA)
  rw [hLset]
  exact lower_inclusion hf (fun j => N (ψ j)) (fun j => K (ψ j)) (fun j => g (ψ j)) hRA hFB
    hLset ncAA ncBA

/-- [FerayKortchemski2018, `lem:reduction_FtoK`], sequential form with an arbitrary sequence of
sizes: if the dotted compacts converge to the lamination of a coding excursion, so do the
factorization compacts. -/
theorem tendsto_fact_of_tendsto_dotted {f : C(unitInterval, ℝ)}
    (hf : AuxBoundary.CodingConditions f) (N K : ℕ → ℕ)
    (g : ∀ j, MinimalFactorization (finRotate (N j)))
    (h : Tendsto (fun j => dottedC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f))) :
    Tendsto (fun j => factC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  exact exists_subseq_tendsto hf (fun j => N (ns j)) (fun j => K (ns j)) (fun j => g (ns j))
    (h.comp hns)

/-- Uniform form of the factorization reduction: near a coding-excursion lamination, the
factorization compact is uniformly close to the dotted compact, for all sizes and prefixes. -/
private theorem exists_delta_dist_factC_le {f : C(unitInterval, ℝ)}
    (hf : AuxBoundary.CodingConditions f) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (n K : ℕ) (g : MinimalFactorization (finRotate n)),
      dist (dottedC n K g) (continuousCompacts f) < δ →
        dist (factC n K g) (dottedC n K g) ≤ η := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ (n K : ℕ) (g : MinimalFactorization (finRotate n)),
      dist (dottedC n K g) (continuousCompacts f) < 1 / ((j : ℝ) + 1) ∧
        η < dist (factC n K g) (dottedC n K g) := fun j =>
    hcon _ (by positivity)
  choose N K g hD hF using hseq
  have hDt : Tendsto (fun j => dottedC (N j) (K j) (g j)) atTop (𝓝 (continuousCompacts f)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hD j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hFt := tendsto_fact_of_tendsto_dotted hf N K g hDt
  have hlim : Tendsto (fun j => dist (factC (N j) (K j) (g j)) (dottedC (N j) (K j) (g j)))
      atTop (𝓝 (dist (continuousCompacts f) (continuousCompacts f))) :=
    hFt.dist hDt
  rw [dist_self] at hlim
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
  exact lt_asymm hj (hF j)

/-- An open neighbourhood of all coding-excursion laminations on which the factorization compact
is within `η` of the dotted compact. -/
private theorem exists_open_factC {η : ℝ} (hη : 0 < η) :
    ∃ U : Set (NonemptyCompacts ClosedDisk), IsOpen U ∧
      (∀ f, AuxBoundary.CodingConditions f → continuousCompacts f ∈ U) ∧
      ∀ (n K : ℕ) (g : MinimalFactorization (finRotate n)),
        dottedC n K g ∈ U → dist (factC n K g) (dottedC n K g) ≤ η := by
  refine ⟨{C | ∃ f, AuxBoundary.CodingConditions f ∧ ∃ δ > 0,
      (∀ (n K : ℕ) (g : MinimalFactorization (finRotate n)),
        dist (dottedC n K g) (continuousCompacts f) < δ →
          dist (factC n K g) (dottedC n K g) ≤ η) ∧
      dist C (continuousCompacts f) < δ}, ?_, ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro C ⟨f, hf, δ, hδ, hP, hC⟩
    refine ⟨δ - dist C (continuousCompacts f), by linarith, fun C' hC' =>
      ⟨f, hf, δ, hδ, hP, ?_⟩⟩
    have := dist_triangle C' C (continuousCompacts f)
    rw [Metric.mem_ball] at hC'
    linarith
  · intro f hf
    obtain ⟨δ, hδ, hP⟩ := exists_delta_dist_factC_le hf hη
    exact ⟨f, hf, δ, hδ, hP, by rw [dist_self]; exact hδ⟩
  · rintro n K g ⟨f, hf, δ, hδ, hP, hC⟩
    exact hP n K g hC

/-- Joint reduction for an arbitrary family of factorization laws: dotted convergence in law to a
law carried by coding-excursion laminations gives joint convergence of the factorization and
dotted compacts to the diagonal image of that law. -/
theorem tendsto_joint_of_dotted (p : ∀ n, PMF (MinimalFactorization (finRotate n)))
    (K : ℕ → ℕ) (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, AuxBoundary.CodingConditions f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => AuxLaw.pmfLaw (p n) (dottedC n (K n))) atTop (𝓝 μ)) :
    Tendsto (fun n => AuxLaw.pmfLaw (p n) (fun g => (factC n (K n) g, dottedC n (K n) g)))
      atTop (𝓝 (μ.map fun L => (L, L))) := by
  have hdiag : Continuous fun L : NonemptyCompacts ClosedDisk => (L, L) :=
    continuous_id.prodMk continuous_id
  have hG : Tendsto (fun n => AuxLaw.pmfLaw (p n)
      (fun g => (dottedC n (K n) g, dottedC n (K n) g))) atTop
      (𝓝 (μ.map fun L => (L, L))) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hdiag).congr
      (fun n => ?_)
    apply Subtype.ext
    change Measure.map (fun L : NonemptyCompacts ClosedDisk => (L, L))
        ((p n).map (dottedC n (K n))).toMeasure =
      ((p n).map (fun g => (dottedC n (K n) g, dottedC n (K n) g))).toMeasure
    rw [PMF.toMeasure_map _ _ hdiag.measurable, PMF.map_comp]
    rfl
  refine AuxLaw.tendsto_pmfLaw_of_open_close p
    (fun n g => (dottedC n (K n) g, dottedC n (K n) g))
    (fun n g => (factC n (K n) g, dottedC n (K n) g)) _ (fun η hη => ?_) hG
  obtain ⟨U, hUo, hUf, hUc⟩ := exists_open_factC hη
  have hUo' : IsOpen (Prod.snd ⁻¹' U :
      Set (NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk)) :=
    hUo.preimage continuous_snd
  refine ⟨Prod.snd ⁻¹' U, hUo', ?_, fun n g hg => ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map]
    refine (ae_map_iff (p := fun x => x ∈ Prod.snd ⁻¹' U) hdiag.measurable.aemeasurable
      hUo'.measurableSet).mpr ?_
    filter_upwards [hμ] with L hL
    obtain ⟨f, hf, rfl⟩ := hL
    exact hUf f hf
  · rw [Prod.dist_eq, dist_self]
    exact max_le (hUc n (K n) g hg) hη.le

end

end BGW.Laminations.LongCycleFactorization.AuxFactorization
