/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Basic
public import BGW.Laminations.Continuous
public import BGW.Laminations.Finite

/-!
# Convergence of chord relations

This module proves deterministic two-sided chord-relation convergence for the total compact
coding and its consequence for targets maximal under adjoining compatible chords. The arguments
use compactness of the endpoint square and Hausdorff continuity of chord points. No probability,
path-coding or stable first-return hypothesis is needed.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

/-- Every chord pair of `E` is approximated, eventually and to arbitrary product-metric precision,
by a chord pair of `A n`. This is a condition on endpoint relations, not on coded compact sets. -/
def ApproximatesRelation
    (E : Set (unitInterval × unitInterval))
    (A : ℕ → Set (unitInterval × unitInterval)) : Prop :=
  ∀ p ∈ E, ∀ ε > 0,
    ∀ᶠ n in atTop, ∃ q ∈ A n, dist p q < ε

/-- The sequential accumulation relation of `A`: a point belongs to it precisely when pairs from a
strictly monotone subsequence of the relations can be chosen to converge to that point. -/
def limitRelation
    (A : ℕ → Set (unitInterval × unitInterval)) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ q : ℕ → unitInterval × unitInterval,
      (∀ n, q n ∈ A (φ n)) ∧ Tendsto q atTop (𝓝 p)}

private theorem isClosed_nonCrossingPair :
    IsClosed {x : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
      NonCrossingPair x.1 x.2} := by
  apply IsSeqClosed.isClosed
  intro u x hu hux
  exact NonCrossingPair.of_tendsto
    (continuous_fst.continuousAt.tendsto.comp hux)
    (continuous_snd.continuousAt.tendsto.comp hux) hu

private theorem nonCrossingPair_of_mem_limitRelation
    {A : ℕ → Set (unitInterval × unitInterval)} {E : Set (unitInterval × unitInterval)}
    (hforward : ApproximatesRelation E A) (hA : ∀ n, NonCrossingFamily (A n))
    {p : unitInterval × unitInterval} (hp : p ∈ limitRelation A)
    {r : unitInterval × unitInterval} (hr : r ∈ E) : NonCrossingPair p r := by
  rcases hp with ⟨φ, hφ, q, hq, hq_lim⟩
  change (p, r) ∈ {x : (unitInterval × unitInterval) × (unitInterval × unitInterval) |
    NonCrossingPair x.1 x.2}
  rw [← isClosed_nonCrossingPair.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hp_event : ∀ᶠ n in atTop, dist p (q n) < ε / 2 :=
    (hq_lim.eventually (Metric.ball_mem_nhds p (half_pos hε))).mono
      fun n hn => by rwa [dist_comm]
  have hr_event : ∀ᶠ n in atTop, ∃ s ∈ A (φ n), dist r s < ε / 2 :=
    hφ.tendsto_atTop.eventually (hforward r hr (ε / 2) (half_pos hε))
  obtain ⟨n, hpn, hrn⟩ := (hp_event.and hr_event).exists
  obtain ⟨s, hs, hrs⟩ := hrn
  refine ⟨(q n, s), hA (φ n) (q n) (hq n) s hs, ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (hpn.trans (half_lt_self hε)) (hrs.trans (half_lt_self hε))

/-! ## Chord points and Hausdorff limits -/

private noncomputable def chordPoint (x : (unitInterval × unitInterval) × unitInterval) :
    ClosedDisk :=
  ⟨(1 - (x.2 : ℝ)) • (boundaryPoint x.1.1 : ℂ) + (x.2 : ℝ) •
      (boundaryPoint x.1.2 : ℂ),
    (convex_closedBall (0 : ℂ) 1).segment_subset (boundaryPoint x.1.1).property
      (boundaryPoint x.1.2).property ⟨1 - x.2, x.2, sub_nonneg.mpr x.2.2.2,
        x.2.2.1, sub_add_cancel _ _, rfl⟩⟩

private theorem continuous_chordPoint : Continuous chordPoint := by
  unfold chordPoint
  fun_prop

private theorem chordPoint_zero (u : unitInterval) :
    chordPoint ((0, 0), u) = boundaryPoint 0 := by
  apply Subtype.ext
  change (1 - (u : ℝ)) • (boundaryPoint 0 : ℂ) + (u : ℝ) • boundaryPoint 0 =
    boundaryPoint 0
  module

private theorem eq_chordPoint_of_mem_codedSet {E : Set (unitInterval × unitInterval)}
    {z : ClosedDisk} (hz : z ∈ codedSet E) :
    ∃ p ∈ insert (0, 0) E, ∃ u : unitInterval, z = chordPoint (p, u) := by
  rcases hz with hz | hz
  · have hz' : z = boundaryPoint 0 := by
      apply Subtype.ext
      simpa [chord] using hz
    exact ⟨(0, 0), mem_insert _ _, 0, (hz'.trans (chordPoint_zero 0).symm)⟩
  · obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
    change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
    rw [segment_eq_image] at hz
    obtain ⟨u, hu, hzu⟩ := hz
    let u' : unitInterval := ⟨u, hu.1, hu.2⟩
    exact ⟨p, mem_insert_of_mem _ hp, u', Subtype.ext hzu.symm⟩

private theorem mem_of_eventually_approx {K : ℕ → NonemptyCompacts ClosedDisk}
    {L : NonemptyCompacts ClosedDisk} (hK : Tendsto K atTop (𝓝 L)) (z : ClosedDisk)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ w ∈ K n, dist z w < ε) : z ∈ L := by
  have hinf : Tendsto (fun n => Metric.infDist z (K n : Set ClosedDisk)) atTop
      (𝓝 (Metric.infDist z (L : Set ClosedDisk))) :=
    (NonemptyCompacts.lipschitz_infDist_const z).continuous.tendsto L |>.comp hK
  have hzero : Tendsto (fun n => Metric.infDist z (K n : Set ClosedDisk)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_lt_iff (K n).nonempty).mpr (hN n hn)
  have hz : Metric.infDist z (L : Set ClosedDisk) = 0 := tendsto_nhds_unique hinf hzero
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).mpr hz

private theorem codedCompacts_subset_of_tendsto {A : ℕ → Set (unitInterval × unitInterval)}
    {E : Set (unitInterval × unitInterval)} {K : NonemptyCompacts ClosedDisk}
    (hK : Tendsto (fun n => codedCompactsOfRelation (A n)) atTop (𝓝 K))
    (hforward : ApproximatesRelation E A) :
    (codedCompactsOfRelation E : Set ClosedDisk) ⊆ K := by
  apply closure_minimal _ K.isCompact.isClosed
  intro z hz
  rcases eq_chordPoint_of_mem_codedSet hz with ⟨p, hp, u, rfl⟩
  apply mem_of_eventually_approx hK
  intro ε hε
  by_cases hp0 : p = (0, 0)
  · subst p
    rw [chordPoint_zero u]
    apply Eventually.of_forall
    intro n
    refine ⟨boundaryPoint 0, ?_, by simpa using hε⟩
    apply subset_closure
    exact Or.inl (by simp [chord])
  · have hpE : p ∈ E := (mem_insert_iff.mp hp).resolve_left hp0
    let f : (unitInterval × unitInterval) → ClosedDisk := fun q => chordPoint (q, u)
    have hf : ContinuousAt f p :=
      (continuous_chordPoint.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hf ε hε
    filter_upwards [hforward p hpE δ hδ] with n hn
    obtain ⟨q, hq, hpq⟩ := hn
    refine ⟨f q, ?_, ?_⟩
    · apply subset_closure
      apply Or.inr
      exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, by
        change (f q : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
        exact ⟨1 - u, u, sub_nonneg.mpr u.2.2, u.2.1, sub_add_cancel _ _, rfl⟩⟩⟩
    · rw [dist_comm]
      apply hdist
      rw [Prod.dist_eq] at hpq ⊢
      obtain ⟨hpq₁, hpq₂⟩ := max_lt_iff.mp hpq
      exact max_lt (by rwa [dist_comm]) (by rwa [dist_comm])

private theorem subset_codedCompacts_of_tendsto {A : ℕ → Set (unitInterval × unitInterval)}
    {E : Set (unitInterval × unitInterval)} {K : NonemptyCompacts ClosedDisk}
    (hK : Tendsto (fun n => codedCompactsOfRelation (A n)) atTop (𝓝 K))
    (hchords : ∀ p ∈ limitRelation A,
      chord p.1 p.2 ⊆ (codedCompactsOfRelation E : Set ClosedDisk)) :
    (K : Set ClosedDisk) ⊆ codedCompactsOfRelation E := by
  intro z hz
  choose w hw hd using fun n =>
    (codedCompactsOfRelation (A n)).isCompact.exists_infDist_eq_dist
      (codedCompactsOfRelation (A n)).nonempty z
  have hinf := (NonemptyCompacts.lipschitz_infDist_const z).continuous.tendsto K |>.comp hK
  rw [Metric.infDist_zero_of_mem hz] at hinf
  have hwlim : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    convert hinf using 1
    ext n
    rw [dist_comm]
    exact (hd n).symm
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose r hr hwr using fun n => Metric.mem_closure_iff.mp (hw n) _ (hpos n)
  have hwr0 : Tendsto (fun n => dist (w n) (r n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => (hwr n).le)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hrlim : Tendsto r atTop (𝓝 z) := hwlim.congr_dist hwr0
  choose p hp u hu using fun n => eq_chordPoint_of_mem_codedSet (hr n)
  by_cases hevent : ∀ᶠ n in atTop, p n ∈ A n
  · rw [eventually_atTop] at hevent
    obtain ⟨N, hN⟩ := hevent
    let x : ℕ → (unitInterval × unitInterval) × unitInterval :=
      fun n => (p (n + N), u (n + N))
    obtain ⟨x₀, φ, hφ, hx⟩ := SeqCompactSpace.tendsto_subseq x
    have hpmem : (x₀.1) ∈ limitRelation A := by
      refine ⟨fun n => φ n + N, hφ.add_const N, fun n => p (φ n + N), ?_, ?_⟩
      · exact fun n => hN _ (Nat.le_add_left N (φ n))
      · exact (continuous_fst.continuousAt.tendsto.comp hx)
    have hpoint : Tendsto (fun n => chordPoint (x (φ n))) atTop (𝓝 (chordPoint x₀)) :=
      continuous_chordPoint.continuousAt.tendsto.comp hx
    have hrsub : Tendsto (fun n => r (φ n + N)) atTop (𝓝 z) :=
      hrlim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    have heq : (fun n => r (φ n + N)) = fun n => chordPoint (x (φ n)) := by
      funext n
      exact hu (φ n + N)
    rw [heq] at hrsub
    have hzx : z = chordPoint x₀ := tendsto_nhds_unique hrsub hpoint
    rw [hzx]
    apply hchords x₀.1 hpmem
    exact ⟨1 - x₀.2, x₀.2, sub_nonneg.mpr x₀.2.2.2, x₀.2.2.1,
      sub_add_cancel _ _, rfl⟩
  · rw [not_eventually] at hevent
    have hfreq : ∃ᶠ n in atTop, p n = (0, 0) :=
      hevent.mono fun n hn => (mem_insert_iff.mp (hp n)).resolve_right hn
    obtain ⟨ns, hns, hzero⟩ := Filter.exists_seq_forall_of_frequently hfreq
    have hrzero : (fun n => r (ns n)) = fun _ => boundaryPoint 0 := by
      funext n
      rw [hu (ns n), hzero n]
      exact chordPoint_zero (u (ns n))
    have hrz := hrlim.comp hns
    change Tendsto (fun n => r (ns n)) atTop (𝓝 z) at hrz
    rw [hrzero] at hrz
    have hz0 : z = boundaryPoint 0 := tendsto_nhds_unique hrz tendsto_const_nhds
    rw [hz0]
    exact subset_closure (Or.inl (by simp [chord]))

/-- If the forward condition approaches every target chord and every sequential accumulation chord
belongs to the target, then the total compact codings converge in the Hausdorff topology. This
holds for arbitrary relations, without noncrossing hypotheses. -/
theorem tendsto_codedCompactsOfRelation
    (A : ℕ → Set (unitInterval × unitInterval))
    (E : Set (unitInterval × unitInterval))
    (hforward : ApproximatesRelation E A)
    (hreverse : limitRelation A ⊆ E) :
    Tendsto (fun n => codedCompactsOfRelation (A n)) atTop
      (𝓝 (codedCompactsOfRelation E)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let B : ℕ → Set (unitInterval × unitInterval) := fun n => A (ns (ψ n))
  obtain ⟨K, φ, hφ, hK⟩ := SeqCompactSpace.tendsto_subseq
    (fun n => codedCompactsOfRelation (B n))
  have hfB : ApproximatesRelation E B := by
    intro p hp ε hε
    exact hψ.tendsto_atTop.eventually (hns.eventually (hforward p hp ε hε))
  have hrB : limitRelation B ⊆ E := by
    rintro p ⟨η, hη, q, hq, hq_lim⟩
    apply hreverse
    exact ⟨fun n => ns (ψ (η n)), hnsψ.comp hη, q, hq, hq_lim⟩
  have hchords : ∀ p ∈ limitRelation (fun n => B (φ n)),
      chord p.1 p.2 ⊆ (codedCompactsOfRelation E : Set ClosedDisk) := by
    intro p hp
    have hpB : p ∈ limitRelation B := by
      rcases hp with ⟨η, hη, q, hq, hq_lim⟩
      exact ⟨φ ∘ η, hφ.comp hη, q, hq, hq_lim⟩
    intro z hz
    apply subset_closure
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hrB hpB, hz⟩⟩)
  have hfφ : ApproximatesRelation E (fun n => B (φ n)) := by
    intro p hp ε hε
    exact hφ.tendsto_atTop.eventually (hfB p hp ε hε)
  have hKE : K = codedCompactsOfRelation E := by
    apply NonemptyCompacts.ext
    exact subset_antisymm (subset_codedCompacts_of_tendsto hK hchords)
      (codedCompacts_subset_of_tendsto hK hfφ)
  rw [hKE] at hK
  exact ⟨fun n => ψ (φ n), by simpa only [B, Function.comp_def] using hK⟩

/-- Against a target maximal under adjoining compatible chords, forward chord approximation alone
gives Hausdorff convergence: every chord compatible with all target chords already lies in the
target coding. A maximal full-fan example is constructed separately; this theorem only assumes
`hmax` and does not construct a proper target satisfying it. For the proof, take subsequential
limits by compactness of the lamination space.
Forward approximation gives the target inside each limit; each limit chord is compatible with every
target chord by approximant noncrossing and closedness of `NonCrossingPair`, hence lies inside the
target coding. -/
theorem tendsto_codedCompactsOfRelation_of_maximal
    (A : ℕ → Set (unitInterval × unitInterval))
    (E : Set (unitInterval × unitInterval))
    (hforward : ApproximatesRelation E A)
    (hA : ∀ n, NonCrossingFamily (A n))
    (hmax : ∀ p : unitInterval × unitInterval,
      (∀ q ∈ E, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (codedCompactsOfRelation E : Set ClosedDisk)) :
    Tendsto (fun n => codedCompactsOfRelation (A n)) atTop
      (𝓝 (codedCompactsOfRelation E)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  let B : ℕ → Set (unitInterval × unitInterval) := fun n => A (ns (ψ n))
  obtain ⟨K, φ, hφ, hK⟩ := SeqCompactSpace.tendsto_subseq
    (fun n => codedCompactsOfRelation (B n))
  let C : ℕ → Set (unitInterval × unitInterval) := fun n => B (φ n)
  have hfC : ApproximatesRelation E C := by
    intro p hp ε hε
    exact hφ.tendsto_atTop.eventually (hψ.tendsto_atTop.eventually
      (hns.eventually (hforward p hp ε hε)))
  have hAC : ∀ n, NonCrossingFamily (C n) := fun n => hA (ns (ψ (φ n)))
  have hchords : ∀ p ∈ limitRelation C,
      chord p.1 p.2 ⊆ (codedCompactsOfRelation E : Set ClosedDisk) := by
    intro p hp
    apply hmax
    intro r hr
    exact nonCrossingPair_of_mem_limitRelation hfC hAC hp hr
  have hKE : K = codedCompactsOfRelation E := by
    apply NonemptyCompacts.ext
    exact subset_antisymm (subset_codedCompacts_of_tendsto hK hchords)
      (codedCompacts_subset_of_tendsto hK hfC)
  rw [hKE] at hK
  exact ⟨fun n => ψ (φ n), by simpa only [B, C, Function.comp_def] using hK⟩

end BGW.Laminations
