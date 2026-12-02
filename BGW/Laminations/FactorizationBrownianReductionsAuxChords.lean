/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxBoundary
public import BGW.Laminations.FactorizationBrownianReductionsAuxSpanning
public import BGW.Laminations.ContinuousCodingClosed
import BGW.Laminations.TreeDissectionBridgeAux

/-!
# Chord geometry near a coding-excursion lamination

Deterministic plane geometry for the factorization reduction. A chord compatible with a chord
family and meeting the interior of its coded set at an interior point of the chord is one of the
family's chords; with chord-adjoining maximality this shows that a noncrossing family compatible
with a family coding a coding-excursion lamination codes a subset of that lamination. Chords
compatible with a nondegenerate chord and passing near one of its interior points are close to
it, up to the identification of times zero and one. Finally, a coding-excursion lamination is not
covered near an interior point by finitely many chords, because its chords accumulate. All
statements are implementation support for the [FerayKortchemski2018] factorization reduction.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW

namespace BGW.Laminations.LongCycleFactorization.AuxChords

open BGW.Laminations LongCycleFactorization.AuxSpanning

noncomputable section

/-- The other time of the same boundary point: `0 ↔ 1`, and itself otherwise. -/
def alt (t : unitInterval) : unitInterval := if t = 0 then 1 else if t = 1 then 0 else t

/-- The alternative time has the same boundary point. -/
private theorem bp_alt (t : unitInterval) : boundaryPoint (alt t) = boundaryPoint t := by
  unfold alt
  split_ifs with h0 h1
  · rw [h0]
    exact boundaryPoint_zero_eq_one.symm
  · rw [h1]
    exact boundaryPoint_zero_eq_one
  · rfl

/-- Equal boundary points have equal or alternative times. -/
private theorem eq_or_eq_alt_of_bp_eq {s t : unitInterval} (h : boundaryPoint s = boundaryPoint t) :
    s = t ∨ s = alt t := by
  have inj := ConditionedDissection.boundaryPoint_injOn_lt_one
  have h0 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
  by_cases hs : (s : ℝ) < 1
  · by_cases ht : (t : ℝ) < 1
    · exact Or.inl (inj hs ht h)
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [ht1, ← boundaryPoint_zero_eq_one] at h
      right
      rw [inj hs h0 h, ht1]
      simp [alt]
  · have hs1 : s = 1 := Subtype.ext (le_antisymm s.2.2 (not_lt.mp hs))
    by_cases ht : (t : ℝ) < 1
    · rw [hs1, ← boundaryPoint_zero_eq_one] at h
      right
      rw [← inj h0 ht h, hs1]
      simp [alt]
    · left
      have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      rw [hs1, ht1]

/-- The four time pairs with the boundary points of `r`. -/
def reps (r : unitInterval × unitInterval) : Fin 4 → unitInterval × unitInterval :=
  ![(r.1, r.2), (alt r.1, r.2), (r.1, alt r.2), (alt r.1, alt r.2)]

/-- The representatives of `r` have its boundary points. -/
theorem bp_reps (r : unitInterval × unitInterval) (k : Fin 4) :
    boundaryPoint (reps r k).1 = boundaryPoint r.1 ∧
      boundaryPoint (reps r k).2 = boundaryPoint r.2 := by
  fin_cases k <;> simp [reps, bp_alt]

/-- A time pair with the boundary points of `r` is a representative of `r`. -/
private theorem exists_reps_of_bp_eq {r p : unitInterval × unitInterval}
    (h1 : boundaryPoint p.1 = boundaryPoint r.1) (h2 : boundaryPoint p.2 = boundaryPoint r.2) :
    ∃ k, p = reps r k := by
  rcases eq_or_eq_alt_of_bp_eq h1 with e1 | e1 <;> rcases eq_or_eq_alt_of_bp_eq h2 with e2 | e2
  · exact ⟨0, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨2, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨1, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩
  · exact ⟨3, Prod.ext (by simp [reps, e1]) (by simp [reps, e2])⟩

/-- Swapping both pairs preserves their distance. -/
theorem dist_swap_swap (p q : unitInterval × unitInterval) : dist p.swap q.swap = dist p q := by
  simp [Prod.dist_eq, max_comm]

/-- Interior points of a nondegenerate chord lie in the open disk. -/
private theorem norm_lt_one_of_mem_openChord {p : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {w : ClosedDisk}
    (hw : w ∈ openChord p.1 p.2) : ‖(w : ℂ)‖ < 1 := by
  obtain ⟨a, b, ha, hb, hab, hw⟩ := hw
  rw [← hw]
  exact norm_combo_lt_of_ne (le_of_eq (BrownianAux.norm_boundaryPoint _))
    (le_of_eq (BrownianAux.norm_boundaryPoint _)) (fun h => hp (Subtype.ext h)) ha hb hab

/-- A point of a chord in the open disk is an interior point of a nondegenerate chord. -/
private theorem openChord_of_mem_chord {p : unitInterval × unitInterval} {w : ClosedDisk}
    (hw : w ∈ chord p.1 p.2) (hn : ‖(w : ℂ)‖ < 1) :
    w ∈ openChord p.1 p.2 ∧ boundaryPoint p.1 ≠ boundaryPoint p.2 := by
  change (w : ℂ) ∈ segment ℝ _ _ at hw
  have hne : boundaryPoint p.1 ≠ boundaryPoint p.2 := by
    intro h
    rw [h, segment_same] at hw
    rw [Set.mem_singleton_iff.mp hw, BrownianAux.norm_boundaryPoint] at hn
    exact lt_irrefl _ hn
  refine ⟨?_, hne⟩
  change (w : ℂ) ∈ openSegment ℝ _ _
  rw [← insert_endpoints_openSegment] at hw
  rcases hw with h | h | h
  · rw [h, BrownianAux.norm_boundaryPoint] at hn
    exact absurd hn (lt_irrefl _)
  · rw [Set.mem_singleton_iff.mp h, BrownianAux.norm_boundaryPoint] at hn
    exact absurd hn (lt_irrefl _)
  · exact h

/-- The zero chord consists of a boundary point. -/
private theorem norm_eq_one_of_mem_chord_zero {w : ClosedDisk} (hw : w ∈ chord 0 0) :
    ‖(w : ℂ)‖ = 1 := by
  have : (w : ℂ) = boundaryPoint 0 := by simpa [chord] using hw
  rw [this, BrownianAux.norm_boundaryPoint]

/-- A chord compatible with a family, meeting its coded set at an interior point, is one of
the family's chords. -/
theorem exists_chord_eq_of_mem {R : Set (unitInterval × unitInterval)}
    {p : unitInterval × unitInterval} (hR : ∀ q ∈ R, NonCrossingPair p q)
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {w : ClosedDisk}
    (hw : w ∈ openChord p.1 p.2) (hwR : w ∈ codedSet R) :
    ∃ q ∈ R, chord q.1 q.2 = chord p.1 p.2 := by
  have hn := norm_lt_one_of_mem_openChord hp hw
  rcases hwR with h0 | hq
  · exact absurd (norm_eq_one_of_mem_chord_zero h0) hn.ne
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hqR, hwq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hwq', -⟩ := openChord_of_mem_chord hwq hn
    rcases hR q hqR with h | h
    · exact ⟨q, hqR, h.symm⟩
    · exact absurd hwq' (Set.disjoint_left.mp h hw)

/-- A family compatible with a family coding a coding-excursion lamination codes a subset of
it: interior contact forces a common chord, and otherwise chord-adjoining maximality applies. -/
theorem codedSet_subset {f : C(unitInterval, ℝ)} (hf : AuxBoundary.CodingConditions f)
    {RA RB : Set (unitInterval × unitInterval)}
    (hL : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (hBA : ∀ p ∈ RB, ∀ q ∈ RA, NonCrossingPair p q) :
    codedSet RB ⊆ continuousCompacts f := by
  obtain ⟨hf0, hf1, hpos, -⟩ := hf
  intro z hz
  rcases hz with h0 | hz
  · have : z = boundaryPoint 0 := Subtype.ext (by simpa [chord] using h0)
    rw [this]
    exact boundaryPoint_mem_continuousCompacts f 0
  obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
  suffices hsub : chord p.1 p.2 ⊆ continuousCompacts f from hsub hz
  by_cases hdeg : boundaryPoint p.1 = boundaryPoint p.2
  · intro y hy
    have hy' : y = boundaryPoint p.1 := by
      apply Subtype.ext
      change (y : ℂ) ∈ segment ℝ _ _ at hy
      rw [hdeg, segment_same] at hy
      rw [Set.mem_singleton_iff.mp hy, hdeg]
    rw [hy']
    exact boundaryPoint_mem_continuousCompacts f _
  by_cases hw : ∃ w ∈ openChord p.1 p.2, w ∈ (continuousCompacts f : Set ClosedDisk)
  · obtain ⟨w, hw, hwL⟩ := hw
    rw [hL] at hwL
    obtain ⟨q, hq, hqp⟩ := exists_chord_eq_of_mem (fun q hq => hBA p hp q hq) hdeg hw hwL
    rw [← hqp, hL]
    intro y hy
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hy⟩⟩)
  · push Not at hw
    apply continuousCompacts_maximal f (by rw [hf0, hf1]) (fun t => by rw [hf0]; exact hpos t) p
    intro q hq
    apply Or.inr
    rw [Set.disjoint_left]
    intro y hyp hyq
    apply hw y hyp
    rw [coe_continuousCompacts]
    exact Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
      ⟨hq, openSegment_subset_segment ℝ _ _ hyq⟩⟩)

/-- A point on the line through two distinct unit vectors is a unit vector only at them. -/
private theorem param_eq_zero_or_one {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hAB : A ≠ B)
    {τ : ℝ} (h : ‖A + (τ : ℂ) * (B - A)‖ = 1) : τ = 0 ∨ τ = 1 := by
  have sq (z : ℂ) (hz : ‖z‖ = 1) : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at this
    exact this.symm
  have e1 := sq A hA
  have e2 := sq B hB
  have e3 := sq _ h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, add_zero] at e3
  have hS : 0 < (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 := by
    by_contra hle
    push Not at hle
    apply hAB
    have h1 : B.re - A.re = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    have h2 : B.im - A.im = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    exact Complex.ext (by linarith) (by linarith)
  have key : τ * (τ - 1) * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) = 0 := by
    linear_combination e3 - (1 - τ) * e1 - τ * e2
  rcases mul_eq_zero.mp key with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · exact absurd h hS.ne'

/-- Two segments between unit vectors sharing two distinct points have the same endpoints. -/
private theorem endpoints_eq_of_two_mem {A B C D y₁ y₂ : ℂ} (nA : ‖A‖ = 1) (nB : ‖B‖ = 1)
    (nC : ‖C‖ = 1) (nD : ‖D‖ = 1) (hAB : A ≠ B) (hne : y₁ ≠ y₂) (h₁ : y₁ ∈ segment ℝ A B)
    (h₂ : y₂ ∈ segment ℝ A B) (h₃ : y₁ ∈ segment ℝ C D) (h₄ : y₂ ∈ segment ℝ C D) :
    (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  have par {X Y y : ℂ} (hy : y ∈ segment ℝ X Y) : ∃ θ : ℝ, y = X + (θ : ℂ) * (Y - X) := by
    rw [segment_eq_image'] at hy
    obtain ⟨θ, -, hθ⟩ := hy
    beta_reduce at hθ
    exact ⟨θ, by rw [← hθ, Complex.real_smul]⟩
  obtain ⟨s₁, hs₁⟩ := par h₁
  obtain ⟨s₂, hs₂⟩ := par h₂
  obtain ⟨t₁, ht₁⟩ := par h₃
  obtain ⟨t₂, ht₂⟩ := par h₄
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hs : s₁ ≠ s₂ := by
    intro h
    apply hne
    rw [hs₁, hs₂, h]
  have key : ((s₂ : ℂ) - s₁) * (B - A) = ((t₂ : ℂ) - t₁) * (D - C) := by
    linear_combination -hs₂ + hs₁ + ht₂ - ht₁
  have hsc : ((s₂ : ℂ) - s₁) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hs.symm
  have htc : ((t₂ : ℂ) - t₁) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    exact (mul_ne_zero hsc hBA) key
  set κ : ℝ := (s₂ - s₁) / (t₂ - t₁) with hκ
  have hκc : (κ : ℂ) = ((s₂ : ℂ) - s₁) / ((t₂ : ℂ) - t₁) := by
    rw [hκ]
    push_cast
    rfl
  have hDC : D - C = (κ : ℂ) * (B - A) := by
    rw [hκc, div_mul_eq_mul_div, eq_div_iff htc]
    linear_combination key.symm
  have hκ0 : κ ≠ 0 := by
    intro h0
    rw [h0, Complex.ofReal_zero, zero_mul, sub_eq_zero] at hDC
    rw [hDC, sub_self, mul_zero] at key
    exact (mul_ne_zero hsc hBA) key
  have hC : C = A + ((s₁ - t₁ * κ : ℝ) : ℂ) * (B - A) := by
    push_cast
    linear_combination hs₁ - ht₁ - (t₁ : ℂ) * hDC
  have hD : D = A + ((s₁ - t₁ * κ + κ : ℝ) : ℂ) * (B - A) := by
    push_cast
    linear_combination hs₁ - ht₁ + (1 - (t₁ : ℂ)) * hDC
  have hτC := param_eq_zero_or_one nA nB hAB (hC ▸ nC)
  have hτD := param_eq_zero_or_one nA nB hAB (hD ▸ nD)
  rcases hτC with h1 | h1 <;> rcases hτD with h2 | h2
  · exact absurd (by linarith : κ = 0) hκ0
  · left
    constructor
    · rw [hC, h1]
      simp
    · rw [hD, h2]
      simp
  · right
    constructor
    · rw [hC, h1]
      simp
    · rw [hD, h2]
      simp
  · exact absurd (by linarith : κ = 0) hκ0

/-- Two chords sharing two distinct points coincide. -/
private theorem chord_eq_of_two_mem {p q : unitInterval × unitInterval}
    (hp : boundaryPoint p.1 ≠ boundaryPoint p.2) {y₁ y₂ : ClosedDisk} (hne : y₁ ≠ y₂)
    (h₁p : y₁ ∈ chord p.1 p.2) (h₂p : y₂ ∈ chord p.1 p.2) (h₁q : y₁ ∈ chord q.1 q.2)
    (h₂q : y₂ ∈ chord q.1 q.2) : chord q.1 q.2 = chord p.1 p.2 := by
  have nb := BrownianAux.norm_boundaryPoint
  rcases endpoints_eq_of_two_mem (nb p.1) (nb p.2) (nb q.1) (nb q.2)
    (fun h => hp (Subtype.ext h)) (fun h => hne (Subtype.ext h)) h₁p h₂p h₁q h₂q with
    ⟨hC, hD⟩ | ⟨hC, hD⟩
  · ext z
    change (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) ↔
      (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
    rw [hC, hD]
  · ext z
    change (z : ℂ) ∈ segment ℝ (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) ↔
      (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ)
    rw [hC, hD, segment_symm]

/-- A point of the chord of a pair, at a parameter. -/
theorem chordPoint_mem_chord (r : unitInterval × unitInterval) (u : unitInterval) :
    BrownianAux.chordPoint (r, u) ∈ chord r.1 r.2 :=
  ⟨1 - (u : ℝ), u, sub_nonneg.mpr u.2.2, u.2.1, sub_add_cancel _ _, rfl⟩

/-- Every point of a chord is a chord point. -/
private theorem exists_chordPoint_eq {r : unitInterval × unitInterval} {y : ClosedDisk}
    (hy : y ∈ chord r.1 r.2) : ∃ u : unitInterval, BrownianAux.chordPoint (r, u) = y := by
  change (y : ℂ) ∈ segment ℝ _ _ at hy
  rw [segment_eq_image] at hy
  obtain ⟨θ, hθ, hy⟩ := hy
  exact ⟨⟨θ, hθ⟩, Subtype.ext hy⟩

/-- Chords compatible with a nondegenerate chord and passing near one of its interior points are
near one of its representatives. -/
private theorem exists_delta_near {r : unitInterval × unitInterval}
    (hr : boundaryPoint r.1 ≠ boundaryPoint r.2) {m : ClosedDisk} (hm : m ∈ openChord r.1 r.2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r' : unitInterval × unitInterval, NonCrossingPair r' r →
      ∀ y ∈ chord r'.1 r'.2, dist y m < δ → ∃ k : Fin 4, Near r' (reps r k) ε := by
  by_contra hcon
  push Not at hcon
  have hseq : ∀ j : ℕ, ∃ r' : unitInterval × unitInterval, ∃ u : unitInterval,
      NonCrossingPair r' r ∧ dist (BrownianAux.chordPoint (r', u)) m < 1 / ((j : ℝ) + 1) ∧
        ∀ k, ¬ Near r' (reps r k) ε := fun j => by
    obtain ⟨r', hnc, y, hy, hdy, hk⟩ := hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u, rfl⟩ := exists_chordPoint_eq hy
    exact ⟨r', u, hnc, hdy, hk⟩
  choose R U hnc hd hk using hseq
  obtain ⟨⟨rs, us⟩, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq (fun j => (R j, U j))
  have hR : Tendsto (fun j => R (φ j)) atTop (𝓝 rs) :=
    (continuous_fst.tendsto _).comp hlim
  have hcp : Tendsto (fun j => BrownianAux.chordPoint (R (φ j), U (φ j))) atTop
      (𝓝 (BrownianAux.chordPoint (rs, us))) :=
    (BrownianAux.continuous_chordPoint.tendsto _).comp hlim
  have hcm : Tendsto (fun j => BrownianAux.chordPoint (R (φ j), U (φ j))) atTop (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hd (φ j)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hmeq : BrownianAux.chordPoint (rs, us) = m := tendsto_nhds_unique hcp hcm
  have hncs : NonCrossingPair rs r :=
    NonCrossingPair.of_tendsto hR tendsto_const_nhds (fun j => hnc (φ j))
  have hmrs : m ∈ chord rs.1 rs.2 := hmeq ▸ chordPoint_mem_chord rs us
  have hn := norm_lt_one_of_mem_openChord hr hm
  obtain ⟨hmo, hdeg⟩ := openChord_of_mem_chord hmrs hn
  have hceq : chord rs.1 rs.2 = chord r.1 r.2 := by
    rcases hncs with h | h
    · exact h
    · exact absurd hm (Set.disjoint_left.mp h hmo)
  have e1 : boundaryPoint rs.1 ∈ chord r.1 r.2 := hceq ▸ left_mem_segment ℝ _ _
  have e2 : boundaryPoint rs.2 ∈ chord r.1 r.2 := hceq ▸ right_mem_segment ℝ _ _
  have nb := BrownianAux.norm_boundaryPoint
  have hev := hR.eventually (Metric.ball_mem_nhds rs hε)
  obtain ⟨j, hj⟩ := hev.exists
  rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb r.1) (nb r.2) (nb rs.1) e1 with
    a1 | a1 <;>
    rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb r.1) (nb r.2) (nb rs.2) e2 with
      a2 | a2
  · exact hdeg (Subtype.ext (a1.trans a2.symm))
  · obtain ⟨k, hk'⟩ := exists_reps_of_bp_eq (Subtype.ext a1) (Subtype.ext a2)
    exact hk (φ j) k (Or.inl (hk' ▸ hj))
  · obtain ⟨k, hk'⟩ := exists_reps_of_bp_eq (r := r) (p := rs.swap) (Subtype.ext a2)
      (Subtype.ext a1)
    exact hk (φ j) k (Or.inr (by rw [← hk', dist_swap_swap]; exact hj))
  · exact hdeg (Subtype.ext (a1.trans a2.symm))

/-- The midpoint parameter. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The midpoint of a nondegenerate chord is an interior point. -/
theorem chordPoint_half_mem_openChord (r : unitInterval × unitInterval) :
    BrownianAux.chordPoint (r, half) ∈ openChord r.1 r.2 :=
  ⟨1 - (1 / 2 : ℝ), 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩

/-- Near an interior point of one of its chords, a coding-excursion lamination is not covered by
the chords of finitely many pairs, provided every chord of a compatible generating family near
that chord is one of them: its chords accumulate (`exists_chord_near_avoiding`). -/
theorem false_of_cover {f : C(unitInterval, ℝ)} (hf : AuxBoundary.CodingConditions f)
    {RA : Set (unitInterval × unitInterval)}
    (hL : (continuousCompacts f : Set ClosedDisk) = codedSet RA)
    (hRA : ∀ p ∈ RA, ∀ q ∈ RA, NonCrossingPair p q) {r : unitInterval × unitInterval}
    (hr : r ∈ RA) (hrn : boundaryPoint r.1 ≠ boundaryPoint r.2) {ε : ℝ} (hε : 0 < ε)
    (hcov : ∀ k : Fin 4, ∃ c₁ c₂ : unitInterval × unitInterval, ∀ r' ∈ RA,
      Near r' (reps r k) ε → r' = c₁ ∨ r' = c₂ ∨ r' = c₁.swap ∨ r' = c₂.swap) : False := by
  choose c₁ c₂ hc using hcov
  let cc : Fin 4 × Bool → unitInterval × unitInterval := fun i => if i.2 then c₁ i.1 else c₂ i.1
  set m := BrownianAux.chordPoint (r, half) with hmdef
  have hm : m ∈ openChord r.1 r.2 := chordPoint_half_mem_openChord r
  have hmn := norm_lt_one_of_mem_openChord hrn hm
  obtain ⟨δ₀, hδ₀, hδ⟩ := exists_delta_near hrn hm hε
  set δ := min δ₀ (1 - ‖(m : ℂ)‖) with hδdef
  have hδpos : 0 < δ := lt_min hδ₀ (by linarith)
  have hcover : ∀ y ∈ (continuousCompacts f : Set ClosedDisk), dist y m < δ →
      ∃ i, y ∈ chord (cc i).1 (cc i).2 := by
    intro y hy hdy
    have hyn : ‖(y : ℂ)‖ < 1 := by
      have h1 := norm_sub_norm_le (y : ℂ) (m : ℂ)
      rw [Subtype.dist_eq, dist_eq_norm] at hdy
      linarith [min_le_right δ₀ (1 - ‖(m : ℂ)‖)]
    rw [hL] at hy
    rcases hy with h0 | hy
    · exact absurd (norm_eq_one_of_mem_chord_zero h0) hyn.ne
    obtain ⟨r', hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hr', hy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨k, hk⟩ := hδ r' (hRA r' hr' r hr) y hy (lt_of_lt_of_le hdy (min_le_left _ _))
    rcases hc k r' hr' hk with h | h | h | h
    · refine ⟨(k, true), ?_⟩
      show y ∈ chord (c₁ k).1 (c₁ k).2
      rw [← h]
      exact hy
    · refine ⟨(k, false), ?_⟩
      show y ∈ chord (c₂ k).1 (c₂ k).2
      rw [← h]
      exact hy
    · refine ⟨(k, true), ?_⟩
      show y ∈ chord (c₁ k).1 (c₁ k).2
      rw [BrownianAux.chord_comm]
      rw [h] at hy
      exact hy
    · refine ⟨(k, false), ?_⟩
      show y ∈ chord (c₂ k).1 (c₂ k).2
      rw [BrownianAux.chord_comm]
      rw [h] at hy
      exact hy
  have hmL : m ∈ (continuousCompacts f : Set ClosedDisk) := by
    rw [hL]
    exact Or.inr (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr
      ⟨hr, openSegment_subset_segment ℝ _ _ hm⟩⟩)
  rw [coe_continuousCompacts] at hmL
  rcases hmL with h0 | hmL
  · exact absurd (norm_eq_one_of_mem_chord_zero h0) hmn.ne
  obtain ⟨q, hmq⟩ := Set.mem_iUnion.mp hmL
  obtain ⟨hqE, hmq⟩ := Set.mem_iUnion.mp hmq
  obtain ⟨-, hqn⟩ := openChord_of_mem_chord hmq hmn
  obtain ⟨s, t, hst, hlt, hmst, hstn⟩ : ∃ s t : unitInterval,
      (s, t) ∈ continuousChordRelation f ∧ s < t ∧ m ∈ chord s t ∧
        boundaryPoint s ≠ boundaryPoint t := by
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact ⟨q.1, q.2, hqE, h, hmq, hqn⟩
    · exact absurd (congrArg boundaryPoint h) hqn
    · refine ⟨q.2, q.1, (continuousChordRelation_symm f).mp hqE, h, ?_, fun e => hqn e.symm⟩
      rw [BrownianAux.chord_comm]
      exact hmq
  obtain ⟨u₀, hu₀⟩ := exists_chordPoint_eq (r := (s, t)) hmst
  obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.mp BrownianAux.continuous_chordPoint
    ((s, t), u₀) δ hδpos
  have hdpos : 0 < dist (boundaryPoint s) (boundaryPoint t) := dist_pos.mpr hstn
  set η' := min η (dist (boundaryPoint s) (boundaryPoint t) / (8 * Real.pi)) with hη'def
  have hη'pos : 0 < η' := lt_min hη (by positivity)
  let T : Set unitInterval := ⋃ i : Fin 4 × Bool,
    ({(cc i).1, (cc i).2, alt (cc i).1, alt (cc i).2} : Set unitInterval)
  have hT : T.Finite := Set.finite_iUnion fun i => Set.toFinite _
  obtain ⟨s', t', hE', hs'T, hs', ht'⟩ :=
    AuxBoundary.exists_chord_near_avoiding hf hst hlt hstn hη'pos hT
  have hq'n : boundaryPoint s' ≠ boundaryPoint t' := by
    intro heq
    have h1 := AuxComplement.dist_boundaryPoint_le s s'
    have h2 := AuxComplement.dist_boundaryPoint_le t' t
    have h3 := dist_triangle4 (boundaryPoint s) (boundaryPoint s') (boundaryPoint t')
      (boundaryPoint t)
    have h0 : dist (boundaryPoint s') (boundaryPoint t') = 0 := by rw [heq, dist_self]
    have hle : 2 * Real.pi * η' ≤ dist (boundaryPoint s) (boundaryPoint t) / 4 := by
      calc 2 * Real.pi * η' ≤ 2 * Real.pi *
            (dist (boundaryPoint s) (boundaryPoint t) / (8 * Real.pi)) := by
            gcongr
            exact min_le_right _ _
        _ = dist (boundaryPoint s) (boundaryPoint t) / 4 := by
            field_simp
            ring
    have e1 : |(s : ℝ) - s'| < η' := by rw [abs_sub_comm]; exact hs'
    have hpi := Real.pi_pos
    have k1 : 2 * Real.pi * |(s : ℝ) - s'| ≤ 2 * Real.pi * η' := by gcongr
    have k2 : 2 * Real.pi * |(t' : ℝ) - t| ≤ 2 * Real.pi * η' := by gcongr
    linarith
  let M : Set unitInterval := {μ | |(μ : ℝ) - u₀| < η'}
  have hMinf : M.Infinite := by
    have hlt2 : max 0 ((u₀ : ℝ) - η') < min 1 ((u₀ : ℝ) + η') := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith [u₀.2.1]⟩, by linarith [u₀.2.2], by linarith⟩
    apply Set.Infinite.of_image Subtype.val
    apply (Set.Ioo_infinite hlt2).mono
    intro x hx
    refine ⟨⟨x, ?_, ?_⟩, ?_, rfl⟩
    · linarith [le_max_left 0 ((u₀ : ℝ) - η'), hx.1]
    · linarith [min_le_left 1 ((u₀ : ℝ) + η'), hx.2]
    · show |x - u₀| < η'
      rw [abs_lt]
      constructor <;> linarith [le_max_right 0 ((u₀ : ℝ) - η'),
        min_le_right 1 ((u₀ : ℝ) + η'), hx.1, hx.2]
  have hin : ∀ μ ∈ M, ∃ i, BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2 := by
    intro μ hμ
    apply hcover
    · rw [coe_continuousCompacts]
      exact Or.inr (Set.mem_iUnion.mpr ⟨(s', t'), Set.mem_iUnion.mpr
        ⟨hE', chordPoint_mem_chord _ _⟩⟩)
    · rw [← hu₀]
      apply hηc
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq,
        Subtype.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact ⟨⟨lt_of_lt_of_le hs' (min_le_left _ _), lt_of_lt_of_le ht' (min_le_left _ _)⟩,
        lt_of_lt_of_le (id hμ : |(μ : ℝ) - u₀| < η') (min_le_left _ _)⟩
  have hcov2 : M ⊆ ⋃ i : Fin 4 × Bool,
      {μ | μ ∈ M ∧ BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2} := by
    intro μ hμ
    obtain ⟨i, hi⟩ := hin μ hμ
    exact Set.mem_iUnion.mpr ⟨i, hμ, hi⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 4 × Bool,
      {μ | μ ∈ M ∧ BrownianAux.chordPoint ((s', t'), μ) ∈ chord (cc i).1 (cc i).2}.Infinite := by
    by_contra hcon
    push Not at hcon
    exact hMinf ((Set.finite_iUnion fun i => hcon i).subset hcov2)
  obtain ⟨μ₁, ⟨-, h₁⟩, μ₂, ⟨-, h₂⟩, hμ⟩ := hi.nontrivial
  have hne : BrownianAux.chordPoint ((s', t'), μ₁) ≠ BrownianAux.chordPoint ((s', t'), μ₂) := by
    intro h
    apply hμ
    have hv := congrArg Subtype.val h
    simp only [BrownianAux.chordPoint, Complex.real_smul] at hv
    push_cast at hv
    have hAB : (boundaryPoint t' : ℂ) - boundaryPoint s' ≠ 0 :=
      sub_ne_zero.mpr fun e => hq'n (Subtype.ext e.symm)
    have key : ((μ₁ : ℝ) - (μ₂ : ℝ) : ℂ) * ((boundaryPoint t' : ℂ) - boundaryPoint s') = 0 := by
      linear_combination hv
    rcases mul_eq_zero.mp key with h0 | h0
    · apply Subtype.ext
      exact_mod_cast sub_eq_zero.mp h0
    · exact absurd h0 hAB
  have hceq := chord_eq_of_two_mem (p := (s', t')) (q := cc i) hq'n hne
    (chordPoint_mem_chord _ _) (chordPoint_mem_chord _ _) h₁ h₂
  have hs'mem : boundaryPoint s' ∈ chord (cc i).1 (cc i).2 := by
    rw [hceq]
    exact left_mem_segment ℝ _ _
  have nb := BrownianAux.norm_boundaryPoint
  apply hs'T
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rcases BrownianAux.endpoint_mem_segment_of_norm_one (nb _) (nb _) (nb s') hs'mem with e | e <;>
    rcases eq_or_eq_alt_of_bp_eq (Subtype.ext e) with e' | e' <;> simp [e']

end

end BGW.Laminations.LongCycleFactorization.AuxChords
