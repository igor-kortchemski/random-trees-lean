/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxWindows
public import BGW.Laminations.FactorizationBrownianReductionsAuxSubtree
public import BGW.Laminations.FactorizationBrownianReductionsAuxBoundary
public import BGW.Laminations.FactorizationBrownianReductionsAuxClock
public import BGW.Laminations.Convergence
public import BGW.Laminations.ChordCrossing

/-!
# The [FerayKortchemski2018] deterministic Brownian criterion under (C1)

The target relation is the set of nondegenerate, nonroot minimality pairs of the excursion, in
the orientation `(t, s)` with `s < t`, which is the orientation of the last-to-first dotted
chords. Under the excursion conditions and (C1) it codes the whole lamination of the excursion,
boundary circle included, and it is chord-adjoining maximal. Each of its pairs is approximated
by dotted chords: a level successor of the reduced black word between the two end windows is a
black vertex whose first and last corners, located by the corner identity, the fringe block and
D2 (or `K = o(n)` at `γ = 0`), are close to the two endpoints. All statements are
implementation support for the source-C1 criterion `prop:cvLamDetermBrownien` of
[FerayKortchemski2018].
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open BGW BGW.Skorokhod BGW.Combinatorics BGW.Combinatorics.NonCrossing
open BGW.Combinatorics.NonCrossingPartition BGW.Multitype.TwoType

namespace BGW.Laminations.LongCycleFactorization.AuxCriterion

open BGW.Laminations BGW.Laminations.BrownianAux

noncomputable section

/-- Nondegenerate nonroot minimality pairs in the orientation `(t, s)`, `s < t`. -/
private def revRel (f : C(unitInterval, ℝ)) : Set (unitInterval × unitInterval) :=
  {p | p ∈ continuousChordRelation f ∧ p.2 < p.1 ∧ p ≠ (1, 0)}

variable {f : C(unitInterval, ℝ)}

/-- Every boundary point is a limit of points of `revRel` chords. -/
private theorem boundaryPoint_mem_closure (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ t, 0 ≤ f t)
    (hC : DistinctIntervalMinima (ofContinuous (T := 1) f)) (s : unitInterval) :
    boundaryPoint s ∈ closure (codedSet (revRel f)) := by
  rw [Metric.mem_closure_iff]
  intro η hη
  set σ := min (1 / 8) (η / (32 * Real.pi)) with hσ
  have hσ0 : 0 < σ := lt_min (by norm_num) (by positivity)
  have hσ8 : σ ≤ 1 / 8 := min_le_left _ _
  have hση : σ * (16 * Real.pi) ≤ η / 2 := by
    have : σ ≤ η / (32 * Real.pi) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set p' : ℝ := max σ (min (s : ℝ) (1 - 2 * σ))
  have hp'1 : σ ≤ p' := le_max_left _ _
  have hp'2 : p' ≤ 1 - 2 * σ := max_le (by linarith) (min_le_right _ _)
  have hp's : |p' - s| ≤ 2 * σ := by
    rw [abs_le]
    constructor
    · rcases le_total (s : ℝ) (1 - 2 * σ) with h | h
      · have : (s : ℝ) ≤ p' := le_max_of_le_right (le_min le_rfl h)
        linarith
      · have : 1 - 2 * σ ≤ p' := le_max_of_le_right (le_min h le_rfl)
        linarith [s.2.2]
    · rcases le_total (s : ℝ) σ with h | h
      · have : p' ≤ σ := max_le le_rfl ((min_le_left _ _).trans h)
        linarith [s.2.1]
      · have : p' ≤ s := max_le h (min_le_left _ _)
        linarith
  let p : unitInterval := ⟨p', by constructor <;> linarith⟩
  let q : unitInterval := ⟨p' + σ, by constructor <;> linarith⟩
  have hp : (0 : unitInterval) < p := show (0 : ℝ) < p' by linarith
  have hpq : p < q := show p' < p' + σ by linarith
  have hq : q < (1 : unitInterval) := show p' + σ < 1 by linarith
  obtain ⟨u, w, hpu, huw, hwq, hne⟩ := AuxWindows.exists_ne_of_C1 hC hpq
  obtain ⟨a, b, hab, ha0, hab', hb1, hend⟩ := AuxBoundary.exists_chord_between hf0 hf1 hpos
    (hp.trans_le hpu) huw (hwq.trans_lt hq) hne
  have hmem (e : unitInterval) (he : u ≤ e ∧ e ≤ w) :
      dist (boundaryPoint s) (boundaryPoint e) < η := by
    rw [dist_comm]
    refine (AuxComplement.dist_boundaryPoint_le e s).trans_lt ?_
    have h1 : (p : ℝ) ≤ e := hpu.trans he.1
    have h2 : (e : ℝ) ≤ q := he.2.trans hwq
    have h3 : |(e : ℝ) - s| ≤ 3 * σ := by
      rw [abs_le] at hp's ⊢
      simp only [p, q] at h1 h2
      constructor <;> linarith [hp's.1, hp's.2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have h5 := mul_pos Real.pi_pos hσ0
    linarith
  have hba : (b, a) ∈ revRel f :=
    ⟨(continuousChordRelation_symm f).mp hab, hab', fun h => hb1.ne (congrArg Prod.fst h)⟩
  have hin (e : unitInterval) (he : boundaryPoint e ∈ chord b a) :
      boundaryPoint e ∈ codedSet (revRel f) :=
    Or.inr (Set.mem_iUnion.mpr ⟨(b, a), Set.mem_iUnion.mpr ⟨hba, he⟩⟩)
  rcases hend with he | he
  · exact ⟨boundaryPoint a, hin a (right_mem_segment ℝ _ _), hmem a he⟩
  · exact ⟨boundaryPoint b, hin b (left_mem_segment ℝ _ _), hmem b he⟩

/-- The root chord is the degenerate chord at time zero. -/
private theorem chord_root_subset {x y : unitInterval} (h : boundaryPoint x = boundaryPoint 0)
    (h' : boundaryPoint y = boundaryPoint 0) : chord x y ⊆ chord 0 0 := by
  intro z hz
  change (z : ℂ) ∈ segment ℝ (boundaryPoint x : ℂ) (boundaryPoint y : ℂ) at hz
  change (z : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ)
  rwa [h, h'] at hz

/-- Under the excursion conditions and (C1), `revRel` codes the whole lamination. -/
private theorem codedCompacts_revRel (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ t, 0 ≤ f t)
    (hC : DistinctIntervalMinima (ofContinuous (T := 1) f)) :
    codedCompactsOfRelation (revRel f) = continuousCompacts f := by
  apply NonemptyCompacts.ext
  change closure (codedSet (revRel f)) = (continuousCompacts f : Set ClosedDisk)
  have hclosed : IsClosed (continuousCompacts f : Set ClosedDisk) :=
    (continuousCompacts f).isCompact.isClosed
  apply subset_antisymm
  · apply closure_minimal _ hclosed
    rw [coe_continuousCompacts]
    rintro z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
      exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp.1, hz⟩⟩)
  · rw [coe_continuousCompacts]
    rintro z (hz | hz)
    · exact subset_closure (Or.inl hz)
    obtain ⟨⟨x, y⟩, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
    have hin (q : unitInterval × unitInterval) (hq : q ∈ revRel f) (hzq : z ∈ chord q.1 q.2) :
        z ∈ closure (codedSet (revRel f)) :=
      subset_closure (Or.inr (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, hzq⟩⟩))
    have h0 : boundaryPoint (1 : unitInterval) = boundaryPoint 0 := boundaryPoint_zero_eq_one.symm
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · by_cases hroot : (y, x) = ((1 : unitInterval), (0 : unitInterval))
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hroot
        exact subset_closure (Or.inl (chord_root_subset rfl h0 hz))
      · apply hin (y, x) ⟨(continuousChordRelation_symm f).mp hp, hxy, hroot⟩
        rw [chord_comm]
        exact hz
    · have hz' : z = boundaryPoint x := by
        apply Subtype.ext
        change (z : ℂ) ∈ segment ℝ (boundaryPoint x : ℂ) (boundaryPoint x : ℂ) at hz
        simpa using hz
      rw [hz']
      exact boundaryPoint_mem_closure hf0 hf1 hpos hC x
    · by_cases hroot : (x, y) = ((1 : unitInterval), (0 : unitInterval))
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hroot
        exact subset_closure (Or.inl (chord_root_subset h0 rfl hz))
      · exact hin (x, y) ⟨hp, hyx, hroot⟩ hz

/-- `revRel` is chord-adjoining maximal: a chord compatible with all its pairs lies in its
coding. -/
private theorem maximal_revRel (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ t, 0 ≤ f t)
    (hC : DistinctIntervalMinima (ofContinuous (T := 1) f)) :
    ∀ p : unitInterval × unitInterval, (∀ q ∈ revRel f, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (codedCompactsOfRelation (revRel f) : Set ClosedDisk) := by
  intro p hp
  rw [codedCompacts_revRel hf0 hf1 hpos hC]
  apply continuousCompacts_maximal f (hf0.trans hf1.symm) (fun t => hf0 ▸ hpos t) p
  rintro ⟨x, y⟩ hq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · by_cases hroot : (y, x) = ((1 : unitInterval), (0 : unitInterval))
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hroot
      exact nonCrossingPair_comm (nonCrossingPair_of_boundaryPoint_eq boundaryPoint_zero_eq_one p)
    · exact nonCrossingPair_swap_right
        (hp (y, x) ⟨(continuousChordRelation_symm f).mp hq, hxy, hroot⟩)
  · exact nonCrossingPair_comm (nonCrossingPair_diagonal_left x p)
  · by_cases hroot : (x, y) = ((1 : unitInterval), (0 : unitInterval))
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hroot
      exact nonCrossingPair_comm
        (nonCrossingPair_of_boundaryPoint_eq boundaryPoint_zero_eq_one.symm p)
    · exact hp (x, y) ⟨hq, hyx, hroot⟩

/-! ### Finite-stage facts on the dual tree -/

/-- The black DFS list of the dual tree has one address per block. -/
private theorem length_evenDepth_dual {n K : ℕ} (hn : 1 ≤ n) (P : NonCrossingPartition n)
    (hP : blockCount P = n - K) :
    (evenDepthAddresses (blackCornerDualTreeEquiv n P).1).length = n - K := by
  rw [AuxSubtree.length_evenDepthAddresses, (blackCornerDualTreeEquiv_counts hn P).1, hP]

/-- The hidden word of the dual tree sums to `K + 1`. -/
private theorem sum_hidden_dual {n K : ℕ} (hn : 1 ≤ n) (hKn : K < n) (P : NonCrossingPartition n)
    (hP : blockCount P = n - K) :
    (parityDegrees (blackCornerDualTreeEquiv n P).1).1.sum = K + 1 := by
  rw [AuxSubtree.sum_parityDegrees_fst, (blackCornerDualTreeEquiv_counts hn P).2]
  have hb := blockCount_krewerasComplement hn P
  change blockCount P + blockCount (krewerasComplement P) = n + 1 at hb
  omega

/-- The hidden word has one letter per black vertex. -/
private theorem length_hidden (t : PlaneTree) :
    (parityDegrees t).1.length = (evenDepthAddresses t).length := by
  rw [← (AuxCoding.fringeRoots_eq_parityDegrees t).1, List.length_map]

/-- A prefix sum of a natural word is at most its total. -/
private theorem natSum_take_le (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  rw [← List.sum_take_add_sum_drop xs k]
  omega

/-- A level successor `(l, m)` of the reduced black word with `0 < l` and `l + 2 ≤ m` gives a
dotted chord whose last and first corners satisfy the corner identities
`i + 1 + ℓ = l + H̄_l` and `j + 2 + ℓ = m + H̄_m`. -/
private theorem dotted_of_levelSuccessor {n : ℕ} (P : NonCrossingPartition n) {l m : ℕ}
    (hl0 : 0 < l)
    (hlm : l + 2 ≤ m) (hl : l < (evenDepthAddresses (blackCornerDualTreeEquiv n P).1).length)
    (hsucc : IsLevelSuccessor (blackIncrements (blackCornerDualTreeEquiv n P).1) l m) :
    ∃ i j : Fin n, (labelTime j, labelTime i) ∈ AuxSpanning.dottedRel P ∧
      i.1 + 1 + blackCornersRightOf (blackCornerDualTreeEquiv n P).1
          (evenDepthAddresses (blackCornerDualTreeEquiv n P).1)[l] =
        l + ((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take l).sum ∧
      j.1 + 2 + blackCornersRightOf (blackCornerDualTreeEquiv n P).1
          (evenDepthAddresses (blackCornerDualTreeEquiv n P).1)[l] =
        m + ((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take m).sum := by
  obtain ⟨s, A₀, B, hs, hF, hR, hsum, -⟩ :=
    AuxCorners.black_index_data (blackCornerDualTreeEquiv n P).1 hl0 hl
  obtain ⟨hm, hH⟩ := AuxSubtree.levelSuccessor_fringe (blackCornerDualTreeEquiv n P).1 hl hs hsucc
  obtain ⟨hbw, -⟩ := AuxCorners.blackCount_add_whiteCount s
  have hroot : 1 ≤ s.rootDegree := by
    cases s with
    | node ts =>
      cases ts with
      | nil =>
          exfalso
          have h1 : blackVertexCount (PlaneTree.node []) = 1 := by
            simp [blackVertexCount, PlaneTree.vertices_node]
          omega
      | cons u ts => simp [PlaneTree.rootDegree]
  obtain ⟨i, j, hi, hj, hmem⟩ := AuxSubtree.lastFirst_mem_dottedRel P (List.getElem_mem hl)
    (AuxCorners.evenDepth_ne_nil (blackCornerDualTreeEquiv n P).1 hl0 hl) hs hroot
  have hsize := PlaneTree.size_pos s
  refine ⟨i, j, hmem, ?_, ?_⟩
  · rw [hi, hF, hR]
    exact hsum
  · rw [hj, hi, hF, hR]
    omega

/-- Real arithmetic of the label estimate: the label `I / n` of a corner with
`I + ℓ = l + H̄_l` is close to `s` when the grid time `l / N` is, `n = N + K`, and both the
clock error `H̄_l - K l / N` and `ℓ` are small. -/
private theorem label_close {s a b ε A Nr nr Kr lr Hl ℓr I : ℝ} (hN : 0 < Nr) (hn : 0 < nr)
    (hnr : nr = Nr + Kr) (hI : I + ℓr = lr + Hl) (hl1 : Nr * a - 1 ≤ lr) (hl2 : lr ≤ Nr * b)
    (hsa : |s - a| < ε) (hsb : |s - b| < ε) (he : |Hl - Kr * lr / Nr| ≤ A) (hℓ0 : 0 ≤ ℓr)
    (hℓ : ℓr ≤ A) : |s - I / nr| ≤ ε + 1 / Nr + 2 * A / nr := by
  set q := lr / Nr with hqdef
  have hq : lr = Nr * q := by rw [hqdef, mul_div_cancel₀ _ hN.ne']
  have hKq : Kr * lr / Nr = Kr * q := by rw [mul_div_assoc]
  have hI' : I = nr * q + (Hl - Kr * q - ℓr) := by linear_combination hI + hq - q * hnr
  have hIdiv : I / nr = q + (Hl - Kr * q - ℓr) / nr := by
    rw [hI', add_div, mul_div_cancel_left₀ _ hn.ne']
  have hq1 : a - 1 / Nr ≤ q := by
    rw [hqdef, le_div_iff₀ hN, sub_mul, one_div_mul_cancel hN.ne']
    linarith [mul_comm a Nr]
  have hq2 : q ≤ b := by
    rw [hqdef, div_le_iff₀ hN]
    linarith [mul_comm b Nr]
  have hsq : |s - q| ≤ ε + 1 / Nr := by
    have h1N : 0 ≤ 1 / Nr := by positivity
    rw [abs_le]
    constructor <;> linarith [(abs_lt.mp hsa).1, (abs_lt.mp hsa).2, (abs_lt.mp hsb).1,
      (abs_lt.mp hsb).2]
  have hr : |(Hl - Kr * q - ℓr) / nr| ≤ 2 * A / nr := by
    rw [abs_div, abs_of_pos hn]
    apply div_le_div_of_nonneg_right _ hn.le
    rw [← hKq]
    calc |Hl - Kr * lr / Nr - ℓr| ≤ |Hl - Kr * lr / Nr| + |ℓr| := abs_sub _ _
      _ ≤ A + A := add_le_add he (by rw [abs_of_nonneg hℓ0]; exact hℓ)
      _ = 2 * A := by ring
  calc |s - I / nr| = |(s - q) - (Hl - Kr * q - ℓr) / nr| := by rw [hIdiv]; ring_nf
    _ ≤ |s - q| + |(Hl - Kr * q - ℓr) / nr| := abs_sub _ _
    _ ≤ ε + 1 / Nr + 2 * A / nr := by linarith

/-! ### Asymptotics along the sequence

The running index `n` and the partition size `m n` are decoupled: the argument only uses
`m n → ∞`, and the source-indexed criterion is the case `m = id`. -/

section Sequence

variable (K : ℕ → ℕ) (m : ℕ → ℕ) {γ : ℝ}

/-- Eventually `1 ≤ m n` and `K n < m n`. -/
private theorem eventually_basic (hm : Tendsto m atTop atTop) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    ∀ᶠ n in atTop, 1 ≤ m n ∧ K n < m n := by
  filter_upwards [hlin.eventually (gt_mem_nhds hγ1), hm.eventually_ge_atTop 1] with n hn hn1
  refine ⟨hn1, ?_⟩
  have hnpos : (0 : ℝ) < m n := by exact_mod_cast hn1
  rw [div_lt_one hnpos] at hn
  exact_mod_cast hn

/-- The number `N = m n - K n` of black vertices tends to infinity. -/
private theorem tendsto_black (hm : Tendsto m atTop atTop) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ)) :
    Tendsto (fun n => ((m n - K n : ℕ) : ℝ)) atTop atTop := by
  have hc : 0 < (1 - γ) / 2 := by linarith
  have hev : ∀ᶠ n : ℕ in atTop, (1 - γ) / 2 * (m n : ℝ) ≤ ((m n - K n : ℕ) : ℝ) := by
    filter_upwards [hlin.eventually (gt_mem_nhds (show γ < (1 + γ) / 2 by linarith)),
      hm.eventually_ge_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < m n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hnpos] at hn
    have hKn : K n ≤ m n := by
      have : (K n : ℝ) ≤ m n := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hKn]
    nlinarith
  exact tendsto_atTop_mono' atTop hev
    ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop hc)

/-- Uniform corner estimates at scale `o(m n)`: the hidden-word prefix sums follow the linear clock
`K j / N`, and right-corner counts are small. At `γ = 0` this is `K = o(m)`; at `γ > 0` it is
D2 with the paper denominator `K`. -/
private theorem eventually_estimates (hm : Tendsto m atTop atTop)
    (P : ∀ n, NonCrossingPartition (m n))
    (hP : ∀ n, blockCount (P n) = m n - K n) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv (m n) (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv (m n) (P n)).1 : ℝ) /
        (m n : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ j ≤ m n - K n,
        |((((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1.take j).sum : ℕ) : ℝ) -
          (K n : ℝ) * j / ((m n - K n : ℕ) : ℝ)| ≤ ε * m n) ∧
      ∀ l, 0 < l → ∀ hl : l < (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1).length,
        (blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
          (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] : ℝ) ≤ ε * m n := by
  rcases eq_or_lt_of_le hγ0 with rfl | hγ
  · have hsmall : ∀ᶠ n in atTop, (K n : ℝ) + 1 ≤ ε * m n := by
      have h1 : Tendsto (fun n : ℕ => (K n : ℝ) / m n + 1 / (m n : ℝ)) atTop (𝓝 0) := by
        simpa using hlin.add (tendsto_one_div_atTop_nhds_zero_nat.comp hm)
      filter_upwards [h1.eventually (gt_mem_nhds hε), hm.eventually_ge_atTop 1] with n hn hn1
      have hnpos : (0 : ℝ) < m n := by exact_mod_cast hn1
      rw [← add_div, div_lt_iff₀ hnpos] at hn
      linarith
    filter_upwards [eventually_basic K m hm hγ1 hlin, hsmall] with n ⟨hn1, hKn⟩ hsm
    have htot := sum_hidden_dual hn1 hKn (P n) (hP n)
    refine ⟨fun j hj => ?_, fun l hl0 hl => ?_⟩
    · have hH : (((((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1.take j).sum : ℕ) :
          ℝ)) ≤ K n + 1 := by exact_mod_cast (natSum_take_le _ _).trans htot.le
      have hH0 : (0 : ℝ) ≤
          ((((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1.take j).sum : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hNpos : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m n - K n by omega)
      have hjN : (j : ℝ) ≤ ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hj
      have hc0 : 0 ≤ (K n : ℝ) * j / ((m n - K n : ℕ) : ℝ) := by positivity
      have hc1 : (K n : ℝ) * j / ((m n - K n : ℕ) : ℝ) ≤ K n := by
        rw [div_le_iff₀ hNpos]
        exact mul_le_mul_of_nonneg_left hjN (Nat.cast_nonneg _)
      rw [abs_le]
      constructor <;> linarith
    · obtain ⟨s, A₀, B, -, -, hR, hsum, hle⟩ := AuxCorners.black_index_data _ hl0 hl
      have hHl :=
        (natSum_take_le ((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1) l).trans htot.le
      have hb : blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
          (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] ≤ K n + 1 := by
        rw [hR]
        omega
      have hb' : (blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
          (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] : ℝ) ≤ K n + 1 := by
        exact_mod_cast hb
      linarith
  · obtain ⟨herr, hmax⟩ := hD2 hγ
    have hKpos : ∀ᶠ n in atTop, 0 < K n := by
      filter_upwards [hlin.eventually (lt_mem_nhds hγ)] with n hn
      rcases Nat.eq_zero_or_pos (K n) with h | h
      · simp [h] at hn
      · exact h
    filter_upwards [eventually_basic K m hm hγ1 hlin, hKpos, herr.eventually (gt_mem_nhds hε),
      hmax.eventually (gt_mem_nhds hε)] with n ⟨hn1, hKn⟩ hK0 he hmx
    have hnpos : (0 : ℝ) < m n := by exact_mod_cast hn1
    refine ⟨fun j hj => ?_, fun l hl0 hl => ?_⟩
    · set T := (blackCornerDualTreeEquiv (m n) (P n)).1 with hT
      have hlen : (parityDegrees T).1.length = m n - K n := by
        rw [length_hidden, hT, length_evenDepth_dual hn1 (P n) (hP n)]
      have heq :=
        AuxClock.whiteChildPrefixClockError_eq_parityDegrees T (K n) (m n - K n) hlen
      have hbdd := AuxClock.whiteChildPrefixClockError_le_dualTree_aux hn1 hKn (P n) (hP n)
      have hNpos : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m n - K n by omega)
      have hjN : (j : ℝ) ≤ ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hj
      let u : Set.Icc (0 : ℝ) 1 := ⟨(j : ℝ) / ((m n - K n : ℕ) : ℝ), by positivity,
        (div_le_one hNpos).mpr hjN⟩
      have hle : |((((parityDegrees T).1.take ⌊((m n - K n : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) :
          ℝ) / (K n : ℝ) - (u : ℝ)| ≤ whiteChildPrefixClockError T (K n) := by
        rw [heq]
        exact le_ciSup ⟨2 + 1 / (K n : ℝ), by rintro _ ⟨w, rfl⟩; exact hbdd w⟩ u
      have hfloor : ⌊((m n - K n : ℕ) : ℝ) * (u : ℝ)⌋₊ = j := by
        change ⌊((m n - K n : ℕ) : ℝ) * ((j : ℝ) / ((m n - K n : ℕ) : ℝ))⌋₊ = j
        rw [mul_div_cancel₀ _ hNpos.ne', Nat.floor_natCast]
      rw [hfloor] at hle
      have hKr : (0 : ℝ) < K n := by exact_mod_cast hK0
      have hKle : (K n : ℝ) ≤ m n := by exact_mod_cast hKn.le
      have hmul : |((((parityDegrees T).1.take j).sum : ℕ) : ℝ) -
          (K n : ℝ) * j / ((m n - K n : ℕ) : ℝ)| =
          (K n : ℝ) * |((((parityDegrees T).1.take j).sum : ℕ) : ℝ) / (K n : ℝ) -
            (u : ℝ)| := by
        rw [← abs_of_pos hKr, ← abs_mul, abs_of_pos hKr]
        congr 1
        change _ = (K n : ℝ) * (_ / (K n : ℝ) - (j : ℝ) / ((m n - K n : ℕ) : ℝ))
        field_simp
      rw [hmul]
      calc (K n : ℝ) * _ ≤ (K n : ℝ) * ε := mul_le_mul_of_nonneg_left (hle.trans he.le) hKr.le
        _ ≤ ε * m n := by nlinarith
    · have hsup : blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
          (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] ≤
          treeBlackRightCornerMax (blackCornerDualTreeEquiv (m n) (P n)).1 :=
        Finset.le_sup (f := blackCornerAt (blackCornerDualTreeEquiv (m n) (P n)).1)
          (Finset.mem_univ
            (⟨l, hl⟩ : Fin (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1).length))
      have hsup' : (blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
          (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] : ℝ) ≤
          (treeBlackRightCornerMax (blackCornerDualTreeEquiv (m n) (P n)).1 : ℝ) := by
        exact_mod_cast hsup
      rw [div_lt_iff₀ hnpos] at hmx
      linarith

/-- Forward approximation: every pair of `revRel` is eventually approximated by a dotted chord in
the last-to-first orientation. -/
private theorem approximates_revRel (hm : Tendsto m atTop atTop)
    (P : ∀ n, NonCrossingPartition (m n))
    (hP : ∀ n, blockCount (P n) = m n - K n) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    {f : C(unitInterval, ℝ)} (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hpos : ∀ t, 0 ≤ f t)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv (m n) (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv (m n) (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv (m n) (P n)).1 : ℝ) /
        (m n : ℝ)) atTop (𝓝 0)) :
    ApproximatesRelation (revRel f) (fun n => AuxSpanning.dottedRel (P n)) := by
  rintro ⟨t, s⟩ ⟨hchord', hst, hroot'⟩ ε hε
  change s < t at hst
  have hchord : (s, t) ∈ continuousChordRelation f := (continuousChordRelation_symm f).mp hchord'
  have hroot : (s, t) ≠ (0, 1) := fun h => hroot' (by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩)
  set ε' := ε / 8 with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨a, b, c, d, hab, hbc, hcd, hsw, htw, has, htd, L, haL, hdL, hmid⟩ :=
    AuxWindows.chord_windows_C1 hf0 hf1 hpos hf hst hroot hchord hε'0
  obtain ⟨δ, hδ, hsucc⟩ := AuxWindows.exists_levelSuccessor_windows hab hbc.le hcd haL hdL hmid
  have hNtop := tendsto_black K m hm hγ1 hlin
  have hcb : (0 : ℝ) < (c : ℝ) - b := sub_pos.mpr hbc
  have hNa : ∀ᶠ n : ℕ in atTop, 0 < s → 1 ≤ ((m n - K n : ℕ) : ℝ) * a := by
    by_cases hs0 : 0 < s
    · have ha0 : (0 : ℝ) < a := has hs0
      filter_upwards [hNtop.eventually_ge_atTop (1 / (a : ℝ))] with n hn _
      rwa [div_le_iff₀ ha0] at hn
    · exact Eventually.of_forall fun n h => absurd h hs0
  have hclose := AuxWindows.eventually_stepPath_close
    (x := fun n => blackIncrements (blackCornerDualTreeEquiv (m n) (P n)).1) (B := D) hD1 hδ
  filter_upwards [hclose, hD.eventually_gt_atTop 0,
    eventually_estimates K m hm P hP hγ0 hγ1 hlin hD2 hε'0, eventually_basic K m hm hγ1 hlin,
    hNtop.eventually_ge_atTop (3 / ((c : ℝ) - b)), hNtop.eventually_ge_atTop (1 / ε'), hNa,
    hm.eventually ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ε'))]
    with n hcl hDp hes hbas hNcb hNε hNa' hnε
  obtain ⟨hH, hℓ⟩ := hes
  obtain ⟨hn1, hKn⟩ := hbas
  have hNpos : 0 < m n - K n := by omega
  have hNr : (0 : ℝ) < ((m n - K n : ℕ) : ℝ) := by exact_mod_cast hNpos
  have hlenE := length_evenDepth_dual hn1 (P n) (hP n)
  have hx := AuxCoding.isTreeExcursion_blackIncrements_aux (blackCornerDualTreeEquiv (m n) (P n)).1
  have hxlen : (blackIncrements (blackCornerDualTreeEquiv (m n) (P n)).1).length = m n - K n := by
    rw [blackIncrements, List.length_map, hlenE]
  obtain ⟨l, r, hal, hlb, hcm, hmd, hlm⟩ := hsucc _ (D n) hx hDp hcl
  rw [hxlen] at hal hlb hcm hmd
  set Nr : ℝ := ((m n - K n : ℕ) : ℝ) with hNrdef
  have hFa := Nat.lt_floor_add_one (Nr * a)
  have hFb := Nat.floor_le (mul_nonneg hNr.le b.2.1)
  have hFc := Nat.lt_floor_add_one (Nr * c)
  have hFd := Nat.floor_le (mul_nonneg hNr.le d.2.1)
  have hal' : Nr * a - 1 ≤ l := by
    have : ((⌊Nr * a⌋₊ : ℕ) : ℝ) ≤ l := by exact_mod_cast hal
    linarith
  have hlb' : (l : ℝ) ≤ Nr * b := by
    have : (l : ℝ) < ((⌊Nr * b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hlb
    linarith
  have hcm' : Nr * c - 1 ≤ r := by
    have : ((⌊Nr * c⌋₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast hcm
    linarith
  have hmd' : (r : ℝ) ≤ Nr * d := by
    have : (r : ℝ) ≤ ((⌊Nr * d⌋₊ : ℕ) : ℝ) := by exact_mod_cast hmd
    linarith
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have hd1 : (d : ℝ) ≤ 1 := d.2.2
  have hlN : l < m n - K n := by
    have : (l : ℝ) < Nr := by
      have : (l : ℝ) < ((⌊Nr * b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hlb
      nlinarith
    rw [hNrdef] at this
    exact_mod_cast this
  have hmN : r ≤ m n - K n := by
    have : (r : ℝ) ≤ Nr := by nlinarith
    rw [hNrdef] at this
    exact_mod_cast this
  have hl2m : l + 2 ≤ r := by
    have h3 : 3 ≤ Nr * ((c : ℝ) - b) := by rwa [div_le_iff₀ hcb] at hNcb
    have : (l : ℝ) + 2 < r := by
      have : (l : ℝ) < ((⌊Nr * b⌋₊ : ℕ) : ℝ) := by exact_mod_cast hlb
      nlinarith
    have : l + 2 < r + 1 := by exact_mod_cast (by linarith : (l : ℝ) + 2 < r + 1)
    omega
  have hl0 : 0 < l := by
    by_cases hs0 : 0 < s
    · have h1 : ((1 : ℕ) : ℝ) ≤ Nr * a := by simpa using hNa' hs0
      have := Nat.le_floor h1
      omega
    · have hs : s = 0 := le_antisymm (not_lt.mp hs0) unitInterval.nonneg'
      have ht1 : t < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hroot (Prod.ext hs h)
      have hdlt : (d : ℝ) < 1 := htd ht1
      have hmlt : r < m n - K n := by
        have : (r : ℝ) < Nr := by nlinarith
        rw [hNrdef] at this
        exact_mod_cast this
      by_contra hl
      have hl' : l = 0 := by omega
      rw [hl'] at hlm
      have hsum := hlm.2.1
      have hnn := hx.2.2 r (by rw [hxlen]; exact hmlt)
      simp only [List.take_zero, List.sum_nil, zero_sub] at hsum
      omega
  obtain ⟨i, j, hmem, hi, hj⟩ := dotted_of_levelSuccessor (P n) hl0 hl2m (hlenE ▸ hlN) hlm
  refine ⟨(labelTime j, labelTime i), hmem, ?_⟩
  have hnr : (0 : ℝ) < m n := by exact_mod_cast hn1
  have hnNK : (m n : ℝ) = Nr + K n := by
    rw [hNrdef, Nat.cast_sub hKn.le]
    ring
  have hlab (k : Fin (m n)) : (labelTime k : ℝ) = ((k.1 : ℝ) + 1) / m n := by
    change ((k.1 + 1 : ℕ) : ℝ) / (m n : ℝ) = _
    push_cast
    rfl
  set ℓ := blackCornersRightOf (blackCornerDualTreeEquiv (m n) (P n)).1
    (evenDepthAddresses (blackCornerDualTreeEquiv (m n) (P n)).1)[l] with hℓdef
  have hi' : ((i.1 : ℝ) + 1) + (ℓ : ℝ) = l +
      ((((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1.take l).sum : ℕ) : ℝ) := by
    exact_mod_cast hi
  have hj' : ((j.1 : ℝ) + 1) + ((ℓ : ℝ) + 1) = r +
      ((((parityDegrees (blackCornerDualTreeEquiv (m n) (P n)).1).1.take r).sum : ℕ) : ℝ) := by
    have h2 := congrArg (Nat.cast (R := ℝ)) hj
    simp only [Nat.cast_add, Nat.cast_ofNat] at h2
    linarith
  have hℓn : (ℓ : ℝ) ≤ ε' * m n := hℓ l hl0 (hlenE ▸ hlN)
  have hsa : |(s : ℝ) - a| < ε' := by
    have := hsw a ⟨le_rfl, hab⟩
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have hsb : |(s : ℝ) - b| < ε' := by
    have := hsw b ⟨hab, le_rfl⟩
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have htc : |(t : ℝ) - c| < ε' := by
    have := htw c ⟨le_rfl, hcd⟩
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have htd' : |(t : ℝ) - d| < ε' := by
    have := htw d ⟨hcd, le_rfl⟩
    rwa [Subtype.dist_eq, Real.dist_eq] at this
  have hdi := label_close hNr hnr hnNK hi' hal' hlb' hsa hsb (hH l hlN.le)
    (Nat.cast_nonneg _) hℓn
  have hdj := label_close hNr hnr hnNK hj' hcm' hmd' htc htd'
    ((hH r hmN).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    (by linarith)
  have h1N : 1 / Nr ≤ ε' := by
    rw [div_le_iff₀ hNr]
    rw [div_le_iff₀ hε'0] at hNε
    linarith
  have h1n : 1 / (m n : ℝ) ≤ ε' := by
    rw [div_le_iff₀ hnr]
    rw [div_le_iff₀ hε'0] at hnε
    linarith
  have hA1 : 2 * (ε' * m n) / m n = 2 * ε' := by field_simp
  have hA2 : 2 * (ε' * m n + 1) / m n = 2 * ε' + 2 * (1 / (m n : ℝ)) := by field_simp
  rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hlab, hlab]
  apply max_lt
  · rw [hA2] at hdj
    linarith
  · rw [hA1] at hdi
    linarith

/-- The source-C1 deterministic criterion along an arbitrary index `n`, for partitions of sizes
`m n → ∞`, with the dotted relation's body. -/
theorem tendsto_dotted_of_C1_reindexed (hm : Tendsto m atTop atTop)
    (P : ∀ n, NonCrossingPartition (m n))
    (hP : ∀ n, blockCount (P n) = m n - K n) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / m n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv (m n) (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv (m n) (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv (m n) (P n)).1 : ℝ) /
        (m n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => codedCompactsOfRelation (AuxSpanning.dottedRel (P n))) atTop
      (𝓝 (continuousCompacts f)) := by
  have hpos : ∀ t, 0 ≤ f t := by
    let B : ℕ → ℝ := fun n => if 0 < D n then D n else 1
    have hB : ∀ n, 0 < B n := fun n => by
      by_cases h : 0 < D n
      · simp only [B, h, ↓reduceIte]
      · simp only [B, h, ↓reduceIte]
        exact zero_lt_one
    have hwalk : Tendsto
        (fun n => stepPath (blackIncrements (blackCornerDualTreeEquiv (m n) (P n)).1) (B n))
        atTop (𝓝 (ofContinuous (T := 1) f)) := by
      refine hD1.congr' ?_
      filter_upwards [hD.eventually_gt_atTop 0] with n hn
      simp only [B, hn, ↓reduceIte]
      rfl
    exact (ConditionedDissection.continuous_excursion_endpoints
      (fun n => AuxCoding.isTreeExcursion_blackIncrements_aux _) hB hwalk).2.2
  rw [← codedCompacts_revRel hf0 hf1 hpos hf]
  apply tendsto_codedCompactsOfRelation_of_maximal _ _
    (approximates_revRel K m hm P hP hγ0 hγ1 hlin hf0 hf1 hpos hf D hD hD1 hD2) ?_
    (maximal_revRel hf0 hf1 hpos hf)
  intro n p hp q hq
  obtain ⟨i, -, rfl⟩ := hp
  obtain ⟨j, -, rfl⟩ := hq
  exact nonCrossingFamily_finiteChordRelation (P n) _ ⟨i, rfl⟩ _ ⟨j, rfl⟩

/-- The source-C1 deterministic criterion, with the dotted relation's body: the case `m = id` of
`tendsto_dotted_of_C1_reindexed`. -/
theorem tendsto_dotted_of_C1 (P : ∀ n, NonCrossingPartition n)
    (hP : ∀ n, blockCount (P n) = n - K n) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => codedCompactsOfRelation (AuxSpanning.dottedRel (P n))) atTop
      (𝓝 (continuousCompacts f)) :=
  tendsto_dotted_of_C1_reindexed K (fun n => n) tendsto_id P hP hγ0 hγ1 hlin f hf0 hf1 hf D hD
    hD1 hD2

end Sequence

end

end BGW.Laminations.LongCycleFactorization.AuxCriterion
