/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.NonCrossing.LongCycleFactorization
public import BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
public import BGW.Laminations.BrownianWalkApproximation
public import BGW.Laminations.Continuous
public import BGW.Laminations.Finite
import BGW.Laminations.FactorizationBrownianReductionsAuxBoundary
import BGW.Laminations.FactorizationBrownianReductionsAuxClock
import BGW.Laminations.FactorizationBrownianReductionsAuxComplement
import BGW.Laminations.FactorizationBrownianReductionsAuxCorners
import BGW.Laminations.FactorizationBrownianReductionsAuxCriterion
import BGW.Laminations.FactorizationBrownianReductionsAuxPrefixChords
import BGW.Laminations.FactorizationBrownianReductionsAuxLaw

/-!
# Brownian regime of [FerayKortchemski2018]: deterministic criterion and reductions

Hausdorff convergence of the dotted prefix partition of a minimal factorization of the long cycle
to the lamination coded by a continuous excursion, under the deterministic conditions D0--D2 on
the dual tree of [FerayKortchemski2018]. D2 is required only at positive density. The module
also contains the two
reductions: from the dotted partition to the factorization chords, and from the index `K` to its
complement `n - K - 1`.

## Encodings and conventions

* Labels are `Fin n`. Zero-based label `i` is paper label `i + 1`, drawn at
  `labelTime i = (i + 1) / n` and angle `-2π(i + 1) / n`. Paper label `n` is at time one, which
  is the time-zero boundary point.
* **Two finite realizations.** The vertex-augmented compact `finiteCompacts P` contains every
  labelled vertex: every label, including a singleton block, contributes the chord from itself to
  its cyclic block successor. The dotted compact `dottedCompacts P` uses only labels in blocks
  with at least two elements. Both use `codedCompactsOfRelation`, whose degenerate chord at time
  zero is a fallback point of the dotted compact when paper label `n` is a singleton block. This
  point lies on the circle and hence in every limit `continuousCompacts f` considered here, so no
  Hausdorff limit changes.
* `T_n = (blackCornerDualTreeEquiv n P).1` is the black-corner dual tree, with black (even-depth)
  vertices counted by `blockCount P` and white vertices by the Kreweras complement. Black vertices
  are listed by `evenDepthAddresses`, in depth-first order.
* `(parityDegrees t).1` is `(H_1, …, H_m)`: `H_i` is the number of white children of the `i`th
  black vertex. The word `blackIncrements t` has letters `B_i - 1`, where `B_i` counts black
  grandchildren of that vertex. Its prefix sums are the source's reduced black Łukasiewicz path;
  prefix sums of the hidden word give the white-child clock.
* D1 uses `blackResidualPath t (D n)`. The norming `D_n → ∞` is arbitrary. Since
  `continuousCompacts (c • f) = continuousCompacts f` for `c > 0`, convergence to `c • f` at any
  positive constant gives the same lamination.
* Corners: `contourBlackCorners t` is the contour after dropping its initial root visit, kept at even
  depth. Corner positions are zero-based labels. The source's first and last corners are
  `firstBlackCornerIndex t v + 1` and `lastBlackCornerIndex t v + 1`. For a black vertex `v`,
  `blackCornersRightOf t v` counts corners of strict black ancestors after its first corner.
* Kreweras complement uses `krewerasComplement`, the translation of `c σ⁻¹`. It is not
  involutive. The complement has the complementary block count and a uniformly close labelled
  compact; neither the law nor the compact is determined by block sizes alone. The complement
  index is `n - K - 1`.
* Source condition (C1) is `DistinctIntervalMinima (ofContinuous f)`, with interior candidates on
  every closed window. The stronger `DistinctLocalMinima` criteria are retained as convenience
  corollaries and remain the common support predicate in the excursion-law interface. The laws
  use the scoped Borel structure of the Hausdorff hyperspace.

## Hand checks

* On the path tree with four vertices, the hidden and reduced words are `[1,1]` and `[0,-1]`.
  Both four-vertex fork trees have hidden word `[2,0]` and reduced word `[0,-1]`. The corner
  identity at black index one gives respectively `0 + 1 + 1 = 1 + 1`, `0 + 1 + 2 = 1 + 2`, and
  `1 + 1 + 1 = 1 + 2`.
* For `P = {{0,1},{2}}` on three labels, the dotted relation is
  `{(1/3,2/3),(2/3,1/3)}`. For its complement `{{0},{1,2}}`, the non-final singleton label zero
  belongs to the vertex-augmented compact but not to the dotted compact. The time-one point in the
  first fixture is retained separately as the time-zero fallback example.
* Complement index: `n = 4`, `K = 1` gives `n - K - 1 = 2`, and conversely; `n = 3`, `K = 1`
  is self-complementary. At `n = 4`, prefix-swap atoms `(0,1)` and `(0,2)` have respective masses
  `3/16` and `2/16`.
* Scaling: `continuousCompacts (2 • f) = continuousCompacts f`.

## Sources

[FerayKortchemski2018]: the deterministic Brownian criterion, the factorization-chord and
Kreweras-complement reductions, the symmetry and block-label lemmas, the black and hidden coding
words, source condition (C1), adherence and isolated-chord conditions, and the complementary
branch of the main convergence argument.
-/

/-
Implementation notes for [FerayKortchemski2018], arXiv:1712.06542:
* The exact source-C1 criterion is proved by `AuxCriterion.tendsto_dotted_of_C1`. Its endpoint
  window argument replaces the former `(eq:adherence)` reduction. The stronger DLM forms derive
  C1 first, and positive vertical scaling preserves C1 and the coded compact. The reindexed
  version uses `AuxCriterion.tendsto_dotted_of_C1_reindexed`, sizes `m j → ∞`; the original
  theorem is its case `m = id`.
* Nonnegativity and the zero endpoints follow from D1, tree-excursion prefixes and eventual
  positivity of `D`; the explicit source-facing endpoint premises remain. No additional
  nonnegativity premise is needed in the deterministic criteria.
* D2 keeps the paper denominator `K`. The AuxClock comparison with the alternative `K + 1`
  normalization uses bounded real families and an error at most `1/K`, excluding the conditional
  complete lattice's unbounded-family junk value.
* `tendsto_factorizationCompacts_of_dottedCompacts` is the compacts-level proof of
  `lem:reduction_FtoK`: noncrossing limits, chord maximality, boundary approximation and window
  separation give the lower inclusion, and a compactness/subsequence argument gives closeness.
  The four conditions, including nonnegativity, stay bundled in `IsCodingExcursion`.
* The complement reduction uses the uniform Kreweras-complement estimate and index `n - K - 1`;
  the joint-law reduction composes the factorization and partition maps to the same diagonal
  limit. Both laws use the uniform minimal-factorization PMF. In particular,
  `exists_dist_finiteCompacts_krewerasComplement_le` uses the uniform explicit error
  `ε n = 2π/n`.
* The dual-count arguments use `blackCornerDualTreeEquiv_counts` with the length and sum lemmas, and the
  factorization nonemptiness witness uses `card_longCycleFactorization`.
* `_hsqrt` is retained only in `..._of_C1` and its reindexed version, each with its nolint.
  The deterministic argument uses only `K/n → γ < 1` and D2.

Examples are in `BGWTest/FactorizationBrownianReductionsNarrow.lean`. These statements do not cover an
eventual block-count variant, the `n = 0` zero-premise generalization, or a
circle-containment-only dotted-to-vertex variant.
-/


@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open BGW BGW.Combinatorics BGW.Skorokhod
open BGW.Combinatorics.NonCrossingPartition
open scoped BigOperators ENNReal NNReal Topology BGW.Laminations Pointwise

/-! ## Statements -/

namespace BGW.Laminations.LongCycleFactorization

open BGW.Laminations BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType
open scoped BGW.Combinatorics.NonCrossing

noncomputable section

/-! ### Scaling of the coded compact -/

/-- Interior local minima with distinct values are preserved by positive vertical rescaling.
-/
theorem distinctLocalMinima_smul_iff (f : C(unitInterval, ℝ)) {c : ℝ} (hc : 0 < c) :
    DistinctLocalMinima (c • f) ↔ DistinctLocalMinima f := by
  exact LongCycleFactorization.AuxBoundary.distinctLocalMinima_smul_iff_aux f hc

/-! ### Dotted and vertex-augmented compacts -/

/-- The dotted chord relation: each label of a block with at least two elements, paired with its
cyclic block successor. Singleton blocks contribute nothing. -/
def dottedChordRelation {n : ℕ} (P : NonCrossingPartition n) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ i : Fin n, 2 ≤ (P.1.part i).card ∧
    p = (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i))}

/-- The source's dotted compact `\dot P`, with the library's time-zero fallback point. -/
def dottedCompacts {n : ℕ} (P : NonCrossingPartition n) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (dottedChordRelation P)

/-- The dotted compact is its finite coded chord union; closure adds nothing. -/
theorem coe_dottedCompacts {n : ℕ} (P : NonCrossingPartition n) :
    (dottedCompacts P : Set ClosedDisk) = codedSet (dottedChordRelation P) := by
  change closure (codedSet (dottedChordRelation P)) = codedSet (dottedChordRelation P)
  apply IsClosed.closure_eq
  apply IsCompact.isClosed
  apply IsCompact.union (isCompact_chord 0 0)
  have hfin : (dottedChordRelation P).Finite := by
    apply Set.Finite.subset (Set.finite_range fun i : Fin n =>
      (labelTime i, labelTime (cyclicSuccessor (P.1.part i) i)))
    rintro p ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  exact hfin.isCompact_biUnion fun p _ => isCompact_chord p.1 p.2

/-- The vertex-augmented compact `finiteCompacts P` is the dotted chord union together with all
`n` boundary vertices. The positivity premise is retained for interface compatibility; the
equality also holds at `n = 0`. -/
@[nolint unusedArguments]
theorem coe_finiteCompacts_eq_union {n : ℕ} (_ : 0 < n) (P : NonCrossingPartition n) :
    (finiteCompacts P : Set ClosedDisk) =
      codedSet (dottedChordRelation P) ∪
        Set.range fun i : Fin n => boundaryPoint (labelTime i) := by
  rw [coe_finiteCompacts]
  have hset : codedSet (finiteChordRelation P) =
      codedSet (dottedChordRelation P) ∪
        Set.range fun i : Fin n => boundaryPoint (labelTime i) := by
    ext z
    constructor
    · intro hz
      rcases hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
        obtain ⟨hp, hz⟩ := Set.mem_iUnion.mp hz
        rcases hp with ⟨i, rfl⟩
        by_cases hi : 2 ≤ (P.1.part i).card
        · apply Or.inl
          apply Or.inr
          exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨i, hi, rfl⟩, hz⟩⟩
        · apply Or.inr
          have hcard : (P.1.part i).card ≤ 1 := by omega
          have hsi : cyclicSuccessor (P.1.part i) i = i :=
            Finset.card_le_one.mp hcard _ (cyclicSuccessor_mem
              ⟨i, P.1.mem_part (Finset.mem_univ i)⟩ i) _
              (P.1.mem_part (Finset.mem_univ i))
          change z ∈ chord (labelTime i) (labelTime (cyclicSuccessor (P.1.part i) i)) at hz
          rw [hsi] at hz
          have hz' : z = boundaryPoint (labelTime i) := by
            apply Subtype.ext
            simpa [chord] using hz
          exact ⟨i, hz'.symm⟩
    · intro hz
      rcases hz with hz | ⟨i, rfl⟩
      · rcases hz with hz | hz
        · exact Or.inl hz
        · apply Or.inr
          obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
          obtain ⟨⟨i, hi, rfl⟩, hz⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hz⟩⟩
      · apply Or.inr
        exact Set.mem_iUnion.mpr ⟨(labelTime i,
          labelTime (cyclicSuccessor (P.1.part i) i)),
          Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, left_mem_segment ℝ _ _⟩⟩
  exact hset

/-- The dotted compact is contained in the vertex-augmented compact. -/
theorem dottedCompacts_subset_finiteCompacts {n : ℕ} (P : NonCrossingPartition n) :
    (dottedCompacts P : Set ClosedDisk) ⊆ finiteCompacts P := by
  apply closure_minimal _ (finiteCompacts P).isCompact.isClosed
  intro z hz
  apply subset_closure
  rcases hz with hz | hz
  · exact Or.inl hz
  · apply Or.inr
    obtain ⟨p, hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨⟨i, _, rfl⟩, hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨⟨i, rfl⟩, hz⟩⟩

/-- The dotted compact is a geodesic lamination. -/
theorem isGeodesicLamination_dottedCompacts {n : ℕ} (P : NonCrossingPartition n) :
    IsGeodesicLamination (dottedCompacts P) := by
  apply isGeodesicLamination_codedCompactsOfRelation
  intro p hp q hq
  apply nonCrossingFamily_finiteChordRelation P
  · rcases hp with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩
  · rcases hq with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- If a compact contains the whole boundary circle, adding the vertices to the dotted compact
cannot increase the Hausdorff distance to it. -/
theorem dist_finiteCompacts_le_dist_dottedCompacts {n : ℕ} (P : NonCrossingPartition n)
    (L : NonemptyCompacts ClosedDisk) (hL : ∀ t, boundaryPoint t ∈ L) :
    dist (finiteCompacts P) L ≤ dist (dottedCompacts P) L := by
  by_cases hn : n = 0
  · subst n
    have heq : finiteCompacts P = dottedCompacts P := by
      apply NonemptyCompacts.ext
      rw [coe_finiteCompacts, coe_dottedCompacts]
      simp [codedSet, finiteChordRelation, dottedChordRelation]
    rw [heq]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [NonemptyCompacts.dist_eq, NonemptyCompacts.dist_eq]
    have hfin : Metric.hausdorffEDist (dottedCompacts P : Set ClosedDisk)
        (L : Set ClosedDisk) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (dottedCompacts P).nonempty L.nonempty
        (dottedCompacts P).isCompact.isBounded L.isCompact.isBounded
    apply Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg
    · intro x hx
      rw [coe_finiteCompacts_eq_union hnpos P] at hx
      rcases hx with hx | ⟨t, rfl⟩
      · rw [← coe_dottedCompacts P] at hx
        exact Metric.infDist_le_hausdorffDist_of_mem hx hfin
      · rw [Metric.infDist_zero_of_mem (hL (labelTime t))]
        exact Metric.hausdorffDist_nonneg
    · intro x hx
      calc
        Metric.infDist x (finiteCompacts P : Set ClosedDisk) ≤
            Metric.infDist x (dottedCompacts P : Set ClosedDisk) :=
          Metric.infDist_le_infDist_of_subset
            (dottedCompacts_subset_finiteCompacts P) (dottedCompacts P).nonempty
        _ ≤ Metric.hausdorffDist (dottedCompacts P : Set ClosedDisk) (L : Set ClosedDisk) := by
          rw [Metric.hausdorffDist_comm]
          exact Metric.infDist_le_hausdorffDist_of_mem hx (by
            rwa [Metric.hausdorffEDist_comm])

/-- Vertex-augmented compacts of a partition and of its Kreweras complement are uniformly close:
the source's `max_P d_H(\hat P, \hat{K(P)}) → 0`. -/
theorem exists_dist_finiteCompacts_krewerasComplement_le :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (P : NonCrossingPartition n),
        dist (finiteCompacts P) (finiteCompacts (krewerasComplement P)) ≤ ε n :=
  ⟨fun n => 2 * Real.pi / n, tendsto_const_div_atTop_nhds_zero_nat _,
    fun _ P => LongCycleFactorization.AuxComplement.dist_finiteCompacts_krewerasComplement_le_aux P⟩

/-- The chords `[a, b]` of the first `K` transpositions `(a b)` of the paper word. `K = 0` gives
the empty relation and `K` beyond the factorization length is saturated, not an error. -/
def factorizationChordRelation (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    Set (unitInterval × unitInterval) :=
  {p | ∃ a b : Fin n, a ≠ b ∧ Equiv.swap a b ∈ f.1.1.take K ∧
    p = (labelTime a, labelTime b)}

/-- The source's factorization chords, with the library's time-zero fallback point. An empty
prefix has the empty chord relation but the singleton compact at time zero. -/
def factorizationCompacts (n K : ℕ) (f : MinimalFactorization (finRotate n)) :
    NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (factorizationChordRelation n K f)

/-! ### Black coding of the [FerayKortchemski2018] dual tree -/

/-- Zero-based position of the first black corner of `v`. An absent address returns the corner-list
length, including at the root of the one-vertex tree. -/
def firstBlackCornerIndex (t : PlaneTree) (v : List ℕ) : ℕ :=
  (contourBlackCorners t).idxOf v

/-- Zero-based position of the last black corner of `v`. An absent address returns zero, including
at the root of the one-vertex tree. -/
def lastBlackCornerIndex (t : PlaneTree) (v : List ℕ) : ℕ :=
  (contourBlackCorners t).length - 1 - (contourBlackCorners t).reverse.idxOf v

/-- One reduced letter per black vertex. -/
theorem length_blackIncrements (t : PlaneTree) :
    (blackIncrements t).length = blackVertexCount t := by
  simp [blackIncrements, evenDepthAddresses, blackVertexCount,
    List.countP_eq_length_filter]

/-- One hidden letter per black vertex. -/
theorem length_parityDegrees_fst (t : PlaneTree) :
    (parityDegrees t).1.length = blackVertexCount t := by
  simpa only [blackVertexCount, List.countP_eq_length_filter] using
    (LongCycleFactorization.AuxLaw.parity_length_filter_vertices t).1.symm

/-- Every white vertex is a child of a black vertex. -/
theorem sum_parityDegrees_fst (t : PlaneTree) :
    (parityDegrees t).1.sum = whiteVertexCount t := by
  rw [(parityDegrees_sums t).1]
  simpa only [whiteVertexCount, List.countP_eq_length_filter] using
    (LongCycleFactorization.AuxLaw.parity_length_filter_vertices t).2.symm

/-- On the dual tree of a partition with `n - K` blocks there are `n - K` black vertices. -/
theorem length_blackIncrements_dualTree {n K : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) (hP : blockCount P = n - K) :
    (blackIncrements (blackCornerDualTreeEquiv n P).1).length = n - K := by
  rw [length_blackIncrements, (blackCornerDualTreeEquiv_counts hn P).1, hP]

/-- On the dual tree of a partition with `n - K` blocks there are `K + 1` white vertices. -/
theorem sum_parityDegrees_fst_dualTree {n K : ℕ} (hKn : K < n)
    (P : NonCrossingPartition n) (hP : blockCount P = n - K) :
    (parityDegrees (blackCornerDualTreeEquiv n P).1).1.sum = K + 1 := by
  rw [sum_parityDegrees_fst, (blackCornerDualTreeEquiv_counts (by omega) P).2]
  have hb := blockCount_krewerasComplement (show 1 ≤ n by omega) P
  change blockCount P + blockCount (krewerasComplement P) = n + 1 at hb
  omega

/-- Private identification of the supplier's clock error with the original dual-tree formula. -/
private theorem whiteChildPrefixClockError_eq_iSup_dualTree {n K : ℕ} (hn : 1 ≤ n)
    (P : NonCrossingPartition n) (hP : blockCount P = n - K) :
    whiteChildPrefixClockError (blackCornerDualTreeEquiv n P).1 K =
      ⨆ u : unitInterval,
        |(((((parityDegrees (blackCornerDualTreeEquiv n P).1).1.take
          ⌊((n - K : ℕ) : ℝ) * (u : ℝ)⌋₊).sum : ℕ) : ℝ) / (K : ℝ)) -
          (u : ℝ)| := by
  let t := (blackCornerDualTreeEquiv n P).1
  have hlen : (parityDegrees t).1.length = n - K := by
    rw [length_parityDegrees_fst, (blackCornerDualTreeEquiv_counts hn P).1, hP]
  exact LongCycleFactorization.AuxClock.whiteChildPrefixClockError_eq_parityDegrees t K (n - K) hlen

/-- A natural-word prefix sum is bounded by the total sum. -/
private theorem sum_take_le_sum (xs : List ℕ) (k : ℕ) : (xs.take k).sum ≤ xs.sum := by
  rw [← List.sum_take_add_sum_drop xs k]
  omega

/-- [FerayKortchemski2018, `lem:OnBlockLabels` (ii)], zero-based:
`x + 1 + ℓ = i + \bar H_i` for the `i`th black vertex, `0 < i`. -/
theorem firstBlackCornerIndex_add_right (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) :
    firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 +
        blackCornersRightOf t (evenDepthAddresses t)[i] =
      i + (((parityDegrees t).1.take i).sum) := by
  obtain ⟨s, A₀, B, -, hF, hR, hsum, -⟩ := LongCycleFactorization.AuxCorners.black_index_data t hi0 hi
  unfold firstBlackCornerIndex
  rw [hF, hR]
  exact hsum

/-- [FerayKortchemski2018, `lem:OnBlockLabels` (i)]: the last corner of a nonroot black vertex
follows its first corner by its number of strict descendants. -/
theorem lastBlackCornerIndex_eq (t : PlaneTree) {v : List ℕ}
    (hv : v ∈ evenDepthAddresses t) (hv0 : v ≠ []) {s : PlaneTree}
    (hs : t.fringe? v = some s) :
    lastBlackCornerIndex t v = firstBlackCornerIndex t v + (s.size - 1) := by
  obtain ⟨A₀, B, V, W, hF, hL, -⟩ := LongCycleFactorization.AuxCorners.black_split t hv hv0 hs
  unfold lastBlackCornerIndex firstBlackCornerIndex
  rw [hL, hF]

/-- [FerayKortchemski2018, `lem:OnBlockLabels` (iii)], zero-based first-corner bounds. -/
theorem firstBlackCornerIndex_bounds (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) :
    i ≤ firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ∧
      firstBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ≤
        i + whiteVertexCount t := by
  obtain ⟨s, A₀, B, -, hF, hR, hsum, hle⟩ := LongCycleFactorization.AuxCorners.black_index_data t hi0 hi
  have hW : ((parityDegrees t).1.take i).sum ≤ whiteVertexCount t := by
    rw [← sum_parityDegrees_fst]
    exact sum_take_le_sum _ _
  unfold firstBlackCornerIndex
  rw [hF]
  constructor <;> omega

/-- [FerayKortchemski2018, `lem:OnBlockLabels` (iii)], the companion last-corner bounds: `b` is
the number of black descendants of the indexed vertex and `W` the whole-tree white count. -/
theorem lastBlackCornerIndex_bounds (t : PlaneTree) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (evenDepthAddresses t).length) {s : PlaneTree}
    (hs : t.fringe? (evenDepthAddresses t)[i] = some s) :
    i + (blackVertexCount s - 1) ≤
        lastBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ∧
      lastBlackCornerIndex t (evenDepthAddresses t)[i] + 1 ≤
        i + (blackVertexCount s - 1) + 2 * whiteVertexCount t := by
  obtain ⟨s', A₀, B, hs', hF, hR, hsum, hle⟩ := LongCycleFactorization.AuxCorners.black_index_data t hi0 hi
  obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
  have hv : (evenDepthAddresses t)[i] ∈ evenDepthAddresses t := List.getElem_mem hi
  have hvE : ((evenDepthAddresses t)[i]).length % 2 = 0 := by
    simpa using (List.mem_filter.mp hv).2
  have hL := lastBlackCornerIndex_eq t hv (LongCycleFactorization.AuxCorners.evenDepth_ne_nil t hi0 hi) hs
  have hw := LongCycleFactorization.AuxCorners.whiteCount_fringe_le t hvE hs
  have hbw := LongCycleFactorization.AuxCorners.blackCount_add_whiteCount s'
  have hW : ((parityDegrees t).1.take i).sum ≤ whiteVertexCount t := by
    rw [← sum_parityDegrees_fst]
    exact sum_take_le_sum _ _
  have hpos := PlaneTree.size_pos s'
  rw [hL]
  unfold firstBlackCornerIndex
  rw [hF]
  constructor <;> omega

/-- Corner compatibility: the first and last corners of a nonroot black vertex with a child are
labels of one nonsingleton block, and their chord lies in the dotted compact. -/
theorem chord_firstLast_subset_dottedCompacts {n : ℕ} (P : NonCrossingPartition n)
    {v : List ℕ} (hv : v ∈ evenDepthAddresses (blackCornerDualTreeEquiv n P).1) (hv0 : v ≠ [])
    {s : PlaneTree} (hs : (blackCornerDualTreeEquiv n P).1.fringe? v = some s)
    (hs1 : 1 ≤ s.rootDegree) :
    ∃ i j : Fin n, i.1 = firstBlackCornerIndex (blackCornerDualTreeEquiv n P).1 v ∧
      j.1 = lastBlackCornerIndex (blackCornerDualTreeEquiv n P).1 v ∧
      j ∈ P.1.part i ∧ i ≠ j ∧
      chord (labelTime i) (labelTime j) ⊆ (dottedCompacts P : Set ClosedDisk) := by
  let T := blackCornerDualTreeEquiv n P
  let L := contourBlackCorners T.1
  have hvT : v ∈ evenDepthAddresses T.1 := hv
  have hvL : v ∈ L := LongCycleFactorization.AuxCoding.mem_contourBlackCorners_of_evenDepth hvT hv0
  have hlen : L.length = n := length_contourBlackCorners T
  let i : Fin n := ⟨L.idxOf v, by rw [← hlen]; exact List.idxOf_lt_length_of_mem hvL⟩
  have hiLt : L.idxOf v < L.length := List.idxOf_lt_length_of_mem hvL
  have hiv : contourBlackCorner T i = v := by
    change L[L.idxOf v] = v
    exact List.getElem_idxOf hiLt
  have hrev : L.reverse.idxOf v < L.reverse.length :=
    List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hvL)
  have hrevlen : L.reverse.length = n := by simp [hlen]
  let j : Fin n := ⟨lastBlackCornerIndex T.1 v, by
    change L.length - 1 - L.reverse.idxOf v < n
    rw [← hrevlen]
    omega⟩
  have hjv : contourBlackCorner T j = v := by
    change L[L.length - 1 - L.reverse.idxOf v] = v
    rw [← List.getElem_reverse hrev]
    exact List.getElem_idxOf hrev
  have hpart (a b : Fin n) : b ∈ P.1.part a ↔ contourBlackCorner T a = contourBlackCorner T b := by
    rw [← blackCornerPartitionOfTree_blackCornerDualTreeEquiv P]
    exact mem_blackCornerPartitionOfTree_part_iff T a b
  have hfirst (k : Fin n) (hk : contourBlackCorner T k = v) :
      firstBlackCornerIndex T.1 v ≤ k.1 := by
    change L.idxOf v ≤ k.1
    apply LongCycleFactorization.AuxCoding.idxOf_le_of_getElem L (by simpa only [hlen] using k.isLt)
    exact hk
  have hlast (k : Fin n) (hk : contourBlackCorner T k = v) :
      k.1 ≤ lastBlackCornerIndex T.1 v := by
    change k.1 ≤ L.length - 1 - L.reverse.idxOf v
    apply LongCycleFactorization.AuxCoding.getElem_le_last_occurrence L (by simpa only [hlen] using k.isLt)
    exact hk
  have hiVal : i.1 = firstBlackCornerIndex T.1 v := rfl
  have hjVal : j.1 = lastBlackCornerIndex T.1 v := rfl
  have hiMem : i ∈ P.1.part j := (hpart j i).mpr (hjv.trans hiv.symm)
  have hsucc : cyclicSuccessor (P.1.part j) j = i := by
    have hB : (P.1.part j).Nonempty := ⟨j, P.1.mem_part (Finset.mem_univ j)⟩
    have hnone : ¬((P.1.part j).filter (fun k => j < k)).Nonempty := by
      rintro ⟨k, hk⟩
      have hk' := Finset.mem_filter.mp hk
      have hkv : contourBlackCorner T k = v := ((hpart j k).mp hk'.1).symm.trans hjv
      exact (not_le_of_gt hk'.2) (hlast k hkv)
    rw [cyclicSuccessor_of_not_exists_gt hB hnone]
    apply le_antisymm
    · exact Finset.min'_le _ _ hiMem
    · apply Finset.le_min'
      intro k hk
      exact hfirst k (((hpart j k).mp hk).symm.trans hjv)
  have hsSize : 1 < s.size := by
    cases s with
    | node ts =>
      cases ts with
      | nil => simp [PlaneTree.rootDegree] at hs1
      | cons u ts =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons]
        have hu := PlaneTree.size_pos u
        omega
  have hne : i ≠ j := by
    intro h
    have hval : L.idxOf v = lastBlackCornerIndex T.1 v := congrArg Fin.val h
    rw [lastBlackCornerIndex_eq T.1 hvT hv0 hs] at hval
    change L.idxOf v = L.idxOf v + (s.size - 1) at hval
    omega
  obtain ⟨s', hs', hcard⟩ := (blackCornerDualTreeEquiv_degrees P).1 j (by rw [hjv]; exact hv0)
  rw [hjv] at hs'
  have hss : s' = s := Option.some.inj (hs'.symm.trans hs)
  subst s'
  have hcard2 : 2 ≤ (P.1.part j).card := by omega
  refine ⟨i, j, hiVal, hjVal, (hpart i j).mpr (hiv.trans hjv.symm), hne, ?_⟩
  rw [show chord (labelTime i) (labelTime j) = chord (labelTime j) (labelTime i) by
    unfold chord
    rw [segment_symm]]
  rw [coe_dottedCompacts]
  intro z hz
  change z ∈ chord 0 0 ∪ ⋃ p ∈ dottedChordRelation P, chord p.1 p.2
  apply Or.inr
  apply Set.mem_iUnion.mpr ⟨(labelTime j, labelTime i), ?_⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨j, hcard2, ?_⟩, hz⟩
  rw [hsucc]

/-! ### The deterministic criterion -/

/-- Distinct interior local minima imply the source's closed-window condition (C1). -/
private theorem distinctIntervalMinima_ofContinuous_of_distinctLocalMinima
    (f : C(unitInterval, ℝ)) (hf : DistinctLocalMinima f) :
    DistinctIntervalMinima (ofContinuous (T := 1) f) := by
  exact LongCycleFactorization.AuxBoundary.distinctIntervalMinima_ofContinuous_aux f hf

/-- [FerayKortchemski2018, `prop:cvLamDetermBrownien`]: under D0, D1 and, only at positive
 density, D2 with the paper denominator `K`, the dotted partitions converge to the coding of `f`.
This is the exact source-C1 interface. The zero endpoints are retained explicitly; D1,
tree-excursion prefixes and eventual positivity of `D` also derive them and nonnegativity.
The unused `_hsqrt` premise is retained: the deterministic argument uses only
`K/n → γ < 1` and D2. -/
@[nolint unusedArguments]
theorem tendsto_dottedCompacts_of_D0_D1_D2_of_C1
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (_hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (_ : f 0 = 0) (_ : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) := by
  exact LongCycleFactorization.AuxCriterion.tendsto_dotted_of_C1 K P hP hγ0 hγ1 hlin f (by assumption)
    (by assumption) hf D hD hD1 hD2

/-- [FerayKortchemski2018, `prop:cvLamDetermBrownien`], reindexed: the same criterion for
partitions of sizes `m j → ∞` along an arbitrary index `j`, with `K j`, `D j` and `P j` indexed by
`j`. It applies the criterion along subsequences; the case `m = id` is
`tendsto_dottedCompacts_of_D0_D1_D2_of_C1`. The unused `_hsqrt` premise is retained, as
in that theorem: the deterministic argument uses only `K j / m j → γ < 1` and D2. -/
@[nolint unusedArguments]
theorem tendsto_dottedCompacts_of_D0_D1_D2_of_C1_reindexed
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (K : ℕ → ℕ) (P : ∀ j, NonCrossingPartition (m j)) (hP : ∀ j, blockCount (P j) = m j - K j)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (_hsqrt : Tendsto (fun j => (K j : ℝ) / Real.sqrt (m j)) atTop atTop)
    (hlin : Tendsto (fun j => (K j : ℝ) / m j) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (_ : f 0 = 0) (_ : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun j => blackResidualPath (blackCornerDualTreeEquiv (m j) (P j)).1 (D j))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun j => whiteChildPrefixClockError (blackCornerDualTreeEquiv (m j) (P j)).1 (K j))
        atTop (𝓝 0) ∧
      Tendsto (fun j => (treeBlackRightCornerMax (blackCornerDualTreeEquiv (m j) (P j)).1 : ℝ) /
        (m j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => dottedCompacts (P j)) atTop (𝓝 (continuousCompacts f)) := by
  exact LongCycleFactorization.AuxCriterion.tendsto_dotted_of_C1_reindexed K m hm P hP hγ0 hγ1 hlin f
    (by assumption) (by assumption) hf D hD hD1 hD2

/-- Positive vertical rescaling preserves the source's closed-window condition (C1). -/
private theorem distinctIntervalMinima_smul_of_C1 (f : C(unitInterval, ℝ))
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f)) {c : ℝ} (hc : 0 < c) :
    DistinctIntervalMinima (ofContinuous (T := 1) (c • f)) := by
  have hinf (s t : unitInterval) :
      cadlagWindowInf (ofContinuous (T := 1) (c • f)) s t =
        c * cadlagWindowInf (ofContinuous (T := 1) f) s t := by
    let S : Set unitInterval := {u | (u : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ)}
    calc
      sInf ((ofContinuous (T := 1) (c • f)) '' S) =
          sInf (c • ((ofContinuous (T := 1) f) '' S)) := by
        apply congrArg sInf
        ext x
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨f u, ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, rfl⟩
      _ = c * sInf ((ofContinuous (T := 1) f) '' S) :=
        Real.sInf_smul_of_nonneg hc.le _
  intro s t hst r₁ r₂ hr₁ hv₁ hr₂ hv₂
  refine hf s t hst hr₁ ?_ hr₂ ?_
  · have hv := hv₁
    change c * f r₁ = cadlagWindowInf (ofContinuous (T := 1) (c • f)) s t at hv
    rw [hinf s t] at hv
    exact mul_left_cancel₀ hc.ne' hv
  · have hv := hv₂
    change c * f r₂ = cadlagWindowInf (ofContinuous (T := 1) (c • f)) s t at hv
    rw [hinf s t] at hv
    exact mul_left_cancel₀ hc.ne' hv

/-- Scale-free exact source-C1 form: D1 may converge to `c • f` for `c > 0`, while the compact
limit is the coding of `f`. The zero endpoints are retained explicitly; D1, tree-excursion
prefixes and eventual positivity of `D` also derive them and nonnegativity. -/
@[nolint unusedArguments]
theorem tendsto_dottedCompacts_of_D0_D1_D2_smul_of_C1
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (_ : f 0 = 0) (_ : f 1 = 0)
    (hf : DistinctIntervalMinima (ofContinuous (T := 1) f))
    {c : ℝ} (hc : 0 < c) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) (c • f))))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) := by
  have hf0 : f 0 = 0 := by assumption
  have hf1 : f 1 = 0 := by assumption
  have h := tendsto_dottedCompacts_of_D0_D1_D2_of_C1 K P hP hγ0 hγ1 hsqrt hlin
    (c • f) (by simp [hf0]) (by simp [hf1]) (distinctIntervalMinima_smul_of_C1 f hf hc)
    D hD hD1 hD2
  rwa [continuousCompacts_smul f hc] at h

/-- Stronger DLM convenience form of the deterministic criterion, proved as a corollary of the
source-C1 interface. The zero endpoints are retained explicitly; D1, tree-excursion prefixes
and eventual positivity of `D` also derive them and nonnegativity. -/
@[nolint unusedArguments]
theorem tendsto_dottedCompacts_of_D0_D1_D2
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (_ : f 0 = 0) (_ : f 1 = 0) (hf : DistinctLocalMinima f)
    (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) f)))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) := by
  exact tendsto_dottedCompacts_of_D0_D1_D2_of_C1 K P hP hγ0 hγ1 hsqrt hlin f
    (by assumption) (by assumption)
    (distinctIntervalMinima_ofContinuous_of_distinctLocalMinima f hf) D hD hD1 hD2

/-- Stronger DLM convenience form of the scale-free criterion, proved as a corollary of its
source-C1 counterpart. The zero endpoints are retained explicitly; D1, tree-excursion prefixes
and eventual positivity of `D` also derive them and nonnegativity. -/
@[nolint unusedArguments]
theorem tendsto_dottedCompacts_of_D0_D1_D2_smul
    (K : ℕ → ℕ) (P : ∀ n, NonCrossingPartition n) (hP : ∀ n, blockCount (P n) = n - K n)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun n => (K n : ℝ) / Real.sqrt n) atTop atTop)
    (hlin : Tendsto (fun n => (K n : ℝ) / n) atTop (𝓝 γ))
    (f : C(unitInterval, ℝ)) (_ : f 0 = 0) (_ : f 1 = 0) (hf : DistinctLocalMinima f)
    {c : ℝ} (hc : 0 < c) (D : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hD1 : Tendsto (fun n => blackResidualPath (blackCornerDualTreeEquiv n (P n)).1 (D n))
      atTop (𝓝 (ofContinuous (T := 1) (c • f))))
    (hD2 : 0 < γ →
      Tendsto (fun n => whiteChildPrefixClockError (blackCornerDualTreeEquiv n (P n)).1 (K n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => (treeBlackRightCornerMax (blackCornerDualTreeEquiv n (P n)).1 : ℝ) /
        (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => dottedCompacts (P n)) atTop (𝓝 (continuousCompacts f)) := by
  exact tendsto_dottedCompacts_of_D0_D1_D2_smul_of_C1 K P hP hγ0 hγ1 hsqrt hlin f
    (by assumption) (by assumption)
    (distinctIntervalMinima_ofContinuous_of_distinctLocalMinima f hf) hc D hD hD1 hD2

/-- A coding excursion: continuous, zero at both ends, nonnegative, distinct local minima. -/
def IsCodingExcursion (f : C(unitInterval, ℝ)) : Prop :=
  f 0 = 0 ∧ f 1 = 0 ∧ (∀ t, 0 ≤ f t) ∧ DistinctLocalMinima f

/-- [FerayKortchemski2018, `lem:reduction_FtoK`]: convergence of dotted prefix partitions to the
lamination of a coding excursion transfers to the factorization chords. All four path conditions
are bundled in `IsCodingExcursion`. Nonnegativity supplies `continuousCompacts_maximal`. -/
theorem tendsto_factorizationCompacts_of_dottedCompacts
    (K : ℕ → ℕ) (F : ∀ n, MinimalFactorization (finRotate n))
    (f : C(unitInterval, ℝ)) (hf : IsCodingExcursion f)
    (hP : Tendsto (fun n => dottedCompacts (prefixPartition n (K n) (F n))) atTop
      (𝓝 (continuousCompacts f))) :
    Tendsto (fun n => factorizationCompacts n (K n) (F n)) atTop
      (𝓝 (continuousCompacts f)) :=
  LongCycleFactorization.AuxFactorization.tendsto_fact_of_tendsto_dotted hf (fun n => n) K F hP

/-! ### Laws and reductions -/

/-- The uniform law on minimal factorizations of the long cycle, with the same unit-weight body
as `prefixPartitionLaw`. Nonemptiness follows inside the body from
`card_longCycleFactorization`; the unique factorization has unit mass at `n = 0, 1, 2`. -/
def uniformFactorizationPMF (n : ℕ) : PMF (MinimalFactorization (finRotate n)) := by
  classical
  have hcard :
      (0 : ℝ≥0) < (Fintype.card (MinimalFactorization (finRotate n)) : ℝ≥0) := by
    rw [card_longCycleFactorization]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _
  letI : Nonempty (MinimalFactorization (finRotate n)) :=
    Fintype.card_pos_iff.mp (by exact_mod_cast hcard)
  exact BGW.Probability.weightedFinitePMFNNReal
    (fun _ : MinimalFactorization (finRotate n) => 1)
    (by simpa using
      (Fintype.card_pos : 0 < Fintype.card (MinimalFactorization (finRotate n))))

/-- Every factorization has the same mass, the inverse of Dénes' count `n^(n-2)`. -/
theorem uniformFactorizationPMF_apply (n : ℕ) (g : MinimalFactorization (finRotate n)) :
    uniformFactorizationPMF n g = ((n : ℝ≥0∞) ^ (n - 2))⁻¹ := by
  classical
  simp [uniformFactorizationPMF, BGW.Probability.weightedFinitePMFNNReal,
    BGW.Probability.weightedFinitePMF_apply]
  exact_mod_cast (card_longCycleFactorization (n := n))

/-- The prefix law is the pushforward of the uniform factorization law. Here `K = 0` is the
empty prefix and `K` beyond the factorization length is saturated. -/
theorem prefixPartitionLaw_eq_map (n K : ℕ)
    (h : Nonempty (MinimalFactorization (finRotate n))) :
    prefixPartitionLaw n K h = (uniformFactorizationPMF n).map (prefixPartition n K) := by
  classical
  rw [prefixPartitionLaw, uniformFactorizationPMF]

/-- [FerayKortchemski2018, `lem:symmetry`]: the complement of the `K`-prefix partition has the
law of the `(n - K - 1)`-prefix partition. -/
theorem prefixPartitionLaw_map_krewerasComplement {n K : ℕ} (hKn : K < n)
    (h : Nonempty (MinimalFactorization (finRotate n))) :
    (prefixPartitionLaw n K h).map krewerasComplement = prefixPartitionLaw n (n - K - 1) h :=
  LongCycleFactorization.AuxComplement.prefixPartitionLaw_map_krewerasComplement_aux hKn h

/-- The law of the dotted compact of the `K`-prefix partition. `K = 0` is the empty prefix and
`K` beyond the factorization length is saturated, not an error. -/
def dottedPrefixLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨(((uniformFactorizationPMF n).map (prefixPartition n K)).map dottedCompacts).toMeasure,
    inferInstance⟩

/-- The law of the vertex-augmented compact of the `K`-prefix partition. `K = 0` is the empty
prefix and `K` beyond the factorization length is saturated, not an error. -/
def vertexAugmentedPrefixLaw (n K : ℕ) : ProbabilityMeasure (NonemptyCompacts ClosedDisk) :=
  ⟨(((uniformFactorizationPMF n).map (prefixPartition n K)).map finiteCompacts).toMeasure,
    inferInstance⟩

/-- The joint law of the factorization chords and the dotted prefix partition. Both coordinates
use the same saturated `K`-prefix of the same factorization; `K = 0` is the empty prefix. -/
def prefixChordsAndDottedPartitionLaw (n K : ℕ) :
    ProbabilityMeasure (NonemptyCompacts ClosedDisk × NonemptyCompacts ClosedDisk) :=
  ⟨((uniformFactorizationPMF n).map fun g =>
      (factorizationCompacts n K g, dottedCompacts (prefixPartition n K g))).toMeasure,
    inferInstance⟩

/-- [FerayKortchemski2018, `lem:reductionKn`]: convergence in law of the vertex-augmented
compacts at the complementary index `n - K - 1` gives the same limit at `K`. -/
theorem tendsto_vertexAugmentedPrefixLaw_of_complement (K : ℕ → ℕ)
    (hK : ∀ᶠ n in atTop, K n < n) (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (h : Tendsto (fun n => vertexAugmentedPrefixLaw n (n - K n - 1)) atTop (𝓝 μ)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 μ) := by
  have hlaw (n k : ℕ) : vertexAugmentedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (finiteCompacts ∘ prefixPartition n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map finiteCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (finiteCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  simp only [hlaw] at h ⊢
  refine LongCycleFactorization.AuxLaw.tendsto_pmfLaw_of_close _ (fun n => finiteCompacts ∘ krewerasComplement ∘
    prefixPartition n (K n)) _ μ (fun _ => 0) continuous_const (Eventually.of_forall fun _ => rfl)
    (fun n => 2 * Real.pi / n) (tendsto_const_div_atTop_nhds_zero_nat _) (fun n b => ?_) ?_
  · simpa using LongCycleFactorization.AuxComplement.dist_finiteCompacts_krewerasComplement_le_aux
      (prefixPartition n (K n) b)
  refine h.congr' ?_
  filter_upwards [hK] with n hn
  have hne : Nonempty (MinimalFactorization (finRotate n)) :=
    ⟨(uniformFactorizationPMF n).support_nonempty.some⟩
  have e1 : (uniformFactorizationPMF n).map (finiteCompacts ∘ prefixPartition n (n - K n - 1)) =
      (prefixPartitionLaw n (n - K n - 1) hne).map finiteCompacts := by
    rw [prefixPartitionLaw_eq_map, PMF.map_comp]
  have e2 : (uniformFactorizationPMF n).map
      (finiteCompacts ∘ krewerasComplement ∘ prefixPartition n (K n)) =
      ((prefixPartitionLaw n (K n) hne).map krewerasComplement).map finiteCompacts := by
    rw [prefixPartitionLaw_eq_map, PMF.map_comp, PMF.map_comp]
    rfl
  apply Subtype.ext
  change ((uniformFactorizationPMF n).map
      (finiteCompacts ∘ prefixPartition n (n - K n - 1))).toMeasure =
    ((uniformFactorizationPMF n).map
      (finiteCompacts ∘ krewerasComplement ∘ prefixPartition n (K n))).toMeasure
  rw [e1, e2, prefixPartitionLaw_map_krewerasComplement hn hne]

/-- Dotted convergence implies vertex-augmented convergence for a limit law carried by coding
excursions. Only almost-everywhere containment of the boundary circle is used in this direction;
the stronger common support predicate is retained for symmetry with the reverse and joint
reductions. -/
theorem tendsto_vertexAugmentedPrefixLaw_of_dottedPrefixLaw (K : ℕ → ℕ)
    (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => dottedPrefixLaw n (K n)) atTop (𝓝 μ)) :
    Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 μ) := by
  have hlawF (n k : ℕ) : vertexAugmentedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (finiteCompacts ∘ prefixPartition n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map finiteCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (finiteCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  have hlawD (n k : ℕ) : dottedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (dottedCompacts ∘ prefixPartition n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map dottedCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (dottedCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  let A : Set (NonemptyCompacts ClosedDisk) := {L | ∀ t, boundaryPoint t ∈ L}
  have hA : A.Nonempty := ⟨continuousCompacts 0, boundaryPoint_mem_continuousCompacts 0⟩
  simp only [hlawF, hlawD] at h ⊢
  refine LongCycleFactorization.AuxLaw.tendsto_pmfLaw_of_close _ _ _ μ (fun L => 2 * Metric.infDist L A)
    (continuous_const.mul (Metric.continuous_infDist_pt A)) ?_ (fun _ => 0) tendsto_const_nhds
    (fun n b => ?_) h
  · filter_upwards [hμ] with L ⟨f, _, hL⟩
    rw [Metric.infDist_zero_of_mem (hL ▸ boundaryPoint_mem_continuousCompacts f), mul_zero]
  simp only [Function.comp_apply, add_zero]
  have hle : dist (finiteCompacts (prefixPartition n (K n) b))
      (dottedCompacts (prefixPartition n (K n) b)) / 2 ≤
      Metric.infDist (dottedCompacts (prefixPartition n (K n) b)) A := by
    rw [Metric.le_infDist hA]
    intro L hL
    have h1 := dist_finiteCompacts_le_dist_dottedCompacts (prefixPartition n (K n) b) L hL
    have h2 := dist_triangle (finiteCompacts (prefixPartition n (K n) b)) L
      (dottedCompacts (prefixPartition n (K n) b))
    rw [dist_comm L] at h2
    linarith
  linarith

/-- Conversely, by adherence of nontrivial chords, vertex-augmented convergence to such a law
implies dotted convergence. -/
theorem tendsto_dottedPrefixLaw_of_vertexAugmentedPrefixLaw (K : ℕ → ℕ)
    (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => vertexAugmentedPrefixLaw n (K n)) atTop (𝓝 μ)) :
    Tendsto (fun n => dottedPrefixLaw n (K n)) atTop (𝓝 μ) := by
  have hlawF (n k : ℕ) : vertexAugmentedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (finiteCompacts ∘ prefixPartition n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map finiteCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (finiteCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  have hlawD (n k : ℕ) : dottedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (dottedCompacts ∘ prefixPartition n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map dottedCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (dottedCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  simp only [hlawF, hlawD] at h ⊢
  refine LongCycleFactorization.AuxLaw.tendsto_pmfLaw_of_open_close _ _ _ μ (fun η hη => ?_) h
  obtain ⟨U, hUo, hSU, hU⟩ := LongCycleFactorization.AuxBoundary.exists_open hη
  refine ⟨U, hUo, ?_, fun n b hb => hU _ _ (dottedCompacts_subset_finiteCompacts _)
    (fun x hx => ?_) hb⟩
  · filter_upwards [hμ] with L ⟨f, hf, hL⟩
    exact hL ▸ hSU f hf
  simp only [Function.comp_apply] at hx ⊢
  by_cases hn : n = 0
  · subst hn
    left
    rw [coe_finiteCompacts] at hx
    rw [coe_dottedCompacts]
    simpa [codedSet, finiteChordRelation, dottedChordRelation] using hx
  rw [coe_finiteCompacts_eq_union (Nat.pos_of_ne_zero hn)] at hx
  rcases hx with hx | ⟨i, rfl⟩
  · left
    rwa [coe_dottedCompacts]
  · exact Or.inr ⟨_, rfl⟩

/-- [FerayKortchemski2018, `thm:cvlam`], complementary branch: dotted convergence in law at
`n - K - 1` gives dotted convergence in law at `K`. -/
theorem tendsto_dottedPrefixLaw_of_complement (K : ℕ → ℕ) (hK : ∀ᶠ n in atTop, K n < n)
    (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => dottedPrefixLaw n (n - K n - 1)) atTop (𝓝 μ)) :
    Tendsto (fun n => dottedPrefixLaw n (K n)) atTop (𝓝 μ) := by
  apply tendsto_dottedPrefixLaw_of_vertexAugmentedPrefixLaw K μ hμ
  apply tendsto_vertexAugmentedPrefixLaw_of_complement K hK μ
  exact tendsto_vertexAugmentedPrefixLaw_of_dottedPrefixLaw
    (fun n => n - K n - 1) μ hμ h

/-- Joint reduction: dotted convergence in law to a law carried by coding-excursion laminations
gives joint convergence of the factorization and partition compacts to the diagonal. -/
theorem tendsto_prefixChordsAndDottedPartitionLaw_of_dottedPrefixLaw (K : ℕ → ℕ)
    (μ : ProbabilityMeasure (NonemptyCompacts ClosedDisk))
    (hμ : ∀ᵐ L ∂(μ : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f)
    (h : Tendsto (fun n => dottedPrefixLaw n (K n)) atTop (𝓝 μ)) :
    Tendsto (fun n => prefixChordsAndDottedPartitionLaw n (K n)) atTop
      (𝓝 (μ.map fun L => (L, L))) := by
  have hlaw (n k : ℕ) : dottedPrefixLaw n k = LongCycleFactorization.AuxLaw.pmfLaw
      (uniformFactorizationPMF n) (LongCycleFactorization.AuxFactorization.dottedC n k) := by
    apply Subtype.ext
    change (((uniformFactorizationPMF n).map (prefixPartition n k)).map dottedCompacts).toMeasure =
      ((uniformFactorizationPMF n).map (dottedCompacts ∘ prefixPartition n k)).toMeasure
    rw [PMF.map_comp]
  simp only [hlaw] at h
  exact LongCycleFactorization.AuxFactorization.tendsto_joint_of_dotted uniformFactorizationPMF K μ hμ h

end

end BGW.Laminations.LongCycleFactorization
