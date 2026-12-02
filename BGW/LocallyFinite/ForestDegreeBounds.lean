/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.BridgeStatistics
public import BGW.LocallyFinite.ForestWalkLaw
public import BGW.Probability.ForestMaximum
import BGW.Tree.MarkedCount

/-!
# Exact maximum-outdegree transport for finite ordered forests

A `PlaneForest` is a finite ordered list of finite plane trees. Its maximum outdegree
`forestMaxDegree` is `listMaxDegree` of the concatenated depth-first degree word, and the empty
forest has maximum `0`. For a weight `w : ℕ → ℝ≥0∞`, `forestMaxDegreeWeight w j n A`
sums the
product weights of exactly the ordered forests with `j` components and `n` vertices whose maximum
outdegree belongs to `A`. For `A = Set.univ` it is the existing `forestWeight w j n`.

Here `Measure.pi (fun _ : Fin n => μ)` is the law of the first `n` offspring counts (a
length-`n` word), and `countForestBridges j n` is its set of words of increment sum `-j`, that is,
of words satisfying `∑ i, ω i + j = n`. The multiplied identity
`natCast_mul_forestMaxDegreeWeight` states, for `1 ≤ j`,
`n * forestMaxDegreeWeight μ j n A = j * P(ω ∈ countForestBridges j n, max ω ∈ A)`.
It restricts the forest Kemperman identity `natCast_mul_forestWeight_eq_pi` to the
rotation-invariant maximum event. The quotient form `cond_forestMaxDegree_event` divides by
`forestWeight μ j n` and uses `ProbabilityTheory.cond` (notation `μ[|s]`) on the right. Both sides
follow their ordinary zero-mass conventions: when the size mass vanishes, so does the restricted
numerator, and both sides are zero. At `j = 1` the quotient recovers the one-tree law
`conditioned_maxDegree_event`. This is the identity (`eq:eg`) in the proof of
[Kortchemski2017], Theorem 4 (`thm:degree2`), stated for the finite ordered forest weights.

A maximum outdegree at most `k` means every increment is at most `k - 1`. For `1 ≤ k`, a maximum
of at least `k` means some increment is at least `k - 1`. The threshold statements use `Set.Iic`
and `Set.Ici`, so no natural subtraction occurs. On the unconditioned product law,
`listMaxDegree_ofFn_le_iff_mem_allBelow` and `le_listMaxDegree_ofFn_iff_mem_compl_allBelow`
identify these events with `allBelow n (k + 1)` and the complement of `allBelow n k`. Their masses
are therefore `(1 - μ[k+1,∞))^n` and `1 - (1 - μ[k,∞))^n` (`allBelow_mass`). These are the two
distinct tails of [Kortchemski2017], equations (`eq:bd1`) and (`eq:bd2`).
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open BGW.Probability BGW.Probability.WordStatistics
open scoped ENNReal BigOperators

private def maxDegreeBridgeWords (A : Set ℕ) (j n : ℕ) : Set (List ℤ) :=
  {x | x ∈ BGW.forestBridgeWords j n ∧ listMaxDegree (wordDegrees x) ∈ A}

private def maxDegreeCodes (A : Set ℕ) (j n : ℕ) : Set (List ℤ) :=
  {x | (BGW.IsForestCode j x ∧ x.length = n) ∧ listMaxDegree (wordDegrees x) ∈ A}

private theorem wordDegrees_rotate (x : List ℤ) (i : ℕ) :
    listMaxDegree (wordDegrees (x.rotate i)) = listMaxDegree (wordDegrees x) := by
  rw [wordDegrees, List.map_rotate]
  exact listMaxDegree_rotate _ _

private theorem wordDegrees_tree_increments (t : PlaneTree) :
    wordDegrees t.increments = t.degrees := by
  simp [wordDegrees, PlaneTree.increments, List.map_map, Function.comp_def]

private theorem wordDegrees_forest_increments (ts : PlaneForest) :
    wordDegrees (PlaneForest.increments ts) = ts.degrees := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      change wordDegrees (t.increments ++ PlaneForest.increments ts) = _
      simpa only [wordDegrees, List.map_append, PlaneForest.degrees_cons] using
        congrArg₂ (· ++ ·) (wordDegrees_tree_increments t) ih

private theorem rotate_mem_maxDegreeBridgeWords {A : Set ℕ} {x : List ℤ} {j n : ℕ}
    (hx : x ∈ maxDegreeBridgeWords A j n) (i : ℕ) :
    x.rotate i ∈ maxDegreeBridgeWords A j n := by
  obtain ⟨⟨hlen, hge, hsum⟩, hmax⟩ := hx
  refine ⟨⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha), ?_⟩, ?_⟩
  · rw [(List.rotate_perm x i).sum_eq]
    exact hsum
  · rwa [wordDegrees_rotate]

private theorem rotateRotateSelf {α : Type*} (l : List α) {a b : ℕ}
    (h : (a + b) % l.length = 0) : (l.rotate a).rotate b = l := by
  rw [List.rotate_rotate, ← List.rotate_mod, h, List.rotate_zero]

private theorem modComplementAdd {n i : ℕ} (hi : i < n) : ((n - i) % n + i) % n = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have h1 : (n - i) % n = n - i := Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - i + i = n by omega, Nat.mod_self]

private theorem tsum_indicator_const_ncard_local {S : Set ℕ} (hS : S.Finite) (c : ℝ≥0∞) :
    ∑' i, S.indicator (fun _ => c) i = (S.ncard : ℝ≥0∞) * c := by
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
      Set.indicator_of_notMem (fun h => hi (hS.mem_toFinset.mpr h)) _),
    Finset.sum_congr rfl (fun i hi => Set.indicator_of_mem (hS.mem_toFinset.mp hi) _),
    Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card S hS]

/-- The largest outdegree in a finite ordered forest: the list maximum of the concatenated
depth-first degree word, with value `0` on the empty forest. -/
def forestMaxDegree (ts : PlaneForest) : ℕ :=
  listMaxDegree ts.degrees

/-- The empty forest has maximum outdegree zero. -/
@[simp] theorem forestMaxDegree_nil : forestMaxDegree [] = 0 := by
  simp [forestMaxDegree, listMaxDegree]

/-- Adding a tree in front takes the maximum of its outdegree maximum and the rest. -/
@[simp] theorem forestMaxDegree_cons (t : PlaneTree) (ts : PlaneForest) :
    forestMaxDegree (t :: ts) = max (PlaneTree.maxDegree t) (forestMaxDegree ts) := by
  simp [forestMaxDegree, PlaneTree.maxDegree, listMaxDegree, Finset.sup_union]

/-- The maximum outdegree of a singleton forest is the existing tree maximum. This is not a simp
lemma: `forestMaxDegree_cons` and `forestMaxDegree_nil` already rewrite its left side. -/
theorem forestMaxDegree_singleton (t : PlaneTree) :
    forestMaxDegree [t] = PlaneTree.maxDegree t := by
  simp

/-- Forest concatenation takes the maximum of the two component maxima. -/
@[simp] theorem forestMaxDegree_append (ts ss : PlaneForest) :
    forestMaxDegree (ts ++ ss) = max (forestMaxDegree ts) (forestMaxDegree ss) := by
  simp [forestMaxDegree, PlaneForest.degrees_append, listMaxDegree, Finset.sup_union]

/-- Total product weight of the ordered forests with `j` components and `n` vertices whose
maximum outdegree lies in `A`. -/
noncomputable def forestMaxDegreeWeight (w : ℕ → ℝ≥0∞) (j n : ℕ) (A : Set ℕ) :
    ℝ≥0∞ :=
  ∑' ts : PlaneForest,
    Set.indicator {ss : PlaneForest | ss.length = j ∧ PlaneForest.size ss = n ∧
        forestMaxDegree ss ∈ A}
      (fun ss => (ss.map (PlaneTree.weight w)).prod) ts

/-- Without a constraint on the maximum, the restricted weight is the forest weight. -/
theorem forestMaxDegreeWeight_univ (w : ℕ → ℝ≥0∞) (j n : ℕ) :
    forestMaxDegreeWeight w j n Set.univ = forestWeight w j n := by
  unfold forestMaxDegreeWeight forestWeight
  apply tsum_congr
  intro ts
  by_cases h : ts.length = j ∧ PlaneForest.size ts = n <;> simp [Set.indicator, h]

/-- Restricting the maximum outdegree to `A` can only decrease the total forest weight. -/
theorem forestMaxDegreeWeight_le (w : ℕ → ℝ≥0∞) (j n : ℕ) (A : Set ℕ) :
    forestMaxDegreeWeight w j n A ≤ forestWeight w j n := by
  unfold forestMaxDegreeWeight forestWeight
  apply ENNReal.tsum_le_tsum
  intro ts
  by_cases h : ts.length = j ∧ PlaneForest.size ts = n ∧ forestMaxDegree ts ∈ A
  · simp [Set.indicator, h]
  · have hnot : ts ∉ {ss : PlaneForest | ss.length = j ∧ PlaneForest.size ss = n ∧
        forestMaxDegree ss ∈ A} := h
    rw [Set.indicator_of_notMem hnot]
    exact bot_le

private theorem forestMaxDegreeWeight_eq_tsum_codes (w : ℕ → ℝ≥0∞) {j : ℕ}
    (hj : 1 ≤ j) (n : ℕ) (A : Set ℕ) :
    forestMaxDegreeWeight w j n A =
      ∑' x : List ℤ, (maxDegreeCodes A j n).indicator (walkWeight w) x := by
  have hrange : Function.support ((maxDegreeCodes A j n).indicator (walkWeight w)) ⊆
      Set.range PlaneForest.increments := by
    intro x hx
    by_contra hr
    apply hx
    have hx' : x ∉ maxDegreeCodes A j n := by
      intro h
      obtain ⟨ts, ⟨-, hinc⟩, -⟩ :=
        (PlaneForest.isForestCode_iff_existsUnique hj x).mp h.1.1
      exact hr ⟨ts, hinc⟩
    exact Set.indicator_of_notMem hx' _
  unfold forestMaxDegreeWeight
  rw [← PlaneForest.increments_injective.tsum_eq hrange]
  refine tsum_congr fun ts => ?_
  by_cases h : ts.length = j ∧ PlaneForest.size ts = n ∧ forestMaxDegree ts ∈ A
  · have hmem : PlaneForest.increments ts ∈ maxDegreeCodes A j n := by
      refine ⟨?_, ?_⟩
      · refine ⟨(PlaneForest.isForestCode_iff_existsUnique hj _).mpr
            ⟨ts, ⟨h.1, rfl⟩, fun ts' hts' => PlaneForest.increments_injective hts'.2⟩, ?_⟩
        rw [PlaneForest.length_increments]
        exact h.2.1
      · rw [wordDegrees_forest_increments]
        exact h.2.2
    have hmax : ts ∈ {ss : PlaneForest | ss.length = j ∧ PlaneForest.size ss = n ∧
        forestMaxDegree ss ∈ A} := h
    rw [Set.indicator_of_mem hmax, Set.indicator_of_mem hmem,
      PlaneForest.walkWeight_increments]
  · have hmem : PlaneForest.increments ts ∉ maxDegreeCodes A j n := by
      rintro ⟨⟨hc, hl⟩, hm⟩
      obtain ⟨ts', ⟨hl', hinc⟩, -⟩ := (PlaneForest.isForestCode_iff_existsUnique hj _).mp hc
      have heq := PlaneForest.increments_injective hinc
      subst ts'
      apply h
      refine ⟨hl', ?_, ?_⟩
      · rwa [PlaneForest.length_increments] at hl
      · rw [wordDegrees_forest_increments] at hm
        exact hm
    have hmax : ts ∉ {ss : PlaneForest | ss.length = j ∧ PlaneForest.size ss = n ∧
        forestMaxDegree ss ∈ A} := h
    rw [Set.indicator_of_notMem hmax, Set.indicator_of_notMem hmem]

private theorem natCast_mul_maxDegreeBridgeWeight (w : ℕ → ℝ≥0∞) {j : ℕ}
    (hj : 1 ≤ j) (n : ℕ) (A : Set ℕ) :
    (n : ℝ≥0∞) * forestMaxDegreeWeight w j n A =
      (j : ℝ≥0∞) * ∑' x : List ℤ,
        (maxDegreeBridgeWords A j n).indicator (walkWeight w) x := by
  rw [forestMaxDegreeWeight_eq_tsum_codes w hj n A]
  let B := maxDegreeBridgeWords A j n
  let FC := maxDegreeCodes A j n
  let Q : Set (List ℤ × ℕ) :=
    {q | q.1 ∈ B ∧ q.2 < n ∧ IsForestCode j (q.1.rotate q.2)}
  have ha : ∑' q, Q.indicator (fun q => walkWeight w q.1) q =
      (j : ℝ≥0∞) * ∑' x, B.indicator (walkWeight w) x := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ B
    · have hS : ∀ i, Q.indicator (fun q => walkWeight w q.1) (x, i) =
          {i : ℕ | i < x.length ∧ IsForestCode j (x.rotate i)}.indicator
            (fun _ => walkWeight w x) i := by
        intro i
        by_cases hi : i < x.length ∧ IsForestCode j (x.rotate i)
        · rw [Set.indicator_of_mem (show (x, i) ∈ Q from
              ⟨hx, by rw [← hx.1.1]; exact hi.1, hi.2⟩),
            Set.indicator_of_mem (show i ∈ {i : ℕ | i < x.length ∧
              IsForestCode j (x.rotate i)} from hi)]
        · rw [Set.indicator_of_notMem (show (x, i) ∉ Q from fun h =>
              hi ⟨by rw [hx.1.1]; exact h.2.1, h.2.2⟩),
            Set.indicator_of_notMem (show i ∉ {i : ℕ | i < x.length ∧
              IsForestCode j (x.rotate i)} from hi)]
      simp_rw [hS]
      have hfin : {i : ℕ | i < x.length ∧ IsForestCode j (x.rotate i)}.Finite :=
        (Set.finite_Iio x.length).subset fun i hi => hi.1
      obtain ⟨⟨hlen, hge, hsum⟩, hmax⟩ := hx
      rw [tsum_indicator_const_ncard_local hfin,
        ncard_rotate_isForestCode hge hj hsum,
        Set.indicator_of_mem (show x ∈ B from ⟨⟨hlen, hge, hsum⟩, hmax⟩)]
    · have hzero : ∀ i : ℕ, Q.indicator (fun q => walkWeight w q.1) (x, i) = 0 :=
        fun i => Set.indicator_of_notMem (fun h => hx h.1) _
      simp [hzero, Set.indicator_of_notMem hx]
  have hb : ∑' q, Q.indicator (fun q => walkWeight w q.1) q =
      (n : ℝ≥0∞) * ∑' y, FC.indicator (walkWeight w) y := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    have hfib : ∀ i : ℕ, ∑' x, Q.indicator (fun q => walkWeight w q.1) (x, i) =
        if i < n then ∑' y, FC.indicator (walkWeight w) y else 0 := by
      intro i
      by_cases hi : i < n
      · rw [ite_eq_left hi]
        have hg : Function.Injective (fun y : List ℤ => y.rotate ((n - i) % n)) :=
          List.rotate_injective _
        have hrange : Function.support (fun x => Q.indicator (fun q => walkWeight w q.1)
            (x, i)) ⊆ Set.range (fun y : List ℤ => y.rotate ((n - i) % n)) := by
          intro x hx
          by_contra hr
          apply hx
          refine Set.indicator_of_notMem (fun hq => hr ⟨x.rotate i, ?_⟩) _
          have hlen : x.length = n := hq.1.1.1
          exact rotateRotateSelf x (by rw [hlen, add_comm]; exact modComplementAdd hi)
        rw [← hg.tsum_eq hrange]
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ FC
        · have hyFC : y ∈ FC := hy
          rcases hy with ⟨⟨hycode, hylen⟩, hymark⟩
          have hyB : y ∈ B := by
            exact ⟨⟨hylen, hycode.1, hycode.2.1⟩, hymark⟩
          have hmem : (y.rotate ((n - i) % n), i) ∈ Q := by
            refine ⟨?_, hi, ?_⟩
            · exact rotate_mem_maxDegreeBridgeWords hyB _
            · show IsForestCode j ((y.rotate ((n - i) % n)).rotate i)
              rw [rotateRotateSelf y (by rw [hylen]; exact modComplementAdd hi)]
              exact hycode
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hyFC]
          exact walkWeight_rotate w y _
        · have hmem : (y.rotate ((n - i) % n), i) ∉ Q := by
            rintro ⟨hB, -, hfc⟩
            have hlen : y.length = n := by simpa using hB.1.1
            apply hy
            refine ⟨⟨?_, hlen⟩, ?_⟩
            · have hrotate := rotateRotateSelf y (a := (n - i) % n) (b := i)
                (by rw [hlen]; exact modComplementAdd hi)
              rw [hrotate] at hfc
              exact hfc
            · simpa only [wordDegrees_rotate] using hB.2
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
      · rw [ite_eq_right hi]
        exact (tsum_congr fun x => Set.indicator_of_notMem (fun h => hi h.2.1) _).trans tsum_zero
    simp_rw [hfib]
    rw [tsum_eq_sum (s := Finset.range n) (fun i hi =>
        by rw [ite_eq_right (by simpa using hi)]),
      Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hb, ha]

/-- Multiplied forest Kemperman identity restricted to a maximum-outdegree event: `n` times the
restricted forest weight is `j` times the product mass of the length-`n` count words (on
`Fin n`) in `countForestBridges j n` whose maximum lies in `A`. The hypothesis `1 ≤ j` is the
domain of the forest cycle lemma; for `n < j` both sides vanish. -/
theorem natCast_mul_forestMaxDegreeWeight (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (A : Set ℕ) :
    (n : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ {d}) j n A =
      (j : ℝ≥0∞) * Measure.pi (fun _ : Fin n => μ)
        (countForestBridges j n ∩ {ω | listMaxDegree (List.ofFn ω) ∈ A}) := by
  rw [natCast_mul_maxDegreeBridgeWeight _ hj, pi_eq_tsum_indicator]
  have hrange : Function.support ((maxDegreeBridgeWords A j n).indicator
      (walkWeight fun d => μ {d})) ⊆ Set.range (stepWord (n := n)) := by
    intro x hx
    by_contra hr
    apply hx
    have hx' : x ∉ maxDegreeBridgeWords A j n := by
      intro h
      exact hr (BGW.exists_stepWord_eq_of_entries h.1.1 h.1.2.1)
    exact Set.indicator_of_notMem hx' _
  rw [← stepWord_injective.tsum_eq hrange]
  congr 1
  refine tsum_congr fun (ω : Fin n → ℕ) => ?_
  by_cases h : ω ∈ countForestBridges j n ∩ {ω | listMaxDegree (List.ofFn ω) ∈ A}
  · have hmem : stepWord ω ∈ maxDegreeBridgeWords A j n := by
      refine ⟨(stepWord_mem_forestBridgeWords_iff ω).mpr h.1, ?_⟩
      simpa [wordDegrees, stepWord, List.map_ofFn, Function.comp_def] using h.2
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h, walkWeight_stepWord]
  · have hmem : stepWord ω ∉ maxDegreeBridgeWords A j n := by
      intro hm
      apply h
      refine ⟨(stepWord_mem_forestBridgeWords_iff ω).mp hm.1, ?_⟩
      simpa [wordDegrees, stepWord, List.map_ofFn, Function.comp_def] using hm.2
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h]

/-- Exact forest maximum transport: the restricted forest weight divided by `forestWeight` is the
conditional probability, given `countForestBridges j n`, that the length-`n` count word has
maximum in `A`. If the size mass vanishes, both sides are zero. The hypothesis `1 ≤ j` is needed:
at `j = 0` and `n > 0` the left side is zero, while the bridge set has positive mass in general.
-/
theorem cond_forestMaxDegree_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (A : Set ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) j n A / forestWeight (fun d => μ {d}) j n =
      (Measure.pi (fun _ : Fin n => μ))[|countForestBridges j n]
        {ω | listMaxDegree (List.ofFn ω) ∈ A} := by
  let W := forestWeight (fun d => μ {d}) j n
  let WA := forestMaxDegreeWeight (fun d => μ {d}) j n A
  let B := countForestBridges j n
  let E : Set (Fin n → ℕ) := {ω | listMaxDegree (List.ofFn ω) ∈ A}
  let ν := Measure.pi (fun _ : Fin n => μ)
  have hfull : (n : ℝ≥0∞) * W = (j : ℝ≥0∞) * ν B :=
    natCast_mul_forestWeight_eq_pi μ hj n
  have hrestrict : (n : ℝ≥0∞) * WA = (j : ℝ≥0∞) * ν (B ∩ E) :=
    natCast_mul_forestMaxDegreeWeight μ hj n A
  rw [cond_apply (Set.to_countable B).measurableSet]
  by_cases hW : W = 0
  · have hWA : WA = 0 := le_zero_iff.mp ((forestMaxDegreeWeight_le _ j n A).trans_eq hW)
    have hn : n = 0 ∨ ν B = 0 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact Or.inl hn
      · right
        have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
        have hz : (j : ℝ≥0∞) * ν B = 0 := by rw [← hfull, hW, mul_zero]
        exact (mul_eq_zero.mp hz).resolve_left hj0
    have hB : ν B = 0 := by
      rcases hn with rfl | hB
      · simp [B, countForestBridges_eq_empty_of_lt (by omega : 0 < j)]
      · exact hB
    have hBE : ν (B ∩ E) = 0 := measure_mono_null Set.inter_subset_left hB
    change WA / W = (ν B)⁻¹ * ν (B ∩ E)
    simp [hWA, hW, hBE, hB]
  · have hn : 1 ≤ n := by
      by_contra hn
      have hn0 : n = 0 := by omega
      apply hW
      exact forestWeight_eq_zero_of_lt _ (by omega)
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hj0 : (j : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    have hB : ν B ≠ 0 := by
      intro hB
      rw [hB, mul_zero] at hfull
      exact (mul_ne_zero hn0 hW) hfull
    have hWtop : W ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.mul_top hn0] at hfull
      exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j) (measure_ne_top _ _)) hfull.symm
    rw [← ENNReal.div_eq_inv_mul]
    change WA / W = ν (B ∩ E) / ν B
    apply (ENNReal.div_eq_div_iff hB (measure_ne_top _ _) hW hWtop).2
    have hnj0 : (n : ℝ≥0∞) * j ≠ 0 := mul_ne_zero hn0 hj0
    have hnjtop : (n : ℝ≥0∞) * j ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top j)
    apply (ENNReal.mul_right_inj hnj0 hnjtop).mp
    calc
      ((n : ℝ≥0∞) * j) * (ν B * WA) =
          ((n : ℝ≥0∞) * WA) * ((j : ℝ≥0∞) * ν B) := by ring
      _ = ((j : ℝ≥0∞) * ν (B ∩ E)) * ((n : ℝ≥0∞) * W) := by rw [hrestrict, ← hfull]
      _ = ((n : ℝ≥0∞) * j) * (W * ν (B ∩ E)) := by ring

/-- At one component, the finite ordered forest ratio is the conditional law of the Bienaymé
tree given its size. -/
theorem cond_forestMaxDegree_event_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (A : Set ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) 1 n A / forestWeight (fun d => μ {d}) 1 n =
      (bienaymeLaw μ)[|sizeEvent n]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A}) := by
  rw [cond_forestMaxDegree_event μ (by omega) n A, countForestBridges_one,
    ← conditioned_maxDegree_event]

/-- Maximum outdegree at most `k`. On increments, this is the event that every increment is at
most `k - 1`. -/
theorem cond_forestMaxDegree_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {j : ℕ} (hj : 1 ≤ j) (n k : ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) j n (Set.Iic k) /
        forestWeight (fun d => μ {d}) j n =
      (Measure.pi (fun _ : Fin n => μ))[|countForestBridges j n]
        {ω | listMaxDegree (List.ofFn ω) ≤ k} := by
  exact cond_forestMaxDegree_event μ hj n (Set.Iic k)

/-- Maximum outdegree at least `k`. For `1 ≤ k`, on increments this is the event that some
increment is at least `k - 1`. -/
theorem cond_forestMaxDegree_ge (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {j : ℕ} (hj : 1 ≤ j) (n k : ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) j n (Set.Ici k) /
        forestWeight (fun d => μ {d}) j n =
      (Measure.pi (fun _ : Fin n => μ))[|countForestBridges j n]
        {ω | k ≤ listMaxDegree (List.ofFn ω)} := by
  exact cond_forestMaxDegree_event μ hj n (Set.Ici k)

/-- A count word has maximum at most `k` exactly when every count is below `k + 1`. Under the
product law, the event has mass `(1 - μ[k+1,∞))^n` by `allBelow_mass`. -/
theorem listMaxDegree_ofFn_le_iff_mem_allBelow {n : ℕ} (ω : Fin n → ℕ) (k : ℕ) :
    listMaxDegree (List.ofFn ω) ≤ k ↔ ω ∈ allBelow n (k + 1) := by
  rw [listMaxDegree_le_iff, mem_allBelow]
  constructor
  · intro h i
    have hi := h (ω i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    omega
  · intro h d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    have hi := h i
    omega

/-- For `1 ≤ k`, a count word has maximum at least `k` exactly when some count is at least `k`.
Under the product law, the event has mass `1 - (1 - μ[k,∞))^n`. The hypothesis is needed: the
empty word has maximum `0`, while the complement of `allBelow 0 0` is empty. -/
theorem le_listMaxDegree_ofFn_iff_mem_compl_allBelow {n : ℕ} (ω : Fin n → ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    k ≤ listMaxDegree (List.ofFn ω) ↔ ω ∈ (allBelow n k)ᶜ := by
  rw [mem_compl_allBelow]
  constructor
  · intro h
    by_contra hn
    have hmax : listMaxDegree (List.ofFn ω) ≤ k - 1 := by
      rw [listMaxDegree_le_iff]
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      have hi : ω i < k := by
        by_contra hki
        exact hn ⟨i, by omega⟩
      omega
    omega
  · rintro ⟨i, hi⟩
    exact hi.trans (le_listMaxDegree_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))

end BGW.LocallyFinite
