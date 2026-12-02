/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.MaximumDeletion

/-!
# Exact densities after deleting the first maximum

On bridge vectors, ordered residual increments have an explicit finite-product atom. With a
strict residual maximum there are `m + 1` insertions; with ties, positions at or before the first
residual occurrence give exactly `k + 1` insertions. The positioned strict-residual atom has one
preimage and factors through the uniform insertion-position law.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DeletedMaximumDensity.lean`.
`SubcriticalCauchy/DeletionPositionLawAux.lean`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

/-- Strict-maximum insertions are exactly the bridge preimages of a residual increment vector. -/
theorem deletedIncrements_succ_preimage {m : ℕ} (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j < r) (hrsum : r + ∑ j, z j = m) :
    BGW.countBridges (m + 1) ∩
        deletedIncrements (m + 1) ⁻¹' {fun j => (z j : ℤ) - 1} =
      Set.range (fun i : Fin (m + 1) => Fin.insertNth i r z) := by
  ext ω
  constructor
  · rintro ⟨hbridge, hdel⟩
    have hne : List.ofFn ω ≠ [] := by simp
    have hmax : listMaxDegree (List.ofFn ω) = r := by
      have hsum := sum_deleteMaxCounts hne
      rw [deleteMaxCounts_eq_ofFn_of_deletedIncrements ω z hdel] at hsum
      simp only [List.sum_ofFn] at hsum
      change (∑ i, ω i) + 1 = m + 1 at hbridge
      omega
    obtain ⟨i, hi⟩ := exists_insertNth_of_deletedIncrements ω z hdel
    refine ⟨i, ?_⟩
    rw [← hmax]
    exact hi.symm
  · rintro ⟨i, rfl⟩
    constructor
    · change (∑ j, Fin.insertNth i r z j) + 1 = m + 1
      rw [Fin.sum_insertNth]
      omega
    · exact deletedIncrements_insertNth i r z hr

private theorem listMaxDegree_insertNth_of_le {m : ℕ} (i : Fin (m + 1)) (r : ℕ)
    (z : Fin m → ℕ) (hr : ∀ j, z j ≤ r) :
    listMaxDegree (List.ofFn (Fin.insertNth i r z)) = r := by
  apply le_antisymm
  · apply listMaxDegree_le_of_forall
    intro d hd
    rw [ofFn_insertNth] at hd
    rcases List.eq_or_mem_of_mem_insertIdx hd with rfl | hd
    · exact le_rfl
    · obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hd
      exact hr j
  · apply Finset.le_sup (f := id)
    apply List.mem_toFinset.mpr
    rw [ofFn_insertNth]
    apply (List.mem_insertIdx (Nat.le_of_lt_succ
      (by simpa only [List.length_ofFn] using i.isLt))).mpr
    exact Or.inl rfl

private theorem idxOf_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ) :
    (List.ofFn (Fin.insertNth i r z)).idxOf r =
      min (i : ℕ) ((List.ofFn z).idxOf r) := by
  rw [ofFn_insertNth]
  induction m with
  | zero =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · obtain ⟨a, z, rfl⟩ := Fin.exists_cons z
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
          List.insertIdx_succ_cons]
        by_cases ha : a = r
        · subst a
          simp
        · rw [List.idxOf_cons_ne _ ha, List.idxOf_cons_ne _ ha, ih]
          omega

private theorem deleteMaxCounts_insertNth_of_le {m : ℕ} (i : Fin (m + 1)) (r : ℕ)
    (z : Fin m → ℕ) (hr : ∀ j, z j ≤ r) (hi : (i : ℕ) ≤ (List.ofFn z).idxOf r) :
    deleteMaxCounts (List.ofFn (Fin.insertNth i r z)) = List.ofFn z := by
  rw [deleteMaxCounts, listMaxDegree_insertNth_of_le i r z hr, ofFn_insertNth]
  induction m with
  | zero =>
      have hiz : i = 0 := Fin.eq_zero i
      subst i
      simp
  | succ m ih =>
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro _
        simp
      · intro hi
        obtain ⟨a, z, rfl⟩ := Fin.exists_cons z
        have ha : a ≠ r := by
          intro h
          have hi' := hi
          simp [h] at hi'
        have hj : (j : ℕ) ≤ (List.ofFn z).idxOf r := by
          simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
            List.idxOf_cons_ne _ ha] at hi
          exact Nat.le_of_succ_le_succ hi
        simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
        have hih := ih j z (fun k => hr k.succ) hj
        simpa [ha] using congrArg (List.cons a) hih

private theorem deletedIncrements_insertNth_of_le {m : ℕ} (i : Fin (m + 1)) (r : ℕ)
    (z : Fin m → ℕ) (hr : ∀ j, z j ≤ r) (hi : (i : ℕ) ≤ (List.ofFn z).idxOf r) :
    deletedIncrements (m + 1) (Fin.insertNth i r z) = fun j => (z j : ℤ) - 1 := by
  funext j
  simp only [deletedIncrements, deletedMaximumWord,
    deleteMaxCounts_insertNth_of_le i r z hr hi, List.map_ofFn]
  rw [List.getD_eq_getElem (l := List.ofFn ((fun d : ℕ => (d : ℤ) - 1) ∘ z))
    (n := (j : ℕ)) (d := 0) (by simp)]
  simp

/-- With tied residual entries bounded by `r`, deletion selects precisely insertion at or before
the first residual occurrence of `r`; these `k + 1` positioned insertions are distinct. -/
theorem deletedIncrements_succ_preimage_of_le {m : ℕ} (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j ≤ r) (hrsum : r + ∑ j, z j = m) :
    BGW.countBridges (m + 1) ∩
        deletedIncrements (m + 1) ⁻¹' {fun j => (z j : ℤ) - 1} =
      {ω | ∃ i : Fin (m + 1), (i : ℕ) ≤ (List.ofFn z).idxOf r ∧
        Fin.insertNth i r z = ω} ∧
    Set.InjOn (fun i : Fin (m + 1) => Fin.insertNth i r z)
      {i | (i : ℕ) ≤ (List.ofFn z).idxOf r} := by
  constructor
  · ext ω
    constructor
    · rintro ⟨hbridge, hdel⟩
      have hne : List.ofFn ω ≠ [] := by simp
      have hdelCounts : deleteMaxCounts (List.ofFn ω) = List.ofFn z :=
        deleteMaxCounts_eq_ofFn_of_deletedIncrements ω z hdel
      have hmax : listMaxDegree (List.ofFn ω) = r := by
        have hsum := sum_deleteMaxCounts hne
        rw [hdelCounts] at hsum
        simp only [List.sum_ofFn] at hsum
        change (∑ i, ω i) + 1 = m + 1 at hbridge
        omega
      obtain ⟨pre, post, hpre, hword, hdelete⟩ := deleteMaxCounts_first hne
      rw [hmax] at hpre hword
      have hresidual : pre ++ post = List.ofFn z := by
        rw [← hdelete, hdelCounts]
      have hlength : pre.length + 1 + post.length = m + 1 := by
        have h := congrArg List.length hword
        simp only [List.length_ofFn, List.length_append, List.length_cons] at h
        omega
      have hipos : pre.length < m + 1 := by omega
      let i : Fin (m + 1) := ⟨pre.length, hipos⟩
      refine ⟨i, ?_, ?_⟩
      · dsimp [i]
        rw [← hresidual, List.idxOf_append_of_notMem hpre]
        omega
      · apply List.ofFn_injective
        change List.ofFn (Fin.insertNth i r z) = List.ofFn ω
        rw [ofFn_insertNth]
        change (List.ofFn z).insertIdx pre.length r = List.ofFn ω
        rw [← hresidual, insertIdx_length_append]
        exact hword.symm
    · rintro ⟨i, hi, rfl⟩
      constructor
      · change (∑ j, Fin.insertNth i r z j) + 1 = m + 1
        rw [Fin.sum_insertNth]
        omega
      · exact deletedIncrements_insertNth_of_le i r z hr hi
  · intro i hi j hj hij
    apply Fin.ext
    have hidx := congrArg (fun ω : Fin (m + 1) → ℕ =>
      (List.ofFn ω).idxOf r) hij
    rw [idxOf_insertNth, idxOf_insertNth, min_eq_left hi, min_eq_left hj] at hidx
    exact hidx

/-- The exact ordered-residual atom for arbitrary missing strict maximum `r`, including `m = 0`.
The numerator factor `m + 1` is the exact insertion multiplicity. -/
theorem deletedIncrements_succ_law_atom_of_sum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j < r) (hrsum : r + ∑ j, z j = m) :
    ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1)))
        {fun i => (z i : ℤ) - 1} =
      ((m + 1 : ℕ) : ℝ≥0∞) * μ {r} * (∏ i, μ {z i}) /
        Measure.pi (fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)) := by
  have hpre := deletedIncrements_succ_preimage z r hr hrsum
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [bridgeCountsLaw, cond_apply (Set.to_countable (BGW.countBridges (m + 1))).measurableSet,
    hpre, BGW.pi_eq_tsum_indicator μ
      (Set.range (fun i : Fin (m + 1) => Fin.insertNth i r z))]
  have hinj := insertNth_injective_left_of_lt r z hr
  have hweight (i : Fin (m + 1)) :
      (∏ j, μ {Fin.insertNth (α := fun _ => ℕ) i r z j}) = μ {r} * ∏ j, μ {z j} := by
    rw [← Fin.prod_insertNth (M := ℝ≥0∞) i (μ {r}) (fun j => μ {z j})]
    apply Finset.prod_congr rfl
    intro j _
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp
  have hrange : Function.support
      (Set.indicator (Set.range (fun i : Fin (m + 1) => Fin.insertNth i r z))
        (fun ω => ∏ j, μ {ω j})) ⊆
      Set.range (fun i : Fin (m + 1) => Fin.insertNth i r z) := by
    intro ω hω
    by_contra hnot
    exact hω (Set.indicator_of_notMem hnot _)
  rw [← hinj.tsum_eq hrange]
  simp
  simp only [hweight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ENNReal.div_eq_inv_mul]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The exact ordered-residual atom with tied residual entries. Its multiplicity is one more than
the first residual index of `r`, or `m + 1` when `r` is absent. -/
theorem deletedIncrements_succ_law_atom_of_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j ≤ r) (hrsum : r + ∑ j, z j = m) :
    ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1)))
        {fun i => (z i : ℤ) - 1} =
      (((List.ofFn z).idxOf r + 1 : ℕ) : ℝ≥0∞) * μ {r} * (∏ i, μ {z i}) /
        Measure.pi (fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)) := by
  let k := (List.ofFn z).idxOf r
  let ι := {i : Fin (m + 1) // (i : ℕ) ≤ k}
  have hpre := deletedIncrements_succ_preimage_of_le z r hr hrsum
  have hset : {ω | ∃ i : Fin (m + 1), (i : ℕ) ≤ (List.ofFn z).idxOf r ∧
      Fin.insertNth i r z = ω} =
      Set.range (fun i : ι => Fin.insertNth (α := fun _ => ℕ) i.1 r z) := by
    ext ω
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, i.2, rfl⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [bridgeCountsLaw, cond_apply (Set.to_countable (BGW.countBridges (m + 1))).measurableSet,
    hpre.1, hset, BGW.pi_eq_tsum_indicator μ
      (Set.range (fun i : ι => Fin.insertNth (α := fun _ => ℕ) i.1 r z))]
  have hinj : Function.Injective
      (fun i : ι => Fin.insertNth (α := fun _ => ℕ) i.1 r z) := by
    intro i j hij
    apply Subtype.ext
    exact hpre.2 i.2 j.2 hij
  have hweight (i : ι) :
      (∏ j, μ {Fin.insertNth (α := fun _ => ℕ) i.1 r z j}) = μ {r} * ∏ j, μ {z j} := by
    rw [← Fin.prod_insertNth (M := ℝ≥0∞) i.1 (μ {r}) (fun j => μ {z j})]
    apply Finset.prod_congr rfl
    intro j _
    refine Fin.succAboveCases i.1 ?_ (fun l => ?_) j <;> simp
  have hrange : Function.support
      (Set.indicator (Set.range (fun i : ι => Fin.insertNth (α := fun _ => ℕ) i.1 r z))
        (fun ω => ∏ j, μ {ω j})) ⊆
      Set.range (fun i : ι => Fin.insertNth (α := fun _ => ℕ) i.1 r z) := by
    intro ω hω
    by_contra hnot
    exact hω (Set.indicator_of_notMem hnot _)
  rw [← hinj.tsum_eq hrange]
  simp
  have hk : k ≤ m := by
    by_cases hmem : r ∈ List.ofFn z
    · have hlt := List.idxOf_lt_length_iff.mpr hmem
      simp only [List.length_ofFn] at hlt
      exact Nat.le_of_lt hlt
    · simp [k, List.idxOf_of_notMem hmem]
  let e : Fin (k + 1) ≃ ι :=
    { toFun := fun j => ⟨Fin.castLE (by omega) j, Nat.le_of_lt_succ j.isLt⟩
      invFun := fun i => ⟨(i.1 : ℕ), Nat.lt_succ_iff.mpr i.2⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun i => Subtype.ext (Fin.ext rfl) }
  have hcard : Fintype.card ι = k + 1 := by
    simpa using (Fintype.card_congr e).symm
  simp only [hweight, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    ENNReal.div_eq_inv_mul]
  dsimp [k]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The size-`m + 1` ordered-residual density with missing count `m - ∑ i, z i`. The strict sum
hypothesis excludes the singleton boundary `m = 0`; use `deletedIncrements_succ_law_atom_of_sum`
or `deletedIncrements_succ_law_atom_of_le` for that boundary. -/
theorem deletedIncrements_succ_law_atom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (z : Fin m → ℕ) (hz : ∑ i, z i < m)
    (hmax : ∀ i, z i < m - ∑ i, z i) :
    ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1)))
        {fun i => (z i : ℤ) - 1} =
      ((m + 1 : ℕ) : ℝ≥0∞) * μ {m - ∑ i, z i} * (∏ i, μ {z i}) /
        Measure.pi (fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)) := by
  let r := m - ∑ i, z i
  have hrsum : r + ∑ i, z i = m := by
    dsimp [r]
    omega
  exact deletedIncrements_succ_law_atom_of_sum μ z r hmax hrsum

/-- The size-`n` ordered-residual density on strict-maximum residual vectors. The strict sum
hypothesis excludes `n = 1`; use `deletedIncrements_succ_law_atom_of_sum` or
`deletedIncrements_succ_law_atom_of_le` for the empty-residual boundary. -/
theorem deletedIncrements_law_atom (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (z : Fin (n - 1) → ℕ) (hz : ∑ i, z i < n - 1)
    (hmax : ∀ i, z i < n - 1 - ∑ i, z i) :
    ((bridgeCountsLaw μ n).map (deletedIncrements n))
        {fun i => (z i : ℤ) - 1} =
      (n : ℝ≥0∞) * μ {n - 1 - ∑ i, z i} * (∏ i, μ {z i}) /
        Measure.pi (fun _ : Fin n => μ) (BGW.countBridges n) := by
  cases n with
  | zero => simp at hz
  | succ m =>
      simp only [Nat.add_sub_cancel] at *
      exact deletedIncrements_succ_law_atom μ z hz hmax

/-- Strict-maximum insertion records its insertion position as the first maximum index. -/
theorem firstMaxIndex_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ)
    (hr : ∀ j, z j < r) :
    firstMaxIndex (List.ofFn (Fin.insertNth i r z)) = (i : ℕ) := by
  rw [firstMaxIndex, listMaxDegree_insertNth i r z hr, idxOf_insertNth]
  have hlt (j : Fin m) : z j ≠ r := ne_of_lt (hr j)
  have hnot : r ∉ List.ofFn z := by
    intro hmem
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    exact hlt j hj
  rw [List.idxOf_of_notMem hnot, List.length_ofFn]
  exact min_eq_left (Nat.le_of_lt_succ i.isLt)

/-- A positioned strict-maximum residual has exactly one bridge preimage. -/
theorem deletionWithPosition_succ_preimage {m : ℕ} (i : Fin (m + 1))
    (z : Fin m → ℕ) (r : ℕ) (hr : ∀ j, z j < r)
    (hrsum : r + ∑ j, z j = m) :
    BGW.countBridges (m + 1) ∩
        deletionWithPosition (m + 1) ⁻¹' {((i : ℕ), fun j => (z j : ℤ) - 1)} =
      {Fin.insertNth i r z} := by
  ext ω
  constructor
  · rintro ⟨hbridge, hpos⟩
    have hdel : deletedIncrements (m + 1) ω = fun j => (z j : ℤ) - 1 :=
      congrArg Prod.snd hpos
    have hpre := deletedIncrements_succ_preimage z r hr hrsum
    have hmem : ω ∈ Set.range (fun j : Fin (m + 1) => Fin.insertNth j r z) := by
      rw [← hpre]
      exact ⟨hbridge, hdel⟩
    obtain ⟨j, rfl⟩ := hmem
    have hij : j = i := by
      apply Fin.ext
      have hj := congrArg Prod.fst hpos
      change firstMaxIndex (List.ofFn (Fin.insertNth j r z)) = (i : ℕ) at hj
      rw [firstMaxIndex_insertNth j r z hr] at hj
      exact hj
    subst j
    simp
  · intro hω
    rw [Set.mem_singleton_iff] at hω
    subst ω
    have hpre := deletedIncrements_succ_preimage z r hr hrsum
    have hbasic : Fin.insertNth i r z ∈ BGW.countBridges (m + 1) ∩
        deletedIncrements (m + 1) ⁻¹' {fun j => (z j : ℤ) - 1} := by
      rw [hpre]
      exact ⟨i, rfl⟩
    refine ⟨hbasic.1, ?_⟩
    apply Prod.ext
    · exact firstMaxIndex_insertNth i r z hr
    · exact hbasic.2

/-- Each allowed insertion position has mass `1 / (m + 1)` under the uniform position law. -/
theorem uniformInsertionPosition_succ_atom {m : ℕ} (i : Fin (m + 1)) :
    uniformInsertionPosition (m + 1) {(i : ℕ)} = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [uniformInsertionPosition, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.dirac_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm (Fin.val_ne_iff.mpr hji)]
  · simp

/-- The uniform insertion law in positive length is a probability measure. This explicit theorem
is kept as the probability interface; consumers may instantiate it locally when needed. -/
theorem uniformInsertionPosition_succ_isProbability (m : ℕ) :
    IsProbabilityMeasure (uniformInsertionPosition (m + 1)) := by
  constructor
  simp only [uniformInsertionPosition, Measure.smul_apply, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel (a := ((m + 1 : ℕ) : ℝ≥0∞)) (by simp) (by simp)

/-- The exact joint atom of insertion position and ordered residual increments; its preimage
multiplicity is one and no independence or asymptotic claim is made. -/
theorem deletionWithPosition_succ_atom
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (i : Fin (m + 1)) (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j < r) (hsum : r + ∑ j, z j = m) :
    ((bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1)))
      {((i : ℕ), fun j => (z j : ℤ) - 1)} =
      μ {r} * (∏ j, μ {z j}) /
        (Measure.pi fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)) := by
  have hpre := deletionWithPosition_succ_preimage i z r hr hsum
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [bridgeCountsLaw, cond_apply (Set.to_countable (BGW.countBridges (m + 1))).measurableSet,
    hpre, BGW.pi_eq_tsum_indicator μ {Fin.insertNth i r z}]
  have hweight :
      (∏ j, μ {Fin.insertNth (α := fun _ => ℕ) i r z j}) = μ {r} * ∏ j, μ {z j} := by
    rw [← Fin.prod_insertNth (M := ℝ≥0∞) i (μ {r}) (fun j => μ {z j})]
    apply Finset.prod_congr rfl
    intro j _
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp
  simp [hweight, ENNReal.div_eq_inv_mul]

/-- Conditional on a strict ordered residual, the deleted maximum's position is uniform. -/
theorem deletionWithPosition_succ_atom_eq_uniform_mul_residual
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (i : Fin (m + 1)) (z : Fin m → ℕ) (r : ℕ)
    (hr : ∀ j, z j < r) (hsum : r + ∑ j, z j = m) :
    ((bridgeCountsLaw μ (m + 1)).map (deletionWithPosition (m + 1)))
      {((i : ℕ), fun j => (z j : ℤ) - 1)} =
      uniformInsertionPosition (m + 1) {(i : ℕ)} *
        ((bridgeCountsLaw μ (m + 1)).map (deletedIncrements (m + 1)))
          {fun j => (z j : ℤ) - 1} := by
  rw [deletionWithPosition_succ_atom μ i z r hr hsum,
    deletedIncrements_succ_law_atom_of_sum μ z r hr hsum,
    uniformInsertionPosition_succ_atom]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  calc
    (Measure.pi (fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)))⁻¹ *
        (μ {r} * ∏ j, μ {z j}) =
        (((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞)) *
          ((Measure.pi (fun _ : Fin (m + 1) => μ) (BGW.countBridges (m + 1)))⁻¹ *
            (μ {r} * ∏ j, μ {z j})) := by
      rw [ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ = _ := by ring

end

end BGW.LocallyFinite
