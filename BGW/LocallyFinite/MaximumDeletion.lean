/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis
public import BGW.Probability.WordStatistics.Insertion
public import BGW.Probability.WordStatistics.MaximumSwap
public import BGW.LocallyFinite.BridgeStatistics
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Vector.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Ordered residuals and deletion with position

The ordered residual increments are obtained by deleting the first maximum. A data-dependent
suffix rotation gives a bijection of fixed-length count vectors and preserves their conditioned
iid bridge law, including null conditioning. Consequently maximum-swap/drop and ordered deletion
have the same residual law on every event. The centered count vectors of a conditioned bridge
then carry the Armendáriz–Loulakis criterion: its whole-vector total-variation bound for the
swap-and-drop residual transfers to the ordered residual.
Provenance: donor `arXiv-2503.07530v2`.
Revision: `a406f0387164ec7ce22108a97aa634c129b6b8c8`.
Sources:
`SubcriticalCauchy/DeletedIncrements.lean`.
`SubcriticalCauchy/InsertionCombinatorics.lean`.
`SubcriticalCauchy/CyclicResidual.lean`.
`SubcriticalCauchy/MaximumSwapLaw.lean`.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open BGW.Probability.WordStatistics

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The `n - 1` ordered increments left after deleting the first maximum. The `getD` default zero
is only a totalization convention: it is unused for `n ≥ 1`, and at `n = 0` the residual domain is
empty. -/
def deletedIncrements (n : ℕ) (ω : Fin n → ℕ) : Fin (n - 1) → ℤ :=
  fun i => (deletedMaximumWord (List.ofFn ω)).getD i 0

/-- Zero-based index of the first maximal count. -/
def firstMaxIndex (ds : List ℕ) : ℕ :=
  ds.idxOf (listMaxDegree ds)

/-- The first-maximum position together with the ordered residual increments. -/
def deletionWithPosition (n : ℕ) (ω : Fin n → ℕ) : ℕ × (Fin (n - 1) → ℤ) :=
  (firstMaxIndex (List.ofFn ω), deletedIncrements n ω)

/-- The uniform law on `{0, …, n - 1}`, with zero measure at `n = 0`. -/
def uniformInsertionPosition (n : ℕ) : Measure ℕ :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (i : ℕ)

/-- First-maximum deletion of a strict-maximum insertion returns the residual increments. -/
theorem deletedIncrements_insertNth {m : ℕ} (i : Fin (m + 1)) (r : ℕ) (z : Fin m → ℕ)
    (hr : ∀ j, z j < r) :
    deletedIncrements (m + 1) (Fin.insertNth i r z) = fun j => (z j : ℤ) - 1 := by
  funext j
  have hj : (j : ℕ) < m := by simp
  simp only [deletedIncrements, deletedMaximumWord,
    deleteMaxCounts_insertNth i r z hr, List.map_ofFn]
  rw [List.getD_eq_getElem (l := List.ofFn ((fun d : ℕ => (d : ℤ) - 1) ∘ z))
    (n := (j : ℕ)) (d := 0) (by simp)]
  simp

/-- Every vector with a prescribed residual is insertion of its first maximum at some position. -/
theorem exists_insertNth_of_deletedIncrements {m : ℕ} (ω : Fin (m + 1) → ℕ) (z : Fin m → ℕ)
    (hres : deletedIncrements (m + 1) ω = fun j => (z j : ℤ) - 1) :
    ∃ i : Fin (m + 1), ω = Fin.insertNth i (listMaxDegree (List.ofFn ω)) z := by
  have hne : List.ofFn ω ≠ [] := by simp
  obtain ⟨pre, post, _, hword, hdelete⟩ := deleteMaxCounts_first hne
  have hlen : (deletedMaximumWord (List.ofFn ω)).length = m := by
    rw [length_deletedMaximumWord hne]
    simp
  have hdelList : deletedMaximumWord (List.ofFn ω) =
      List.ofFn (fun j => (z j : ℤ) - 1) := by
    apply List.ext_getElem (hlen.trans (by simp))
    intro k hk₁ hk₂
    have hk : k < m := hlen ▸ hk₁
    have h := congrFun hres ⟨k, hk⟩
    simpa only [deletedIncrements, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk₁,
      List.getD_eq_getElem _ _ hk₂, List.getElem_ofFn] using h
  have hinc : Function.Injective (fun d : ℕ => (d : ℤ) - 1) := by
    intro a b hab
    change (a : ℤ) - 1 = (b : ℤ) - 1 at hab
    omega
  have hmaps : (pre ++ post).map (fun d : ℕ => (d : ℤ) - 1) =
      (List.ofFn z).map (fun d : ℕ => (d : ℤ) - 1) := by
    calc
      _ = deletedMaximumWord (List.ofFn ω) := by rw [deletedMaximumWord, hdelete]
      _ = List.ofFn (fun j => (z j : ℤ) - 1) := hdelList
      _ = _ := by simp only [List.map_ofFn, Function.comp_def]
  have hresidual : pre ++ post = List.ofFn z := hinc.list_map hmaps
  have hlength : pre.length + 1 + post.length = m + 1 := by
    have h := congrArg List.length hword
    simp only [List.length_ofFn, List.length_append, List.length_cons] at h
    omega
  have hi : pre.length < m + 1 := by omega
  refine ⟨⟨pre.length, hi⟩, ?_⟩
  apply List.ofFn_injective
  rw [ofFn_insertNth, ← hresidual, insertIdx_length_append]
  exact hword

/-- Equality of residual increment vectors yields equality of the ordered deleted count lists. -/
theorem deleteMaxCounts_eq_ofFn_of_deletedIncrements {m : ℕ} (ω : Fin (m + 1) → ℕ)
    (z : Fin m → ℕ)
    (hres : deletedIncrements (m + 1) ω = fun j => (z j : ℤ) - 1) :
    deleteMaxCounts (List.ofFn ω) = List.ofFn z := by
  have hne : List.ofFn ω ≠ [] := by simp
  have hlen : (deletedMaximumWord (List.ofFn ω)).length = m := by
    rw [length_deletedMaximumWord hne]
    simp
  have hdelList : deletedMaximumWord (List.ofFn ω) =
      List.ofFn (fun j => (z j : ℤ) - 1) := by
    apply List.ext_getElem (hlen.trans (by simp))
    intro k hk₁ hk₂
    have hk : k < m := hlen ▸ hk₁
    have h := congrFun hres ⟨k, hk⟩
    simpa only [deletedIncrements, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk₁,
      List.getD_eq_getElem _ _ hk₂, List.getElem_ofFn] using h
  have hinc : Function.Injective (fun d : ℕ => (d : ℤ) - 1) := by
    intro a b hab
    change (a : ℤ) - 1 = (b : ℤ) - 1 at hab
    omega
  apply hinc.list_map
  calc
    _ = deletedMaximumWord (List.ofFn ω) := rfl
    _ = List.ofFn (fun j => (z j : ℤ) - 1) := hdelList
    _ = _ := by simp only [List.map_ofFn, Function.comp_def]

/-- Restrict the suffix-rotation equivalence to fixed-length vectors. -/
def vectorRotationEquiv (n : ℕ) : List.Vector ℕ n ≃ List.Vector ℕ n where
  toFun v := ⟨rotateAfterFirstMax v.1, (rotateAfterFirstMax_length v.1).trans v.2⟩
  invFun v := ⟨unrotateAfterFirstMax v.1, (unrotateAfterFirstMax_perm v.1).length_eq.trans v.2⟩
  left_inv v := Subtype.ext (unrotate_rotateAfterFirstMax v.1)
  right_inv v := Subtype.ext (rotate_unrotateAfterFirstMax v.1)

/-- The data-dependent suffix rotation as a bijection of finite count vectors. -/
def countRotationEquiv (n : ℕ) : (Fin n → ℕ) ≃ (Fin n → ℕ) :=
  (Equiv.vectorEquivFin ℕ n).symm.trans
    ((vectorRotationEquiv n).trans (Equiv.vectorEquivFin ℕ n))

/-- `List.ofFn` of a fixed-length vector is its underlying list. -/
theorem ofFn_vector_get {n : ℕ} (v : List.Vector ℕ n) :
    List.ofFn v.get = v.toList := by
  have h := congrArg List.Vector.toList (List.Vector.ofFn_get v)
  simpa only [List.Vector.toList_ofFn] using h

/-- The vector rotation computes suffix rotation after the first maximum. -/
theorem ofFn_countRotationEquiv {n : ℕ} (ω : Fin n → ℕ) :
    List.ofFn (countRotationEquiv n ω) = rotateAfterFirstMax (List.ofFn ω) := by
  change List.ofFn ((vectorRotationEquiv n (List.Vector.ofFn ω)).get) = _
  rw [ofFn_vector_get]
  change rotateAfterFirstMax (List.Vector.ofFn ω).toList = _
  rw [List.Vector.toList_ofFn]

/-- The vector rotation preserves the multiset of counts. -/
theorem countRotationEquiv_perm {n : ℕ} (ω : Fin n → ℕ) :
    (List.ofFn (countRotationEquiv n ω)).Perm (List.ofFn ω) := by
  rw [ofFn_countRotationEquiv]
  exact rotateAfterFirstMax_perm _

/-- The vector rotation preserves the sum of counts. -/
theorem countRotationEquiv_sum {n : ℕ} (ω : Fin n → ℕ) :
    (∑ i, countRotationEquiv n ω i) = ∑ i, ω i := by
  simpa only [List.sum_ofFn] using (countRotationEquiv_perm ω).sum_eq

/-- The vector rotation preserves every product count weight. -/
theorem countRotationEquiv_prod (μ : Measure ℕ) {n : ℕ} (ω : Fin n → ℕ) :
    (∏ i, μ {countRotationEquiv n ω i}) = ∏ i, μ {ω i} := by
  have h := ((countRotationEquiv_perm ω).map (fun k : ℕ => μ {k})).prod_eq
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_def] using h

/-- The vector rotation preserves membership in the bridge event. -/
theorem countRotationEquiv_mem_bridge {n : ℕ} (ω : Fin n → ℕ) :
    countRotationEquiv n ω ∈ BGW.countBridges n ↔ ω ∈ BGW.countBridges n := by
  change (∑ i, countRotationEquiv n ω i) + 1 = n ↔ (∑ i, ω i) + 1 = n
  rw [countRotationEquiv_sum]

/-- The actual iid count law conditioned to form a bridge, with zero null conditioning. -/
def bridgeCountsLaw (μ : Measure ℕ) (n : ℕ) : Measure (Fin n → ℕ) :=
  (Measure.pi fun _ : Fin n => μ)[|BGW.countBridges n]

/-- The data-dependent suffix rotation preserves each conditional bridge atom. -/
theorem bridgeCountsLaw_atom_rotation (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (ω : Fin n → ℕ) :
    bridgeCountsLaw μ n {countRotationEquiv n ω} = bridgeCountsLaw μ n {ω} := by
  unfold bridgeCountsLaw
  rw [cond_pi_countBridges_singleton, cond_pi_countBridges_singleton]
  by_cases hω : ω ∈ BGW.countBridges n
  · rw [Set.indicator_of_mem ((countRotationEquiv_mem_bridge ω).mpr hω),
      Set.indicator_of_mem hω, countRotationEquiv_prod]
  · rw [Set.indicator_of_notMem (fun h => hω ((countRotationEquiv_mem_bridge ω).mp h)),
      Set.indicator_of_notMem hω]

/-- The data-dependent suffix rotation preserves the actual conditional bridge law. -/
theorem bridgeCountsLaw_map_rotation (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (bridgeCountsLaw μ n).map (countRotationEquiv n) = bridgeCountsLaw μ n :=
  map_equiv_eq_of_atoms (countRotationEquiv n) _ (bridgeCountsLaw_atom_rotation μ)

/-- The data-dependent suffix rotation preserves every conditional bridge event mass. -/
theorem bridgeCountsLaw_rotation_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Set (Fin n → ℕ)) :
    bridgeCountsLaw μ n {ω | countRotationEquiv n ω ∈ A} = bridgeCountsLaw μ n A := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  calc
    _ = ((bridgeCountsLaw μ n).map (countRotationEquiv n)) A :=
      (Measure.map_apply (measurable_of_countable _) hA).symm
    _ = _ := congrArg (fun ν : Measure (Fin n → ℕ) => ν A) (bridgeCountsLaw_map_rotation μ n)

/-- Swap-drop and ordered first-maximum deletion have the same law on every residual event. -/
theorem swap_take_event_eq_delete_event (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) (Q : List ℕ → Prop) :
    bridgeCountsLaw μ n {ω | Q ((swapFirstMaxToLast (List.ofFn ω)).take (n - 1))} =
      bridgeCountsLaw μ n {ω | Q (deleteMaxCounts (List.ofFn ω))} := by
  let A : Set (Fin n → ℕ) := {ω | Q ((swapFirstMaxToLast (List.ofFn ω)).take (n - 1))}
  have hinv := bridgeCountsLaw_rotation_event μ n A
  have hpre : {ω : Fin n → ℕ | countRotationEquiv n ω ∈ A} =
      {ω | Q (deleteMaxCounts (List.ofFn ω))} := by
    ext ω
    change Q ((swapFirstMaxToLast (List.ofFn (countRotationEquiv n ω))).take (n - 1)) ↔ _
    rw [ofFn_countRotationEquiv]
    have hne : List.ofFn ω ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_ofFn, List.length_nil] at hlen
      exact hn hlen
    have hd : (swapFirstMaxToLast (rotateAfterFirstMax (List.ofFn ω))).take (n - 1) =
        deleteMaxCounts (List.ofFn ω) := by
      simpa only [List.length_ofFn] using take_swap_rotate_eq_delete hne
    rw [hd]
    rfl
  rw [hpre] at hinv
  exact hinv.symm

/-- The swap-drop and ordered-deletion pushforward measures on residual lists agree. The explicit
measurable-space parameter is retained so clients may use their chosen list structure; no local
instance is imposed by this interface. -/
theorem map_swap_take_eq_map_delete [MeasurableSpace (List ℕ)]
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0) :
    (bridgeCountsLaw μ n).map (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (n - 1)) =
      (bridgeCountsLaw μ n).map (fun ω => deleteMaxCounts (List.ofFn ω)) := by
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    Measure.map_apply (measurable_of_countable _) hA]
  exact swap_take_event_eq_delete_event μ hn (fun ds => ds ∈ A)

end

end BGW.LocallyFinite


namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
open BGW.Probability.WordStatistics
open BGW.Probability.OneLargeJump.ArmendarizLoulakis (alSwapDrop)

noncomputable section

/-- The real law of `ξ - 1 + γ`, with one real lattice unit and no criticality assumption. -/
def centeredIncrementLaw (μ : Measure ℕ) (γ : ℝ) : Measure ℝ :=
  μ.map (fun k : ℕ => (k : ℝ) - 1 + γ)

/-- Embed a count vector in real space by applying `k ↦ k - 1 + γ` coordinatewise. -/
def centeredCountVector (γ : ℝ) {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℝ :=
  fun i => (ω i : ℝ) - 1 + γ

private theorem map_centeredCountVector (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).map (centeredCountVector γ) =
      (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ) := by
  change (Measure.pi fun _ : Fin n => μ).map
    (fun x i => (x i : ℝ) - 1 + γ) = _
  simpa only [centeredIncrementLaw] using
    (Measure.pi_map_pi (μ := fun _ : Fin n => μ)
      (f := fun _ : Fin n => fun k : ℕ => (k : ℝ) - 1 + γ)
      (fun _ => (measurable_of_countable _).aemeasurable))

private theorem centered_window_preimage (γ : ℝ) (n : ℕ) :
    centeredCountVector γ ⁻¹'
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)} =
      BGW.countBridges n := by
  ext ω
  have hsum : (∑ i, centeredCountVector γ ω i) =
      (∑ i, ω i : ℕ) - n + γ * n := by
    simp only [centeredCountVector, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sum]
    ring
  change (∑ i, centeredCountVector γ ω i) ∈ Set.Ioc (γ * n - 2) (γ * n - 1) ↔
    (∑ i, ω i) + 1 = n
  rw [hsum]
  constructor
  · intro h
    have hlo : (n : ℝ) - 2 < (∑ i, ω i : ℕ) := by linarith [h.1]
    have hhi : (∑ i, ω i : ℕ) ≤ (n : ℝ) - 1 := by linarith [h.2]
    have hlo' : n < (∑ i, ω i) + 2 := by
      exact_mod_cast (show (n : ℝ) < (∑ i, ω i : ℕ) + 2 by linarith)
    have hhi' : (∑ i, ω i) + 1 ≤ n := by
      exact_mod_cast (show (∑ i, ω i : ℕ) + 1 ≤ (n : ℝ) by linarith)
    omega
  · intro h
    have heq : (∑ i, ω i : ℕ) + 1 = (n : ℝ) := by exact_mod_cast h
    constructor <;> linarith

private theorem cond_map_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) (f : α → β) (hf : Measurable f) (B : Set β) (hB : MeasurableSet B) :
    (P.map f)[|B] = (P[|f ⁻¹' B]).map f := by
  ext A hA
  rw [cond_apply hB, Measure.map_apply hf hA, cond_apply (hB.preimage hf),
    Measure.map_apply hf hB, Measure.map_apply hf (hB.inter hA), Set.preimage_inter]

/-- Conditioning the centered iid law on its exact bridge window is the pushforward of the
actual (possibly zero) bridge count law by `centeredCountVector γ`; both zero-conditioning
branches agree. -/
theorem conditioned_centeredCountLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ)[|
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)}] =
      (bridgeCountsLaw μ n).map (centeredCountVector γ) := by
  rw [← map_centeredCountVector μ γ n]
  let E : Set (Fin n → ℝ) := {y | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)}
  have hE : MeasurableSet E := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  change ((Measure.pi fun _ : Fin n => μ).map (centeredCountVector γ))[|E] = _
  rw [cond_map_preimage (Measure.pi fun _ : Fin n => μ) (centeredCountVector γ)
    (measurable_pi_iff.mpr fun i => (measurable_of_countable _).add_const _) E hE]
  change ((Measure.pi fun _ : Fin n => μ)[|
    centeredCountVector γ ⁻¹' {y : Fin n → ℝ |
      ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)}]).map (centeredCountVector γ) = _
  rw [centered_window_preimage]
  rfl


private theorem al_firstMaxIndex_centeredCountVector {m : ℕ} (γ : ℝ) (ω : Fin (m + 1) → ℕ) :
    BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
      (centeredCountVector γ ω) =
        ⟨BGW.LocallyFinite.firstMaxIndex (List.ofFn ω), by
          have hmem := listMaxDegree_mem (ds := List.ofFn ω) (by simp)
          simpa [BGW.LocallyFinite.firstMaxIndex] using List.idxOf_lt_length_of_mem hmem⟩ := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  have hMmem : M ∈ ds := listMaxDegree_mem hne
  have hk : ds.idxOf M < m + 1 := by simpa [ds] using List.idxOf_lt_length_of_mem hMmem
  let k : Fin (m + 1) := ⟨ds.idxOf M, hk⟩
  have hkM : ω k = M := by
    have hlen : ds.length = m + 1 := by
      dsimp [ds]
      exact List.length_ofFn
    have h := List.getElem_idxOf (xs := ds) (x := M) (hlen ▸ hk)
    simpa only [k, ds, List.getElem_ofFn] using h
  have hmax (j : Fin (m + 1)) : ω j ≤ M := by
    dsimp [M]
    apply Finset.le_sup (f := id)
    exact List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hbefore (j : Fin (m + 1)) (hjk : j < k) : ω j < M := by
    refine lt_of_le_of_ne (hmax j) ?_
    intro heq
    have htake : M ∈ ds.take k := by
      rw [List.mem_take_iff_getElem]
      refine ⟨j.val, ?_, ?_⟩
      · simp only [ds, List.length_ofFn]
        omega
      · simpa only [List.getElem_take, List.getElem_ofFn, ds] using heq
    have hlt := (List.mem_take_iff_idxOf_lt hMmem).mp htake
    exact (Nat.lt_irrefl k.val hlt)
  have hcmax (j : Fin (m + 1)) :
      centeredCountVector γ ω j ≤ centeredCountVector γ ω k := by
    have h : ω j ≤ ω k := hkM ▸ hmax j
    have hreal : (ω j : ℝ) ≤ (ω k : ℝ) := by exact_mod_cast h
    simp only [centeredCountVector]
    linarith
  have hcbefore (j : Fin (m + 1)) (hjk : j < k) :
      centeredCountVector γ ω j < centeredCountVector γ ω k := by
    have h : ω j < ω k := hkM ▸ hbefore j hjk
    have hreal : (ω j : ℝ) < (ω k : ℝ) := by exact_mod_cast h
    simp only [centeredCountVector]
    linarith
  change BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
    (centeredCountVector γ ω) = k
  unfold BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex
  rw [Finset.min'_eq_iff]
  constructor
  · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hcmax
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hkj
    exact (not_lt_of_ge (hj k)) (hcbefore j (lt_of_not_ge hkj))

private theorem getD_ofFn_apply {n : ℕ} (ω : Fin n → ℕ) (j : Fin n) :
    (List.ofFn ω).getD j 0 = ω j := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem getD_swapFirstMaxToLast {m : ℕ} (ω : Fin (m + 1) → ℕ) (i : Fin m) :
    ((swapFirstMaxToLast (List.ofFn ω)).take m).getD i 0 =
      ω (Equiv.swap
        ⟨BGW.LocallyFinite.firstMaxIndex (List.ofFn ω), by
          have hmem := listMaxDegree_mem (ds := List.ofFn ω) (by simp)
          simpa [BGW.LocallyFinite.firstMaxIndex] using List.idxOf_lt_length_of_mem hmem⟩
        (Fin.last m) i.castSucc) := by
  let ds := List.ofFn ω
  let M := listMaxDegree ds
  have hne : ds ≠ [] := by simp [ds]
  have hMmem : M ∈ ds := listMaxDegree_mem hne
  have hk : ds.idxOf M < m + 1 := by simpa [ds] using List.idxOf_lt_length_of_mem hMmem
  let k : Fin (m + 1) := ⟨ds.idxOf M, hk⟩
  change ((swapFirstMaxToLast ds).take m).getD i 0 =
    ω (Equiv.swap k (Fin.last m) i.castSucc)
  obtain ⟨pre, post, hpre, hds, -⟩ := deleteMaxCounts_first hne
  have hkpre : ds.idxOf M = pre.length := by
    rw [hds, List.idxOf_append_of_notMem hpre]
    simp
  have hlen : pre.length + 1 + post.length = m + 1 := by
    have h := congrArg List.length hds
    simp only [ds, List.length_ofFn, List.length_append, List.length_cons] at h
    omega
  cases hp : post.reverse with
  | nil =>
      have hp0 : post = [] := List.reverse_eq_nil_iff.mp hp
      subst post
      have hprelen : pre.length = m := by simpa using hlen
      have hklast : k = Fin.last m := by
        apply Fin.ext
        simp [k, hkpre, hprelen]
      have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
        rw [hklast]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i) (Fin.castSucc_ne_last i)
      have hres : (pre ++ swapHeadLast M []).take m = pre := by
        simp [swapHeadLast, hprelen]
      rw [swapFirstMaxToLast]
      change ((swapFirstLast M ds).take m).getD i 0 = _
      rw [hds, swapFirstLast_append _ hpre]
      change ((pre ++ swapHeadLast M []).take m).getD i 0 = _
      rw [hres]
      rw [hfix]
      calc
        pre.getD i 0 = ds.getD i 0 := by
          rw [hds, List.getD_append _ _ _ _ (by omega)]
        _ = ω i.castSucc := by simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc
  | cons z zs =>
      have hpost : post = zs.reverse ++ [z] := by
        simpa using congrArg List.reverse hp
      rw [hpost] at hds hlen
      let q := zs.reverse
      have hlenL : (pre ++ z :: q).length = m := by
        simp only [List.length_append, List.length_cons, List.length_nil, q,
          List.length_reverse] at hlen ⊢
        omega
      have hres : (pre ++ swapHeadLast M (q ++ [z])).take m = pre ++ z :: q := by
        simp only [swapHeadLast, List.reverse_append, List.reverse_singleton,
          List.reverse_reverse, List.singleton_append]
        rw [show pre ++ z :: (q ++ [M]) = (pre ++ z :: q) ++ [M] by
          simp only [List.append_assoc, List.cons_append]]
        rw [← hlenL, List.take_left]
      have hpreq : pre.length + 1 + q.length = m := by
        have h := hlenL
        simp only [List.length_append, List.length_cons] at h
        omega
      rw [swapFirstMaxToLast]
      change ((swapFirstLast M ds).take m).getD i 0 = _
      rw [hds, swapFirstLast_append _ hpre]
      change ((pre ++ swapHeadLast M (q ++ [z])).take m).getD i 0 = _
      rw [hres]
      rcases Nat.lt_trichotomy i pre.length with hi | hi | hi
      · have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, k, hkpre] at hv
            omega
          · exact Fin.castSucc_ne_last i
        rw [List.getD_append _ _ _ _ hi, hfix]
        calc
          pre.getD i 0 = ds.getD i 0 := by
            rw [hds, List.getD_append _ _ _ _ hi]
          _ = ω i.castSucc := by
            simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc
      · have hik : i.castSucc = k := by
          apply Fin.ext
          simp only [Fin.val_castSucc, k, hkpre, hi]
        have hzlast : ω (Fin.last m) = z := by
          have hzget : ds.getD m 0 = z := by
            rw [hds, List.getD_append_right _ _ _ _ (by omega)]
            have ht : m - pre.length = q.length + 1 := by omega
            rw [ht, List.getD_cons_succ, List.getD_append_right _ _ _ _ (le_refl _)]
            simp
          have hraw : ds.getD m 0 = ω (Fin.last m) := by
            simpa only [ds, Fin.val_last] using getD_ofFn_apply ω (Fin.last m)
          exact hraw.symm.trans hzget
        rw [List.getD_append_right _ _ _ _ (by omega), hik, Equiv.swap_apply_left]
        simp only [hi, Nat.sub_self, List.getD_cons_zero, hzlast]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show i - pre.length ≠ 0 by omega)
        have hfix : Equiv.swap k (Fin.last m) i.castSucc = i.castSucc := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, k, hkpre] at hv
            omega
          · exact Fin.castSucc_ne_last i
        rw [List.getD_append_right _ _ _ _ (by omega), ht, List.getD_cons_succ, hfix]
        calc
          q.getD t 0 = ds.getD i 0 := by
            rw [hds, List.getD_append_right _ _ _ _ (by omega)]
            have ht' : i - pre.length = t + 1 := by omega
            rw [ht', List.getD_cons_succ]
            rw [List.getD_append _ _ _ _ (show t < q.length by omega)]
          _ = ω i.castSucc := by
            simpa only [ds, Fin.val_castSucc] using getD_ofFn_apply ω i.castSucc

/-- The ordered integer increments after the maximum-swap-and-drop map. -/
private def swappedIncrements (n : ℕ) (ω : Fin n → ℕ) : Fin (n - 1) → ℤ :=
  fun i => (((swapFirstMaxToLast (List.ofFn ω)).take (n - 1)).getD i 0 : ℤ) - 1

/-- The coordinatewise embedding of integer increments into a real centered lattice. -/
private def integerCentering (γ : ℝ) {k : ℕ} (z : Fin k → ℤ) : Fin k → ℝ :=
  fun i => (z i : ℝ) + γ

private theorem measurableEmbedding_intCast_add (γ : ℝ) :
    MeasurableEmbedding (fun z : ℤ => (z : ℝ) + γ) := by
  let f : ℤ → ℝ := fun z => (z : ℝ) + γ
  let g : ℝ → ℤ := fun x => ⌈x - γ⌉
  apply MeasurableEmbedding.of_measurable_inverse (f := f) (g := g)
  · exact (measurable_of_countable _).add_const γ
  · exact (Set.countable_range _).measurableSet
  · exact Int.measurable_ceil.comp (measurable_id.sub_const γ)
  · intro z
    simp [f, g]

private theorem measurableEmbedding_integerCentering (γ : ℝ) (k : ℕ) :
    MeasurableEmbedding (integerCentering γ (k := k)) := by
  let e := measurableEmbedding_intCast_add γ
  let g : (Fin k → ℝ) → (Fin k → ℤ) := fun y i => e.invFun (y i)
  unfold integerCentering
  apply MeasurableEmbedding.of_measurable_inverse (g := g)
  · exact measurable_pi_iff.mpr fun i => e.measurable.comp (measurable_pi_apply i)
  · exact (Set.countable_range _).measurableSet
  · exact measurable_pi_iff.mpr fun i => e.measurable_invFun.comp (measurable_pi_apply i)
  · intro z
    funext i
    exact e.leftInverse_invFun (z i)

private theorem tvDist_map_embedding_eq {α β : Type*} [Nonempty α]
    [MeasurableSpace α] [MeasurableSpace β] (P Q : Measure α) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] (f : α → β)
    (hf : MeasurableEmbedding f) : tvDist (P.map f) (Q.map f) = tvDist P Q := by
  apply le_antisymm
  · exact BGW.Probability.TotalVariation.tvDist_map_le P Q f hf.measurable
  · have h := BGW.Probability.TotalVariation.tvDist_map_le
      (P.map f) (Q.map f) hf.invFun hf.measurable_invFun
    rw [Measure.map_map hf.measurable_invFun hf.measurable,
      Measure.map_map hf.measurable_invFun hf.measurable] at h
    have hid : hf.invFun ∘ f = id := funext hf.leftInverse_invFun
    rw [hid, Measure.map_id, Measure.map_id] at h
    exact h

private theorem pi_centered_eq_map_integerCentering (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) (k : ℕ) :
    (Measure.pi fun _ : Fin k => centeredIncrementLaw μ γ) =
      (Measure.pi fun _ : Fin k => incrementLaw μ).map (integerCentering γ) := by
  have hscale : (incrementLaw μ).map (fun z : ℤ => (z : ℝ) + γ) =
      centeredIncrementLaw μ γ := by
    rw [incrementLaw, centeredIncrementLaw, Measure.map_map
      ((measurable_of_countable _).add_const γ) (measurable_of_countable _)]
    congr 1
    funext z
    simp only [Function.comp_apply]
    push_cast
    ring
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let _ : IsProbabilityMeasure ((incrementLaw μ).map (fun z : ℤ => (z : ℝ) + γ)) :=
    hscale.symm ▸ (by unfold centeredIncrementLaw; infer_instance)
  change _ = (Measure.pi fun _ : Fin k => incrementLaw μ).map
    (fun z i => (z i : ℝ) + γ)
  symm
  rw [Measure.pi_map_pi (μ := fun _ : Fin k => incrementLaw μ)
    (f := fun _ : Fin k => fun z : ℤ => (z : ℝ) + γ)
    (fun _ => (measurable_of_countable _).aemeasurable)]
  simp only [hscale]

private theorem map_swappedIncrements_eq_deleted (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : n ≠ 0) :
    (bridgeCountsLaw μ n).map (swappedIncrements n) =
      (bridgeCountsLaw μ n).map (deletedIncrements n) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let f : List ℕ → (Fin (n - 1) → ℤ) := fun ds i => (ds.getD i 0 : ℤ) - 1
  have hf : Measurable f := measurable_of_countable _
  have hdel : deletedIncrements n = f ∘ (fun ω => deleteMaxCounts (List.ofFn ω)) := by
    funext ω i
    have hne : List.ofFn ω ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [List.length_ofFn, List.length_nil] at hlen
      exact hn hlen
    have hlen : (deleteMaxCounts (List.ofFn ω)).length = n - 1 := by
      simpa only [List.length_ofFn] using length_deleteMaxCounts hne
    have hi : (i : ℕ) < (deleteMaxCounts (List.ofFn ω)).length := by
      rw [hlen]
      exact i.isLt
    change ((deleteMaxCounts (List.ofFn ω)).map (fun d : ℕ => (d : ℤ) - 1)).getD i 0 =
      (deleteMaxCounts (List.ofFn ω)).getD i 0 - 1
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
    simp
  change (bridgeCountsLaw μ n).map
    (f ∘ (fun ω => (swapFirstMaxToLast (List.ofFn ω)).take (n - 1))) = _
  rw [hdel, ← Measure.map_map hf (measurable_of_countable _),
    ← Measure.map_map hf (measurable_of_countable _), map_swap_take_eq_map_delete μ hn]


private theorem alSwapDrop_centeredCountVector {m : ℕ} (γ : ℝ) (ω : Fin (m + 1) → ℕ) :
    alSwapDrop (m + 1) (centeredCountVector γ ω) =
      integerCentering γ (swappedIncrements (m + 1) ω) := by
  funext i
  change ((ω (Equiv.swap
    (BGW.Probability.OneLargeJump.ArmendarizLoulakis.firstMaxIndex (centeredCountVector γ ω))
    (Fin.last m) i.castSucc) : ℝ) - 1 + γ) = _
  rw [al_firstMaxIndex_centeredCountVector]
  simp only [integerCentering, swappedIncrements, Nat.add_sub_cancel]
  rw [getD_swapFirstMaxToLast]
  push_cast
  ring

/-- The Armendáriz–Loulakis centered swap-and-drop residual has exactly the same full TV distance
from the centered iid law as the ordered first-erasure residual has from the integer iid law.
This is a whole-vector measure transport and is the only place where the two different deletion
orders are identified. -/
theorem alSwapDrop_orderedDeleted_tvDist_eq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    tvDist (((Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ)[|
        {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc (γ * n - 2) (γ * n - 1)}]).map
          (alSwapDrop n))
        (Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ) =
      tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let _ : IsProbabilityMeasure (centeredIncrementLaw μ γ) := by
    unfold centeredIncrementLaw
    infer_instance
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ (m + 1)) := by
    unfold bridgeCountsLaw
    infer_instance
  rw [conditioned_centeredCountLaw]
  have hc : Measurable (centeredCountVector γ (n := m + 1)) :=
    measurable_pi_iff.mpr fun i => (measurable_of_countable _).add_const _
  rw [Measure.map_map
    (BGW.Probability.OneLargeJump.ArmendarizLoulakis.al_alSwapDrop_measurable _) hc]
  have hfun : alSwapDrop (m + 1) ∘ centeredCountVector γ =
      integerCentering γ ∘ swappedIncrements (m + 1) := by
    funext ω
    exact alSwapDrop_centeredCountVector γ ω
  rw [hfun, ← Measure.map_map (measurableEmbedding_integerCentering γ m).measurable
    (measurable_of_countable _), pi_centered_eq_map_integerCentering,
    map_swappedIncrements_eq_deleted μ (by omega)]
  exact tvDist_map_embedding_eq _ _ _ (measurableEmbedding_integerCentering γ m)

/-- Under the Armendáriz–Loulakis hypotheses for `centeredIncrementLaw μ γ`, the ordered
first-erasure residual has full TV error at most `τ` at the bridge endpoint `x n = γ*n - 2`,
eventually in `n`, provided that endpoint lies in the explicit uniform range
`x n ≥ max (d n) (ℓ n)`. The theorem is informative only for `γ > 0` and is conditional on all
the criterion hypotheses; the library does not discharge them. For `γ > 0`,
`d n = ℓ n = ε * n`, and `ε < γ`, the uniform range is eventually nonempty. -/
theorem orderedDeleted_tvDist_le_of_al_criterion
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (γ : ℝ) (d ℓ c : ℕ → ℝ)
    (hc : ∀ᶠ n : ℕ in atTop, 0 < c n)
    (hℓc : Tendsto (fun n : ℕ => ℓ n / c n) atTop atTop)
    (h26 : ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, d n ≤ x →
      |((Measure.pi fun _ : Fin n => centeredIncrementLaw μ γ)
            {y | ∑ i, y i ∈ Set.Ioc x (x + 1)}).toReal /
          ((n : ℝ) * (centeredIncrementLaw μ γ (Set.Ioc x (x + 1))).toReal) - 1| ≤ τ)
    (h32 : ∀ A > 0, ∀ τ > 0, ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, ℓ n ≤ x → |y| ≤ A * c n →
      1 - (centeredIncrementLaw μ γ (Set.Ioc (x - y) (x - y + 1))).toReal /
        (centeredIncrementLaw μ γ (Set.Ioc x (x + 1))).toReal ≤ τ)
    (htight : ∀ τ > 0, ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ((Measure.pi fun _ : Fin (n - 1) => centeredIncrementLaw μ γ)
        {y | A * c n < |∑ i, y i|}).toReal ≤ τ)
    (hmax : ∀ A > 0, Tendsto (fun n : ℕ => (n : ℝ) *
      (centeredIncrementLaw μ γ (Set.Ioi (ℓ n - A * c n))).toReal) atTop (𝓝 0)) :
    ∀ τ > 0, ∀ᶠ n : ℕ in atTop, n ≠ 0 → max (d n) (ℓ n) ≤ γ * n - 2 →
      tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) ≤ τ := by
  intro τ hτ
  let _ : IsProbabilityMeasure (centeredIncrementLaw μ γ) := by
    unfold centeredIncrementLaw
    infer_instance
  filter_upwards [BGW.Probability.OneLargeJump.ArmendarizLoulakis.al_criterion
    (centeredIncrementLaw μ γ) d ℓ c hc hℓc h26 h32 htight hmax τ hτ] with n hn hn0 hx
  rw [← alSwapDrop_orderedDeleted_tvDist_eq μ γ hn0]
  have h := hn (γ * n - 2) hx
  have heq : γ * (n : ℝ) - 2 + 1 = γ * n - 1 := by ring
  simpa only [heq] using h

end

end BGW.LocallyFinite
