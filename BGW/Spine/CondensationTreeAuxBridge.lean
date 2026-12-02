/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericInvariance
public import BGW.Spine.CondensationTreeAuxDecoration
import BGW.LocallyFinite.NongenericLocation
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Bridge transport for the condensation tree

At each strict maximum position, cyclic rotation and ordered deletion give the same
bridge mass for a rotation-invariant test after the missing increment is restored.
-/

@[expose] public section

noncomputable section

namespace BGW.Spine.CondensationTreeAux

open BGW.LocallyFinite BGW.Probability.WordStatistics
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

private def strictAt {n : ℕ} (i : Fin n) (ω : Fin n → ℕ) : Prop :=
  ∀ j, j ≠ i → ω j < ω i

private theorem strictAt_reindex {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n)
    (ω : Fin n → ℕ) : strictAt i (ω ∘ e) ↔ strictAt (e i) ω := by
  constructor
  · intro h j hj
    have he : e.symm j ≠ i := fun he => hj (by simpa using congrArg e he)
    simpa using h (e.symm j) he
  · intro h j hj
    exact h (e j) (fun he => hj (e.injective he))

private theorem bridge_reindex_event (μ : Measure ℕ) [IsProbabilityMeasure μ] {n : ℕ}
    (e : Equiv.Perm (Fin n)) (A : Set (Fin n → ℕ)) :
    bridgeCountsLaw μ n {ω | ω ∘ e ∈ A} = bridgeCountsLaw μ n A := by
  classical
  let f : (Fin n → ℕ) ≃ (Fin n → ℕ) :=
    { toFun := fun ω => ω ∘ e
      invFun := fun ω => ω ∘ e.symm
      left_inv := by intro ω; funext j; simp
      right_inv := by intro ω; funext j; simp }
  have hmap : (bridgeCountsLaw μ n).map f = bridgeCountsLaw μ n := by
    apply map_equiv_eq_of_atoms
    intro ω
    have hsum : (∑ j, f ω j) = ∑ j, ω j := Equiv.sum_comp e ω
    have hprod : (∏ j, μ {f ω j}) = ∏ j, μ {ω j} :=
      Equiv.prod_comp e (fun j => μ {ω j})
    have hmem : f ω ∈ countBridges n ↔ ω ∈ countBridges n := by
      simp only [countBridges, Set.mem_ofPred_eq, hsum]
    simp only [bridgeCountsLaw, cond_pi_countBridges_singleton]
    by_cases hω : ω ∈ countBridges n
    · rw [Set.indicator_of_mem (hmem.mpr hω), Set.indicator_of_mem hω, hprod]
    · rw [Set.indicator_of_notMem (mt hmem.mp hω), Set.indicator_of_notMem hω]
  change bridgeCountsLaw μ n (f ⁻¹' A) = _
  rw [← Measure.map_apply (f := f) (measurable_of_countable _) (Set.to_countable A).measurableSet,
    hmap]

private theorem strictAt_iff_count {m : ℕ} (ω : Fin (m + 1) → ℕ) :
    (∃ i, strictAt i ω) ↔
      (List.ofFn ω).countP (fun d => d = listMaxDegree (List.ofFn ω)) = 1 := by
  classical
  let r := listMaxDegree (List.ofFn ω)
  have hre : ∃ i, ω i = r := List.mem_ofFn.mp (listMaxDegree_mem (by simp))
  have hle (j : Fin (m + 1)) : ω j ≤ r :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hcount (i : Fin (m + 1)) (hi : ω i = r) :
      (List.ofFn ω).countP (fun d => d = r) = 1 ↔ strictAt i ω := by
    let z : Fin m → ℕ := Fin.removeNth i ω
    have hword : List.ofFn ω = (List.ofFn z).insertIdx i (ω i) := by
      rw [← ofFn_insertNth, Fin.insertNth_self_removeNth]
    have hperm : (List.ofFn ω).Perm (r :: List.ofFn z) := by
      rw [hword, hi]
      exact List.perm_insertIdx _ _ (by simpa using Nat.le_of_lt_succ i.isLt)
    rw [hperm.countP_eq, List.countP_cons_of_pos (by simp)]
    constructor
    · intro h j hj
      have hz : (List.ofFn z).countP (fun d => d = r) = 0 := by omega
      refine Fin.succAboveCases i (fun hne => (hne rfl).elim) (fun k _ => ?_) j hj
      rw [hi]
      apply lt_of_le_of_ne (hle _)
      intro hk
      have hmem : z k ∈ List.ofFn z := List.mem_ofFn.mpr ⟨k, rfl⟩
      have hnot := List.countP_eq_zero.mp hz (z k) hmem
      simp [show z k = r from hk] at hnot
    · intro hs
      have hz : (List.ofFn z).countP (fun d => d = r) = 0 := by
        apply List.countP_eq_zero.mpr
        intro d hd
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hd
        simp [z, Fin.removeNth, ← hi, (hs (i.succAbove k) (Fin.succAbove_ne _ _)).ne]
      omega
  constructor
  · rintro ⟨i, hi⟩
    have hei : ω i = r := by
      obtain ⟨j, hj⟩ := hre
      by_cases hji : j = i
      · simpa [hji] using hj
      · exact le_antisymm (hle i) (hj ▸ (hi j hji).le)
    exact (hcount i hei).mpr hi
  · intro h
    obtain ⟨i, hi⟩ := hre
    exact ⟨i, (hcount i hi).mp h⟩

private theorem strict_union_mass (μ : Measure ℕ) {n : ℕ}
    (D : Set (Fin n → ℕ)) :
    bridgeCountsLaw μ n (D ∩ {ω | ∃ i, strictAt i ω}) =
      ∑ i, bridgeCountsLaw μ n {ω | strictAt i ω ∧ ω ∈ D} := by
  classical
  let A (i : Fin n) : Set (Fin n → ℕ) := {ω | strictAt i ω ∧ ω ∈ D}
  have hset : D ∩ {ω | ∃ i, strictAt i ω} = ⋃ i, A i := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨hD, i, hi⟩ => ⟨i, hi, hD⟩, fun ⟨i, hi, hD⟩ => ⟨hD, i, hi⟩⟩
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact (lt_asymm (hi.1 j hij.symm)) (hj.1 i hij)
  rw [hset, measure_iUnion hdis (fun i => (Set.to_countable (A i)).measurableSet), tsum_fintype]

private theorem cyclic_strict_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ}
    (W : List ℤ → Prop) (hrot : ∀ x k, W (x.rotate k) ↔ W x) (i : Fin (m + 1)) :
    bridgeCountsLaw μ (m + 1) {ω | strictAt i ω ∧ W (stepWord ω)} =
      bridgeCountsLaw μ (m + 1) {ω | strictAt (Fin.last m) ω ∧ W (stepWord ω)} := by
  let e := finCycle (i + 1)
  have he : e (Fin.last m) = i := by
    change Fin.last m + (i + 1) = i
    rw [show Fin.last m + (i + 1) = Fin.last m + 1 + i by ac_rfl,
      Fin.last_add_one, zero_add]
  have hw (ω : Fin (m + 1) → ℕ) :
      stepWord (ω ∘ e) = (stepWord ω).rotate ((i + 1 : Fin (m + 1)) : ℕ) := by
    apply List.ext_getElem (by simp [stepWord])
    intro j hj hj'
    rw [List.getElem_rotate]
    simp only [stepWord, List.length_ofFn, List.getElem_ofFn, Function.comp_apply]
    congr 2
  rw [← bridge_reindex_event μ e {ω | strictAt (Fin.last m) ω ∧ W (stepWord ω)}]
  apply congrArg (bridgeCountsLaw μ (m + 1))
  ext ω
  simp only [Set.mem_ofPred_eq, strictAt_reindex, he, hw, hrot]

private def restored {m : ℕ} (y : Fin m → ℤ) : List ℤ :=
  List.ofFn y ++ [-1 - (List.ofFn y).sum]

private theorem ordered_strict_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ}
    (W : List ℤ → Prop) (i : Fin (m + 1)) :
    bridgeCountsLaw μ (m + 1)
        {ω | strictAt i ω ∧ W (restored (deletedIncrements (m + 1) ω))} =
      bridgeCountsLaw μ (m + 1) {ω | strictAt (Fin.last m) ω ∧ W (stepWord ω)} := by
  let e := (finSuccEquiv' (Fin.last m)).trans (finSuccEquiv' i).symm
  have hel : e (Fin.last m) = i := by simp [e]
  have hec (j : Fin m) : e j.castSucc = i.succAbove j := by
    change (finSuccEquiv' i).symm (finSuccEquiv' (Fin.last m) j.castSucc) = _
    rw [← Fin.succAbove_last, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
  rw [← bridge_reindex_event μ e {ω | strictAt (Fin.last m) ω ∧ W (stepWord ω)}]
  apply measure_congr
  unfold bridgeCountsLaw
  filter_upwards [ae_cond_mem (μ := Measure.pi fun _ : Fin (m + 1) => μ)
    (Set.to_countable (countBridges (m + 1))).measurableSet] with ω hb
  apply propext
  simp only [strictAt_reindex, hel]
  apply and_congr_right
  intro hs
  let z : Fin m → ℕ := Fin.removeNth i ω
  have hlt (j : Fin m) : z j < ω i := hs _ (Fin.succAbove_ne _ _)
  have hinsert : Fin.insertNth i (ω i) z = ω := Fin.insertNth_self_removeNth _ _
  have hdel := deletedIncrements_insertNth i (ω i) z hlt
  rw [hinsert] at hdel
  have hsum : (stepWord (ω ∘ e)).sum = -1 := by
    have hsume : (∑ j, (ω ∘ e) j) = ∑ j, ω j := Equiv.sum_comp e ω
    have hb' : ω ∘ e ∈ countBridges (m + 1) := by
      change (∑ j, (ω ∘ e) j) + 1 = m + 1
      rwa [hsume]
    exact ((stepWord_mem_bridgeWords_iff _).mpr hb').2.2
  have hword : stepWord (ω ∘ e) =
      List.ofFn (deletedIncrements (m + 1) ω) ++ [(ω i : ℤ) - 1] := by
    unfold stepWord
    rw [List.ofFn_succ_last]
    simp only [Function.comp_apply, hel, hec, hdel, z, Fin.removeNth]
  rw [hword, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [hword, restored, show -1 - (List.ofFn (deletedIncrements (m + 1) ω)).sum =
    (ω i : ℤ) - 1 by omega]

private theorem strict_mass_limit (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L) :
    Tendsto (fun n => (bridgeCountsLaw μ n).real {ω | ∃ i, strictAt i ω}) atTop (𝓝 1) := by
  classical
  refine (nongeneric_uniqueMaxDegree hθ).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  cases n with
  | zero => omega
  | succ m =>
    apply congrArg ENNReal.toReal
    let D (ds : List ℕ) : Prop := ds.countP (fun d => d = listMaxDegree ds) = 1
    have hperm (ds es : List ℕ) (hp : ds.Perm es) : D ds ↔ D es := by
      simp only [D, listMaxDegree_perm hp, hp.countP_eq]
    have ht (t : PlaneTree) : t.maximalVertices.card = 1 ↔ D t.degrees := by
      have hcard : t.maximalVertices.card =
          t.degrees.countP (fun d => d = t.maxDegree) := by
        rw [PlaneTree.maximalVertices, t.nodup_vertices.card_eq_countP,
          ← PlaneTree.map_degreeAt_vertices]
        simp only [List.countP_map, PlaneTree.maxDegree, Function.comp_def]
      rw [hcard]
      rfl
    have htree : BGW.StableTrees.LeafConditioning.finiteTreeEvent
        (fun t : PlaneTree => t.maximalVertices.card = 1) = finiteDegreeEvent D := by
      unfold finiteDegreeEvent
      congr 1
      funext t
      exact propext (ht t)
    have hbrid : {ω : Fin (m + 1) → ℕ | ∃ i, strictAt i ω} =
        {ω | D (List.ofFn ω)} := by
      ext ω
      exact strictAt_iff_count ω
    rw [htree, hbrid]
    exact (bridge_degree_permutation_event μ D hperm).symm

/-- Restoring the deleted increment at the end preserves the limit of a cyclic bridge test. -/
theorem bridge_sub_deleted_tendsto (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (W : List ℤ → Prop) (hrot : ∀ x k, W (x.rotate k) ↔ W x) :
    Tendsto (fun n => (bridgeCountsLaw μ n).real {ω | W (stepWord ω)} -
      ((bridgeCountsLaw μ n).map (deletedIncrements n)).real
        {y | W (List.ofFn y ++ [-1 - (List.ofFn y).sum])}) atTop (𝓝 0) := by
  classical
  let B (n : ℕ) := bridgeCountsLaw μ n
  let U (n : ℕ) : Set (Fin n → ℕ) := {ω | ∃ i, strictAt i ω}
  have hlim : Tendsto (fun n => 1 - (B n).real (U n)) atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (strict_mass_limit μ hθ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  cases n with
  | zero => omega
  | succ m =>
    let b := B (m + 1)
    let u := U (m + 1)
    let d : Set (Fin (m + 1) → ℕ) := {ω | W (stepWord ω)}
    let e : Set (Fin (m + 1) → ℕ) := {ω | W (restored (deletedIncrements (m + 1) ω))}
    let _ : IsZeroOrProbabilityMeasure (bridgeCountsLaw μ (m + 1)) := by
      unfold bridgeCountsLaw
      infer_instance
    have : IsZeroOrProbabilityMeasure b := inferInstanceAs
      (IsZeroOrProbabilityMeasure (bridgeCountsLaw μ (m + 1)))
    have heq : b (d ∩ u) = b (e ∩ u) := by
      change bridgeCountsLaw μ (m + 1) (d ∩ _) = bridgeCountsLaw μ (m + 1) (e ∩ _)
      rw [strict_union_mass, strict_union_mass]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (cyclic_strict_mass μ W hrot i).trans (ordered_strict_mass μ W i).symm
    have hu : MeasurableSet u := (Set.to_countable u).measurableSet
    have hbound (s : Set (Fin (m + 1) → ℕ)) : b.real (s \ u) ≤ 1 - b.real u := by
      have hm : b.real (s \ u) ≤ b.real uᶜ := measureReal_mono (fun _ hs => hs.2)
      rw [measureReal_compl hu] at hm
      exact hm.trans (sub_le_sub_right measureReal_le_one _)
    have hds := measureReal_sdiff_add_inter (μ := b) (s := d) hu
    have hes := measureReal_sdiff_add_inter (μ := b) (s := e) hu
    have hreal := congrArg ENNReal.toReal heq
    change b.real (d ∩ u) = b.real (e ∩ u) at hreal
    simp only [Real.dist_eq, sub_zero]
    rw [show ((B (m + 1)).map (deletedIncrements (m + 1))).real
      {y | W (List.ofFn y ++ [-1 - (List.ofFn y).sum])} = b.real e from by
      rw [Measure.real, Measure.map_apply (measurable_of_countable _)
        (Set.to_countable _).measurableSet]
      rfl]
    change |b.real d - b.real e| ≤ 1 - b.real u
    rw [abs_le]
    constructor <;>
      linarith only [hds, hes, hreal, hbound d, hbound e,
        measureReal_nonneg (μ := b) (s := d \ u), measureReal_nonneg (μ := b) (s := e \ u)]

end BGW.Spine.CondensationTreeAux
