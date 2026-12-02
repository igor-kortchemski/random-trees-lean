/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxSurvival
import BGW.Probability.TailMoments
import BGW.LocallyFinite.Normalization

/-! Independent branch height events. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter BGW.PlaneTree
open scoped Topology ENNReal BigOperators

noncomputable section

/-- Local discrete measurable structure for finite trees. -/
local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
/-- Local discrete measurable structure for optional finite trees. -/
local instance : MeasurableSpace (Option PlaneTree) := ⊤
local instance : MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

lemma finite_law_full (h : IsNongenericLaw μ θ L) :
    bienaymeLaw μ {T | FiniteVertices T} = 1 := by
  apply bienaymeLaw_finiteVertices_eq_one
  · change offspringMean μ ≤ 1
    rw [offspringMean_eq_of_nongeneric h, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h.mean_lt_one.le
  · intro heq
    have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
      rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 heq
    have he : ∫ k, (k : ℝ) ∂μ = 1 := by
      calc
        _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
        _ = 1 := by simp
    exact h.mean_lt_one.ne he

lemma finite_law_probability (h : IsNongenericLaw μ θ L) :
    IsProbabilityMeasure (finiteBienaymeTreeLaw μ) := by
  have hm := congrArg (fun ν : Measure Tree => ν Set.univ)
    (finiteBienaymeTreeLaw_map_toLocallyFinite (μ := μ))
  refine ⟨?_⟩
  simpa only [Measure.map_apply measurableEmbedding_toLocallyFinite.measurable
    MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, finite_law_full h] using hm

lemma finite_law_height_lt (h : IsNongenericLaw μ θ L) (b : ℕ) :
    (finiteBienaymeTreeLaw μ).real {t | t.treeHeight < b} =
      1 - (heightTail μ b).toReal := by
  have hnull : bienaymeLaw μ {T | FiniteVertices T}ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_finiteVertices).2 (finite_law_full h)
  have hm := congrArg (fun ν : Measure Tree => ν (extinctBy b))
    (finiteBienaymeTreeLaw_map_toLocallyFinite (μ := μ))
  rw [Measure.map_apply measurableEmbedding_toLocallyFinite.measurable
    (measurableSet_extinctBy b), Measure.restrict_apply (measurableSet_extinctBy b)] at hm
  have hpre : PlaneTree.toLocallyFinite ⁻¹' extinctBy b = {t | t.treeHeight < b} :=
    Set.ext fun t => toLocallyFinite_mem_extinctBy_iff t b
  rw [hpre, measure_inter_conull hnull, ← one_sub_heightTail] at hm
  rw [Measure.real, hm, ENNReal.toReal_sub_of_le (heightTail_le_one μ b) ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- The event that sufficiently many distinct slots have trees above a height threshold. -/
def tallSlots (k q b : ℕ) : Set (Fin k → Option PlaneTree) :=
  {x | ∃ (slot : Fin q ↪ Fin k) (s : Fin q → PlaneTree),
    ∀ i, x (slot i) = some (s i) ∧ b ≤ (s i).treeHeight}

private def blockSlot {k q B : ℕ} (hB : B * q ≤ k) (i : Fin q) : Fin B ↪ Fin k :=
  ⟨fun j => ⟨j.val * q + i.val, by
    calc
      j.val * q + i.val < (j.val + 1) * q := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ B * q := Nat.mul_le_mul_right _ j.isLt
      _ ≤ k := hB⟩, by
    intro a b he
    have hq : 0 < q := i.isLt.pos
    have hv := congrArg Fin.val he
    change a.val * q + i.val = b.val * q + i.val at hv
    have heq : a.val * q = b.val * q := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq heq)⟩

private lemma blockSlot_disjoint {k q B : ℕ} (hB : B * q ≤ k)
    {i i' : Fin q} {j j' : Fin B} (heq : blockSlot hB i j = blockSlot hB i' j') : i = i' := by
  have h := congrArg (fun s : Fin k => s.val % q) heq
  change (j.val * q + i.val) % q = (j'.val * q + i'.val) % q at h
  exact Fin.ext (by simpa [Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i'.isLt] using h)

private lemma block_failure_mass (h : IsNongenericLaw μ θ L) {k q B : ℕ}
    (hB : B * q ≤ k) (i : Fin q) (b : ℕ) :
    (Measure.pi fun _ : Fin k => finiteBienaymeTreeLaw μ).real
      {x | ∀ j, (x (blockSlot hB i j)).treeHeight < b} =
    (1 - (heightTail μ b).toReal) ^ B := by
  classical
  let _ := finite_law_probability h
  let e := blockSlot hB i
  let S := Finset.univ.map e
  let A : (Fin k) → Set PlaneTree :=
    fun j => if j ∈ S then {t | t.treeHeight < b} else Set.univ
  have he : {x : Fin k → PlaneTree | ∀ j, (x (e j)).treeHeight < b} = Set.univ.pi A := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, A]
    constructor
    · intro hx j
      split_ifs with hj
      · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hj
        exact hx l
      · trivial
    · intro hx j
      have hj : e j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
      simpa only [ite_eq_left hj, Set.mem_ofPred_eq] using hx (e j)
  change (Measure.pi fun _ : Fin k => finiteBienaymeTreeLaw μ).real
    {x | ∀ j, (x (e j)).treeHeight < b} = _
  rw [he, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
  have hprod (j : Fin k) : (finiteBienaymeTreeLaw μ (A j)).toReal =
      if j ∈ S then 1 - (heightTail μ b).toReal else 1 := by
    by_cases hj : j ∈ S
    · simpa only [A, ite_eq_left hj, measureReal_def] using finite_law_height_lt h b
    · simp [A, hj]
  simp only [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, S,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma iid_tallSlots_compl_bound (h : IsNongenericLaw μ θ L) (k q B b : ℕ)
    (hB : B * q ≤ k) :
    (iidAttachedTreeLaw μ k).real (tallSlots k q b)ᶜ ≤
      q * Real.exp (-((B : ℝ) * (heightTail μ b).toReal)) := by
  classical
  let _ := finite_law_probability h
  let P : Measure (Fin k → PlaneTree) := Measure.pi fun _ => finiteBienaymeTreeLaw μ
  let F (i : Fin q) : Set (Fin k → PlaneTree) :=
    {x | ∀ j, (x (blockSlot hB i j)).treeHeight < b}
  have hsub : presentAttachedTreePrefix ⁻¹' (tallSlots k q b)ᶜ ⊆ ⋃ i, F i := by
    intro x hx
    by_contra hn
    have hw (i : Fin q) : ∃ j, b ≤ (x (blockSlot hB i j)).treeHeight := by
      by_contra hi
      push Not at hi
      exact hn (Set.mem_iUnion.mpr ⟨i, hi⟩)
    choose j hj using hw
    apply hx
    let slot : Fin q ↪ Fin k :=
      ⟨fun i => blockSlot hB i (j i), fun _ _ he => blockSlot_disjoint hB he⟩
    exact ⟨slot, fun i => x (slot i), fun i => ⟨rfl, hj i⟩⟩
  rw [iidAttachedTreeLaw, Measure.real, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.of_discrete)]
  change P.real _ ≤ _
  calc
    _ ≤ P.real (⋃ i, F i) := measureReal_mono hsub
    _ ≤ ∑ i, P.real (F i) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ _i : Fin q, Real.exp (-((B : ℝ) * (heightTail μ b).toReal)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [show P.real (F i) = _ from block_failure_mass h hB i b]
      exact BGW.Probability.one_sub_pow_le_exp
        ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2
          (heightTail_le_one μ b)) B
    _ = _ := by simp

end

end BGW.LocallyFinite.NongenericHeight
