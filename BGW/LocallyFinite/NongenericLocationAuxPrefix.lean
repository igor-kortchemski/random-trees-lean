/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.LocallyFinite.NongenericLocationAuxFibre
import all BGW.LocallyFinite.NongenericLocationAuxWalkProbability
import BGW.LocallyFinite.SizeTailConditioning
import BGW.Tree.FirstPassage

/-!
# The iid prefix and suffix probabilities

A nonnegative prefix has probability equal to the inclusive total-progeny tail. The two blocks
in the residual event factor under the iid law.
-/

@[expose] public section

namespace BGW.LocallyFinite

open Function MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.StableTrees.Attraction (sizeGeEvent)
open BGW.Probability.WordStatistics (incrementLaw)

noncomputable section

private theorem ofFn_take_coordinates {α : Type*} {p q : ℕ} (h : q ≤ p) (z : Fin p → α) :
    List.ofFn (fun j : Fin q => z (Fin.castLE h j)) = (List.ofFn z).take q := by
  apply List.ext_getElem (by simp [List.length_take, min_eq_left h])
  intro k hk₁ hk₂
  simp only [List.getElem_ofFn, List.getElem_take]
  rfl

private theorem nonnegativePrefix_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] (p : ℕ) :
    (Measure.pi fun _ : Fin p => μ).real {z | nonnegativePrefix (List.ofFn z)} =
      (bienaymeLaw μ).real (sizeGeEvent (p + 1)) := by
  let E (q : Fin (p + 1)) : Set (Fin p → ℕ) :=
    {z | IsTreeExcursion ((stepWord z).take q)}
  let F (q : Fin (p + 1)) : Set Tree := sizeEvent q
  have hE (q : Fin (p + 1)) : (Measure.pi fun _ : Fin p => μ) (E q) = bienaymeLaw μ (F q) := by
    have hq : (q : ℕ) ≤ p := Nat.le_of_lt_succ q.isLt
    have hp := measurePreserving_reindex μ (Fin.castLE hq) (Fin.castLE_injective hq)
    have hpre : (fun z (j : Fin (q : ℕ)) => z (Fin.castLE hq j)) ⁻¹' countExcursions q =
        E q := by
      ext z
      change IsTreeExcursion (List.ofFn (fun j : Fin (q : ℕ) =>
        (z (Fin.castLE hq j) : ℤ) - 1)) ↔ IsTreeExcursion ((stepWord z).take q)
      rw [ofFn_take_coordinates hq (offspringSteps z)]
      rfl
    rw [← hpre, ← Measure.map_apply hp.measurable (Set.to_countable _).measurableSet,
      hp.map_eq, pi_countExcursions]
  have hEd : Pairwise (Disjoint on E) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro z ha hb
    apply hab
    apply Fin.ext
    have ha' : IsForestCode 1 ((stepWord z).take a) := by
      refine ⟨ha.1, ?_, ?_⟩
      · simpa using ha.2.1
      · intro k hk
        have := ha.2.2 k hk
        omega
    have hb' : IsForestCode 1 ((stepWord z).take b) := by
      refine ⟨hb.1, ?_, ?_⟩
      · simpa using hb.2.1
      · intro k hk
        have := hb.2.2 k hk
        omega
    exact length_eq_of_isForestCode_take (by simpa [stepWord] using Nat.le_of_lt_succ a.isLt)
      (by simpa [stepWord] using Nat.le_of_lt_succ b.isLt) ha' hb'
  have hFd : Pairwise (Disjoint on F) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro T ha hb
    exact hab (Fin.ext (ha.2.symm.trans hb.2))
  have he : {z : Fin p → ℕ | nonnegativePrefix (List.ofFn z)} = (⋃ q, E q)ᶜ := by
    ext z
    have hw : degreeSteps (List.ofFn z) = stepWord z := by
      simp [degreeSteps, stepWord, List.map_ofFn, Function.comp_def]
    simp only [Set.mem_ofPred_eq, nonnegativePrefix, List.length_ofFn, hw, Set.mem_compl_iff,
      Set.mem_iUnion, not_exists, E]
    constructor
    · intro hz q hq
      have := hz q (Nat.le_of_lt_succ q.isLt)
      rw [hq.2.1] at this
      omega
    · intro hz k hk
      by_contra hn
      have hb : ((stepWord z).take k).sum ≤ -1 := by omega
      have hge : ∀ a ∈ stepWord z, -1 ≤ a := by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        omega
      obtain ⟨q, hq, hsum, hbefore⟩ := exists_first_sum_take_eq hge (by omega) hb
      apply hz ⟨q, by omega⟩
      refine ⟨fun a ha => hge a (List.mem_of_mem_take ha), hsum, fun j hj => ?_⟩
      change j < ((stepWord z).take q).length at hj
      rw [List.length_take] at hj
      have hjq : j < q := lt_of_lt_of_le hj (min_le_left _ _)
      rw [List.take_take, Nat.min_eq_left hjq.le]
      have := hbefore j hjq
      omega
  have hf : sizeGeEvent (p + 1) = (⋃ q, F q)ᶜ := by
    ext T
    change (¬FiniteVertices T ∨ p + 1 ≤ {v | Present T v}.ncard) ↔ T ∉ ⋃ q, F q
    simp only [Set.mem_iUnion, not_exists, F]
    constructor
    · rintro (hinf | hlarge) q hq
      · exact hinf hq.1
      · have hpq := q.isLt
        have := hq.2
        omega
    · intro hT
      by_cases hfin : FiniteVertices T
      · right
        by_contra hsmall
        let q : Fin (p + 1) := ⟨{v | Present T v}.ncard, by omega⟩
        exact hT q ⟨hfin, rfl⟩
      · exact Or.inl hfin
  have hmE : MeasurableSet (⋃ q, E q) := (Set.to_countable _).measurableSet
  have hmF : MeasurableSet (⋃ q, F q) := MeasurableSet.iUnion fun q => measurableSet_sizeEvent q
  have heq : (Measure.pi fun _ : Fin p => μ) (⋃ q, E q) = bienaymeLaw μ (⋃ q, F q) := by
    rw [measure_iUnion hEd (fun _ => (Set.to_countable _).measurableSet),
      measure_iUnion hFd (fun q => measurableSet_sizeEvent q)]
    exact tsum_congr hE
  rw [he, hf, measureReal_compl hmE, measureReal_compl hmF, probReal_univ, probReal_univ,
    Measure.real, Measure.real, heq]

private theorem positionResidual_iid_mass (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {m : ℕ} (i : ℕ) (hi : i ≤ m) :
    (Measure.pi fun _ : Fin m => incrementLaw μ).real {y | positionResidual i y} =
      (bienaymeLaw μ).real (sizeGeEvent (i + 1)) *
        (Measure.pi fun _ : Fin (m - i) => incrementLaw μ).real {z | reverseNegativeInt z} := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left]
  rw [reverseNegativeInt_probability μ, ← map_count_increments μ (i + q),
    map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  rw [← (measurePreserving_natBlock μ i q).map_eq,
    map_measureReal_apply (measurePreserving_natBlock μ i q).measurable
      (Set.to_countable _).measurableSet]
  have hpre : natBlock i q ⁻¹' (offspringSteps ⁻¹' {y : Fin (i + q) → ℤ |
      positionResidual i y}) =
      {z : Fin i → ℕ | nonnegativePrefix (List.ofFn z)} ×ˢ
        {z : Fin q → ℕ | reverseNegative z} := by
    ext w
    have hword : List.ofFn (offspringSteps (natBlock i q w)) =
        degreeSteps (List.ofFn w.1) ++ degreeSteps (List.ofFn w.2) := by
      simpa [offspringSteps, degreeSteps, List.map_ofFn, Function.comp_def] using
        congrArg degreeSteps (step_block w)
    have hp : (degreeSteps (List.ofFn w.1)).length = i := by simp [degreeSteps]
    change positionResidual i (offspringSteps (natBlock i q w)) ↔
      nonnegativePrefix (List.ofFn w.1) ∧ reverseNegative w.2
    simp only [positionResidual, hword, nonnegativePrefix, List.length_ofFn,
      Nat.add_sub_cancel_left, reverseNegative]
    rw [List.drop_left' hp]
    simp only [degreeSteps, List.map_reverse]
    apply and_congr_left'
    constructor <;> intro h k hk
    · have hsum : 0 ≤ ((degreeSteps (List.ofFn w.1) ++
          degreeSteps (List.ofFn w.2)).take k).sum := h k hk
      rwa [List.take_append_of_le_length (hp.symm ▸ hk)] at hsum
    · rw [List.take_append_of_le_length (hp.symm ▸ hk)]
      exact h k hk
  change ((Measure.pi fun _ : Fin i => μ).prod (Measure.pi fun _ : Fin q => μ)).real
    (natBlock i q ⁻¹' (offspringSteps ⁻¹' {y | positionResidual i y})) = _
  rw [hpre, measureReal_prod_prod, nonnegativePrefix_mass]

end

end BGW.LocallyFinite
