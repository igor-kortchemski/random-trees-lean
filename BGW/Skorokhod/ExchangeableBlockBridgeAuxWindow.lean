/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.MeasurableExtrema
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Measurability of the inclusive bridge window

The first prefix violation and the last suffix violation bound the possible window starts.
When those bounds agree, evaluate at the two actual boundaries.
-/

noncomputable section

open MeasureTheory Set

namespace BGW.Skorokhod.ExchangeableBlockBridgeAuxWindow

/-- The inclusive two-sided window condition is Borel in the path. -/
private theorem measurableSet_window (ε : ℝ) :
    MeasurableSet {b : D 1 ℝ | ∃ u : unitInterval,
      (∀ t : unitInterval, (t : ℝ) ≤ (u : ℝ) → |b t + (t : ℝ)| ≤ ε) ∧
      ∀ t : unitInterval, (u : ℝ) + ε ≤ (t : ℝ) →
        |b t - (1 - (t : ℝ))| ≤ ε} := by
  classical
  by_cases hε : 0 ≤ ε
  swap
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (D 1 ℝ))) using 1
    ext b
    refine ⟨?_, False.elim⟩
    rintro ⟨u, h, -⟩
    exact hε ((abs_nonneg _).trans (h u le_rfl))
  obtain ⟨K, hKc, hK⟩ :=
    exists_countable_detecting_times (Set.ordConnected_univ :
      (univ : Set unitInterval).OrdConnected)
  let : Countable K := hKc
  have detect (b : D 1 ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U) (t : unitInterval)
      (ht : ((t : ℝ), b t) ∈ U) :
      ∃ q : K, (((q.val.val : unitInterval) : ℝ), b q.val.val) ∈ U := by
    let f : D 1 (ℝ × ℝ) :=
      ⟨fun s => ((s : ℝ), b s),
        continuous_subtype_val.isCadlag.continuous_comp₂ (isCadlag b)
          (φ := Prod.mk) continuous_id⟩
    obtain ⟨q, hq, hmem⟩ := hK (ℝ × ℝ) f U hU ⟨t, mem_univ _⟩ ht
    exact ⟨⟨q, hq⟩, hmem⟩
  let : Nonempty K := by
    obtain ⟨q, -⟩ := detect ⟨fun _ => 0, continuous_const.isCadlag⟩
      univ isOpen_univ 0 (mem_univ _)
    exact ⟨q⟩
  let x (q : K) : unitInterval := q.val.val
  let p (b : D 1 ℝ) (q : K) : ℝ := if ε < |b (x q) + (x q : ℝ)| then x q else 1
  let s (b : D 1 ℝ) (q : K) : ℝ :=
    if ε < |b (x q) - (1 - (x q : ℝ))| then x q else 0
  have hp (b) (q) : p b q ∈ Icc (0 : ℝ) 1 := by
    dsimp [p]
    split_ifs <;> first | exact (x q).property | exact ⟨zero_le_one, le_rfl⟩
  have hs (b) (q) : s b q ∈ Icc (0 : ℝ) 1 := by
    dsimp [s]
    split_ifs <;> first | exact (x q).property | exact ⟨le_rfl, zero_le_one⟩
  let A (b : D 1 ℝ) := ⨅ q, p b q
  let B (b : D 1 ℝ) := ⨆ q, s b q
  let C (b : D 1 ℝ) := max 0 (B b - ε)
  have hp' (b) : BddBelow (range (p b)) := ⟨0, by rintro _ ⟨q, rfl⟩; exact (hp b q).1⟩
  have hs' (b) : BddAbove (range (s b)) := ⟨1, by rintro _ ⟨q, rfl⟩; exact (hs b q).2⟩
  have hA0 (b) : 0 ≤ A b := le_ciInf fun q => (hp b q).1
  have hA1 (b) : A b ≤ 1 := (ciInf_le (hp' b) (Classical.choice inferInstance)).trans
    (hp b (Classical.choice inferInstance)).2
  have hC0 (b) : 0 ≤ C b := le_max_left _ _
  have hC1 (b) : C b ≤ 1 :=
    max_le zero_le_one ((sub_le_self _ hε).trans (ciSup_le fun q => (hs b q).2))
  have hmA : Measurable A := Measurable.iInf fun q => by
    have hm := continuous_abs.measurable.comp ((measurable_eval (x q)).add_const (x q : ℝ))
    exact measurable_const.piecewise (measurableSet_lt measurable_const hm) measurable_const
  have hmB : Measurable B := Measurable.iSup fun q => by
    have hm := continuous_abs.measurable.comp
      ((measurable_eval (x q)).sub_const (1 - (x q : ℝ)))
    exact measurable_const.piecewise (measurableSet_lt measurable_const hm) measurable_const
  have hmC : Measurable C := measurable_const.max (hmB.sub_const ε)
  let c (b : D 1 ℝ) : unitInterval := ⟨C b, hC0 b, hC1 b⟩
  let d (b : D 1 ℝ) : unitInterval := projIcc 0 1 zero_le_one (C b + ε)
  have hd (b) (h : C b + ε ≤ 1) : (d b : ℝ) = C b + ε := by
    have hmem : C b + ε ∈ Icc (0 : ℝ) 1 := ⟨add_nonneg (hC0 b) hε, h⟩
    exact congrArg Subtype.val (projIcc_of_mem (h := zero_le_one) hmem)
  have hmD : Measurable d := continuous_projIcc.measurable.comp (hmC.add_const ε)
  have hmLeft : Measurable (fun b => |b (c b) + C b|) :=
    continuous_abs.measurable.comp
      ((measurable_eval₂.comp (measurable_id.prodMk hmC.subtype_mk)).add hmC)
  have hmRight : Measurable (fun b => |b (d b) - (1 - (d b : ℝ))|) :=
    continuous_abs.measurable.comp ((measurable_eval₂.comp (measurable_id.prodMk hmD)).sub
      (measurable_const.sub (measurable_subtype_coe.comp hmD)))
  have prefixBound (b : D 1 ℝ) (t : unitInterval) (ht : ε < |b t + (t : ℝ)|) :
      A b ≤ (t : ℝ) := by
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := detect b {v | v.1 < A b ∧ ε < |v.2 + v.1|}
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const (continuous_snd.add continuous_fst).abs)) t ⟨h, ht⟩
    exact (not_lt_of_ge (ciInf_le (hp' b) q)) (by simpa [p, x, hq'] using hq)
  have suffix (b : D 1 ℝ) (t : unitInterval) (ht : ε < |b t - (1 - (t : ℝ))|) :
      (t : ℝ) ≤ B b := by
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := detect b {v | B b < v.1 ∧ ε < |v.2 - (1 - v.1)|}
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const
        (continuous_snd.sub (continuous_const.sub continuous_fst)).abs)) t ⟨h, ht⟩
    exact (not_lt_of_ge (le_ciSup (hs' b) q)) (by simpa [s, x, hq'] using hq)
  have heq : {b : D 1 ℝ | ∃ u : unitInterval,
      (∀ t : unitInterval, (t : ℝ) ≤ (u : ℝ) → |b t + (t : ℝ)| ≤ ε) ∧
      ∀ t : unitInterval, (u : ℝ) + ε ≤ (t : ℝ) →
        |b t - (1 - (t : ℝ))| ≤ ε} =
      {b | C b < A b ∨ C b = A b ∧ |b (c b) + C b| ≤ ε ∧
        (C b + ε ≤ 1 → |b (d b) - (1 - (d b : ℝ))| ≤ ε)} := by
    ext b
    constructor
    · rintro ⟨u, hu, hv⟩
      have hAu : (u : ℝ) ≤ A b := by
        apply le_ciInf
        intro q
        by_cases hq : ε < |b (x q) + (x q : ℝ)|
        · simp only [p, ite_eq_left hq]
          exact (lt_of_not_ge fun h => hq.not_ge (hu _ h)).le
        · simpa [p, hq] using u.property.2
      have hCu : C b ≤ (u : ℝ) := by
        apply max_le u.property.1
        apply sub_le_iff_le_add.mpr
        apply ciSup_le
        intro q
        by_cases hq : ε < |b (x q) - (1 - (x q : ℝ))|
        · simp only [s, ite_eq_left hq]
          exact (lt_of_not_ge fun h => hq.not_ge (hv _ h)).le
        · simpa [s, hq] using add_nonneg u.property.1 hε
      rcases lt_or_eq_of_le (hCu.trans hAu) with h | h
      · exact Or.inl h
      have huc : (u : ℝ) = C b := le_antisymm (hAu.trans_eq h.symm) hCu
      exact Or.inr ⟨h, hu _ huc.ge, fun hd1 => hv _ (by rw [hd b hd1, huc])⟩
    · intro hb
      have mkWindow (u : unitInterval)
          (hu : (u : ℝ) ≤ A b) (hv : C b ≤ (u : ℝ))
          (hleft : (u : ℝ) = A b → |b u + (u : ℝ)| ≤ ε)
          (hright : ∀ t : unitInterval, (t : ℝ) = (u : ℝ) + ε →
            |b t - (1 - (t : ℝ))| ≤ ε) :
          (∀ t : unitInterval, (t : ℝ) ≤ (u : ℝ) → |b t + (t : ℝ)| ≤ ε) ∧
          ∀ t : unitInterval, (u : ℝ) + ε ≤ (t : ℝ) →
            |b t - (1 - (t : ℝ))| ≤ ε := by
        constructor
        · intro t ht
          by_contra! hbad
          have he : (t : ℝ) = (u : ℝ) := le_antisymm ht (hu.trans (prefixBound b t hbad))
          have he' : t = u := Subtype.ext he
          subst t
          exact hbad.not_ge (hleft (le_antisymm hu (prefixBound b u hbad)))
        · intro t ht
          by_contra! hbad
          have hb' := suffix b t hbad
          have hc' : B b - ε ≤ (u : ℝ) := (le_max_right _ _).trans hv
          exact hbad.not_ge (hright t (le_antisymm (by linarith) ht))
      rcases hb with h | ⟨h, hl, hr⟩
      · let u : unitInterval := ⟨(C b + A b) / 2, by linarith [hC0 b, hA0 b],
          by linarith [hC1 b, hA1 b]⟩
        have hu : (u : ℝ) < A b := by dsimp [u]; linarith
        have hv : C b < (u : ℝ) := by dsimp [u]; linarith
        refine ⟨u, mkWindow u hu.le hv.le (fun he => (hu.ne he).elim) ?_⟩
        intro t ht
        by_contra! hbad
        have hb' := suffix b t hbad
        have hc' : B b - ε ≤ C b := le_max_right _ _
        linarith
      · refine ⟨c b, mkWindow (c b) h.le le_rfl (fun _ => hl) ?_⟩
        intro t ht
        have hval : (t : ℝ) = C b + ε := ht
        have hd1 : C b + ε ≤ 1 := hval ▸ t.property.2
        have htd : t = d b := Subtype.ext (hval.trans (hd b hd1).symm)
        exact htd ▸ hr hd1
  rw [heq]
  exact (measurableSet_lt hmC hmA).union
    ((measurableSet_eq_fun hmC hmA).inter ((measurableSet_le hmLeft measurable_const).inter
      ((measurableSet_le (hmC.add_const ε) measurable_const).imp
        (measurableSet_le hmRight measurable_const))))

end BGW.Skorokhod.ExchangeableBlockBridgeAuxWindow
