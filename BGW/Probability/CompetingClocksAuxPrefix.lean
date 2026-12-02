/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocksAuxLawImpl
import all BGW.Probability.CompetingClocksAuxLawImpl
import all BGW.Probability.CompetingClocksAuxCore
import all BGW.Probability.CompetingClocksAuxLaw
import all BGW.Probability.CompetingClocksAuxProduct
import all BGW.Probability.CompetingClocksAuxRace

/-!
# Private finite-prefix residual induction for competing clocks

This module proves the fixed-history residual step and the conditional product law for finite
prefixes. The public prefix theorem is re-exported by `BGW.Probability.CompetingClocks`.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {C L : Type*}

private theorem competingClockResidualStepLaw [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) {n : ℕ} (h : Fin n → ℝ × C)
    (hfresh : S.FreshAt (competingClockHistoryState c₀ h) (competingClockHistoryUsed S c₀ h))
    (hsub : S.active (competingClockHistoryState c₀ h) ⊆ competingClockHistoryUsed S c₀ h) :
    let c := competingClockHistoryState c₀ h
    let used := competingClockHistoryUsed S c₀ h
    let μ := competingClockResidualLaw S c used
    μ.map (fun ρ => (Fin.snoc h (competingClockJumpAt S c ρ),
      competingClockResidualAfter S c used ρ)) =
      (μ.map (fun ρ => Fin.snoc h (competingClockJumpAt S c ρ))) ⊗ₘ
        competingClockResidualKernel S c₀ (n + 1) := by
  classical
  let c := competingClockHistoryState c₀ h
  let used := competingClockHistoryUsed S c₀ h
  let μc : L → Measure ℝ := fun l => if l ∈ S.active c ∨ l ∉ used then
    expMeasure (S.rate l) else Measure.dirac 0
  let _ : ∀ l, IsProbabilityMeasure (μc l) := fun l => by
    simp only [μc]
    split_ifs
    · exact isProbabilityMeasure_expMeasure (S.rate_pos l)
    · infer_instance
  have hμ : competingClockResidualLaw S c used = Measure.pi μc := rfl
  let _ := isMarkovKernel_competingClockResidualKernel S c₀ (n + 1)
  have hactive : ∀ w : ↥(S.active c), μc w = expMeasure (S.rate w) := by
    intro w
    simp [μc, w.property]
  by_cases hA : (S.active c).Nonempty
  · let _ : Nonempty ↥(S.active c) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
    let snoc : ℝ × C → (Fin (n + 1) → ℝ × C) := fun z => Fin.snoc h z
    have hsnoc : Measurable snoc := by
      exact (measurable_competingClockSnoc n).comp measurable_prodMk_left
    let κ : Kernel (ℝ × C) (L → ℝ) :=
      (competingClockResidualKernel S c₀ (n + 1)).comap snoc hsnoc
    let _ : IsMarkovKernel κ := inferInstance
    let update : ↥(S.active c) → (L → ℝ) → (L → ℝ) :=
      fun w => competingClockResidualAfterWinner S c used w
    let U : ∀ w : ↥(S.active c),
        (({j : ↥(S.active c) // j ≠ w} → ℝ) × ({j : L // j ∉ S.active c} → ℝ)) →
          (L → ℝ) := fun w z => competingClockRetained S (S.next c w)
        (used ∪ S.active (S.next c w)) (CompetingClocksAux.assembleRemaining (S.active c) w z)
    have hU : ∀ w, Measurable (U w) := by
      intro w
      apply Measurable.of_eval
      intro l
      by_cases hl : l ∈ S.active (S.next c w) ∨ l ∉ used ∪ S.active (S.next c w)
      · simp only [U, competingClockRetained, hl, ↓reduceIte]
        by_cases hlw : l = (w : L)
        · simp [CompetingClocksAux.assembleRemaining, hlw]
        · by_cases hlA' : l ∈ S.active c
          · simp only [CompetingClocksAux.assembleRemaining, hlw, hlA', ↓reduceDIte]
            exact (measurable_pi_apply (⟨⟨l, hlA'⟩, by
                intro h
                exact hlw (congrArg Subtype.val h)⟩ :
              {j : ↥(S.active c) // j ≠ w})).comp measurable_fst
          · simp only [CompetingClocksAux.assembleRemaining, hlw, hlA', ↓reduceDIte]
            exact (measurable_pi_apply (⟨l, hlA'⟩ : {j : L // j ∉ S.active c})).comp
              measurable_snd
      · simp only [U, competingClockRetained, hl, ↓reduceIte]
        exact measurable_const
    have hassemble : ∀ w : ↥(S.active c),
        Measurable (CompetingClocksAux.assembleRemaining (S.active c) w) := by
      intro w
      apply Measurable.of_eval
      intro l
      by_cases hlw : l = (w : L)
      · simp [CompetingClocksAux.assembleRemaining, hlw]
      · by_cases hlA : l ∈ S.active c
        · simp only [CompetingClocksAux.assembleRemaining, hlw, hlA, ↓reduceDIte]
          exact (measurable_pi_apply (⟨⟨l, hlA⟩, by
              intro h
              exact hlw (congrArg Subtype.val h)⟩ :
            {j : ↥(S.active c) // j ≠ w})).comp measurable_fst
        · simp only [CompetingClocksAux.assembleRemaining, hlw, hlA, ↓reduceDIte]
          exact (measurable_pi_apply (⟨l, hlA⟩ : {j : L // j ∉ S.active c})).comp
            measurable_snd
    have hres : ∀ w : ↥(S.active c),
        ((Measure.pi fun j : {j : ↥(S.active c) // j ≠ w} => expMeasure (S.rate j)).prod
          (Measure.pi fun j : {j : L // j ∉ S.active c} => μc j)).map (U w) =
            κ (0, S.next c w) := by
      intro w
      let μ' := Function.update μc (w : L) (Measure.dirac 0)
      let _ : ∀ l, IsProbabilityMeasure (μ' l) := by
        intro l
        by_cases hl : l = (w : L)
        · subst l
          simp only [μ', Function.update_self]
          infer_instance
        · simp only [μ', Function.update_of_ne hl]
          infer_instance
      have hkeep : ∀ l, l ∈ S.active (S.next c w) ∨ l ∉ used ∪ S.active (S.next c w) →
          μ' l = expMeasure (S.rate l) := by
        intro l hl
        have hnw : l ≠ (w : L) := by
          intro heq
          subst l
          rcases hl with hl | hl
          · have hr := hfresh w hl
            rcases Finset.mem_union.mp hr with hc | hu
            · exact (Finset.mem_erase.mp hc).1 rfl
            · exact (Finset.mem_compl.mp hu) (Finset.mem_union_right _ w.property)
          · exact hl (Finset.mem_union_left _ (hsub w.property))
        simp only [μ', Function.update_of_ne hnw]
        rcases hl with hl | hl
        · rcases Finset.mem_union.mp (hfresh w hl) with hc | hu
          · have he := Finset.mem_erase.mp hc
            have he' : l ∈ S.active c := he.2
            simp [μc, he']
          · have hu' := Finset.mem_compl.mp hu
            have hnu : l ∉ used := fun hlu => hu' (Finset.mem_union_left _ hlu)
            simp [μc, hnu]
        · have hnu : l ∉ used := fun hlu => hl (Finset.mem_union_left _ hlu)
          simp [μc, hnu]
      calc
        _ = (Measure.pi μ').map (competingClockRetained S (S.next c w)
            (used ∪ S.active (S.next c w))) := by
          dsimp only [U]
          change Measure.map (competingClockRetained S (S.next c w)
            (used ∪ S.active (S.next c w)) ∘
            CompetingClocksAux.assembleRemaining (S.active c) w) _ = _
          rw [← Measure.map_map (measurable_competingClockRetained S (S.next c w)
            (used ∪ S.active (S.next c w))) (hassemble w)]
          have hrate : (fun j : {j : ↥(S.active c) // j ≠ w} => expMeasure (S.rate j)) =
              (fun j : {j : ↥(S.active c) // j ≠ w} => μc (j : L)) := by
            funext j
            exact (hactive j).symm
          rw [hrate, CompetingClocksAux.map_assembleRemaining]
        _ = Measure.pi (fun l => if l ∈ S.active (S.next c w) ∨
            l ∉ used ∪ S.active (S.next c w) then expMeasure (S.rate l)
            else Measure.dirac 0) := by
          unfold competingClockRetained
          rw [show (fun ρ : L → ℝ => fun l => if l ∈ S.active (S.next c w) ∨
              l ∉ used ∪ S.active (S.next c w) then ρ l else 0) =
            fun ρ l => (if l ∈ S.active (S.next c w) ∨
              l ∉ used ∪ S.active (S.next c w) then (id : ℝ → ℝ)
              else fun _ : ℝ => (0 : ℝ)) (ρ l) from by
            funext ρ l
            split_ifs <;> rfl]
          rw [Measure.pi_map_pi]
          · apply congrArg Measure.pi
            funext l
            by_cases hl : l ∈ S.active (S.next c w) ∨ l ∉ used ∪ S.active (S.next c w)
            · simp only [hl, ↓reduceIte, hkeep l hl]
              exact Measure.map_id
            · simp only [hl, ↓reduceIte]
              rw [Measure.map_const, measure_univ, one_smul]
          · intro l
            split_ifs with hl
            · exact measurable_id.aemeasurable
            · exact measurable_const.aemeasurable
        _ = κ (0, S.next c w) := by
          change _ = competingClockResidualKernel S c₀ (n + 1) (Fin.snoc h (0, S.next c w))
          rw [competingClockResidualKernel_snoc_apply]
          rfl
    have hκ : ∀ w : ↥(S.active c), ∀ s : ℝ,
        κ (s, S.next c w) = κ (0, S.next c w) := by
      intro w s
      change competingClockResidualKernel S c₀ (n + 1) (Fin.snoc h (s, S.next c w)) =
        competingClockResidualKernel S c₀ (n + 1) (Fin.snoc h (0, S.next c w))
      rw [competingClockResidualKernel_snoc_apply, competingClockResidualKernel_snoc_apply]
    have hupdate : ∀ w ξ, (fun j : ↥(S.active c) => ξ j) ∈ clockWins w → update w ξ =
        U w ((fun j : {j : ↥(S.active c) // j ≠ w} =>
          ξ j - earliestClock (fun j : ↥(S.active c) => ξ j)),
          fun j : {j : L // j ∉ S.active c} => ξ j) := by
      intro w ξ hw
      have he : earliestClock (fun j : ↥(S.active c) => ξ j) = ξ w :=
        clockWins_earliestClock hw
      funext l
      by_cases hlw : l = (w : L)
      · have hnnew : (w : L) ∉ S.active (S.next c w) := by
          intro hn
          rcases Finset.mem_union.mp (hfresh w hn) with hc | hu
          · exact (Finset.mem_erase.mp hc).1 rfl
          · exact (Finset.mem_compl.mp hu) (Finset.mem_union_right _ w.property)
        have hu : (w : L) ∈ used := hsub w.property
        subst l
        simp [update, U, competingClockResidualAfterWinner, competingClockRetained,
          hnnew, hu]
      · by_cases hlA : l ∈ S.active c
        · by_cases hnew : l ∈ S.active (S.next c w)
          · simp [update, U, competingClockResidualAfterWinner, competingClockRetained,
              CompetingClocksAux.assembleRemaining, hlw, hlA, hnew, he]
          · by_cases hunused : l ∉ used ∪ S.active (S.next c w)
            · exact (hunused (Finset.mem_union_left _ (hsub hlA))).elim
            · have hused : l ∈ used := by
                by_contra hnot
                exact hunused (by simp [hnot, hnew])
              simp [update, U, competingClockResidualAfterWinner, competingClockRetained,
                hlA, hnew, hused, he]
        · simp [update, U, competingClockResidualAfterWinner, competingClockRetained,
            CompetingClocksAux.assembleRemaining, hlw, hlA, he]
    have hjumpEq : (fun ξ : L → ℝ =>
        (earliestClock (fun w : ↥(S.active c) => ξ w),
          S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)))) =
        competingClockJumpAt S c := by
      funext ξ
      simp only [competingClockJumpAt, hA, ↓reduceDIte]
      exact congrArg (fun r => (r, S.next c
        (competingClockWinner hA (fun w : ↥(S.active c) => ξ w))))
        (competingClockWinner_clock_eq_earliestClock hA
          (fun w : ↥(S.active c) => ξ w)).symm
    have hJ : Measurable (fun ξ : L → ℝ =>
        (earliestClock (fun w : ↥(S.active c) => ξ w),
          S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)))) := by
      rw [hjumpEq]
      exact measurable_competingClockJumpAt S c
    have hF : Measurable (fun ξ : L → ℝ =>
        ((earliestClock (fun w : ↥(S.active c) => ξ w),
          S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w))),
            update (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)) ξ)) := by
      rw [show (fun ξ : L → ℝ =>
          ((earliestClock (fun w : ↥(S.active c) => ξ w),
            S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w))),
              update (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)) ξ)) =
          fun ξ => (competingClockJumpAt S c ξ, competingClockResidualAfter S c used ξ) from by
        funext ξ
        simp only [competingClockJumpAt, competingClockResidualAfter, hA, ↓reduceDIte, update]
        rw [competingClockWinner_clock_eq_earliestClock hA
          (fun w : ↥(S.active c) => ξ w)]]
      exact (measurable_competingClockJumpAt S c).prodMk
        (measurable_competingClockResidualAfter S c used)
    have hrace := CompetingClocksAux.independent_exponential_race_update_law hA μc
      (fun w : ↥(S.active c) => S.rate w) (fun w => S.rate_pos w) hactive
      (competingClockWinner hA) (fun w : ↥(S.active c) => S.next c w) update U κ
      (fun _ _ ht => competingClockWinner_eq_of_mem_clockWins hA ht)
      hupdate hres hκ hU hJ hF
    change (Measure.pi μc).map _ = _ at hrace
    dsimp only
    rw [hμ]
    calc
      (Measure.pi μc).map (fun ρ => (Fin.snoc h (competingClockJumpAt S c ρ),
          competingClockResidualAfter S c used ρ)) =
          ((Measure.pi μc).map (fun ξ =>
            ((earliestClock (fun w : ↥(S.active c) => ξ w),
              S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w))),
                update (competingClockWinner hA (fun w : ↥(S.active c) => ξ w)) ξ))).map
            (Prod.map snoc id) := by
        rw [Measure.map_map (hsnoc.prodMap measurable_id) hF]
        congr 1
        funext ξ
        simp only [Function.comp_def, Prod.map_apply, id_eq, snoc,
          competingClockJumpAt, competingClockResidualAfter, hA, ↓reduceDIte, update,
          ← competingClockWinner_clock_eq_earliestClock hA
            (fun w : ↥(S.active c) => ξ w)]
      _ = (((Measure.pi μc).map (fun ξ =>
          (earliestClock (fun w : ↥(S.active c) => ξ w),
            S.next c (competingClockWinner hA (fun w : ↥(S.active c) => ξ w))))) ⊗ₘ κ).map
          (Prod.map snoc id) := by rw [hrace]
      _ = _ := by
        rw [CompetingClocksAux.map_compProd_base _ _ _ hsnoc, ← hjumpEq,
          Measure.map_map hsnoc hJ]
        rfl
  · dsimp only
    rw [hμ]
    have hjump : competingClockJumpAt S c = fun _ => (0, c) := by
      funext ρ
      simp [competingClockJumpAt, hA]
    have hafter : competingClockResidualAfter S c used = id := by
      funext ρ
      simp [competingClockResidualAfter, hA]
    have hK : competingClockResidualKernel S c₀ (n + 1) (Fin.snoc h (0, c)) =
        competingClockResidualLaw S c used := by
      rw [competingClockResidualKernel_snoc_apply]
      have he : S.active c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
      simp [he]
      rfl
    rw [hjump, hafter]
    have hprob : IsProbabilityMeasure (Measure.pi μc) := inferInstance
    rw [Measure.map_const, measure_univ, one_smul]
    calc
      (Measure.pi μc).map (fun ρ => (Fin.snoc h (0, c), ρ)) =
          (Measure.dirac (Fin.snoc h (0, c))).prod (Measure.pi μc) := by
        rw [Measure.dirac_prod]
      _ = Measure.dirac (Fin.snoc h (0, c)) ⊗ₘ competingClockResidualKernel S c₀ (n + 1) := by
        ext s hs
        rw [Measure.dirac_compProd_apply hs, hK, Measure.prod_apply hs,
          lintegral_dirac, ← hμ]

private theorem ae_competingClockResidual_has_winner [Fintype L] [LinearOrder L]
    (S : CompetingClockSpec C L) (c : C) (used : Finset L) :
    ∀ᵐ ρ ∂competingClockResidualLaw S c used, (S.active c).Nonempty →
      ∃ w : L, w ∈ S.active c ∧ ∀ j : L, j ∈ S.active c → j ≠ w → ρ w < ρ j := by
  classical
  by_cases hA : (S.active c).Nonempty
  swap
  · filter_upwards [] with ρ
    intro hA'
    exact (hA hA').elim
  let _ : Nonempty ↥(S.active c) := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let μc : L → Measure ℝ := fun l => if l ∈ S.active c ∨ l ∉ used then
    expMeasure (S.rate l) else Measure.dirac 0
  let _ : ∀ l, IsProbabilityMeasure (μc l) := fun l => by
    simp only [μc]
    split_ifs
    · exact isProbabilityMeasure_expMeasure (S.rate_pos l)
    · infer_instance
  have hactive : ∀ w : ↥(S.active c), μc w = expMeasure (S.rate w) := by
    intro w
    simp [μc, w.property]
  have hrestrict : (Measure.pi μc).map (fun ξ (w : ↥(S.active c)) => ξ w) =
      Measure.pi fun w : ↥(S.active c) => expMeasure (S.rate w) := by
    have hmap := congrArg (Measure.map Prod.fst)
      (measurePreserving_piEquivPiSubtypeProd μc (fun l => l ∈ S.active c)).map_eq
    rw [Measure.map_map measurable_fst (MeasurableEquiv.measurable _),
      Measure.map_fst_prod, measure_univ, one_smul] at hmap
    change (Measure.pi μc).map (Prod.fst ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ)
        (fun l => l ∈ S.active c))) = _
    rw [hmap]
    have hfamily : (fun w : ↥(S.active c) => μc w) =
        (fun w : ↥(S.active c) => expMeasure (S.rate (w : L))) := funext hactive
    rw [hfamily]
    congr 1
    apply Subsingleton.elim
  have hbase : ∀ᵐ t ∂Measure.pi (fun w : ↥(S.active c) => expMeasure (S.rate w)),
      ∃ w, t ∈ clockWins w := independent_exponential_has_winner
        (fun w : ↥(S.active c) => S.rate (w : L))
        (fun w : ↥(S.active c) => S.rate_pos (w : L))
  have hset : MeasurableSet {t : ↥(S.active c) → ℝ | ∃ w, t ∈ clockWins w} := by
    rw [show {t : ↥(S.active c) → ℝ | ∃ w, t ∈ clockWins w} =
      ⋃ w, clockWins w by ext; simp]
    exact MeasurableSet.iUnion measurableSet_clockWins
  have hmap : ∀ᵐ t ∂(Measure.pi μc).map (fun ξ (w : ↥(S.active c)) => ξ w),
      ∃ w, t ∈ clockWins w := by
    rw [hrestrict]
    exact hbase
  have hG : Measurable (fun ξ : L → ℝ => fun w : ↥(S.active c) => ξ w) :=
    Measurable.of_eval fun w => measurable_pi_apply (w : L)
  have hfull : ∀ᵐ ρ ∂Measure.pi μc,
      ∃ w, (fun j : ↥(S.active c) => ρ j) ∈ clockWins w :=
    (ae_map_iff hG.aemeasurable hset).1 hmap
  change ∀ᵐ ρ ∂Measure.pi μc, _
  filter_upwards [hfull] with ρ hρ _
  obtain ⟨w, hw⟩ := hρ
  refine ⟨w, w.property, fun j hj hjw => hw ⟨j, hj⟩ ?_⟩
  intro heq
  exact hjw (congrArg Subtype.val heq)

private theorem ae_competingClockPrefix_residual_has_winner [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L)
    (c₀ : C) (n : ℕ)
    (hlaw : (competingClockSourceLaw S).map (fun ξ =>
        (competingClockPrefix S c₀ ξ n, competingClockResidual S c₀ ξ n)) =
      ((competingClockSourceLaw S).map
        (fun ξ => competingClockPrefix S c₀ ξ n)) ⊗ₘ competingClockResidualKernel S c₀ n) :
    ∀ᵐ ξ ∂competingClockSourceLaw S,
      ¬(S.active (competingClockTrajectory S c₀ ξ n).2).Nonempty ∨
        ∃ w : L, w ∈ S.active (competingClockTrajectory S c₀ ξ n).2 ∧
          ∀ j : L, j ∈ S.active (competingClockTrajectory S c₀ ξ n).2 →
            j ≠ w → competingClockResidual S c₀ ξ n w < competingClockResidual S c₀ ξ n j := by
  let H := Fin n → ℝ × C
  let P : H × (L → ℝ) → Prop := fun z =>
    ¬(S.active (competingClockHistoryState c₀ z.1)).Nonempty ∨
      ∃ w : L, w ∈ S.active (competingClockHistoryState c₀ z.1) ∧
        ∀ j : L, j ∈ S.active (competingClockHistoryState c₀ z.1) →
          j ≠ w → z.2 w < z.2 j
  have hc : Measurable (fun z : H × (L → ℝ) => competingClockHistoryState c₀ z.1) :=
    (measurable_competingClockHistoryState c₀ n).comp measurable_fst
  have hm (l : L) : MeasurableSet {z : H × (L → ℝ) |
      l ∈ S.active (competingClockHistoryState c₀ z.1)} :=
    hc (MeasurableSet.of_discrete : MeasurableSet {c : C | l ∈ S.active c})
  have hn : MeasurableSet {z : H × (L → ℝ) |
      ¬(S.active (competingClockHistoryState c₀ z.1)).Nonempty} :=
    hc (MeasurableSet.of_discrete : MeasurableSet {c : C | ¬(S.active c).Nonempty})
  have hlt (w j : L) : MeasurableSet {z : H × (L → ℝ) | z.2 w < z.2 j} :=
    measurableSet_lt ((measurable_pi_apply w).comp measurable_snd)
      ((measurable_pi_apply j).comp measurable_snd)
  have himpl (w j : L) : MeasurableSet {z : H × (L → ℝ) |
      j ∈ S.active (competingClockHistoryState c₀ z.1) → j ≠ w → z.2 w < z.2 j} := by
    by_cases hjw : j = w
    · simp [hjw]
    · rw [show {z : H × (L → ℝ) |
          j ∈ S.active (competingClockHistoryState c₀ z.1) → j ≠ w → z.2 w < z.2 j} =
        {z : H × (L → ℝ) | j ∈ S.active (competingClockHistoryState c₀ z.1)}ᶜ ∪
          {z : H × (L → ℝ) | z.2 w < z.2 j} by
          ext z
          by_cases hj : j ∈ S.active (competingClockHistoryState c₀ z.1) <;>
            simp [hj, hjw]]
      exact (hm j).compl.union (hlt w j)
  have hP : MeasurableSet {z | P z} := by
    rw [show {z | P z} = {z : H × (L → ℝ) |
        ¬(S.active (competingClockHistoryState c₀ z.1)).Nonempty} ∪ ⋃ w : L,
        ({z : H × (L → ℝ) | w ∈ S.active (competingClockHistoryState c₀ z.1)} ∩ ⋂ j : L,
          {z : H × (L → ℝ) | j ∈ S.active (competingClockHistoryState c₀ z.1) →
            j ≠ w → z.2 w < z.2 j}) by ext; simp [P]]
    exact hn.union (MeasurableSet.iUnion fun w =>
      (hm w).inter (MeasurableSet.iInter fun j => himpl w j))
  have hfiber : ∀ h : H, ∀ᵐ ρ ∂competingClockResidualKernel S c₀ n h, P (h, ρ) := by
    intro h
    have hw := ae_competingClockResidual_has_winner S (competingClockHistoryState c₀ h)
      (competingClockHistoryUsed S c₀ h)
    filter_upwards [hw] with ρ hρ
    by_cases hA : (S.active (competingClockHistoryState c₀ h)).Nonempty
    · exact Or.inr (hρ hA)
    · exact Or.inl hA
  have hcomp : ∀ᵐ z ∂(((competingClockSourceLaw S).map
      (fun ξ => competingClockPrefix S c₀ ξ n)) ⊗ₘ competingClockResidualKernel S c₀ n), P z :=
    Measure.ae_compProd_of_ae_ae hP (Filter.Eventually.of_forall hfiber)
  have hmap : ∀ᵐ z ∂(competingClockSourceLaw S).map (fun ξ =>
      (competingClockPrefix S c₀ ξ n, competingClockResidual S c₀ ξ n)), P z := by
    rwa [hlaw]
  have hsrc := (ae_map_iff ((measurable_competingClockPrefix S c₀ n).prodMk
    (measurable_competingClockResidual S c₀ n)).aemeasurable hP).1 hmap
  filter_upwards [hsrc] with ξ hξ
  simpa only [P, competingClockHistoryState_prefix] using hξ

/-- **Finite-prefix conditional product law.** Given the observed holding/state history, active
residuals and unused clocks have their original independent exponential product law; cancelled
coordinates are deterministic zero. This includes every finite prefix and handles its real holding
times through disintegration rather than singleton conditioning. -/
theorem competingClockPrefix_compProd_residualLaw [Fintype L] [LinearOrder L]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L)
    (c₀ : C) (hFresh : S.Fresh c₀) (n : ℕ) :
    (competingClockSourceLaw S).map (fun ξ =>
        (competingClockPrefix S c₀ ξ n, competingClockResidual S c₀ ξ n)) =
      ((competingClockSourceLaw S).map
          (fun ξ => competingClockPrefix S c₀ ξ n)) ⊗ₘ
        competingClockResidualKernel S c₀ n := by
  classical
  let _ := isProbabilityMeasure_competingClockSourceLaw S
  induction n with
  | zero =>
      let _ := isMarkovKernel_competingClockResidualKernel S c₀ 0
      have hK : competingClockResidualLaw S c₀ (S.active c₀) = competingClockSourceLaw S := by
        unfold competingClockResidualLaw competingClockSourceLaw
        congr 1
        funext l
        by_cases hl : l ∈ S.active c₀ <;> simp [hl]
      have hprefix : (fun ξ : L → ℝ => competingClockPrefix S c₀ ξ 0) =
          fun _ => (fun i : Fin 0 => i.elim0) := by
        funext ξ i
        exact i.elim0
      rw [hprefix, Measure.map_const, measure_univ, one_smul]
      simp_rw [competingClockResidual_zero]
      have hpair : (fun ξ : L → ℝ => (competingClockPrefix S c₀ ξ 0, ξ)) =
          fun ξ => ((fun i : Fin 0 => i.elim0), ξ) := by
        funext ξ
        rw [congrFun hprefix ξ]
      ext s hs
      rw [hpair]
      have hp : Measurable (fun ξ : L → ℝ =>
        (((fun i : Fin 0 => i.elim0) : Fin 0 → ℝ × C), ξ)) :=
        measurable_const.prodMk measurable_id
      rw [Measure.map_apply hp hs, Measure.dirac_compProd_apply hs,
        competingClockResidualKernel_zero_apply, hK]
  | succ n ih =>
      let H := Fin n → ℝ × C
      let H' := Fin (n + 1) → ℝ × C
      let F : H → (L → ℝ) → H' := fun h ρ => Fin.snoc h
        (competingClockJumpAt S (competingClockHistoryState c₀ h) ρ)
      let G : H → (L → ℝ) → (L → ℝ) := fun h ρ =>
        competingClockResidualAfter S (competingClockHistoryState c₀ h)
          (competingClockHistoryUsed S c₀ h) ρ
      have hc : Measurable (fun z : H × (L → ℝ) => competingClockHistoryState c₀ z.1) :=
        (measurable_competingClockHistoryState c₀ n).comp measurable_fst
      have hu : Measurable (fun z : H × (L → ℝ) => competingClockHistoryUsed S c₀ z.1) :=
        (measurable_competingClockHistoryUsed S c₀ n).comp measurable_fst
      have hjump : Measurable (fun z : H × (L → ℝ) =>
          competingClockJumpAt S (competingClockHistoryState c₀ z.1) z.2) :=
        measurable_competingClockJumpAt_pair S |>.comp (hc.prodMk measurable_snd)
      have hF : Measurable (fun z : H × (L → ℝ) => F z.1 z.2) := by
        exact measurable_competingClockSnoc n |>.comp (measurable_fst.prodMk hjump)
      have hG : Measurable (fun z : H × (L → ℝ) => G z.1 z.2) := by
        exact measurable_competingClockResidualAfter_pair S |>.comp
          (((hc.prodMk hu).prodMk measurable_snd))
      let _ := isMarkovKernel_competingClockResidualKernel S c₀ n
      let _ := isMarkovKernel_competingClockResidualKernel S c₀ (n + 1)
      let q : Kernel H H' :=
        (Kernel.id ×ₖ competingClockResidualKernel S c₀ n).map
          (fun z : H × (L → ℝ) => F z.1 z.2)
      let M : Kernel H (H' × (L → ℝ)) :=
        (Kernel.id ×ₖ competingClockResidualKernel S c₀ n).map
          (fun z : H × (L → ℝ) => (F z.1 z.2, G z.1 z.2))
      have hq (h : H) : q h = ((competingClockResidualKernel S c₀ n) h).map (F h) := by
        simp only [q, Kernel.map_apply _ hF, Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left, Function.comp_def]
      have hM (h : H) : M h = ((competingClockResidualKernel S c₀ n) h).map
          (fun ρ => (F h ρ, G h ρ)) := by
        simp only [M, Kernel.map_apply _ (hF.prodMk hG), Kernel.prod_apply, Kernel.id_apply,
          Measure.dirac_prod, Measure.map_map (hF.prodMk hG) measurable_prodMk_left,
            Function.comp_def]
      have hFG : ∀ s, MeasurableSet s → ∀ᵐ h ∂((competingClockSourceLaw S).map
          (fun ξ => competingClockPrefix S c₀ ξ n)),
          ((competingClockResidualKernel S c₀ n) h).map (fun ρ => (F h ρ, G h ρ)) s =
            (q h ⊗ₘ competingClockResidualKernel S c₀ (n + 1)) s := by
        intro s hs
        have hset : MeasurableSet {h |
            ((competingClockResidualKernel S c₀ n) h).map (fun ρ => (F h ρ, G h ρ)) s =
              (q h ⊗ₘ competingClockResidualKernel S c₀ (n + 1)) s} := by
          simpa only [hM, Kernel.compProd_apply hs, Kernel.prodMkLeft_apply,
            Measure.compProd_apply hs] using
            measurableSet_eq_fun (M.measurable_coe hs)
            ((q ⊗ₖ Kernel.prodMkLeft H
              (competingClockResidualKernel S c₀ (n + 1))).measurable_coe hs)
        apply (ae_map_iff (measurable_competingClockPrefix S c₀ n).aemeasurable hset).2
        apply Filter.Eventually.of_forall
        intro ξ
        have hfresh : S.FreshAt (competingClockHistoryState c₀ (competingClockPrefix S c₀ ξ n))
            (competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n)) := by
          rw [competingClockHistoryState_prefix, competingClockHistoryUsed_prefix,
            competingClockTrajectory_snd]
          exact hFresh ξ n
        have hsub : S.active (competingClockHistoryState c₀
              (competingClockPrefix S c₀ ξ n)) ⊆
            competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n) := by
          rw [competingClockHistoryState_prefix, competingClockHistoryUsed_prefix,
            competingClockTrajectory_snd]
          exact competingClockMemory_active_subset_used S c₀ ξ n
        rw [hq]
        exact congrArg (fun μ : Measure (H' × (L → ℝ)) => μ s)
          (competingClockResidualStepLaw S c₀ (competingClockPrefix S c₀ ξ n) hfresh hsub)
      have hpath : ∀ᵐ ξ ∂competingClockSourceLaw S,
          (F (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n),
            G (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n)) =
          (competingClockPrefix S c₀ ξ (n + 1), competingClockResidual S c₀ ξ (n + 1)) := by
        have hwinner := ae_competingClockPrefix_residual_has_winner S c₀ n ih
        filter_upwards [hwinner] with ξ hξ
        by_cases hA : (S.active (competingClockTrajectory S c₀ ξ n).2).Nonempty
        · obtain ⟨wl, hwl, hwins⟩ := hξ.resolve_left (not_not_intro hA)
          let w' : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) := ⟨wl, hwl⟩
          have hw' : (fun j : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) =>
              competingClockResidual S c₀ ξ n j) ∈ clockWins w' := by
            intro j hj
            exact hwins j j.property (fun heq => hj (Subtype.ext heq))
          let w : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) :=
            competingClockWinner hA (fun j => competingClockResidual S c₀ ξ n j)
          have hww' : w = w' := competingClockWinner_eq_of_mem_clockWins hA hw'
          have hw : (fun j : ↥(S.active (competingClockTrajectory S c₀ ξ n).2) =>
              competingClockResidual S c₀ ξ n j) ∈ clockWins w := by
            rw [hww']
            exact hw'
          have hs := competingClockResidual_succ_of_clockWins S c₀ hFresh ξ n w hw
          dsimp only at hs
          have hUsed : competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n) ∪
              S.active (S.next (competingClockTrajectory S c₀ ξ n).2 w) =
            S.active c₀ ∪ Finset.univ.biUnion (fun i : Fin (n + 1) =>
              S.active (competingClockPrefix S c₀ ξ (n + 1) i).2) := by
            change _ = competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ (n + 1))
            rw [competingClockPrefix_succ, competingClockHistoryUsed_snoc, hs.1]
          apply Prod.ext
          · change F (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n) =
              competingClockPrefix S c₀ ξ (n + 1)
            rw [competingClockPrefix_succ, hs.1]
            dsimp only [F]
            rw [competingClockHistoryState_prefix, competingClockJumpAt,
              dite_eq_left hA]
          · change G (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n) =
              competingClockResidual S c₀ ξ (n + 1)
            funext l
            rw [hs.2 l]
            dsimp only [G]
            rw [competingClockHistoryState_prefix, competingClockResidualAfter,
              dite_eq_left hA]
            simp only [competingClockResidualAfterWinner, w]
            rw [hUsed]
        · have he : S.active (competingClockTrajectory S c₀ ξ n).2 = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hA
          have habs := competingClockTrajectory_absorbing S c₀ ξ n he 0
          have he' : S.active (competingClockMemory S c₀ ξ n).state = ∅ := by
            rwa [← competingClockTrajectory_snd]
          have hm : competingClockMemory S c₀ ξ (n + 1) = competingClockMemory S c₀ ξ n := by
            rw [competingClockMemory]
            simp [competingClockStep, he']
          apply Prod.ext
          · change F (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n) =
              competingClockPrefix S c₀ ξ (n + 1)
            rw [competingClockPrefix_succ, habs]
            simp [F, competingClockHistoryState_prefix, competingClockJumpAt, hA]
          · change G (competingClockPrefix S c₀ ξ n) (competingClockResidual S c₀ ξ n) =
              competingClockResidual S c₀ ξ (n + 1)
            dsimp only [G]
            rw [show competingClockResidualAfter S
                (competingClockHistoryState c₀ (competingClockPrefix S c₀ ξ n))
                (competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n)) = id from by
              funext ρ
              simp [competingClockResidualAfter, competingClockHistoryState_prefix, hA]]
            simp only [id_eq, competingClockResidual, hm]
      calc
        (competingClockSourceLaw S).map (fun ξ =>
            (competingClockPrefix S c₀ ξ (n + 1), competingClockResidual S c₀ ξ (n + 1))) =
            ((competingClockSourceLaw S).map (fun ξ =>
              (competingClockPrefix S c₀ ξ n, competingClockResidual S c₀ ξ n))).map
              (fun z => (F z.1 z.2, G z.1 z.2)) := by
          rw [Measure.map_map (hF.prodMk hG)
            ((measurable_competingClockPrefix S c₀ n).prodMk
              (measurable_competingClockResidual S c₀ n))]
          apply Measure.map_congr
          filter_upwards [hpath] with ξ hξ
          exact hξ.symm
        _ = ((((competingClockSourceLaw S).map (fun ξ =>
            competingClockPrefix S c₀ ξ n)) ⊗ₘ q).map Prod.snd) ⊗ₘ
              competingClockResidualKernel S c₀ (n + 1) := by
          rw [ih]
          exact CompetingClocksAux.map_compProd_of_fiber_law _ _ q
            (competingClockResidualKernel S c₀ (n + 1)) F G hq hFG hF hG
        _ = _ := by
          congr 1
          have hmarg : (((competingClockSourceLaw S).map (fun ξ =>
              competingClockPrefix S c₀ ξ n)) ⊗ₘ q).map Prod.snd =
              (((competingClockSourceLaw S).map (fun ξ =>
                competingClockPrefix S c₀ ξ n)) ⊗ₘ competingClockResidualKernel S c₀ n).map
                  (fun z : H × (L → ℝ) => F z.1 z.2) := by
            ext s hs
            rw [Measure.map_apply measurable_snd hs,
              Measure.compProd_apply (measurable_snd hs), Measure.map_apply hF hs,
              Measure.compProd_apply (hF hs)]
            apply lintegral_congr
            intro h
            rw [hq h]
            change (((competingClockResidualKernel S c₀ n) h).map (F h)) s = _
            have hfh : Measurable (F h) := hF.comp measurable_prodMk_left
            rw [Measure.map_apply hfh hs]
            rfl
          rw [hmarg, ← ih, Measure.map_map hF
            ((measurable_competingClockPrefix S c₀ n).prodMk
              (measurable_competingClockResidual S c₀ n))]
          apply Measure.map_congr
          filter_upwards [hpath] with ξ hξ
          exact congrArg Prod.fst hξ

end BGW.Probability
