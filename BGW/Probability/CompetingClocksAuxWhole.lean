/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.CompetingClocksAuxPrefix
import all BGW.Probability.CompetingClocksAuxPrefix
import all BGW.Probability.CompetingClocksAuxLaw

/-!
# Private whole-trajectory coupling for competing clocks

This module identifies the direct-clock sequence with the canonical trajectory measure. The
public coupling theorem is re-exported by `BGW.Probability.CompetingClocks`.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators

variable {C L : Type*}

private def competingClockIicOfPrefix (c₀ : C) {n : ℕ} (h : Fin n → ℝ × C) :
    (Π _i : Finset.Iic n, ℝ × C) :=
  fun i => if hi : (i : ℕ) = 0 then (0, c₀)
    else h ⟨i - 1, by have := Finset.mem_Iic.mp i.property; omega⟩

private theorem measurable_competingClockIicOfPrefix [MeasurableSpace C]
    (c₀ : C) (n : ℕ) : Measurable (competingClockIicOfPrefix c₀ (n := n)) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : (i : ℕ) = 0
  · simp [competingClockIicOfPrefix, hi]
  · simp only [competingClockIicOfPrefix, hi, ↓reduceDIte]
    exact measurable_pi_apply _

private theorem competingClockIicOfPrefix_eq [LinearOrder L]
    (S : CompetingClockSpec C L) (c₀ : C) (ξ : L → ℝ) (n : ℕ) :
    Preorder.frestrictLe n (competingClockTrajectory S c₀ ξ) =
      competingClockIicOfPrefix c₀ (competingClockPrefix S c₀ ξ n) := by
  funext i
  by_cases hi : (i : ℕ) = 0
  · have hi' : i = ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩ := Subtype.ext hi
    subst i
    simp [competingClockIicOfPrefix, Preorder.frestrictLe_apply,
      competingClockTrajectory_zero]
  · simp only [competingClockIicOfPrefix, hi, ↓reduceDIte,
      Preorder.frestrictLe_apply, competingClockPrefix]
    congr 2
    omega

private theorem competingClockStepKernel_iicOfPrefix [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C]
    (S : CompetingClockSpec C L) (c₀ : C) {n : ℕ} (h : Fin n → ℝ × C) :
    competingClockStepKernel S n (competingClockIicOfPrefix c₀ h) =
      competingClockExitKernel S (competingClockHistoryState c₀ h) := by
  cases n with
  | zero => rfl
  | succ n => rfl

/-- **Whole-process clock coupling.** Under freshness, the direct residual-clock trajectory and
the `Kernel.trajMeasure` trajectory of the exit kernel have the same holding-time and state law,
starting at `(0,c₀)`. -/
theorem competingClockLaw_eq_rateLaw [Fintype L] [LinearOrder L] [Finite C]
    [MeasurableSpace C] [DiscreteMeasurableSpace C] (S : CompetingClockSpec C L) (c₀ : C)
    (hFresh : S.Fresh c₀) : competingClockLaw S c₀ = competingClockRateLaw S c₀ := by
  classical
  let _ := isProbabilityMeasure_competingClockSourceLaw S
  let _ : ∀ n, IsMarkovKernel (competingClockStepKernel S n) :=
    fun n => isMarkovKernel_competingClockStepKernel S n
  have hpair : ∀ n, (competingClockSourceLaw S).map (fun ξ =>
      (Preorder.frestrictLe n (competingClockTrajectory S c₀ ξ),
        competingClockTrajectory S c₀ ξ (n + 1))) =
      ((competingClockSourceLaw S).map (fun ξ =>
        Preorder.frestrictLe n (competingClockTrajectory S c₀ ξ))) ⊗ₘ
          competingClockStepKernel S n := by
    intro n
    let H := Fin n → ℝ × C
    let I := Π _i : Finset.Iic n, ℝ × C
    let f : H → I := competingClockIicOfPrefix c₀
    let g : H → (L → ℝ) → ℝ × C := fun h ρ =>
      competingClockJumpAt S (competingClockHistoryState c₀ h) ρ
    have hf : Measurable f := measurable_competingClockIicOfPrefix c₀ n
    have hg : Measurable (fun z : H × (L → ℝ) => g z.1 z.2) := by
      exact measurable_competingClockJumpAt_pair S |>.comp
        (((measurable_competingClockHistoryState c₀ n).comp measurable_fst).prodMk
          measurable_snd)
    let _ := isMarkovKernel_competingClockResidualKernel S c₀ n
    let T : H × (L → ℝ) → I × (ℝ × C) := fun z => (f z.1, g z.1 z.2)
    have hT : Measurable T := (hf.comp measurable_fst).prodMk hg
    let M : Kernel H (I × (ℝ × C)) :=
      (Kernel.id ×ₖ competingClockResidualKernel S c₀ n).map T
    let Q : Kernel H (ℝ × C) := (competingClockStepKernel S n).comap f hf
    have hM (h : H) : M h = ((competingClockResidualKernel S c₀ n) h).map
        (fun ρ => (f h, g h ρ)) := by
      dsimp only [M]
      rw [Kernel.map_apply _ hT]
      simp only [T, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hT measurable_prodMk_left, Function.comp_def]
    have hFG : ∀ s, MeasurableSet s → ∀ᵐ h ∂((competingClockSourceLaw S).map
        (fun ξ => competingClockPrefix S c₀ ξ n)),
        ((competingClockResidualKernel S c₀ n) h).map (fun ρ => (f h, g h ρ)) s =
          (competingClockStepKernel S n) (f h) (Prod.mk (f h) ⁻¹' s) := by
      intro s hs
      have hset : MeasurableSet {h |
          ((competingClockResidualKernel S c₀ n) h).map (fun ρ => (f h, g h ρ)) s =
            (competingClockStepKernel S n) (f h) (Prod.mk (f h) ⁻¹' s)} := by
        change MeasurableSet {h : H |
          ((competingClockResidualKernel S c₀ n) h).map (fun ρ => (f h, g h ρ)) s =
            (competingClockStepKernel S n) (f h) (Prod.mk (f h) ⁻¹' s)}
        simpa only [hM, Q, Kernel.comap_apply, Function.comp_def] using
          measurableSet_eq_fun (M.measurable_coe hs)
          ((Kernel.measurable_kernel_prodMk_left hs).comp hf)
      apply (ae_map_iff (measurable_competingClockPrefix S c₀ n).aemeasurable hset).2
      apply Filter.Eventually.of_forall
      intro ξ
      let μ := competingClockResidualLaw S
        (competingClockHistoryState c₀ (competingClockPrefix S c₀ ξ n))
        (competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n))
      have hj := competingClockResidualJumpLaw S
        (competingClockHistoryState c₀ (competingClockPrefix S c₀ ξ n))
        (competingClockHistoryUsed S c₀ (competingClockPrefix S c₀ ξ n))
      calc
        μ.map (fun ρ => (f (competingClockPrefix S c₀ ξ n),
            g (competingClockPrefix S c₀ ξ n) ρ)) s =
            (μ.map (g (competingClockPrefix S c₀ ξ n)))
              (Prod.mk (f (competingClockPrefix S c₀ ξ n)) ⁻¹' s) := by
          rw [Measure.map_apply (measurable_const.prodMk
            (measurable_competingClockJumpAt S _)) hs,
            Measure.map_apply (measurable_competingClockJumpAt S _)
              (measurable_prodMk_left hs)]
          rfl
        _ = _ := by
          dsimp only [μ]
          rw [hj, competingClockStepKernel_iicOfPrefix]
    have hpath : ∀ᵐ ξ ∂competingClockSourceLaw S,
        (Preorder.frestrictLe n (competingClockTrajectory S c₀ ξ),
          competingClockTrajectory S c₀ ξ (n + 1)) =
        (f (competingClockPrefix S c₀ ξ n),
          g (competingClockPrefix S c₀ ξ n)
            (competingClockResidual S c₀ ξ n)) := by
      have hwinner := ae_competingClockPrefix_residual_has_winner S c₀ n
        (competingClockPrefix_compProd_residualLaw S c₀ hFresh n)
      filter_upwards [hwinner] with ξ hξ
      apply Prod.ext
      · exact competingClockIicOfPrefix_eq S c₀ ξ n
      · by_cases hA : (S.active (competingClockTrajectory S c₀ ξ n).2).Nonempty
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
          rw [hs.1]
          dsimp only [g]
          rw [competingClockHistoryState_prefix, competingClockJumpAt,
            dite_eq_left hA]
        · have he : S.active (competingClockTrajectory S c₀ ξ n).2 = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hA
          have habs := competingClockTrajectory_absorbing S c₀ ξ n he 0
          rw [habs]
          simp [g, competingClockHistoryState_prefix, competingClockJumpAt, hA]
    calc
      _ = (competingClockSourceLaw S).map (fun ξ =>
          (f (competingClockPrefix S c₀ ξ n), g (competingClockPrefix S c₀ ξ n)
            (competingClockResidual S c₀ ξ n))) := Measure.map_congr hpath
      _ = ((competingClockSourceLaw S).map (fun ξ =>
          (competingClockPrefix S c₀ ξ n, competingClockResidual S c₀ ξ n))).map
          (fun z => (f z.1, g z.1 z.2)) :=
        (Measure.map_map hT ((measurable_competingClockPrefix S c₀ n).prodMk
          (measurable_competingClockResidual S c₀ n))).symm
      _ = (((competingClockSourceLaw S).map (fun ξ =>
          competingClockPrefix S c₀ ξ n)) ⊗ₘ competingClockResidualKernel S c₀ n).map
          (fun z => (f z.1, g z.1 z.2)) := by
        rw [competingClockPrefix_compProd_residualLaw S c₀ hFresh n]
      _ = (((competingClockSourceLaw S).map (fun ξ =>
          competingClockPrefix S c₀ ξ n)).map f) ⊗ₘ competingClockStepKernel S n :=
        CompetingClocksAux.map_compProd_with_base _ _ _ f g hf hg hFG
      _ = _ := by
        congr 1
        rw [Measure.map_map hf (measurable_competingClockPrefix S c₀ n)]
        congr 1
        funext ξ
        exact (competingClockIicOfPrefix_eq S c₀ ξ n).symm
  unfold competingClockLaw competingClockRateLaw
  exact CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    (competingClockSourceLaw S) (competingClockTrajectory S c₀)
    (measurable_competingClockTrajectory S c₀) (0, c₀)
    (Filter.Eventually.of_forall fun ξ => competingClockTrajectory_zero S c₀ ξ)
    (competingClockStepKernel S) hpair

end BGW.Probability
