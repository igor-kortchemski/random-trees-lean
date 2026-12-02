/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompetingClocksAuxLaw
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Narrow ordinary-import consumer for the almost-sure trajectory-law interface. -/

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Preorder


/-- A source-supported trajectory except at the nonempty null singleton `{0}`. -/
private noncomputable def acceptanceModifiedTrajectory (ξ : ℝ) (n : ℕ) : ℝ :=
  if ξ = 0 ∧ n = 0 then 1 else 0

private theorem measurable_acceptanceModifiedTrajectory :
    Measurable acceptanceModifiedTrajectory := by
  apply Measurable.of_eval
  intro n
  by_cases hn : n = 0
  · subst n
    exact Measurable.ite (by simp)
      measurable_const measurable_const
  · simp [acceptanceModifiedTrajectory, hn]

private theorem ae_acceptanceModifiedTrajectory :
    ∀ᵐ ξ ∂(Measure.dirac (1 : ℝ)), acceptanceModifiedTrajectory ξ = fun _ => 0 := by
  have hne : ∀ᵐ ξ ∂(Measure.dirac (1 : ℝ)), ξ ≠ 0 :=
    (ae_dirac_iff (measurableSet_singleton 0).compl).2 (by norm_num)
  filter_upwards [hne] with ξ hξ
  funext n
  simp [acceptanceModifiedTrajectory, hξ]

private theorem acceptanceModifiedTrajectory_hpair
    (κ : (n : ℕ) → Kernel (Π _i : Finset.Iic n, ℝ) ℝ)
    (hκ : κ = fun _ => Kernel.const _ (Measure.dirac 0)) (n : ℕ) :
    (Measure.dirac (1 : ℝ)).map (fun ξ =>
        (frestrictLe n (acceptanceModifiedTrajectory ξ),
          acceptanceModifiedTrajectory ξ (n + 1))) =
      ((Measure.dirac (1 : ℝ)).map
        (fun ξ => frestrictLe n (acceptanceModifiedTrajectory ξ))) ⊗ₘ κ n := by
  have hhist : (fun ξ => frestrictLe n (acceptanceModifiedTrajectory ξ)) =ᵐ[Measure.dirac 1]
      fun _ => frestrictLe n (fun _ : ℕ => (0 : ℝ)) := by
    filter_upwards [ae_acceptanceModifiedTrajectory] with ξ hξ
    rw [hξ]
  have hnext : (fun ξ => acceptanceModifiedTrajectory ξ (n + 1)) =ᵐ[Measure.dirac 1]
      fun _ => 0 := by
    filter_upwards [ae_acceptanceModifiedTrajectory] with ξ hξ
    rw [hξ]
  rw [Measure.map_congr (hhist.prodMk hnext), Measure.map_congr hhist, hκ,
    Measure.compProd_const]
  simp only [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod_dirac]

/-- The theorem applies although the time-zero equality fails at the nonempty null set `{0}`. -/
example :
    (Measure.dirac (1 : ℝ)).map acceptanceModifiedTrajectory =
      Kernel.trajMeasure (X := fun _ : ℕ => ℝ) (Measure.dirac 0)
        (fun n => Kernel.const (Π _i : Finset.Iic n, ℝ) (Measure.dirac 0)) := by
  apply CompetingClocksAux.map_eq_trajMeasure_of_pair_law (μ := Measure.dirac (1 : ℝ))
    (Y := acceptanceModifiedTrajectory) (x₀ := 0) measurable_acceptanceModifiedTrajectory
  · filter_upwards [ae_acceptanceModifiedTrajectory] with ξ hξ
    rw [hξ]
  · intro n
    exact acceptanceModifiedTrajectory_hpair _ rfl n

example : ¬ ∀ ξ, acceptanceModifiedTrajectory ξ 0 = 0 := by
  intro h
  have h0 := h 0
  norm_num [acceptanceModifiedTrajectory] at h0

example : (Measure.dirac (1 : ℝ)) {0} = 0 ∧ ({0} : Set ℝ).Nonempty := by
  simp

/-- The exact signature, including the almost-sure time-zero premise. -/
example : type_of% @CompetingClocksAux.map_eq_trajMeasure_of_pair_law :=
  @CompetingClocksAux.map_eq_trajMeasure_of_pair_law

end BGW.Probability
