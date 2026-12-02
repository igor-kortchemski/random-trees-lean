/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxClock
import BGW.Fragmentation.CayleyCutComparisonAuxRace

/-! Strict ordering of absolute edge and stop deadlines under the common clock law. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory BGW.Probability
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- The absolute time at which a call with the given origin becomes active. -/
def CayleyCutComparisonAux.activationTime {n : ℕ} (c : CayleyClockLabel n → ℝ)
    (start : Option (Sym2 (Fin n))) : ℝ :=
  start.elim 0 (fun e => c (.inl e))

/-- Almost surely, source clocks and their call-relative stop deadlines have no ties. -/
theorem CayleyCutComparisonAux.ae_cayleyClockSource_no_ties {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ c ∂cayleyClockSourceLaw n lam,
      Function.Injective c ∧
        (∀ (x : Fin n) (start : Option (Sym2 (Fin n))) (e : Sym2 (Fin n)),
          CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠ c (.inl e)) ∧
        (∀ (x y : Fin n), x ≠ y → ∀ start finish : Option (Sym2 (Fin n)),
          CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠
            CayleyCutComparisonAux.activationTime c finish + c (.inr y)) := by
  classical
  have hedge : ∀ᵐ c ∂cayleyClockSourceLaw n lam,
      ∀ (x : Fin n) (start : Option (Sym2 (Fin n))) (e : Sym2 (Fin n)),
        CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠ c (.inl e) := by
    simp only [ae_all_iff]
    intro x start e
    let l : CayleyClockLabel n := .inr x
    let edge (z : Sym2 (Fin n)) : {j : CayleyClockLabel n // j ≠ l} :=
      ⟨.inl z, by simp [l]⟩
    let act (v : {j : CayleyClockLabel n // j ≠ l} → ℝ) :=
      start.elim 0 (fun e => v (edge e))
    have ha : Measurable act := by
      cases start
      · exact measurable_const
      · exact measurable_pi_apply _
    filter_upwards [CayleyCutComparisonAux.ae_clock_ne_rest l hlam
      ((measurable_pi_apply (edge e)).sub ha)] with c hc
    have hact : act (fun j => c j.val) =
        CayleyCutComparisonAux.activationTime c start := by cases start <;> rfl
    change c (.inr x) ≠ c (.inl e) - act (fun j => c j.val) at hc
    rw [hact] at hc
    exact fun h => hc (by linarith)
  have hstop : ∀ᵐ c ∂cayleyClockSourceLaw n lam,
      ∀ (x y : Fin n), x ≠ y → ∀ start finish : Option (Sym2 (Fin n)),
        CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠
          CayleyCutComparisonAux.activationTime c finish + c (.inr y) := by
    apply ae_all_iff.mpr
    intro x
    apply ae_all_iff.mpr
    intro y
    by_cases hxy : x = y
    · exact Filter.Eventually.of_forall (fun _ h => (h hxy).elim)
    · have hOne (start finish : Option (Sym2 (Fin n))) : ∀ᵐ c ∂cayleyClockSourceLaw n lam,
          CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠
          CayleyCutComparisonAux.activationTime c finish + c (.inr y) := by
        let l : CayleyClockLabel n := .inr x
        let edge (z : Sym2 (Fin n)) : {j : CayleyClockLabel n // j ≠ l} :=
          ⟨.inl z, by simp [l]⟩
        let stop : {j : CayleyClockLabel n // j ≠ l} := ⟨.inr y, by
          intro h
          exact hxy ((Sum.inr_injective h).symm)⟩
        let act (a : Option (Sym2 (Fin n))) (v : {j : CayleyClockLabel n // j ≠ l} → ℝ) :=
          a.elim 0 (fun e => v (edge e))
        have ha (a : Option (Sym2 (Fin n))) : Measurable (act a) := by
          cases a
          · exact measurable_const
          · exact measurable_pi_apply _
        filter_upwards [CayleyCutComparisonAux.ae_clock_ne_rest l hlam
          (((ha finish).add (measurable_pi_apply stop)).sub (ha start))] with c hc
        have hact (a : Option (Sym2 (Fin n))) :
            act a (fun j => c j.val) =
              CayleyCutComparisonAux.activationTime c a := by cases a <;> rfl
        change c (.inr x) ≠ act finish (fun j => c j.val) + c (.inr y) -
          act start (fun j => c j.val) at hc
        rw [hact finish, hact start] at hc
        exact fun h => hc (by linarith)
      exact ((ae_all_iff.mpr fun start => ae_all_iff.mpr (hOne start))).mono (fun _ h _ => h)
  exact (independent_exponential_no_ties (fun _ : CayleyClockLabel n => lam)
    (fun _ => hlam)).and (hedge.and hstop)


/-- Edges keep their original deadline. A stop begins at the cut activating its call. -/
def CayleyCutComparisonAux.replayDeadline {n : ℕ} (ξ : CayleyClockLabel n → ℝ)
    (start : Option (Sym2 (Fin n))) : CayleyClockLabel n → ℝ
  | .inl e => ξ (.inl e)
  | .inr x => start.elim 0 (fun e => ξ (.inl e)) + ξ (.inr x)

/-- Almost surely two distinct clock labels have distinct deadlines for any call origins. -/
theorem CayleyCutComparisonAux.ae_replayDeadline_ne {n k : ℕ}
    {μ : Measure (CommonClockRun n k)} {targets : Fin k → Fin n} {lam : ℝ}
    (hμ : CommonClockLaw μ targets lam) (hlam : 0 < lam) :
    ∀ᵐ r ∂μ, ∀ a b l l', l ≠ l' → replayDeadline r.clocks a l ≠ replayDeadline r.clocks b l' := by
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  have hm : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hp := hm.fst.prodMk (hm.snd.fst.prodMk hm.snd.snd.snd)
  have hmClock : Measurable (fun r : CommonClockRun n k => r.clocks) := hm.snd.snd.snd
  apply ae_of_ae_map (μ := μ) hmClock.aemeasurable
    (p := fun ξ => ∀ a b l l', l ≠ l' → replayDeadline ξ a l ≠ replayDeadline ξ b l')
  rw [← show (Prod.snd ∘ Prod.snd) ∘
    (fun r : CommonClockRun n k => (r.input, r.targets, r.clocks)) =
      (fun r => r.clocks) from rfl, ← Measure.map_map (measurable_snd.comp measurable_snd) hp,
    hμ.2.1, ← Measure.map_map measurable_snd measurable_snd, cayleyInputClockLaw,
    Measure.map_snd_prod, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod]
  apply Measure.ae_smul_measure
  apply Measure.ae_smul_measure
  filter_upwards [CayleyCutComparisonAux.ae_cayleyClockSource_no_ties hlam] with ξ h a b l l' hne
  cases l with
  | inl e =>
    cases l' with
    | inl f => exact fun he => hne (h.1 he)
    | inr y => exact (h.2.1 y b e).symm
  | inr x =>
    cases l' with
    | inl f => exact h.2.1 x a f
    | inr y => exact h.2.2 x y (fun he => hne (congrArg Sum.inr he)) a b

end

end BGW.Fragmentation
