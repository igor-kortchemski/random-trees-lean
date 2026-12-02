/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCutFiltration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Conditional probabilities at a marked cut

On a cut cell the conditional probability is computed by retaining the observed past
and integrating the event over fresh daughter records.
-/

public section

noncomputable section

open BGW.LocallyFinite MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem section_likelihood_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (Q : Measure β) [IsProbabilityMeasure Q]
    {A : Set (α × β)} (hA : MeasurableSet A) :
    Measurable (fun x => (Q (Prod.mk x ⁻¹' A)).toReal) :=
  (measurable_measure_prodMk_left hA).ennreal_toReal

private theorem section_likelihood_integral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (L : Measure α) (Q : Measure β)
    [IsProbabilityMeasure Q] {A : Set (α × β)} (hA : MeasurableSet A) :
    ∫ x, (Q (Prod.mk x ⁻¹' A)).toReal ∂L = (L.prod Q).real A := by
  rw [MeasureTheory.integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _), measureReal_def, Measure.prod_apply hA]

private theorem condExp_indicator_on_cell {Ω α β γ : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [mγ : MeasurableSpace γ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (Q : Measure β) [IsProbabilityMeasure Q]
    {obs : Ω → γ} (ho : Measurable obs) {p : Ω → α} (hp : Measurable p)
    {d : Ω → β} (hd : Measurable d) {E B : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap obs mγ] E) (hB : MeasurableSet B)
    (read : α → γ) (hr : Measurable read) (hread : ∀ x ∈ E, obs x = read (p x))
    (decode : γ → α) (hdecode : Measurable decode) (hdec : ∀ x ∈ E, decode (obs x) = p x)
    (hprod : (μ.restrict E).map (fun x => (p x, d x)) = ((μ.restrict E).map p).prod Q)
    {A : Set (α × β)} (hA : MeasurableSet A)
    (hfactor : ∀ x ∈ E, x ∈ B ↔ (p x, d x) ∈ A) :
    ∀ᵐ x ∂μ, x ∈ E →
      (μ[B.indicator (1 : Ω → ℝ) | MeasurableSpace.comap obs mγ]) x =
        (Q (Prod.mk (p x) ⁻¹' A)).toReal := by
  let m := MeasurableSpace.comap obs mγ
  let _ := mΩ
  have hm : m ≤ mΩ := ho.comap_le
  have hE₀ : MeasurableSet E := hm _ hE
  let q (z : α) := (Q (Prod.mk z ⁻¹' A)).toReal
  let f (x : Ω) := q (decode (obs x))
  let g := E.indicator f
  have hq : Measurable q := section_likelihood_measurable Q hA
  have hg : @Measurable Ω ℝ m inferInstance g := (hq.comp (hdecode.comp (by
    intro s hs
    exact ⟨s, hs, rfl⟩))).indicator hE
  have hq₀ (x : α) : 0 ≤ q x := ENNReal.toReal_nonneg
  have hq₁ (x : α) : q x ≤ 1 := by
    change (Q _).toReal ≤ (1 : ℝ≥0∞).toReal
    exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).mono'
    (hg.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ fun x => by
      by_cases hx : x ∈ E
      · simpa [g, f, hx, abs_of_nonneg (hq₀ _)] using hq₁ (decode (obs x))
      · simp [g, hx])
  have hi : Integrable (B.indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator hB
  have hj : Integrable (E.indicator (B.indicator (1 : Ω → ℝ))) μ := hi.indicator hE₀
  have heq : g =ᵐ[μ] μ[E.indicator (B.indicator (1 : Ω → ℝ)) | m] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hj
      (fun _ _ _ => hgi.integrableOn) _ hg.stronglyMeasurable.aestronglyMeasurable
    intro S hS _
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    let U := read ⁻¹' T
    let R := U ×ˢ (univ : Set β)
    let L := (μ.restrict E).map p
    have hU : MeasurableSet U := hT.preimage hr
    have hR : MeasurableSet R := hU.prod MeasurableSet.univ
    have hI : obs ⁻¹' T ∩ E = p ⁻¹' U ∩ E := by
      ext x
      exact and_congr_left fun hx => by simp [U, hread x hx]
    have hL : ((μ.restrict E).restrict (p ⁻¹' U)).map p = L.restrict U :=
      (Measure.restrict_map hp hU).symm
    have hset : (μ.restrict (obs ⁻¹' T ∩ E)) B = (L.prod Q) (A ∩ R) := by
      rw [hI, ← Measure.restrict_restrict (hU.preimage hp), Measure.restrict_apply hB]
      calc
        (μ.restrict E) (B ∩ p ⁻¹' U) =
          (μ.restrict E) ((fun x => (p x, d x)) ⁻¹' (A ∩ R)) := by
          rw [Measure.restrict_apply (hB.inter (hU.preimage hp)),
            Measure.restrict_apply ((hA.inter hR).preimage (hp.prodMk hd))]
          congr 1
          ext x
          constructor
          · rintro ⟨⟨hxB, hxU⟩, hxE⟩
            exact ⟨⟨(hfactor x hxE).mp hxB, ⟨hxU, mem_univ _⟩⟩, hxE⟩
          · rintro ⟨⟨hxA, hxU, _⟩, hxE⟩
            exact ⟨⟨(hfactor x hxE).mpr hxA, hxU⟩, hxE⟩
        _ = (L.prod Q) (A ∩ R) := by
          rw [← Measure.map_apply (hp.prodMk hd) (hA.inter hR), hprod]
    have hsect : (fun z => (Q (Prod.mk z ⁻¹' (A ∩ R))).toReal) = U.indicator q := by
      funext z
      by_cases hz : z ∈ U
      · have : Prod.mk z ⁻¹' (A ∩ R) = Prod.mk z ⁻¹' A := by ext; simp [R, hz]
        simp [this, q, hz]
      · have : Prod.mk z ⁻¹' (A ∩ R) = ∅ := by ext; simp [R, hz]
        simp [this, hz]
    calc
      ∫ x in obs ⁻¹' T, g x ∂μ = ∫ x in obs ⁻¹' T ∩ E, f x ∂μ := by
        change (∫ x in obs ⁻¹' T, E.indicator f x ∂μ) = _
        rw [integral_indicator hE₀, Measure.restrict_restrict hE₀, inter_comm]
      _ = ∫ x in obs ⁻¹' T ∩ E, q (p x) ∂μ := by
        apply setIntegral_congr_fun ((hT.preimage ho).inter hE₀)
        exact fun x hx => congrArg q (hdec x hx.2)
      _ = ∫ z in U, q z ∂L := by
        rw [hI, ← Measure.restrict_restrict (hU.preimage hp), ← hL,
          integral_map hp.aemeasurable hq.aestronglyMeasurable]
      _ = (L.prod Q).real (A ∩ R) := by
        rw [← integral_indicator hU, ← hsect, section_likelihood_integral L Q (hA.inter hR)]
      _ = ∫ x in obs ⁻¹' T, E.indicator (B.indicator (1 : Ω → ℝ)) x ∂μ := by
        rw [integral_indicator hE₀, Measure.restrict_restrict hE₀,
          inter_comm E (obs ⁻¹' T), integral_indicator_one hB, measureReal_def,
          measureReal_def, hset]
  filter_upwards [heq, condExp_indicator hi hE] with x hx hx' hxE
  rw [hx', indicator_of_mem hxE] at hx
  simpa [g, f, hxE, hdec x hxE, q] using hx.symm

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
variable [IsProbabilityMeasure M.law]

/-- The conditional expectation of an event factored on a cut cell is the daughter product
probability with the past data fixed. -/
theorem cutCell_condExp_indicator
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    {ω : Ω} (t : ℝ) (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    {B : Set Ω} (hB : MeasurableSet B) :
    let P := bornBy M t ω
    let D := comingGeneration M t ω
    let X := fun (u : Address) (η : Ω) => (M.reproduction u η, χ η u)
    let past := fun (η : Ω) (u : P) => X u η
    let daughters := fun (η : Ω) (p : D × Address) => X (p.1.val ++ p.2) η
    ∀ (A : Set ((P → Reproduction × (ℝ → ℝ)) × (D × Address → Reproduction × (ℝ → ℝ)))),
      MeasurableSet A →
      (∀ η, (fun u => M.reproduction u η) ∈ cutCell t P D →
        (η ∈ B ↔ (past η, daughters η) ∈ A)) →
      ∀ᵐ η ∂M.law, (fun u => M.reproduction u η) ∈ cutCell t P D →
        (M.law[B.indicator (1 : Ω → ℝ) |
          (cutFiltration (fun _ => 0) M (fun u η => χ η u)
            ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1) t]) η =
          ((Measure.infinitePi fun _ : D × Address => M.law.map (X []))
            (Prod.mk (past η) ⁻¹' A)).toReal := by
  intro P D X past daughters A hA hfactor
  have hX := ((regularCharacteristic_iff M χ).mp hχ).2.2.2.1
  let obs := cutObservation (fun _ => (0 : ℝ)) M (fun u η => χ η u) t
  let E := {η : Ω | (fun u => M.reproduction u η) ∈ cutCell t P D}
  let decode (y : Address → Bool × (Reproduction × (ℝ → ℝ))) (u : P) := (y u).2
  have hread (η : Ω) (hη : η ∈ E) : obs η = readCut (fun _ => 0) P (past η) := by
    have he : cutPast t (fun u => M.reproduction u η) = P := hη.1
    exact congrArg
      (fun R : Set Address => readCut (fun _ => 0) R (fun u => X u η)) he
  refine condExp_indicator_on_cell M.law _ (obs := obs) (measurable_cutObservation _ M _ hX t)
    (p := past) (Measurable.of_eval fun u => hX u)
    (d := daughters) (Measurable.of_eval fun p => hX (p.1.val ++ p.2)) ?_ hB
    _ (measurable_readCut _ P) hread decode ?_ ?_
    (cutCell_past_daughter_product M χ hχ t hpos) hA hfactor
  · exact cutCell_measurableSet_cutFiltration _ M _ hX t P D
  · exact Measurable.of_eval fun u => measurable_snd.comp (measurable_pi_apply (u : Address))
  · intro η hη
    funext u
    rw [hread η hη]
    simp [decode, readCut, u.2]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
