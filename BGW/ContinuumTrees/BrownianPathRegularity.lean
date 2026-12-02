/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianPathRegularityOscillation
public import BGW.ContinuumTrees.BrownianPathRegularityMinima
public import BGW.ContinuumTrees.VervaatBridge

/-!
# Brownian-path regularity

Almost-sure local-minimum regularity of the constructed Vervaat bridge, together with its
path-only oscillation, minimum-separation, rotation, and Lusin-image prerequisites. This module
is the lower supplier formerly implemented in the lamination layer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace BGW.ContinuumTrees.BrownianAux

open BGW.ContinuumTrees

open BGW.ContinuumTrees

open Classical in
/-- The Vervaat transform extended by the identity to paths that are not loops. -/
noncomputable def vervaatTotal (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  if hx : f ∈ {g : C(unitInterval, ℝ) | g 0 = g 1} then Vervaat.vervaat ⟨f, hx⟩ else f

theorem measurable_vervaatTotal : Measurable vervaatTotal := by
  classical
  unfold vervaatTotal
  refine Measurable.dite (f := fun y => Vervaat.vervaat ⟨y.1, y.2⟩) (g := fun y => y.1)
    (Vervaat.measurable_vervaat.comp (measurable_subtype_coe.subtype_mk (h := fun x => x.2)))
    measurable_subtype_coe
    (isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1)).measurableSet

theorem vervaatTotal_apply {f : C(unitInterval, ℝ)} (hloop : f 0 = f 1) (t : unitInterval) :
    vervaatTotal f t =
      f (Coding.circularShift (Vervaat.firstMinimum f) t) - Coding.intervalMin f 0 1 := by
  unfold vervaatTotal
  split_ifs with hx
  · rfl
  · exact (hx hloop).elim

/-- The constructed Vervaat law is the image of the bridge law under the total Vervaat map. -/
theorem vervaatBridge_law_eq_map :
    (VervaatBridge.law : Measure C(unitInterval, ℝ)) =
      (BrownianBridge.law : Measure C(unitInterval, ℝ)).map vervaatTotal := by
  rw [VervaatBridge.coe_law, BrownianBridge.coe_law,
    Measure.map_map measurable_vervaatTotal BrownianBridge.measurable_path]
  congr 1
  funext ω
  change VervaatBridge.path ω = vervaatTotal (BrownianBridge.path ω)
  unfold vervaatTotal
  split_ifs with hx
  · rfl
  · exact (hx ((BrownianBridge.path_zero ω).trans (BrownianBridge.path_one ω).symm)).elim

/-- Bridge paths whose regularity passes to the Vervaat transform. -/
def GoodBridgePath (f : C(unitInterval, ℝ)) : Prop :=
  f 0 = f 1 ∧
    (∀ a b c d : Set.Icc (0 : ℚ) 1,
      (a : ℝ) ≤ b → (b : ℝ) < c → (c : ℝ) ≤ d → (d : ℝ) < 1 →
      Coding.intervalMin f (ratTime a) (ratTime b) ≠
        Coding.intervalMin f (ratTime c) (ratTime d)) ∧
    (∀ q : Set.Icc (0 : ℚ) 1, (q : ℝ) < 1 → ∀ b : unitInterval, ratTime q < b →
      Coding.intervalMin f (ratTime q) b ≠ f (ratTime q)) ∧
    (∀ q : Set.Icc (0 : ℚ) 1, (q : ℝ) < 1 → ∀ b : unitInterval, ratTime q < b →
      ∃ t ∈ Icc (ratTime q) b, f (ratTime q) < f t)

/-- Almost every Brownian-bridge path is a `GoodBridgePath`: it is a loop (`f 0 = f 1`), its minima
over separated rational windows are distinct, and at every rational time before `1` it oscillates
on both sides, dropping strictly below and rising strictly above its value in every window to the
right. -/
theorem ae_goodBridgePath :
    ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)), GoodBridgePath f := by
  have hdown : ∀ q : Set.Icc (0 : ℚ) 1,
      ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)), (q : ℝ) < 1 →
        ∀ b : unitInterval, ratTime q < b →
          Coding.intervalMin f (ratTime q) b ≠ f (ratTime q) := by
    intro q
    by_cases hq : (q : ℝ) < 1
    · filter_upwards [ae_bridge_intervalMin_ne_left (ratTime q) hq] with f hf _
      exact hf
    · exact ae_of_all _ fun _ hq' => (hq hq').elim
  have hup : ∀ q : Set.Icc (0 : ℚ) 1,
      ∀ᵐ f ∂(BrownianBridge.law : Measure C(unitInterval, ℝ)), (q : ℝ) < 1 →
        ∀ b : unitInterval, ratTime q < b → ∃ t ∈ Icc (ratTime q) b, f (ratTime q) < f t := by
    intro q
    by_cases hq : (q : ℝ) < 1
    · filter_upwards [ae_bridge_exists_gt_left (ratTime q) hq] with f hf _
      exact hf
    · exact ae_of_all _ fun _ hq' => (hq hq').elim
  filter_upwards [BrownianBridge.ae_endpoints, ae_rational_intervalMin_ne,
    ae_all_iff.mpr hdown, ae_all_iff.mpr hup] with f hend hdist hd hu
  exact ⟨hend.1.trans hend.2.symm, hdist, hd, hu⟩

/-- The Vervaat transform of a good bridge path has distinct and dense interior local minima. -/
theorem regular_vervaatTotal {f : C(unitInterval, ℝ)} (hf : GoodBridgePath f) :
    (∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin (vervaatTotal f) s → IsLocalMin (vervaatTotal f) t →
        vervaatTotal f s = vervaatTotal f t → s = t) ∧
    (∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin (vervaatTotal f) s) := by
  obtain ⟨hloop, hrat, hdown, hup⟩ := hf
  let q₀ : Set.Icc (0 : ℚ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hq₀ : ratTime q₀ = 0 := Subtype.ext (by simp [q₀, ratTime])
  have hzero : ¬ IsLocalMin f 0 := by
    apply not_isLocalMin_zero f
    intro b hb
    have h := hdown q₀ (by simp [q₀]) b (by rw [hq₀]; exact hb)
    rwa [hq₀] at h
  exact regularLocalMinima_rotate f hloop (distinctLocalMinima_of_rational f hrat)
    (denseLocalMinima_of_oscillation f hdown hup) (fun _ _ h0 _ _ => hzero h0)
    (Vervaat.firstMinimum f)
    (vervaatTotal f) (Coding.intervalMin f 0 1) (vervaatTotal_apply hloop)

/-- Almost every Vervaat bridge path has distinct and dense interior local minima. -/
theorem ae_regular_vervaatBridge :
    ∀ᵐ (e : C(unitInterval, ℝ)) ∂(VervaatBridge.law : Measure C(unitInterval, ℝ)),
      (∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
        IsLocalMin e s → IsLocalMin e t → e s = e t → s = t) ∧
      (∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin e s) := by
  let μ : Measure C(unitInterval, ℝ) := BrownianBridge.law
  let G : Set C(unitInterval, ℝ) := {f | GoodBridgePath f}
  let A : Set C(unitInterval, ℝ) := (toMeasurable μ Gᶜ)ᶜ
  have hA : MeasurableSet A := (measurableSet_toMeasurable μ Gᶜ).compl
  have hAG : A ⊆ G := fun f hf => by
    by_contra hfG
    exact hf (subset_toMeasurable μ Gᶜ hfG)
  have hAc : μ Aᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp ae_goodBridgePath
  have himage := ae_map_mem_image μ measurable_vervaatTotal hA hAc
  rw [vervaatBridge_law_eq_map]
  filter_upwards [himage] with e he
  obtain ⟨f, hfA, rfl⟩ := he
  exact regular_vervaatTotal (hAG hfA)

end BGW.ContinuumTrees.BrownianAux
