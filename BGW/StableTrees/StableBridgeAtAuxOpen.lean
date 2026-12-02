/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.StableBridgeAtAuxPrefix
import BGW.StableTrees.BridgeProjectiveMarginal
import BGW.StableTrees.StableProcessReversal
import BGW.StableTrees.StableBridgeClosed

/-!
# Open arbitrary-endpoint stable bridges

Node-local projective extension, weighted prefix reversal and endpoint marginal formulas.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
open BGW.Skorokhod


variable {lam : ℝ}

namespace BGW.StableTrees.StableBridgeAt

/-- The tilted prefix probability law on its valid stable branch; otherwise the fallback is
`P (bridgeHorizon n)`. -/
noncomputable def bridgePrefixProb (θ lam : ℝ)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ)) (n : ℕ) :
    ProbabilityMeasure (D (bridgeHorizon n) ℝ) := by
  classical
  exact if h : (1 < θ ∧ θ ≤ 2) ∧
      IsStableLevyLaw θ (bridgeHorizon n) (P (bridgeHorizon n)) then
    ⟨bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)),
      isProbabilityMeasure_bridgePrefixLaw h.1 (bridgeHorizon_pos n) (bridgeHorizon_lt_one n) h.2⟩
  else P (bridgeHorizon n)

/-- Under the hypotheses, `bridgePrefixProb` is the tilted prefix law. -/
theorem coe_bridgePrefixProb {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a)) (n : ℕ) :
    (bridgePrefixProb θ lam P n : Measure (D (bridgeHorizon n) ℝ)) =
      bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)) := by
  classical
  simp [bridgePrefixProb, hθ, hP _ (bridgeHorizon_pos n) (bridgeHorizon_lt_one n)]

/-- The tilted prefixes are compatible (from `bridgePrefix_consistent`). -/
theorem bridgePrefixProb_compatible {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a))
    (n : ℕ) :
    (bridgePrefixProb θ lam P (n + 1)).map
        (restrict (strictMono_bridgeHorizon.monotone (Nat.le_succ n))) =
      bridgePrefixProb θ lam P n := by
  apply Subtype.ext
  change Measure.map (BGW.Skorokhod.restrict
    (strictMono_bridgeHorizon.monotone (Nat.le_succ n)))
    (bridgePrefixProb θ lam P (n + 1) : Measure (D (bridgeHorizon (n + 1)) ℝ)) =
      (bridgePrefixProb θ lam P n : Measure (D (bridgeHorizon n) ℝ))
  simp only [coe_bridgePrefixProb hθ P hP]
  exact bridgePrefix_consistent hθ (bridgeHorizon_pos n)
    (strictMono_bridgeHorizon.monotone (Nat.le_succ n)) (bridgeHorizon_lt_one (n + 1))
    (hP _ (bridgeHorizon_pos n) (bridgeHorizon_lt_one n))
    (hP _ (bridgeHorizon_pos (n + 1)) (bridgeHorizon_lt_one (n + 1)))

/-- **Projective bridge: existence and uniqueness.** There is exactly one law on the open
bridge carrier whose `n`-th coordinate has the tilted law `w_{a_n} · P_{a_n}`. -/
theorem exists_unique_bridgeOpenLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a)) :
    ∃! Q : ProbabilityMeasure BridgeOpen,
      ∀ n, (Q : Measure BridgeOpen).map (CompatiblePaths.coord n) =
        bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
          (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)) := by
  simpa only [coe_bridgePrefixProb hθ P hP] using
    exists_unique_compatiblePathLaw bridgeHorizon strictMono_bridgeHorizon bridgeHorizon_pos
      (bridgePrefixProb θ lam P) (bridgePrefixProb_compatible hθ P hP)


/-- **The open stable bridge law.** The `exists_unique_bridgeOpenLaw` witness for
`P = stableProcessLaw θ`; junk value (Dirac at the zero family) for `θ ∉ (1,2]`. -/
noncomputable def bridgeOpenLaw (θ lam : ℝ) : ProbabilityMeasure BridgeOpen :=
  if hθ : 1 < θ ∧ θ ≤ 2 then
    Classical.choose (exists_unique_bridgeOpenLaw (lam := lam) hθ (fun a => stableProcessLaw θ a)
      (fun _ ha _ => isStableLevyLaw_stableProcessLaw hθ ha)).exists
  else ⟨Measure.dirac BGW.StableTrees.BridgeOpen.zero, inferInstance⟩

/-- Prefix characterization of the open stable bridge. -/
theorem map_coord_bridgeOpenLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (n : ℕ) :
    (bridgeOpenLaw θ lam : Measure BridgeOpen).map (CompatiblePaths.coord n) =
      bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (stableProcessLaw θ (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)) := by
  classical
  have heq : bridgeOpenLaw θ lam = Classical.choose (exists_unique_bridgeOpenLaw (lam := lam) hθ
      (fun a => stableProcessLaw θ a)
      (fun _ ha _ => isStableLevyLaw_stableProcessLaw hθ ha)).exists := by
    exact dite_eq_left hθ
  rw [heq]
  exact (Classical.choose_spec (exists_unique_bridgeOpenLaw (lam := lam) hθ
    (fun a => stableProcessLaw θ a)
    (fun _ ha _ => isStableLevyLaw_stableProcessLaw hθ ha)).exists) n

/-- Uniqueness of the open stable bridge law by its prefixes. -/
theorem eq_bridgeOpenLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {Q : ProbabilityMeasure BridgeOpen}
    (hQ : ∀ n, (Q : Measure BridgeOpen).map (CompatiblePaths.coord n) =
      bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (stableProcessLaw θ (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ))) :
    Q = bridgeOpenLaw θ lam := by
  exact (exists_unique_bridgeOpenLaw (lam := lam) hθ (fun a => stableProcessLaw θ a)
    (fun _ ha _ => isStableLevyLaw_stableProcessLaw hθ ha)).unique hQ
      (map_coord_bridgeOpenLaw hθ)



/-- The bridge prefix is absolutely continuous with respect to its underlying path law. -/
theorem bridgePrefixLaw_absolutelyContinuous (θ a : ℝ) (ha : 0 ≤ a)
    (P : Measure (D a ℝ)) : bridgePrefixLaw θ lam a ha P ≪ P :=
  withDensity_absolutelyContinuous _ _

/-- A bridge prefix starts at zero almost surely. -/
theorem bridgePrefixLaw_ae_zero {θ a : ℝ} (ha : 0 ≤ a)
    {P : ProbabilityMeasure (D a ℝ)} (hP : IsStableLevyLaw θ a P) :
    ∀ᵐ f ∂bridgePrefixLaw θ lam a ha (P : Measure (D a ℝ)), f ⟨0, le_rfl, ha⟩ = 0 :=
  (bridgePrefixLaw_absolutelyContinuous θ a ha P).ae_le (hP.start ha)


/-- Reversal centered at the prefix endpoint preserves the tilted prefix law. -/
theorem map_reverseIncrements_bridgePrefixLaw {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (ha : 0 < a) {P : ProbabilityMeasure (D a ℝ)} (hP : IsStableLevyLaw θ a P) :
    (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
      bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ)) := by
  classical
  let R := reverseIncrements ha.le
  let w : D a ℝ → ℝ≥0∞ := fun f => ENNReal.ofReal (bridgePrefixWeight θ lam a ha.le f)
  have hR : Measurable R := measurable_reverseIncrements ha.le
  have hw : Measurable w := (measurable_bridgePrefixWeight hθ ha.le).ennreal_ofReal
  have hmap : (P : Measure (D a ℝ)).map R = (P : Measure (D a ℝ)) :=
    congrArg (fun Q : ProbabilityMeasure (D a ℝ) => (Q : Measure (D a ℝ)))
      (hP.map_reverseIncrements hθ ha)
  have hweight : ∀ᵐ f ∂(P : Measure (D a ℝ)), w (R f) = w f := by
    filter_upwards [hP.start ha.le] with f hf
    have hbot : IsBot (⟨0, le_rfl, ha.le⟩ : Set.Icc (0 : ℝ) a) := fun t => t.property.1
    have hleft := leftLim_eq_of_isBot (f := f) hbot
    have hend : R f ⟨a, ha.le, le_rfl⟩ = f ⟨a, ha.le, le_rfl⟩ := by
      dsimp [R]
      rw [reverseIncrements_apply]
      simp only [sub_self, hleft, hf, sub_zero]
    simp only [w, bridgePrefixWeight, hend]
  apply Measure.ext
  intro A hA
  change ((P : Measure (D a ℝ)).withDensity w).map R A =
    ((P : Measure (D a ℝ)).withDensity w) A
  rw [Measure.map_apply hR hA, withDensity_apply _ (hR hA), withDensity_apply _ hA]
  calc
    (∫⁻ f in R ⁻¹' A, w f ∂(P : Measure (D a ℝ))) =
        ∫⁻ f, A.indicator w (R f) ∂(P : Measure (D a ℝ)) := by
      rw [← lintegral_indicator (hR hA)]
      apply lintegral_congr_ae
      filter_upwards [hweight] with f hf
      by_cases hmem : R f ∈ A <;> simp [hmem, hf]
    _ = ∫⁻ f, A.indicator w f ∂(P : Measure (D a ℝ)).map R :=
      (lintegral_map (hw.indicator hA) hR).symm
    _ = ∫⁻ f in A, w f ∂(P : Measure (D a ℝ)) := by
      rw [hmap, lintegral_indicator hA]

/-- Every strict prefix of an abstract projective bridge has the tilted law. -/
theorem map_prefix_bridgeOpen {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (P : ∀ a : ℝ, ProbabilityMeasure (D a ℝ))
    (hP : ∀ a, 0 < a → a < 1 → IsStableLevyLaw θ a (P a))
    (Q : ProbabilityMeasure BridgeOpen)
    (hQ : ∀ n, (Q : Measure BridgeOpen).map (CompatiblePaths.coord n) =
      bridgePrefixLaw θ lam (bridgeHorizon n) (bridgeHorizon_pos n).le
        (P (bridgeHorizon n) : Measure (D (bridgeHorizon n) ℝ)))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (Q : Measure BridgeOpen).map (BridgeOpen.prefix a ha1) =
      bridgePrefixLaw θ lam a ha.le (P a : Measure (D a ℝ)) := by
  change (Q : Measure BridgeOpen).map
    (restrict (Nat.find_spec (exists_bridgeHorizon_ge ha1)) ∘
      CompatiblePaths.coord (Nat.find (exists_bridgeHorizon_ge ha1))) = _
  rw [← Measure.map_map (measurable_restrict _)
    (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon _), hQ]
  exact bridgePrefix_consistent hθ ha (Nat.find_spec (exists_bridgeHorizon_ge ha1))
    (bridgeHorizon_lt_one _) (hP a ha ha1)
    (hP _ (bridgeHorizon_pos _) (bridgeHorizon_lt_one _))

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞}
    (hw : Measurable w) :
    (μ.withDensity (w ∘ f)).map f = (μ.map f).withDensity w := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hf hA, withDensity_apply _ (hf hA), withDensity_apply _ hA,
    ← lintegral_indicator (hf hA), ← lintegral_indicator hA,
    lintegral_map (hw.indicator hA) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ A <;> simp [hx]

/-- The endpoint marginal of a tilted prefix has the product of the two increment densities. -/
theorem map_endpoint_bridgePrefixLaw {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    (ha : 0 < a) {P : ProbabilityMeasure (D a ℝ)} (hP : IsStableLevyLaw θ a P) :
    (bridgePrefixLaw θ lam a ha.le (P : Measure (D a ℝ))).map
        (fun f => f ⟨a, ha.le, le_rfl⟩) =
      volume.withDensity (fun x => ENNReal.ofReal (stableDensityAt θ a x) *
        ENNReal.ofReal (stableDensityAt θ (1 - a) (lam - x) / Scalar.stableDensity θ lam)) := by
  have hPeq : P = stableProcessLaw θ a :=
    hP.unique hθ ha (isStableLevyLaw_stableProcessLaw hθ ha)
  let e : D a ℝ → ℝ := fun f => f ⟨a, ha.le, le_rfl⟩
  let w : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (stableDensityAt θ (1 - a) (lam - x) / Scalar.stableDensity θ lam)
  have he : Measurable e := BGW.Skorokhod.measurable_eval _
  have hw : Measurable w :=
    (((stableDensityAt_continuous hθ).measurable.comp
      (measurable_const.sub measurable_id)).div_const _).ennreal_ofReal
  change ((P : Measure (D a ℝ)).withDensity (w ∘ e)).map e = _
  rw [map_withDensity_comp _ he hw, hPeq,
    map_eval_stableProcessLaw hθ ha _ ha, stableLawAt_eq_withDensity hθ ha]
  exact (withDensity_mul volume (stableDensityAt_continuous hθ).measurable.ennreal_ofReal hw).symm

end BGW.StableTrees.StableBridgeAt
