/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableBridgeClosed
import all BGW.StableTrees.StableBridgeAtAuxPrefix
import all BGW.StableTrees.StableBridgeAtAuxOpen
import all BGW.StableTrees.StableBridgeAtAuxClose
import all BGW.StableTrees.StableBridgeAtAuxPinning
import all BGW.StableTrees.StableBridgeAtAuxReversal

/-!
# Stable bridges ending at an arbitrary level

We construct the spectrally positive stable bridge conditioned to end at an arbitrary real level,
using its weighted strict-prefix laws. At level zero we recover the existing stable bridge.

References: [FitzsimmonsPitmanYor1992], [Chaumont1997], and [KortchemskiMarzouk2021]
(Section 3.1.2, for the density normalization).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees

/-! ### Prefix weights and prefix laws -/

/-- The prefix weight `wₐ^λ(f) = p_{1-a}(λ - f(a)) / p₁(λ)`, normalized relative to a stable
Lévy law on a strict prefix. For `1 < θ ≤ 2` and `0 < a < 1` it is a nonnegative normalized
density;
measurability and nonnegativity are stated under their own weaker time hypotheses. At a valid
index and `a = 1` the weight is `0` by totalized `Real.rpow`. For `a > 1` or an invalid index,
the real-power and density fallback formula has no density interpretation. -/
noncomputable def bridgePrefixWeightAt (θ lam a : ℝ) (ha : 0 ≤ a) (f : D a ℝ) : ℝ :=
  stableDensityAt θ (1 - a) (lam - f ⟨a, ha, le_rfl⟩) / Scalar.stableDensity θ lam

/-- The measure `P.withDensity (ENNReal.ofReal ∘ bridgePrefixWeightAt θ λ a ha)`, for an
arbitrary measure `P`. At a valid index and `a = 1` this is the zero measure. It is a probability
measure
under the stable-law and `0 < a < 1` hypotheses of `isProbabilityMeasure_bridgePrefixLawAt`;
outside the displayed weight's meaningful domain it inherits the documented fallback values.
-/
noncomputable def bridgePrefixLawAt (θ lam a : ℝ) (ha : 0 ≤ a) (P : Measure (D a ℝ)) :
    Measure (D a ℝ) :=
  P.withDensity fun f => ENNReal.ofReal (bridgePrefixWeightAt θ lam a ha f)

/-- At level zero the weight is the existing bridge prefix weight. -/
@[simp]
theorem bridgePrefixWeightAt_zero (θ a : ℝ) (ha : 0 ≤ a) :
    bridgePrefixWeightAt θ 0 a ha = bridgePrefixWeight θ a ha := by
  funext f
  simp only [bridgePrefixWeightAt, bridgePrefixWeight, zero_sub]

/-- At level zero the prefix law is the existing bridge prefix law. -/
@[simp]
theorem bridgePrefixLawAt_zero (θ a : ℝ) (ha : 0 ≤ a) (P : Measure (D a ℝ)) :
    bridgePrefixLawAt θ 0 a ha P = bridgePrefixLaw θ a ha P := by
  simp only [bridgePrefixLawAt, bridgePrefixLaw, bridgePrefixWeightAt_zero]

/-- The prefix weight is nonnegative for `a < 1`. -/
theorem bridgePrefixWeightAt_nonneg {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (ha : 0 ≤ a) (ha1 : a < 1) (f : D a ℝ) : 0 ≤ bridgePrefixWeightAt θ lam a ha f := by
  exact StableBridgeAt.bridgePrefixWeight_nonneg hθ ha ha1 f

/-- The prefix weight is measurable for the Borel σ-algebra on path space. -/
theorem measurable_bridgePrefixWeightAt {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (ha : 0 ≤ a) : Measurable (bridgePrefixWeightAt θ lam a ha) := by
  exact StableBridgeAt.measurable_bridgePrefixWeight hθ ha

/-- **Mass one.** Weighting any stable Lévy law on `[0, a]`, `0 < a < 1`, gives a probability
measure (Chapman–Kolmogorov at the level `λ`). -/
theorem isProbabilityMeasure_bridgePrefixLawAt {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (ha : 0 < a) (ha1 : a < 1) {P : ProbabilityMeasure (D a ℝ)} (hP : IsStableLevyLaw θ a P) :
    IsProbabilityMeasure (bridgePrefixLawAt θ lam a ha.le (P : Measure (D a ℝ))) := by
  exact StableBridgeAt.isProbabilityMeasure_bridgePrefixLaw hθ ha ha1 hP

/-- Reversal centered at the prefix endpoint preserves the `λ`-weighted stable prefix law.
The premise `a < 1` selects the domain of normalized strict-prefix laws. -/
@[nolint unusedArguments]
theorem map_reverseIncrements_bridgePrefixLawAt {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2)
    {lam : ℝ} (ha : 0 < a) (_ha1 : a < 1) {P : ProbabilityMeasure (D a ℝ)}
    (hP : IsStableLevyLaw θ a P) :
    (bridgePrefixLawAt θ lam a ha.le (P : Measure (D a ℝ))).map (reverseIncrements ha.le) =
      bridgePrefixLawAt θ lam a ha.le (P : Measure (D a ℝ)) := by
  exact StableBridgeAt.map_reverseIncrements_bridgePrefixLaw hθ ha hP

/-- **Consistency.** Restricting the weighted law at `b` to `[0, a]` gives the weighted law at
`a`, for `0 < a ≤ b < 1`. -/
theorem bridgePrefixAt_consistent {θ a b : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) {lam : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) {Pa : ProbabilityMeasure (D a ℝ)}
    {Pb : ProbabilityMeasure (D b ℝ)} (hPa : IsStableLevyLaw θ a Pa)
    (hPb : IsStableLevyLaw θ b Pb) :
    (bridgePrefixLawAt θ lam b (ha.le.trans hab) (Pb : Measure (D b ℝ))).map (restrict hab) =
      bridgePrefixLawAt θ lam a ha.le (Pa : Measure (D a ℝ)) := by
  exact StableBridgeAt.bridgePrefix_consistent hθ ha hab hb hPa hPb

/-! ### The closed bridge ending at `λ` -/

/-- **Existence and uniqueness.** For `1 < θ ≤ 2` and every level `λ`, exactly one law on
`D 1 ℝ` has the prefix laws `bridgePrefixLawAt θ λ a (stableProcessLaw θ a)` on every `[0, a]`,
`0 < a < 1`, and almost surely terminal value and terminal left limit `λ`. -/
theorem existsUnique_stableBridgeAtLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ) :
    ∃! Q : ProbabilityMeasure (D 1 ℝ),
      (∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
        (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
          bridgePrefixLawAt θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ))) ∧
      ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
          Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam := by
  classical
  let C : ProbabilityMeasure (D 1 ℝ) := StableBridgeAt.closedOpenLaw θ lam
  have hCp : (∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (C : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLawAt θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ))) := by
    intro a ha ha1
    exact StableBridgeAt.map_restrict_closedOpenLaw hθ lam ha ha1
      (fun {a} ha ha1 {P} hP =>
        map_reverseIncrements_bridgePrefixLawAt (a := a) (P := P) hθ ha ha1 hP)
  have hCe : ∀ᵐ f : D 1 ℝ ∂(C : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam :=
    StableBridgeAt.closedOpenLaw_endpoints hθ lam
      (fun {a} ha ha1 {P} hP =>
        map_reverseIncrements_bridgePrefixLawAt (a := a) (P := P) hθ ha ha1 hP)
  have hCend : ∀ᵐ f : D 1 ℝ ∂(C : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam := by
    filter_upwards [hCe] with f hf
    exact hf.2
  refine ⟨C, ⟨hCp, hCend⟩, ?_⟩
  intro Q hQ
  apply StableBridgeAt.unique_of_prefixes_noJump_at hQ.1 hCp
  · filter_upwards [hQ.2] with f hf
    exact hf.1.trans hf.2.symm
  · filter_upwards [hCend] with f hf
    exact hf.1.trans hf.2.symm

/-- **The stable bridge ending at `λ`**: the `θ`-stable process on `[0, 1]` conditioned on
`X₁ = λ`, as the unique law of `existsUnique_stableBridgeAtLaw`. Junk value for `θ ∉ (1, 2]`:
the Dirac mass at the constant zero path, which is also the value of `stableBridgeLaw θ` there.
-/
noncomputable def stableBridgeAtLaw (θ lam : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  if hθ : 1 < θ ∧ θ ≤ 2 then Classical.choose (existsUnique_stableBridgeAtLaw hθ lam).exists
  else ⟨Measure.dirac ⟨fun _ => 0, IsCadlag.const⟩, inferInstance⟩

/-- **Prefix characterization.** For `0 < a < 1` the restriction of the bridge ending at `λ` to
`[0, a]` is the stable law on `[0, a]` weighted by `bridgePrefixWeightAt θ λ a`. -/
theorem map_restrict_stableBridgeAtLaw {θ a : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    (ha : 0 < a) (ha1 : a < 1) :
    (stableBridgeAtLaw θ lam : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
      bridgePrefixLawAt θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)) := by
  classical
  let E := existsUnique_stableBridgeAtLaw hθ lam
  have hAt : stableBridgeAtLaw θ lam = Classical.choose E.exists := dite_eq_left hθ
  rw [hAt]
  exact (Classical.choose_spec E.exists).1 a ha ha1

/-- **Endpoints.** Almost surely the bridge starts at `0`, ends at `λ`, and has terminal left
limit `λ`. -/
theorem stableBridgeAtLaw_endpoints {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ) :
    ∀ᵐ f : D 1 ℝ ∂(stableBridgeAtLaw θ lam : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam := by
  classical
  let E := existsUnique_stableBridgeAtLaw hθ lam
  have hAt : stableBridgeAtLaw θ lam = Classical.choose E.exists := dite_eq_left hθ
  have heq : Classical.choose E.exists = StableBridgeAt.closedOpenLaw θ lam := by
    apply E.unique (Classical.choose_spec E.exists)
    refine ⟨fun a ha ha1 => StableBridgeAt.map_restrict_closedOpenLaw hθ lam ha ha1
      (fun {a} ha ha1 {P} hP =>
        map_reverseIncrements_bridgePrefixLawAt (a := a) (P := P) hθ ha ha1 hP), ?_⟩
    filter_upwards [StableBridgeAt.closedOpenLaw_endpoints hθ lam
      (fun {a} ha ha1 {P} hP =>
        map_reverseIncrements_bridgePrefixLawAt (a := a) (P := P) hθ ha ha1 hP)] with f hf
    exact hf.2
  rw [hAt, heq]
  exact StableBridgeAt.closedOpenLaw_endpoints hθ lam
    (fun {a} ha ha1 {P} hP =>
        map_reverseIncrements_bridgePrefixLawAt (a := a) (P := P) hθ ha ha1 hP)

/-- Endpoint-relative reversal preserves the stable bridge ending at `λ`. -/
theorem map_reverseIncrements_stableBridgeAtLaw {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ) :
    (stableBridgeAtLaw θ lam : Measure (D 1 ℝ)).map (reverseIncrements zero_le_one) =
      (stableBridgeAtLaw θ lam : Measure (D 1 ℝ)) := by
  exact StableBridgeAt.map_reverse_at hθ lam
    (fun a ha ha1 => map_restrict_stableBridgeAtLaw hθ lam ha ha1)
    (stableBridgeAtLaw_endpoints hθ lam)

/-- **Uniqueness, minimal endpoint form.** A law on `D 1 ℝ` with the prefix laws of the bridge
ending at `λ` on every `[0, a]`, `0 < a < 1`, and almost surely no jump at time `1`, is
`stableBridgeAtLaw θ λ` (the prefix laws force `f 1- = λ`). -/
theorem stableBridgeAtLaw_unique {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hprefix : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLawAt θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
    (hend : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ = Function.leftLim f ⟨1, zero_le_one, le_rfl⟩) :
    Q = stableBridgeAtLaw θ lam := by
  apply StableBridgeAt.unique_of_prefixes_noJump_at hprefix
    (fun a ha ha1 => map_restrict_stableBridgeAtLaw hθ lam ha ha1) hend
  filter_upwards [stableBridgeAtLaw_endpoints hθ lam] with f hf
  exact hf.2.1.trans hf.2.2.symm

/-- **Characterization.** `Q` is the bridge ending at `λ` iff it has the weighted prefix laws
and is almost surely pinned at `λ` at time `1` (value and left limit). -/
theorem eq_stableBridgeAtLaw_iff {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    {Q : ProbabilityMeasure (D 1 ℝ)} :
    Q = stableBridgeAtLaw θ lam ↔
      ((∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
        (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
          bridgePrefixLawAt θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ))) ∧
      ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
          Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam) := by
  constructor
  · rintro rfl
    refine ⟨fun a ha ha1 => map_restrict_stableBridgeAtLaw hθ lam ha ha1, ?_⟩
    filter_upwards [stableBridgeAtLaw_endpoints hθ lam] with f hf
    exact hf.2
  · rintro ⟨hprefix, hend⟩
    exact stableBridgeAtLaw_unique hθ lam hprefix (by
      filter_upwards [hend] with f hf
      exact hf.1.trans hf.2.symm)

/-- **Zero recovery.** At level zero the bridge is the existing stable bridge, for every `θ`
(at invalid indices both sides are the Dirac mass at the zero path). -/
@[simp]
theorem stableBridgeAtLaw_zero (θ : ℝ) : stableBridgeAtLaw θ 0 = stableBridgeLaw θ := by
  classical
  by_cases hθ : 1 < θ ∧ θ ≤ 2
  · apply stableBridgeLaw_unique hθ
    · intro a ha ha1
      rw [map_restrict_stableBridgeAtLaw hθ 0 ha ha1, bridgePrefixLawAt_zero]
    · filter_upwards [stableBridgeAtLaw_endpoints hθ 0] with f hf
      exact hf.2.1.trans hf.2.2.symm
  · have hAt : stableBridgeAtLaw θ 0 =
        (⟨Measure.dirac ⟨fun _ => 0, IsCadlag.const⟩, inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) := dite_eq_right hθ
    have hOpen : bridgeOpenLaw θ =
        ⟨Measure.dirac BridgeOpen.zero, inferInstance⟩ := dite_eq_right hθ
    apply ProbabilityMeasure.toMeasure_injective
    rw [hAt]
    change Measure.dirac ⟨fun _ => 0, IsCadlag.const⟩ =
      (stableBridgeLaw θ : Measure (D 1 ℝ))
    rw [stableBridgeLaw, hOpen]
    change Measure.dirac ⟨fun _ => 0, IsCadlag.const⟩ =
      (Measure.dirac BridgeOpen.zero).map closeBridge
    have hzeroEval : BridgeOpen.zero.eval = fun _ => 0 := by
      funext t
      simp [BridgeOpen.eval, BGW.StableTrees.BridgeOpen.zero]
    have hzeroMem : BridgeOpen.zero ∈ BridgeOpen.terminalLimit := by
      change Tendsto BridgeOpen.zero.eval (𝓝[<] (1 : ℝ)) (𝓝 0)
      rw [hzeroEval]
      exact tendsto_const_nhds
    have hzero : closeBridge BridgeOpen.zero = ⟨fun _ => 0, IsCadlag.const⟩ := by
      apply BGW.Skorokhod.ext
      intro t
      simp [BGW.StableTrees.closeBridge, hzeroMem, hzeroEval]
    rw [Measure.map_dirac' measurable_closeBridge, hzero]

end BGW.StableTrees
