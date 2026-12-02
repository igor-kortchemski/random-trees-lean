/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxDynkin
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential

/-!
# Canonical [BertoinKortchemski2016] cemetery process specifications

This module defines the interpolated cemetery jump kernel, holding clocks, jump-and-hold path
value, and the canonical minimal-process interface independently of its existence proof.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

/-- The untruncated interpolated jump measure before cemetery transport. -/
noncomputable def interpJumpMeasure (data : LogJumpGeneratorData)
    (n : ℕ) (x : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 - interpFraction n x) * data.a (interpFloor n x)) •
      logRatioJumpLaw data.P (interpFloor n x) +
    ENNReal.ofReal (interpFraction n x * data.a (interpFloor n x + 1)) •
      logRatioJumpLaw data.P (interpFloor n x + 1)

/-- The cemetery-valued jump measure; the cemetery itself has zero jump measure. -/
noncomputable def cemeteryJumpMeasure (data : LogJumpGeneratorData)
    (n : ℕ) (z : WithTop ℝ) : Measure (WithTop ℝ) :=
  z.recTopCoe 0 fun x : ℝ => (interpJumpMeasure data n x).map
    (fun y => ((x + y : ℝ) : WithTop ℝ))

/-- Total jump rate at a cemetery state. -/
noncomputable def cemeteryRate (data : LogJumpGeneratorData)
    (n : ℕ) (z : WithTop ℝ) : ℝ≥0∞ := cemeteryJumpMeasure data n z univ

/-- Canonical trajectory law of a jump chain with one-step kernel `κ`. -/
noncomputable def canonicalCemeteryChainLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ)
    (x : WithTop ℝ) : Measure (ℕ → WithTop ℝ) := by
  letI := hκ
  exact Kernel.trajMeasure (Measure.dirac x) (fun n =>
    κ.comap (fun u : Π _i : Finset.Iic n, WithTop ℝ => u ⟨n, by simp⟩)
      (measurable_pi_apply _))

/-- The independent source of unit-rate exponential holding clocks. -/
noncomputable def iidUnitExponentialLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => expMeasure 1

/-- Accumulated holding time before jump `k`. With positive clocks, zero rates give infinite
holding time. Negative inputs are clipped by `ENNReal.ofReal`, and `(0 : ℝ≥0∞) / 0 = 0`. -/
noncomputable def cemeteryJumpTime (z : ℕ → WithTop ℝ)
    (rate : WithTop ℝ → ℝ≥0∞) (hold : ℕ → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range k, ENNReal.ofReal (hold i) / rate (z i)

/-- The pre-regularization jump-and-hold value: hold the current chain state until the next scaled
exponential clock. For positive clocks, zero rate absorbs; after accumulating jumps the value is
`⊤`. Negative clocks are clipped to zero, with `0 / 0 = 0` in the summands. -/
noncomputable def minimalCemeteryPathValue (z : ℕ → WithTop ℝ)
    (rate : WithTop ℝ → ℝ≥0∞) (hold : ℕ → ℝ) (t : ℝ) : WithTop ℝ := by
  classical
  exact if h : ∃ k, ENNReal.ofReal t < cemeteryJumpTime z rate hold (k + 1) then
    z (Nat.find h)
  else ⊤

/-- The canonical minimal jump-and-holding process. Every horizon law is the pushforward of the
same normalized jump-chain and independent exponential-clock construction. The total map `path`
returns a regular absorbed path for every input, but its evaluation identity is required only
almost surely under the canonical source law; irregular inputs use a regular fallback. -/
structure MinimalCemeteryProcess (data : LogJumpGeneratorData) (n : ℕ) (x : ℝ) where
  /-- The normalized jump kernel of the embedded chain. -/
  jumpKernel : Kernel (WithTop ℝ) (WithTop ℝ)
  jumpKernel_markov : IsMarkovKernel jumpKernel
  jumpKernel_apply : ∀ z, jumpKernel z =
    if cemeteryRate data n z = 0 then Measure.dirac z
    else (cemeteryRate data n z)⁻¹ • cemeteryJumpMeasure data n z
  /-- The path on `[0, T]` built from a jump chain and a sequence of unit exponential clocks. -/
  path : ∀ T : ℝ≥0, (ℕ → WithTop ℝ) × (ℕ → ℝ) → CemeteryPath (T : ℝ)
  measurable_path : ∀ T : ℝ≥0, Measurable (path T)
  path_eval : ∀ T : ℝ≥0,
    ∀ᵐ w ∂((canonicalCemeteryChainLaw jumpKernel jumpKernel_markov (x : WithTop ℝ)).prod
      iidUnitExponentialLaw), ∀ t : Set.Icc (0 : ℝ) (T : ℝ), (path T w).1 t =
        minimalCemeteryPathValue w.1 (cemeteryRate data n) w.2 t.1
  /-- The horizon-`T` path law. -/
  law : ∀ T : ℝ≥0, ProbabilityMeasure (CemeteryPath (T : ℝ))
  law_eq : ∀ T : ℝ≥0, (law T : Measure (CemeteryPath (T : ℝ))) =
    ((canonicalCemeteryChainLaw jumpKernel jumpKernel_markov (x : WithTop ℝ)).prod
      iidUnitExponentialLaw).map (path T)


end BGW.Probability.TimeChange
