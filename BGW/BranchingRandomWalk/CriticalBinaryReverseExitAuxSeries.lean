/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxNonkilled
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxFinite
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxNonkilled
import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxFinite

/-!
# Critical binary reverse-window series estimates

Dirac-series comparison estimates for nonkilled exit masses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- A nonnegative series is bounded by the square of its comparison series. -/
private theorem binaryReverseExit_summable_and_tsum_le_sq_div {ι : Type*} (b d : ι → ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hbd : ∀ i, d i ≤ b i ^ 2 / ρ) (hbs : Summable b) :
    Summable d ∧ (∑' i, d i) ≤ (∑' i, b i) ^ 2 / ρ := by
  have htotal : 0 ≤ ∑' i, b i := tsum_nonneg hb
  have hfinite (s : Finset ι) : ∑ i ∈ s, d i ≤ (∑' i, b i) ^ 2 / ρ := by
    have hs0 : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i _ => hb i
    have hsle : ∑ i ∈ s, b i ≤ ∑' i, b i := hbs.sum_le_tsum s fun i _ => hb i
    calc
      ∑ i ∈ s, d i ≤ ∑ i ∈ s, b i ^ 2 / ρ :=
        Finset.sum_le_sum fun i _ => hbd i
      _ = (∑ i ∈ s, b i ^ 2) / ρ := by rw [Finset.sum_div]
      _ ≤ (∑ i ∈ s, b i) ^ 2 / ρ :=
        div_le_div_of_nonneg_right (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hb i) hρ.le
      _ ≤ (∑' i, b i) ^ 2 / ρ := by
        apply div_le_div_of_nonneg_right _ hρ.le
        nlinarith
  exact ⟨summable_of_sum_le hd hfinite, Real.tsum_le_of_sum_le hd hfinite⟩

/-- The Laplace correction of one nonkilled atomic exit measure is bounded by its mass squared. -/
private theorem binaryReverseExit_nonkilled_correction_le (ρ L y : ℝ) (field : ReproductionField)
    (hρ : 0 < ρ)
    (hfin : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤) :
    (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
        ∂nonkilledHighBarrierOvershootMeasure L y field) ≠ ⊤ ∧
      (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ≤
        (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
          ∂nonkilledHighBarrierOvershootMeasure L y field).toReal ^ 2 / ρ := by
  classical
  let _ : MeasurableSpace Address := ⊤
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  let exits (n : ℕ) := (generation (tree field) n).filter (fun u =>
    (∀ k < u.length, position y field (u.take k) ≤ L) ∧ L < position y field u)
  let ι := Σ n, {u // u ∈ exits n}
  let b : ι → ℝ := fun i => Real.exp (ρ * (position y field i.2.1 - L))
  let d : ι → ℝ := fun i =>
    (position y field i.2.1 - L) * Real.exp (ρ * (position y field i.2.1 - L))
  have hpos (i : ι) : 0 < position y field i.2.1 - L := by
    have hi := (Finset.mem_filter.mp i.2.2).2.2
    exact sub_pos.mpr hi
  have hb (i : ι) : 0 ≤ b i := (Real.exp_pos _).le
  have hd (i : ι) : 0 ≤ d i := mul_nonneg (hpos i).le (Real.exp_pos _).le
  have hbd (i : ι) : d i ≤ b i ^ 2 / ρ := by
    have hexp : ρ * (position y field i.2.1 - L) ≤
        Real.exp (ρ * (position y field i.2.1 - L)) := by
      have h := Real.add_one_le_exp (ρ * (position y field i.2.1 - L))
      linarith
    apply (le_div_iff₀ hρ).2
    calc
      d i * ρ = (ρ * (position y field i.2.1 - L)) *
          Real.exp (ρ * (position y field i.2.1 - L)) := by
        dsimp only [d]
        ring
      _ ≤ Real.exp (ρ * (position y field i.2.1 - L)) *
          Real.exp (ρ * (position y field i.2.1 - L)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = b i ^ 2 := by
        dsimp only [b]
        ring
  have hformula (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ r, g r ∂nonkilledHighBarrierOvershootMeasure L y field) =
        ∑' i : ι, g (position y field i.2.1 - L) := by
    unfold nonkilledHighBarrierOvershootMeasure
    rw [lintegral_map hg (measurable_of_countable _)]
    unfold nonkilledHighBarrierExitAddressMeasure
    rw [lintegral_sum_measure]
    simp_rw [lintegral_finsetSum_measure, lintegral_dirac]
    change (∑' n : ℕ, ∑ u ∈ exits n, g (position y field u - L)) = _
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro n
    simp only [tsum_fintype, exits, Finset.univ_eq_attach]
    exact (Finset.sum_attach _ _).symm
  have hBm : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) =
      ∑' i : ι, ENNReal.ofReal (b i) := by
    rw [hformula _ (by fun_prop)]
  have hDm : (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field) =
      ∑' i : ι, ENNReal.ofReal (d i) := by
    rw [hformula _ (by fun_prop)]
  have hbs : Summable b := by
    have hsum : (∑' i : ι, ENNReal.ofReal (b i)) ≠ ⊤ := by rwa [← hBm]
    have h := ENNReal.summable_toReal hsum
    convert h using 1
    ext i
    exact (ENNReal.toReal_ofReal (hb i)).symm
  have hseries := binaryReverseExit_summable_and_tsum_le_sq_div b d ρ hρ hb hd hbd hbs
  have hBreal : (∫⁻ r, ENNReal.ofReal (Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field).toReal = ∑' i : ι, b i := by
    rw [hBm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hb i)
  have hDreal : (∫⁻ r, ENNReal.ofReal (r * Real.exp (ρ * r))
      ∂nonkilledHighBarrierOvershootMeasure L y field).toReal = ∑' i : ι, d i := by
    rw [hDm, ENNReal.tsum_toReal_eq (fun i => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro i
    exact ENNReal.toReal_ofReal (hd i)
  constructor
  · rw [hDm]
    exact hseries.1.tsum_ofReal_ne_top
  · rw [hBreal, hDreal]
    exact hseries.2


end BGW.BranchingRandomWalk
