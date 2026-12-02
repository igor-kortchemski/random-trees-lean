/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRows
public import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Conditional Borel–Cantelli for rows observed with a lag
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For one residue class, a finite sum of bounds on conditional probabilities implies
that almost surely only finitely many of the events occur on that class. -/
private theorem ae_eventually_notMem_residue (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (L : ℕ) (hL : 0 < L) (r : ℕ)
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[F (k + L)] (B k))
    (q : ℕ → Ω → ℝ≥0∞)
    (hq : ∀ k, ∀ᵐ ω ∂μ, (μ[(B k).indicator (1 : Ω → ℝ) | F k]) ω ≤ (q k ω).toReal) :
    ∀ᵐ ω ∂μ, (∑' k, q k ω) ≠ ⊤ → ∀ᶠ n : ℕ in atTop, ω ∉ B (L * n + r) := by
  let i (n : ℕ) := L * n + r
  have hi : StrictMono i := fun _ _ h => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hL) _
  have hstep (n : ℕ) : i (n + 1) = i n + L := by
    simp only [i, Nat.mul_succ]
    omega
  let G : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun n => F (i n), fun _ _ h => F.mono (hi.monotone h), fun n => F.le (i n)⟩
  let A : ℕ → Set Ω
    | 0 => ∅
    | n + 1 => B (i n)
  have hA (n : ℕ) : MeasurableSet[G n] (A n) := by
    cases n with
    | zero => exact @MeasurableSet.empty Ω (G 0)
    | succ n =>
      change MeasurableSet[F (i (n + 1))] (B (i n))
      rw [hstep]
      exact hB (i n)
  filter_upwards [ae_mem_limsup_atTop_iff μ hA, ae_all_iff.2 hq] with ω hbc hqω hsum
  have hfin (k : ℕ) : q k ω ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (ENNReal.le_tsum (f := fun k => q k ω) k)
  have hpartial (n : ℕ) :
      (∑ k ∈ range n, (μ[(A (k + 1)).indicator (1 : Ω → ℝ) | G k]) ω) ≤
        (∑' k, q k ω).toReal := by
    calc
      _ ≤ ∑ k ∈ range n, (q (i k) ω).toReal := sum_le_sum fun k _ => hqω (i k)
      _ ≤ _ := by
        rw [← ENNReal.toReal_sum (fun k _ => hfin (i k))]
        exact ENNReal.toReal_mono hsum
          ((ENNReal.summable.sum_le_tsum _ (fun _ _ => zero_le))
            |>.trans (ENNReal.tsum_comp_le_tsum_of_injective hi.injective (fun k => q k ω)))
  have hnot : ω ∉ limsup A atTop := by
    intro hmem
    obtain ⟨n, hn⟩ :=
      ((tendsto_atTop.1 (hbc.1 hmem)) ((∑' k, q k ω).toReal + 1)).exists
    linarith [hpartial n]
  have hnot' : ∀ᶠ n : ℕ in atTop, ω ∉ A n := by
    simpa only [mem_limsup_iff_frequently_mem, Filter.Frequently, not_not] using hnot
  exact (tendsto_add_atTop_nat 1).eventually hnot'

/-- Lévy's conditional Borel–Cantelli lemma for events measurable up to a fixed
number of grid steps after their conditioning time. -/
theorem ae_eventually_notMem_of_summable_lagged_condExp (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (L : ℕ) (hL : 0 < L)
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[F (k + L)] (B k))
    (q : ℕ → Ω → ℝ≥0∞)
    (hq : ∀ k, ∀ᵐ ω ∂μ, (μ[(B k).indicator (1 : Ω → ℝ) | F k]) ω ≤ (q k ω).toReal) :
    ∀ᵐ ω ∂μ, (∑' k, q k ω) ≠ ⊤ → ∀ᶠ k : ℕ in atTop, ω ∉ B k := by
  have hres := ae_all_iff.2 fun r : Fin L => ae_eventually_notMem_residue μ F L hL r B hB q hq
  filter_upwards [hres] with ω hω hsum
  have hall (r : Fin L) := eventually_atTop.1 (hω r hsum)
  choose N hN using hall
  refine eventually_atTop.2 ⟨L * univ.sup N, fun k hk => ?_⟩
  let r : Fin L := ⟨k % L, Nat.mod_lt _ hL⟩
  have hn : N r ≤ k / L :=
    (le_sup (mem_univ r)).trans ((Nat.le_div_iff_mul_le hL).2 (by simpa [mul_comm] using hk))
  simpa only [r, Nat.div_add_mod] using hN r (k / L) hn

/-- Apply the row deviation bound on each realized sequence of past data, then apply
conditional Borel–Cantelli with the observation lag. The row distributions in the
premise are the product distributions with those data fixed. -/
theorem ae_eventually_notMem_of_daughter_row_bounds {A : Type*} [MeasurableSpace A]
    (μ : Measure Ω) [IsFiniteMeasure μ] (P : Measure A) [IsProbabilityMeasure P]
    (F : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (L : ℕ) (hL : 0 < L)
    (Y : A → ℝ) (hY : Measurable Y) (hi : Integrable Y P) (hy : ∀ x, 0 ≤ Y x)
    (N : ℕ → Ω → ℕ) (f : (k : ℕ) → (ω : Ω) → Fin (N k ω) → A → ℝ)
    (hf : ∀ k ω i, Measurable (f k ω i))
    (hb : ∀ k ω i x, 0 ≤ f k ω i x ∧ f k ω i x ≤ Y x)
    {ε : ℝ} (hε : 0 < ε)
    (B : ℕ → Set Ω) (hB : ∀ k, MeasurableSet[F (k + L)] (B k))
    (hq : ∀ k, ∀ᵐ ω ∂μ, (μ[(B k).indicator (1 : Ω → ℝ) | F k]) ω ≤
      ((Measure.pi fun _ : Fin (N k ω) => P) {x | ε * N k ω ≤
        |(∑ i, f k ω i (x i)) - ∑ i, ∫ y, f k ω i y ∂P|}).toReal) :
    ∀ᵐ ω ∂μ, (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, 0 < N k ω ∧
      ∑ j ∈ range (k + 1), (N j ω : ℝ) ≤ C * N k ω) →
      ∀ᶠ k : ℕ in atTop, ω ∉ B k := by
  filter_upwards [ae_eventually_notMem_of_summable_lagged_condExp μ F L hL B hB _ hq] with ω hω
  rintro ⟨C, hC, hg⟩
  exact hω (daughter_rows_complete_convergence_eventually Y hY hi hy (fun k => N k ω)
    hC hg (fun k => f k ω) (fun k => hf k ω) (fun k => hb k ω) hε)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
