/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxDaughters
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxGrowth

/-!
# Relative changes of the coming-generation weight

The contribution of a frontier child that stays unborn cancels exactly from the
increment. The near-frontier count controls the weight of the remaining row error.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory Set
open scoped Classical Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)

/-- The centered daughter row for the change in frontier weight over a lag `s`. The real
`tsum` defaults to zero for a nonsummable family. -/
def nearDaughterWeightError (t s : ℝ) (ω : Ω) : ℝ :=
  ∑' u : nearGeneration M t s ω, Real.exp (t - M.birthTime ω u) *
    (daughterWeight M u (t + s - M.birthTime ω u) ω - 1)

/-- Nerman's (6.14) in increment form. Each far-frontier term cancels with its old weight. -/
theorem comingGenerationWeight_shift_eq {ω : Ω} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    (hfin : ∀ r, M.totalBirths r ω ≠ ⊤) :
    comingGenerationWeight M (t + s) ω = comingGenerationWeight M t ω +
      Real.exp (-t) * nearDaughterWeightError M t s ω := by
  let D := comingGeneration M t ω
  let f (u : Address) :=
    Real.exp (t - M.birthTime ω u) * (daughterWeight M u (t + s - M.birthTime ω u) ω - 1)
  have hD := finite_comingGeneration M t ω (hfin t)
  let _ := hD.fintype
  have he : nearDaughterWeightError M t s ω = ∑' u : D, f u := by
    change (∑' u : nearGeneration M t s ω, f u) = (∑' u : D, f u)
    rw [tsum_subtype _ f, tsum_subtype _ f]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ D
    · by_cases h : M.birthTime ω u ≤ t + s
      · have hn : u ∈ nearGeneration M t s ω := ⟨hu, h⟩
        rw [indicator_of_mem hn, indicator_of_mem hu]
      · have hn : u ∉ nearGeneration M t s ω := fun h' => h h'.2
        rw [indicator_of_notMem hn, indicator_of_mem hu]
        simp [f, daughterWeight_of_neg M u ω (sub_neg.mpr (lt_of_not_ge h))]
    · rw [indicator_of_notMem (fun h : u ∈ nearGeneration M t s ω => hu h.1),
        indicator_of_notMem hu]
  rw [comingGenerationWeight_eq_daughterWeights M ht (le_add_of_nonneg_right hs) hpos
    (hfin (t + s)), he, comingGenerationWeight, ← tsum_subtype]
  change (∑' u : D, Real.exp (-M.birthTime ω u) *
    daughterWeight M u (t + s - M.birthTime ω u) ω) =
    (∑' u : D, Real.exp (-M.birthTime ω u)) + Real.exp (-t) * (∑' u : D, f u)
  simp only [tsum_fintype, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have hm : Real.exp (-t) * Real.exp (t - M.birthTime ω u) = Real.exp (-M.birthTime ω u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp [f]
  rw [← mul_assoc, hm]
  ring

/-- For a shift shorter than the sampling horizon, the row may include all the daughters
up to that horizon. Those that are unborn at the observation time have zero centered error. -/
theorem nearDaughterWeightError_eq_wider_row (t s b : ℝ) (hsb : s ≤ b) (ω : Ω) :
    nearDaughterWeightError M t s ω =
      ∑' u : nearGeneration M t b ω, Real.exp (t - M.birthTime ω u) *
        (daughterWeight M u (t + s - M.birthTime ω u) ω - 1) := by
  let f (u : Address) :=
    Real.exp (t - M.birthTime ω u) * (daughterWeight M u (t + s - M.birthTime ω u) ω - 1)
  change (∑' u : nearGeneration M t s ω, f u) = (∑' u : nearGeneration M t b ω, f u)
  rw [tsum_subtype _ f, tsum_subtype _ f]
  apply tsum_congr
  intro u
  by_cases hs : u ∈ nearGeneration M t s ω
  · have hb : u ∈ nearGeneration M t b ω := ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [indicator_of_mem hs, indicator_of_mem hb]
  · rw [indicator_of_notMem hs]
    by_cases hb : u ∈ nearGeneration M t b ω
    · have ht : t + s < M.birthTime ω u := lt_of_not_ge (fun ht => hs ⟨hb.1, ht⟩)
      simp [f, indicator_of_mem hb, daughterWeight_of_neg M u ω (sub_neg.mpr ht)]
    · rw [indicator_of_notMem hb]

/-- A normalized near-frontier row estimate implies the shifted coming-generation ratio
on any grid on which the rows are eventually nonempty. -/
theorem tendsto_comingGenerationWeight_shift_div_of_row_error
    (ω : Ω) (hsurv : ω ∈ M.survival) (grid : ℕ → ℝ) (hgrid : ∀ k, 0 ≤ grid k)
    {s b : ℝ} (hs : 0 ≤ s)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i)
    (hfin : ∀ r, M.totalBirths r ω ≠ ⊤)
    (hn : ∀ᶠ k in atTop, 0 < (nearGeneration M (grid k) b ω).ncard)
    (hrow : Tendsto (fun k =>
      nearDaughterWeightError M (grid k) s ω / (nearGeneration M (grid k) b ω).ncard)
      atTop (𝓝 0)) :
    Tendsto (fun k => comingGenerationWeight M (grid k + s) ω /
      comingGenerationWeight M (grid k) ω) atTop (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  have hlim := ((tendsto_zero_iff_abs_tendsto_zero _).mp hrow).const_mul (Real.exp b)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hn] with k hk
  let t := grid k
  let Y := comingGenerationWeight M t ω
  let N : ℝ := (nearGeneration M t b ω).ncard
  let H := nearDaughterWeightError M t s ω
  have hY : 0 < Y := comingGenerationWeight_pos M t ω (hgrid k) hsurv (hfin t)
  have hN : 0 < N := by dsimp [N, t]; exact_mod_cast hk
  have hle : Real.exp (-t) * N / Y ≤ Real.exp b := by
    apply (div_le_iff₀ hY).mpr
    have hw := near_count_mul_discount_le_weight M t b ω (hfin t)
    have he : Real.exp b * Real.exp (-(t + b)) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      Real.exp (-t) * N = Real.exp b * (N * Real.exp (-(t + b))) := by rw [← he]; ring
      _ ≤ Real.exp b * Y := mul_le_mul_of_nonneg_left hw (Real.exp_nonneg _)
  have he : comingGenerationWeight M (t + s) ω / Y - 1 =
      (Real.exp (-t) * N / Y) * (H / N) := by
    rw [comingGenerationWeight_shift_eq M (hgrid k) hs hpos hfin]
    change (Y + Real.exp (-t) * H) / Y - 1 = _
    field_simp
    ring
  change |comingGenerationWeight M (t + s) ω / Y - 1| ≤ Real.exp b * |H / N|
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-t) * N / Y)]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- Reassemble a limit on a subdivided grid from the finitely many congruence classes. -/
theorem ae_grid_limit_of_residues {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    (μ : Measure Ω) (S : Set Ω) (f : ℝ → Ω → α) (L : α)
    (b : ℝ) (n : ℕ) (hn : 0 < n) (a : ℝ)
    (hres : ∀ r : Fin n, ∀ᵐ ω ∂μ, ω ∈ S →
      Tendsto (fun k : ℕ => f (a + (r.val : ℝ) * (b / n) + (k : ℝ) * b) ω)
        atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, ω ∈ S →
      Tendsto (fun k : ℕ => f (a + (k : ℝ) * (b / n)) ω) atTop (𝓝 L) := by
  let d := b / (n : ℝ)
  have hdiv : Tendsto (fun k : ℕ => k / n) atTop atTop :=
    tendsto_atTop.2 fun j => (eventually_ge_atTop (j * n)).mono fun _ h =>
      (Nat.le_div_iff_mul_le hn).2 h
  filter_upwards [ae_all_iff.2 hres] with ω hω hs
  refine tendsto_def.2 fun U hU => ?_
  have hall : ∀ᶠ k : ℕ in atTop, ∀ r : Fin n,
      f (a + (r.val : ℝ) * d + (k : ℝ) * b) ω ∈ U :=
    eventually_all.2 fun r => (hω r hs).eventually hU
  filter_upwards [hdiv.eventually hall] with k hk
  let r : Fin n := ⟨k % n, Nat.mod_lt _ hn⟩
  have hk' := hk r
  have hkn : ((n * (k / n) + k % n : ℕ) : ℝ) = k := by rw [Nat.div_add_mod]
  have htime : a + (r.val : ℝ) * d + ((k / n : ℕ) : ℝ) * b = a + (k : ℝ) * d := by
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← hkn]
    push_cast
    dsimp [r, d]
    field_simp
    ring
  change f (a + (k : ℝ) * d) ω ∈ U
  simpa only [htime] using hk'

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
