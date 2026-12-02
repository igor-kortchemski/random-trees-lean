/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomGrowth.DecoratedEmbedding
import BGW.RandomGrowth.AttachmentMartingaleAuxNormalization
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Upper bounds from the triangular recurrence

The normalized forcing is bounded by a power of the logarithm times the reciprocal
of time. A telescoping logarithmic difference bounds its cumulative contribution.
-/

@[expose] public section

namespace BGW.RandomGrowth.AttachmentMartingale

open scoped Classical BigOperators
open Filter

/-- The logarithm of natural time is eventually at least one. -/
theorem eventually_one_le_log_nat : ∀ᶠ m : ℕ in atTop, 1 ≤ Real.log m := by
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp 1)
  refine eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  have h := hN.trans (show (N : ℝ) ≤ m by exact_mod_cast hm)
  exact (Real.le_log_iff_exp_le (Real.exp_pos _ |>.trans_le h)).mpr h

private theorem inv_le_log_difference (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ 2 * (Real.log (m + 1) - Real.log m) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
  have hpos : 0 < (m + 1 : ℝ) := by positivity
  rw [← Real.log_div hpos.ne' hm₀.ne']
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos hm₀)
  rw [inv_div] at hlog
  have h : (m : ℝ)⁻¹ / 2 ≤ 1 - (m : ℝ) / (m + 1) := by
    field_simp [hm₀.ne', hpos.ne']
    nlinarith
  linarith [h.trans hlog]

private theorem log_forcing_le_difference (m : ℕ) (hm : 2 ≤ m)
    (hlog : 1 ≤ Real.log m) {γ : ℝ} (hγ : 0 ≤ γ) :
    Real.log m ^ γ * (m : ℝ)⁻¹ ≤
      2 * (Real.log (m + 1) ^ (γ + 1) - Real.log m ^ (γ + 1)) := by
  have hm₀ : (0 : ℝ) < m := by
    exact_mod_cast (show 0 < m by omega)
  have hmono : Real.log m ≤ Real.log (m + 1) :=
    Real.log_le_log hm₀ (by linarith)
  have ha : 0 < Real.log m := zero_lt_one.trans_le hlog
  have hb := ha.trans_le hmono
  have hpow := Real.rpow_le_rpow ha.le hmono hγ
  have h := mul_le_mul_of_nonneg_right hpow hb.le
  calc
    _ ≤ Real.log m ^ γ * (2 * (Real.log (m + 1) - Real.log m)) :=
      mul_le_mul_of_nonneg_left (inv_le_log_difference m hm) (Real.rpow_nonneg ha.le _)
    _ ≤ _ := by
      rw [Real.rpow_add_one hb.ne', Real.rpow_add_one ha.ne']
      linarith

/-- A forcing term bounded by a logarithmic power over time has a forward primitive with
one additional logarithmic power. -/
theorem forward_log_bound {f : ℕ → ℝ} {C γ : ℝ} (hC : 0 < C) (hγ : 0 ≤ γ)
    (hf : ∀ᶠ m in atTop, |f m| ≤ C * Real.log m ^ γ * (m : ℝ) ^ (-1 : ℝ)) :
    ∃ B > 0, ∃ η : ℝ, 0 ≤ η ∧ ∀ᶠ m in atTop,
      |∑ j ∈ Finset.Ico 2 m, f j| ≤ B * Real.log m ^ η := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.and eventually_one_le_log_nat)
  let M := max N 2
  let b (m : ℕ) := ∑ j ∈ Finset.Ico 2 m, f j
  let B := max |b M| (2 * C)
  have hB : 0 < B := (by positivity : 0 < 2 * C).trans_le (le_max_right _ _)
  have hbound (m : ℕ) (hm : M ≤ m) : |b m| ≤ B * Real.log m ^ (γ + 1) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hpow := Real.one_le_rpow (hN M (le_max_left _ _)).2 (by positivity : 0 ≤ γ + 1)
      exact (le_max_left _ _).trans (le_mul_of_one_le_right hB.le hpow)
    | succ m hm ih =>
      obtain ⟨hf', hlog⟩ := hN m (le_max_left _ _ |>.trans hm)
      have hm₂ := (le_max_right N 2).trans hm
      have hm₀ : (0 : ℝ) < m := by exact_mod_cast (zero_lt_two.trans_le hm₂)
      have hmono := Real.log_le_log hm₀ (show (m : ℝ) ≤ m + 1 by linarith)
      have hd : 0 ≤ Real.log (m + 1) ^ (γ + 1) - Real.log m ^ (γ + 1) :=
        sub_nonneg.mpr (Real.rpow_le_rpow (zero_le_one.trans hlog) hmono (by positivity))
      have h₁ := mul_le_mul_of_nonneg_left (log_forcing_le_difference m hm₂ hlog hγ) hC.le
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right |b M| (2 * C)) hd
      rw [Real.rpow_neg_one] at hf'
      have hb : b (m + 1) = b m + f m := Finset.sum_Ico_succ_top hm₂ f
      rw [hb, Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      linarith
  exact ⟨B, hB, γ + 1, by positivity, eventually_atTop.mpr ⟨M, hbound⟩⟩

private theorem normalized_upper_bound (f a : ℕ → ℝ) {p A : ℝ} (hA : 0 < A)
    (ha : ∀ m : ℕ, 2 ≤ m → 0 < a m)
    (hlo : ∀ m : ℕ, 2 ≤ m → A * (m : ℝ) ^ (-p) ≤ a m)
    (hstep : ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      a (m + 1) * f (m + 1) ≤ a m * f m + C * (Real.log m ^ γ * (m : ℝ)⁻¹)) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      f m ≤ C * Real.log m ^ γ * (m : ℝ) ^ p := by
  obtain ⟨C, hC, γ, hγ, hs⟩ := hstep
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and eventually_one_le_log_nat)
  let M := max N 2
  let B := max (a M * f M) (2 * C)
  have hB : 0 < B := (by positivity : 0 < 2 * C).trans_le (le_max_right _ _)
  have hlog (m : ℕ) (hm : M ≤ m) : 1 ≤ Real.log m := (hN m (le_max_left _ _ |>.trans hm)).2
  have hbound (m : ℕ) (hm : M ≤ m) : a m * f m ≤ B * Real.log m ^ (γ + 1) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hpow : 1 ≤ Real.log M ^ (γ + 1) := Real.one_le_rpow (hlog M le_rfl) (by positivity)
      exact (le_max_left _ _).trans (le_mul_of_one_le_right hB.le hpow)
    | succ m hm ih =>
      have hs' := (hN m (le_max_left _ _ |>.trans hm)).1
      have hi := log_forcing_le_difference m (le_max_right _ _ |>.trans hm) (hlog m hm) hγ
      have hm₀ : (0 : ℝ) < m := by
        have : 0 < m := zero_lt_two.trans_le (le_max_right _ _ |>.trans hm)
        exact_mod_cast this
      have hmono : Real.log m ≤ Real.log (m + 1) :=
        Real.log_le_log hm₀ (by linarith)
      have hd : 0 ≤ Real.log (m + 1) ^ (γ + 1) - Real.log m ^ (γ + 1) :=
        sub_nonneg.mpr (Real.rpow_le_rpow (zero_le_one.trans (hlog m hm)) hmono (by positivity))
      have hCB : 2 * C ≤ B := le_max_right _ _
      have he := mul_le_mul_of_nonneg_right hCB hd
      have hf := mul_le_mul_of_nonneg_left hi hC.le
      push_cast
      linarith [ih, hs', he, hf]
  refine ⟨B / A, div_pos hB hA, γ + 1, by positivity, eventually_atTop.mpr ⟨M, ?_⟩⟩
  intro m hm
  have h₂ := (le_max_right N 2).trans hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast (zero_lt_two.trans_le h₂)
  have hp : 0 < (m : ℝ) ^ p := Real.rpow_pos_of_pos hm₀ _
  have h := hlo m h₂
  rw [Real.rpow_neg hm₀.le, ← div_eq_mul_inv, div_le_iff₀ hp] at h
  calc
    f m = (a m * f m) / a m := by field_simp [(ha m h₂).ne']
    _ ≤ (B * Real.log m ^ (γ + 1)) / a m :=
      div_le_div_of_nonneg_right (hbound m hm) (ha m h₂).le
    _ ≤ _ := by
      rw [div_le_iff₀ (ha m h₂)]
      calc
        _ = (B / A * Real.log m ^ (γ + 1)) * A := by field_simp
        _ ≤ (B / A * Real.log m ^ (γ + 1)) * (a m * (m : ℝ) ^ p) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring

private theorem upper_bound_of_mean_step (f g : ℕ → ℝ) {p : ℝ} {s : ℕ}
    (hs : 2 ≤ s) (hp : 1 ≤ p)
    (hstep : ∀ m ≥ s, f (m + 1) =
      (1 + p / ((m : ℝ) - 1)) * f m + g m / (2 * (m : ℝ) - 2))
    (hg : ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      g m ≤ C * Real.log m ^ γ * (m : ℝ) ^ p) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      f m ≤ C * Real.log m ^ γ * (m : ℝ) ^ p := by
  let a (m : ℕ) : ℝ := ∏ j ∈ Finset.Ico 2 m, (1 + p / ((j : ℝ) - 1))⁻¹
  obtain ⟨A, B, hA, hB, hab⟩ := AttachmentMartingaleAux.normalization_product_power_bounds hp
  have ha₀ (m : ℕ) (hm : 2 ≤ m) : 0 < a m :=
    (mul_pos hA (Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_two.trans_le hm)) _)).trans_le
      (hab m hm).1
  apply normalized_upper_bound f a hA ha₀ (fun m hm => (hab m hm).1)
  obtain ⟨C, hC, γ, hγ, hg⟩ := hg
  refine ⟨B * C, mul_pos hB hC, γ, hγ, ?_⟩
  filter_upwards [hg, eventually_one_le_log_nat, eventually_ge_atTop s] with m hg hlog hm
  have h₂ := hs.trans hm
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast h₂
  have hm₀ : (0 : ℝ) < m := by linarith
  have hq : 0 < 1 + p / ((m : ℝ) - 1) := by
    have : 0 < (m : ℝ) - 1 := by linarith
    positivity
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 2 := by linarith
  have hden_le : (m : ℝ) ≤ 2 * (m : ℝ) - 2 := by linarith
  have hlog₀ : 0 ≤ Real.log m ^ γ := Real.rpow_nonneg (zero_le_one.trans hlog) _
  have hac : a (m + 1) ≤ B * (m : ℝ) ^ (-p) := by
    refine ((hab (m+1) (by omega)).2).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
    push_cast
    exact Real.rpow_le_rpow_of_nonpos hm₀ (by linarith) (by linarith)
  have hhom : a (m + 1) * ((1 + p / ((m : ℝ) - 1)) * f m) = a m * f m := by
    have he : a (m + 1) = a m / (1 + p / ((m : ℝ) - 1)) := by
      simp only [a, Finset.prod_Ico_succ_top h₂, div_eq_mul_inv]
    rw [he, ← mul_assoc, div_mul_cancel₀ _ hq.ne']
  rw [hstep m hm, mul_add, hhom]
  apply add_le_add_right
  calc
    _ ≤ a (m + 1) * (C * Real.log m ^ γ * (m : ℝ) ^ p / (2 * m - 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hden.le)
        (ha₀ _ (by omega)).le
    _ ≤ (B * (m : ℝ) ^ (-p)) * (C * Real.log m ^ γ * (m : ℝ) ^ p / (2 * m - 2)) :=
      mul_le_mul_of_nonneg_right hac (by positivity)
    _ = (B * C) * (Real.log m ^ γ * (2 * (m : ℝ) - 2)⁻¹) := by
      rw [Real.rpow_neg hm₀.le]
      have hpow := (Real.rpow_pos_of_pos hm₀ p).ne'
      field_simp [hpow, hden.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ hm₀ hden_le) hlog₀) (by positivity)

/-- A pattern of weight at most one is the singleton of label one. -/
theorem eq_weightOne_of_weight_le_one (τ : DecoratedTree) (hτ : τ.weight ≤ 1) :
    τ = weightOne := by
  have hn : Nonempty (Fin τ.vertexCount) := τ.isTree.connected.nonempty
  have hpos : 0 < τ.vertexCount := by simpa using Fintype.card_pos_iff.mpr hn
  have hcount : τ.vertexCount ≤ τ.weight := by
    calc
      _ = ∑ _ : Fin τ.vertexCount, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun u _ => (τ.label u).property)
  have hcard : τ.vertexCount = 1 := by omega
  have hl (u : Fin τ.vertexCount) : τ.label u = 1 := by
    apply PNat.eq
    change (τ.label u : ℕ) = 1
    have h := Finset.single_le_sum (f := fun u => (τ.label u : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    change (τ.label u : ℕ) ≤ τ.weight at h
    exact le_antisymm (h.trans hτ) (τ.label u).property
  cases τ with
  | mk n G hG l =>
    change n = 1 at hcard
    subst n
    have hG' : G = weightOne.graph :=
      (SimpleGraph.subsingleton_iff.mpr inferInstance).elim _ _
    have hl' : l = weightOne.label := funext hl
    cases hG'
    cases hl'
    rfl

private theorem sum_eventually_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (b : ℕ → ℝ)
    (hb : ∀ m, 0 ≤ b m)
    (h : ∀ i ∈ s, ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      f i m ≤ C * Real.log m ^ γ * b m) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      (∑ i ∈ s, f i m) ≤ C * Real.log m ^ γ * b m := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, one_pos, 0, le_rfl, Eventually.of_forall (fun m => by simpa using hb m)⟩
  | insert i s hi ih =>
    obtain ⟨A, hA, a, ha, hα⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨B, hB, d, _, hδ⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨A + B, add_pos hA hB, max a d, ha.trans (le_max_left _ _), ?_⟩
    filter_upwards [hα, hδ, eventually_one_le_log_nat] with m hα hδ hm
    rw [Finset.sum_insert hi]
    have hα' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm (le_max_left a d)) hA.le) (hb m))
    have hδ' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hm (le_max_right a d)) hB.le) (hb m))
    rw [add_mul, add_mul]
    exact add_le_add (hα.trans hα') (hδ.trans hδ')

private theorem triangular_upper_mean (f : DecoratedTree → ℕ → ℝ)
    (c : DecoratedTree → DecoratedTree →₀ ℝ) (s : ℕ) (hs : 2 ≤ s)
    (hc : ∀ τ σ, 0 ≤ c τ σ) (hlt : ∀ τ σ, c τ σ ≠ 0 → σ < τ)
    (hOne : ∀ m ≥ s, f weightOne m = 2 * (m : ℝ) - 2)
    (hstep : ∀ τ, 1 < τ.weight → ∀ m ≥ s,
      f τ (m + 1) = (1 + (τ.weight : ℝ) / 2 / ((m : ℝ) - 1)) * f τ m +
        (∑ σ ∈ (c τ).support, c τ σ * f σ m) / (2 * (m : ℝ) - 2))
    (τ : DecoratedTree) (hτ : 1 < τ.weight) :
    ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      f τ m ≤ C * Real.log m ^ γ * (m : ℝ) ^ ((τ.weight : ℝ) / 2) := by
  let p (σ : DecoratedTree) : ℝ := if σ.weight = 1 then 1 else (σ.weight : ℝ) / 2
  have hwf : WellFounded ((· < ·) : DecoratedTree → DecoratedTree → Prop) := by
    refine Subrelation.wf ?_ (InvImage.wf
      (fun σ : DecoratedTree => (σ.weight, σ.vertexCount)) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
    intro σ ρ h
    rcases h with ⟨h, _⟩ | ⟨h, h'⟩
    · exact Prod.Lex.left _ _ h
    · exact Prod.lex_def.mpr (Or.inr ⟨h, h'⟩)
  have h (σ : DecoratedTree) : ∃ C > 0, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ᶠ m : ℕ in atTop,
      f σ m ≤ C * Real.log m ^ γ * (m : ℝ) ^ p σ := by
    induction σ using hwf.induction with
    | h ρ ih =>
      by_cases hr : 1 < ρ.weight
      · have hp : p ρ = (ρ.weight : ℝ) / 2 := ite_eq_right (ne_of_gt hr)
        rw [hp]
        apply upper_bound_of_mean_step (f ρ) (fun m => ∑ σ ∈ (c ρ).support, c ρ σ * f σ m) hs
          (by have h : (2 : ℝ) ≤ ρ.weight := by exact_mod_cast (show 2 ≤ ρ.weight by omega)
              linarith) (hstep ρ hr)
        apply sum_eventually_bound (c ρ).support _ _ (fun m => Real.rpow_nonneg (by positivity) _)
        intro σ hσ
        have hcoe : c ρ σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
        have hlt' := hlt ρ σ hcoe
        have hw : σ.weight ≤ ρ.weight := by
          rcases hlt' with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hexp : p σ ≤ (ρ.weight : ℝ) / 2 := by
          unfold p
          split
          · have h : (2 : ℝ) ≤ ρ.weight := by exact_mod_cast (show 2 ≤ ρ.weight by omega)
            linarith
          · exact div_le_div_of_nonneg_right (by exact_mod_cast hw) (by norm_num)
        obtain ⟨C, hC, γ, hγ, hbound⟩ := ih σ hlt'
        refine ⟨c ρ σ * C, mul_pos (lt_of_le_of_ne (hc ρ σ) (Ne.symm hcoe)) hC, γ, hγ, ?_⟩
        filter_upwards [hbound, eventually_one_le_log_nat, eventually_ge_atTop (1 : ℕ)]
          with m hbound hm hm'
        have hm₁ : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
        have he := Real.rpow_le_rpow_of_exponent_le hm₁ hexp
        calc
          _ ≤ c ρ σ * (C * Real.log m ^ γ * (m : ℝ) ^ p σ) :=
            mul_le_mul_of_nonneg_left hbound (hc ρ σ)
          _ ≤ c ρ σ * (C * Real.log m ^ γ * (m : ℝ) ^ ((ρ.weight : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left he (by positivity)) (hc ρ σ)
          _ = _ := by ring
      · obtain rfl := eq_weightOne_of_weight_le_one ρ (by omega)
        refine ⟨2, by norm_num, 0, le_rfl, ?_⟩
        filter_upwards [eventually_ge_atTop s] with m hm
        rw [hOne m hm]
        simp only [p, weightOne_weight, ite_true, Real.rpow_zero, Real.rpow_one, mul_one]
        linarith
  simpa only [p, ite_eq_right (ne_of_gt hτ)] using h τ

open MeasureTheory in
/-- Integrating a triangular conditional recurrence gives the upper bound in absolute time. -/
theorem triangular_integral_upper_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ)
    (X : DecoratedTree → ℕ → Ω → ℝ) (c : DecoratedTree → DecoratedTree →₀ ℝ)
    (s : ℕ) (hs : 2 ≤ s) (hc : ∀ τ σ, 0 ≤ c τ σ) (hlt : ∀ τ σ, c τ σ ≠ 0 → σ < τ)
    (hint : ∀ τ n, Integrable (X τ n) μ) (hpos : ∀ τ n ω, 0 ≤ X τ n ω)
    (hone : ∀ n, ∀ᵐ ω ∂μ, X weightOne n ω = 2 * (s + n : ℝ) - 2)
    (hrec : ∀ τ, 1 < τ.weight → ∀ n,
      μ[X τ (n + 1) | F n] =ᵐ[μ] fun ω =>
        (1 + (τ.weight : ℝ) / (2 * (s + n : ℝ) - 2)) * X τ n ω +
          (2 * (s + n : ℝ) - 2)⁻¹ * ∑ σ ∈ (c τ).support, c τ σ * X σ n ω)
    (τ : DecoratedTree) (hτ : 1 < τ.weight) :
    ∃ C > 0, ∃ γ : ℝ, ∀ᶠ m : ℕ in atTop,
      |∫ ω, X τ (m - s) ω ∂μ| ≤ C * Real.log m ^ γ * |(m : ℝ) ^ ((τ.weight : ℝ) / 2)| := by
  let f (ρ : DecoratedTree) (m : ℕ) : ℝ := ∫ ω, X ρ (m - s) ω ∂μ
  have hOne (m : ℕ) (hm : s ≤ m) : f weightOne m = 2 * (m : ℝ) - 2 := by
    have he : (s : ℝ) + (↑(m - s) : ℝ) = m := by exact_mod_cast (Nat.add_sub_of_le hm)
    change (∫ ω, X weightOne (m - s) ω ∂μ) = _
    rw [integral_congr_ae (hone (m - s)), he, integral_const]
    simp
  have hstep (ρ : DecoratedTree) (hρ : 1 < ρ.weight) (m : ℕ) (hm : s ≤ m) :
      f ρ (m + 1) = (1 + (ρ.weight : ℝ) / 2 / ((m : ℝ) - 1)) * f ρ m +
        (∑ σ ∈ (c ρ).support, c ρ σ * f σ m) / (2 * (m : ℝ) - 2) := by
    let n := m - s
    let d := 2 * (s + n : ℝ) - 2
    let k := 1 + (ρ.weight : ℝ) / d
    let g (ω : Ω) := ∑ σ ∈ (c ρ).support, c ρ σ * X σ n ω
    have hn : m + 1 - s = n + 1 := by omega
    have hd : d = 2 * (m : ℝ) - 2 := by
      have he : (s + n : ℝ) = m := by exact_mod_cast (Nat.add_sub_of_le hm)
      dsimp only [d]
      rw [he]
    have hk : k = 1 + (ρ.weight : ℝ) / 2 / ((m : ℝ) - 1) := by
      dsimp only [k]
      rw [hd, div_div, show 2 * ((m : ℝ) - 1) = 2 * (m : ℝ) - 2 by ring]
    have hgi : Integrable g μ := integrable_finsetSum _ (fun σ _ => (hint σ n).const_mul _)
    have hg : (∫ ω, g ω ∂μ) = ∑ σ ∈ (c ρ).support, c ρ σ * f σ m := by
      dsimp only [g]
      rw [integral_finsetSum _ (fun σ _ => (hint σ n).const_mul (c ρ σ))]
      simp only [integral_const_mul, f, n]
    change (∫ ω, X ρ (m + 1 - s) ω ∂μ) = _
    rw [hn, ← integral_condExp (F.le n), integral_congr_ae (hrec ρ hρ n)]
    change (∫ ω, k * X ρ n ω + d⁻¹ * g ω ∂μ) = _
    rw [integral_add ((hint ρ n).const_mul k) (hgi.const_mul _),
      integral_const_mul, integral_const_mul, hg, hd, hk]
    rw [div_eq_inv_mul (∑ σ ∈ (c ρ).support, c ρ σ * f σ m)]
  obtain ⟨C, hC, γ, _, hbound⟩ := triangular_upper_mean f c s hs hc hlt hOne hstep τ hτ
  refine ⟨C, hC, γ, hbound.mono (fun m hm => ?_)⟩
  rw [abs_of_nonneg (integral_nonneg (hpos τ (m - s))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact hm

end BGW.RandomGrowth.AttachmentMartingale
