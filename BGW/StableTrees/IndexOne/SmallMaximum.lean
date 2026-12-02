/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Concentration
public import BGW.StableTrees.IndexOne.FukNagaev

import BGW.StableTrees.IndexOne.ConcentrationAux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local endpoint contribution when every jump is small

This module bounds the probability that an index-one walk has a prescribed centered endpoint
while all its jumps are small. A two-block estimate combines concentration on one block with a
large-deviation estimate on the other, and the assembled bound compares the resulting event
with the local atom at the unshifted endpoint.
-/

@[expose] public section

namespace BGW.StableTrees.IndexOne

open MeasureTheory Filter Topology
open BGW.Analysis.RegularVariation
open scoped BigOperators

private theorem measureReal_prod_le_mul_of_fiber {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (α × β)) (hs : MeasurableSet s) (A : Set α) (B F : ℝ)
    (hB : 0 ≤ B) (hA : μ.real A ≤ F)
    (hfiber : ∀ x, ν.real (Prod.mk x ⁻¹' s) ≤ A.indicator (fun _ => B) x) :
    (μ.prod ν).real s ≤ B * F := by
  have hint : Integrable (fun x => ν.real (Prod.mk x ⁻¹' s)) μ :=
    Measure.integrable_measure_prodMk_left hs (measure_ne_top _ _)
  have hind : Integrable (A.indicator (fun _ => B)) μ :=
    (integrable_const B).indicator MeasurableSet.of_discrete
  have hsint : Integrable (s.indicator (1 : (α × β) → ℝ)) (μ.prod ν) :=
    (integrable_const 1).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hsint]
  have heq (x : α) : (∫ y, s.indicator (1 : (α × β) → ℝ) (x, y) ∂ν) =
      ν.real (Prod.mk x ⁻¹' s) := by
    rw [← integral_indicator_one (measurable_prodMk_left hs)]
    rfl
  calc
    (∫ x, ∫ y, s.indicator (1 : (α × β) → ℝ) (x, y) ∂ν ∂μ) =
        ∫ x, ν.real (Prod.mk x ⁻¹' s) ∂μ :=
      integral_congr_ae (ae_of_all _ heq)
    _ ≤ ∫ x, A.indicator (fun _ => B) x ∂μ :=
      integral_mono hint hind hfiber
    _ = μ.real A * B := by rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul]
    _ ≤ B * F := by
      have hh : μ.real A * B ≤ F * B := mul_le_mul_of_nonneg_right hA hB
      nlinarith

private theorem measureReal_prod_swap_le_mul_of_fiber {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (α × β)) (hs : MeasurableSet s) (A : Set β) (B F : ℝ)
    (hB : 0 ≤ B) (hA : ν.real A ≤ F)
    (hfiber : ∀ y, μ.real ((fun x => (x, y)) ⁻¹' s) ≤ A.indicator (fun _ => B) y) :
    (μ.prod ν).real s ≤ B * F := by
  have hswap : (μ.prod ν).real s = (ν.prod μ).real (Prod.swap ⁻¹' s) := by
    rw [← Measure.prod_swap, map_measureReal_apply measurable_swap hs]
  rw [hswap]
  apply measureReal_prod_le_mul_of_fiber ν μ (Prod.swap ⁻¹' s)
    (measurable_swap hs) A B F hB hA
  intro y
  simpa only [Set.preimage_preimage, Function.comp_def, Prod.swap_prod_mk] using hfiber y

private theorem measureReal_two_block_add (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (p q : ℕ) (t : ℤ) (m z₀ y B F : ℝ)
    (htotal : 2 * z₀ ≤ (t : ℝ) - (p + q : ℕ) * m)
    (hconc : ∀ j : ℕ, j = p ∨ j = q → ∀ s : ℤ,
      (Measure.pi fun _ : Fin j => ν).real {x | ∑ i, x i = s} ≤ B)
    (hlarge : ∀ j : ℕ, j = p ∨ j = q →
      (Measure.pi fun _ : Fin j => ν).real {x | z₀ ≤ (∑ i, (x i : ℝ)) - j * m ∧
        ∀ i, (x i : ℝ) ≤ y} ≤ F) :
    ((Measure.pi fun _ : Fin p => ν).prod (Measure.pi fun _ : Fin q => ν)).real
      {w | (∑ i, w.1 i) + (∑ i, w.2 i) = t ∧
        (∀ i, (w.1 i : ℝ) ≤ y) ∧ (∀ i, (w.2 i : ℝ) ≤ y)} ≤ 2 * B * F := by
  let μ := Measure.pi fun _ : Fin p => ν
  let ρ := Measure.pi fun _ : Fin q => ν
  let E : Set ((Fin p → ℤ) × (Fin q → ℤ)) :=
    {w | (∑ i, w.1 i) + (∑ i, w.2 i) = t ∧
      (∀ i, (w.1 i : ℝ) ≤ y) ∧ (∀ i, (w.2 i : ℝ) ≤ y)}
  let P : Set (Fin p → ℤ) := {x | z₀ ≤ (∑ i, (x i : ℝ)) - p * m ∧
    ∀ i, (x i : ℝ) ≤ y}
  let Q : Set (Fin q → ℤ) := {x | z₀ ≤ (∑ i, (x i : ℝ)) - q * m ∧
    ∀ i, (x i : ℝ) ≤ y}
  have hB : 0 ≤ B := measureReal_nonneg.trans (hconc p (Or.inl rfl) 0)
  have hP : μ.real P ≤ F := hlarge p (Or.inl rfl)
  have hQ : ρ.real Q ≤ F := hlarge q (Or.inr rfl)
  have hleft : (μ.prod ρ).real (E ∩ Prod.fst ⁻¹' P) ≤ B * F := by
    apply measureReal_prod_le_mul_of_fiber μ ρ _ MeasurableSet.of_discrete P B F hB hP
    intro u
    by_cases hu : u ∈ P
    · rw [Set.indicator_of_mem hu]
      apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (hconc q (Or.inr rfl) (t - ∑ i, u i))
      intro v hv
      change (∑ i, v i) = t - ∑ i, u i
      have hh := hv.1
      dsimp only [E] at hh
      have hendpoint : (∑ i, u i) + (∑ i, v i) = t := hh.1
      omega
    · rw [Set.indicator_of_notMem hu]
      have hempty : Prod.mk u ⁻¹' (E ∩ Prod.fst ⁻¹' P) = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        exact fun hv => hu hv.2
      rw [hempty]
      simp
  have hright : (μ.prod ρ).real (E ∩ (Prod.fst ⁻¹' P)ᶜ) ≤ B * F := by
    apply measureReal_prod_swap_le_mul_of_fiber μ ρ _ MeasurableSet.of_discrete Q B F hB hQ
    intro v
    by_cases hv : v ∈ Q
    · rw [Set.indicator_of_mem hv]
      apply (measureReal_mono ?_ (measure_ne_top _ _)).trans (hconc p (Or.inl rfl) (t - ∑ i, v i))
      intro u hu
      change (∑ i, u i) = t - ∑ i, v i
      have hh := hu.1
      dsimp only [E] at hh
      have hendpoint : (∑ i, u i) + (∑ i, v i) = t := hh.1
      omega
    · rw [Set.indicator_of_notMem hv]
      have hempty : (fun u => (u, v)) ⁻¹' (E ∩ (Prod.fst ⁻¹' P)ᶜ) = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        intro hu
        apply hv
        obtain ⟨hendpoint, hpu, hqv⟩ := hu.1
        have hpnot : ¬z₀ ≤ (∑ i, (u i : ℝ)) - (p : ℝ) * m := by
          intro hlarge
          exact hu.2 ⟨hlarge, hpu⟩
        have heq : ((∑ i, u i : ℤ) : ℝ) + ((∑ i, v i : ℤ) : ℝ) = (t : ℝ) := by
          exact_mod_cast hendpoint
        push_cast at heq
        have hpq : ((p + q : ℕ) : ℝ) = (p : ℝ) + (q : ℝ) := by norm_num
        rw [hpq] at htotal
        refine ⟨?_, hqv⟩
        exact by linarith
      rw [hempty]
      simp
  have hcover : E = (E ∩ Prod.fst ⁻¹' P) ∪ (E ∩ (Prod.fst ⁻¹' P)ᶜ) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    by_cases hw : w.1 ∈ P <;> simp [hw]
  change (μ.prod ρ).real E ≤ 2 * B * F
  rw [hcover]
  calc
    _ ≤ (μ.prod ρ).real (E ∩ Prod.fst ⁻¹' P) +
        (μ.prod ρ).real (E ∩ (Prod.fst ⁻¹' P)ᶜ) := measureReal_union_le _ _
    _ ≤ B * F + B * F := add_le_add hleft hright
    _ = 2 * B * F := by ring

/-- Two-block splitting bound. Let `p + q = n`, let `ν` be a probability measure on `ℤ`, and let
`t : ℤ` be an endpoint. Suppose `htotal : 2 * z₀ ≤ t - n * m`, a condition on the endpoint `t`.
Suppose `hconc`: for block lengths `j = p` and `j = q`, every exact-sum atom
`{x | ∑ i, x i = s}` of the `j`-fold product has mass at most `B`. Suppose `hlarge`: for `j = p`
and `j = q`, the `j`-fold product event `{z₀ ≤ ∑ i, x i - j * m ∧ ∀ i, x i ≤ y}` has mass at
most `F`. Then the `n`-fold product event `{∑ i, x i = t ∧ ∀ i, x i ≤ y}` has mass at most
`2 * B * F`. The cutoff `y` is one-sided: there is no lower bound on `x i`. Blocks may be empty.
Every finite product is a probability measure, including the empty product, so `Measure.real`
sees only finite masses; the block hypotheses imply `0 ≤ B` and `0 ≤ F`, and no sign condition
is needed on `m`, `z₀`, or `y`. -/
theorem measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {p q n : ℕ} (hpq : p + q = n) (t : ℤ) (m z₀ y B F : ℝ)
    (htotal : 2 * z₀ ≤ (t : ℝ) - n * m)
    (hconc : ∀ j : ℕ, j = p ∨ j = q → ∀ s : ℤ,
      (Measure.pi fun _ : Fin j => ν).real {x | ∑ i, x i = s} ≤ B)
    (hlarge : ∀ j : ℕ, j = p ∨ j = q →
      (Measure.pi fun _ : Fin j => ν).real {x | z₀ ≤ (∑ i, (x i : ℝ)) - j * m ∧
        ∀ i, (x i : ℝ) ≤ y} ≤ F) :
    (Measure.pi fun _ : Fin n => ν).real {x | (∑ i, x i) = t ∧
      ∀ i, (x i : ℝ) ≤ y} ≤ 2 * B * F := by
  subst n
  let E : ((Fin p → ℤ) × (Fin q → ℤ)) ≃ᵐ (Fin (p + q) → ℤ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℤ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (p + q) => ℤ) finSumFinEquiv)
  have hpres : MeasurePreserving E
      ((Measure.pi fun _ : Fin p => ν).prod (Measure.pi fun _ : Fin q => ν))
      (Measure.pi fun _ : Fin (p + q) => ν) :=
    (measurePreserving_piCongrLeft (α := fun _ : Fin (p + q) => ℤ)
      (μ := fun _ : Fin (p + q) => ν) finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin q => ν))
  rw [← hpres.map_eq, map_measureReal_apply E.measurable MeasurableSet.of_discrete]
  have hset : E ⁻¹' {x | (∑ i, x i) = t ∧ ∀ i, (x i : ℝ) ≤ y} =
      {w | (∑ i, w.1 i) + (∑ i, w.2 i) = t ∧
        (∀ i, (w.1 i : ℝ) ≤ y) ∧ (∀ i, (w.2 i : ℝ) ≤ y)} := by
    ext w
    change ((∑ i, E w i) = t ∧ ∀ i, (E w i : ℝ) ≤ y) ↔ _
    have hevalLeft (i : Fin p) : E w (Fin.castAdd q i) = w.1 i := by
      rw [← finSumFinEquiv_apply_left]
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (p + q) => ℤ) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℤ)).symm w) (Sum.inl i)
    have hevalRight (i : Fin q) : E w (Fin.natAdd p i) = w.2 i := by
      rw [← finSumFinEquiv_apply_right]
      exact MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin (p + q) => ℤ) finSumFinEquiv
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin q => ℤ)).symm w) (Sum.inr i)
    have hsum : (∑ i, E w i) = (∑ i, w.1 i) + (∑ i, w.2 i) := by
      rw [Fin.sum_univ_add]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => hevalLeft i
      · exact Finset.sum_congr rfl fun i _ => hevalRight i
    rw [hsum]
    constructor
    · rintro ⟨ht, hy⟩
      refine ⟨ht, ?_, ?_⟩
      · intro i
        have hh := hy (Fin.castAdd q i)
        simpa only [hevalLeft] using hh
      · intro i
        have hh := hy (Fin.natAdd p i)
        simpa only [hevalRight] using hh
    · rintro ⟨ht, hpu, hqv⟩
      refine ⟨ht, fun i => ?_⟩
      induction i using Fin.addCases with
      | left i => simpa only [hevalLeft] using hpu i
      | right i => simpa only [hevalRight] using hqv i
  rw [hset]
  exact measureReal_two_block_add ν p q t m z₀ y B F htotal hconc hlarge


private theorem nonstrict_tail_pos_of_stepLaw {ν : Measure ℤ} [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) (x : ℝ) : 0 < ν.real {z : ℤ | x ≤ (z : ℝ)} := by
  apply (hν.tail_pos x).trans_le
  exact measureReal_mono (fun w hw => show x ≤ (w : ℝ) from hw.le) (measure_ne_top ν _)

private theorem atom_mul_div_strictTail_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hν : IsIndexOneStepLaw ν) {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.real {(n : ℤ)} /
      ν.real {z : ℤ | (n : ℝ) < (z : ℝ)}) atTop (𝓝 1) := by
  have hnon := (nonstrictTail_div_local_tendsto_one ν hpos hLmeas hLsv hlocal).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hnoninv := hnon.inv₀ one_ne_zero
  have hstrict := hν.nonstrict_div_strict_tendsto_one.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hprod := (hlocal.mul hnoninv).mul hstrict
  simp only [Function.comp_def, inv_div, mul_one, inv_one] at hprod
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL0 : 0 < L n := hpos _ hnR
  have hU0 : 0 < ν.real {z : ℤ | (n : ℝ) ≤ (z : ℝ)} := nonstrict_tail_pos_of_stepLaw hν n
  have hT0 : 0 < ν.real {z : ℤ | (n : ℝ) < (z : ℝ)} := hν.tail_pos n
  simp only [Set.ofPred_eq_eq_singleton]
  field_simp [hL0.ne', hU0.ne', hT0.ne']

private theorem strictTail_const_mul_div_tendsto {ν : Measure ℤ}
    (hν : IsIndexOneStepLaw ν) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun x : ℝ => ν.real {z : ℤ | δ * x < (z : ℝ)} /
      ν.real {z : ℤ | x < (z : ℝ)}) atTop (𝓝 (1 / δ)) := by
  simpa only [Real.rpow_neg_one, one_div] using hν.tail δ hδ

/-- An index-one small-maximum estimate for the proof of [Berger2019], Theorem 2.4, §6.2.
Let `ν` be an index-one step law (`hν`) with `0 < ν{-1}`
(`hminus`: retained to apply the concentration interface and passed to
it; the underlying concentration estimate does not need it, span one following from the local
model). Let `L` be positive on `(0, ∞)` (`hpos`), measurable
(`hLmeas`) and slowly varying (`hLsv`), with `ν{n} / (L n / n ^ 2) → 1` (`hlocal`). Let
`a : ℕ → ℝ` be a real sequence with `n * ν{z | a n ≤ z} → 1` (`ha`). Then for every `τ > 0`
there exists `δ ∈ (0, 1/2)`, chosen first, then `N`, then a real `R` with no sign condition, such
that for all `n ≥ N` and all integers `z` with `R * a n ≤ z`, the `n`-fold product mass of
`{x | ∑ i, x i = z + ⌊truncCentering ν a n⌋ ∧ ∀ i, x i ≤ δ * z}` is at most `τ * n * ν{z}`. The
cutoff is one-sided, and the comparison atom is at the unshifted `z`. No positivity of `z` or
`a n` is assumed: the claim concerns only the pairs `(n, z)` with `R * a n ≤ z`. -/
theorem IsIndexOneStepLaw.pi_sum_smallMax
    {ν : Measure ℤ} [IsProbabilityMeasure ν] (hν : IsIndexOneStepLaw ν)
    {L : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → 0 < L x)
    (hLmeas : Measurable L) (hLsv : SlowlyVarying L)
    (hlocal : Tendsto (fun n : ℕ => ν.real {z : ℤ | z = (n : ℤ)} /
      (L n / (n : ℝ) ^ 2)) atTop (𝓝 1))
    (hminus : 0 < ν.real {-1})
    {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ) *
      ν.real {z : ℤ | a n ≤ (z : ℝ)}) atTop (𝓝 1)) :
    ∀ τ : ℝ, 0 < τ → ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∃ N : ℕ, ∃ R : ℝ, ∀ n : ℕ, N ≤ n → ∀ z : ℤ,
        R * a n ≤ (z : ℝ) →
          (Measure.pi fun _ : Fin n => ν).real
            {x | ∑ i, x i = z + ⌊truncCentering ν a n⌋ ∧
              ∀ i, (x i : ℝ) ≤ δ * (z : ℝ)} ≤
            τ * ((n : ℝ) * ν.real {z}) := by
  intro τ hτ
  obtain ⟨C, hC, NC, hNC, hconc⟩ := hν.pi_sum_concentration_scale hpos hLmeas hLsv hlocal hminus ha
  obtain ⟨c, hc, K, hK, NF, hfuk⟩ := hν.fukNagaev ha
  obtain ⟨Cp, Rp, hCp, hRp, hPot⟩ := hν.scaledTail_potter_bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  let D := Real.exp 8 * (8 / c) ^ 4
  let η := τ / (2 * C)
  let G := 8 * D * Cp ^ 3
  let R₀ := (4 * G / η) ^ 2
  let R := max 1 (max 32 (max (4 * K) R₀))
  have hD : 0 < D := by dsimp [D]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR32 : 32 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRK : 4 * K ≤ R := (le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hRR₀ : R₀ ≤ R := (le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)
  have hscale := hν.tendsto_rescaled_strictTail ha one_pos
  have htailRatio := strictTail_const_mul_div_tendsto hν (show (0 : ℝ) < 1 / 32 by norm_num)
  have hatomRatio := atom_mul_div_strictTail_tendsto ν hν hpos hLmeas hLsv hlocal
  have hscaleLimit : (1 / (1 : ℝ)) = 1 := by norm_num
  rw [hscaleLimit] at hscale
  simp only [one_mul] at hscale
  have htailLimit : (1 / (1 / 32 : ℝ)) = 32 := by norm_num
  rw [htailLimit] at htailRatio
  have hAtomEvent : ∀ᶠ k : ℕ in atTop,
      1 / 2 < (k : ℝ) * ν.real {(k : ℤ)} /
        ν.real {z : ℤ | (k : ℝ) < (z : ℝ)} :=
    hatomRatio.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  obtain ⟨Kz, hKz⟩ := eventually_atTop.1 hAtomEvent
  have hZevent : ∀ᶠ z : ℝ in atTop,
      ν.real {w : ℤ | (1 / 32 : ℝ) * z < (w : ℝ)} /
        ν.real {w : ℤ | z < (w : ℝ)} < 64 :=
    htailRatio.eventually (Iio_mem_nhds (show (32 : ℝ) < 64 by norm_num))
  obtain ⟨Z, hZ⟩ := eventually_atTop.1 hZevent
  have hevent : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ max Rp (max 1 (max Z Kz / R)) ≤ a n ∧ (n : ℝ) *
        ν.real {z : ℤ | a n < (z : ℝ)} < 2 := by
    filter_upwards [eventually_ge_atTop 2,
      (hν.tendsto_scale_atTop ha).eventually_ge_atTop (max Rp (max 1 (max Z Kz / R))),
      hscale.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with n hn ha' hs
    exact ⟨hn, ha', hs⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hevent
  refine ⟨1 / 32, by norm_num, by norm_num, max N₀ (max NC NF), R, ?_⟩
  intro n hn z hz
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnC : NC ≤ n := (le_max_left _ _).trans (le_max_right _ _) |>.trans hn
  have hnF : NF ≤ n := (le_max_right _ _).trans (le_max_right _ _) |>.trans hn
  obtain ⟨hn2, haMin, hscaleN⟩ := hN₀ n hn₀
  have haRp : Rp ≤ a n := (le_max_left _ _).trans haMin
  have ha1 : 1 ≤ a n := (le_max_left _ _).trans (le_max_right _ _) |>.trans haMin
  have haZR : max Z Kz / R ≤ a n := (le_max_right _ _).trans (le_max_right _ _) |>.trans haMin
  have ha0 : 0 < a n := zero_lt_one.trans_le ha1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hRA : R * a n ≤ (z : ℝ) := hz
  have hzA : a n ≤ (z : ℝ) := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hR1 ha0.le).trans hRA
  have hz0 : 0 < (z : ℝ) := (mul_pos hR ha0).trans_le hRA
  have hz0Int : 0 ≤ z := by exact_mod_cast hz0.le
  have hzZ : Z ≤ (z : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left haZR hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at hh
    exact (le_max_left Z Kz).trans (hh.trans hRA)
  have hzK : Kz ≤ z.toNat := by
    have hh := mul_le_mul_of_nonneg_left haZR hR.le
    rw [mul_div_cancel₀ _ hR.ne'] at hh
    have hh' : (Kz : ℝ) ≤ (z : ℝ) := (le_max_right Z Kz).trans (hh.trans hRA)
    have hzNat : (z.toNat : ℝ) = (z : ℝ) := by
      have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0Int
      exact_mod_cast heq
    have hh'' : (Kz : ℝ) ≤ (z.toNat : ℝ) := by rw [hzNat]; exact hh'
    exact_mod_cast hh''
  have hzRdiv : R ≤ (z : ℝ) / a n := (le_div_iff₀ ha0).mpr hRA
  have htailZ := hZ (z : ℝ) hzZ
  have hatomZ := hKz z.toNat hzK
  have hzNat : (z.toNat : ℝ) = (z : ℝ) := by
    have heq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0Int
    exact_mod_cast heq
  rw [hzNat] at hatomZ
  simp only [Int.toNat_of_nonneg hz0Int] at hatomZ
  have hTz : 0 < ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} := hν.tail_pos z
  have hTa : 0 < ν.real {w : ℤ | a n < (w : ℝ)} := hν.tail_pos (a n)
  have hTy : 0 < ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)} := hν.tail_pos _
  have htailY : ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)} ≤ 64 *
      ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} := by
    apply (div_le_iff₀ hTz).mp
    have hh : (1 / 32 : ℝ) * (z : ℝ) = (z : ℝ) / 32 := by ring
    simpa only [hh] using htailZ.le
  have hscaleN' : (n : ℝ) * ν.real {w : ℤ | a n < (w : ℝ)} ≤ 2 := hscaleN.le
  have hsmall : (n : ℝ) ^ 3 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 3 *
      ((z : ℝ) / a n) ≤ 8 * Cp ^ 3 / Real.sqrt R := by
    have hp := (hPot (a n) (z : ℝ) haRp hzA).2
    have hu : 0 < (z : ℝ) / a n := div_pos hz0 ha0
    have huR : Real.sqrt R ≤ Real.sqrt ((z : ℝ) / a n) := Real.sqrt_le_sqrt hzRdiv
    have hpowScale : ((n : ℝ) * ν.real {w : ℤ | a n < (w : ℝ)}) ^ 3 ≤ 2 ^ 3 :=
      pow_le_pow_left₀ (by positivity) hscaleN' 3
    have hpowPot : (((z : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)}) /
        (a n * ν.real {w : ℤ | a n < (w : ℝ)})) ^ 3 ≤
        (Cp * Real.sqrt ((z : ℝ) / a n)) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity) _ 3
      simpa only [Real.sqrt_eq_rpow] using hp
    have hsqrt : Real.sqrt ((z : ℝ) / a n) ^ 2 = (z : ℝ) / a n :=
      Real.sq_sqrt hu.le
    have hid : (n : ℝ) ^ 3 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 3 *
        ((z : ℝ) / a n) =
        ((n : ℝ) * ν.real {w : ℤ | a n < (w : ℝ)}) ^ 3 *
          (((z : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)}) /
            (a n * ν.real {w : ℤ | a n < (w : ℝ)})) ^ 3 * (a n / (z : ℝ)) ^ 2 := by
      field_simp [ha0.ne', hz0.ne', hTa.ne', hTz.ne']
    rw [hid]
    calc
      _ ≤ 2 ^ 3 * (Cp * Real.sqrt ((z : ℝ) / a n)) ^ 3 * (a n / (z : ℝ)) ^ 2 := by
        gcongr
      _ = 8 * Cp ^ 3 * Real.sqrt ((z : ℝ) / a n) ^ 3 * (a n / (z : ℝ)) ^ 2 := by ring
      _ = 8 * Cp ^ 3 * (((z : ℝ) / a n) * Real.sqrt ((z : ℝ) / a n)) *
          (a n / (z : ℝ)) ^ 2 := by
        congr 3
        calc
          Real.sqrt ((z : ℝ) / a n) ^ 3 = Real.sqrt ((z : ℝ) / a n) ^ 2 *
              Real.sqrt ((z : ℝ) / a n) := by ring
          _ = ((z : ℝ) / a n) * Real.sqrt ((z : ℝ) / a n) := by rw [hsqrt]
      _ = 8 * Cp ^ 3 / Real.sqrt ((z : ℝ) / a n) := by
        have hs0 : Real.sqrt ((z : ℝ) / a n) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
        field_simp [hs0, ha0.ne', hz0.ne']
        have hh := congrArg (fun x => a n * x) hsqrt
        field_simp [ha0.ne'] at hh
        simpa [div_eq_mul_inv, mul_comm] using hh
      _ ≤ 8 * Cp ^ 3 / Real.sqrt R := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) huR
  have hsqrtR : 4 * G / η ≤ Real.sqrt R := by
    have hs : Real.sqrt R₀ ≤ Real.sqrt R := Real.sqrt_le_sqrt hRR₀
    have heq : Real.sqrt R₀ = 4 * G / η := by
      dsimp [R₀]
      exact Real.sqrt_sq (by positivity)
    rwa [heq] at hs
  have hmain : D * ((n : ℝ) ^ 3 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 3 *
      ((z : ℝ) / a n)) ≤ η / 2 := by
    calc
      _ ≤ D * (8 * Cp ^ 3 / Real.sqrt R) :=
        mul_le_mul_of_nonneg_left hsmall hD.le
      _ = G / Real.sqrt R := by dsimp [G]; ring
      _ ≤ η / 2 := by
        apply (div_le_iff₀ (Real.sqrt_pos.mpr hR)).mpr
        have hh := mul_le_mul_of_nonneg_right hsqrtR (show (0 : ℝ) ≤ η / 2 by positivity)
        have hid : (4 * G / η) * (η / 2) = 2 * G := by
          field_simp [hη.ne']
          ring
        rw [hid] at hh
        nlinarith only [hh, hG]
  have hFuk : (Measure.pi fun _ : Fin n => ν).real
      {x | ∑ i, x i = z + ⌊truncCentering ν a n⌋ ∧
        ∀ i, (x i : ℝ) ≤ (1 / 32 : ℝ) * (z : ℝ)} ≤
        2 * (C / a n) * (D * (n : ℝ) ^ 4 *
          ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4) := by
    let F := Real.exp ((z : ℝ) / 4 / ((z : ℝ) / 32)) *
      (1 + c * ((z : ℝ) / 4) / ((n : ℝ) * ((z : ℝ) / 32) *
        ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)})) ^
          (-((z : ℝ) / 4 / (2 * ((z : ℝ) / 32))))
    have hl (j : ℕ) (hjn : j ≤ n) : (Measure.pi fun _ : Fin j => ν).real
        {x | (z : ℝ) / 4 ≤ (∑ i, (x i : ℝ)) - j * truncMean ν (a n) ∧
          ∀ i, (x i : ℝ) ≤ (z : ℝ) / 32} ≤ F := by
      apply hfuk n hnF j hjn ((z : ℝ) / 4) ((z : ℝ) / 32)
      · have hh := mul_le_mul_of_nonneg_right hRK ha0.le
        nlinarith
      · have hh := mul_le_mul_of_nonneg_right hR32 ha0.le
        nlinarith
      · linarith
    have hc' (j : ℕ) (hjn : n ≤ 3 * j) (hjn' : 3 * j ≤ 3 * n) (s : ℤ) :
        (Measure.pi fun _ : Fin j => ν).real {x | ∑ i, x i = s} ≤ C / a n :=
      hconc n hnC j hjn hjn' s
    have htotal : 2 * ((z : ℝ) / 4) ≤
        ((z + ⌊truncCentering ν a n⌋ : ℤ) : ℝ) - n * truncMean ν (a n) := by
      have hfloor := Int.lt_floor_add_one (truncCentering ν a n)
      have hz2 : (2 : ℝ) ≤ z := by
        have hh := mul_le_mul_of_nonneg_right hR32 ha0.le
        have hh32 : 32 * a n ≤ (z : ℝ) := hh.trans hRA
        have ha32 : 32 ≤ 32 * a n := by nlinarith only [ha1]
        nlinarith only [hh32, ha32]
      push_cast
      unfold truncCentering at hfloor ⊢
      linarith only [hfloor, hz2]
    have hg := measureReal_pi_sum_eq_and_forall_le_le_two_mul_of_add_eq ν
      (p := n / 2) (q := n - n / 2) (by omega) (z + ⌊truncCentering ν a n⌋)
      (truncMean ν (a n)) ((z : ℝ) / 4) ((z : ℝ) / 32) (C / a n) F htotal
      (by rintro j (rfl | rfl) s
          · exact hc' _ (by omega) (by omega) s
          · exact hc' _ (by omega) (by omega) s)
      (by rintro j (rfl | rfl)
          · exact hl _ (by omega)
          · exact hl _ (by omega))
    have hF : F ≤ D * (n : ℝ) ^ 4 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4 := by
      have hWpos : 0 < (n : ℝ) * ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)} :=
        mul_pos hnR hTy
      let r := 8 * c / ((n : ℝ) * ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)})
      have hr : 0 < r := by dsimp [r]; positivity
      have hrle : r ≤ 1 + r := by linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos hr hrle (by norm_num : (-4 : ℝ) ≤ 0)
      have hreq : r ^ (-4 : ℝ) =
          (((n : ℝ) * ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)}) / (8 * c)) ^ 4 := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
          Real.rpow_natCast, ← inv_pow r 4]
        congr 1
        dsimp [r]
        field_simp [hc.ne', hWpos.ne']
      have hexp : (z : ℝ) / 4 / ((z : ℝ) / 32) = 8 := by
        field_simp [hz0.ne']
        norm_num
      have hratio : c * ((z : ℝ) / 4) / ((n : ℝ) * ((z : ℝ) / 32) *
          ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)}) = r := by
        dsimp [r]
        field_simp [hz0.ne']
        norm_num
      have hexponent : -((z : ℝ) / 4 / (2 * ((z : ℝ) / 32))) = -4 := by
        field_simp [hz0.ne']
        norm_num
      have hbase : F = Real.exp 8 * (1 + r) ^ (-4 : ℝ) := by
        dsimp [F]
        rw [hexp, hratio, hexponent]
      rw [hbase]
      calc
        _ ≤ Real.exp 8 * (((n : ℝ) * ν.real {w : ℤ | (z : ℝ) / 32 < (w : ℝ)}) /
            (8 * c)) ^ 4 := by
          rw [← hreq]
          exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
        _ ≤ Real.exp 8 * ((64 * ((n : ℝ) *
            ν.real {w : ℤ | (z : ℝ) < (w : ℝ)})) / (8 * c)) ^ 4 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply pow_le_pow_left₀ (by positivity) _ 4
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc
            _ ≤ (n : ℝ) * (64 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)}) :=
              mul_le_mul_of_nonneg_left htailY (Nat.cast_nonneg n)
            _ = 64 * ((n : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)}) := by ring
        _ = D * (n : ℝ) ^ 4 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4 := by
          dsimp [D]
          field_simp [hc.ne']
          ring
    calc
      _ ≤ 2 * (C / a n) * F := by
        have hy : (1 / 32 : ℝ) * (z : ℝ) = (z : ℝ) / 32 := by ring
        simpa only [hy] using hg
      _ ≤ 2 * (C / a n) * (D * (n : ℝ) ^ 4 *
          ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
  calc
    _ ≤ 2 * (C / a n) * (D * (n : ℝ) ^ 4 *
        ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4) := hFuk
    _ ≤ 2 * (C / a n) * (η * (a n * (n : ℝ) * ν.real {z})) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlocalLower : a n * (n : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} / (2 * z) ≤
          a n * (n : ℝ) * ν.real {z} := by
        have hh : ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} / 2 ≤
            (z : ℝ) * ν.real {z} := by
          have hh' : (1 / 2 : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} <
              (z : ℝ) * ν.real {z} := (lt_div_iff₀ hTz).mp hatomZ
          nlinarith only [hh']
        have hh' : ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} / (2 * (z : ℝ)) ≤
            ν.real {z} := by
          apply (div_le_iff₀ (show (0 : ℝ) < 2 * (z : ℝ) by positivity)).mpr
          nlinarith only [hh]
        have hmul := mul_le_mul_of_nonneg_left hh'
          (mul_nonneg ha0.le (Nat.cast_nonneg n))
        convert hmul using 1
        all_goals ring
      calc
        D * (n : ℝ) ^ 4 * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} ^ 4 ≤
            η * (a n * (n : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} / (2 * z)) := by
          rw [show η * (a n * (n : ℝ) * ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} /
            (2 * (z : ℝ))) = (η * (a n * (n : ℝ) *
              ν.real {w : ℤ | (z : ℝ) < (w : ℝ)})) / (2 * (z : ℝ)) by ring]
          apply (le_div_iff₀ (by positivity)).mpr
          have hh := mul_le_mul_of_nonneg_right hmain
            (show (0 : ℝ) ≤ 2 * a n * (n : ℝ) *
              ν.real {w : ℤ | (z : ℝ) < (w : ℝ)} by positivity)
          have hzdiv : (z : ℝ) / a n * a n = z := by field_simp [ha0.ne']
          convert hh using 1
          all_goals field_simp [ha0.ne', hz0.ne']
        _ ≤ η * (a n * (n : ℝ) * ν.real {z}) := mul_le_mul_of_nonneg_left hlocalLower hη.le
    _ = τ * ((n : ℝ) * ν.real {z}) := by
      dsimp [η]
      field_simp [hC.ne', ha0.ne']

end BGW.StableTrees.IndexOne
