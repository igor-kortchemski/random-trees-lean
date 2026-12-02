/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.RealWalkTightness
public import BGW.StableTrees.RealAttractionBounds
public import BGW.Probability.RealWalkMaximal
public import BGW.Probability.RealWalkExitCount
public import BGW.Skorokhod.ExitPartition
public import BGW.Skorokhod.Tightness
public import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import BGW.Skorokhod.Separable
import BGW.Skorokhod.CompleteMetricCompleteness
import BGW.Skorokhod.MeasurableExtrema
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Order.Lattice

/-!
# Tightness of real walk step paths

The laws of the floor-step paths of a real iid walk are tight on Skorokhod space.  The proof
transfers compact containment and modulus bounds from the walk to its path law.

This is the tightness half of the functional limit theorem for walks in a stable domain of
attraction (item C17 of `CLASSICAL_THEORY_INPUTS.md`), through Billingsley's criterion with the
modulus `w'` (P. Billingsley, *Convergence of Probability Measures*, 1999, Theorem 13.2).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BGW.StableTrees

open BGW.Probability.RealWalk BGW.Skorokhod

/-! ### Eventual estimates and tightness for an attracted walk -/

/-- For every positive tolerance, the step-path laws eventually stay in one bounded interval
with all but that much mass. -/
theorem IsRealStableAttracted.stepPath_bounded_eventually {ν : ProbabilityMeasure ℝ} {θ : ℝ}
    {B : ℕ → ℝ} (h : IsRealStableAttracted ν θ B) {T : ℝ} (hT : 0 < T) :
    ∀ η > 0, ∃ K : Set ℝ, Bornology.IsBounded K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (stepPathLaw ν T B n : Measure (D T ℝ)) {f | ∃ t, f t ∉ K} ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hKpos, NK, htail⟩ := h.horizon_max_tight hT η hη
  obtain ⟨Npos, hpos⟩ := Filter.eventually_atTop.1 h.pos
  refine ⟨Set.Icc (-K) K, Metric.isBounded_Icc _ _, max NK Npos, ?_⟩
  intro n hn
  have hnK : NK ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : Npos ≤ n := le_trans (le_max_right _ _) hn
  calc
    _ ≤ ENNReal.ofReal (maxTail ν ⌊(n : ℝ) * T⌋₊ (K * B n)) :=
      stepPathLaw_not_mem_Icc_le ν hT B n (hpos n hnpos) K
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (htail n hnK)

/-- The step-path laws eventually have arbitrarily small Skorokhod modulus at a sufficiently
short time scale. -/
theorem IsRealStableAttracted.stepPath_modulus_eventually {ν : ProbabilityMeasure ℝ} {θ : ℝ}
    {B : ℕ → ℝ} (h : IsRealStableAttracted ν θ B) {T : ℝ} (hT : 0 < T) :
    ∀ ε > 0, ∀ η > 0, ∃ δ : ℝ, 0 < δ ∧ δ < T ∧ ∃ N : ℕ, ∀ n ≥ N,
      (stepPathLaw ν T B n : Measure (D T ℝ)) {f | ε < cadlagModulus f δ} ≤
        ENNReal.ofReal η := by
  intro ε hε η hη
  let e := ε / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨a, ha, Nsafe, hsafe⟩ := h.small_block_max e he (1 / 2) (by norm_num)
  let C := 2 * (2 * T / a + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let q := η / (2 * (C + 2))
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨α, hα, Nshort, hshort⟩ := h.small_block_max e he q hq
  let δ := min (α / 4) (T / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδα : δ ≤ α / 4 := min_le_left _ _
  have hδT4 : 4 * δ < T := by
    have hδT : δ ≤ T / 8 := min_le_right _ _
    dsimp [δ] at hδT ⊢
    nlinarith [hT]
  have hδT : δ < T := by linarith
  have hδT2 : 2 * δ ≤ T := by linarith
  obtain ⟨Npos, hpos⟩ := Filter.eventually_atTop.1 h.pos
  let L := fun n : ℕ => ⌊a * (n : ℝ)⌋₊
  have hLtop : Tendsto L atTop atTop := by
    simpa [L] using tendsto_nat_floor_mul_atTop a ha
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
    (hLtop.eventually (Filter.eventually_ge_atTop 2))
  have hαtop : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  obtain ⟨Nα, hNα⟩ := Filter.eventually_atTop.1
    (hαtop.eventually (Filter.eventually_ge_atTop 2))
  let N := max Nsafe (max Nshort (max Npos (max NL Nα)))
  refine ⟨δ, hδpos, hδT, N, ?_⟩
  intro n hn
  have hnSafe : Nsafe ≤ n := by
    apply le_trans (le_max_left _ _)
    exact hn
  have hnShort : Nshort ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnPos : Npos ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnL : NL ≤ n := by
    apply le_trans (le_max_left _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnα : Nα ≤ n := by
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    apply le_trans (le_max_right _ _)
    exact hn
  have hnB : 0 < B n := hpos n hnPos
  let M := ⌊(n : ℝ) * T⌋₊
  let Lₙ := L n
  let mclose := ⌈2 * (n : ℝ) * δ + 2⌉₊
  let minitial := ⌊2 * (n : ℝ) * δ⌋₊
  let mterminal := ⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊
  have hLnat : 2 ≤ Lₙ := hNL n hnL
  have hLcast : 2 ≤ (Lₙ : ℝ) := by exact_mod_cast hLnat
  have han : 2 ≤ a * (n : ℝ) := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hLlower : a * (n : ℝ) / 2 ≤ (Lₙ : ℝ) := by
    have hfloor : a * (n : ℝ) - 1 < (Lₙ : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.sub_one_lt_floor _
    nlinarith
  have hLsafe : (Lₙ : ℝ) ≤ a * (n : ℝ) + 2 := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hsafeN := hsafe n hnSafe Lₙ hLsafe
  have hαn : 2 ≤ α * (n : ℝ) := hNα n hnα
  have hshort_bound (m : ℕ) (hm : (m : ℝ) ≤ α * (n : ℝ) + 2) :
      maxTail ν m (e * B n) ≤ q := hshort n hnShort m hm
  have hMupper : (M : ℝ) ≤ (n : ℝ) * T := by
    dsimp [M]
    exact Nat.floor_le (by positivity)
  have hLpos : 0 < (Lₙ : ℝ) := by positivity
  have hratio : (M : ℝ) / (Lₙ : ℝ) ≤ 2 * T / a := by
    apply (div_le_iff₀ hLpos).2
    calc
      (M : ℝ) ≤ (n : ℝ) * T := hMupper
      _ = (2 * T / a) * (a * (n : ℝ) / 2) := by field_simp [ha.ne']
      _ ≤ (2 * T / a) * (Lₙ : ℝ) :=
        mul_le_mul_of_nonneg_left hLlower (le_of_lt (by positivity))
  have hfactor : 2 * ((M : ℝ) / (Lₙ : ℝ) + 1) ≤ C := by
    dsimp [C]
    linarith
  have hcloseLen : (mclose : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hceil := Nat.ceil_le_floor_add_one (2 * (n : ℝ) * δ + 2)
    have hfloor :
        (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) ≤ 2 * (n : ℝ) * δ + 2 :=
      Nat.floor_le (by positivity)
    have hceilCast : (mclose : ℝ) ≤ 2 * (n : ℝ) * δ + 3 := by
      calc
        (mclose : ℝ) ≤ (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) + 1 := by
          dsimp [mclose]
          exact_mod_cast hceil
        _ ≤ 2 * (n : ℝ) * δ + 3 := by linarith
    nlinarith [hδα, hαn, hceilCast]
  have hinitialLen : (minitial : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hfloor : (minitial : ℝ) ≤ 2 * (n : ℝ) * δ := by
      dsimp [minitial]
      exact Nat.floor_le (by positivity)
    nlinarith [hδα, hαn]
  have hterminalLen : (mterminal : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hbound := floor_sub_floor_le n hδpos.le hδT2
    dsimp [mterminal] at hbound ⊢
    nlinarith [hbound, hδα, hαn]
  have hclose :
      (iidLaw ν : Measure (ℕ → ℝ)).real
        {ω | closeExit M (e * B n) mclose ω} ≤ C * q := by
    calc
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * maxTail ν mclose (e * B n) :=
        measure_closeExit_le_of_safe ν (mul_pos he hnB) (by omega)
          hsafeN mclose
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * q :=
        mul_le_mul_of_nonneg_left (hshort_bound mclose hcloseLen) (by positivity)
      _ ≤ C * q := mul_le_mul_of_nonneg_right hfactor hq.le
  have hinitial :
      (iidLaw ν : Measure (ℕ → ℝ)).real
        {ω | initialBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail ν minitial (e * B n) :=
        measureReal_initialBad_le ν T n hnB
      _ ≤ q := hshort_bound minitial hinitialLen
  have hterminal :
      (iidLaw ν : Measure (ℕ → ℝ)).real
        {ω | terminalBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail ν mterminal (e * B n) :=
        measureReal_terminalBad_le ν (T := T) n hnB hδpos.le hδT2
      _ ≤ q := hshort_bound mterminal hterminalLen
  have hsum :
      (iidLaw ν : Measure (ℕ → ℝ)).real
          {ω | closeExit M (e * B n) mclose ω} +
        (iidLaw ν : Measure (ℕ → ℝ)).real
          {ω | initialBad T n (B n) e δ ω} +
        (iidLaw ν : Measure (ℕ → ℝ)).real
          {ω | terminalBad T n (B n) e δ ω} ≤ η := by
    calc
      _ ≤ C * q + q + q := add_le_add (add_le_add hclose hinitial) hterminal
      _ = η / 2 := by dsimp [q]; field_simp; ring
      _ ≤ η := by linarith
  have hnOne : 1 ≤ n := by
    have hnZero : n ≠ 0 := by
      intro hnZero
      subst n
      norm_num at han
    exact Nat.one_le_iff_ne_zero.mpr hnZero
  have hmod := stepPathLaw_modulus_le ν hT B hnOne hnB he hδpos hδT4
  have hsubset : {f : D T ℝ | ε < cadlagModulus f δ} ⊆
      {f | 4 * e < cadlagModulus f δ} := by
    intro f hf
    have heps : 4 * e < ε := by dsimp [e]; linarith
    exact lt_trans heps hf
  calc
    _ ≤ (stepPathLaw ν T B n : Measure (D T ℝ)) {f | 4 * e < cadlagModulus f δ} :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal
        ((iidLaw ν : Measure (ℕ → ℝ)).real
            {ω | closeExit M (e * B n) mclose ω} +
          (iidLaw ν : Measure (ℕ → ℝ)).real {ω | initialBad T n (B n) e δ ω} +
          (iidLaw ν : Measure (ℕ → ℝ)).real {ω | terminalBad T n (B n) e δ ω}) := by
      simpa [M, mclose, e] using hmod
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum

/-- The family of step-path laws of an attracted walk is tight in the Skorokhod space. -/
theorem IsRealStableAttracted.isTightMeasureSet_stepPathLaw {ν : ProbabilityMeasure ℝ}
    {θ : ℝ} {B : ℕ → ℝ} (h : IsRealStableAttracted ν θ B) {T : ℝ} (hT : 0 < T) :
    IsTightMeasureSet
      (Set.range fun n => (stepPathLaw ν T B n : Measure (D T ℝ))) := by
  apply BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus_eventually
    (fun n => (stepPathLaw ν T B n : Measure (D T ℝ)))
  · intro n
    exact isTightMeasureSet_stepPathLaw_singleton ν T B n
  · exact h.stepPath_bounded_eventually hT
  · exact h.stepPath_modulus_eventually hT

end BGW.StableTrees
