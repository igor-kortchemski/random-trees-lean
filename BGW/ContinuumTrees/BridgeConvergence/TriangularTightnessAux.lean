/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularTightnessBase

/-!
# Tightness of the centered triangular step paths

Uniform short-block and horizon estimates give tightness on Skorokhod space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk BGW.StableTrees

/-- **Compact containment.** For centered rows with second moments bounded by `C` and every
`η > 0`, the step paths normalized by `σ√n` stay in a fixed bounded set of values, except on an
event of probability at most `η`, for all large `n`. -/
theorem triangular_bounded {ν : ℕ → ProbabilityMeasure ℝ} {C σ : ℝ}
    (hC : 0 ≤ C) (hσ : 0 < σ) (hν : TriangularSecondMomentBound ν C)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set ℝ, Bornology.IsBounded K ∧ ∃ N : ℕ, ∀ n ≥ N,
      (stepPathLaw (ν n) 1 (fun n => σ * Real.sqrt n) n : Measure (D 1 ℝ))
        {f | ∃ t, f t ∉ K} ≤ ENNReal.ofReal η := by
  let K := Real.sqrt (8 * (C + 1) / (η * σ ^ 2))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Set.Icc (-K) K, Metric.isBounded_Icc _ _, 1, fun n hn => ?_⟩
  simpa only [K] using triangular_stepPath_not_memIcc hC hσ hν hη hn


/-- The centered triangular step paths are tight on the unit interval. -/
theorem isTightMeasureSet_triangularStepPathLaw {ν : ℕ → ProbabilityMeasure ℝ}
    {C σ : ℝ} (hC : 0 ≤ C) (hσ : 0 < σ) (hν : TriangularSecondMomentBound ν C) :
    IsTightMeasureSet (Set.range fun n =>
      (stepPathLaw (ν n) 1 (fun n => σ * Real.sqrt n) n : Measure (D 1 ℝ))) := by
  apply BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus_eventually
    (fun n => (stepPathLaw (ν n) 1 (fun n => σ * Real.sqrt n) n : Measure (D 1 ℝ)))
  · intro n
    exact isTightMeasureSet_stepPathLaw_singleton (ν n) 1 (fun n => σ * Real.sqrt n) n
  · intro η hη
    exact triangular_bounded hC hσ hν hη
  · intro ε hε η hη
    let e := ε / 8
    have he : 0 < e := by dsimp [e]; positivity
    obtain ⟨a, ha, Nsafe, hsafe⟩ := small_block_max hC hσ hν (e := e)
      (by positivity) (q := 1 / 2) (by norm_num)
    let C' := 2 * (2 / a + 1)
    have hC' : 0 < C' := by dsimp [C']; positivity
    let q := η / (2 * (C' + 2))
    have hq : 0 < q := by dsimp [q]; positivity
    obtain ⟨α, hα, Nshort, hshort⟩ := small_block_max hC hσ hν he hq
    let δ := min (α / 4) (1 / 8 : ℝ)
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδα : δ ≤ α / 4 := min_le_left _ _
    have hδT4 : 4 * δ < 1 := by
      have hδT : δ ≤ 1 / 8 := min_le_right _ _
      dsimp [δ] at hδT ⊢
      linarith
    have hδT2 : 2 * δ ≤ 1 := by linarith
    let L := fun n : ℕ => ⌊a * (n : ℝ)⌋₊
    have hLtop : Tendsto L atTop atTop := by
      simpa [L] using tendsto_nat_floor_mul_atTop a ha
    obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
      (hLtop.eventually (Filter.eventually_ge_atTop 2))
    have hαtop : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
    obtain ⟨Nα, hNα⟩ := Filter.eventually_atTop.1
      (hαtop.eventually (Filter.eventually_ge_atTop 2))
    let N := max Nsafe (max Nshort (max 1 (max NL Nα)))
    refine ⟨δ, hδpos, by linarith, N, fun n hn => ?_⟩
    have hnSafe : Nsafe ≤ n := by dsimp [N] at hn; omega
    have hnShort : Nshort ≤ n := by dsimp [N] at hn; omega
    have hnOne : 1 ≤ n := by dsimp [N] at hn; omega
    have hnL : NL ≤ n := by dsimp [N] at hn; omega
    have hnα : Nα ≤ n := by dsimp [N] at hn; omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnB : 0 < σ * Real.sqrt (n : ℝ) := mul_pos hσ (Real.sqrt_pos.2 hnR)
    let M := ⌊(n : ℝ)⌋₊
    let Lₙ := L n
    let mclose := ⌈2 * (n : ℝ) * δ + 2⌉₊
    let minitial := ⌊2 * (n : ℝ) * δ⌋₊
    let mterminal := ⌊(n : ℝ)⌋₊ - ⌊(n : ℝ) * (1 - 2 * δ)⌋₊
    have hLnat : 2 ≤ Lₙ := hNL n hnL
    have hLcast : 2 ≤ (Lₙ : ℝ) := by exact_mod_cast hLnat
    have han : 2 ≤ a * n := by
      have hfloor : (Lₙ : ℝ) ≤ a * n := Nat.floor_le (by positivity)
      linarith
    have hLlower : a * n / 2 ≤ (Lₙ : ℝ) := by
      have hfloor : a * n - 1 < (Lₙ : ℝ) := Nat.sub_one_lt_floor _
      nlinarith
    have hLsafe : (Lₙ : ℝ) ≤ a * n + 2 := by
      have hfloor : (Lₙ : ℝ) ≤ a * n := Nat.floor_le (by positivity)
      linarith
    have hsafeN := hsafe n hnSafe Lₙ hLsafe
    have hαn : 2 ≤ α * n := hNα n hnα
    have hshort_bound (m : ℕ) (hm : (m : ℝ) ≤ α * n + 2) :
        maxTail (ν n) m (e * (σ * Real.sqrt n)) ≤ q := hshort n hnShort m hm
    have hMupper : (M : ℝ) ≤ n := Nat.floor_le (by positivity)
    have hLpos : 0 < (Lₙ : ℝ) := by positivity
    have hratio : (M : ℝ) / Lₙ ≤ 2 / a := by
      apply (div_le_iff₀ hLpos).2
      calc
        (M : ℝ) ≤ n := hMupper
        _ = (2 / a) * (a * n / 2) := by field_simp [ha.ne']
        _ ≤ (2 / a) * Lₙ := mul_le_mul_of_nonneg_left hLlower (by positivity)
    have hfactor : 2 * ((M : ℝ) / Lₙ + 1) ≤ C' := by dsimp [C']; linarith
    have hcloseLen : (mclose : ℝ) ≤ α * n + 2 := by
      have hceil := Nat.ceil_le_floor_add_one (2 * (n : ℝ) * δ + 2)
      have hfloor : (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) ≤ 2 * n * δ + 2 :=
        Nat.floor_le (by positivity)
      have hceilCast : (mclose : ℝ) ≤ 2 * n * δ + 3 := by
        calc
          (mclose : ℝ) ≤ (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) + 1 := by
            have hc : mclose ≤ ⌊2 * (n : ℝ) * δ + 2⌋₊ + 1 := by
              simpa [mclose] using hceil
            exact_mod_cast hc
          _ ≤ 2 * n * δ + 3 := by linarith
      nlinarith [hδα, hαn, hceilCast]
    have hinitialLen : (minitial : ℝ) ≤ α * n + 2 := by
      have hfloor : (minitial : ℝ) ≤ 2 * n * δ := Nat.floor_le (by positivity)
      nlinarith [hδα, hαn]
    have hterminalLen : (mterminal : ℝ) ≤ α * n + 2 := by
      have hbound := floor_sub_floor_le n hδpos.le hδT2
      have hbound' : (mterminal : ℝ) ≤ 2 * n * δ + 1 := by
        simpa [mterminal] using hbound
      nlinarith [hbound', hδα, hαn]
    have hclose :
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | closeExit M (e * (σ * Real.sqrt n)) mclose ω} ≤ C' * q := by
      calc
        _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * maxTail (ν n) mclose (e * (σ * Real.sqrt n)) :=
          measure_closeExit_le_of_safe (ν n) (mul_pos he hnB) (by omega) hsafeN mclose
        _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * q :=
          mul_le_mul_of_nonneg_left (hshort_bound mclose hcloseLen) (by positivity)
        _ ≤ C' * q := mul_le_mul_of_nonneg_right hfactor hq.le
    have hinitial :
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | initialBad 1 n (σ * Real.sqrt n) e δ ω} ≤ q := by
      calc
        _ ≤ maxTail (ν n) minitial (e * (σ * Real.sqrt n)) :=
          measureReal_initialBad_le (ν n) (ε := e) 1 n hnB
        _ ≤ q := hshort_bound minitial hinitialLen
    have hterminal :
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
          {ω | terminalBad 1 n (σ * Real.sqrt n) e δ ω} ≤ q := by
      calc
        _ ≤ maxTail (ν n) mterminal (e * (σ * Real.sqrt n)) :=
          by simpa [mterminal] using
            (measureReal_terminalBad_le (ν n) (T := 1) (ε := e) n hnB (hδpos.le) hδT2)
        _ ≤ q := hshort_bound mterminal hterminalLen
    have hsum :
        (iidLaw (ν n) : Measure (ℕ → ℝ)).real
            {ω | closeExit M (e * (σ * Real.sqrt n)) mclose ω} +
          (iidLaw (ν n) : Measure (ℕ → ℝ)).real
            {ω | initialBad 1 n (σ * Real.sqrt n) e δ ω} +
          (iidLaw (ν n) : Measure (ℕ → ℝ)).real
            {ω | terminalBad 1 n (σ * Real.sqrt n) e δ ω} ≤ η := by
      calc
        _ ≤ C' * q + q + q := add_le_add (add_le_add hclose hinitial) hterminal
        _ = η / 2 := by dsimp [q]; field_simp; ring
        _ ≤ η := by linarith
    have hmod := stepPathLaw_modulus_le (ν n) (by norm_num : (0 : ℝ) < 1)
      (fun n => σ * Real.sqrt n) hnOne hnB he hδpos hδT4
    have hsubset : {f : D 1 ℝ | ε < cadlagModulus f δ} ⊆
        {f | 4 * e < cadlagModulus f δ} := by
      intro f hf
      exact lt_trans (show 4 * (ε / 8) < ε by linarith) hf
    calc
      _ ≤ (stepPathLaw (ν n) 1 (fun n => σ * Real.sqrt n) n : Measure (D 1 ℝ))
          {f | 4 * e < cadlagModulus f δ} := measure_mono hsubset
      _ ≤ ENNReal.ofReal
          ((iidLaw (ν n) : Measure (ℕ → ℝ)).real
              {ω | closeExit M (e * (σ * Real.sqrt n)) mclose ω} +
            (iidLaw (ν n) : Measure (ℕ → ℝ)).real
              {ω | initialBad 1 n (σ * Real.sqrt n) e δ ω} +
            (iidLaw (ν n) : Measure (ℕ → ℝ)).real
              {ω | terminalBad 1 n (σ * Real.sqrt n) e δ ω}) := by
        simpa [M, mclose, e] using hmod
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum

end BGW.Probability.BridgeConvergence
