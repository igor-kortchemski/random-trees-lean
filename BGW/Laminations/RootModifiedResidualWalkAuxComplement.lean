/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Nat.ModEq

/-!
# Forest complement masses on a lattice residue

The forest weights `F`, the lattice span `d`, the residue limit constant `c` and the event
masses are abstract; the home module supplies the residue support, the normalized forest
limits, the norming ratios and the event-mass identities.
-/

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical ENNReal BigOperators Topology

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

private theorem sub_ratio (m : ℕ) :
    Tendsto (fun q : ℕ => ((q - m : ℕ) : ℝ) / q) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_natCast_atTop_atTop.const_div_atTop (m : ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop m] with q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [Nat.cast_sub hq.le, sub_div, div_self hq0]

private theorem forest_complement_limit {F : ℕ → ℕ → ℝ≥0∞} {B : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (hB : ∀ q, 0 < q → 0 < B q)
    (hBratio : ∀ m, Tendsto (fun q : ℕ => B q / B (q - m)) atTop (𝓝 1))
    (hlat : ∀ {q L : ℕ}, 0 < q → F L q ≠ 0 → 0 < L ∧ q % d = L % d)
    (hzero : ∀ L, 0 < L → F L 0 = 0)
    (hlim : ∀ L r : ℕ, Tendsto (fun q : ℕ => (q : ℝ) * B q * (F L q).toReal)
      (atTop ⊓ 𝓟 {q | q % d = r}) (𝓝 ((L : ℝ) * if L % d = r then c else 0)))
    {L : ℕ} (hL : 0 < L) (m : ℕ) :
    Tendsto (fun q : ℕ => (q : ℝ) * B q *
      ((L : ℝ≥0∞) * F 1 (q - m) * F (L - 1) m).toReal)
      (atTop ⊓ 𝓟 {q | q % d = L % d})
      (𝓝 ((L : ℝ) * c * (F (L - 1) m).toReal)) := by
  by_cases hm : F (L - 1) m = 0
  · simp [hm, tendsto_const_nhds]
  let l := atTop ⊓ 𝓟 {q : ℕ | q % d = L % d}
  have hmL : m ≡ L - 1 [MOD d] := by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have hzero' : L - 1 = 0 := by
        by_contra hne
        exact hm (hzero _ (by omega))
      rw [hzero']
    · exact (hlat hm0 hm).2
  have hshift : Tendsto (fun q : ℕ => q - m) l (atTop ⊓ 𝓟 {q : ℕ | q % d = 1 % d}) := by
    apply tendsto_inf.mpr
    refine ⟨(tendsto_sub_atTop_nat m).mono_left inf_le_left, tendsto_principal.mpr ?_⟩
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_ge_atTop m] with q hqm hqr
    have hqL : q ≡ L [MOD d] := hqr
    have hs : q - m + m ≡ 1 + (L - 1) [MOD d] := by
      simpa only [Nat.sub_add_cancel hqm, show 1 + (L - 1) = L by omega] using hqL
    exact hmL.add_right_cancel hs
  have hraw := (hlim 1 (1 % d)).comp hshift
  simp only [↓reduceIte, Nat.cast_one, one_mul] at hraw
  have hratio := sub_ratio m
  have hmixed := (((hratio.inv₀ one_ne_zero).mul (hBratio m)).mono_left
    (show l ≤ atTop from inf_le_left)).mul hraw
  simp only [inv_one, one_mul] at hmixed
  have hj := hmixed.const_mul ((L : ℝ) * (F (L - 1) m).toReal)
  rw [show ((L : ℝ) * (F (L - 1) m).toReal) * c = (L : ℝ) * c * (F (L - 1) m).toReal by
    ring] at hj
  apply hj.congr'
  filter_upwards [(eventually_gt_atTop m).filter_mono (show l ≤ atTop from inf_le_left)]
    with q hq
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hm0 : ((q - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q - m ≠ 0 by omega)
  have hBm : B (q - m) ≠ 0 := (hB _ (by omega)).ne'
  simp only [Function.comp_apply, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  field_simp

private theorem exists_normalized_complement_tail {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {F : ℕ → ℕ → ℝ≥0∞} {B : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (hB : ∀ q, 0 < q → 0 < B q)
    (hBratio : ∀ m, Tendsto (fun q : ℕ => B q / B (q - m)) atTop (𝓝 1))
    (hlat : ∀ {q L : ℕ}, 0 < q → F L q ≠ 0 → 0 < L ∧ q % d = L % d)
    (hzero : ∀ L, 0 < L → F L 0 = 0) (hzero' : ∀ q, 0 < q → F 0 q = 0)
    (hlim : ∀ L r : ℕ, Tendsto (fun q : ℕ => (q : ℝ) * B q * (F L q).toReal)
      (atTop ⊓ 𝓟 {q | q % d = r}) (𝓝 ((L : ℝ) * if L % d = r then c else 0)))
    (L : ℕ) (hsum : HasSum (fun m => (F (L - 1) m).toReal) 1) (a₀ : ℝ≥0∞)
    (A : ℕ → Set Ω) (E : ℕ → ℕ → Set Ω) (hA : ∀ q, P (A q) = a₀ * F L q)
    (hE : ∀ q m, 2 * m < q → P (E q m) = a₀ * ((L : ℝ≥0∞) * F 1 (q - m) * F (L - 1) m))
    (hEm : ∀ q m, MeasurableSet (E q m)) (hEA : ∀ q m, E q m ⊆ A q)
    (hdisj : ∀ q i j, i ≠ j → Disjoint (E q i) (E q j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      (q : ℝ) * B q * P.real (A q \ ⋃ m ∈ Finset.range K, E q m) < δ := by
  let U (q K : ℕ) := ⋃ m ∈ Finset.range K, E q m
  have hU (q K : ℕ) : MeasurableSet (U q K) :=
    MeasurableSet.biUnion (Finset.range K).countable_toSet fun m _ => hEm q m
  have hUsub (q K : ℕ) : U q K ⊆ A q := iUnion₂_subset fun m _ => hEA q m
  have hdisj' (q K : ℕ) : PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (E q) :=
    fun i _ j _ hij => hdisj q i j hij
  let l := atTop ⊓ 𝓟 {q : ℕ | q % d = L % d}
  let a := a₀.toReal * ((L : ℝ) * c)
  have ha : Tendsto (fun q : ℕ => (q : ℝ) * B q * P.real (A q)) l (𝓝 a) := by
    have hl := (hlim L (L % d)).const_mul a₀.toReal
    simp only [↓reduceIte] at hl
    apply hl.congr'
    filter_upwards with q
    simp only [hA, measureReal_def, ENNReal.toReal_mul]
    ring
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with q hq
    have hz : P (A q) = 0 := by rw [hA, hzero' q hq, mul_zero]
    have hz' := measure_mono_null (μ := P) (s := A q \ U q 0) sdiff_subset hz
    change (q : ℝ) * B q * P.real (A q \ U q 0) < δ
    simpa [measureReal_def, hz'] using hδ
  let w (m : ℕ) := (F (L - 1) m).toReal
  have hlim' := hsum.tendsto_sum_nat.const_mul a
  rw [mul_one] at hlim'
  have hev := hlim'.eventually (lt_mem_nhds (show a - δ / 2 < a by linarith))
  obtain ⟨K, hK⟩ := hev.exists
  refine ⟨K, ?_⟩
  have hu : Tendsto (fun q : ℕ => (q : ℝ) * B q * P.real (U q K)) l
      (𝓝 (a * ∑ m ∈ Finset.range K, w m)) := by
    rw [Finset.mul_sum]
    have hj (m : ℕ) : Tendsto (fun q : ℕ => a₀.toReal * ((q : ℝ) * B q *
        ((L : ℝ≥0∞) * F 1 (q - m) * F (L - 1) m).toReal))
        l (𝓝 (a * w m)) := by
      convert (forest_complement_limit hB hBratio hlat hzero hlim hL m).const_mul
        a₀.toReal using 2
      dsimp [a, w]
      ring
    apply (tendsto_finsetSum (Finset.range K) fun m _ => hj m).congr'
    filter_upwards [(eventually_gt_atTop (2 * K)).filter_mono
      (show l ≤ atTop from inf_le_left)] with q hq
    change _ = (q : ℝ) * B q * P.real (⋃ m ∈ Finset.range K, E q m)
    rw [measureReal_biUnion_finset (hdisj' q K) (fun m _ => hEm q m), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmK := Finset.mem_range.mp hm
    rw [measureReal_def, hE q m (by omega)]
    simp only [ENNReal.toReal_mul]
    ring
  have hdiff := (ha.sub hu).eventually
    (gt_mem_nhds (show a - a * ∑ m ∈ Finset.range K, w m < δ by linarith))
  have hl : ∀ᶠ q : ℕ in atTop,
      q % d = L % d → (q : ℝ) * B q * P.real (A q \ U q K) < δ := by
    have hev' : ∀ᶠ q : ℕ in l, (q : ℝ) * B q * P.real (A q \ U q K) < δ := by
      filter_upwards [hdiff] with q hq
      rw [measureReal_sdiff (hUsub q K) (hU q K), mul_sub]
      exact hq
    exact eventually_inf_principal.mp hev'
  filter_upwards [hl, eventually_gt_atTop 0] with q hq hq0
  change (q : ℝ) * B q * P.real (A q \ U q K) < δ
  by_cases hr : q % d = L % d
  · exact hq hr
  · have hz : F L q = 0 := by
      by_contra hm
      exact hr (hlat hq0 hm).2
    have hzero'' : P (A q) = 0 := by rw [hA, hz, mul_zero]
    have hzero''' := measure_mono_null (μ := P) (s := A q \ U q K) sdiff_subset hzero''
    simpa [measureReal_def, hzero'''] using hδ

end BGW.Laminations.RootModifiedResidualWalk
