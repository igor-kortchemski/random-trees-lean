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

/-!
# Root-degree tightness along the positive-size filter

The forest weights `F`, the root weights `a` and the size and degree events are abstract; the
home module supplies the size-mass identity, the residue support and normalized forest limits,
the forest upper bound and the summable root weights.
-/

open Set Filter Function MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Classical ENNReal BigOperators Topology

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

private theorem size_mass_lower {F : ℕ → ℕ → ℝ≥0∞} {B : ℕ → ℝ} {d : ℕ} {c : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hB : ∀ q, 0 < q → 0 < B q)
    (hlat : ∀ {q L : ℕ}, 0 < q → F L q ≠ 0 → 0 < L ∧ q % d = L % d)
    (hlim : ∀ L r : ℕ, Tendsto (fun q : ℕ => (q : ℝ) * B q * (F L q).toReal)
      (atTop ⊓ 𝓟 {q | q % d = r}) (𝓝 ((L : ℝ) * if L % d = r then c else 0)))
    (a : ℕ → ℝ≥0∞) (ha : ∀ L, a L ≠ ⊤) (Z : ℕ → ℝ≥0∞) (hZ : ∀ q, Z q = ∑' L, a L * F L q)
    (hZtop : ∀ q, Z q ≠ ⊤) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ q : ℕ in atTop, Z q ≠ 0 → c' ≤ (q : ℝ) * B q * (Z q).toReal := by
  let ρ : ℕ → Fin d := fun q => ⟨q % d, Nat.mod_lt _ hd⟩
  let R : Fin d → Prop := fun r => ∃ L : ℕ, 0 < L ∧ a L ≠ 0 ∧ ρ L = r
  have hcand : ∀ r : Fin d, ∃ e : ℝ, 0 < e ∧ ∀ᶠ q : ℕ in atTop,
      R r → ρ q = r → e ≤ (q : ℝ) * B q * (Z q).toReal := by
    intro r
    by_cases hr : R r
    · rcases hr with ⟨L, hL, hμ, hLr⟩
      have hres : L % d = (r : ℕ) := congrArg Fin.val hLr
      let e : ℝ := (a L).toReal * L * c
      have he : 0 < e := by
        dsimp [e]
        exact mul_pos (mul_pos (ENNReal.toReal_pos hμ (ha L)) (by exact_mod_cast hL)) hc
      have hl := (hlim L (r : ℕ)).const_mul ((a L).toReal)
      rw [ite_eq_left hres, ← mul_assoc] at hl
      have hl' := hl.eventually (le_mem_nhds (show e / 2 < e by linarith))
      refine ⟨e / 2, by positivity, ?_⟩
      rw [eventually_inf_principal] at hl'
      filter_upwards [hl', eventually_gt_atTop 0] with q hq hq0 _ hqr
      refine (hq (congrArg Fin.val hqr)).trans ?_
      rw [hZ, ← mul_assoc, mul_comm ((a L).toReal), mul_assoc, ← ENNReal.toReal_mul]
      refine mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono ?_ (ENNReal.le_tsum (f := fun j => a j * F j q) L))
        (mul_nonneg (by positivity) (hB q hq0).le)
      simpa only [hZ] using hZtop q
    · exact ⟨1, one_pos, Eventually.of_forall fun _ hR _ => (hr hR).elim⟩
  choose e he hbound using hcand
  have hnonempty : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c' := Finset.univ.inf' Finset.univ_nonempty e
  have hc' : 0 < c' := (Finset.lt_inf'_iff _).2 fun r _ => he r
  refine ⟨c', hc', ?_⟩
  have hbounds := (eventually_all_finite (Set.finite_univ : (univ : Set (Fin d)).Finite)).2
    (fun r _ => hbound r)
  filter_upwards [hbounds, eventually_gt_atTop 0] with q hq hq0 hmass
  have hh : ∃ L, a L * F L q ≠ 0 := by
    by_contra! hz
    rw [hZ] at hmass
    exact hmass (by simp [hz])
  obtain ⟨L, hL⟩ := hh
  have hμ : a L ≠ 0 := left_ne_zero_of_mul hL
  obtain ⟨hLp, hmod⟩ := hlat hq0 (right_ne_zero_of_mul hL)
  have hR : R (ρ q) := ⟨L, hLp, hμ, Fin.ext hmod.symm⟩
  have hle : c' ≤ e (ρ q) := Finset.inf'_le _ (Finset.mem_univ _)
  exact hle.trans (hq (ρ q) (mem_univ _) hR rfl)

private theorem root_degree_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {F : ℕ → ℕ → ℝ≥0∞} {B : ℕ → ℝ} (hB : ∀ q, 0 < q → 0 < B q)
    (a : ℕ → ℝ≥0∞) (S : ℕ → Set Ω) (hS : ∀ q, MeasurableSet (S q)) (deg : Ω → ℕ)
    (hdeg : Measurable deg) (hSdeg : ∀ q L, P (S q ∩ {x | deg x = L}) = a L * F L q)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℕ in atTop,
      P (S q) ≠ 0 → c ≤ (q : ℝ) * B q * (P (S q)).toReal)
    (hforest : ∃ D : ℝ, 0 < D ∧ ∀ L q : ℕ, 0 < q →
      (F L q).toReal ≤ D * L / ((q : ℝ) * B q))
    (hw : Summable fun L : ℕ => ((L : ℝ≥0∞) * a L).toReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ q : ℕ in atTop,
      P (S q) ≠ 0 → ((P[|S q]) {x | K ≤ deg x}).toReal < ε := by
  obtain ⟨c, hc, hclower⟩ := hlower
  obtain ⟨D, hD, hforest⟩ := hforest
  let w : ℕ → ℝ := fun L => ((L : ℝ≥0∞) * a L).toReal
  have hw0 (L : ℕ) : 0 ≤ w L := ENNReal.toReal_nonneg
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add w)
      (ε / (1 + D / c)) (by positivity)
  refine ⟨K, ?_⟩
  filter_upwards [hclower, eventually_gt_atTop 0] with q hq hq0 hmass
  let Pc := P[|S q]
  let _ : IsProbabilityMeasure Pc := cond_isProbabilityMeasure hmass
  let Z := (P (S q)).toReal
  have hZ : 0 < Z := ENNReal.toReal_pos hmass (measure_ne_top _ _)
  have hqB : 0 < (q : ℝ) * B q := mul_pos (by exact_mod_cast hq0) (hB q hq0)
  have hlow : c ≤ ((q : ℝ) * B q) * Z := hq hmass
  have hatom (L : ℕ) : (Pc {x | deg x = L}).toReal ≤ (D / c) * w L := by
    change ((P[|S q]) _).toReal ≤ _
    rw [cond_apply (hS q), hSdeg, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul]
    have hf := hforest L q hq0
    have hμ : 0 ≤ (a L).toReal := ENNReal.toReal_nonneg
    calc
      Z⁻¹ * ((a L).toReal * (F L q).toReal) ≤
          Z⁻¹ * ((a L).toReal * (D * L / ((q : ℝ) * B q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hμ) (inv_nonneg.mpr hZ.le)
      _ = D / (((q : ℝ) * B q) * Z) * w L := by
        simp only [w, ENNReal.toReal_mul, ENNReal.toReal_natCast]
        field_simp
      _ ≤ (D / c) * w L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hD.le hc hlow) (hw0 L)
  let E : ℕ → Set Ω := fun i => {x | deg x = i + K}
  have hE (i : ℕ) : MeasurableSet (E i) := hdeg (measurableSet_singleton _)
  have hdisj : Pairwise (Disjoint on E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (by
      change deg x = i + K at hi
      change deg x = j + K at hj
      omega)
  have hUnion : (⋃ i, E i) = {x | K ≤ deg x} := by
    ext x
    simp only [mem_iUnion, E, mem_ofPred_eq]
    exact ⟨fun ⟨i, hi⟩ => by omega, fun hx => ⟨deg x - K, by omega⟩⟩
  change (Pc {x | K ≤ deg x}).toReal < ε
  rw [← hUnion, measure_iUnion hdisj hE,
    ENNReal.tsum_toReal_eq (fun _ => measure_ne_top Pc _)]
  have hwK := (summable_nat_add_iff K).2 hw
  have hsum := Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun i => hatom (i + K)) (hwK.mul_left (D / c))
  refine (hsum.tsum_le_tsum (fun i => hatom (i + K)) (hwK.mul_left (D / c))).trans_lt ?_
  rw [tsum_mul_left]
  have ht := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => hw0 _)] at ht
  have hcoef : 0 ≤ D / c := div_nonneg hD.le hc.le
  have htail : 0 ≤ ∑' i, w (i + K) := tsum_nonneg fun _ => hw0 _
  have hh := (lt_div_iff₀ (show 0 < 1 + D / c by positivity)).mp ht
  nlinarith

end BGW.Laminations.RootModifiedResidualWalk
