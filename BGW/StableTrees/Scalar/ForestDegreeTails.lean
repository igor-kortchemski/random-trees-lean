/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestDegreeBounds
public import BGW.StableTrees.Scalar.ForestBridgeBounds
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Uniform exponential and linear tails for forest maximum outdegrees

This module proves the uniform maximum-outdegree tail bounds for a size-conditioned ordered
forest and their specialization to one tree. A comparable-block bound controls bridge prefixes;
cyclic reindexing covers the second half of a bridge. Finite exceptional sizes are handled
separately, including zero bridge masses and zero offspring tails.
-/

@[expose] public section

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite BGW.Probability BGW.Probability.WordStatistics
open scoped ENNReal BigOperators

private theorem forestMaxDegree_ratio_le_one (μ : PMF ℕ) (j n : ℕ) (A : Set ℕ) :
    forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n A /
        forestWeight (fun d => μ.toMeasure {d}) j n ≤ 1 := by
  apply ENNReal.div_le_of_le_mul
  simpa using forestMaxDegreeWeight_le (fun d => μ.toMeasure {d}) j n A

private theorem forestMaxDegree_ratio_toReal_le_one (μ : PMF ℕ) (j n : ℕ) (A : Set ℕ) :
    (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n A /
        forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  simpa using forestMaxDegree_ratio_le_one μ j n A

private theorem forestMaxDegree_le_size {ts : PlaneForest} :
    forestMaxDegree ts ≤ PlaneForest.size ts := by
  apply le_trans (listMaxDegree_le_of_forall fun d hd => List.le_sum_of_mem hd)
  have hlens : ts.degrees.length = PlaneForest.size ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
        simp only [PlaneForest.degrees_cons, List.length_append, PlaneTree.length_degrees,
          PlaneForest.size, List.map_cons, List.sum_cons, ih]
  have hsum := PlaneForest.length_add_sum_degrees ts
  rw [hlens] at hsum
  omega

private theorem forestMaxDegreeWeight_Ici_eq_zero_of_lt {μ : PMF ℕ} {j n k : ℕ}
    (hnk : n < k) : forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) = 0 := by
  unfold forestMaxDegreeWeight
  apply ENNReal.tsum_eq_zero.mpr
  intro ts
  apply Set.indicator_of_notMem
  rintro ⟨-, hsize, hk⟩
  change k ≤ forestMaxDegree ts at hk
  exact (not_le.mpr ((forestMaxDegree_le_size.trans_eq hsize).trans_lt hnk)) hk

private theorem forestMaxDegreeWeight_Ici_eq_zero_of_tail_eq_zero {μ : PMF ℕ} {j n k : ℕ}
    (hj : 1 ≤ j) (hn : 1 ≤ n) (hk : 1 ≤ k) (htail : upperTail μ k = 0) :
    forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) = 0 := by
  let ν := Measure.pi (fun _ : Fin n => μ.toMeasure)
  let E : Set (Fin n → ℕ) := {ω | k ≤ listMaxDegree (List.ofFn ω)}
  have hE : E = (allBelow n k)ᶜ := by
    ext ω
    exact le_listMaxDegree_ofFn_iff_mem_compl_allBelow ω hk
  have hnull : ν (countForestBridges j n ∩ E) = 0 := by
    apply measure_mono_null Set.inter_subset_right
    rw [hE]
    have hreal : (ν (allBelow n k)ᶜ).toReal = 0 := by
      change (finiteIidLaw μ n (allBelow n k)ᶜ).toReal = 0
      rw [someAbove_mass_toReal, htail]
      simp
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right (measure_ne_top _ _)
  have hid := natCast_mul_forestMaxDegreeWeight μ.toMeasure hj n (Set.Ici k)
  have hid' : (n : ℝ≥0∞) *
      forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) =
      (j : ℝ≥0∞) * ν (countForestBridges j n ∩ E) := by
    simpa only [ν, E, Set.mem_Ici] using hid
  rw [hnull, mul_zero] at hid'
  exact (mul_eq_zero.mp hid').resolve_left (by exact_mod_cast (by omega : n ≠ 0))

private theorem walkProb_nonneg_aux (μ : PMF ℕ) (m i : ℤ) : 0 ≤ walkProb μ m i := by
  unfold walkProb
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

private theorem cond_countForestBridges_reindex (μ : PMF ℕ) {j n : ℕ}
    (e : Fin n ≃ Fin n) (A : Set (Fin n → ℕ)) :
    ((Measure.pi (fun _ : Fin n => μ.toMeasure))[|countForestBridges j n]).real A =
      ((Measure.pi (fun _ : Fin n => μ.toMeasure))[|countForestBridges j n]).real
        {ω | (fun i => ω (e.symm i)) ∈ A} := by
  let ν := Measure.pi (fun _ : Fin n => μ.toMeasure)
  let τ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) e
  have hmap : ν.map τ = ν := Measure.pi_map_piCongrLeft e (fun _ => μ.toMeasure)
  have hmeasure (S : Set (Fin n → ℕ)) : ν S = ν (τ ⁻¹' S) := by
    rw [← Measure.map_apply τ.measurable (Set.to_countable S).measurableSet, hmap]
  have hpi (ω : Fin n → ℕ) :
      (Equiv.piCongrLeft (fun _ : Fin n => ℕ) e) ω = fun i => ω (e.symm i) := by
    funext i
    rw [Equiv.piCongrLeft_apply]
    simp only [eqRec_eq_cast, cast_eq]
  have hbridge : τ ⁻¹' countForestBridges j n = countForestBridges j n := by
    ext ω
    simp only [Set.mem_preimage, countForestBridges, Set.mem_ofPred_eq, τ,
      MeasurableEquiv.coe_piCongrLeft, hpi]
    rw [Equiv.sum_comp e.symm ω]
  change ((ν[|countForestBridges j n]) A).toReal =
    ((ν[|countForestBridges j n]) {ω | (fun i => ω (e.symm i)) ∈ A}).toReal
  have hset : {ω | (fun i => ω (e.symm i)) ∈ A} = τ ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, τ, MeasurableEquiv.coe_piCongrLeft, hpi]
  rw [hset]
  congr 1
  rw [cond_apply (Set.to_countable _).measurableSet,
    cond_apply (Set.to_countable _).measurableSet]
  have hden := hmeasure (countForestBridges j n)
  have hnum := hmeasure (countForestBridges j n ∩ A)
  rw [hbridge] at hden
  simp only [Set.preimage_inter, hbridge] at hnum
  rw [hden, hnum]

private theorem cond_countForestBridges_prefix_le (μ : PMF ℕ) {j m n : ℕ}
    (hmn : m ≤ n) (hpos : 0 < walkProb μ n (-(j : ℤ))) {C : ℝ}
    (hratio : ∀ z : ℤ,
      walkProb μ ((n - m : ℕ) : ℤ) (-(z + (j : ℤ))) / walkProb μ n (-(j : ℤ)) ≤ C)
    (A : Set (Fin m → ℕ)) :
    ((Measure.pi (fun _ : Fin n => μ.toMeasure))[|countForestBridges j n]).real
        {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} ≤
      C * (finiteIidLaw μ m A).toReal := by
  let f : (Fin m → ℕ) → ℝ≥0∞ :=
    A.indicator (fun η => ∏ i, μ (η i))
  let b : (Fin m → ℕ) → ℝ :=
    A.indicator (fun η => ∏ i, (μ (η i)).toReal)
  let g : (Fin m → ℕ) → ℝ := A.indicator (fun η =>
    (∏ i, (μ (η i)).toReal) *
      walkProb μ ((n - m : ℕ) : ℤ) (-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))) /
        walkProb μ n (-(j : ℤ)))
  have hsum : ∑' η, f η ≠ ∞ := by
    rw [show (∑' η, f η) = Measure.pi (fun _ : Fin m => μ.toMeasure) A by
      simpa [f, PMF.toMeasure_apply_singleton] using
        (BGW.pi_eq_tsum_indicator μ.toMeasure A).symm]
    exact measure_ne_top _ _
  have hb : Summable b := by
    have hs := ENNReal.summable_toReal hsum
    convert hs using 1
    funext η
    by_cases hη : η ∈ A <;>
      simp [f, b, hη, ENNReal.toReal_prod]
  have hmass : (finiteIidLaw μ m A).toReal = ∑' η, b η := by
    rw [finiteIidLaw, BGW.pi_eq_tsum_indicator,
      ENNReal.tsum_toReal_eq (fun η => by
        by_cases hη : η ∈ A <;> simp [hη, ENNReal.prod_ne_top])]
    apply tsum_congr
    intro η
    by_cases hη : η ∈ A <;> simp [b, hη, ENNReal.toReal_prod,
      PMF.toMeasure_apply_singleton]
  have hwalk (η : Fin m → ℕ) :
      walkProb μ ((n - m : ℕ) : ℤ) (-((j : ℤ) + ∑ i, ((η i : ℤ) - 1))) =
      walkProb μ ((n - m : ℕ) : ℤ)
        (-((∑ i, ((η i : ℤ) - 1)) + (j : ℤ))) := by ring_nf
  have hterm (η : Fin m →ℕ) : g η ≤ C * b η := by
    by_cases hη : η ∈ A
    · simp only [g, b, Set.indicator_of_mem hη]
      rw [hwalk]
      have hprod : 0 ≤ ∏ i, (μ (η i)).toReal := Finset.prod_nonneg fun _ _ => by positivity
      calc
        (∏ i, (μ (η i)).toReal) *
            walkProb μ ((n - m : ℕ) : ℤ) (-((∑ i, ((η i : ℤ) - 1)) + (j : ℤ))) /
              walkProb μ n (-(j : ℤ)) ≤
            (∏ i, (μ (η i)).toReal) * C := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (hratio (∑ i, ((η i : ℤ) - 1))) hprod
        _ = C * ∏ i, (μ (η i)).toReal := mul_comm _ _
    · simp [g, b, hη]
  have hg_nonneg (η : Fin m → ℕ) : 0 ≤ g η := by
    by_cases hη : η ∈ A
    · simp only [g, Set.indicator_of_mem hη]
      exact div_nonneg
        (mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (walkProb_nonneg_aux _ _ _)) (walkProb_nonneg_aux _ _ _)
    · simp [g, hη]
  have hg : Summable g := Summable.of_nonneg_of_le hg_nonneg hterm (hb.mul_left C)
  rw [cond_countForestBridges_prefix_eq_tsum μ hmn hpos A]
  change (∑' η, g η) ≤ C * (finiteIidLaw μ m A).toReal
  calc
    (∑' η, g η) ≤ ∑' η, C * b η := hg.tsum_le_tsum hterm (hb.mul_left C)
    _ = C * ∑' η, b η := tsum_mul_left
    _ = C * (finiteIidLaw μ m A).toReal := by rw [hmass]

private theorem exists_large_forestMaxDegree_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hspan : latticeSpan μ = 1) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n k j : ℕ, N ≤ n → 1 ≤ k → 1 ≤ j →
      (j : ℝ) ≤ M * a n →
        (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n
            (Set.Iic k) / forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤
          C * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) * (upperTail μ (k + 1)).toReal) ∧
        (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) /
            forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤
          2 * C * (n : ℝ) * (upperTail μ k).toReal := by
  obtain ⟨C, hC, N₀, hbound⟩ := exists_comparableBlock_walkProb_div_le h hspan hM
  refine ⟨C, hC, max N₀ 4, fun n k j hn hk hj hjM => ?_⟩
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := ((le_max_right _ _).trans hn)
  let m := n / 2 + 1
  have hmn : m ≤ n := by dsimp [m]; omega
  have hmr : 1 ≤ n - m := by dsimp [m]; omega
  have hnr : n ≤ 4 * (n - m) := by dsimp [m]; omega
  have hmn' : m < n := by dsimp [m]; omega
  have hnm : n ≤ 4 * m := by dsimp [m]; omega
  let ν := Measure.pi (fun _ : Fin n => μ.toMeasure)
  let B := countForestBridges j n
  let P : Set (Fin n → ℕ) :=
    {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ (allBelow m k)ᶜ}
  let L : Set (Fin n → ℕ) :=
    {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ allBelow m (k + 1)}
  let E : Set (Fin n → ℕ) := {ω | k ≤ listMaxDegree (List.ofFn ω)}
  let e := (finCycle ⟨m, hmn'⟩).symm
  let R : Set (Fin n → ℕ) := {ω | (fun i => ω (e.symm i)) ∈ P}
  have hratio (z : ℤ) :
      walkProb μ ((n - m : ℕ) : ℤ) (-(z + (j : ℤ))) /
          walkProb μ n (-(j : ℤ)) ≤ C :=
    (hbound n (n - m) j hn₀ hmr hnr hj hjM z).2
  have hpos : 0 < walkProb μ n (-(j : ℤ)) :=
    (hbound n (n - m) j hn₀ hmr hnr hj hjM 0).1
  have hprefix (A : Set (Fin m → ℕ)) :
      (ν[|B]).real {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} ≤
        C * (finiteIidLaw μ m A).toReal :=
    cond_countForestBridges_prefix_le μ hmn hpos hratio A
  have hreindex : (ν[|B]).real P = (ν[|B]).real R :=
    cond_countForestBridges_reindex μ e P
  have hlower : (ν[|B]).real
      {ω | listMaxDegree (List.ofFn ω) ≤ k} ≤
        C * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) * (upperTail μ (k + 1)).toReal) := by
    have hsub : {ω | listMaxDegree (List.ofFn ω) ≤ k} ⊆ L := by
      intro ω hω
      change (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ allBelow m (k + 1)
      rw [mem_allBelow]
      intro i
      have hi := listMaxDegree_le_iff.mp hω (ω (Fin.castLE hmn i))
        (List.mem_ofFn.mpr ⟨Fin.castLE hmn i, rfl⟩)
      omega
    calc
      (ν[|B]).real {ω | listMaxDegree (List.ofFn ω) ≤ k} ≤ (ν[|B]).real L :=
        measureReal_mono hsub
      _ ≤ C * (finiteIidLaw μ m (allBelow m (k + 1))).toReal := hprefix _
      _ ≤ C * Real.exp (-((m : ℝ) * (upperTail μ (k + 1)).toReal)) := by
        exact mul_le_mul_of_nonneg_left (iid_maximum_bounds μ m (k + 1)).2 hC.le
      _ ≤ C * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) * (upperTail μ (k + 1)).toReal) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply Real.exp_le_exp.mpr
        have hnm' : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnm
        have hp : 0 ≤ (upperTail μ (k + 1)).toReal := ENNReal.toReal_nonneg
        nlinarith
  have hsub : E ⊆ P ∪ R := by
    intro ω hω
    have hex : ∃ i, k ≤ ω i := by
      rw [← mem_compl_allBelow]
      exact (le_listMaxDegree_ofFn_iff_mem_compl_allBelow ω hk).mp hω
    obtain ⟨i, hi⟩ := hex
    by_cases him : (i : ℕ) < m
    · left
      change (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ (allBelow m k)ᶜ
      rw [mem_compl_allBelow]
      refine ⟨⟨i, him⟩, ?_⟩
      simpa using hi
    · right
      change (fun i : Fin n => ω (e.symm i)) ∈ P
      change (fun i : Fin m => ω (e.symm (Fin.castLE hmn i))) ∈ (allBelow m k)ᶜ
      rw [mem_compl_allBelow]
      let t : Fin m := ⟨(i : ℕ) - m, by omega⟩
      refine ⟨t, ?_⟩
      change k ≤ ω (finCycle ⟨m, hmn'⟩ (Fin.castLE hmn t))
      convert hi using 2
      apply Fin.ext
      simp only [finCycle_apply, Fin.val_add, Fin.castLE, t]
      have hi' : (i : ℕ) - m + m = (i : ℕ) := by omega
      rw [hi', Nat.mod_eq_of_lt i.isLt]
  have hupper : (ν[|B]).real E ≤ 2 * C * (n : ℝ) * (upperTail μ k).toReal := by
    have hP := hprefix ((allBelow m k)ᶜ)
    have hiid := (iid_maximum_bounds μ m k).1
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hp : 0 ≤ (upperTail μ k).toReal := ENNReal.toReal_nonneg
    calc
      (ν[|B]).real E ≤ (ν[|B]).real (P ∪ R) := measureReal_mono hsub
      _ ≤ (ν[|B]).real P + (ν[|B]).real R := measureReal_union_le _ _
      _ = (ν[|B]).real P + (ν[|B]).real P := by rw [← hreindex]
      _ ≤ C * (finiteIidLaw μ m (allBelow m k)ᶜ).toReal +
          C * (finiteIidLaw μ m (allBelow m k)ᶜ).toReal := add_le_add hP hP
      _ ≤ C * ((m : ℝ) * (upperTail μ k).toReal) +
          C * ((m : ℝ) * (upperTail μ k).toReal) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hiid hC.le)
          (mul_le_mul_of_nonneg_left hiid hC.le)
      _ = 2 * C * ((m : ℝ) * (upperTail μ k).toReal) := by ring
      _ ≤ 2 * C * ((n : ℝ) * (upperTail μ k).toReal) := by gcongr
      _ = 2 * C * (n : ℝ) * (upperTail μ k).toReal := by ring
  constructor
  · rw [cond_forestMaxDegree_le μ.toMeasure hj n k]
    exact hlower
  · rw [cond_forestMaxDegree_ge μ.toMeasure hj n k]
    exact hupper

private noncomputable def smallLinearBound (μ : PMF ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range N,
    1 / ((n : ℝ) * (upperTail μ k).toReal)

private theorem smallLinearBound_nonneg (μ : PMF ℕ) (N : ℕ) : 0 ≤ smallLinearBound μ N := by
  unfold smallLinearBound
  positivity

private theorem one_div_le_smallLinearBound {μ : PMF ℕ} {N n k : ℕ}
    (hn : n < N) (hk : k < N) :
    1 / ((n : ℝ) * (upperTail μ k).toReal) ≤ smallLinearBound μ N := by
  unfold smallLinearBound
  calc
    1 / ((n : ℝ) * (upperTail μ k).toReal) ≤
        ∑ k' ∈ Finset.range N, 1 / ((n : ℝ) * (upperTail μ k').toReal) :=
      Finset.single_le_sum (s := Finset.range N)
        (f := fun k' => 1 / ((n : ℝ) * (upperTail μ k').toReal))
        (fun k' _ => show (0 : ℝ) ≤ 1 / ((n : ℝ) * (upperTail μ k').toReal) by positivity)
        (Finset.mem_range.mpr hk)
    _ ≤ ∑ n' ∈ Finset.range N, ∑ k' ∈ Finset.range N,
        1 / ((n' : ℝ) * (upperTail μ k').toReal) :=
      Finset.single_le_sum (s := Finset.range N)
        (f := fun (n' : ℕ) => ∑ k' ∈ Finset.range N,
          1 / ((n' : ℝ) * (upperTail μ k').toReal))
        (fun n' _ => Finset.sum_nonneg fun k' _ => show (0 : ℝ) ≤
          1 / ((n' : ℝ) * (upperTail μ k').toReal) from
            div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg))
        (Finset.mem_range.mpr hn)

/-- [Kortchemski2017], Theorem 4, for finite ordered forests. For a stable-domain offspring law
with lattice span one and `M > 0`, positive constants `C₁, C₂` bound the size-conditioned
maximum outdegree `Δ` uniformly for `1 ≤ j ≤ M * a n`, for every `n, k ≥ 1`. The event
`Δ ≤ k` has the
bound `C₁ * exp (-C₂ * n * μ[k+1,∞))`, and the event `Δ ≥ k` has the bound
`C₁ * n * μ[k,∞)`. If the size mass is zero, both left sides are zero. -/
theorem exists_forestMaxDegree_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hspan : latticeSpan μ = 1) {M : ℝ} (hM : 0 < M) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k j : ℕ,
      1 ≤ n → 1 ≤ k → 1 ≤ j →
      (j : ℝ) ≤ M * a n →
        (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Iic k) /
            forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤
          C₁ * Real.exp (-C₂ * (n : ℝ) * (upperTail μ (k + 1)).toReal) ∧
        (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) /
            forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤
          C₁ * (n : ℝ) * (upperTail μ k).toReal := by
  obtain ⟨C, hC, N, hlarge⟩ := exists_large_forestMaxDegree_bounds h hspan hM
  let S := smallLinearBound μ N
  let C₁ := 2 * C + Real.exp ((N : ℝ) / 4) + S + 1
  have hS : 0 ≤ S := smallLinearBound_nonneg μ N
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hCC₁ : C ≤ C₁ := by dsimp [C₁]; nlinarith [Real.exp_pos ((N : ℝ) / 4)]
  have h2CC₁ : 2 * C ≤ C₁ := by dsimp [C₁]; nlinarith [Real.exp_pos ((N : ℝ) / 4)]
  have hexpC₁ : Real.exp ((N : ℝ) / 4) ≤ C₁ := by dsimp [C₁]; nlinarith
  have hSC₁ : S ≤ C₁ := by dsimp [C₁]; nlinarith [Real.exp_pos ((N : ℝ) / 4)]
  refine ⟨C₁, 1 / 4, hC₁, by norm_num, fun n k j hn hk hj hjM => ?_⟩
  by_cases hnN : N ≤ n
  · have hb := hlarge n k j hnN hk hj hjM
    constructor
    · exact hb.1.trans (by gcongr)
    · exact hb.2.trans (by gcongr)
  · have hnN' : n < N := by omega
    have hp_le : (upperTail μ (k + 1)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using upperTail_le_one μ (k + 1))
    have hnp : (n : ℝ) * (upperTail μ (k + 1)).toReal ≤ N := by
      calc
        (n : ℝ) * (upperTail μ (k + 1)).toReal ≤ (n : ℝ) * 1 := by gcongr
        _ = n := mul_one _
        _ ≤ N := by exact_mod_cast hnN'.le
    have hone : 1 ≤ C₁ * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) *
        (upperTail μ (k + 1)).toReal) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((N : ℝ) / 4 + -(1 / 4 : ℝ) * (n : ℝ) *
            (upperTail μ (k + 1)).toReal) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp ((N : ℝ) / 4) * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) *
            (upperTail μ (k + 1)).toReal) := by rw [Real.exp_add]
        _ ≤ C₁ * Real.exp (-(1 / 4 : ℝ) * (n : ℝ) *
            (upperTail μ (k + 1)).toReal) := by gcongr
    constructor
    · exact (forestMaxDegree_ratio_toReal_le_one μ j n (Set.Iic k)).trans hone
    · by_cases hkN : N ≤ k
      · rw [forestMaxDegreeWeight_Ici_eq_zero_of_lt (μ := μ) (j := j)
          (by omega : n < k)]
        simp only [ENNReal.zero_div, ENNReal.toReal_zero]
        positivity
      · have hkN' : k < N := by omega
        by_cases htail : upperTail μ k = 0
        · rw [forestMaxDegreeWeight_Ici_eq_zero_of_tail_eq_zero hj hn hk htail]
          simp only [ENNReal.zero_div, ENNReal.toReal_zero]
          positivity
        · have hp : 0 < (upperTail μ k).toReal :=
            ENNReal.toReal_pos htail (measure_ne_top _ _)
          have hnp' : 0 < (n : ℝ) * (upperTail μ k).toReal := by positivity
          calc
            (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) /
                forestWeight (fun d => μ.toMeasure {d}) j n).toReal ≤
                S * ((n : ℝ) * (upperTail μ k).toReal) := by
              apply (div_le_iff₀ hnp').mp
              calc
                (forestMaxDegreeWeight (fun d => μ.toMeasure {d}) j n (Set.Ici k) /
                    forestWeight (fun d => μ.toMeasure {d}) j n).toReal /
                    ((n : ℝ) * (upperTail μ k).toReal) ≤
                    1 / ((n : ℝ) * (upperTail μ k).toReal) :=
                  div_le_div_of_nonneg_right
                    (forestMaxDegree_ratio_toReal_le_one μ j n (Set.Ici k)) hnp'.le
                _ ≤ S := one_div_le_smallLinearBound hnN' hkN'
            _ ≤ C₁ * ((n : ℝ) * (upperTail μ k).toReal) :=
              mul_le_mul_of_nonneg_right hSC₁
                (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
            _ = C₁ * (n : ℝ) * (upperTail μ k).toReal := by ring

/-- The `j = 1` specialization of [Kortchemski2017], Theorem 4, to a Bienaymé tree
`ν = bienaymeLaw μ.toMeasure` conditioned on its size. Here `ν[|sizeEvent n]` is
`ProbabilityTheory.cond`, the normalized measure `(ν (sizeEvent n))⁻¹ • ν.restrict
(sizeEvent n)`; it is the zero measure if `ν (sizeEvent n) = 0`, and both left sides are then
zero, as in the forest version. For every `n, k ≥ 1`, the conditioned probabilities of
maximum outdegree `Δ ≤ k` and `Δ ≥ k` satisfy the same exponential and linear bounds,
respectively. No frontier hypothesis is needed, since `a` is positive and nondecreasing. -/
theorem exists_treeMaxDegree_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) (hspan : latticeSpan μ = 1) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Iic k}) ≤
        C₁ * Real.exp (-C₂ * (n : ℝ) * (upperTail μ (k + 1)).toReal) ∧
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Ici k}) ≤
        C₁ * (n : ℝ) * (upperTail μ k).toReal := by
  have ha1 : 0 < a 1 := h.pos 1 le_rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hb⟩ := exists_forestMaxDegree_tail_bounds h hspan
    (M := (a 1)⁻¹) (inv_pos.mpr ha1)
  refine ⟨C₁, C₂, hC₁, hC₂, fun n k hn hk => ?_⟩
  have hfrontier : ((1 : ℕ) : ℝ) ≤ (a 1)⁻¹ * a n := by
    rw [Nat.cast_one, ← inv_mul_cancel₀ ha1.ne']
    exact mul_le_mul_of_nonneg_left (h.monotone hn) (inv_nonneg.mpr ha1.le)
  have hb' := hb n k 1 hn hk le_rfl hfrontier
  constructor
  · have hb1 := hb'.1
    rw [cond_forestMaxDegree_event_one] at hb1
    exact hb1
  · have hb2 := hb'.2
    rw [cond_forestMaxDegree_event_one] at hb2
    exact hb2

end BGW.StableTrees.Scalar
