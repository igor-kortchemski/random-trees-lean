/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.Scalar.ConditionedSupremumTailAuxGeometry
import BGW.StableTrees.Scalar.WalkMinimumTail
import BGW.StableTrees.Scalar.ForestBridgeBounds
import BGW.StableTrees.Scalar.ForestBounds
import BGW.StableTrees.Scalar.Bounds
import BGW.StableTrees.Attraction.SizeProbability
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Bridge prefix comparison on admissible sizes

The local upper bound and the lower bound at the bridge endpoint compare the law of a
half-block with the free walk. Permutations of the increments preserve the bridge law.
See [Kortchemski2017], Theorem 9.
-/

namespace BGW.StableTrees.Scalar

open MeasureTheory ProbabilityTheory BGW.LocallyFinite
open scoped ENNReal

private theorem bridge_endpoint_pos {μ : PMF ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hsize : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0) :
    0 < walkProb μ n (-1) := by
  rw [← Attraction.nat_mul_sizeProb hn]
  exact mul_pos (Nat.cast_pos.mpr hn)
    (ENNReal.toReal_pos hsize (measure_ne_top _ _))

private theorem exists_bridge_width_ratio {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → n ≤ 4 * r →
      0 < walkProb μ n (-1) → ∀ z : ℤ, walkProb μ r z / walkProb μ n (-1) ≤ C := by
  obtain ⟨c, hc, hlower⟩ := exists_lower_bound_neg_one h
  obtain ⟨K, hK⟩ := exists_walkProb_le h
  obtain ⟨D, hD, hnorm⟩ :=
    (regularlyVaryingSeq h).exists_le_mul_of_le_mul h.monotone h.pos
      (one_div_pos.mpr (lt_trans zero_lt_one h.alpha_mem.1)).le 4
  refine ⟨max K 1 / c * D, by positivity, fun n r hn hr hnr hpos z => ?_⟩
  have han := h.pos n hn
  have har := h.pos r hr
  have hupper := (hK r hr z).trans
    (div_le_div_of_nonneg_right (le_max_left K 1) har.le)
  calc
    _ ≤ (max K 1 / a r) / (c / a n) := by
      apply div_le_div₀ (by positivity) hupper (by positivity) (hlower n hn hpos)
    _ = max K 1 / c * (a n / a r) := by
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (div_le_iff₀ har).2
      exact hnorm r n hr (by exact_mod_cast hnr)

private theorem bridge_measure_reindex (μ : PMF ℕ) {n : ℕ}
    (e : Fin n ≃ Fin n) (A : Set (Fin n → ℕ)) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).real
      {ω | (fun i => ω (e i)) ∈ A} =
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).real A := by
  let ν := Measure.pi (fun _ : Fin n => μ.toMeasure)
  let τ := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) e.symm
  have hτ (ω : Fin n → ℕ) : τ ω = fun i => ω (e i) := by
    funext i
    change Equiv.piCongrLeft (fun _ : Fin n => ℕ) e.symm ω i = ω (e i)
    rw [Equiv.piCongrLeft_apply]
    simp
  have hmap : ν.map τ = ν := Measure.pi_map_piCongrLeft e.symm (fun _ => μ.toMeasure)
  have hmeasure (S : Set (Fin n → ℕ)) : ν (τ ⁻¹' S) = ν S := by
    rw [← Measure.map_apply τ.measurable (Set.to_countable S).measurableSet, hmap]
  have hbridge : τ ⁻¹' countBridges n = countBridges n := by
    ext ω
    simp only [Set.mem_preimage, hτ, countBridges, Set.mem_ofPred_eq, Equiv.sum_comp]
  have hA : {ω | (fun i => ω (e i)) ∈ A} = τ ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hτ]
  have hpre : countBridges n ∩ (τ ⁻¹' A) = τ ⁻¹' (countBridges n ∩ A) := by
    rw [Set.preimage_inter, hbridge]
  change (ν[|countBridges n] {ω | (fun i => ω (e i)) ∈ A}).toReal =
    (ν[|countBridges n] A).toReal
  rw [hA, cond_apply (Set.to_countable _).measurableSet,
    cond_apply (Set.to_countable _).measurableSet, hpre, hmeasure]

private theorem stepWord_prefix {m n : ℕ} (hmn : m ≤ n) (ω : Fin n → ℕ) :
    (stepWord ω).take m = stepWord (fun i : Fin m => ω (Fin.castLE hmn i)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp only [stepWord, List.ofFn_add, List.take_left' List.length_ofFn]

private theorem stepWord_cycle {m n : ℕ} (hmn : m < n) (ω : Fin n → ℕ) :
    stepWord (fun i => ω (finCycle (⟨m, hmn⟩ : Fin n) i)) = (stepWord ω).rotate m := by
  apply List.ext_getElem
  · simp [stepWord]
  · intro i hi hj
    rw [List.getElem_rotate]
    simp only [stepWord, List.getElem_ofFn, List.length_ofFn, finCycle_apply]
    rfl

private theorem stepWord_rev {n : ℕ} (ω : Fin n → ℕ) :
    stepWord (fun i => ω (Fin.rev i)) = (stepWord ω).reverse := by
  apply List.ext_getElem
  · simp [stepWord]
  · intro i hi hj
    rw [List.getElem_reverse]
    simp only [stepWord, List.getElem_ofFn, List.length_ofFn, Fin.rev]
    apply congrArg (fun i => ((ω i : ℤ) - 1))
    apply Fin.ext
    dsimp
    omega

private theorem cond_bridge_prefix_drop_le (μ : PMF ℕ) {m n : ℕ} (hmn : m ≤ n)
    (hden : 0 < walkProb μ n (-1)) {C : ℝ}
    (hratio : ∀ z : ℤ, walkProb μ (n - m : ℕ) z / walkProb μ n (-1) ≤ C) (x : ℝ) :
    ((Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]).real
        {ω | hasDrop x ((stepWord ω).take m)} ≤
      C * (walkVecLaw μ m).real {v | hasDrop x (List.ofFn v)} := by
  let A : Set (Fin m → ℕ) := {ω | hasDrop x (stepWord ω)}
  let ν := Measure.pi (fun _ : Fin m => μ.toMeasure)
  let f : (Fin m → ℕ) → ℝ≥0∞ := A.indicator (fun η => ∏ i, μ (η i))
  let g : (Fin m → ℕ) → ℝ := A.indicator fun η =>
    (∏ i, (μ (η i)).toReal) *
      walkProb μ (n - m : ℕ) (-((1 : ℤ) + ∑ i, ((η i : ℤ) - 1))) / walkProb μ n (-1)
  have hf : (∑' η, f η) = ν A := by
    simpa [f, ν, PMF.toMeasure_apply_singleton] using
      (BGW.pi_eq_tsum_indicator μ.toMeasure A).symm
  have hgsum : Summable (fun η => (f η).toReal) :=
    ENNReal.summable_toReal (by rw [hf]; exact measure_ne_top ν A)
  have hterm (η : Fin m → ℕ) : g η ≤ C * (f η).toReal := by
    by_cases hη : η ∈ A
    · simp only [g, f, Set.indicator_of_mem hη, ENNReal.toReal_prod, mul_div_assoc]
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hratio _) (Finset.prod_nonneg fun _ _ => by positivity)
    · simp [g, f, hη]
  have hnonneg (η : Fin m → ℕ) : 0 ≤ g η := by
    by_cases hη : η ∈ A
    · simp only [g, Set.indicator_of_mem hη, walkProb_coe_nat]
      exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
        measureReal_nonneg) measureReal_nonneg
    · simp [g, hη]
  have hgs : Summable g := Summable.of_nonneg_of_le hnonneg hterm (hgsum.mul_left C)
  have hmass : (walkVecLaw μ m).real {v | hasDrop x (List.ofFn v)} = (ν A).toReal := by
    rw [← map_offspring_pi, measureReal_def,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    rfl
  have hsplit : {ω : Fin n → ℕ | hasDrop x ((stepWord ω).take m)} =
      {ω | (fun i : Fin m => ω (Fin.castLE hmn i)) ∈ A} := by
    ext ω
    change hasDrop x ((stepWord ω).take m) ↔
      hasDrop x (stepWord (fun i => ω (Fin.castLE hmn i)))
    rw [stepWord_prefix hmn]
  rw [hsplit, ← countForestBridges_one,
    cond_countForestBridges_prefix_eq_tsum μ hmn (j := 1) hden A, hmass]
  calc
    ∑' η, g η ≤ ∑' η, C * (f η).toReal := hgs.tsum_le_tsum hterm (hgsum.mul_left C)
    _ = C * (ν A).toReal := by
      rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq (fun η => by
        by_cases hη : η ∈ A
        · rw [show f η = ∏ i, μ (η i) from Set.indicator_of_mem hη _]
          exact ENNReal.prod_ne_top fun i _ => μ.apply_ne_top (η i)
        · simp [f, hη]), hf]

private theorem bridge_four_blocks_le (μ : PMF ℕ) {n : ℕ} (hn : 2 ≤ n)
    (hden : 0 < walkProb μ n (-1)) {C x : ℝ}
    (hratio : ∀ r : ℕ, 1 ≤ r → n ≤ 4 * r → ∀ z : ℤ,
      walkProb μ r z / walkProb μ n (-1) ≤ C) :
    let ν := (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
    ν.real {ω | ∃ i : ℕ, hasRange (x + 1) ((stepWord ω).rotate i)} ≤
      2 * (C * (walkVecLaw μ (n / 2)).real {v | hasDrop (x / 4) (List.ofFn v)}) +
      2 * (C * (walkVecLaw μ (n - n / 2)).real {v | hasDrop (x / 4) (List.ofFn v)}) := by
  let ν := (Measure.pi fun _ : Fin n => μ.toMeasure)[|countBridges n]
  let m := n / 2
  let r := n - m
  have hm : m < n := by dsimp [m]; omega
  have hmn : m ≤ n := hm.le
  have hrn : r ≤ n := Nat.sub_le _ _
  have hmr : n - r = m := by dsimp [r]; omega
  let e := finCycle (⟨m, hm⟩ : Fin n)
  let A : Set (Fin n → ℕ) := {ω | hasDrop (x / 4) ((stepWord ω).take m)}
  let B : Set (Fin n → ℕ) := {ω | hasDrop (x / 4) ((stepWord ω).take r)}
  let A' : Set (Fin n → ℕ) := {ω | (fun i => ω (e (Fin.rev i))) ∈ A}
  let B' : Set (Fin n → ℕ) := {ω | (fun i => ω (e i)) ∈ B}
  let B'' : Set (Fin n → ℕ) := {ω | (fun i => ω (Fin.rev i)) ∈ B}
  let E : Set (Fin n → ℕ) := {ω | ∃ i : ℕ, hasRange (x + 1) ((stepWord ω).rotate i)}
  have hsub : countBridges n ∩ E ⊆ (A ∪ A') ∪ (B' ∪ B'') := by
    rintro ω ⟨hω, hE⟩
    let w := stepWord ω
    let l := w.take m
    let t := w.drop m
    have hsplit : l ++ t = w := List.take_append_drop m w
    have hrot : w.rotate m = t ++ l := List.rotate_eq_drop_append_take (by
      simpa [w, stepWord] using hmn)
    have hl : l.length = m := by simp [l, w, stepWord, Nat.min_eq_left hmn]
    have ht : t.length = r := by simp [t, w, stepWord, r]
    have hs : w.sum = -1 := ((stepWord_mem_bridgeWords_iff ω).2 hω).2.2
    have hR := rotation_hasRange hs hE
    rw [← hsplit] at hs hR
    rcases hasRange_four_blocks l t hs hR with (h | h) | (h | h)
    · exact Or.inl (Or.inl h)
    · refine Or.inl (Or.inr ?_)
      change hasDrop (x / 4) ((stepWord (fun i => ω (e (Fin.rev i)))).take m)
      rw [stepWord_rev (fun i => ω (e i)), stepWord_cycle hm,
        show (stepWord ω).rotate m = t ++ l from hrot, List.reverse_append,
        List.take_left' (by simpa only [List.length_reverse] using hl)]
      exact h
    · refine Or.inr (Or.inl ?_)
      change hasDrop (x / 4) ((stepWord (fun i => ω (e i))).take r)
      rw [stepWord_cycle hm, show (stepWord ω).rotate m = t ++ l from hrot,
        List.take_left' ht]
      exact h
    · refine Or.inr (Or.inr ?_)
      change hasDrop (x / 4) ((stepWord (fun i => ω (Fin.rev i))).take r)
      rw [stepWord_rev, ← (show l ++ t = stepWord ω from hsplit), List.reverse_append,
        List.take_left' (by simpa only [List.length_reverse] using ht)]
      exact h
  have hA := cond_bridge_prefix_drop_le μ hmn hden
    (hratio (n - m) (by dsimp [m]; omega) (by dsimp [m]; omega)) (x / 4)
  have hB := cond_bridge_prefix_drop_le μ hrn hden
    (hratio (n - r) (by rw [hmr]; dsimp [m]; omega)
      (by rw [hmr]; dsimp [m]; omega)) (x / 4)
  have hA' : ν.real A' = ν.real A := bridge_measure_reindex μ (Fin.revPerm.trans e) A
  have hB' : ν.real B' = ν.real B := bridge_measure_reindex μ e B
  have hB'' : ν.real B'' = ν.real B := bridge_measure_reindex μ Fin.revPerm B
  change ν.real E ≤ _
  calc
    ν.real E = ν.real (countBridges n ∩ E) := by
      rw [measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal (cond_inter_self (Set.to_countable _).measurableSet _ _).symm
    _ ≤ ν.real ((A ∪ A') ∪ (B' ∪ B'')) := measureReal_mono hsub
    _ ≤ (ν.real A + ν.real A') + (ν.real B' + ν.real B'') :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
        (measureReal_union_le _ _))
    _ ≤ _ := by rw [hA', hB', hB'']; linarith only [hA, hB]

end BGW.StableTrees.Scalar
