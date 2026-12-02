/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Multitype.TwoType.BorelOffspringRowsAuxEnvelopes
import all BGW.Multitype.TwoType.BorelOffspringRowsAuxRecord
import all BGW.Multitype.TwoType.ExceptionalRootTransferShiftedAux

/-!
# Ordinary corners for [FerayKortchemski2018] residual cells

The scalar local limits bound the white-rooted normalizer from below.
The ratio of successive [FerayKortchemski2018] weights controls rerooting on any positive cell.
-/

open Filter MeasureTheory
open BGW.Probability.WeightedBridge
open scoped Topology NNReal ENNReal BigOperators BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType.LongCycleFactorization

private def exchangeCell (N A : ℕ) : CountCell .odd N A ≃ CountCell .even A N where
  toFun t := by
    have ht : t.1 = ⟨t.1.tree, .odd⟩ := TwoTypeTree.ext rfl t.2.1
    refine ⟨⟨t.1.tree, .even⟩, rfl, ?_, ?_⟩
    · have h := t.2.2.2
      rw [ht] at h
      exact h
    · have h := t.2.2.1
      rw [ht] at h
      exact h
  invFun t := by
    have ht : t.1 = ⟨t.1.tree, .even⟩ := TwoTypeTree.ext rfl t.2.1
    refine ⟨⟨t.1.tree, .odd⟩, rfl, ?_, ?_⟩
    · have h := t.2.2.2
      rw [ht] at h
      exact h
    · have h := t.2.2.1
      rw [ht] at h
      exact h
  left_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)
  right_inv t := Subtype.ext (TwoTypeTree.ext rfl t.2.1.symm)

private theorem exchangeNormalizer (w : VertexType → ℕ → ℝ≥0) (N A : ℕ) :
    countNormalizer w .odd N A = countNormalizer (swapColours w) .even A N := by
  unfold countNormalizer
  apply Fintype.sum_equiv (exchangeCell N A)
  intro t
  have ht : t.1 = ⟨t.1.tree, .odd⟩ := TwoTypeTree.ext rfl t.2.1
  change twoTypeWeight w t.1 = twoTypeWeight (swapColours w) ⟨t.1.tree, .even⟩
  conv_lhs => rw [ht]
  change (parityWeights (w .even) (w .odd) t.1.tree).2 =
    (parityWeights (w .odd) (w .even) t.1.tree).1
  rw [parityWeights_snd_eq_prod_parityDegrees, parityWeights_fst_eq_prod_parityDegrees]

private theorem whiteNormalizer_eq (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (hA : 0 < A) :
    (countNormalizer w .odd N A : ℝ) =
      1 / (A : ℝ) * normalizer (w .odd) A N * normalizer (w .even) N (A - 1) := by
  rw [exchangeNormalizer, countNormalizer_even_eq _ _ _ hA, swapColours_even, swapColours_odd]

private theorem ordinary_white_pos (N A N' A' : ℕ)
    (hN : 0 < N) (hA : 0 < A) (hN' : 0 < N') (hA' : 0 < A') :
    0 < countNormalizer (rows N A) .odd N' A' := by
  change (0 : ℝ) < (countNormalizer (rows N A) .odd N' A' : ℝ)
  rw [whiteNormalizer_eq _ _ _ hA']
  exact mul_pos (mul_pos (by positivity) (normalizer_row_pos
    (parameter_pos hN hA .odd) _ _ hA')) (normalizer_row_pos (parameter_pos hN hA .even) _ _ hN')

private theorem row_succ_bounds (p : ℝ≥0) (hp : 0 < p) (k : ℕ) :
    Real.toNNReal (tilt p) * row p k ≤ row p (k + 1) ∧
      row p (k + 1) ≤ Real.toNNReal (Real.exp 1) * Real.toNNReal (tilt p) * row p k := by
  have hp' := tilt_pos hp
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hone : 1 ≤ (1 + ((k : ℝ) + 1)⁻¹) ^ k :=
    one_le_pow₀ (by linarith [inv_nonneg.mpr hk.le])
  have he : (1 + ((k : ℝ) + 1)⁻¹) ^ k ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (((k : ℝ) + 1)⁻¹) ^ k := by
        gcongr
        linarith [Real.add_one_le_exp (((k : ℝ) + 1)⁻¹)]
      _ ≤ _ := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv, div_le_one hk]
        linarith
  constructor
  · change ((Real.toNNReal (tilt p) * row p k : ℝ≥0) : ℝ) ≤ (row p (k + 1) : ℝ)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hp'.le, row_succ]
    exact le_mul_of_one_le_right (by positivity) hone
  · change (row p (k + 1) : ℝ) ≤ ((Real.toNNReal (Real.exp 1) *
      Real.toNNReal (tilt p) * row p k : ℝ≥0) : ℝ)
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hp'.le,
      Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rw [row_succ]
    calc
      _ ≤ tilt p * (row p k : ℝ) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring

private theorem whiteNormalizer_lower (w : ℕ → VertexType → ℕ → ℝ≥0)
    (m N A : ℕ → ℕ) (hm : Tendsto m atTop atTop) (hAtop : Tendsto A atTop atTop)
    (hAm : ∀ j, A j ≤ m j) {Lb Lw : ℝ} (hLb : 0 < Lb) (hLw : 0 < Lw)
    (hB : ∀ s t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
      normalizer (w j .even) (N j - s) (A j - t)) atTop (𝓝 Lb))
    (hW : ∀ s t : ℕ, Tendsto (fun j => Real.sqrt (m j) *
      normalizer (w j .odd) (A j - s) (N j - t)) atTop (𝓝 Lw))
    (s t : ℕ) :
    ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
      c / (m j : ℝ) ^ r ≤ countNormalizer (w j) .odd (N j - s) (A j - t) := by
  refine ⟨2, (Lw / 2) * (Lb / 2), by positivity, ?_⟩
  filter_upwards [hm.eventually_gt_atTop 0, hAtop.eventually_gt_atTop t,
    (hW t s).eventually_const_le (by linarith : Lw / 2 < Lw),
    (hB s (t + 1)).eventually_const_le (by linarith : Lb / 2 < Lb)] with j hj hA hw hb
  have hmR : (0 : ℝ) < m j := by exact_mod_cast hj
  have hA' : 0 < A j - t := by omega
  rw [whiteNormalizer_eq _ _ _ hA', Nat.sub_sub]
  have hp := mul_le_mul hw hb (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hmR.le] at hp
  have hdiv : (Lw / 2) * (Lb / 2) / (m j : ℝ) ^ 2 ≤
      1 / (m j : ℝ) * normalizer (w j .odd) (A j - t) (N j - s) *
        normalizer (w j .even) (N j - s) (A j - (t + 1)) := by
    apply (div_le_iff₀ (by positivity)).2
    convert hp using 1
    field_simp
  apply hdiv.trans
  have hle : 1 / (m j : ℝ) ≤ 1 / ((A j - t : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast hA')
      (by exact_mod_cast (Nat.sub_le (A j) t).trans (hAm j))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
    (by positivity)

private theorem ordinary_corner_on_tail (m N A : ℕ → ℕ)
    (hN : ∀ j, 0 < N j) (hA : ∀ j, 0 < A j)
    (hm : Tendsto m atTop atTop) (hAm : ∀ j, A j ≤ m j)
    (v : VertexType → ℕ → ℝ≥0) (hv : 0 < v .odd 0)
    (hw : ∀ c k, Tendsto (fun n => rows (N n) (A n) c k) atTop (𝓝 (v c k)))
    (henv : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ n c k, (rows (N n) (A n) c k : ℝ) ≤ M * Real.exp (-r * k))
    (s t j₀ : ℕ) (hN' : ∀ j : Set.Ici j₀, 0 < N j - s)
    (hA' : ∀ j : Set.Ici j₀, 0 < A j - t)
    (hlower : ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop,
      c / (m j : ℝ) ^ r ≤ countNormalizer (rows (N j) (A j)) .odd (N j - s) (A j - t))
    (hb : ∀ j : Set.Ici j₀, 0 < countNormalizer (rows (N j) (A j)) .even (N j - s) (A j - t))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun j : Set.Ici j₀ => ((countPMF (rows (N j) (A j)) .even
      (N j - s) (A j - t) (hb j)).toOuterMeasure
      {x | δ ≤ (countCellBlackRightCornerMax x : ℝ) / m j}).toReal) atTop (𝓝 0) := by
  let i : ℕ → Set.Ici j₀ := fun j => ⟨j + j₀, by exact Nat.le_add_left _ _⟩
  let j : ℕ → ℕ := fun k => i k
  have hj : Tendsto j atTop atTop := tendsto_add_atTop_nat j₀
  let w := fun k => rows (N (j k)) (A (j k))
  let N' := fun k => N (j k) - s
  let A' := fun k => A (j k) - t
  let ho k := ordinary_white_pos _ _ _ _ (hN (j k)) (hA (j k)) (hN' (i k)) (hA' (i k))
  have hl : ∃ r : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      c / (m (j k) : ℝ) ^ r ≤ countNormalizer (w k) .odd (N' k) (A' k) := by
    obtain ⟨r, c, hc, hl⟩ := hlower
    exact ⟨r, c, hc, hj.eventually hl⟩
  have hprob (k : ℕ) (c : VertexType) : (∑' l, (w k c l : ℝ≥0∞)) = 1 :=
    row_prob _ (parameter_lt_one (hN _) (hA _) c)
  have hmean (k : ℕ) :
      (∑' l : ℕ, (l : ℝ) * w k .odd l) * ∑' l : ℕ, (l : ℝ) * w k .even l = 1 := by
    obtain ⟨he, ho⟩ := row_mean_parameter (hN (j k)) (hA (j k))
    dsimp only [w]
    rw [he, ho]
    have hNr : (N (j k) : ℝ) ≠ 0 := by exact_mod_cast (hN (j k)).ne'
    have hAr : (A (j k) : ℝ) ≠ 0 := by exact_mod_cast (hA (j k)).ne'
    field_simp [hNr, hAr]
  have henv' : ∃ M r : ℝ, 0 < M ∧ 0 < r ∧
      ∀ k c l, (w k c l : ℝ) ≤ M * Real.exp (-r * l) := by
    obtain ⟨M, r, hM, hr, h⟩ := henv
    exact ⟨M, r, hM, hr, fun k => h (j k)⟩
  have hwhite := whiteReduced_tail_size w v (m ∘ j) N' A' (hm.comp hj)
    ⟨1, Eventually.of_forall fun k => by
      rw [one_mul]
      exact (Nat.sub_le _ _).trans (hAm (j k))⟩
    (fun c k => (hw c k).comp hj) hv hprob hmean henv' ho hl
  let e := Real.toNNReal (Real.exp 1)
  have hdom k x := rerootedWhiteRootPMF_le_countPMF_of_succ_bounds
    (w k) (N' k) (A' k) e (fun c => Real.toNNReal (tilt (parameter (N (j k)) (A (j k)) c)))
    (rerootedWhiteRootNormalizer_pos _ _ _ (hN' (i k)) (hA' (i k)) (hb (i k)))
    (ho k) (hN' (i k)) (fun c => Real.toNNReal_pos.mpr (tilt_pos (parameter_pos (hN _) (hA _) c)))
    (fun c l => row_succ_bounds _ (parameter_pos (hN _) (hA _) c) l) x
  have ht := ordinary_blackRightCornerMax_div_tendsto w N' A'
    (fun k => hN' (i k)) (fun k => hA' (i k)) (fun k => hb (i k)) ho (e ^ 2)
    (fun k x => by simpa only [ENNReal.coe_pow] using hdom k x)
    (fun k => (m (j k) : ℝ)) (tendsto_natCast_atTop_atTop.comp (hm.comp hj)) hwhite hδ
  have hsub : Tendsto (fun x : Set.Ici j₀ => (x : ℕ) - j₀) atTop atTop :=
    (tendsto_sub_atTop_nat j₀).comp (tendsto_comp_val_Ici_atTop.mpr tendsto_id)
  refine (ht.comp hsub).congr fun x => ?_
  have hx : i ((x : ℕ) - j₀) = x := Subtype.ext (Nat.sub_add_cancel x.2)
  change ((countPMF (rows (N (i ((x : ℕ) - j₀))) (A (i ((x : ℕ) - j₀)))) .even
      (N (i ((x : ℕ) - j₀)) - s) (A (i ((x : ℕ) - j₀)) - t)
      (hb (i ((x : ℕ) - j₀)))).toOuterMeasure
      {z | δ ≤ (countCellBlackRightCornerMax z : ℝ) / m (i ((x : ℕ) - j₀))}).toReal = _
  rw [hx]

end BGW.Multitype.TwoType.LongCycleFactorization
