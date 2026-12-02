/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.Scalar.ConditionedSupremumTail
public import BGW.Tree.Width
import BGW.Spine.OffSpineMoments
import BGW.StableTrees.Scalar.ReverseLexSupremumTail
import all BGW.Spine.HeightTailAuxBounds

/-!
# Uniform height and width tails

Exact-size height and width tails for critical Bienaymé trees in a stable domain.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine

open BGW BGW.LocallyFinite BGW.PlaneTree BGW.StableTrees BGW.StableTrees.Scalar
open BGW.StableTrees.Survival

private theorem cond_sizeEvent_image_mono {μ : PMF ℕ} {n : ℕ} {A B : Set PlaneTree}
    (hn : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0)
    (hsub : ∀ t : PlaneTree, t.size = n → t ∈ A → t ∈ B) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' A) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' B) := by
  rw [measureReal_def, measureReal_def, cond_apply (measurableSet_sizeEvent n),
    cond_apply (measurableSet_sizeEvent n)]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp [hn]) (measure_ne_top _ _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measure_mono
  rintro T ⟨hT, t, htA, rfl⟩
  exact ⟨hT, t, hsub t ((toLocallyFinite_mem_sizeEvent_iff t n).mp hT) htA, rfl⟩

/-- [Kortchemski2017], lower height tail for `2≤n`. For every
`0<γ<α/(α-1)`, one positive pair `C₁,C₂` bounds `P(H≤n/(u*a n))` at every admissible
size `n ≥ 2` and every `u>0`. -/
theorem exists_exactSizeHeight_lowerTail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {γ : ℝ} (hγ : 0 < γ) (hγα : γ < α / (α - 1)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      2 ≤ n → bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 < u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | (t.treeHeight : ℝ) ≤ (n : ℝ) / (u * a n)}) ≤
        C₁ * Real.exp (-C₂ * u ^ γ) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeWidth_tail_bounds h hγ hγα
  refine ⟨C, c / 2 ^ γ, hC, div_pos hc (Real.rpow_pos_of_pos (by norm_num) _),
    fun n u hn hnpos hu => ?_⟩
  have hsub : ∀ t : PlaneTree, t.size = n →
      (t.treeHeight : ℝ) ≤ (n : ℝ) / (u * a n) →
      u / 2 * a n ≤ (t.treeWidth : ℝ) := by
    intro t hts ht
    have han := h.pos n (by omega)
    have hden : 0 < u * a n := mul_pos hu han
    have hs : (n : ℝ) ≤ 1 + (t.treeHeight : ℝ) * (t.treeWidth : ℝ) := by
      rw [← hts]
      exact_mod_cast size_le_one_add_treeHeight_mul_treeWidth t
    have hp : (n : ℝ) - 1 ≤ ((n : ℝ) / (u * a n)) * (t.treeWidth : ℝ) :=
      (by linarith : (n : ℝ) - 1 ≤ (t.treeHeight : ℝ) * (t.treeWidth : ℝ)).trans
        (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
    have hm := mul_le_mul_of_nonneg_right hp hden.le
    have heq : ((n : ℝ) / (u * a n)) * (t.treeWidth : ℝ) * (u * a n) =
        (n : ℝ) * (t.treeWidth : ℝ) := by
      field_simp
    rw [heq] at hm
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    apply le_of_mul_le_mul_left ?_ hn0
    nlinarith [sq_nonneg ((n : ℝ) - 2)]
  calc
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite ''
          {t | (t.treeHeight : ℝ) ≤ (n : ℝ) / (u * a n)}) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | u / 2 * a n ≤ (t.treeWidth : ℝ)}) :=
      cond_sizeEvent_image_mono hnpos hsub
    _ ≤ C * Real.exp (-c * (u / 2) ^ γ) := htail n (u / 2) hnpos (by positivity)
    _ = C * Real.exp (-(c / 2 ^ γ) * u ^ γ) := by
      rw [Real.div_rpow hu.le (by norm_num)]
      congr 2
      ring


private theorem exists_exactSizeHeight_grid_tail {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α) :
    ∃ (N : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
      (∀ n : ℕ, N ≤ n → a n ≤ (n : ℝ)) ∧
      ∀ (n g : ℕ) (u : ℝ), N ≤ n → 1 ≤ n →
        bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 2 ≤ u → u ≤ a n →
        (2 * g : ℝ) * a n = u * n → ⌊(n : ℝ) / a n⌋₊ ≤ g →
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
            (PlaneTree.toLocallyFinite '' {t | g + g ≤ t.treeHeight}) ≤
          C * Real.exp (-c * u ^ δ) := by
  obtain ⟨p, q, hp, hδp, hpα, hq, hqα, hpq⟩ :=
    HeightTailAux.exists_height_exponents h.alpha_mem.1 hδ hδα
  obtain ⟨S, hS, hev⟩ := HeightTailAux.exists_survival_cutoff h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨B, d, hB, hd, hI⟩ := exists_offSpine_inverseNorming_bound h hp hpα
  obtain ⟨K, hK, hcut⟩ := exists_exactSizeHeight_branchingOff_le_inverseNorming_cutting h
  obtain ⟨b, _, hb, _, hmass⟩ := tree_size_asymp h
  obtain ⟨L, e, hL, he, hcode⟩ := exists_exactSizeAllCodingSupremum_tail_bounds h hq hqα
  let C := S * K * B / b
  let c := min d (e / 2 ^ q)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := lt_min hd (div_pos he (by positivity))
  refine ⟨N, C + (L + L), c, by positivity, hc, fun n hn => (hN n hn).1, ?_⟩
  intro n g u hnN hn hadm hu hua hg hfloor
  have ha := h.pos n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 < u := by linarith
  let X := u ^ (p - 1) * a n
  let v := u ^ (p - 1) / 2
  let F := B * Real.exp (-d * u ^ p)
  have hX : 0 < X := by dsimp [X]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsurv : a n * survivalProb μ g ≤ S :=
    (mul_le_mul_of_nonneg_left (antitone_survivalProb μ hfloor) ha.le).trans (hN n hnN).2
  have hcut' := HeightTailAux.exactSizeHeight_cutting_real h hK0.le hcut hn hadm hX.le hF
    (hI n g u hn hu hua hg)
  have hcut'' := hcut'.trans
    (HeightTailAux.height_cutting_uniform_factor ha hK0.le hF hb hn0 hsurv (hmass n hn hadm).1)
  have hcutExp : S * K * F / b ≤ C * Real.exp (-c * u ^ δ) := by
    have hδu := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ u by linarith) hδp.le
    have hcd : c ≤ d := min_le_left _ _
    have he' : c * u ^ δ ≤ d * u ^ p :=
      mul_le_mul hcd hδu (Real.rpow_nonneg hu0.le _) hd.le
    calc
      _ = C * Real.exp (-d * u ^ p) := by dsimp [C, F]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith only [he'])) hC.le
  have hcode' := hcode n v hadm (by dsimp [v]; positivity)
  have hv : v * a n = X / 2 := by dsimp [v, X]; ring
  rw [hv] at hcode'
  have hvq : v ^ q = u ^ δ / 2 ^ q := by
    dsimp [v]
    rw [Real.div_rpow (Real.rpow_nonneg hu0.le _) (by norm_num), ← Real.rpow_mul hu0.le, hpq]
  have hcodeExp : L * Real.exp (-e * v ^ q) ≤ L * Real.exp (-c * u ^ δ) := by
    rw [hvq]
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right (min_le_right d (e / 2 ^ q))
      (Real.rpow_nonneg hu0.le δ)
    linarith only [hh, show -e * (u ^ δ / 2 ^ q) = -(e / 2 ^ q) * u ^ δ by ring]
  have hevent := HeightTailAux.exactSizeHeight_mono_cutting (g := g) hadm
    (show (2 * g : ℝ) ≤ (g + g : ℕ) by simp [two_mul]) hX
  simp only [Nat.cast_le] at hevent
  refine hevent.trans ?_
  exact (add_le_add (hcut''.trans hcutExp)
    (add_le_add (hcode'.1.trans hcodeExp) (hcode'.2.1.trans hcodeExp))).trans_eq (by ring)

/-- [Kortchemski2017], `thm:height`. For every `0<δ<α`, one positive pair `C₁,C₂` bounds the
upper height tail at every admissible exact size and every `u≥0`, uniformly on the scale
`u*n/a n`. Periodic offspring laws are included on their admissible sizes. -/
theorem exists_exactSizeHeight_tail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 ≤ u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite ''
            {t | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨N, C, c, hC, hc, haN, hgrid⟩ := exists_exactSizeHeight_grid_tail h hδ hδα
  let d := c / 2 ^ δ
  let M := max 4 (a N)
  let E := Real.exp (d * M ^ δ)
  have hd : 0 < d := div_pos hc (by positivity)
  refine ⟨C + E, d, add_pos hC (Real.exp_pos _), hd, fun n u hn hu => ?_⟩
  let := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hn
  have hn1 : 1 ≤ n := by
    by_contra! hh
    exact hn (by simp [show n = 0 by omega, sizeEvent_zero])
  have ha := h.pos n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  by_cases hua : u ≤ a n
  · by_cases hgood : N ≤ n ∧ 4 ≤ u
    · let g := ⌊u * (n : ℝ) / (2 * a n)⌋₊
      let w := (2 * g : ℝ) * a n / n
      have ⟨hg, huw, hwu, hfl, hgw⟩ := HeightTailAux.cut_rounding ha (haN n hgood.1) hgood.2
      have hw : 2 ≤ w := by change u / 2 ≤ w at huw; linarith [hgood.2]
      have hwa : w ≤ a n := hwu.trans hua
      have hsub : {t : PlaneTree | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)} ⊆
          {t : PlaneTree | g + g ≤ t.treeHeight} := by
        intro t ht
        have ht' : (2 * g : ℝ) ≤ (t.treeHeight : ℝ) := hg.trans ht
        have hh : 2 * g ≤ t.treeHeight := by exact_mod_cast ht'
        simpa only [Set.mem_ofPred_eq, two_mul] using hh
      have hp := hgrid n g w hgood.1 hn1 hn hw hwa hgw hfl
      have hpower := Real.rpow_le_rpow (by positivity : 0 ≤ u / 2) huw hδ.le
      have hU : c * (u / 2) ^ δ ≤ c * w ^ δ :=
        mul_le_mul_of_nonneg_left hpower hc.le
      have hpow : c * (u / 2) ^ δ = d * u ^ δ := by
        rw [Real.div_rpow hu (by norm_num)]
        dsimp [d]
        ring
      rw [hpow] at hU
      calc
        _ ≤ ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
            (PlaneTree.toLocallyFinite '' {t | g + g ≤ t.treeHeight}) :=
          measureReal_mono (Set.image_mono hsub)
        _ ≤ C * Real.exp (-c * w ^ δ) := hp
        _ ≤ C * Real.exp (-d * u ^ δ) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith only [hU])) hC.le
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _)
    · have huM : u ≤ M := by
        by_cases hnN : N ≤ n
        · exact (le_of_not_ge (fun hu4 => hgood ⟨hnN, hu4⟩)).trans (le_max_left _ _)
        · exact hua.trans ((h.monotone (by omega : n ≤ N)).trans (le_max_right _ _))
      have hp := HeightTailAux.height_exp_of_bounded hu huM hδ.le hd.le
      exact measureReal_le_one.trans (hp.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _)))
  · have hsub (t : PlaneTree) (hs : t.size = n)
        (ht : t ∈ {t : PlaneTree | u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ)}) :
        t ∈ (∅ : Set PlaneTree) := by
      have hH : (t.treeHeight : ℝ) ≤ n := by
        rw [← hs]
        exact_mod_cast HeightTailAux.treeHeight_le_size t
      have hb : (n : ℝ) < u * (n : ℝ) / a n :=
        (lt_div_iff₀ ha).2 (by
          simpa only [mul_comm] using mul_lt_mul_of_pos_right (lt_of_not_ge hua) hn0)
      have ht' : u * (n : ℝ) / a n ≤ (t.treeHeight : ℝ) := ht
      exact ((not_le_of_gt hb) (ht'.trans hH)).elim
    have hz := cond_sizeEvent_image_mono hn hsub
    rw [Set.image_empty, measureReal_empty] at hz
    exact hz.trans (by positivity)


/-- [Kortchemski2017], lower width tail. For every `0<δ<α`, one positive pair `C₁,C₂` bounds
`P(W≤a n/u)` at every admissible exact size and every `u>0`. It is derived from the upper
height tail and `size ≤ 1 + height*width`, with no extra lower-bound hypothesis on `n`. -/
theorem exists_exactSizeWidth_lowerTail_bounds {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {δ : ℝ} (hδ : 0 < δ) (hδα : δ < α) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (u : ℝ),
      bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 → 0 < u →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | (t.treeWidth : ℝ) ≤ a n / u}) ≤
        C₁ * Real.exp (-C₂ * u ^ δ) := by
  obtain ⟨C, c, hC, hc, htail⟩ := exists_exactSizeHeight_tail_bounds h hδ hδα
  let d := c / 2 ^ δ
  have hd : 0 < d := div_pos hc (by positivity)
  let E := Real.exp (d * (a 1) ^ δ)
  refine ⟨C + E, d, add_pos hC (Real.exp_pos _), hd, fun n u hn hu => ?_⟩
  let := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hn
  have hn1 : 1 ≤ n := by
    by_contra! hh
    exact hn (by simp [show n = 0 by omega, sizeEvent_zero])
  have ha := h.pos n hn1
  have change_exp : C * Real.exp (-c * (u / 2) ^ δ) = C * Real.exp (-d * u ^ δ) := by
    rw [Real.div_rpow hu.le (by norm_num)]
    congr 2
    dsimp [d]
    ring
  by_cases hn2 : 2 ≤ n
  · have hsub (t : PlaneTree) (hs : t.size = n) (hw : (t.treeWidth : ℝ) ≤ a n / u) :
        u / 2 * (n : ℝ) / a n ≤ (t.treeHeight : ℝ) := by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hsize : (n : ℝ) ≤ 1 + (t.treeHeight : ℝ) * (t.treeWidth : ℝ) := by
        rw [← hs]
        exact_mod_cast size_le_one_add_treeHeight_mul_treeWidth t
      have hh := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) t.treeHeight)
      have hp : (n : ℝ) / 2 ≤ (t.treeHeight : ℝ) * (a n / u) := by
        linarith only [hsize, hh, hnR]
      have hmul := (le_div_iff₀ hu).mp (show (n : ℝ) / 2 ≤
        ((t.treeHeight : ℝ) * a n) / u by simpa only [mul_div_assoc] using hp)
      apply (div_le_iff₀ ha).2
      linarith only [hmul]
    have hh := (cond_sizeEvent_image_mono hn hsub).trans
      (htail n (u / 2) hn (by positivity))
    rw [change_exp] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_nonneg _)) (Real.exp_nonneg _))
  · have heq : n = 1 := by omega
    subst n
    by_cases huA : u ≤ a 1
    · have hpow := Real.rpow_le_rpow hu.le huA hδ.le
      have hexp : 1 ≤ E * Real.exp (-d * u ^ δ) := by
        dsimp [E]
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith only [mul_le_mul_of_nonneg_left hpow hd.le])
      exact measureReal_le_one.trans (hexp.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_nonneg _)))
    · have hlt : a 1 / u < 1 := (div_lt_one hu).2 (lt_of_not_ge huA)
      have hE : {t : PlaneTree | (t.treeWidth : ℝ) ≤ a 1 / u} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro t ht
        have hw : (1 : ℝ) ≤ t.treeWidth := by exact_mod_cast one_le_treeWidth t
        exact (not_le_of_gt hlt) (hw.trans ht)
      rw [hE, Set.image_empty, measureReal_empty]
      positivity


end BGW.Spine
