/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.Scalar.HeightTailCutting
import BGW.StableTrees.Scalar.ReverseLexSupremumTail
import BGW.Tree.Width

/-!
# Bounds for the height-tail cutting argument
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.HeightTailAux

open BGW.LocallyFinite BGW.PlaneTree BGW.StableTrees BGW.StableTrees.Scalar
open BGW.StableTrees.Survival

private theorem vertex_length_lt_size {t : PlaneTree} {v : List ℕ} (hv : t.IsVertex v) :
    v.length < t.size := by
  induction t generalizing v with
  | node cs ih =>
    cases v with
    | nil => simp
    | cons i v =>
      obtain ⟨s, hs, hv⟩ := (isVertex_append_iff (node cs) [i] v).mp (by simpa using hv)
      have hs' : cs[i]? = some s := by simpa [PlaneTree.fringe?] using hs
      have hmem : s ∈ cs := List.mem_of_getElem? hs'
      have hlt := ih s hmem hv
      have hsle : s.size ≤ (cs.map PlaneTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      rw [PlaneTree.size_node]
      simp only [List.length_cons]
      omega

private theorem treeHeight_le_size (t : PlaneTree) : t.treeHeight ≤ t.size := by
  rw [treeHeight_eq_vertices_sup]
  exact Finset.sup_le fun v hv =>
    (vertex_length_lt_size ((mem_vertices_iff t v).mp (List.mem_toFinset.mp hv))).le

private theorem exists_survival_cutoff {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      a n ≤ (n : ℝ) ∧ a n * survivalProb μ ⌊(n : ℝ) / a n⌋₊ ≤ C := by
  obtain ⟨C, hC, hsurv⟩ := exists_pos_eventually_le_of_tendsto
    (tendsto_norming_mul_survivalProb h)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hsurv,
    (tendsto_B_div_n h).eventually (Iio_mem_nhds zero_lt_one)] with n hn hs hdiv
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨(div_lt_one hn0 |>.mp hdiv).le, hs⟩

private theorem cut_rounding {A u : ℝ} {n : ℕ} (ha : 0 < A) (haN : A ≤ (n : ℝ))
    (hu : 4 ≤ u) :
    let g := ⌊u * (n : ℝ) / (2 * A)⌋₊
    let w := (2 * g : ℝ) * A / n
    (2 * g : ℝ) ≤ u * (n : ℝ) / A ∧ u / 2 ≤ w ∧ w ≤ u ∧
      ⌊(n : ℝ) / A⌋₊ ≤ g ∧ (2 * g : ℝ) * A = w * n := by
  dsimp only
  let x := u * (n : ℝ) / (2 * A)
  let g := ⌊x⌋₊
  have hn : 0 < (n : ℝ) := ha.trans_le haN
  have hx : 2 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * A)).2
    have hp := mul_le_mul hu haN ha.le (by linarith : 0 ≤ u)
    linarith
  have hfloor : (g : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfloor' : x / 2 ≤ (g : ℝ) := by
    have hh := Nat.lt_floor_add_one x
    linarith only [hh, hx]
  have hG : (2 * g : ℝ) ≤ u * (n : ℝ) / A := by
    change (g : ℝ) ≤ u * (n : ℝ) / (2 * A) at hfloor
    rw [le_div_iff₀ (by positivity : 0 < 2 * A)] at hfloor
    exact (le_div_iff₀ ha).2 (by linarith only [hfloor])
  refine ⟨hG, ?_, ?_, ?_, by field_simp⟩
  · apply (le_div_iff₀ hn).2
    change (u * (n : ℝ) / (2 * A)) / 2 ≤ (g : ℝ) at hfloor'
    rw [div_div, div_le_iff₀ (by positivity : 0 < 2 * A * 2)] at hfloor'
    linarith only [hfloor']
  · exact (div_le_iff₀ hn).2 ((le_div_iff₀ ha).mp hG)
  · apply Nat.floor_le_floor
    change (n : ℝ) / A ≤ u * (n : ℝ) / (2 * A)
    rw [show u * (n : ℝ) / (2 * A) = (u / 2 * (n : ℝ)) / A by ring]
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hn.le (by linarith)) ha.le

private theorem coding_sup_threshold (t : PlaneTree) {f : ℕ → ℤ} {x : ℝ}
    (hx : 0 < x) (hs : x ≤ (((Finset.range (t.size + 1)).sup (fun i => (f i).toNat) : ℕ) : ℝ)) :
    ∃ i ≤ t.size, x ≤ (f i : ℝ) := by
  obtain ⟨i, hi, hs'⟩ := Finset.exists_mem_eq_sup (Finset.range (t.size + 1))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun i => (f i).toNat)
  rw [hs'] at hs
  have hf : 0 ≤ f i := by
    by_contra! hneg
    have hz := Int.toNat_of_nonpos hneg.le
    rw [hz, Nat.cast_zero] at hs
    linarith
  refine ⟨i, by simpa [Finset.mem_range] using hi, ?_⟩
  have hcast : ((f i).toNat : ℝ) = (f i : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hf
  rwa [hcast] at hs

private theorem branchingOff_bad_subset (t : PlaneTree) {x : ℝ} (hx : 0 < x)
    (hv : ∃ v ∈ t.vertices, x < (branchingOff t v : ℝ)) :
    (∃ i ≤ t.size, x / 2 ≤ (t.lukasiewicz i : ℝ)) ∨
      (∃ i ≤ t.size, x / 2 ≤ (t.reverseLexWalk i : ℝ)) := by
  obtain ⟨v, _, hv⟩ := hv
  have hsum := branchingOff_le_max_lukasiewicz_add_max_reverseLex t v
  let L := (Finset.range (t.size + 1)).sup (fun i => (t.lukasiewicz i).toNat)
  let R := (Finset.range (t.size + 1)).sup (fun i => (t.reverseLexWalk i).toNat)
  have hsum' : (branchingOff t v : ℝ) ≤ (L : ℝ) + R := by exact_mod_cast hsum
  by_cases hL : x / 2 ≤ (L : ℝ)
  · exact Or.inl (coding_sup_threshold t (f := t.lukasiewicz) (half_pos hx) hL)
  · exact Or.inr (coding_sup_threshold t (f := t.reverseLexWalk) (half_pos hx) (by linarith))

private theorem exactSizeHeight_cutting_real {μ : PMF ℕ} {α : ℝ} {a : ℕ → ℝ}
    (h : StableDomain μ α a) {C : ℝ} (hC : 0 ≤ C)
    (hcut : ∀ (n g₁ g₂ m : ℕ), bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0 →
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n])
          (PlaneTree.toLocallyFinite ''
            {t | g₁ + g₂ ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m}) ≤
        (bienaymeLaw μ.toMeasure (sizeEvent n))⁻¹ * ENNReal.ofReal (survivalProb μ g₂) *
          ∫⁻ k : ℕ,
            (if k ≤ m then ENNReal.ofReal (C / (inverseNorming a (k : ℝ) : ℝ)) else 0)
            ∂spineBranchingLaw μ (h.critical) g₁)
    {n g : ℕ} {X F : ℝ}
    (hn : 1 ≤ n) (hadm : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0) (hX : 0 ≤ X)
    (hF : 0 ≤ F)
    (hI : (n : ℝ≥0∞) * (∫⁻ k : ℕ, (if (k : ℝ) ≤ X then
        ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0)
        ∂spineBranchingLaw μ h.critical g) ≤ ENNReal.ofReal F) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite ''
          {t | g + g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, (branchingOff t v : ℝ) ≤ X}) ≤
      survivalProb μ g * (C * (F / n)) /
        (bienaymeLaw μ.toMeasure).real (sizeEvent n) := by
  let m := ⌊X⌋₊
  let ν := spineBranchingLaw μ h.critical g
  let B := bienaymeLaw μ.toMeasure (sizeEvent n)
  let f : ℕ → ℝ≥0∞ := fun k => if (k : ℝ) ≤ X then
    ENNReal.ofReal (1 / (inverseNorming a (k : ℝ) : ℝ)) else 0
  have hm (k : ℕ) : k ≤ m ↔ (k : ℝ) ≤ X := Nat.le_floor_iff hX
  have hunfold : (fun k : ℕ => if k ≤ m then
      ENNReal.ofReal (C / (inverseNorming a (k : ℝ) : ℝ)) else 0) =
      fun k => ENNReal.ofReal C * f k := by
    funext k
    by_cases hk : k ≤ m
    · simp only [ite_eq_left hk, f, ite_eq_left ((hm k).mp hk),
        ← ENNReal.ofReal_mul hC, mul_one_div]
    · simp [hk, f, (hm k).not.mp hk]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hIF : (∫⁻ k, f k ∂ν) ≤ ENNReal.ofReal (F / n) := by
    have hb : (∫⁻ k, f k ∂ν) ≤ ENNReal.ofReal F / (n : ℝ≥0∞) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))).2 (by
        rw [mul_comm]
        exact hI)
    simpa only [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hnR] using hb
  have hS : {t : PlaneTree | g + g ≤ t.treeHeight ∧
      ∀ v ∈ t.vertices, (branchingOff t v : ℝ) ≤ X} =
      {t : PlaneTree | g + g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, branchingOff t v ≤ m} := by
    ext t
    simp only [Set.mem_ofPred_eq, hm]
  have hh := hcut n g g m hadm
  rw [hunfold, lintegral_const_mul _ (measurable_of_countable _)] at hh
  rw [measureReal_def, hS]
  have hmajor := hh.trans (mul_le_mul_right (mul_le_mul_right hIF _) _)
  have hfinite : B⁻¹ * ENNReal.ofReal (survivalProb μ g) *
      (ENNReal.ofReal C * ENNReal.ofReal (F / n)) ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simpa [B] using hadm) ENNReal.ofReal_ne_top)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hfinite hmajor
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (survivalProb_mem_Icc μ g).1, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (div_nonneg hF hnR.le)] at hr
  simpa only [B, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, measureReal_def] using hr


private theorem height_exp_of_bounded {u δ c M : ℝ} (hu : 0 ≤ u) (huM : u ≤ M)
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) :
    1 ≤ Real.exp (c * M ^ δ) * Real.exp (-c * u ^ δ) := by
  rw [← Real.exp_add]
  exact Real.one_le_exp (by
    linarith only [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huM hδ) hc])

private theorem exists_height_exponents {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ) (hδα : δ < α) :
    ∃ p q : ℝ, 1 < p ∧ δ < p ∧ p < α ∧ 0 < q ∧ q < α / (α - 1) ∧ (p - 1) * q = δ := by
  let p := 1 + ((δ + α) / 2) * ((α - 1) / α)
  have hα0 : 0 < α := by linarith
  have hα1 := sub_pos.mpr hα
  have hp : 1 < p := lt_add_of_pos_right _ (by positivity)
  have hscale : (α - 1) / α * α = α - 1 := by field_simp
  have hpα : p < α := by
    dsimp [p]
    have hmid : (δ + α) / 2 < α := by linarith
    have hh := mul_lt_mul_of_pos_right hmid (div_pos hα1 hα0)
    linarith only [hh, hscale]
  have hδp : δ < p := by
    apply sub_pos.mp
    have hId : p - δ = (α - δ) * (α + 1) / (2 * α) := by
      dsimp [p]
      field_simp
      ring
    rw [hId]
    positivity
  refine ⟨p, δ / (p - 1), hp, hδp, hpα, div_pos hδ (sub_pos.mpr hp), ?_, ?_⟩
  · apply (div_lt_iff₀ (sub_pos.mpr hp)).2
    have hId : α / (α - 1) * (p - 1) = (δ + α) / 2 := by
      dsimp [p]
      field_simp
      ring
    rw [hId]
    linarith
  · field_simp

private theorem exactSizeHeight_mono_cutting {μ : PMF ℕ} {n g : ℕ} {B X : ℝ}
    (hn : bienaymeLaw μ.toMeasure (sizeEvent n) ≠ 0) (hB : (2 * g : ℝ) ≤ B)
    (hX : 0 < X) :
    ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | B ≤ (t.treeHeight : ℝ)}) ≤
      ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite ''
          {t | g + g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, (branchingOff t v : ℝ) ≤ X}) +
      (((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
        (PlaneTree.toLocallyFinite '' {t | ∃ i ≤ t.size, X / 2 ≤ (t.lukasiewicz i : ℝ)}) +
        ((bienaymeLaw μ.toMeasure)[|sizeEvent n]).real
          (PlaneTree.toLocallyFinite '' {t | ∃ i ≤ t.size, X / 2 ≤ (t.reverseLexWalk i : ℝ)})) := by
  let ν := (bienaymeLaw μ.toMeasure)[|sizeEvent n]
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_cond_sizeEvent μ.toMeasure hn
  let A : Set PlaneTree := {t | B ≤ (t.treeHeight : ℝ)}
  let C : Set PlaneTree :=
    {t | g + g ≤ t.treeHeight ∧ ∀ v ∈ t.vertices, (branchingOff t v : ℝ) ≤ X}
  let L : Set PlaneTree := {t | ∃ i ≤ t.size, X / 2 ≤ (t.lukasiewicz i : ℝ)}
  let R : Set PlaneTree := {t | ∃ i ≤ t.size, X / 2 ≤ (t.reverseLexWalk i : ℝ)}
  let f := PlaneTree.toLocallyFinite
  have hsub : f '' A ⊆ f '' C ∪ (f '' L ∪ f '' R) := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hv : ∀ v ∈ t.vertices, (branchingOff t v : ℝ) ≤ X
    · have hh : (2 * g : ℝ) ≤ (t.treeHeight : ℝ) := hB.trans ht
      have hgg : g + g ≤ t.treeHeight := by
        rw [← two_mul]
        exact_mod_cast hh
      exact Or.inl ⟨t, ⟨hgg, hv⟩, rfl⟩
    · push Not at hv
      rcases branchingOff_bad_subset t hX hv with hl | hr
      · exact Or.inr (Or.inl ⟨t, hl, rfl⟩)
      · exact Or.inr (Or.inr ⟨t, hr, rfl⟩)
  change ν.real (f '' A) ≤ ν.real (f '' C) + (ν.real (f '' L) + ν.real (f '' R))
  calc
    _ ≤ ν.real (f '' C ∪ (f '' L ∪ f '' R)) := measureReal_mono hsub
    _ ≤ ν.real (f '' C) + ν.real (f '' L ∪ f '' R) := measureReal_union_le _ _
    _ ≤ _ := add_le_add_right (measureReal_union_le _ _) _

private theorem height_cutting_uniform_factor {μ : PMF ℕ} {n g : ℕ} {A C S c F : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hF : 0 ≤ F) (hc : 0 < c) (hn : (0 : ℝ) < n)
    (hs : A * survivalProb μ g ≤ S)
    (hsize : c / ((n : ℝ) * A) ≤ (bienaymeLaw μ.toMeasure).real (sizeEvent n)) :
    survivalProb μ g * (C * (F / n)) /
        (bienaymeLaw μ.toMeasure).real (sizeEvent n) ≤ S * C * F / c := by
  have hpos : 0 < c / ((n : ℝ) * A) := by positivity
  have hsurv : 0 ≤ survivalProb μ g := (survivalProb_mem_Icc μ g).1
  calc
    _ ≤ survivalProb μ g * (C * (F / n)) / (c / ((n : ℝ) * A)) :=
      div_le_div_of_nonneg_left (by positivity) hpos hsize
    _ = (A * survivalProb μ g) * (C * F / c) := by field_simp
    _ ≤ S * (C * F / c) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end BGW.Spine.HeightTailAux
