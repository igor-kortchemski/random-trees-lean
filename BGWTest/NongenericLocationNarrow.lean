/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
import BGW.Analysis.RegularVariation.Karamata
import BGW.LocallyFinite.Normalization

/-!
# Narrow checks for non-generic maximum-degree location

Small-tree checks exercise the actual finite-tree event wrappers and the inclusive size-two tail.
-/

@[expose] public section

namespace BGW.LocallyFinite

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators
open BGW.Analysis.RegularVariation
open BGW.Probability.WordStatistics
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open BGW.StableTrees.Attraction (sizeGeEvent)

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

/-- Root with two leaves: its maximum is at the root. -/
private def acceptanceRootMax : PlaneTree := .node [.leaf, .leaf]

/-- The maximum of this tree is at its child, at zero-based DFS index one. -/
private def acceptanceInteriorMax : PlaneTree := .node [.node [.leaf, .leaf]]

/-- A three-vertex chain: the root and its child tie at degree one. -/
private def acceptanceTiedChain : PlaneTree := .node [.node [.leaf]]

/-- Small-case checks for the degree, uniqueness and zero-based first-maximum conventions. -/
private theorem acceptance_small_tree_statistics :
    acceptanceRootMax.size = 3 ∧
      acceptanceRootMax.maxDegree = 2 ∧
      acceptanceRootMax.maximalVertices.card = 1 ∧
      firstMaxIndex acceptanceRootMax.degrees = 0 ∧
      acceptanceInteriorMax.degrees = [1, 2, 0, 0] ∧
      acceptanceInteriorMax.maximalVertices.card = 1 ∧
      firstMaxIndex acceptanceInteriorMax.degrees = 1 ∧
      acceptanceTiedChain.degrees = [1, 1, 0] ∧
      acceptanceTiedChain.maximalVertices.card = 2 := by
  decide

/-- The small-tree fixtures exercise the actual size, strict-error and uniqueness events. -/
private theorem acceptance_real_events :
    acceptanceRootMax.toLocallyFinite ∈ sizeEvent 3 ∧
      (∀ ε : ℝ, 0 < ε → acceptanceRootMax.toLocallyFinite ∉
        finiteTreeEvent (fun t : PlaneTree =>
          ε < |(PlaneTree.maxDegree t : ℝ) / ((2 / 3 : ℝ) * (3 : ℕ)) - 1|)) ∧
      acceptanceTiedChain.toLocallyFinite ∉
        finiteTreeEvent (fun t : PlaneTree => t.maximalVertices.card = 1) := by
  have hs := acceptance_small_tree_statistics
  refine ⟨(toLocallyFinite_mem_sizeEvent_iff _ _).mpr hs.1, ?_, ?_⟩
  · intro ε hε hmem
    have h := (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _).mp hmem
    rw [hs.2.1] at h
    norm_num at h
    linarith
  · intro hmem
    have h := (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _).mp hmem
    have hc := hs.2.2.2.2.2.2.2.2
    exact (by omega : acceptanceTiedChain.maximalVertices.card ≠ 1) (hc ▸ h)

private theorem acceptance_interior_index_event :
    acceptanceInteriorMax.toLocallyFinite ∈
      finiteTreeEvent (fun t : PlaneTree => firstMaxIndex t.degrees = 1) :=
  (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff _ _).2
    acceptance_small_tree_statistics.2.2.2.2.2.2.1

/-- Under `(H_θ)`, the almost-sure complement of `sizeGeEvent 2` is the one-vertex tree. -/
private theorem acceptance_sizeGeEvent_two (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) :
    (bienaymeLaw μ).real (sizeGeEvent 2) = 1 - μ.real {0} := by
  have hint : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact (lt_irrefl 0 hp)
  have hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) < 1 := by
    have hnn : 0 ≤ᵐ[μ] fun k : ℕ => (k : ℝ) :=
      Eventually.of_forall fun k => Nat.cast_nonneg k
    have he : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
      simpa only [ENNReal.ofReal_natCast] using
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    rw [he, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 h.mean_lt_one
  have hne : μ {1} ≠ 1 := by
    intro he
    have hl : μ {1} ≤ ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ := by
      rw [lintegral_countable']
      simpa using (ENNReal.le_tsum (f := fun k : ℕ => (k : ℝ≥0∞) * μ {k}) 1)
    exact (not_le_of_gt hm) (he ▸ hl)
  have hset : sizeGeEvent 2 =ᵐ[bienaymeLaw μ] ({leaf} : Set Tree)ᶜ := by
    filter_upwards [ae_finiteVertices_bienaymeLaw μ hm.le hne] with T hfin
    apply propext
    constructor
    · intro hT hleaf
      subst T
      have hf : leaf ∈ sizeGeEvent 2 := hT
      rw [← PlaneTree.toLocallyFinite_leaf] at hf
      have hs := (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe PlaneTree.leaf 2).mp hf
      norm_num at hs
    · intro hT
      by_contra hnot
      apply hT
      obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hfin
      have hs : t.size < 2 := by
        by_contra hn
        exact hnot ((BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t 2).mpr
          (by omega))
      have hsize : t.size = 1 := by
        have htpos : 0 < t.size := PlaneTree.size_pos t
        omega
      have ht : t = .leaf := by
        cases t with
        | node ts =>
          simp only [PlaneTree.size_node, PlaneTree.leaf] at hsize ⊢
          have hz : (ts.map PlaneTree.size).sum = 0 := by omega
          have hnil : ts = [] := by
            cases ts with
            | nil => rfl
            | cons s ss =>
              simp only [List.map_cons, List.sum_cons] at hz
              have hp := PlaneTree.size_pos s
              omega
          simp [hnil]
      subst t
      simpa only [PlaneTree.toLocallyFinite_leaf] using Set.mem_singleton leaf
  have hmass : (bienaymeLaw μ).real (sizeGeEvent 2) =
      (bienaymeLaw μ).real ({leaf} : Set Tree)ᶜ :=
    congrArg ENNReal.toReal (measure_congr hset)
  rw [hmass, measureReal_compl (measurableSet_singleton leaf), probReal_univ,
    show (bienaymeLaw μ).real {leaf} = μ.real {0} by
      unfold Measure.real
      rw [bienaymeLaw_leaf]]

/-- At index zero the limiting probability is `γ`, since `sizeGeEvent 1` is the whole tree
space. -/
private theorem acceptance_firstMaxIndex_zero [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => firstMaxIndex t.degrees = 0)) atTop (𝓝 γ) := by
  have hset : sizeGeEvent 1 = Set.univ := by
    ext T
    simp only [Set.mem_univ, iff_true]
    by_cases hfin : FiniteVertices T
    · obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hfin
      exact (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t 1).mpr
        (PlaneTree.size_pos t)
    · exact Or.inl hfin
  simpa only [hset, probReal_univ, mul_one] using nongeneric_firstMaxIndex_limit h hγ 0

private theorem acceptance_firstMaxIndex_one [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t : PlaneTree => firstMaxIndex t.degrees = 1)) atTop
        (𝓝 (γ * (1 - μ.real {0}))) := by
  simpa only [Nat.reduceAdd, acceptance_sizeGeEvent_two μ h] using
    nongeneric_firstMaxIndex_limit h hγ 1

private theorem acceptance_shifted_rpow_sum_le (s : ℝ) (hs : 0 < s) :
    ∑' j : ℕ, ((j : ℝ) + 1) ^ (-s - 1) ≤ 1 + 1 / s := by
  apply Real.tsum_le_of_sum_range_le (fun j => Real.rpow_nonneg (by positivity) _)
  intro N
  cases N with
  | zero => simp; positivity
  | succ N =>
      have hshift : ∀ M : ℕ,
          (∑ j ∈ Finset.range M, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1)) =
            ∑ q ∈ Finset.Ioc 1 (M + 1), (q : ℝ) ^ (-s - 1) := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Ioc_succ_top (by omega : 1 ≤ M + 1)]
      calc
        (∑ j ∈ Finset.range (N + 1), ((j : ℝ) + 1) ^ (-s - 1)) =
            ((0 : ℝ) + 1) ^ (-s - 1) +
              ∑ j ∈ Finset.range N, (((j + 1 + 1 : ℕ) : ℝ)) ^ (-s - 1) := by
          rw [Finset.sum_range_succ', add_comm (((0 : ℝ) + 1) ^ (-s - 1))]
          apply congrArg₂ (· + ·)
          · apply Finset.sum_congr rfl
            intro j _
            congr 2
            push_cast
            ring
          · norm_num
        _ = 1 + ∑ q ∈ Finset.Ioc 1 (N + 1), (q : ℝ) ^ (-s - 1) := by
          rw [hshift]
          norm_num
        _ ≤ 1 + (1 : ℝ) ^ (-s) / s := by
          simpa only [Nat.cast_one] using add_le_add (le_refl (1 : ℝ))
            (BGW.Analysis.RegularVariation.sum_Ioc_rpow_neg_le hs le_rfl (N + 1))
        _ = 1 + 1 / s := by norm_num

private def acceptancePowerLaw (p c : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k

private theorem acceptance_shifted_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-p)) := by
  have hs : Summable (fun j : ℕ => (j : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-p)) 1).2 hs).congr
    (fun j => by simp only [Nat.cast_add, Nat.cast_one])

private theorem acceptancePowerLaw_tsum_tail {p c : ℝ} (hp : 1 < p) :
    ∑' k : ℕ, (k : ℝ) ^ (-p) / c = (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hshift := hg.sum_add_tsum_nat_add 1
  change (∑' k : ℕ, g k) = _
  rw [← hshift]
  have hzero : (0 : ℝ) ^ (-p) / c = 0 := by
    rw [Real.zero_rpow (by linarith : -p ≠ 0), zero_div]
  simp only [g, Finset.sum_range_one, Nat.cast_zero, hzero, zero_add, Nat.cast_add,
    Nat.cast_one, tsum_div_const]

private theorem acceptancePowerLaw_apply (p c : ℝ) (k : ℕ) :
    acceptancePowerLaw p c {k} = ENNReal.ofReal (if k = 0 then
      1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) := by
  classical
  simp only [acceptancePowerLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => (if i = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((i : ℝ) ^ (-p) / c)) * if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by
      dsimp only [f]
      simp only [ite_true, mul_one]
      split_ifs <;> rfl

private theorem acceptancePowerLaw_probability {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    IsProbabilityMeasure (acceptancePowerLaw p c) := by
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  let w : ℕ → ℝ := fun k => if k = 0 then
    1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else g k
  have hg : Summable g := by
    apply Summable.div_const
    exact Real.summable_nat_rpow.mpr (by linarith)
  have hw : Summable w := by
    apply (summable_nat_add_iff (f := w) 1).1
    exact ((summable_nat_add_iff (f := g) 1).2 hg).congr (fun k => by simp [w])
  have hwnn (k : ℕ) : 0 ≤ w k := by
    by_cases hk : k = 0
    · simp [w, hk, hbound]
    · simp only [w, hk, ↓reduceIte, g]
      exact div_nonneg (Real.rpow_nonneg (by positivity) _) hc.le
  have hwt : ∑' k, w k = 1 := by
    have hw0 := hw.tsum_eq_add_tsum_ite 0
    have hg0 := hg.tsum_eq_add_tsum_ite 0
    calc
      ∑' k, w k = w 0 + ∑' k, if k = 0 then 0 else w k := hw0
      _ = w 0 + ∑' k, g k := by
        congr 1
        calc
          (∑' k, if k = 0 then 0 else w k) = g 0 + ∑' k, if k = 0 then 0 else g k := by
            rw [show g 0 = 0 by simp [g, Real.zero_rpow (by linarith : -p ≠ 0)], zero_add]
            apply tsum_congr
            intro k
            by_cases hk : k = 0 <;> simp [w, hk]
          _ = ∑' k, g k := hg0.symm
      _ = 1 := by
        rw [acceptancePowerLaw_tsum_tail hp]
        simp [w]
  refine ⟨?_⟩
  change (Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
    else ENNReal.ofReal ((k : ℝ) ^ (-p) / c)) • Measure.dirac k) Set.univ = 1
  simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  calc
    _ = ∑' k, ENNReal.ofReal (w k) := by
      apply tsum_congr
      intro k
      simp only [w, g]
      split_ifs <;> rfl
    _ = ENNReal.ofReal (1) := by
      rw [← hwt, ENNReal.ofReal_tsum_of_nonneg hwnn hw]
    _ = 1 := ENNReal.ofReal_one


private theorem acceptancePowerLaw_integral {p c : ℝ} (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c = ∑' k : ℕ, (k : ℝ) *
      (if k = 0 then 1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c
        else (k : ℝ) ^ (-p) / c) := by
  classical
  rw [acceptancePowerLaw, integral_sum_dirac (f := fun k : ℕ => (k : ℝ)) (x := fun k : ℕ => k)
    (c := fun k : ℕ => if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c)
      else ENNReal.ofReal ((k : ℝ) ^ (-p) / c))
    (fun _ => by split_ifs <;> exact ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro k
  simp only [smul_eq_mul]
  split_ifs with hk
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hbound)]
    ring
  · rw [ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le)]
    ring

private theorem acceptancePowerLaw_mean {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (hbound : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c ≤ 1) :
    ∫ k, (k : ℝ) ∂acceptancePowerLaw p c =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1)) / c := by
  rw [acceptancePowerLaw_integral hc hbound]
  let g : ℕ → ℝ := fun k => (k : ℝ) ^ (-p) / c
  have hterm : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hs' : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-p + 1) / c) := by
      have hs := (acceptance_shifted_summable (p := p - 1) (by linarith)).div_const c
      simpa only [show -(p - 1) = -p + 1 by ring] using hs
    have hshift_term (k : ℕ) : ((k + 1 : ℕ) : ℝ) * g (k + 1) =
        ((k : ℝ) + 1) ^ (-p + 1) / c := by
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    apply (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * g k) 1).1
    exact hs'.congr (fun k => (hshift_term k).symm)
  have hshift := hterm.sum_add_tsum_nat_add 1
  calc
    ∑' k : ℕ, (k : ℝ) * (if k = 0 then
        1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-p)) / c else (k : ℝ) ^ (-p) / c) =
        ∑' k : ℕ, (k : ℝ) * g k := by
      apply tsum_congr
      intro k
      by_cases hk : k = 0 <;> simp [hk, g]
    _ = ∑' j : ℕ, ((j : ℝ) + 1) ^ (-p + 1) / c := by
      rw [← hshift]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add]
      apply tsum_congr
      intro j
      dsimp only [g]
      push_cast
      rw [show -p + 1 = 1 + (-p) by ring, Real.rpow_add (by positivity), Real.rpow_one]
      ring
    _ = _ := tsum_div_const

private theorem acceptancePowerLaw_real_apply_ne_zero {p c : ℝ} {k : ℕ} (hc : 0 < c)
    (hk : k ≠ 0) :
    (acceptancePowerLaw p c).real {k} = (k : ℝ) ^ (-p) / c := by
  rw [measureReal_def, acceptancePowerLaw_apply]
  simp only [hk, ↓reduceIte]
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc.le

/-- Offspring law of example A: `μ_k = k^{-5/2}/4` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringA : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4)
    else ENNReal.ofReal ((k : ℝ) ^ (-(5 / 2 : ℝ)) / 4)) • Measure.dirac k

/-- Offspring law of example B: `μ_k = k^{-4}/2` for `k ≥ 1`, remaining mass at `0`. -/
private def acceptanceOffspringB : Measure ℕ :=
  Measure.sum fun k : ℕ => (if k = 0 then
      ENNReal.ofReal (1 - (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2)
    else ENNReal.ofReal ((k : ℝ) ^ (-(4 : ℝ)) / 2)) • Measure.dirac k

private instance acceptanceOffspringA_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringA := by
  change IsProbabilityMeasure (acceptancePowerLaw (5 / 2) 4)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

private instance acceptanceOffspringB_isProbabilityMeasure :
    IsProbabilityMeasure acceptanceOffspringB := by
  change IsProbabilityMeasure (acceptancePowerLaw 4 2)
  apply acceptancePowerLaw_probability (by norm_num) (by norm_num)
  have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Example A satisfies `(H_{3/2})` with `L ≡ 1/4` (infinite variance). -/
private theorem acceptanceOffspringA_isNongeneric :
    IsNongenericLaw acceptanceOffspringA (3 / 2) (fun _ => 1 / 4) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(5 / 2 : ℝ))) / 4 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 / 2 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringA =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) / 4 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw (5 / 2) 4) = _
    simpa only [show -(5 / 2 : ℝ) + 1 = -(3 / 2 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 5 / 2) (c := 4) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (1 / 2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringA := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw (5 / 2) 4).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 / 2 : ℝ) = 5 / 2 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

/-- Example B satisfies `(H_3)` with `L ≡ 1/2` (finite variance). -/
private theorem acceptanceOffspringB_isNongeneric :
    IsNongenericLaw acceptanceOffspringB 3 (fun _ => 1 / 2) := by
  have hprob : (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(4 : ℝ))) / 2 ≤ 1 := by
    have h := acceptance_shifted_rpow_sum_le (3 : ℝ) (by norm_num)
    norm_num at h ⊢
    linarith
  have hmean : ∫ k, (k : ℝ) ∂acceptanceOffspringB =
      (∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ))) / 2 := by
    change (∫ k, (k : ℝ) ∂acceptancePowerLaw 4 2) = _
    simpa only [show -(4 : ℝ) + 1 = -(3 : ℝ) by norm_num] using
      (acceptancePowerLaw_mean (p := 4) (c := 2) (by norm_num) (by norm_num) hprob)
  have hmle := acceptance_shifted_rpow_sum_le (2 : ℝ) (by norm_num)
  have hmfirst : 0 < ∫ k, (k : ℝ) ∂acceptanceOffspringB := by
    rw [hmean]
    have hs : Summable (fun j : ℕ => ((j : ℝ) + 1) ^ (-(3 : ℝ))) :=
      acceptance_shifted_summable (by norm_num)
    have hp : 0 < ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 : ℝ)) :=
      hs.tsum_pos (fun _ => Real.rpow_nonneg (by positivity) _) 0 (by norm_num)
    positivity
  refine ⟨by norm_num, measurable_const, ?_, ?_, ?_, ?_, hmfirst, ?_⟩
  · intro a _
    simp
  · intro x _
    norm_num
  · exact Filter.Eventually.of_forall (fun _ => by norm_num)
  · intro k hk
    change (acceptancePowerLaw 4 2).real {k} = _
    rw [acceptancePowerLaw_real_apply_ne_zero (by norm_num) (by omega : k ≠ 0),
      show 1 + (3 : ℝ) = 4 by norm_num, Real.rpow_neg (by positivity)]
    ring
  · rw [hmean]
    norm_num at hmle ⊢
    linarith

private theorem acceptanceOffspringA_location (i : ℕ) :
    let γ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
    0 < γ ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
          (finiteTreeEvent fun t : PlaneTree =>
            ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|)) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => t.maximalVertices.card = 1)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringA)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => firstMaxIndex t.degrees = i)) atTop
          (𝓝 (γ * (bienaymeLaw acceptanceOffspringA).real (sizeGeEvent (i + 1)))) := by
  let γ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringA
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringA = 1 - γ := by dsimp [γ]; ring
  have h := acceptanceOffspringA_isNongeneric
  have hpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith only [hm]
  exact ⟨hpos, fun _ hε => nongeneric_maxDegree_div_tendsto h hγ hε,
    nongeneric_uniqueMaxDegree h, nongeneric_firstMaxIndex_limit h hγ i⟩

private theorem acceptanceOffspringB_location (i : ℕ) :
    let γ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
    0 < γ ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
          (finiteTreeEvent fun t : PlaneTree =>
            ε < |(PlaneTree.maxDegree t : ℝ) / (γ * (n : ℝ)) - 1|)) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => t.maximalVertices.card = 1)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => ((bienaymeLaw acceptanceOffspringB)[|sizeEvent n]).real
        (finiteTreeEvent fun t : PlaneTree => firstMaxIndex t.degrees = i)) atTop
          (𝓝 (γ * (bienaymeLaw acceptanceOffspringB).real (sizeGeEvent (i + 1)))) := by
  let γ := 1 - ∫ k, (k : ℝ) ∂acceptanceOffspringB
  have hγ : ∫ k, (k : ℝ) ∂acceptanceOffspringB = 1 - γ := by dsimp [γ]; ring
  have h := acceptanceOffspringB_isNongeneric
  have hpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith only [hm]
  exact ⟨hpos, fun _ hε => nongeneric_maxDegree_div_tendsto h hγ hε,
    nongeneric_uniqueMaxDegree h, nongeneric_firstMaxIndex_limit h hγ i⟩

end

end BGW.LocallyFinite
