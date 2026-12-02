/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAInf.Defs
public import BGW.StableTrees.LeafConditioning.LeafMass.Arithmetic
import BGW.StableTrees.LeafConditioning.MarkedForest.Defs
import BGW.LocallyFinite.Normalization
import BGW.LocallyFinite.Atoms
import BGW.LocallyFinite.SizeConditioning
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Finset

public import BGW.StableTrees.LeafConditioning.GeneralA.Marked
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
import BGW.StableTrees.LeafConditioning.GeneralA.Regroup
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/GeneralAInf/Forest.lean`.

# Forests and the discrete content of Theorem 8.1(II)

Forests of `j` trees and the discrete content of 8.1(II): the marked-forest
Kemperman identities, their binomial factorization, and the exact lattice
vanishing statement.

The general-`A` marked-forest, marked-walk, regrouping, arithmetic, and transport prerequisites
are imported from the current `GeneralA` modules. Only the private `markedWalk_sfinite` instance is
reproduced here; the shared constructions are the library's `weightedStep`, `markedStep`,
`unmarkedStep`, and `blockLaw`.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal BigOperators Topology unitInterval
open BGW BGW.StableTrees BGW.LocallyFinite
open BGW.Probability.RandomWalk BGW.Analysis.RegularVariation
open BGW.StableTrees.Attraction

noncomputable section
attribute [local instance] Classical.propDecidable

namespace BGW.StableTrees.LeafConditioning.GeneralAInf.Forest

/-- `markedWalk` is s-finite (private helper of the source’s `GeneralA.MarkedWalk`, needed here). -/
private instance markedWalk_sfinite (w : ℕ → ℝ≥0∞) (A : Set ℕ) (p n : ℕ) :
    SFinite (GeneralA.MarkedWalk.markedWalk w A p n) := by
  unfold GeneralA.MarkedWalk.markedWalk
  infer_instance
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
private theorem markedWalk_apply_forestBridge (w : ℕ → ℝ≥0∞) (A : Set ℕ) (j p n : ℕ) :
    markedWalk w A p n {-(j : ℤ)} =
      ∑' ω : Fin p → ℕ, (markedForestBridges A j p n).indicator
        (fun ω => ∏ i, w (ω i)) ω := by
  rw [markedWalk, Measure.sum_apply _ (measurableSet_singleton _)]
  apply tsum_congr
  intro ω
  have hs : wordSum ω = -(j : ℤ) ↔ (∑ i, ω i) + j = p := by
    simp only [wordSum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
    omega
  by_cases hn : markCount A ω = n
  · have hn' := hn
    unfold markCount at hn'
    rw [ite_eq_left hn, Measure.smul_apply, smul_eq_mul]
    by_cases hsum : wordSum ω = -(j : ℤ)
    · simp [hsum, Set.indicator, markedForestBridges,
        PlaneForest.markedForestBridges, hn', hs.mp hsum]
    · simp [hsum, Set.indicator, markedForestBridges,
        PlaneForest.markedForestBridges, hn', mt hs.mpr hsum]
  · have hn' := hn
    unfold markCount at hn'
    simp [hn', Set.indicator, markedForestBridges,
      PlaneForest.markedForestBridges, markCount]
private theorem forestAEvent_measurable (A : Set ℕ) (j p n : ℕ) :
    MeasurableSet (GeneralA.MarkedLaw.forestAEvent A j p n) := by
  let toLF : (Fin j → PlaneTree) → (Fin j → LocallyFinite.Tree) :=
    fun ts i => (ts i).toLocallyFinite
  let good : Set (Fin j → PlaneTree) :=
    {ts | (∑ i, (ts i).size = p) ∧ (∑ i, treeACount A (ts i) = n)}
  have hevent : GeneralA.MarkedLaw.forestAEvent A j p n =
      ⋃ ts : good, ({toLF ts.1} : Set (Fin j → LocallyFinite.Tree)) := by
    ext F
    constructor
    · rintro ⟨ts, hp, hn, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⟨ts, hp, hn⟩, rfl⟩
    · intro hF
      obtain ⟨⟨ts, hp, hn⟩, rfl⟩ := Set.mem_iUnion.mp hF
      exact ⟨ts, hp, hn, rfl⟩
  rw [hevent]
  exact MeasurableSet.iUnion fun _ => measurableSet_singleton _
/-- The total marked-count law of a critical forest is its finite-forest weight series. -/
private theorem pi_bienaymeLaw_zetaA_eq_tsum {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (A : Set ℕ) (j n : ℕ) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
        {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} =
      ∑' p : ℕ, forestAWeight A (fun k => μ k) j p n := by
  have hmean : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ.toMeasure) = 1 := by
    rw [lintegral_countable']
    simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
    exact hc
  have hne' : μ.toMeasure {1} ≠ 1 := by
    simpa only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)] using hne
  have hae := LocallyFinite.ae_finiteVertices_bienaymeLaw μ.toMeasure hmean.le hne'
  have hfinite : ∀ᵐ F ∂(Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure),
      ∀ i, LocallyFinite.FiniteVertices (F i) := by
    exact ae_all_iff.2 fun _ => Measure.tendsto_eval_ae_ae.eventually hae
  have hevent : {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} =ᵐ[
      Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure]
      ⋃ p : ℕ, GeneralA.MarkedLaw.forestAEvent A j p n := by
    filter_upwards [hfinite] with F hF
    apply propext
    constructor
    · intro hz
      choose ts hts using fun i => (LocallyFinite.exists_toLocallyFinite_iff (F i)).2 (hF i)
      have hc : (∑ i, zetaA A (F i)) = ((∑ i, treeACount A (ts i) : ℕ) : ℕ∞) := by
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← hts i, zetaA_toLocallyFinite]
      rw [hc] at hz
      exact Set.mem_iUnion.mpr ⟨∑ i, (ts i).size,
        ⟨ts, rfl, ENat.natCast_inj.mp hz, funext fun i => (hts i).symm⟩⟩
    · intro h
      obtain ⟨p, ts, hp, hn, rfl⟩ := Set.mem_iUnion.mp h
      change (∑ i, zetaA A ((ts i).toLocallyFinite)) = (n : ℕ∞)
      simp_rw [zetaA_toLocallyFinite]
      change (∑ i, treeACount A (ts i)) = n at hn
      rw [← Nat.cast_sum, hn]
  have hdisj : Pairwise (Function.onFun Disjoint fun p : ℕ =>
      GeneralA.MarkedLaw.forestAEvent A j p n) := by
    intro p q hpq
    change Disjoint (GeneralA.MarkedLaw.forestAEvent A j p n)
      (GeneralA.MarkedLaw.forestAEvent A j q n)
    rw [Set.disjoint_left]
    rintro F ⟨ts, hp, hn, hF⟩ ⟨us, hq, hm, hG⟩
    have hEq : (fun i => (ts i).toLocallyFinite) = (fun i => (us i).toLocallyFinite) :=
      hF.symm.trans hG
    have hts : ts = us := by
      funext i
      exact PlaneTree.toLocallyFinite_injective (congrFun hEq i)
    subst us
    exact hpq (hp.symm.trans hq)
  rw [measure_congr hevent, measure_iUnion hdisj (fun p => forestAEvent_measurable A j p n)]
  apply tsum_congr
  intro p
  rw [GeneralA.MarkedLaw.pi_bienaymeLaw_forestAEvent]
  simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
private theorem forestAWeight_zero (w : ℕ → ℝ≥0∞) (A : Set ℕ) {j : ℕ}
    (hj : 1 ≤ j) (n : ℕ) : forestAWeight A w j 0 n = 0 := by
  rw [forestAWeight_eq_tsum_fin]
  apply ENNReal.tsum_eq_zero.mpr
  intro ts
  have hs : ∑ i, (ts i).size ≠ 0 := by
    intro hs
    let i : Fin j := ⟨0, by omega⟩
    have hi : (ts i).size = 0 := Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
    exact (PlaneTree.size_pos (ts i)).ne' hi
  simp [hs]
private theorem forestAWeight_eq_walk (w : ℕ → ℝ≥0∞) (A : Set ℕ) {j : ℕ}
    (hj : 1 ≤ j) (p n : ℕ) :
    forestAWeight A w j p n = (p : ℝ≥0∞)⁻¹ * (j * markedWalk w A p n {-(j : ℤ)}) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hj0 : j ≠ 0 := by omega
    have hjZ : -(j : ℤ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hj0)
    have hwalk : markedWalk w A 0 n {-(j : ℤ)} = 0 := by
      rw [markedWalk_zero]
      split_ifs with hn0
      · rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hjZ]
      · simp
    rw [forestAWeight_zero w A hj n, hwalk]
    simp
  · rw [markedWalk_apply_forestBridge, ← natCast_mul_forestAWeight A w hj p n,
      ← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by simp), one_mul]
/-- Forest marked-count law in unnormalized walk form. -/
private theorem pi_bienaymeLaw_zetaA_series {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (A : Set ℕ) {j : ℕ} (hj : 1 ≤ j) (n : ℕ) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
        {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} =
      ∑' p : ℕ, (p : ℝ≥0∞)⁻¹ *
        (j * markedWalk (fun k => μ k) A p n {-(j : ℤ)}) := by
  rw [pi_bienaymeLaw_zetaA_eq_tsum hc hne A j n]
  apply tsum_congr
  intro p
  exact forestAWeight_eq_walk (fun k => μ k) A hj p n
private theorem choose_weight (n k : ℕ) :
    ((k + n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + n + 1).choose (n + 1) : ℝ≥0∞) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + n).choose n : ℝ≥0∞) := by
  have hp : ((k + n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hn : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have h := Nat.add_one_mul_choose_eq (k + n) n
  have hr : ((k + n + 1 : ℕ) : ℝ) * ((k + n).choose n : ℝ) =
      ((k + n + 1).choose (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hpR : ((k + n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnR : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith [hr]
/-- **A-time-walk identity for forests.** -/
theorem zetaA_forest_blockLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) (A : Set ℕ)
    {j : ℕ} (hj : 1 ≤ j) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
        {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} =
      (j : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * intWalk (blockStep μ A) n {-(j : ℤ)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : SFinite (markedStep (fun k => μ k) A) := by
    unfold markedStep weightedStep
    infer_instance
  have : SFinite (unmarkedStep (fun k => μ k) A) := by
    unfold unmarkedStep markedStep weightedStep
    infer_instance
  rw [pi_bienaymeLaw_zetaA_series hc hne A hj (m + 1)]
  let f : ℕ → ℝ≥0∞ := fun p => (p : ℝ≥0∞)⁻¹ *
    (j * markedWalk (fun k => μ k) A p (m + 1) {-(j : ℤ)})
  have hs : Function.support f ⊆ Set.range (fun k : ℕ => k + (m + 1)) := by
    intro p hp
    have hle : m + 1 ≤ p := by
      by_contra h
      apply hp
      simp [f, markedWalk_eq_zero_of_lt (fun k => μ k) A (by omega : p < m + 1)]
    exact ⟨p - (m + 1), Nat.sub_add_cancel hle⟩
  have he := (show Function.Injective (fun k : ℕ => k + (m + 1)) from
    fun _ _ h => Nat.add_right_cancel h).tsum_eq hs
  change (∑' p, f p) = _
  rw [← he, blockLaw_walk _ _ m, Measure.sum_apply _ (measurableSet_singleton _)]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f]
  rw [markedWalk_binomial]
  simp only [Nat.add_sub_cancel, Measure.smul_apply, smul_eq_mul]
  let W : ℝ≥0∞ := (((intWalk (markedStep (fun k => μ k) A) (m + 1)).conv
    (intWalk (unmarkedStep (fun k => μ k) A) k)) {-(j : ℤ)})
  change ((k + (m + 1) : ℕ) : ℝ≥0∞)⁻¹ *
      (j * (((k + (m + 1)).choose (m + 1) : ℝ≥0∞) * W)) =
    (j : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (((k + m).choose m : ℝ≥0∞) * W)
  calc
    ((k + (m + 1) : ℕ) : ℝ≥0∞)⁻¹ *
        (j * (((k + (m + 1)).choose (m + 1) : ℝ≥0∞) * W)) =
      j * ((((k + (m + 1) : ℕ) : ℝ≥0∞)⁻¹ *
        ((k + (m + 1)).choose (m + 1) : ℝ≥0∞)) * W) := by ac_rfl
    _ = j * ((((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((k + m).choose m : ℝ≥0∞)) * W) := by
      rw [show k + (m + 1) = k + m + 1 by omega, choose_weight]
    _ = (j : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        (((k + m).choose m : ℝ≥0∞) * W) := by ac_rfl
private theorem treeACount_pos_of_zero_mem (A : Set ℕ) (hA : 0 ∈ A) (t : PlaneTree) :
    1 ≤ treeACount A t := by
  by_contra hn
  have hz : treeACount A t = 0 := by omega
  have hnone : ∀ d ∈ t.degrees, d ∉ A := by
    intro d hd hdA
    have hpos : 0 < t.degrees.countP (fun k => decide (k ∈ A)) :=
      List.countP_pos_iff.mpr ⟨d, hd, by simpa using hdA⟩
    change t.degrees.countP (fun k => decide (k ∈ A)) = 0 at hz
    omega
  have hzero : 0 ∉ t.degrees := fun h => hnone 0 h hA
  have hsum := List.length_le_sum_of_one_le t.degrees (fun i hi => by
    have hne : i ≠ 0 := fun h => hzero (h ▸ hi)
    omega)
  rw [PlaneTree.length_degrees] at hsum
  have h := t.sum_degrees_add_one
  omega
/-- **The exact lattice vanishing for forests.** -/
theorem zetaA_forest_eq_zero_of_not_dvd {μ : PMF ℕ} (hc : IsCritical μ)
    (hne : μ 1 ≠ 1) (A : Set ℕ)
    {j n : ℕ} (hj : 1 ≤ j) (hn : ¬ ((arithFactor μ A : ℤ) ∣ (n : ℤ) - j)) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
        {F | ∑ i, zetaA A (F i) = (n : ℕ∞)} = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · by_cases hA : 0 ∈ A
    · rw [pi_bienaymeLaw_zetaA_eq_tsum hc hne A j 0]
      apply ENNReal.tsum_eq_zero.mpr
      intro p
      rw [forestAWeight_eq_tsum_fin]
      apply ENNReal.tsum_eq_zero.mpr
      intro ts
      have hm : ∑ i, treeACount A (ts i) ≠ 0 := by
        intro hm
        have hi : treeACount A (ts ⟨0, by omega⟩) = 0 :=
          Finset.sum_eq_zero_iff.mp hm ⟨0, by omega⟩ (Finset.mem_univ _)
        have hp := treeACount_pos_of_zero_mem A hA (ts ⟨0, by omega⟩)
        omega
      simp [hm]
    · have hzero := hc.apply_zero_ne_zero hne
      have hd := GeneralA.Arithmetic.arithFactor_dvd hc hne (A := A)
        (s := (-1 : ℤ)) ⟨0, hzero, Or.inr ⟨hA, by simp⟩⟩
      have hd1 : (arithFactor μ A : ℤ) ∣ (1 : ℤ) := by
        simpa using dvd_neg.mp (by simpa using hd)
      have he : arithFactor μ A = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd1)
      exfalso
      apply hn
      simp [he]
  · rw [pi_bienaymeLaw_zetaA_eq_tsum hc hne A j n]
    apply ENNReal.tsum_eq_zero.mpr
    intro p
    rw [forestAWeight_eq_tsum_fin]
    apply ENNReal.tsum_eq_zero.mpr
    intro ts
    by_cases hcond : (∑ i, (ts i).size = p) ∧ (∑ i, treeACount A (ts i) = n)
    · rw [ite_eq_left hcond]
      by_contra hw
      have hwi : ∀ i, PlaneTree.weight (fun k => μ k) (ts i) ≠ 0 := by
        intro i
        exact (Finset.prod_ne_zero_iff.mp hw) i (Finset.mem_univ i)
      have hd : (arithFactor μ A : ℤ) ∣
          ∑ i, ((treeACount A (ts i) : ℤ) - 1) := by
        apply Finset.dvd_sum
        intro i hi
        exact arithFactor_dvd_treeACount_sub_one A hc hne (ts i) (hwi i)
      have heq : (∑ i, ((treeACount A (ts i) : ℤ) - 1)) = (n : ℤ) - j := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hcond.2]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hn (heq ▸ hd)
    · simp [hcond]
end BGW.StableTrees.LeafConditioning.GeneralAInf.Forest
end
