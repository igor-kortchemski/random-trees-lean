/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.CauchyMarkedSum
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxMarked

/-!
# A uniform mixture limit for marked sums of index `p > 1`

Implementation helpers for the subcritical fixed-start AHZ asymptotic: the mixture limit of
[AidekonHuZindy2013], Lemma 16(ii), holds simultaneously over a family of finite
configuration laws. For marks with `t^p P(Γ > t) → a`, `p > 1`, the Bonferroni and one-big-mark
bounds of `SubcriticalFixedStartAHZAuxMarked` give `t^p P(Σ_i y_i Γ_i > t) → a Σ_i y_i^p`
uniformly over configurations with unit weights and total weight at most `M`, since such a
configuration has at most `M` nonzero weights, each in `[1, M]`. Phase 1's domination
`t^p P(Σ_i y_i Γ_i > t) ≤ ((1 + K/(p-1)) Σ_i y_i)^p` controls the large configurations. Hence, for
laws `ν_j` with unit weights, `E_{ν_j} Σ_i y_i ≤ σ_j` and `(Σ_i y_i)^p` uniformly integrable
relative to `σ_j`, eventually in `t`, `|t^p ∫ P(Σ_i y_i Γ_i > t) dν_j - a ∫ Σ_i y_i^p dν_j| ≤ ε σ_j`
for all `j`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.Probability.OneLargeJump

variable {ι : Type*}

/-! ## The bounds for one configuration -/

open scoped Classical in
/-- The Bonferroni lower bound for one finitely supported configuration (copied from the proof
of `tendsto_fixed` in `SubcriticalFixedStartAHZAuxMarked`). -/
private theorem markTail_lower (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {y : ι → ℝ} (hfin : (Function.support y).Finite) (hy : ∀ i, 0 ≤ y i) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ hfin.toFinset, γ.real (Ioi (t / y i)) -
      ∑ i ∈ hfin.toFinset, ∑ j ∈ hfin.toFinset.erase i,
        γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j)) ≤ weightedMarkTail γ y t := by
  classical
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set S := hfin.toFinset with hS
  have hyS (i : ι) (hi : i ∈ S) : 0 < y i :=
    lt_of_le_of_ne (hy i) (Ne.symm ((Set.Finite.mem_toFinset hfin).mp hi))
  have hW (t : ℝ) (ht : 0 ≤ t) : weightedMarkTail γ y t =
      μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0} := weightedMarkTail_eq γ hfin hy ht
  have hZm (i : ι) : Measurable fun g : ι → ℝ => y i * max (g i) 0 :=
    measurable_const.mul ((measurable_pi_apply i).max measurable_const)
  have hZ0 (i : ι) (g : ι → ℝ) : 0 ≤ y i * max (g i) 0 := mul_nonneg (hy i) (le_max_right _ _)
  rw [hW t ht.le]
  set A : ι → Set (ι → ℝ) := fun i => {g | t < y i * max (g i) 0} with hA
  have hAm (i : ι) : MeasurableSet (A i) := measurableSet_lt measurable_const (hZm i)
  set B : ι → Set (ι → ℝ) := fun i => A i \ ⋃ j ∈ S.erase i, A j with hB
  have hBm (i : ι) : MeasurableSet (B i) :=
    (hAm i).diff (Finset.measurableSet_biUnion _ fun j _ => hAm j)
  have hBdisj : (↑S : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    refine Set.disjoint_left.mpr fun g hgi hgj => ?_
    exact hgj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, hi⟩, hgi.1⟩)
  have hBsub : (⋃ i ∈ S, B i) ⊆ {g | t < ∑ i ∈ S, y i * max (g i) 0} := by
    intro g hg
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp hg
    have hgA : t < y i * max (g i) 0 := hgi.1
    exact lt_of_lt_of_le hgA (Finset.single_le_sum (f := fun i => y i * max (g i) 0)
      (fun j _ => hZ0 j g) hi)
  have hAi (i : ι) : μ.real (A i) ≤ μ.real (B i) + ∑ j ∈ S.erase i, μ.real (A i ∩ A j) := by
    have hsub : A i ⊆ B i ∪ ⋃ j ∈ S.erase i, (A i ∩ A j) := by
      intro g hg
      by_cases h : g ∈ ⋃ j ∈ S.erase i, A j
      · right
        obtain ⟨j, hj, hgj⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_iUnion₂.mpr ⟨j, hj, hg, hgj⟩
      · left
        exact ⟨hg, h⟩
    calc μ.real (A i) ≤ μ.real (B i ∪ ⋃ j ∈ S.erase i, (A i ∩ A j)) := measureReal_mono hsub
      _ ≤ μ.real (B i) + μ.real (⋃ j ∈ S.erase i, (A i ∩ A j)) := measureReal_union_le _ _
      _ ≤ μ.real (B i) + ∑ j ∈ S.erase i, μ.real (A i ∩ A j) :=
          add_le_add le_rfl (measureReal_biUnion_finset_le _ _)
  calc ∑ i ∈ S, γ.real (Ioi (t / y i)) -
        ∑ i ∈ S, ∑ j ∈ S.erase i, γ.real (Ioi (t / y i)) * γ.real (Ioi (t / y j))
      = ∑ i ∈ S, μ.real (A i) - ∑ i ∈ S, ∑ j ∈ S.erase i, μ.real (A i ∩ A j) := by
        congr 1
        · exact Finset.sum_congr rfl fun i hi => (measureReal_single γ (hyS i hi) ht.le).symm
        · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
            (measureReal_pair γ (Finset.ne_of_mem_erase hj).symm (hyS i hi)
              (hyS j (Finset.mem_of_mem_erase hj)) ht.le ht.le).symm
    _ ≤ ∑ i ∈ S, μ.real (B i) := by
        have := Finset.sum_le_sum fun i (_ : i ∈ S) => hAi i
        rw [Finset.sum_add_distrib] at this
        linarith
    _ = μ.real (⋃ i ∈ S, B i) := (measureReal_biUnion_finset hBdisj fun i _ => hBm i).symm
    _ ≤ μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0} := measureReal_mono hBsub

open scoped Classical in
/-- The one-big-mark upper bound for one finitely supported configuration (copied from the proof
of `tendsto_fixed` in `SubcriticalFixedStartAHZAuxMarked`). -/
private theorem markTail_upper (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {y : ι → ℝ} (hfin : (Function.support y).Finite) (hy : ∀ i, 0 ≤ y i)
    (hSpos : 0 < hfin.toFinset.card) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (t : ℝ) (ht : 0 < t) :
    weightedMarkTail γ y t ≤ ∑ i ∈ hfin.toFinset, γ.real (Ioi ((1 - ε) * t / y i)) +
      ∑ i ∈ hfin.toFinset, ∑ j ∈ hfin.toFinset.erase i,
        γ.real (Ioi (ε / hfin.toFinset.card * t / y i)) *
          γ.real (Ioi (ε / hfin.toFinset.card * t / y j)) := by
  classical
  set μ := Measure.infinitePi fun _ : ι => γ with hμ
  set S := hfin.toFinset with hS
  have hyS (i : ι) (hi : i ∈ S) : 0 < y i :=
    lt_of_le_of_ne (hy i) (Ne.symm ((Set.Finite.mem_toFinset hfin).mp hi))
  have hW (t : ℝ) (ht : 0 ≤ t) : weightedMarkTail γ y t =
      μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0} := weightedMarkTail_eq γ hfin hy ht
  rw [hW t ht.le]
  have hn0 : (0 : ℝ) < S.card := by exact_mod_cast hSpos
  set A' : ι → Set (ι → ℝ) := fun i => {g | (1 - ε) * t < y i * max (g i) 0} with hA'
  set A'' : ι → Set (ι → ℝ) := fun i => {g | ε / S.card * t < y i * max (g i) 0} with hA''
  have hsub : {g | t < ∑ i ∈ S, y i * max (g i) 0} ⊆
      (⋃ i ∈ S, A' i) ∪ ⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j) := by
    intro g hg
    by_contra hcon
    have h1 : ∀ i ∈ S, y i * max (g i) 0 ≤ (1 - ε) * t := fun i hi =>
      not_lt.mp fun h => hcon (Or.inl (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩))
    have h2 : ∀ i ∈ S, ∀ j ∈ S.erase i,
        ¬ (ε / S.card * t < y i * max (g i) 0 ∧ ε / S.card * t < y j * max (g j) 0) :=
      fun i hi j hj h => hcon (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi,
        Set.mem_iUnion₂.mpr ⟨j, hj, h⟩⟩))
    have hgt : t < ∑ i ∈ S, y i * max (g i) 0 := hg
    have hεt : 0 < ε * t := mul_pos hε0 ht
    by_cases hex : ∃ i₀ ∈ S, ε / S.card * t < y i₀ * max (g i₀) 0
    · obtain ⟨i₀, hi₀, hbig⟩ := hex
      have hrest : ∀ j ∈ S.erase i₀, y j * max (g j) 0 ≤ ε / S.card * t := fun j hj =>
        not_lt.mp fun h => h2 i₀ hi₀ j hj ⟨hbig, h⟩
      have hsplit := Finset.add_sum_erase S (fun i => y i * max (g i) 0) hi₀
      have hcard : ((S.erase i₀).card : ℝ) = S.card - 1 := by
        rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
      have hle : ∑ j ∈ S.erase i₀, y j * max (g j) 0 ≤ (S.card - 1) * (ε / S.card * t) := by
        calc ∑ j ∈ S.erase i₀, y j * max (g j) 0 ≤ ∑ _j ∈ S.erase i₀, ε / S.card * t :=
              Finset.sum_le_sum hrest
          _ = (S.card - 1) * (ε / S.card * t) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have e1 : (S.card : ℝ) * (ε / S.card * t) = ε * t := by field_simp
      have hlt : ((S.card : ℝ) - 1) * (ε / S.card * t) < ε * t := by
        have h3 : 0 < ε / S.card * t := mul_pos (div_pos hε0 hn0) ht
        nlinarith [e1]
      have := h1 i₀ hi₀
      linarith
    · simp only [not_exists, not_and, not_lt] at hex
      have hle : ∑ i ∈ S, y i * max (g i) 0 ≤ S.card * (ε / S.card * t) := by
        calc ∑ i ∈ S, y i * max (g i) 0 ≤ ∑ _i ∈ S, ε / S.card * t := Finset.sum_le_sum hex
          _ = S.card * (ε / S.card * t) := by rw [Finset.sum_const, nsmul_eq_mul]
      have e : (S.card : ℝ) * (ε / S.card * t) = ε * t := by field_simp
      rw [e] at hle
      nlinarith [mul_pos (sub_pos.mpr hε1) ht]
  calc μ.real {g | t < ∑ i ∈ S, y i * max (g i) 0}
      ≤ μ.real ((⋃ i ∈ S, A' i) ∪ ⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j)) :=
        measureReal_mono hsub
    _ ≤ μ.real (⋃ i ∈ S, A' i) + μ.real (⋃ i ∈ S, ⋃ j ∈ S.erase i, (A'' i ∩ A'' j)) :=
        measureReal_union_le _ _
    _ ≤ ∑ i ∈ S, μ.real (A' i) + ∑ i ∈ S, ∑ j ∈ S.erase i, μ.real (A'' i ∩ A'' j) := by
        refine add_le_add (measureReal_biUnion_finset_le _ _) ?_
        exact (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _)
    _ = _ := by
        have hc1 : 0 ≤ (1 - ε) * t := mul_nonneg (by linarith) ht.le
        have hc2 : 0 ≤ ε / S.card * t := mul_nonneg (div_nonneg hε0.le hn0.le) ht.le
        congr 1
        · exact Finset.sum_congr rfl fun i hi => measureReal_single γ (hyS i hi) hc1
        · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
            measureReal_pair γ (Finset.ne_of_mem_erase hj).symm (hyS i hi)
              (hyS j (Finset.mem_of_mem_erase hj)) hc2 hc2

/-! ## Uniformity over bounded configurations -/

private theorem rpow_split {p t c y : ℝ} (ht : 0 < t) (hc : 0 < c) (hy : 0 < y) :
    t ^ p = (y / c) ^ p * (c * t / y) ^ p := by
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

private theorem rpow_neg_split {p t c y : ℝ} (ht : 0 < t) (hc : 0 < c) (hy : 0 < y) :
    (c * t / y) ^ (-p) = (y / c) ^ p * t ^ (-p) := by
  have h := rpow_split (p := p) ht hc hy
  have h1 : 0 < (c * t / y) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (y / c) ^ p := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), Real.rpow_neg ht.le, h]
  field_simp

private theorem unitWeights_facts {y : ι → ℝ} (hyw : UnitWeights y) {M : ℝ}
    (hyM : ∑' i, y i ≤ M) {p : ℝ} (hp0 : 0 < p) :
    (∀ i, 0 ≤ y i) ∧ (∀ i ∈ hyw.1.toFinset, 1 ≤ y i ∧ y i ≤ M) ∧
      ((hyw.1.toFinset.card : ℝ) ≤ M) ∧
      ∑' i, y i ^ p = ∑ i ∈ hyw.1.toFinset, y i ^ p ∧
      ∑' i, y i = ∑ i ∈ hyw.1.toFinset, y i := by
  classical
  set S := hyw.1.toFinset
  have hy0 : ∀ i, 0 ≤ y i := fun i => by
    by_cases h : y i = 0
    · rw [h]
    · exact zero_le_one.trans (hyw.2 i h)
  have hzero (i : ι) (hi : i ∉ S) : y i = 0 := by
    by_contra h
    exact hi ((Set.Finite.mem_toFinset hyw.1).mpr h)
  have hsum : ∑' i, y i = ∑ i ∈ S, y i := tsum_eq_sum fun i hi => hzero i hi
  have hsump : ∑' i, y i ^ p = ∑ i ∈ S, y i ^ p :=
    tsum_eq_sum fun i hi => by rw [hzero i hi, Real.zero_rpow hp0.ne']
  have hone (i : ι) (hi : i ∈ S) : 1 ≤ y i :=
    hyw.2 i ((Set.Finite.mem_toFinset hyw.1).mp hi)
  refine ⟨hy0, fun i hi => ⟨hone i hi, ?_⟩, ?_, hsump, hsum⟩
  · calc y i ≤ ∑ j ∈ S, y j := Finset.single_le_sum (fun j _ => hy0 j) hi
      _ = ∑' j, y j := hsum.symm
      _ ≤ M := hyM
  · calc (S.card : ℝ) = ∑ _i ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ S, y i := Finset.sum_le_sum fun i hi => hone i hi
      _ = ∑' i, y i := hsum.symm
      _ ≤ M := hyM

private theorem sum_erase_mul_le {S : Finset ι} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) [DecidableEq ι] :
    ∑ i ∈ S, ∑ j ∈ S.erase i, f i * f j ≤ (∑ i ∈ S, f i) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun j _ _ => mul_nonneg (hf i) (hf j)

/-- The two-sided bound for one unit-weight configuration of total weight at most `M`. -/
private theorem markTail_two_sided (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {p a K U M ε₀ η : ℝ} (hp0 : 0 < p) (hK : 0 < K)
    (hKF : ∀ u : ℝ, 0 < u → γ.real (Ioi u) ≤ K * u ^ (-p))
    (hU : ∀ u, U ≤ u → |u ^ p * γ.real (Ioi u) - a| ≤ ε₀) (hM : 1 ≤ M) (hη0 : 0 < η)
    (hη1 : η < 1) {t : ℝ} (ht : 0 < t) (htU : U * M ≤ (1 - η) * t) {y : ι → ℝ}
    (hyw : UnitWeights y) (hyM : ∑' i, y i ≤ M) :
    a * ∑' i, y i ^ p - ε₀ * ∑' i, y i ^ p - K ^ 2 * (∑' i, y i ^ p) ^ 2 * t ^ (-p) ≤
        t ^ p * weightedMarkTail γ y t ∧
      t ^ p * weightedMarkTail γ y t ≤ (1 - η) ^ (-p) * (a + ε₀) * ∑' i, y i ^ p +
        K ^ 2 * (M / η) ^ (2 * p) * (∑' i, y i ^ p) ^ 2 * t ^ (-p) := by
  classical
  obtain ⟨hy0, hS, hcard, hsump, -⟩ := unitWeights_facts hyw hyM hp0
  set S := hyw.1.toFinset with hSdef
  set P := ∑' i, y i ^ p with hP
  have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
  have htn : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht _
  have hyS (i : ι) (hi : i ∈ S) : 0 < y i := zero_lt_one.trans_le (hS i hi).1
  have hUle (i : ι) (hi : i ∈ S) (c : ℝ) (hc : 1 - η ≤ c) : U ≤ c * t / y i := by
    have hyi := hS i hi
    rw [le_div_iff₀ (hyS i hi)]
    rcases le_total 0 U with hU0 | hU0
    · nlinarith [mul_le_mul_of_nonneg_left hyi.2 hU0]
    · nlinarith
  have hsingle (i : ι) (hi : i ∈ S) (c : ℝ) (hc0 : 0 < c) (hc : 1 - η ≤ c) :
      |t ^ p * γ.real (Ioi (c * t / y i)) - (y i / c) ^ p * a| ≤ (y i / c) ^ p * ε₀ := by
    have h := hU _ (hUle i hi c hc)
    have hyc : 0 < (y i / c) ^ p := Real.rpow_pos_of_pos (div_pos (hyS i hi) hc0) _
    rw [rpow_split (p := p) ht hc0 (hyS i hi), mul_assoc, ← mul_sub, abs_mul,
      abs_of_pos hyc]
    exact mul_le_mul_of_nonneg_left h hyc.le
  have hpair (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (c : ℝ) (hc0 : 0 < c) :
      t ^ p * (γ.real (Ioi (c * t / y i)) * γ.real (Ioi (c * t / y j))) ≤
        K ^ 2 * (y i / c) ^ p * (y j / c) ^ p * t ^ (-p) := by
    have h1 := hKF _ (div_pos (mul_pos hc0 ht) (hyS i hi))
    have h2 := hKF _ (div_pos (mul_pos hc0 ht) (hyS j hj))
    rw [rpow_neg_split ht hc0 (hyS i hi)] at h1
    rw [rpow_neg_split ht hc0 (hyS j hj)] at h2
    have hq1 : 0 ≤ γ.real (Ioi (c * t / y i)) := measureReal_nonneg
    have hq2 : 0 ≤ γ.real (Ioi (c * t / y j)) := measureReal_nonneg
    have htt : t ^ p * (t ^ (-p) * t ^ (-p)) = t ^ (-p) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring
    have hKX : 0 ≤ K * ((y i / c) ^ p * t ^ (-p)) := mul_nonneg hK.le
      (mul_nonneg (Real.rpow_nonneg (div_nonneg (hyS i hi).le hc0.le) _) htn.le)
    calc t ^ p * (γ.real (Ioi (c * t / y i)) * γ.real (Ioi (c * t / y j))) ≤
          t ^ p * ((K * ((y i / c) ^ p * t ^ (-p))) * (K * ((y j / c) ^ p * t ^ (-p)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hq2 hKX) htp.le
      _ = K ^ 2 * (y i / c) ^ p * (y j / c) ^ p * (t ^ p * (t ^ (-p) * t ^ (-p))) := by ring
      _ = _ := by rw [htt]
  constructor
  · -- the lower bound
    have hlow := markTail_lower γ hyw.1 hy0 ht
    rw [← hSdef] at hlow
    have h1 : (a - ε₀) * P ≤ ∑ i ∈ S, t ^ p * γ.real (Ioi (t / y i)) := by
      rw [hsump, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := hsingle i hi 1 one_pos (by linarith)
      simp only [div_one, one_mul] at h
      have := (abs_le.mp h).1
      nlinarith [Real.rpow_nonneg (hy0 i) p]
    have h2 : ∑ i ∈ S, ∑ j ∈ S.erase i, t ^ p * (γ.real (Ioi (t / y i)) *
        γ.real (Ioi (t / y j))) ≤ K ^ 2 * P ^ 2 * t ^ (-p) := by
      calc _ ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, K ^ 2 * t ^ (-p) * (y i ^ p * y j ^ p) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            have h := hpair i j hi (Finset.mem_of_mem_erase hj) 1 one_pos
            simp only [div_one, one_mul] at h
            linarith
        _ = K ^ 2 * t ^ (-p) * ∑ i ∈ S, ∑ j ∈ S.erase i, y i ^ p * y j ^ p := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ ≤ K ^ 2 * t ^ (-p) * (∑ i ∈ S, y i ^ p) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_erase_mul_le fun i => Real.rpow_nonneg (hy0 i) p)
              (by positivity)
        _ = K ^ 2 * P ^ 2 * t ^ (-p) := by rw [hsump]; ring
    have h3 := mul_le_mul_of_nonneg_left hlow htp.le
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum] at h3
    have h4 : ∑ i ∈ S, t ^ p * ∑ j ∈ S.erase i, γ.real (Ioi (t / y i)) *
        γ.real (Ioi (t / y j)) = ∑ i ∈ S, ∑ j ∈ S.erase i, t ^ p * (γ.real (Ioi (t / y i)) *
          γ.real (Ioi (t / y j))) :=
      Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [h4] at h3
    have e : (a - ε₀) * P = a * P - ε₀ * P := by ring
    linarith
  · -- the upper bound
    rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      have hP0 : P = 0 := by rw [hsump, hSe, Finset.sum_empty]
      have hW0 : weightedMarkTail γ y t = 0 := by
        rw [weightedMarkTail_eq γ hyw.1 hy0 ht.le, ← hSdef, hSe]
        simp only [Finset.sum_empty]
        have : {g : ι → ℝ | t < 0} = ∅ := by
          ext g
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
          exact ht.le
        rw [this, measureReal_empty]
      rw [hW0, hP0]
      simp
    have hup := markTail_upper γ hyw.1 hy0 hSpos η hη0 hη1 t ht
    rw [← hSdef] at hup
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast hSpos
    have hc0 : 0 < η / S.card := div_pos hη0 hn0
    have h1 : ∑ i ∈ S, t ^ p * γ.real (Ioi ((1 - η) * t / y i)) ≤
        (1 - η) ^ (-p) * (a + ε₀) * P := by
      rw [hsump, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := hsingle i hi (1 - η) (by linarith) le_rfl
      have := (abs_le.mp h).2
      have hdiv : (y i / (1 - η)) ^ p = (1 - η) ^ (-p) * y i ^ p := by
        rw [Real.div_rpow (hy0 i) (by linarith), Real.rpow_neg (by linarith)]
        ring
      rw [hdiv] at this
      linarith
    have h2 : ∑ i ∈ S, ∑ j ∈ S.erase i, t ^ p * (γ.real (Ioi (η / S.card * t / y i)) *
        γ.real (Ioi (η / S.card * t / y j))) ≤ K ^ 2 * (M / η) ^ (2 * p) * P ^ 2 * t ^ (-p) := by
      have hcM : ∀ i, 0 ≤ y i → (y i / (η / S.card)) ^ p ≤ (M / η) ^ p * y i ^ p := by
        intro i hi0
        have hrw : y i / (η / S.card) = (S.card / η) * y i := by field_simp
        rw [hrw, Real.mul_rpow (by positivity) hi0]
        gcongr
      calc _ ≤ ∑ i ∈ S, ∑ j ∈ S.erase i,
            K ^ 2 * (M / η) ^ (2 * p) * t ^ (-p) * (y i ^ p * y j ^ p) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
            have h := hpair i j hi (Finset.mem_of_mem_erase hj) (η / S.card) hc0
            have hi' := hcM i (hy0 i)
            have hj' := hcM j (hy0 j)
            have hM2 : (M / η) ^ (2 * p) = (M / η) ^ p * (M / η) ^ p := by
              rw [← Real.rpow_add (div_pos (by linarith) hη0)]
              ring_nf
            rw [hM2]
            calc t ^ p * (γ.real (Ioi (η / S.card * t / y i)) *
                  γ.real (Ioi (η / S.card * t / y j))) ≤
                K ^ 2 * (y i / (η / S.card)) ^ p * (y j / (η / S.card)) ^ p * t ^ (-p) := h
              _ ≤ K ^ 2 * ((M / η) ^ p * y i ^ p) * ((M / η) ^ p * y j ^ p) * t ^ (-p) := by
                  have hA0 : 0 ≤ (y j / (η / S.card)) ^ p :=
                    Real.rpow_nonneg (div_nonneg (hy0 j) hc0.le) _
                  have hB0 : 0 ≤ K ^ 2 * ((M / η) ^ p * y i ^ p) :=
                    mul_nonneg (sq_nonneg K) (mul_nonneg (Real.rpow_nonneg
                      (div_nonneg (by linarith) hη0.le) _) (Real.rpow_nonneg (hy0 i) _))
                  exact mul_le_mul_of_nonneg_right (mul_le_mul
                    (mul_le_mul_of_nonneg_left hi' (sq_nonneg K)) hj' hA0 hB0) htn.le
              _ = _ := by ring
        _ = K ^ 2 * (M / η) ^ (2 * p) * t ^ (-p) *
            ∑ i ∈ S, ∑ j ∈ S.erase i, y i ^ p * y j ^ p := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ ≤ K ^ 2 * (M / η) ^ (2 * p) * t ^ (-p) * (∑ i ∈ S, y i ^ p) ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_erase_mul_le fun i => Real.rpow_nonneg (hy0 i) p)
              (mul_nonneg (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg
                (div_nonneg (by linarith) hη0.le) _)) htn.le)
        _ = K ^ 2 * (M / η) ^ (2 * p) * P ^ 2 * t ^ (-p) := by rw [hsump]; ring
    have h3 := mul_le_mul_of_nonneg_left hup htp.le
    rw [mul_add, Finset.mul_sum, Finset.mul_sum] at h3
    have h4 : ∑ i ∈ S, t ^ p * ∑ j ∈ S.erase i, γ.real (Ioi (η / S.card * t / y i)) *
        γ.real (Ioi (η / S.card * t / y j)) = ∑ i ∈ S, ∑ j ∈ S.erase i,
          t ^ p * (γ.real (Ioi (η / S.card * t / y i)) * γ.real (Ioi (η / S.card * t / y j))) :=
      Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [h4] at h3
    linarith

/-- The total `p`-th power weight of a unit-weight configuration of total weight at most `M` is at
most `M ^ (p + 1)`. -/
private theorem sum_rpow_le_of_unitWeights {y : ι → ℝ} (hyw : UnitWeights y)
    {M p : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p) (hyM : ∑' i, y i ≤ M) :
    ∑' i, y i ^ p ≤ M ^ (p + 1) := by
  classical
  obtain ⟨hy0, hS, hcard, hsump, -⟩ := unitWeights_facts hyw hyM hp0
  rw [hsump]
  calc ∑ i ∈ hyw.1.toFinset, y i ^ p ≤ ∑ _i ∈ hyw.1.toFinset, M ^ p :=
        Finset.sum_le_sum fun i hi => Real.rpow_le_rpow (hy0 i) (hS i hi).2 hp0.le
    _ = hyw.1.toFinset.card * M ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * M ^ p := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by linarith) _)
    _ = M ^ (p + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]

/-- Uniformly over unit-weight configurations of total weight at most `M`,
`t^p P(Σ_i y_i Γ_i > t) → a Σ_i y_i^p`. -/
private theorem uniform_markTail (γ : Measure ℝ) [IsProbabilityMeasure γ]
    {p a : ℝ} (hp : 1 < p) (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a))
    {M : ℝ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ y : ι → ℝ, UnitWeights y → ∑' i, y i ≤ M →
      |t ^ p * weightedMarkTail γ y t - a * ∑' i, y i ^ p| ≤ ε := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKF⟩ := exists_tail_bound hp0 htail
  have ha0 : 0 ≤ a := ge_of_tendsto htail ((eventually_ge_atTop 0).mono fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht _) measureReal_nonneg)
  set B := M ^ (p + 1) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  -- the parameter `η`
  have hcont : ContinuousAt (fun η : ℝ => (1 - η) ^ (-p)) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by norm_num))
  have hκ : 0 < min 1 (ε / (3 * (a + 1) * B)) := lt_min one_pos (by positivity)
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), |(1 - η) ^ (-p) - 1| < min 1 (ε / (3 * (a + 1) * B)) ∧
      η < 1 / 2 := by
    refine Filter.Eventually.and ?_ (eventually_lt_nhds (by norm_num))
    have := hcont.eventually (Metric.ball_mem_nhds _ hκ)
    simp only [sub_zero, Real.one_rpow] at this
    filter_upwards [this] with η hη
    rwa [Real.dist_eq] at hη
  obtain ⟨η, ⟨hηκ, hη2⟩, hη0⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (a := (0 : ℝ))
      (s := Set.Ioi 0))).exists
  have hη0' : 0 < η := hη0
  have hβ2 : (1 - η) ^ (-p) ≤ 2 := by
    have := (abs_lt.mp hηκ).2
    linarith [min_le_left 1 (ε / (3 * (a + 1) * B))]
  have hβa : ((1 - η) ^ (-p) - 1) * a * B ≤ ε / 3 := by
    have h1 := (abs_lt.mp hηκ).2
    have h2 : (1 - η) ^ (-p) - 1 ≤ ε / (3 * (a + 1) * B) := by
      linarith [min_le_right 1 (ε / (3 * (a + 1) * B))]
    have h3 : 0 ≤ (1 - η) ^ (-p) - 1 := by
      have : 1 ≤ (1 - η) ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
        (by linarith) (by linarith)
      linarith
    calc ((1 - η) ^ (-p) - 1) * a * B ≤ ε / (3 * (a + 1) * B) * a * B := by gcongr
      _ = ε / 3 * (a / (a + 1)) := by field_simp
      _ ≤ ε / 3 := by
          have : a / (a + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          nlinarith
  -- the parameter `ε₀`
  set ε₀ := ε / (9 * B) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u, U ≤ u → |u ^ p * γ.real (Ioi u) - a| ≤ ε₀ := by
    obtain ⟨U, hU⟩ := eventually_atTop.mp (htail.eventually (Metric.closedBall_mem_nhds a hε₀0))
    exact ⟨U, fun u hu => by simpa [Real.dist_eq] using hU u hu⟩
  -- the threshold
  set C₂ := K ^ 2 * (M / η) ^ (2 * p) * B ^ 2 + K ^ 2 * B ^ 2 with hC₂
  have hC₂0 : 0 ≤ C₂ := add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K)
    (Real.rpow_nonneg (div_nonneg (by linarith) hη0'.le) _)) (sq_nonneg B))
    (mul_nonneg (sq_nonneg K) (sq_nonneg B))
  have hneg := (tendsto_rpow_neg_atTop hp0).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / (3 * (C₂ + 1)) by positivity))
  filter_upwards [hneg, eventually_ge_atTop (U * M / (1 - η)), eventually_gt_atTop 0]
    with t htn htU ht y hyw hyM
  have htU' : U * M ≤ (1 - η) * t := by
    rw [div_le_iff₀ (by linarith)] at htU
    linarith
  obtain ⟨hlow, hup⟩ := markTail_two_sided γ hp0 hK hKF hU hM hη0' (by linarith) ht htU' hyw hyM
  have hP0 : 0 ≤ ∑' i, y i ^ p := tsum_nonneg fun i => Real.rpow_nonneg
    ((unitWeights_facts hyw hyM hp0).1 i) p
  have hPB : ∑' i, y i ^ p ≤ B := sum_rpow_le_of_unitWeights hyw hM hp0 hyM
  have hP2 : (∑' i, y i ^ p) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hP0 hPB 2
  have htn0 : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht _
  have hCt : C₂ * t ^ (-p) ≤ ε / 3 := by
    have : C₂ * t ^ (-p) ≤ (C₂ + 1) * (ε / (3 * (C₂ + 1))) := by
      nlinarith
    calc C₂ * t ^ (-p) ≤ (C₂ + 1) * (ε / (3 * (C₂ + 1))) := this
      _ = ε / 3 := by field_simp
  have hK1 : K ^ 2 * (∑' i, y i ^ p) ^ 2 * t ^ (-p) ≤ K ^ 2 * B ^ 2 * t ^ (-p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (sq_nonneg K)) htn0.le
  have hK2 : K ^ 2 * (M / η) ^ (2 * p) * (∑' i, y i ^ p) ^ 2 * t ^ (-p) ≤
      K ^ 2 * (M / η) ^ (2 * p) * B ^ 2 * t ^ (-p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (mul_nonneg (sq_nonneg K)
      (Real.rpow_nonneg (div_nonneg (by linarith) hη0'.le) _))) htn0.le
  have hCsplit : C₂ * t ^ (-p) = K ^ 2 * (M / η) ^ (2 * p) * B ^ 2 * t ^ (-p) +
      K ^ 2 * B ^ 2 * t ^ (-p) := by rw [hC₂]; ring
  have hεB : ε₀ * B = ε / 9 := by rw [hε₀]; field_simp
  have hβ1 : 0 ≤ (1 - η) ^ (-p) := Real.rpow_nonneg (by linarith) _
  have hKB0 : 0 ≤ K ^ 2 * B ^ 2 * t ^ (-p) := mul_nonneg (by positivity) htn0.le
  have hKMB0 : 0 ≤ K ^ 2 * (M / η) ^ (2 * p) * B ^ 2 * t ^ (-p) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg K) (Real.rpow_nonneg
      (div_nonneg (by linarith) hη0'.le) _)) (sq_nonneg B)) htn0.le
  have hε₀P : ε₀ * ∑' i, y i ^ p ≤ ε₀ * B := mul_le_mul_of_nonneg_left hPB hε₀0.le
  rw [abs_le]
  constructor
  · linarith
  · have hmid : (1 - η) ^ (-p) * (a + ε₀) * ∑' i, y i ^ p ≤
        a * ∑' i, y i ^ p + ((1 - η) ^ (-p) - 1) * a * B + 2 * (ε₀ * B) := by
      have e1 : (1 - η) ^ (-p) * (a + ε₀) * ∑' i, y i ^ p = a * ∑' i, y i ^ p +
          ((1 - η) ^ (-p) - 1) * a * ∑' i, y i ^ p + (1 - η) ^ (-p) * ε₀ * ∑' i, y i ^ p := by
        ring
      have e2 : ((1 - η) ^ (-p) - 1) * a * ∑' i, y i ^ p ≤ ((1 - η) ^ (-p) - 1) * a * B := by
        have h3 : 0 ≤ (1 - η) ^ (-p) - 1 := by
          have : 1 ≤ (1 - η) ^ (-p) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith)
            (by linarith) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_left hPB (mul_nonneg h3 ha0)
      have e3 : (1 - η) ^ (-p) * ε₀ * ∑' i, y i ^ p ≤ 2 * (ε₀ * B) := by
        calc (1 - η) ^ (-p) * ε₀ * ∑' i, y i ^ p ≤ 2 * ε₀ * ∑' i, y i ^ p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ2 hε₀0.le) hP0
          _ ≤ 2 * ε₀ * B := mul_le_mul_of_nonneg_left hPB (by positivity)
          _ = 2 * (ε₀ * B) := by ring
      linarith
    linarith

/-! ## The mixture limit over a family of configuration laws -/

private theorem tsum_rpow_le_rpow_tsum {y : ι → ℝ} (hyw : UnitWeights y) {p : ℝ}
    (hp : 1 ≤ p) : ∑' i, y i ^ p ≤ (∑' i, y i) ^ p := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨hy0, -, -, hsump, hsum⟩ := unitWeights_facts hyw le_rfl hp0
  rw [hsump, hsum]
  induction hyw.1.toFinset using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc y i ^ p + ∑ j ∈ s, y j ^ p ≤ y i ^ p + (∑ j ∈ s, y j) ^ p := by linarith
      _ ≤ (y i + ∑ j ∈ s, y j) ^ p :=
          Real.add_rpow_le_rpow_add (hy0 i) (Finset.sum_nonneg fun j _ => hy0 j) hp

/-- The mixture limit of [AidekonHuZindy2013], Lemma 16(ii), simultaneously over a family of finite
configuration laws with unit weights, mean total
weight at most `σ_j` and `(Σ_i y_i)^p` uniformly integrable relative to `σ_j`. -/
-- The source-facing `Countable` hypothesis is retained; finite-support arguments suffice here.
@[nolint unusedArguments]
theorem eventually_abs_rpow_mul_integral_weightedMarkTail_sub_le [Countable ι]
    (γ : Measure ℝ) [IsProbabilityMeasure γ] {p a : ℝ} (hp : 1 < p)
    (htail : Tendsto (fun t => t ^ p * γ.real (Ioi t)) atTop (𝓝 a)) {J : Type*}
    (ν : J → Measure (ι → ℝ)) [∀ j, IsFiniteMeasure (ν j)] (σ : J → ℝ) (hσ : ∀ j, 0 ≤ σ j)
    (hadm : ∀ j, ∀ᵐ y ∂ν j, UnitWeights y)
    (hmass : ∀ j, ∫⁻ y, ENNReal.ofReal (∑' i, y i) ∂ν j ≤ ENNReal.ofReal (σ j))
    (hui : ∀ δ > 0, ∃ M, ∀ j, ∫⁻ y in {y | M < ∑' i, y i}, ENNReal.ofReal ((∑' i, y i) ^ p)
      ∂ν j ≤ ENNReal.ofReal (δ * σ j))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ j, |t ^ p * ∫ y, weightedMarkTail γ y t ∂ν j -
      a * ∫ y, ∑' i, y i ^ p ∂ν j| ≤ ε * σ j := by
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKF⟩ := exists_tail_bound hp0 htail
  have ha0 : 0 ≤ a := ge_of_tendsto htail ((eventually_ge_atTop 0).mono fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht _) measureReal_nonneg)
  have hK1 : 0 ≤ 1 + K / (p - 1) := by
    have := div_pos hK (show (0 : ℝ) < p - 1 by linarith)
    linarith
  set C₀ := (1 + K / (p - 1)) ^ p + a with hC₀
  have hC₀0 : 0 ≤ C₀ := add_nonneg (Real.rpow_nonneg hK1 _) ha0
  obtain ⟨M₀, hM₀⟩ := hui (ε / (2 * (C₀ + 1))) (by positivity)
  set M := max M₀ 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hsubset : {y : ι → ℝ | M < ∑' i, y i} ⊆ {y | M₀ < ∑' i, y i} := fun y hy =>
    lt_of_le_of_lt (le_max_left M₀ 1) hy
  have hMui (j : J) : ∫⁻ y in {y | M < ∑' i, y i}, ENNReal.ofReal ((∑' i, y i) ^ p) ∂ν j ≤
      ENNReal.ofReal (ε / (2 * (C₀ + 1)) * σ j) :=
    (lintegral_mono_set hsubset).trans (hM₀ j)
  have hS : Measurable fun y : ι → ℝ => ∑' i, y i := Measurable.tsum fun i => measurable_pi_apply i
  have hSp : Measurable fun y : ι → ℝ => ∑' i, y i ^ p :=
    Measurable.tsum fun i => (measurable_pi_apply i).pow_const p
  filter_upwards [uniform_markTail (ι := ι) γ hp htail hM1 (ε := ε / 2) (by positivity),
    eventually_gt_atTop 0] with t hunif ht j
  set f := fun y : ι → ℝ => t ^ p * weightedMarkTail γ y t with hf
  have hfm : Measurable f := (measurable_weightedMarkTail γ t).const_mul _
  have hf0 (y : ι → ℝ) : 0 ≤ f y := mul_nonneg (Real.rpow_nonneg ht.le _) measureReal_nonneg
  have hf1 (y : ι → ℝ) : f y ≤ t ^ p := by
    have : weightedMarkTail γ y t ≤ 1 := by
      unfold weightedMarkTail
      exact measureReal_le_one
    have := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg ht.le p)
    simpa [hf] using this
  have hfint : Integrable f (ν j) := Integrable.of_bound hfm.aestronglyMeasurable (t ^ p)
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hf0 y)]; exact hf1 y)
  -- the bound function
  set g := fun y : ι → ℝ => ε / 2 * min 1 (∑' i, y i) +
    {y : ι → ℝ | M < ∑' i, y i}.indicator (fun y => C₀ * (∑' i, y i) ^ p) y with hg
  have hpt : ∀ᵐ y ∂ν j, |f y - a * ∑' i, y i ^ p| ≤ g y := by
    filter_upwards [hadm j] with y hyw
    have hy0 := (unitWeights_facts hyw le_rfl hp0).1
    have hS0 : 0 ≤ ∑' i, y i := tsum_nonneg hy0
    have hP0 : 0 ≤ ∑' i, y i ^ p := tsum_nonneg fun i => Real.rpow_nonneg (hy0 i) p
    by_cases hM : M < ∑' i, y i
    · -- large configurations
      have hdom := rpow_mul_weightedMarkTail_le γ hp hK hKF hyw.1 hy0 ht
      have hPS := tsum_rpow_le_rpow_tsum hyw hp.le
      have hfS : f y ≤ (1 + K / (p - 1)) ^ p * (∑' i, y i) ^ p := by
        rw [← Real.mul_rpow hK1 hS0]
        exact hdom
      simp only [hg, Set.indicator_of_mem (show y ∈ {y : ι → ℝ | M < ∑' i, y i} from hM)]
      have hCS : C₀ * (∑' i, y i) ^ p = (1 + K / (p - 1)) ^ p * (∑' i, y i) ^ p +
          a * (∑' i, y i) ^ p := by rw [hC₀]; ring
      have hm0 : 0 ≤ ε / 2 * min 1 (∑' i, y i) := by positivity
      have hk0 : 0 ≤ (1 + K / (p - 1)) ^ p * (∑' i, y i) ^ p :=
        mul_nonneg (Real.rpow_nonneg hK1 _) (Real.rpow_nonneg hS0 _)
      have haS : a * ∑' i, y i ^ p ≤ a * (∑' i, y i) ^ p := mul_le_mul_of_nonneg_left hPS ha0
      have haP0 : 0 ≤ a * ∑' i, y i ^ p := mul_nonneg ha0 hP0
      rw [abs_le]
      constructor
      · linarith [hf0 y]
      · linarith
    · -- bounded configurations
      have hle : ∑' i, y i ≤ M := not_lt.mp hM
      simp only [hg, Set.indicator_of_notMem (show y ∉ {y : ι → ℝ | M < ∑' i, y i} from hM),
        add_zero]
      classical
      obtain ⟨-, hSi, -, hsump, hsum⟩ := unitWeights_facts hyw le_rfl hp0
      rcases Finset.eq_empty_or_nonempty hyw.1.toFinset with hSe | ⟨i₀, hi₀⟩
      · -- the zero configuration
        have hzero : ∀ i, y i = 0 := fun i => by
          by_contra h
          have : i ∈ hyw.1.toFinset := (Set.Finite.mem_toFinset hyw.1).mpr h
          rw [hSe] at this
          exact Finset.notMem_empty i this
        have hW0 : weightedMarkTail γ y t = 0 := by
          rw [weightedMarkTail_eq γ hyw.1 hy0 ht.le, hSe]
          simp only [Finset.sum_empty]
          have : {g : ι → ℝ | t < 0} = ∅ := by
            ext g
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            exact ht.le
          rw [this, measureReal_empty]
        have hP : ∑' i, y i ^ p = 0 := by rw [hsump, hSe, Finset.sum_empty]
        simp only [hf, hW0, hP, mul_zero, sub_self, abs_zero]
        positivity
      · have hS1 : 1 ≤ ∑' i, y i := by
          rw [hsum]
          exact (hSi i₀ hi₀).1.trans (Finset.single_le_sum (fun j _ => hy0 j) hi₀)
        rw [min_eq_left hS1, mul_one]
        exact hunif y hyw hle
  -- integrability
  have hgm1 : Measurable fun y : ι → ℝ => ε / 2 * min 1 (∑' i, y i) :=
    measurable_const.mul (measurable_const.min hS)
  have hMset : MeasurableSet {y : ι → ℝ | M < ∑' i, y i} := measurableSet_lt measurable_const hS
  have hgm2 : Measurable fun y : ι → ℝ =>
      {y : ι → ℝ | M < ∑' i, y i}.indicator (fun y => C₀ * (∑' i, y i) ^ p) y :=
    (measurable_const.mul (hS.pow_const p)).indicator hMset
  have hint1 : Integrable (fun y : ι → ℝ => ε / 2 * min 1 (∑' i, y i)) (ν j) := by
    refine Integrable.of_bound hgm1.aestronglyMeasurable (ε / 2) ?_
    filter_upwards [hadm j] with y hyw
    have hS0 : 0 ≤ ∑' i, y i := tsum_nonneg (unitWeights_facts hyw le_rfl hp0).1
    rw [Real.norm_of_nonneg (by positivity)]
    calc ε / 2 * min 1 (∑' i, y i) ≤ ε / 2 * 1 := by gcongr; exact min_le_left _ _
      _ = ε / 2 := mul_one _
  have hlin2 : ∫⁻ y, ENNReal.ofReal ({y : ι → ℝ | M < ∑' i, y i}.indicator
      (fun y => C₀ * (∑' i, y i) ^ p) y) ∂ν j ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal (ε / (2 * (C₀ + 1)) * σ j) := by
    have heq : (fun y : ι → ℝ => ENNReal.ofReal ({y : ι → ℝ | M < ∑' i, y i}.indicator
        (fun y => C₀ * (∑' i, y i) ^ p) y)) = {y : ι → ℝ | M < ∑' i, y i}.indicator
          (fun y => ENNReal.ofReal C₀ * ENNReal.ofReal ((∑' i, y i) ^ p)) := by
      funext y
      by_cases hy : y ∈ {y : ι → ℝ | M < ∑' i, y i}
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, ENNReal.ofReal_mul hC₀0]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
    rw [heq, lintegral_indicator hMset, lintegral_const_mul _ (hS.pow_const p).ennreal_ofReal]
    exact mul_le_mul_right (hMui j) _
  have hint2 : Integrable (fun y : ι → ℝ =>
      {y : ι → ℝ | M < ∑' i, y i}.indicator (fun y => C₀ * (∑' i, y i) ^ p) y) (ν j) := by
    refine ⟨hgm2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => ?_)]
    · exact lt_of_le_of_lt hlin2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    · by_cases hy : y ∈ {y : ι → ℝ | M < ∑' i, y i}
      · rw [Set.indicator_of_mem hy]
        have hy' : M < ∑' i, y i := hy
        exact mul_nonneg hC₀0 (Real.rpow_nonneg (by linarith) _)
      · rw [Set.indicator_of_notMem hy]
        simp
  have hgint : Integrable g (ν j) := hint1.add hint2
  have haP : Integrable (fun y => a * ∑' i, y i ^ p) (ν j) := by
    refine Integrable.mono' (hfint.add hgint) (measurable_const.mul hSp).aestronglyMeasurable ?_
    filter_upwards [hpt] with y hy
    rw [Real.norm_eq_abs]
    have h1 := abs_le.mp hy
    have h2 : |f y| = f y := abs_of_nonneg (hf0 y)
    simp only [Pi.add_apply]
    rw [abs_le]
    constructor <;> linarith [hf0 y]
  -- the integral bounds
  have hg1 : ∫ y, ε / 2 * min 1 (∑' i, y i) ∂ν j ≤ ε / 2 * σ j := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnn : 0 ≤ᵐ[ν j] fun y => min 1 (∑' i, y i) := by
      filter_upwards [hadm j] with y hyw
      exact le_min zero_le_one (tsum_nonneg (unitWeights_facts hyw le_rfl hp0).1)
    rw [integral_eq_lintegral_of_nonneg_ae hnn (measurable_const.min hS).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (hσ j) ((lintegral_mono fun y =>
      ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hmass j))
  have hg2 : ∫ y, {y : ι → ℝ | M < ∑' i, y i}.indicator (fun y => C₀ * (∑' i, y i) ^ p) y ∂ν j ≤
      C₀ * (ε / (2 * (C₀ + 1)) * σ j) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => ?_) hgm2.aestronglyMeasurable]
    · refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₀0 (mul_nonneg
        (div_nonneg hε.le (by linarith)) (hσ j))) (hlin2.trans_eq ?_)
      rw [← ENNReal.ofReal_mul hC₀0]
    · by_cases hy : y ∈ {y : ι → ℝ | M < ∑' i, y i}
      · rw [Set.indicator_of_mem hy]
        have hy' : M < ∑' i, y i := hy
        exact mul_nonneg hC₀0 (Real.rpow_nonneg (by linarith) _)
      · rw [Set.indicator_of_notMem hy]
        simp
  have hgle : ∫ y, g y ∂ν j ≤ ε * σ j := by
    rw [hg, integral_add hint1 hint2]
    have hC : C₀ * (ε / (2 * (C₀ + 1)) * σ j) ≤ ε / 2 * σ j := by
      have : C₀ * (ε / (2 * (C₀ + 1))) ≤ ε / 2 := by
        rw [show C₀ * (ε / (2 * (C₀ + 1))) = ε / 2 * (C₀ / (C₀ + 1)) by field_simp]
        have : C₀ / (C₀ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith
      nlinarith [hσ j]
    linarith
  calc |t ^ p * ∫ y, weightedMarkTail γ y t ∂ν j - a * ∫ y, ∑' i, y i ^ p ∂ν j|
      = |∫ y, (f y - a * ∑' i, y i ^ p) ∂ν j| := by
        rw [integral_sub hfint haP, integral_const_mul, integral_const_mul]
    _ ≤ ∫ y, |f y - a * ∑' i, y i ^ p| ∂ν j := abs_integral_le_integral_abs
    _ ≤ ∫ y, g y ∂ν j := integral_mono_ae (hfint.sub haP).abs hgint hpt
    _ ≤ ε * σ j := hgle

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
