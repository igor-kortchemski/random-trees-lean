/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ChordCrossing
public import Mathlib.Topology.MetricSpace.CoveringExponent
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Bases

/-!
# Covers of separated chord families

The two ordered endpoint covers bound the number of occupied pairs of cells. A third
cover subdivides the interpolation parameter at the same scale.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory

namespace BGW.Laminations.StableLaminationDimension

/-- Integrate the horizontal slice costs at each mesh. Closing the vertical projections makes
their indicators measurable without changing their diameters. -/
private theorem dimH_prod_interval_lower (E : Set ℝ) (hE : 0 < dimH E)
    {a b : ℝ} (hab : a < b) :
    dimH E + 1 ≤ dimH (E ×ˢ Icc a b) := by
  have hs (d : ℝ≥0) (hd : (d : ℝ≥0∞) < dimH E) :
      (↑(d + 1) : ℝ≥0∞) ≤ dimH (E ×ˢ Icc a b) := by
    apply le_dimH_of_hausdorffMeasure_ne_zero
    intro hzero
    have hvol : volume (Icc a b) ≠ 0 := by
      rw [Real.volume_Icc]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
    apply ENNReal.top_ne_zero
    rw [← hausdorffMeasure_of_lt_dimH hd, hausdorffMeasure_apply]
    refine le_antisymm (iSup₂_le fun r hr => ?_) bot_le
    let A : ℝ≥0∞ := ⨅ (s : ℕ → Set ℝ) (_ : E ⊆ ⋃ n, s n)
      (_ : ∀ n, Metric.ediam (s n) ≤ r),
        ∑' n, ⨆ _ : (s n).Nonempty, Metric.ediam (s n) ^ (d : ℝ)
    change A ≤ 0
    suffices h : A * volume (Icc a b) ≤ μH[(d + 1 : ℝ≥0)] (E ×ˢ Icc a b) by
      rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at h
      exact (h.resolve_right hvol).le
    rw [hausdorffMeasure_apply]
    refine le_iSup₂_of_le r hr (le_iInf fun t => le_iInf fun ht => le_iInf fun hdiam => ?_)
    let V : ℕ → Set ℝ := fun n => closure (Prod.snd '' t n)
    let g : ℕ → ℝ → ℝ≥0∞ := fun n =>
      (V n).indicator (fun _ => Metric.ediam (t n) ^ (d : ℝ))
    have hsnd (n : ℕ) : volume (V n) ≤ Metric.ediam (t n) := by
      refine (Real.volume_le_diam _).trans ?_
      rw [Metric.ediam_closure]
      simpa using (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).ediam_image_le (t n)
    have hslice (y : ℝ) (hy : y ∈ Icc a b) : A ≤ ∑' n, g n y := by
      let s : ℕ → Set ℝ := fun n => {x | (x, y) ∈ t n}
      have hsub (n : ℕ) : s n ⊆ Prod.fst '' t n := fun x hx => ⟨(x, y), hx, rfl⟩
      have hsmall (n : ℕ) : Metric.ediam (s n) ≤ Metric.ediam (t n) :=
        (Metric.ediam_mono (hsub n)).trans (by
          simpa using (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).ediam_image_le (t n))
      refine iInf₂_le_of_le s (fun x hx => ?_) (iInf_le_of_le
        (fun n => (hsmall n).trans (hdiam n)) (ENNReal.tsum_le_tsum fun n => ?_))
      · have hxy : (x, y) ∈ E ×ˢ Icc a b := ⟨hx, hy⟩
        obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hxy)
        exact mem_iUnion.mpr ⟨n, hn⟩
      · refine iSup_le fun ⟨x, hx⟩ => ?_
        have hyV : y ∈ V n := subset_closure ⟨(x, y), hx, rfl⟩
        rw [show g n y = _ from indicator_of_mem hyV _]
        exact ENNReal.rpow_le_rpow (hsmall n) d.coe_nonneg
    calc
      A * volume (Icc a b) = ∫⁻ y, (Icc a b).indicator (fun _ => A) y := by
        rw [lintegral_indicator_const measurableSet_Icc]
      _ ≤ ∫⁻ y, ∑' n, g n y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ Icc a b
        · simpa only [indicator_of_mem hy] using hslice y hy
        · rw [indicator_of_notMem hy]
          exact bot_le
      _ = ∑' n, ∫⁻ y, g n y := by
        rw [lintegral_tsum fun n =>
          (measurable_const.indicator isClosed_closure.measurableSet).aemeasurable]
      _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [show (↑(d + 1 : ℝ≥0) : ℝ) = (d : ℝ) + 1 by simp]
        by_cases hn : (t n).Nonempty
        · change (∫⁻ y, (V n).indicator (fun _ => Metric.ediam (t n) ^ (d : ℝ)) y) ≤ _
          rw [lintegral_indicator_const isClosed_closure.measurableSet,
            iSup_pos hn, ENNReal.rpow_add_of_nonneg (d : ℝ) 1 d.coe_nonneg zero_le_one,
            ENNReal.rpow_one]
          exact mul_le_mul' le_rfl (hsnd n)
        · have hv : V n = ∅ := by simp [V, Set.not_nonempty_iff_eq_empty.mp hn]
          simp [g, hv]
  by_contra! h
  have hlt : dimH (E ×ˢ Icc a b) - 1 < dimH E := by
    by_cases hp : 1 ≤ dimH (E ×ˢ Icc a b)
    · by_contra! hd
      exact h.not_ge (calc
        dimH E + 1 ≤ (dimH (E ×ˢ Icc a b) - 1) + 1 := by gcongr
        _ = _ := tsub_add_cancel_of_le hp)
    · rw [tsub_eq_zero_of_le (le_of_not_ge hp)]
      exact hE
  obtain ⟨d, hd, hdE⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have hle := hs d hdE
  rw [ENNReal.coe_add, ENNReal.coe_one] at hle
  exact hd.not_ge (ENNReal.le_sub_of_add_le_right (by simp) hle)

private theorem card_separated_cells {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (P : Finset ι) (Q : Finset κ) (S : Finset (ι × κ))
    (hS : S ⊆ P ×ˢ Q)
    (hanti : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → q.2 ≤ p.2) :
    S.card ≤ P.card + Q.card := by
  classical
  -- The sum of the increasing left rank and decreasing right rank increases along the chain.
  let leftRank (i : ι) := (P.filter (· < i)).card
  let rightRank (j : κ) := (Q.filter (j < ·)).card
  let rank (p : ι × κ) := leftRank p.1 + rightRank p.2
  have hleft {i k : ι} (hi : i ∈ P) (hik : i < k) : leftRank i < leftRank k := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨haP, hai⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haP, hai.trans hik⟩
    · intro he
      have hi' : i ∈ P.filter (· < k) := Finset.mem_filter.mpr ⟨hi, hik⟩
      rw [← he] at hi'
      exact (lt_irrefl i) (Finset.mem_filter.mp hi').2
  have hright {j l : κ} (hjl : l ≤ j) : rightRank j ≤ rightRank l := by
    apply Finset.card_le_card
    intro a ha
    obtain ⟨haQ, hja⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haQ, hjl.trans_lt hja⟩
  have hright_lt {j l : κ} (hj : j ∈ Q) (hjl : l < j) : rightRank j < rightRank l := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨haQ, hja⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haQ, hjl.trans hja⟩
    · intro he
      have hj' : j ∈ Q.filter (l < ·) := Finset.mem_filter.mpr ⟨hj, hjl⟩
      rw [← he] at hj'
      exact (lt_irrefl j) (Finset.mem_filter.mp hj').2
  have hrank {p q : ι × κ} (hp : p ∈ S) (hq : q ∈ S) (h : p.1 < q.1) :
      rank p < rank q :=
    add_lt_add_of_lt_of_le (hleft (Finset.mem_product.mp (hS hp)).1 h)
      (hright (hanti p hp q hq h))
  calc
    S.card ≤ (Finset.range (P.card + Q.card)).card := by
      apply Finset.card_le_card_of_injOn rank
      · intro p hp
        have hpP := (Finset.mem_product.mp (hS hp)).1
        have hP : leftRank p.1 < P.card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro he
          rw [← he] at hpP
          exact (lt_irrefl p.1) (Finset.mem_filter.mp hpP).2
        exact Finset.mem_range.mpr
          (add_lt_add_of_lt_of_le hP (Finset.card_filter_le _ _))
      · intro p hp q hq he
        have hfst : p.1 = q.1 := le_antisymm
          (le_of_not_gt fun h => (hrank hq hp h).ne he.symm)
          (le_of_not_gt fun h => (hrank hp hq h).ne he)
        have hsnd : rightRank p.2 = rightRank q.2 := by
          exact Nat.add_left_cancel (by simpa only [rank, hfst] using he)
        exact Prod.ext hfst (le_antisymm
          (le_of_not_gt fun h => (hright_lt (Finset.mem_product.mp (hS hp)).2 h).ne hsnd)
          (le_of_not_gt fun h => (hright_lt (Finset.mem_product.mp (hS hq)).2 h).ne hsnd.symm))
    _ = P.card + Q.card := Finset.card_range _

private theorem separated_endpoints_antitone {K : Set (unitInterval × unitInterval)}
    {a b c e : unitInterval} (ha : 0 < a) (hbc : b < c) (he : e < 1)
    (hK : K ⊆ Icc a b ×ˢ Icc c e) (hnc : NonCrossingFamily K)
    {p q : unitInterval × unitInterval} (hp : p ∈ K) (hq : q ∈ K) (h : p.1 < q.1) :
    q.2 ≤ p.2 := by
  by_contra! hpq
  have hp0 : (0 : ℝ) < p.1 := ha.trans_le (hK hp).1.1
  have hq1 : (q.2 : ℝ) < 1 := ((hK hq).2.2).trans_lt he
  exact BrownianAux.not_nonCrossingPair_of_alternating h
    ((hK hq).1.2.trans_lt (hbc.trans_le (hK hp).2.1)) hpq (by linarith)
    (hnc p hp q hq)

private theorem exists_orderedCover (A : Set ℝ) {C : ℝ≥0∞} {d : ℝ}
    (hA : Metric.HasCoveringExponent A C d) (hC : C ≠ ∞) (hd : 0 ≤ d) (n : ℕ) :
    ∃ (P : Finset ℝ) (f : A → ℝ), Monotone f ∧ (∀ x, f x ∈ P) ∧
      (∀ x : A, dist (x : ℝ) (f x) ≤ ((n : ℝ) + 1)⁻¹) ∧
      (P.card : ℝ≥0∞) ≤ (C + 1) * ((n : ℝ≥0∞) + 1) ^ d := by
  classical
  let ε : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
  have hε : ε ≠ 0 := by dsimp [ε]; positivity
  have hN := hA.coveringNumber_ne_top hε hC hd
  let P := (Metric.finite_minimalCover (ε := ε) (A := A)).toFinset
  have hcover (x : A) : ∃ c ∈ P, dist (x : ℝ) c ≤ (ε : ℝ) := by
    obtain ⟨c, hc, hxc⟩ :=
      mem_iUnion₂.mp ((Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_minimalCover hN)) x.2)
    exact ⟨c, by simpa only [P, Set.Finite.mem_toFinset] using hc, hxc⟩
  -- The first centre whose ball reaches the point is an ordered cell assignment.
  let U (x : A) := P.filter (fun c => (x : ℝ) ≤ c + (ε : ℝ))
  have hU (x : A) : (U x).Nonempty := by
    obtain ⟨c, hc, hxc⟩ := hcover x
    rw [Real.dist_eq, abs_le] at hxc
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, by linarith [hxc.2]⟩⟩
  let f (x : A) := (U x).min' (hU x)
  have hf (x : A) := Finset.mem_filter.mp (Finset.min'_mem (U x) (hU x))
  have hεE : (ε : ℝ≥0∞)⁻¹ = (n : ℝ≥0∞) + 1 := by
    dsimp [ε]
    rw [ENNReal.coe_inv (by positivity), inv_inv]
    simp
  have hcard : (P.card : ℝ≥0∞) = (Metric.coveringNumber ε A : ℝ≥0∞) := by
    norm_cast
    rw [← (Metric.finite_minimalCover (ε := ε) (A := A)).encard_eq_coe_toFinset_card,
      Metric.encard_minimalCover hN]
  refine ⟨P, f, ?_, fun x => (hf x).1, ?_, ?_⟩
  · intro x y hxy
    have hm : f y ∈ U x := Finset.mem_filter.mpr
      ⟨(hf y).1, (show (x : ℝ) ≤ y from hxy).trans (hf y).2⟩
    exact Finset.min'_le _ _ hm
  · intro x
    obtain ⟨c, hc, hxc⟩ := hcover x
    rw [Real.dist_eq, abs_le] at hxc
    have hm : c ∈ U x := Finset.mem_filter.mpr ⟨hc, by linarith [hxc.2]⟩
    have hfc : f x ≤ c := Finset.min'_le _ _ hm
    change dist (x : ℝ) (f x) ≤ (ε : ℝ)
    rw [Real.dist_eq, abs_le]
    constructor <;> have := (hf x).2 <;> linarith [hxc.1]
  · rw [hcard]
    by_cases hεA : (ε : ℝ≥0∞) ≤ Metric.ediam A
    · have hh := hA.coveringNumber_le ε hεA
      rw [hεE] at hh
      exact hh.trans (mul_le_mul' le_self_add le_rfl)
    · have hle := Metric.coveringNumber_le_one_of_ediam_le (le_of_not_ge hεA)
      refine (show (Metric.coveringNumber ε A : ℝ≥0∞) ≤ 1 by exact_mod_cast hle).trans ?_
      calc
        1 = (1 : ℝ≥0∞) * 1 := by simp
        _ ≤ _ := by
          apply mul_le_mul'
          · simp
          · exact (ENNReal.one_rpow d).symm.trans_le (ENNReal.rpow_le_rpow
              (by simp) hd)

private theorem dimH_separated_parameterSet
    {K : Set (unitInterval × unitInterval)}
    (hanti : ∀ p ∈ K, ∀ q ∈ K, p.1 < q.1 → q.2 ≤ p.2)
    {C D : ℝ≥0∞} (hC : C ≠ ∞) (hD : D ≠ ∞) {d : ℝ≥0}
    (hP : Metric.HasCoveringExponent ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) '' K)
      C d)
    (hQ : Metric.HasCoveringExponent ((fun p : unitInterval × unitInterval => (p.2 : ℝ)) '' K)
      D d) :
    dimH (K ×ˢ (univ : Set unitInterval)) ≤ (↑(d + 1) : ℝ≥0∞) := by
  classical
  choose P f hf hfP hdistP hcardP using
    fun n : ℕ => exists_orderedCover _ hP hC d.coe_nonneg n
  choose Q g hg hgQ hdistQ hcardQ using
    fun n : ℕ => exists_orderedCover _ hQ hD d.coe_nonneg n
  let cell (n : ℕ) (p : K) : ℝ × ℝ :=
    (f n ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩, g n ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩)
  let S (n : ℕ) := ((P n) ×ˢ (Q n)).filter
    (fun i => ∃ p : K, cell n p = i)
  have hS (n : ℕ) : (S n).card ≤ (P n).card + (Q n).card := by
    apply card_separated_cells _ _ _ (Finset.filter_subset _ _)
    rintro _ hp _ hq hlt
    obtain ⟨p, rfl⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨q, rfl⟩ := (Finset.mem_filter.mp hq).2
    have hpq : p.1.1 < q.1.1 := lt_of_not_ge fun h => hlt.not_ge (hf n h)
    exact hg n (hanti p.1 p.2 q.1 q.2 hpq)
  let bucket (n : ℕ) (t : unitInterval) : Fin (n + 2) :=
    ⟨⌊((n : ℝ) + 1) * (t : ℝ)⌋₊, by
      suffices ⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ ≤ n + 1 by omega
      apply Nat.floor_le_of_le
      push_cast
      nlinarith [t.2.1, t.2.2]⟩
  let R (n : ℕ) (i : (S n) × Fin (n + 2)) :
      Set ((unitInterval × unitInterval) × unitInterval) :=
    {x | ∃ p : K, p.1 = x.1 ∧ cell n p = i.1 ∧ bucket n x.2 = i.2}
  let r (n : ℕ) : ℝ≥0∞ := 2 * ((n : ℝ≥0∞) + 1)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp
      (tendsto_add_atTop_nat 1)
    simpa [r, Function.comp_def] using
      ENNReal.Tendsto.const_mul h (Or.inr (by simp : (2 : ℝ≥0∞) ≠ ∞))
  have hmesh (n : ℕ) (i : (S n) × Fin (n + 2)) : Metric.ediam (R n i) ≤ r n := by
    apply Metric.ediam_le_iff.mpr
    rintro x ⟨p, hxp, hp, hpx⟩ y ⟨q, hyq, hqi, hqy⟩
    have hw : cell n p = cell n q := hp.trans hqi.symm
    have hfst := congrArg Prod.fst hw
    have hsnd := congrArg Prod.snd hw
    have h1 : dist (p.1.1 : ℝ) (q.1.1 : ℝ) ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
      refine (dist_triangle _ (cell n p).1 _).trans ?_
      rw [two_mul]
      refine add_le_add (hdistP n ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩) ?_
      rw [dist_comm, hfst]
      exact hdistP n ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩
    have h2 : dist (p.1.2 : ℝ) (q.1.2 : ℝ) ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
      refine (dist_triangle _ (cell n p).2 _).trans ?_
      rw [two_mul]
      refine add_le_add (hdistQ n ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) ?_
      rw [dist_comm, hsnd]
      exact hdistQ n ⟨q.1.2, ⟨q.1, q.2, rfl⟩⟩
    have hfloors : ⌊((n : ℝ) + 1) * (x.2 : ℝ)⌋₊ =
        ⌊((n : ℝ) + 1) * (y.2 : ℝ)⌋₊ :=
      congrArg Fin.val (hpx.trans hqy.symm)
    have ht : dist (x.2 : ℝ) (y.2 : ℝ) ≤ 2 * ((n : ℝ) + 1)⁻¹ := by
      rw [Real.dist_eq, abs_le]
      have hx₁ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) x.2.2.1)
      have hy₁ := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) y.2.2.1)
      have hx₂ := Nat.lt_floor_add_one (((n : ℝ) + 1) * (x.2 : ℝ))
      have hy₂ := Nat.lt_floor_add_one (((n : ℝ) + 1) * (y.2 : ℝ))
      rw [hfloors] at hx₁ hx₂
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← div_eq_mul_inv]
      constructor
      · rw [← neg_div]
        apply (div_le_iff₀ hpos).mpr
        linarith
      · apply (le_div_iff₀ hpos).mpr
        linarith
    rw [edist_dist, show r n = ENNReal.ofReal (2 * ((n : ℝ) + 1)⁻¹) by
      dsimp only [r]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (by positivity) (by norm_num)]
      simp]
    apply ENNReal.ofReal_le_ofReal
    rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, ← hxp, ← hyq]
    exact ⟨⟨h1, h2⟩, ht⟩
  have hcover : ∀ n, K ×ˢ (univ : Set unitInterval) ⊆ ⋃ i, R n i := by
    intro n x hx
    let p : K := ⟨x.1, hx.1⟩
    have hp : cell n p ∈ S n :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hfP n _, hgQ n _⟩, p, rfl⟩
    exact mem_iUnion.mpr ⟨(⟨cell n p, hp⟩, bucket n x.2), p, rfl, rfl, rfl⟩
  borelize ((unitInterval × unitInterval) × unitInterval)
  apply dimH_le_of_hausdorffMeasure_ne_top
  apply ne_top_of_le_ne_top _ (Measure.hausdorffMeasure_le_liminf_sum
    (↑(d + 1 : ℝ≥0) : ℝ) _ r hr R (Eventually.of_forall hmesh)
    (Eventually.of_forall hcover))
  · apply ne_top_of_le_ne_top (show (2 : ℝ≥0∞) ^ ((d : ℝ) + 1) *
      (C + 1 + (D + 1)) * 2 ≠ ∞ by finiteness)
    apply Filter.liminf_le_of_le (by isBoundedDefault)
    intro z hz
    obtain ⟨n, hn⟩ := hz.exists
    apply hn.trans
    let m : ℝ≥0∞ := (n : ℝ≥0∞) + 1
    have hm₀ : m ≠ 0 := by dsimp [m]; positivity
    have hm₁ : m ≠ ∞ := by dsimp [m]; finiteness
    have hcard : ((S n).card : ℝ≥0∞) ≤ (C + 1 + (D + 1)) * m ^ (d : ℝ) := by
      rw [add_mul]
      exact (show ((S n).card : ℝ≥0∞) ≤ (P n).card + (Q n).card by
        exact_mod_cast hS n).trans
        (add_le_add (hcardP n) (hcardQ n))
    have hmadd : (↑(n + 2) : ℝ≥0∞) ≤ 2 * m := by
      rw [two_mul]
      calc
        (↑(n + 2) : ℝ≥0∞) = m + 1 := by push_cast; norm_num [m, add_assoc]
        _ ≤ m + m := by gcongr; simp [m]
    calc
      ∑ i : (S n) × Fin (n + 2), Metric.ediam (R n i) ^ (↑(d + 1 : ℝ≥0) : ℝ)
          ≤ ∑ _i : (S n) × Fin (n + 2), (r n) ^ (↑(d + 1 : ℝ≥0) : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact ENNReal.rpow_le_rpow (hmesh n i) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_fin, Nat.cast_mul, NNReal.coe_add, NNReal.coe_one]
        refine (mul_le_mul' (mul_le_mul' hcard hmadd) le_rfl).trans_eq ?_
        change (C + 1 + (D + 1)) * m ^ (d : ℝ) * (2 * m) *
          (2 * m⁻¹) ^ ((d : ℝ) + 1) = _
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.rpow_add_of_nonneg (x := m⁻¹) (d : ℝ) 1 d.coe_nonneg zero_le_one,
          ENNReal.rpow_one]
        rw [show (C + 1 + (D + 1)) * m ^ (d : ℝ) * (2 * m) *
            ((2 : ℝ≥0∞) ^ ((d : ℝ) + 1) * (m⁻¹ ^ (d : ℝ) * m⁻¹)) =
          (2 : ℝ≥0∞) ^ ((d : ℝ) + 1) * (C + 1 + (D + 1)) * 2 *
            ((m ^ (d : ℝ) * m⁻¹ ^ (d : ℝ)) * (m * m⁻¹)) by ring]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ d.coe_nonneg,
          ENNReal.mul_inv_cancel hm₀ hm₁, ENNReal.one_rpow, mul_one, mul_one]

private theorem dist_boundaryPoint_eq (u v : unitInterval) :
    dist (boundaryPoint u) (boundaryPoint v) =
      2 * |Real.sin (Real.pi * ((u : ℝ) - (v : ℝ)))| := by
  let a : ℝ := -2 * Real.pi * (u : ℝ)
  let b : ℝ := -2 * Real.pi * (v : ℝ)
  have hExp (x : unitInterval) : (boundaryPoint x : ℂ) =
      Complex.exp (Complex.I * ((-2 * Real.pi * (x : ℝ) : ℝ) : ℂ)) := by
    dsimp [boundaryPoint]
    push_cast
    ring_nf
  change dist (boundaryPoint u : ℂ) (boundaryPoint v : ℂ) = _
  rw [hExp, hExp, dist_eq_norm]
  change ‖Complex.exp (Complex.I * (a : ℂ)) -
    Complex.exp (Complex.I * (b : ℂ))‖ = _
  have hfactor :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) *
          (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
  have h : (a - b) / 2 = -(Real.pi * ((u : ℝ) - (v : ℝ))) := by dsimp [a, b]; ring
  rw [h, Real.sin_neg, abs_neg]

private theorem lipschitzWith_boundaryPoint :
    LipschitzWith (2 * Real.pi).toNNReal boundaryPoint :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_boundaryPoint_eq, Real.coe_toNNReal _ (by positivity)]
    change _ ≤ (2 * Real.pi) * |(x : ℝ) - (y : ℝ)|
    have h := Real.abs_sin_le_abs (x := Real.pi * ((x : ℝ) - (y : ℝ)))
    rw [abs_mul, abs_of_nonneg Real.pi_pos.le] at h
    linarith

/-- Matched endpoint cells and a uniform interpolation mesh give the separated-union bound. -/
private theorem dimH_separatedChordUnion_upper {K : Set (unitInterval × unitInterval)}
    {a b c e : unitInterval} (ha : 0 < a) (hbc : b < c) (he : e < 1)
    (hK : K ⊆ Icc a b ×ˢ Icc c e) (hnc : NonCrossingFamily K)
    {d : ℝ≥0} {C D : ℝ≥0∞} (hC : C ≠ ∞) (hD : D ≠ ∞)
    (hP : Metric.HasCoveringExponent ((fun p : unitInterval × unitInterval => (p.1 : ℝ)) '' K)
      C d)
    (hQ : Metric.HasCoveringExponent ((fun p : unitInterval × unitInterval => (p.2 : ℝ)) '' K)
      D d) :
    dimH (⋃ p ∈ K, chord p.1 p.2) ≤ (↑(d + 1) : ℝ≥0∞) := by
  let F : ((unitInterval × unitInterval) × unitInterval) → ℂ := fun x =>
    AffineMap.lineMap (boundaryPoint x.1.1 : ℂ) (boundaryPoint x.1.2 : ℂ) (x.2 : ℝ)
  have hF : LipschitzWith (2 * Real.pi + 2).toNNReal F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let A : ℂ := boundaryPoint x.1.1
    let B : ℂ := boundaryPoint x.1.2
    let U : ℂ := boundaryPoint y.1.1
    let V : ℂ := boundaryPoint y.1.2
    let t : ℝ := x.2
    let s : ℝ := y.2
    let m := dist x y
    have ht : 0 ≤ t ∧ t ≤ 1 := x.2.2
    have hcoord₁ : dist x.1.1 y.1.1 ≤ m := (le_max_left _ _).trans (le_max_left _ _)
    have hcoord₂ : dist x.1.2 y.1.2 ≤ m := (le_max_right _ _).trans (le_max_left _ _)
    have hcoord₃ : dist t s ≤ m := le_max_right _ _
    have hb (u v : unitInterval) (h : dist u v ≤ m) :
        ‖(boundaryPoint u : ℂ) - (boundaryPoint v : ℂ)‖ ≤ (2 * Real.pi) * m := by
      have h' := lipschitzWith_boundaryPoint.dist_le_mul u v
      rw [Real.coe_toNNReal _ (by positivity)] at h'
      rw [← dist_eq_norm]
      exact h'.trans (mul_le_mul_of_nonneg_left h (by positivity))
    have hleft : dist (AffineMap.lineMap A B t) (AffineMap.lineMap U V t) ≤
        (2 * Real.pi) * m := by
      rw [dist_eq_norm]
      have h :
          AffineMap.lineMap A B t - AffineMap.lineMap U V t =
            (1 - t) • (A - U) + t • (B - V) := by
        simp only [AffineMap.lineMap_apply_module, smul_sub]
        abel
      rw [h]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
      calc
        (1 - t) * ‖A - U‖ + t * ‖B - V‖ ≤
            (1 - t) * ((2 * Real.pi) * m) + t * ((2 * Real.pi) * m) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (hb _ _ hcoord₁) (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left (hb _ _ hcoord₂) ht.1)
        _ = _ := by ring
    have hright : dist (AffineMap.lineMap U V t) (AffineMap.lineMap U V s) ≤ 2 * m := by
      have hUV : dist U V ≤ 2 := by
        rw [dist_eq_norm]
        apply (norm_sub_le _ _).trans
        change ‖(boundaryPoint y.1.1 : ℂ)‖ + ‖(boundaryPoint y.1.2 : ℂ)‖ ≤ _
        norm_num [BrownianAux.norm_boundaryPoint]
      rw [dist_lineMap_lineMap, mul_comm (2 : ℝ) m]
      exact mul_le_mul hcoord₃ hUV dist_nonneg dist_nonneg
    calc
      dist (F x) (F y) ≤ dist (AffineMap.lineMap A B t) (AffineMap.lineMap U V t) +
          dist (AffineMap.lineMap U V t) (AffineMap.lineMap U V s) := dist_triangle _ _ _
      _ ≤ (2 * Real.pi) * m + 2 * m := add_le_add hleft hright
      _ = _ := by rw [Real.coe_toNNReal _ (by positivity)]; ring
  have himage : (Subtype.val : ClosedDisk → ℂ) '' (⋃ p ∈ K, chord p.1 p.2) =
      F '' (K ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, hw⟩ := mem_iUnion₂.mp hw
      change (w : ℂ) ∈ segment ℝ _ _ at hw
      rw [segment_eq_image_lineMap] at hw
      obtain ⟨t, ht, heq⟩ := hw
      exact ⟨(p, ⟨t, ht⟩), ⟨hp, mem_univ _⟩, heq⟩
    · rintro ⟨⟨p, t⟩, hp, rfl⟩
      have hm := lineMap_mem_segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) t.2
      have hdisk := (convex_closedBall (0 : ℂ) 1).segment_subset
        (boundaryPoint p.1).2 (boundaryPoint p.2).2 hm
      exact ⟨⟨_, hdisk⟩, mem_iUnion₂.mpr ⟨p, hp.1, hm⟩, rfl⟩
  rw [← isometry_subtype_coe.dimH_image, himage]
  exact (hF.dimH_image_le _).trans (dimH_separated_parameterSet
    (fun _ hp _ hq h => separated_endpoints_antitone ha hbc he hK hnc hp hq h) hC hD hP hQ)

/-- The two half-circle charts preserve the Hausdorff dimension of boundary-time sets. -/
public theorem dimH_boundaryPoint_image (s : Set unitInterval) :
    dimH (boundaryPoint '' s) = dimH s := by
  refine le_antisymm (lipschitzWith_boundaryPoint.dimH_image_le _) ?_
  have hsmall (U : Set unitInterval)
      (hU : ∀ x ∈ U, ∀ y ∈ U, |(x : ℝ) - (y : ℝ)| ≤ 1 / 2) :
      dimH U ≤ dimH (boundaryPoint '' U) := by
    let F : U → ClosedDisk := fun u => boundaryPoint u.1
    have hanti : AntilipschitzWith (1 : ℝ≥0) F := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      have hh := hU x.1 x.2 y.1 y.2
      have hp : |Real.pi * ((x : ℝ) - (y : ℝ))| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_nonneg Real.pi_pos.le]
        linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
      have hsin := Real.mul_abs_le_abs_sin hp
      rw [abs_mul, abs_of_nonneg Real.pi_pos.le,
        show 2 / Real.pi * (Real.pi * |(x : ℝ) - (y : ℝ)|) =
            2 * |(x : ℝ) - (y : ℝ)| by field_simp] at hsin
      change |(x : ℝ) - (y : ℝ)| ≤ (1 : ℝ) * dist (boundaryPoint x.1) (boundaryPoint y.1)
      rw [dist_boundaryPoint_eq]
      linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
    have h := hanti.le_dimH_image univ
    have he : F '' (univ : Set U) = boundaryPoint '' U := by
      ext x
      constructor
      · rintro ⟨y, _, rfl⟩
        exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, mem_univ _, rfl⟩
    rw [he] at h
    have hcoe := (isometry_subtype_coe (s := U)).dimH_image (univ : Set U)
    rw [image_univ, Subtype.range_coe] at hcoe
    exact hcoe.trans_le h
  let U := s ∩ {t : unitInterval | (t : ℝ) ≤ 1 / 2}
  let V := s ∩ {t : unitInterval | 1 / 2 ≤ (t : ℝ)}
  have hsplit : s = U ∪ V := by
    ext t
    constructor
    · intro ht
      exact (le_total (t : ℝ) (1 / 2)).elim (fun h => Or.inl ⟨ht, h⟩)
        (fun h => Or.inr ⟨ht, h⟩)
    · rintro (ht | ht) <;> exact ht.1
  have hU := hsmall U (by
    intro x hx y hy
    have hx' : (x : ℝ) ≤ 1 / 2 := hx.2
    have hy' : (y : ℝ) ≤ 1 / 2 := hy.2
    exact abs_le.mpr ⟨by linarith [x.2.1], by linarith [y.2.1]⟩)
  have hV := hsmall V (by
    intro x hx y hy
    have hx' : 1 / 2 ≤ (x : ℝ) := hx.2
    have hy' : 1 / 2 ≤ (y : ℝ) := hy.2
    exact abs_le.mpr ⟨by linarith [y.2.2], by linarith [x.2.2]⟩)
  have hbound : dimH (U ∪ V) ≤ dimH (boundaryPoint '' s) := by
    rw [dimH_union]
    exact max_le (hU.trans (dimH_mono (image_mono inter_subset_left)))
      (hV.trans (dimH_mono (image_mono inter_subset_left)))
  rwa [← hsplit] at hbound

private def det2 (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private noncomputable def lineSide (a b : unitInterval) (z : ℂ) : ℝ :=
  det2 ((boundaryPoint b : ℂ) - boundaryPoint a) (z - boundaryPoint a)

private noncomputable def endpointSide (a b x : unitInterval) : ℝ :=
  lineSide a b (boundaryPoint x)

private theorem side_eq_trig (a b x : unitInterval) :
    endpointSide a b x = 4 * Real.sin (Real.pi * ((b : ℝ) - a)) *
      Real.sin (Real.pi * ((x : ℝ) - a)) * Real.sin (Real.pi * ((b : ℝ) - x)) := by
  rw [endpointSide, lineSide, det2]
  have ha := BrownianAux.boundaryPoint_re_im a
  have hb := BrownianAux.boundaryPoint_re_im b
  have hx := BrownianAux.boundaryPoint_re_im x
  simp only [Complex.sub_re, Complex.sub_im, ha.1, ha.2, hb.1, hb.2, hx.1, hx.2]
  let A : ℝ := -2 * Real.pi * (a : ℝ)
  let B : ℝ := -2 * Real.pi * (b : ℝ)
  let X : ℝ := -2 * Real.pi * (x : ℝ)
  change (Real.cos B - Real.cos A) * (Real.sin X - Real.sin A) -
      (Real.sin B - Real.sin A) * (Real.cos X - Real.cos A) = _
  have hBA : Real.pi * ((b : ℝ) - a) = A / 2 - B / 2 := by
    dsimp [A, B]
    ring
  have hXA : Real.pi * ((x : ℝ) - a) = A / 2 - X / 2 := by
    dsimp [A, X]
    ring
  have hBX : Real.pi * ((b : ℝ) - x) = X / 2 - B / 2 := by
    dsimp [B, X]
    ring
  rw [hBA, hXA, hBX]
  have hsA : Real.sin A = 2 * Real.sin (A / 2) * Real.cos (A / 2) := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.sin_two_mul (A / 2)
  have hsB : Real.sin B = 2 * Real.sin (B / 2) * Real.cos (B / 2) := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.sin_two_mul (B / 2)
  have hsX : Real.sin X = 2 * Real.sin (X / 2) * Real.cos (X / 2) := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.sin_two_mul (X / 2)
  have hcA : Real.cos A = 2 * Real.cos (A / 2) ^ 2 - 1 := by
    simpa only [show 2 * (A / 2) = A by ring] using Real.cos_two_mul (A / 2)
  have hcB : Real.cos B = 2 * Real.cos (B / 2) ^ 2 - 1 := by
    simpa only [show 2 * (B / 2) = B by ring] using Real.cos_two_mul (B / 2)
  have hcX : Real.cos X = 2 * Real.cos (X / 2) ^ 2 - 1 := by
    simpa only [show 2 * (X / 2) = X by ring] using Real.cos_two_mul (X / 2)
  simp only [Real.sin_sub]
  rw [hsA, hsB, hsX, hcA, hcB, hcX]
  ring_nf
  have hsA' : Real.cos (A / 2) ^ 2 = 1 - Real.sin (A / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (A / 2)]
  have hsB' : Real.cos (B / 2) ^ 2 = 1 - Real.sin (B / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (B / 2)]
  have hsX' : Real.cos (X / 2) ^ 2 = 1 - Real.sin (X / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (X / 2)]
  ring_nf at hsA' hsB' hsX'
  rw [hsA', hsB', hsX']
  ring

private theorem two_mul_min_le_sin_pi {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2 * min x (1 - x) ≤ Real.sin (Real.pi * x) := by
  have hhalf (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1 / 2) :
      2 * y ≤ Real.sin (Real.pi * y) := by
    have hpy : 0 ≤ Real.pi * y := mul_nonneg Real.pi_pos.le hy
    have h := Real.mul_abs_le_abs_sin (x := Real.pi * y) (by
      rw [abs_of_nonneg hpy]
      linarith only [mul_le_mul_of_nonneg_left hy' Real.pi_pos.le])
    rw [abs_of_nonneg hpy, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpy
      (by linarith only [mul_le_mul_of_nonneg_left hy' Real.pi_pos.le, Real.pi_pos])),
      show 2 / Real.pi * (Real.pi * y) = 2 * y by field_simp] at h
    exact h
  by_cases h : x ≤ 1 / 2
  · rw [min_eq_left (by linarith : x ≤ 1 - x)]
    exact hhalf x hx h
  · rw [min_eq_right (by linarith : 1 - x ≤ x)]
    have hs : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    rw [← hs]
    exact hhalf _ (sub_nonneg.mpr hx') (by linarith)

private theorem lineSide_lineMap (a b : unitInterval) (z w : ℂ) (t : ℝ) :
    lineSide a b (AffineMap.lineMap z w t) = (1 - t) * lineSide a b z + t * lineSide a b w := by
  simp only [lineSide, det2, AffineMap.lineMap_apply_module, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

private theorem abs_lineSide_sub_le (a b : unitInterval) (z w : ℂ) :
    |lineSide a b z - lineSide a b w| ≤ 4 * dist z w := by
  let d : ℂ := (boundaryPoint b : ℂ) - boundaryPoint a
  have he : lineSide a b z - lineSide a b w = det2 d (z - w) := by
    simp only [lineSide, det2, d, Complex.sub_re, Complex.sub_im]
    ring
  have hd : ‖d‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans (by norm_num [BrownianAux.norm_boundaryPoint])
  rw [he, det2, dist_eq_norm]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul ((Complex.abs_re_le_norm d).trans hd)
    (Complex.abs_im_le_norm (z - w)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have h₂ := mul_le_mul ((Complex.abs_im_le_norm d).trans hd)
    (Complex.abs_re_le_norm (z - w)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  linarith

private theorem left_separation_of_nested
    {a b c e : unitInterval} (hbc : b < c) (hwidth : (e : ℝ) - a < 1)
    {p q : unitInterval × unitInterval}
    (hp : p ∈ Icc a b ×ˢ Icc c e) (hq : q ∈ Icc a b ×ˢ Icc c e)
    (hpq₁ : p.1 ≤ q.1) (hpq₂ : q.2 ≤ p.2) {t s : ℝ} (hs : s ∈ Icc 0 (1 / 2)) :
    let δ := min ((c : ℝ) - b) (1 - ((e : ℝ) - a))
    δ ^ 3 * ((q.1 : ℝ) - p.1) ≤ 8 *
      dist (AffineMap.lineMap (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) t)
        (AffineMap.lineMap (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) s) := by
  dsimp only
  let δ := min ((c : ℝ) - b) (1 - ((e : ℝ) - a))
  have hbcr : (b : ℝ) < c := hbc
  have hδ : 0 < δ := lt_min (sub_pos.mpr hbcr) (sub_pos.mpr hwidth)
  have hp₁ : (a : ℝ) ≤ p.1 := hp.1.1
  have hp₂ : (p.2 : ℝ) ≤ e := hp.2.2
  have hq₁ : (q.1 : ℝ) ≤ b := hq.1.2
  have hq₂ : (c : ℝ) ≤ q.2 := hq.2.1
  have hL : (p.1 : ℝ) ≤ q.1 := hpq₁
  have hR : (q.2 : ℝ) ≤ p.2 := hpq₂
  have hδl : δ ≤ (c : ℝ) - b := min_le_left _ _
  have hδr : δ ≤ 1 - ((e : ℝ) - a) := min_le_right _ _
  have hδ1 : δ ≤ 1 := hδl.trans (by linarith [c.2.2, b.2.1])
  have hsin (x : ℝ) (h₁ : δ ≤ x) (h₂ : δ ≤ 1 - x) :
      δ ≤ Real.sin (Real.pi * x) :=
    (show δ ≤ 2 * min x (1 - x) by linarith [le_min h₁ h₂]).trans
      (two_mul_min_le_sin_pi (hδ.le.trans h₁) (by linarith))
  have hsinL : δ * ((q.1 : ℝ) - p.1) ≤ Real.sin (Real.pi * ((q.1 : ℝ) - p.1)) := by
    let x := (q.1 : ℝ) - p.1
    have hx : 0 ≤ x := sub_nonneg.mpr hL
    have hx₁ : x ≤ 1 := by dsimp [x]; linarith [q.1.2.2, p.1.2.1]
    have hh₁ := mul_le_of_le_one_left hx hδ1
    have hh₂ : δ * x ≤ 1 - x := (mul_le_of_le_one_right hδ.le hx₁).trans (by
      dsimp [x]
      linarith)
    exact (show δ * x ≤ 2 * min x (1 - x) by
      linarith [le_min hh₁ hh₂, mul_nonneg hδ.le hx]).trans (two_mul_min_le_sin_pi hx hx₁)
  have hsin₁ : δ ≤ Real.sin (Real.pi * ((p.2 : ℝ) - p.1)) :=
    hsin _ (by linarith) (by linarith)
  have hsin₂ : δ ≤ Real.sin (Real.pi * ((p.2 : ℝ) - q.1)) :=
    hsin _ (by linarith) (by linarith)
  have hside₁ : δ ^ 3 * ((q.1 : ℝ) - p.1) ≤ endpointSide p.1 p.2 q.1 := by
    rw [side_eq_trig]
    have hsinL' := (mul_nonneg hδ.le (sub_nonneg.mpr hL)).trans hsinL
    have hh := mul_le_mul (mul_le_mul hsin₁ hsinL (mul_nonneg hδ.le (sub_nonneg.mpr hL))
      (hδ.le.trans hsin₁)) hsin₂ hδ.le
      (mul_nonneg (hδ.le.trans hsin₁) hsinL')
    have hprod : 0 ≤ Real.sin (Real.pi * ((p.2 : ℝ) - p.1)) *
        Real.sin (Real.pi * ((q.1 : ℝ) - p.1)) *
        Real.sin (Real.pi * ((p.2 : ℝ) - q.1)) :=
      mul_nonneg (mul_nonneg (hδ.le.trans hsin₁)
        ((mul_nonneg hδ.le (sub_nonneg.mpr hL)).trans hsinL)) (hδ.le.trans hsin₂)
    nlinarith only [hh, hprod]
  have hside₂ : 0 ≤ endpointSide p.1 p.2 q.2 := by
    rw [side_eq_trig]
    have hsin' (x : ℝ) (hlo : 0 ≤ x) (hhi : x ≤ 1) :
        0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hlo)
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi Real.pi_pos.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hδ.le.trans hsin₁))
      (hsin' _ (by linarith) (by linarith))) (hsin' _ (by linarith) (by linarith))
  let z := AffineMap.lineMap (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) t
  let w := AffineMap.lineMap (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) s
  have hz : lineSide p.1 p.2 z = 0 := by
    rw [lineSide_lineMap]
    simp only [lineSide, det2, sub_self, Complex.zero_im, Complex.zero_re, mul_zero]
    ring
  have hw : (δ ^ 3 * ((q.1 : ℝ) - p.1)) / 2 ≤ lineSide p.1 p.2 w := by
    rw [lineSide_lineMap]
    change _ ≤ (1 - s) * endpointSide p.1 p.2 q.1 + s * endpointSide p.1 p.2 q.2
    have hpos : 0 ≤ δ ^ 3 * ((q.1 : ℝ) - p.1) :=
      mul_nonneg (pow_nonneg hδ.le _) (sub_nonneg.mpr hL)
    have hh₁ := mul_le_mul (show (1 / 2 : ℝ) ≤ 1 - s by linarith [hs.2])
      hside₁ hpos (by linarith [hs.2])
    linarith only [hh₁, mul_nonneg hs.1 hside₂]
  have hd := abs_lineSide_sub_le p.1 p.2 w z
  rw [hz, sub_zero, dist_comm] at hd
  linarith only [hw, (le_abs_self _).trans hd]

private theorem dimH_chordUnion_of_transverse_band
    {K : Set (unitInterval × unitInterval)} {a b c e : unitInterval}
    (ha : 0 < a) (hbc : b < c) (he : e < 1)
    (hK : K ⊆ Icc a b ×ˢ Icc c e) (hnc : NonCrossingFamily K)
    (L : ℂ →L[ℝ] ℝ) {x y : ℝ} (hxy : x < y)
    (hband : ∀ p ∈ K, L (boundaryPoint p.1) ≤ x ∧ y ≤
      L (AffineMap.lineMap (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) (1 / 2 : ℝ))) :
    let E := (fun p : unitInterval × unitInterval => (p.1 : ℝ)) '' K
    0 < dimH E → dimH E + 1 ≤ dimH (⋃ p ∈ K, chord p.1 p.2) := by
  intro E hE
  classical
  let V : Set (ℝ × ℝ) := E ×ˢ Icc x y
  have hhit (z : V) : ∃ p : unitInterval × unitInterval, ∃ t : ℝ,
      p ∈ K ∧ (p.1 : ℝ) = z.1.1 ∧ t ∈ Icc 0 (1 / 2) ∧
        L (AffineMap.lineMap (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) t) = z.1.2 := by
    obtain ⟨p, hp, h₁⟩ := z.2.1
    let F (t : ℝ) := L (AffineMap.lineMap (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) t)
    have hF : Continuous F := L.continuous.comp AffineMap.lineMap_continuous
    obtain ⟨t, ht, h₂⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hF.continuousOn
      (show z.1.2 ∈ Icc (F 0) (F (1 / 2)) from
        ⟨(by simpa [F] using (hband p hp).1.trans z.2.2.1), z.2.2.2.trans (hband p hp).2⟩)
    exact ⟨p, t, hp, h₁, ht, h₂⟩
  choose p t hmem hfst ht hsnd using hhit
  let F (z : V) : ℂ := AffineMap.lineMap (boundaryPoint (p z).1 : ℂ)
    (boundaryPoint (p z).2 : ℂ) (t z)
  have hwidth : (e : ℝ) - a < 1 := by
    linarith [show (0 : ℝ) < a from ha, show (e : ℝ) < 1 from he]
  let δ := min ((c : ℝ) - b) (1 - ((e : ℝ) - a))
  have hδ : 0 < δ := lt_min (sub_pos.mpr (show (b : ℝ) < c from hbc)) (sub_pos.mpr hwidth)
  let C : ℝ≥0 := max (8 / δ ^ 3).toNNReal ‖L‖₊
  have h8 : 8 / δ ^ 3 ≤ (C : ℝ) := by
    exact (Real.coe_toNNReal _ (by positivity : 0 ≤ 8 / δ ^ 3)).symm.trans_le
      (show ((8 / δ ^ 3).toNNReal : ℝ) ≤ (C : ℝ) from le_max_left _ _)
  have hordered (u v : V) (huv : u.1.1 ≤ v.1.1) :
      dist u.1.1 v.1.1 ≤ (C : ℝ) * dist (F u) (F v) := by
    rcases huv.eq_or_lt with heq | hlt
    · rw [heq, dist_self]
      positivity
    have hlt' : (p u).1 < (p v).1 := by
      change ((p u).1 : ℝ) < (p v).1
      rwa [hfst, hfst]
    have hr := separated_endpoints_antitone ha hbc he hK hnc (hmem u) (hmem v) hlt'
    have hsep := left_separation_of_nested hbc hwidth (hK (hmem u)) (hK (hmem v))
      hlt'.le hr (t := t u) (ht v)
    change δ ^ 3 * (((p v).1 : ℝ) - (p u).1) ≤ 8 * dist (F u) (F v) at hsep
    rw [hfst, hfst] at hsep
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    calc
      v.1.1 - u.1.1 ≤ (8 * dist (F u) (F v)) / δ ^ 3 :=
        (le_div_iff₀ (pow_pos hδ _)).mpr (by linarith only [hsep])
      _ = (8 / δ ^ 3) * dist (F u) (F v) := by ring
      _ ≤ (C : ℝ) * dist (F u) (F v) :=
        mul_le_mul_of_nonneg_right h8 dist_nonneg
  have hF : AntilipschitzWith C F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    change max (dist u.1.1 v.1.1) (dist u.1.2 v.1.2) ≤ (C : ℝ) * dist (F u) (F v)
    refine max_le ?_ ?_
    · rcases le_total u.1.1 v.1.1 with huv | hvu
      · exact hordered u v huv
      · rw [dist_comm u.1.1 v.1.1, dist_comm (F u) (F v)]
        exact hordered v u hvu
    · have hh := L.lipschitzWith.dist_le_mul (F u) (F v)
      change dist (L (F u)) (L (F v)) ≤ ‖L‖ * dist (F u) (F v) at hh
      rw [show L (F u) = u.1.2 from hsnd u, show L (F v) = v.1.2 from hsnd v] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ ‖L‖₊)
        dist_nonneg)
  have hsub : F '' (univ : Set V) ⊆
      (Subtype.val : ClosedDisk → ℂ) '' (⋃ p ∈ K, chord p.1 p.2) := by
    rintro _ ⟨z, _, rfl⟩
    have hm := lineMap_mem_segment ℝ (boundaryPoint (p z).1 : ℂ)
      (boundaryPoint (p z).2 : ℂ) ⟨(ht z).1, (ht z).2.trans (by norm_num)⟩
    have hdisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (boundaryPoint (p z).1).2 (boundaryPoint (p z).2).2 hm
    exact ⟨⟨_, hdisk⟩, mem_iUnion₂.mpr ⟨p z, hmem z, hm⟩, rfl⟩
  have hd := hF.le_dimH_image (univ : Set V)
  have hiso := (isometry_subtype_coe (s := V)).dimH_image (univ : Set V)
  rw [image_univ, Subtype.range_coe] at hiso
  have hsub' := dimH_mono hsub
  rw [(isometry_subtype_coe (s := Metric.closedBall (0 : ℂ) 1)).dimH_image] at hsub'
  exact (dimH_prod_interval_lower E hE hxy).trans (hiso.trans_le (hd.trans hsub'))

private theorem exists_transverse_band {p : unitInterval × unitInterval}
    (hne : boundaryPoint p.1 ≠ boundaryPoint p.2) :
    ∃ (L : ℂ →L[ℝ] ℝ) (x y : ℝ), x < y ∧ ∃ O ∈ 𝓝 p,
      ∀ q ∈ O, L (boundaryPoint q.1) ≤ x ∧ y ≤
        L (AffineMap.lineMap (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ)
          (1 / 2 : ℝ)) := by
  let A : ℂ := boundaryPoint p.1
  let B : ℂ := boundaryPoint p.2
  let L := innerSL ℝ (B - A)
  have hAB : A ≠ B := fun h => hne (Subtype.ext h)
  have hL : L A < L B := by
    apply sub_pos.mp
    rw [← map_sub]
    change 0 < innerSL ℝ (B - A) (B - A)
    rw [innerSL_apply_apply]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr hAB.symm)
  let V (q : unitInterval × unitInterval) := L (boundaryPoint q.1)
  let W (q : unitInterval × unitInterval) :=
    L (AffineMap.lineMap (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) (1 / 2 : ℝ))
  have hVW : V p < W p := by
    change L A < L (AffineMap.lineMap A B (1 / 2 : ℝ))
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith
  obtain ⟨u, hu, hu'⟩ := exists_between hVW
  obtain ⟨v, hv, hv'⟩ := exists_between hu'
  have hc : Continuous (fun t : unitInterval => (boundaryPoint t : ℂ)) :=
    continuous_subtype_val.comp lipschitzWith_boundaryPoint.continuous
  have hVc : Continuous V := L.continuous.comp (hc.comp continuous_fst)
  have hWc : Continuous W := by
    simp only [W, AffineMap.lineMap_apply_module]
    exact L.continuous.comp (((hc.comp continuous_fst).const_smul _).add
      ((hc.comp continuous_snd).const_smul _))
  refine ⟨L, u, v, hv, {q | V q < u} ∩ {q | v < W q}, ?_, ?_⟩
  · exact inter_mem ((isOpen_lt hVc continuous_const).mem_nhds hu)
      ((isOpen_lt continuous_const hWc).mem_nhds hv')
  · intro q hq
    exact ⟨hq.1.le, hq.2.le⟩

/-- The separated chord union contains transverse copies of intervals over the left projection,
locally on pairs of endpoint arcs. -/
private theorem dimH_separatedChordUnion_lower {K : Set (unitInterval × unitInterval)}
    {a b c e : unitInterval} (ha : 0 < a) (hbc : b < c) (he : e < 1)
    (hK : K ⊆ Icc a b ×ˢ Icc c e) (hnc : NonCrossingFamily K) :
    let E := (fun p : unitInterval × unitInterval => (p.1 : ℝ)) '' K
    0 < dimH E → dimH E + 1 ≤ dimH (⋃ p ∈ K, chord p.1 p.2) := by
  classical
  intro E hE
  let U := ⋃ p ∈ K, chord p.1 p.2
  let G (p : unitInterval × unitInterval) :=
    fun (L : ℂ →L[ℝ] ℝ) (x y : ℝ) (O : Set (unitInterval × unitInterval)) =>
      x < y ∧ O ∈ 𝓝 p ∧ ∀ q ∈ O, L (boundaryPoint q.1) ≤ x ∧ y ≤
        L (AffineMap.lineMap (boundaryPoint q.1 : ℂ) (boundaryPoint q.2 : ℂ) (1 / 2 : ℝ))
  have hf (p) (hp : p ∈ K) : ∃ L x y O, G p L x y O := by
    have h₁ : 0 < p.1 := ha.trans_le (hK hp).1.1
    have h₂ : p.1 < p.2 := (hK hp).1.2.trans_lt (hbc.trans_le (hK hp).2.1)
    have hp₂ : p.2 < 1 := (hK hp).2.2.trans_lt he
    have hne : boundaryPoint p.1 ≠ boundaryPoint p.2 := by
      intro h
      have hgeom := dist_boundaryPoint_eq p.1 p.2
      rw [h, dist_self] at hgeom
      have hsin : Real.sin (Real.pi * ((p.1 : ℝ) - p.2)) < 0 := by
        apply Real.sin_neg_of_neg_of_neg_pi_lt
        · have hh : (p.1 : ℝ) < p.2 := h₂
          exact mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.mpr hh)
        · have hh : (0 : ℝ) < p.1 := h₁
          have hj : (p.2 : ℝ) < 1 := hp₂
          nlinarith only [mul_lt_mul_of_pos_left (show -1 < (p.1 : ℝ) - p.2 by linarith)
            Real.pi_pos]
      linarith [abs_pos.mpr hsin.ne]
    obtain ⟨L, x, y, hxy, O, hO, hband⟩ := exists_transverse_band hne
    exact ⟨L, x, y, O, hxy, hO, hband⟩
  choose L x y O hO using fun p : K => hf p.1 p.2
  let T (p : K) : Set K := Subtype.val ⁻¹' O p
  have hT (p : K) : T p ∈ 𝓝[univ] p := by
    rw [nhdsWithin_univ]
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds (hO p).2.1
  obtain ⟨s, _, hsc, hs⟩ := countable_cover_nhdsWithin
    (f := T) (s := univ) (fun p _ => hT p)
  let E' (p : K) := (fun q : unitInterval × unitInterval => (q.1 : ℝ)) '' (K ∩ O p)
  have hE' : E = ⋃ p ∈ s, E' p := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hqO⟩ := mem_iUnion₂.mp (hs (mem_univ (⟨q, hq⟩ : K)))
      exact mem_iUnion₂.mpr ⟨p, hp, q, ⟨hq, hqO⟩, rfl⟩
    · intro hr
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_iUnion₂.mp hr
      exact ⟨q, hq.1, rfl⟩
  have hlocal (p : K) (hp : 0 < dimH (E' p)) : dimH (E' p) + 1 ≤ dimH U := by
    refine (dimH_chordUnion_of_transverse_band ha hbc he
      (fun _ h => hK h.1) (fun _ hu _ hv => hnc _ hu.1 _ hv.1)
      (L p) (hO p).1 (fun q hq => (hO p).2.2 q hq.2) hp).trans (dimH_mono ?_)
    intro z hz
    obtain ⟨q, hq, hz⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨q, hq.1, hz⟩
  have hU : 1 ≤ dimH U := by
    obtain ⟨p, _, hp⟩ : ∃ p ∈ s, 0 < dimH (E' p) := by
      by_contra! hn
      rw [hE', dimH_bUnion hsc] at hE
      exact hE.not_ge (iSup₂_le hn)
    exact le_trans (by simp) (hlocal p hp)
  have hbound : dimH E ≤ dimH U - 1 := by
    rw [hE', dimH_bUnion hsc]
    refine iSup₂_le fun p _ => ?_
    by_cases hp : 0 < dimH (E' p)
    · exact ENNReal.le_sub_of_add_le_left (by simp) (by simpa [add_comm] using hlocal p hp)
    · rw [nonpos_iff_eq_zero.mp (le_of_not_gt hp)]
      exact bot_le
  calc
    dimH E + 1 ≤ (dimH U - 1) + 1 := by gcongr
    _ = _ := tsub_add_cancel_of_le hU

/-- A countable cover of the nondegenerate chords bounds the coding, including the circle. -/
private theorem dimH_codedSet_le_of_countable_chordCover
    {ι : Type*} [Countable ι] {K : Set (unitInterval × unitInterval)}
    (K' : ι → Set (unitInterval × unitInterval)) {d : ℝ≥0}
    (hcover : ∀ p ∈ K, boundaryPoint p.1 ≠ boundaryPoint p.2 →
      ∃ i, ∃ q ∈ K' i, chord p.1 p.2 = chord q.1 q.2)
    (hdim : ∀ i, dimH (⋃ p ∈ K' i, chord p.1 p.2) ≤ (↑(d + 1) : ℝ≥0∞)) :
    dimH (codedSet K) ≤ (↑(d + 1) : ℝ≥0∞) := by
  let S := range boundaryPoint
  let U (i : ι) := ⋃ p ∈ K' i, chord p.1 p.2
  have hS : dimH S ≤ 1 := by
    change dimH (range boundaryPoint) ≤ 1
    rw [← image_univ, dimH_boundaryPoint_image, ← isometry_subtype_coe.dimH_image]
    exact (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
  have hsub : codedSet K ⊆ S ∪ ⋃ i, U i := by
    intro z hz
    rcases hz with hz | hz
    · left
      change (z : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint 0 : ℂ) at hz
      rw [segment_same, mem_singleton_iff] at hz
      exact ⟨0, Subtype.ext hz.symm⟩
    obtain ⟨p, hp, hz⟩ := mem_iUnion₂.mp hz
    by_cases he : boundaryPoint p.1 = boundaryPoint p.2
    · left
      change (z : ℂ) ∈ segment ℝ (boundaryPoint p.1 : ℂ) (boundaryPoint p.2 : ℂ) at hz
      rw [← he, segment_same, mem_singleton_iff] at hz
      exact ⟨p.1, Subtype.ext hz.symm⟩
    · obtain ⟨i, q, hi, hEq⟩ := hcover p hp he
      exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨q, hi, hEq ▸ hz⟩⟩)
  refine (dimH_mono hsub).trans ?_
  rw [dimH_union, dimH_iUnion]
  exact max_le (hS.trans (by simp)) (iSup_le hdim)

/-- A disk subset of Hausdorff dimension below two has empty relative interior. -/
private theorem interior_eq_empty_of_dimH_lt_two {S : Set ClosedDisk} (hS : dimH S < 2) :
    interior S = ∅ := by
  let B : Set ClosedDisk := (Subtype.val : ClosedDisk → ℂ) ⁻¹' Metric.ball 0 1
  have hdense : Dense B := by
    intro z
    rw [closure_subtype]
    have hB : (Subtype.val : ClosedDisk → ℂ) '' B = Metric.ball 0 1 := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe]
      exact inter_eq_left.mpr Metric.ball_subset_closedBall
    rw [hB, closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact z.2
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨w, hwB, hwS⟩ := hdense.exists_mem_open isOpen_interior ⟨z, hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hwS)
  have hw : (w : ℂ) ∈ Metric.ball (0 : ℂ) 1 := hwB
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hw)
  have hsub : Metric.ball (w : ℂ) (min ε δ) ⊆ (Subtype.val : ClosedDisk → ℂ) '' S := by
    intro y hy
    rw [Metric.mem_ball, lt_min_iff] at hy
    have hnorm : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall
      (hδB (Metric.mem_ball.mpr hy.2))
    exact ⟨⟨y, hnorm⟩, hball (Metric.mem_ball.mpr hy.1), rfl⟩
  have hle := dimH_mono hsub
  rw [Real.dimH_of_mem_nhds (Metric.ball_mem_nhds _ (lt_min hε hδ)),
    Complex.finrank_real_complex, isometry_subtype_coe.dimH_image] at hle
  exact hS.not_ge (by simpa using hle)

end BGW.Laminations.StableLaminationDimension
