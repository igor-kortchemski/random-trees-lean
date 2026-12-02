/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExcursionHeightJumpClassesAuxRecords
import BGW.StableTrees.ExcursionHeightJumpClassesAuxLimits
import BGW.StableTrees.ExcursionHeightJumpClassesAuxSupport
import BGW.StableTrees.ExcursionHeightJumpClassesAuxReturn
import BGW.StableTrees.HeightBridgesErasedClock
import BGW.StableTrees.StableExcursionSupportPath
import BGW.StableTrees.ExcursionHeightJumpClassesAuxAtom

/-!
# Height geometry in the first-return window

The fresh exploration has zero height exactly at a running-infimum record.
Above the pre-jump value, the continuous height adds the fresh height. Beyond
the return, records at strictly lower levels erase more than the terminal atom.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.ExcursionHeightJumpClasses

private theorem topHeight_zero : topHeight (0 : Measure ℝ≥0) = 0 := by
  have he : {h : ℝ≥0 | ∀ ε : ℝ, 0 < ε →
      0 < (0 : Measure ℝ≥0) (Metric.ball h ε)} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (lt_irrefl (0 : ℝ≥0∞)) (hx 1 one_pos)
  rw [topHeight, he, csSup_empty]
  rfl

private theorem heightLoc_eq_zero_iff_record (θ : ℝ) (g : DLoc) (r : ℝ≥0)
    (htop : (topHeight (exploration θ g r) : ℝ) = heightLoc θ g r)
    (habove : exploration θ g r (Ioi (heightLoc θ g r).toNNReal) = 0)
    (hroot : exploration θ g r {0} = 0) :
    heightLoc θ g r = 0 ↔ g.1 r = runningInfLoc g r := by
  have hmass : exploration θ g r univ = 0 ↔ g.1 r = runningInfLoc g r := by
    rw [exploration_univ, futureInf_zero_eq_runningInf, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact ⟨fun h => le_antisymm h (runningInfLoc_le_eval g r ⟨r, le_rfl⟩), Eq.le⟩
  rw [← hmass]
  constructor
  · intro h
    rw [h, Real.toNNReal_zero] at habove
    have he : ({0} : Set ℝ≥0) ∪ Ioi 0 = univ := by
      ext x
      simp only [mem_union, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
      exact (eq_or_lt_of_le (zero_le : 0 ≤ x)).imp Eq.symm id
    rw [← he]
    exact measure_union_null hroot habove
  · intro h
    rw [Measure.measure_univ_eq_zero.mp h, topHeight_zero, NNReal.coe_zero] at htop
    exact htop.symm

/-- Record equivalence and infinitely many records hold on the same stopped return window. -/
theorem ae_largeJumpTime_record_window {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
      let t := (S f).toNNReal
      let g := DLoc.shiftAt S f
      let J := (physicalJumpSize f t).toNNReal
      ∃ d : ℝ≥0, 0 < d ∧ firstHitBelow J g = (d : WithTop ℝ≥0) ∧
        f.1 (t + d) = Function.leftLim f.1 t ∧
        (∀ r ∈ Icc (0 : ℝ≥0) d, heightLoc θ f t ≤ heightLoc θ f (t + r) ∧
          (heightLoc θ f (t + r) = heightLoc θ f t ↔ g.1 r = runningInfLoc g r)) ∧
        Set.Infinite {r : ℝ≥0 | r ∈ Ioo 0 d ∧ g.1 r = runningInfLoc g r ∧
          heightLoc θ f (t + r) = heightLoc θ f t} := by
  have h : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hS := isStoppingTime_largeJumpTime hu (n + 1)
  filter_upwards [ae_largeJumpTime_distinct_records h hu n,
    ae_shiftAt_of_ae h hS (ae_topHeight_all_of_upper_bounds hθ),
    ae_shiftAt_of_ae h hS (ae_exploration_above_heightLoc_all h),
    ae_shiftAt_of_ae h hS (ae_exploration_no_root_atom h)] with f hrec htop hupp hroot
  intro hfin
  obtain ⟨d, hd, hhit, hval, hadd, hinf⟩ := hrec hfin
  refine ⟨d, hd, hhit, hval, ?_, hinf⟩
  intro r hr
  have he := hadd r hr
  rw [he]
  refine ⟨le_add_of_nonneg_right (heightLoc_nonneg θ _ _), ?_⟩
  rw [add_eq_left]
  exact heightLoc_eq_zero_iff_record θ _ r
    (htop hfin (hupp hfin) r) (hupp hfin r) (hroot hfin r)

private theorem topHeight_eraseMass_lt_of_atom_lt {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ]
    {H : ℝ≥0} (hH : 0 < H) (hupper : ρ (Ioi H) = 0) {m : ℝ≥0∞}
    (hm : ρ {H} < m) : topHeight (eraseMass m ρ) < H := by
  obtain ⟨R, hR, hcut, hlim⟩ := dense_isRationalTime.exists_seq_strictMono_tendsto_of_lt hH
  have hi : (⋂ n, Ioi (R n)) = Ici H := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    exact ⟨fun h => le_of_tendsto hlim (Eventually.of_forall fun n => (h n).le),
      fun h n => (hcut n).1.2.trans_le h⟩
  have hatom : ρ (Ici H) = ρ {H} := by
    rw [show Ici H = {H} ∪ Ioi H by
      ext x
      simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => h.eq_or_lt.imp Eq.symm id, fun h => h.elim (fun h => h.symm.le) le_of_lt⟩]
    exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hupper, add_zero]))
      (measure_mono subset_union_left)
  have ht := tendsto_measure_iInter_atTop (μ := ρ)
    (fun n : ℕ => (measurableSet_Ioi (a := R n)).nullMeasurableSet)
    (fun _ _ h => Ioi_subset_Ioi (hR.monotone h)) ⟨0, measure_ne_top ρ _⟩
  rw [hi, hatom] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_lt_nhds hm)).exists
  have hm0 : m ≠ 0 := (zero_le.trans_lt hm).ne'
  have hcut' : eraseCut m ρ ≤ R n := csInf_le' (show ρ (Ioi (R n)) ≤ m from hn.le)
  have hz : eraseMass m ρ (Ioi (R n)) = 0 := by
    rw [eraseMass, ite_eq_right hm0, Measure.add_apply, Measure.restrict_apply measurableSet_Ioi,
      Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
      indicator_of_notMem (show eraseCut m ρ ∉ Ioi (R n) from not_lt.mpr hcut')]
    have he : Ioi (R n) ∩ Iio (eraseCut m ρ) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => (hx.1.trans hx.2).not_ge hcut'
    simp only [he, measure_empty, smul_zero, add_zero]
  exact (csSup_le' (fun _ hx => support_le_of_mass_above_zero hz hx)).trans_lt (hcut n).1.2

/-- Once the stopped restart identities hold, there is a height drop in every right
neighborhood of the first return. -/
theorem ae_largeJumpTime_right_drop {θ : ℝ} (hθ : 1 < θ ∧ θ < 2)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), S f < ⊤ →
      let t := (S f).toNNReal
      let g := DLoc.shiftAt S f
      let J := (physicalJumpSize f t).toNNReal
      (∀ r : ℝ≥0, exploration θ f (t + r) =
        concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g r 0))) (exploration θ f t))
          (exploration θ g r)) →
      ∀ d : ℝ≥0, firstHitBelow J g = (d : WithTop ℝ≥0) → ∀ r > d,
        ∃ v ∈ Icc d r, heightLoc θ f (t + v) < heightLoc θ f t := by
  let S : DLoc → ℝ≥0∞ := fun f => largeJumpTime f u (n + 1)
  have h : 1 < θ ∧ θ ≤ 2 := ⟨hθ.1, hθ.2.le⟩
  have hS := isStoppingTime_largeJumpTime hu (n + 1)
  filter_upwards [ae_largeJumpTime_firstHit_eq_passage h hu n,
    ae_shiftAt_of_ae h hS (ae_passageTime_eq_firstPassageBelow h),
    ae_shiftAt_of_ae h hS (ae_creeping_passageTime h),
    ae_shiftAt_of_ae h hS (ae_isCadlag_monotone_passage h),
    ae_exploration_above_heightLoc_all h, ae_topHeight_all_of_upper_bounds hθ,
    ae_exploration_raw_jump_atom h, ae_heightLoc_eq_height_at_jumps h, ae_height_pos_at_jumps h]
      with f hf hT hc hcag hupp htop ha hH hpos
  intro hfin
  dsimp only
  intro hconcat d hd r hdr
  let t := (S f).toNNReal
  let g := DLoc.shiftAt S f
  let J := (physicalJumpSize f t).toNNReal
  let H := (heightLoc θ f t).toNNReal
  have hJ : 0 < physicalJumpSize f t :=
    hu.trans (physicalJumpSize_largeJumpTime_succ hu f n (ne_of_lt hfin))
  have hj : Function.leftLim f.1 t < f.1 t := sub_pos.mp hJ
  have ht : 0 < t := by
    by_contra! hb
    have he : t = 0 := le_antisymm hb zero_le
    rw [he, leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from fun _ => zero_le)] at hj
    exact (lt_irrefl _) hj
  have hHp : 0 < H := Real.toNNReal_pos.mpr ((hH t ht hj).symm ▸ hpos t hj)
  have hAtom : exploration θ f t {H} = ENNReal.ofReal (physicalJumpSize f t) := by
    change exploration θ f t {(heightLoc θ f t).toNNReal} = _
    rw [hH t ht hj]
    exact ha t hj
  have hd' : d = passageTime J g := WithTop.coe_injective (hd.symm.trans (hf hfin))
  have hT' := (hT hfin).1
  have hc' := hc hfin
  have hmono := strictMono_passageTime_of_creeping hT' hc'
  have hnear : ∀ᶠ x : ℝ≥0 in 𝓝[>] J, (passageTime x g : ℝ) < (r : ℝ) :=
    ((hcag hfin).1.isRightContinuous J).eventually
      (eventually_lt_nhds (NNReal.coe_lt_coe.mpr (show passageTime J g < r from hd' ▸ hdr)))
  obtain ⟨z, hz, hwin⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one J)).mp hnear
  obtain ⟨x, hx, hxz⟩ : ∃ x : ℝ≥0, J < x ∧ x < z := exists_between hz
  let v := passageTime x g
  have hv₁ : d ≤ v := hd'.trans_le (hmono hx).le
  have hv₂ : v ≤ r := (NNReal.coe_lt_coe.mp (hwin ⟨hx, hxz⟩)).le
  have hI : futureInf g v 0 = -(x : ℝ) := by
    rw [futureInf_zero_eq_runningInf]
    exact runningInfLoc_eq_of_firstPassageBelow_eq_coe (hT' x) (hc' x)
  have hz0 : exploration θ g v = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [exploration_univ, show g.1 v = -(x : ℝ) from hc' x, hI, sub_self, ENNReal.ofReal_zero]
  let m := ENNReal.ofReal (x : ℝ)
  have hm : exploration θ f t {H} < m := by
    rw [hAtom]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg hJ.le |>.mpr
    exact (Real.coe_toNNReal _ hJ.le).symm.trans_lt (NNReal.coe_lt_coe.mpr hx)
  let : IsFiniteMeasure (exploration θ f t) := ⟨by
    rw [exploration_univ]
    exact ENNReal.ofReal_lt_top⟩
  have hdrop := topHeight_eraseMass_lt_of_atom_lt hHp (hupp t) hm
  have he := hconcat v
  change exploration θ f (t + v) =
    concatAbove (eraseMass (ENNReal.ofReal (-(futureInf g v 0))) (exploration θ f t))
      (exploration θ g v) at he
  rw [hI, neg_neg, hz0, concatAbove, Measure.map_zero, add_zero] at he
  refine ⟨v, ⟨hv₁, hv₂⟩, ?_⟩
  have hval := htop hupp (t + v)
  rw [he] at hval
  rw [← hval, ← Real.coe_toNNReal _ (heightLoc_nonneg θ f t)]
  exact NNReal.coe_lt_coe.mpr hdrop

end BGW.StableTrees.ExcursionHeightJumpClasses
