/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.ExhaustionBasic
public import BGW.StableTrees.SupremumLocalTimeIdent
import BGW.StableTrees.HeightProcessContact
/-!
# Geometry of the ascending inverse clock

Clock plateaux contain no supremum increase before their right endpoint. This includes
the initial endpoint and identifies left limits under the inverse clock.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical
open BGW.Skorokhod BGW.StableTrees

namespace BGW.StableTrees.Exhaustion

/-- No supremum increase inside a flat clock interval, including its initial jump. A jump at its
    right endpoint
is allowed. The statement includes all intervals simultaneously. -/
private theorem ae_supRunning_eq_leftLim_on_clock_plateau {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ s u t : ℝ≥0,
      s ≤ u → u < t → supLocalTime θ f s = supLocalTime θ f t →
        supRunning f u = Function.leftLim (supRunning f) s := by
  have hq : ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc), ∀ q : ℚ,
      DLoc.strictPassageAbove (((q : ℝ).toNNReal : ℝ≥0) : ℝ) f < ⊤ →
        ∀ v : ℝ≥0, 0 < v →
          supLocalTime θ f (ENNReal.toNNReal
            (DLoc.strictPassageAbove (((q : ℝ).toNNReal : ℝ≥0) : ℝ) f)) <
          supLocalTime θ f (ENNReal.toNNReal
            (DLoc.strictPassageAbove (((q : ℝ).toNNReal : ℝ≥0) : ℝ) f) + v) :=
    ae_all_iff.mpr (fun q => ae_clock_increases_after_passage hθ (q : ℝ).toNNReal)
  filter_upwards [hq, ae_supLocalTime_spec hθ, ae_eval_zero_stableLocalLaw hθ]
    with f hq hM h0
  intro s u t hsu hut hflat
  have hleft : Function.leftLim (supRunning f) s ≤ supRunning f s :=
    (monotone_supRunning f).leftLim_le le_rfl
  apply le_antisymm _ (hleft.trans (monotone_supRunning f hsu))
  by_contra hn
  have hsuS : Function.leftLim (supRunning f) s < supRunning f u := lt_of_not_ge hn
  obtain ⟨q, hsq, hqu⟩ := exists_rat_btwn hsuS
  have hS0 : 0 ≤ Function.leftLim (supRunning f) s := by
    have hzero : supRunning f 0 = 0 := by rw [supRunning_zero, h0]
    by_cases hs : 0 < s
    · exact hzero ▸ (monotone_supRunning f).le_leftLim hs
    · have he : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
      have hb : Function.leftLim (supRunning f) (0 : ℝ≥0) = supRunning f 0 :=
        leftLim_eq_of_isBot (f := supRunning f) (a := (0 : ℝ≥0)) (fun _ => bot_le)
      rw [he, hb, hzero]
  have hq0 : 0 ≤ (q : ℝ) := hS0.trans hsq.le
  have hqc : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
  obtain ⟨v, hv⟩ : ∃ v : Iic u, (q : ℝ) < f.1 v := by
    by_contra h
    have hh : supRunning f u ≤ (q : ℝ) := supRunning_le f u (fun v => by
      exact le_of_not_gt (fun hv => h ⟨v, hv⟩))
    exact (not_le_of_gt hqu) hh
  let τ := DLoc.strictPassageAbove (q : ℝ) f
  have hτv : τ ≤ (v : ℝ≥0∞) :=
    iInf_le_of_le (v : ℝ≥0) (iInf_le _ hv)
  have hfin : τ < ⊤ := hτv.trans_lt ENNReal.coe_lt_top
  let a : ℝ≥0 := ENNReal.toNNReal τ
  have he : τ = (a : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
  have hau : a ≤ u := by
    have hh : (a : ℝ≥0∞) ≤ (u : ℝ≥0∞) := he ▸ hτv.trans (WithTop.coe_le_coe.mpr v.2)
    exact ENNReal.coe_le_coe.mp hh
  have hsa : s ≤ a := by
    by_contra h
    have hh : τ < (s : ℝ≥0∞) := by rw [he]; exact ENNReal.coe_lt_coe.mpr (lt_of_not_ge h)
    obtain ⟨r, hr0, hrs, hval⟩ := (DLoc.strictPassageAbove_lt_iff (q : ℝ) f s).mp hh
    have hrs' : (r : ℝ).toNNReal < s :=
      (Real.toNNReal_lt_iff_lt_coe (by exact_mod_cast hr0)).mpr hrs
    have hh := (eval_le_supRunning f (u := (r : ℝ).toNNReal) le_rfl).trans
      ((monotone_supRunning f).le_leftLim hrs')
    exact (not_lt_of_ge (hh.trans hsq.le)) hval
  have hat : a < t := hau.trans_lt hut
  have hinc := hq q
  rw [hqc] at hinc
  have hi := hinc hfin (t - a) (tsub_pos_iff_lt.mpr hat)
  rw [add_tsub_cancel_of_le hat.le] at hi
  have hle := hM.2.1 hsa
  rw [hflat] at hle
  exact (not_le_of_gt hi) hle


/-- A strictly increasing time change approaches its positive-level left limit from below. -/
private theorem strictMono_tendsto_leftLim {A : ℝ≥0 → ℝ≥0} (hA : StrictMono A)
    (z : ℝ≥0) :
    Tendsto A (𝓝[<] z) (𝓝[<] (Function.leftLim A z)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hA.monotone.tendsto_leftLim z, ?_⟩
  filter_upwards [show ∀ᶠ u : ℝ≥0 in 𝓝[<] z, u < z from
    self_mem_nhdsWithin] with u hu
  obtain ⟨v, huv, hvz⟩ := exists_between hu
  exact (hA huv).trans_le (hA.monotone.le_leftLim hvz)

/-- Continuous clock inversion and plateau control identify the ladder-height left limit,
including both endpoints of every inverse-clock gap. -/
private theorem leftLim_comp_inverse {M S : ℝ≥0 → ℝ} {A : ℝ≥0 → ℝ≥0}
    (hM : Continuous M) (hS : Monotone S) (hA : StrictMono A)
    (hinv : ∀ z, M (A z) = z)
    (hflat : ∀ s u t : ℝ≥0, s ≤ u → u < t → M s = M t →
      S u = Function.leftLim S s)
    {z : ℝ≥0} (hz : 0 < z) :
    Function.leftLim (S ∘ A) z = Function.leftLim S (A z) := by
  let a := Function.leftLim A z
  let : (𝓝[<] z).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hz⟩
  have hlimA := strictMono_tendsto_leftLim hA z
  have hlimB := (hS.tendsto_leftLim a).comp hlimA
  have heq : Function.leftLim (S ∘ A) z = Function.leftLim S a :=
    tendsto_nhds_unique ((hS.comp hA.monotone).tendsto_leftLim z) hlimB
  have hMa : M a = z := by
    have hh := hM.continuousAt.tendsto.comp (hA.monotone.tendsto_leftLim z)
    have he : (fun u => M (A u)) = (fun u : ℝ≥0 => (u : ℝ)) := funext hinv
    change Tendsto (fun u => M (A u)) _ _ at hh
    rw [he] at hh
    exact tendsto_nhds_unique hh
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have ha : a ≤ A z := hA.monotone.leftLim_le le_rfl
  rw [heq]
  rcases ha.eq_or_lt with he | ha
  · rw [he]
  · have hp : ∀ᶠ u in 𝓝[<] (A z), S u = Function.leftLim S a := by
      filter_upwards [Ioo_mem_nhdsLT ha] with u hu
      exact hflat a u (A z) hu.1.le hu.2 (hMa.trans (hinv z).symm)
    have hAz : 0 < A z := (bot_le : 0 ≤ a).trans_lt ha
    let : (𝓝[<] (A z)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hAz⟩
    exact (tendsto_nhds_unique (hS.tendsto_leftLim (A z))
      (tendsto_const_nhds.congr' (hp.mono fun _ h => h.symm))).symm

/-- The actual ladder times are strictly increasing and their height jumps are the
supremum jumps at those times, on one common full-measure event. -/
theorem ae_ladder_jump_geometry {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∀ᵐ f ∂(stableLocalLaw θ : Measure DLoc),
      StrictMono (fun z => supLadderTime θ z f) ∧
      ∀ z : ℝ≥0, 0 < z →
        Function.leftLim (fun u => supLadderHeight θ u f) z =
          Function.leftLim (supRunning f) (supLadderTime θ z f) := by
  filter_upwards [ae_supLocalTime_spec hθ, ae_supLadder_spec hθ,
    ae_supRunning_eq_leftLim_on_clock_plateau hθ] with f hM hA hp
  have hs : StrictMono (fun z => supLadderTime θ z f) := by
    intro u v huv
    apply lt_of_not_ge
    intro hvu
    have hh := hM.2.1 hvu
    rw [hA.2.2.2.2.2 u, hA.2.2.2.2.2 v] at hh
    exact (not_le_of_gt (show (u : ℝ) < v by exact_mod_cast huv)) hh
  refine ⟨hs, fun z hz => ?_⟩
  exact leftLim_comp_inverse hM.2.2.1 (monotone_supRunning f) hs hA.2.2.2.2.2 hp hz

end BGW.StableTrees.Exhaustion
