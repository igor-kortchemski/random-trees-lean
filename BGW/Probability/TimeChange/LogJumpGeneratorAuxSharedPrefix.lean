/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.LogJumpGeneratorAuxProcessBase
import BGW.Skorokhod.MeasurableLaws

/-!
# Measurable cutoff exits and coincidence of shared jump prefixes
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BGW.Probability.TimeChange.LogJumpApproximationSharedPrefix

open BGW.Skorokhod

private noncomputable def cutoffExit {T : ℝ≥0} (R : ℝ) (p : D (T : ℝ) ℝ) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ _ht : t ≠ ⊤,
    ∃ hT : t.toReal ≤ (T : ℝ), R < |p ⟨t.toReal, ENNReal.toReal_nonneg, hT⟩|}

private theorem cutoffExit_le {T : ℝ≥0} {R : ℝ} {p : D (T : ℝ) ℝ}
    (t : Icc (0 : ℝ) (T : ℝ)) (ht : R < |p t|) : cutoffExit R p ≤ ENNReal.ofReal t.1 := by
  have hreal : (ENNReal.ofReal t.1).toReal = t.1 := ENNReal.toReal_ofReal t.2.1
  apply sInf_le
  have htT : (ENNReal.ofReal t.1).toReal ≤ (T : ℝ) := by rw [hreal]; exact t.2.2
  refine ⟨ENNReal.ofReal_ne_top, htT, ?_⟩
  rw [show (⟨(ENNReal.ofReal t.1).toReal, ENNReal.toReal_nonneg, htT⟩ :
    Icc (0 : ℝ) (T : ℝ)) = t from Subtype.ext hreal]
  exact ht

private theorem cutoffExit_eq_iInf {T : ℝ≥0} (R : ℝ) (p : D (T : ℝ) ℝ) :
    cutoffExit R p =
      (if R < |p ⟨T, T.coe_nonneg, le_rfl⟩| then (T : ℝ≥0∞) else ⊤) ⊓
        ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)},
          if R < |p ⟨(q.1 : ℝ), q.2⟩| then ENNReal.ofReal (q.1 : ℝ) else ⊤ := by
  classical
  apply le_antisymm
  · apply le_inf
    · split_ifs with h
      · simpa only [ENNReal.ofReal_coe_nnreal] using cutoffExit_le _ h
      · exact le_top
    · apply le_iInf
      intro q
      split_ifs with h
      · exact cutoffExit_le _ h
      · exact le_top
  · apply le_sInf
    rintro a ⟨ha, haT, hpa⟩
    let t : Icc (0 : ℝ) (T : ℝ) := ⟨a.toReal, ENNReal.toReal_nonneg, haT⟩
    by_cases ht : a.toReal = (T : ℝ)
    · have he : t = ⟨T, T.coe_nonneg, le_rfl⟩ := Subtype.ext ht
      rw [show a = (T : ℝ≥0∞) by
        rw [← ENNReal.ofReal_toReal ha, ht, ENNReal.ofReal_coe_nnreal]]
      exact inf_le_left.trans (by rw [ite_eq_left (he ▸ hpa)])
    · by_contra! hlt
      let b : ℝ≥0∞ :=
        (if R < |p ⟨T, T.coe_nonneg, le_rfl⟩| then (T : ℝ≥0∞) else ⊤) ⊓
          ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)},
            if R < |p ⟨(q.1 : ℝ), q.2⟩| then ENNReal.ofReal (q.1 : ℝ) else ⊤
      change a < b at hlt
      have hcont : ContinuousWithinAt (fun s => |p s|) (Ioi t) t :=
        (isCadlag p).isRightContinuous t |>.abs
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.continuousWithinAt_iff.mp hcont (|p t| - R) (sub_pos.mpr hpa)
      have htT : a.toReal < T := lt_of_le_of_ne haT ht
      have hε : ∃ u : ℝ, a.toReal < u ∧ ENNReal.ofReal u < b := by
        by_cases hb : b = ⊤
        · exact ⟨a.toReal + 1, by linarith, hb ▸ ENNReal.ofReal_lt_top⟩
        · have htob := (ENNReal.toReal_lt_toReal ha hb).2 hlt
          refine ⟨(a.toReal + b.toReal) / 2, by linarith, ?_⟩
          calc
            _ < ENNReal.ofReal b.toReal :=
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 (by linarith)
            _ = b := ENNReal.ofReal_toReal hb
      obtain ⟨u, hu, hub⟩ := hε
      obtain ⟨q, hq, hqu⟩ := exists_rat_btwn
        (lt_min (lt_min htT (lt_add_of_pos_right _ hδ)) hu)
      have hqt : (q : ℝ) < T := hqu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      let s : Icc (0 : ℝ) (T : ℝ) :=
        ⟨q, ENNReal.toReal_nonneg.trans hq.le, hqt.le⟩
      have hs : s ∈ Ioi t := hq
      have hd : dist s t < δ := by
        change dist (q : ℝ) a.toReal < δ
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq)]
        have hqδ := hqu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        linarith
      have hps : R < |p s| := by
        have hc := hclose hs hd
        rw [Real.dist_eq, abs_sub_lt_iff] at hc
        linarith [hc.2]
      let i : {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)} := ⟨q, s.2⟩
      have hbi : b ≤ ENNReal.ofReal (q : ℝ) := by
        apply inf_le_right.trans
        apply iInf_le_of_le i
        rw [ite_eq_left hps]
      exact (not_lt_of_ge hbi) ((ENNReal.ofReal_le_ofReal
        (hqu.trans_le (min_le_right _ _)).le).trans_lt hub)

private theorem measurable_cutoffExit {T : ℝ≥0} (R : ℝ) :
    Measurable (cutoffExit (T := T) R) := by
  rw [show cutoffExit (T := T) R = fun p =>
    (if R < |p ⟨T, T.coe_nonneg, le_rfl⟩| then (T : ℝ≥0∞) else ⊤) ⊓
      ⨅ q : {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)},
        if R < |p ⟨(q.1 : ℝ), q.2⟩| then ENNReal.ofReal (q.1 : ℝ) else ⊤ from
    funext (cutoffExit_eq_iInf R)]
  have htest (t : Icc (0 : ℝ) (T : ℝ)) :
      MeasurableSet {p : D (T : ℝ) ℝ | R < |p t|} :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (BGW.Skorokhod.measurable_eval t))
  exact (measurable_const.piecewise (htest _) measurable_const).inf
    (Measurable.iInf fun _ => measurable_const.piecewise (htest _) measurable_const)

private theorem jumpTime_le_succ (z : ℕ → WithTop ℝ) (q : WithTop ℝ → ℝ≥0∞)
    (e : ℕ → ℝ) (j : ℕ) :
    cemeteryJumpTime z q e j ≤ cemeteryJumpTime z q e (j + 1) := by
  rw [cemeteryJumpTime, cemeteryJumpTime, Finset.sum_range_succ]
  exact le_self_add

private theorem jumpTime_lt_succ {z : ℕ → WithTop ℝ} {q : WithTop ℝ → ℝ≥0∞}
    {e : ℕ → ℝ} {j : ℕ} (hj : cemeteryJumpTime z q e j ≠ ⊤)
    (hq : q (z j) ≠ ⊤) (he : 0 < e j) :
    cemeteryJumpTime z q e j < cemeteryJumpTime z q e (j + 1) := by
  rw [show cemeteryJumpTime z q e (j + 1) =
    cemeteryJumpTime z q e j + ENNReal.ofReal (e j) / q (z j) from
      Finset.sum_range_succ _ _]
  exact ENNReal.lt_add_right hj
    (ENNReal.div_ne_zero.mpr ⟨ENNReal.ofReal_ne_zero_iff.mpr he, hq⟩)

private theorem minimalPathValue_interval {z : ℕ → WithTop ℝ}
    {q : WithTop ℝ → ℝ≥0∞} {e : ℕ → ℝ} {s : ℝ} {j : ℕ}
    (hl : cemeteryJumpTime z q e j ≤ ENNReal.ofReal s)
    (hr : ENNReal.ofReal s < cemeteryJumpTime z q e (j + 1)) :
    minimalCemeteryPathValue z q e s = z j := by
  have hex : ∃ k, ENNReal.ofReal s < cemeteryJumpTime z q e (k + 1) := ⟨j, hr⟩
  rw [minimalCemeteryPathValue, dite_eq_left hex]
  congr 1
  apply le_antisymm (Nat.find_min' hex hr)
  apply le_of_not_gt
  intro hj
  exact (not_lt_of_ge
    ((monotone_nat_of_le_succ (jumpTime_le_succ z q e) hj).trans hl)) (Nat.find_spec hex)

private theorem sharedPrefix_through_exit {T : ℝ≥0} {R : ℝ}
    (p : D (T : ℝ) ℝ) (z w : ℕ → WithTop ℝ) (q r : WithTop ℝ → ℝ≥0∞)
    (e : ℕ → ℝ) (hzero : z 0 = w 0) (he : ∀ j, 0 < e j)
    (hq : ∀ j, q (z j) ≠ ⊤) (hr : ∀ j, r (w j) ≠ ⊤)
    (hstep : ∀ j, z j = w j → |(z j).recTopCoe 0 id| ≤ R →
      q (z j) = r (w j) ∧ z (j + 1) = w (j + 1))
    (hp : ∀ t, p t = (minimalCemeteryPathValue z q e t.1).recTopCoe 0 id)
    (hfinite : ∀ t : Icc (0 : ℝ) (T : ℝ), minimalCemeteryPathValue z q e t.1 ≠ ⊤)
    (t : Icc (0 : ℝ) (T : ℝ)) (ht : ENNReal.ofReal t.1 ≤ cutoffExit R p) :
    minimalCemeteryPathValue w r e t.1 = minimalCemeteryPathValue z q e t.1 := by
  classical
  let A := cemeteryJumpTime z q e
  let B := cemeteryJumpTime w r e
  let u := ENNReal.ofReal t.1
  have hex : ∃ j, u < A (j + 1) := by
    by_contra hn
    exact hfinite t (by rw [minimalCemeteryPathValue, dite_eq_right hn])
  let k := Nat.find hex
  have hupper : u < A (k + 1) := Nat.find_spec hex
  have hlower : A k ≤ u := by
    cases hk : k with
    | zero => simp [A, cemeteryJumpTime]
    | succ l =>
        exact le_of_not_gt (Nat.find_min hex (show l < k by omega))
  have hjle (j : ℕ) (hj : j ≤ k) : A j ≤ u :=
    (monotone_nat_of_le_succ (jumpTime_le_succ z q e) hj).trans hlower
  have hAtop (j : ℕ) (hj : j ≤ k) : A j ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hjle j hj)
  have hAsucc (j : ℕ) (hj : j ≤ k) : A j < A (j + 1) :=
    jumpTime_lt_succ (hAtop j hj) (hq j) (he j)
  have htest (j : ℕ) (hj : j ≤ k) :
      ∃ s : Icc (0 : ℝ) (T : ℝ), ENNReal.ofReal s.1 = A j ∧
        p s = (z j).recTopCoe 0 id := by
    have hreal : (A j).toReal ≤ t.1 := by
      simpa only [ENNReal.toReal_ofReal t.2.1] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hjle j hj)
    let s : Icc (0 : ℝ) (T : ℝ) :=
      ⟨(A j).toReal, ENNReal.toReal_nonneg, hreal.trans t.2.2⟩
    have hs : ENNReal.ofReal s.1 = A j := ENNReal.ofReal_toReal (hAtop j hj)
    refine ⟨s, hs, ?_⟩
    rw [hp s, minimalPathValue_interval (hs.ge) (hs.symm ▸ hAsucc j hj)]
  have hsafe (j : ℕ) (hj : j ≤ k) (hjt : A j < u) : |(z j).recTopCoe 0 id| ≤ R := by
    obtain ⟨s, hs, hsv⟩ := htest j hj
    by_contra! hout
    have hle := cutoffExit_le s (hsv ▸ hout)
    exact (not_lt_of_ge (ht.trans (hs ▸ hle))) hjt
  have hagree (j : ℕ) (hj : j ≤ k) : A j = B j ∧ z j = w j := by
    induction j with
    | zero => exact ⟨by simp [A, B, cemeteryJumpTime], hzero⟩
    | succ j ih =>
        obtain ⟨hAB, hzw⟩ := ih (Nat.le_of_succ_le hj)
        obtain ⟨hqr, hnext⟩ := hstep j hzw
          (hsafe j (Nat.le_of_succ_le hj)
            ((hAsucc j (Nat.le_of_succ_le hj)).trans_le (hjle (j + 1) hj)))
        refine ⟨?_, hnext⟩
        change cemeteryJumpTime z q e (j + 1) = cemeteryJumpTime w r e (j + 1)
        simpa only [A, B, cemeteryJumpTime, Finset.sum_range_succ] using
          congrArg₂ (· + ·) hAB
            (congrArg (fun v => ENNReal.ofReal (e j) / v) hqr)
  obtain ⟨hAB, hzw⟩ := hagree k le_rfl
  have hBlower : B k ≤ u := hAB ▸ hlower
  have hBupper : u < B (k + 1) := by
    rcases hlower.lt_or_eq with hlt | heq
    · have hqr := (hstep k hzw (hsafe k le_rfl hlt)).1
      have hnext : A (k + 1) = B (k + 1) := by
        simpa only [A, B, cemeteryJumpTime, Finset.sum_range_succ] using
          congrArg₂ (· + ·) hAB
            (congrArg (fun v => ENNReal.ofReal (e k) / v) hqr)
      exact hnext ▸ hupper
    · rw [← heq, hAB]
      have hfin : B k ≠ ⊤ := hAB ▸ hAtop k le_rfl
      exact jumpTime_lt_succ hfin (hr k) (he k)
  rw [minimalPathValue_interval hBlower hBupper, minimalPathValue_interval hlower hupper, hzw]

end BGW.Probability.TimeChange.LogJumpApproximationSharedPrefix
