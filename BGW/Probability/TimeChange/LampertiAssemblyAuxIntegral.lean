/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionTimeConvergence

/-!
# Deterministic stopped integration

A nonnegative integrated rate saturates at its stopping level when it is zero above the level
and bounded away from zero on bounded intervals of accumulated time below it.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private theorem iSup_integral_eq_stopping_level
    {r : ℝ → ℝ} (hint : ∀ a b : ℝ, IntervalIntegrable r volume a b)
    (hr : ∀ u ≥ 0, 0 ≤ r u) (τ : ℝ≥0∞)
    (hzero : ∀ u ≥ 0, τ < ENNReal.ofReal (∫ s in 0..u, r s) → r u = 0)
    (hpos : ∀ B : ℝ, ∃ d > 0, ∀ u ≥ 0,
      (∫ s in 0..u, r s) ≤ B → ENNReal.ofReal (∫ s in 0..u, r s) < τ → d ≤ r u) :
    (⨆ k : ℕ, ENNReal.ofReal (∫ s in 0..(k : ℝ), r s)) = τ := by
  let c (u : ℝ) := ∫ s in (0 : ℝ)..u, r s
  have hc : Continuous c := intervalIntegral.continuous_primitive hint 0
  have hc₀ : c 0 = 0 := intervalIntegral.integral_same
  have hmono : MonotoneOn c (Ici 0) := by
    intro u hu v _ huv
    have hadd : c u + (∫ s in u..v, r s) = c v :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u v)
    rw [← hadd]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg huv fun s hs =>
      hr s (hu.trans hs.1))
  have hnonneg (u : ℝ) (hu : 0 ≤ u) : 0 ≤ c u := by
    simpa only [hc₀] using hmono (self_mem_Ici : (0 : ℝ) ∈ Ici 0) hu hu
  have hub (u : ℝ) (hu : 0 ≤ u) : ENNReal.ofReal (c u) ≤ τ := by
    by_contra! hlt
    have ht : τ ≠ ⊤ := ne_top_of_lt hlt
    have hlt' : τ.toReal < c u := by
      rw [← ENNReal.ofReal_toReal ht] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hlt
    let v := (τ.toReal + c u) / 2
    have htv : τ.toReal < v := by dsimp [v]; linarith
    have hvu : v < c u := by dsimp [v]; linarith
    have hv : v ∈ Icc (c 0) (c u) := ⟨by rw [hc₀]; exact ENNReal.toReal_nonneg.trans htv.le,
      hvu.le⟩
    obtain ⟨w, hw, hcw⟩ := intermediate_value_Icc hu hc.continuousOn hv
    have hτw : τ < ENNReal.ofReal (c w) := by
      rw [hcw, ← ENNReal.ofReal_toReal ht]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr htv
    have hz : (∫ s in w..u, r s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro t ht'
      rw [uIcc_of_le hw.2] at ht'
      have ht₀ := hw.1.trans ht'.1
      exact hzero t ht₀ (hτw.trans_le (ENNReal.ofReal_le_ofReal (hmono hw.1 ht₀ ht'.1)))
    have hadd : c w + (∫ s in w..u, r s) = c u :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 w) (hint w u)
    rw [hcw, hz, add_zero] at hadd
    exact hvu.ne hadd
  let b := ⨆ k : ℕ, ENNReal.ofReal (c k)
  change b = τ
  apply le_antisymm (iSup_le fun k : ℕ => hub k (Nat.cast_nonneg k))
  by_contra! hlt
  have hb : b ≠ ⊤ := ne_top_of_lt hlt
  have hbound (u : ℝ) (hu : 0 ≤ u) : ENNReal.ofReal (c u) ≤ b := by
    obtain ⟨k, hk⟩ := exists_nat_ge u
    exact (ENNReal.ofReal_le_ofReal (hmono hu (Nat.cast_nonneg k) hk)).trans
      (le_iSup (fun j : ℕ => ENNReal.ofReal (c (j : ℝ))) k)
  obtain ⟨d, hd, hrate⟩ := hpos b.toReal
  have hlower (u : ℝ) (hu : 0 ≤ u) : d ≤ r u := by
    apply hrate u hu _ ((hbound u hu).trans_lt hlt)
    have h := ENNReal.toReal_mono hb (hbound u hu)
    rwa [ENNReal.toReal_ofReal (hnonneg u hu)] at h
  obtain ⟨k, hk⟩ := exists_nat_gt (b.toReal / d)
  have hI : IntervalIntegrable (fun _ : ℝ => d) volume 0 (k : ℝ) :=
    intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on (Nat.cast_nonneg k) hI (hint 0 k)
    (fun u hu => hlower u hu.1)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have h := ENNReal.toReal_mono hb (hbound k (Nat.cast_nonneg k))
  rw [ENNReal.toReal_ofReal (hnonneg k (Nat.cast_nonneg k))] at h
  exact ((div_lt_iff₀ hd).mp hk).not_ge (hle.trans h)

private noncomputable def stoppedIndex (M k : ℕ) (x : ℕ → ℕ) : ℕ :=
  (min (k : WithTop ℕ) (hittingAfter (fun i (w : ℕ → ℕ) => w i) (Iic M) 0 x)).untopA

private theorem stoppedIndex_le (M k : ℕ) (x : ℕ → ℕ) : stoppedIndex M k x ≤ k := by
  let i := min (k : WithTop ℕ) (hittingAfter (fun j (w : ℕ → ℕ) => w j) (Iic M) 0 x)
  have hi : i ≤ (k : WithTop ℕ) := min_le_left _ _
  have hfin : i ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hi
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hfin
  change i.untopA ≤ k
  have h₀ : (j : WithTop ℕ) ≠ ⊤ := WithTop.coe_ne_top
  have h₁ : (j : WithTop ℕ).untopA = j :=
    (WithTop.untopA_eq_untop h₀).trans ((WithTop.untop_eq_iff h₀).mpr rfl)
  calc
    i.untopA = (j : WithTop ℕ).untopA := congrArg WithTop.untopA hj.symm
    _ = j := h₁
    _ ≤ k := WithTop.coe_le_coe.mp (hj ▸ hi)

private theorem stoppedIndex_state_le_iff (M k : ℕ) (x : ℕ → ℕ) :
    x (stoppedIndex M k x) ≤ M ↔ ∃ j ≤ k, x j ≤ M := by
  constructor
  · exact fun h => ⟨stoppedIndex M k x, stoppedIndex_le M k x, h⟩
  · rintro ⟨j, hj, hmem⟩
    let τ := hittingAfter (fun i (w : ℕ → ℕ) => w i) (Iic M) 0 x
    have ht : τ ≤ (k : WithTop ℕ) :=
      (hittingAfter_le_of_mem (n := 0) (Nat.zero_le _) hmem).trans (WithTop.coe_le_coe.mpr hj)
    have hfin : τ ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ht
    change x ((min (k : WithTop ℕ) τ).untopA) ≤ M
    rw [min_eq_right ht]
    exact hittingAfter_mem_set_of_ne_top hfin

private theorem iSup_integral_eq_chain_entrance {r F : ℝ → ℝ} {b : ℕ → ℝ} {M : ℕ}
    (x : ℕ → ℕ)
    (hint : ∀ a b : ℝ, IntervalIntegrable r volume a b) (hr₀ : ∀ u, 0 ≤ r u)
    (hb₀ : ∀ {j}, j ≤ M → b j = 0) (hb : ∀ j, M < j → 0 < b j)
    (hFm : Monotone F) (hnat : ∀ t, ∃ k : ℕ, F t = k)
    {D : ℝ≥0∞ → ℝ≥0∞} (hcount : Monotone D)
    (hD : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (F u.toReal))
    {α : ℝ≥0∞}
    (hα : α = sInf {u | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D u ∧ x k ∈ Iic M})
    (hr : ∀ u ≥ 0, r u = b (x (stoppedIndex M ⌊F (∫ s in 0..u, r s)⌋₊ x))) :
    (⨆ k : ℕ, ENNReal.ofReal (∫ s in 0..(k : ℝ), r s)) = α := by
  let c (u : ℝ) := ∫ s in 0..u, r s
  have hc₀ (u : ℝ) (hu : 0 ≤ u) : 0 ≤ c u :=
    intervalIntegral.integral_nonneg_of_forall hu hr₀
  have hstate (u : ℝ) (hu : 0 ≤ u) :
      x (stoppedIndex M ⌊F (c u)⌋₊ x) ≤ M ↔
      ∃ k : ℕ, (k : ℝ≥0∞) ≤ D (ENNReal.ofReal (c u)) ∧
        x k ∈ Iic M := by
    rw [stoppedIndex_state_le_iff,
      hD ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (hc₀ u hu)]
    obtain ⟨k, hk⟩ := hnat (c u)
    simp only [hk, Nat.floor_natCast, ENNReal.ofReal_natCast, mem_Iic]
    constructor
    · rintro ⟨j, h₁, h₂⟩
      exact ⟨j, by exact_mod_cast h₁, h₂⟩
    · rintro ⟨j, h₁, h₂⟩
      exact ⟨j, by exact_mod_cast h₁, h₂⟩
  refine iSup_integral_eq_stopping_level hint
    (fun u _ => hr₀ u) α ?_ ?_
  · intro u hu hlt
    rw [hr u hu, hb₀ ?_]
    rw [hα] at hlt
    obtain ⟨t, ⟨k, hk, hm⟩, ht⟩ := sInf_lt_iff.mp hlt
    exact (hstate u hu).mpr ⟨k, hk.trans (hcount ht.le), hm⟩
  · intro B
    let J := ⌊F B⌋₊
    let g (k : ℕ) := if M < x k then b (x k) else 1
    have hg (j : ℕ) : 0 < g j := by
      unfold g
      split_ifs with h
      · exact hb _ h
      · exact one_pos
    let S := Finset.range (J + 1)
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    have hd : 0 < S.inf' hS g := by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' hS g
      simpa only [hk] using hg k
    refine ⟨S.inf' hS g, hd, ?_⟩
    intro u hu hB hlt
    let j := x (stoppedIndex M ⌊F (c u)⌋₊ x)
    have hj : M < j := by
      apply lt_of_not_ge
      intro h
      rw [hα] at hlt
      exact hlt.not_ge (sInf_le ((hstate u hu).mp h))
    let k := stoppedIndex M ⌊F (c u)⌋₊ x
    have hk : k ≤ J := (stoppedIndex_le M _ x).trans
      (Nat.floor_le_floor (hFm hB))
    have hw := Finset.inf'_le g (show k ∈ S from Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    change M < x k at hj
    rw [hr u hu]
    change S.inf' hS g ≤ b (x k)
    simpa only [g, ite_eq_left hj] using hw

private theorem exists_cap_eq_of_lt_iSup
    {c : ℝ≥0 → ℝ} (hc : Continuous c) (hm : Monotone c) {T : ℝ≥0} {t : ℝ}
    (hT : c T < t) (ht : (ENNReal.ofReal t) < ⨆ k : ℕ, ENNReal.ofReal (c k)) :
    ∃ u ≥ T, c u = t := by
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp ht
  have hkt := lt_of_not_ge fun h => hk.not_ge (ENNReal.ofReal_le_ofReal h)
  have hTk : T ≤ (k : ℝ≥0) := le_of_not_gt fun h =>
    (hkt.trans_le (hm h.le)).not_ge hT.le
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hTk hc.continuousOn ⟨hT.le, hkt.le⟩
  exact ⟨u, hu.1, he⟩

/-- Recover successive raw arrival times from the stopped integrated rate. -/
private theorem integrated_rate_arrival
    {c r : ℝ → ℝ} {A : ℕ → ℝ} {b : ℕ → ℝ} {τ : WithTop ℕ}
    (hc : Continuous c) (hm : Monotone c) (hc₀ : c 0 = 0)
    (hA : StrictMono A) (hA₀ : A 0 = 0)
    (hadd : ∀ s t, 0 ≤ s → s ≤ t → c t = c s + ∫ v in s..t, r v)
    (hr : ∀ (k : ℕ) t, 0 ≤ t → A k ≤ c t → c t < A (k + 1) →
      (k : WithTop ℕ) < τ → r t = b k)
    (hb : ∀ k : ℕ, (k : WithTop ℕ) < τ → 0 < b k) :
    ∀ k : ℕ, (k : WithTop ℕ) ≤ τ → ∃ s ≥ 0, c s = A k ∧
      (∀ t ≥ 0, A k ≤ c t ↔ s ≤ t) ∧
      s = ∑ j ∈ Finset.range k, (A (j + 1) - A j) / b j := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, le_rfl, hc₀.trans hA₀.symm, ?_, by simp⟩
    intro t ht
    have hcpos : 0 ≤ c t := hc₀ ▸ hm ht
    simpa only [hA₀] using iff_of_true hcpos ht
  | succ k ih =>
    intro hk
    have hkt : (k : WithTop ℕ) < τ :=
      (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)).trans_le hk
    obtain ⟨s, hs, hcs, hfirst, hsum⟩ := ih hkt.le
    have hreach : ∃ t ≥ 0, A (k + 1) ≤ c t := by
      by_contra! h
      let v := s + (A (k + 1) - A k + 1) / b k
      have hsv : s ≤ v := le_add_of_nonneg_right
        (div_nonneg (by linarith [hA (Nat.lt_succ_self k)]) (hb k hkt).le)
      have hI : (∫ u in s..v, r u) = (v - s) * b k := by
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hsv] at hu
        exact hr k u (hs.trans hu.1) ((hfirst u (hs.trans hu.1)).mpr hu.1)
          (h u (hs.trans hu.1)) hkt
      have he : (v - s) * b k = A (k + 1) - A k + 1 := by
        rw [show v - s = (A (k + 1) - A k + 1) / b k by dsimp [v]; ring,
          div_mul_cancel₀ _ (hb k hkt).ne']
      linarith [h v (hs.trans hsv), hadd s v hs hsv, hI, he, hcs]
    obtain ⟨t₀, ht₀, ht₀c⟩ := hreach
    let S := {t : ℝ | 0 ≤ t ∧ A (k + 1) ≤ c t}
    have hS : S.Nonempty := ⟨t₀, ht₀, ht₀c⟩
    have hB : BddBelow S := ⟨0, fun _ ht => ht.1⟩
    let t := sInf S
    have ht : t ∈ S := (isClosed_le continuous_const continuous_id |>.inter
      (isClosed_le continuous_const hc)).csInf_mem hS hB
    have hst : s ≤ t := (hfirst t ht.1).mp
      ((hA (Nat.lt_succ_self k)).le.trans ht.2)
    have heq : c t = A (k + 1) := by
      apply ht.2.antisymm'
      by_contra! hlt
      obtain ⟨u, hu, hcu⟩ := intermediate_value_Icc hst hc.continuousOn
        ⟨hcs ▸ (hA (Nat.lt_succ_self k)).le, hlt.le⟩
      exact (ne_of_lt (lt_of_le_of_ne hu.2 (by
        rintro rfl
        exact hlt.ne' hcu))) (csInf_le hB ⟨hs.trans hu.1, hcu.ge⟩ |>.antisymm hu.2 |>.symm)
    have hfirst' (u : ℝ) (hu : 0 ≤ u) : A (k + 1) ≤ c u ↔ t ≤ u :=
      ⟨fun h => csInf_le hB ⟨hu, h⟩, fun h => heq ▸ hm h⟩
    have hint : (∫ v in s..t, r v) = (t - s) * b k := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(volume : Measure ℝ).ae_ne t] with v hv hvs
      rw [uIoc_of_le hst] at hvs
      have hnv := hs.trans hvs.1.le
      exact hr k v hnv ((hfirst v hnv).mpr hvs.1.le)
        (lt_of_not_ge fun h => hv ((hfirst' v hnv).mp h |>.antisymm hvs.2 |>.symm))
        hkt
    have hdiff : A (k + 1) - A k = (t - s) * b k := by
      rw [← heq, hadd s t hs hst, hcs, hint]
      ring
    refine ⟨t, ht.1, heq, hfirst', ?_⟩
    rw [Finset.sum_range_succ, ← hsum, hdiff, mul_div_cancel_right₀ _ (hb k hkt).ne']
    ring

private theorem ofReal_lt_entrance_of_live
    {F : ℝ → ℝ} {A : ℕ → ℝ}
    (hlevels : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t))
    (hnat : ∀ t, ∃ j : ℕ, F t = j) {D : ℝ≥0∞ → ℝ≥0∞}
    (hD : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (F u.toReal))
    (x : ℕ → ℕ) (M : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hlive : M < x (stoppedIndex M ⌊F t⌋₊ x)) :
    ENNReal.ofReal t <
      sInf {u : ℝ≥0∞ | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D u ∧ x k ∈ Iic M} := by
  obtain ⟨j, hj⟩ := hnat t
  have hjt : t < A (j + 1) := by
    apply lt_of_not_ge
    intro h
    have h' := (hlevels (j + 1) t ht).mpr h
    rw [hj, Nat.cast_succ] at h'
    linarith
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mpr hjt).trans_le ?_
  apply le_sInf
  rintro u ⟨k, hk, hkm⟩
  by_cases hu : u = ⊤
  · simp only [hu, le_top]
  have hjk : j + 1 ≤ k := by
    apply Nat.succ_le_of_lt
    apply lt_of_not_ge
    intro h
    apply hlive.not_ge
    apply (stoppedIndex_state_le_iff M _ x).mpr
    exact ⟨k, by simpa only [hj, Nat.floor_natCast] using h, hkm⟩
  obtain ⟨l, hl⟩ := hnat u.toReal
  rw [hD hu, hl, ENNReal.ofReal_natCast] at hk
  have hkl : k ≤ l := by exact_mod_cast hk
  have hjl : (j + 1 : ℕ) ≤ l := hjk.trans hkl
  have htime := (hlevels (j + 1) u.toReal ENNReal.toReal_nonneg).mp (by
    rw [hl]
    exact_mod_cast hjl)
  rw [← ENNReal.ofReal_toReal hu]
  exact ENNReal.ofReal_le_ofReal htime

end BGW.Probability.TimeChange.Lamperti
