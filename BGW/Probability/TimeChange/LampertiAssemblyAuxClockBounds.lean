/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionTimeConvergence
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Absence of skipped levels in a Poisson count

The quadratic bound on increments of size at least two gives a vanishing grid error.
Unbounded counts and a grid with unit increments then give every integer level.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

private theorem poisson_large_increment_le (r : ℝ≥0) :
    Po(ℝ, r).real (Ici 2) ≤ (r : ℝ) ^ 2 := by
  have he : (Nat.cast : ℕ → ℝ) ⁻¹' Iio 2 = {0, 1} := by
    ext k
    simp only [mem_preimage, mem_Iio, mem_insert_iff, mem_singleton_iff]
    norm_cast
    omega
  have hmass : Po(ℝ, r).real (Iio 2) = Real.exp (-(r : ℝ)) * (1 + (r : ℝ)) := by
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iio, he,
      ← measureReal_def]
    change Po(r).real ({0} ∪ {1}) = _
    rw [measureReal_union (disjoint_singleton.mpr (by decide)) (measurableSet_singleton _),
      poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    simp [mul_add]
  have h := measureReal_add_measureReal_compl (μ := Po(ℝ, r)) (s := Iio 2) measurableSet_Iio
  rw [compl_Iio, probReal_univ, hmass] at h
  have hp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(r : ℝ)))
    (show 0 ≤ 1 + (r : ℝ) by positivity)
  nlinarith

private theorem exists_eq_between_integer_steps {f : ℕ → ℝ} {R k : ℕ}
    (h₀ : f 0 = 0) (hR : (k : ℝ) ≤ f R) (hnat : ∀ i, ∃ j : ℕ, f i = j)
    (hstep : ∀ i < R, f (i + 1) - f i < 2) :
    ∃ j ≤ R, f j = (k : ℝ) := by
  let p (j : ℕ) := (k : ℝ) ≤ f j
  have hex : ∃ j, p j := ⟨R, hR⟩
  let j := Nat.find hex
  have hj : j ≤ R := Nat.find_min' hex hR
  have hkj : (k : ℝ) ≤ f j := Nat.find_spec hex
  refine ⟨j, hj, ?_⟩
  by_cases h : j = 0
  · rw [h, h₀] at hkj ⊢
    exact (hkj.antisymm (Nat.cast_nonneg k)).symm
  · have hj' : j - 1 < j := by omega
    have hbefore : f (j - 1) < (k : ℝ) := lt_of_not_ge (Nat.find_min hex hj')
    have hlt := hstep (j - 1) (hj'.trans_le hj)
    rw [show j - 1 + 1 = j by omega] at hlt
    obtain ⟨u, hu⟩ := hnat (j - 1)
    obtain ⟨v, hv⟩ := hnat j
    rw [hu, hv] at hlt
    rw [hu] at hbefore
    rw [hv] at hkj ⊢
    norm_cast at hbefore hkj ⊢
    have hsucc : v < u + 2 := by exact_mod_cast (show (v : ℝ) < (u : ℝ) + 2 by linarith)
    omega

private theorem ae_clock_hits_every_count {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {N : Ω → ℝ → ℝ}
    (h₀ : ∀ ω, N ω 0 = 0) (hnat : ∀ ω t, ∃ j : ℕ, N ω t = j)
    (hlarge : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      μ.real {ω | 2 ≤ N ω t - N ω s} ≤ (t - s) ^ 2)
    (hdev : ∀ t ε : ℝ, 0 ≤ t → 0 < ε →
      μ.real {ω | ε < |N ω t - t|} ≤ t / ε ^ 2) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ N ω t = k := by
  have hunbounded : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ R : ℕ, (k : ℝ) ≤ N ω R := by
    rw [ae_all_iff]
    intro k
    apply ae_iff.mpr
    rw [← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have hlim : Tendsto (fun R : ℝ => 4 / R) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (4 : ℝ)
    apply ge_of_tendsto (hlim.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop (2 * k + 1)] with R hR
    have hR' : (2 * (k : ℝ) + 1) < R := by exact_mod_cast hR
    have hR₀ : 0 < (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (measureReal_mono
      (s₂ := {ω | (R : ℝ) / 2 < |N ω R - R|}) ?_).trans ?_
    · intro ω hω
      have h : N ω R < (k : ℝ) := lt_of_not_ge fun hh => hω ⟨R, hh⟩
      exact (by linarith : (R : ℝ) / 2 < - (N ω R - R)).trans_le (neg_le_abs _)
    · refine (hdev R ((R : ℝ) / 2) hR₀.le (half_pos hR₀)).trans_eq ?_
      change (R : ℝ) / ((R : ℝ) / 2) ^ 2 = 4 / (R : ℝ)
      field_simp
      ring
  have hgrid : ∀ᵐ ω ∂μ, ∀ R : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ i < q,
      N ω ((R : ℝ) * (i + 1) / q) - N ω ((R : ℝ) * i / q) < 2 := by
    rw [ae_all_iff]
    intro R
    apply ae_iff.mpr
    rw [← measureReal_eq_zero_iff]
    apply le_antisymm _ measureReal_nonneg
    have hlim : Tendsto (fun q : ℝ => (R : ℝ) ^ 2 / q) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ((R : ℝ) ^ 2)
    apply ge_of_tendsto (hlim.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with q hq
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
    let B (i : Fin q) := {ω | 2 ≤
      N ω ((R : ℝ) * ((i : ℕ) + 1) / q) - N ω ((R : ℝ) * (i : ℕ) / q)}
    have hsub : {ω | ¬∃ q : ℕ, 0 < q ∧ ∀ i < q,
        N ω ((R : ℝ) * (i + 1) / q) - N ω ((R : ℝ) * i / q) < 2} ⊆ ⋃ i, B i := by
      intro ω hω
      by_contra hn
      apply hω
      refine ⟨q, hq, fun i hi => lt_of_not_ge fun hb => hn (mem_iUnion.mpr ?_)⟩
      exact ⟨⟨i, hi⟩, hb⟩
    calc
      _ ≤ ∑ i : Fin q, μ.real (B i) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin q, ((R : ℝ) / q) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := hlarge ((R : ℝ) * (i : ℕ) / q) ((R : ℝ) * ((i : ℕ) + 1) / q)
          (by positivity) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg R)) hq'.le)
        have he : (R : ℝ) * ((i : ℕ) + 1) / q - (R : ℝ) * (i : ℕ) / q = (R : ℝ) / q :=
          by ring
        exact h.trans_eq (congrArg (· ^ (2 : ℕ)) he)
      _ = (R : ℝ) ^ 2 / q := by simp; field_simp
  filter_upwards [hunbounded, hgrid] with ω hR hq
  intro k
  obtain ⟨R, hRk⟩ := hR k
  obtain ⟨q, hq₀, hqR⟩ := hq R
  let f (i : ℕ) := N ω ((R : ℝ) * i / q)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq₀.ne'
  have hR' : (k : ℝ) ≤ f q := by simpa only [f, mul_div_cancel_right₀ _ hq'] using hRk
  obtain ⟨j, _, hj⟩ := exists_eq_between_integer_steps
    (f := f) (by simpa [f] using h₀ ω) hR' (fun _ => hnat _ _) (by simpa [f] using hqR)
  exact ⟨(R : ℝ) * j / q, by positivity, hj⟩

private theorem first_clock_level {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0))
    (hright : IsRightContinuous F) {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (hk : F t = k) :
    ∃ s : ℝ, 0 ≤ s ∧ F s = k ∧ ∀ u ≥ 0, ((k : ℝ) ≤ F u ↔ s ≤ u) := by
  let A := {u : ℝ | 0 ≤ u ∧ (k : ℝ) ≤ F u}
  let s := sInf A
  have hAt : t ∈ A := ⟨ht, hk.ge⟩
  have hb : BddBelow A := ⟨0, fun _ hu => hu.1⟩
  have hs : 0 ≤ s := le_csInf ⟨_, hAt⟩ fun _ hu => hu.1
  have habove (u : ℝ) (hu : s < u) : (k : ℝ) ≤ F u := by
    obtain ⟨v, hv, hvu⟩ := (csInf_lt_iff hb ⟨t, hAt⟩).mp hu
    exact hv.2.trans (hmono hv.1 (hv.1.trans hvu.le) hvu.le)
  have hks : (k : ℝ) ≤ F s := by
    apply ge_of_tendsto (hright s)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact habove u hu
  have hst : s ≤ t := csInf_le hb hAt
  refine ⟨s, hs, hks.antisymm' ((hmono hs ht hst).trans_eq hk), ?_⟩
  intro u hu
  exact ⟨fun h => csInf_le hb ⟨hu, h⟩, fun h => hks.trans (hmono hs hu h)⟩

private theorem exists_clock_arrivalTimes {F : ℝ → ℝ}
    (hzero : F 0 = 0) (hmono : MonotoneOn F (Ici 0)) (hright : IsRightContinuous F)
    (hhits : ∀ k : ℕ, ∃ t ≥ 0, F t = k) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ StrictMono A ∧ (∀ k, F (A k) = k) ∧
      ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t) := by
  classical
  have h (k : ℕ) : ∃ s : ℝ, 0 ≤ s ∧ F s = k ∧
      ∀ u ≥ 0, ((k : ℝ) ≤ F u ↔ s ≤ u) := by
    obtain ⟨t, ht, hk⟩ := hhits k
    exact first_clock_level hmono hright ht hk
  choose A hA₀ hAc hAl using h
  refine ⟨A, ((hAl 0 0 le_rfl).mp (by simp [hzero])).antisymm (hA₀ 0), ?_, hAc, hAl⟩
  intro i j hij
  apply lt_of_not_ge
  intro he
  have hf := hmono (hA₀ j) (hA₀ i) he
  rw [hAc, hAc] at hf
  exact (not_le_of_gt (by exact_mod_cast hij : (i : ℝ) < j)) hf

private theorem scaled_clock_arrivalTimes {N : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hzero : N 0 = 0) (hmono : Monotone N) (hright : IsRightContinuous N)
    (hhits : ∀ k : ℕ, ∃ t ≥ 0, N t = k) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ StrictMono A ∧ (∀ k, N (r * A k) = k) ∧
      ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ N (r * t) ↔ A k ≤ t) := by
  let F (t : ℝ) := N (r * t)
  have hFzero : F 0 = 0 := by simpa only [F, mul_zero] using hzero
  have hFmono : Monotone F := fun _ _ h => hmono (mul_le_mul_of_nonneg_left h hr.le)
  have hFright : IsRightContinuous F := by
    intro t
    have hc : Continuous (fun u : ℝ => r * u) := continuous_const.mul continuous_id
    have hm : MapsTo (fun u : ℝ => r * u) (Ioi t) (Ioi (r * t)) :=
      fun _ h => mul_lt_mul_of_pos_left h hr
    exact (hright (r * t)).comp hc.continuousAt.continuousWithinAt hm
  apply exists_clock_arrivalTimes hFzero (hFmono.monotoneOn _) hFright
  intro k
  obtain ⟨s, hs, hk⟩ := hhits k
  exact ⟨s / r, div_nonneg hs hr.le, by simpa only [F, mul_div_cancel₀ _ hr.ne'] using hk⟩

private theorem chain_entrance_eq_of_hit {F : ℝ → ℝ} {A : ℕ → ℝ}
    (hA₀ : A 0 = 0) (hA : Monotone A) (hAc : ∀ k, F (A k) = k)
    (hnat : ∀ t, ∃ k : ℕ, F t = k)
    (hlevel : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ F t ↔ A k ≤ t))
    {D : ℝ≥0∞ → ℝ≥0∞} (hD : ∀ {u}, u ≠ ⊤ → D u = ENNReal.ofReal (F u.toReal))
    {x : ℕ → ℕ} {M k : ℕ}
    (hk : (k : WithTop ℕ) = hittingAfter (fun i (y : ℕ → ℕ) => y i) (Iic M) 0 x) :
    sInf {u : ℝ≥0∞ | ∃ j : ℕ, (j : ℝ≥0∞) ≤ D u ∧ x j ∈ Iic M} =
      ENNReal.ofReal (A k) := by
  let τ : WithTop ℕ := hittingAfter (fun i (y : ℕ → ℕ) => y i) (Iic M) 0 x
  have hk' : (k : WithTop ℕ) = τ := hk
  have hne : τ ≠ ⊤ := hk' ▸ WithTop.coe_ne_top
  have hmem : x k ∈ Iic M := by
    have hm := hittingAfter_mem_set_of_ne_top hne
    have hnat : τ.untopA = k := by
      rw [← hk']
      rfl
    change x τ.untopA ∈ Iic M at hm
    simpa only [hnat] using hm
  have hs : 0 ≤ A k := hA₀ ▸ hA (Nat.zero_le k)
  apply le_antisymm
  · apply sInf_le
    refine ⟨k, ?_, hmem⟩
    rw [hD ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs, hAc, ENNReal.ofReal_natCast]
  · apply le_sInf
    rintro u ⟨j, hj, hjmem⟩
    by_cases hu : u = ⊤
    · simp only [hu, le_top]
    have hkj : k ≤ j := WithTop.coe_le_coe.mp
      (hk.trans_le (hittingAfter_le_of_mem (Nat.zero_le _) hjmem))
    obtain ⟨l, hl⟩ := hnat u.toReal
    rw [hD hu, hl, ENNReal.ofReal_natCast] at hj
    have hjl : j ≤ l := by exact_mod_cast hj
    have hkl : (k : ℝ) ≤ l := by exact_mod_cast hkj.trans hjl
    have ht := (hlevel k u.toReal ENNReal.toReal_nonneg).mp (hl.symm ▸ hkl)
    rw [← ENNReal.ofReal_toReal hu]
    exact ENNReal.ofReal_le_ofReal ht

private theorem measurable_first_entrance {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → ℝ → ℝ} {x : Ω → ℕ → ℕ} (hx : Measurable x)
    (hF : ∀ t, Measurable (fun ω => F ω t)) (hmono : ∀ ω, MonotoneOn (F ω) (Ici 0))
    {D : Ω → ℝ≥0∞ → ℝ≥0∞}
    (hD : ∀ ω {u}, u ≠ ⊤ → D ω u = ENNReal.ofReal (F ω u.toReal)) (M : ℕ) :
    Measurable (fun ω =>
      sInf {u | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D ω u ∧ x ω k ∈ Iic M}) := by
  let α (ω : Ω) := sInf {u | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D ω u ∧ x ω k ∈ Iic M}
  change Measurable α
  apply measurable_of_Iio
  intro b
  let E (q : ℚ) : Set Ω := ⋃ k : ℕ,
    {ω | (k : ℝ≥0∞) ≤
      ENNReal.ofReal (F ω (ENNReal.ofReal (q : ℝ)).toReal)} ∩
      {ω | x ω k ∈ Iic M}
  have hE (q : ℚ) : MeasurableSet (E q) := by
    apply MeasurableSet.iUnion
    intro k
    exact (measurableSet_le measurable_const
      (hF _).ennreal_ofReal).inter
      (((measurable_pi_apply k).comp hx) MeasurableSet.of_discrete)
  have heq : α ⁻¹' Iio b =
      ⋃ q : ℚ, if ENNReal.ofReal (q : ℝ) < b then E q else ∅ := by
    ext ω
    change (sInf {u | ∃ k : ℕ, (k : ℝ≥0∞) ≤ D ω u ∧ x ω k ∈ Iic M} < b) ↔ _
    rw [sInf_lt_iff]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨t, ⟨k, hk, hj⟩, htb⟩
      have ht : t ≠ ⊤ := ne_top_of_lt htb
      obtain ⟨q, htq, hqb⟩ :
          ∃ q : ℚ, t.toReal < (q : ℝ) ∧ ENNReal.ofReal (q : ℝ) < b := by
        by_cases hb : b = ⊤
        · obtain ⟨m, hm⟩ := exists_nat_gt t.toReal
          exact ⟨m, by exact_mod_cast hm, hb ▸ ENNReal.ofReal_lt_top⟩
        · have hlt := (ENNReal.toReal_lt_toReal ht hb).mpr htb
          obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
          refine ⟨q, hq₁, ?_⟩
          rw [← ENNReal.ofReal_toReal hb]
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hlt)).mpr hq₂
      refine ⟨q, ?_⟩
      rw [ite_eq_left hqb]
      apply mem_iUnion.mpr
      refine ⟨k, ?_, hj⟩
      rw [hD ω ht] at hk
      rw [ENNReal.toReal_ofReal (ENNReal.toReal_nonneg.trans htq.le)]
      exact hk.trans (ENNReal.ofReal_le_ofReal
        (hmono ω ENNReal.toReal_nonneg
          (ENNReal.toReal_nonneg.trans htq.le) htq.le))
    · rintro ⟨q, hq⟩
      by_cases hb : ENNReal.ofReal (q : ℝ) < b
      · rw [ite_eq_left hb] at hq
        obtain ⟨k, hk, hj⟩ := mem_iUnion.mp hq
        refine ⟨ENNReal.ofReal (q : ℝ), ⟨k, ?_, hj⟩, hb⟩
        rwa [hD ω ENNReal.ofReal_ne_top]
      · simp only [ite_eq_right hb, mem_empty_iff_false] at hq
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact hE q
  · exact MeasurableSet.empty

end BGW.Probability.TimeChange.Lamperti
