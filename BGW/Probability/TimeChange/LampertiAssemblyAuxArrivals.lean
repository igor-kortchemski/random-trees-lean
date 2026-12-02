/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.TimeChange.AbsorptionTimeConvergence

/-!
# Step paths from arrival times

Arrival times determine a measurable step index. Its right-continuous convention selects the
new index at the arrival itself.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace BGW.Probability.TimeChange.Lamperti

private noncomputable def arrivalIndex (A : ℕ → ℝ) (t : ℝ) : ℕ :=
  by
    classical
    exact if h : ∃ k : ℕ, t < A (k + 1) then Nat.find h else 0

private theorem arrivalIndex_eq_iff {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (t : ℝ) (k : ℕ) :
    arrivalIndex A t = k ↔ (k = 0 ∨ A k ≤ t) ∧ t < A (k + 1) := by
  classical
  have hex : ∃ k : ℕ, t < A (k + 1) := by
    obtain ⟨j, hj⟩ := (hdiv.eventually_gt_atTop t).exists
    exact ⟨j, hj.trans (hA (Nat.lt_succ_self j))⟩
  rw [arrivalIndex, dite_eq_left hex]
  constructor
  · rintro rfl
    refine ⟨?_, Nat.find_spec hex⟩
    by_cases h : Nat.find hex = 0
    · exact Or.inl h
    · exact Or.inr (le_of_not_gt fun hc => by
        have hlt : Nat.find hex - 1 < Nat.find hex := by omega
        rcases Nat.find_min hex hlt with hn
        apply hn
        rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega])
  · rintro ⟨h₁, h₂⟩
    have hle := Nat.find_min' hex h₂
    by_contra hne
    have hlt : Nat.find hex < k := lt_of_le_of_ne hle hne
    have htk := Nat.find_spec hex
    rcases h₁ with rfl | hk
    · omega
    exact (htk.trans_le ((hA.monotone (Nat.succ_le_of_lt hlt)).trans hk)).false

private theorem measurable_arrivalIndex {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → ℕ → ℝ} {u : Ω → ℝ} (hA : ∀ k, Measurable (fun ω => A ω k))
    (hu : Measurable u) (hm : ∀ ω, StrictMono (A ω))
    (hdiv : ∀ ω, Tendsto (A ω) atTop atTop) :
    Measurable (fun ω => arrivalIndex (A ω) (u ω)) := by
  apply measurable_to_countable'
  intro k
  have heq : (fun ω => arrivalIndex (A ω) (u ω)) ⁻¹' {k} =
      {ω | k = 0 ∨ A ω k ≤ u ω} ∩ {ω | u ω < A ω (k + 1)} := by
    ext ω
    exact arrivalIndex_eq_iff (hm ω) (hdiv ω) (u ω) k
  rw [heq]
  have h₂ : MeasurableSet {ω | u ω < A ω (k + 1)} := measurableSet_lt hu (hA _)
  by_cases hk : k = 0
  · simpa only [hk, true_or, ofPred_true, univ_inter] using h₂
  · simpa only [hk, false_or] using (measurableSet_le (hA k) hu).inter h₂

private theorem isCadlag_arrivalIndex_comp {T E : Type*} [LinearOrder T]
    [TopologicalSpace T] [TopologicalSpace E] {u : T → ℝ}
    (hu : Continuous u) (hu' : StrictMono u) {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) (v : ℕ → E) :
    IsCadlag (fun t => v (arrivalIndex A (u t))) := by
  constructor
  · intro t
    let k := arrivalIndex A (u t)
    obtain ⟨hl, hr⟩ := (arrivalIndex_eq_iff hA hdiv (u t) k).mp rfl
    have he : ∀ᶠ s in 𝓝[>] t, arrivalIndex A (u s) = k := by
      have hI : ∀ᶠ s in 𝓝[>] t, u s < A (k + 1) :=
        (hu.continuousAt.tendsto.eventually (Iio_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsr
      apply (arrivalIndex_eq_iff hA hdiv (u s) k).mpr
      exact ⟨hl.imp_right fun h => h.trans (hu'.monotone (le_of_lt hs)), hsr⟩
    exact tendsto_const_nhds.congr' (he.mono fun _ hs => congrArg v hs.symm)
  · intro t
    let k := arrivalIndex A (u t)
    obtain ⟨hl, hr⟩ := (arrivalIndex_eq_iff hA hdiv (u t) k).mp rfl
    by_cases he : k = 0 ∨ A k < u t
    · refine ⟨v k, tendsto_const_nhds.congr' ?_⟩
      have hh : ∀ᶠ s in 𝓝[<] t, k = 0 ∨ A k ≤ u s := by
        rcases he with h | h
        · exact Eventually.of_forall fun _ => Or.inl h
        · exact ((hu.continuousAt.tendsto.eventually (Ioi_mem_nhds h)).filter_mono
            nhdsWithin_le_nhds).mono fun _ hs => Or.inr hs.le
      filter_upwards [self_mem_nhdsWithin, hh] with s hs hsl
      exact congrArg v ((arrivalIndex_eq_iff hA hdiv (u s) k).mpr
        ⟨hsl, (hu' hs).trans hr⟩).symm
    · have hk₀ : k ≠ 0 := fun h => he (Or.inl h)
      have hkt : A k = u t :=
        (hl.resolve_left hk₀).antisymm (le_of_not_gt (fun h => he (Or.inr h)))
      have hk : k - 1 + 1 = k := by omega
      have hleft : A (k - 1) < u t := (hA (by omega : k - 1 < k)).trans_eq hkt
      refine ⟨v (k - 1), tendsto_const_nhds.congr' ?_⟩
      have hI : ∀ᶠ s in 𝓝[<] t, A (k - 1) < u s :=
        (hu.continuousAt.tendsto.eventually (Ioi_mem_nhds hleft)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hI] with s hs hsl
      exact congrArg v ((arrivalIndex_eq_iff hA hdiv (u s) (k - 1)).mpr
        ⟨Or.inr hsl.le, (hu' hs).trans_eq (hkt.symm.trans (congrArg A hk.symm))⟩).symm

private theorem monotone_arrivalIndex {A : ℕ → ℝ} (hA : StrictMono A)
    (hdiv : Tendsto A atTop atTop) : Monotone (arrivalIndex A) := by
  intro s t hst
  by_contra! h
  obtain ⟨hs, _⟩ := (arrivalIndex_eq_iff hA hdiv s (arrivalIndex A s)).mp rfl
  obtain ⟨_, ht⟩ := (arrivalIndex_eq_iff hA hdiv t (arrivalIndex A t)).mp rfl
  have hs' := hs.resolve_left (by omega)
  exact (ht.trans_le ((hA.monotone (Nat.succ_le_of_lt h)).trans (hs'.trans hst))).false

end BGW.Probability.TimeChange.Lamperti
