/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral

/-!
# Arrival reconstruction and stopping at a raw cap

Rational evaluations recover the arrival gaps measurably. The finite raw arrival sums are
adapted to the chain when the gaps are fixed, which allows restart at a capped index.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

private noncomputable def rationalArrival (N : ℝ → ℝ) (k : ℕ) : ℝ :=
  (⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (k : ℝ) ≤ N q then ENNReal.ofReal q else ⊤).toReal

private theorem measurable_rationalArrival {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℝ → ℝ} (hN : ∀ q : ℝ, Measurable (fun ω => N ω q)) (k : ℕ) :
    Measurable (fun ω => rationalArrival (N ω) k) := by
  apply Measurable.ennreal_toReal
  apply Measurable.iInf
  intro q
  have hs : MeasurableSet {ω : Ω | 0 ≤ (q : ℝ) ∧ (k : ℝ) ≤ N ω q} := by
    by_cases hq : 0 ≤ (q : ℝ)
    · simpa only [hq, true_and] using measurableSet_le measurable_const (hN q)
    · simp only [hq, false_and, ofPred_false, MeasurableSet.empty]
  exact measurable_const.ite hs measurable_const

private theorem rationalArrival_eq {N : ℝ → ℝ} {A : ℕ → ℝ} (k : ℕ) (hA : 0 ≤ A k)
    (hlevel : ∀ t ≥ 0, (k : ℝ) ≤ N t ↔ A k ≤ t) :
    rationalArrival N k = A k := by
  have he : (⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (k : ℝ) ≤ N q then ENNReal.ofReal q else ⊤) =
      ENNReal.ofReal (A k) := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, _, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      have hAq := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hA).mp hq
      have h'q : 0 ≤ (q : ℝ) := hA.trans hAq.le
      have hle := iInf_le
        (fun q : ℚ => if 0 ≤ (q : ℝ) ∧ (k : ℝ) ≤ N q then ENNReal.ofReal q else ⊤) q
      rw [ite_eq_left ⟨h'q, (hlevel _ h'q).mpr hAq.le⟩] at hle
      exact hq'.not_ge hle
    · apply le_iInf
      intro q
      split_ifs with h
      · exact ENNReal.ofReal_le_ofReal ((hlevel _ h.1).mp h.2)
      · exact le_top
  rw [rationalArrival, he, ENNReal.toReal_ofReal hA]

private noncomputable def clockGaps (N : ℝ → ℝ) (k : ℕ) : ℝ :=
  rationalArrival N (k + 1) - rationalArrival N k

private theorem measurable_clockGaps {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℝ → ℝ} (hN : ∀ q : ℝ, Measurable (fun ω => N ω q)) :
    Measurable (fun ω => clockGaps (N ω)) :=
  Measurable.of_eval fun k => (measurable_rationalArrival hN (k + 1)).sub
    (measurable_rationalArrival hN k)

private theorem clockGaps_recover {N : ℝ → ℝ} {A : ℕ → ℝ} (hA₀ : A 0 = 0)
    (hA : StrictMono A) (hdiv : Tendsto A atTop atTop)
    (hN : ∀ t, ∃ k : ℕ, N t = k) (hzero : ∀ t ≤ 0, N t = 0)
    (hlevel : ∀ (k : ℕ) t, 0 ≤ t → ((k : ℝ) ≤ N t ↔ A k ≤ t)) :
    clockGaps N ∈ goodGaps ∧ ∀ t : ℝ, (expCount (clockGaps N) t : ℝ) = N t := by
  have hApos (k : ℕ) : 0 ≤ A k := hA₀ ▸ hA.monotone (Nat.zero_le k)
  have he (k : ℕ) : clockGaps N k = A (k + 1) - A k := by
    unfold clockGaps
    rw [rationalArrival_eq _ (hApos _) (hlevel _), rationalArrival_eq _ (hApos _) (hlevel _)]
  have hsum (k : ℕ) : RealWalk.partialSum (clockGaps N) k = A k := by
    induction k with
    | zero => simpa [RealWalk.partialSum] using hA₀.symm
    | succ k ih =>
      change (∑ j ∈ Finset.range (k + 1), clockGaps N j) = _
      rw [Finset.sum_range_succ]
      change RealWalk.partialSum (clockGaps N) k + clockGaps N k = _
      rw [ih, he]
      ring
  have hg : clockGaps N ∈ goodGaps :=
    ⟨fun k => he k ▸ sub_pos.mpr (hA (Nat.lt_succ_self _)),
      by rwa [show RealWalk.partialSum (clockGaps N) = A from funext hsum]⟩
  refine ⟨hg, fun t => ?_⟩
  rw [expCount, regularGaps, ite_eq_left hg,
    show RealWalk.partialSum (clockGaps N) = A from funext hsum]
  by_cases ht : 0 ≤ t
  · obtain ⟨k, hk⟩ := hN t
    rw [hk, Nat.cast_inj, arrivalIndex_eq_iff hA hdiv]
    exact ⟨Or.inr ((hlevel k t ht).mp hk.ge), lt_of_not_ge fun h => by
      have h' := (hlevel (k + 1) t ht).mpr h
      rw [hk, Nat.cast_le] at h'
      omega⟩
  · rw [hzero _ (le_of_not_ge ht)]
    exact_mod_cast (arrivalIndex_eq_iff hA hdiv t 0).mpr
      ⟨Or.inl rfl, (lt_of_not_ge ht).trans_le (hApos 1)⟩

private noncomputable def prefixRawTime (a : ℕ → ℝ) (x : ℕ → ℕ) (z : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, z j / (if 0 < a (x j) then a (x j) else 1)

private theorem prefixRawTime_strictMono (a : ℕ → ℝ) (x : ℕ → ℕ) {z : ℕ → ℝ}
    (hz : ∀ k, 0 < z k) : StrictMono (prefixRawTime a x z) := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold prefixRawTime
  rw [Finset.sum_range_succ, lt_add_iff_pos_right]
  exact div_pos (hz k) (by split_ifs <;> positivity)

private theorem measurable_prefixRawTime (a : ℕ → ℝ) (k : ℕ) :
    Measurable (fun p : (ℕ → ℕ) × (ℕ → ℝ) => prefixRawTime a p.1 p.2 k) := by
  apply Finset.measurable_sum
  intro j _
  exact ((measurable_pi_apply j).comp measurable_snd).div
    ((measurable_of_countable fun l : ℕ => if 0 < a l then a l else 1).comp
      ((measurable_pi_apply j).comp measurable_fst))

private noncomputable def finiteRawIndex (a : ℕ → ℝ) (q : ℕ) (T : ℝ)
    (x : ℕ → ℕ) (z : ℕ → ℝ) : ℕ :=
  by
    classical
    exact Nat.findGreatest (fun k => prefixRawTime a x z k ≤ T) q

private theorem finiteRawIndex_le_iff {a : ℕ → ℝ} {x : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : ∀ k, 0 < z k) (q k : ℕ) (T : ℝ) :
    finiteRawIndex a q T x z ≤ k ↔ q ≤ k ∨ T < prefixRawTime a x z (k + 1) := by
  classical
  have hm := prefixRawTime_strictMono a x hz
  constructor
  · intro h
    by_cases hq : q ≤ k
    · exact Or.inl hq
    · right
      by_contra! he
      have hl := Nat.le_findGreatest (P := fun l => prefixRawTime a x z l ≤ T)
        (show k + 1 ≤ q by omega) he
      change k + 1 ≤ finiteRawIndex a q T x z at hl
      omega
  · rintro (hq | ht)
    · exact (Nat.findGreatest_le _).trans hq
    · by_contra! h
      have he := (Nat.findGreatest_eq_iff (P := fun l => prefixRawTime a x z l ≤ T)).mp
        (show _ = finiteRawIndex a q T x z from rfl) |>.2.1 (by omega)
      exact ht.not_ge ((hm.monotone (show k + 1 ≤ finiteRawIndex a q T x z by omega)).trans he)

private theorem measurableSet_prefixRawTime_gt (a : ℕ → ℝ) (z : ℕ → ℝ)
    (k : ℕ) (T : ℝ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
      {x | T < prefixRawTime a x z (k + 1)} := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap]
  let f (h : Π _ : Finset.Iic k, ℕ) : ℝ :=
    ∑ j : Fin (k + 1), z j / (if 0 < a (h ⟨j, by simp; omega⟩)
      then a (h ⟨j, by simp; omega⟩) else 1)
  refine ⟨f ⁻¹' Ioi T, (measurable_of_countable f) measurableSet_Ioi, ?_⟩
  ext x
  change T < f (Preorder.frestrictLe k x) ↔ T < prefixRawTime a x z (k + 1)
  rw [prefixRawTime, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem isStoppingTime_finiteRawIndex {a : ℕ → ℝ} {z : ℕ → ℝ}
    (hz : ∀ k, 0 < z k) (q : ℕ) (T : ℝ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (fun x => (finiteRawIndex a q T x z : WithTop ℕ)) := by
  intro k
  change MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k]
    {x | (finiteRawIndex a q T x z : WithTop ℕ) ≤ (k : WithTop ℕ)}
  by_cases hq : q ≤ k
  · have he : {x | (finiteRawIndex a q T x z : WithTop ℕ) ≤ (k : WithTop ℕ)} = univ := by
      ext x
      exact iff_of_true (WithTop.coe_le_coe.mpr ((finiteRawIndex_le_iff hz q k T).mpr
        (Or.inl hq))) (mem_univ x)
    rw [he]
    exact MeasurableSet.univ
  · have he : {x | (finiteRawIndex a q T x z : WithTop ℕ) ≤ (k : WithTop ℕ)} =
        {x | T < prefixRawTime a x z (k + 1)} := by
      ext x
      change ((finiteRawIndex a q T x z : WithTop ℕ) ≤ (k : WithTop ℕ)) ↔ _
      exact WithTop.coe_le_coe.trans ((finiteRawIndex_le_iff hz q k T).trans (or_iff_right hq))
    rw [he]
    exact measurableSet_prefixRawTime_gt a z k T

end BGW.Probability.TimeChange.Lamperti
