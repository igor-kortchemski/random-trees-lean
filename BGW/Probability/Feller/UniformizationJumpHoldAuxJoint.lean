/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationJumpHoldAuxHistory
import all BGW.Probability.Feller.UniformizationJumpHoldAuxGeometric
import all BGW.Probability.Feller.UniformizationJumpHoldAuxRaw

/-!
# The joint law of the retained history and the next pair

The first accepted destination and the rescaled waiting time have a product law given the
retained history. The zero-rate row uses the next unused fallback clock and a Dirac destination.
-/

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal Classical

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.RealWalk
open BGW.Probability.JumpHold (lastStateKernel)

private theorem paddingRun_iff_false (z : ℕ → Bool × ℝ) {i j : ℕ} (hij : i ≤ j)
    (hpad : ∀ l, (z (l + 1)).1 = false → (z (l + 1)).2 = (z l).2) :
    paddingRun hij (frestrictLe j z) ↔ ∀ l, i < l → l ≤ j → (z l).1 = false := by
  constructor
  · intro h l hl hl'
    have hh := congrArg Prod.fst (h ⟨l, Finset.mem_Ioc.mpr ⟨hl, hl'⟩⟩)
    exact hh
  · intro hf l
    have hl := Finset.mem_Ioc.mp l.2
    have hs (k : ℕ) (hk : i + k ≤ j) : (z (i + k)).2 = (z i).2 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (hpad (i + k) (hf _ (by omega) hk)).trans (ih (by omega))
    change z l = (false, (z i).2)
    have hli : i < (l : ℕ) := hl.1
    have hlj : (l : ℕ) ≤ j := hl.2
    have hk : i + ((l : ℕ) - i) = (l : ℕ) := by omega
    have hle : i + ((l : ℕ) - i) ≤ j := hk.le.trans hlj
    have hs' := hs ((l : ℕ) - i) hle
    rw [hk] at hs'
    exact Prod.ext (hf _ hli hlj) hs'

private theorem acceptedBlock_iff (z : ℕ → Bool × ℝ) (i k : ℕ)
    (hpad : ∀ l, (z (l + 1)).1 = false → (z (l + 1)).2 = (z l).2)
    (he : ∃ l, i < l ∧ (z l).1 = true) :
    paddingRun (Nat.le_add_right i k) (frestrictLe (i + k) z) ∧
      (z (i + k + 1)).1 = true ↔ nextAccepted z i = i + k + 1 := by
  rw [paddingRun_iff_false _ _ hpad]
  constructor
  · rintro ⟨hf, ht⟩
    exact nextAccepted_eq_of_first (by omega) ht fun l hl hlt => hf l hl (by omega)
  · intro h
    obtain ⟨_, ht, hf⟩ := nextAccepted_first he
    rw [h] at ht hf
    exact ⟨fun l hl hle => hf l hl (by omega), ht⟩

private noncomputable def blockClockFactor (p : ℝ) (k : ℕ) (A : Set ℝ) : ℝ≥0∞ :=
  (uniformizedClockLaw.map (fun c => p * partialSum c (k + 1))) A

private theorem measurable_blockClockFactor (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun p => blockClockFactor p k A) := by
  have hm : Measurable (fun u : ℝ × (ℕ → ℝ) => u.1 * partialSum u.2 (k + 1)) :=
    measurable_fst.mul ((measurable_partialSum _).comp measurable_snd)
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have hmap (p : ℝ) : blockClockFactor p k A =
      uniformizedClockLaw ((fun c => p * partialSum c (k + 1)) ⁻¹' A) := by
    exact Measure.map_apply (measurable_const.mul (measurable_partialSum _)) hA
  simp_rw [hmap]
  exact measurable_measure_prodMk_left (ν := uniformizedClockLaw) (hA.preimage hm)

private theorem tsum_blockClockFactor {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∑' k : ℕ, ENNReal.ofReal ((1 - p) ^ k * p) * blockClockFactor p k A) = expMeasure 1 A := by
  let v : unitInterval := ⟨p, hp.le, hp₁⟩
  have hv : v ≠ 0 := fun h => hp.ne' (congrArg Subtype.val h)
  have hm : Measurable (fun t : ℝ => p * t) := measurable_const.mul measurable_id
  rw [← map_geometricExponentialMixture_mul_rate hp hp₁, Measure.map_apply hm hA,
    geometricExponentialMixture, Measure.bind_apply (hA.preimage hm)
      (measurable_of_countable _).aemeasurable, geometricMeasure_eq hv,
    lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  apply tsum_congr
  intro k
  congr 1
  symm
  change (sumLaw unitClock (k + 1) : Measure ℝ) ((fun t => p * t) ⁻¹' A) =
    (uniformizedClockLaw.map ((fun t => p * t) ∘ (fun c => partialSum c (k + 1)))) A
  rw [← Measure.map_map hm (measurable_partialSum _), Measure.map_apply hm hA]
  rfl

private theorem tsum_acceptedClock (J : Kernel ℝ ℝ) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (y : ℝ)
    (hle : J y univ ≤ C) (hy : J y univ ≠ 0) (B : Set ℝ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (∑' k : ℕ, blockClockFactor ((J y univ).toReal / C.toReal) k A *
      ((1 - C⁻¹ * J y univ) ^ k * (C⁻¹ * J y B))) =
      expMeasure 1 A * ((J y univ)⁻¹ * J y B) := by
  let q := J y univ
  let a := C⁻¹ * q
  have hqtop : q ≠ ⊤ := ne_top_of_le_ne_top hCtop hle
  have hale : a ≤ 1 := calc
    _ ≤ C⁻¹ * C := by
      change C⁻¹ * q ≤ C⁻¹ * C
      gcongr
    _ = 1 := ENNReal.inv_mul_cancel hC₀ hCtop
  have hatop : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hale
  have hapos : 0 < a.toReal := ENNReal.toReal_pos
    (mul_ne_zero (ENNReal.inv_ne_zero.mpr hCtop) hy) hatop
  have hap₁ : a.toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hale
  have hp : q.toReal / C.toReal = a.toReal := by
    rw [show a = q / C by simp [a, div_eq_mul_inv, mul_comm], ENNReal.toReal_div]
  have hmass : C⁻¹ * J y B = a * (q⁻¹ * J y B) := by
    calc
      _ = C⁻¹ * (q * q⁻¹) * J y B := by rw [ENNReal.mul_inv_cancel hy hqtop, mul_one]
      _ = _ := by dsimp only [a]; ac_rfl
  have hw (k : ℕ) : (1 - a) ^ k * a = ENNReal.ofReal ((1 - a.toReal) ^ k * a.toReal) := by
    rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hap₁) _),
      ENNReal.ofReal_pow (sub_nonneg.mpr hap₁), ENNReal.ofReal_toReal hatop,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hatop]
    norm_num
  calc
    _ = (∑' k : ℕ, ENNReal.ofReal ((1 - a.toReal) ^ k * a.toReal) *
          blockClockFactor a.toReal k A) * (q⁻¹ * J y B) := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro k
      change blockClockFactor (q.toReal / C.toReal) k A *
        ((1 - a) ^ k * (C⁻¹ * J y B)) = _
      rw [hp, hmass, ← hw]
      ac_rfl
    _ = _ := by rw [tsum_blockClockFactor hapos hap₁ hA]

private noncomputable def tickWeight (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞) {n i : ℕ}
    (S : Set (RetainedHistory n)) (u : MarkedPrefix i) : ℝ≥0∞ :=
  if retainedIndex q (fillMarked u) n = i then
    (uniformizedClockLaw.prod uniformizedClockLaw)
      {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S}
  else 0

private theorem measurable_tickWeight {q : ℝ → ℝ≥0∞} (hq : Measurable q) (C : ℝ≥0∞)
    {n i : ℕ} {S : Set (RetainedHistory n)} (hS : MeasurableSet S) :
    Measurable (tickWeight q C (i := i) S) := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have hm : Measurable (fun p : MarkedPrefix i × ((ℕ → ℝ) × (ℕ → ℝ)) =>
      tickHistory q C p.1 (prefixVec i p.2.1) (prefixVec n p.2.2)) :=
    (measurable_tickHistory hq C n i).comp (measurable_fst.prodMk
      (((measurable_prefixVec _).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_prefixVec _).comp (measurable_snd.comp measurable_snd))))
  exact Measurable.ite
    (measurableSet_eq_fun ((measurable_retainedIndex hq n).comp (measurable_fillMarked i))
      measurable_const) (measurable_measure_prodMk_left (hS.preimage hm)) measurable_const

private theorem tickWeight_eq (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞) {n i : ℕ}
    (S : Set (RetainedHistory n)) (z : ℕ → Bool × ℝ)
    (he : ∀ j, q (z j).2 ≠ 0 → ∃ k, j < k ∧ (z k).1 = true) :
    tickWeight q C S (frestrictLe i z) =
      (uniformizedClockLaw.prod uniformizedClockLaw) {c | retainedIndex q z n = i ∧
        frestrictLe n (unitPairs (retainedSource q C ((z, c.1), c.2))) ∈ S} := by
  classical
  obtain ⟨hiff, hagree⟩ := retainedIndex_fill q z he i n
  have hi : retainedIndex q (fillMarked (frestrictLe i z)) n = i ↔ retainedIndex q z n = i := by
    constructor
    · intro h
      exact (hagree (hiff.mpr h.le)).symm.trans h
    · intro h
      exact (hagree h.le).trans h
  by_cases hz : retainedIndex q z n = i
  · rw [tickWeight, ite_eq_left (hi.mpr hz)]
    congr 1
    ext c
    simp only [mem_ofPred_eq, hz, true_and]
    rw [tickHistory_eq q C ((z, c.1), c.2) n i hz.le he]
  · simp [tickWeight, hi, hz]

private theorem measure_prod_shift_inter_prefix {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (i : ℕ)
    (S : Set (α × (Fin i → ℝ))) (hS : MeasurableSet S)
    (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    (μ.prod uniformizedClockLaw) {p | (p.1, prefixVec i p.2) ∈ S ∧ shift i p.2 ∈ A} =
      (μ.prod uniformizedClockLaw) {p | (p.1, prefixVec i p.2) ∈ S} * uniformizedClockLaw A := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have hpre : Measurable (fun p : α × (ℕ → ℝ) => (p.1, prefixVec i p.2)) :=
    measurable_fst.prodMk ((measurable_prefixVec _).comp measurable_snd)
  have hshift : Measurable (fun p : α × (ℕ → ℝ) => shift i p.2) :=
    (measurable_shift _).comp measurable_snd
  change (μ.prod uniformizedClockLaw)
    ((fun p : α × (ℕ → ℝ) => (p.1, prefixVec i p.2)) ⁻¹' S ∩
      (fun p => shift i p.2) ⁻¹' A) =
    (μ.prod uniformizedClockLaw) ((fun p => (p.1, prefixVec i p.2)) ⁻¹' S) * _
  rw [Measure.prod_apply ((hS.preimage hpre).inter (hA.preimage hshift)),
    Measure.prod_apply (hS.preimage hpre)]
  rw [← lintegral_mul_const _ (measurable_measure_prodMk_left (hS.preimage hpre))]
  apply lintegral_congr
  intro a
  exact measure_prefix_inter_shift unitClock i (hS.preimage measurable_prodMk_left) hA

private abbrev ClockPair := (ℕ → ℝ) × (ℕ → ℝ)

private noncomputable def clockPairLaw : Measure ClockPair :=
  uniformizedClockLaw.prod uniformizedClockLaw

private theorem measure_tickHistory_primary {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) {n i : ℕ} (u : MarkedPrefix i) {S : Set (RetainedHistory n)}
    (hS : MeasurableSet S)
    (p : ℝ) (k : ℕ) {A : Set ℝ} (hA : MeasurableSet A) :
    clockPairLaw {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S ∧
      p * (∑ l ∈ Finset.Ico i (i + k + 1), c.1 l) ∈ A} =
    clockPairLaw {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S} *
      blockClockFactor p k A := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let E : Set ((Fin i → ℝ) × (ℕ → ℝ)) :=
    {v | tickHistory q C u v.1 (prefixVec n v.2) ∈ S}
  have hE : MeasurableSet E := hS.preimage ((measurable_tickHistory hq C n i).comp
    (measurable_const.prodMk (measurable_fst.prodMk
      ((measurable_prefixVec _).comp measurable_snd))))
  let W : Set (ℕ → ℝ) := {c | p * partialSum c (k + 1) ∈ A}
  have hW : MeasurableSet W :=
    hA.preimage (measurable_const.mul (measurable_partialSum _))
  rw [show {c : ClockPair | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S ∧
        p * (∑ l ∈ Finset.Ico i (i + k + 1), c.1 l) ∈ A} =
      {c : ClockPair | (prefixVec i c.1, c.2) ∈ E ∧ shift i c.1 ∈ W} by
    ext c
    have hs : (∑ l ∈ Finset.Ico i (i + k + 1), c.1 l) = partialSum (shift i c.1) (k + 1) := by
      rw [Finset.sum_Ico_eq_sum_range, show i + k + 1 - i = k + 1 by omega]
      simp only [partialSum, shift]
    simp only [mem_ofPred_eq, E, W, hs]]
  have hm : Measurable (fun c => p * partialSum c (k + 1)) :=
    measurable_const.mul (measurable_partialSum _)
  rw [clockPairLaw, measure_prod_prefix_inter_shift _ i E hE W hW, blockClockFactor,
    Measure.map_apply hm hA]
  rfl

private theorem measure_tickHistory_fallback {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) {n i : ℕ} (u : MarkedPrefix i) {S : Set (RetainedHistory n)}
    (hS : MeasurableSet S)
    {A : Set ℝ} (hA : MeasurableSet A) :
    clockPairLaw {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S ∧ c.2 n ∈ A} =
    clockPairLaw {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S} *
      expMeasure 1 A := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let E : Set ((ℕ → ℝ) × (Fin n → ℝ)) :=
    {v | tickHistory q C u (prefixVec i v.1) v.2 ∈ S}
  have hE : MeasurableSet E := hS.preimage ((measurable_tickHistory hq C n i).comp
    (measurable_const.prodMk (((measurable_prefixVec _).comp measurable_fst).prodMk
      measurable_snd)))
  let W : Set (ℕ → ℝ) := {c | c 0 ∈ A}
  have hW : MeasurableSet W := hA.preimage (measurable_pi_apply _)
  have hw : uniformizedClockLaw W = expMeasure 1 A := by
    rw [show W = (fun c : ℕ → ℝ => c 0) ⁻¹' A from rfl,
      ← Measure.map_apply (measurable_pi_apply 0) hA]
    exact congrArg (fun m : Measure ℝ => m A) (map_coord unitClock 0)
  rw [← hw, clockPairLaw]
  exact measure_prod_shift_inter_prefix _ n E hE W hW

private noncomputable def retainedHistoryAt (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (n : ℕ)
    (w : RetentionSource) : RetainedHistory n :=
  frestrictLe n (unitPairs (retainedSource q C w))

private noncomputable def retainedPairAt (q : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (n : ℕ)
    (w : RetentionSource) : ℝ × WithTop ℝ := unitPairs (retainedSource q C w) (n + 1)

private theorem measurable_retainedHistoryAt {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) (n : ℕ) : Measurable (retainedHistoryAt q C n) :=
  (measurable_frestrictLe _).comp (measurable_unitPairs.comp (measurable_retainedSource hq C))

private theorem measurable_retainedPairAt {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (C : ℝ≥0∞) (n : ℕ) : Measurable (retainedPairAt q C n) :=
  (measurable_pi_apply _).comp (measurable_unitPairs.comp (measurable_retainedSource hq C))

private noncomputable def zeroRowFactor (q : ℝ → ℝ≥0∞) (A : Set ℝ)
    (B : Set (WithTop ℝ)) (y : ℝ) : ℝ≥0∞ :=
  if q y = 0 ∧ (y : WithTop ℝ) ∈ B then expMeasure 1 A else 0

private theorem clock_rectangle (q : ℝ → ℝ≥0∞) (hq : Measurable q) (C : ℝ≥0∞)
    (n i : ℕ) {S : Set (RetainedHistory n)} (hS : MeasurableSet S)
    {A : Set ℝ} (hA : MeasurableSet A) (B : Set (WithTop ℝ))
    (z : ℕ → Bool × ℝ)
    (he : ∀ j, q (z j).2 ≠ 0 → ∃ k, j < k ∧ (z k).1 = true)
    (hpad : ∀ l, (z (l + 1)).1 = false → (z (l + 1)).2 = (z l).2) :
    clockPairLaw {c | retainedIndex q z n = i ∧ retainedHistoryAt q C n ((z, c.1), c.2) ∈ S ∧
        retainedPairAt q C n ((z, c.1), c.2) ∈ A ×ˢ B} =
      tickWeight q C S (frestrictLe i z) * zeroRowFactor q A B (z i).2 +
      (∑' k : ℕ, if q (z i).2 ≠ 0 ∧
        paddingRun (Nat.le_add_right i k) (frestrictLe (i + k) z) ∧
        (z (i + k + 1)).1 = true ∧ ((z (i + k + 1)).2 : WithTop ℝ) ∈ B
        then tickWeight q C S (frestrictLe i z) *
          blockClockFactor ((q (z i).2).toReal / C.toReal) k A else 0) := by
  let u := frestrictLe i z
  let H := tickWeight q C S u
  have hH (h : retainedIndex q z n = i) : H = clockPairLaw
      {c | tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) ∈ S} := by
    have heq := (retainedIndex_fill q z he i n).2 h.le
    simp [H, u, tickWeight, heq, h, clockPairLaw]
  by_cases hi : retainedIndex q z n = i
  · have hhist (c : ClockPair) : retainedHistoryAt q C n ((z, c.1), c.2) =
        tickHistory q C u (prefixVec i c.1) (prefixVec n c.2) :=
      (tickHistory_eq q C ((z, c.1), c.2) n i hi.le he).symm
    by_cases hy : q (z i).2 = 0
    · have hnext : retainedIndex q z (n + 1) = i := by simp [retainedIndex, hi, hy]
      have hp (c : ClockPair) : retainedPairAt q C n ((z, c.1), c.2) =
          (c.2 n, ((z i).2 : WithTop ℝ)) := by
        simp [retainedPairAt, unitPairs, retainedSource, hi, hnext, hy]
      simp only [hi, true_and, hhist, hp, hy, ne_eq, not_true_eq_false, false_and, ite_false,
        tsum_zero, add_zero, zeroRowFactor]
      by_cases hb : ((z i).2 : WithTop ℝ) ∈ B
      · simp only [hb, mem_prod, and_true, ite_true]
        rw [measure_tickHistory_fallback hq C u hS hA, ← hH hi]
      · simp [hb]
    · have hj := (nextAccepted_first (he i hy)).1
      let k := nextAccepted z i - (i + 1)
      have hk : nextAccepted z i = i + k + 1 := by omega
      have hnext : retainedIndex q z (n + 1) = i + k + 1 := by
        simp [retainedIndex, hi, hy, hk]
      have hp (c : ClockPair) : retainedPairAt q C n ((z, c.1), c.2) =
          ((q (z i).2).toReal / C.toReal * (∑ l ∈ Finset.Ico i (i + k + 1), c.1 l),
            ((z (i + k + 1)).2 : WithTop ℝ)) := by
        simp [retainedPairAt, unitPairs, retainedSource, hi, hnext, hy]
      have hblock (l : ℕ) :
          (paddingRun (Nat.le_add_right i l) (frestrictLe (i + l) z) ∧
            (z (i + l + 1)).1 = true ∧ ((z (i + l + 1)).2 : WithTop ℝ) ∈ B) ↔
          l = k ∧ ((z (i + k + 1)).2 : WithTop ℝ) ∈ B := by
        rw [← and_assoc, acceptedBlock_iff _ _ _ hpad (he i hy), hk]
        constructor
        · rintro ⟨h, hb⟩
          have hl : l = k := by omega
          exact ⟨hl, hl ▸ hb⟩
        · rintro ⟨rfl, hb⟩
          exact ⟨rfl, hb⟩
      simp only [hi, true_and, hhist, hp, hy, ne_eq, not_false_eq_true, hblock,
        zeroRowFactor, false_and, ite_false, mul_zero, zero_add]
      by_cases hb : ((z (i + k + 1)).2 : WithTop ℝ) ∈ B
      · simp only [hb, mem_prod, and_true]
        rw [tsum_eq_single k, ite_eq_left rfl,
          measure_tickHistory_primary hq C u hS _ _ hA, ← hH hi]
        exact fun l hl => ite_eq_right hl
      · simp [hb]
  · have hz : tickWeight q C S (frestrictLe i z) = 0 := by
      rw [tickWeight_eq q C S z he]
      simp [hi]
    simp [hi, hz]

private theorem lintegral_clock_rectangle (J : Kernel ℝ ℝ) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (hle : ∀ y, J y univ ≤ C) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] (κ : Kernel (WithTop ℝ) (WithTop ℝ))
    (hκrow : ∀ y : ℝ, κ (y : WithTop ℝ) =
      if J y univ = 0 then Measure.dirac (y : WithTop ℝ)
      else (J y univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ)))
    (n i : ℕ) {S : Set (RetainedHistory n)} (hS : MeasurableSet S)
    {A : Set ℝ} (hA : MeasurableSet A) {B : Set (WithTop ℝ)} (hB : MeasurableSet B) :
    let q := fun y => J y univ
    ∫⁻ z, clockPairLaw {c | retainedIndex q z n = i ∧
        retainedHistoryAt q C n ((z, c.1), c.2) ∈ S ∧
        retainedPairAt q C n ((z, c.1), c.2) ∈ A ×ˢ B} ∂markedChainLaw J C x =
    ∫⁻ z, tickWeight q C S (frestrictLe i z) *
      (expMeasure 1 A * κ ((z i).2 : WithTop ℝ) B) ∂markedChainLaw J C x := by
  let q (y : ℝ) := J y univ
  have hq : Measurable q := Kernel.measurable_coe J MeasurableSet.univ
  let Q := markedChainLaw J C x
  let W := tickWeight q C (i := i) S
  have hW : Measurable W := measurable_tickWeight hq C hS
  let y (z : ℕ → Bool × ℝ) := (z i).2
  have hy : Measurable y := measurable_snd.comp (measurable_pi_apply _)
  let B' := (fun r : ℝ => (r : WithTop ℝ)) ⁻¹' B
  have hB' : MeasurableSet B' := hB.preimage WithTop.measurable_coe
  let f (k : ℕ) (u : MarkedPrefix i) := if q (prefixState u) ≠ 0 then
    W u * blockClockFactor ((q (prefixState u)).toReal / C.toReal) k A else 0
  have hf (k : ℕ) : Measurable (f k) := Measurable.ite
    ((measurableSet_eq_fun (hq.comp (measurable_prefixState _)) measurable_const).compl)
    (hW.mul ((measurable_blockClockFactor k hA).comp
      ((ENNReal.measurable_toReal.comp (hq.comp (measurable_prefixState _))).div_const _)))
    measurable_const
  let d (k : ℕ) (z : ℕ → Bool × ℝ) :=
    if paddingRun (Nat.le_add_right i k) (frestrictLe (i + k) z) ∧
      (z (i + k + 1)).1 = true ∧ (z (i + k + 1)).2 ∈ B'
    then f k (frestrictLe i z) else 0
  have hd (k : ℕ) : Measurable (d k) := Measurable.ite
    (((measurableSet_paddingRun (Nat.le_add_right i k)).preimage (measurable_frestrictLe _)).inter
      (((measurableSet_singleton true).preimage (measurable_fst.comp (measurable_pi_apply _))).inter
        (hB'.preimage (measurable_snd.comp (measurable_pi_apply _)))))
    ((hf k).comp (measurable_frestrictLe _)) measurable_const
  let g (k : ℕ) (z : ℕ → Bool × ℝ) := f k (frestrictLe i z) *
    ((1 - C⁻¹ * q (y z)) ^ k * (C⁻¹ * J (y z) B'))
  have hg (k : ℕ) : Measurable (g k) := ((hf k).comp (measurable_frestrictLe _)).mul
    (((measurable_const.sub (measurable_const.mul (hq.comp hy))).pow_const k).mul
      (measurable_const.mul ((Kernel.measurable_coe J hB').comp hy)))
  let Z (z : ℕ → Bool × ℝ) := W (frestrictLe i z) * zeroRowFactor q A B (y z)
  have hZ : Measurable Z := (hW.comp (measurable_frestrictLe _)).mul
    (Measurable.ite ((measurableSet_eq_fun (hq.comp hy) measurable_const).inter
      (hB'.preimage hy)) measurable_const measurable_const)
  change _ = ∫⁻ z, W (frestrictLe i z) * (expMeasure 1 A * κ (y z : WithTop ℝ) B) ∂Q
  calc
    _ = ∫⁻ z, Z z + (∑' k, d k z) ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_markedChain_accept J C hCtop x, ae_markedChain_padding J C x] with z he hp
      rw [clock_rectangle q hq C n i hS hA B z he (fun j => (hp j).1)]
      apply congrArg (Z z + ·)
      apply tsum_congr
      intro k
      by_cases hy0 : q (y z) = 0 <;> simp [d, f, y, W, B', prefixState, hy0]
    _ = (∫⁻ z, Z z ∂Q) + ∑' k, ∫⁻ z, d k z ∂Q := by
      rw [lintegral_add_left hZ, lintegral_tsum (fun k => (hd k).aemeasurable)]
    _ = (∫⁻ z, Z z ∂Q) + ∑' k, ∫⁻ z, g k z ∂Q := by
      congr 1
      exact tsum_congr fun k => lintegral_acceptedBlock J C x i k (f k) (hf k) B' hB'
    _ = ∫⁻ z, Z z + (∑' k, g k z) ∂Q := by
      rw [lintegral_add_left hZ, lintegral_tsum (fun k => (hg k).aemeasurable)]
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [hκrow]
      by_cases h0 : q (y z) = 0
      · rw [ite_eq_left h0, Measure.dirac_apply' _ hB]
        by_cases hb : (y z : WithTop ℝ) ∈ B <;>
          simp [Z, g, f, prefixState, y, h0, zeroRowFactor, hb, Set.indicator]
      · rw [ite_eq_right h0, Measure.smul_apply, Measure.map_apply WithTop.measurable_coe hB]
        have hh (k : ℕ) : g k z = W (frestrictLe i z) *
            (blockClockFactor ((q (y z)).toReal / C.toReal) k A *
              ((1 - C⁻¹ * q (y z)) ^ k * (C⁻¹ * J (y z) B'))) := by
          change (if q (y z) ≠ 0 then W (frestrictLe i z) *
            blockClockFactor ((q (y z)).toReal / C.toReal) k A else 0) * _ = _
          rw [ite_eq_left h0, mul_assoc]
        simp only [Z, zeroRowFactor, h0, false_and, ite_false, mul_zero, zero_add, hh]
        rw [ENNReal.tsum_mul_left, tsum_acceptedClock J hC₀ hCtop _ (hle _) h0 B' hA]
        rfl

private theorem lintegral_eq_tsum_by_index {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {idx : Ω → ℕ} (hi : Measurable idx) {f : Ω → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f w ∂μ = ∑' i : ℕ, ∫⁻ w, (if idx w = i then f w else 0) ∂μ := by
  have hm (i : ℕ) : Measurable (fun w => if idx w = i then f w else 0) :=
    Measurable.ite (hi (measurableSet_singleton i)) hf measurable_const
  rw [← lintegral_tsum (fun i => (hm i).aemeasurable)]
  apply lintegral_congr
  intro w
  rw [tsum_eq_single (idx w), ite_eq_left rfl]
  exact fun j hj => ite_eq_right (Ne.symm hj)

private theorem retained_unitPairLaw (J : Kernel ℝ ℝ) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (hle : ∀ y, J y univ ≤ C) (x : ℝ)
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [IsMarkovKernel κ]
    (hκrow : ∀ y : ℝ, κ (y : WithTop ℝ) =
      if J y univ = 0 then Measure.dirac (y : WithTop ℝ)
      else (J y univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))) (n : ℕ) :
    letI := isMarkovKernel_markedKernel J hC₀ hCtop hle
    let μ := markedRetentionLaw J C x
    let Y := unitPairs ∘ retainedSource (fun y => J y univ) C
    μ.map (fun w => (frestrictLe n (Y w), Y w (n + 1))) =
      (μ.map (fun w => frestrictLe n (Y w))) ⊗ₘ unitPairKernel κ n := by
  let _ := isMarkovKernel_markedKernel J hC₀ hCtop hle
  let μ := markedRetentionLaw J C x
  let Q := markedChainLaw J C x
  let q (y : ℝ) := J y univ
  let H := retainedHistoryAt q C n
  let P := retainedPairAt q C n
  let idx (w : RetentionSource) := retainedIndex q w.1.1 n
  let last (p : RetainedHistory n) := (p ⟨n, by simp⟩).2
  let e : RetentionSource ≃ᵐ (ℕ → Bool × ℝ) × ClockPair := MeasurableEquiv.prodAssoc
  let _ := isProbabilityMeasure_uniformizedClockLaw
  let _ := isProbabilityMeasure_markedRetentionLaw J C x
  let : ∀ j, IsMarkovKernel (lastStateKernel (markedStateKernel J C) j) := by
    intro j
    unfold lastStateKernel
    infer_instance
  let _ : IsProbabilityMeasure Q := by unfold Q markedChainLaw; infer_instance
  let _ : IsProbabilityMeasure clockPairLaw := by unfold clockPairLaw; infer_instance
  let _ := isProbabilityMeasure_expMeasure (r := 1) one_pos
  let _ : IsMarkovKernel (unitPairKernel κ n) := by unfold unitPairKernel; infer_instance
  have hq : Measurable q := Kernel.measurable_coe J MeasurableSet.univ
  have hH : Measurable H := measurable_retainedHistoryAt hq C n
  have hP : Measurable P := measurable_retainedPairAt hq C n
  have hi : Measurable idx :=
    (measurable_retainedIndex hq n).comp (measurable_fst.comp measurable_fst)
  have hl : Measurable last := measurable_snd.comp (measurable_pi_apply _)
  have he : μ.map e = Q.prod clockPairLaw := Measure.prodAssoc_prod
  have hlast (w : RetentionSource) : last (H w) = ((w.1.1 (idx w)).2 : WithTop ℝ) := by
    cases n <;> rfl
  change μ.map (fun w => (H w, P w)) = (μ.map H) ⊗ₘ unitPairKernel κ n
  let _ : IsProbabilityMeasure (μ.map (fun w => (H w, P w))) :=
    (Measure.isProbabilityMeasure_map_iff (hH.prodMk hP).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (μ.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  apply Measure.ext_prod₃
  intro S A B hS hA hB
  let L := (fun w => (H w, P w)) ⁻¹' (S ×ˢ A ×ˢ B)
  have hL : MeasurableSet L := (hS.prod (hA.prod hB)).preimage (hH.prodMk hP)
  let F (w : RetentionSource) := expMeasure 1 A * κ (last (H w)) B
  have hF : Measurable F := measurable_const.mul ((Kernel.measurable_coe κ hB).comp (hl.comp hH))
  have hkernel (p : RetainedHistory n) : unitPairKernel κ n p (A ×ˢ B) =
      expMeasure 1 A * κ (last p) B := by
    rw [unitPairKernel, Kernel.prod_apply_prod, Kernel.const_apply, Kernel.comap_apply]
  rw [Measure.map_apply (hH.prodMk hP) (hS.prod (hA.prod hB)),
    Measure.compProd_apply_prod hS (hA.prod hB)]
  simp_rw [hkernel]
  have hg : Measurable (fun p => expMeasure 1 A * κ (last p) B) :=
    measurable_const.mul ((Kernel.measurable_coe κ hB).comp hl)
  rw [← lintegral_indicator hS, lintegral_map (hg.indicator hS) hH,
    ← lintegral_indicator_one hL]
  have hL₁ : Measurable (L.indicator (1 : RetentionSource → ℝ≥0∞)) :=
    measurable_const.indicator hL
  have hRight : Measurable (fun w => S.indicator (fun p => expMeasure 1 A * κ (last p) B) (H w)) :=
    (hg.indicator hS).comp hH
  rw [lintegral_eq_tsum_by_index μ hi hL₁, lintegral_eq_tsum_by_index μ hi hRight]
  apply tsum_congr
  intro i
  let E := {w : RetentionSource | idx w = i ∧ H w ∈ S ∧ P w ∈ A ×ˢ B}
  have hE : MeasurableSet E := (hi (measurableSet_singleton i)).inter hL
  have hleft : (fun w : RetentionSource =>
      if idx w = i then L.indicator (1 : RetentionSource → ℝ≥0∞) w else 0) =
    E.indicator 1 := by
    funext w
    by_cases hh : idx w = i <;> simp [E, L, hh, Set.indicator]
  let E' := {w : RetentionSource | idx w = i ∧ H w ∈ S}
  have hE' : MeasurableSet E' := (hi (measurableSet_singleton i)).inter (hS.preimage hH)
  have hright : (fun w : RetentionSource => if idx w = i then
      S.indicator (fun p => expMeasure 1 A * κ (last p) B) (H w) else 0) = E'.indicator F := by
    funext w
    by_cases hw : idx w = i <;> simp [E', F, hw, Set.indicator]
  calc
    _ = ∫⁻ w, E.indicator 1 w ∂μ := lintegral_congr (congrFun hleft)
    _ = μ E := lintegral_indicator_one hE
    _ = ∫⁻ z, clockPairLaw {c | ((z, c.1), c.2) ∈ E} ∂Q := by
      have hs : MeasurableSet (e.symm ⁻¹' E) := hE.preimage e.symm.measurable
      calc
        _ = (Q.prod clockPairLaw) (e.symm ⁻¹' E) := by
          rw [← he, Measure.map_apply e.measurable hs, Set.preimage_preimage]
          simp
        _ = _ := Measure.prod_apply hs
    _ = ∫⁻ z, tickWeight q C S (frestrictLe i z) *
        (expMeasure 1 A * κ ((z i).2 : WithTop ℝ) B) ∂Q :=
      lintegral_clock_rectangle J hC₀ hCtop hle x κ hκrow n i hS hA hB
    _ = ∫⁻ z, ∫⁻ c, E'.indicator F (e.symm (z, c)) ∂clockPairLaw ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [ae_markedChain_accept J C hCtop x] with z hz
      rw [tickWeight_eq q C S z hz]
      let S' := {c : ClockPair | ((z, c.1), c.2) ∈ E'}
      have hS' : MeasurableSet S' := hE'.preimage (by fun_prop)
      let a := expMeasure 1 A * κ ((z i).2 : WithTop ℝ) B
      calc
        _ = ∫⁻ c, S'.indicator (fun _ => a) c ∂clockPairLaw := by
          rw [lintegral_indicator_const hS']
          exact mul_comm _ _
        _ = _ := by
          apply lintegral_congr
          intro c
          change S'.indicator (fun _ => a) c = E'.indicator F ((z, c.1), c.2)
          by_cases hc : idx ((z, c.1), c.2) = i
          · simp [E', S', F, hc, Set.indicator, hlast, a]
          · simp [E', S', hc, Set.indicator]
    _ = ∫⁻ w, E'.indicator F (e.symm w) ∂Q.prod clockPairLaw := by
      symm
      exact lintegral_prod _ ((hF.indicator hE').comp e.symm.measurable).aemeasurable
    _ = ∫⁻ w, E'.indicator F w ∂μ := by
      have hm : Measurable (fun w => E'.indicator F (e.symm w)) :=
        (hF.indicator hE').comp e.symm.measurable
      rw [← he, lintegral_map hm e.measurable]
      simp only [MeasurableEquiv.symm_apply_apply]
    _ = _ := lintegral_congr (congrFun hright.symm)

end BGW.Probability.Feller.UniformizationJumpHoldAux
