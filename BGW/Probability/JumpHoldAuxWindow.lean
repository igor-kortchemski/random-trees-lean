/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.JumpHoldAuxChain
import all BGW.Probability.JumpHoldAuxPath
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compensation for nonnegative marks in a time window
-/

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal

namespace BGW.Probability.JumpHold

private abbrev HoldingSource (E : Type*) := (ℕ → E) × (ℕ → ℝ)

local instance {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
  unfold lastStateKernel
  infer_instance

private noncomputable def holdingSourceLaw {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) : Measure (HoldingSource E) :=
  (Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure 1)

private noncomputable def holdingTimes {E : Type*} (q : E → ℝ≥0∞)
    (w : HoldingSource E) (n : ℕ) :=
  ∑ i ∈ Finset.range n, ENNReal.ofReal (w.2 i) / q (w.1 i)

private theorem measurable_holdingTimes {E : Type*} [MeasurableSpace E]
    {q : E → ℝ≥0∞} (hq : Measurable q) (n : ℕ) :
    Measurable (fun w : HoldingSource E => holdingTimes q w n) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply i).comp measurable_snd).ennreal_ofReal.div
      (hq.comp ((measurable_pi_apply i).comp measurable_fst))

private theorem monotone_holdingTimes {E : Type*} (q : E → ℝ≥0∞) (w : HoldingSource E) :
    Monotone (holdingTimes q w) :=
  monotone_nat_of_le_succ fun n => by simp [holdingTimes, Finset.sum_range_succ]

open scoped Classical in
private noncomputable def holdingValue {E : Type*} (c : E) (q : E → ℝ≥0∞)
    (w : HoldingSource E) (t : ℝ) : E :=
  if h : ∃ n, ENNReal.ofReal t < holdingTimes q w (n + 1) then w.1 (Nat.find h) else c

private theorem measurable_holdingValue {E : Type*} [MeasurableSpace E] (c : E)
    {q : E → ℝ≥0∞} (hq : Measurable q) :
    Measurable (fun p : HoldingSource E × ℝ => holdingValue c q p.1 p.2) := by
  classical
  let P := HoldingSource E × ℝ
  let S : Set P := {p | ∃ n, ENNReal.ofReal p.2 < holdingTimes q p.1 (n + 1)}
  have h (n : ℕ) : MeasurableSet {p : P | ENNReal.ofReal p.2 < holdingTimes q p.1 (n + 1)} :=
    measurableSet_lt measurable_snd.ennreal_ofReal
      ((measurable_holdingTimes hq (n + 1)).comp measurable_fst)
  have hS : MeasurableSet S := measurableSet_setOfPred.mpr
    (Measurable.exists fun n => measurableSet_setOfPred.mp (h n))
  have hm (n : ℕ) : Measurable (fun p : P => p.1.1 n) :=
    (measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)
  have hv : Measurable (fun p : S => p.1.1.1 (Nat.find p.2)) :=
    Measurable.find (fun n => (hm n).comp measurable_subtype_coe)
      (fun n => measurable_subtype_coe (h n)) Subtype.property
  exact hv.dite measurable_const hS

private abbrev HoldingPrefix (E : Type*) (n : ℕ) :=
  (Finset.Iic n → E) × (Iio n → ℝ)

private def holdingPrefix {E : Type*} (n : ℕ) (w : HoldingSource E) : HoldingPrefix E n :=
  (frestrictLe n w.1, (Iio n).domRestrict w.2)

open scoped Classical in
private noncomputable def markedHoldingJump {E M : Type*} [Zero M] (q : E → ℝ≥0∞)
    (I : Set ℝ) (D : Set (HoldingSource E)) (g : E × E → M) (n : ℕ)
    (w : HoldingSource E) : M :=
  if w ∈ D ∧ holdingTimes q w (n + 1) ≠ ⊤ ∧ (holdingTimes q w (n + 1)).toReal ∈ I
    then g (w.1 n, w.1 (n + 1)) else 0

private theorem measurable_markedHoldingJump {E M : Type*} [MeasurableSpace E]
    [MeasurableSpace M] [Zero M] {q : E → ℝ≥0∞} (hq : Measurable q)
    {I : Set ℝ} (hI : MeasurableSet I) {D : Set (HoldingSource E)} (hD : MeasurableSet D)
    {g : E × E → M} (hg : Measurable g) (n : ℕ) :
    Measurable (markedHoldingJump q I D g n) := by
  classical
  exact (hg.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
    ((measurable_pi_apply (n + 1)).comp measurable_fst))).ite
      (hD.inter (((measurable_holdingTimes hq (n + 1)) (measurableSet_singleton ⊤)).compl.inter
        ((measurable_holdingTimes hq (n + 1)).ennreal_toReal hI))) measurable_const

open scoped Classical in
private theorem lintegral_windowMark_eq {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n : ℕ)
    (q : E → ℝ≥0∞) (hq : Measurable q) (hqf : ∀ z, q z ≠ ⊤)
    {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ici 0)
    {D : Set (HoldingSource E)} {C : Set (HoldingPrefix E n)} (hC : MeasurableSet C)
    (htrace : ∀ᵐ w ∂holdingSourceLaw κ x, ∀ t ∈ I,
      ENNReal.ofReal t ≤ holdingTimes q w (n + 1) → (w ∈ D ↔ holdingPrefix n w ∈ C))
    {g : E × E → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ w, markedHoldingJump q I D g n w ∂holdingSourceLaw κ x) =
      ∫⁻ w, ∫⁻ t in I, (if w ∈ D ∧ holdingTimes q w n ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < holdingTimes q w (n + 1)
        then q (w.1 n) * (∫⁻ y, g (w.1 n, y) ∂κ (w.1 n)) else 0) ∂volume
        ∂holdingSourceLaw κ x := by
  classical
  let A (p : HoldingPrefix E n) :=
    ∑ i : Fin n, ENNReal.ofReal (p.2 ⟨i.1, i.2⟩) /
      q (p.1 ⟨i.1, Finset.mem_Iic.mpr i.2.le⟩)
  have hA : Measurable A := by
    apply Finset.measurable_fun_sum
    intro i _
    exact ((measurable_pi_apply _).comp measurable_snd).ennreal_ofReal.div
      (hq.comp ((measurable_pi_apply _).comp measurable_fst))
  have hJ (w : HoldingSource E) :
      A (frestrictLe n w.1, (Iio n).domRestrict w.2) = holdingTimes q w n :=
    Fin.sum_univ_eq_sum_range (fun i : ℕ => ENNReal.ofReal (w.2 i) / q (w.1 i)) n
  have hJ' (w : HoldingSource E) :
      A (frestrictLe n w.1, (Iio n).domRestrict w.2) + ENNReal.ofReal (w.2 n) / q (w.1 n) =
        holdingTimes q w (n + 1) := by
    rw [hJ]
    exact (Finset.sum_range_succ _ _).symm
  let P := ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ)
  let e (z : Finset.Iic n → E) := z ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  let G (p : P) :=
    if (p.1.1, p.2.1) ∈ C ∧ p.2.2 ∈ I then g (e p.1.1, p.1.2) else 0
  have hG : Measurable G :=
    (hg.comp (((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))).ite
      ((((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)) hC).inter
        ((measurable_snd.comp measurable_snd) hI)) measurable_const
  have h := lintegral_predictableHolding κ x n hA
    (hq.comp (measurable_pi_apply _)) (fun z => hqf (e z)) hG
  dsimp only at h
  simp_rw [Function.comp_apply, frestrictLe_apply, hJ', hJ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [htrace] with w hw
    let j := holdingTimes q w (n + 1)
    change markedHoldingJump q I D g n w =
      if j = ⊤ then 0 else G ((frestrictLe n w.1, w.1 (n + 1)), ((Iio n).domRestrict w.2, j.toReal))
    by_cases hj : j = ⊤
    · simp [markedHoldingJump, ← show j = holdingTimes q w (n + 1) from rfl, hj]
    by_cases ht : j.toReal ∈ I
    · have hh := hw _ ht (ENNReal.ofReal_toReal hj).le
      change w ∈ D ↔ (frestrictLe n w.1, (Iio n).domRestrict w.2) ∈ C at hh
      simp [markedHoldingJump, G, e, frestrictLe_apply,
        ← show j = holdingTimes q w (n + 1) from rfl, hj, ht, hh]
    · simp [markedHoldingJump, G, ← show j = holdingTimes q w (n + 1) from rfl, hj, ht]
  · apply lintegral_congr_ae
    filter_upwards [htrace] with w hw
    rw [← lintegral_indicator hI]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ I
    · rw [indicator_of_mem ht]
      have ht₀ : 0 ≤ t := hI₀ ht
      by_cases hhold : holdingTimes q w n ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < holdingTimes q w (n + 1)
      · have he (y : E) : G ((frestrictLe n w.1, y), ((Iio n).domRestrict w.2, t)) =
            if w ∈ D then g (w.1 n, y) else 0 := by
          have hh := hw t ht hhold.2.le
          change w ∈ D ↔ (frestrictLe n w.1, (Iio n).domRestrict w.2) ∈ C at hh
          simp [G, e, frestrictLe_apply, ht, hh]
        by_cases hd : w ∈ D <;> simp [he, ht₀, hhold, hd]
      · simp [hhold]
    · have he (y : E) : G ((frestrictLe n w.1, y), ((Iio n).domRestrict w.2, t)) = 0 := by
        simp [G, ht]
      simp [he, indicator_of_notMem ht]

open scoped Classical in
private theorem lintegral_windowMarks_eq {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x c : E)
    (q : E → ℝ≥0∞) (hq : Measurable q) (hqf : ∀ z, q z ≠ ⊤) (hc : q c = 0)
    {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ici 0)
    {D : Set (HoldingSource E)} (hD : MeasurableSet D)
    (htrace : ∀ n, ∃ C : Set (HoldingPrefix E n), MeasurableSet C ∧
      ∀ᵐ w ∂holdingSourceLaw κ x, ∀ t ∈ I,
        ENNReal.ofReal t ≤ holdingTimes q w (n + 1) → (w ∈ D ↔ holdingPrefix n w ∈ C))
    {g : E × E → ℝ≥0∞} (hg : Measurable g) :
    let Q := holdingSourceLaw κ x
    (∫⁻ w, ∑' n, markedHoldingJump q I D g n w ∂Q) =
      ∫⁻ w, ∫⁻ t in I, (if w ∈ D then q (holdingValue c q w t) *
        (∫⁻ y, g (holdingValue c q w t, y) ∂κ (holdingValue c q w t)) else 0) ∂volume ∂Q := by
  classical
  dsimp only
  let Q := holdingSourceLaw κ x
  let ν := volume.restrict I
  let J := holdingTimes q
  let avg (z : E) := ∫⁻ y, g (z, y) ∂κ z
  let H (n : ℕ) (p : HoldingSource E × ℝ) :=
    if p.1 ∈ D ∧ J p.1 n ≤ ENNReal.ofReal p.2 ∧ ENNReal.ofReal p.2 < J p.1 (n + 1)
    then q (p.1.1 n) * avg (p.1.1 n) else 0
  have hm (n : ℕ) : Measurable (H n) := by
    let z (p : HoldingSource E × ℝ) := p.1.1 n
    have hz : Measurable z := (measurable_pi_apply n).comp (measurable_fst.comp measurable_fst)
    exact ((hq.comp hz).mul (hg.lintegral_kernel_prod_right'.comp hz)).ite
      ((measurable_fst hD).inter
        ((measurableSet_le ((measurable_holdingTimes hq n).comp measurable_fst)
          measurable_snd.ennreal_ofReal).inter
          (measurableSet_lt measurable_snd.ennreal_ofReal
            ((measurable_holdingTimes hq (n + 1)).comp measurable_fst)))) measurable_const
  have hx (w : HoldingSource E) (t : ℝ) :
      (∑' n, H n (w, t)) =
        if w ∈ D then q (holdingValue c q w t) * avg (holdingValue c q w t) else 0 := by
    by_cases he : ∃ n, ENNReal.ofReal t < J w (n + 1)
    · let n := Nat.find he
      have hl : J w n ≤ ENNReal.ofReal t :=
        prev_holdTime_le (by simp [J, holdingTimes]) he
      have hr : ENNReal.ofReal t < J w (n + 1) := Nat.find_spec he
      rw [tsum_eq_single n]
      · simp [H, holdingValue, J, he, n, hl, hr]
      · intro k hk
        by_cases hkn : k < n
        · have hu := (monotone_holdingTimes q w (by omega : k + 1 ≤ n)).trans hl
          simp [H, not_lt_of_ge hu, J]
        · have hu := hr.trans_le (monotone_holdingTimes q w (by omega : n + 1 ≤ k))
          simp [H, not_le_of_gt hu, J]
    · have hn (n : ℕ) : ¬ ENNReal.ofReal t < J w (n + 1) := fun h => he ⟨n, h⟩
      simp [H, holdingValue, J, hn, hc]
  calc
    _ = ∑' n, ∫⁻ w, markedHoldingJump q I D g n w ∂Q :=
      lintegral_tsum fun n => (measurable_markedHoldingJump hq hI hD hg n).aemeasurable
    _ = ∑' n, ∫⁻ w, ∫⁻ t, H n (w, t) ∂ν ∂Q := by
      congr 1
      funext n
      obtain ⟨C, hC, htr⟩ := htrace n
      exact lintegral_windowMark_eq κ x n q hq hqf hI hI₀ hC htr hg
    _ = ∫⁻ w, ∑' n, ∫⁻ t, H n (w, t) ∂ν ∂Q :=
      (lintegral_tsum fun n => (hm n).lintegral_prod_right'.aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro w
      exact (lintegral_tsum fun n => ((hm n).comp measurable_prodMk_left).aemeasurable).symm.trans
        (lintegral_congr (hx w))

end BGW.Probability.JumpHold
