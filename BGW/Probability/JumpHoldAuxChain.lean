/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Distributions.Exponential
import all BGW.Probability.JumpHoldAuxClockPrefix
import all BGW.Probability.JumpHoldAuxOccupation

/-!
# Marginal laws for the canonical jump chain
-/

open Filter Function MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace BGW.Probability.JumpHold

private noncomputable def lastStateKernel {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (n : ℕ) : Kernel (Finset.Iic n → E) E :=
  κ.comap (fun u => u ⟨n, by simp⟩) (measurable_pi_apply _)

local instance {E : Type*} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (n : ℕ) : IsMarkovKernel (lastStateKernel κ n) := by
  unfold lastStateKernel
  infer_instance

private theorem map_initialState {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) :
    (Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x)
      (lastStateKernel κ)).map (fun z => z 0) = Measure.dirac x := by
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
  let ev (p : Finset.Iic 0 → E) := p ⟨0, by simp⟩
  have hev : Measurable ev := measurable_pi_apply _
  change Q.map (ev ∘ frestrictLe 0) = _
  rw [← Measure.map_map hev (measurable_frestrictLe _)]
  have hprefix : Q.map (frestrictLe 0) =
      (Measure.dirac x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm := by
    dsimp only [Q]
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
    simp
  rw [hprefix, Measure.map_map hev (MeasurableEquiv.piUnique _).symm.measurable,
    Measure.map_dirac' (hev.comp (MeasurableEquiv.piUnique _).symm.measurable)]
  rfl

private theorem ae_all_chainStates {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) {S : Set E} (hS : MeasurableSet S) (hx : x ∈ S)
    (hκS : ∀ y ∈ S, ∀ᵐ z ∂κ y, z ∈ S) :
    ∀ᵐ z ∂Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ),
      ∀ n, z n ∈ S := by
  generalize hQ : Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x)
    (lastStateKernel κ) = Q
  have hprob : IsProbabilityMeasure Q := hQ ▸ inferInstance
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero =>
    apply (mem_ae_map_iff (measurable_pi_apply 0).aemeasurable hS).mp
    rw [← hQ, map_initialState κ x]
    exact (mem_ae_dirac_iff hS).mpr hx
  | succ n ih =>
    let pair (z : ℕ → E) := (frestrictLe n z, z (n + 1))
    have hpair : Measurable pair :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have he : Q.map pair = Q.map (frestrictLe n) ⊗ₘ lastStateKernel κ n := by
      rw [← hQ]
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    apply (ae_map_iff hpair.aemeasurable (measurable_snd hS)).mp
    rw [he]
    apply Measure.ae_compProd_of_ae_ae (measurable_snd hS)
    have hprev : ∀ᵐ p ∂Q.map (frestrictLe n), p ⟨n, by simp⟩ ∈ S :=
      (ae_map_iff (measurable_frestrictLe n).aemeasurable
        ((measurable_pi_apply _) hS)).mpr ih
    filter_upwards [hprev] with p hp
    exact hκS _ hp

private theorem lintegral_chainClockPrefix {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n : ℕ)
    {G : ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
    let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
    (∫⁻ w, G ((frestrictLe n w.1, w.1 (n + 1)), ((Iio n).domRestrict w.2, w.2 n))
        ∂Q.prod M) =
      ∫⁻ z, ∫⁻ y, ∫⁻ h, ∫⁻ e, G ((z, y), (h, e)) ∂expMeasure 1
        ∂M.map (Iio n).domRestrict ∂κ (z ⟨n, by simp⟩) ∂Q.map (frestrictLe n) := by
  dsimp only
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
  let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
  have hM : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let Z (z : ℕ → E) := (frestrictLe n z, z (n + 1))
  let H (h : ℕ → ℝ) := ((Iio n).domRestrict h, h n)
  have hZ : Measurable Z := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  have hH : Measurable H := (Set.measurable_restrict _).prodMk (measurable_pi_apply _)
  change (∫⁻ w, G (Prod.map Z H w) ∂Q.prod M) = _
  rw [← lintegral_map hG (hZ.prodMap hH), ← Measure.map_prod_map _ _ hZ hH,
    map_expClockPrefix n]
  have hchain : Q.map Z = Q.map (frestrictLe n) ⊗ₘ lastStateKernel κ n :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  rw [hchain, lintegral_prod _ hG.aemeasurable, Measure.lintegral_compProd hG.lintegral_prod_right']
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro y
  exact lintegral_prod _ (hG.comp measurable_prodMk_left).aemeasurable

private theorem lintegral_expectedNext {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n : ℕ)
    {G : ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
    let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
    let Z (w : (ℕ → E) × (ℕ → ℝ)) := frestrictLe n w.1
    let H (w : (ℕ → E) × (ℕ → ℝ)) := ((Iio n).domRestrict w.2, w.2 n)
    (∫⁻ w, G ((Z w, w.1 (n + 1)), H w) ∂Q.prod M) =
      ∫⁻ w, ∫⁻ y, G ((Z w, y), H w) ∂κ (w.1 n) ∂Q.prod M := by
  dsimp only
  let D := (Iio n → ℝ) × ℝ
  let P := ((Finset.Iic n → E) × E) × D
  let e (z : Finset.Iic n → E) := z ⟨n, by simp⟩
  let K : Kernel P E := κ.comap (fun p => e p.1.1)
    ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
  let avg (p : P) := ∫⁻ y, G ((p.1.1, y), p.2) ∂K p
  have hA : Measurable avg :=
    (hG.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd).prodMk (measurable_snd.comp measurable_fst))).lintegral_kernel_prod_right'
  change _ = ∫⁻ w : (ℕ → E) × (ℕ → ℝ),
    avg ((frestrictLe n w.1, w.1 (n + 1)), ((Iio n).domRestrict w.2, w.2 n)) ∂_
  rw [lintegral_chainClockPrefix κ x n hG, lintegral_chainClockPrefix κ x n hA]
  have hExp : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let Dlaw := (M.map (Iio n).domRestrict).prod (expMeasure 1)
  have hMl : IsProbabilityMeasure M := by dsimp only [M]; infer_instance
  have hDl : IsProbabilityMeasure Dlaw := by dsimp only [Dlaw]; infer_instance
  apply lintegral_congr
  intro z
  let f (y : E) (d : D) := G ((z, y), d)
  have hf : Measurable (uncurry f) :=
    hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hfA (y : E) : Measurable (fun d : D => avg ((z, y), d)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have hfY (y : E) : Measurable (f y) := hf.comp measurable_prodMk_left
  calc
    _ = ∫⁻ y, ∫⁻ d, f y d ∂Dlaw ∂κ (e z) := by
      apply lintegral_congr
      intro y
      exact (lintegral_prod _ (hfY y).aemeasurable).symm
    _ = ∫⁻ d, ∫⁻ y, f y d ∂κ (e z) ∂Dlaw := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ y, ∫⁻ d, avg ((z, y), d) ∂Dlaw ∂κ (e z) := by
      have he (y : E) (d : D) : avg ((z, y), d) = ∫⁻ y', f y' d ∂κ (e z) := by
        simp [avg, K, f]
      simp_rw [he, lintegral_const, measure_univ, mul_one]
    _ = _ := by
      apply lintegral_congr
      intro y
      exact lintegral_prod _ (hfA y).aemeasurable

open scoped Classical in
private theorem lintegral_predictableHolding {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n : ℕ)
    {A : (Finset.Iic n → E) × (Iio n → ℝ) → ℝ≥0∞} (hA : Measurable A)
    {r : (Finset.Iic n → E) → ℝ≥0∞} (hr : Measurable r) (hrf : ∀ z, r z ≠ ⊤)
    {G : ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
    let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
    let Z (w : (ℕ → E) × (ℕ → ℝ)) := frestrictLe n w.1
    let H (w : (ℕ → E) × (ℕ → ℝ)) := (Iio n).domRestrict w.2
    let J (w : (ℕ → E) × (ℕ → ℝ)) :=
      A (Z w, H w) + ENNReal.ofReal (w.2 n) / r (Z w)
    (∫⁻ w, (if J w = ⊤ then 0 else G ((Z w, w.1 (n + 1)), (H w, (J w).toReal)))
        ∂Q.prod M) =
      ∫⁻ w, ∫⁻ t, (if 0 ≤ t ∧ A (Z w, H w) ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t < J w then
        r (Z w) * (∫⁻ y, G ((Z w, y), (H w, t)) ∂κ (w.1 n)) else 0) ∂volume ∂Q.prod M := by
  classical
  dsimp only
  let P := ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ)
  let a (p : P) := A (p.1.1, p.2.1)
  let ρ (p : P) := r p.1.1
  let j (p : P) := a p + ENNReal.ofReal p.2.2 / ρ p
  have ha : Measurable a := hA.comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hρ : Measurable ρ := hr.comp (measurable_fst.comp measurable_fst)
  have hj : Measurable j := ha.add ((measurable_snd.comp measurable_snd).ennreal_ofReal.div hρ)
  let L (p : P) := if j p = ⊤ then 0 else G (p.1, (p.2.1, (j p).toReal))
  let U (p : P) (t : ℝ) := if 0 ≤ t ∧ a p ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < j p
    then ρ p * G (p.1, (p.2.1, t)) else 0
  let R (p : P) := ∫⁻ t, U p t
  have hL : Measurable L := by
    apply measurable_const.piecewise (hj (measurableSet_singleton ⊤))
    exact hG.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk hj.ennreal_toReal))
  have hU : Measurable (uncurry U) := by
    dsimp only [uncurry, U]
    apply Measurable.ite
    · exact (measurableSet_le measurable_const measurable_snd).inter
        ((measurableSet_le (ha.comp measurable_fst) measurable_snd.ennreal_ofReal).inter
          (measurableSet_lt measurable_snd.ennreal_ofReal (hj.comp measurable_fst)))
    · exact (hρ.comp measurable_fst).mul (hG.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
    · exact measurable_const
  have hR : Measurable R := Measurable.lintegral_prod_right' (ν := volume) hU
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
  let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let K (w : (ℕ → E) × (ℕ → ℝ)) (y : E) : P :=
    ((frestrictLe n w.1, y), ((Iio n).domRestrict w.2, w.2 n))
  change (∫⁻ w, L (K w (w.1 (n + 1))) ∂Q.prod M) = _
  calc
    _ = ∫⁻ w, R (K w (w.1 (n + 1))) ∂Q.prod M := by
      dsimp only [K]
      rw [lintegral_chainClockPrefix κ x n hL, lintegral_chainClockPrefix κ x n hR]
      apply lintegral_congr
      intro z
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro h
      exact lintegral_oneHoldingInterval (A (z, h)) (r z) (hrf z)
        (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    _ = ∫⁻ w, ∫⁻ y, R (K w y) ∂κ (w.1 n) ∂Q.prod M :=
      lintegral_expectedNext κ x n hR
    _ = _ := by
      apply lintegral_congr
      intro w
      have hm : Measurable (fun p : E × ℝ => U (K w p.1) p.2) :=
        hU.comp (((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk
          measurable_snd)
      dsimp only [R]
      rw [lintegral_lintegral_swap hm.aemeasurable]
      apply lintegral_congr
      intro t
      by_cases ht : 0 ≤ t ∧ A (frestrictLe n w.1, (Iio n).domRestrict w.2) ≤ ENNReal.ofReal t ∧
          ENNReal.ofReal t <
            A (frestrictLe n w.1, (Iio n).domRestrict w.2) +
              ENNReal.ofReal (w.2 n) / r (frestrictLe n w.1)
      · simp only [U, K, a, j, ρ, ht]
        exact lintegral_const_mul _ (hG.comp (measurable_const.prodMk measurable_id
          |>.prodMk measurable_const))
      · simp [U, K, a, j, ρ, ht]

open scoped Classical in
private theorem lintegral_markedJump_eq {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (x : E) (n : ℕ)
    (q : E → ℝ≥0∞) (hq : Measurable q) (hqf : ∀ z, q z ≠ ⊤)
    {U : ℝ} (hU : 0 ≤ U) {g : E × E → ℝ≥0∞} (hg : Measurable g) :
    let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
    let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
    let J (w : (ℕ → E) × (ℕ → ℝ)) (k : ℕ) :=
      ∑ i ∈ Finset.range k, ENNReal.ofReal (w.2 i) / q (w.1 i)
    (∫⁻ w, (if J w (n + 1) ≤ ENNReal.ofReal U then g (w.1 n, w.1 (n + 1)) else 0) ∂Q.prod M)
      = ∫⁻ w, ∫⁻ t, (if J w n ≤ ENNReal.ofReal t ∧ ENNReal.ofReal t < J w (n + 1)
          then q (w.1 n) * (∫⁻ y, g (w.1 n, y) ∂κ (w.1 n)) else 0)
          ∂volume.restrict (Icc 0 U) ∂Q.prod M := by
  classical
  dsimp only
  let W := (ℕ → E) × (ℕ → ℝ)
  let Q := Kernel.trajMeasure (X := fun _ : ℕ => E) (Measure.dirac x) (lastStateKernel κ)
  let M := Measure.infinitePi fun _ : ℕ => expMeasure 1
  let J (w : W) (k : ℕ) := ∑ i ∈ Finset.range k, ENNReal.ofReal (w.2 i) / q (w.1 i)
  let e (p : Finset.Iic n → E) := p ⟨n, by simp⟩
  let A (p : (Finset.Iic n → E) × (Iio n → ℝ)) :=
    ∑ i : Fin n, ENNReal.ofReal (p.2 ⟨i.1, i.2⟩) /
      q (p.1 ⟨i.1, Finset.mem_Iic.mpr i.2.le⟩)
  have hA : Measurable A := by
    apply Finset.measurable_fun_sum
    intro i _
    exact ((measurable_pi_apply _).comp measurable_snd).ennreal_ofReal.div
      (hq.comp ((measurable_pi_apply _).comp measurable_fst))
  have hJ (w : W) : A (frestrictLe n w.1, (Iio n).domRestrict w.2) = J w n := by
    exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ENNReal.ofReal (w.2 i) / q (w.1 i)) n
  have hJ' (w : W) :
      A (frestrictLe n w.1, (Iio n).domRestrict w.2) +
        ENNReal.ofReal (w.2 n) / q (w.1 n) = J w (n + 1) := by
    rw [hJ, show J w (n + 1) = _ from Finset.sum_range_succ _ _]
  let G (p : ((Finset.Iic n → E) × E) × ((Iio n → ℝ) × ℝ)) :=
    if p.2.2 ∈ Icc 0 U then g (e p.1.1, p.1.2) else 0
  have hG : Measurable G :=
    (hg.comp (((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))).ite
      ((measurable_snd.comp measurable_snd) measurableSet_Icc) measurable_const
  have h := lintegral_predictableHolding κ x n hA
    (hq.comp (measurable_pi_apply _)) (fun z => hqf (e z)) hG
  dsimp only at h
  simp_rw [Function.comp_apply, frestrictLe_apply, hJ', hJ] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro w
    change (if J w (n + 1) ≤ ENNReal.ofReal U then g (w.1 n, w.1 (n + 1)) else 0) = _
    by_cases htop : J w (n + 1) = ⊤
    · simp [htop]
    · have hiff := ENNReal.le_ofReal_iff_toReal_le htop hU
      simp [G, e, htop, mem_Icc, ENNReal.toReal_nonneg, hiff, frestrictLe_apply]
  · apply lintegral_congr
    intro w
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Icc 0 U
    · have he (y : E) : G ((frestrictLe n w.1, y), (Iio n).domRestrict w.2, t) =
          g (w.1 n, y) := ite_eq_left ht
      simp only [he, ht.1, true_and, Set.indicator_of_mem ht]
      rfl
    · have he (y : E) : G ((frestrictLe n w.1, y), (Iio n).domRestrict w.2, t) = 0 :=
        ite_eq_right ht
      simp [he, ht]

end BGW.Probability.JumpHold
