/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.JumpHold
import BGW.Probability.CompetingClocksAuxLaw

/-!
# Unit-clock coordinates for the retained history

Putting each unit clock beside the destination it precedes permits the use of trajectory
uniqueness for the joint state and clock law.
-/

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.JumpHold

private def unitPairs (w : (ℕ → WithTop ℝ) × (ℕ → ℝ)) : ℕ → ℝ × WithTop ℝ
  | 0 => (0, w.1 0)
  | n + 1 => (w.2 n, w.1 (n + 1))

private theorem measurable_unitPairs : Measurable unitPairs := by
  apply Measurable.of_eval
  intro n
  cases n with
  | zero => exact measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_fst)
  | succ n =>
      exact ((measurable_pi_apply n).comp measurable_snd).prodMk
        ((measurable_pi_apply (n + 1)).comp measurable_fst)

private noncomputable def unitPairKernel (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (n : ℕ) :
    Kernel (Finset.Iic n → ℝ × WithTop ℝ) (ℝ × WithTop ℝ) :=
  (Kernel.const _ (expMeasure 1)).prod
    (κ.comap (fun p => (p ⟨n, by simp⟩).2)
      (measurable_snd.comp (measurable_pi_apply _)))

local instance (κ : Kernel (WithTop ℝ) (WithTop ℝ)) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (unitPairKernel κ n) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  unfold unitPairKernel
  infer_instance

private def unitHistory (n : ℕ)
    (z : Finset.Iic n → WithTop ℝ) (c : Iio n → ℝ) (i : Finset.Iic n) :
    ℝ × WithTop ℝ :=
  (if h : (i : ℕ) = 0 then 0 else c ⟨(i : ℕ) - 1, by
    have hi := Finset.mem_Iic.mp i.2
    change (i : ℕ) - 1 < n
    omega⟩, z i)

private theorem measurable_unitHistory (n : ℕ) :
    Measurable (fun p : (Finset.Iic n → WithTop ℝ) × (Iio n → ℝ) =>
      unitHistory n p.1 p.2) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.prodMk
  · by_cases h : (i : ℕ) = 0
    · simpa only [unitHistory, dite_eq_left h] using
        (measurable_const : Measurable (fun _ : (Finset.Iic n → WithTop ℝ) × (Iio n → ℝ) =>
          (0 : ℝ)))
    · simpa only [unitHistory, dite_eq_right h, Function.comp_def] using
        (measurable_pi_apply ⟨(i : ℕ) - 1, by
          have hi := Finset.mem_Iic.mp i.2
          change (i : ℕ) - 1 < n
          omega⟩).comp
            (measurable_snd : Measurable (Prod.snd :
              (Finset.Iic n → WithTop ℝ) × (Iio n → ℝ) → (Iio n → ℝ)))
  · exact (measurable_pi_apply i).comp measurable_fst

private theorem unitHistory_restrict (n : ℕ) (w : (ℕ → WithTop ℝ) × (ℕ → ℝ)) :
    unitHistory n (frestrictLe n w.1) ((Iio n).domRestrict w.2) =
      frestrictLe n (unitPairs w) := by
  funext i
  rcases hi : (i : ℕ) with _ | j
  · simp [unitHistory, hi, frestrictLe_apply, unitPairs]
  · simp [unitHistory, hi, frestrictLe_apply, unitPairs, Set.domRestrict]

private theorem sourceLaw_unitPairLaw
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ) (x : ℝ) (n : ℕ) :
    (sourceLaw κ hκ x).map (fun w => (frestrictLe n (unitPairs w), unitPairs w (n + 1))) =
      ((sourceLaw κ hκ x).map (fun w => frestrictLe n (unitPairs w))) ⊗ₘ
    unitPairKernel κ n := by
  let _ := hκ
  let _ := isProbabilityMeasure_sourceLaw κ hκ x
  let _ := isProbabilityMeasure_canonicalChainLaw κ hκ (x : WithTop ℝ)
  let _ := isProbabilityMeasure_unitExponentialLaw
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := canonicalChainLaw κ hκ (x : WithTop ℝ)
  let M := unitExponentialLaw
  let H := unitHistory n
  have hA : Measurable (fun w => frestrictLe n (unitPairs w)) :=
    (measurable_frestrictLe n).comp measurable_unitPairs
  ext s hs
  let f : (Finset.Iic n → ℝ × WithTop ℝ) × (ℝ × WithTop ℝ) → ℝ≥0∞ :=
    s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
  change (∫⁻ p, f p ∂_) = ∫⁻ p, f p ∂_
  have hb : Measurable (fun w => unitPairs w (n + 1)) :=
    (measurable_pi_apply (n + 1)).comp measurable_unitPairs
  rw [lintegral_map hf (hA.prodMk hb),
    Measure.lintegral_compProd hf, lintegral_map hf.lintegral_kernel_prod_right' hA]
  let φ (p : ((Finset.Iic n → WithTop ℝ) × WithTop ℝ) × ((Iio n → ℝ) × ℝ)) :=
    f (H p.1.1 p.2.1, (p.2.2, p.1.2))
  have hφ : Measurable φ := hf.comp
    (((measurable_unitHistory n).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)))
  simp_rw [← unitHistory_restrict n]
  change (∫⁻ w, φ ((frestrictLe n w.1, w.1 (n + 1)), ((Iio n).domRestrict w.2, w.2 n))
    ∂Q.prod M) =
      ∫⁻ w, ∫⁻ e, f (H (frestrictLe n w.1) ((Iio n).domRestrict w.2), e)
      ∂unitPairKernel κ n (H (frestrictLe n w.1) ((Iio n).domRestrict w.2)) ∂Q.prod M
  have hL :
      (∫⁻ w, φ ((frestrictLe n w.1, w.1 (n + 1)), ((Iio n).domRestrict w.2, w.2 n))
        ∂Q.prod M) =
      ∫⁻ z, ∫⁻ y, ∫⁻ h, ∫⁻ e, φ ((z, y), (h, e)) ∂expMeasure 1
        ∂M.map (Iio n).domRestrict ∂κ (z ⟨n, by simp⟩) ∂Q.map (frestrictLe n) :=
    lintegral_chainClockPrefix κ x n hφ
  rw [hL]
  let P (p : (Finset.Iic n → WithTop ℝ) × (Iio n → ℝ)) :=
    ∫⁻ e, f (H p.1 p.2, e) ∂unitPairKernel κ n (H p.1 p.2)
  have hP : Measurable P := hf.lintegral_kernel_prod_right'.comp (measurable_unitHistory n)
  change _ = ∫⁻ w, P (Prod.map (frestrictLe n) (Iio n).domRestrict w) ∂Q.prod M
  rw [← lintegral_map hP ((measurable_frestrictLe n).prodMap (Set.measurable_restrict _)),
    ← Measure.map_prod_map _ _ (measurable_frestrictLe n) (Set.measurable_restrict _),
    lintegral_prod _ hP.aemeasurable]
  apply lintegral_congr
  intro z
  let y := z ⟨n, by simp⟩
  have hrow (c : Iio n → ℝ) : unitPairKernel κ n (H z c) = (expMeasure 1).prod (κ y) := by
    rw [unitPairKernel, Kernel.prod_apply]
    rfl
  have hm (c : Iio n → ℝ) : Measurable (fun e : ℝ × WithTop ℝ => f (H z c, e)) :=
    hf.comp measurable_prodMk_left
  have hfun : Measurable (fun p : WithTop ℝ × (Iio n → ℝ) =>
      ∫⁻ e, f (H z p.2, (e, p.1)) ∂expMeasure 1) :=
    Measurable.lintegral_prod_right' (hφ.comp
      ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  rw [lintegral_lintegral_swap hfun.aemeasurable]
  apply lintegral_congr
  intro c
  exact (lintegral_prod_symm' _ (hm c)).symm.trans (by
    change _ = ∫⁻ e, f (H z c, e) ∂unitPairKernel κ n (H z c)
    rw [hrow])

private theorem map_eq_sourceLaw_of_unitPairLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (κ : Kernel (WithTop ℝ) (WithTop ℝ)) (hκ : IsMarkovKernel κ) (x : ℝ)
    (R : Ω → (ℕ → WithTop ℝ) × (ℕ → ℝ)) (hR : Measurable R)
    (hstart : ∀ᵐ w ∂μ, (R w).1 0 = (x : WithTop ℝ))
    (hpair : ∀ n, μ.map (fun w => (frestrictLe n (unitPairs (R w)), unitPairs (R w) (n + 1))) =
      (μ.map (fun w => frestrictLe n (unitPairs (R w)))) ⊗ₘ unitPairKernel κ n) :
    μ.map R = sourceLaw κ hκ x := by
  let _ := hκ
  let _ := isProbabilityMeasure_sourceLaw κ hκ x
  have hsource := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ
    (unitPairs ∘ R) (measurable_unitPairs.comp hR) ((0 : ℝ), (x : WithTop ℝ))
    (hstart.mono fun w hw => congrArg (fun y : WithTop ℝ => ((0 : ℝ), y)) hw)
    (unitPairKernel κ) hpair
  have hrefStart : ∀ᵐ w ∂sourceLaw κ hκ x, w.1 0 = (x : WithTop ℝ) := by
    let : ∀ n, IsMarkovKernel (lastStateKernel κ n) := by
      intro n
      unfold lastStateKernel
      infer_instance
    let _ := isProbabilityMeasure_unitExponentialLaw
    have hm : MeasurableSet {z : WithTop ℝ | z = (x : WithTop ℝ)} :=
      measurableSet_singleton _
    have hev : Measurable (fun z : ℕ → WithTop ℝ => z 0) := measurable_pi_apply 0
    apply (Measure.quasiMeasurePreserving_fst
      (μ := canonicalChainLaw κ hκ (x : WithTop ℝ)) (ν := unitExponentialLaw)).ae
      (p := fun z : ℕ → WithTop ℝ => z 0 = (x : WithTop ℝ))
    apply (ae_map_iff hev.aemeasurable hm).mp
    change ∀ᵐ z ∂(Kernel.trajMeasure (X := fun _ : ℕ => WithTop ℝ)
      (Measure.dirac (x : WithTop ℝ)) (lastStateKernel κ)).map (fun z => z 0),
      z = (x : WithTop ℝ)
    rw [map_initialState κ (x : WithTop ℝ)]
    exact (ae_dirac_iff hm).2 rfl
  have hreference := BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law
    (sourceLaw κ hκ x) unitPairs measurable_unitPairs ((0 : ℝ), (x : WithTop ℝ))
    (hrefStart.mono fun w hw => congrArg (fun y : WithTop ℝ => ((0 : ℝ), y)) hw)
    (unitPairKernel κ) (sourceLaw_unitPairLaw κ hκ x)
  let decode (p : ℕ → ℝ × WithTop ℝ) := (fun n => (p n).2, fun n => (p (n + 1)).1)
  have hdecode : Measurable decode :=
    (Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n)).prodMk
      (Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply (n + 1)))
  have hinv (w : (ℕ → WithTop ℝ) × (ℕ → ℝ)) : decode (unitPairs w) = w := by
    apply Prod.ext
    · funext n
      cases n <;> rfl
    · rfl
  have hmap := congrArg (Measure.map decode) (hsource.trans hreference.symm)
  rw [Measure.map_map hdecode (measurable_unitPairs.comp hR),
    Measure.map_map hdecode measurable_unitPairs] at hmap
  simpa only [Function.comp_def, hinv, Measure.map_id'] using hmap

end BGW.Probability.Feller.UniformizationJumpHoldAux
