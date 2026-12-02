/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.UniformizationJumpHoldAuxMarked

/-!
# The latent marked source and its padded projection

The extra Boolean coordinate records whether a padded transition came from the original jump
kernel. The destination-only projection forgets that coordinate and recovers the uniformized
source. Accepted self-draws therefore remain visible before projection.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal NNReal

namespace BGW.Probability.Feller.UniformizationJumpHoldAux

open BGW.Probability.JumpHold (lastStateKernel)

private noncomputable def markedStateKernel (J : Kernel ℝ ℝ) (C : ℝ≥0∞) :
    Kernel (Bool × ℝ) (Bool × ℝ) :=
  (markedKernel J C).comap Prod.snd measurable_snd

private instance (J : Kernel ℝ ℝ) (C : ℝ≥0∞)
    [IsMarkovKernel (markedKernel J C)] :
    IsMarkovKernel (markedStateKernel J C) := by
  unfold markedStateKernel
  infer_instance

private noncomputable def markedChainLaw (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] : Measure (ℕ → Bool × ℝ) := by
  letI : ∀ n, IsMarkovKernel (lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  exact Kernel.trajMeasure (X := fun _ : ℕ => Bool × ℝ) (Measure.dirac (true, x))
    (lastStateKernel (markedStateKernel J C))

private noncomputable def markedSourceLaw (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] :
    Measure ((ℕ → Bool × ℝ) × (ℕ → ℝ)) :=
  (markedChainLaw J C x).prod uniformizedClockLaw

private noncomputable def markedSourceProjection :
    ((ℕ → Bool × ℝ) × (ℕ → ℝ)) → (ℕ → ℝ) × (ℕ → ℝ) :=
  Prod.map (fun z n => (z n).2) id

private theorem measurable_markedSourceProjection : Measurable markedSourceProjection := by
  exact (Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n)).prodMap
    measurable_id

private theorem map_markedSourceProjection
    (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (K : Kernel ℝ ℝ) [IsMarkovKernel K]
    [IsMarkovKernel (markedKernel J C)] (x : ℝ)
    (hK : ∀ y, K y = C⁻¹ • J y + (1 - C⁻¹ * J y Set.univ) • Measure.dirac y) :
    (markedSourceLaw J C x).map markedSourceProjection = uniformizedSourceLaw K x := by
  let _ := isProbabilityMeasure_uniformizedClockLaw
  have hchain : (markedChainLaw J C x).map (fun z n => (z n).2) =
      uniformizedChainLaw K x := by
    unfold markedChainLaw uniformizedChainLaw
    apply map_chain_of_map_kernel (markedStateKernel J C) K (true, x)
      Prod.snd measurable_snd
    intro y
    change (markedKernel J C y.2).map Prod.snd = K y.2
    rw [markedKernel_map_snd, hK]
  unfold markedSourceLaw uniformizedSourceLaw markedSourceProjection
  rw [← Measure.map_prod_map (markedChainLaw J C x) uniformizedClockLaw
    (show Measurable (fun z : ℕ → Bool × ℝ => fun n => (z n).2) from
      Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n)) measurable_id,
    hchain, Measure.map_id]

private theorem ae_markedChain_padding (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] :
    ∀ᵐ z ∂markedChainLaw J C x, ∀ j,
      ((z (j + 1)).1 = false → (z (j + 1)).2 = (z j).2) ∧
      (J (z j).2 Set.univ = 0 → (z (j + 1)).1 = false) := by
  let : ∀ n, IsMarkovKernel (lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  let Q := markedChainLaw J C x
  apply ae_all_iff.mpr
  intro j
  let e (p : (Finset.Iic j → Bool × ℝ) × (Bool × ℝ)) := (p.1 ⟨j, by simp⟩).2
  let good (p : (Finset.Iic j → Bool × ℝ) × (Bool × ℝ)) : Prop :=
    (p.2.1 = false → p.2.2 = e p) ∧ (J (e p) Set.univ = 0 → p.2.1 = false)
  have he : Measurable e := measurable_snd.comp ((measurable_pi_apply _).comp measurable_fst)
  have hm : MeasurableSet {p | good p} := by
    exact ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).imp
      (measurableSet_eq_fun (measurable_snd.comp measurable_snd) he)).inter
      ((measurableSet_eq_fun
        ((Measure.measurable_coe MeasurableSet.univ).comp ((Kernel.measurable J).comp he))
        measurable_const).imp
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const))
  let pair (z : ℕ → Bool × ℝ) := (frestrictLe j z, z (j + 1))
  have hpair : Measurable pair :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  change ∀ᵐ z ∂Q, good (pair z)
  apply (ae_map_iff hpair.aemeasurable hm).mp
  have hQ : Q.map pair = Q.map (frestrictLe j) ⊗ₘ
      lastStateKernel (markedStateKernel J C) j := by
    unfold Q markedChainLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  rw [hQ]
  apply Measure.ae_compProd_of_ae_ae hm
  filter_upwards with p
  let y := (p ⟨j, by simp⟩).2
  change ∀ᵐ a ∂markedKernel J C y, good (p, a)
  rw [ae_iff]
  have hbad : MeasurableSet {a | ¬good (p, a)} :=
    hm.compl.preimage measurable_prodMk_left
  change ((C⁻¹ • J y).map (fun r => (true, r)) +
    ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y).map (fun r => (false, r)))
    {a | ¬good (p, a)} = 0
  have ht : Measurable (fun r : ℝ => (true, r)) := measurable_const.prodMk measurable_id
  have hf : Measurable (fun r : ℝ => (false, r)) := measurable_const.prodMk measurable_id
  rw [Measure.add_apply, Measure.map_apply ht hbad, Measure.map_apply hf hbad,
    Measure.smul_apply, Measure.smul_apply]
  have hfalse : y ∉ (fun r => (false, r)) ⁻¹' {a | ¬good (p, a)} := by
    simp [good, e, y]
  rw [Measure.dirac_apply, Set.indicator_of_notMem hfalse]
  by_cases hz : J y Set.univ = 0
  · have hJy : J y = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [hJy]
  · have htrue : (fun r : ℝ => (true, r)) ⁻¹' {a | ¬good (p, a)} = ∅ := by
      ext r
      simpa [good, e] using hz
    simp [htrue]

private theorem ae_markedChain_initial (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] :
    ∀ᵐ z ∂markedChainLaw J C x, z 0 = (true, x) := by
  let : ∀ n, IsMarkovKernel (lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  have hm : MeasurableSet {p : Bool × ℝ | p = (true, x)} := measurableSet_singleton _
  have hev : Measurable (fun z : ℕ → Bool × ℝ => z 0) := measurable_pi_apply 0
  apply (ae_map_iff hev.aemeasurable hm).mp
  unfold markedChainLaw
  rw [BGW.Probability.JumpHold.map_initialState (markedStateKernel J C) (true, x)]
  exact (ae_dirac_iff hm).2 rfl

private theorem map_markedChain_firstTick (J : Kernel ℝ ℝ) (C : ℝ≥0∞) (x : ℝ)
    [IsMarkovKernel (markedKernel J C)] :
    (markedChainLaw J C x).map (fun z => z 1) = markedKernel J C x := by
  let : ∀ n, IsMarkovKernel (lastStateKernel (markedStateKernel J C) n) := by
    intro n
    unfold lastStateKernel
    infer_instance
  unfold markedChainLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_pi_apply 1), Kernel.map_traj_succ_self,
    Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac]
  rfl

end BGW.Probability.Feller.UniformizationJumpHoldAux
