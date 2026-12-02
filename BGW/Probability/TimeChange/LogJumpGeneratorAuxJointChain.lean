/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompetingClocksAuxLaw
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.Prod
import all BGW.Probability.JumpHoldAuxChain

/-!
# Coupled chains with diagonal transitions on the shared region
-/

open Filter MeasureTheory ProbabilityTheory Preorder Set

namespace BGW.Probability.TimeChange.LogJumpApproximationJointChain

open BGW.Probability.JumpHold (lastStateKernel map_initialState)

variable {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]

local instance markovLastState (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) :
    IsMarkovKernel (lastStateKernel K n) := by
  unfold lastStateKernel
  infer_instance

private theorem measurable_diag : Measurable (fun y : E => (y, y)) := by fun_prop

private theorem map_chain_of_map_kernel (K : Kernel E E) [IsMarkovKernel K]
    [MeasurableSingletonClass F] (L : Kernel F F) [IsMarkovKernel L]
    (x : E) (f : E → F) (hf : Measurable f)
    (hKL : ∀ y, (K y).map f = L (f y)) :
    (Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel K)).map
        (fun z i => f (z i)) =
      Kernel.trajMeasure (X := fun _ => F) (Measure.dirac (f x)) (lastStateKernel L) := by
  let μ := Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel K)
  let Y (z : ℕ → E) (i : ℕ) := f (z i)
  have hY : Measurable Y := Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  have hzero : ∀ᵐ z ∂μ, Y z 0 = f x := by
    have he : μ.map (fun z => z 0) = Measure.dirac x := map_initialState K x
    have hy : μ.map (fun z => Y z 0) = Measure.dirac (f x) := by
      rw [show (fun z => Y z 0) = f ∘ fun z => z 0 from rfl,
        ← Measure.map_map hf (measurable_pi_apply 0), he, Measure.map_dirac' hf]
    have hid : ∀ᵐ y ∂μ.map (fun z => Y z 0), y = f x := by
      rw [hy]
      rw [ae_dirac_eq]
      simp
    exact (ae_map_iff (Measurable.eval hY).aemeasurable (measurableSet_singleton _)).mp hid
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ Y hY
    (f x) hzero
  intro i
  let g (p : Finset.Iic i → E) (j : Finset.Iic i) := f (p j)
  have hg : Measurable g := Measurable.of_eval fun j => hf.comp (measurable_pi_apply j)
  have hpair : μ.map (fun z => (frestrictLe i z, z (i + 1))) =
      μ.map (frestrictLe i) ⊗ₘ lastStateKernel K i :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
  have hm : Measurable (fun z : ℕ → E => (frestrictLe i z, z (i + 1))) :=
    (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
  change μ.map ((Prod.map g f) ∘ fun z => (frestrictLe i z, z (i + 1))) =
    μ.map (g ∘ frestrictLe i) ⊗ₘ lastStateKernel L i
  rw [← Measure.map_map (hg.prodMap hf) hm, hpair, ← Measure.map_map hg (measurable_frestrictLe _)]
  ext s hs
  rw [Measure.map_apply (hg.prodMap hf) hs,
    Measure.compProd_apply ((hg.prodMap hf) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  apply lintegral_congr
  intro p
  change K (p ⟨i, by simp⟩) (f ⁻¹' (Prod.mk (g p) ⁻¹' s)) =
    L (f (p ⟨i, by simp⟩)) (Prod.mk (g p) ⁻¹' s)
  rw [← hKL, Measure.map_apply hf (measurable_prodMk_left hs)]

variable [MeasurableEq E]

private def sharedRegion (U : Set E) : Set (E × E) :=
  {a | a.1 = a.2 ∧ a.1 ∈ U}

private theorem measurableSet_sharedRegion {U : Set E} (hU : MeasurableSet U) :
    MeasurableSet (sharedRegion U) :=
  (measurableSet_eq_fun measurable_fst measurable_snd).inter (measurable_fst hU)

private noncomputable def jointKernel (K L : Kernel E E) (U : Set E)
    (hU : MeasurableSet U) : Kernel (E × E) (E × E) := by
  classical
  exact Kernel.piecewise (measurableSet_sharedRegion hU)
    ((K.comap Prod.fst measurable_fst).map (fun y => (y, y)))
    ((K.comap Prod.fst measurable_fst).prod (L.comap Prod.snd measurable_snd))

private theorem isMarkovKernel_jointKernel (K L : Kernel E E)
    [IsMarkovKernel K] [IsMarkovKernel L] (U : Set E) (hU : MeasurableSet U) :
    IsMarkovKernel (jointKernel K L U hU) := by
  classical
  have hf : Measurable (Prod.fst : E × E → E) := measurable_fst
  let K' : Kernel (E × E) E := K.comap Prod.fst hf
  let _ : IsMarkovKernel K' := Kernel.IsMarkovKernel.comap K hf
  let _ : IsMarkovKernel (K'.map fun y => (y, y)) :=
    Kernel.IsMarkovKernel.map K' measurable_diag
  change IsMarkovKernel (Kernel.piecewise (measurableSet_sharedRegion hU)
    (K'.map fun y => (y, y)) (K'.prod (L.comap Prod.snd measurable_snd)))
  infer_instance

private theorem jointKernel_map_fst (K L : Kernel E E)
    [IsMarkovKernel K] [IsMarkovKernel L] {U : Set E} (hU : MeasurableSet U) (a : E × E) :
    (jointKernel K L U hU a).map Prod.fst = K a.1 := by
  classical
  unfold jointKernel
  rw [Kernel.piecewise_apply]
  by_cases ha : a ∈ sharedRegion U
  · rw [ite_eq_left ha, Kernel.map_apply _ (measurable_diag (E := E)),
      Kernel.comap_apply, Measure.map_map measurable_fst (measurable_diag (E := E))]
    exact Measure.map_id
  · rw [ite_eq_right ha, ← Kernel.fst_apply, Kernel.fst_prod, Kernel.comap_apply]

private theorem jointKernel_map_snd (K L : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel L]
    {U : Set E} (hU : MeasurableSet U) (hKL : ∀ y ∈ U, K y = L y) (a : E × E) :
    (jointKernel K L U hU a).map Prod.snd = L a.2 := by
  classical
  unfold jointKernel
  rw [Kernel.piecewise_apply]
  by_cases ha : a ∈ sharedRegion U
  · rw [ite_eq_left ha, Kernel.map_apply _ (measurable_diag (E := E)),
      Kernel.comap_apply, Measure.map_map measurable_snd (measurable_diag (E := E))]
    change (K a.1).map id = L a.2
    rw [Measure.map_id, hKL a.1 ha.2, ha.1]
  · rw [ite_eq_right ha, ← Kernel.snd_apply, Kernel.snd_prod, Kernel.comap_apply]

private theorem ae_jointKernel_diag (K L : Kernel E E) {U : Set E} (hU : MeasurableSet U)
    {a : E × E} (ha : a ∈ sharedRegion U) :
    ∀ᵐ b ∂jointKernel K L U hU a, b.1 = b.2 := by
  classical
  unfold jointKernel
  rw [Kernel.piecewise_apply, ite_eq_left ha,
    Kernel.map_apply _ (measurable_diag (E := E))]
  exact (ae_map_iff (by fun_prop : AEMeasurable (fun y : E => (y, y)) _)
    (measurableSet_eq_fun measurable_fst measurable_snd)).2 (Eventually.of_forall fun _ => rfl)

private theorem exists_jointChain (K L : Kernel E E) [IsMarkovKernel K] [IsMarkovKernel L]
    {U : Set E} (hU : MeasurableSet U) (hKL : ∀ y ∈ U, K y = L y) (x : E) :
    ∃ μ : ProbabilityMeasure (ℕ → E × E),
      (μ : Measure (ℕ → E × E)).map (fun z j => (z j).1) =
        Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel K) ∧
      (μ : Measure (ℕ → E × E)).map (fun z j => (z j).2) =
        Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (lastStateKernel L) ∧
      ∀ᵐ z ∂(μ : Measure (ℕ → E × E)), z 0 = (x, x) ∧
        ∀ j, z j ∈ sharedRegion U → (z (j + 1)).1 = (z (j + 1)).2 := by
  let J := jointKernel K L U hU
  let _ : IsMarkovKernel J := isMarkovKernel_jointKernel K L U hU
  let μ := Kernel.trajMeasure (X := fun _ => E × E) (Measure.dirac (x, x)) (lastStateKernel J)
  refine ⟨⟨μ, inferInstance⟩,
    map_chain_of_map_kernel J K (x, x) Prod.fst measurable_fst
      (jointKernel_map_fst K L hU),
    map_chain_of_map_kernel J L (x, x) Prod.snd measurable_snd
      (jointKernel_map_snd K L hU hKL), ?_⟩
  change ∀ᵐ z ∂μ, z 0 = (x, x) ∧ _
  apply Eventually.and
  · have h0 : μ.map (fun z => z 0) = Measure.dirac (x, x) := map_initialState J (x, x)
    have hs : MeasurableSet {y : E × E | y = (x, x)} := measurableSet_singleton _
    have hev : Measurable (fun z : ℕ → E × E => z 0) := measurable_pi_apply 0
    apply (ae_map_iff hev.aemeasurable (p := fun y => y = (x, x)) hs).mp
    rw [h0, ae_dirac_eq]
    exact eventually_pure.mpr rfl
  · apply ae_all_iff.mpr
    intro i
    let P := (Finset.Iic i → E × E) × (E × E)
    let Y (z : ℕ → E × E) : P := (frestrictLe i z, z (i + 1))
    let S : Set P := {a | a.1 ⟨i, by simp⟩ ∈ sharedRegion U → a.2.1 = a.2.2}
    have hY : Measurable Y := (measurable_frestrictLe _).prodMk (measurable_pi_apply _)
    have hprev : Measurable (fun a : P => a.1 ⟨i, Finset.mem_Iic.mpr le_rfl⟩) :=
      (measurable_pi_apply _).comp measurable_fst
    have hS : MeasurableSet S := by
      convert (hprev (measurableSet_sharedRegion hU)).compl.union
        (measurable_snd (measurableSet_eq_fun measurable_fst measurable_snd)) using 1
      ext a
      change (a.1 ⟨i, by simp⟩ ∈ sharedRegion U → a.2.1 = a.2.2) ↔
        a.1 ⟨i, by simp⟩ ∉ sharedRegion U ∨ a.2.1 = a.2.2
      exact imp_iff_not_or
    change ∀ᵐ z ∂μ, Y z ∈ S
    apply (ae_map_iff hY.aemeasurable hS).mp
    have hpair : μ.map Y = μ.map (frestrictLe i) ⊗ₘ lastStateKernel J i :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm
    rw [hpair]
    apply Measure.ae_compProd_of_ae_ae hS
    exact Eventually.of_forall fun p => by
      by_cases hp : p ⟨i, by simp⟩ ∈ sharedRegion U
      · exact (ae_jointKernel_diag K L hU hp).mono fun _ hy => fun _ => hy
      · exact Eventually.of_forall fun _ => fun h => False.elim (hp h)

end BGW.Probability.TimeChange.LogJumpApproximationJointChain
