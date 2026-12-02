/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.SurvivedGenerationTailAux
import Mathlib.Probability.Independence.Integration

/-!
# Auxiliary Kesten root generating functions

Private root-cell decompositions for the size-biased tree generating function.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators Topology

namespace BGW.Spine.SurvivedGenerationTailPGF

private def rootCell (p : Σ k : ℕ, Fin k) : Set (Tree × (ℕ → ℕ)) :=
  {z | degree z.1 = p.1 ∧ z.2 0 = p.2.val + 1}

private def childGeneration (n : ℕ) {k : ℕ} (z : Tree × (ℕ → ℕ)) (i : Fin k) : ℕ :=
  BGW.LocallyFinite.generationSize (child z.1 (i.val + 1)) n

private def componentLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n : ℕ) (p : Σ k : ℕ, Fin k) (i : Fin p.1) : Measure ℕ :=
  if i = p.2 then
    (treeLaw μ hm0 hmfin).map (fun T => BGW.LocallyFinite.generationSize T n)
  else (bienaymeLaw μ).map (fun T => BGW.LocallyFinite.generationSize T n)

private local instance componentLaw_isProbability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n : ℕ) (p : Σ k : ℕ, Fin k) (i : Fin p.1) :
    IsProbabilityMeasure (componentLaw μ hm0 hmfin n p i) := by
  unfold componentLaw
  split_ifs <;> infer_instance

private theorem measurableSet_rootCell (p : Σ k : ℕ, Fin k) : MeasurableSet (rootCell p) := by
  apply MeasurableSet.inter
  · exact (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton p.1)
  · exact (measurableSet_singleton (p.2.val + 1)).preimage
      ((measurable_pi_apply 0).comp measurable_snd)

private theorem measurable_childGeneration (n : ℕ) {k : ℕ} :
    Measurable (childGeneration n (k := k)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_generationSize n).comp
    ((continuous_child (i.val + 1)).measurable.comp measurable_fst)

private theorem jointLaw_fst {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    {E : Set Tree} (hE : MeasurableSet E) :
    jointLaw μ hm0 hmfin (E ×ˢ Set.univ) = treeLaw μ hm0 hmfin E := by
  rw [treeLaw, Measure.map_apply measurable_fst hE]
  congr 1
  ext z
  simp

private theorem rootCell_map_childGeneration (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n : ℕ) (p : Σ k : ℕ, Fin k) :
    ((jointLaw μ hm0 hmfin).restrict (rootCell p)).map (childGeneration n) =
      (μ {p.1} / offspringMean μ) • Measure.pi (componentLaw μ hm0 hmfin n p) := by
  classical
  let c := μ {p.1} / offspringMean μ
  have hcTop : c ≠ ∞ := ENNReal.div_ne_top (measure_ne_top _ _) hm0
  have hmass : jointLaw μ hm0 hmfin (rootCell p) = c := by
    have hset : rootCell p = {z | degree z.1 = p.1 ∧ z.2 0 = p.2.val + 1 ∧
        (∀ _i : Fin p.1, child z.1 (_i.val + 1) ∈ Set.univ) ∧
          (fun m => z.2 (m + 1)) ∈ Set.univ} := by
      ext z
      simp [rootCell]
    rw [hset, jointLaw_root μ hm0 hmfin p.2 (fun _ => Set.univ)
      (fun _ => MeasurableSet.univ) Set.univ MeasurableSet.univ]
    simp [c]
  by_cases hc : c = 0
  · have hzero : (jointLaw μ hm0 hmfin).restrict (rootCell p) = 0 :=
      Measure.restrict_eq_zero.mpr (hmass.trans hc)
    rw [hzero]
    simp [c, hc]
  · have hnorm : c⁻¹ • ((jointLaw μ hm0 hmfin).restrict (rootCell p)).map
        (childGeneration n) = Measure.pi (componentLaw μ hm0 hmfin n p) := by
      symm
      apply Measure.pi_eq
      intro E hE
      let F : Fin p.1 → Set Tree := fun i =>
        (fun T => BGW.LocallyFinite.generationSize T n) ⁻¹' E i
      have hF : ∀ i, MeasurableSet (F i) := fun i =>
        (measurable_generationSize n) (hE i)
      have hpre : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
      have hset : childGeneration n ⁻¹' Set.univ.pi E ∩ rootCell p =
          {z | degree z.1 = p.1 ∧ z.2 0 = p.2.val + 1 ∧
            (∀ i, child z.1 (i.val + 1) ∈ F i) ∧ (fun m => z.2 (m + 1)) ∈ Set.univ} := by
        ext z
        simp only [rootCell, childGeneration, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_preimage, Set.mem_pi, Set.mem_univ, and_true]
        constructor
        · rintro ⟨hz, hk, hj⟩
          refine ⟨hk, hj, ?_⟩
          intro i
          exact hz i (Set.mem_univ i)
        · rintro ⟨hk, hj, hz⟩
          refine ⟨fun i _ => hz i, hk, hj⟩
      rw [Measure.smul_apply, Measure.map_apply (measurable_childGeneration n) hpre,
        Measure.restrict_apply (μ := jointLaw μ hm0 hmfin) (s := rootCell p)
        ((measurable_childGeneration n) hpre),
        hset, jointLaw_root μ hm0 hmfin p.2 F hF Set.univ
        MeasurableSet.univ]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => componentLaw μ hm0 hmfin n p i (E i)) (Finset.mem_univ p.2)]
      have hj : componentLaw μ hm0 hmfin n p p.2 (E p.2) =
          treeLaw μ hm0 hmfin (F p.2) := by
        simp only [componentLaw, ite_eq_left]
        rw [Measure.map_apply (measurable_generationSize n) (hE p.2)]
      have hi (i : Fin p.1) (hi : i ≠ p.2) :
          componentLaw μ hm0 hmfin n p i (E i) = bienaymeLaw μ (F i) := by
        simp only [componentLaw, hi, ite_false]
        rw [Measure.map_apply (measurable_generationSize n) (hE i)]
      have herase : (∏ i ∈ Finset.univ.erase p.2,
          componentLaw μ hm0 hmfin n p i (E i)) =
          ∏ i ∈ Finset.univ.erase p.2, bienaymeLaw μ (F i) := by
        apply Finset.prod_congr rfl
        intro i hmem
        exact hi i ((Finset.mem_erase.mp hmem).1)
      rw [herase]
      change c⁻¹ * (c * jointLaw μ hm0 hmfin (F p.2 ×ˢ Set.univ) *
        ∏ i ∈ Finset.univ.erase p.2, bienaymeLaw μ (F i)) = _
      rw [jointLaw_fst hm0 hmfin (hF p.2)]
      calc
        _ = (c⁻¹ * c) * treeLaw μ hm0 hmfin (F p.2) *
            ∏ i ∈ Finset.univ.erase p.2, bienaymeLaw μ (F i) := by
          ring
        _ = _ := by rw [ENNReal.inv_mul_cancel hc hcTop, one_mul, hj]
    calc
      _ = c • (c⁻¹ • ((jointLaw μ hm0 hmfin).restrict (rootCell p)).map
          (childGeneration n)) := by
        rw [smul_smul, ENNReal.mul_inv_cancel hc hcTop, one_smul]
      _ = _ := by rw [hnorm]

private theorem lintegral_rootCell_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (n : ℕ) (p : Σ k : ℕ, Fin k) (s : ℝ≥0∞) :
    (∫⁻ z in rootCell p, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1)
      ∂jointLaw μ hm0 hmfin) =
      (μ {p.1} / offspringMean μ) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ) ^ (p.1 - 1) := by
  classical
  have hfirst : (∫⁻ z in rootCell p, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1)
      ∂jointLaw μ hm0 hmfin) =
      ∫⁻ z in rootCell p, ∏ i : Fin p.1, s ^ childGeneration n z i
        ∂jointLaw μ hm0 hmfin := by
    apply setLIntegral_congr_fun (measurableSet_rootCell p)
    intro z hz
    change s ^ BGW.LocallyFinite.generationSize z.1 (n + 1) = _
    rw [BGW.LocallyFinite.generationSize_succ_eq_sum, hz.1]
    simpa only [childGeneration] using (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun i : Fin p.1 => BGW.LocallyFinite.generationSize (child z.1 (i.val + 1)) n) s).symm
  rw [hfirst]
  have hout : Measurable (fun v : Fin p.1 → ℕ => ∏ i : Fin p.1, s ^ v i) :=
    Finset.univ.measurable_prod fun i _ =>
      (measurable_of_countable fun m : ℕ => s ^ m).comp (measurable_pi_apply i)
  rw [← lintegral_map hout (measurable_childGeneration n), rootCell_map_childGeneration,
    lintegral_smul_measure, smul_eq_mul]
  have hind : iIndepFun (fun (i : Fin p.1) (v : Fin p.1 → ℕ) => s ^ v i)
      (Measure.pi (componentLaw μ hm0 hmfin n p)) :=
    iIndepFun_pi (fun _ => (measurable_of_countable _).aemeasurable)
  rw [show (fun v : Fin p.1 → ℕ => ∏ i : Fin p.1, s ^ v i) =
      fun v => ∏ i : Fin p.1, s ^ v i from rfl]
  have hindep := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun (i : Fin p.1) (v : Fin p.1 → ℕ) => s ^ v i) hind
    (fun i => (measurable_of_countable fun m : ℕ => s ^ m).comp (measurable_pi_apply i))
  rw [hindep]
  simp_rw [(measurePreserving_eval (componentLaw μ hm0 hmfin n p) _).lintegral_comp
    (measurable_of_countable fun m : ℕ => s ^ m)]
  have hval (i : Fin p.1) :
      (∫⁻ k : ℕ, s ^ k ∂componentLaw μ hm0 hmfin n p i) =
        if i = p.2 then ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin
        else ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ := by
    by_cases hi : i = p.2
    · subst i
      simp only [componentLaw, ite_true]
      rw [lintegral_map (measurable_of_countable fun m : ℕ => s ^ m)
        (measurable_generationSize n)]
    · simp only [componentLaw, hi, ite_false]
      rw [lintegral_map (measurable_of_countable fun m : ℕ => s ^ m)
        (measurable_generationSize n)]
  rw [show (∏ i : Fin p.1, ∫⁻ k : ℕ, s ^ k ∂componentLaw μ hm0 hmfin n p i) =
      ∏ i : Fin p.1, (if i = p.2 then
        ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin
      else ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ) from
    Finset.prod_congr rfl (fun i _ => hval i)]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = p.2 then
      (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin)
    else ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ)
    (Finset.mem_univ p.2)]
  simp only [ite_eq_left]
  have herase : (∏ i ∈ Finset.univ.erase p.2,
      if i = p.2 then
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin)
      else ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ) =
      ∏ _i ∈ Finset.univ.erase p.2,
        ∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right ((Finset.mem_erase.mp hi).1)]
  rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p.2),
    Finset.card_univ, Fintype.card_fin]
  ring_nf

private theorem valid_spine_ae (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    ∀ᵐ z ∂jointLaw μ hm0 hmfin, 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1 := by
  have hm : Measurable (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
    apply measurable_spinalTree.prodMk
    fun_prop
  have hv : MeasurableSet {z : Tree × (ℕ → ℕ) | 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1} :=
    (measurableSet_le measurable_const
      ((measurable_pi_apply 0).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply 0).comp measurable_snd)
        (continuous_degree.measurable.comp measurable_fst))
  rw [jointLaw, MeasureTheory.ae_map_iff hm.aemeasurable hv]
  exact Filter.Eventually.of_forall fun z => by
    simpa [spinalTree, spinalField, spineAddress] using (z.1 0).2

private theorem lintegral_kesten_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (n : ℕ) (s : ℝ≥0∞) :
    (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T (n + 1) ∂treeLaw μ hm0 hmfin) =
      (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin) *
        ∫⁻ k : ℕ,
          (∫⁻ U, s ^ BGW.LocallyFinite.generationSize U n ∂bienaymeLaw μ) ^ (k - 1)
          ∂(sizeBiased μ hm0 hmfin).toMeasure := by
  classical
  let J := jointLaw μ hm0 hmfin
  let W : Set (Tree × (ℕ → ℕ)) := {z | 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1}
  have hW : W = ⋃ p : Σ k : ℕ, Fin k, rootCell p := by
    ext z
    constructor
    · intro hz
      change 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1 at hz
      let j : Fin (degree z.1) := ⟨z.2 0 - 1, by omega⟩
      apply Set.mem_iUnion.mpr
      refine ⟨⟨degree z.1, j⟩, ?_⟩
      exact ⟨rfl, by dsimp [rootCell, j]; omega⟩
    · intro hz
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hz
      exact ⟨by dsimp [rootCell] at hp; omega, by dsimp [rootCell] at hp; omega⟩
  have hdis : Pairwise (Function.onFun Disjoint fun p : Σ k : ℕ, Fin k => rootCell p) := by
    intro p q hpq
    apply Set.disjoint_left.mpr
    intro z hzP hzQ
    apply hpq
    change degree z.1 = p.1 ∧ z.2 0 = p.2.val + 1 at hzP
    change degree z.1 = q.1 ∧ z.2 0 = q.2.val + 1 at hzQ
    have hk : p.1 = q.1 := hzP.1.symm.trans hzQ.1
    have hjk : p.2.val = q.2.val := by
      have hp2 := hzP.2
      have hq2 := hzQ.2
      omega
    cases p with
    | mk k j =>
      cases q with
      | mk l i =>
        dsimp at hk hjk
        subst l
        have hji : j = i := Fin.ext hjk
        subst i
        rfl
  have hvalid : ∀ᵐ z ∂J, z ∈ W := valid_spine_ae μ hm0 hmfin
  have hrestr : J.restrict W = J := Measure.restrict_eq_self_of_ae_mem hvalid
  have hf : Measurable (fun z : Tree × (ℕ → ℕ) =>
      s ^ BGW.LocallyFinite.generationSize z.1 (n + 1)) :=
    (measurable_of_countable _).comp ((measurable_generationSize (n + 1)).comp measurable_fst)
  have hfT : Measurable (fun T : Tree => s ^ BGW.LocallyFinite.generationSize T (n + 1)) :=
    (measurable_of_countable _).comp (measurable_generationSize (n + 1))
  have hpartition : (∫⁻ z, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1) ∂J) =
      ∑' p : Σ k : ℕ, Fin k,
        ∫⁻ z in rootCell p, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1) ∂J := by
    calc
      _ = ∫⁻ z in W, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1) ∂J := by rw [hrestr]
      _ = _ := by
        rw [hW]
        exact lintegral_iUnion (fun p => measurableSet_rootCell p) hdis _
  have htree : (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T (n + 1)
      ∂treeLaw μ hm0 hmfin) =
        ∫⁻ z, s ^ BGW.LocallyFinite.generationSize z.1 (n + 1) ∂J := by
    dsimp [J]
    rw [treeLaw, lintegral_map hfT measurable_fst]
  dsimp [J] at hpartition
  rw [htree, hpartition]
  simp_rw [lintegral_rootCell_succ μ hm0 hmfin n]
  rw [ENNReal.tsum_sigma']
  have hinner (k : ℕ) :
      (∑' j : Fin k, (μ {k} / offspringMean μ) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ) ^ (k - 1)) =
      (k : ℝ≥0∞) * (μ {k} / offspringMean μ) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂treeLaw μ hm0 hmfin) *
        (∫⁻ T, s ^ BGW.LocallyFinite.generationSize T n ∂bienaymeLaw μ) ^ (k - 1) := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  simp_rw [hinner]
  have hsize : (∫⁻ k : ℕ,
      (∫⁻ U, s ^ BGW.LocallyFinite.generationSize U n ∂bienaymeLaw μ) ^ (k - 1)
      ∂(sizeBiased μ hm0 hmfin).toMeasure) =
      ∑' k : ℕ,
        (∫⁻ U, s ^ BGW.LocallyFinite.generationSize U n ∂bienaymeLaw μ) ^ (k - 1) *
        (sizeBiased μ hm0 hmfin).toMeasure {k} :=
    lintegral_countable' _
  rw [hsize]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), sizeBiased_apply]
  simp only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

end BGW.Spine.SurvivedGenerationTailPGF
