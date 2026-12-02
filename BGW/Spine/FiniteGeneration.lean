/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.Construction
public import BGW.LocallyFinite.GenerationLaw
public import BGW.Tree.LocallyFinite
import BGW.LocallyFinite.Atoms

/-! # Finite-generation densities for the constructed spinal tree

Truncation fibres are measurable without a measurable-space structure on finite plane trees.
The finite-generation identity compares the size-biased spinal law with the ordinary BGW law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open BGW BGW.LocallyFinite
open scoped ENNReal BigOperators

namespace BGW.Spine

/-- Every finite-height truncation fibre is measurable, without a measurable-space structure on
`PlaneTree`. -/
theorem measurableSet_truncate_eq (n : ℕ) (t : PlaneTree) :
    MeasurableSet {T : Tree | truncate n T = t} :=
  BGW.LocallyFinite.measurableSet_truncate_eq n t

/-- Truncation preserves every generation up to the retained frontier. -/
theorem generationSize_truncate (T : Tree) {j n : ℕ} (hjn : j ≤ n) :
    (truncate n T).generationSize j = BGW.LocallyFinite.generationSize T j := by
  induction j generalizing T n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [← PlaneTree.generationSize_toLocallyFinite]
      calc
        _ = ∑ i : Fin (degree T), BGW.LocallyFinite.generationSize
            (child (truncate (n + 1) T).toLocallyFinite (i.val + 1)) j := by
          rw [BGW.LocallyFinite.generationSize_succ_eq_sum]
          have hd : degree (truncate (n + 1) T).toLocallyFinite = degree T := by
            simp [truncate, PlaneTree.rootDegree]
          rw [hd]
        _ = ∑ i : Fin (degree T), BGW.LocallyFinite.generationSize
            (child T (i.val + 1)) j := by
          apply Finset.sum_congr rfl
          intro i _
          have hc : (truncate (n + 1) T).children[i.val]? =
              some (truncate n (child T (i.val + 1))) := by
            simp [truncate]
          rw [PlaneTree.child_toLocallyFinite i.val hc,
            PlaneTree.generationSize_toLocallyFinite]
          exact ih (child T (i.val + 1)) (by omega)
        _ = _ := (BGW.LocallyFinite.generationSize_succ_eq_sum T j).symm

private theorem treeLaw_fibre_prod (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (n : ℕ) (t : PlaneTree) :
    jointLaw μ hm0 hmfin ({T | truncate n T = t} ×ˢ Set.univ) =
      treeLaw μ hm0 hmfin {T | truncate n T = t} := by
  symm
  rw [treeLaw, Measure.map_apply measurable_fst (measurableSet_truncate_eq n t)]
  congr 1
  ext z
  simp

private theorem valid_spine_ae (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    ∀ᵐ z ∂jointLaw μ hm0 hmfin, 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1 := by
  have hm : Measurable (fun z : (ℕ → SpineStep) × Offspring =>
      (spinalTree z.1 z.2, fun n => (z.1 n).1.2)) := by
    apply measurable_spinalTree.prodMk
    fun_prop
  have hv : MeasurableSet {z : Tree × (ℕ → ℕ) | 1 ≤ z.2 0 ∧ z.2 0 ≤ degree z.1} := by
    have ho : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    exact (measurableSet_le measurable_const ho).inter
      (measurableSet_le ho (continuous_degree.measurable.comp measurable_fst))
  rw [jointLaw, MeasureTheory.ae_map_iff hm.aemeasurable hv]
  exact Filter.Eventually.of_forall fun z => by
    simpa [spinalTree, spinalField, spineAddress] using (z.1 0).2

private theorem plane_generationSize_node (ts : List PlaneTree) (n : ℕ) :
    (PlaneTree.node ts).generationSize (n + 1) =
      ∑ i : Fin ts.length, (ts.get i).generationSize n := by
  rw [← PlaneTree.generationSize_toLocallyFinite,
    BGW.LocallyFinite.generationSize_succ_eq_sum]
  let e : Fin (PlaneTree.node ts).rootDegree ≃ Fin ts.length :=
    finCongr (by simp [PlaneTree.rootDegree])
  apply Fintype.sum_equiv e
  intro i
  have hc : (PlaneTree.node ts).children[i.val]? = some (ts.get (e i)) := by
    simp [e]
  rw [PlaneTree.child_toLocallyFinite i.val hc, PlaneTree.generationSize_toLocallyFinite]

/-- The multiplied finite-generation density, including `n = 0`, supercritical finite means, and
`δ₁`. Here `Z_n(t)` is the existing finite-tree generation size. -/
theorem generation_density (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (n : ℕ) (t : PlaneTree) :
    (offspringMean μ) ^ n * treeLaw μ hm0 hmfin {T | truncate n T = t} =
      (t.generationSize n : ℝ≥0∞) * bienaymeLaw μ {T | truncate n T = t} := by
  classical
  induction n generalizing t with
  | zero =>
    cases t with
    | node ts =>
      cases ts with
      | nil =>
        have he : {T : Tree | truncate 0 T = PlaneTree.node []} = Set.univ := by
          ext T
          simp [truncate, PlaneTree.leaf]
        rw [he]
        simp
      | cons s ss => simp [truncate, PlaneTree.ext_iff, PlaneTree.leaf]
  | succ n ih =>
    cases t with
    | node ts =>
      let E : Fin ts.length → Set Tree := fun i => {T | truncate n T = ts.get i}
      let R : Fin ts.length → Set (Tree × (ℕ → ℕ)) := fun j =>
        {z | degree z.1 = ts.length ∧ z.2 0 = j.val + 1 ∧
          (∀ i, child z.1 (i.val + 1) ∈ E i) ∧ (fun n => z.2 (n + 1)) ∈ Set.univ}
      have hE : ∀ i, MeasurableSet (E i) := fun i => measurableSet_truncate_eq n (ts.get i)
      have hR : ∀ j, MeasurableSet (R j) := by
        intro j
        have hd : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = ts.length} :=
          (continuous_degree.measurable.comp measurable_fst)
            (measurableSet_singleton ts.length)
        have hi : MeasurableSet {z : Tree × (ℕ → ℕ) | z.2 0 = j.val + 1} := by
          have hm : Measurable (fun z : Tree × (ℕ → ℕ) => z.2 0) :=
            (measurable_pi_apply 0).comp measurable_snd
          exact hm (measurableSet_singleton (j.val + 1))
        have hc : MeasurableSet {z : Tree × (ℕ → ℕ) |
            ∀ i, child z.1 (i.val + 1) ∈ E i} := by
          rw [show {z : Tree × (ℕ → ℕ) | ∀ i, child z.1 (i.val + 1) ∈ E i} =
            ⋂ i, (fun z => child z.1 (i.val + 1)) ⁻¹' E i by ext z; simp]
          exact MeasurableSet.iInter fun i => (hE i).preimage
            ((continuous_child (i.val + 1)).measurable.comp measurable_fst)
        have hs : MeasurableSet {z : Tree × (ℕ → ℕ) |
            (fun n => z.2 (n + 1)) ∈ (Set.univ : Set (ℕ → ℕ))} := MeasurableSet.univ
        rw [show R j = {z : Tree × (ℕ → ℕ) | degree z.1 = ts.length} ∩
          {z | z.2 0 = j.val + 1} ∩
          {z | ∀ i, child z.1 (i.val + 1) ∈ E i} ∩
          {z | (fun n => z.2 (n + 1)) ∈ Set.univ} by
          ext z
          simp only [R, Set.mem_inter_iff, Set.mem_ofPred_eq]
          tauto]
        change MeasurableSet ({z : Tree × (ℕ → ℕ) | degree z.1 = ts.length} ∩
          {z | z.2 0 = j.val + 1} ∩
          {z | ∀ i, child z.1 (i.val + 1) ∈ E i} ∩ {z | (fun n => z.2 (n + 1)) ∈ Set.univ})
        exact ((hd.inter hi).inter hc).inter hs
      have hdisj : Pairwise (Function.onFun Disjoint R) := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro z hzi hzj
        exact hij (by have h := hzi.2.1.symm.trans hzj.2.1; omega)
      have hU : (⋃ j, R j) =ᵐ[jointLaw μ hm0 hmfin]
          ({T | truncate (n + 1) T = PlaneTree.node ts} ×ˢ Set.univ) := by
        filter_upwards [valid_spine_ae μ hm0 hmfin] with z hz
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true]
        apply propext
        constructor
        · rintro ⟨j, hj⟩
          have hd : degree z.1 = ts.length := hj.1
          have hc : ∀ i, truncate n (child z.1 (i.val + 1)) = ts.get i := hj.2.2.1
          apply PlaneTree.ext
          simp only [truncate, PlaneTree.children_node]
          apply List.ext_getElem
          · simp [hd]
          · intro i hi hjlen
            have hi' : i < ts.length := by simpa [hd] using hi
            simpa [hd, hi'] using hc ⟨i, hi'⟩
        · intro ht
          have hd : degree z.1 = ts.length := by
            have hh := congrArg PlaneTree.rootDegree ht
            simpa [truncate, PlaneTree.rootDegree] using hh
          have hv : 1 ≤ z.2 0 ∧ z.2 0 ≤ ts.length := by simpa [hd] using hz
          let j : Fin ts.length := ⟨z.2 0 - 1, by omega⟩
          refine ⟨j, hd, ?_, ?_, trivial⟩
          · dsimp [j]
            omega
          · intro i
            have hc := congrArg (fun u : PlaneTree => u.children[i.val]?) ht
            simpa [truncate, hd, E] using hc
      have hm : treeLaw μ hm0 hmfin {T | truncate (n + 1) T = PlaneTree.node ts} =
          ∑' j, jointLaw μ hm0 hmfin (R j) := by
        rw [← treeLaw_fibre_prod μ hm0 hmfin (n + 1) (PlaneTree.node ts)]
        calc
          _ = jointLaw μ hm0 hmfin (⋃ j, R j) := measure_congr hU.symm
          _ = _ := measure_iUnion hdisj hR
      have hj (j : Fin ts.length) : jointLaw μ hm0 hmfin (R j) =
          (μ {ts.length} / offspringMean μ) * treeLaw μ hm0 hmfin (E j) *
            ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) := by
        change jointLaw μ hm0 hmfin
          {z | degree z.1 = ts.length ∧ z.2 0 = j.val + 1 ∧
            (∀ i, child z.1 (i.val + 1) ∈ E i) ∧ (fun n => z.2 (n + 1)) ∈ Set.univ} = _
        rw [jointLaw_root μ hm0 hmfin j E hE Set.univ MeasurableSet.univ,
          treeLaw_fibre_prod]
      have hB : bienaymeLaw μ {T | truncate (n + 1) T = PlaneTree.node ts} =
          μ {ts.length} * ∏ i, bienaymeLaw μ (E i) := by
        rw [show {T : Tree | truncate (n + 1) T = PlaneTree.node ts} =
          childrenEvent ts.length E from ?_]
        · exact bienaymeLaw_childrenEvent μ ts.length E hE
        · ext T
          constructor
          · intro h
            have hd : degree T = ts.length := by
              have hh := congrArg PlaneTree.rootDegree h
              simpa [truncate, PlaneTree.rootDegree] using hh
            refine ⟨hd, fun i => ?_⟩
            have hc := congrArg (fun u : PlaneTree => u.children[i.val]?) h
            simpa [truncate, hd, E] using hc
          · rintro ⟨hd, hc⟩
            apply PlaneTree.ext
            simp only [truncate, PlaneTree.children_node]
            apply List.ext_getElem
            · simp [hd]
            · intro i hi hjlen
              have hi' : i < ts.length := by simpa [hd] using hi
              simpa [hd, hi', E] using hc ⟨i, hi'⟩
      rw [hm]
      simp_rw [hj, tsum_fintype]
      rw [hB, plane_generationSize_node]
      simp only [E]
      rw [pow_succ, Finset.mul_sum]
      have hfactor (j : Fin ts.length) :
          (offspringMean μ) ^ n * offspringMean μ *
            (μ {ts.length} / offspringMean μ * treeLaw μ hm0 hmfin (E j) *
              ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i)) =
            μ {ts.length} *
              ((offspringMean μ ^ n * treeLaw μ hm0 hmfin (E j)) *
                ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i)) := by
        calc
          _ = (offspringMean μ * (μ {ts.length} / offspringMean μ)) *
              ((offspringMean μ ^ n * treeLaw μ hm0 hmfin (E j)) *
                ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i)) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_div_cancel hm0 hmfin]
      conv_lhs =>
        enter [2, j]
        rw [hfactor j, ih]
      rw [Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hp : ∏ i, bienaymeLaw μ (E i) = bienaymeLaw μ (E j) *
          ∏ i ∈ Finset.univ.erase j, bienaymeLaw μ (E i) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
      simp only [E] at hp
      simp only [E]
      rw [hp]
      ac_rfl

private theorem measurable_truncate_comp (n : ℕ) (g : PlaneTree → ℝ≥0∞) :
    Measurable (fun T => g (truncate n T)) := by
  intro A hA
  have he : (fun T => g (truncate n T)) ⁻¹' A =
      ⋃ t : PlaneTree, {T : Tree | truncate n T = t} ∩ {T | g t ∈ A} := by
    ext T
    simp
  rw [he]
  apply MeasurableSet.iUnion
  intro t
  exact (measurableSet_truncate_eq n t).inter (MeasurableSet.const _)

private theorem lintegral_truncate_partition (ρ : Measure Tree) (n : ℕ)
    (F : Tree → ℝ≥0∞) :
    ∫⁻ T, F T ∂ρ = ∑' t : PlaneTree, ∫⁻ T in {T | truncate n T = t}, F T ∂ρ := by
  have hu : (⋃ t : PlaneTree, {T : Tree | truncate n T = t}) = Set.univ := by
    ext T
    simp
  have hd : Pairwise (Function.onFun Disjoint fun t : PlaneTree =>
      {T : Tree | truncate n T = t}) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro T hs ht
    exact hst (hs.symm.trans ht)
  have h := lintegral_iUnion (μ := ρ) (s := fun t : PlaneTree =>
    {T : Tree | truncate n T = t}) (fun t => measurableSet_truncate_eq n t) hd F
  simpa only [hu, Measure.restrict_univ] using h

/-- Multiplied form of the density `Z_n / m^n` (no division; `m^n ∈ (0,∞)`). No measurability of
`g` is needed: `g ∘ truncate n` is measurable because `PlaneTree` is countable and every fibre
`{truncate n T = t}` is measurable (`measurableSet_truncate_eq`), so the `∫⁻` are genuine
integrals. -/
theorem lintegral_truncate (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) (n : ℕ)
    (g : PlaneTree → ℝ≥0∞) :
    (offspringMean μ) ^ n * ∫⁻ T, g (truncate n T) ∂(treeLaw μ hm0 hmfin) =
      ∫⁻ T, (BGW.LocallyFinite.generationSize T n : ℝ≥0∞) * g (truncate n T)
        ∂(bienaymeLaw μ) := by
  classical
  have hg := measurable_truncate_comp n g
  rw [← lintegral_const_mul _ hg, lintegral_truncate_partition, lintegral_truncate_partition]
  apply tsum_congr
  intro t
  have hL : (∫⁻ T in {T | truncate n T = t}, offspringMean μ ^ n * g (truncate n T)
      ∂(treeLaw μ hm0 hmfin)) =
      offspringMean μ ^ n * g t * treeLaw μ hm0 hmfin {T | truncate n T = t} := by
    rw [← setLIntegral_const {T : Tree | truncate n T = t} (offspringMean μ ^ n * g t)]
    apply setLIntegral_congr_fun (measurableSet_truncate_eq n t)
    intro T hT
    change truncate n T = t at hT
    change offspringMean μ ^ n * g (truncate n T) = offspringMean μ ^ n * g t
    rw [hT]
  have hR : (∫⁻ T in {T | truncate n T = t},
      (BGW.LocallyFinite.generationSize T n : ℝ≥0∞) * g (truncate n T) ∂bienaymeLaw μ) =
      g t * (t.generationSize n : ℝ≥0∞) * bienaymeLaw μ {T | truncate n T = t} := by
    rw [← setLIntegral_const {T : Tree | truncate n T = t}
      (g t * (t.generationSize n : ℝ≥0∞))]
    apply setLIntegral_congr_fun (measurableSet_truncate_eq n t)
    intro T hT
    change truncate n T = t at hT
    change (BGW.LocallyFinite.generationSize T n : ℝ≥0∞) * g (truncate n T) =
      g t * (t.generationSize n : ℝ≥0∞)
    calc
      _ = (t.generationSize n : ℝ≥0∞) * g t := by
        rw [← generationSize_truncate T (le_refl n), hT]
      _ = _ := mul_comm _ _
  rw [hL, hR]
  calc
    _ = g t * (offspringMean μ ^ n * treeLaw μ hm0 hmfin {T | truncate n T = t}) := by ac_rfl
    _ = g t * ((t.generationSize n : ℝ≥0∞) *
        bienaymeLaw μ {T | truncate n T = t}) := by rw [generation_density μ hm0 hmfin n t]
    _ = _ := by ac_rfl

/-- At criticality, the Kesten-tree truncation mass is exactly `Z_n(t)` times its BGW mass. This
is the identity used in [CurienKortchemski2014NonCrossing], not a local-convergence assertion. -/
theorem generation_density_critical (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm : offspringMean μ = 1) (n : ℕ) (t : PlaneTree) :
    treeLaw μ hm0 hmfin {T | truncate n T = t} =
      (t.generationSize n : ℝ≥0∞) * bienaymeLaw μ {T | truncate n T = t} := by
  simpa [hm] using generation_density μ hm0 hmfin n t


end BGW.Spine
