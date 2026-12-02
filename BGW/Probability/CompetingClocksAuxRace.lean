/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialResidual
import all BGW.Probability.CompetingClocksAux
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Private joint exponential race laws for competing clocks

This module extends the winner/minimum/residual factorization with independent inactive coordinates.
The update and its target product law are supplied for each winner. Strict-winner branches are then
summed to obtain a regular conditional residual law for the joint jump/update map.
-/

@[expose] public section

noncomputable section

namespace BGW.Probability.CompetingClocksAux

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-- Joint law of a winner-dependent jump and update, under a supplied winnerwise residual law. -/
private theorem independent_exponential_race_update_law
    {L C R : Type*} [Fintype L] [DecidableEq L] {A : Finset L} [Nonempty ↥A]
    [MeasurableSpace C] [MeasurableSpace R] (hA : A.Nonempty) (μ : L → Measure ℝ)
    [∀ l, IsProbabilityMeasure (μ l)] (rate : ↥A → ℝ) (hr : ∀ j, 0 < rate j)
    (hμ : ∀ w : ↥A, μ w = expMeasure (rate w))
    (winner : (↥A → ℝ) → ↥A) (next : ↥A → C) (update : ↥A → (L → ℝ) → R)
    (U : ∀ w : ↥A, (({j : ↥A // j ≠ w} → ℝ) × ({j : L // j ∉ A} → ℝ)) → R)
    (κ : Kernel (ℝ × C) R) [IsMarkovKernel κ]
    (hw : ∀ w t, t ∈ clockWins w → winner t = w)
    (hupdate : ∀ w ξ, (fun j : ↥A => ξ j) ∈ clockWins w → update w ξ =
      U w ((fun j : {j : ↥A // j ≠ w} => ξ j - earliestClock (fun j : ↥A => ξ j)),
        fun j : {j : L // j ∉ A} => ξ j))
    (hres : ∀ w : ↥A, ((Measure.pi fun j : {j : ↥A // j ≠ w} => expMeasure (rate j)).prod
      (Measure.pi fun j : {j : L // j ∉ A} => μ j)).map (U w) = κ (0, next w))
    (hκ : ∀ w : ↥A, ∀ s : ℝ, κ (s, next w) = κ (0, next w))
    (hU : ∀ w : ↥A, Measurable (U w))
    (hJ : Measurable (fun ξ : L → ℝ =>
      (earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w)))))
    (hF : Measurable (fun ξ : L → ℝ =>
      ((earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w))),
        update (winner (fun w : ↥A => ξ w)) ξ))) :
    (Measure.pi μ).map (fun ξ : L → ℝ =>
      ((earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w))),
        update (winner (fun w : ↥A => ξ w)) ξ)) =
      Measure.compProd ((Measure.pi μ).map (fun ξ : L → ℝ =>
        (earliestClock (fun w : ↥A => ξ w),
          next (winner (fun w : ↥A => ξ w))))) κ := by
  classical
  let _ : ∀ j : ↥A, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  let Rate : ℝ := ∑ j, rate j
  have hUniv : (Finset.univ : Finset ↥A).Nonempty := by
    rcases hA with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩, Finset.mem_univ _⟩
  have hRate : 0 < Rate := Finset.sum_pos (fun j _ => hr j) hUniv
  let _ : IsProbabilityMeasure (expMeasure Rate) := isProbabilityMeasure_expMeasure hRate
  let activeLaw : Measure (↥A → ℝ) := Measure.pi fun j => expMeasure (rate j)
  let otherLaw : Measure ({j : L // j ∉ A} → ℝ) := Measure.pi fun j => μ j
  let W : ↥A → Set (L → ℝ) := fun w => {ξ | (fun j : ↥A => ξ j) ∈ clockWins w}
  have hW : ∀ w, MeasurableSet (W w) := fun w =>
    (measurableSet_clockWins w).preimage (Measurable.of_eval fun j => measurable_pi_apply (j : L))
  have hSplit := measurePreserving_piEquivPiSubtypeProd μ (fun l => l ∈ A)
  have hSplitLaw : (Measure.pi μ).map
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A)) =
      activeLaw.prod otherLaw := by
    rw [hSplit.map_eq]
    dsimp only [activeLaw, otherLaw]
    have hfamily : (fun w : ↥A => μ w) = (fun w => expMeasure (rate w)) := funext hμ
    rw [hfamily]
    apply congrArg₂ Measure.prod <;> congr 1
    all_goals apply Subsingleton.elim
  have hfull : (Measure.pi μ).restrict (⋃ w, W w) = Measure.pi μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    have ha : ∀ᵐ t ∂activeLaw, ∃ w, t ∈ clockWins w := by
      filter_upwards [independent_exponential_has_winner rate hr] with t ht
      exact ht
    have hp : ∀ᵐ z ∂activeLaw.prod otherLaw, ∃ w, z.1 ∈ clockWins w :=
      MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.ae ha
    rw [MeasureTheory.ae_iff] at hp ⊢
    have he : {ξ : L → ℝ | ¬ ∃ w, (fun j : ↥A => ξ j) ∈ clockWins w} =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A)) ⁻¹'
          {z | ¬ ∃ w, z.1 ∈ clockWins w} := by
      ext ξ
      rfl
    simp only [W, Set.mem_iUnion]
    change (Measure.pi μ) {ξ : L → ℝ |
      ¬ ∃ w, (fun j : ↥A => ξ j) ∈ clockWins w} = 0
    have hsome : MeasurableSet {z : (↥A → ℝ) × ({j : L // j ∉ A} → ℝ) |
        ∃ w, z.1 ∈ clockWins w} := by
      rw [show {z : (↥A → ℝ) × ({j : L // j ∉ A} → ℝ) |
          ∃ w, z.1 ∈ clockWins w} = ⋃ w, {z | z.1 ∈ clockWins w} by ext; simp]
      exact MeasurableSet.iUnion fun w => (measurableSet_clockWins w).preimage measurable_fst
    have hcomp : {z : (↥A → ℝ) × ({j : L // j ∉ A} → ℝ) |
        ¬ ∃ w, z.1 ∈ clockWins w} = {z | ∃ w, z.1 ∈ clockWins w}ᶜ := rfl
    rw [he, hcomp, ← Measure.map_apply (MeasurableEquiv.measurable _) hsome.compl, hSplitLaw]
    exact hp
  have hdisjoint : Pairwise (fun i j : ↥A => Disjoint (W i) (W j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ξ hi hj =>
      Set.disjoint_left.mp (clockWins_disjoint hij)
        (show (fun j : ↥A => ξ j) ∈ clockWins i from hi)
        (show (fun j : ↥A => ξ j) ∈ clockWins j from hj)
  have hre : (Measure.pi μ).restrict (⋃ w, W w) =
      Measure.sum (fun w : ↥A => (Measure.pi μ).restrict (W w)) :=
    Measure.restrict_iUnion hdisjoint hW
  have hSplitW : ∀ w : ↥A, ((Measure.pi μ).restrict (W w)).map
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A)) =
      (activeLaw.restrict (clockWins w)).prod otherLaw := by
    intro w
    let D : Set ((↥A → ℝ) × ({j : L // j ∉ A} → ℝ)) := {z | z.1 ∈ clockWins w}
    have hD : MeasurableSet D := (measurableSet_clockWins w).preimage measurable_fst
    calc
      (((Measure.pi μ).restrict (W w)).map
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A))) =
          (((Measure.pi μ).map (MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : L => ℝ) (fun l => l ∈ A))).restrict D) := by
        exact (Measure.restrict_map (MeasurableEquiv.measurable _) hD).symm
      _ = (activeLaw.prod otherLaw).restrict D := by rw [hSplitLaw]
      _ = _ := by
        have he : clockWins w ×ˢ (Set.univ : Set ({j : L // j ∉ A} → ℝ)) = D := by
          ext z
          simp [D]
        rw [← he, ← Measure.prod_restrict]
        simp
  have hbranch : ∀ w : ↥A, (((Measure.pi μ).restrict (W w)).map (fun ξ : L → ℝ =>
      ((earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w))),
        update (winner (fun w : ↥A => ξ w)) ξ))) =
      ENNReal.ofReal (rate w / Rate) • ((expMeasure Rate).prod
        (Measure.dirac (next w)) ⊗ₘ κ) := by
    intro w
    let G : (↥A → ℝ) → ℝ × ({j : ↥A // j ≠ w} → ℝ) := fun t =>
      (earliestClock t, fun j : {j : ↥A // j ≠ w} => t j - earliestClock t)
    let Q : (ℝ × ({j : ↥A // j ≠ w} → ℝ)) ×
        ({j : L // j ∉ A} → ℝ) → (ℝ × C) × R :=
      fun z => ((z.1.1, next w), U w (z.1.2, z.2))
    have hG : Measurable G := measurable_earliestClock.prodMk <|
      Measurable.of_eval fun j => (measurable_pi_apply (j : ↥A)).sub
        (measurable_earliestClock (ι := ↥A))
    have hQ : Measurable Q := by
      exact (measurable_fst.fst.prodMk measurable_const).prodMk <|
        (hU w).comp (measurable_fst.snd.prodMk measurable_snd)
    have hT : Measurable (fun z : (↥A → ℝ) × ({j : L // j ∉ A} → ℝ) =>
        ((earliestClock z.1, next w), U w ((fun j : {j : ↥A // j ≠ w} =>
          z.1 j - earliestClock z.1), z.2))) := by
      exact (measurable_earliestClock.comp measurable_fst).prodMk measurable_const |>.prodMk <|
        (hU w).comp (((Measurable.of_eval fun j : {j : ↥A // j ≠ w} =>
          (measurable_pi_apply (j : ↥A)).sub measurable_earliestClock).comp measurable_fst).prodMk
            measurable_snd)
    calc
      (((Measure.pi μ).restrict (W w)).map (fun ξ : L → ℝ =>
          ((earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w))),
            update (winner (fun w : ↥A => ξ w)) ξ))) =
          (((Measure.pi μ).restrict (W w)).map
            (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A))).map
            (fun z => ((earliestClock z.1, next w), U w ((fun j : {j : ↥A // j ≠ w} =>
              z.1 j - earliestClock z.1), z.2))) := by
        rw [Measure.map_map hT (MeasurableEquiv.measurable _)]
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (hW w)] with ξ hξ
        simp only [Function.comp_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply]
        rw [hw w _ hξ, hupdate w ξ hξ]
      _ = (((activeLaw.restrict (clockWins w)).prod otherLaw).map (Prod.map G id)).map Q := by
        rw [hSplitW, Measure.map_map hQ (hG.prodMap measurable_id)]
        rfl
      _ = ((((activeLaw.restrict (clockWins w)).map G).prod otherLaw)).map Q := by
        congr 1
        simpa using (Measure.map_prod_map (activeLaw.restrict (clockWins w)) otherLaw
          hG measurable_id).symm
      _ = ((ENNReal.ofReal (rate w / Rate) •
          ((expMeasure Rate).prod (Measure.pi fun j : {j : ↥A // j ≠ w} =>
            expMeasure (rate j)))).prod otherLaw).map Q := by
        rw [show activeLaw = Measure.pi (fun j : ↥A => expMeasure (rate j)) from rfl]
        congr 1
        apply congrArg₂ Measure.prod
        · convert (independent_exponential_winner_minimum_residual_law rate hr w) using 1
          dsimp only [Rate]
          congr 1
          apply congrArg₂ Measure.prod <;> congr 1
          apply Subsingleton.elim
        · rfl
      _ = ENNReal.ofReal (rate w / Rate) • (((expMeasure Rate).prod
          (Measure.pi fun j : {j : ↥A // j ≠ w} =>
            expMeasure (rate j))).prod otherLaw).map Q := by
        rw [Measure.prod_smul_left, Measure.map_smul _ hQ.aemeasurable]
      _ = ENNReal.ofReal (rate w / Rate) • (((expMeasure Rate).prod
          ((Measure.pi fun j : {j : ↥A // j ≠ w} => expMeasure (rate j)).prod otherLaw)).map
            (Prod.map (fun s : ℝ => (s, next w)) (U w))) := by
        have hP : Measurable (Prod.map (fun s : ℝ => (s, next w)) (U w)) :=
          (measurable_id.prodMk measurable_const).prodMap (hU w)
        rw [← Measure.prodAssoc_prod, Measure.map_map hP MeasurableEquiv.prodAssoc.measurable]
        rfl
      _ = ENNReal.ofReal (rate w / Rate) • (((expMeasure Rate).prod
          (Measure.dirac (next w))).prod (κ (0, next w))) := by
        congr 1
        have hfst : Measurable (fun s : ℝ => (s, next w)) :=
          measurable_id.prodMk measurable_const
        rw [← Measure.map_prod_map _ _ hfst (hU w), ← Measure.prod_dirac, hres w]
      _ = ENNReal.ofReal (rate w / Rate) • ((expMeasure Rate).prod
          (Measure.dirac (next w)) ⊗ₘ Kernel.const _ (κ (0, next w))) := by
        rw [Measure.compProd_const]
      _ = _ := by
        congr 1
        ext s hs
        have hm : Measurable (fun z : ℝ × C => κ z (Prod.mk z ⁻¹' s)) :=
          Kernel.measurable_kernel_prodMk_left hs
        have h0 : Measurable (fun z : ℝ × C =>
            (Kernel.const (ℝ × C) (κ (0, next w))) z (Prod.mk z ⁻¹' s)) :=
          Kernel.measurable_kernel_prodMk_left hs
        rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
          lintegral_prod _ hm.aemeasurable, lintegral_prod _ h0.aemeasurable]
        apply lintegral_congr
        intro x
        have hmx : Measurable (fun y : C => κ (x, y) (Prod.mk (x, y) ⁻¹' s)) :=
          hm.comp measurable_prodMk_left
        have h0x : Measurable (fun y : C =>
            (Kernel.const (ℝ × C) (κ (0, next w))) (x, y) (Prod.mk (x, y) ⁻¹' s)) :=
          h0.comp measurable_prodMk_left
        rw [lintegral_dirac' _ hmx, lintegral_dirac' _ h0x, hκ w x]
        rfl
  calc
    _ = (((Measure.pi μ).restrict (⋃ w, W w)).map (fun ξ : L → ℝ =>
        ((earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w))),
          update (winner (fun w : ↥A => ξ w)) ξ))) := by rw [hfull]
    _ = (Measure.sum (fun w : ↥A => (Measure.pi μ).restrict (W w))).map _ := by rw [hre]
    _ = Measure.sum (fun w : ↥A => ((Measure.pi μ).restrict (W w)).map _) :=
      Measure.map_sum hF.aemeasurable
    _ = Measure.sum (fun w : ↥A => ENNReal.ofReal (rate w / Rate) •
        ((expMeasure Rate).prod (Measure.dirac (next w)) ⊗ₘ κ)) := by
      exact congrArg Measure.sum (funext hbranch)
    _ = (Measure.sum (fun w : ↥A => ENNReal.ofReal (rate w / Rate) •
        ((expMeasure Rate).prod (Measure.dirac (next w)))) ) ⊗ₘ κ := by
      simp_rw [← Measure.compProd_smul_left]
      exact (Measure.compProd_sum_left).symm
    _ = _ := by
      congr 1
      have hb : ∀ w : ↥A, (((Measure.pi μ).restrict (W w)).map (fun ξ : L → ℝ =>
          (earliestClock (fun j : ↥A => ξ j), next (winner (fun j : ↥A => ξ j))))) =
          ENNReal.ofReal (rate w / Rate) • ((expMeasure Rate).prod
            (Measure.dirac (next w))) := by
        intro w
        have h := congrArg Measure.fst (hbranch w)
        rw [← Measure.compProd_smul_left, Measure.fst_compProd] at h
        change (Measure.map _ ((Measure.pi μ).restrict (W w))).map Prod.fst = _ at h
        rw [Measure.map_map measurable_fst hF] at h
        exact h
      calc
        (Measure.sum fun w : ↥A => ENNReal.ofReal (rate w / Rate) •
          (expMeasure Rate).prod (Measure.dirac (next w))) =
          Measure.sum (fun w : ↥A => ((Measure.pi μ).restrict (W w)).map _) := by
            exact congrArg Measure.sum (funext fun w => (hb w).symm)
        _ = (Measure.sum fun w : ↥A => (Measure.pi μ).restrict (W w)).map _ :=
          (Measure.map_sum hJ.aemeasurable).symm
        _ = (((Measure.pi μ).restrict (⋃ w, W w)).map _) := by rw [hre]
        _ = _ := by rw [hfull]


/-- Target-only projection of an independent exponential race with arbitrary inactive factors. -/
private theorem independent_exponential_race_target_law_of_pi
    {L C : Type*} [Fintype L] {A : Finset L} [Nonempty ↥A] [MeasurableSpace C]
    (hA : A.Nonempty)
    (μ : L → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)]
    (rate : ↥A → ℝ) (hr : ∀ j, 0 < rate j)
    (hμ : ∀ w : ↥A, μ w = expMeasure (rate w))
    (winner : (↥A → ℝ) → ↥A) (next : ↥A → C)
    (hw : ∀ w t, t ∈ clockWins w → winner t = w)
    (hJ : Measurable (fun ξ : L → ℝ =>
      (earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w)))))
    (hFactive : Measurable (fun t : ↥A → ℝ =>
      (earliestClock t, next (winner t)))) :
    (Measure.pi μ).map (fun ξ : L → ℝ =>
      (earliestClock (fun w : ↥A => ξ w), next (winner (fun w : ↥A => ξ w)))) =
      let R := ∑ w, rate w
      (expMeasure R).prod ((ENNReal.ofReal R)⁻¹ •
        ∑ w, ENNReal.ofReal (rate w) • Measure.dirac (next w)) := by
  classical
  let _ : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let _ : ∀ w : ↥A, IsProbabilityMeasure (expMeasure (rate w)) :=
    fun w => isProbabilityMeasure_expMeasure (hr w)
  have hrestrict : (Measure.pi μ).map (fun ξ (w : ↥A) => ξ w) =
      Measure.pi fun w : ↥A => expMeasure (rate w) := by
    have hmap := congrArg (Measure.map Prod.fst)
      (measurePreserving_piEquivPiSubtypeProd μ (fun l => l ∈ A)).map_eq
    rw [Measure.map_map measurable_fst (MeasurableEquiv.measurable _),
      Measure.map_fst_prod, measure_univ, one_smul] at hmap
    change (Measure.pi μ).map (Prod.fst ∘
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : L => ℝ) (fun l => l ∈ A))) = _
    rw [hmap]
    have hfamily : (fun w : ↥A => μ w) = (fun w => expMeasure (rate w)) := funext hμ
    rw [hfamily]
    congr 1
    apply Subsingleton.elim
  have hG : Measurable (fun ξ : L → ℝ => fun w : ↥A => ξ w) :=
    Measurable.of_eval fun w => measurable_pi_apply (w : L)
  calc
    _ = ((Measure.pi μ).map (fun ξ (w : ↥A) => ξ w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) := by
      ext s hs
      rw [Measure.map_apply hJ hs, Measure.map_map hFactive hG,
        Measure.map_apply (hFactive.comp hG) hs]
      rfl
    _ = (Measure.pi fun w : ↥A => expMeasure (rate w)).map
        (fun t : ↥A → ℝ => (earliestClock t, next (winner t))) := by rw [hrestrict]
    _ = _ := independent_exponential_race_target_law hA rate hr winner next hw hFactive

end BGW.Probability.CompetingClocksAux
