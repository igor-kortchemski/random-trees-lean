/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.TiltedSpinalChange
import Mathlib.Probability.Kernel.Composition.WithDensity
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxObservation
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxWalk
import all BGW.BranchingRandomWalk.PositiveSpinalChangeAuxExistence

/-!
# Positive marked finite prefixes

The tilted marked step law factors through the selected-increment sibling kernel. The Doob
density of a finite prefix depends on its increments only, so the positive prefix increments and
their active litters with selected children keep that factorization.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance pscPrefixAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance pscPrefixAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

/-! ### Products of kernels -/

private theorem psc_measurable_infinitePi_fintype {α ι X : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace X] (μ : α → ι → Measure X)
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  change Measurable (fun a => Measure.infinitePi (μ a) (Set.pi Set.univ s))
  have hprod (a : α) : Measure.infinitePi (μ a) (Set.pi Set.univ s) =
      ∏ i, μ a i (s i) := by
    convert Measure.infinitePi_pi (μ a) (fun i _ => hs i (Set.mem_univ i)) using 1; simp
  simp_rw [hprod]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_measure.1 (hμ i) _ (by
      simpa only [Set.mem_ofPred_eq] using hs i (Set.mem_univ i)))

/-- Independent one-step joint laws disintegrate jointly through the product kernel. -/
private theorem psc_infinitePi_joint_bind {ι Step Mark : Type*} [Fintype ι]
    [MeasurableSpace Step] [MeasurableSpace Mark] (μ : ι → Measure Step)
    [∀ i, IsProbabilityMeasure (μ i)] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (κ : Kernel ℝ Mark) [IsMarkovKernel κ]
    (inc : Step → ℝ) (mark : Step → Mark) (hinc : Measurable inc)
    (hmark : Measurable mark)
    (hjoint : ∀ i, (μ i).map (fun p => (inc p, mark p)) =
      (ν i).bind (fun z => (κ z).map (fun a => (z, a)))) :
    (Measure.infinitePi μ).map (fun p =>
      ((fun i => inc (p i)), (fun i => mark (p i)))) =
    (Measure.infinitePi ν).bind (fun d =>
      (Measure.infinitePi fun i => κ (d i)).map (fun a => (d, a))) := by
  classical
  let K : Kernel (ι → ℝ) (ι → Mark) :=
    ⟨fun d : ι → ℝ => Measure.infinitePi fun i => κ (d i),
      psc_measurable_infinitePi_fintype (fun (d : ι → ℝ) (i : ι) => κ (d i)) (fun i =>
        κ.measurable.comp (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i => κ (d i))
    infer_instance⟩
  have hrow : Measurable (fun d => (K d).map (fun a => (d, a))) := by
    apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hE]
    exact Kernel.measurable_kernel_prodMk_left hE
  change (Measure.infinitePi μ).map (fun p =>
    ((fun i => inc (p i)), (fun i => mark (p i)))) =
      (Measure.infinitePi ν).bind (fun d => (K d).map (fun a => (d, a)))
  let D := Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {s : Set ℝ | MeasurableSet s})
  let A := Set.pi Set.univ '' Set.pi Set.univ
    (fun _ : ι => {s : Set Mark | MeasurableSet s})
  let C := Set.image2 (· ×ˢ ·) D A
  have hgen : (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → Mark))) =
      MeasurableSpace.generateFrom C := by
    change _ = MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) D A)
    have hD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace (ι → ℝ)) := by
      dsimp only [D]
      rw [← generateFrom_pi_eq (C := fun _ : ι => {s : Set ℝ | MeasurableSet s})
        (fun _ => isCountablySpanning_measurableSet)]
      congr 1
      funext i
      exact MeasurableSpace.generateFrom_measurableSet
    have hA : MeasurableSpace.generateFrom A = (inferInstance : MeasurableSpace (ι → Mark)) := by
      dsimp only [A]
      rw [← generateFrom_pi_eq (C := fun _ : ι => {s : Set Mark | MeasurableSet s})
        (fun _ => isCountablySpanning_measurableSet)]
      congr 1
      funext i
      exact MeasurableSpace.generateFrom_measurableSet
    exact (generateFrom_eq_prod hD hA
      (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)
      (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)).symm
  apply Measure.ext_of_generateFrom_of_iUnion C (fun _ => Set.univ) hgen
    (isPiSystem_pi.prod isPiSystem_pi) (by ext; simp)
  · intro i
    refine ⟨Set.univ, ?_, Set.univ, ?_, by simp⟩
    · exact ⟨fun _ => Set.univ, by simp, by simp⟩
    · exact ⟨fun _ => Set.univ, by simp, by simp⟩
  · intro i
    simp
  rintro _ ⟨S, ⟨s, hs, rfl⟩, T, ⟨t, ht, rfl⟩, rfl⟩
  have hs' (i : ι) : MeasurableSet (s i) := by
    simpa only [Set.mem_ofPred_eq] using hs i (Set.mem_univ i)
  have ht' (i : ι) : MeasurableSet (t i) := by
    simpa only [Set.mem_ofPred_eq] using ht i (Set.mem_univ i)
  have hS : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs'
  have hT : MeasurableSet (Set.pi Set.univ t) := MeasurableSet.univ_pi ht'
  have hJ : Measurable (fun p : ι → Step =>
      ((fun i => inc (p i)), (fun i => mark (p i)))) :=
    (Measurable.of_eval fun i => hinc.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => hmark.comp (measurable_pi_apply i))
  rw [Measure.map_apply hJ (hS.prod hT)]
  have hpre : (fun p => ((fun i => inc (p i)), (fun i => mark (p i)))) ⁻¹'
      (Set.pi Set.univ s ×ˢ Set.pi Set.univ t) =
      Set.pi Set.univ (fun i => (fun p => (inc p, mark p)) ⁻¹' (s i ×ˢ t i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, forall_and]
  have hbase : (Measure.infinitePi μ)
      (Set.pi Set.univ (fun i => (fun p => (inc p, mark p)) ⁻¹' (s i ×ˢ t i))) =
      ∏ i, μ i ((fun p => (inc p, mark p)) ⁻¹' (s i ×ˢ t i)) := by
    convert Measure.infinitePi_pi μ (fun i _ => (hs' i).prod
      (ht' i) |>.preimage (hinc.prodMk hmark)) using 1; simp
  have hfactor (i : ι) : μ i ((fun p => (inc p, mark p)) ⁻¹' (s i ×ˢ t i)) =
      (ν i).bind (fun z => (κ z).map (fun a => (z, a))) (s i ×ˢ t i) := by
    rw [← Measure.map_apply (hinc.prodMk hmark) ((hs' i).prod (ht' i)), hjoint i]
  rw [hpre, hbase]
  simp_rw [hfactor]
  rw [Measure.bind_apply (hS.prod hT) hrow.aemeasurable]
  have hsection (d : ι → ℝ) : (K d).map (fun a => (d, a))
      (Set.pi Set.univ s ×ˢ Set.pi Set.univ t) =
      (Set.pi Set.univ s).indicator (fun d => ∏ i, κ (d i) (t i)) d := by
    rw [Measure.map_apply measurable_prodMk_left (hS.prod hT)]
    by_cases hd : d ∈ Set.pi Set.univ s
    · have hpre' : Prod.mk d ⁻¹' (Set.pi Set.univ s ×ˢ Set.pi Set.univ t) =
          Set.pi Set.univ t := by ext a; simp [hd]
      have hK : (Measure.infinitePi fun i => κ (d i)) (Set.pi Set.univ t) =
          ∏ i, κ (d i) (t i) := by
        convert Measure.infinitePi_pi (fun i => κ (d i)) (fun i _ => ht' i) using 1; simp
      rw [hpre', show K d = Measure.infinitePi (fun i => κ (d i)) from rfl, hK,
        Set.indicator_of_mem hd]
    · have hpre' : Prod.mk d ⁻¹' (Set.pi Set.univ s ×ˢ Set.pi Set.univ t) = ∅ := by
        ext a; simp [hd]
      rw [hpre', measure_empty, Set.indicator_of_notMem hd]
  simp_rw [hsection]
  let X (i : ι) (d : ι → ℝ) : ℝ≥0∞ := (s i).indicator (fun z => κ z (t i)) (d i)
  have hX (i : ι) : Measurable (X i) :=
    ((κ.measurable_coe (ht' i)).indicator (hs' i)).comp
      (measurable_pi_apply i)
  have hind : iIndepFun X (Measure.infinitePi ν) := by
    exact iIndepFun_infinitePi (fun i =>
      (κ.measurable_coe (ht' i)).indicator (hs' i))
  have hpoint (d : ι → ℝ) : (Set.pi Set.univ s).indicator (fun d => ∏ i, κ (d i) (t i)) d =
      ∏ i, X i d := by
    by_cases hd : d ∈ Set.pi Set.univ s
    · rw [Set.indicator_of_mem hd]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [X, Set.indicator_of_mem (hd i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hd]
      have hnot : ¬ ∀ i, d i ∈ s i := by simpa only [Set.mem_univ_pi] using hd
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      have hzero : X i d = 0 := by simp only [X, Set.indicator_of_notMem hi]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) hzero).symm
  simp_rw [hpoint]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hind hX]
  apply Finset.prod_congr rfl
  intro i hi
  have hint : (∫⁻ d, X i d ∂Measure.infinitePi ν) =
      ∫⁻ z, (s i).indicator (fun z => κ z (t i)) z ∂ν i := by
    calc
      _ = ∫⁻ z, (s i).indicator (fun z => κ z (t i)) z ∂
          (Measure.infinitePi ν).map (fun d => d i) :=
        (lintegral_map ((κ.measurable_coe (ht' i)).indicator (hs' i))
          (measurable_pi_apply i)).symm
      _ = _ := by rw [Measure.infinitePi_map_eval]
  have hrow1 : AEMeasurable (fun z => (κ z).map (fun a => (z, a))) (ν i) := by
    apply Measurable.aemeasurable
    apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hE]
    exact Kernel.measurable_kernel_prodMk_left hE
  rw [hint, Measure.bind_apply ((hs' i).prod (ht' i)) hrow1]
  apply lintegral_congr
  intro z
  rw [Measure.map_apply measurable_prodMk_left ((hs' i).prod (ht' i))]
  by_cases hz : z ∈ s i <;> simp [Set.indicator, hz]

/-! ### Prefixes read from observations -/

private abbrev PscObservation :=
  ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)

private def pscObservedLitter (o : PscObservation) (i : ℕ) : Reproduction :=
  Sum.elim id (fun _ => (0, fun _ => 0)) (o.1 (i + 1) (criticalSpineAddress o.2 i))

private theorem measurable_pscObservedLitter (i : ℕ) :
    Measurable (fun o : PscObservation => pscObservedLitter o i) := by
  have haddr : Measurable (fun o : PscObservation => criticalSpineAddress o.2 i) :=
    (measurable_tscSpineAddress i).comp measurable_snd
  have heval : Measurable (fun o : PscObservation =>
      o.1 (i + 1) (criticalSpineAddress o.2 i)) := by
    exact measurable_from_prod_countable_left (f := fun p :
      ((n : ℕ) → Address → CriticalObservedReproduction) × Address => p.1 (i + 1) p.2)
      (fun u => (measurable_pi_apply u).comp (measurable_pi_apply (i + 1))) |>.comp
        (measurable_fst.prodMk haddr)
  exact (Measurable.sumElim measurable_id measurable_const).comp heval

private def pscObservedPrefix (n : ℕ) (o : PscObservation) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  ((fun i => (pscObservedLitter o i.1).2 (o.2 i.1 - 1)),
   (fun i => (pscObservedLitter o i.1, o.2 i.1)))

private theorem measurable_pscObservedPrefix (n : ℕ) :
    Measurable (pscObservedPrefix n) := by
  have hmark (i : ℕ) : Measurable (fun o : PscObservation =>
      (pscObservedLitter o i, o.2 i)) :=
    (measurable_pscObservedLitter i).prodMk ((measurable_pi_apply i).comp measurable_snd)
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact measurable_tscMarkedIncrement.comp (hmark i.1)
  · exact Measurable.of_eval fun i => hmark i.1

private def pscPrefix (x : ℝ) (n : ℕ) (m : CriticalMarkedField) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  ((fun i : Fin n => criticalMarkedIncrements x m i),
   (fun i : Fin n => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))

private theorem measurable_pscPrefix (x : ℝ) (n : ℕ) : Measurable (pscPrefix x n) := by
  have hmark (i : ℕ) : Measurable (fun m : CriticalMarkedField =>
      (restrictActive (m.1 (criticalSpineAddress m.2 i)), m.2 i)) :=
    (measurable_tsc_restrictActive_address.comp
      (measurable_fst.prodMk ((measurable_tscSpineAddress i).comp measurable_snd))).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact (measurable_tscMarkedPosition x (i.1 + 1)).sub (measurable_tscMarkedPosition x i.1)
  · exact Measurable.of_eval fun i => hmark i.1

private theorem psc_child_bounds_of_present_append {ω : ReproductionField}
    {v : Address} {j : ℕ} (h : Present (tree ω) (v ++ [j])) :
    1 ≤ j ∧ j - 1 < (ω v).1 := by
  induction v generalizing ω with
  | nil =>
      have hj : 1 ≤ j ∧ j ≤ (ω []).1 := by
        simpa [Present, degree_tree] using h
      exact ⟨hj.1, by omega⟩
  | cons i v ih =>
      have hchild : Present (child (tree ω) i) (v ++ [j]) := h.2.2
      rw [child_tree_eq ω ⟨h.1, h.2.1⟩] at hchild
      exact ih hchild

private theorem pscObservedPrefix_of_ray {n : ℕ} {m : CriticalMarkedField}
    (hm : criticalIsMarkedRay m) (x : ℝ) :
    pscObservedPrefix n (criticalMarkedObservation m) = pscPrefix x n m := by
  have hlitter (i : ℕ) : pscObservedLitter (criticalMarkedObservation m) i =
      restrictActive (m.1 (criticalSpineAddress m.2 i)) := by
    unfold pscObservedLitter criticalMarkedObservation criticalGenerationRestriction
    change Sum.elim id (fun _ => (0, fun _ => 0))
      (if Present (tree m.1) (criticalSpineAddress m.2 i) ∧
        (criticalSpineAddress m.2 i).length < i + 1 then
          Sum.inl (restrictActive (m.1 (criticalSpineAddress m.2 i))) else Sum.inr ()) = _
    rw [ite_eq_left ⟨hm i, by simp⟩]
    rfl
  have hinc (i : ℕ) : criticalMarkedIncrements x m i =
      (m.1 (criticalSpineAddress m.2 i)).2 (m.2 i - 1) := by
    unfold criticalMarkedIncrements criticalMarkedPosition
    rw [criticalSpineAddress_succ, tsc_position_append_singleton]
    ring
  apply Prod.ext
  · dsimp only [pscObservedPrefix, pscPrefix]
    funext i
    rw [hlitter i.1, restrictActive_displacement]
    have hb := psc_child_bounds_of_present_append (by
      simpa only [criticalSpineAddress_succ] using hm (i.1 + 1))
    change (if m.2 i.1 - 1 < (m.1 (criticalSpineAddress m.2 i.1)).1 then
      (m.1 (criticalSpineAddress m.2 i.1)).2 (m.2 i.1 - 1) else 0) = _
    rw [ite_eq_left hb.2, hinc i.1]
  · dsimp only [pscObservedPrefix, pscPrefix]
    funext i
    exact Prod.ext (hlitter i.1) rfl

private theorem psc_map_prefix_of_observation {x : ℝ} {Q P : Measure CriticalMarkedField}
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation)
    (hQ : ∀ᵐ m ∂Q, criticalIsMarkedRay m) (hP : ∀ᵐ m ∂P, criticalIsMarkedRay m) (n : ℕ) :
    Q.map (pscPrefix x n) = P.map (pscPrefix x n) := by
  have hQeq : pscPrefix x n =ᵐ[Q] pscObservedPrefix n ∘ criticalMarkedObservation :=
    hQ.mono fun m hm => (pscObservedPrefix_of_ray hm x).symm
  have hPeq : pscPrefix x n =ᵐ[P] pscObservedPrefix n ∘ criticalMarkedObservation :=
    hP.mono fun m hm => (pscObservedPrefix_of_ray hm x).symm
  calc
    Q.map (pscPrefix x n) = Q.map (pscObservedPrefix n ∘ criticalMarkedObservation) :=
      Measure.map_congr hQeq
    _ = (Q.map criticalMarkedObservation).map (pscObservedPrefix n) :=
      (Measure.map_map (measurable_pscObservedPrefix n)
        measurable_criticalMarkedObservation).symm
    _ = (P.map criticalMarkedObservation).map (pscObservedPrefix n) := by rw [hobs]
    _ = P.map (pscObservedPrefix n ∘ criticalMarkedObservation) :=
      Measure.map_map (measurable_pscObservedPrefix n) measurable_criticalMarkedObservation
    _ = P.map (pscPrefix x n) := (Measure.map_congr hPeq).symm

/-! ### The step factorization -/

private def pscStepJoint (p : TscMarkedStep) : ℝ × (Reproduction × ℕ) :=
  (tscMarkedIncrement p, (restrictActive p.1, p.2))

private theorem measurable_pscStepJoint : Measurable pscStepJoint :=
  measurable_tscMarkedIncrement.prodMk
    (measurable_restrictActive.comp measurable_fst |>.prodMk measurable_snd)

private theorem psc_tiltedLaw_rootJoint (hI : exponentialIntensity R ρ = 1) :
    (tscTiltedLaw R ρ hI).map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      (tscMarkedStepLaw R ρ).map pscStepJoint := by
  let _ := tscMarkedStepLaw_probability hI
  have hroot : Measurable (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) :=
    (measurable_tscMarkedPosition 0 1).prodMk
      ((measurable_restrictActive.comp ((measurable_pi_apply []).comp measurable_fst)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd))
  unfold tscTiltedLaw
  rw [Measure.map_map hroot measurable_tscAssemble]
  have hcomp : (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) ∘
      tscAssemble = pscStepJoint ∘ (fun z => z.1 0) := by
    funext z
    apply Prod.ext
    · change position 0 (tscSpinalField z.1 z.2)
        (criticalSpineAddress (fun k => (z.1 k).2) 1) = tscMarkedIncrement (z.1 0)
      rw [tsc_position_spine]
      simp [walkPositions_succ]
    · simp [criticalRootLitterMark, pscStepJoint, tscAssemble, tscSpinalField,
        criticalSpineAddress]
  rw [hcomp, ← Measure.map_map measurable_pscStepJoint
    ((measurable_pi_apply 0).comp measurable_fst)]
  congr 1
  rw [show (fun z : (ℕ → TscMarkedStep) × ReproductionField => z.1 0) =
      (fun f : ℕ → TscMarkedStep => f 0) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply 0) measurable_fst, measurePreserving_fst.map_eq,
    Measure.infinitePi_map_eval]

/-- The tilted marked step law factors through the selected-increment sibling kernel. -/
private theorem psc_stepLaw_jointLaw (hI : exponentialIntensity R ρ = 1) :
    (tscMarkedStepLaw R ρ).map pscStepJoint = (tiltedStepLaw R ρ).bind (fun z =>
      (selectedIncrementSiblingKernel R ρ hI z).map (fun mark => (z, mark))) := by
  let _ : IsProbabilityMeasure (tscTiltedLaw R ρ hI) := tscTiltedLaw_probability hI
  have hobs : (tiltedMarkedFieldLaw R ρ hI 0).map criticalMarkedObservation =
      (tscTiltedLaw R ρ hI).map criticalMarkedObservation :=
    tsc_tiltedLaw_observation_eq hI 0 _ (tiltedMarkedFieldLaw_generation_spine_selection R ρ hI 0)
  have hprefix := psc_map_prefix_of_observation (x := 0) hobs (ae_tiltedMarkedRay R ρ hI 0)
    (ae_tscTiltedLaw_ray hI) 1
  let e : (Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ) → ℝ × (Reproduction × ℕ) :=
    fun p => (p.1 0, p.2 0)
  have he : Measurable e := ((measurable_pi_apply 0).comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)
  have hmaps := congrArg (fun μ : Measure ((Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ)) =>
    μ.map e) hprefix
  rw [Measure.map_map he (measurable_pscPrefix 0 1),
    Measure.map_map he (measurable_pscPrefix 0 1)] at hmaps
  have hleft : (fun m : CriticalMarkedField =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      e ∘ pscPrefix 0 1 := by
    funext m
    apply Prod.ext
    · change criticalMarkedPosition 0 m 1 = criticalMarkedIncrements 0 m 0
      unfold criticalMarkedIncrements criticalMarkedPosition
      rw [criticalSpineAddress_succ, tsc_position_append_singleton]
      simp [criticalSpineAddress, position_nil]
    · rfl
  rw [← hleft, psc_tiltedLaw_rootJoint hI] at hmaps
  exact hmaps.symm.trans (selectedIncrementSiblingKernel_jointLaw R ρ hI)

/-! ### Densities preserve the factorization -/

private theorem psc_bind_map_pair {D A : Type*} [MeasurableSpace D]
    [MeasurableSpace A] (μ : Measure D) [SFinite μ] (K : Kernel D A) [IsMarkovKernel K] :
    μ.bind (fun d => (K d).map (fun a => (d, a))) = μ ⊗ₘ K := by
  ext E hE
  have hrow : AEMeasurable (fun d => (K d).map (fun a => (d, a))) μ := by
    apply Measurable.aemeasurable
    apply Measure.measurable_of_measurable_coe _ fun F hF => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hF]
    exact Kernel.measurable_kernel_prodMk_left hF
  rw [Measure.bind_apply hE hrow, Measure.compProd_apply hE]
  exact lintegral_congr fun d => Measure.map_apply measurable_prodMk_left hE

private theorem psc_joint_bind_withDensity {E D A : Type*} [MeasurableSpace E]
    [MeasurableSpace D] [MeasurableSpace A] (B : Measure E) [SFinite B]
    (K : Kernel D A) [IsMarkovKernel K] (F : E → D) (hF : Measurable F)
    (J : E → D × A) (hJ : Measurable J) (hFJ : ∀ e, (J e).1 = F e)
    (W : D → ℝ≥0∞) (hW : Measurable W)
    (hbase : B.map J = (B.map F).bind (fun d => (K d).map (fun a => (d, a)))) :
    (B.withDensity (W ∘ F)).map J =
      ((B.withDensity (W ∘ F)).map F).bind (fun d => (K d).map (fun a => (d, a))) := by
  have hmap : (B.withDensity (W ∘ F)).map F = (B.map F).withDensity W :=
    psc_map_withDensity_comp B hF hW
  have hleft : (B.withDensity (W ∘ F)).map J =
      (B.map J).withDensity (fun p => W p.1) := by
    have hcomp : W ∘ F = (fun p : D × A => W p.1) ∘ J := by
      funext e
      simp [hFJ e]
    rw [hcomp]
    exact psc_map_withDensity_comp B hJ (hW.comp measurable_fst)
  rw [hmap, hleft, hbase, psc_bind_map_pair, psc_bind_map_pair,
    Measure.withDensity_compProd hW]

private def pscHistoryJoint (n : ℕ) (η : Finset.Iic n → TscMarkedStep) :
    ((Finset.Iic n → ℝ) × (Finset.Iic n → Reproduction × ℕ)) :=
  ((fun i => tscMarkedIncrement (η i)), (fun i => (restrictActive (η i).1, (η i).2)))

private theorem measurable_pscHistoryJoint (n : ℕ) : Measurable (pscHistoryJoint n) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => measurable_tscMarkedIncrement.comp (measurable_pi_apply i)
  · exact Measurable.of_eval fun i =>
      (measurable_restrictActive.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
        (measurable_snd.comp (measurable_pi_apply i))

private theorem psc_measurable_kernelRow {ι : Type*} [Fintype ι]
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ] :
    Measurable (fun d : ι → ℝ =>
      (Measure.infinitePi fun i : ι => κ (d i)).map (fun a => (d, a))) := by
  let K : Kernel (ι → ℝ) (ι → Reproduction × ℕ) :=
    ⟨fun d : ι → ℝ => Measure.infinitePi fun i => κ (d i),
      psc_measurable_infinitePi_fintype (fun (d : ι → ℝ) i => κ (d i)) (fun i =>
        κ.measurable.comp (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i => κ (d i))
    infer_instance⟩
  change Measurable (fun d => (K d).map (fun a => (d, a)))
  apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact Kernel.measurable_kernel_prodMk_left hE

private theorem psc_sequence_historyJoint (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : (tscMarkedStepLaw R ρ).map pscStepJoint =
      (tiltedStepLaw R ρ).bind (fun z => (κ z).map (fun mark => (z, mark)))) :
    ((pscSequenceLaw (pscMarkedData R ρ hI h hh) x).map (frestrictLe n)).map
        (pscHistoryJoint n) =
      (((pscSequenceLaw (pscMarkedData R ρ hI h hh) x).map (frestrictLe n)).map
        (fun η i => tscMarkedIncrement (η i))).bind (fun d =>
          (Measure.infinitePi fun i : Finset.Iic n => κ (d i)).map (fun a => (d, a))) := by
  let D := pscMarkedData R ρ hI h hh
  let _ := tscMarkedStepLaw_probability hI
  let _ : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
    isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
  let _ : IsProbabilityMeasure D.ν := D.prob
  let B := Measure.infinitePi fun _ : Finset.Iic n => D.ν
  have hB : (Measure.infinitePi fun _ : ℕ => D.ν).map (frestrictLe n) = B := by
    rw [show frestrictLe n = (Finset.Iic n).restrict from rfl,
      Measure.infinitePi_map_restrict, ← Measure.infinitePi_eq_pi]
  have hbase := psc_infinitePi_joint_bind
    (μ := fun _ : Finset.Iic n => tscMarkedStepLaw R ρ)
    (ν := fun _ : Finset.Iic n => tiltedStepLaw R ρ)
    κ tscMarkedIncrement (fun p => (restrictActive p.1, p.2)) measurable_tscMarkedIncrement
    (measurable_restrictActive.comp measurable_fst |>.prodMk measurable_snd)
    (fun _ => hstep)
  let K : Kernel (Finset.Iic n → ℝ) (Finset.Iic n → Reproduction × ℕ) :=
    ⟨fun d : Finset.Iic n → ℝ => Measure.infinitePi fun i => κ (d i),
      psc_measurable_infinitePi_fintype (fun (d : Finset.Iic n → ℝ) i => κ (d i)) (fun i =>
        κ.measurable.comp (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i => κ (d i))
    infer_instance⟩
  let F : (Finset.Iic n → TscMarkedStep) → (Finset.Iic n → ℝ) :=
    fun η i => tscMarkedIncrement (η i)
  have hF : Measurable F :=
    Measurable.of_eval fun i => measurable_tscMarkedIncrement.comp (measurable_pi_apply i)
  have hD : B.map F = Measure.infinitePi fun _ : Finset.Iic n => tiltedStepLaw R ρ := by
    dsimp [B, F]
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_tscMarkedIncrement)]
    congr 1
    funext i
    exact tscMarkedStepLaw_map_increment hI
  have hbase' : B.map (pscHistoryJoint n) =
      (B.map F).bind (fun d => (K d).map (fun a => (d, a))) := by
    rw [hD]
    exact hbase
  have hw : pscHistoryWeight D x n = pscIncrementWeight h x n ∘ F := by
    funext η
    rfl
  rw [psc_prefix_density D hx n, hB, hw]
  exact psc_joint_bind_withDensity B K F hF (pscHistoryJoint n) (measurable_pscHistoryJoint n)
    (fun _ => rfl) (pscIncrementWeight h x n) (measurable_pscIncrementWeight hh.1 x n) hbase'

private def pscSequenceIncrements (n : ℕ) (ξ : ℕ → TscMarkedStep) : Fin n → ℝ :=
  fun i => tscMarkedIncrement (ξ i.1)

private def pscSequenceJoint (n : ℕ) (ξ : ℕ → TscMarkedStep) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  (pscSequenceIncrements n ξ, (fun i => (restrictActive (ξ i.1).1, (ξ i.1).2)))

private theorem measurable_pscSequenceIncrements (n : ℕ) :
    Measurable (pscSequenceIncrements n) :=
  Measurable.of_eval fun i => measurable_tscMarkedIncrement.comp (measurable_pi_apply i.1)

private theorem measurable_pscSequenceJoint (n : ℕ) : Measurable (pscSequenceJoint n) := by
  apply Measurable.prodMk (measurable_pscSequenceIncrements n)
  exact Measurable.of_eval fun i =>
    (measurable_restrictActive.comp (measurable_fst.comp (measurable_pi_apply i.1))).prodMk
      (measurable_snd.comp (measurable_pi_apply i.1))

private theorem psc_sequence_prefixJoint (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : (tscMarkedStepLaw R ρ).map pscStepJoint =
      (tiltedStepLaw R ρ).bind (fun z => (κ z).map (fun mark => (z, mark)))) :
    (pscSequenceLaw (pscMarkedData R ρ hI h hh) x).map (pscSequenceJoint n) =
      ((pscSequenceLaw (pscMarkedData R ρ hI h hh) x).map (pscSequenceIncrements n)).bind
        (fun d => (Measure.infinitePi fun i : Fin n => κ (d i)).map (fun a => (d, a))) := by
  let P := pscSequenceLaw (pscMarkedData R ρ hI h hh) x
  cases n with
  | zero =>
      let _ : IsProbabilityMeasure P := pscSequenceLaw_probability _ x
      let d0 : Fin 0 → ℝ := fun i => Fin.elim0 i
      let a0 : Fin 0 → Reproduction × ℕ := fun i => Fin.elim0 i
      have hJ : pscSequenceJoint 0 = fun _ => (d0, a0) := by
        funext ξ
        apply Prod.ext <;> funext i <;> exact Fin.elim0 i
      have hD : pscSequenceIncrements 0 = fun _ => d0 := by
        funext ξ i
        exact Fin.elim0 i
      rw [hJ, hD]
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [Measure.dirac_bind (psc_measurable_kernelRow κ)]
      rw [show (fun a : Fin 0 → Reproduction × ℕ => (d0, a)) = fun _ => (d0, a0) by
        funext a
        rw [Subsingleton.elim a a0]]
      rw [Measure.map_const, measure_univ, one_smul]
  | succ n =>
      let e : Fin (n + 1) ≃ Finset.Iic n :=
        { toFun := fun i => ⟨i.1, Finset.mem_Iic.mpr (by have hi := i.isLt; omega)⟩
          invFun := fun i => ⟨i.1, by
            have hi := Finset.mem_Iic.mp i.property
            omega⟩
          left_inv := fun i => rfl
          right_inv := fun i => rfl }
      let ED := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) e.symm
      let EA := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => Reproduction × ℕ) e.symm
      let E := ED.prodCongr EA
      have hrow (d : Finset.Iic n → ℝ) :
          ((Measure.infinitePi fun i : Finset.Iic n => κ (d i)).map (fun a => (d, a))).map E =
          (Measure.infinitePi fun i : Fin (n + 1) => κ ((ED d) i)).map
          (fun a => (ED d, a)) := by
        have hpair : Measurable (fun a : Finset.Iic n → Reproduction × ℕ => (d, a)) :=
          measurable_prodMk_left
        have hfun : E ∘ (fun a : Finset.Iic n → Reproduction × ℕ => (d, a)) =
            (fun a : Fin (n + 1) → Reproduction × ℕ => (ED d, a)) ∘ EA := rfl
        have hpairFin : Measurable (fun a : Fin (n + 1) → Reproduction × ℕ => (ED d, a)) :=
          measurable_prodMk_left
        rw [Measure.map_map E.measurable hpair, hfun, ← Measure.map_map hpairFin EA.measurable]
        congr 1
        have hED (i : Fin (n + 1)) : ED d i = d (e i) := by
          have heval := MeasurableEquiv.piCongrLeft_apply_apply
            (β := fun _ : Fin (n + 1) => ℝ) e.symm d (e i)
          simpa only [ED, Equiv.symm_apply_apply] using heval
        simpa only [hED, Equiv.apply_symm_apply] using
          Measure.infinitePi_map_piCongrLeft (fun i : Fin (n + 1) => κ (d (e i))) e.symm
      have hleft : pscSequenceJoint (n + 1) = E ∘ pscHistoryJoint n ∘ frestrictLe n := by
        funext ξ
        apply Prod.ext <;> rfl
      have hright : pscSequenceIncrements (n + 1) =
          ED ∘ (fun η : Finset.Iic n → TscMarkedStep => fun i => tscMarkedIncrement (η i)) ∘
            frestrictLe n := by
        funext ξ
        rfl
      have hF : Measurable (fun η : Finset.Iic n → TscMarkedStep =>
          fun i => tscMarkedIncrement (η i)) :=
        Measurable.of_eval fun i => measurable_tscMarkedIncrement.comp (measurable_pi_apply i)
      have hJmap : P.map (pscSequenceJoint (n + 1)) =
          ((P.map (frestrictLe n)).map (pscHistoryJoint n)).map E := by
        calc
          _ = P.map (E ∘ pscHistoryJoint n ∘ frestrictLe n) := by rw [hleft]
          _ = (P.map (frestrictLe n)).map (E ∘ pscHistoryJoint n) :=
            (Measure.map_map (E.measurable.comp (measurable_pscHistoryJoint n))
              (measurable_frestrictLe n)).symm
          _ = _ := (Measure.map_map E.measurable (measurable_pscHistoryJoint n)).symm
      have hDmap : ((P.map (frestrictLe n)).map
          (fun η : Finset.Iic n → TscMarkedStep => fun i => tscMarkedIncrement (η i))).map ED =
          P.map (pscSequenceIncrements (n + 1)) := by
        calc
          _ = (P.map (frestrictLe n)).map
              (ED ∘ (fun η : Finset.Iic n → TscMarkedStep =>
                fun i => tscMarkedIncrement (η i))) :=
            Measure.map_map ED.measurable hF
          _ = P.map (ED ∘ (fun η : Finset.Iic n → TscMarkedStep =>
                fun i => tscMarkedIncrement (η i)) ∘ frestrictLe n) :=
            Measure.map_map (ED.measurable.comp hF) (measurable_frestrictLe n)
          _ = _ := by rw [hright]
      calc
        P.map (pscSequenceJoint (n + 1)) =
            ((P.map (frestrictLe n)).map (pscHistoryJoint n)).map E := hJmap
        _ = _ := by rw [psc_sequence_historyJoint hI hh hx n κ hstep]
        _ = _ := Measure.map_bind (psc_measurable_kernelRow κ).aemeasurable
          E.measurable.aemeasurable
        _ = _ := Measure.bind_congr_right (Eventually.of_forall hrow)
        _ = _ := (Measure.bind_map ED.measurable.aemeasurable
          (psc_measurable_kernelRow κ).aemeasurable).symm
        _ = _ := by rw [hDmap]

private theorem psc_assembled_prefixJoint (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : (tscMarkedStepLaw R ρ).map pscStepJoint =
      (tiltedStepLaw R ρ).bind (fun z => (κ z).map (fun mark => (z, mark)))) :
    (pscAssembledLaw R ρ hI h hh x).map (pscPrefix x n) =
      ((pscAssembledLaw R ρ hI h hh x).map (fun m : CriticalMarkedField =>
        fun i : Fin n => criticalMarkedIncrements x m i)).bind (fun d =>
          (Measure.infinitePi fun i : Fin n => κ (d i)).map (fun a => (d, a))) := by
  let _ := pscSequenceLaw_probability (pscMarkedData R ρ hI h hh) x
  have hJ : pscPrefix x n ∘ tscAssemble = pscSequenceJoint n ∘ Prod.fst := by
    funext z
    apply Prod.ext
    · funext i
      change position x (tscSpinalField z.1 z.2)
        (criticalSpineAddress (fun k => (z.1 k).2) (i.1 + 1)) -
        position x (tscSpinalField z.1 z.2)
          (criticalSpineAddress (fun k => (z.1 k).2) i.1) = tscMarkedIncrement (z.1 i.1)
      rw [tsc_position_spine, tsc_position_spine, walkPositions_succ]
      ring
    · funext i
      simp [pscPrefix, pscSequenceJoint, tscAssemble, tscSpinalField]
  have hD : (fun m => fun i : Fin n => criticalMarkedIncrements x m i) ∘ tscAssemble =
      pscSequenceIncrements n ∘ Prod.fst := by
    funext z i
    exact congrFun (congrArg Prod.fst (congrFun hJ z)) i
  have hDmeas : Measurable (fun m : CriticalMarkedField =>
      fun i : Fin n => criticalMarkedIncrements x m i) :=
    Measurable.of_eval fun i => (measurable_tscMarkedPosition x (i.1 + 1)).sub
      (measurable_tscMarkedPosition x i.1)
  unfold pscAssembledLaw
  rw [Measure.map_map (measurable_pscPrefix x n) measurable_tscAssemble,
    Measure.map_map hDmeas measurable_tscAssemble,
    hJ, hD, ← Measure.map_map (measurable_pscSequenceJoint n) measurable_fst,
    ← Measure.map_map (measurable_pscSequenceIncrements n) measurable_fst,
    measurePreserving_fst.map_eq, psc_sequence_prefixJoint hI hh hx n κ hstep]

/-- Positive finite prefixes factor through the selected-increment sibling kernel. -/
private theorem psc_prefix_jointLaw (hI : exponentialIntensity R ρ = 1) {h : ℝ → ℝ}
    (hh : IsKilledHarmonic (tiltedStepLaw R ρ) h) {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (Q : Measure CriticalMarkedField)
    (hobs : Q.map criticalMarkedObservation =
      (pscAssembledLaw R ρ hI h hh x).map criticalMarkedObservation)
    (hQ : ∀ᵐ m ∂Q, criticalIsMarkedRay m) :
    Q.map (fun m => ((fun i : Fin n => criticalMarkedIncrements x m i),
       (fun i : Fin n => (restrictActive (m.1 (criticalSpineAddress m.2 i.1)), m.2 i.1)))) =
      (Q.map (fun m => fun i : Fin n => criticalMarkedIncrements x m i)).bind (fun d =>
        (Measure.infinitePi fun i : Fin n =>
          selectedIncrementSiblingKernel R ρ hI (d i)).map (fun a => (d, a))) := by
  let _ := selectedIncrementSiblingKernel_isMarkov R ρ hI
  let _ := pscAssembledLaw_probability hI hh x
  have hraw : ∀ᵐ m ∂pscAssembledLaw R ρ hI h hh x, criticalIsMarkedRay m :=
    (ae_pscAssembledLaw_ray hI hh hx).mono fun _ hm => hm.1
  have hprefix := psc_map_prefix_of_observation (x := x) hobs hQ hraw n
  have hD := congrArg (fun μ : Measure ((Fin n → ℝ) × (Fin n → Reproduction × ℕ)) =>
    μ.map Prod.fst) hprefix
  rw [Measure.map_map measurable_fst (measurable_pscPrefix x n),
    Measure.map_map measurable_fst (measurable_pscPrefix x n)] at hD
  change Q.map (fun m : CriticalMarkedField =>
    fun i : Fin n => criticalMarkedIncrements x m i) =
      (pscAssembledLaw R ρ hI h hh x).map (fun m : CriticalMarkedField =>
        fun i : Fin n => criticalMarkedIncrements x m i) at hD
  change Q.map (pscPrefix x n) = _
  rw [hprefix, hD, psc_assembled_prefixJoint hI hh hx n _ (psc_stepLaw_jointLaw hI)]

end BGW.BranchingRandomWalk
