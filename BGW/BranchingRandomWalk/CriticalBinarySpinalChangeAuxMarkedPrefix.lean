/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.BranchingRandomWalk.CriticalProgenyMoments
public import BGW.BranchingRandomWalk.CriticalBinaryField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.ProductMeasure
import BGW.BranchingRandomWalk.CriticalUndershoot
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxMeasurable
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProduct
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStopped
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxGeneration
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExistence
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxExitSelection
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveWalk
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExit
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveTransition
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxPositiveExistence
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxStoppedProofs
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxHarmonic
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxManyToOne
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxObservation
/-!
# Critical binary marked finite prefixes

Private supplier proofs for the selected-increment sibling kernel and the positive marked
finite-prefix joint law. The public interface is assembled in `CriticalBinarySpinalChange`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private abbrev MarkedPrefixField := ReproductionField × (ℕ → ℕ)

private abbrev MarkedPrefixObservedReproduction := Reproduction ⊕ Unit

private def markedPrefix_generationRestriction (n : ℕ) (ω : ReproductionField) :
    Address → MarkedPrefixObservedReproduction :=
  fun u => if Present (tree ω) u ∧ u.length < n then
    Sum.inl (restrictActive (ω u)) else Sum.inr ()

private def markedPrefix_markedObservation (m : MarkedPrefixField) :
    ((n : ℕ) → Address → MarkedPrefixObservedReproduction) × (ℕ → ℕ) :=
  (fun n => markedPrefix_generationRestriction n m.1, m.2)

private def markedPrefix_spineAddress (spine : ℕ → ℕ) : ℕ → Address
  | 0 => []
  | n + 1 => markedPrefix_spineAddress spine n ++ [spine n]

private theorem markedPrefix_spineAddress_succ (spine : ℕ → ℕ) (n : ℕ) :
    markedPrefix_spineAddress spine (n + 1) = markedPrefix_spineAddress spine n ++ [spine n] := rfl

@[simp] private theorem markedPrefix_length_spineAddress (spine : ℕ → ℕ) (n : ℕ) :
    (markedPrefix_spineAddress spine n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [markedPrefix_spineAddress, ih]

private def markedPrefix_markedPosition (x : ℝ) (m : MarkedPrefixField) (n : ℕ) : ℝ :=
  position x m.1 (markedPrefix_spineAddress m.2 n)

private def markedPrefix_markedIncrements (x : ℝ) (m : MarkedPrefixField) (n : ℕ) : ℝ :=
  markedPrefix_markedPosition x m (n + 1) - markedPrefix_markedPosition x m n

private def markedPrefix_isMarkedRay (m : MarkedPrefixField) : Prop :=
  ∀ n : ℕ, Present (tree m.1) (markedPrefix_spineAddress m.2 n)

private theorem measurable_markedPrefix_markedObservation :
    Measurable markedPrefix_markedObservation := by
  exact (Measurable.of_eval fun n => (binarySpinal_measurable_criticalGenerationRestriction n).comp
    measurable_fst).prodMk measurable_snd

/-- Private staged copy of the first selected displacement under the tilted marked law. -/
private def markedPrefix_criticalRootMarkedDisplacement (m : MarkedPrefixField) : ℝ :=
  markedPrefix_markedPosition 0 m 1

/-- Private staged copy of the root litter and selected child under the tilted marked law. -/
private def markedPrefix_criticalRootLitterMark (m : MarkedPrefixField) :
    Reproduction × ℕ :=
  (restrictActive (m.1 []), m.2 0)

private theorem markedPrefix_measurable_markedPosition (x : ℝ) (n : ℕ) :
    Measurable (fun m : MarkedPrefixField => markedPrefix_markedPosition x m n) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  simpa only [markedPrefix_markedPosition, binarySpinal_criticalMarkedPosition, hs] using
    binarySpinal_measurable_markedPosition x n

private theorem markedPrefix_measurable_infinitePi {α ι X : Type*} [Fintype ι]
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
private theorem markedPrefix_infinitePi_joint_bind {ι Step Mark : Type*} [Fintype ι]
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
      markedPrefix_measurable_infinitePi (fun (d : ι → ℝ) (i : ι) => κ (d i)) (fun i =>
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

private local instance markedPrefixAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance markedPrefixAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private abbrev MarkedPrefixObservation :=
  ((n : ℕ) → Address → MarkedPrefixObservedReproduction) × (ℕ → ℕ)

private def markedPrefix_observedLitter (o : MarkedPrefixObservation) (i : ℕ) : Reproduction :=
  Sum.elim id (fun _ => (0, fun _ => 0))
    (o.1 (i + 1) (markedPrefix_spineAddress o.2 i))

private theorem markedPrefix_measurable_spineAddress (i : ℕ) :
    Measurable (fun spine : ℕ → ℕ => markedPrefix_spineAddress spine i) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  simpa only [hs] using binarySpinal_measurable_criticalSpineAddress i

private theorem markedPrefix_measurable_observedLitter (i : ℕ) :
    Measurable (fun o : MarkedPrefixObservation => markedPrefix_observedLitter o i) := by
  have haddr : Measurable (fun o : MarkedPrefixObservation => markedPrefix_spineAddress o.2 i) :=
    (markedPrefix_measurable_spineAddress i).comp measurable_snd
  have heval : Measurable (fun o : MarkedPrefixObservation =>
      o.1 (i + 1) (markedPrefix_spineAddress o.2 i)) := by
    exact measurable_from_prod_countable_left (f := fun p :
      ((n : ℕ) → Address → MarkedPrefixObservedReproduction) × Address => p.1 (i + 1) p.2)
      (fun u => (measurable_pi_apply u).comp (measurable_pi_apply (i + 1))) |>.comp
        (measurable_fst.prodMk haddr)
  exact (Measurable.sumElim measurable_id measurable_const).comp heval

private def markedPrefix_observedPrefix (n : ℕ) (o : MarkedPrefixObservation) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  ((fun i => (markedPrefix_observedLitter o i.1).2 (o.2 i.1 - 1)),
   (fun i => (markedPrefix_observedLitter o i.1, o.2 i.1)))

private theorem markedPrefix_measurable_observedPrefix (n : ℕ) :
    Measurable (markedPrefix_observedPrefix n) := by
  have hmark (i : ℕ) : Measurable (fun o : MarkedPrefixObservation =>
      (markedPrefix_observedLitter o i, o.2 i)) :=
    (markedPrefix_measurable_observedLitter i).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact measurable_binarySpinalMarkedIncrement.comp (hmark i.1)
  · exact Measurable.of_eval fun i => hmark i.1

private def markedPrefix (x : ℝ) (n : ℕ) (m : MarkedPrefixField) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  ((fun i : Fin n => markedPrefix_markedIncrements x m i),
   (fun i : Fin n => (restrictActive (m.1 (markedPrefix_spineAddress m.2 i.1)), m.2 i.1)))

private theorem measurable_markedPrefix (x : ℝ) (n : ℕ) :
    Measurable (markedPrefix x n) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hmark (i : ℕ) : Measurable (fun m : MarkedPrefixField =>
      (restrictActive (m.1 (markedPrefix_spineAddress m.2 i)), m.2 i)) := by
    apply Measurable.prodMk
    · simpa only [hs] using binarySpinal_measurable_restrictActive_spine i
    · exact (measurable_pi_apply i).comp measurable_snd
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro i
    exact (markedPrefix_measurable_markedPosition x (i.1 + 1)).sub
      (markedPrefix_measurable_markedPosition x i.1)
  · exact Measurable.of_eval fun i => hmark i.1

private theorem markedPrefix_child_bounds_of_present_append {ω : ReproductionField}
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

private theorem markedPrefix_observedPrefix_of_ray {n : ℕ} {m : MarkedPrefixField}
    (hm : markedPrefix_isMarkedRay m) (x : ℝ) :
    markedPrefix_observedPrefix n (markedPrefix_markedObservation m) = markedPrefix x n m := by
  have hlitter (i : ℕ) : markedPrefix_observedLitter (markedPrefix_markedObservation m) i =
      restrictActive (m.1 (markedPrefix_spineAddress m.2 i)) := by
    unfold markedPrefix_observedLitter markedPrefix_markedObservation markedPrefix_generationRestriction
    change Sum.elim id (fun _ => (0, fun _ => 0))
      (if Present (tree m.1) (markedPrefix_spineAddress m.2 i) ∧
        (markedPrefix_spineAddress m.2 i).length < i + 1 then
          Sum.inl (restrictActive (m.1 (markedPrefix_spineAddress m.2 i))) else Sum.inr ()) = _
    rw [ite_eq_left ⟨hm i, by simp⟩]
    rfl
  have hinc (i : ℕ) : markedPrefix_markedIncrements x m i =
      (m.1 (markedPrefix_spineAddress m.2 i)).2 (m.2 i - 1) := by
    unfold markedPrefix_markedIncrements markedPrefix_markedPosition
    rw [markedPrefix_spineAddress_succ, binarySpinal_position_append_singleton]
    ring
  apply Prod.ext
  · dsimp only [markedPrefix_observedPrefix, markedPrefix]
    funext i
    rw [hlitter i.1, restrictActive_displacement]
    have hb := markedPrefix_child_bounds_of_present_append (by
      simpa only [markedPrefix_spineAddress_succ] using hm (i.1 + 1))
    change (if m.2 i.1 - 1 < (m.1 (markedPrefix_spineAddress m.2 i.1)).1 then
      (m.1 (markedPrefix_spineAddress m.2 i.1)).2 (m.2 i.1 - 1) else 0) = _
    rw [ite_eq_left hb.2, hinc i.1]
  · dsimp only [markedPrefix_observedPrefix, markedPrefix]
    funext i
    exact Prod.ext (hlitter i.1) rfl

private theorem markedPrefix_map_prefix_of_observation {x : ℝ}
    {Q R : Measure MarkedPrefixField}
    (hobs : Q.map markedPrefix_markedObservation = R.map markedPrefix_markedObservation)
    (hQ : ∀ᵐ m ∂Q, markedPrefix_isMarkedRay m)
    (hR : ∀ᵐ m ∂R, markedPrefix_isMarkedRay m) (n : ℕ) :
    Q.map (markedPrefix x n) = R.map (markedPrefix x n) := by
  have hQeq : markedPrefix x n =ᵐ[Q]
      markedPrefix_observedPrefix n ∘ markedPrefix_markedObservation :=
    hQ.mono fun m hm => (markedPrefix_observedPrefix_of_ray hm x).symm
  have hReq : markedPrefix x n =ᵐ[R]
      markedPrefix_observedPrefix n ∘ markedPrefix_markedObservation :=
    hR.mono fun m hm => (markedPrefix_observedPrefix_of_ray hm x).symm
  calc
    Q.map (markedPrefix x n) =
        Q.map (markedPrefix_observedPrefix n ∘ markedPrefix_markedObservation) :=
      Measure.map_congr hQeq
    _ = (Q.map markedPrefix_markedObservation).map (markedPrefix_observedPrefix n) :=
      (Measure.map_map (markedPrefix_measurable_observedPrefix n)
        measurable_markedPrefix_markedObservation).symm
    _ = (R.map markedPrefix_markedObservation).map (markedPrefix_observedPrefix n) := by rw [hobs]
    _ = R.map (markedPrefix_observedPrefix n ∘ markedPrefix_markedObservation) :=
      Measure.map_map (markedPrefix_measurable_observedPrefix n) measurable_markedPrefix_markedObservation
    _ = R.map (markedPrefix x n) := (Measure.map_congr hReq).symm

private def markedPrefix_stepJoint (p : BinarySpinalMarkedStep) : ℝ × (Reproduction × ℕ) :=
  (binarySpinalMarkedIncrement p, (restrictActive p.1, p.2))

private theorem markedPrefix_measurable_stepJoint : Measurable markedPrefix_stepJoint :=
  measurable_binarySpinalMarkedIncrement.prodMk
    (measurable_restrictActive.comp measurable_fst |>.prodMk measurable_snd)

private theorem markedPrefix_tiltedField_rootJoint :
    binarySpinalTiltedMarkedFieldLaw.map (fun m =>
      (markedPrefix_criticalRootMarkedDisplacement m, markedPrefix_criticalRootLitterMark m)) =
      binarySpinalMarkedStepLaw.map markedPrefix_stepJoint := by
  let _ : IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hroot : Measurable (fun m : MarkedPrefixField =>
      (markedPrefix_criticalRootMarkedDisplacement m, markedPrefix_criticalRootLitterMark m)) :=
    (markedPrefix_measurable_markedPosition 0 1).prodMk
      ((measurable_restrictActive.comp ((measurable_pi_apply []).comp measurable_fst)).prodMk
        ((measurable_pi_apply 0).comp measurable_snd))
  unfold binarySpinalTiltedMarkedFieldLaw
  rw [Measure.map_map hroot measurable_binarySpinalAssemble]
  have hcomp : (fun m : MarkedPrefixField =>
      (markedPrefix_criticalRootMarkedDisplacement m, markedPrefix_criticalRootLitterMark m)) ∘
      binarySpinalAssemble = markedPrefix_stepJoint ∘ (fun z => z.1 0) := by
    funext z
    apply Prod.ext
    · change markedPrefix_markedPosition 0 (binarySpinalAssemble z) 1 = binarySpinalMarkedIncrement (z.1 0)
      have hp := binarySpinal_position_spine 0 z.1 z.2 1
      simp only [markedPrefix_markedPosition, hs, ← binarySpinalSpineAddress_eq_criticalSpineAddress]
      change position 0 (binarySpinalField z.1 z.2)
        (binarySpinalSpineAddress (fun k => (z.1 k).2) 1) = binarySpinalMarkedIncrement (z.1 0)
      rw [hp]
      simp [walkPositions_succ, binarySpinalMarkedIncrement]
    · simp [markedPrefix_criticalRootLitterMark, markedPrefix_stepJoint, binarySpinalAssemble,
        binarySpinalField, binarySpinalSpineAddress]
  rw [hcomp, ← Measure.map_map markedPrefix_measurable_stepJoint
    ((measurable_pi_apply 0).comp measurable_fst)]
  congr 1
  rw [show (fun z : (ℕ → BinarySpinalMarkedStep) × ReproductionField => z.1 0) =
      (fun f : ℕ → BinarySpinalMarkedStep => f 0) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply 0) measurable_fst, measurePreserving_fst.map_eq,
    Measure.infinitePi_map_eval]

private theorem markedPrefix_rootMarkedDisplacement (Q : Measure MarkedPrefixField)
    (hpath : Q.map (fun m n => markedPrefix_markedPosition 0 m n) =
      (Measure.infinitePi fun _ : ℕ => criticalBinaryStepLaw).map (walkPositions 0))
    (hpathmeas : Measurable (fun m : MarkedPrefixField =>
      fun n => markedPrefix_markedPosition 0 m n)) :
    Q.map markedPrefix_criticalRootMarkedDisplacement = criticalBinaryStepLaw := by
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  rw [show markedPrefix_criticalRootMarkedDisplacement = (fun S : ℕ → ℝ => S 1) ∘
    (fun m : MarkedPrefixField => fun n => markedPrefix_markedPosition 0 m n) from rfl]
  rw [← Measure.map_map (measurable_pi_apply 1) hpathmeas, hpath]
  have hwalk : Measurable (walkPositions (0 : ℝ)) :=
    Measurable.of_eval fun n => measurable_walkPositions 0 n
  rw [Measure.map_map (measurable_pi_apply 1) hwalk]
  have hfun : (fun S : ℕ → ℝ => S 1) ∘ walkPositions 0 = fun ξ => ξ 0 := by
    funext ξ
    change walkPositions 0 ξ (0 + 1) = ξ 0
    rw [walkPositions_succ, walkPositions_zero, zero_add]
  rw [hfun]
  exact Measure.infinitePi_map_eval (fun _ : ℕ => criticalBinaryStepLaw) 0

private theorem markedPrefix_condDistrib_jointLaw {M D A : Type*} [MeasurableSpace M]
    [MeasurableSpace D] [MeasurableSpace A] [StandardBorelSpace A]
    [Nonempty A] (μ : Measure M) [IsProbabilityMeasure μ] (X : M → D) (Y : M → A)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    μ.map (fun m => (X m, Y m)) = (μ.map X).bind (fun z =>
      (ProbabilityTheory.condDistrib Y X μ z).map (fun a => (z, a))) := by
  let _ : IsMarkovKernel (ProbabilityTheory.condDistrib Y X μ) := inferInstance
  have hcomp := ProbabilityTheory.compProd_map_condDistrib (μ := μ) (X := X) (Y := Y) hX hY
  rw [← hcomp]
  ext s hs
  have hmap : AEMeasurable (fun z =>
      (ProbabilityTheory.condDistrib Y X μ z).map (fun a => (z, a))) (μ.map X) := by
    apply Measurable.aemeasurable
    apply Measure.measurable_of_measurable_coe _ fun t ht => ?_
    simp_rw [Measure.map_apply measurable_prodMk_left ht]
    exact Kernel.measurable_kernel_prodMk_left ht
  rw [Measure.bind_apply hs hmap, Measure.compProd_apply hs]
  exact lintegral_congr fun z => (Measure.map_apply measurable_prodMk_left hs).symm

private abbrev MarkedPrefixStepFactorization (κ : Kernel ℝ (Reproduction × ℕ)) : Prop :=
  binarySpinalMarkedStepLaw.map markedPrefix_stepJoint =
    criticalBinaryStepLaw.bind (fun z => (κ z).map (fun mark => (z, mark)))

private theorem markedPrefix_stepLaw_jointLaw (κ : Kernel ℝ (Reproduction × ℕ))
    (Q : Measure MarkedPrefixField)
    (hobs : Q.map markedPrefix_markedObservation =
      binarySpinalTiltedMarkedFieldLaw.map markedPrefix_markedObservation)
    (hQ : ∀ᵐ m ∂Q, markedPrefix_isMarkedRay m)
    (hκ : Q.map (fun m =>
      (markedPrefix_criticalRootMarkedDisplacement m, markedPrefix_criticalRootLitterMark m)) =
    criticalBinaryStepLaw.bind (fun z => (κ z).map (fun mark => (z, mark)))) :
    MarkedPrefixStepFactorization κ := by
  let _ : IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw := binarySpinalTiltedMarkedFieldLaw_probability
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hraw : ∀ᵐ m ∂binarySpinalTiltedMarkedFieldLaw, markedPrefix_isMarkedRay m := by
    simpa only [markedPrefix_isMarkedRay, hs, ← binarySpinalSpineAddress_eq_criticalSpineAddress] using
      ae_binarySpinalTiltedMarkedFieldLaw_ray
  have hprefix := markedPrefix_map_prefix_of_observation (x := 0) hobs hQ hraw 1
  let e : (Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ) → ℝ × (Reproduction × ℕ) :=
    fun p => (p.1 0, p.2 0)
  have he : Measurable e := ((measurable_pi_apply 0).comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)
  have hmaps := congrArg (fun μ : Measure ((Fin 1 → ℝ) × (Fin 1 → Reproduction × ℕ)) =>
    μ.map e) hprefix
  rw [Measure.map_map he (measurable_markedPrefix 0 1),
    Measure.map_map he (measurable_markedPrefix 0 1)] at hmaps
  have hleft : (fun m : MarkedPrefixField =>
      (markedPrefix_criticalRootMarkedDisplacement m, markedPrefix_criticalRootLitterMark m)) =
      e ∘ markedPrefix 0 1 := by
    funext m
    apply Prod.ext
    · change markedPrefix_markedPosition 0 m 1 = markedPrefix_markedIncrements 0 m 0
      unfold markedPrefix_markedIncrements markedPrefix_markedPosition
      rw [markedPrefix_spineAddress_succ, binarySpinal_position_append_singleton]
      simp [markedPrefix_spineAddress, position_nil]
    · rfl
  rw [← hleft, markedPrefix_tiltedField_rootJoint] at hmaps
  exact hmaps.symm.trans hκ

private theorem markedPrefix_bind_map_pair {D A : Type*} [MeasurableSpace D]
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

private theorem markedPrefix_joint_bind_withDensity {E D A : Type*} [MeasurableSpace E]
    [MeasurableSpace D] [MeasurableSpace A] (B : Measure E) [SFinite B]
    (K : Kernel D A) [IsMarkovKernel K] (F : E → D) (hF : Measurable F)
    (J : E → D × A) (hJ : Measurable J) (hFJ : ∀ e, (J e).1 = F e)
    (W : D → ℝ≥0∞) (hW : Measurable W)
    (hbase : B.map J = (B.map F).bind (fun d => (K d).map (fun a => (d, a)))) :
    (B.withDensity (W ∘ F)).map J =
      ((B.withDensity (W ∘ F)).map F).bind (fun d => (K d).map (fun a => (d, a))) := by
  have hmap : (B.withDensity (W ∘ F)).map F = (B.map F).withDensity W := by
    exact binarySpinal_map_withDensity_comp B hF hW
  have hleft : (B.withDensity (W ∘ F)).map J =
      (B.map J).withDensity (fun p => W p.1) := by
    have hcomp : W ∘ F = (fun p : D × A => W p.1) ∘ J := by
      funext e
      simp [hFJ e]
    rw [hcomp]
    exact binarySpinal_map_withDensity_comp B hJ (hW.comp measurable_fst)
  rw [hmap, hleft, hbase, markedPrefix_bind_map_pair, markedPrefix_bind_map_pair,
    Measure.withDensity_compProd hW]

private def markedPrefix_historyJoint (n : ℕ) (h : BinarySpinalHistory n) :
    ((Finset.Iic n → ℝ) × (Finset.Iic n → Reproduction × ℕ)) :=
  ((fun i => binarySpinalMarkedIncrement (h i)),
   (fun i => (restrictActive (h i).1, (h i).2)))

private theorem markedPrefix_measurable_historyJoint (n : ℕ) :
    Measurable (markedPrefix_historyJoint n) := by
  apply Measurable.prodMk
  · exact Measurable.of_eval fun i => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i)
  · exact Measurable.of_eval fun i =>
      (measurable_restrictActive.comp (measurable_fst.comp (measurable_pi_apply i))).prodMk
        (measurable_snd.comp (measurable_pi_apply i))

private theorem markedPrefix_measurable_historyRow (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ] :
    Measurable (fun d : Finset.Iic n → ℝ =>
      (Measure.infinitePi fun i : Finset.Iic n =>
        κ (d i)).map (fun a => (d, a))) := by
  let K : Kernel (Finset.Iic n → ℝ) (Finset.Iic n → Reproduction × ℕ) :=
    ⟨fun d : Finset.Iic n → ℝ => Measure.infinitePi fun i =>
      κ (d i),
      markedPrefix_measurable_infinitePi (fun (d : Finset.Iic n → ℝ) i =>
        κ (d i)) (fun i =>
          κ.measurable.comp
            (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i =>
      κ (d i))
    infer_instance⟩
  change Measurable (fun d => (K d).map (fun a => (d, a)))
  apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact Kernel.measurable_kernel_prodMk_left hE

private theorem markedPrefix_history_base_jointBind (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : MarkedPrefixStepFactorization κ) :
    (Measure.infinitePi fun _ : Finset.Iic n => binarySpinalMarkedStepLaw).map
        (markedPrefix_historyJoint n) =
      (Measure.infinitePi fun _ : Finset.Iic n => criticalBinaryStepLaw).bind (fun d =>
        (Measure.infinitePi fun i : Finset.Iic n =>
          κ (d i)).map (fun a => (d, a))) := by
  let _ : IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  have hbase := markedPrefix_infinitePi_joint_bind
    (μ := fun _ : Finset.Iic n => binarySpinalMarkedStepLaw)
    (ν := fun _ : Finset.Iic n => criticalBinaryStepLaw)
    κ binarySpinalMarkedIncrement
    (fun p => (restrictActive p.1, p.2)) measurable_binarySpinalMarkedIncrement
    (measurable_restrictActive.comp measurable_fst |>.prodMk measurable_snd)
    (fun _ => hstep)
  exact hbase

private def markedPrefix_incrementHistory (n : ℕ) (d : Finset.Iic n → ℝ) (k : ℕ) : ℝ :=
  if hk : k ∈ Finset.Iic n then d ⟨k, hk⟩ else 0

private theorem markedPrefix_measurable_incrementHistory (n : ℕ) :
    Measurable (markedPrefix_incrementHistory n) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k ∈ Finset.Iic n
  · simp only [markedPrefix_incrementHistory, dite_eq_left hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Finset.Iic n)
  · simp only [markedPrefix_incrementHistory, dite_eq_right hk]
    exact measurable_const

private def markedPrefix_historyWeightOnIncrements (x : ℝ) (n : ℕ)
    (d : Finset.Iic n → ℝ) : ℝ≥0∞ :=
  binarySpinalPositivePrefixWeight x (n + 1) (markedPrefix_incrementHistory n d)

private theorem markedPrefix_measurable_historyWeightOnIncrements (x : ℝ) (n : ℕ) :
    Measurable (markedPrefix_historyWeightOnIncrements x n) := by
  unfold markedPrefix_historyWeightOnIncrements binarySpinalPositivePrefixWeight
  have hpos (k : ℕ) : Measurable (fun d : Finset.Iic n → ℝ =>
      walkPositions x (markedPrefix_incrementHistory n d) k) :=
    (measurable_walkPositions x k).comp (markedPrefix_measurable_incrementHistory n)
  have hs : MeasurableSet {d : Finset.Iic n → ℝ |
      ∀ k ≤ n + 1, 0 ≤ walkPositions x (markedPrefix_incrementHistory n d) k} := by
    rw [show {d : Finset.Iic n → ℝ |
        ∀ k ≤ n + 1, 0 ≤ walkPositions x (markedPrefix_incrementHistory n d) k} =
      ⋂ k : ℕ, ⋂ (_ : k ≤ n + 1),
        {d | 0 ≤ walkPositions x (markedPrefix_incrementHistory n d) k} by ext d; simp]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (hpos k)
  exact Measurable.ite hs (ENNReal.measurable_ofReal.comp
    ((binarySpinal_measurable_walkWeight.comp (hpos (n + 1))).div measurable_const))
    measurable_const

private theorem markedPrefix_positiveSequence_historyJoint {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : MarkedPrefixStepFactorization κ) :
    ((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map (markedPrefix_historyJoint n) =
      (((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
        (fun h i => binarySpinalMarkedIncrement (h i))).bind (fun d =>
          (Measure.infinitePi fun i : Finset.Iic n =>
            κ (d i)).map (fun a => (d, a))) := by
  let _ : IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability
  let _ : IsProbabilityMeasure criticalBinaryStepLaw := criticalBinaryStepLaw_probability
  let B := Measure.infinitePi fun _ : Finset.Iic n => binarySpinalMarkedStepLaw
  have hB : (Measure.infinitePi fun _ : ℕ => binarySpinalMarkedStepLaw).map (frestrictLe n) = B := by
    rw [show frestrictLe n = (Finset.Iic n).restrict from rfl,
      Measure.infinitePi_map_restrict, ← Measure.infinitePi_eq_pi]
  have hbase := markedPrefix_history_base_jointBind n κ hstep
  have hprob : IsProbabilityMeasure (Measure.infinitePi fun _ : Finset.Iic n =>
      criticalBinaryStepLaw) := inferInstance
  let K : Kernel (Finset.Iic n → ℝ) (Finset.Iic n → Reproduction × ℕ) :=
    ⟨fun d : Finset.Iic n → ℝ => Measure.infinitePi fun i =>
      κ (d i),
      markedPrefix_measurable_infinitePi (fun (d : Finset.Iic n → ℝ) i =>
        κ (d i)) (fun i =>
          κ.measurable.comp
            (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i =>
      κ (d i))
    infer_instance⟩
  let F : BinarySpinalHistory n → (Finset.Iic n → ℝ) :=
    fun h i => binarySpinalMarkedIncrement (h i)
  have hD : B.map F = Measure.infinitePi fun _ : Finset.Iic n => criticalBinaryStepLaw := by
    dsimp [B, F]
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_binarySpinalMarkedIncrement)]
    congr 1
    funext i
    exact binarySpinalMarkedStepLaw_map_increment
  have hbase' : B.map (markedPrefix_historyJoint n) =
      (B.map F).bind (fun d => (K d).map (fun a => (d, a))) := by
    rw [hD]
    exact hbase
  have hw : binarySpinalHistoryWeight x n = markedPrefix_historyWeightOnIncrements x n ∘
      (fun h : BinarySpinalHistory n => fun i => binarySpinalMarkedIncrement (h i)) := by
    funext h
    rfl
  rw [binarySpinal_positive_prefix_density hx n, hB, hw]
  exact markedPrefix_joint_bind_withDensity B K F
    (Measurable.of_eval fun i => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i))
    (markedPrefix_historyJoint n) (markedPrefix_measurable_historyJoint n) (fun d => rfl)
    (markedPrefix_historyWeightOnIncrements x n)
    (markedPrefix_measurable_historyWeightOnIncrements x n) hbase'

private def markedPrefix_sequenceIncrements (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) : Fin n → ℝ :=
  fun i => binarySpinalMarkedIncrement (ξ i.1)

private def markedPrefix_sequenceJoint (n : ℕ) (ξ : ℕ → BinarySpinalMarkedStep) :
    (Fin n → ℝ) × (Fin n → Reproduction × ℕ) :=
  (markedPrefix_sequenceIncrements n ξ,
   (fun i => (restrictActive (ξ i.1).1, (ξ i.1).2)))

private theorem markedPrefix_measurable_sequenceIncrements (n : ℕ) :
    Measurable (markedPrefix_sequenceIncrements n) :=
  Measurable.of_eval fun i => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i.1)

private theorem markedPrefix_measurable_sequenceJoint (n : ℕ) :
    Measurable (markedPrefix_sequenceJoint n) := by
  apply Measurable.prodMk (markedPrefix_measurable_sequenceIncrements n)
  exact Measurable.of_eval fun i =>
    (measurable_restrictActive.comp (measurable_fst.comp (measurable_pi_apply i.1))).prodMk
      (measurable_snd.comp (measurable_pi_apply i.1))

private theorem markedPrefix_measurable_finRow (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ] :
    Measurable (fun d : Fin n → ℝ =>
      (Measure.infinitePi fun i : Fin n =>
        κ (d i)).map (fun a => (d, a))) := by
  let K : Kernel (Fin n → ℝ) (Fin n → Reproduction × ℕ) :=
    ⟨fun d : Fin n → ℝ => Measure.infinitePi fun i =>
      κ (d i),
      markedPrefix_measurable_infinitePi (fun (d : Fin n → ℝ) i =>
        κ (d i)) (fun i =>
          κ.measurable.comp
            (measurable_pi_apply i))⟩
  let _ : IsMarkovKernel K := ⟨fun d => by
    change IsProbabilityMeasure (Measure.infinitePi fun i =>
      κ (d i))
    infer_instance⟩
  change Measurable (fun d => (K d).map (fun a => (d, a)))
  apply Measure.measurable_of_measurable_coe _ fun E hE => ?_
  simp_rw [Measure.map_apply measurable_prodMk_left hE]
  exact Kernel.measurable_kernel_prodMk_left hE

private theorem markedPrefix_positiveSequence_prefixJoint {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : MarkedPrefixStepFactorization κ) :
    (binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceJoint n) =
      ((binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceIncrements n)).bind (fun d =>
        (Measure.infinitePi fun i : Fin n =>
          κ (d i)).map (fun a => (d, a))) := by
  cases n with
  | zero =>
      let _ : IsProbabilityMeasure (binarySpinalPositiveSequenceLaw x) :=
        binarySpinalPositiveSequenceLaw_probability x
      let d0 : Fin 0 → ℝ := fun i => Fin.elim0 i
      let a0 : Fin 0 → Reproduction × ℕ := fun i => Fin.elim0 i
      have hJ : markedPrefix_sequenceJoint 0 = fun _ => (d0, a0) := by
        funext ξ
        apply Prod.ext <;> funext i <;> exact Fin.elim0 i
      have hD : markedPrefix_sequenceIncrements 0 = fun _ => d0 := by
        funext ξ i
        exact Fin.elim0 i
      rw [hJ, hD]
      simp only [Measure.map_const, measure_univ, one_smul]
      rw [Measure.dirac_bind (markedPrefix_measurable_finRow 0 κ)]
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
          ((Measure.infinitePi fun i : Finset.Iic n =>
            κ (d i)).map (fun a => (d, a))).map
          E =
          (Measure.infinitePi fun i : Fin (n + 1) =>
            κ ((ED d) i)).map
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
          Measure.infinitePi_map_piCongrLeft (fun i : Fin (n + 1) =>
            κ (d (e i))) e.symm
      have hleft : markedPrefix_sequenceJoint (n + 1) =
          E ∘ markedPrefix_historyJoint n ∘ frestrictLe n := by
        funext ξ
        apply Prod.ext <;> rfl
      have hright : markedPrefix_sequenceIncrements (n + 1) =
          ED ∘ (fun h : BinarySpinalHistory n => fun i => binarySpinalMarkedIncrement (h i)) ∘
            frestrictLe n := by
        funext ξ
        rfl
      have hF : Measurable (fun h : BinarySpinalHistory n =>
          fun i => binarySpinalMarkedIncrement (h i)) :=
        Measurable.of_eval fun i => measurable_binarySpinalMarkedIncrement.comp (measurable_pi_apply i)
      have hJmap : (binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceJoint (n + 1)) =
          (((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
            (markedPrefix_historyJoint n)).map E := by
        calc
          _ = (binarySpinalPositiveSequenceLaw x).map
              (E ∘ markedPrefix_historyJoint n ∘ frestrictLe n) := by rw [hleft]
          _ = ((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
              (E ∘ markedPrefix_historyJoint n) :=
            (Measure.map_map (E.measurable.comp (markedPrefix_measurable_historyJoint n))
              (measurable_frestrictLe n)).symm
          _ = _ := (Measure.map_map E.measurable (markedPrefix_measurable_historyJoint n)).symm
      have hDmap : (((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
          (fun h : BinarySpinalHistory n => fun i => binarySpinalMarkedIncrement (h i))).map ED =
          (binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceIncrements (n + 1)) := by
        calc
          _ = ((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
              (ED ∘ (fun h : BinarySpinalHistory n => fun i => binarySpinalMarkedIncrement (h i))) :=
            Measure.map_map ED.measurable hF
          _ = (binarySpinalPositiveSequenceLaw x).map
              (ED ∘ (fun h : BinarySpinalHistory n => fun i => binarySpinalMarkedIncrement (h i)) ∘
                frestrictLe n) :=
            Measure.map_map (ED.measurable.comp hF) (measurable_frestrictLe n)
          _ = _ := by rw [hright]
      calc
        (binarySpinalPositiveSequenceLaw x).map (markedPrefix_sequenceJoint (n + 1)) =
            (((binarySpinalPositiveSequenceLaw x).map (frestrictLe n)).map
              (markedPrefix_historyJoint n)).map E := hJmap
        _ = _ := by rw [markedPrefix_positiveSequence_historyJoint hx n κ hstep]
        _ = _ := Measure.map_bind (markedPrefix_measurable_historyRow n κ).aemeasurable
          E.measurable.aemeasurable
        _ = _ := Measure.bind_congr_right (Eventually.of_forall hrow)
        _ = _ := (Measure.bind_map ED.measurable.aemeasurable
          (markedPrefix_measurable_finRow (n + 1) κ).aemeasurable).symm
        _ = _ := by rw [hDmap]

private theorem markedPrefix_positiveAssembled_prefixJoint {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : MarkedPrefixStepFactorization κ) :
    (binarySpinalPositiveAssembledLaw x).map (markedPrefix x n) =
      ((binarySpinalPositiveAssembledLaw x).map (fun m : MarkedPrefixField =>
        fun i : Fin n => markedPrefix_markedIncrements x m i)).bind (fun d =>
          (Measure.infinitePi fun i : Fin n =>
            κ (d i)).map (fun a => (d, a))) := by
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hJ : markedPrefix x n ∘ binarySpinalAssemble =
      markedPrefix_sequenceJoint n ∘ Prod.fst := by
    funext z
    apply Prod.ext
    · funext i
      change markedPrefix_markedIncrements x (binarySpinalAssemble z) i.1 = binarySpinalMarkedIncrement (z.1 i.1)
      unfold markedPrefix_markedIncrements markedPrefix_markedPosition
      simp only [hs, ← binarySpinalSpineAddress_eq_criticalSpineAddress]
      change position x (binarySpinalField z.1 z.2)
        (binarySpinalSpineAddress (fun k => (z.1 k).2) (i.1 + 1)) -
        position x (binarySpinalField z.1 z.2)
          (binarySpinalSpineAddress (fun k => (z.1 k).2) i.1) = _
      rw [binarySpinal_position_spine, binarySpinal_position_spine, walkPositions_succ]
      ring
    · funext i
      simp [Function.comp_apply, markedPrefix, markedPrefix_sequenceJoint, binarySpinalAssemble,
        binarySpinalField, hs]
      rw [← binarySpinalSpineAddress_eq_criticalSpineAddress]
      simp [binarySpinal_length_spineAddress]
  have hD : (fun m => fun i : Fin n => markedPrefix_markedIncrements x m i) ∘ binarySpinalAssemble =
      markedPrefix_sequenceIncrements n ∘ Prod.fst := by
    funext z i
    have h := congrFun (congrArg Prod.fst (congrFun hJ z)) i
    exact h
  have hDmeas : Measurable (fun m : MarkedPrefixField =>
      fun i : Fin n => markedPrefix_markedIncrements x m i) :=
    Measurable.of_eval fun i => (markedPrefix_measurable_markedPosition x (i.1 + 1)).sub
      (markedPrefix_measurable_markedPosition x i.1)
  unfold binarySpinalPositiveAssembledLaw
  rw [Measure.map_map (measurable_markedPrefix x n) measurable_binarySpinalAssemble,
    Measure.map_map hDmeas measurable_binarySpinalAssemble,
    hJ, hD, ← Measure.map_map (markedPrefix_measurable_sequenceJoint n) measurable_fst,
    ← Measure.map_map (markedPrefix_measurable_sequenceIncrements n) measurable_fst,
    measurePreserving_fst.map_eq, markedPrefix_positiveSequence_prefixJoint hx n κ hstep]

private theorem markedPrefix_positive_prefix_jointLaw {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (κ : Kernel ℝ (Reproduction × ℕ)) [IsMarkovKernel κ]
    (hstep : MarkedPrefixStepFactorization κ) (Q : Measure MarkedPrefixField)
    (hobs : Q.map markedPrefix_markedObservation =
      (binarySpinalPositiveAssembledLaw x).map markedPrefix_markedObservation)
    (hQ : ∀ᵐ m ∂Q, markedPrefix_isMarkedRay m) :
    Q.map (fun m =>
      ((fun i : Fin n => markedPrefix_markedIncrements x m i),
       (fun i : Fin n =>
         (restrictActive (m.1 (markedPrefix_spineAddress m.2 i.1)), m.2 i.1)))) =
      (Q.map (fun m => fun i : Fin n => markedPrefix_markedIncrements x m i)).bind (fun d =>
        (Measure.infinitePi fun i : Fin n => κ (d i)).map (fun a => (d, a))) := by
  let _ : IsProbabilityMeasure (binarySpinalPositiveAssembledLaw x) :=
    binarySpinalPositiveAssembledLaw_probability x
  have hs := binarySpinal_addr_eq_criticalSpineAddress markedPrefix_spineAddress (fun _ => rfl) (fun _ _ => rfl)
  have hraw : ∀ᵐ m ∂binarySpinalPositiveAssembledLaw x, markedPrefix_isMarkedRay m := by
    exact (ae_binarySpinalPositiveAssembledLaw_ray hx).mono fun m hm => by
      simpa only [markedPrefix_isMarkedRay, hs, ← binarySpinalSpineAddress_eq_criticalSpineAddress] using hm.1
  have hprefix := markedPrefix_map_prefix_of_observation (x := x) hobs hQ hraw n
  have hD := congrArg (fun μ : Measure ((Fin n → ℝ) × (Fin n → Reproduction × ℕ)) =>
    μ.map Prod.fst) hprefix
  rw [Measure.map_map measurable_fst (measurable_markedPrefix x n),
    Measure.map_map measurable_fst (measurable_markedPrefix x n)] at hD
  change Q.map (fun m : MarkedPrefixField =>
    fun i : Fin n => markedPrefix_markedIncrements x m i) =
      (binarySpinalPositiveAssembledLaw x).map (fun m : MarkedPrefixField =>
        fun i : Fin n => markedPrefix_markedIncrements x m i) at hD
  change Q.map (markedPrefix x n) = _
  rw [hprefix, hD, markedPrefix_positiveAssembled_prefixJoint hx n κ hstep]

private theorem markedPrefix_addr_eq (a : (ℕ → ℕ) → ℕ → Address)
    (h0 : ∀ spine, a spine 0 = []) (hs : ∀ spine n, a spine (n + 1) = a spine n ++ [spine n]) :
    markedPrefix_spineAddress = a := by
  funext spine n
  induction n <;> simp_all [markedPrefix_spineAddress]
private theorem markedPrefix_positive_prefix_jointLaw_of_observation_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ)
    (a : (ℕ → ℕ) → ℕ → Address)
    (obs : MarkedPrefixField → (ℕ → Address → Reproduction ⊕ Unit) × (ℕ → ℕ))
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (T Q : Measure MarkedPrefixField) (κ : Kernel ℝ (Reproduction × ℕ))
    [IsMarkovKernel κ]
    (_ho : markedPrefix_markedObservation = obs)
    (hs : markedPrefix_spineAddress = a)
    (ha : ∀ spine k, a spine k = binarySpinal_criticalSpineAddress spine k)
    (hobsT : ∀ (R : Measure MarkedPrefixField) [IsProbabilityMeasure R],
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
        R {m | m.1 ∈ A ∧ a m.2 n = u} = ∫⁻ ω in A,
          (fun n ω u => if u.length = n ∧ Present (tree ω) u then
            ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * (position 0 ω u - 0))) else 0)
            n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) →
      R.map obs = T.map obs)
    (hobsP : ∀ (R : Measure MarkedPrefixField) [IsProbabilityMeasure R],
      (∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
        MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
        R {m | m.1 ∈ A ∧ a m.2 n = u} = ∫⁻ ω in A, W n ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw) →
      R.map obs = Q.map obs)
    (hWT : binarySpinal_criticalTiltedVertexWeight = fun x n ω u =>
      if u.length = n ∧ Present (tree ω) u then
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt 2 * (position x ω u - x))) else 0)
    (hWP : (fun n ω u => (ENNReal.ofReal (binarySpinal_criticalHighBarrierStartWeight x))⁻¹ *
      (if u.length = n then ENNReal.ofReal (binarySpinal_criticalPositiveVertexWeight x ω u) else 0)) =
      W)
    (hQT : ∀ᵐ m ∂T, ∀ k : ℕ, Present (tree m.1) (a m.2 k))
    (hQP : ∀ᵐ m ∂Q, (∀ k : ℕ, Present (tree m.1) (a m.2 k)) ∧
      ∀ k : ℕ, 0 ≤ position x m.1 (a m.2 k))
    (hJ : T.map (fun m => (position 0 m.1 (a m.2 1),
      (restrictActive (m.1 []), m.2 0))) = criticalBinaryStepLaw.bind (fun z =>
        (κ z).map (fun mark => (z, mark)))) :
    Q.map (fun m => ((fun i : Fin n =>
      position x m.1 (a m.2 (i.1 + 1)) - position x m.1 (a m.2 i.1)),
      (fun i : Fin n => (restrictActive (m.1 (a m.2 i.1)), m.2 i.1)))) =
      (Q.map (fun m => fun i : Fin n =>
        position x m.1 (a m.2 (i.1 + 1)) - position x m.1 (a m.2 i.1))).bind (fun d =>
          (Measure.infinitePi fun i : Fin n => κ (d i)).map (fun v => (d, v))) := by
  have hTR : ∀ᵐ m ∂T, markedPrefix_isMarkedRay m := by
    filter_upwards [hQT] with m hm
    simpa only [markedPrefix_isMarkedRay, hs] using hm
  have hQR : ∀ᵐ m ∂Q, markedPrefix_isMarkedRay m := by
    filter_upwards [hQP] with m hm
    simpa only [markedPrefix_isMarkedRay, hs] using hm.1
  have hobsTR : T.map markedPrefix_markedObservation =
      binarySpinalTiltedMarkedFieldLaw.map markedPrefix_markedObservation := by
    let _ : IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw := binarySpinalTiltedMarkedFieldLaw_probability
    have h := hobsT binarySpinalTiltedMarkedFieldLaw (fun k u A hA => by
      simpa only [ha, binarySpinalSpineAddress_eq_criticalSpineAddress, hWT, sub_zero] using binarySpinal_tiltedLaw_generation_selection 0 k u A hA)
    rw [_ho]
    exact h.symm
  have hobsPR : Q.map markedPrefix_markedObservation =
      (binarySpinalPositiveAssembledLaw x).map markedPrefix_markedObservation := by
    let _ : IsProbabilityMeasure (binarySpinalPositiveAssembledLaw x) :=
      binarySpinalPositiveAssembledLaw_probability x
    have h := hobsP (binarySpinalPositiveAssembledLaw x) (fun k u A hA => by
      simp only [ha]
      rw [← congrFun hWP k]
      simpa only [binarySpinalSpineAddress_eq_criticalSpineAddress] using
        binarySpinal_positive_generation_selection hx k u A hA)
    rw [_ho]
    exact h.symm
  have hstep : MarkedPrefixStepFactorization κ := by
    apply markedPrefix_stepLaw_jointLaw κ T hobsTR hTR
    simpa only [markedPrefix_criticalRootMarkedDisplacement, markedPrefix_criticalRootLitterMark,
      markedPrefix_markedPosition, hs] using hJ
  have h := markedPrefix_positive_prefix_jointLaw hx n κ hstep Q hobsPR hQR
  have hD : markedPrefix_markedIncrements = fun y m k =>
      position y m.1 (a m.2 (k + 1)) - position y m.1 (a m.2 k) := by
    funext y m k
    simp only [markedPrefix_markedIncrements, markedPrefix_markedPosition, hs]
  simpa only [hD, hs] using h

end BGW.BranchingRandomWalk
