/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalProgenyMoments
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs

/-!
# Observation-law uniqueness for critical binary spinal changes

Finite generation observations and marked addresses determine the complete observation law.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasurableSpace Set
open scoped BigOperators ENNReal

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance binarySpinalObservationAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalObservationAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private abbrev BinarySpinalObservation := Address → binarySpinal_CriticalObservedReproduction

private def binarySpinalObservationPairAt (n : ℕ) (m : binarySpinal_CriticalMarkedField) :
    BinarySpinalObservation × Address :=
  (binarySpinal_criticalGenerationRestriction n m.1,
    binarySpinal_criticalSpineAddress m.2 n)

private def binarySpinalObservationPairSequence (m : binarySpinal_CriticalMarkedField) :
    ℕ → BinarySpinalObservation × Address :=
  fun n => binarySpinalObservationPairAt n m

private def binarySpinalObservationWithSpine (m : binarySpinal_CriticalMarkedField) :
    (ℕ → BinarySpinalObservation) × (ℕ → ℕ) :=
  (fun n => binarySpinal_criticalGenerationRestriction n m.1, m.2)

private theorem binarySpinalMeasurableObservationPairAt (n : ℕ) :
    Measurable (binarySpinalObservationPairAt n) := by
  exact (binarySpinal_measurable_criticalGenerationRestriction n).comp measurable_fst |>.prodMk
    ((binarySpinal_measurable_criticalSpineAddress n).comp measurable_snd)

private theorem binarySpinalMeasurableObservationPairSequence :
    Measurable binarySpinalObservationPairSequence := by
  exact Measurable.of_eval fun n => binarySpinalMeasurableObservationPairAt n

private theorem measurable_binarySpinalObservationWithSpine : Measurable binarySpinalObservationWithSpine := by
  exact (Measurable.of_eval fun n =>
    (binarySpinal_measurable_criticalGenerationRestriction n).comp measurable_fst).prodMk
      measurable_snd

private theorem binarySpinalObservationPairAt_map_eq
    {Q R : Measure binarySpinal_CriticalMarkedField}
    [IsProbabilityMeasure Q]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (hR : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      R {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (n : ℕ) : Q.map (binarySpinalObservationPairAt n) = R.map (binarySpinalObservationPairAt n) := by
  classical
  let C : Set (Set BinarySpinalObservation) := {A | MeasurableSet A}
  let D : Set (Set Address) := Set.range fun u : Address => ({u} : Set Address)
  let G : Set (Set (BinarySpinalObservation × Address)) :=
    Set.image2 (· ×ˢ ·) C D
  let e : ℕ → Address := fun i => (Encodable.decode i).getD []
  have hD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace Address) := by
    apply top_unique
    intro A hA
    rw [show A = ⋃ u : Address, if u ∈ A then ({u} : Set Address) else ∅ by
      ext u
      simp]
    exact MeasurableSet.iUnion fun u => by
      by_cases hu : u ∈ A
      · simpa [hu] using (measurableSet_generateFrom (s := D) ⟨u, rfl⟩)
      · simp [hu]
  have hspanD : IsCountablySpanning D := by
    refine ⟨fun i => {e i}, ?_, ?_⟩
    · exact fun i => ⟨e i, rfl⟩
    · ext u
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      obtain ⟨i, rfl⟩ := Encodable.surjective_decode_getD Address [] u
      exact ⟨i, rfl⟩
  have hgen : (inferInstance : MeasurableSpace (BinarySpinalObservation × Address)) =
      MeasurableSpace.generateFrom G :=
    (generateFrom_eq_prod generateFrom_measurableSet hD
      isCountablySpanning_measurableSet hspanD).symm
  have hpi : IsPiSystem G := by
    rintro S ⟨A, hAC, B, hBD, hS⟩ T ⟨A', hAC', B', hBD', hT⟩ hnonempty
    subst S T
    rcases hBD with ⟨u, hB⟩
    rcases hBD' with ⟨v, hB'⟩
    change {u} = B at hB
    change {v} = B' at hB'
    subst B B'
    change MeasurableSet A at hAC
    change MeasurableSet A' at hAC'
    rcases hnonempty with ⟨⟨x, y⟩, hp⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff] at hp
    obtain ⟨⟨_, hy⟩, ⟨_, hy'⟩⟩ := hp
    have huv : u = v := hy.symm.trans hy'
    refine ⟨A ∩ A', hAC.inter hAC', {u}, ⟨u, rfl⟩, ?_⟩
    ext p
    simp [huv, and_assoc, and_left_comm, and_comm]
  have hcover : (⋃ i : ℕ, (Set.univ : Set BinarySpinalObservation) ×ˢ {e i}) =
      (Set.univ : Set (BinarySpinalObservation × Address)) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff]
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨i, hi⟩ := Encodable.surjective_decode_getD Address [] p.2
      exact ⟨i, hi.symm⟩
  apply Measure.ext_of_generateFrom_of_iUnion G
    (fun i => (Set.univ : Set BinarySpinalObservation) ×ˢ {e i}) hgen hpi hcover
    (fun i => mem_image2_of_mem
      (show Set.univ ∈ C from by
        change MeasurableSet (Set.univ : Set BinarySpinalObservation)
        exact MeasurableSet.univ)
      (show {e i} ∈ D from ⟨e i, rfl⟩))
    (fun i => (measure_ne_top _ _))
  rintro S ⟨A, hAC, B, hBD, hS⟩
  subst S
  rcases hBD with ⟨u, hB⟩
  change {u} = B at hB
  subst B
  change MeasurableSet A at hAC
  have hA' : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n]
      (binarySpinal_criticalGenerationRestriction n ⁻¹' A) :=
    measurableSet_binarySpinal_preimage_comap _ _ hAC
  rw [Measure.map_apply (binarySpinalMeasurableObservationPairAt n)
    (MeasurableSet.prod hAC (measurableSet_singleton u))]
  conv_rhs =>
    rw [Measure.map_apply (binarySpinalMeasurableObservationPairAt n)
      (MeasurableSet.prod hAC (measurableSet_singleton u))]
  change Q {m | m.1 ∈ binarySpinal_criticalGenerationRestriction n ⁻¹' A ∧
      binarySpinal_criticalSpineAddress m.2 n = u} =
    R {m | m.1 ∈ binarySpinal_criticalGenerationRestriction n ⁻¹' A ∧
      binarySpinal_criticalSpineAddress m.2 n = u}
  rw [hQ n u _ hA', hR n u _ hA']

private def binarySpinalMaskObservation (n : ℕ) (o : BinarySpinalObservation) : BinarySpinalObservation :=
  fun u => if u.length < n then o u else Sum.inr ()

private theorem binarySpinalMeasurableMaskObservation (n : ℕ) :
    Measurable (binarySpinalMaskObservation n) := by
  apply Measurable.of_eval
  intro u
  by_cases hu : u.length < n
  · simpa [binarySpinalMaskObservation, hu] using (measurable_pi_apply u :
      Measurable fun o : BinarySpinalObservation => o u)
  · simp [binarySpinalMaskObservation, hu]

private theorem binarySpinalMaskGenerationRestriction (k n : ℕ) (hkn : k ≤ n)
    (ω : ReproductionField) :
    binarySpinalMaskObservation k (binarySpinal_criticalGenerationRestriction n ω) =
      binarySpinal_criticalGenerationRestriction k ω := by
  funext u
  by_cases hp : Present (tree ω) u <;> by_cases hu : u.length < k
  · have hun : u.length < n := lt_of_lt_of_le hu hkn
    simp [binarySpinalMaskObservation, binarySpinal_criticalGenerationRestriction, hp, hu, hun]
  · simp [binarySpinalMaskObservation, binarySpinal_criticalGenerationRestriction, hp, hu]
  · simp [binarySpinalMaskObservation, binarySpinal_criticalGenerationRestriction, hp, hu]
  · simp [binarySpinalMaskObservation, binarySpinal_criticalGenerationRestriction, hp, hu]

private theorem binarySpinal_length_criticalSpineAddress (spine : ℕ → ℕ) (n : ℕ) :
    (binarySpinal_criticalSpineAddress spine n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binarySpinal_criticalSpineAddress, ih]

private theorem binarySpinalTakeSpineAddress (spine : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (binarySpinal_criticalSpineAddress spine n).take k =
      binarySpinal_criticalSpineAddress spine k := by
  induction n generalizing k with
  | zero => cases k with | zero => rfl | succ k => simp at hkn
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (binarySpinal_criticalSpineAddress spine n ++ [spine n]).take (k + 1) =
        binarySpinal_criticalSpineAddress spine (k + 1)
      by_cases hk : k < n
      · rw [List.take_append_of_le_length (by
          rw [binarySpinal_length_criticalSpineAddress]
          omega)]
        exact ih (by omega)
      · have hkn' : k = n := by omega
        subst k
        have hlen : (binarySpinal_criticalSpineAddress spine n ++ [spine n]).length = n + 1 := by
          simp [binarySpinal_length_criticalSpineAddress]
        calc
          (binarySpinal_criticalSpineAddress spine n ++ [spine n]).take (n + 1) =
              binarySpinal_criticalSpineAddress spine n ++ [spine n] := by
                rw [show n + 1 =
                  (binarySpinal_criticalSpineAddress spine n ++ [spine n]).length from hlen.symm,
                  List.take_length]
          _ = binarySpinal_criticalSpineAddress spine (n + 1) := by
            simp [binarySpinal_criticalSpineAddress]

private def binarySpinalFiniteCylinderRestrict {ι γ : Type*} (F : Finset ι) (x : ι → γ) :
    ↥F → γ := fun i => x i.1

private theorem binarySpinalMeasurableFiniteCylinderRestrict {ι γ : Type*} [MeasurableSpace γ]
    (F : Finset ι) : Measurable (binarySpinalFiniteCylinderRestrict (γ := γ) F) :=
  Measurable.of_eval fun i => measurable_pi_apply i.1

private theorem binarySpinalMeasureExtOfFiniteCylinderRestrict {ι γ : Type*} [MeasurableSpace γ]
    {μ ν : Measure (ι → γ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ F : Finset ι,
      μ.map (binarySpinalFiniteCylinderRestrict (γ := γ) F) =
        ν.map (binarySpinalFiniteCylinderRestrict (γ := γ) F)) : μ = ν := by
  classical
  let C : Set (Set (ι → γ)) := {B | ∃ (F : Finset ι) (S : Set (↥F → γ)),
    MeasurableSet S ∧ binarySpinalFiniteCylinderRestrict F ⁻¹' S = B}
  have hpi : IsPiSystem C := by
    rintro _ ⟨F, S, hS, rfl⟩ _ ⟨G, T, hT, rfl⟩ _
    let f : (↥(F ∪ G) → γ) → ↥F → γ := fun x i =>
      x ⟨i.1, Finset.mem_union_left G i.2⟩
    let g : (↥(F ∪ G) → γ) → ↥G → γ := fun x i =>
      x ⟨i.1, Finset.mem_union_right F i.2⟩
    have hf : Measurable f := Measurable.of_eval fun _ => measurable_pi_apply _
    have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
    refine ⟨F ∪ G, f ⁻¹' S ∩ g ⁻¹' T, (hf hS).inter (hg hT), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, binarySpinalFiniteCylinderRestrict, f, g]
    exact Iff.rfl
  apply MeasureTheory.ext_of_generate_finite C
  · apply le_antisymm
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      apply MeasurableSpace.generateFrom_mono
      rintro B ⟨i, A, hA, rfl⟩
      refine ⟨{i}, (fun f : ↥({i} : Finset ι) → γ => f ⟨i, by simp⟩) ⁻¹' A,
        (measurable_pi_apply _) hA, ?_⟩
      rfl
    · apply MeasurableSpace.generateFrom_le
      rintro B ⟨F, S, hS, rfl⟩
      exact binarySpinalMeasurableFiniteCylinderRestrict F hS
  · exact hpi
  · intro B hB
    obtain ⟨F, S, hS, rfl⟩ := hB
    rw [← Measure.map_apply (binarySpinalMeasurableFiniteCylinderRestrict F) hS,
      ← Measure.map_apply (binarySpinalMeasurableFiniteCylinderRestrict F) hS, h F]
  · simp

private theorem binarySpinalPairSequence_map_eq
    {Q R : Measure binarySpinal_CriticalMarkedField}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (hR : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      R {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map binarySpinalObservationPairSequence = R.map binarySpinalObservationPairSequence := by
  apply binarySpinalMeasureExtOfFiniteCylinderRestrict
  intro F
  rw [Measure.map_map (binarySpinalMeasurableFiniteCylinderRestrict F)
    binarySpinalMeasurableObservationPairSequence,
    Measure.map_map (binarySpinalMeasurableFiniteCylinderRestrict F)
      binarySpinalMeasurableObservationPairSequence]
  let N : ℕ := F.sup (fun k : ℕ => k)
  let g : BinarySpinalObservation × Address → ↥F → BinarySpinalObservation × Address := fun p i =>
    (binarySpinalMaskObservation i.1 p.1, p.2.take i.1)
  have hg : Measurable g := Measurable.of_eval fun i =>
    ((binarySpinalMeasurableMaskObservation i.1).comp measurable_fst).prodMk
      ((measurable_of_countable (fun u : Address => u.take i.1)).comp measurable_snd)
  have hp : Measurable (binarySpinalObservationPairAt N) := binarySpinalMeasurableObservationPairAt N
  have hpair := binarySpinalObservationPairAt_map_eq W hQ hR N
  calc
    Q.map (fun m => binarySpinalFiniteCylinderRestrict F (binarySpinalObservationPairSequence m)) =
        Q.map (g ∘ binarySpinalObservationPairAt N) := by
          apply Measure.map_congr
          filter_upwards [] with m
          funext i
          have hi : i.1 ∈ F := i.2
          have hle : i.1 ≤ N := by
            change i.1 ≤ F.sup (fun k : ℕ => k)
            exact Finset.le_sup (f := fun k : ℕ => k) hi
          simp only [Function.comp_apply, binarySpinalFiniteCylinderRestrict, g,
            binarySpinalObservationPairSequence, binarySpinalObservationPairAt]
          rw [binarySpinalMaskGenerationRestriction i.1 N hle,
            binarySpinalTakeSpineAddress m.2 hle]
    _ = (Q.map (binarySpinalObservationPairAt N)).map g :=
      (Measure.map_map hg hp).symm
    _ = (R.map (binarySpinalObservationPairAt N)).map g := congrArg (fun μ => μ.map g) hpair
    _ = R.map (g ∘ binarySpinalObservationPairAt N) := Measure.map_map hg hp
    _ = R.map (fun m => binarySpinalFiniteCylinderRestrict F (binarySpinalObservationPairSequence m)) := by
          apply Measure.map_congr
          filter_upwards [] with m
          funext i
          have hi : i.1 ∈ F := i.2
          have hle : i.1 ≤ N := by
            change i.1 ≤ F.sup (fun k : ℕ => k)
            exact Finset.le_sup (f := fun k : ℕ => k) hi
          simp only [Function.comp_apply, binarySpinalFiniteCylinderRestrict, g,
            binarySpinalObservationPairSequence, binarySpinalObservationPairAt]
          rw [binarySpinalMaskGenerationRestriction i.1 N hle,
            binarySpinalTakeSpineAddress m.2 hle]

private def binarySpinalObservationFromPairSequence
    (z : ℕ → BinarySpinalObservation × Address) :
    (ℕ → BinarySpinalObservation) × (ℕ → ℕ) :=
  (fun n => (z n).1, fun n => ((z (n + 1)).2.reverse.headD 0))

private theorem binarySpinalMeasurableObservationFromPairSequence :
    Measurable binarySpinalObservationFromPairSequence := by
  have hlast : Measurable (fun p : BinarySpinalObservation × Address => p.2.reverse.headD 0) :=
    measurable_from_prod_countable_left fun u =>
      (measurable_const : Measurable fun _ : BinarySpinalObservation => u.reverse.headD 0)
  exact (Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply n)).prodMk
    (Measurable.of_eval fun n => hlast.comp (measurable_pi_apply (n + 1)))

private theorem binarySpinalObservationFromPairSequence_pairSequence
    (m : binarySpinal_CriticalMarkedField) :
    binarySpinalObservationFromPairSequence (binarySpinalObservationPairSequence m) =
      binarySpinalObservationWithSpine m := by
  cases m with
  | mk ω spine =>
    apply Prod.ext
    · funext n
      rfl
    · funext n
      simp [binarySpinalObservationFromPairSequence, binarySpinalObservationPairSequence,
        binarySpinalObservationPairAt, binarySpinalObservationWithSpine, binarySpinal_criticalSpineAddress]

private theorem binarySpinalObservationWithSpine_law_eq
    {Q R : Measure binarySpinal_CriticalMarkedField}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (hR : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      R {m | m.1 ∈ A ∧ binarySpinal_criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map binarySpinalObservationWithSpine = R.map binarySpinalObservationWithSpine := by
  have hpairs := binarySpinalPairSequence_map_eq W hQ hR
  have hmapQ : Q.map binarySpinalObservationWithSpine =
      (Q.map binarySpinalObservationPairSequence).map binarySpinalObservationFromPairSequence := by
    rw [Measure.map_map binarySpinalMeasurableObservationFromPairSequence
      binarySpinalMeasurableObservationPairSequence]
    apply Measure.map_congr
    filter_upwards [] with m
    exact (binarySpinalObservationFromPairSequence_pairSequence m).symm
  have hmapR : R.map binarySpinalObservationWithSpine =
      (R.map binarySpinalObservationPairSequence).map binarySpinalObservationFromPairSequence := by
    rw [Measure.map_map binarySpinalMeasurableObservationFromPairSequence
      binarySpinalMeasurableObservationPairSequence]
    apply Measure.map_congr
    filter_upwards [] with m
    exact (binarySpinalObservationFromPairSequence_pairSequence m).symm
  rw [hmapQ, hmapR, hpairs]

private theorem binarySpinalObservationWithSpine_law_eq_of_spineAddress
    {Q R : Measure binarySpinal_CriticalMarkedField}
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (spineAddress : (ℕ → ℕ) → ℕ → Address)
    (haddress : ∀ spine n,
      spineAddress spine n = binarySpinal_criticalSpineAddress spine n)
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ spineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw)
    (hR : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A →
      R {m | m.1 ∈ A ∧ spineAddress m.2 n = u} =
        ∫⁻ ω in A, W n ω u ∂fieldLaw sharedShiftCriticalBinaryLaw) :
    Q.map binarySpinalObservationWithSpine = R.map binarySpinalObservationWithSpine := by
  exact binarySpinalObservationWithSpine_law_eq W
    (fun n u A hA => by simpa only [haddress] using hQ n u A hA)
    (fun n u A hA => by simpa only [haddress] using hR n u A hA)

end BGW.BranchingRandomWalk
