/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxSelection

/-!
# Observation-law uniqueness for tilted spinal changes

Finite generation observations and marked addresses determine the complete marked observation
law. Spine selection therefore determines that law, and with it the law of the marked positions.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasurableSpace Set
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.Probability BGW.LocallyFinite

private local instance tscObservationAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscObservationAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

private abbrev TscObservation := Address → CriticalObservedReproduction

private def tscObservationPairAt (n : ℕ) (m : CriticalMarkedField) : TscObservation × Address :=
  (criticalGenerationRestriction n m.1, criticalSpineAddress m.2 n)

private def tscObservationPairSequence (m : CriticalMarkedField) :
    ℕ → TscObservation × Address :=
  fun n => tscObservationPairAt n m

private theorem tscMeasurableObservationPairAt (n : ℕ) :
    Measurable (tscObservationPairAt n) := by
  exact (measurable_tscGenerationRestriction n).comp measurable_fst |>.prodMk
    ((measurable_tscSpineAddress n).comp measurable_snd)

private theorem tscMeasurableObservationPairSequence :
    Measurable tscObservationPairSequence := by
  exact Measurable.of_eval fun n => tscMeasurableObservationPairAt n

private theorem tscObservationPairAt_map_eq
    {Q P : Measure CriticalMarkedField} [IsProbabilityMeasure Q]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R)
    (hP : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      P {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R)
    (n : ℕ) : Q.map (tscObservationPairAt n) = P.map (tscObservationPairAt n) := by
  let C : Set (Set TscObservation) := {A | MeasurableSet A}
  let D : Set (Set Address) := Set.range fun u : Address => ({u} : Set Address)
  let G : Set (Set (TscObservation × Address)) := Set.image2 (· ×ˢ ·) C D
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
  have hgen : (inferInstance : MeasurableSpace (TscObservation × Address)) =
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
  have hcover : (⋃ i : ℕ, (Set.univ : Set TscObservation) ×ˢ {e i}) =
      (Set.univ : Set (TscObservation × Address)) := by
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
    (fun i => (Set.univ : Set TscObservation) ×ˢ {e i}) hgen hpi hcover
    (fun i => mem_image2_of_mem
      (show Set.univ ∈ C from by
        change MeasurableSet (Set.univ : Set TscObservation)
        exact MeasurableSet.univ)
      (show {e i} ∈ D from ⟨e i, rfl⟩))
    (fun i => (measure_ne_top _ _))
  rintro S ⟨A, hAC, B, hBD, hS⟩
  subst S
  rcases hBD with ⟨u, hB⟩
  change {u} = B at hB
  subst B
  change MeasurableSet A at hAC
  have hA' : MeasurableSet[criticalGenerationMeasurableSpace n]
      (criticalGenerationRestriction n ⁻¹' A) :=
    measurableSet_tsc_preimage_comap _ _ hAC
  rw [Measure.map_apply (tscMeasurableObservationPairAt n)
    (MeasurableSet.prod hAC (measurableSet_singleton u))]
  conv_rhs =>
    rw [Measure.map_apply (tscMeasurableObservationPairAt n)
      (MeasurableSet.prod hAC (measurableSet_singleton u))]
  change Q {m | m.1 ∈ criticalGenerationRestriction n ⁻¹' A ∧
      criticalSpineAddress m.2 n = u} =
    P {m | m.1 ∈ criticalGenerationRestriction n ⁻¹' A ∧ criticalSpineAddress m.2 n = u}
  rw [hQ n u _ hA', hP n u _ hA']

private def tscMaskObservation (n : ℕ) (o : TscObservation) : TscObservation :=
  fun u => if u.length < n then o u else Sum.inr ()

private theorem tscMeasurableMaskObservation (n : ℕ) :
    Measurable (tscMaskObservation n) := by
  apply Measurable.of_eval
  intro u
  by_cases hu : u.length < n
  · simpa [tscMaskObservation, hu] using (measurable_pi_apply u :
      Measurable fun o : TscObservation => o u)
  · simp [tscMaskObservation, hu]

private theorem tscMaskGenerationRestriction (k n : ℕ) (hkn : k ≤ n)
    (ω : ReproductionField) :
    tscMaskObservation k (criticalGenerationRestriction n ω) =
      criticalGenerationRestriction k ω := by
  funext u
  by_cases hp : Present (tree ω) u <;> by_cases hu : u.length < k
  · have hun : u.length < n := lt_of_lt_of_le hu hkn
    simp [tscMaskObservation, criticalGenerationRestriction, hp, hu, hun]
  · simp [tscMaskObservation, criticalGenerationRestriction, hp, hu]
  · simp [tscMaskObservation, criticalGenerationRestriction, hp, hu]
  · simp [tscMaskObservation, criticalGenerationRestriction, hp, hu]

private def tscFiniteCylinderRestrict {ι γ : Type*} (F : Finset ι) (x : ι → γ) :
    ↥F → γ := fun i => x i.1

private theorem tscMeasurableFiniteCylinderRestrict {ι γ : Type*} [MeasurableSpace γ]
    (F : Finset ι) : Measurable (tscFiniteCylinderRestrict (γ := γ) F) :=
  Measurable.of_eval fun i => measurable_pi_apply i.1

private theorem tscMeasureExtOfFiniteCylinderRestrict {ι γ : Type*} [MeasurableSpace γ]
    {μ ν : Measure (ι → γ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ F : Finset ι,
      μ.map (tscFiniteCylinderRestrict (γ := γ) F) =
        ν.map (tscFiniteCylinderRestrict (γ := γ) F)) : μ = ν := by
  let C : Set (Set (ι → γ)) := {B | ∃ (F : Finset ι) (S : Set (↥F → γ)),
    MeasurableSet S ∧ tscFiniteCylinderRestrict F ⁻¹' S = B}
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
    simp only [Set.mem_inter_iff, Set.mem_preimage, tscFiniteCylinderRestrict, f, g]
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
      exact tscMeasurableFiniteCylinderRestrict F hS
  · exact hpi
  · intro B hB
    obtain ⟨F, S, hS, rfl⟩ := hB
    rw [← Measure.map_apply (tscMeasurableFiniteCylinderRestrict F) hS,
      ← Measure.map_apply (tscMeasurableFiniteCylinderRestrict F) hS, h F]
  · simp

private theorem tscPairSequence_map_eq
    {Q P : Measure CriticalMarkedField} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R)
    (hP : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      P {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R) :
    Q.map tscObservationPairSequence = P.map tscObservationPairSequence := by
  apply tscMeasureExtOfFiniteCylinderRestrict
  intro F
  rw [Measure.map_map (tscMeasurableFiniteCylinderRestrict F)
    tscMeasurableObservationPairSequence,
    Measure.map_map (tscMeasurableFiniteCylinderRestrict F)
      tscMeasurableObservationPairSequence]
  let N : ℕ := F.sup (fun k : ℕ => k)
  let g : TscObservation × Address → ↥F → TscObservation × Address := fun p i =>
    (tscMaskObservation i.1 p.1, p.2.take i.1)
  have hg : Measurable g := Measurable.of_eval fun i =>
    ((tscMeasurableMaskObservation i.1).comp measurable_fst).prodMk
      ((measurable_of_countable (fun u : Address => u.take i.1)).comp measurable_snd)
  have hp : Measurable (tscObservationPairAt N) := tscMeasurableObservationPairAt N
  have hpair := tscObservationPairAt_map_eq W hQ hP N
  calc
    Q.map (fun m => tscFiniteCylinderRestrict F (tscObservationPairSequence m)) =
        Q.map (g ∘ tscObservationPairAt N) := by
          apply Measure.map_congr
          filter_upwards [] with m
          funext i
          have hi : i.1 ∈ F := i.2
          have hle : i.1 ≤ N := by
            change i.1 ≤ F.sup (fun k : ℕ => k)
            exact Finset.le_sup (f := fun k : ℕ => k) hi
          simp only [Function.comp_apply, tscFiniteCylinderRestrict, g,
            tscObservationPairSequence, tscObservationPairAt]
          rw [tscMaskGenerationRestriction i.1 N hle, take_criticalSpineAddress m.2 hle]
    _ = (Q.map (tscObservationPairAt N)).map g := (Measure.map_map hg hp).symm
    _ = (P.map (tscObservationPairAt N)).map g := congrArg (fun μ => μ.map g) hpair
    _ = P.map (g ∘ tscObservationPairAt N) := Measure.map_map hg hp
    _ = P.map (fun m => tscFiniteCylinderRestrict F (tscObservationPairSequence m)) := by
          apply Measure.map_congr
          filter_upwards [] with m
          funext i
          have hi : i.1 ∈ F := i.2
          have hle : i.1 ≤ N := by
            change i.1 ≤ F.sup (fun k : ℕ => k)
            exact Finset.le_sup (f := fun k : ℕ => k) hi
          simp only [Function.comp_apply, tscFiniteCylinderRestrict, g,
            tscObservationPairSequence, tscObservationPairAt]
          rw [tscMaskGenerationRestriction i.1 N hle, take_criticalSpineAddress m.2 hle]

private def tscObservationFromPairSequence (z : ℕ → TscObservation × Address) :
    ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ) :=
  (fun n => (z n).1, fun n => ((z (n + 1)).2.reverse.headD 0))

private theorem tscMeasurableObservationFromPairSequence :
    Measurable tscObservationFromPairSequence := by
  have hlast : Measurable (fun p : TscObservation × Address => p.2.reverse.headD 0) :=
    measurable_from_prod_countable_left fun u =>
      (measurable_const : Measurable fun _ : TscObservation => u.reverse.headD 0)
  exact (Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply n)).prodMk
    (Measurable.of_eval fun n => hlast.comp (measurable_pi_apply (n + 1)))

private theorem tscObservationFromPairSequence_pairSequence (m : CriticalMarkedField) :
    tscObservationFromPairSequence (tscObservationPairSequence m) =
      criticalMarkedObservation m := by
  cases m with
  | mk ω spine =>
    apply Prod.ext
    · funext n
      rfl
    · funext n
      simp [tscObservationFromPairSequence, tscObservationPairSequence,
        tscObservationPairAt, criticalMarkedObservation, criticalSpineAddress_succ]

/-- Spine selection with a common weight determines the marked observation law. -/
private theorem tscObservationLaw_eq
    {Q P : Measure CriticalMarkedField} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (W : ℕ → ReproductionField → Address → ℝ≥0∞)
    (hQ : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R)
    (hP : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      P {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∫⁻ ω in A, W n ω u ∂fieldLaw R) :
    Q.map criticalMarkedObservation = P.map criticalMarkedObservation := by
  have hpairs := tscPairSequence_map_eq W hQ hP
  have hmap (M : Measure CriticalMarkedField) : M.map criticalMarkedObservation =
      (M.map tscObservationPairSequence).map tscObservationFromPairSequence := by
    rw [Measure.map_map tscMeasurableObservationFromPairSequence
      tscMeasurableObservationPairSequence]
    apply Measure.map_congr
    filter_upwards [] with m
    exact (tscObservationFromPairSequence_pairSequence m).symm
  rw [hmap Q, hmap P, hpairs]

/-- Root selection with the tilted vertex weight forces total mass one. -/
private theorem tsc_isProbabilityMeasure_of_selection (ρ x : ℝ) (Q : Measure CriticalMarkedField)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R) :
    IsProbabilityMeasure Q := by
  refine ⟨?_⟩
  have h := hsel 0 [] Set.univ (@MeasurableSet.univ _ (criticalGenerationMeasurableSpace 0))
  have hset : {m : CriticalMarkedField | m.1 ∈ Set.univ ∧ criticalSpineAddress m.2 0 = []} =
      Set.univ := by
    ext m
    simp [criticalSpineAddress]
  rw [hset] at h
  rw [h, Measure.restrict_univ]
  simp [tscVertexWeight]

private theorem tsc_tiltedLaw_observation_eq (hI : exponentialIntensity R ρ = 1) (x : ℝ)
    (Q : Measure CriticalMarkedField)
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R) :
    Q.map criticalMarkedObservation = (tscTiltedLaw R ρ hI).map criticalMarkedObservation := by
  let _ : IsProbabilityMeasure Q := tsc_isProbabilityMeasure_of_selection ρ x Q hsel
  let _ : IsProbabilityMeasure (tscTiltedLaw R ρ hI) := tscTiltedLaw_probability hI
  exact tscObservationLaw_eq (tscVertexWeight ρ x) hsel
    (tsc_tiltedLaw_generation_selection hI x)

/-! ### Positions read from observations -/

private abbrev TscMarkedObservation :=
  ((n : ℕ) → Address → CriticalObservedReproduction) × (ℕ → ℕ)

private def tscObservedSpinePositions (x : ℝ) (o : TscMarkedObservation) (n : ℕ) : ℝ :=
  tscObservedPosition x (o.1 n) (criticalSpineAddress o.2 n)

private theorem measurable_tscObservedSpinePositions (x : ℝ) :
    Measurable (tscObservedSpinePositions x) := by
  apply Measurable.of_eval
  intro n
  have hp : Measurable (fun p : TscObservation × Address =>
      tscObservedPosition x p.1 p.2) :=
    measurable_from_prod_countable_left fun u =>
      (measurable_tscObservedPosition u).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable (fun o : TscMarkedObservation => (o.1 n, criticalSpineAddress o.2 n)) :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      ((measurable_tscSpineAddress n).comp measurable_snd)
  exact hp.comp hm

private theorem tscObservedSpinePositions_eq (x : ℝ) (m : CriticalMarkedField)
    (hray : ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n)) :
    tscObservedSpinePositions x (criticalMarkedObservation m) =
      fun n => criticalMarkedPosition x m n := by
  funext n
  exact tsc_observedPosition_generation n _ (length_criticalSpineAddress m.2 n).le
    x m.1 (hray n)

private theorem tsc_map_positions_of_observation (x : ℝ)
    (Q P : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hP : ∀ᵐ m ∂P, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hobs : Q.map criticalMarkedObservation = P.map criticalMarkedObservation) :
    Q.map (fun m n => criticalMarkedPosition x m n) =
      P.map (fun m n => criticalMarkedPosition x m n) := by
  have hfac (M : Measure CriticalMarkedField)
      (hM : ∀ᵐ m ∂M, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n)) :
      M.map (fun m n => criticalMarkedPosition x m n) =
        (M.map criticalMarkedObservation).map (tscObservedSpinePositions x) := by
    rw [Measure.map_map (measurable_tscObservedSpinePositions x)
      measurable_criticalMarkedObservation]
    exact Measure.map_congr (hM.mono fun m hm => (tscObservedSpinePositions_eq x m hm).symm)
  rw [hfac Q hQ, hfac P hP, hobs]

/-- Spine selection and the ray property identify the marked positions with the tilted walk. -/
private theorem tsc_tilted_positions_of_selection (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (Q : Measure CriticalMarkedField)
    (hQ : ∀ᵐ m ∂Q, ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n))
    (hsel : ∀ (n : ℕ) (u : Address) (A : Set ReproductionField),
      MeasurableSet[criticalGenerationMeasurableSpace n] A →
      Q {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
        ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R) :
    letI : IsProbabilityMeasure (tiltedStepLaw R ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one R hI
    Q.map (fun m n => criticalMarkedPosition x m n) =
      (Measure.infinitePi fun _ : ℕ => tiltedStepLaw R ρ).map (walkPositions x) := by
  rw [tsc_map_positions_of_observation x Q (tscTiltedLaw R ρ hI) hQ
    (ae_tscTiltedLaw_ray hI) (tsc_tiltedLaw_observation_eq hI x Q hsel)]
  exact tscTiltedLaw_map_positions hI x

end BGW.BranchingRandomWalk
