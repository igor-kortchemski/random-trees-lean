/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.FinitePoissonCuts

/-! Narrow consumers of the finite-span Poisson-cut and deterministic restriction interfaces. -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

open BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.Fragmentation.FiniteCuts
open BGW.MetricMeasure BGW.Probability

/-- Atomic intensity: the Dirac sum and positive-probability length-two fiber are non-vacuous,
and every such realization has two units of mass. -/
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure Unit) (points : Ω → Σ k : ℕ, Fin k → Unit),
      Measurable points ∧ IsPoissonRandomMeasure P ξ (2 • Measure.dirac ()) ∧
      (∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) ∧
      P {ω | (points ω).1 = 2} = poissonMeasure 2 {2} ∧
      0 < P {ω | (points ω).1 = 2} ∧
      ∀ᵐ ω ∂P, (points ω).1 = 2 → ξ ω = 2 • Measure.dirac () := by
  classical
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints⟩ :=
    exists_isPoissonRandomMeasure (2 • Measure.dirac ())
  let L : Ω → ℕ := fun ω => (points ω).1
  have hmL : Measurable L := by
    have hfst : Measurable (fun x : (Σ k : ℕ, Fin k → Unit) => x.1) := by
      intro A hA
      exact MeasurableSpace.measurableSet_iInf.mpr fun n => by
        change MeasurableSet ((fun _ : Fin n → Unit => n) ⁻¹' A)
        exact measurable_const hA
    exact hfst.comp hm
  have heval : (fun ω => ⌊ENNReal.toNNReal (ξ ω univ)⌋₊) =ᵐ[P] L := by
    filter_upwards [hpoints] with ω hω
    rw [hω, Measure.coe_finsetSum, Finset.sum_apply]
    simp [L]
  have hrate : ((2 • Measure.dirac () : Measure Unit) univ) = 2 := by
    simp [two_nsmul, one_add_one_eq_two]
  have law := hξ.poisson univ MeasurableSet.univ (by simp [hrate])
  rw [Measure.map_congr heval, hrate] at law
  have htwo := congrArg (fun μ : Measure ℕ => μ {2}) law
  rw [Measure.map_apply hmL (measurableSet_singleton _)] at htwo
  have hset : L ⁻¹' ({2} : Set ℕ) = {ω | (points ω).1 = 2} := by
    ext ω
    simp [L]
  have hp2 : P {ω | (points ω).1 = 2} = poissonMeasure 2 {2} := by
    rwa [hset, ENNReal.toNNReal_ofNat] at htwo
  refine ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints, hp2, ?_, ?_⟩
  · rw [hp2, poissonMeasure_singleton]
    positivity
  · filter_upwards [hpoints] with ω hω hlen
    rw [hω]
    have hone (i : Fin (points ω).1) : (points ω).2 i = () := Subsingleton.elim _ _
    simp [hone, hlen]

/-- Zero intensity gives an almost surely empty enumeration and zero random measure, even for an
empty mark space. -/
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure Empty) (points : Ω → Σ k : ℕ, Fin k → Empty),
      Measurable points ∧ IsPoissonRandomMeasure P ξ 0 ∧
      (∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) ∧
      ∀ᵐ ω ∂P, (points ω).1 = 0 ∧ ξ ω = 0 := by
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints⟩ :=
    exists_isPoissonRandomMeasure (0 : Measure Empty)
  refine ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints, ?_⟩
  filter_upwards [hpoints] with ω hω
  have hz : (points ω).1 = 0 := by
    by_contra hn
    exact (points ω).2 ⟨0, Nat.pos_of_ne_zero hn⟩ |>.elim
  refine ⟨hz, ?_⟩
  rw [hω]
  simp [hz]

private lemma unitStickLength :
    stickLength (distanceMatrix 2 (![0, 1] : Fin 2 → ℝ)) 0 = 1 := by
  unfold stickLength
  simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {((0, 0))} by decide,
    Finset.inf'_singleton]
  norm_num [distanceMatrix, Real.dist_eq]

/-- Unit-stick rate: real samples `0,1` give total time-length mass `T`. -/
example (T : ℝ≥0) :
    timeLengthIntensity T (distanceMatrix 2 (![0, 1] : Fin 2 → ℝ)) univ =
      (T : ℝ≥0∞) := by
  rw [timeLengthIntensity_univ]
  rw [Fin.sum_univ_one, unitStickLength]
  simp

/-- The constructed unit-stick process has the promised zero-count and positive-count
probabilities. -/
example (T : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
      (points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)),
      Measurable points ∧
      IsPoissonRandomMeasure P ξ
        (timeLengthIntensity T (distanceMatrix 2 (![0, 1] : Fin 2 → ℝ))) ∧
      (∀ᵐ ω ∂P, ξ ω = ∑ i : Fin (points ω).1, Measure.dirac ((points ω).2 i)) ∧
      P {ω | natCount (ξ ω) univ = 0} = ENNReal.ofReal (Real.exp (-(T : ℝ))) ∧
      P {ω | natCount (ξ ω) univ ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-(T : ℝ))) ∧
      (0 < T → 0 < P {ω | natCount (ξ ω) univ ≠ 0}) := by
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints, _, hlaw, _, _, _⟩ :=
    exists_finitePoissonCuts (n := 0) T (distanceMatrix 2 (![0, 1] : Fin 2 → ℝ))
  let _ : IsProbabilityMeasure P := hP
  let N : Ω → ℕ := fun ω => natCount (ξ ω) univ
  have hN : Measurable N := by
    apply Measurable.nat_floor
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable).ennreal_toNNReal
  change P.map N = _ at hlaw
  rw [Fin.sum_univ_one, unitStickLength, Real.toNNReal_one, mul_one] at hlaw
  have hzero : P (N ⁻¹' {0}) = ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
    rw [← Measure.map_apply hN (measurableSet_singleton _), hlaw, poissonMeasure_singleton]
    simp
  have hnzero : P {ω | N ω ≠ 0} = 1 - ENNReal.ofReal (Real.exp (-(T : ℝ))) := by
    change P (N ⁻¹' {0})ᶜ = _
    rw [measure_compl (hN (measurableSet_singleton _)) (measure_ne_top _ _), hzero, measure_univ]
  refine ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hpoints, hzero, hnzero, ?_⟩
  intro hT
  rw [hnzero, tsub_pos_iff_lt]
  have hexp : Real.exp (-(T : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_neg_of_pos hT)
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hexp

/-- No cuts lie on a nonpositive-length stick, regardless of the enumeration. -/
example {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (points : List (ℝ≥0 × (ℕ × ℝ))) (k : Fin n) (hk : stickLength D k ≤ 0) :
    cutsOfPoints D points k = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  linarith [c.offset_pos, c.offset_lt_length]

/-- A newest sample at a retained old cut does not survive; the fixture uses `cutsOfPoints`. -/
example :
    let D := distanceMatrix 3 (![0, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ)
    let C := cutsOfPoints D [(1, (0, (1 / 2 : ℝ)))]
    stickLength D (Fin.last 1) = 0 ∧ ¬SampleSurvives C (Fin.last 2) ∧
      ∃ c : StickCut D 0, c.offset = 1 / 2 ∧ c ∈ C 0 ∧
        restrictStickCut c ∈ restrictCutFamily C 0 := by
  let D := distanceMatrix 3 (![0, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ)
  let C := cutsOfPoints D [(1, (0, (1 / 2 : ℝ)))]
  have hnew : stickLength D (Fin.last 1) = 0 := by
    apply le_antisymm
    · unfold stickLength
      apply le_trans (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 2), Fin.last 1)))
      have hi : (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt (Fin.last 1).isLt))
          (Fin.last 1) : Fin 3) = 1 := by rfl
      simp only [hi]
      norm_num [D, distanceMatrix, Real.dist_eq]
    · exact stickLength_distanceMatrix_nonneg _ _
  let c : StickCut D 0 := ⟨1 / 2, by positivity, by
    unfold stickLength
    simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {((0, 0))} by decide,
      Finset.inf'_singleton]
    norm_num [D, distanceMatrix, Real.dist_eq]⟩
  have hc : c ∈ C 0 := by
    apply (mem_cutFamilyOfOffsets c).mpr
    simp [c]
  refine ⟨hnew, ?_, c, rfl, hc, ?_⟩
  · intro hsurv
    have hdist := hsurv 0 c hc
    apply hdist
    norm_num [cutDistanceToSample, rawCutDistanceToSample, rawCutHeight, rootGromovProduct,
      D, distanceMatrix, c, Real.dist_eq, min_def]
  · exact (mem_restrictCutFamily C (restrictStickCut (D := D) (i := (0 : Fin 1)) c)).mpr
      ⟨c, hc, rfl⟩

/-- The concrete one-step fixture exercises both the old cut and the zero-length newest stick. -/
example :
    let D := distanceMatrix 3 (![0, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ)
    let points : List (ℝ≥0 × (ℕ × ℝ)) :=
      [(1, (0, (1 / 2 : ℝ))), (2, (1, (1 / 4 : ℝ)))]
    cutsOfPoints D points 1 = ∅ ∧ cutsOfPoints D points 0 ≠ ∅ ∧
      cutsOfPoints (restrictMatrix D) (points.filter fun p => p.2.1 < 1) =
        restrictCutFamily (cutsOfPoints D points) := by
  let D := distanceMatrix 3 (![0, 1, (1 / 2 : ℝ)] : Fin 3 → ℝ)
  let points : List (ℝ≥0 × (ℕ × ℝ)) :=
    [(1, (0, (1 / 2 : ℝ))), (2, (1, (1 / 4 : ℝ)))]
  have hnew : stickLength D (Fin.last 1) = 0 := by
    apply le_antisymm
    · unfold stickLength
      apply le_trans (Finset.inf'_le _ (Finset.mem_univ ((0 : Fin 2), Fin.last 1)))
      have hi : (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt (Fin.last 1).isLt))
          (Fin.last 1) : Fin 3) = 1 := by rfl
      simp only [hi]
      norm_num [D, distanceMatrix, Real.dist_eq]
    · exact stickLength_distanceMatrix_nonneg _ _
  have hempty : cutsOfPoints D points 1 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    have hlen : stickLength D 1 = 0 := by simpa using hnew
    linarith [c.offset_pos, c.offset_lt_length]
  have hcut : cutsOfPoints D points 0 ≠ ∅ := by
    let c : StickCut D 0 := ⟨1 / 2, by positivity, by
      unfold stickLength
      simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {((0, 0))} by decide,
      Finset.inf'_singleton]
      norm_num [D, distanceMatrix, Real.dist_eq]⟩
    apply Finset.nonempty_iff_ne_empty.mp
    exact ⟨c, (mem_cutFamilyOfOffsets c).mpr (by simp [points, c])⟩
  exact ⟨hempty, hcut, cutsOfPoints_restrict D points⟩

/-- A consumer extracts the old PRM, filtered Dirac representation and cut restriction
on one space. -/
example {n : ℕ} (T : ℝ≥0) (D : Fin (n + 2) → Fin (n + 2) → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
      (points : Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)),
      Measurable points ∧ IsPoissonRandomMeasure P ξ (timeLengthIntensity T D) ∧
      IsPoissonRandomMeasure P (fun ω => (ξ ω).restrict {p | p.2.1 < n})
        (timeLengthIntensity T (restrictMatrix D)) ∧
      (∀ᵐ ω ∂P, (ξ ω).restrict {p | p.2.1 < n} =
        ∑ i : Fin (points ω).1,
          if ((points ω).2 i).2.1 < n then Measure.dirac ((points ω).2 i) else 0) ∧
      ∀ ω, cutsOfPoints (restrictMatrix D)
          ((List.ofFn (points ω).2).filter fun p => p.2.1 < n) =
        restrictCutFamily (cutsOfPoints D (List.ofFn (points ω).2)) := by
  obtain ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, _, _, _, hold, hfiltered, hcuts⟩ :=
    exists_finitePoissonCuts T D
  exact ⟨Ω, mΩ, P, hP, ξ, points, hm, hξ, hold, hfiltered, hcuts⟩

/-- Sole-import consumer: total time-length intensity is time times skeletal length. -/
example {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} (h4 : FourPoint X) (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ)
    (x : Fin (n + 1) → X) (T : ℝ≥0) :
    timeLengthIntensity T (distanceMatrix (n + 1) x) univ =
      (T : ℝ≥0∞) * lengthMeasure X (span x) := by
  rw [timeLengthIntensity_univ, lengthMeasure_span h4 hseg]

end
