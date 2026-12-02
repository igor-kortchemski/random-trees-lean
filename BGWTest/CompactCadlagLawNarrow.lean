/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Levy.CompactCadlagLaw

/-! # Narrow consumer for the compact càdlàg realization theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory
open BGW.Skorokhod

namespace BGW.Probability.Levy

private noncomputable def acceptanceDiracProba (x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac x, inferInstance⟩

private noncomputable def acceptanceZeroSemigroup : ℝ≥0 → ProbabilityMeasure ℝ :=
  fun _ => acceptanceDiracProba 0

private noncomputable def acceptanceDriftSemigroup : ℝ≥0 → ProbabilityMeasure ℝ :=
  fun t => acceptanceDiracProba t

private theorem acceptanceDriftSemigroup_hadd (s t : ℝ≥0) :
    (acceptanceDriftSemigroup (s + t) : Measure ℝ) =
      ((acceptanceDriftSemigroup s : Measure ℝ).prod
        (acceptanceDriftSemigroup t : Measure ℝ)).map (fun p => p.1 + p.2) := by
  simp [acceptanceDriftSemigroup, acceptanceDiracProba, Measure.dirac_prod_dirac]

private theorem acceptanceDriftSemigroup_hcont : Continuous acceptanceDriftSemigroup := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_lintegral]
  intro f
  have hf : Measurable (fun x : ℝ => (f x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal_iff.mpr f.continuous.measurable
  simp only [acceptanceDriftSemigroup, acceptanceDiracProba, ProbabilityMeasure.coe_mk,
    lintegral_dirac' _ hf]
  exact ENNReal.continuous_coe.comp (f.continuous.comp NNReal.continuous_coe)

/-- The zero semigroup supplies laws on both requested horizons, with zero-start, independence,
zero-duration and terminal-law specializations. -/
example :
    ∃ (P0 : ProbabilityMeasure (D ((0 : ℕ) + 1) ℝ))
      (P1 : ProbabilityMeasure (D ((1 : ℕ) + 1) ℝ)),
      (P0 : Measure _).map (fun (p : D ((0 : ℕ) + 1) ℝ) =>
        p ⟨0, le_rfl, by positivity⟩) = Measure.dirac 0 ∧
      (P1 : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) =>
        p ⟨0, le_rfl, by positivity⟩) = Measure.dirac 0 ∧
      iIndepFun (fun (i : Fin 1) (p : D ((1 : ℕ) + 1) ℝ) =>
        p (![⟨0, by norm_num, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩] i.succ) -
          p (![⟨0, by norm_num, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩] i.castSucc))
        (P1 : Measure _) ∧
      (P1 : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) => p ⟨2, by norm_num, by norm_num⟩ -
        p ⟨0, by norm_num, by norm_num⟩) = Measure.dirac 0 ∧
      (P1 : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) => p ⟨0, by norm_num, by norm_num⟩ -
        p ⟨0, by norm_num, by norm_num⟩) = Measure.dirac 0 ∧
      (P0 : Measure _).map (fun (p : D ((0 : ℕ) + 1) ℝ) => p ⟨0, by norm_num, by norm_num⟩ -
        p ⟨0, by norm_num, by norm_num⟩) = Measure.dirac 0 ∧
      (P0 : Measure _).map (fun (p : D ((0 : ℕ) + 1) ℝ) => p ⟨1, by norm_num, by norm_num⟩ -
        p ⟨0, by norm_num, by norm_num⟩) = Measure.dirac 0 := by
  have hzero : (acceptanceZeroSemigroup 0 : Measure ℝ) = Measure.dirac 0 := rfl
  have hadd : ∀ s t, (acceptanceZeroSemigroup (s + t) : Measure ℝ) =
      ((acceptanceZeroSemigroup s : Measure ℝ).prod (acceptanceZeroSemigroup t : Measure ℝ)).map
        (fun p => p.1 + p.2) := by
    intro s t
    simp [acceptanceZeroSemigroup, acceptanceDiracProba, Measure.dirac_prod_dirac]
  obtain ⟨P0, hstart0, hIndep0, hLaw0⟩ :=
    exists_compact_cadlag_convolution_law acceptanceZeroSemigroup hzero hadd continuous_const 0
  obtain ⟨P1, hstart1, hIndep1, hLaw1⟩ :=
    exists_compact_cadlag_convolution_law acceptanceZeroSemigroup hzero hadd continuous_const 1
  let z0 : Set.Icc (0 : ℝ) ((0 : ℕ) + 1) := ⟨0, by norm_num, by norm_num⟩
  let o0 : Set.Icc (0 : ℝ) ((0 : ℕ) + 1) := ⟨1, by norm_num, by norm_num⟩
  let z1 : Set.Icc (0 : ℝ) ((1 : ℕ) + 1) := ⟨0, by norm_num, by norm_num⟩
  let e1 : Set.Icc (0 : ℝ) ((1 : ℕ) + 1) := ⟨2, by norm_num, by norm_num⟩
  let u : Fin (1 + 1) → Set.Icc (0 : ℝ) ((1 : ℕ) + 1) := ![z1, e1]
  have hu : Monotone u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at *
    all_goals exact (show (0 : ℝ) ≤ 2 by norm_num)
  have hi : iIndepFun (fun (i : Fin 1) (p : D ((1 : ℕ) + 1) ℝ) =>
      p (u i.succ) - p (u i.castSucc)) (P1 : Measure _) := hIndep1 1 u hu
  have he : (P1 : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) =>
      p e1 - p z1) = Measure.dirac 0 := by
    simpa [acceptanceZeroSemigroup, acceptanceDiracProba] using
      hLaw1 z1 e1 (show (0 : ℝ) ≤ 2 by norm_num)
  have hd : (P1 : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) =>
      p z1 - p z1) = Measure.dirac 0 := by
    exact hLaw1 z1 z1 le_rfl
  have hz : (P0 : Measure _).map (fun (p : D ((0 : ℕ) + 1) ℝ) =>
      p z0 - p z0) = Measure.dirac 0 := by
    exact hLaw0 z0 z0 le_rfl
  have hto : (P0 : Measure _).map (fun (p : D ((0 : ℕ) + 1) ℝ) =>
      p o0 - p z0) = Measure.dirac 0 := by
    simpa [acceptanceZeroSemigroup, acceptanceDiracProba] using
      hLaw0 z0 o0 (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨P0, P1, hstart0, hstart1, hi, he, hd, hz, hto⟩

/-- A single arbitrary witness on `[0,3]` has independent increments on `0,1,3` and terminal
increment law `ν 2`. -/
example (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) :
    ∃ P : ProbabilityMeasure (D ((2 : ℕ) + 1) ℝ),
      (P : Measure _).map (fun (p : D ((2 : ℕ) + 1) ℝ) =>
        p ⟨0, le_rfl, by positivity⟩) = Measure.dirac 0 ∧
      iIndepFun (fun (i : Fin 2) (p : D ((2 : ℕ) + 1) ℝ) =>
        p (![⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
          ⟨3, by norm_num, by norm_num⟩] i.succ) -
          p (![⟨0, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩,
            ⟨3, by norm_num, by norm_num⟩] i.castSucc)) (P : Measure _) ∧
      (P : Measure _).map (fun (p : D ((2 : ℕ) + 1) ℝ) =>
        p ⟨3, by norm_num, by norm_num⟩ - p ⟨1, by norm_num, by norm_num⟩) =
          (ν 2 : Measure ℝ) := by
  obtain ⟨P, hstart, hIndep, hLaw⟩ :=
    exists_compact_cadlag_convolution_law ν hzero hadd hcont 2
  let t0 : Set.Icc (0 : ℝ) ((2 : ℕ) + 1) := ⟨0, by norm_num, by norm_num⟩
  let t1 : Set.Icc (0 : ℝ) ((2 : ℕ) + 1) := ⟨1, by norm_num, by norm_num⟩
  let t3 : Set.Icc (0 : ℝ) ((2 : ℕ) + 1) := ⟨3, by norm_num, by norm_num⟩
  let u : Fin (2 + 1) → Set.Icc (0 : ℝ) ((2 : ℕ) + 1) := ![t0, t1, t3]
  have hu : Monotone u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [u] at *
    all_goals first
      | exact (show (0 : ℝ) ≤ 1 by norm_num)
      | exact (show (0 : ℝ) ≤ 3 by norm_num)
      | exact (show (1 : ℝ) ≤ 3 by norm_num)
  have hi : iIndepFun (fun (i : Fin 2) (p : D ((2 : ℕ) + 1) ℝ) =>
      p (u i.succ) - p (u i.castSucc)) (P : Measure _) := hIndep 2 u hu
  have he : (P : Measure _).map (fun (p : D ((2 : ℕ) + 1) ℝ) =>
      p t3 - p t1) = (ν 2 : Measure ℝ) := by
    have hd : (⟨t3, t3.2.1⟩ : ℝ≥0) - ⟨t1, t1.2.1⟩ = 2 := by
      apply Subtype.ext
      norm_num [t1, t3]
      norm_cast
    have hl := hLaw t1 t3 (show (1 : ℝ) ≤ 3 by norm_num)
    rw [hd] at hl
    exact hl
  exact ⟨P, hstart, hi, he⟩

/-- The drift semigroup has zero start and the prescribed unit terminal increment. -/
example :
    ∃ P : ProbabilityMeasure (D ((1 : ℕ) + 1) ℝ),
      (P : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) =>
        p ⟨0, le_rfl, by positivity⟩) = Measure.dirac 0 ∧
      (P : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) => p ⟨2, by norm_num, by norm_num⟩ -
        p ⟨1, by norm_num, by norm_num⟩) = Measure.dirac 1 := by
  have hzero : (acceptanceDriftSemigroup 0 : Measure ℝ) = Measure.dirac 0 := rfl
  obtain ⟨P, hstart, hIndep, hLaw⟩ :=
    exists_compact_cadlag_convolution_law acceptanceDriftSemigroup hzero
      acceptanceDriftSemigroup_hadd acceptanceDriftSemigroup_hcont 1
  let t1 : Set.Icc (0 : ℝ) ((1 : ℕ) + 1) := ⟨1, by norm_num, by norm_num⟩
  let t2 : Set.Icc (0 : ℝ) ((1 : ℕ) + 1) := ⟨2, by norm_num, by norm_num⟩
  have hle : t1 ≤ t2 := show (1 : ℝ) ≤ 2 by norm_num
  have he : (P : Measure _).map (fun (p : D ((1 : ℕ) + 1) ℝ) =>
      p t2 - p t1) = Measure.dirac 1 := by
    have hd : (⟨t2, t2.2.1⟩ : ℝ≥0) - ⟨t1, t1.2.1⟩ = 1 := by
      apply Subtype.ext
      norm_num [t1, t2]
    have hl := hLaw t1 t2 hle
    rw [hd] at hl
    exact hl
  exact ⟨P, hstart, he⟩

end BGW.Probability.Levy
