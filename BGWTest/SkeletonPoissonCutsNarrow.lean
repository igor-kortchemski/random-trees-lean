/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Fragmentation.SkeletonPoissonCuts

/-!
Narrow-consumer test for [KortchemskiThevenin2023]:

1. With samples `![0,0,1]` at time one, check prefix masses zero, zero, and one,
   the zero block and its restriction, and both the prefix-two and global count laws.
2. With infinitely many unit sticks at time one, check the global and prefix masses,
   independent Poisson-one block counts and measurable finite prefix enumerations.
   On the same witness, test counting, Poisson laws and independence for two disjoint
   half-rate sets that each meet every block. The slice on stick `k` uses times
   `(0, (1/2)^(k+1)]` and one of the open offset intervals `(0,1/2)`, `(1/2,1)`.
3. Two timestamps at one offset retain two Dirac atoms and give one geometric cut.
   For `![0,1,2]`, restrict prefix two to prefix one and check its count law,
   filtered Dirac sum, enumeration permutation, cut restriction and projected simplicity.
4. At time zero with infinitely many unit sticks, check zero mass, the rate-zero
   law and empty enumerations. At time one, recover the intensity for a raw matrix
   with all entries `-2` from the first length `-1`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open BGW.ContinuumTrees.RealTree BGW.Fragmentation BGW.Fragmentation.FiniteCuts
open BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators

private abbrev Point := ℝ≥0 × (ℕ × ℝ)
private abbrev Samples := Σ k : ℕ, Fin k → Point
private abbrev UnitLengths : ℕ → ℝ := fun _ => 1
private abbrev repeatedLengths (k : ℕ) : ℝ := if k = 1 then 1 else 0

private lemma castLE_one {h : 2 ≤ 3} : (Fin.castLE h (1 : Fin 2) : Fin 3) = 1 := rfl

private lemma repeated_compatible (i : Fin 2) :
    repeatedLengths i = stickLength (distanceMatrix 3 (![0, 0, 1] : Fin 3 → ℝ)) i := by
  fin_cases i
  · unfold stickLength
    simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} by decide,
      Finset.inf'_singleton]
    norm_num [distanceMatrix, Real.dist_eq, repeatedLengths]
  · symm
    unfold stickLength
    apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2))).trans_eq ?_
      norm_num [distanceMatrix, Real.dist_eq, repeatedLengths]
    · apply Finset.le_inf'
      rintro ⟨a, b⟩ _
      fin_cases a <;> fin_cases b <;>
        norm_num [castLE_one, distanceMatrix, Real.dist_eq, repeatedLengths]

private lemma repeated_mass : stickExhaustionIntensity 1 repeatedLengths univ = 1 := by
  rw [stickExhaustionIntensity_univ, tsum_eq_single 1]
  · norm_num [repeatedLengths]
  · intro k hk
    simp [repeatedLengths, hk]

example : stickExhaustionIntensity 1 repeatedLengths (stickExhaustionPrefix 0) = 0 ∧
    stickExhaustionIntensity 1 repeatedLengths (stickExhaustionPrefix 1) = 0 ∧
    stickExhaustionIntensity 1 repeatedLengths (stickExhaustionPrefix 2) = 1 ∧
    stickExhaustionIntensity 1 repeatedLengths (stickExhaustionBlock 0) = 0 ∧
    (stickExhaustionIntensity 1 repeatedLengths).restrict (stickExhaustionBlock 0) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, stickExhaustionIntensity_restrict_block_of_nonpos 1 _ (by
    norm_num [repeatedLengths])⟩
  all_goals norm_num [stickExhaustionIntensity_prefix, stickExhaustionIntensity_block,
    repeatedLengths, Fin.sum_univ_two]

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure Point),
    P.map (fun ω => natCount ((ξ ω).restrict (stickExhaustionPrefix 2)) univ) =
      poissonMeasure 1 ∧
    P.map (fun ω => natCount (ξ ω) univ) = poissonMeasure 1 := by
  obtain ⟨Ω, mΩ, P, _, ξ, _, hξ, _, _, _, _⟩ :=
    exists_stickExhaustionPoissonCuts 1 repeatedLengths
  refine ⟨Ω, mΩ, P, ξ, ?_, ?_⟩
  · have h := map_natCount_stickExhaustionPrefix hξ _ repeated_compatible
    simpa [← repeated_compatible, Fin.sum_univ_two, repeatedLengths] using h
  · have h := hξ.poisson univ MeasurableSet.univ (by rw [repeated_mass]; exact ENNReal.one_lt_top)
    simpa [natCount, repeated_mass] using h

example : stickExhaustionIntensity 1 UnitLengths univ = ∞ := by
  simp [stickExhaustionIntensity_univ]

example (n : ℕ) :
    stickExhaustionIntensity 1 UnitLengths (stickExhaustionPrefix n) = n := by
  simp [stickExhaustionIntensity_prefix]

private noncomputable def window (k : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (k + 1)
private def slice (a b : ℝ) (k : ℕ) : Set Point := Ioc 0 (window k) ×ˢ ({k} ×ˢ Ioo a b)
private def band (a b : ℝ) : Set Point := ⋃ k, slice a b k

private lemma slice_measurable (a b : ℝ) (k : ℕ) : MeasurableSet (slice a b k) :=
  measurableSet_Ioc.prod ((measurableSet_singleton k).prod measurableSet_Ioo)

private lemma band_measurable (a b : ℝ) : MeasurableSet (band a b) :=
  MeasurableSet.iUnion (slice_measurable a b)

private lemma band_meets {a b : ℝ} (hab : a < b) (k : ℕ) :
    ((band a b) ∩ stickExhaustionBlock k).Nonempty := by
  refine ⟨(window k, k, (a + b) / 2), mem_iUnion.mpr ⟨k, ?_⟩, by simp⟩
  exact ⟨⟨by unfold window; positivity, le_rfl⟩, rfl, by linarith, by linarith⟩

private lemma band_mass {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : b - a = 1 / 2) :
    stickExhaustionIntensity 1 UnitLengths (band a b) = 2⁻¹ := by
  let μ (k : ℕ) := (lebNN.restrict (Ioc 0 1)).prod
    ((Measure.dirac k).prod (volume.restrict (Ioo (0 : ℝ) 1)))
  change Measure.sum μ (band a b) = _
  rw [Measure.sum_apply _ (band_measurable a b)]
  have hdisj : Pairwise (fun i j => Disjoint (slice a b i) (slice a b j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (hi.2.1.symm.trans hj.2.1)
  have hterm (k j : ℕ) : μ k (slice a b j) =
      if k = j then ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) * 2⁻¹ else 0 := by
    have ht : window j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have ho : Ioo a b ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
    dsimp only [μ, slice]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right ht), lebNN_Ioc,
      Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr ho, Real.volume_Ioo, hab]
    by_cases h : k = j
    · subst j
      simp [window, ENNReal.coe_inv, ENNReal.inv_pow]
    · simp [h]
  have hmass (k : ℕ) : μ k (band a b) = ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) * 2⁻¹ := by
    rw [band, measure_iUnion hdisj (slice_measurable a b), tsum_eq_single k]
    · simp [hterm]
    · intro j hj
      simp [hterm, Ne.symm hj]
  simp_rw [hmass]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  rw [ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]

private def bands : Fin 2 → Set Point := ![band 0 (1 / 2), band (1 / 2) 1]

private lemma bands_measurable (i : Fin 2) : MeasurableSet (bands i) := by
  fin_cases i <;> exact band_measurable _ _

private lemma bands_mass (i : Fin 2) :
    stickExhaustionIntensity 1 UnitLengths (bands i) = 2⁻¹ := by
  fin_cases i <;> apply band_mass <;> norm_num

private lemma bands_disjoint {i j : Fin 2} (h : i ≠ j) : Disjoint (bands i) (bands j) := by
  have hd : Disjoint (band 0 (1 / 2)) (band (1 / 2) 1) := by
    apply disjoint_left.mpr
    intro p hleft hright
    obtain ⟨_, hl⟩ := mem_iUnion.mp hleft
    obtain ⟨_, hr⟩ := mem_iUnion.mp hright
    exact (not_lt_of_ge hr.2.2.1.le) hl.2.2.2
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact hd | exact hd.symm

example (i : Fin 2) (k : ℕ) : (bands i ∩ stickExhaustionBlock k).Nonempty := by
  fin_cases i <;> apply band_meets <;> norm_num

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (ξ : Ω → Measure Point) (points : ℕ → Ω → Samples),
    (∀ n, Measurable (points n)) ∧
    (∀ᵐ ω ∂P, ∀ n, (ξ ω).restrict (stickExhaustionPrefix n) =
      ∑ i : Fin (points n ω).1, Measure.dirac ((points n ω).2 i)) ∧
    iIndepFun (fun k ω => natCount ((ξ ω).restrict (stickExhaustionBlock k)) univ) P ∧
    (∀ k, P.map (fun ω => natCount ((ξ ω).restrict (stickExhaustionBlock k)) univ) =
      poissonMeasure 1) ∧
    (∀ i, ∀ᵐ ω ∂P, ∃ L : List Point,
      (ξ ω).restrict (bands i) = (L.map Measure.dirac).sum) ∧
    (∀ i, P.map (fun ω => natCount (ξ ω) (bands i)) = poissonMeasure (2⁻¹)) ∧
    iIndepFun (fun i ω => natCount (ξ ω) (bands i)) P := by
  obtain ⟨Ω, mΩ, P, _, ξ, points, hξ, hind, hm, hr, _⟩ :=
    exists_stickExhaustionPoissonCuts 1 UnitLengths
  have hf (i : Fin 2) : stickExhaustionIntensity 1 UnitLengths (bands i) < ⊤ := by
    rw [bands_mass]
    simp
  refine ⟨Ω, mΩ, P, ξ, points, hm, hr, ?_, ?_, ?_, ?_, ?_⟩
  · exact hind.comp (fun _ ν => natCount ν univ) fun _ =>
      ((Measure.measurable_coe MeasurableSet.univ).ennreal_toNNReal).nat_floor
  · intro k
    have hmass : stickExhaustionIntensity 1 UnitLengths (stickExhaustionBlock k) = 1 := by
      simp [stickExhaustionIntensity_block]
    have h := hξ.poisson _ (measurableSet_stickExhaustionBlock k)
      (by rw [hmass]; exact ENNReal.one_lt_top)
    simpa [natCount, Measure.restrict_apply_univ, hmass] using h
  · exact fun i => hξ.counting _ (bands_measurable i) (hf i)
  · intro i
    have h := hξ.poisson _ (bands_measurable i) (hf i)
    simpa only [natCount, bands_mass, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] using h
  · exact hξ.indep 2 bands bands_measurable hf (fun _ _ => bands_disjoint)

private abbrev oneStick := distanceMatrix 2 (![0, 1] : Fin 2 → ℝ)
private lemma oneStick_length : stickLength oneStick 0 = 1 := by
  unfold stickLength
  simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} by decide,
    Finset.inf'_singleton]
  norm_num [oneStick, distanceMatrix, Real.dist_eq]

example :
    let L : List Point := [(2⁻¹, (0, 1 / 2)), (1, (0, 1 / 2))]
    (L.map Measure.dirac).sum univ = 2 ∧ (cutsOfPoints oneStick L 0).card = 1 := by
  classical
  dsimp
  refine ⟨by simp [Measure.add_apply, one_add_one_eq_two], ?_⟩
  norm_num [cutsOfPoints, cutFamilyOfOffsets, oneStick_length, Finset.filter_singleton]

private abbrev twoSticks := distanceMatrix 3 (![0, 1, 2] : Fin 3 → ℝ)
private lemma twoSticks_length (i : Fin 2) : stickLength twoSticks i = 1 := by
  fin_cases i
  · unfold stickLength
    simp only [show (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} by decide,
      Finset.inf'_singleton]
    norm_num [twoSticks, distanceMatrix, Real.dist_eq]
  · unfold stickLength
    apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ ((1, 1) : Fin 2 × Fin 2))).trans_eq ?_
      norm_num [castLE_one, twoSticks, distanceMatrix, Real.dist_eq]
    · apply Finset.le_inf'
      rintro ⟨a, b⟩ _
      fin_cases a <;> fin_cases b <;> norm_num [castLE_one, twoSticks, distanceMatrix, Real.dist_eq]

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (ξ : Ω → Measure Point) (points : ℕ → Ω → Samples),
    P.map (fun ω => natCount ((ξ ω).restrict (stickExhaustionPrefix 1)) univ) =
      poissonMeasure 1 ∧
    ∀ᵐ ω ∂P, let L := List.ofFn (points 2 ω).2
      let old := L.filter fun p => p.2.1 < 1
      ((ξ ω).restrict (stickExhaustionPrefix 2)).restrict (stickExhaustionPrefix 1) =
        (old.map Measure.dirac).sum ∧ (List.ofFn (points 1 ω).2).Perm old ∧
        cutsOfPoints (restrictMatrix twoSticks) old =
          restrictCutFamily (cutsOfPoints twoSticks L) ∧
        (L.map fun p => p.2).Nodup := by
  classical
  obtain ⟨Ω, mΩ, P, _, ξ, points, hξ, _, _, hr, hp⟩ :=
    exists_stickExhaustionPoissonCuts 1 UnitLengths
  have hℓ : ∀ i : Fin 1, UnitLengths i = stickLength (restrictMatrix twoSticks) i :=
    fun i => by rw [stickLength_restrictMatrix, twoSticks_length]
  have hprm := isPoissonRandomMeasure_stickExhaustionPrefix hξ twoSticks
    (fun i => (twoSticks_length i).symm)
  have hs := cuts_simple_ae (points := points 2) hprm (hr.mono fun _ h => h 2)
  refine ⟨Ω, mΩ, P, ξ, points, ?_, ?_⟩
  · simpa [stickLength_restrictMatrix, twoSticks_length] using
      map_natCount_stickExhaustionPrefix hξ _ hℓ
  · filter_upwards [hr, hp, hs] with ω hw hperm hsimple
    dsimp only
    refine ⟨?_, hperm 1, cutsOfPoints_restrict twoSticks _, hsimple⟩
    have hsub : stickExhaustionPrefix 1 ⊆ stickExhaustionPrefix 2 := by
      intro _ hp
      exact mem_stickExhaustionPrefix.mpr (Nat.lt_succ_of_lt (mem_stickExhaustionPrefix.mp hp))
    rw [Measure.restrict_restrict_of_subset hsub, hw 1,
      ← List.sum_ofFn, List.ofFn_comp' (points 1 ω).2 Measure.dirac]
    exact ((hperm 1).map Measure.dirac).sum_eq

example : stickExhaustionIntensity 0 UnitLengths univ = 0 ∧
    stickExhaustionIntensity 0 UnitLengths (stickExhaustionPrefix 0) = 0 := by simp

example : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (ξ : Ω → Measure Point) (points : ℕ → Ω → Samples),
    P.map (fun ω => natCount (ξ ω) univ) = poissonMeasure 0 ∧
    ∀ᵐ ω ∂P, ∀ n, List.ofFn (points n ω).2 = [] := by
  obtain ⟨Ω, mΩ, P, _, ξ, points, hξ, _, _, hr, _⟩ :=
    exists_stickExhaustionPoissonCuts 0 UnitLengths
  have hf : stickExhaustionIntensity 0 UnitLengths univ < ⊤ := by simp
  have law : P.map (fun ω => natCount (ξ ω) univ) = poissonMeasure 0 := by
    simpa [natCount] using hξ.poisson univ MeasurableSet.univ hf
  have hz : ∀ᵐ ω ∂P, natCount (ξ ω) univ = 0 := by
    have hm := ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable).ennreal_toNNReal
    refine ae_of_ae_map (μ := P) (p := fun k => k = 0)
      (Measurable.nat_floor hm).aemeasurable ?_
    change ∀ᵐ k ∂P.map (fun ω => natCount (ξ ω) univ), k = 0
    have hdirac : poissonMeasure 0 = Measure.dirac 0 := by
      apply Measure.ext_iff_singleton.mpr
      intro k
      cases k <;> simp [poissonMeasure_singleton]
    rw [law, hdirac]
    simp
  refine ⟨Ω, mΩ, P, ξ, points, law, ?_⟩
  filter_upwards [hr, hz, hξ.counting univ MeasurableSet.univ hf] with ω hω hzero hc n
  obtain ⟨L, hL⟩ := hc
  have hmass : ξ ω univ = L.length := by
    rw [← Measure.restrict_univ (μ := ξ ω), hL]
    clear hL
    induction L with
    | nil => simp
    | cons x xs ih => simp [Measure.add_apply, ih, Nat.cast_add, add_comm]
  have hLzero : L.length = 0 := by simpa [natCount, hmass] using hzero
  have hbound : (ξ ω).restrict (stickExhaustionPrefix n) univ = 0 :=
    le_antisymm ((Measure.restrict_le_self : (ξ ω).restrict _ ≤ ξ ω) univ |>.trans_eq
      (by simp [hmass, hLzero])) zero_le
  rw [hω n, Measure.coe_finsetSum, Finset.sum_apply] at hbound
  have hn : (points n ω).1 = 0 := by exact_mod_cast (by simpa using hbound :
    ((points n ω).1 : ℝ≥0∞) = 0)
  exact List.length_eq_zero_iff.mp (by simpa using hn)

example : (stickExhaustionIntensity 1 (fun _ => -1)).restrict (stickExhaustionPrefix 1) =
    timeLengthIntensity 1 (fun _ _ : Fin 2 => -2) := by
  apply stickExhaustionIntensity_restrict
  intro i
  unfold stickLength
  simp only [show (Finset.univ : Finset (Fin (i.val + 1) × Fin (i.val + 1))) =
    {((0, 0))} by fin_cases i; decide, Finset.inf'_singleton]
  norm_num
