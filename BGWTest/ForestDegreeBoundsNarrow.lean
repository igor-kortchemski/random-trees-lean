/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.ForestDegreeBounds

/-!
# Numerical checks for forest degree bounds

The finite laws with masses `1/2, 1/4, 1/4` and `1/2, 0, 1/2` on `{0,1,2}` check
the transport thresholds, the tail off-by-one conventions, and the zero-size-mass convention.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open BGW BGW.Probability BGW.Probability.WordStatistics
open scoped ENNReal BigOperators

namespace BGWTest.ForestDegreeBoundsNarrow

open BGW.LocallyFinite

example : forestMaxDegree ([] : PlaneForest) = 0 := by simp
example (t : PlaneTree) (ts : PlaneForest) :
    forestMaxDegree (t :: ts) = max (PlaneTree.maxDegree t) (forestMaxDegree ts) := by simp
example (t : PlaneTree) : forestMaxDegree [t] = PlaneTree.maxDegree t := by simp
example (ts ss : PlaneForest) :
    forestMaxDegree (ts ++ ss) = max (forestMaxDegree ts) (forestMaxDegree ss) := by simp
example (w : ℕ → ℝ≥0∞) (j n : ℕ) :
    forestMaxDegreeWeight w j n Set.univ = forestWeight w j n :=
  forestMaxDegreeWeight_univ w j n

private noncomputable def μ012Measure : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1 +
    (1 / 4 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure μ012Measure := ⟨by
  norm_num [μ012Measure, Measure.smul_apply, smul_eq_mul]
  rw [show (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 by
    rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num]
  rw [add_assoc, ENNReal.add_halves]
  exact ENNReal.inv_two_add_inv_two
⟩

private noncomputable def μ012 : PMF ℕ := μ012Measure.toPMF

private theorem μ012_toMeasure : μ012.toMeasure = μ012Measure :=
  Measure.toPMF_toMeasure _

private theorem μ012_vanishes_above_two {d : ℕ} (hd : 2 < d) : μ012Measure {d} = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  have hd2 : d ≠ 2 := by omega
  simp [μ012Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hd0, hd1, hd2]

private noncomputable def μ02Measure : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private instance : IsProbabilityMeasure μ02Measure := ⟨by
  norm_num [μ02Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_two_add_inv_two
⟩

private theorem μ02_vanishes_above_two {d : ℕ} (hd : 2 < d) : μ02Measure {d} = 0 := by
  have hd0 : d ≠ 0 := by omega
  have hd2 : d ≠ 2 := by omega
  simp [μ02Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hd0, hd2]

private def support3 : Finset (Fin 3 → ℕ) :=
  {![0, 0, 2], ![0, 2, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}

private def support2 : Finset (Fin 2 → ℕ) := {![0, 1], ![1, 0]}

private theorem mem_support3 (μ : Measure ℕ) {ω : Fin 3 → ℕ}
    (hω : ω ∈ countForestBridges 1 3) (hμ : ∀ d, 2 < d → μ {d} = 0)
    (hz : (∏ i, μ {ω i}) ≠ 0) : ω ∈ support3 := by
  have hle (i : Fin 3) : ω i ≤ 2 := by
    by_contra hi
    have hd : 2 < ω i := Nat.lt_of_not_ge hi
    exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (hμ _ hd))
  have hs : ω 0 + ω 1 + ω 2 = 2 := by
    simpa [countForestBridges, Fin.sum_univ_three] using hω
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  interval_cases hω0 : ω 0 <;> interval_cases hω1 : ω 1 <;> interval_cases hω2 : ω 2 <;>
    simp_all [support3, funext_iff, Fin.forall_fin_succ]

private theorem mem_support2 (μ : Measure ℕ) {ω : Fin 2 → ℕ}
    (hω : ω ∈ countForestBridges 1 2) (hμ : ∀ d, 2 < d → μ {d} = 0)
    (hz : (∏ i, μ {ω i}) ≠ 0) : ω ∈ support2 := by
  have hle (i : Fin 2) : ω i ≤ 2 := by
    by_contra hi
    have hd : 2 < ω i := Nat.lt_of_not_ge hi
    exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (hμ _ hd))
  have hs : ω 0 + ω 1 = 1 := by
    simpa [countForestBridges, Fin.sum_univ_two] using hω
  have h0 := hle 0
  have h1 := hle 1
  interval_cases hω0 : ω 0 <;> interval_cases hω1 : ω 1 <;>
    simp_all [support2, funext_iff, Fin.forall_fin_succ]

private theorem pi_eq_sum_support3 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : ∀ d, 2 < d → μ {d} = 0) (A : Set (Fin 3 → ℕ))
    (hsub : A ⊆ countForestBridges 1 3) :
    Measure.pi (fun _ : Fin 3 => μ) A =
      ∑ ω ∈ support3, A.indicator (fun ω => ∏ i, μ {ω i}) ω := by
  rw [BGW.pi_eq_tsum_indicator]
  rw [tsum_eq_sum (s := support3) (fun ω hω => by
    by_cases hA : ω ∈ A
    · by_cases hz : (∏ i, μ {ω i}) = 0
      · rw [Set.indicator_of_mem hA, hz]
      · exact (hω (mem_support3 μ (hsub hA) hμ hz)).elim
    · exact Set.indicator_of_notMem hA _)]

private theorem pi_eq_sum_support2 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : ∀ d, 2 < d → μ {d} = 0) (A : Set (Fin 2 → ℕ))
    (hsub : A ⊆ countForestBridges 1 2) :
    Measure.pi (fun _ : Fin 2 => μ) A =
      ∑ ω ∈ support2, A.indicator (fun ω => ∏ i, μ {ω i}) ω := by
  rw [BGW.pi_eq_tsum_indicator]
  rw [tsum_eq_sum (s := support2) (fun ω hω => by
    by_cases hA : ω ∈ A
    · by_cases hz : (∏ i, μ {ω i}) = 0
      · rw [Set.indicator_of_mem hA, hz]
      · exact (hω (mem_support2 μ (hsub hA) hμ hz)).elim
    · exact Set.indicator_of_notMem hA _)]

private theorem bridge3_le_mass :
    Measure.pi (fun _ : Fin 3 => μ012Measure)
      (countForestBridges 1 3 ∩ {ω | listMaxDegree (List.ofFn ω) ∈ Set.Iic 1}) =
        3 / 32 := by
  rw [pi_eq_sum_support3 μ012Measure (fun _ hd => μ012_vanishes_above_two hd) _
    Set.inter_subset_left]
  norm_num [support3, countForestBridges, Set.indicator_apply, listMaxDegree,
    Fin.sum_univ_three, Fin.prod_univ_three, μ012Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem bridge3_ge_mass :
    Measure.pi (fun _ : Fin 3 => μ012Measure)
      (countForestBridges 1 3 ∩ {ω | listMaxDegree (List.ofFn ω) ∈ Set.Ici 2}) =
        3 / 16 := by
  rw [pi_eq_sum_support3 μ012Measure (fun _ hd => μ012_vanishes_above_two hd) _
    Set.inter_subset_left]
  norm_num [support3, countForestBridges, Set.indicator_apply, listMaxDegree,
    Fin.sum_univ_three, Fin.prod_univ_three, μ012Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem bridge3_mass :
    Measure.pi (fun _ : Fin 3 => μ012Measure) (countForestBridges 1 3) = 9 / 32 := by
  rw [pi_eq_sum_support3 μ012Measure (fun _ hd => μ012_vanishes_above_two hd) _
    (fun _ h => h)]
  norm_num [support3, countForestBridges, Set.indicator_apply,
    Fin.sum_univ_three, Fin.prod_univ_three, μ012Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem bridge2_mass :
    Measure.pi (fun _ : Fin 2 => μ012Measure) (countForestBridges 1 2) = 1 / 4 := by
  rw [pi_eq_sum_support2 μ012Measure (fun _ hd => μ012_vanishes_above_two hd) _
    (fun _ h => h)]
  norm_num [support2, countForestBridges, Set.indicator_apply,
    Fin.sum_univ_two, Fin.prod_univ_two, μ012Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.mul_ne_top, ENNReal.add_ne_top]

private theorem bridge02_mass :
    Measure.pi (fun _ : Fin 2 => μ02Measure) (countForestBridges 1 2) = 0 := by
  rw [pi_eq_sum_support2 μ02Measure (fun _ hd => μ02_vanishes_above_two hd) _
    (fun _ h => h)]
  norm_num [support2, countForestBridges, Set.indicator_apply,
    Fin.sum_univ_two, Fin.prod_univ_two, μ02Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul]

private def chain2 : PlaneTree := .node [PlaneTree.leaf]
private def chain3 : PlaneTree := .node [chain2]
private def star3 : PlaneTree := .node [PlaneTree.leaf, PlaneTree.leaf]

private theorem eq_leaf_of_size_eq_one {t : PlaneTree} (ht : t.size = 1) :
    t = PlaneTree.leaf := by
  cases t with
  | node ts =>
    cases ts with
    | nil => rfl
    | cons u us =>
      have hu := u.size_pos
      simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
      omega

private theorem eq_chain2_of_size_eq_two {t : PlaneTree} (ht : t.size = 2) :
    t = chain2 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      have hu := u.size_pos
      cases us with
      | nil =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil] at ht
        rw [eq_leaf_of_size_eq_one (by omega : u.size = 1)]
        rfl
      | cons v vs =>
        have hv := v.size_pos
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
        omega

private theorem size3_cases {t : PlaneTree} (ht : t.size = 3) : t = chain3 ∨ t = star3 := by
  cases t with
  | node ts =>
    cases ts with
    | nil => simp at ht
    | cons u us =>
      have hu := u.size_pos
      cases us with
      | nil =>
        simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
          List.sum_nil] at ht
        exact Or.inl (by rw [eq_chain2_of_size_eq_two (by omega : u.size = 2)]; rfl)
      | cons v vs =>
        have hv := v.size_pos
        cases vs with
        | nil =>
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil] at ht
          exact Or.inr (by
            rw [eq_leaf_of_size_eq_one (by omega : u.size = 1),
              eq_leaf_of_size_eq_one (by omega : v.size = 1)]
            rfl)
        | cons w ws =>
          have hw := w.size_pos
          simp only [PlaneTree.size_node, List.map_cons, List.sum_cons] at ht
          omega

private theorem chain3_weight :
    PlaneTree.weight (fun d => μ012Measure {d}) chain3 = 1 / 32 := by
  norm_num [chain3, chain2, PlaneTree.leaf, PlaneTree.weight_node, μ012Measure,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul, List.length_nil, Pi.single_apply,
    div_eq_mul_inv, ← mul_assoc, ← ENNReal.mul_inv]

private theorem star3_weight :
    PlaneTree.weight (fun d => μ012Measure {d}) star3 = 1 / 16 := by
  norm_num [star3, PlaneTree.leaf, PlaneTree.weight_node, μ012Measure, Measure.add_apply,
    Measure.smul_apply, smul_eq_mul, List.length_nil, Pi.single_apply, div_eq_mul_inv,
    ← mul_assoc, ← ENNReal.mul_inv]

private theorem forestWeight3_sum (A : Set ℕ) :
    forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 A =
      A.indicator (fun _ => 1 / 32) 1 + A.indicator (fun _ => 1 / 16) 2 := by
  classical
  have hchain : forestMaxDegree [chain3] = 1 := by decide
  have hstar : forestMaxDegree [star3] = 2 := by decide
  have hne : ([chain3] : PlaneForest) ≠ [star3] := by
    intro h
    rw [h, hstar] at hchain
    omega
  have hcsize : PlaneForest.size [chain3] = 3 := by decide
  have hssize : PlaneForest.size [star3] = 3 := by decide
  unfold forestMaxDegreeWeight
  rw [tsum_eq_sum (s := {([chain3] : PlaneForest), [star3]}) ?_]
  · rw [Finset.sum_pair hne]
    simp [Set.indicator_apply, hcsize, hssize, hchain, hstar, chain3_weight, star3_weight]
  · intro ts hts
    apply Set.indicator_of_notMem
    rintro ⟨hlen, hsize, _⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ht : t.size = 3 := by simpa [PlaneForest.size] using hsize
    rcases size3_cases ht with rfl | rfl <;> simp at hts

private theorem forestWeight3_le :
    forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Iic 1) = 1 / 32 := by
  rw [forestWeight3_sum]
  simp

private theorem forestWeight3_ge :
    forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Ici 2) = 1 / 16 := by
  rw [forestWeight3_sum]
  simp

private theorem forestWeight3 : forestWeight (fun d => μ012Measure {d}) 1 3 = 3 / 32 := by
  rw [← forestMaxDegreeWeight_univ, forestWeight3_sum, Set.indicator_univ, Set.indicator_univ]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [div_eq_mul_inv, ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.mul_ne_top, ENNReal.inv_ne_top]

example : (3 : ℝ≥0∞) * forestWeight (fun d => μ012Measure {d}) 1 3 = 9 / 32 := by
  rw [forestWeight3]
  simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, forestWeight3, bridge3_mass] using
    natCast_mul_forestWeight_eq_pi μ012Measure (ℓ := 1) (by omega) 3

private theorem conditional3_le :
    (Measure.pi (fun _ : Fin 3 => μ012Measure))[|countForestBridges 1 3]
      {ω | listMaxDegree (List.ofFn ω) ≤ 1} = 1 / 3 := by
  rw [← cond_forestMaxDegree_le μ012Measure (j := 1) (by omega) 3 1,
    forestWeight3_le, forestWeight3]
  norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]

private theorem conditional3_ge :
    (Measure.pi (fun _ : Fin 3 => μ012Measure))[|countForestBridges 1 3]
      {ω | 2 ≤ listMaxDegree (List.ofFn ω)} = 2 / 3 := by
  rw [← cond_forestMaxDegree_ge μ012Measure (j := 1) (by omega) 3 2,
    forestWeight3_ge, forestWeight3]
  norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff'
    (by norm_num [ENNReal.mul_ne_top, ENNReal.add_ne_top, ENNReal.inv_ne_top])
    (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.div_eq_inv_mul]

private theorem multiplied3_masses :
    (3 : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Iic 1) =
        3 / 32 ∧
      (3 : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Ici 2) =
        3 / 16 := by
  constructor
  · simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, bridge3_le_mass] using
      natCast_mul_forestMaxDegreeWeight μ012Measure (j := 1) (by omega) 3 (Set.Iic 1)
  · simpa only [Nat.cast_ofNat, Nat.cast_one, one_mul, bridge3_ge_mass] using
      natCast_mul_forestMaxDegreeWeight μ012Measure (j := 1) (by omega) 3 (Set.Ici 2)

example :
    (3 : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Iic 1) =
        3 / 32 ∧
      (3 : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ012Measure {d}) 1 3 (Set.Ici 2) =
        3 / 16 := by
  rw [forestWeight3_le, forestWeight3_ge]
  norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]

private theorem bridge22_eq_singleton :
    countForestBridges 2 2 = ({![0, 0]} : Set (Fin 2 → ℕ)) := by
  ext ω
  simp only [countForestBridges, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Fin.sum_univ_two]
  constructor
  · intro h
    have h0 : ω 0 = 0 := by omega
    have h1 : ω 1 = 0 := by omega
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · intro h
    subst ω
    norm_num

private theorem bridge22_mass :
    Measure.pi (fun _ : Fin 2 => μ012Measure) (countForestBridges 2 2) = 1 / 4 := by
  rw [bridge22_eq_singleton, Measure.pi_singleton]
  simp only [Fin.prod_univ_two]
  change μ012Measure {0} * μ012Measure {0} = 1 / 4
  norm_num [μ012Measure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    div_eq_mul_inv, ← ENNReal.mul_inv]

private theorem two_leaf_identity :
    (2 : ℝ≥0∞) * forestWeight (fun d => μ012Measure {d}) 2 2 =
      (2 : ℝ≥0∞) * Measure.pi (fun _ : Fin 2 => μ012Measure) (countForestBridges 2 2) ∧
    (2 : ℝ≥0∞) * Measure.pi (fun _ : Fin 2 => μ012Measure) (countForestBridges 2 2) =
        1 / 2 := by
  constructor
  · simpa using natCast_mul_forestWeight_eq_pi μ012Measure (ℓ := 2) (by omega) 2
  · rw [bridge22_mass]
    norm_num [div_eq_mul_inv, ← ENNReal.mul_inv]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

example :
    (2 : ℝ≥0∞) * forestMaxDegreeWeight (fun d => μ012Measure {d}) 2 2 {0} = 1 / 2 := by
  have he : countForestBridges 2 2 ∩ {ω | listMaxDegree (List.ofFn ω) ∈ ({0} : Set ℕ)} =
      countForestBridges 2 2 := by
    rw [Set.inter_eq_left]
    intro ω hω
    rw [bridge22_eq_singleton, Set.mem_singleton_iff] at hω
    subst ω
    change listMaxDegree (List.ofFn (![0, 0] : Fin 2 → ℕ)) = 0
    decide
  calc
    _ = (2 : ℝ≥0∞) * Measure.pi (fun _ : Fin 2 => μ012Measure) (countForestBridges 2 2) := by
      simpa only [Nat.cast_ofNat, he] using
        natCast_mul_forestMaxDegreeWeight μ012Measure (j := 2) (by omega) 2 {0}
    _ = 1 / 2 := two_leaf_identity.2

private theorem null_forestWeight :
    forestWeight (fun d => μ02Measure {d}) 1 2 = 0 := by
  have h := natCast_mul_forestWeight_eq_pi μ02Measure (ℓ := 1) (by omega) 2
  rw [bridge02_mass] at h
  norm_num at h ⊢
  exact h

private theorem null_size_mass : bienaymeLaw μ02Measure (sizeEvent 2) = 0 := by
  rw [← forestWeight_one_eq_bienaymeLaw_sizeEvent]
  exact null_forestWeight

private theorem null_weight_ratio :
    forestMaxDegreeWeight (fun d => μ02Measure {d}) 1 2 Set.univ /
      forestWeight (fun d => μ02Measure {d}) 1 2 = 0 := by
  rw [forestMaxDegreeWeight_univ, forestWeight_one_eq_bienaymeLaw_sizeEvent,
    null_size_mass]
  simp

private theorem null_tree_conditional (A : Set ℕ) :
    (bienaymeLaw μ02Measure)[|sizeEvent 2]
      (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ A}) = 0 := by
  rw [conditioned_maxDegree_event]
  rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero (by
    simpa only [← countForestBridges_one] using bridge02_mass)]
  simp

example :
    forestMaxDegreeWeight (fun d => μ02Measure {d}) 1 2 (Set.Iic 1) /
        forestWeight (fun d => μ02Measure {d}) 1 2 = 0 ∧
      (Measure.pi (fun _ : Fin 2 => μ02Measure))[|countForestBridges 1 2]
        {ω | listMaxDegree (List.ofFn ω) ∈ Set.Iic 1} = 0 ∧
      (bienaymeLaw μ02Measure)[|sizeEvent 2]
        (PlaneTree.toLocallyFinite '' {t | PlaneTree.maxDegree t ∈ Set.Iic 1}) = 0 := by
  have hzero : forestMaxDegreeWeight (fun d => μ02Measure {d}) 1 2 (Set.Iic 1) = 0 :=
    le_zero_iff.mp ((forestMaxDegreeWeight_le _ 1 2 _).trans_eq null_forestWeight)
  have hratio : forestMaxDegreeWeight (fun d => μ02Measure {d}) 1 2 (Set.Iic 1) /
      forestWeight (fun d => μ02Measure {d}) 1 2 = 0 := by simp [hzero]
  exact ⟨hratio, (cond_forestMaxDegree_event μ02Measure (by omega) 2 _).symm.trans hratio,
    (cond_forestMaxDegree_event_one μ02Measure _).symm.trans hratio⟩

private theorem upperTail012_one : upperTail μ012 1 = 1 / 2 := by
  simp [upperTail, μ012_toMeasure, μ012Measure, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, div_eq_mul_inv]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.mul_ne_top,
    ENNReal.add_ne_top]

private theorem upperTail012_two : upperTail μ012 2 = 1 / 4 := by
  simp [upperTail, μ012_toMeasure, μ012Measure, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul]

private theorem upper_tail_le_mass :
    Measure.pi (fun _ : Fin 3 => μ012Measure) {ω | listMaxDegree (List.ofFn ω) ≤ 1} =
        27 / 64 := by
  rw [← μ012_toMeasure]
  change finiteIidLaw μ012 3 {ω | listMaxDegree (List.ofFn ω) ≤ 1} = _
  rw [show {ω | listMaxDegree (List.ofFn ω) ≤ 1} = allBelow 3 2 by
    ext ω
    exact listMaxDegree_ofFn_le_iff_mem_allBelow ω 1]
  rw [allBelow_mass, upperTail012_two]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by norm_num) (by finiteness)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_mul]

private theorem upper_tail_ge_mass :
    Measure.pi (fun _ : Fin 3 => μ012Measure) {ω | 1 ≤ listMaxDegree (List.ofFn ω)} =
        7 / 8 := by
  rw [← μ012_toMeasure]
  change finiteIidLaw μ012 3 {ω | 1 ≤ listMaxDegree (List.ofFn ω)} = _
  rw [show {ω | 1 ≤ listMaxDegree (List.ofFn ω)} = (allBelow 3 1)ᶜ by
    ext ω
    exact le_listMaxDegree_ofFn_iff_mem_compl_allBelow ω (by omega)]
  rw [measure_compl (measurableSet_allBelow 3 1) (measure_ne_top _ _), measure_univ,
    allBelow_mass, upperTail012_one]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_sub_of_le
      (by exact pow_le_one₀ (by positivity) (by simp)) (by finiteness),
    ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (a := (1 : ℝ≥0∞)) (b := (1 / 2 : ℝ≥0∞))
      (by simp [ENNReal.inv_le_one])
      (by finiteness)]
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_mul]

example (μ : Measure ℕ) [IsProbabilityMeasure μ] {j : ℕ} (hj : 1 ≤ j) (n k : ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) j n (Set.Iic k) /
        forestWeight (fun d => μ {d}) j n =
      (Measure.pi (fun _ : Fin n => μ))[|countForestBridges j n]
        {ω | listMaxDegree (List.ofFn ω) ≤ k} :=
  cond_forestMaxDegree_le μ hj n k

example (μ : Measure ℕ) [IsProbabilityMeasure μ] {j : ℕ} (hj : 1 ≤ j) (n k : ℕ) :
    forestMaxDegreeWeight (fun d => μ {d}) j n (Set.Ici k) /
        forestWeight (fun d => μ {d}) j n =
      (Measure.pi (fun _ : Fin n => μ))[|countForestBridges j n]
        {ω | k ≤ listMaxDegree (List.ofFn ω)} :=
  cond_forestMaxDegree_ge μ hj n k

end BGWTest.ForestDegreeBoundsNarrow
