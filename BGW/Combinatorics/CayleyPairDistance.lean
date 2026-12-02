/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Combinatorics.LabelledTreeCount
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import BGW.Combinatorics.CayleyPairDistanceAuxCount
import BGW.Combinatorics.CayleyPairDistanceAuxRayleigh

/-!
# Distances in uniform Cayley trees

This module defines uniform labelled-tree laws, normalized graph distance, and their elementary
finite-measure interfaces. For distinct labels, the graph distance in a uniform Cayley tree on `n`
vertices has the falling-factorial law
`P(d = j) = (j + 1) * (n - 2).descFactorial (j - 1) / n ^ j` on `1 ≤ j < n`. The count behind it
is a separate discrete argument (relabelled Prüfer decodings containing a prescribed path, and
normalization), not a quotation of ALEA217. Consequences are the inverse first-moment bound for
small normalized distances and the Rayleigh limit of the normalized distance.
-/

@[expose] public section

namespace BGW.Combinatorics.CayleyPairDistance

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology
open scoped BGW.Combinatorics
open BGW.Combinatorics.CayleyPairDistanceAux

noncomputable section

/-- The discrete measurable space used by every exported Cayley-tree measure. -/
scoped instance labelledTreeMeasurableSpace (n : ℕ) : MeasurableSpace (LabelledTree n) := ⊤

/-- Singletons are measurable in the discrete Cayley-tree space. -/
scoped instance labelledTreeMeasurableSingletonClass (n : ℕ) :
    MeasurableSingletonClass (LabelledTree n) := ⟨fun _ => trivial⟩

open scoped BGW.Combinatorics.CayleyPairDistance

/-- The normalized counting law on Cayley trees with labels `Fin n`. This is zero at `n = 0`. -/
noncomputable def uniformCayleyLaw (n : ℕ) : Measure (LabelledTree n) :=
  Measure.uniformOfFinset Finset.univ

/-- The uniform Cayley law is a probability measure at positive size. -/
theorem isProbabilityMeasure_uniformCayleyLaw {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformCayleyLaw n) := by
  have hcard : 0 < Fintype.card (LabelledTree n) := by
    rw [card_labelledTree hn]
    positivity
  have hne : (Finset.univ : Finset (LabelledTree n)).Nonempty :=
    Finset.card_pos.mp (by simpa using hcard)
  constructor
  rw [uniformCayleyLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr hne))
    (ENNReal.natCast_ne_top _)

/-- Relabel a rooted Cayley tree so that its distinguished root becomes label `0`. The input is
empty at zero, and the swap sending the distinguished label to zero is its own inverse. -/
noncomputable def relabelRootToZero {n : ℕ} (x : LabelledTree n × Fin n) : LabelledTree n :=
  let zero : Fin n := ⟨0, by
    cases n with
    | zero => exact Fin.elim0 x.2
    | succ n => omega⟩
  ⟨x.1.1.comap (Equiv.swap x.2 zero),
    (SimpleGraph.Iso.comap (Equiv.swap x.2 zero) _).isTree_iff.mpr x.1.2⟩

private noncomputable def randomizeRoot {n : ℕ}
    (x : LabelledTree n × Fin n) : LabelledTree n × Fin n :=
  (relabelRootToZero x, x.2)

private theorem randomizeRoot_involutive {n : ℕ} :
    Function.Involutive (randomizeRoot (n := n)) := by
  rintro ⟨T, r⟩
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    simp [randomizeRoot, relabelRootToZero, Equiv.swap_apply_self]
  · rfl

private noncomputable def rootFibreEquiv {n : ℕ} (T : LabelledTree n) :
    Fin n ≃ {x : LabelledTree n × Fin n // relabelRootToZero x = T} :=
  { toFun := fun r =>
      ⟨randomizeRoot (T, r), by
        have h := congrArg Prod.fst (randomizeRoot_involutive (T, r))
        exact h⟩
    invFun := fun x => x.1.2
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨⟨U, r⟩, h⟩
      apply Subtype.ext
      apply Prod.ext
      change relabelRootToZero (T, r) = U
      rw [← h]
      exact congrArg Prod.fst (randomizeRoot_involutive (U, r))
      rfl }

/-- The normalized counting law on Cayley trees with an independently uniform root. This is zero
at `n = 0`; product counting gives tree–root independence at positive size. -/
noncomputable def uniformRootedCayleyLaw (n : ℕ) : Measure (LabelledTree n × Fin n) :=
  Measure.uniformOfFinset Finset.univ

/-- The randomized-root uniform Cayley law is a probability measure at positive size. -/
theorem isProbabilityMeasure_uniformRootedCayleyLaw {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformRootedCayleyLaw n) := by
  have hcard : 0 < Fintype.card (LabelledTree n × Fin n) := by
    rw [Fintype.card_prod, Fintype.card_fin, card_labelledTree hn]
    positivity
  have hne : (Finset.univ : Finset (LabelledTree n × Fin n)).Nonempty :=
    Finset.card_pos.mp (by simpa using hcard)
  constructor
  rw [uniformRootedCayleyLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr hne))
    (ENNReal.natCast_ne_top _)

/-- Relabelling its root to `0` turns the randomized-root convention into the fixed-root one.
The size guard restricts the identity to the probability-law domain; the identity also holds
on the empty carrier, so the elaborated proof does not consume the size hypothesis. -/
@[nolint unusedArguments]
theorem map_relabelRootToZero_uniformRootedCayleyLaw {n : ℕ} (_hn : 1 ≤ n) :
    (uniformRootedCayleyLaw n).map relabelRootToZero = uniformCayleyLaw n := by
  classical
  by_cases hn : n = 0
  · subst n
    have : IsEmpty (LabelledTree 0) := Fintype.card_eq_zero_iff.mp card_labelledTree_zero
    simp [uniformRootedCayleyLaw, uniformCayleyLaw, Measure.uniformOfFinset]
  apply Measure.ext_of_singleton
  intro T
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    uniformRootedCayleyLaw, Measure.uniformOfFinset_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hc : (Finset.univ.filter fun x : LabelledTree n × Fin n =>
      relabelRootToZero x = T).card = n := by
    calc
      _ = Fintype.card {x : LabelledTree n × Fin n // relabelRootToZero x = T} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin n) := Fintype.card_congr (rootFibreEquiv T).symm
      _ = n := Fintype.card_fin n
  rw [hc, uniformCayleyLaw, Measure.uniformOfFinset_apply_singleton]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.mem_univ, ite_true]
  rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp)]
  calc
      ((Fintype.card (LabelledTree n) : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) * n =
          (n * (n : ℝ≥0∞)⁻¹) * (Fintype.card (LabelledTree n) : ℝ≥0∞)⁻¹ := by ring
      _ = (Fintype.card (LabelledTree n) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (by simp [hn]) (by simp), one_mul]

/-- The exact real mass at graph distance `j`, using `(n - 2).descFactorial (j - 1)`. Its
intended domain is `2 ≤ n` and `1 ≤ j < n`; the `if` fences the value to zero at `j = 0`.
All masses at `n = 0` are zero, while the residual value `cayleyPairMass 1 1 = 2` is inert. The
remaining totalized values are not part of the probabilistic interface. -/
noncomputable def cayleyPairMass (n j : ℕ) : ℝ :=
  if 1 ≤ j then
    (j + 1 : ℕ) * ((n - 2).descFactorial (j - 1) : ℕ) / (n : ℝ) ^ j
  else 0

/-- The law of graph distance between two prescribed labels in a uniform Cayley tree. Coincident
labels give `dirac 0`; distinct labels are supported on `Finset.Ico 1 n`. -/
noncomputable def cayleyPairDistanceLaw (n : ℕ) (i j : Fin n) : Measure ℕ :=
  (uniformCayleyLaw n).map (fun T => T.1.dist i j)

private theorem cayleyPairMass_nonneg (n j : ℕ) : 0 ≤ cayleyPairMass n j := by
  unfold cayleyPairMass
  split_ifs <;> positivity

private theorem cayleyPairDistanceLaw_singleton_eq {n : ℕ} (i k : Fin n) (j : ℕ) :
    cayleyPairDistanceLaw n i k {j} =
      (fibreCard i k j : ℝ≥0∞) / (Fintype.card (LabelledTree n) : ℝ≥0∞) := by
  rw [cayleyPairDistanceLaw, Measure.map_apply (measurable_of_countable _)
    (MeasurableSet.singleton j), uniformCayleyLaw, Measure.uniformOfFinset_apply,
    Finset.card_univ]
  congr 2
  rw [fibreCard_def]
  congr 1
  ext T
  simp

private theorem cayleyPairMass_eq_div {n j : ℕ} (hn : 2 ≤ n) (hj : j ∈ Finset.Ico 1 n) :
    cayleyPairMass n j =
      (((j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) : ℕ) : ℝ) /
        (n : ℝ) ^ (n - 1) := by
  rw [Finset.mem_Ico] at hj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [cayleyPairMass, hj.1, ↓reduceIte]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hpow : (n : ℝ) ^ (n - 1) = (n : ℝ) ^ (n - 1 - j) * (n : ℝ) ^ j := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  ring

private theorem cayleyPairMass_eq_zero {n j : ℕ} (hn : 2 ≤ n) (hj : j ∉ Finset.Ico 1 n) :
    cayleyPairMass n j = 0 := by
  simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
  rcases hj with hj | hj
  · have hj0 : j = 0 := by omega
    simp [cayleyPairMass, hj0]
  · have hD : (n - 2).descFactorial (j - 1) = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [cayleyPairMass, hD]

private theorem cayleyPairDistanceLaw_apply_singleton_aux {n j : ℕ} (hn : 2 ≤ n) (i k : Fin n)
    (hik : i ≠ k) :
    cayleyPairDistanceLaw n i k {j} = ENNReal.ofReal (cayleyPairMass n j) := by
  rw [cayleyPairDistanceLaw_singleton_eq, card_labelledTree (by omega)]
  by_cases hj : j ∈ Finset.Ico 1 n
  · have hcount := mul_fibreCard hn hik hj
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hden : (0 : ℝ) < ((n ^ (n - 2) : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) _
    rw [cayleyPairMass_eq_div hn hj, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos hden]
    congr 1
    rw [div_eq_div_iff hden.ne' (by positivity)]
    have hcR : (n : ℝ) * (fibreCard i k j : ℝ) =
        (((j + 1) * (n - 2).descFactorial (j - 1) * n ^ (n - 1 - j) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    rw [← hcR]
    have hpow : (n : ℝ) ^ (n - 1) = n * (n : ℝ) ^ (n - 2) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow]
    push_cast
    ring
  · rw [fibreCard_eq_zero hik hj, cayleyPairMass_eq_zero hn hj]
    simp

/-- For distinct labels, the pair law is the finite falling-factorial law supported on
`Finset.Ico 1 n`. This also records that its mass vanishes outside that interval. -/
theorem cayleyPairDistanceLaw_eq_sum {n : ℕ} (hn : 2 ≤ n) (i k : Fin n) (hik : i ≠ k) :
    cayleyPairDistanceLaw n i k =
      ∑ j ∈ Finset.Ico 1 n,
        ENNReal.ofReal (cayleyPairMass n j) • Measure.dirac j := by
  apply Measure.ext_of_singleton
  intro d
  rw [cayleyPairDistanceLaw_apply_singleton_aux hn i k hik, Measure.finsetSum_apply]
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      (ENNReal.ofReal (cayleyPairMass n j) • Measure.dirac j) {d} =
        if j = d then ENNReal.ofReal (cayleyPairMass n j) else 0 := by
    intro j _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply]
    by_cases h : j = d
    · subst h
      simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [cayleyPairMass_eq_zero hn hd, ENNReal.ofReal_zero]

/-- For distinct labels, every singleton mass is the fenced falling-factorial mass. The Cayley
path count is a separate discrete argument, not a quotation of ALEA217. -/
theorem cayleyPairDistanceLaw_apply_singleton {n j : ℕ} (hn : 2 ≤ n) (i k : Fin n)
    (hik : i ≠ k) :
    cayleyPairDistanceLaw n i k {j} = ENNReal.ofReal (cayleyPairMass n j) :=
  cayleyPairDistanceLaw_apply_singleton_aux hn i k hik

/-- The falling-factorial masses form a probability distribution on `1 ≤ j < n`. -/
theorem sum_cayleyPairMass {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, cayleyPairMass n j = 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Finset.sum_congr rfl fun j hj => cayleyPairMass_eq_div hn hj, ← Finset.sum_div,
    ← Nat.cast_sum, sum_pairNumerator hn, Nat.cast_pow]
  exact div_self (by positivity)

/-- The elementary totalized pair-mass bound underlying the inverse-distance estimate. -/
theorem cayleyPairMass_le {n j : ℕ} :
    cayleyPairMass n j ≤ (j + 1 : ℕ) / (n : ℝ) := by
  by_cases hj : j = 0
  · subst j
    simp [cayleyPairMass]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hdesc : ((n - 2).descFactorial j : ℕ) ≤ n ^ j :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
  have hdescReal : (((n - 2).descFactorial j : ℕ) : ℝ) ≤ (n : ℝ) ^ j := by
    exact_mod_cast hdesc
  simp only [cayleyPairMass, Nat.succ_sub_one, Nat.succ_le_succ, Nat.zero_le, ite_true]
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    ((j + 1 + 1 : ℕ) : ℝ) * ((n - 2).descFactorial j : ℕ) / (n : ℝ) ^ (j + 1) ≤
        ((j + 1 + 1 : ℕ) : ℝ) * (n : ℝ) ^ j / (n : ℝ) ^ (j + 1) := by
      gcongr
    _ = ((j + 1 + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [pow_succ]
      field_simp

/-- Normalized graph distance, with unit edges scaled by `1 / √n`. -/
noncomputable def scaledCayleyDistance {n : ℕ} (T : LabelledTree n) (i j : Fin n) : ℝ :=
  (T.1.dist i j : ℝ) / Real.sqrt n

/-- The law of normalized graph distance between two prescribed labels. -/
noncomputable def scaledCayleyPairDistanceLaw (n : ℕ) (i j : Fin n) : Measure ℝ :=
  (uniformCayleyLaw n).map (fun T => scaledCayleyDistance T i j)

/-- The scaled pair law is the pushforward of the natural pair law by `j ↦ j / √n`. -/
theorem scaledCayleyPairDistanceLaw_eq_map (n : ℕ) (i j : Fin n) :
    scaledCayleyPairDistanceLaw n i j =
      (cayleyPairDistanceLaw n i j).map (fun d : ℕ => (d : ℝ) / Real.sqrt n) := by
  rw [scaledCayleyPairDistanceLaw, cayleyPairDistanceLaw,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- The reciprocal of a positive normalized distance, extended by zero on the diagonal. -/
noncomputable def scaledInverseDistance {n : ℕ} (T : LabelledTree n) (i j : Fin n) : ℝ :=
  (scaledCayleyDistance T i j)⁻¹

/-- At graph distance zero, the totalized scaled inverse distance is zero. -/
theorem scaledInverseDistance_of_dist_eq_zero {n : ℕ} (T : LabelledTree n) (i j : Fin n)
    (h : T.1.dist i j = 0) : scaledInverseDistance T i j = 0 := by
  simp [scaledInverseDistance, scaledCayleyDistance, h]

/-- The integrand of the truncated inverse first moment, as a function of graph distance. -/
private noncomputable def truncInverse (n : ℕ) (δ : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) / Real.sqrt n ≤ δ then ((d : ℝ) / Real.sqrt n)⁻¹ else 0

private theorem integral_truncInverse_eq {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j)
    (δ : ℝ) :
    ∫ T in {T | scaledCayleyDistance T i j ≤ δ}, scaledInverseDistance T i j
      ∂uniformCayleyLaw n =
      ∑ d ∈ Finset.Ico 1 n, cayleyPairMass n d * truncInverse n δ d := by
  rw [← integral_indicator MeasurableSet.of_discrete]
  have hfun : ({T | scaledCayleyDistance T i j ≤ δ} : Set (LabelledTree n)).indicator
      (fun T => scaledInverseDistance T i j) =
      fun T => truncInverse n δ (T.1.dist i j) := by
    funext T
    by_cases h : (T.1.dist i j : ℝ) / Real.sqrt n ≤ δ <;>
      simp [truncInverse, scaledInverseDistance, scaledCayleyDistance, h]
  rw [hfun, ← integral_map (φ := fun T : LabelledTree n => T.1.dist i j)
    (f := truncInverse n δ) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  change ∫ d, truncInverse n δ d ∂cayleyPairDistanceLaw n i j = _
  rw [cayleyPairDistanceLaw_eq_sum hn i j hij,
    integral_finsetSum_measure fun d _ =>
      (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (cayleyPairMass_nonneg n d),
    smul_eq_mul]

/-- For any fixed labels, the small positive normalized pair distance has inverse first moment at
most `2 δ`. Distinct labels use the pair-mass bound; on the diagonal the integrand is zero. -/
theorem integral_scaledInverseDistance_pair_le {n : ℕ} (i j : Fin n)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ T in {T | scaledCayleyDistance T i j ≤ δ}, scaledInverseDistance T i j
      ∂uniformCayleyLaw n ≤ 2 * δ := by
  by_cases hij : i = j
  · subst hij
    have hzero : ∀ T : LabelledTree n, scaledInverseDistance T i i = 0 := fun T =>
      scaledInverseDistance_of_dist_eq_zero T i i SimpleGraph.dist_self
    simp only [hzero, integral_zero]
    linarith
  have hval : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hn : 2 ≤ n := by
    have := i.isLt
    have := j.isLt
    omega
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
  have hsq2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [integral_truncInverse_eq hn i j hij δ]
  have hbound : ∀ d ∈ Finset.Ico 1 n, cayleyPairMass n d * truncInverse n δ d ≤
      if (d : ℝ) / Real.sqrt n ≤ δ then 2 / Real.sqrt n else 0 := by
    intro d hd
    rw [Finset.mem_Ico] at hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
    unfold truncInverse
    split_ifs with hc
    · rw [inv_div]
      calc
        cayleyPairMass n d * (Real.sqrt n / d) ≤
            ((d + 1 : ℕ) : ℝ) / n * (Real.sqrt n / d) :=
          mul_le_mul_of_nonneg_right cayleyPairMass_le (by positivity)
        _ ≤ 2 / Real.sqrt n := by
          rw [div_mul_div_comm, div_le_div_iff₀
            (mul_pos (by exact_mod_cast (show 0 < n by omega)) (by linarith)) hsq]
          push_cast
          rw [mul_assoc, hsq2]
          nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ d - 1)]
    · simp
  have hcard : ((((Finset.Ico 1 n).filter fun d : ℕ => (d : ℝ) / Real.sqrt n ≤ δ).card : ℕ) : ℝ)
      ≤ δ * Real.sqrt n := by
    have hsub : (Finset.Ico 1 n).filter (fun d : ℕ => (d : ℝ) / Real.sqrt n ≤ δ) ⊆
        Finset.Icc 1 ⌊δ * Real.sqrt n⌋₊ := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_Ico] at hd
      rw [Finset.mem_Icc]
      refine ⟨hd.1.1, Nat.le_floor ?_⟩
      have h2 := hd.2
      rwa [div_le_iff₀ hsq] at h2
    calc
      ((((Finset.Ico 1 n).filter fun d : ℕ => (d : ℝ) / Real.sqrt n ≤ δ).card : ℕ) : ℝ) ≤
          ((Finset.Icc 1 ⌊δ * Real.sqrt n⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ = (⌊δ * Real.sqrt n⌋₊ : ℝ) := by simp
      _ ≤ δ * Real.sqrt n := Nat.floor_le (by positivity)
  calc
    ∑ d ∈ Finset.Ico 1 n, cayleyPairMass n d * truncInverse n δ d ≤
        ∑ d ∈ Finset.Ico 1 n, (if (d : ℝ) / Real.sqrt n ≤ δ then 2 / Real.sqrt n else 0) :=
      Finset.sum_le_sum hbound
    _ = ((((Finset.Ico 1 n).filter fun d : ℕ => (d : ℝ) / Real.sqrt n ≤ δ).card : ℕ) : ℝ) *
        (2 / Real.sqrt n) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (δ * Real.sqrt n) * (2 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * δ * (Real.sqrt n / Real.sqrt n) := by ring
    _ = 2 * δ := by rw [div_self hsq.ne', mul_one]

/-- Specialization of the pair bound to fixed root `0`; the diagonal case is included. -/
theorem integral_scaledInverseDistance_root_le {n : ℕ} [NeZero n] (j : Fin n)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∫ T in {T | scaledCayleyDistance T (0 : Fin n) j ≤ δ},
      scaledInverseDistance T (0 : Fin n) j
      ∂uniformCayleyLaw n ≤ 2 * δ :=
  integral_scaledInverseDistance_pair_le 0 j δ hδ

/-- Independent uniform labels sampled with replacement collide with probability `1/n`. -/
theorem uniformOfFinset_univ_diag_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n × Fin n)))
      {x | x.1 = x.2} = (n : ℝ≥0∞)⁻¹ := by
  let e : Fin n ≃ {x : Fin n × Fin n // x.1 = x.2} :=
    { toFun := fun i => ⟨(i, i), rfl⟩
      invFun := fun x => x.1.1
      left_inv := fun _ => rfl
      right_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact x.2 }
  have hcard : (Finset.univ.filter fun x : Fin n × Fin n => x.1 = x.2).card = n := by
    calc
      _ = Fintype.card {x : Fin n × Fin n // x.1 = x.2} :=
        (Fintype.card_subtype fun x : Fin n × Fin n => x.1 = x.2).symm
      _ = Fintype.card (Fin n) := Fintype.card_congr e.symm
      _ = n := Fintype.card_fin n
  calc
    _ = (n : ℝ≥0∞) / (n * n : ℕ) := by
      rw [Measure.uniformOfFinset_apply]
      congr 1
      · norm_cast
        simpa only [Set.mem_ofPred_eq] using hcard
      · simp [Fintype.card_prod]
    _ = (n : ℝ≥0∞)⁻¹ := by
      rw [Nat.cast_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp)]
      calc
        ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹) * n =
            (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞)⁻¹ * n) := by ring
        _ = (n : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt hn)) (by simp), mul_one]

/-- The normalized-distance law under independent sampling with replacement. Its collision atom
must be added to the distinct-label law. It is zero at `n = 0`, `dirac 0` at `n = 1`, and has
positive mass `(1 - 1/n) * cayleyPairMass n j` at `j / √n` for distinct-label distances. -/
noncomputable def iidScaledCayleyDistanceLaw (n : ℕ) : Measure ℝ :=
  ((uniformCayleyLaw n).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin n × Fin n)))).map
    (fun x => scaledCayleyDistance x.1 x.2.1 x.2.2)


private theorem prod_uniformOfFinset_univ {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).prod
      (Measure.uniformOfFinset (Finset.univ : Finset β)) =
        Measure.uniformOfFinset (Finset.univ : Finset (α × β)) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
    Finset.card_univ]
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]

/-- The collision atom of the iid normalized-distance law is exactly `1/n`. -/
theorem iidScaledCayleyDistanceLaw_zero {n : ℕ} (hn : 1 ≤ n) :
    iidScaledCayleyDistanceLaw n {0} = (n : ℝ≥0∞)⁻¹ := by
  classical
  let D : Set (LabelledTree n × (Fin n × Fin n)) := {x | x.2.1 = x.2.2}
  have hsqrt : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hn))
  have hpre : (fun x : LabelledTree n × (Fin n × Fin n) =>
      scaledCayleyDistance x.1 x.2.1 x.2.2) ⁻¹' {0} = D := by
    ext ⟨T, i, j⟩
    change scaledCayleyDistance T i j = 0 ↔ i = j
    rw [scaledCayleyDistance, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact T.2.connected.dist_eq_zero_iff.mp (by exact_mod_cast h)
      · exact (hsqrt h).elim
    · intro h
      subst j
      simp
  rw [iidScaledCayleyDistanceLaw, uniformCayleyLaw, prod_uniformOfFinset_univ,
    Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton 0)]
  change Measure.uniformOfFinset Finset.univ ((fun x : LabelledTree n × (Fin n × Fin n) =>
      scaledCayleyDistance x.1 x.2.1 x.2.2) ⁻¹' {0}) = _
  rw [hpre]
  let e : (LabelledTree n × Fin n) ≃ {x : LabelledTree n × (Fin n × Fin n) //
      x ∈ D} :=
    { toFun := fun x => ⟨(x.1, x.2, x.2), rfl⟩
      invFun := fun x => (x.1.1, x.1.2.1)
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨T, i, j⟩, h⟩
        change i = j at h
        exact Subtype.ext (Prod.ext rfl (Prod.ext rfl h)) }
  have hcard : (Finset.univ.filter fun x : LabelledTree n × (Fin n × Fin n) => x ∈ D).card =
      Fintype.card (LabelledTree n) * n := by
    calc
      _ = Fintype.card {x : LabelledTree n × (Fin n × Fin n) // x ∈ D} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (LabelledTree n × Fin n) := Fintype.card_congr e.symm
      _ = Fintype.card (LabelledTree n) * n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hN0 : (Fintype.card (LabelledTree n) : ℝ≥0∞) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, card_labelledTree hn]
    positivity
  calc
    _ = ((Fintype.card (LabelledTree n) * n : ℕ) : ℝ≥0∞) /
        ((Fintype.card (LabelledTree n) * (n * n) : ℕ) : ℝ≥0∞) := by
      rw [Measure.uniformOfFinset_apply]
      congr 1
      · norm_cast
        convert hcard using 1
        congr 1
        ext x
        simp
      · simp [Fintype.card_prod]
    _ = (n : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_eq_inv_mul, Nat.cast_mul, Nat.cast_mul,
        ENNReal.mul_inv (by simp [hN0]) (by simp), ENNReal.mul_inv (by simp) (by simp)]
      calc
        ((Fintype.card (LabelledTree n) : ℝ≥0∞)⁻¹ *
            ((n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹)) *
            ((Fintype.card (LabelledTree n) * n : ℕ) : ℝ≥0∞) =
            ((Fintype.card (LabelledTree n) : ℝ≥0∞) *
              (Fintype.card (LabelledTree n) : ℝ≥0∞)⁻¹) *
              (n * (n : ℝ≥0∞)⁻¹) * (n : ℝ≥0∞)⁻¹ := by
          rw [Nat.cast_mul]
          ring
        _ = (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _)]
          ring
        _ = (n : ℝ≥0∞)⁻¹ := by
          have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
          rw [ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n)]
          simp

private theorem cayleyPairDistanceLaw_tail {N : ℕ} (hN : 2 ≤ N) (i k : Fin N) (hik : i ≠ k)
    (M : ℕ) :
    (cayleyPairDistanceLaw N i k {d | M < d}).toReal =
      (((N - 2).descFactorial M : ℕ) : ℝ) / (N : ℝ) ^ M := by
  rw [cayleyPairDistanceLaw_eq_sum hN i k hik, Measure.finsetSum_apply]
  have hterm : ∀ j ∈ Finset.Ico 1 N,
      (ENNReal.ofReal (cayleyPairMass N j) • Measure.dirac j) {d | M < d} =
        if M < j then ENNReal.ofReal (cayleyPairMass N j) else 0 := by
    intro j _
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply, Set.indicator_apply]
    by_cases h : M < j <;> simp [h]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top]
  have hfilter : (Finset.Ico 1 N).filter (fun j => M < j) = Finset.Ico (M + 1) N := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hsub : ∀ j ∈ Finset.Ico (M + 1) N, j ∈ Finset.Ico 1 N := by
    intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    omega
  rw [hfilter, Finset.sum_congr rfl fun j _ => ENNReal.toReal_ofReal (cayleyPairMass_nonneg N j),
    Finset.sum_congr rfl fun j hj => cayleyPairMass_eq_div hN (hsub j hj), ← Finset.sum_div,
    ← Nat.cast_sum]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  by_cases hM : M ≤ N - 1
  · rw [sum_pairNumerator_tail hN M hM, div_eq_div_iff (by positivity) (by positivity)]
    have hpow : (N : ℝ) ^ (N - 1) = (N : ℝ) ^ (N - 1 - M) * (N : ℝ) ^ M := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    push_cast
    ring
  · have h1 : Finset.Ico (M + 1) N = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    have h2 : (N - 2).descFactorial M = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2]
    simp

/-- The scaled pair-distance tail converges to the Rayleigh survival function. Shifting the index
by two removes the finite-prefix case split. -/
theorem tendsto_cayleyPairDistance_rayleigh (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
      (scaledCayleyPairDistanceLaw (n + 2) (0 : Fin (n + 2)) (1 : Fin (n + 2))
        {y | x < y}).toReal) atTop (𝓝 (Real.exp (-x ^ 2 / 2))) := by
  refine (tendsto_descFactorial_div_pow x hx).congr fun n => ?_
  have hs : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hpre : (fun d : ℕ => (d : ℝ) / Real.sqrt ((n + 2 : ℕ) : ℝ)) ⁻¹' {y | x < y} =
      {d | ⌊x * Real.sqrt ((n : ℝ) + 2)⌋₊ < d} := by
    ext d
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    push_cast
    rw [lt_div_iff₀ hs, Nat.floor_lt (mul_nonneg hx hs.le)]
  rw [scaledCayleyPairDistanceLaw_eq_map, Measure.map_apply (measurable_of_countable _)
    (show MeasurableSet {y : ℝ | x < y} from measurableSet_Ioi), hpre,
    cayleyPairDistanceLaw_tail (by omega) _ _ (by simp) _, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_ofNat]


end
end BGW.Combinatorics.CayleyPairDistance
