/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.ExponentialRace

/-!
# The individual winner in a finite exponential race

Winner events are strict comparisons of actual independent clocks. Splitting the selected clock
from the remaining product identifies its exact winner probability. The module also proves almost
sure existence and uniqueness of the winner and almost sure absence of ties.

Consumers with `[DecidableEq ι]` may need `convert` for the `Fintype {j // j ≠ i}` instance.

## Provenance

The generic declarations below are verbatim ports from the formalization accompanying
[BellinBlancRenaudieKammererKortchemski2023]:
`clockWins`, `measurableSet_clockWins`, `clockWins_disjoint`, `independent_clock_split_law`,
`independent_clock_and_rest_minimum`, `sum_rate_split`, `independent_exponential_clock_wins`,
`independent_exponential_has_winner`, `independent_two_clock_law`,
`independent_exponential_pair_tie_null`, and `independent_exponential_no_ties`.
-/

@[expose] public section

namespace BGW.Probability

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

/-- The event in which clock `i` is strictly earlier than every other clock. -/
def clockWins {ι : Type*} (i : ι) : Set (ι → ℝ) :=
  {t | ∀ j, j ≠ i → t i < t j}

/-- The sole clock indexed by `Fin 1` wins with canonical-product mass one. -/
theorem independent_exponential_fin_one_wins
    (rate : Fin 1 → ℝ) (hr : ∀ j, 0 < rate j) :
    (Measure.pi (fun j : Fin 1 => expMeasure (rate j))) (clockWins 0) = 1 := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  have hW : clockWins (0 : Fin 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t j hj
    exact (hj (Subsingleton.elim j 0)).elim
  rw [hW, measure_univ]

/-- The strict winner event of any clock in a finite family is measurable. -/
theorem measurableSet_clockWins {ι : Type*} [Fintype ι] (i : ι) :
    MeasurableSet (clockWins i) := by
  have he : clockWins i = ⋂ j : ι, {t : ι → ℝ | j ≠ i → t i < t j} := by
    ext t
    simp [clockWins]
  rw [he]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j = i
  · simp [hj]
  · simpa [hj] using measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-- Two distinct clocks cannot both be strictly earlier than every other clock. -/
theorem clockWins_disjoint {ι : Type*} {i j : ι} (hij : i ≠ j) :
    Disjoint (clockWins i) (clockWins j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  exact (hi j hij.symm).not_gt (hj i hij)

/-- Splitting off clock `i` maps the canonical independent exponential product law to the product
of that clock's law and the canonical product law of all remaining clocks. Helper lemma. -/
theorem independent_clock_split_law {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ i, 0 < rate i) (i : ι) :
    (Measure.pi (fun j => expMeasure (rate j))).map
      (fun t : ι → ℝ => (t i, fun j : {j // j ≠ i} => t j)) =
      (expMeasure (rate i)).prod
        (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j))) := by
  let : Fintype {j // j = i} := Subtype.fintype (fun j : ι => j = i)
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  have hs := (measurePreserving_piEquivPiSubtypeProd
    (fun j => expMeasure (rate j)) (fun j => j = i)).map_eq
  have he := (measurePreserving_eval
    (fun j : {j // j = i} => expMeasure (rate j)) ⟨i, rfl⟩).map_eq
  calc
    _ = ((Measure.pi (fun j => expMeasure (rate j))).map e).map
        (Prod.map (fun t : {j // j = i} → ℝ => t ⟨i, rfl⟩) id) := by
      rw [Measure.map_map
        ((measurable_pi_apply ⟨i, rfl⟩).prodMap measurable_id) e.measurable]
      rfl
    _ = _ := by
      rw [hs]
      have hmap := Measure.map_prod_map
        (Measure.pi (fun j : {j // j = i} => expMeasure (rate j)))
        (Measure.pi (fun j : {j // j ≠ i} => expMeasure (rate j)))
        (show Measurable (fun t : {j // j = i} → ℝ => t ⟨i, rfl⟩) from
          measurable_pi_apply (⟨i, rfl⟩ : {j // j = i}))
        (show Measurable (id : ({j // j ≠ i} → ℝ) → _) from measurable_id)
      rw [← hmap, he, Measure.map_id]

/-- When at least one other clock exists, clock `i` and the minimum of all remaining clocks are
independent exponentials with the original and remaining-summed rates. This is not the
winner–minimum–residual factorization: it contains no residual law. Helper lemma. -/
theorem independent_clock_and_rest_minimum {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ i, 0 < rate i) (i : ι)
    [Nonempty {j // j ≠ i}] :
    (Measure.pi (fun j => expMeasure (rate j))).map
      (fun t : ι → ℝ => (t i, earliestClock (fun j : {j // j ≠ i} => t j))) =
      (expMeasure (rate i)).prod (expMeasure (∑ j : {j // j ≠ i}, rate j)) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  have hs := independent_clock_split_law rate hr i
  have hm : Measurable (fun t : ι → ℝ => (t i, fun j : {j // j ≠ i} => t j)) :=
    (measurable_pi_apply i).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (j : ι))
  calc
    _ = ((Measure.pi (fun j => expMeasure (rate j))).map
        (fun t : ι → ℝ => (t i, fun j : {j // j ≠ i} => t j))).map
        (Prod.map id earliestClock) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_earliestClock) hm]
      rfl
    _ = _ := by
      rw [hs, ← Measure.map_prod_map _ _ measurable_id measurable_earliestClock,
        Measure.map_id, earliestClock_law (fun j : {j // j ≠ i} => rate j)
          (fun j => hr j)]

/-- A finite rate sum splits into the selected rate and the sum over all distinct indices.
Helper lemma. -/
theorem sum_rate_split {ι : Type*} [Fintype ι] (rate : ι → ℝ) (i : ι) :
    (∑ j, rate j) = rate i + ∑ j : {j // j ≠ i}, rate j := by
  let : Fintype {j // j = i} := Subtype.fintype (fun j : ι => j = i)
  have : Subsingleton {j // j = i} :=
    ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) rate
  rw [Fintype.sum_subsingleton _ ⟨i, rfl⟩] at hs
  exact hs.symm

/-- Exact winner probabilities for an arbitrary finite family of actual independent exponential
clocks, including a singleton family. -/
theorem independent_exponential_clock_wins {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) (i : ι) :
    (Measure.pi (fun j => expMeasure (rate j))) (clockWins i) =
      ENNReal.ofReal (rate i / ∑ j, rate j) := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  by_cases hn : Nonempty {j // j ≠ i}
  · let := hn
    have hsum : 0 < ∑ j : {j // j ≠ i}, rate j :=
      Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
    have hm : Measurable (fun t : ι → ℝ =>
        (t i, earliestClock (fun j : {j // j ≠ i} => t j))) :=
      (measurable_pi_apply i).prodMk
        (measurable_earliestClock.comp (Measurable.of_eval
          (fun j : {j // j ≠ i} => measurable_pi_apply (j : ι))))
    have hW : clockWins i = (fun t : ι → ℝ =>
        (t i, earliestClock (fun j : {j // j ≠ i} => t j))) ⁻¹'
        {z : ℝ × ℝ | z.1 < z.2} := by
      ext t
      simp only [clockWins, Set.mem_ofPred_eq, Set.mem_preimage,
        earliestClock, Finset.lt_inf'_iff, Finset.mem_univ, forall_const]
      constructor
      · intro ht j
        exact ht j j.property
      · intro ht j hj
        exact ht ⟨j, hj⟩
    rw [hW, ← Measure.map_apply hm (measurableSet_lt measurable_fst measurable_snd),
      independent_clock_and_rest_minimum rate hr i,
      exponential_race_left (hr i) hsum, sum_rate_split rate i]
  · have hi : ∀ j, j = i := by
      intro j
      by_contra hj
      exact hn ⟨⟨j, hj⟩⟩
    have : Subsingleton ι := ⟨fun a b => (hi a).trans (hi b).symm⟩
    have hW : clockWins i = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t j hj
      exact (hj (hi j)).elim
    rw [hW, measure_univ, Fintype.sum_subsingleton rate i,
      div_self (hr i).ne', ENNReal.ofReal_one]

/-- A nonempty finite family of independent positive-rate exponential clocks almost surely has a
clock that is strictly earlier than every other clock. -/
theorem independent_exponential_has_winner {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) :
    ∀ᵐ t ∂Measure.pi (fun j => expMeasure (rate j)), ∃ i, t ∈ clockWins i := by
  have : ∀ j, IsProbabilityMeasure (expMeasure (rate j)) :=
    fun j => isProbabilityMeasure_expMeasure (hr j)
  have hs : 0 < ∑ j, rate j := Finset.sum_pos (fun j _ => hr j) Finset.univ_nonempty
  have he : {t : ι → ℝ | ∃ i, t ∈ clockWins i} = ⋃ i, clockWins i := by
    ext t
    simp
  apply (mem_ae_iff_prob_eq_one
    (show MeasurableSet {t : ι → ℝ | ∃ i, t ∈ clockWins i} from
      he.symm ▸ MeasurableSet.iUnion measurableSet_clockWins)).mpr
  rw [he, measure_iUnion (fun i j hij => clockWins_disjoint hij) measurableSet_clockWins,
    tsum_fintype]
  simp_rw [independent_exponential_clock_wins rate hr]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (hr j).le hs.le),
    ← Finset.sum_div, div_self hs.ne', ENNReal.ofReal_one]

/-- Nonempty finite independent exponential clocks almost surely have exactly one strict winner;
uniqueness uses disjointness of strict winner events rather than an arbitrary tie-breaking rule. -/
theorem independent_exponential_existsUnique_winner {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) :
    ∀ᵐ t ∂Measure.pi (fun j => expMeasure (rate j)), ∃! i, t ∈ clockWins i := by
  filter_upwards [independent_exponential_has_winner rate hr] with t ht
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (clockWins_disjoint hji) hj hi

/-- The joint law of any two distinct coordinates of the independent exponential product is the
product of their two exponential laws. Helper lemma. -/
theorem independent_two_clock_law {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) (i j : ι) (hji : j ≠ i) :
    (Measure.pi (fun k => expMeasure (rate k))).map (fun t : ι → ℝ => (t i, t j)) =
      (expMeasure (rate i)).prod (expMeasure (rate j)) := by
  have : ∀ k, IsProbabilityMeasure (expMeasure (rate k)) :=
    fun k => isProbabilityMeasure_expMeasure (hr k)
  have hs := independent_clock_split_law rate hr i
  have he := (measurePreserving_eval
    (fun k : {k // k ≠ i} => expMeasure (rate k)) ⟨j, hji⟩).map_eq
  have hm : Measurable (fun t : ι → ℝ => (t i, fun k : {k // k ≠ i} => t k)) :=
    (measurable_pi_apply i).prodMk
      (Measurable.of_eval fun k => measurable_pi_apply (k : ι))
  calc
    _ = ((Measure.pi (fun k => expMeasure (rate k))).map
        (fun t : ι → ℝ => (t i, fun k : {k // k ≠ i} => t k))).map
        (Prod.map id (fun t : {k // k ≠ i} → ℝ => t ⟨j, hji⟩)) := by
      rw [Measure.map_map
        (measurable_id.prodMap (measurable_pi_apply ⟨j, hji⟩)) hm]
      rfl
    _ = _ := by
      rw [hs]
      have hmap := Measure.map_prod_map (expMeasure (rate i))
        (Measure.pi (fun k : {k // k ≠ i} => expMeasure (rate k)))
        (show Measurable (id : ℝ → ℝ) from measurable_id)
        (show Measurable (fun t : {k // k ≠ i} → ℝ => t ⟨j, hji⟩) from
          measurable_pi_apply (⟨j, hji⟩ : {k // k ≠ i}))
      rw [← hmap, Measure.map_id, he]

/-- Any specified pair of distinct independent exponential clocks has tie probability zero. -/
theorem independent_exponential_pair_tie_null {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) (i j : ι) (hji : j ≠ i) :
    (Measure.pi (fun k => expMeasure (rate k))) {t | t i = t j} = 0 := by
  have : IsProbabilityMeasure (expMeasure (rate j)) := isProbabilityMeasure_expMeasure (hr j)
  have : NullSingletonClass (expMeasure (rate j)) := by
    change NullSingletonClass (volume.withDensity (gammaPDF 1 (rate j)))
    infer_instance
  have hprod : ((expMeasure (rate i)).prod (expMeasure (rate j)))
      {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have hsingle : ∀ x : ℝ, {y : ℝ | x = y} = {x} := by
      intro x
      ext y
      simp [eq_comm]
    simp only [Set.preimage_ofPred_eq, hsingle, measure_singleton, lintegral_zero]
  have hm : Measurable (fun t : ι → ℝ => (t i, t j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have he := independent_two_clock_law rate hr i j hji
  have hh := congrArg (fun μ : Measure (ℝ × ℝ) => μ {z | z.1 = z.2}) he
  rw [Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd), hprod] at hh
  exact hh

/-- Independent positive-rate exponential clocks indexed by a finite type are almost surely
pairwise distinct, equivalently the clock-time family is almost surely injective. -/
theorem independent_exponential_no_ties {ι : Type*} [Fintype ι]
    (rate : ι → ℝ) (hr : ∀ j, 0 < rate j) :
    ∀ᵐ t ∂Measure.pi (fun j => expMeasure (rate j)), Function.Injective t := by
  apply (ae_all_iff).mpr
  intro i
  apply (ae_all_iff).mpr
  intro j
  by_cases hji : j = i
  · exact Filter.Eventually.of_forall fun _ _ => hji.symm
  · have hnull := independent_exponential_pair_tie_null rate hr i j hji
    have hn : ∀ᵐ t ∂Measure.pi (fun k => expMeasure (rate k)), t i ≠ t j := by
      rw [ae_iff]
      simpa only [not_not] using hnull
    exact hn.mono fun _ ht he => (ht he).elim

/-- For two unequal positive rates indexed by `Fin 2`, the first clock's canonical-product winner
probability is `a/(a+b)`. The hypothesis `a ≠ b` is unused: the formula holds for all
positive rates. -/
theorem independent_exponential_fin_two_wins_left_of_ne
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) :
    (Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))) (clockWins 0) =
      ENNReal.ofReal (a / (a + b)) := by
  have hr : ∀ j, 0 < (![a, b] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  simpa using independent_exponential_clock_wins (![a, b] : Fin 2 → ℝ) hr 0

/-- For two unequal positive rates indexed by `Fin 2`, the second clock's canonical-product winner
probability is `b/(a+b)`. The hypothesis `a ≠ b` is unused: the formula holds for all
positive rates. -/
theorem independent_exponential_fin_two_wins_right_of_ne
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (_hab : a ≠ b) :
    (Measure.pi (fun j : Fin 2 => expMeasure (![a, b] j))) (clockWins 1) =
      ENNReal.ofReal (b / (a + b)) := by
  have hr : ∀ j, 0 < (![a, b] : Fin 2 → ℝ) j := by
    intro j
    fin_cases j
    · simpa using ha
    · simpa using hb
  simpa using independent_exponential_clock_wins (![a, b] : Fin 2 → ℝ) hr 1

end BGW.Probability
