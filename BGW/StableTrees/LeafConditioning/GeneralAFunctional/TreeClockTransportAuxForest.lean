/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAInf.Forest
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
public import BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
public import BGW.StableTrees.LeafConditioning.LeafConcentration.Chernoff
import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import BGW.Probability.RandomWalk.Basic

/-!
# Exponential concentration for marked forests

Private marked-forest estimates needed by the clock-transport density argument.
-/


namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

namespace GeneralAInf.Forest

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.GeneralA.Marked
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedWalk
open BGW.StableTrees.LeafConditioning.GeneralA.Regroup
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open BGW.StableTrees.LeafConditioning.GeneralA.MarkedTime
open BGW.Probability.RandomWalk
open scoped ENNReal Topology BigOperators Classical unitInterval

noncomputable section

/-- Conditional law of a marked step, retained as a private clock-helper abbreviation. -/
noncomputable abbrev insideMarkLaw (μ : PMF ℕ) (A : Set ℕ) : Measure ℤ :=
  normalizedFinite (markedStep (fun k => μ k) A)

/-- Conditional law of an unmarked step, retained as a private clock-helper abbreviation. -/
noncomputable abbrev outsideMarkLaw (μ : PMF ℕ) (A : Set ℕ) : Measure ℤ :=
  normalizedFinite (unmarkedStep (fun k => μ k) A)

attribute [local instance] Classical.propDecidable

private theorem markedWalk_apply_forestBridge (w : ℕ → ℝ≥0∞) (A : Set ℕ) (j p n : ℕ) :
    markedWalk w A p n {-(j : ℤ)} =
      ∑' ω : Fin p → ℕ, (markedForestBridges A j p n).indicator
        (fun ω => ∏ i, w (ω i)) ω := by
  rw [markedWalk, Measure.sum_apply _ (measurableSet_singleton _)]
  apply tsum_congr
  intro ω
  rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  have hsum : wordSum ω = (∑ i, ω i : ℕ) - (p : ℤ) := by
    simp [wordSum, Finset.sum_sub_distrib]
  by_cases hω : ω ∈ markedForestBridges A j p n
  · have hp : ∑ i, ω i + j = p := hω.1
    have hn : markCount A ω = n := hω.2
    have hend : wordSum ω = -(j : ℤ) := by rw [hsum]; omega
    simp [hω, hn, hend]
  · have hnot : ¬ (∑ i, ω i + j = p ∧ markCount A ω = n) := by
      simpa only [markedForestBridges, PlaneForest.markedForestBridges,
        Set.mem_ofPred_eq, markCount] using hω
    by_cases hend : wordSum ω = -(j : ℤ)
    · have hp : ∑ i, ω i + j = p := by rw [hsum] at hend; omega
      have hn : markCount A ω ≠ n := fun hn => hnot ⟨hp, hn⟩
      simp [hω, hn]
    · simp [hω, hend]

private theorem intWalk_smul (r : ℝ≥0∞) (ν : Measure ℤ) (n : ℕ) :
    intWalk (r • ν) n = r ^ n • intWalk ν n := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
    rw [intWalk, ih, Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, ← pow_succ]
    rfl

/-- **The generalized marked-forest factorization.** -/
theorem marked_forest_factorization {μ : PMF ℕ} (A : Set ℕ)
    {j p n : ℕ} (hj : 1 ≤ j) (hp : 1 ≤ p) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure) (GeneralA.MarkedLaw.forestAEvent A j p n)
      =
      (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ *
        ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) *
        ((intWalk (insideMarkLaw μ A) n).conv (intWalk (outsideMarkLaw μ A) (p - n)))
          {-(j : ℤ)} := by
  let α := markedStep (fun k => μ k) A
  let β := unmarkedStep (fun k => μ k) A
  have hαfin : IsFiniteMeasure α := by
    dsimp [α]
    rw [markedStep_eq_map_restrict]
    infer_instance
  have hβfin : IsFiniteMeasure β := by
    dsimp [β, unmarkedStep]
    rw [markedStep_eq_map_restrict]
    infer_instance
  let := hαfin
  let := hβfin
  have := normalized_probability α
  have := normalized_probability β
  have hα : μ.toMeasure A • normalizedFinite α = α := by
    simpa only [α, markedStep_mass] using mass_smul_normalized α
  have hβ : (1 - μ.toMeasure A) • normalizedFinite β = β := by
    have hm : β Set.univ = 1 - μ.toMeasure A := by
      dsimp [β, unmarkedStep]
      rw [markedStep_mass, prob_compl_eq_one_sub MeasurableSet.of_discrete]
    rw [← hm]
    exact mass_smul_normalized β
  have hαwalk : intWalk α n = (μ.toMeasure A) ^ n • intWalk (normalizedFinite α) n := by
    calc
      intWalk α n = intWalk (μ.toMeasure A • normalizedFinite α) n :=
        congrArg (fun ν => intWalk ν n) hα.symm
      _ = (μ.toMeasure A) ^ n • intWalk (normalizedFinite α) n := intWalk_smul _ _ _
  have hβwalk : intWalk β (p - n) =
      (1 - μ.toMeasure A) ^ (p - n) • intWalk (normalizedFinite β) (p - n) := by
    calc
      intWalk β (p - n) = intWalk ((1 - μ.toMeasure A) • normalizedFinite β) (p - n) :=
        congrArg (fun ν => intWalk ν (p - n)) hβ.symm
      _ = (1 - μ.toMeasure A) ^ (p - n) • intWalk (normalizedFinite β) (p - n) :=
        intWalk_smul _ _ _
  have hnorm : ((intWalk α n).conv (intWalk β (p - n))) {-(j : ℤ)} =
      ((μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) *
        ((intWalk (normalizedFinite α) n).conv (intWalk (normalizedFinite β) (p - n))) {-(j : ℤ)} :=
          by
    rw [hαwalk, hβwalk, Measure.conv_smul_left, Measure.conv_smul_right]
    simp only [Measure.smul_apply, smul_eq_mul, smul_smul]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  calc
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure) (GeneralA.MarkedLaw.forestAEvent A j p n)
      =
        (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) *
          (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure) (GeneralA.MarkedLaw.forestAEvent A j
            p n)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 (by simp), one_mul]
    _ = (p : ℝ≥0∞)⁻¹ * (j * markedWalk (fun k => μ k) A p n {-(j : ℤ)}) := by
      rw [GeneralA.MarkedLaw.pi_bienaymeLaw_forestAEvent]
      simp only [PMF.toMeasure_apply_singleton μ _ (measurableSet_singleton _)]
      rw [natCast_mul_forestAWeight A (fun k => μ k) hj p n,
        markedWalk_apply_forestBridge]
    _ = (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ * markedWalk (fun k => μ k) A p n {-(j : ℤ)} := by
      ac_rfl
    _ = (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ *
        ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) *
        ((intWalk (insideMarkLaw μ A) n).conv (intWalk (outsideMarkLaw μ A) (p - n)))
          {-(j : ℤ)} := by
      rw [markedWalk_binomial]
      simp only [Measure.smul_apply, smul_eq_mul]
      change (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ *
        ((p.choose n : ℝ≥0∞) * ((intWalk α n).conv (intWalk β (p - n))) {-(j : ℤ)}) = _
      rw [hnorm]
      change _ = (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ *
        ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) *
        ((intWalk (normalizedFinite α) n).conv (intWalk (normalizedFinite β) (p - n))) {-(j : ℤ)}
      ac_rfl

private theorem binomial_marks (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) (p n : ℕ) :
    (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) =
      (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False ⟨m, hm0.le, hm1.le⟩)).real
        {ω | (∑ k ∈ Finset.range p, if ω k then (1 : ℝ) else 0) = n} := by
  let q : I := ⟨m, hm0.le, hm1.le⟩
  let P : Measure (ℕ → Prop) := Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False q)
  let X : ℕ → (ℕ → Prop) → ℝ := fun i ω => if ω i then 1 else 0
  let Y : Fin p → (Fin p → Prop) → ℝ := fun i ω => if ω i then 1 else 0
  let v : (Fin p → Prop) → Set (Fin p) := fun ω => {i | ω i}
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hvec : P.map (fun ω (i : Fin p) => ω (i : ℕ)) =
      Measure.pi (fun _ : Fin p => bernoulliMeasure True False q) := by
    dsimp [P]
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hv : (Measure.pi (fun _ : Fin p => bernoulliMeasure True False q)).map v = setBer(Set.univ,
    q) := by
    rw [setBernoulli_eq_map, Measure.infinitePi_eq_pi]
    simp only [Set.mem_univ]
    rfl
  have hsum (ω : Fin p → Prop) : Set.ncard (v ω) = ∑ i, Y i ω := by
    classical
    rw [Set.ncard_eq_toFinset_card']
    dsimp only [v]
    change (({i | ω i} : Set (Fin p)).toFinset.card : ℝ) = _
    rw [Set.toFinset_ofPred, Finset.card_filter]
    push_cast
    rfl
  have hmap : (Measure.pi (fun _ : Fin p => bernoulliMeasure True False q)).map
      (fun ω => ∑ i, Y i ω) = ((setBer((Set.univ : Set (Fin p)), q)).map (fun s : Set (Fin p) =>
        (Set.ncard s : ℝ))) := by
    rw [← hv, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext ω
    exact (hsum ω).symm
  have hformula := map_ncard_setBernoulli_real_singleton (u := (Set.univ : Set (Fin p)))
    Set.finite_univ q n
  have hcastformula : (((setBer((Set.univ : Set (Fin p)), q)).map (fun s : Set (Fin p) => (Set.ncard
    s : ℝ)))).real {(n : ℝ)} =
      (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) := by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_singleton _)]
    have hpre : (fun s : Set (Fin p) => (Set.ncard s : ℝ)) ⁻¹' {(n : ℝ)} =
        Set.ncard ⁻¹' {n} := by ext s; simp
    rw [hpre, ← map_measureReal_apply measurable_ncard (measurableSet_singleton _)]
    simpa using hformula
  change (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) = P.real {ω | ∑ k ∈ Finset.range p, X k ω = n}
  simp_rw [Finset.sum_range]
  symm
  calc
    P.real {ω | ∑ i : Fin p, X (i : ℕ) ω = n} =
        (P.map (fun ω (i : Fin p) => ω (i : ℕ))).real {v | ∑ i, Y i v = n} := by
      symm
      simpa [X, Y] using
        (map_measureReal_apply (μ := P) (f := fun ω (i : Fin p) => ω (i : ℕ))
          (s := {v | ∑ i, Y i v = (n : ℝ)}) (by fun_prop) MeasurableSet.of_discrete)
    _ = (Measure.pi (fun _ : Fin p => bernoulliMeasure True False q)).real
        {v | ∑ i, Y i v = n} := by rw [hvec]
    _ = ((Measure.pi (fun _ : Fin p => bernoulliMeasure True False q)).map
        (fun v => ∑ i, Y i v)).real {(n : ℝ)} := by
      symm
      apply map_measureReal_apply (by fun_prop) (measurableSet_singleton _)
    _ = _ := by rw [hmap, hcastformula]

private theorem binomial_chernoff (m : ℝ) (hm0 : 0 < m) (hm1 : m < 1) {a : ℝ} (ha : 0 < a)
    {p n : ℕ} (hp : 1 ≤ p) :
    ((m + a < (n : ℝ) / p → (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) ≤
      2 * Real.exp (-(p * phiStar m (m + a)))) ∧
    ((n : ℝ) / p < m - a → (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) ≤
      2 * Real.exp (-(p * phiStar m (m - a))))) := by
  let q : I := ⟨m, hm0.le, hm1.le⟩
  let P : Measure (ℕ → Prop) := Measure.infinitePi (fun _ : ℕ => bernoulliMeasure True False q)
  let X : ℕ → (ℕ → Prop) → ℝ := fun i ω => if ω i then 1 else 0
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hX : ∀ i, Measurable (X i) := by
    intro i
    have hm : MeasurableSet {ω : ℕ → Prop | ω i} := by
      have ht : MeasurableSet ({True} : Set Prop) := MeasurableSet.of_discrete
      have h := (measurable_pi_apply i : Measurable (fun ω : ℕ → Prop => ω i)) ht
      convert h using 1; ext ω; simp
    change Measurable (fun ω : ℕ → Prop => if ω i then (1 : ℝ) else 0)
    exact Measurable.ite hm measurable_const measurable_const
  have hind : iIndepFun X P := by
    dsimp [X, P]
    exact iIndepFun_infinitePi (X := fun (_ : ℕ) (b : Prop) => if b then (1 : ℝ) else 0)
      (fun _ => Measurable.of_discrete)
  have heval (i : ℕ) : P.map (Function.eval i) = bernoulliMeasure True False q := by
    exact Measure.infinitePi_map_eval _ _
  have hber : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal m ∧
      P {ω | X i ω = 0} = ENNReal.ofReal (1 - m) := by
    intro i
    have h1 : P {ω | X i ω = 1} = (bernoulliMeasure True False q) {True} := by
      rw [← heval i, Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
      congr 1
      ext ω
      simp [X]
    have h0 : P {ω | X i ω = 0} = (bernoulliMeasure True False q) {False} := by
      rw [← heval i, Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
      congr 1
      ext ω
      simp [X]
    rw [h1, h0]
    rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton _) (by simp) (by simp),
      bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton _) (by simp) (by simp)]
    constructor
    · symm
      change ENNReal.ofReal (unitInterval.toNNReal q).1 = ↑(unitInterval.toNNReal q)
      exact ENNReal.ofReal_coe_nnreal
    · rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
  obtain ⟨hu, hl⟩ :=
    BGW.StableTrees.LeafConditioning.LeafConcentration.Chernoff.chernoff_bernoulli_tails P hm0 hm1 X
    hX hind hber ha hp
  rw [binomial_marks m hm0 hm1 p n]
  constructor
  · intro hn
    apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hu
    intro ω hω
    change (∑ k ∈ Finset.range p, X k ω) = n at hω
    change m + a < (∑ k ∈ Finset.range p, X k ω) / p
    rwa [hω]
  · intro hn
    apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hl
    intro ω hω
    change (∑ k ∈ Finset.range p, X k ω) = n at hω
    change (∑ k ∈ Finset.range p, X k ω) / p < m - a
    rwa [hω]


private theorem forest_event_le_binomial {μ : PMF ℕ} (A : Set ℕ) {j : ℕ} (hj : 1 ≤ j) (p n : ℕ) :
    (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure) (GeneralA.MarkedLaw.forestAEvent A j p n)
      ≤
      (j : ℝ≥0∞) * ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n *
        (1 - μ.toMeasure A) ^ (p - n)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have he : GeneralA.MarkedLaw.forestAEvent A j 0 n = ∅ := by
      ext F
      constructor
      · rintro ⟨ts, hs, hn', rfl⟩
        have hi : (ts ⟨0, by omega⟩).size = 0 :=
          Finset.sum_eq_zero_iff.mp hs ⟨0, by omega⟩ (Finset.mem_univ _)
        exact (PlaneTree.size_pos _).ne' hi
      · simp
    rw [he]
    simp
  · let α := markedStep (fun k => μ k) A
    let β := unmarkedStep (fun k => μ k) A
    have hαfin : IsFiniteMeasure α := by
      dsimp [α]
      rw [markedStep_eq_map_restrict]
      infer_instance
    have hβfin : IsFiniteMeasure β := by
      dsimp [β, unmarkedStep]
      rw [markedStep_eq_map_restrict]
      infer_instance
    let := hαfin
    let := hβfin
    let : IsProbabilityMeasure (insideMarkLaw μ A) := normalized_probability α
    let : IsProbabilityMeasure (outsideMarkLaw μ A) := normalized_probability β
    rw [marked_forest_factorization A hj hp]
    have hw : ((intWalk (insideMarkLaw μ A) n).conv
        (intWalk (outsideMarkLaw μ A) (p - n))) {-(j : ℤ)} ≤ 1 := prob_le_one
    calc
      (j : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ *
          ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) *
          ((intWalk (insideMarkLaw μ A) n).conv (intWalk (outsideMarkLaw μ A) (p - n)))
            {-(j : ℤ)} ≤
        (j : ℝ≥0∞) * 1 *
          ((p.choose n : ℝ≥0∞) * (μ.toMeasure A) ^ n * (1 - μ.toMeasure A) ^ (p - n)) * 1 := by
            gcongr
            exact ENNReal.inv_le_one.mpr (by exact_mod_cast (by omega : 1 ≤ p))
      _ = _ := by simp

private theorem phiStar_pos_of_ne {m x : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hx0 : 0 < x) (hx1 : x < 1)
    (hne : x ≠ m) : 0 < phiStar m x := by
  have hr1 : m / x ≠ 1 := by
    intro h
    apply hne
    have h' := congrArg (fun y => y * x) h
    field_simp at h'
    exact h'.symm
  have hl1 := Real.log_lt_sub_one_of_pos (div_pos hm0 hx0) hr1
  have hl2 := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hm1) (sub_pos.mpr hx1))
  have hm1' := mul_lt_mul_of_pos_left hl1 hx0
  have hm2' := mul_le_mul_of_nonneg_left hl2 (sub_nonneg.mpr hx1.le)
  have hd1 : m / x * x = m := div_mul_cancel₀ _ hx0.ne'
  have hd2 : (1 - m) / (1 - x) * (1 - x) = 1 - m := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm
    hx1.ne))
  rw [Real.log_div hm0.ne' hx0.ne'] at hm1'
  rw [Real.log_div (sub_ne_zero.mpr (Ne.symm hm1.ne)) (sub_ne_zero.mpr (Ne.symm hx1.ne))] at hm2'
  rw [phiStar, Real.log_div hx0.ne' hm0.ne',
    Real.log_div (sub_ne_zero.mpr (Ne.symm hx1.ne)) (sub_ne_zero.mpr (Ne.symm hm1.ne))]
  nlinarith

private theorem binomial_outside_bound {m ε : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hε : 0 < ε) {p n : ℕ} (hn : 1 ≤ n)
    (hout : ε * n < |(p : ℝ) - n / m|) :
    let xU := m / (1 + ε * m)
    let xL := m + min (ε * m ^ 2) ((1 - m) / 2)
    let c := min (phiStar m xU) (phiStar m xL) / 2
    (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) ≤
      2 * Real.exp (-c * n) * Real.exp (-c * p) := by
  let xU := m / (1 + ε * m)
  let xL := m + min (ε * m ^ 2) ((1 - m) / 2)
  let c := min (phiStar m xU) (phiStar m xL) / 2
  have hden : 0 < 1 + ε * m := by positivity
  have hxU0 : 0 < xU := div_pos hm0 hden
  have hxUm : xU < m := by
    dsimp [xU]
    rw [div_lt_iff₀ hden]
    nlinarith [mul_pos hε hm0]
  have hxU1 : xU < 1 := hxUm.trans hm1
  have hmin : 0 < min (ε * m ^ 2) ((1 - m) / 2) :=
    lt_min (by positivity) (by linarith)
  have hxLm : m < xL := by dsimp [xL]; linarith
  have hxL1 : xL < 1 := by
    have hle := min_le_right (ε * m ^ 2) ((1 - m) / 2)
    dsimp [xL]
    linarith
  have hxL0 : 0 < xL := hm0.trans hxLm
  have hφU : 0 < phiStar m xU :=
    phiStar_pos_of_ne hm0 hm1 hxU0 hxU1 hxUm.ne
  have hφL : 0 < phiStar m xL :=
    phiStar_pos_of_ne hm0 hm1 hxL0 hxL1 hxLm.ne'
  have hc : 0 < c := half_pos (lt_min hφU hφL)
  by_cases hnp : p < n
  · rw [Nat.choose_eq_zero_of_lt hnp, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  · have hnp' : n ≤ p := Nat.le_of_not_gt hnp
    have hp : 1 ≤ p := hn.trans hnp'
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hnR : (0 : ℝ) ≤ n := by positivity
    have hpR0 : (0 : ℝ) ≤ p := hpR.le
    have hnpR : (n : ℝ) ≤ p := by exact_mod_cast hnp'
    rw [lt_abs, or_comm] at hout
    have hmain (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hxm : x ≠ m)
        (hcx : 2 * c ≤ phiStar m x)
        (hb : (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) ≤
          2 * Real.exp (-(p * phiStar m x))) :
        (p.choose n : ℝ) * m ^ n * (1 - m) ^ (p - n) ≤
          2 * Real.exp (-c * n) * Real.exp (-c * p) := by
      apply hb.trans
      have hexp : Real.exp (-(p * phiStar m x)) ≤
          Real.exp (-c * n) * Real.exp (-c * p) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hcx hpR0
        have h2 := mul_le_mul_of_nonneg_left hnpR hc.le
        nlinarith
      nlinarith [Real.exp_pos (-(p * phiStar m x)),
        Real.exp_pos (-c * n), Real.exp_pos (-c * p)]
    rcases hout with hout | hout
    · have hpm : m * p < n * (1 - ε * m) := by
        have hmul := mul_lt_mul_of_pos_right hout hm0
        field_simp at hmul
        ring_nf at hmul ⊢
        nlinarith [hmul]
      have hmp : m * p < n := by
        have hz : 0 ≤ ε * m * n := by positivity
        nlinarith
      have hdev : (m + ε * m ^ 2) * p < n := by
        have hh := mul_le_mul_of_nonneg_left hmp.le (mul_nonneg hε.le hm0.le)
        nlinarith
      have hnpx : xL < (n : ℝ) / p := by
        apply lt_of_le_of_lt (show xL ≤ m + ε * m ^ 2 by
          dsimp [xL]
          gcongr
          exact min_le_left _ _)
        rw [lt_div_iff₀ hpR]
        exact hdev
      have ha : 0 < xL - m := sub_pos.mpr hxLm
      have hb := (binomial_chernoff m hm0 hm1 ha hp).1 (by simpa using hnpx)
      apply hmain xL hxL0 hxL1 hxLm.ne'
      · dsimp [c]
        nlinarith [min_le_right (phiStar m xU) (phiStar m xL)]
      · simpa using hb
    · have hpout : n * (1 + ε * m) < m * p := by
        have hmul := mul_lt_mul_of_pos_right hout hm0
        field_simp at hmul
        ring_nf at hmul ⊢
        nlinarith [hmul]
      have hnpx : (n : ℝ) / p < xU := by
        rw [div_lt_iff₀ hpR]
        dsimp [xU]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hden]
        nlinarith
      have ha : 0 < m - xU := sub_pos.mpr hxUm
      have hb := (binomial_chernoff m hm0 hm1 ha hp).2 (by simpa using hnpx)
      apply hmain xU hxU0 hxU1 hxUm.ne
      · dsimp [c]
        nlinarith [min_le_left (phiStar m xU) (phiStar m xL)]
      · simpa using hb

/-- **`eq:gen2`, the concentration step**, proved by the marked-forest
factorization and Chernoff bounds for the binomial mark count. -/
theorem eq_gen2_concentration {μ : PMF ℕ} {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j n : ℕ, 1 ≤ j → 1 ≤ n →
      (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
          (⋃ p ∈ {p : ℕ | ε * n < |(p : ℝ) - n / (μ.toMeasure A).toReal|},
            GeneralA.MarkedLaw.forestAEvent A j p n) ≤
        ENNReal.ofReal (C * j * Real.exp (-c * n)) := by
  let q := μ.toMeasure A
  have hqle : q ≤ 1 := prob_le_one
  by_cases hq1 : q = 1
  · refine ⟨2, ε, by norm_num, hε, ?_⟩
    intro j n hj hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    let S : Set ℕ := {p : ℕ | ε * n < |(p : ℝ) - n / q.toReal|}
    have hzero (p : ℕ) (hp : p ∈ S) :
        (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure) (GeneralA.MarkedLaw.forestAEvent A j p
          n) = 0 := by
      apply le_antisymm ?_ zero_le
      apply (forest_event_le_binomial A hj p n).trans
      by_cases hpn : p = n
      · subst p
        have hf : ε * (n : ℝ) < 0 := by simpa [S, hq1] using hp
        nlinarith [mul_pos hε hnpos]
      by_cases hnp : p < n
      · simp [Nat.choose_eq_zero_of_lt hnp]
      · have hnp' : n ≤ p := Nat.le_of_not_gt hnp
        have hlt : n < p := lt_of_le_of_ne hnp' (Ne.symm hpn)
        have hq1' : μ.toMeasure A = 1 := hq1
        simp [hq1', (Nat.sub_pos_of_lt hlt).ne']
    calc
      (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
          (⋃ p ∈ S, GeneralA.MarkedLaw.forestAEvent A j p n) ≤
          ∑' p : S, (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
            (GeneralA.MarkedLaw.forestAEvent A j p n) := measure_biUnion_le _ (Set.to_countable S) _
      _ = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro p
        exact hzero p p.property
      _ ≤ _ := zero_le
  · have hq1' : q < 1 := lt_of_le_of_ne hqle hq1
    have hqtop : q ≠ ∞ := measure_ne_top _ _
    have hm0 : 0 < q.toReal := ENNReal.toReal_pos hA hqtop
    have hm1 : q.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hqtop ENNReal.one_ne_top).2 hq1'
    let xU := q.toReal / (1 + ε * q.toReal)
    let xL := q.toReal + min (ε * q.toReal ^ 2) ((1 - q.toReal) / 2)
    let c := min (phiStar q.toReal xU) (phiStar q.toReal xL) / 2
    have hden : 0 < 1 + ε * q.toReal := by positivity
    have hxU0 : 0 < xU := div_pos hm0 hden
    have hxUm : xU < q.toReal := by
      dsimp [xU]
      rw [div_lt_iff₀ hden]
      nlinarith [mul_pos hε hm0]
    have hmin : 0 < min (ε * q.toReal ^ 2) ((1 - q.toReal) / 2) :=
      lt_min (by positivity) (by linarith)
    have hxLm : q.toReal < xL := by dsimp [xL]; linarith
    have hxL1 : xL < 1 := by
      have hle := min_le_right (ε * q.toReal ^ 2) ((1 - q.toReal) / 2)
      dsimp [xL]
      linarith
    have hφU : 0 < phiStar q.toReal xU :=
      phiStar_pos_of_ne hm0 hm1 hxU0 (hxUm.trans hm1) hxUm.ne
    have hφL : 0 < phiStar q.toReal xL :=
      phiStar_pos_of_ne hm0 hm1 (hm0.trans hxLm) hxL1 hxLm.ne'
    have hcpos : 0 < c := half_pos (lt_min hφU hφL)
    let r := Real.exp (-c)
    have hr0 : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcpos)
    let C := 2 / (1 - r)
    have hC : 0 < C := div_pos (by norm_num) (sub_pos.mpr hr1)
    refine ⟨C, c, hC, hcpos, ?_⟩
    intro j n hj hn
    let S : Set ℕ := {p : ℕ | ε * n < |(p : ℝ) - n / q.toReal|}
    have hB (p : ℕ) : (p.choose n : ℝ≥0∞) * q ^ n * (1 - q) ^ (p - n) =
        ENNReal.ofReal ((p.choose n : ℝ) * q.toReal ^ n * (1 - q.toReal) ^ (p - n)) := by
      rw [← ENNReal.ofReal_toReal (by finiteness :
        (p.choose n : ℝ≥0∞) * q ^ n * (1 - q) ^ (p - n) ≠ ∞)]
      congr 1
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
        ENNReal.toReal_sub_of_le hqle ENNReal.one_ne_top, ENNReal.toReal_one]
    let b : ℕ → ℝ := fun p => (p.choose n : ℝ) * q.toReal ^ n * (1 - q.toReal) ^ (p - n)
    let K := (j : ℝ) * (2 * Real.exp (-c * n))
    let t : ℕ → ℝ := fun p => K * r ^ p
    have ht : Summable t := by
      exact (summable_geometric_of_lt_one hr0.le hr1).mul_left K
    calc
      (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
          (⋃ p ∈ S, GeneralA.MarkedLaw.forestAEvent A j p n) ≤
          ∑' p : S, (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
            (GeneralA.MarkedLaw.forestAEvent A j p n) := measure_biUnion_le _ (Set.to_countable S) _
      _ = ∑' p, S.indicator (fun p => (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
          (GeneralA.MarkedLaw.forestAEvent A j p n)) p := tsum_subtype S
        (fun p : ℕ => (Measure.pi fun _ : Fin j => bienaymeLaw μ.toMeasure)
          (GeneralA.MarkedLaw.forestAEvent A j p n))
      _ ≤ ∑' p, S.indicator (fun p => (j : ℝ≥0∞) *
          ((p.choose n : ℝ≥0∞) * q ^ n * (1 - q) ^ (p - n))) p := by
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases hp : p ∈ S
        · simpa [hp] using forest_event_le_binomial A hj p n
        · simp [hp]
      _ = ∑' p, S.indicator (fun p => ENNReal.ofReal ((j : ℝ) * b p)) p := by
        apply tsum_congr
        intro p
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp]
          rw [hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        · simp [hp]
      _ ≤ ∑' p, ENNReal.ofReal (t p) := by
        apply ENNReal.tsum_le_tsum
        intro p
        by_cases hp : p ∈ S
        · simp only [Set.indicator_of_mem hp]
          apply ENNReal.ofReal_le_ofReal
          have hb := binomial_outside_bound hm0 hm1 hε hn hp
          have hbj := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg j)
          rw [show -c * (p : ℝ) = (p : ℝ) * (-c) by ring, Real.exp_nat_mul] at hbj
          simpa only [b, t, K, r, xU, xL, c, mul_assoc] using hbj
        · simp [hp, t]
      _ = ENNReal.ofReal (∑' p, t p) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun p => by dsimp [t]; positivity) ht).symm
      _ = ENNReal.ofReal (K * (1 - r)⁻¹) := by
        congr 1
        exact tsum_mul_left.trans (congrArg (fun z => K * z) (tsum_geometric_of_lt_one hr0.le hr1))
      _ = ENNReal.ofReal (C * j * Real.exp (-c * n)) := by
        congr 1
        dsimp [C, K]
        ring


end
end GeneralAInf.Forest

end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
