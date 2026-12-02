/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericLocation
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import all BGW.LocallyFinite.NongenericLocationAuxPrefix
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import all BGW.LocallyFinite.NongenericLocationAuxInsertion
import all BGW.LocallyFinite.NongenericLocationAuxWalkProbability
import BGW.LocallyFinite.Normalization
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import BGW.LocallyFinite.NongenericAttachedForestAuxVariance
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Private total-progeny calculations for `NongenericAttachedForest`. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics
open BGW.Probability.RandomWalk
open BGW.StableTrees.Attraction (sizeGeEvent)

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}

/-- The mean deficit is positive. The probability instance fixes the domain to an
offspring probability law: its unit total mass is what makes the recorded mean strictly below one
imply `0 < γ`. -/
@[nolint unusedArguments]
lemma gamma_pos [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) : 0 < γ := by
  have hm := h.mean_lt_one
  rw [hγ] at hm
  linarith

lemma increment_integrable_mean [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    Integrable (fun z : ℤ => (z : ℝ)) (incrementLaw μ) ∧
      BGW.Probability.RandomWalk.mean (incrementLaw μ) = -γ := by
  obtain ⟨hi, hm⟩ := nongeneric_increment_integral h hγ
  exact ⟨hi, hm⟩

lemma ae_finite [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) :
    ∀ᵐ T ∂bienaymeLaw μ, FiniteVertices T := by
  have hi := nongeneric_integrable h
  have hm : (∫⁻ k : ℕ, (k : ℝ≥0∞) ∂μ) = ENNReal.ofReal (∫ k, (k : ℝ) ∂μ) := by
    simpa only [ENNReal.ofReal_natCast] using
      (ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all μ fun k : ℕ => Nat.cast_nonneg k)).symm
  apply ae_finiteVertices_bienaymeLaw μ
  · rw [hm]
    exact (ENNReal.ofReal_le_one).2 h.mean_lt_one.le
  · intro hμ1
    have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
      rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
      exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 hμ1
    have hm1 : ∫ k, (k : ℝ) ∂μ = 1 := by
      calc
        _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
        _ = 1 := by simp
    exact h.mean_lt_one.ne hm1

lemma survivalTail_eq_sizeGe [IsProbabilityMeasure μ] (p : ℕ) :
    survivalTail (incrementLaw μ) (p + 1) =
      (bienaymeLaw μ).real (sizeGeEvent (p + 1)) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  let E : Set (Fin p → ℤ) := {z | ∀ k < p + 1, 0 ≤ ((List.ofFn z).take k).sum}
  have hleft : (Measure.pi fun _ : Fin p => μ).real
      {z | nonnegativePrefix (List.ofFn z)} =
      (Measure.pi fun _ : Fin p => incrementLaw μ).real E := by
    rw [← map_count_increments μ p, map_measureReal_apply (measurable_of_countable _)
      (MeasurableSet.of_discrete)]
    congr 1
    ext z
    simp [E, nonnegativePrefix, degreeSteps, List.map_ofFn, Function.comp_def]
  have hpre :
      (Measure.infinitePi fun _ : ℕ => incrementLaw μ).map
        (fun (ω : ℕ → ℤ) (i : Fin p) => ω i) =
        Measure.pi (fun _ : Fin p => incrementLaw μ) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have hsum (z : Fin p → ℤ) (k : ℕ) (hk : k ≤ p) :
      ((List.ofFn z).take k).sum = ∑ i : Fin k, z (Fin.castLE hk i) := by
    rw [← ofFn_take_coordinates hk z, List.sum_ofFn]
  have hright : survivalTail (incrementLaw μ) (p + 1) =
      (Measure.pi fun _ : Fin p => incrementLaw μ).real E := by
    rw [survivalTail, ← hpre, map_measureReal_apply (by fun_prop)
      (MeasurableSet.of_discrete)]
    congr 1
    ext z
    have hrange (k : ℕ) (hk : k ≤ p) :
        (∑ i : Fin k, z (Fin.castLE hk i)) = ∑ i ∈ Finset.range k, z i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => z i) k]
      apply Finset.sum_congr rfl
      intro i hi
      rfl
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
    constructor
    · intro hz k hk
      have hkp : k ≤ p := by omega
      have h := hz k hk
      rw [hsum (fun i : Fin p => z i) k hkp, hrange k hkp]
      exact h
    · intro hz k hk
      have hkp : k ≤ p := by omega
      have h := hz k hk
      rw [hsum (fun i : Fin p => z i) k hkp, hrange k hkp] at h
      exact h
  rw [hright, ← hleft, nonnegativePrefix_mass]

private lemma natCast_eq_tsum_indicator (m : ℕ) :
    (m : ℝ≥0∞) = ∑' n : ℕ, if n + 1 ≤ m then 1 else 0 := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · simp
    rw [show {x ∈ Finset.range m | x < m} = Finset.range m from by
      ext n
      simp]
    simp
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    simp [show ¬n + 1 ≤ m by omega]

lemma lintegral_ncard [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) :
    (∫⁻ T : Tree, ({u | Present T u}.ncard : ℝ≥0∞) ∂bienaymeLaw μ) =
      ENNReal.ofReal (γ⁻¹) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hγpos := gamma_pos h hγ
  obtain ⟨hint, hmean⟩ := increment_integrable_mean h hγ
  obtain ⟨L', hL'⟩ := h.exists_isLocalRegVaryStepLaw
  have hs : Summable (fun n : ℕ => survivalTail (incrementLaw μ) (n + 1)) :=
    BGW.Probability.RandomWalk.summable_survivalTail_add_one
      (incrementLaw μ) hγpos hint hmean hL'.skipFree
  have htail (n : ℕ) : bienaymeLaw μ (sizeGeEvent (n + 1)) =
      ENNReal.ofReal (survivalTail (incrementLaw μ) (n + 1)) := by
    rw [survivalTail_eq_sizeGe (μ := μ) n, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hpoint (T : Tree) (hT : FiniteVertices T) :
      ({u | Present T u}.ncard : ℝ≥0∞) =
        ∑' n : ℕ, (sizeGeEvent (n + 1)).indicator 1 T := by
    rw [natCast_eq_tsum_indicator]
    apply tsum_congr
    intro n
    by_cases hn : n + 1 ≤ {u | Present T u}.ncard
    · have hmem : T ∈ sizeGeEvent (n + 1) := Or.inr hn
      simp [hn, hmem]
    · have hmem : T ∉ sizeGeEvent (n + 1) := by
        intro hmem
        rcases hmem with hinf | hlarge
        · exact hinf hT
        · exact hn hlarge
      simp [hn, hmem]
  calc
    _ = ∫⁻ T : Tree, ∑' n : ℕ, (sizeGeEvent (n + 1)).indicator 1 T ∂bienaymeLaw μ :=
      lintegral_congr_ae ((ae_finite h).mono fun T hT => hpoint T hT)
    _ = ∑' n : ℕ, ∫⁻ T : Tree, (sizeGeEvent (n + 1)).indicator 1 T ∂bienaymeLaw μ := by
      apply lintegral_tsum
      intro n
      exact (measurable_const.indicator
        (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent (n + 1))).aemeasurable
    _ = ∑' n : ℕ, bienaymeLaw μ (sizeGeEvent (n + 1)) := by
      apply tsum_congr
      intro n
      exact lintegral_indicator_one
        (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent (n + 1))
    _ = ∑' n : ℕ, ENNReal.ofReal (survivalTail (incrementLaw μ) (n + 1)) :=
      tsum_congr htail
    _ = ENNReal.ofReal (expectedHittingTime (incrementLaw μ)) := by
      exact (ENNReal.ofReal_tsum_of_nonneg
        (f := fun n : ℕ => survivalTail (incrementLaw μ) (n + 1))
        (fun n => ENNReal.toReal_nonneg) hs).symm
    _ = ENNReal.ofReal (γ⁻¹) := by
      rw [BGW.Probability.RandomWalk.expectedHittingTime_eq_inv
        (incrementLaw μ) hγpos hint hmean hL'.skipFree]


open BGW.Analysis.RegularVariation

lemma map_sum_infinitePi_eq_intWalk (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (fun ω => ∑ i ∈ Finset.range n, ω i) =
      BGW.Probability.RandomWalk.intWalk ν n := by
  have hpre : (Measure.infinitePi fun _ : ℕ => ν).map
      (fun (ω : ℕ → ℤ) (i : Fin n) => ω i) = Measure.pi (fun _ : Fin n => ν) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk ν n, ← hpre,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  symm
  exact Fin.sum_univ_eq_sum_range (fun i => x i) n

lemma exists_norming_subsequence_ratio_zero {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α m : ℝ} {a : ℕ → ℝ}
    (h : BGW.StableTrees.Attraction.IsStableAttracted ν α m a) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun k => a (q k) / (q k : ℝ)) atTop (𝓝 0) := by
  have hρ : 1 / α < 1 := (div_lt_one (by linarith [h.alpha_mem.1])).2 h.alpha_mem.1
  have hρ0 : 0 < 1 / α := div_pos zero_lt_one (by linarith [h.alpha_mem.1])
  let r : ℝ := ((2 : ℝ) ^ (1 / α) + 2) / 2
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hp : (2 : ℝ) ^ (1 / α) < 2 := by
    have hp : (2 : ℝ) ^ (1 / α) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hρ
    simpa only [Real.rpow_one] using hp
  have hrpow : (2 : ℝ) ^ (1 / α) < r := by dsimp [r]; linarith
  have hr2 : r < 2 := by dsimp [r]; linarith
  have hreg := BGW.StableTrees.Attraction.TransformConvergence.regularlyVaryingSeq ν h
    2 (by norm_num)
  obtain ⟨N, hNr⟩ := eventually_atTop.1
    ((h.pos.elim fun N hN => (eventually_ge_atTop N).mono hN).and
      (hreg.eventually_lt_const hrpow))
  have hN (n : ℕ) (hn : N ≤ n) : 0 < a n := (hNr n hn).1
  let q : ℕ → ℕ := fun k => 2 ^ (k + N)
  let C : ℝ := a (2 ^ N) / (2 ^ N : ℝ)
  have hqpos (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have hqN (k : ℕ) : N ≤ q k := by
    dsimp [q]
    calc
      N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 2 ^ (k + N) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hraw (k : ℕ) : a (2 * q k) ≤ r * a (q k) := by
    have hk := (hNr (q k) (hqN k)).2
    have hfloor : ⌊(2 : ℝ) * (q k : ℝ)⌋₊ = 2 * q k := by
      rw [show (2 : ℝ) * (q k : ℝ) = ((2 * q k : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_natCast]
    rw [hfloor] at hk
    exact (div_le_iff₀ (hN (q k) (hqN k))).1 (by simpa [mul_comm] using hk.le)
  have hrec (k : ℕ) : q (k + 1) = 2 * q k := by
    dsimp [q]
    rw [show k + 1 + N = k + N + 1 by omega, pow_succ]
    ring
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (hN (2 ^ N) (Nat.le_of_lt Nat.lt_two_pow_self)).le (by positivity)
  have hbound (k : ℕ) : a (q k) / (q k : ℝ) ≤ C * (r / 2) ^ k := by
    induction k with
    | zero =>
        dsimp [q, C]
        simp
    | succ k ih =>
        have hp : 0 < (q k : ℝ) := by exact_mod_cast hqpos k
        have hleft : a (2 * q k) / (q k : ℝ) ≤ r * a (q k) / (q k : ℝ) :=
          div_le_div_of_nonneg_right (hraw k) hp.le
        calc
          a (q (k + 1)) / ((q (k + 1) : ℕ) : ℝ) =
              (a (2 * q k) / (q k : ℝ)) / 2 := by
            rw [hrec]
            norm_cast
            field_simp [show (q k : ℝ) ≠ 0 by positivity]
            all_goals push_cast
            all_goals ring
          _ ≤ (r * a (q k) / (q k : ℝ)) / 2 :=
            div_le_div_of_nonneg_right hleft (by norm_num)
          _ = (r / 2) * (a (q k) / (q k : ℝ)) := by ring
          _ ≤ (r / 2) * (C * (r / 2) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
          _ = C * (r / 2) ^ (k + 1) := by ring
  have hq : Tendsto q atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (α := ℕ)
      (by norm_num : (1 : ℕ) < 2)).comp (tendsto_add_atTop_nat N)
  refine ⟨q, hq, squeeze_zero' (Eventually.of_forall fun k => ?_)
    (Eventually.of_forall hbound) ?_⟩
  · exact div_nonneg (hN (q k) (hqN k)).le (Nat.cast_nonneg _)
  · have hsmall : r / 2 < 1 := by linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsmall).const_mul C

lemma attracted_norming_ratio {ν : Measure ℤ} [IsProbabilityMeasure ν] {α m c : ℝ}
    {B : ℕ → ℝ} {q : ℕ → ℕ}
    (hB : BGW.StableTrees.Attraction.IsStableAttracted ν α m B)
    (hc : 0 < c) (hq : Tendsto (fun n : ℕ => (q n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => B (q n) / B n) atTop (𝓝 (c ^ (1 / α))) :=
  BGW.StableTrees.Attraction.TransformConvergence.tendsto_div_of_tendsto_div' ν hB hB hc hq

/-- The finite first-passage cylinder, written on iid offspring counts. -/
private def forestPassage (j r : ℕ) : Set (ℕ → ℕ) :=
  {ω | walkPath (fun i => (ω i : ℤ) - 1) r = -(j : ℤ) ∧
    ∀ i < r, -(j : ℤ) < walkPath (fun k => (ω k : ℤ) - 1) i}

/-- The first passage through level `-j` has the size mass of a `j`-tree forest. -/
private lemma forestPassage_mass (μ : Measure ℕ) [IsProbabilityMeasure μ] {j : ℕ}
    (hj : 1 ≤ j) (r : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ) (forestPassage j r) =
      forestWeight (fun d => μ {d}) j r := by
  classical
  let v (ω : ℕ → ℕ) (i : Fin r) := ω i
  let C : Set (Fin r → ℕ) := {a | IsForestCode j (stepWord a)}
  have hC : MeasurableSet C := MeasurableSet.of_discrete
  have hset : forestPassage j r = v ⁻¹' C := by
    ext ω
    have hw (i : ℕ) (hi : i ≤ r) :
        ((stepWord (v ω)).take i).sum = walkPath (fun k => (ω k : ℤ) - 1) i := by
      rw [stepWord, ← ofFn_take_coordinates hi, List.sum_ofFn, walkPath]
      change (∑ l : Fin i, ((ω (l : ℕ) : ℤ) - 1)) =
        ∑ l ∈ Finset.range i, ((ω l : ℤ) - 1)
      exact Fin.sum_univ_eq_sum_range (fun l => (ω l : ℤ) - 1) i
    have hl : (stepWord (v ω)).length = r := by simp [stepWord]
    have hfull : (stepWord (v ω)).sum = walkPath (fun k => (ω k : ℤ) - 1) r := by
      calc
        _ = ((stepWord (v ω)).take (stepWord (v ω)).length).sum := by rw [List.take_length]
        _ = _ := by simpa only [hl] using hw r le_rfl
    change (_ ∧ _) ↔ IsForestCode j (stepWord (v ω))
    unfold IsForestCode
    rw [hl, hfull]
    constructor
    · rintro ⟨he, hp⟩
      refine ⟨?_, he, fun i hi => ?_⟩
      · intro a ha
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ha
        change -1 ≤ (ω k : ℤ) - 1
        omega
      · rw [hw i hi.le]
        exact hp i hi
    · rintro ⟨_, he, hp⟩
      exact ⟨he, fun i hi => hw i hi.le ▸ hp i hi⟩
  have hmap : (Measure.infinitePi fun _ : ℕ => μ).map v =
      Measure.pi (fun _ : Fin r => μ) :=
    (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  rw [hset, ← Measure.map_apply (by fun_prop : Measurable v) hC, hmap,
    pi_eq_tsum_indicator, forestWeight_eq_tsum_codes _ hj]
  have hrange : Function.support (Set.indicator
      {x : List ℤ | IsForestCode j x ∧ x.length = r} (walkWeight (fun d => μ {d}))) ⊆
        Set.range (stepWord (n := r)) := by
    intro x hx
    by_contra hn
    have he : x ∉ {x : List ℤ | IsForestCode j x ∧ x.length = r} := fun h =>
      hn (exists_stepWord_eq_of_entries h.2 h.1.1)
    exact hx (Set.indicator_of_notMem he _)
  rw [← stepWord_injective.tsum_eq hrange]
  apply tsum_congr
  intro a
  simp only [Set.indicator_apply, C, Set.mem_ofPred_eq, stepWord, List.length_ofFn, and_true]
  split_ifs
  · exact (walkWeight_stepWord (fun d => μ {d}) a).symm
  · rfl

/-- The sum of iid progenies and the first skip-free passage have the same finite-time CDF. -/
lemma progenySum_le_eq_passage (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (η : Measure ℤ) [IsProbabilityMeasure η] (hη : η {z | z < 0} = 0)
    (hsize : ∀ r : ℕ, η {(r : ℤ)} = bienaymeLaw μ (sizeEvent r))
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    intWalk η j (Set.Iic (k : ℤ)) =
      (Measure.infinitePi fun _ : ℕ => μ)
        {ω | ∃ i ≤ k, walkPath (fun l => (ω l : ℤ) - 1) i ≤ -(j : ℤ)} := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => μ
  have hatom (r : ℕ) :
      intWalk η j {(r : ℤ)} = forestWeight (fun d => μ {d}) j r := by
    let π := Measure.pi fun _ : Fin j => η
    let e (x : Fin j → ℕ) (i : Fin j) : ℤ := x i
    let A : Set (Fin j → ℤ) := {x | ∑ i, x i = (r : ℤ)}
    have hπ : ∀ᵐ x ∂π, ∀ i, 0 ≤ x i := by
      refine ae_all_iff.2 fun i => ?_
      have hmi : Measurable (fun x : Fin j → ℤ => x i) := measurable_pi_apply i
      apply (ae_map_iff (μ := π) hmi.aemeasurable
        (p := fun z : ℤ => 0 ≤ z) MeasurableSet.of_discrete).1
      change ∀ᵐ z ∂π.map (fun x => x i), 0 ≤ z
      rw [(measurePreserving_eval (fun _ : Fin j => η) i).map_eq]
      exact (measure_eq_zero_iff_ae_notMem.mp hη).mono fun _ hz => le_of_not_gt hz
    have hrestrict : A =ᵐ[π] A ∩ Set.range e := by
      filter_upwards [hπ] with x hx
      have hex : x ∈ Set.range e :=
        ⟨fun i => (x i).toNat, funext fun i => Int.toNat_of_nonneg (hx i)⟩
      simp [hex]
    rw [← map_sum_pi_eq_intWalk, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    change π A = _
    rw [measure_congr hrestrict,
      ← Measure.tsum_indicator_apply_singleton π _ (MeasurableSet.of_discrete)]
    rw [← (show Function.Injective e from fun x y hxy =>
      funext fun i => Int.ofNat_inj.mp (congrFun hxy i)).tsum_eq]
    · have hcount := forestWeight_vec (fun d => μ {d}) (fun _ : Fin j => 1) r
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_id] at hcount
      rw [← hcount]
      apply tsum_congr
      intro x
      have he : e x ∈ A ∩ Set.range e ↔ ∑ i, x i = r := by
        simp only [Set.mem_inter_iff, Set.mem_range_self, and_true, A, Set.mem_ofPred_eq]
        change (∑ i, (x i : ℤ)) = (r : ℤ) ↔ ∑ i, x i = r
        exact_mod_cast Iff.rfl
      simp only [Set.indicator_apply, he, π, Measure.pi_singleton, e, hsize,
        forestWeight_one_eq_bienaymeLaw_sizeEvent]
    · intro x hx
      by_contra hn
      exact hx (Set.indicator_of_notMem (fun hm => hn hm.2) _)
  have hneg : intWalk η j {z | z < 0} = 0 := by
    rw [← map_sum_pi_eq_intWalk, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
    apply measure_eq_zero_iff_ae_notMem.mpr
    have hπ : ∀ᵐ x ∂(Measure.pi fun _ : Fin j => η), ∀ i, 0 ≤ x i := by
      refine ae_all_iff.2 fun i => ?_
      have hmi : Measurable (fun x : Fin j → ℤ => x i) := measurable_pi_apply i
      apply (ae_map_iff hmi.aemeasurable
        (p := fun z : ℤ => 0 ≤ z) MeasurableSet.of_discrete).1
      rw [(measurePreserving_eval (fun _ : Fin j => η) i).map_eq]
      exact (measure_eq_zero_iff_ae_notMem.mp hη).mono fun _ hz => le_of_not_gt hz
    filter_upwards [hπ] with x hx
    exact not_lt_of_ge (Finset.sum_nonneg fun i _ => hx i)
  have hleft : Set.Iic (k : ℤ) =ᵐ[intWalk η j]
      ⋃ r : Fin (k + 1), ({((r : ℕ) : ℤ)} : Set ℤ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hneg] with z hz
    have hz' : 0 ≤ z := le_of_not_gt hz
    have he := Int.toNat_of_nonneg hz'
    simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_singleton_iff]
    apply propext
    constructor
    · intro hk
      have h : z.toNat ≤ k := by exact_mod_cast he ▸ hk
      exact ⟨⟨z.toNat, by omega⟩, he.symm⟩
    · rintro ⟨r, rfl⟩
      exact_mod_cast Nat.lt_succ_iff.mp r.isLt
  have hright :
      {ω : ℕ → ℕ | ∃ i ≤ k, walkPath (fun l => (ω l : ℤ) - 1) i ≤ -(j : ℤ)} =
        ⋃ r : Fin (k + 1), forestPassage j r := by
    ext ω
    let w := walkPath (fun l => (ω l : ℤ) - 1)
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hik, hi⟩
      have hex : ∃ m, w m ≤ -(j : ℤ) := ⟨i, hi⟩
      let m := Nat.find hex
      have hm : m ≤ k := (Nat.find_min' hex hi).trans hik
      have hp (l : ℕ) (hl : l < m) : -(j : ℤ) < w l :=
        lt_of_not_ge (Nat.find_min hex hl)
      have hm0 : 0 < m := by
        by_contra! h
        have he : m = 0 := by omega
        have hh := Nat.find_spec hex
        change w m ≤ -(j : ℤ) at hh
        rw [he, show w 0 = 0 from walkPath_zero _] at hh
        omega
      have hr : w m = -(j : ℤ) := by
        have hprev := hp (m - 1) (by omega)
        have hh := Nat.find_spec hex
        change w m ≤ -(j : ℤ) at hh
        have hs := walkPath_succ (fun l => (ω l : ℤ) - 1) (m - 1)
        change w (m - 1 + 1) = w (m - 1) + ((ω (m - 1) : ℤ) - 1) at hs
        rw [Nat.sub_add_cancel hm0] at hs
        omega
      exact ⟨⟨m, by omega⟩, hr, hp⟩
    · rintro ⟨r, hr, _⟩
      exact ⟨r, Nat.lt_succ_iff.mp r.isLt, hr.le⟩
  have happ (r : ℕ) : MeasurableSet (forestPassage j r) := by
    have hm (i : ℕ) : Measurable (fun ω : ℕ → ℕ =>
        walkPath (fun l => (ω l : ℤ) - 1) i) :=
      (measurable_walkPath i).comp
        (Measurable.of_eval fun l => (measurable_of_countable (fun a : ℕ => (a : ℤ) - 1)).comp
          (measurable_pi_apply l))
    have hpre : MeasurableSet {ω : ℕ → ℕ | ∀ i < r,
        -(j : ℤ) < walkPath (fun l => (ω l : ℤ) - 1) i} := by
      rw [show {ω : ℕ → ℕ | ∀ i < r, -(j : ℤ) < walkPath (fun l => (ω l : ℤ) - 1) i} =
        ⋂ i : Fin r, {ω | -(j : ℤ) < walkPath (fun l => (ω l : ℤ) - 1) i} by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun h i => h i i.isLt, fun h i hi => h ⟨i, hi⟩⟩]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hm i)
    exact (measurableSet_eq_fun (hm r) measurable_const).inter hpre
  rw [measure_congr hleft, hright, measure_iUnion, measure_iUnion]
  · exact tsum_congr fun r => (hatom r).trans (forestPassage_mass μ hj r).symm
  · intro r s hrs
    refine Set.disjoint_left.mpr fun ω hr hs => ?_
    rcases lt_or_gt_of_ne hrs with h | h
    · exact (hs.2 r h).ne' hr.1
    · exact (hr.2 s h).ne' hs.1
  · exact fun r => happ r
  · intro r s hrs
    exact Set.disjoint_singleton.mpr (fun h => hrs (Fin.ext (Int.ofNat_inj.mp h)))
  · exact fun _ => measurableSet_singleton _

/-- On a negative-drift iid walk the gap from the running minimum to the endpoint
is tight, uniformly in the deterministic observation time. -/
private lemma tendsto_endpointGap_tail (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    {k : ℕ → ℕ} {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => (Measure.infinitePi fun _ : ℕ => ν).real
      {ω | ∃ i ≤ k n, a n < (walkPath ω (k n) : ℝ) - (walkPath ω i : ℝ)})
      atTop (𝓝 0) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let E (b : ℝ) : Set (ℕ → ℤ) := {ω | ∃ j, b < (walkPath ω j : ℝ)}
  have hE (b : ℝ) : MeasurableSet (E b) := by
    rw [show E b = ⋃ j : ℕ, {ω | b < (walkPath ω j : ℝ)} by ext ω; simp [E]]
    apply MeasurableSet.iUnion
    intro j
    exact measurableSet_lt measurable_const
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_walkPath j))
  have htail : Tendsto (fun b : ℕ => P.real (E b)) atTop (𝓝 0) := by
    have hzero : P (⋂ b : ℕ, E b) = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [ae_tendsto_intWalkAverage ν hint] with ω hw
      have haz : Tendsto (fun j : ℕ => (walkPath ω j : ℝ)) atTop atBot := by
        apply (hw.neg_mul_atTop hm (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
        filter_upwards [eventually_gt_atTop 0] with j hj
        have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
        change (∑ i ∈ Finset.range j, (ω i : ℝ)) / (j : ℝ) * j = (walkPath ω j : ℝ)
        rw [div_mul_cancel₀ _ hj', walkPath, Int.cast_sum]
      obtain ⟨N, hN⟩ := eventually_atTop.1 (haz.eventually_le_atBot 0)
      let M : ℝ := ∑ j ∈ Finset.range N, |(walkPath ω j : ℝ)|
      obtain ⟨b, hb⟩ := exists_nat_ge M
      have hb0 : 0 ≤ (b : ℝ) := by positivity
      intro hin
      obtain ⟨j, hj⟩ := Set.mem_iInter.mp hin b
      by_cases hjN : j < N
      · have hbound : |(walkPath ω j : ℝ)| ≤ M :=
          Finset.single_le_sum (fun i _ => abs_nonneg (walkPath ω i : ℝ))
            (Finset.mem_range.mpr hjN)
        exact (not_lt_of_ge ((le_abs_self _).trans (hbound.trans hb))) hj
      · exact (not_lt_of_ge ((hN j (le_of_not_gt hjN)).trans hb0)) hj
    have ht := tendsto_measure_iInter_atTop (μ := P) (s := fun b : ℕ => E b)
      (fun b => (hE b).nullMeasurableSet)
      (fun _ _ hle _ ⟨j, hj⟩ => ⟨j, (Nat.cast_le.mpr hle).trans_lt hj⟩)
      ⟨0, measure_ne_top _ _⟩
    rw [hzero] at ht
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  have hbound (m : ℕ) (b : ℝ) :
      P {ω | ∃ i ≤ m, b < (walkPath ω m : ℝ) - (walkPath ω i : ℝ)} ≤ P (E b) := by
    let rev (i : ℕ) := if i < m then m - 1 - i else i
    let R (ω : ℕ → ℤ) := ω ∘ rev
    have hr : Function.Involutive rev := by
      intro i
      dsimp only [rev]
      split_ifs <;> omega
    have hmap : P.map R = P :=
      Measure.map_infinitePi_infinitePi_of_inj hr.injective
    have hrev (ω : ℕ → ℤ) (i : ℕ) (hi : i ≤ m) :
        walkPath (R ω) (m - i) = walkPath ω m - walkPath ω i := by
      have he : walkPath ω m = walkPath ω i + ∑ j ∈ Finset.range (m - i), ω (i + j) := by
        rw [walkPath, walkPath, ← Finset.sum_range_add, Nat.add_sub_of_le hi]
      rw [he, add_sub_cancel_left]
      unfold walkPath
      rw [← Finset.sum_range_reflect (fun j => ω (i + j))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      dsimp only [R, Function.comp_apply, rev]
      rw [ite_eq_left (by omega)]
      congr 1
      omega
    calc
      _ ≤ P (R ⁻¹' E b) := by
        apply measure_mono
        rintro ω ⟨i, hi, hib⟩
        refine ⟨m - i, ?_⟩
        rw [hrev ω i hi, Int.cast_sub]
        exact hib
      _ = P (E b) := by
        rw [← Measure.map_apply (by fun_prop : Measurable R) (hE b), hmap]
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun n => P.real (E ⌊a n⌋₊)) ?_ (htail.comp (tendsto_nat_floor_atTop.comp ha))
  filter_upwards [ha.eventually_ge_atTop 0] with n hn
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (hbound (k n) (a n))).trans
  exact measureReal_mono (fun _ ⟨j, hj⟩ => ⟨j, (Nat.floor_le hn).trans_lt hj⟩)
    (measure_ne_top _ _)

/-- Regular variation with exponent below one makes the stable scale sublinear. -/
lemma attracted_norming_sublinear {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α m : ℝ} {a : ℕ → ℝ}
    (h : BGW.StableTrees.Attraction.IsStableAttracted ν α m a) :
    Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 0) := by
  let F (n : ℕ) : ℝ := a n / n
  let q (n : ℕ) : ℕ := ⌊(1 / 2 : ℝ) * n⌋₊
  have hq : Tendsto q atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hq' : Tendsto (fun n : ℕ => (q n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) :=
    (tendsto_nat_floor_mul_div_atTop (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp
      tendsto_natCast_atTop_atTop
  have hr := attracted_norming_ratio h (by norm_num : (0 : ℝ) < 1 / 2) hq'
  let r : ℝ := (1 / 2 : ℝ) / (1 / 2 : ℝ) ^ (1 / α)
  have hd : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / α) := by
    have hlt : 1 / α < 1 := (div_lt_one (by linarith [h.alpha_mem.1])).2 h.alpha_mem.1
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hlt)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := (div_lt_one (by positivity)).2 hd
  let c : ℝ := (1 + r) / 2
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hrc : r < c := by dsimp [c]; linarith
  obtain ⟨N₀, hN₀⟩ := h.pos
  have he : ∀ᶠ n in atTop, F n ≤ c * F (q n) ∧ 0 ≤ F n := by
    filter_upwards [(hq'.div hr (by positivity)).eventually (Iio_mem_nhds hrc),
      eventually_ge_atTop N₀, hq.eventually_ge_atTop N₀, eventually_gt_atTop 0,
      hq.eventually_gt_atTop 0] with n hn hn₀ hq₀ hn1 hq1
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hqR : (0 : ℝ) < q n := by exact_mod_cast hq1
    have hab : ((q n : ℝ) / n) / (a (q n) / a n) = F n / F (q n) := by
      dsimp [F]
      field_simp
    change ((q n : ℝ) / n) / (a (q n) / a n) < c at hn
    rw [hab] at hn
    exact ⟨((div_lt_iff₀ (div_pos (hN₀ _ hq₀) hqR)).1 hn).le,
      (div_pos (hN₀ _ hn₀) hnR).le⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 he
  let N := max N₁ 1
  let C : ℝ := ∑ j ∈ Finset.range N, |F j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrec (n : ℕ) (hn : N ≤ n) : F n ≤ c * F (q n) :=
    (hN₁ n ((le_max_left _ _).trans hn)).1
  have hlt (n : ℕ) (hn : 0 < n) : q n < n := by
    have hp := Nat.floor_le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * n)
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (show (q n : ℝ) < n by dsimp [q]; linarith)
  have hbound₀ (n : ℕ) : F n ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < N
      · exact (le_abs_self _).trans
          (Finset.single_le_sum (fun j _ => abs_nonneg (F j)) (Finset.mem_range.mpr hn))
      · have hn' : N ≤ n := le_of_not_gt hn
        have hp : 0 < n := (zero_lt_one.trans_le (le_max_right _ _)).trans_le hn'
        exact (hrec n hn').trans ((mul_le_mul_of_nonneg_left (ih _ (hlt n hp)) hc0.le).trans
          (mul_le_of_le_one_left hC hc1.le))
  have hbound (j : ℕ) : ∀ᶠ n in atTop, F n ≤ C * c ^ j := by
    induction j with
    | zero =>
      simpa only [pow_zero, mul_one] using
        (Eventually.of_forall hbound₀ : ∀ᶠ n in atTop, F n ≤ C)
    | succ j ih =>
      filter_upwards [eventually_ge_atTop N, hq.eventually ih] with n hn hqN
      calc
        F n ≤ c * F (q n) := hrec n hn
        _ ≤ c * (C * c ^ j) := mul_le_mul_of_nonneg_left hqN hc0.le
        _ = C * c ^ (j + 1) := by ring
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1).const_mul C
  rw [mul_zero] at hpow
  have hh := hpow.eventually (Iio_mem_nhds hε)
  obtain ⟨j, hj⟩ := hh.exists
  apply eventually_atTop.1
  filter_upwards [he, hbound j] with n hn hnj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.2]
  exact hnj.trans_lt hj

private def walkPrefixMin (k : ℕ) (ω : ℕ → ℤ) : ℤ :=
  (Finset.univ.image fun i : Fin (k + 1) => walkPath ω i).min'
    (Finset.univ_nonempty.image _)

private lemma walkPrefixMin_mem (k : ℕ) (ω : ℕ → ℤ) :
    ∃ i : Fin (k + 1), walkPath ω i = walkPrefixMin k ω := by
  simpa only [walkPrefixMin, Finset.mem_image, Finset.mem_univ, true_and] using
    (Finset.min'_mem _ (Finset.univ_nonempty.image (fun i : Fin (k + 1) => walkPath ω i)))

private lemma walkPrefixMin_le (k : ℕ) (ω : ℕ → ℤ) (i : ℕ) (hi : i ≤ k) :
    walkPrefixMin k ω ≤ walkPath ω i :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(⟨i, by omega⟩ : Fin (k + 1)),
    Finset.mem_univ _, rfl⟩)

private lemma measurable_walkPrefixMin (k : ℕ) : Measurable (walkPrefixMin k) :=
  (measurable_of_countable (fun v : Fin (k + 1) → ℤ =>
    (Finset.univ.image v).min' (Finset.univ_nonempty.image _))).comp
      (Measurable.of_eval fun i => measurable_walkPath i)

private lemma weak_of_cdf_tendsto {P : ℕ → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (h : ∀ x, Tendsto (fun n => (P n : Measure ℝ).real (Set.Iic x)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Iic x)))) : Tendsto P atTop (𝓝 Q) := by
  refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
    (isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)) ?_ ?_ ?_
  · rintro _ ⟨a, b, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨a, b, ⟨ha, hb⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨b', hxb, hbb⟩ := exists_between hb
    exact ⟨Set.Ioc a b', ⟨a, b', ha.trans hxb, rfl⟩,
      Filter.mem_of_superset (Ioo_mem_nhds ha hxb)
      Set.Ioo_subset_Ioc_self, fun _ ⟨hy, hy'⟩ => hsub ⟨hy, hy'.trans_lt hbb⟩⟩
  · rintro _ ⟨a, b, hab, rfl⟩
    have he (M : ProbabilityMeasure ℝ) :
        (M : Measure ℝ).real (Set.Ioc a b) =
          (M : Measure ℝ).real (Set.Iic b) - (M : Measure ℝ).real (Set.Iic a) := by
      rw [← Set.Iic_sdiff_Iic]
      exact measureReal_sdiff (μ := (M : Measure ℝ))
        (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic (measure_ne_top _ _)
    apply NNReal.tendsto_coe.1
    change Tendsto (fun n => (P n : Measure ℝ).real (Set.Ioc a b)) atTop
      (𝓝 ((Q : Measure ℝ).real (Set.Ioc a b)))
    simpa only [he] using (h b).sub (h a)

/-- The passage CDF inherits the stable weak limit at the inverse-clock norming. -/
lemma inverseClock_attracted (ν η : Measure ℤ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure η] {α γ : ℝ} {B : ℕ → ℝ}
    (hg : 0 < γ) (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν = -γ)
    (hB : BGW.StableTrees.Attraction.IsStableAttracted ν α (-γ) B)
    (hη : η {z : ℤ | z < 0} = 0)
    (hC : ∀ j : ℕ, 1 ≤ j → ∀ k : ℕ, intWalk η j (Set.Iic (k : ℤ)) =
        (Measure.infinitePi fun _ : ℕ => ν) {ω | ∃ i ≤ k, walkPath ω i ≤ -(j : ℤ)})
    (hno : ∀ Q : ProbabilityMeasure ℝ,
      (∀ s : ℝ, 0 < s → ∫ x, Real.exp (-s * x) ∂(Q : Measure ℝ) = Real.exp (s ^ α)) →
      ∀ x : ℝ, (Q : Measure ℝ) {x} = 0) :
    BGW.StableTrees.Attraction.IsStableAttracted η α (1 / γ)
      (fun n => B ⌊(n : ℝ) / γ⌋₊ / γ) := by
  let m (n : ℕ) : ℕ := ⌊(n : ℝ) / γ⌋₊
  have hc (x : ℝ) (v : ℕ → ℝ) (hv : Tendsto (fun n => v n / (n : ℝ)) atTop (𝓝 x))
      (hx : 0 < x) :
      Tendsto (fun n => (⌊v n⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 x) ∧
        Tendsto v atTop atTop := by
    have ht := hv.pos_mul_atTop hx (tendsto_natCast_atTop_atTop (R := ℝ))
    have hvt : Tendsto v atTop atTop := ht.congr' <| (eventually_ne_atTop 0).mono
      fun n hn => div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)
    have hf := (tendsto_nat_floor_div_atTop.comp hvt).mul hv
    refine ⟨?_, hvt⟩
    rw [one_mul] at hf
    apply hf.congr'
    filter_upwards [hvt.eventually_gt_atTop 0] with n hn
    change ((⌊v n⌋₊ : ℝ) / v n) * (v n / (n : ℝ)) = _
    rw [div_mul_div_cancel₀ hn.ne']
  have hg' := one_div_pos.mpr hg
  have hmdiv : Tendsto (fun n => (m n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / γ)) := by
    apply (hc (1 / γ) (fun n => (n : ℝ) / γ) ?_ hg').1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    field_simp [Nat.cast_ne_zero.mpr hn]
  have hmTop : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.1 <|
    (hmdiv.pos_mul_atTop hg' (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
      ((eventually_ne_atTop 0).mono fun n hn => div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn))
  obtain ⟨N, hN⟩ := hB.pos
  have hpos : ∀ᶠ n in atTop, 0 < B (m n) / γ :=
    (hmTop.eventually_ge_atTop N).mono fun n hn => div_pos (hN _ hn) hg
  obtain ⟨Q, hL, hQ⟩ := hB.tendsto_centeredScaledWalkProb
  let R := BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalkProb
    η (1 / γ) (fun n => B (m n) / γ)
  have hR : Tendsto R atTop (𝓝 Q) := by
    apply weak_of_cdf_tendsto
    intro x
    let v (n : ℕ) := (n : ℝ) / γ + x * (B (m n) / γ)
    let k (n : ℕ) : ℕ := ⌊v n⌋₊
    have hsub := (attracted_norming_sublinear hB).comp hmTop
    have hbsub : Tendsto (fun n => B (m n) / (n : ℝ)) atTop (𝓝 0) := by
      have h := hsub.mul hmdiv
      rw [zero_mul] at h
      apply h.congr'
      filter_upwards [hmTop.eventually_gt_atTop 0] with n hn
      change B (m n) / (m n : ℝ) * ((m n : ℝ) / n) = _
      exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    have hv : Tendsto (fun n => v n / (n : ℝ)) atTop (𝓝 (1 / γ)) := by
      have h := (tendsto_const_nhds (x := 1 / γ)).add (hbsub.const_mul (x / γ))
      rw [mul_zero, add_zero] at h
      apply h.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      dsimp only [v]
      field_simp [Nat.cast_ne_zero.mpr hn]
    obtain ⟨hkdiv, hvTop⟩ := hc (1 / γ) v hv hg'
    have hkTop : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp hvTop
    have hbTop := (BGW.StableTrees.Attraction.TransformConvergence.tendsto_atTop ν hB).comp hkTop
    have hratio : Tendsto (fun n => B (m n) / B (k n)) atTop (𝓝 1) := by
      have hm' := attracted_norming_ratio hB hg' hmdiv
      have hk' := attracted_norming_ratio hB hg' hkdiv
      have hx0 : (1 / γ) ^ (1 / α) ≠ 0 := by positivity
      have hw := hm'.div hk' hx0
      rw [div_self hx0] at hw
      apply hw.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      exact div_div_div_cancel_right₀ (hN _ hn).ne' _ _
    let t (n : ℕ) := (γ * k n - n) / B (k n)
    have ht : Tendsto t atTop (𝓝 x) := by
      have hfloor : Tendsto (fun n => (v n - (k n : ℝ)) / B (k n)) atTop (𝓝 0) := by
        apply squeeze_zero' (g := fun n => 1 / B (k n)) ?_ ?_
          (tendsto_const_nhds.div_atTop hbTop)
        · filter_upwards [hvTop.eventually_ge_atTop 0, hkTop.eventually_ge_atTop N] with n hnv hn
          exact div_nonneg (sub_nonneg.mpr (Nat.floor_le hnv)) (hN _ hn).le
        · filter_upwards [hkTop.eventually_ge_atTop N] with n hn
          exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (v n)]) (hN _ hn).le
      have h := (hratio.const_mul x).sub (hfloor.const_mul γ)
      rw [mul_one, mul_zero, sub_zero] at h
      apply h.congr
      intro n
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      congr 1
      dsimp [v]
      field_simp [hg.ne']
      ring
    let P := Measure.infinitePi fun _ : ℕ => ν
    let G (n : ℕ) (ω : ℕ → ℤ) : ℝ := ((walkPath ω (k n) : ℝ) + γ * k n) / B (k n)
    let F (n : ℕ) (ω : ℕ → ℤ) : ℝ :=
      ((walkPrefixMin (k n) ω : ℝ) + γ * k n) / B (k n) - t n + x
    have hG (n : ℕ) : Measurable (G n) := by
      unfold G
      exact (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_walkPath _)).add_const _).div_const _
    have hF (n : ℕ) : Measurable (F n) := by
      unfold F
      exact (((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_walkPrefixMin _)).add_const _).div_const _).sub_const _).add_const _
    have hGlaw :
        TendstoInDistribution G atTop (id : ℝ → ℝ) (fun _ => P) (Q : Measure ℝ) := by
      refine ⟨fun n => (hG n).aemeasurable, measurable_id.aemeasurable, ?_⟩
      simp only [Measure.map_id]
      apply (hQ.comp hkTop).congr'
      refine Eventually.of_forall fun n => Subtype.ext ?_
      change BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
        ν (-γ) (B (k n)) (k n) = P.map (G n)
      rw [BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_eq_map,
        ← map_sum_infinitePi_eq_intWalk,
        Measure.map_map (measurable_of_countable _) (by
          exact (measurable_walkPath (k n) :
            Measurable (fun ω : ℕ → ℤ => ∑ i ∈ Finset.range (k n), ω i)))]
      congr 1
      funext ω
      dsimp [G, Function.comp_def, walkPath]
      ring
    have herr : TendstoInMeasure P (F - G) atTop 0 := by
      rw [tendstoInMeasure_iff_measureReal_norm]
      intro ε hε
      apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
        (tendsto_endpointGap_tail ν hi (by rw [hm]; exact neg_lt_zero.mpr hg) (k := k)
          (hbTop.const_mul_atTop (show 0 < ε / 2 by positivity)))
      filter_upwards [(Metric.tendsto_nhds.1 ht (ε / 2) (by positivity)),
        hkTop.eventually_ge_atTop N] with n hn hkN
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      obtain ⟨i, hi⟩ := walkPrefixMin_mem (k n) ω
      refine ⟨i, Nat.lt_succ_iff.mp i.isLt, ?_⟩
      have hp := hN _ hkN
      have hle := walkPrefixMin_le (k n) ω (k n) le_rfl
      have hleR : (walkPrefixMin (k n) ω : ℝ) ≤ (walkPath ω (k n) : ℝ) := by
        exact_mod_cast hle
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero,
        Real.norm_eq_abs] at hω
      rw [show F n ω - G n ω =
        -(((walkPath ω (k n) : ℝ) - (walkPrefixMin (k n) ω : ℝ)) / B (k n)) + (x - t n)
        by dsimp [F, G]; ring] at hω
      have hh := hω.trans (abs_add_le _ _)
      rw [abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hleR) hp.le)] at hh
      rw [Real.dist_eq, abs_sub_comm] at hn
      rw [hi]
      exact (lt_div_iff₀ hp).mp (by linarith)
    have hFlaw := tendstoInDistribution_of_tendstoInMeasure_sub F id hGlaw herr
      (fun n => (hF n).aemeasurable)
    let H (n : ℕ) : ProbabilityMeasure ℝ := ⟨P.map (F n), inferInstance⟩
    have hH : Tendsto H atTop (𝓝 Q) := by
      have hQid : (⟨(Q : Measure ℝ).map id, inferInstance⟩ : ProbabilityMeasure ℝ) = Q :=
        Subtype.ext (show (Q : Measure ℝ).map id = (Q : Measure ℝ) from Measure.map_id)
      rw [← hQid]
      exact hFlaw.tendsto
    have hfront : (Q : Measure ℝ) (frontier (Set.Iic x)) = 0 :=
      measure_mono_null (frontier_Iic_subset x) (hno Q hL x)
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hH hfront)
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1, hpos, hkTop.eventually_ge_atTop N,
      hvTop.eventually_ge_atTop 0] with n hn hb hkN hvn
    simp only [Function.comp_def, ← measureReal_def]
    change (P.map (F n)).real _ =
      (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
        η (1 / γ) (B (m n) / γ) n).real _
    rw [map_measureReal_apply (hF n) measurableSet_Iic,
      BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_eq_map,
      map_measureReal_apply (measurable_of_countable _) measurableSet_Iic]
    have hleft : (F n ⁻¹' Set.Iic x) =
        {ω | ∃ i ≤ k n, walkPath ω i ≤ -(n : ℤ)} := by
      ext ω
      change F n ω ≤ x ↔ _
      have hf : F n ω = ((walkPrefixMin (k n) ω : ℝ) + n) / B (k n) + x := by
        dsimp [F, t]; ring
      rw [hf, add_le_iff_nonpos_left, div_le_iff₀ (hN _ hkN), zero_mul]
      have he : ((walkPrefixMin (k n) ω : ℝ) + n ≤ 0) ↔
          walkPrefixMin (k n) ω ≤ -(n : ℤ) := by
        have hcast : ((walkPrefixMin (k n) ω : ℝ) ≤ -(n : ℝ)) ↔
            walkPrefixMin (k n) ω ≤ -(n : ℤ) := by exact_mod_cast Iff.rfl
        rw [← hcast]
        constructor <;> intro h <;> linarith
      rw [he]
      constructor
      · intro h
        obtain ⟨i, hi⟩ := walkPrefixMin_mem (k n) ω
        exact ⟨i, Nat.lt_succ_iff.mp i.isLt, hi.trans_le h⟩
      · rintro ⟨i, hi, hw⟩
        exact (walkPrefixMin_le (k n) ω i hi).trans hw
    have hnonneg : ∀ᵐ z ∂intWalk η n, 0 ≤ z := by
      rw [← map_sum_pi_eq_intWalk]
      apply (ae_map_iff (by fun_prop) (p := fun z : ℤ => 0 ≤ z) MeasurableSet.of_discrete).2
      have hall : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => η), ∀ i, 0 ≤ ω i := by
        refine ae_all_iff.2 fun i => ?_
        have hmi : Measurable (fun x : Fin n → ℤ => x i) := measurable_pi_apply i
        apply (ae_map_iff hmi.aemeasurable
          (p := fun z : ℤ => 0 ≤ z) MeasurableSet.of_discrete).1
        rw [(measurePreserving_eval (fun _ : Fin n => η) i).map_eq]
        exact (measure_eq_zero_iff_ae_notMem.mp hη).mono fun _ hz => le_of_not_gt hz
      exact hall.mono fun _ hω => Finset.sum_nonneg fun i _ => hω i
    rw [hleft]
    simp only [measureReal_def]
    rw [← hC n hn (k n)]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hnonneg] with z hz
    apply propext
    simp only [Set.mem_Iic, Set.mem_preimage]
    rw [div_le_iff₀ hb, sub_le_iff_le_add, add_comm]
    simp only [mul_one_div]
    change z ≤ (k n : ℤ) ↔ (z : ℝ) ≤ v n
    rw [← Int.toNat_of_nonneg hz]
    rw [Int.ofNat_le, Int.cast_natCast]
    exact Nat.le_floor_iff hvn
  refine ⟨hB.alpha_mem, eventually_atTop.1 hpos, ⟨Q, inferInstance, hL, ?_⟩⟩
  intro f
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hR
  have h := hR f
  change Tendsto (fun n => ∫ x, f x ∂
    BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk η (1 / γ) (B (m n) / γ) n)
    atTop (𝓝 (∫ x, f x ∂(Q : Measure ℝ))) at h
  simpa only [BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_eq_map] using h

end

end BGW.LocallyFinite.NongenericAttachedForest
