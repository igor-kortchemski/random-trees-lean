/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeLocal
import all BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAuxForest
public import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
public import BGW.StableTrees.LeafConditioning.Coding.Norming
public import BGW.StableTrees.Attraction.Norming
public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeDensity
public import BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
public import BGW.StableTrees.LeafConditioning.LeafConcentration.Chernoff
public import BGW.StableTrees.ForestLocalLimitAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Marked-clock concentration and prefix-mark estimates
-/


namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux

namespace TreeConcentration

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
  BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open scoped ENNReal Topology Classical

/-- The unconditioned joint bad-size/mark-count mass has an exponential bound. -/
theorem joint_size_error_bound {μ : PMF ℕ} {A : Set ℕ}
    (hA : μ.toMeasure A ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      bienaymeLaw μ.toMeasure
        ({T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)} ∩
          {T | ε * n < |(treeSize T : ℝ) - n / (μ.toMeasure A).toReal|}) ≤
        ENNReal.ofReal (C * Real.exp (-c * n)) := by
  obtain ⟨C, c, hC, hc', hb⟩ := GeneralAInf.Forest.eq_gen2_concentration hA hε
  refine ⟨C, c, hC, hc', fun n hn => ?_⟩
  have heq : (MeasurableEquiv.funUnique (Fin 1) LocallyFinite.Tree) ⁻¹'
      ({T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)} ∩
        {T | ε * n < |(treeSize T : ℝ) - n / (μ.toMeasure A).toReal|}) =
      ⋃ p ∈ {p : ℕ | ε * n < |(p : ℝ) - n / (μ.toMeasure A).toReal|},
        GeneralA.MarkedLaw.forestAEvent A 1 p n := by
    ext F
    constructor
    · rintro ⟨⟨hF, hcount⟩, hbad⟩
      obtain ⟨t, ht⟩ := (exists_toLocallyFinite_iff (F default)).mpr hF
      apply mem_iUnion.mpr
      refine ⟨t.size, mem_iUnion.mpr ⟨?_, ?_⟩⟩
      · change ε * n < |(t.size : ℝ) - n / (μ.toMeasure A).toReal|
        change ε * n < |(treeSize (F default) : ℝ) - n / (μ.toMeasure A).toReal| at hbad
        simpa only [← ht, treeSize, ncard_present_toLocallyFinite] using hbad
      · refine ⟨fun _ => t, by simp, ?_, ?_⟩
        · change zetaA A (F default) = (n : ℕ∞) at hcount
          rw [← ht, zetaA_toLocallyFinite] at hcount
          simpa [GeneralA.Marked.treeACount] using ENat.natCast_inj.mp hcount
        · funext i
          simpa only [Subsingleton.elim i default] using ht.symm
    · intro h
      obtain ⟨p, hp⟩ := mem_iUnion.mp h
      obtain ⟨hbad, ts, hsize, hcount, rfl⟩ := mem_iUnion.mp hp
      have hsz : (ts default).size = p := by simpa using hsize
      have hcnt : GeneralA.Marked.treeACount A (ts default) = n := by
        simpa [GeneralA.Marked.treeACount] using hcount
      change (FiniteVertices (ts default).toLocallyFinite ∧
        zetaA A (ts default).toLocallyFinite = (n : ℕ∞)) ∧ _
      refine ⟨⟨(ts default).finiteVertices_toLocallyFinite, ?_⟩, ?_⟩
      · rw [zetaA_toLocallyFinite, hcnt]
      · simpa only [mem_ofPred_eq, MeasurableEquiv.funUnique_apply, treeSize,
          ncard_present_toLocallyFinite, hsz] using hbad
  have hm := (measurePreserving_funUnique (bienaymeLaw μ.toMeasure) (Fin 1)).measure_preimage_equiv
    ({T | FiniteVertices T ∧ zetaA A T = (n : ℕ∞)} ∩
      {T | ε * n < |(treeSize T : ℝ) - n / (μ.toMeasure A).toReal|})
  rw [heq] at hm
  rw [← hm]
  convert hb 1 n le_rfl hn using 1
  all_goals first | rfl | norm_num

/-- The canonical marked exploration scale has at most quadratic growth. -/
theorem markScale_poly_bound {μ : PMF ℕ} {θ : ℝ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, markScale μ A θ n ≤ K * (n : ℝ) ^ 2 := by
  have hm : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hcan := isRealStableAttracted_norming hc hne hDA
  obtain ⟨C, hC, hb⟩ := LeafLimits.Bridge.attracted_norming_poly_bound hcan
  have hi : Tendsto (fun n : ℕ => ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hm)
  refine ⟨C / (μ.toMeasure A).toReal ^ 2, by positivity, ?_⟩
  filter_upwards [hi.eventually hb] with n hn
  have hfloor : (⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊ : ℝ) ≤
      (n : ℝ) / (μ.toMeasure A).toReal := Nat.floor_le (by positivity)
  calc markScale μ A θ n ≤ C * (⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊ : ℝ) ^ 2 := hn
    _ ≤ C * ((n : ℝ) / (μ.toMeasure A).toReal) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      nlinarith [Nat.cast_nonneg (α := ℝ) ⌊(n : ℝ) / (μ.toMeasure A).toReal⌋₊]
    _ = _ := by ring

/-- Exponential errors remain negligible after division by the marked conditioning mass. -/
theorem exp_div_markedMass_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {C c : ℝ} (hC : 0 ≤ C) (hc' : 0 < c) :
    Tendsto (fun k => C * Real.exp (-c * q k) / markedMass μ A (q k)) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := hDA
  obtain ⟨K, hK, hbound⟩ := markScale_poly_bound hc hne ⟨a, ha⟩ hA
  have hpoly : Tendsto (fun n : ℕ => C * K * ((n : ℝ)^3 * Real.exp (-c * n))) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc').comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_ofNat, mul_zero] using ht.const_mul (C * K)
  have hnum : Tendsto (fun k => (q k : ℝ) * markScale μ A θ (q k) *
      (C * Real.exp (-c * q k))) atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ (hpoly.comp hqtop)
    · filter_upwards [
        ((markScale_atTop hc hne ⟨a, ha⟩ hA).comp hqtop).eventually
          (eventually_gt_atTop 0)] with k hk
      change 0 < markScale μ A θ (q k) at hk
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hk.le) (mul_nonneg hC (Real.exp_pos _).le)
    · filter_upwards [hqtop.eventually hbound] with k hk
      have ht := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) (q k))
      have ht' := mul_le_mul_of_nonneg_right ht (mul_nonneg hC (Real.exp_pos (-c * q k)).le)
      dsimp only [Function.comp_def]
      convert ht' using 1
      ring
  have hD : (arithFactor μ A : ℝ) * Scalar.stableDensity θ 0 ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (GeneralA.Arithmetic.arithFactor_pos hc hne A).ne'
    · exact (Scalar.stableDensity_zero_pos ha.alpha_mem).ne'
  have ht := hnum.div (normalized_markedMass_tendsto hc hne ⟨a, ha⟩ hqtop hq) hD
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [hqtop.eventually_ne_atTop 0,
    ((markScale_atTop hc hne ⟨a, ha⟩ hA).comp hqtop).eventually (eventually_gt_atTop 0)] with k hk
      hp
  change 0 < markScale μ A θ (q k) at hp
  have hq0 : (q k : ℝ) ≠ 0 := by exact_mod_cast hk
  dsimp only [Pi.div_apply]
  field_simp [hq0, hp.ne']

/-- Step A: conditional concentration at the reciprocal mark probability. -/
theorem conditional_size_concentration {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {T | ε < |(treeSize T : ℝ) / q k - 1 / (μ.toMeasure A).toReal|}) atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc', hb⟩ := joint_size_error_bound hA hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (exp_div_markedMass_tendsto hc hne hDA hA hqtop hq hC.le hc')
  filter_upwards [hqtop.eventually_ge_atTop 1] with k hn
  have hqR : (0 : ℝ) < q k := by exact_mod_cast hn
  have heq : {T : LocallyFinite.Tree | ε < |(treeSize T : ℝ) / q k -
      1 / (μ.toMeasure A).toReal|} =
      {T | ε * q k < |(treeSize T : ℝ) - q k / (μ.toMeasure A).toReal|} := by
    ext T
    simp only [mem_ofPred_eq]
    rw [show (treeSize T : ℝ) / q k - 1 / (μ.toMeasure A).toReal =
      ((treeSize T : ℝ) - q k / (μ.toMeasure A).toReal) / q k by field_simp,
      abs_div, abs_of_pos hqR, lt_div_iff₀ hqR]
  rw [heq, coe_zetaATreeLaw (hq k), measureReal_def,
    cond_apply (measurableSet_zetaAEvent A (q k)), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (markedMass μ A (q k))⁻¹ * _ ≤ _
  rw [← div_eq_inv_mul]
  apply div_le_div_of_nonneg_right _ (markedMass_pos (hq k)).le
  have ht := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hb (q k) hn)
  rw [ENNReal.toReal_ofReal (by positivity)] at ht
  simpa only [zetaAEvent_eq_finiteVertices] using ht

end TreeConcentration

namespace TreeSurvival

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeConcentration
open scoped ENNReal Topology Classical

theorem ae_conditioning_event {μ : PMF ℕ} {A : Set ℕ} {n : ℕ}
    (hn : ZetaAAdmissible μ A n) :
    ∀ᵐ T ∂(zetaATreeLaw μ A n).toMeasure, FiniteVertices T ∧ zetaA A T = (n : ℕ∞) := by
  rw [coe_zetaATreeLaw hn]
  have h := ae_cond_mem (μ := bienaymeLaw μ.toMeasure) (measurableSet_zetaAEvent A n)
  simpa only [zetaAEvent_eq_finiteVertices, Set.mem_ofPred_eq] using h

/-- Every prefix whose asymptotic length is strictly below the conditioned
total size survives with probability tending to one. -/
theorem small_size_probability_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {l : ℕ → ℕ} {s : ℝ}
    (hl : Tendsto (fun k => (l k : ℝ) / q k) atTop (𝓝 s))
    (hs : s < 1 / (μ.toMeasure A).toReal) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {T | treeSize T ≤ l k}) atTop (𝓝 0) := by
  let δ := (1 / (μ.toMeasure A).toReal - s) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hupper : s < 1 / (μ.toMeasure A).toReal - 2 * δ := by dsimp [δ]; linarith
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (conditional_size_concentration hc hne hDA hA hqtop hq hδ)
  filter_upwards [hl.eventually (eventually_lt_nhds hupper), hqtop.eventually_ge_atTop 1]
    with k hk hkn
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro T hT
  have hqpos : (0 : ℝ) < q k := by exact_mod_cast hkn
  have hTl : (treeSize T : ℝ) / q k ≤ (l k : ℝ) / q k :=
    div_le_div_of_nonneg_right (by exact_mod_cast hT) hqpos.le
  change δ < |(treeSize T : ℝ) / q k - 1 / (μ.toMeasure A).toReal|
  have hlow := neg_le_abs ((treeSize T : ℝ) / q k - 1 / (μ.toMeasure A).toReal)
  linarith

/-- The floor clock `r_n = floor(n/μ(A))` is the appropriate deterministic scale. -/
theorem exploration_index_ratio {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) / m⌋₊ : ℝ) / n) atTop (𝓝 (1 / m)) := by
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) / m) / n) atTop (𝓝 (1 / m)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have hlo : Tendsto (fun n : ℕ => ((n : ℝ) / m) / n - 1 / (n : ℝ))
      atTop (𝓝 (1 / m)) := by simpa only [sub_zero] using hu.sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
  · filter_upwards with n
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((n : ℝ) / m)])
      (Nat.cast_nonneg n)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg n)

/-- The explicit floor-prefix consequence requested in step A. -/
theorem floor_prefix_missing_mass {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1) (hDA : ∃ a, StableDomain μ θ a)
    {A : Set ℕ} (hA : μ.toMeasure A ≠ 0) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, ZetaAAdmissible μ A (q k))
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    Tendsto (fun k => (zetaATreeLaw μ A (q k)).toMeasure.real
      {T | (treeSize T : ℝ) ≤ b * ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊}) atTop (𝓝 0) := by
  have hm : 0 < (μ.toMeasure A).toReal := ENNReal.toReal_pos hA (measure_ne_top _ _)
  have hgap : b / (μ.toMeasure A).toReal < 1 / (μ.toMeasure A).toReal :=
    div_lt_div_of_pos_right hb1 hm
  have hl : Tendsto (fun k =>
      (⌊b * ⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊⌋₊ : ℝ) / q k) atTop
      (𝓝 (b / (μ.toMeasure A).toReal)) := by
    have hu := ((exploration_index_ratio hm).const_mul b).comp hqtop
    have hlo := hu.sub (tendsto_one_div_atTop_nhds_zero_nat.comp hqtop)
    simp only [sub_zero, mul_one_div] at hu hlo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
    · filter_upwards with k
      dsimp only [Function.comp_def]
      rw [← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right
        (by linarith [Nat.lt_floor_add_one (b * (⌊(q k : ℝ) / (μ.toMeasure A).toReal⌋₊ : ℝ))])
        (Nat.cast_nonneg _)
    · filter_upwards with k
      dsimp only [Function.comp_def]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
  have ht := small_size_probability_tendsto hc hne hDA hA hqtop hq hl hgap
  apply ht.congr
  intro k
  congr 1
  ext T
  exact Nat.le_floor_iff (by positivity)

end TreeSurvival

namespace TreeMarks

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeConcentration
open scoped ENNReal Topology Classical

/-- The revealed count is a sum of bounded indicator variables. -/
theorem prefixMarks_seqPrefix (A : Set ℕ) (ω : ℕ → ℕ) (n : ℕ) :
    (prefixMarks A (seqPrefix n ω) : ℝ) =
      ∑ i ∈ Finset.range n, if ω i ∈ A then (1 : ℝ) else 0 := by
  induction n with
  | zero => simp [prefixMarks, seqPrefix]
  | succ n ih =>
    rw [show n + 1 = n + 1 from rfl, seqPrefix_add, prefixMarks_append]
    simp only [Nat.cast_add, Finset.sum_range_succ, ih]
    simp [prefixMarks, seqPrefix, DiscreteForest.shiftSeq]

/-- Fixed positive deviations of the prefix mark proportion have exponential tails.
No assumption about offspring increments is used here: these are Bernoulli indicators. -/
theorem prefix_marks_chernoff {μ : PMF ℕ} {A : Set ℕ}
    (hA0 : μ.toMeasure A ≠ 0) (hA1 : μ.toMeasure A ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      (offspringSeqLaw μ).toMeasure.real
        {ω | ε < |(prefixMarks A (seqPrefix n ω) : ℝ) / n - (μ.toMeasure A).toReal|} ≤
      4 * Real.exp (-c * n) := by
  let p := (μ.toMeasure A).toReal
  have hp0 : 0 < p := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  have hp1 : p < 1 := by
    have hlt : μ.toMeasure A < 1 := lt_of_le_of_ne prob_le_one hA1
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  let P := (offspringSeqLaw μ).toMeasure
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => if ω i ∈ A then 1 else 0
  have hX : ∀ i, Measurable (X i) := fun i =>
    (measurable_of_countable (fun k : ℕ => if k ∈ A then (1 : ℝ) else 0)).comp (measurable_pi_apply
      i)
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (k : ℕ) => if k ∈ A then (1 : ℝ) else 0)
      (fun _ => measurable_of_countable _)
  have hber : ∀ i, P {ω | X i ω = 1} = ENNReal.ofReal p ∧
      P {ω | X i ω = 0} = ENNReal.ofReal (1 - p) := by
    intro i
    have hmap : P.map (Function.eval i) = μ.toMeasure := Measure.infinitePi_map_eval _ _
    have hone : {ω | X i ω = 1} = (Function.eval i) ⁻¹' A := by ext ω; simp [X]
    have hzero : {ω | X i ω = 0} = (Function.eval i) ⁻¹' Aᶜ := by ext ω; simp [X]
    rw [hone, hzero, ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete,
      ← Measure.map_apply (measurable_pi_apply i) MeasurableSet.of_discrete, hmap]
    constructor
    · exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    · rw [prob_compl_eq_one_sub MeasurableSet.of_discrete]
      change 1 - μ.toMeasure A = ENNReal.ofReal (1 - (μ.toMeasure A).toReal)
      rw [← ENNReal.toReal_one, ← ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.ofReal_toReal (by finiteness)]
  obtain ⟨d, hd, N, hN⟩ := LeafConcentration.Chernoff.phiStar_lower hp0 hp1 hε
  let r := max N 1
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast (le_max_right N 1)
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le zero_lt_one hr
  let a : ℝ := ε / (r : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hae : a ≤ ε := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ (1 / 4 : ℝ))).mpr
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hr (by norm_num)
    nlinarith
  have hp := hN r (le_max_left N 1)
  have hplus : 0 < phiStar p (p + a) := (div_pos hd (by positivity)).trans hp.1
  have hminus : 0 < phiStar p (p - a) := (div_pos hd (by positivity)).trans hp.2
  let c := min (phiStar p (p + a)) (phiStar p (p - a))
  refine ⟨c, lt_min hplus hminus, fun n hn => ?_⟩
  obtain ⟨hu, hl⟩ := LeafConcentration.Chernoff.chernoff_bernoulli_tails P hp0 hp1 X hX hind hber ha
    hn
  have hs : {ω | ε < |(prefixMarks A (seqPrefix n ω) : ℝ) / n - p|} ⊆
      {ω | p + a < (∑ i ∈ Finset.range n, X i ω) / n} ∪
        {ω | (∑ i ∈ Finset.range n, X i ω) / n < p - a} := by
    intro ω hω
    change ε < |(prefixMarks A (seqPrefix n ω) : ℝ) / n - p| at hω
    rw [prefixMarks_seqPrefix] at hω
    rcases (lt_abs.mp hω) with h | h
    · left; change p + a < (∑ i ∈ Finset.range n, if ω i ∈ A then (1 : ℝ) else 0) / n; linarith
    · right; change (∑ i ∈ Finset.range n, if ω i ∈ A then (1 : ℝ) else 0) / n < p - a; linarith
  have hup : 2 * Real.exp (-(n * phiStar p (p + a))) ≤ 2 * Real.exp (-c * n) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith [min_le_left (phiStar p (p + a)) (phiStar p (p - a)), Nat.cast_nonneg (α := ℝ) n]
  have hlo : 2 * Real.exp (-(n * phiStar p (p - a))) ≤ 2 * Real.exp (-c * n) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    nlinarith [min_le_right (phiStar p (p + a)) (phiStar p (p - a)), Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ P.real ({ω | p + a < (∑ i ∈ Finset.range n, X i ω) / n} ∪
        {ω | (∑ i ∈ Finset.range n, X i ω) / n < p - a}) :=
      measureReal_mono hs (measure_ne_top _ _)
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-c * n) + 2 * Real.exp (-c * n) := add_le_add (hu.trans hup) (hl.trans hlo)
    _ = _ := by ring

end TreeMarks

namespace TreeMarkTail

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning BGW.StableTrees.Attraction
  BGW.StableTrees.LeafConditioning.Coding.Norming
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional
  BGW.StableTrees.LeafConditioning.GeneralAFunctional
open BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux.TreeMarks
open scoped ENNReal Topology Classical

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩

theorem measurable_prefix_marks (A : Set ℕ) (m : ℕ) :
    Measurable (fun T => prefixMarks A (treePrefix m T)) :=
  (measurable_of_countable _).comp (measurable_treePrefix m)

/-- Passing from an iid prefix event to a tree conditioned on a size tail
costs at most the reciprocal total-size-tail mass. -/
theorem tail_prefix_marks_bound {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) {r m : ℕ} (hmr : m < r) (ε : ℝ) :
    (tailTreeLaw μ r).toMeasure.real
      {T | ε < |(prefixMarks A (treePrefix m T) : ℝ) / m - (μ.toMeasure A).toReal|} ≤
    (offspringSeqLaw μ).toMeasure.real
      {ω | ε < |(prefixMarks A (seqPrefix m ω) : ℝ) / m - (μ.toMeasure A).toReal|} /
        forestTail μ 1 r := by
  let E := {T : LocallyFinite.Tree | ε <
    |(prefixMarks A (treePrefix m T) : ℝ) / m - (μ.toMeasure A).toReal|}
  have hcount : Measurable (fun T => (prefixMarks A (treePrefix m T) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_prefix_marks A m)
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hcount.div_const m).sub_const _))
  have hnum : (bienaymeLaw μ.toMeasure).real (Attraction.sizeGeEvent r ∩ E) ≤
      (offspringSeqLaw μ).toMeasure.real
        {ω | ε < |(prefixMarks A (seqPrefix m ω) : ℝ) / m - (μ.toMeasure A).toReal|} := by
    rw [← first_block_law μ hc hne, measureReal_def,
      Measure.map_apply measurable_blockLF.eval
        ((measurableSet_sizeGeEvent r).inter hE)]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [ae_ladderFinite μ hc hne] with ω hω
    intro h
    change (blockLF ω 0 ∈ Attraction.sizeGeEvent r) ∧ blockLF ω 0 ∈ E at h
    have hsz : r ≤ DiscreteForest.ladderTime ω 1 := by
      rw [blockLF, toLocallyFinite_mem_sizeGe] at h
      simpa only [first_block_size hω] using h.1
    change ε < |(prefixMarks A (seqPrefix m ω) : ℝ) / m - (μ.toMeasure A).toReal|
    have hbad := h.2
    change ε < |(prefixMarks A (treePrefix m (blockLF ω 0)) : ℝ) / m -
      (μ.toMeasure A).toReal| at hbad
    rwa [treePrefix_first_block hω m (by omega)] at hbad
  rw [tailTreeLaw_toMeasure μ r (bienaymeLaw_sizeGeEvent_ne_zero μ hc hne r),
    measureReal_def, cond_apply' hE, ENNReal.toReal_mul, ENNReal.toReal_inv,
    tailMass_eq_forestTail μ hc hne r]
  change (forestTail μ 1 r)⁻¹ * (bienaymeLaw μ.toMeasure).real
    (Attraction.sizeGeEvent r ∩ E) ≤ _
  rw [← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hnum (forestTail_pos μ hc hne r).le

/-- Total-size-tail denominator with the canonical norming. -/
theorem normalized_tail_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hDA : ∃ a, StableDomain μ θ a) :
    Tendsto (fun n => norming (stepLaw μ) θ n * forestTail μ 1 n) atTop
      (𝓝 (θ * Scalar.stableDensity θ 0)) := by
  obtain ⟨B, hdom⟩ := hDA
  have hattr : IsStableAttracted (stepLaw μ) θ (BGW.Probability.RandomWalk.mean (stepLaw μ)) B := by
    rw [mean_stepLaw hc]
    exact stableDomain_isStableAttracted hdom
  have hratio := Attraction.Norming.norming_isEquivalent (stepLaw μ) (stepLaw_lt_neg_one μ)
    (integrable_stepLaw hc) hattr
  have ht := hratio.mul (treeTail_asymp hdom)
  simpa only [one_mul] using ht.congr' (by
    filter_upwards [hratio.eventually (eventually_gt_nhds one_pos)] with n hn
    have hB : B n ≠ 0 := by
      intro hB
      simp [hB] at hn
    field_simp [hB])

/-- Linear-prefix exponential errors survive total-size-tail conditioning. -/
theorem exp_div_tail_tendsto {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {r m : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) {b : ℝ} (hb : 0 < b)
    (hmr : Tendsto (fun k => (m k : ℝ) / r k) atTop (𝓝 b))
    {C c : ℝ} (hC : 0 ≤ C) (hc' : 0 < c) :
    Tendsto (fun k => C * Real.exp (-c * m k) / forestTail μ 1 (r k)) atTop (𝓝 0) := by
  obtain ⟨a, ha⟩ := hDA
  have hcan := isRealStableAttracted_norming hc hne ⟨a, ha⟩
  obtain ⟨K, hK, hbound⟩ := LeafLimits.Bridge.attracted_norming_poly_bound hcan
  have hnum : Tendsto (fun k => norming (stepLaw μ) θ (r k) *
      (C * Real.exp (-c * m k))) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ => K * C * ((n : ℝ)^2 * Real.exp (-(c * b / 2) * n)))
        atTop (𝓝 0) := by
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (c * b / 2) (by positivity)).comp
        tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_ofNat, mul_zero] using ht.const_mul (K * C)
    apply squeeze_zero' ?_ ?_ (hp.comp hr)
    · filter_upwards [hr.eventually hcan.pos] with k hk
      positivity
    · filter_upwards [hr.eventually hbound,
        hmr.eventually (eventually_gt_nhds (half_lt_self hb)), hr.eventually_ge_atTop 1] with k hk
          hmk hrk
      have hrpos : (0 : ℝ) < r k := by exact_mod_cast hrk
      have hml : b / 2 * r k ≤ m k := ((lt_div_iff₀ hrpos).mp hmk).le
      have he : Real.exp (-c * m k) ≤ Real.exp (-(c * b / 2) * r k) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hbound' := mul_le_mul hk (mul_le_mul_of_nonneg_left he hC)
        (mul_nonneg hC (Real.exp_pos _).le) (by positivity : 0 ≤ K * (r k : ℝ)^2)
      dsimp only [Function.comp_def]
      convert hbound' using 1
      ring
  have hden := (normalized_tail_tendsto hc ⟨a, ha⟩).comp hr
  have hpos : 0 < θ * Scalar.stableDensity θ 0 :=
    mul_pos (by linarith [ha.alpha_mem.1]) (Scalar.stableDensity_zero_pos ha.alpha_mem)
  have ht := hnum.div hden hpos.ne'
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [hr.eventually hcan.pos] with k hk
  dsimp only [Pi.div_apply, Function.comp_def]
  field_simp [hk.ne']

/-- Prefix mark proportions concentrate under the existing total-size-tail law (B). -/
theorem tail_prefix_marks_concentration {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ}
    (hA0 : μ.toMeasure A ≠ 0) (hA1 : μ.toMeasure A ≠ 1)
    {r m : ℕ → ℕ} (hr : Tendsto r atTop atTop) {b : ℝ} (hb : 0 < b)
    (hmr : Tendsto (fun k => (m k : ℝ) / r k) atTop (𝓝 b))
    (hlt : ∀ᶠ k in atTop, m k < r k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (tailTreeLaw μ (r k)).toMeasure.real
      {T | ε < |(prefixMarks A (treePrefix (m k) T) : ℝ) / m k - (μ.toMeasure A).toReal|})
      atTop (𝓝 0) := by
  obtain ⟨c, hc', hbnd⟩ := prefix_marks_chernoff hA0 hA1 hε
  have hmtop : Tendsto m atTop atTop := by
    have ht := hmr.pos_mul_atTop hb (tendsto_natCast_atTop_atTop.comp hr)
    have he : ∀ᶠ k in atTop, ((m k : ℝ) / r k) * r k = m k := by
      filter_upwards [hr.eventually_ne_atTop 0] with k hk
      have hn : (r k : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp
    exact tendsto_natCast_atTop_iff.mp (ht.congr' he)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (exp_div_tail_tendsto hc hne hDA hr hb hmr (C := 4) (by norm_num) hc')
  filter_upwards [hlt, hmtop.eventually_ge_atTop 1] with k hk hmk
  exact (tail_prefix_marks_bound hc hne A hk ε).trans
    (div_le_div_of_nonneg_right (hbnd (m k) hmk) (forestTail_pos μ hc hne (r k)).le)

/-- Prefix mark counts on a reference marked-count scale. In particular, when
`r_k/q_k → 1/μ(A)` and `m_k/r_k → b`, this gives `K_A(m_k)/q_k → b`. -/
theorem tail_prefix_marks_scaled {μ : PMF ℕ} {θ : ℝ}
    (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (hDA : ∃ a, StableDomain μ θ a) {A : Set ℕ}
    (hA0 : μ.toMeasure A ≠ 0) (hA1 : μ.toMeasure A ≠ 1)
    {r m q : ℕ → ℕ} (hr : Tendsto r atTop atTop) 
    {b t : ℝ} (hb : 0 < b)
    (hmr : Tendsto (fun k => (m k : ℝ) / r k) atTop (𝓝 b))
    (hmq : Tendsto (fun k => (m k : ℝ) / q k) atTop (𝓝 t))
    (hlt : ∀ᶠ k in atTop, m k < r k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (tailTreeLaw μ (r k)).toMeasure.real
      {T | ε < |(prefixMarks A (treePrefix (m k) T) : ℝ) / q k - (μ.toMeasure A).toReal * t|})
      atTop (𝓝 0) := by
  let p := (μ.toMeasure A).toReal
  let L := |t| + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hδ : 0 < ε / (2 * L) := by positivity
  have ht := tail_prefix_marks_concentration hc hne hDA hA0 hA1 hr hb hmr hlt hδ
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  have hdet : Tendsto (fun k => |p * ((m k : ℝ) / q k) - p * t|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using ((hmq.const_mul p).sub_const (p * t)).abs
  have hmtop : Tendsto m atTop atTop := by
    have ht' := hmr.pos_mul_atTop hb (tendsto_natCast_atTop_atTop.comp hr)
    have he : ∀ᶠ k in atTop, ((m k : ℝ) / r k) * r k = m k := by
      filter_upwards [hr.eventually_ne_atTop 0] with k hk
      have hn : (r k : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp
    exact tendsto_natCast_atTop_iff.mp (ht'.congr' he)
  have htL : t < L := by dsimp [L]; linarith [le_abs_self t]
  filter_upwards [hmq.eventually (eventually_lt_nhds htL),
    hdet.eventually (eventually_lt_nhds (half_pos hε)),
    hmtop.eventually_ne_atTop 0] with k hratio hdk hmk
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro T hbad
  change ε < |(prefixMarks A (treePrefix (m k) T) : ℝ) / q k - p * t| at hbad
  change ε / (2 * L) < |(prefixMarks A (treePrefix (m k) T) : ℝ) / m k - p|
  by_contra hnot
  have hsmall : |(prefixMarks A (treePrefix (m k) T) : ℝ) / m k - p| ≤ ε / (2 * L) :=
    le_of_not_gt hnot
  have hmR : (m k : ℝ) ≠ 0 := by exact_mod_cast hmk
  have hid : (prefixMarks A (treePrefix (m k) T) : ℝ) / q k - p * t =
      ((prefixMarks A (treePrefix (m k) T) : ℝ) / m k - p) * ((m k : ℝ) / q k) +
        (p * ((m k : ℝ) / q k) - p * t) := by field_simp; ring
  have hratio0 : 0 ≤ (m k : ℝ) / q k := by positivity
  have hprod : |((prefixMarks A (treePrefix (m k) T) : ℝ) / m k - p) * ((m k : ℝ) / q k)| ≤ ε / 2 :=
    by
    rw [abs_mul, abs_of_nonneg hratio0]
    calc
      _ ≤ (ε / (2 * L)) * L := mul_le_mul hsmall hratio.le hratio0 (by positivity)
      _ = _ := by field_simp
  rw [hid] at hbad
  have htriangle := abs_add_le
    (((prefixMarks A (treePrefix (m k) T) : ℝ) / m k - p) * ((m k : ℝ) / q k))
    (p * ((m k : ℝ) / q k) - p * t)
  linarith

end TreeMarkTail


end BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeClockTransportAux
