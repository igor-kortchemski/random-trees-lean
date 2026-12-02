/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.Basic
public import BGW.BranchingRandomWalk.ManyToOne
public import Mathlib.Probability.Distributions.Exponential

/-!
# Narrow consumer for finite-generation branching random walks

These examples compose the public interfaces for generation-size means, a deterministic binary
walk, sibling dependence, shared exponential shifts, and degenerate normalization boundaries.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology

namespace BGWTest.BRWBasicNarrow

open BGW.LocallyFinite BGW.BranchingRandomWalk

example (L : Measure Reproduction) [IsProbabilityMeasure L] (n : ℕ) :
    (∫⁻ T, (generationSize T n : ℝ≥0∞) ∂bienaymeLaw (L.map Prod.fst)) =
      offspringMean (L.map Prod.fst) ^ n := by
  rw [← fieldLaw_map_tree L]
  calc
    _ = ∫⁻ ω, (generationSize (tree ω) n : ℝ≥0∞) ∂fieldLaw L := by
      simpa only [Function.comp_def] using
        (lintegral_map ((measurable_of_countable _).comp (measurable_generationSize n))
          measurable_tree)
    _ = _ := by
      have h := lintegral_sum_generation L n (F := fun _ => 1) measurable_const
      simp only [lintegral_const, one_mul, pathIntensity_univ, intensity_univ] at h
      simpa [generationSize] using h

example : restrictActive (2, fun i : ℕ => (i : ℝ)) =
    restrictActive (2, fun i : ℕ => if i < 2 then (i : ℝ) else 99) := by
  apply (restrictActive_eq_restrictActive_iff _ _).mpr
  exact ⟨rfl, fun i hi => by simp [hi]⟩

example (x : ℝ) :
    position x (fun _ => (2, fun i : ℕ => (i : ℝ))) [1] =
      position x (fun _ => (2, fun i : ℕ => if i < 2 then (i : ℝ) else 99)) [1] := by
  apply position_congr (x := x) (u := [1])
  · intro u
    exact ⟨rfl, fun i hi => by simp [hi]⟩
  · norm_num [Present, degree_tree, child_prune, tree]

example : intensity (Measure.dirac (2, fun i : ℕ => (i : ℝ))) =
    intensity (Measure.dirac (2, fun i : ℕ => if i < 2 then (i : ℝ) else 99)) := by
  apply intensity_congr
  rw [Measure.map_dirac' measurable_restrictActive,
    Measure.map_dirac' measurable_restrictActive]
  congr 1
  apply (restrictActive_eq_restrictActive_iff _ _).mpr
  exact ⟨rfl, fun i hi => by simp [hi]⟩

lemma active_ofActive_two (g : ℝ → ℝ≥0∞) (a : Fin 2 → ℝ) :
    (∑ i : Fin (ofActive 2 a).1, g ((ofActive 2 a).2 i)) = g (a 0) + g (a 1) := by
  change (∑ i : Fin 2, g ((ofActive 2 a).2 i)) = _
  rw [Fin.sum_univ_two]
  simp [ofActive_displacement]

/-- The deterministic binary reproduction with displacements `1` and `-1`. -/
def binary : Reproduction := ofActive 2 ![1, -1]

/-- The constant field of deterministic binary reproductions. -/
def binaryField : ReproductionField := fun _ => binary

example (n : ℕ) (x θ : ℝ) :
    (∫⁻ ω, (generation (tree ω) n).attach.sum (fun u =>
      ENNReal.ofReal (Real.exp (θ * position x ω u.val))) ∂fieldLaw (Measure.dirac binary)) =
      ENNReal.ofReal (Real.exp (θ * x)) *
        ENNReal.ofReal (Real.exp θ + Real.exp (-θ)) ^ n := by
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
  have hstep : (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y))
      ∂intensity (Measure.dirac binary)) = ENNReal.ofReal (Real.exp θ + Real.exp (-θ)) := by
    rw [lintegral_intensity _ hg, lintegral_dirac]
    change (∑ i : Fin (ofActive 2 ![1, -1]).1,
      ENNReal.ofReal (Real.exp (θ * (ofActive 2 ![1, -1]).2 i))) = _
    refine (active_ofActive_two
      (fun y => ENNReal.ofReal (Real.exp (θ * y))) ![1, -1]).trans ?_
    norm_num
    exact (ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)).symm
  rw [lintegral_sum_generation_exp, hstep]

example (x : ℝ) : position x binaryField [1] = x + 1 := by
  norm_num [position, subfield, binaryField, binary, ofActive_displacement]

example (x : ℝ) : position x binaryField [2] = x - 1 := by
  norm_num [position, subfield, binaryField, binary, ofActive_displacement]
  ring

example : increments binaryField [1, 2] 0 = 1 := by
  norm_num [increments, subfield, binaryField, binary, ofActive_displacement]

example : increments binaryField [1, 2] 1 = -1 := by
  norm_num [increments, subfield, binaryField, binary, ofActive_displacement]

example : ∃ hu : [1, 2] ∈ generation (tree binaryField) 2,
    incrementsOfMem binaryField hu = ![1, -1] := by
  have hu : [1, 2] ∈ generation (tree binaryField) 2 := by
    apply (mem_generation _ _ _).mpr
    constructor
    · norm_num [Present, degree_tree, child_prune, tree, binaryField, binary]
    · rfl
  refine ⟨hu, ?_⟩
  funext i
  fin_cases i <;>
    norm_num [incrementsOfMem, increments, subfield, binaryField, binary,
      ofActive_displacement, Fin.cast]

/-- The fair Bernoulli measure on the two real values `0` and `1`. -/
def bernoulliHalf : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 1

lemma bernoulliHalf_probability : IsProbabilityMeasure bernoulliHalf := by
  refine ⟨?_⟩
  simp [bernoulliHalf, ENNReal.inv_two_add_inv_two]

/-- Two children share either displacement `1` or displacement `0`. -/
def Ldep : Measure Reproduction :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2, fun _ => 1) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (2, fun _ => 0)

local instance bernoulliHalfInst : IsProbabilityMeasure bernoulliHalf :=
  bernoulliHalf_probability

/-- Two binary children with independent fair displacement coordinates. -/
def Lind : Measure Reproduction :=
  (Measure.dirac 2).prod (Measure.infinitePi fun _ : ℕ => bernoulliHalf)

lemma Ldep_probability : IsProbabilityMeasure Ldep := by
  refine ⟨?_⟩
  simp [Ldep, ENNReal.inv_two_add_inv_two]

local instance LdepInst : IsProbabilityMeasure Ldep := Ldep_probability

lemma Lind_probability : IsProbabilityMeasure Lind := by
  unfold Lind
  infer_instance

local instance LindInst : IsProbabilityMeasure Lind := Lind_probability

lemma intensity_dep_ind : intensity Ldep = intensity Lind := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hactive := measurable_activeSum hg
  have hdep : (∫⁻ r, ∑ i : Fin r.1, g (r.2 i) ∂Ldep) =
      g 0 + g 1 := by
    simp only [Ldep, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      Fin.sum_univ_two]
    norm_num
    calc
      _ = (2⁻¹ + 2⁻¹) * (g 0 + g 1) := by ring
      _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]
  have hind : (∫⁻ r, ∑ i : Fin r.1, g (r.2 i) ∂Lind) =
      g 0 + g 1 := by
    rw [Lind, lintegral_prod _ hactive.aemeasurable]
    simp only [lintegral_dirac]
    have hs (y : ℕ → ℝ) : (∑ i : Fin 2, g (y i)) = g (y 0) + g (y 1) :=
      Fin.sum_univ_two _
    refine (lintegral_congr fun y => hs y).trans ?_
    have hm0 : Measurable (fun y : ℕ → ℝ => g (y 0)) := hg.comp (measurable_pi_apply 0)
    rw [lintegral_add_left hm0]
    have heval (i : Fin 2) : (∫⁻ y : ℕ → ℝ, g (y i)
        ∂Measure.infinitePi fun _ : ℕ => bernoulliHalf) = ∫⁻ y, g y ∂bernoulliHalf :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => bernoulliHalf) i.val).lintegral_comp hg
    refine (congrArg₂ (· + ·) (heval 0) (heval 1)).trans ?_
    simp [bernoulliHalf]
    calc
      _ = (2⁻¹ + 2⁻¹) * (g 0 + g 1) := by ring
      _ = _ := by rw [ENNReal.inv_two_add_inv_two, one_mul]
  rw [lintegral_intensity _ hg, lintegral_intensity _ hg, hdep, hind]

example (n : ℕ) : pathIntensity Ldep n = pathIntensity Lind n := by
  exact pathIntensity_congr intensity_dep_ind n

example (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, (generation (tree ω) n).attach.sum
      (fun u => F (incrementsOfMem ω u.property)) ∂fieldLaw Ldep) =
    ∫⁻ ω, (generation (tree ω) n).attach.sum
      (fun u => F (incrementsOfMem ω u.property)) ∂fieldLaw Lind := by
  rw [lintegral_sum_generation _ _ hF, lintegral_sum_generation _ _ hF,
    pathIntensity_congr intensity_dep_ind]

lemma field_equal_first_two (L : Measure Reproduction) [IsProbabilityMeasure L] :
    fieldLaw L {ω | position 0 ω [1] = position 0 ω [2]} =
      L {r | r.2 0 = r.2 1} := by
  have hs : MeasurableSet {r : Reproduction | r.2 0 = r.2 1} := by measurability
  calc
    _ = ((fieldLaw L).map (fun ω => ω [])) {r | r.2 0 = r.2 1} := by
      rw [Measure.map_apply (measurable_pi_apply []) hs]
      congr 1
      ext ω
      simp [position]
    _ = _ := by rw [fieldLaw_map_root]

example : fieldLaw Ldep {ω | position 0 ω [1] = position 0 ω [2]} = 1 := by
  rw [field_equal_first_two]
  have hs : MeasurableSet {r : Reproduction | r.2 0 = r.2 1} := by measurability
  simp [Ldep, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    ENNReal.inv_two_add_inv_two]

example : fieldLaw Lind {ω | position 0 ω [1] = position 0 ω [2]} = (2 : ℝ≥0∞)⁻¹ := by
  rw [field_equal_first_two]
  have hs : MeasurableSet {y : ℕ → ℝ | y 0 = y 1} := by measurability
  have hp : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := by measurability
  have hpair : Measurable (fun y : ℕ → ℝ => (y 0, y 1)) := by fun_prop
  rw [Lind, Measure.prod_apply (by measurability)]
  simp only [lintegral_dirac]
  change (Measure.infinitePi fun _ : ℕ => bernoulliHalf) {y | y 0 = y 1} = _
  rw [show {y : ℕ → ℝ | y 0 = y 1} = (fun y => (y 0, y 1)) ⁻¹' {p | p.1 = p.2} by rfl,
    ← Measure.map_apply hpair hp, Measure.infinitePi_map_eval_prod (by decide)]
  rw [Measure.prod_apply hp]
  simp [bernoulliHalf, lintegral_add_measure, lintegral_smul_measure]
  rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

example (μ : Measure ℕ) [IsProbabilityMeasure μ] {d : ℝ≥0∞}
    (hd : offspringMean μ = d) {lam : ℝ} (hlam : 0 < lam) :
    @intensity
      (@sharedShiftLaw μ (expMeasure 1) (expMeasure lam) _
        (isProbabilityMeasure_expMeasure zero_lt_one) (isProbabilityMeasure_expMeasure hlam))
      (@sharedShiftLaw_probability μ (expMeasure 1) (expMeasure lam) _
        (isProbabilityMeasure_expMeasure zero_lt_one) (isProbabilityMeasure_expMeasure hlam)) =
        d • ((expMeasure 1).prod (expMeasure lam)).map (fun p => p.1 - p.2) := by
  rw [@intensity_sharedShiftLaw μ (expMeasure 1) (expMeasure lam) _
    (isProbabilityMeasure_expMeasure zero_lt_one) (isProbabilityMeasure_expMeasure hlam), hd]

/-- The deterministic reproduction with no children. -/
def zeroLaw : Measure Reproduction := Measure.dirac (ofActive 0 Fin.elim0)

lemma zeroLaw_probability : IsProbabilityMeasure zeroLaw := by
  unfold zeroLaw
  infer_instance

local instance zeroLawInst : IsProbabilityMeasure zeroLaw := zeroLaw_probability

lemma intensity_zeroLaw : intensity zeroLaw = 0 := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_intensity _ hg]
  simp [zeroLaw]

example : normalizedIntensity zeroLaw = 0 := by
  simp [normalizedIntensity, intensity_zeroLaw]

example : ¬ IsProbabilityMeasure (normalizedIntensity zeroLaw) := by
  intro h
  let _ := h
  have hu := measure_univ (μ := normalizedIntensity zeroLaw)
  have hn : normalizedIntensity zeroLaw = 0 := by simp [normalizedIntensity, intensity_zeroLaw]
  have hz : (0 : ℝ≥0∞) = 1 := by
    rw [hn] at hu
    calc
      0 = (0 : Measure ℝ) Set.univ := by simp
      _ = 1 := hu
  exact zero_ne_one hz

example (n : ℕ) : pathIntensity zeroLaw (n + 1) = 0 := by
  rw [pathIntensity_succ, intensity_zeroLaw]
  simp

example : pathIntensity zeroLaw 0 = Measure.dirac Fin.elim0 := by
  rfl

/-- The real point masses `1 / ((k + 1) * (k + 2))`. -/
def telescopeMass (k : ℕ) : ℝ := 1 / ((k + 1 : ℕ) * (k + 2 : ℕ))

lemma telescopeMass_nonneg (k : ℕ) : 0 ≤ telescopeMass k := by
  unfold telescopeMass
  positivity

lemma hasSum_telescopeMass : HasSum telescopeMass 1 := by
  have hpart (n : ℕ) : ∑ k ∈ Finset.range n, telescopeMass k = 1 - 1 / (n + 1 : ℕ) := by
    induction n with
    | zero => norm_num [telescopeMass]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold telescopeMass
      push_cast
      field_simp
      ring
  apply (hasSum_iff_tendsto_nat_of_nonneg telescopeMass_nonneg 1).mpr
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  simpa only [hpart, Nat.cast_add, Nat.cast_one, sub_zero] using ht

lemma tsum_ofReal_telescopeMass : (∑' k : ℕ, ENNReal.ofReal (telescopeMass k)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg telescopeMass_nonneg hasSum_telescopeMass.summable,
    hasSum_telescopeMass.tsum_eq, ENNReal.ofReal_one]

lemma harmonic_not_summable : ¬ Summable (fun k : ℕ => 1 / (k + 2 : ℝ)) := by
  let a : ℕ → ℝ := fun k => 1 / (k + 2 : ℝ)
  have hblock (N : ℕ) : (1 : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ N), a (2 ^ N + k) := by
    have hterm (k : ℕ) (hknat : k < 2 ^ N) : 1 / (4 * (2 ^ N : ℝ)) ≤ a (2 ^ N + k) := by
      have hk : (k : ℝ) < 2 ^ N := by exact_mod_cast hknat
      have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
      have hden : ((2 ^ N + k : ℕ) : ℝ) + 2 ≤ 4 * 2 ^ N := by
        push_cast
        nlinarith [hk.le]
      exact one_div_le_one_div_of_le (by positivity) hden
    calc
      (1 : ℝ) / 4 = (2 ^ N : ℝ) * (1 / (4 * 2 ^ N)) := by field_simp
      _ = ∑ _k ∈ Finset.range (2 ^ N), 1 / (4 * 2 ^ N) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k hk => hterm k (Finset.mem_range.mp hk)
  have hpartial (N : ℕ) : (N : ℝ) / 4 ≤ ∑ k ∈ Finset.range (2 ^ N), a k := by
    induction N with
    | zero => norm_num [a]
    | succ N ih =>
      rw [show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by rw [pow_succ]; omega, Finset.sum_range_add]
      calc
        ((N + 1 : ℕ) : ℝ) / 4 = (N : ℝ) / 4 + 1 / 4 := by push_cast; ring
        _ ≤ _ := add_le_add ih (hblock N)
  intro hs
  let S : ℝ := ∑' k, a k
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * S)
  have hfin : ∑ k ∈ Finset.range (2 ^ N), a k ≤ S :=
    hs.sum_le_tsum _ (fun _ _ => by positivity)
  have hle : (N : ℝ) / 4 ≤ S := (hpartial N).trans hfin
  exact (not_le_of_gt hN) (by linarith [hle])

lemma weighted_telescope_not_summable :
    ¬ Summable (fun k : ℕ => (k : ℝ) * telescopeMass k) := by
  intro hw
  have hws : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * telescopeMass (k + 1)) :=
    (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) * telescopeMass k) 1).mpr hw
  have hg : Summable (fun k : ℕ => 1 / (2 * ((k : ℝ) + 3))) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hws
    norm_num only [telescopeMass, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    nlinarith
  have hg2 := hg.mul_left 2
  have hg' : Summable (fun k : ℕ => 1 / ((k : ℝ) + 3)) := hg2.congr fun k => by
    field_simp
  have hgshift : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) + 2 : ℝ)) := by
    apply hg'.congr
    intro k
    congr 1
    push_cast
    ring
  exact harmonic_not_summable ((summable_nat_add_iff
    (f := fun k : ℕ => 1 / (k + 2 : ℝ)) 1).mp hgshift)

/-- The explicit probability point-mass law with infinite offspring mean. -/
def infiniteCountLaw : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal (telescopeMass k) • Measure.dirac k

lemma infiniteCountLaw_probability : IsProbabilityMeasure infiniteCountLaw := by
  refine ⟨?_⟩
  simpa [infiniteCountLaw] using tsum_ofReal_telescopeMass

local instance infiniteCountLawInst : IsProbabilityMeasure infiniteCountLaw :=
  infiniteCountLaw_probability

lemma infiniteCountLaw_singleton (k : ℕ) :
    infiniteCountLaw {k} = ENNReal.ofReal (telescopeMass k) := by
  classical
  simp only [infiniteCountLaw, Measure.sum_apply _ (measurableSet_singleton k),
    Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton k),
    Set.indicator_singleton, Pi.single_apply, Pi.one_apply, smul_eq_mul]
  let f : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (telescopeMass i) *
    if i = k then 1 else 0
  change (∑' i, f i) = ENNReal.ofReal (telescopeMass k)
  calc
    _ = f k := tsum_eq_single k (fun j hj => by simp [f, hj])
    _ = _ := by simp [f]

lemma offspringMean_infiniteCountLaw : offspringMean infiniteCountLaw = ⊤ := by
  rw [offspringMean, lintegral_countable']
  simp_rw [infiniteCountLaw_singleton]
  have hterm (k : ℕ) : (k : ℝ≥0∞) * ENNReal.ofReal (telescopeMass k) =
      ENNReal.ofReal ((k : ℝ) * telescopeMass k) := by
    rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
  simp_rw [hterm]
  by_contra hfin
  have hsnn : Summable (fun k : ℕ => ((k : ℝ) * telescopeMass k).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hfin
  have hs : Summable (fun k : ℕ => (k : ℝ) * telescopeMass k) := by
    have hc := NNReal.summable_coe.mpr hsnn
    have hcoe (k : ℕ) : (((k : ℝ) * telescopeMass k).toNNReal : ℝ) =
        (k : ℝ) * telescopeMass k :=
      (Real.coe_toNNReal' _).trans (max_eq_left
        (mul_nonneg (Nat.cast_nonneg _) (telescopeMass_nonneg _)))
    simpa only [hcoe] using hc
  exact weighted_telescope_not_summable hs

/-- The reproduction law with the explicit infinite-mean count law and zero displacements. -/
def infiniteLaw : Measure Reproduction :=
  infiniteCountLaw.map (fun k => ofActive k (fun _ => 0))

local instance infiniteLawInst : IsProbabilityMeasure infiniteLaw := by
  unfold infiniteLaw
  infer_instance

lemma infiniteLaw_count : infiniteLaw.map Prod.fst = infiniteCountLaw := by
  rw [infiniteLaw, Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

lemma offspringMean_infiniteLaw : offspringMean (infiniteLaw.map Prod.fst) = ⊤ := by
  rw [infiniteLaw_count, offspringMean_infiniteCountLaw]

example : normalizedIntensity infiniteLaw = 0 := by
  simp [normalizedIntensity, intensity_univ, offspringMean_infiniteLaw]

example : ¬ IsProbabilityMeasure (normalizedIntensity infiniteLaw) := by
  intro h
  let _ := h
  have hu := measure_univ (μ := normalizedIntensity infiniteLaw)
  have hn : normalizedIntensity infiniteLaw = 0 := by
    simp [normalizedIntensity, intensity_univ, offspringMean_infiniteLaw]
  have hz : (0 : ℝ≥0∞) = 1 := by
    rw [hn] at hu
    calc
      0 = (0 : Measure ℝ) Set.univ := by simp
      _ = 1 := hu
  exact zero_ne_one hz

example : pathIntensity infiniteLaw 1 Set.univ = ⊤ := by
  rw [pathIntensity_univ, intensity_univ, offspringMean_infiniteLaw, pow_one]

end BGWTest.BRWBasicNarrow
