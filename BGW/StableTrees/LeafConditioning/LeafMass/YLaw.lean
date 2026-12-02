/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.StableTrees.LeafConditioning.LeafMass.Defs
public import BGW.StableTrees.LeafConditioning.StableAnalysis.EtaTransfer
import BGW.StableTrees.Scalar.AbstractLocalLimit

/-!
# The conditioned excess law and its local limit theorem

Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafMass/YLaw.lean`.

The stable index is transferred by the exact tail and truncated-moment identities.
Finite variance uses the general integer-law CLT and two distinct positive offspring
atoms. The lattice LLT is proved by affine rescaling of the convolution powers;
the rescaled norming is `a / d`, which accounts for the lattice factor `d`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafMass.YLaw

open MeasureTheory ProbabilityTheory Filter BGW BGW.StableTrees
open BGW.StableTrees.Attraction BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning.StableAnalysis
open BGW.StableTrees.Scalar.AbstractLaw
open scoped ENNReal Topology

/-- Integrability survives conditioning on positive offspring and translation. -/
theorem integrable_etaLaw {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) :
    Integrable (fun z : ℤ => (z : ℝ)) (etaLaw μ) := by
  have hμ : Integrable ((fun z : ℤ => (z : ℝ)) ∘
      (fun k : ℕ => (k : ℤ) - 1)) μ.toMeasure := by
    have hf : Integrable (fun k : ℕ => (k : ℝ) - 1) μ.toMeasure :=
      (integrable_offspring hc).sub (integrable_const 1)
    simpa only [Function.comp_def, Int.cast_sub, Int.cast_natCast, Int.cast_one] using hf
  rw [etaLaw, integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable, ProbabilityTheory.cond]
  exact (integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (EtaTransfer.offspring_pos_ne_zero hc hne))).2
    (hμ.mono_measure Measure.restrict_le_self)

/-- The atom corresponding to a positive offspring count. -/
theorem etaLaw_real_singleton_of_nat (μ : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (etaLaw μ).real {((k : ℤ) - 1)} = (μ k).toReal / (1 - (μ 0).toReal) := by
  have hs : Set.Ici 1 ∩ (fun j : ℕ => (j : ℤ) - 1) ⁻¹' {((k : ℤ) - 1)} = {k} := by
    ext j
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hj⟩; omega
    · rintro rfl; exact ⟨hk, rfl⟩
  rw [measureReal_def, EtaTransfer.etaLaw_apply, hs, ENNReal.toReal_mul,
    ENNReal.toReal_inv, EtaTransfer.offspring_pos_real,
    PMF.toMeasure_apply_singleton μ k (measurableSet_singleton k), inv_mul_eq_div]

/-- Every positive offspring atom remains a nonzero atom after conditioning. -/
theorem etaLaw_atom_ne_zero {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) (hμ : μ k ≠ 0) : etaLaw μ {((k : ℤ) - 1)} ≠ 0 := by
  have hp : 0 < (etaLaw μ).real {((k : ℤ) - 1)} := by
    rw [etaLaw_real_singleton_of_nat μ hk]
    exact div_pos (ENNReal.toReal_pos hμ (μ.apply_ne_top k))
      (EtaTransfer.one_sub_apply_zero_pos hc hne)
  intro hz
  simp [measureReal_def, hz] at hp

/-- Affine maps of integer increments commute with convolution powers, with the
translation multiplied by the number of increments. -/
theorem intWalk_map_affine (ρ : Measure ℤ) [IsProbabilityMeasure ρ] (d r : ℤ) (n : ℕ) :
    intWalk (ρ.map (fun z => d * z + r)) n =
      (intWalk ρ n).map (fun z => d * z + n * r) := by
  induction n with
  | zero => simp [intWalk]
  | succ n ih =>
    rw [intWalk, ih]
    simp only [intWalk]
    unfold Measure.conv
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, Nat.cast_add, Nat.cast_one]
    ring

/-- A point has nonzero `etaLaw` mass precisely when it comes from positive offspring. -/
theorem etaLaw_support {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1) (z : ℤ) :
    etaLaw μ {z} ≠ 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ μ k ≠ 0 ∧ z = (k : ℤ) - 1 := by
  have := EtaTransfer.isProbabilityMeasure_etaLaw hc hne
  constructor
  · intro hz
    have hnonneg : 0 ≤ z := by
      by_contra h
      exact hz (measure_mono_null (by simpa using (show z < 0 from lt_of_not_ge h))
        (EtaTransfer.etaLaw_lt_zero μ))
    let k := z.toNat + 1
    have hk : z = (k : ℤ) - 1 := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, hk⟩
    intro hμ
    have hreal : (etaLaw μ).real {z} = 0 := by
      rw [hk, etaLaw_real_singleton_of_nat μ (by omega), hμ]; simp
    exact hz ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hreal)
  · rintro ⟨k, hk, hμ, rfl⟩
    exact etaLaw_atom_ne_zero hc hne hk hμ

/-- Lattice support of `etaLaw` is exactly lattice support of positive offspring,
with residue translated by one. -/
theorem etaLaw_ae_dvd_iff {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (d : ℕ) (r : ℤ) :
    (∀ᵐ z ∂etaLaw μ, (d : ℤ) ∣ z - r) ↔
      ∀ k : ℕ, μ k ≠ 0 → k ≠ 0 → (d : ℤ) ∣ (k : ℤ) - (r + 1) := by
  rw [ae_iff_of_countable]
  constructor
  · intro h k hk hk0
    simpa only [sub_sub, add_comm r 1] using
      h _ (etaLaw_atom_ne_zero hc hne (by omega) hk)
  · intro h z hz
    obtain ⟨k, hk, hμ, rfl⟩ := (etaLaw_support hc hne z).1 hz
    simpa only [sub_sub, add_comm r 1] using h k hμ (by omega)

/-- A lattice-supported law is the affine image of its integer rescaling. -/
theorem map_rescale_affine (ν : Measure ℤ) (d : ℕ) (r : ℤ)
    (hsupp : ∀ᵐ z ∂ν, (d : ℤ) ∣ z - r) :
    (ν.map (fun z => (z - r) / (d : ℤ))).map (fun z => (d : ℤ) * z + r) = ν := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    _ = ν.map id := Measure.map_congr (hsupp.mono fun z hz => by
      dsimp only [Function.comp_def, id_eq]
      rw [Int.mul_ediv_cancel' hz]
      ring)
    _ = ν := Measure.map_id

/-- Centering and scaling compensate exactly for an affine change of increments. -/
theorem isStableAttracted_of_affine {ρ : Measure ℤ} [IsProbabilityMeasure ρ]
    {d : ℕ} (hd : 0 < d) (r : ℤ) {θ m : ℝ} {a : ℕ → ℝ}
    (h : IsStableAttracted (ρ.map (fun z => (d : ℤ) * z + r)) θ m a) :
    IsStableAttracted ρ θ ((m - r) / d) (fun n => a n / d) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨h.alpha_mem, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := h.pos
    exact ⟨N, fun n hn => div_pos (hN n hn) hdR⟩
  · obtain ⟨X, hX, hLap, hlim⟩ := h.converges
    refine ⟨X, hX, hLap, fun f => ?_⟩
    apply (hlim f).congr
    intro n
    rw [intWalk_map_affine, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 2
    funext z
    dsimp only [Function.comp_def]
    push_cast
    field_simp
    ring

/-- The mean of an affine image. -/
theorem mean_map_affine (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ρ) (d r : ℤ) :
    mean (ρ.map (fun z => d * z + r)) = (d : ℝ) * mean ρ + r := by
  rw [mean, integral_map (by fun_prop) (by fun_prop)]
  simp only [Int.cast_add, Int.cast_mul]
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul]
  simp [mean]

/-- The abstract lattice LLT, stated for an affine image of a span-one law. -/
theorem llt_lattice_affine (ρ : Measure ℤ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ρ) (hnl : ¬ IsLatticeLaw ρ)
    {d : ℕ} (hd : 0 < d) (r : ℤ) {θ : ℝ} {a : ℕ → ℝ}
    (hmono : Monotone a)
    (h : IsStableAttracted (ρ.map (fun z => (d : ℤ) * z + r)) θ
      (mean (ρ.map (fun z => (d : ℤ) * z + r))) a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      |a n * intWalkProb (ρ.map (fun z => (d : ℤ) * z + r)) n k -
        (if (d : ℤ) ∣ k - n * r then (d : ℝ) * Scalar.stableDensity θ
          (((k : ℝ) - n * mean (ρ.map (fun z => (d : ℤ) * z + r))) / a n)
        else 0)| ≤ ε := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmean := mean_map_affine ρ hint (d : ℤ) r
  have h' := isStableAttracted_of_affine hd r h
  rw [hmean] at h'
  have hm : (((d : ℤ) : ℝ) * mean ρ + r - r) / d = mean ρ := by
    push_cast; field_simp; ring
  rw [hm] at h'
  obtain ⟨N, hN⟩ := BGW.StableTrees.Scalar.AbstractLaw.llt_abstract ρ hint hnl
    (fun i j hij => div_le_div_of_nonneg_right (hmono hij) hdR.le) h'
    (div_pos hε hdR)
  refine ⟨N, fun n hn k => ?_⟩
  rw [intWalkProb, intWalk_map_affine, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  by_cases hk : (d : ℤ) ∣ k - n * r
  · rw [ite_eq_left hk]
    let j : ℤ := (k - n * r) / d
    have hj : (d : ℤ) * j + n * r = k := by
      dsimp [j]; rw [Int.mul_ediv_cancel' hk]; ring
    have hpre : (fun z : ℤ => (d : ℤ) * z + n * r) ⁻¹' {k} = {j} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hz
        exact mul_left_cancel₀ hdZ (by linear_combination hz - hj)
      · rintro rfl; exact hj
    rw [hpre]
    have harg : ((j : ℝ) - n * mean ρ) / (a n / d) =
        ((k : ℝ) - n * mean (ρ.map (fun z => (d : ℤ) * z + r))) / a n := by
      rw [hmean]
      have hjR := congrArg (fun z : ℤ => (z : ℝ)) hj
      push_cast at hjR ⊢
      rw [div_div_eq_mul_div]
      congr 1
      nlinarith [hjR]
    have hb := mul_le_mul_of_nonneg_left (hN n hn j) hdR.le
    rw [harg, ← abs_of_pos hdR, ← abs_mul] at hb
    simp only [abs_of_pos hdR] at hb
    simp only [intWalkProb, measureReal_def] at hb
    convert hb using 1 <;> field_simp [hdR.ne']
  · rw [ite_eq_right hk]
    have hpre : (fun z : ℤ => (d : ℤ) * z + n * r) ⁻¹' {k} = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hk
      exact ⟨z, by linear_combination -hz⟩
    simp [hpre, hε.le]

/-- Uniform lattice LLT at the maximal span, obtained by integer affine rescaling. -/
theorem llt_lattice_abstract (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν)
    {d : ℕ} (hspan : HasSpan ν d) (r : ℤ)
    (hsupp : ∀ᵐ z ∂ν, (d : ℤ) ∣ z - r)
    {θ : ℝ} {a : ℕ → ℝ} (hmono : Monotone a)
    (h : IsStableAttracted ν θ (mean ν) a) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℤ,
      |a n * intWalkProb ν n k -
        (if (d : ℤ) ∣ k - n * r then (d : ℝ) * Scalar.stableDensity θ
          (((k : ℝ) - n * mean ν) / a n) else 0)| ≤ ε := by
  let ρ := ν.map (fun z => (z - r) / (d : ℤ))
  have heq : ρ.map (fun z => (d : ℤ) * z + r) = ν := map_rescale_affine ν d r hsupp
  have hd : 0 < (d : ℝ) := by exact_mod_cast hspan.1
  have hintρ : Integrable (fun z : ℤ => (z : ℝ)) ρ := by
    have hc : Integrable (fun z : ℤ => (((d : ℤ) * z + r : ℤ) : ℝ)) ρ := by
      exact ((integrable_map_measure (by fun_prop) (by fun_prop)).1 (heq ▸ hint))
    have hc' : Integrable (fun z : ℤ => (d : ℝ) * z + r) ρ := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
    convert (hc'.sub (integrable_const (r : ℝ))).div_const (d : ℝ) using 1
    funext z
    dsimp only [Pi.sub_apply]
    field_simp
    ring
  have hnl : ¬ IsLatticeLaw ρ := by
    rintro ⟨s, e, he, hres⟩
    have hde : d * e ∣ d := hspan.2.2 (d * e) ⟨(d : ℤ) * s + r, by
      rw [← heq, ae_map_iff (by fun_prop) MeasurableSet.of_discrete]
      filter_upwards [hres] with z hz
      have hh := mul_dvd_mul_left (d : ℤ) hz
      convert hh using 1 <;> push_cast <;> ring⟩
    have hle := Nat.le_of_dvd hspan.1 hde
    nlinarith [hspan.1]
  have hh := llt_lattice_affine ρ hintρ hnl hspan.1 r hmono (heq.symm ▸ h) hε
  simpa only [heq] using hh

end BGW.StableTrees.LeafConditioning.LeafMass.YLaw
