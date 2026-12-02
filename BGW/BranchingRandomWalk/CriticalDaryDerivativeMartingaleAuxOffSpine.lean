/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxDensity
import Mathlib.Probability.Independence.Integration

/-!
# Independent subtrees and the second moment of the killed generation sums

Conditioning on the original root litter, the `d` child subtrees are independent original
fields. The mixed terms of the squared killed sum are then bounded by the squared mean weights at
the child gaps, which gives a one-step recursion for the second moments.

The `d` child subtrees form a `Measure.pi` over `Fin d`. The documented declarations are used by
`CriticalDaryDerivativeMartingaleAuxBarrierLimit`; `gapSumReal` stays public because the exposed
body of `gapSum` refers to it.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal BGW.BranchingRandomWalk

namespace BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux

open BGW.LocallyFinite

set_option hygiene false in
local notation "𝓛" => sharedShiftCriticalDaryLaw d hd

set_option hygiene false in
local notation "μ" => fieldLaw (sharedShiftCriticalDaryLaw d hd)

set_option hygiene false in
local notation "ρ" => sharedShiftCriticalTilt d

/-- The mean killed weight `R(x) exp (-ρ x)` at a positive gap `x` below the barrier, and zero
at nonpositive gaps. -/
def gapWeight (d : ℕ) (x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (barrierRenewal d x * Real.exp (-ρ * x)) else 0

private theorem measurable_gapWeight (d : ℕ) : Measurable (gapWeight d) := by
  unfold gapWeight barrierRenewal
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

/-- The mean killed weight is finite. -/
theorem gapWeight_ne_top (d : ℕ) (x : ℝ) : gapWeight d x ≠ ⊤ := by
  unfold gapWeight
  split <;> simp

/-- The killed generation sums measured from the barrier `a`, in real form. -/
def gapSumReal (d : ℕ) (n : ℕ) (a : ℝ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n,
    if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
      barrierRenewal d (a - position 0 ω u) * Real.exp (-ρ * (a - position 0 ω u))
    else 0

/-- The killed generation sums measured from the barrier `a`. -/
def gapSum (d : ℕ) (n : ℕ) (a : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ENNReal.ofReal (gapSumReal d n a ω)

private theorem gapSumReal_nonneg {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (a : ℝ)
    (ω : ReproductionField) : 0 ≤ gapSumReal d n a ω := by
  apply Finset.sum_nonneg
  intro u _
  split
  · rename_i h
    have hx : 0 < a - position 0 ω u := by
      simpa using sub_pos.mpr (h u.length le_rfl)
    exact mul_nonneg (barrierRenewal_pos hd hx.le).le (Real.exp_pos _).le
  · rfl

/-- Nothing survives a nonpositive barrier. -/
theorem gapSum_of_nonpos {d : ℕ} {a : ℝ} (ha : a ≤ 0) (n : ℕ) (ω : ReproductionField) :
    gapSum d n a ω = 0 := by
  unfold gapSum gapSumReal
  rw [Finset.sum_eq_zero]
  · simp
  · intro u _
    have h : ¬ ∀ k ≤ u.length, position 0 ω (u.take k) < a := fun h =>
      (not_lt_of_ge ha) (by simpa using h 0 (Nat.zero_le _))
    rw [ite_eq_right h]

/-- At generation zero the killed sum is the mean killed weight. -/
theorem gapSum_zero (d : ℕ) (a : ℝ) (ω : ReproductionField) :
    gapSum d 0 a ω = gapWeight d a := by
  simp [gapSum, gapSumReal, gapWeight, generation, apply_ite ENNReal.ofReal]

private theorem gapSumReal_eq_scaled (d : ℕ) (n : ℕ) (a : ℝ) (ω : ReproductionField) :
    gapSumReal d n a ω = Real.exp (-ρ * a) * upperTruncated d a n ω := by
  unfold gapSumReal upperTruncated
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split
  · rw [show -ρ * (a - position 0 ω u) = -ρ * a + ρ * position 0 ω u by ring, Real.exp_add]
    ring
  · rw [mul_zero]

/-- At a positive barrier the killed sum is the mean killed weight times the upper density. -/
theorem gapSum_eq_density {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (ω : ReproductionField) : gapSum d n a ω = gapWeight d a * upperDensity d a n ω := by
  have hR := barrierRenewal_pos hd ha.le
  unfold gapSum
  rw [gapSumReal_eq_scaled, upperDensity, gapWeight, ite_eq_left ha,
    ← ENNReal.ofReal_mul (mul_nonneg hR.le (Real.exp_pos _).le)]
  congr 1
  field_simp [hR.ne']

private theorem measurable_gapSum {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => gapSum d n p.1 p.2) := by
  classical
  let W (u : Address) (p : ℝ × ReproductionField) :=
    if u ∈ generation (tree p.2) n ∧
        ∀ k ≤ u.length, position 0 p.2 (u.take k) < p.1 then
      ENNReal.ofReal (barrierRenewal d (p.1 - position 0 p.2 u) *
        Real.exp (-ρ * (p.1 - position 0 p.2 u)))
    else 0
  have hW (u : Address) : Measurable (W u) := by
    apply Measurable.ite
    · have hgen : MeasurableSet {p : ℝ × ReproductionField | u ∈ generation (tree p.2) n} :=
        (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
          ((measurable_generation n).comp (measurable_tree.comp measurable_snd))
      exact hgen.inter (measurableSet_below u)
    · have hgap : Measurable (fun p : ℝ × ReproductionField => p.1 - position 0 p.2 u) :=
        measurable_fst.sub ((measurable_position 0 u).comp measurable_snd)
      unfold barrierRenewal
      exact ((measurable_const.add (measurable_const.mul hgap)).mul
        (Real.measurable_exp.comp (measurable_const.mul hgap))).ennreal_ofReal
    · exact measurable_const
  have hsum : Measurable (fun p : ℝ × ReproductionField => ∑' u : Address, W u p) :=
    Measurable.tsum hW
  convert hsum using 1
  funext p
  unfold gapSum gapSumReal
  rw [tsum_eq_sum (s := generation (tree p.2) n), ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun u hu => ?_
    simp only [W, hu, true_and]
    split_ifs with h
    · rfl
    · exact ENNReal.ofReal_zero
  · intro u _
    split
    · rename_i h
      have hx : 0 < p.1 - position 0 p.2 u := by
        simpa using sub_pos.mpr (h u.length le_rfl)
      exact mul_nonneg (barrierRenewal_pos hd hx.le).le (Real.exp_pos _).le
    · rfl
  · intro u hu
    simp [W, hu]

private theorem measurable_gapSum_at {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (x : ℝ) :
    Measurable (gapSum d n x) :=
  Measurable.of_uncurry_left (f := gapSum d n) (measurable_gapSum hd n)

private theorem lintegral_gapSum {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (a : ℝ) :
    (∫⁻ ω, gapSum d n a ω ∂μ) = gapWeight d a := by
  by_cases ha : 0 < a
  · simp_rw [gapSum_eq_density hd ha]
    rw [lintegral_const_mul _ (measurable_upperDensity hd ha n),
      lintegral_upperDensity hd ha n, mul_one]
  · simp [gapSum_of_nonpos (le_of_not_gt ha), gapWeight, ha]

private theorem gapSum_succ {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (ω : ReproductionField) (hb : (ω []).1 = d) :
    gapSum d (n + 1) a ω =
      ∑ i : Fin d, gapSum d n (a - (ω []).2 i) (subfield ω (i.val + 1)) := by
  have hpos (j : ℕ) (u : Address) : position 0 ω (j :: u) =
      (ω []).2 (j - 1) + position 0 (subfield ω j) u := by
    simp [position_eq_add_sum_increments]
  have htest (j : ℕ) (u : Address) :
      (∀ k ≤ (j :: u).length, position 0 ω ((j :: u).take k) < a) ↔
        ∀ k ≤ u.length, position 0 (subfield ω j) (u.take k) < a - (ω []).2 (j - 1) := by
    constructor
    · intro h k hk
      have h' := h (k + 1) (by simpa using hk)
      rw [List.take_succ_cons, hpos] at h'
      linarith
    · intro h k hk
      cases k with
      | zero => simpa using ha
      | succ k =>
        rw [List.take_succ_cons, hpos]
        have h' := h k (by simpa using hk)
        linarith
  have hsum (j : ℕ) :
      (∑ u ∈ generation (tree (subfield ω j)) n,
        if ∀ k ≤ (j :: u).length, position 0 ω ((j :: u).take k) < a then
          barrierRenewal d (a - position 0 ω (j :: u)) *
            Real.exp (-ρ * (a - position 0 ω (j :: u)))
        else 0) =
      gapSumReal d n (a - (ω []).2 (j - 1)) (subfield ω j) := by
    unfold gapSumReal
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show a - position 0 ω (j :: u) =
      a - (ω []).2 (j - 1) - position 0 (subfield ω j) u by rw [hpos]; ring]
    simp only [htest]
  have hsplit : gapSumReal d (n + 1) a ω =
      ∑ i : Fin d, gapSumReal d n (a - (ω []).2 i) (subfield ω (i.val + 1)) := by
    rw [gapSumReal, sum_succ hb n]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum, Nat.add_sub_cancel]
  unfold gapSum
  rw [hsplit, ENNReal.ofReal_sum_of_nonneg fun i _ => gapSumReal_nonneg hd _ _ _]

private def rootFields (d : ℕ) (ω : ReproductionField) :
    Reproduction × (Fin d → ReproductionField) :=
  (ω [], fun i => subfield ω (i.val + 1))

private theorem measurable_rootFields (d : ℕ) : Measurable (rootFields d) :=
  (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))

private theorem ae_root {d : ℕ} (hd : 2 ≤ d) : ∀ᵐ ω ∂μ, (ω []).1 = d :=
  (ae_count hd).mono fun _ h => h []

private theorem rootFields_law {d : ℕ} (hd : 2 ≤ d) :
    (μ).map (rootFields d) = (𝓛).prod (Measure.pi fun _ : Fin d => μ) := by
  have hroot : (μ).restrict {ω | (ω []).1 = d} = μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_root hd)
  have hL : (𝓛).restrict {r | r.1 = d} = 𝓛 :=
    Measure.restrict_eq_self_of_ae_mem (ae_litter hd)
  unfold rootFields
  simpa only [hroot, hL] using fieldLaw_restrict_root 𝓛 d

private theorem mul_le_sq_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := by gcongr
      _ = y ^ 2 := (sq y).symm
      _ ≤ x ^ 2 + y ^ 2 := le_add_self
  · calc x * y ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 2 + y ^ 2 := le_self_add

/-- Second moment of a sum of functions of independent coordinates: the diagonal keeps the
second moments and each mixed term is bounded by the squared means. -/
private theorem pi_square_bound {k : ℕ} {ν : Measure ReproductionField}
    [IsProbabilityMeasure ν] {f : Fin k → ReproductionField → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {m : Fin k → ℝ≥0∞} (hm : ∀ i, (∫⁻ x, f i x ∂ν) = m i) :
    (∫⁻ p, (∑ i, f i (p i)) ^ 2 ∂Measure.pi fun _ : Fin k => ν) ≤
      ∑ i, ((∫⁻ x, f i x ^ 2 ∂ν) + 2 * k * m i ^ 2) := by
  let P := Measure.pi fun _ : Fin k => ν
  have hev (i : Fin k) :
      MeasurePreserving (fun p : Fin k → ReproductionField => p i) P ν :=
    measurePreserving_eval (fun _ : Fin k => ν) i
  have hfi (i : Fin k) : Measurable (fun p : Fin k → ReproductionField => f i (p i)) :=
    (hf i).comp (measurable_pi_apply i)
  have hind : iIndepFun (fun i (p : Fin k → ReproductionField) => f i (p i)) P :=
    iIndepFun_pi (fun i => (hf i).aemeasurable)
  have hterm (i j : Fin k) :
      (∫⁻ p, f i (p i) * f j (p j) ∂P) ≤
        (if i = j then ∫⁻ x, f i x ^ 2 ∂ν else 0) + (m i ^ 2 + m j ^ 2) := by
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      have h : (∫⁻ p, f i (p i) * f i (p i) ∂P) = ∫⁻ x, f i x ^ 2 ∂ν := by
        simp_rw [← sq]
        exact (hev i).lintegral_comp ((hf i).pow_const 2)
      rw [h]
      exact le_self_add
    · rw [ite_eq_right hij, zero_add,
        lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hfi i).aemeasurable
          (hfi j).aemeasurable (hind.indepFun hij)]
      have h1 : (∫⁻ p, f i (p i) ∂P) = m i := ((hev i).lintegral_comp (hf i)).trans (hm i)
      have h2 : (∫⁻ p, f j (p j) ∂P) = m j := ((hev j).lintegral_comp (hf j)).trans (hm j)
      rw [h1, h2]
      exact mul_le_sq_add_sq _ _
  have hexp : (∫⁻ p, (∑ i, f i (p i)) ^ 2 ∂P) =
      ∑ i, ∑ j, ∫⁻ p, f i (p i) * f j (p j) ∂P := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum]
      intro j _
      exact (hfi i).mul (hfi j)
    · intro i _
      exact Finset.measurable_sum _ fun j _ => (hfi i).mul (hfi j)
  have halg : (∑ i : Fin k, ∑ j : Fin k,
      ((if i = j then ∫⁻ x, f i x ^ 2 ∂ν else 0) + (m i ^ 2 + m j ^ 2))) =
      ∑ i, ((∫⁻ x, f i x ^ 2 ∂ν) + 2 * k * m i ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hexp, ← halg]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

/-- The second moment of the killed sum at barrier `x`. -/
def gapSecondMoment (d : ℕ) (hd : 2 ≤ d) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, gapSum d n x ω ^ 2 ∂μ

private theorem measurable_gapSecondMoment {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Measurable (gapSecondMoment d hd n) :=
  ((measurable_gapSum hd n).pow_const 2).lintegral_prod_right'

/-- One-step recursion for the second moments: independent subtrees keep the second moments of
the children and the mixed terms cost at most `2d` squared mean killed weights. -/
theorem gapSecondMoment_succ {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    gapSecondMoment d hd (n + 1) a ≤
      ∫⁻ z, (gapSecondMoment d hd n (a - z) + 2 * d * gapWeight d (a - z) ^ 2)
        ∂intensity 𝓛 := by
  let H : Reproduction × (Fin d → ReproductionField) → ℝ≥0∞ := fun p =>
    (∑ i : Fin d, gapSum d n (a - p.1.2 i) (p.2 i)) ^ 2
  have hterm (i : Fin d) : Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
      gapSum d n (a - p.1.2 i) (p.2 i)) := by
    have hpair : Measurable (fun p : Reproduction × (Fin d → ReproductionField) =>
        (a - p.1.2 i, p.2 i)) :=
      (measurable_const.sub (((measurable_pi_apply (i : ℕ)).comp measurable_snd).comp
        measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact Measurable.fun_comp (g := fun q : ℝ × ReproductionField => gapSum d n q.1 q.2)
      (f := fun p : Reproduction × (Fin d → ReproductionField) => (a - p.1.2 i, p.2 i))
      (measurable_gapSum hd n) hpair
  have hH : Measurable H :=
    (Finset.measurable_sum (f := fun (i : Fin d)
      (p : Reproduction × (Fin d → ReproductionField)) => gapSum d n (a - p.1.2 i) (p.2 i))
      Finset.univ fun i _ => hterm i).pow_const 2
  let K (z : ℝ) := gapSecondMoment d hd n (a - z) + 2 * d * gapWeight d (a - z) ^ 2
  have hK : Measurable K := by
    have hgap : Measurable (fun z : ℝ => a - z) := measurable_const.sub measurable_id
    exact ((measurable_gapSecondMoment hd n).comp hgap).add
      (measurable_const.mul (((measurable_gapWeight d).comp hgap).pow_const _))
  calc
    gapSecondMoment d hd (n + 1) a = ∫⁻ ω, H (rootFields d ω) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_root hd] with ω hω
      exact congrArg (· ^ (2 : ℕ)) (gapSum_succ hd ha n ω hω)
    _ = ∫⁻ p, H p ∂((μ).map (rootFields d)) :=
      (lintegral_map hH (measurable_rootFields d)).symm
    _ = ∫⁻ r, (∫⁻ fs, H (r, fs) ∂Measure.pi fun _ : Fin d => μ) ∂𝓛 := by
      rw [rootFields_law hd, lintegral_prod _ hH.aemeasurable]
    _ ≤ ∫⁻ r, ∑ i : Fin r.1, K (r.2 i) ∂𝓛 := by
      apply lintegral_mono_ae
      filter_upwards [ae_litter hd] with r hr
      have hr' : (∑ i : Fin r.1, K (r.2 i)) = ∑ i : Fin d, K (r.2 i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => K (r.2 i)) r.1,
          Fin.sum_univ_eq_sum_range (fun i => K (r.2 i)) d, hr]
      rw [hr']
      exact pi_square_bound (f := fun i => gapSum d n (a - r.2 i))
        (m := fun i => gapWeight d (a - r.2 i))
        (fun i => measurable_gapSum_at hd n (a - r.2 i)) (fun i => lintegral_gapSum hd n _)
    _ = _ := (lintegral_intensity 𝓛 hK).symm

end BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAux
