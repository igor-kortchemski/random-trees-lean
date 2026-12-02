/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxMartingale
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import BGW.BranchingRandomWalk.SubcriticalProgenyEstimatesAuxTree

/-!
# Moments of additive generation martingales

Implementation helpers for the Liu tail of the subcritical deterministic d-ary shared-shift
branching random walk. With deterministic litters of size `d`, unit exponential intensity at the
tilt `r` and exponential intensity below one at `q r`, `q > 1`, the `q`th moments of the additive
generation sums are bounded uniformly in the generation. The proof singles out the largest root
summand, `(Σ z)^q ≤ Σ z^q + q d^{q-1} Σ_{i ≠ j} z_i^{q-1} z_j`, factors the cross terms by the
independence of the root subfields, and closes a contracting recursion. By Fatou the limit has a
finite `q`th moment, and truncation gives uniform integrability, hence unit mean.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-! ## Elementary inequalities -/

private theorem rpow_sum_le_aux {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (z : Fin d → ℝ)
    (hz : ∀ i, 0 ≤ z i) :
    (∑ i, z i) ^ q ≤ ∑ i, z i ^ q +
      q * (d : ℝ) ^ (q - 1) * ∑ i, ∑ j ∈ Finset.univ.erase i, z i ^ (q - 1) * z j := by
  have hq0 : q ≠ 0 := by linarith
  have hq0' : 0 ≤ q := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Real.zero_rpow hq0]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ z ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hM0 : 0 ≤ z i₀ := hz i₀
  have hsplit : ∑ i, z i = z i₀ + ∑ j ∈ Finset.univ.erase i₀, z j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
  have hrest0 : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, z j := Finset.sum_nonneg fun j _ => hz j
  have hS0 : 0 ≤ ∑ i, z i := Finset.sum_nonneg fun i _ => hz i
  have hSM : z i₀ ≤ ∑ i, z i := by linarith
  have hdiff : 0 ≤ ∑ i, z i - z i₀ := by linarith
  have hSd : ∑ i, z i ≤ (d : ℝ) * z i₀ := by
    calc ∑ i, z i ≤ ∑ _i : Fin d, z i₀ :=
          Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ _)
      _ = (d : ℝ) * z i₀ := by simp
  have hbern : (∑ i, z i) ^ q ≤ z i₀ ^ q + q * (∑ i, z i) ^ (q - 1) * (∑ i, z i - z i₀) := by
    rcases eq_or_lt_of_le hS0 with hS | hSpos
    · have hM : z i₀ = 0 := le_antisymm (hS ▸ hSM) hM0
      rw [← hS, hM, Real.zero_rpow hq0]
      simp
    · have hSne : ∑ i, z i ≠ 0 := hSpos.ne'
      have hs : -1 ≤ z i₀ / ∑ i, z i - 1 := by
        have := div_nonneg hM0 hSpos.le
        linarith
      have hb := one_add_mul_self_le_rpow_one_add hs hq
      have e0 : 1 + (z i₀ / ∑ i, z i - 1) = z i₀ / ∑ i, z i := by ring
      rw [e0, Real.div_rpow hM0 hSpos.le] at hb
      have hSq : 0 < (∑ i, z i) ^ q := Real.rpow_pos_of_pos hSpos q
      have h2 := mul_le_mul_of_nonneg_left hb hSq.le
      rw [mul_div_cancel₀ _ hSq.ne'] at h2
      have e1 : (∑ i, z i) ^ q * (1 + q * (z i₀ / ∑ i, z i - 1)) =
          (∑ i, z i) ^ q + q * (∑ i, z i) ^ (q - 1) * (z i₀ - ∑ i, z i) := by
        rw [Real.rpow_sub_one hSne]
        field_simp
      rw [e1] at h2
      linarith
  have hpow : (∑ i, z i) ^ (q - 1) ≤ (d : ℝ) ^ (q - 1) * z i₀ ^ (q - 1) := by
    rw [← Real.mul_rpow (Nat.cast_nonneg d) hM0]
    exact Real.rpow_le_rpow hS0 hSd (by linarith)
  have hcross : z i₀ ^ (q - 1) * (∑ i, z i - z i₀) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, z i ^ (q - 1) * z j := by
    rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.univ.erase i, z i ^ (q - 1) * z j)
      (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (hz i) _) (hz j))
      (Finset.mem_univ i₀)
  have hMq : z i₀ ^ q ≤ ∑ i, z i ^ q :=
    Finset.single_le_sum (f := fun i => z i ^ q) (fun i _ => Real.rpow_nonneg (hz i) _)
      (Finset.mem_univ i₀)
  have hd1 : 0 ≤ (d : ℝ) ^ (q - 1) := Real.rpow_nonneg (Nat.cast_nonneg d) _
  have hqd : 0 ≤ q * (d : ℝ) ^ (q - 1) := mul_nonneg hq0' hd1
  calc (∑ i, z i) ^ q ≤ z i₀ ^ q + q * (∑ i, z i) ^ (q - 1) * (∑ i, z i - z i₀) := hbern
    _ ≤ z i₀ ^ q + q * ((d : ℝ) ^ (q - 1) * z i₀ ^ (q - 1)) * (∑ i, z i - z i₀) := by
        gcongr
    _ = z i₀ ^ q + q * (d : ℝ) ^ (q - 1) * (z i₀ ^ (q - 1) * (∑ i, z i - z i₀)) := by ring
    _ ≤ ∑ i, z i ^ q +
        q * (d : ℝ) ^ (q - 1) * ∑ i, ∑ j ∈ Finset.univ.erase i, z i ^ (q - 1) * z j := by
        gcongr

private theorem ofReal_rpow_sum_mul_le {d : ℕ} {q : ℝ} (hq : 1 ≤ q) (c y : Fin d → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hy : ∀ i, 0 ≤ y i) :
    ENNReal.ofReal ((∑ i, c i * y i) ^ q) ≤
      ∑ i, ENNReal.ofReal (c i ^ q) * ENNReal.ofReal (y i ^ q) +
        ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) * ∑ i, ∑ j ∈ Finset.univ.erase i,
          ENNReal.ofReal (c i ^ (q - 1) * c j) *
            (ENNReal.ofReal (y i ^ (q - 1)) * ENNReal.ofReal (y j)) := by
  have h := rpow_sum_le_aux hq (fun i => c i * y i) (fun i => mul_nonneg (hc i) (hy i))
  have e1 : ∀ i, (c i * y i) ^ q = c i ^ q * y i ^ q := fun i => Real.mul_rpow (hc i) (hy i)
  have e2 : ∀ i j, (c i * y i) ^ (q - 1) * (c j * y j) =
      (c i ^ (q - 1) * c j) * (y i ^ (q - 1) * y j) := fun i j => by
    rw [Real.mul_rpow (hc i) (hy i)]
    ring
  simp only [e1, e2] at h
  have hq0 : 0 ≤ q * (d : ℝ) ^ (q - 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have hn1 : ∀ i, 0 ≤ c i ^ q * y i ^ q := fun i =>
    mul_nonneg (Real.rpow_nonneg (hc i) _) (Real.rpow_nonneg (hy i) _)
  have hn2 : ∀ i j, 0 ≤ (c i ^ (q - 1) * c j) * (y i ^ (q - 1) * y j) := fun i j =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hc i) _) (hc j))
      (mul_nonneg (Real.rpow_nonneg (hy i) _) (hy j))
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => hn1 i)
      (mul_nonneg hq0 (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hn2 i j)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hn1 i), ENNReal.ofReal_mul hq0,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hn2 i j)]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hc i) _)]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn2 i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (hc i) _) (hc j)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hy i) _)]

private theorem rpow_sub_one_le {q ε x : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) (hx : 0 ≤ x) :
    x ^ (q - 1) ≤ ε * x ^ q + ε ^ (1 - q) := by
  rcases le_or_gt x (1 / ε) with h | h
  · have h1 : x ^ (q - 1) ≤ (1 / ε) ^ (q - 1) := Real.rpow_le_rpow hx h (by linarith)
    have e : (1 / ε) ^ (q - 1) = ε ^ (1 - q) := by
      rw [one_div, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, neg_sub]
    have h2 : 0 ≤ ε * x ^ q := mul_nonneg hε.le (Real.rpow_nonneg hx _)
    linarith
  · have hxpos : 0 < x := lt_of_le_of_lt (by positivity) h
    have h1 : x ^ (q - 1) = x ^ q / x := Real.rpow_sub_one hxpos.ne' q
    have h2 : 1 / x < ε := by
      rw [div_lt_iff₀ hxpos, mul_comm]
      rwa [div_lt_iff₀ hε] at h
    have h3 : x ^ q / x ≤ ε * x ^ q :=
      calc x ^ q / x = x ^ q * (1 / x) := div_eq_mul_one_div _ _
        _ ≤ x ^ q * ε := mul_le_mul_of_nonneg_left h2.le (Real.rpow_nonneg hx _)
        _ = ε * x ^ q := mul_comm _ _
    have h4 : 0 ≤ ε ^ (1 - q) := Real.rpow_nonneg hε.le _
    linarith

private theorem le_min_add_rpow_div {q K x : ℝ} (hq : 1 ≤ q) (hK : 0 < K) (hx : 0 ≤ x) :
    x ≤ min x K + x ^ q / K ^ (q - 1) := by
  rcases le_or_gt x K with h | h
  · rw [min_eq_left h]
    have := div_nonneg (Real.rpow_nonneg hx q) (Real.rpow_nonneg hK.le (q - 1))
    linarith
  · rw [min_eq_right h.le]
    have hxpos : 0 < x := hK.trans h
    have h1 : x ≤ x ^ q / K ^ (q - 1) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hK _)]
      have e : x ^ q = x * x ^ (q - 1) := by
        rw [Real.rpow_sub_one hxpos.ne']
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le h.le (by linarith)) hxpos.le
    linarith

/-! ## Splitting the field at the root -/

-- Copied from the private `SubcriticalProgenyEstimatesAux.ae_forall_count_eq`.
private theorem ae_forall_count_eq' (L : Measure Reproduction) [IsProbabilityMeasure L] (d : ℕ)
    (hL : L.map Prod.fst = Measure.dirac d) :
    ∀ᵐ ω ∂fieldLaw L, ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw L).map (fun ω => ω u) = L := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw L).map (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, hL]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

-- Copied from the private `SubcriticalProgenyEstimatesAux.ae_root_count`.
private theorem ae_root_count' {L : Measure Reproduction} {d : ℕ}
    (hL : L.map Prod.fst = Measure.dirac d) : ∀ᵐ r ∂L, r.1 = d := by
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff measurable_fst.aemeasurable hs, hL, ae_dirac_iff hs]

-- Copied from the private `SubcriticalProgenyEstimatesAux.lintegral_splitField`.
private theorem lintegral_splitField' {L : Measure Reproduction} [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d)
    {F : Reproduction × (Fin d → ReproductionField) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, F (ω [], fun i : Fin d => subfield ω (i.val + 1)) ∂fieldLaw L) =
      ∫⁻ r, ∫⁻ f, F (r, f) ∂(Measure.pi fun _ : Fin d => fieldLaw L) ∂L := by
  have hP : (fieldLaw L).restrict {ω | (ω []).1 = d} = fieldLaw L :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_forall_count_eq' L d hL).mono fun ω hω => hω [])
  have hL' : L.restrict {r | r.1 = d} = L := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ r ∂L, r.1 = d
    exact ae_root_count' hL
  have hsplit : Measurable (fun ω : ReproductionField =>
      (ω [], fun i : Fin d => subfield ω (i.val + 1))) :=
    (measurable_pi_apply []).prodMk (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hmap := fieldLaw_restrict_root L d
  rw [hP, hL'] at hmap
  rw [← lintegral_map hF hsplit, hmap, lintegral_prod _ hF.aemeasurable]

-- Copied from the private `SubcriticalProgenyEstimatesAux.lintegral_pi_pair`.
private theorem lintegral_pi_pair' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {i j : Fin d} (hij : i ≠ j) {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
      (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := by
  have hmap : (Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) = P.prod P := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_eval_prod hij
  calc
    (∫⁻ p, f (p i) * g (p j) ∂Measure.pi fun _ : Fin d => P) =
        ∫⁻ z, f z.1 * g z.2 ∂(Measure.pi fun _ : Fin d => P).map (fun p => (p i, p j)) := by
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by rw [hmap, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]

private theorem lintegral_root_mul (L : Measure Reproduction) [IsProbabilityMeasure L] {d : ℕ}
    (hL : L.map Prod.fst = Measure.dirac d) {g : Reproduction → ℝ≥0∞} (hg : Measurable g)
    {h : ReproductionField → ℝ≥0∞} (hh : Measurable h) (i : Fin d) :
    ∫⁻ ω, g (ω []) * h (subfield ω (i.val + 1)) ∂fieldLaw L =
      (∫⁻ ρ, g ρ ∂L) * ∫⁻ ω, h ω ∂fieldLaw L := by
  have hF : Measurable fun p : Reproduction × (Fin d → ReproductionField) => g p.1 * h (p.2 i) :=
    (hg.comp measurable_fst).mul (hh.comp ((measurable_pi_apply i).comp measurable_snd))
  rw [lintegral_splitField' hL hF, ← lintegral_mul_const _ hg]
  refine lintegral_congr fun ρ => ?_
  dsimp only
  have hm : Measurable fun f : Fin d → ReproductionField => h (f i) :=
    hh.comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm,
    (measurePreserving_eval (fun _ : Fin d => fieldLaw L) i).lintegral_comp hh]

private theorem lintegral_root_mul_pair (L : Measure Reproduction) [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {g : Reproduction → ℝ≥0∞}
    (hg : Measurable g) {h₁ h₂ : ReproductionField → ℝ≥0∞} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) {i j : Fin d} (hij : i ≠ j) :
    ∫⁻ ω, g (ω []) * (h₁ (subfield ω (i.val + 1)) * h₂ (subfield ω (j.val + 1))) ∂fieldLaw L =
      (∫⁻ ρ, g ρ ∂L) * ((∫⁻ ω, h₁ ω ∂fieldLaw L) * ∫⁻ ω, h₂ ω ∂fieldLaw L) := by
  have hF : Measurable fun p : Reproduction × (Fin d → ReproductionField) =>
      g p.1 * (h₁ (p.2 i) * h₂ (p.2 j)) :=
    (hg.comp measurable_fst).mul ((hh₁.comp ((measurable_pi_apply i).comp measurable_snd)).mul
      (hh₂.comp ((measurable_pi_apply j).comp measurable_snd)))
  rw [lintegral_splitField' hL hF, ← lintegral_mul_const _ hg]
  refine lintegral_congr fun ρ => ?_
  dsimp only
  have hm : Measurable fun f : Fin d → ReproductionField => h₁ (f i) * h₂ (f j) :=
    (hh₁.comp (measurable_pi_apply i)).mul (hh₂.comp (measurable_pi_apply j))
  rw [lintegral_const_mul _ hm, lintegral_pi_pair' (fieldLaw L) hij hh₁ hh₂]

/-! ## Uniform moment bounds -/

private theorem lintegral_rootSum_rpow (L : Measure Reproduction) [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) (r q : ℝ) :
    ∫⁻ ρ, ∑ i : Fin d, ENNReal.ofReal (Real.exp (r * ρ.2 i) ^ q) ∂L =
      exponentialIntensity L (q * r) := by
  have h := SubcriticalProgenyEstimatesAux.lintegral_root_sum hL 0
    (g := fun u => ENNReal.ofReal (Real.exp (q * r * u))) (by fun_prop)
  simp only [zero_add] at h
  rw [exponentialIntensity, ← h]
  refine lintegral_congr fun ρ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_mul]
  congr 2
  ring

private theorem lintegral_rpow_succ_le (L : Measure Reproduction) [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {r q : ℝ} (hq : 1 < q)
    (hm : exponentialIntensity L r = 1) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (additiveMartingale r (n + 1) ω ^ q) ∂fieldLaw L ≤
      exponentialIntensity L (q * r) *
          ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
        ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) * (((d * d : ℕ) : ℝ≥0∞) *
          exponentialIntensity L (q * r)) *
          ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L := by
  set c : Reproduction → ℕ → ℝ := fun ρ i => Real.exp (r * ρ.2 i) with hc
  have hcpos (ρ : Reproduction) (i : ℕ) : 0 < c ρ i := Real.exp_pos _
  have hroot : ∫⁻ ρ, ∑ i : Fin d, ENNReal.ofReal (c ρ i ^ q) ∂L =
      exponentialIntensity L (q * r) := lintegral_rootSum_rpow L hL r q
  have hcm (i : ℕ) : Measurable fun ρ : Reproduction => c ρ i :=
    Real.measurable_exp.comp (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  have hWm (t : ℝ) : Measurable fun ω => ENNReal.ofReal (additiveMartingale r n ω ^ t) :=
    ((measurable_additiveMartingale r n).pow_const t).ennreal_ofReal
  have hW1 : Measurable fun ω => ENNReal.ofReal (additiveMartingale r n ω) :=
    (measurable_additiveMartingale r n).ennreal_ofReal
  have hg1 (i : Fin d) : Measurable fun ρ : Reproduction => ENNReal.ofReal (c ρ i ^ q) :=
    ((hcm i).pow_const q).ennreal_ofReal
  have hg2 (i j : Fin d) : Measurable fun ρ : Reproduction =>
      ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ j) :=
    (((hcm i).pow_const (q - 1)).mul (hcm j)).ennreal_ofReal
  set T1 : Fin d → ReproductionField → ℝ≥0∞ := fun i ω =>
    ENNReal.ofReal (c (ω []) i ^ q) *
      ENNReal.ofReal (additiveMartingale r n (subfield ω (i.val + 1)) ^ q) with hT1
  set T2 : Fin d → Fin d → ReproductionField → ℝ≥0∞ := fun i j ω =>
    ENNReal.ofReal (c (ω []) i ^ (q - 1) * c (ω []) j) *
      (ENNReal.ofReal (additiveMartingale r n (subfield ω (i.val + 1)) ^ (q - 1)) *
        ENNReal.ofReal (additiveMartingale r n (subfield ω (j.val + 1)))) with hT2
  have hT1m (i : Fin d) : Measurable (T1 i) :=
    ((hg1 i).comp (measurable_pi_apply [])).mul
      ((hWm q).comp (measurable_subfield (i.val + 1)))
  have hT2m (i j : Fin d) : Measurable (T2 i j) :=
    ((hg2 i j).comp (measurable_pi_apply [])).mul
      (((hWm (q - 1)).comp (measurable_subfield (i.val + 1))).mul
        (hW1.comp (measurable_subfield (j.val + 1))))
  -- the pointwise bound
  have hpt : ∀ᵐ ω ∂fieldLaw L, ENNReal.ofReal (additiveMartingale r (n + 1) ω ^ q) ≤
      ∑ i : Fin d, T1 i ω + ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) *
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, T2 i j ω := by
    filter_upwards [ae_forall_count_eq' L d hL] with ω h0
    have hW : additiveMartingale r (n + 1) ω =
        ∑ i : Fin d, c (ω []) i * additiveMartingale r n (subfield ω (i.val + 1)) := by
      rw [additiveMartingale_succ, h0 []]
      exact (Fin.sum_univ_eq_sum_range
        (fun j => Real.exp (r * (ω []).2 j) * additiveMartingale r n (subfield ω (j + 1))) d).symm
    rw [hW]
    exact ofReal_rpow_sum_mul_le hq.le _ _ (fun i => (Real.exp_pos _).le)
      (fun i => additiveMartingale_nonneg r n _)
  have hint1 : ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω) ∂fieldLaw L = 1 := by
    rw [lintegral_additiveMartingale L r n, hm, one_pow]
  calc ∫⁻ ω, ENNReal.ofReal (additiveMartingale r (n + 1) ω ^ q) ∂fieldLaw L
      ≤ ∫⁻ ω, (∑ i : Fin d, T1 i ω + ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, T2 i j ω) ∂fieldLaw L := lintegral_mono_ae hpt
    _ = ∑ i : Fin d, ∫⁻ ω, T1 i ω ∂fieldLaw L + ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, ∫⁻ ω, T2 i j ω ∂fieldLaw L := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => hT1m i),
          lintegral_finsetSum _ fun i _ => hT1m i,
          lintegral_const_mul _ (Finset.measurable_sum _ fun i _ =>
            Finset.measurable_sum _ fun j _ => hT2m i j),
          lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hT2m i j]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        exact lintegral_finsetSum _ fun j _ => hT2m i j
    _ = ∑ i : Fin d, (∫⁻ ρ, ENNReal.ofReal (c ρ i ^ q) ∂L) *
            ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
          ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
            (∫⁻ ρ, ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ j) ∂L) *
            ((∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L) *
              ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω) ∂fieldLaw L) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          exact lintegral_root_mul L hL (hg1 i) (hWm q) i
        · congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          exact lintegral_root_mul_pair L hL (hg2 i j) (hWm (q - 1)) hW1
            (Finset.ne_of_mem_erase hj).symm
    _ ≤ exponentialIntensity L (q * r) *
          ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
        ENNReal.ofReal (q * (d : ℝ) ^ (q - 1)) * (((d * d : ℕ) : ℝ≥0∞) *
          exponentialIntensity L (q * r)) *
          ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L := by
        rw [hint1, mul_one, ← Finset.sum_mul, ← lintegral_finsetSum _ fun i _ => hg1 i,
          hroot, mul_assoc]
        gcongr
        simp_rw [← Finset.sum_mul]
        gcongr
        -- each cross coefficient is at most the full `q r` intensity
        have hbd (i j : Fin d) : ∫⁻ ρ, ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ j) ∂L ≤
            exponentialIntensity L (q * r) := by
          rw [← hroot]
          refine lintegral_mono fun ρ => ?_
          have hci := (hcpos ρ i).le
          have hcj := (hcpos ρ j).le
          have hle : c ρ i ^ (q - 1) * c ρ j ≤ c ρ i ^ q + c ρ j ^ q := by
            rcases le_total (c ρ i) (c ρ j) with h | h
            · calc c ρ i ^ (q - 1) * c ρ j ≤ c ρ j ^ (q - 1) * c ρ j :=
                    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hci h (by linarith)) hcj
                _ = c ρ j ^ q := by
                    rw [Real.rpow_sub_one (hcpos ρ j).ne', div_mul_cancel₀ _ (hcpos ρ j).ne']
                _ ≤ c ρ i ^ q + c ρ j ^ q := le_add_of_nonneg_left (Real.rpow_nonneg hci _)
            · calc c ρ i ^ (q - 1) * c ρ j ≤ c ρ i ^ (q - 1) * c ρ i :=
                    mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hci _)
                _ = c ρ i ^ q := by
                    rw [Real.rpow_sub_one (hcpos ρ i).ne', div_mul_cancel₀ _ (hcpos ρ i).ne']
                _ ≤ c ρ i ^ q + c ρ j ^ q := le_add_of_nonneg_right (Real.rpow_nonneg hcj _)
          by_cases hij : i = j
          · subst hij
            calc ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ i) = ENNReal.ofReal (c ρ i ^ q) := by
                  rw [Real.rpow_sub_one (hcpos ρ i).ne', div_mul_cancel₀ _ (hcpos ρ i).ne']
              _ ≤ ∑ k : Fin d, ENNReal.ofReal (c ρ k ^ q) :=
                  Finset.single_le_sum (f := fun k : Fin d =>
                    ENNReal.ofReal (c ρ k ^ q)) (fun _ _ => zero_le)
                    (Finset.mem_univ i)
          · calc ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ j) ≤
                  ENNReal.ofReal (c ρ i ^ q) + ENNReal.ofReal (c ρ j ^ q) := by
                  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hci _) (Real.rpow_nonneg hcj _)]
                  exact ENNReal.ofReal_le_ofReal hle
              _ = ∑ k ∈ {i, j}, ENNReal.ofReal (c ρ k ^ q) := by
                  rw [Finset.sum_pair hij]
              _ ≤ ∑ k : Fin d, ENNReal.ofReal (c ρ k ^ q) :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        calc
          ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i,
              ∫⁻ ρ, ENNReal.ofReal (c ρ i ^ (q - 1) * c ρ j) ∂L
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, exponentialIntensity L (q * r) :=
              Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hbd i j).trans
                (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))
          _ = ((d * d : ℕ) : ℝ≥0∞) * exponentialIntensity L (q * r) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Uniform `q`th moments of the additive generation sums: with deterministic litters, unit
exponential intensity at `r` and exponential intensity below one at `q r`, `q > 1`. -/
theorem exists_lintegral_rpow_additiveMartingale_le (L : Measure Reproduction)
    [IsProbabilityMeasure L] {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {r q : ℝ}
    (hq : 1 < q) (hm : exponentialIntensity L r = 1)
    (hmq : exponentialIntensity L (q * r) < 1) :
    ∃ X : ℝ, ∀ n, ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L ≤
      ENNReal.ofReal X := by
  have hmne : exponentialIntensity L (q * r) ≠ ⊤ := (hmq.trans ENNReal.one_lt_top).ne
  set m := (exponentialIntensity L (q * r)).toReal with hmdef
  have hmeq : exponentialIntensity L (q * r) = ENNReal.ofReal m :=
    (ENNReal.ofReal_toReal hmne).symm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hm1 : m < 1 := by
    have h := hmq
    rw [hmeq, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h
  set Kc := q * (d : ℝ) ^ (q - 1) with hKc
  have hKc0 : 0 ≤ Kc := mul_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  set K' := Kc * ((d * d : ℕ) : ℝ) * m with hK'
  have hK'0 : 0 ≤ K' := mul_nonneg (mul_nonneg hKc0 (Nat.cast_nonneg _)) hm0
  set ε := (1 - m) / (2 * (K' + 1)) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by linarith)
  have hK'ε : K' * ε ≤ (1 - m) / 2 := by
    rw [hε, mul_div_assoc']
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  set B := K' * ε ^ (1 - q) with hB
  have hB0 : 0 ≤ B := mul_nonneg hK'0 (Real.rpow_nonneg hεpos.le _)
  set X := max 1 (2 * B / (1 - m)) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hXB : 2 * B / (1 - m) ≤ X := le_max_right _ _
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hBX : B ≤ (1 - m) / 2 * X := by
    rw [div_le_iff₀ (by linarith)] at hXB
    linarith
  refine ⟨X, fun n => ?_⟩
  induction n with
  | zero =>
    simp only [additiveMartingale_zero, Real.one_rpow, ENNReal.ofReal_one, lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.one_le_ofReal.mpr hX1
  | succ n ih =>
    have hstep := lintegral_rpow_succ_le L hL hq hm n
    have hy : ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L ≤
        ENNReal.ofReal ε * ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
          ENNReal.ofReal (ε ^ (1 - q)) := by
      calc ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L
          ≤ ∫⁻ ω, (ENNReal.ofReal ε * ENNReal.ofReal (additiveMartingale r n ω ^ q) +
              ENNReal.ofReal (ε ^ (1 - q))) ∂fieldLaw L := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul hεpos.le, ← ENNReal.ofReal_add
              (mul_nonneg hεpos.le (Real.rpow_nonneg (additiveMartingale_nonneg r n ω) _))
              (Real.rpow_nonneg hεpos.le _)]
            exact ENNReal.ofReal_le_ofReal
              (rpow_sub_one_le hq.le hεpos (additiveMartingale_nonneg r n ω))
        _ = ENNReal.ofReal ε * ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
              ENNReal.ofReal (ε ^ (1 - q)) := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _
                ((measurable_additiveMartingale r n).pow_const q).ennreal_ofReal,
              lintegral_const, measure_univ, mul_one]
    refine hstep.trans ?_
    rw [hmeq]
    have hcoef : ENNReal.ofReal Kc * (((d * d : ℕ) : ℝ≥0∞) * ENNReal.ofReal m) =
        ENNReal.ofReal K' := by
      rw [hK', ENNReal.ofReal_mul (mul_nonneg hKc0 (Nat.cast_nonneg _)),
        ENNReal.ofReal_mul hKc0, ENNReal.ofReal_natCast, mul_assoc]
    rw [hcoef]
    calc ENNReal.ofReal m * ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L +
          ENNReal.ofReal K' *
            ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (q - 1)) ∂fieldLaw L
        ≤ ENNReal.ofReal m * ENNReal.ofReal X + ENNReal.ofReal K' *
            (ENNReal.ofReal ε * ENNReal.ofReal X + ENNReal.ofReal (ε ^ (1 - q))) := by
          gcongr
          exact hy.trans (by gcongr)
      _ = ENNReal.ofReal (m * X + K' * (ε * X + ε ^ (1 - q))) := by
          rw [ENNReal.ofReal_add (mul_nonneg hm0 hX0) (mul_nonneg hK'0
              (add_nonneg (mul_nonneg hεpos.le hX0) (Real.rpow_nonneg hεpos.le _))),
            ENNReal.ofReal_mul hm0, ENNReal.ofReal_mul hK'0,
            ENNReal.ofReal_add (mul_nonneg hεpos.le hX0) (Real.rpow_nonneg hεpos.le _),
            ENNReal.ofReal_mul hεpos.le]
      _ ≤ ENNReal.ofReal X := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : K' * (ε * X) ≤ (1 - m) / 2 * X := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hK'ε hX0
          nlinarith

/-! ## Moments and mean of the limit -/

/-- By Fatou, the limit inherits the uniform `q`th moment bound. -/
theorem lintegral_rpow_additiveMartingaleLimit_le (L : Measure Reproduction)
    [IsProbabilityMeasure L] {r q : ℝ} (hq : 0 ≤ q) (hm : exponentialIntensity L r = 1)
    {X : ℝ} (hX : ∀ n, ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L ≤
      ENNReal.ofReal X) :
    ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit r ω ^ q) ∂fieldLaw L ≤ ENNReal.ofReal X := by
  have hcont : Continuous fun x : ℝ => ENNReal.ofReal (x ^ q) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hq)
  calc ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit r ω ^ q) ∂fieldLaw L
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (additiveMartingale r n ω ^ q)) atTop
          ∂fieldLaw L := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_tendsto_additiveMartingale L hm] with ω hω
        exact (((hcont.tendsto _).comp hω).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L)
          atTop :=
        lintegral_liminf_le fun n =>
          ((measurable_additiveMartingale r n).pow_const q).ennreal_ofReal
    _ ≤ ENNReal.ofReal X := liminf_le_of_frequently_le' (Frequently.of_forall hX)

/-- Under the hypotheses of `exists_lintegral_rpow_additiveMartingale_le`, the additive
martingale limit has unit mean. -/
theorem lintegral_additiveMartingaleLimit (L : Measure Reproduction) [IsProbabilityMeasure L]
    {d : ℕ} (hL : L.map Prod.fst = Measure.dirac d) {r q : ℝ} (hq : 1 < q)
    (hm : exponentialIntensity L r = 1) (hmq : exponentialIntensity L (q * r) < 1) :
    ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit r ω) ∂fieldLaw L = 1 := by
  obtain ⟨X, hX⟩ := exists_lintegral_rpow_additiveMartingale_le L hL hq hm hmq
  have hconv := ae_tendsto_additiveMartingale L hm
  apply le_antisymm
  · have h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ (1 : ℝ)) ∂fieldLaw L ≤
        ENNReal.ofReal 1 := fun n => by
      simp only [Real.rpow_one, ENNReal.ofReal_one]
      rw [lintegral_additiveMartingale L r n, hm, one_pow]
    have h := lintegral_rpow_additiveMartingaleLimit_le L zero_le_one hm h1
    simpa only [Real.rpow_one, ENNReal.ofReal_one] using h
  · -- truncation at level `K = k + 1`
    have htrunc (k : ℕ) : 1 ≤ ∫⁻ ω, ENNReal.ofReal (additiveMartingaleLimit r ω) ∂fieldLaw L +
        ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1)) := by
      have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hKq : 0 < ((k : ℝ) + 1) ^ (q - 1) := Real.rpow_pos_of_pos hK _
      have hstep (n : ℕ) : 1 ≤ ∫⁻ ω, ENNReal.ofReal (min (additiveMartingale r n ω)
          ((k : ℝ) + 1)) ∂fieldLaw L + ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1)) := by
        calc (1 : ℝ≥0∞) = ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω) ∂fieldLaw L := by
              rw [lintegral_additiveMartingale L r n, hm, one_pow]
          _ ≤ ∫⁻ ω, (ENNReal.ofReal (min (additiveMartingale r n ω) ((k : ℝ) + 1)) +
                (ENNReal.ofReal (((k : ℝ) + 1) ^ (q - 1)))⁻¹ *
                  ENNReal.ofReal (additiveMartingale r n ω ^ q)) ∂fieldLaw L := by
              refine lintegral_mono fun ω => ?_
              have hw := additiveMartingale_nonneg r n ω
              rw [← ENNReal.ofReal_inv_of_pos hKq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hKq.le),
                ← ENNReal.ofReal_add (le_min hw hK.le)
                  (mul_nonneg (inv_nonneg.mpr hKq.le) (Real.rpow_nonneg hw _))]
              refine ENNReal.ofReal_le_ofReal ?_
              have := le_min_add_rpow_div hq.le hK hw
              rwa [div_eq_inv_mul] at this
          _ ≤ ∫⁻ ω, ENNReal.ofReal (min (additiveMartingale r n ω) ((k : ℝ) + 1)) ∂fieldLaw L +
                ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1)) := by
              rw [lintegral_add_left ((measurable_additiveMartingale r n).min
                  measurable_const).ennreal_ofReal,
                lintegral_const_mul _
                  ((measurable_additiveMartingale r n).pow_const q).ennreal_ofReal]
              gcongr
              calc (ENNReal.ofReal (((k : ℝ) + 1) ^ (q - 1)))⁻¹ *
                    ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω ^ q) ∂fieldLaw L
                  ≤ (ENNReal.ofReal (((k : ℝ) + 1) ^ (q - 1)))⁻¹ * ENNReal.ofReal X := by
                    gcongr
                    exact hX n
                _ = ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1)) := by
                    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hKq.le),
                      ENNReal.ofReal_inv_of_pos hKq]
      -- pass to the limit in `n` by bounded convergence
      have hlim : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (min (additiveMartingale r n ω)
          ((k : ℝ) + 1)) ∂fieldLaw L) atTop
          (𝓝 (∫⁻ ω, ENNReal.ofReal (min (additiveMartingaleLimit r ω) ((k : ℝ) + 1))
            ∂fieldLaw L)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal ((k : ℝ) + 1))
          (fun n => ((measurable_additiveMartingale r n).min measurable_const).ennreal_ofReal)
          (fun n => ae_of_all _ fun ω => ENNReal.ofReal_le_ofReal (min_le_right _ _))
          (by simp) ?_
        filter_upwards [hconv] with ω hω
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (((continuous_id.min continuous_const).tendsto _).comp hω)
      have hle : 1 ≤ ∫⁻ ω, ENNReal.ofReal (min (additiveMartingaleLimit r ω) ((k : ℝ) + 1))
          ∂fieldLaw L + ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1)) :=
        ge_of_tendsto' (hlim.add_const _) hstep
      exact hle.trans (add_le_add
        (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
    have hzero : Tendsto (fun k : ℕ => ENNReal.ofReal (X / ((k : ℝ) + 1) ^ (q - 1))) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ (q - 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun k : ℕ => X / ((k : ℝ) + 1) ^ (q - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp h2
      rw [ENNReal.ofReal_zero] at h3
      exact h3
    have h := ge_of_tendsto' (tendsto_const_nhds.add hzero) htrunc
    simpa using h

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
