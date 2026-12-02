/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakisCentered

/-!
# Narrow checks for the centred fixed-endpoint estimate

These examples check exact recovery at centre zero, including an empty residual space, and
explicit finite-Dirac instances of the centred hypotheses. They also check the distinction
between a residual sum and its deviation from the centre.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.ArmendarizLoulakis

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

example {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (ε A x c : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (h26x : |((Measure.pi fun _ : Fin (m + 1) => ν)
          {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).toReal /
          (((m + 1 : ℕ) : ℝ) * (ν (Set.Ioc x (x + 1))).toReal) - 1| ≤ ε)
    (h32x : ∀ y : ℝ, |y| ≤ A * c →
      1 - (ν (Set.Ioc (x - y) (x - y + 1))).toReal /
        (ν (Set.Ioc x (x + 1))).toReal ≤ ε)
    (htightx : ((Measure.pi fun _ : Fin m => ν)
      {r | A * c < |∑ i, r i|}).toReal ≤ ε)
    (htailx : ((m + 1 : ℕ) : ℝ) * (ν (Set.Ioi (x - A * c))).toReal ≤ ε) :
    tvDist (((Measure.pi fun _ : Fin (m + 1) => ν)[|
        {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}]).map (alSwapDrop (m + 1)))
      (Measure.pi fun _ : Fin m => ν) ≤ 8 * ε := by
  change tvDist (((Measure.pi fun _ : Fin (m + 1) => ν)[|
      {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}]).map (alSwapDrop (m + 1)))
    (Measure.pi fun _ : Fin m => ν) ≤ 8 * ε
  apply al_fixed_estimate_centered ν 0 ε A x c hε hε1
  · simpa only [sub_zero] using h26x
  · simpa only [sub_zero] using h32x
  · simpa only [sub_zero] using htightx
  · simpa only [sub_zero] using htailx

example :
    let ν : Measure ℝ := (1/2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1/2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    tvDist (((Measure.pi fun _ : Fin (0 + 1) => ν)[|
        {z | ∑ i, z i ∈ Set.Ioc (0 : ℝ) (0 + 1)}]).map (alSwapDrop (0 + 1)))
      (Measure.pi fun _ : Fin 0 => ν) ≤ 8 * (1/2 : ℝ) := by
  intro ν
  let _ : IsProbabilityMeasure ν := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ν]) (by simp)).mp
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top]⟩
  let E : Set (Fin 1 → ℝ) := {z | ∑ i, z i ∈ Set.Ioc (0 : ℝ) 1}
  have hE : MeasurableSet E := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  have hpre : (fun z : Fin 1 → ℝ => z 0) ⁻¹' Set.Ioc (0 : ℝ) 1 = E := by
    ext z
    change (z 0 ∈ Set.Ioc (0 : ℝ) 1) ↔ ∑ i, z i ∈ Set.Ioc (0 : ℝ) 1
    rw [Fin.sum_univ_one]
  have hpi : (Measure.pi fun _ : Fin 1 => ν) E = ν (Set.Ioc (0 : ℝ) 1) := by
    rw [← hpre]
    exact (measurePreserving_eval (μ := fun _ : Fin 1 => ν) 0).measure_preimage
      measurableSet_Ioc.nullMeasurableSet
  apply al_fixed_estimate_centered (m := 0) ν 0 (1/2) 0 0 0 (by norm_num) (by norm_num)
  · norm_num only [sub_zero, zero_add, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
    change |((Measure.pi fun _ : Fin 1 => ν) E).toReal /
      (1 * (ν (Set.Ioc (0 : ℝ) 1)).toReal) - 1| ≤ 1/2
    rw [hpi]
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioc]
  · intro y hy
    norm_num at hy
    have hy0 : y = 0 := hy
    subst y
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioc]
  · norm_num [Measure.pi_of_empty]
  · norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioi]


example :
    let ν : Measure ℝ :=
      (57/60 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (-3 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (-2 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
        (1/120 : ℝ≥0∞) • Measure.dirac (3 : ℝ)
    tvDist (((Measure.pi fun _ : Fin (0 + 1) => ν)[|
        {z | ∑ i, z i ∈ Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1)}]).map (alSwapDrop (0 + 1)))
      (Measure.pi fun _ : Fin 0 => ν) ≤ 8 * (199/200 : ℝ) := by
  intro ν
  let _ : IsProbabilityMeasure ν := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ν, ENNReal.div_ne_top]) (by simp)).mp
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top]⟩
  have hνuniv : ν Set.univ = 1 := measure_univ
  have hνtop (s : Set ℝ) : ν s ≠ ∞ := by
    have hu : ν Set.univ ≠ ∞ := by rw [hνuniv]; exact ENNReal.one_ne_top
    exact ne_top_of_le_ne_top hu (measure_mono (Set.subset_univ s))
  let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ => ν
  let E : Set (Fin 1 → ℝ) := {z | ∑ i, z i ∈ Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1)}
  let R : Measure (Fin 0 → ℝ) := Measure.pi fun _ => ν
  let Q : Measure (Fin 0 → ℝ) := (P[|E]).map (alSwapDrop 1)
  have hE : MeasurableSet E := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  have hpre : (fun z : Fin 1 → ℝ => z 0) ⁻¹'
      Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1) = E := by
    ext z
    change (z 0 ∈ Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1)) ↔
      ∑ i, z i ∈ Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1)
    rw [Fin.sum_univ_one]
  have hpi : P E = ν (Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1)) := by
    rw [← hpre]
    exact (measurePreserving_eval (μ := fun _ : Fin 1 => ν) 0).measure_preimage
      measurableSet_Ioc.nullMeasurableSet
  have href : (ν (Set.Ioc (-(3/4) : ℝ) (1/4))).toReal = 57/60 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioc]
  have hcond : (ν (Set.Ioc (-(1/4) : ℝ) (-(1/4) + 1))).toReal = 57/60 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioc]
  have hbound (a y : ℝ) (ha : a ∈ Set.Ioc (-(3/4) - y) (1/4 - y))
      (hma : 1/120 ≤ (ν {a}).toReal) :
      1 - (ν (Set.Ioc (-(3/4) - y) (1/4 - y))).toReal / (57/60 : ℝ) ≤ 199/200 := by
    have hle : 1/120 ≤ (ν (Set.Ioc (-(3/4) - y) (1/4 - y))).toReal :=
      hma.trans (measureReal_mono (Set.singleton_subset_iff.mpr ha) (hνtop _))
    have hfrac : (1/120 : ℝ) / (57/60) ≤
        (ν (Set.Ioc (-(3/4) - y) (1/4 - y))).toReal / (57/60) :=
      div_le_div_of_nonneg_right hle (by norm_num)
    norm_num at hfrac
    linarith
  have h32 : ∀ y : ℝ, |y| ≤ 1 →
      1 - (ν (Set.Ioc (-(3/4) - y) (1/4 - y))).toReal / (57/60 : ℝ) ≤ 199/200 := by
    intro y hy
    have hy' := abs_le.mp hy
    by_cases hyu : y ≤ 1/4
    · by_cases hyl : -(3/4) < y
      · exact hbound 0 y ⟨by linarith, by linarith⟩
          (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
      · exact hbound 1 y ⟨by linarith, by linarith⟩
          (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
    · exact hbound (-1) y ⟨by linarith, by linarith⟩
        (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
  have hdev : 1 - (ν (Set.Ioc (-(1/4) : ℝ) (3/4))).toReal / (57/60 : ℝ) ≤
      199/200 := by
    convert h32 (0 - 1/2) (by norm_num) using 1
    all_goals norm_num
  have hdev_bound : (0 : ℝ) ≤ 199/200 := by linarith
  have h26 : |(P E).toReal / (1 * (ν (Set.Ioc (-(3/4) : ℝ) (1/4))).toReal) - 1| ≤
      199/200 := by
    rw [hpi, href, hcond]
    norm_num
  have htight : ((Measure.pi fun _ : Fin 0 => ν)
      {r | 1 * 1 < |∑ i, r i - 1/2|}).toReal ≤ 199/200 := by
    norm_num [Measure.pi_of_empty]
  have htail : ((0 + 1 : ℕ) : ℝ) * (ν (Set.Ioi (-(7/4) : ℝ))).toReal ≤ 199/200 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioi]
  have hEstimate : tvDist Q R ≤ 8 * (199/200 : ℝ) := by
    dsimp [Q, R, P]
    apply al_fixed_estimate_centered (m := 0) ν (1/2) (199/200) 1 (-(1/4)) 1
      (by norm_num) (by norm_num)
    · norm_num only [sub_zero, zero_add, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
      simpa only [P, E, show (-(1/4) : ℝ) + 1 = 3/4 by norm_num] using h26
    · intro y hy
      norm_num only [one_mul] at hy
      norm_num only [show (-(1/4) : ℝ) - 1/2 = -(3/4) by norm_num]
      simpa only [show -(3/4 : ℝ) - y + 1 = 1/4 - y by ring, href] using h32 y hy
    · exact htight
    · norm_num only [show (-(1/4) : ℝ) - 1/2 - 1 * 1 = -(7/4) by norm_num]
      norm_num at htail ⊢
      exact htail
  have hPE : P E ≠ 0 := by
    intro hz
    have hmass : (P E).toReal = 57/60 := by rw [hpi, hcond]
    rw [hz] at hmass
    norm_num at hmass
  let _ : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure_of_finite hPE (by
    intro htop
    have hmass : (P E).toReal = 57/60 := by rw [hpi, hcond]
    rw [htop] at hmass
    norm_num at hmass)
  have hQ : Q = Measure.dirac default := by
    ext s _
    by_cases hs : default ∈ s
    · have hsu : s = Set.univ := Set.eq_univ_of_forall fun r => by
        simpa only [Subsingleton.elim r default] using hs
      rw [hsu]
      simp
    · have hse : s = ∅ := by
        ext r
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hr
        exact hs (by simpa only [Subsingleton.elim r default] using hr)
      rw [hse]
      simp
  have hR : R = Measure.dirac default := Measure.pi_of_empty _ _
  have hzero : tvDist Q R = 0 := by rw [hQ, hR, tvDist_self]
  change tvDist Q R ≤ 8 * (199/200 : ℝ)
  rw [hzero] at hEstimate ⊢
  exact hEstimate


example (ν : Measure ℝ) (b ε A x c s : ℝ)
    (h32x : ∀ y : ℝ, |y| ≤ A * c →
      1 - (ν (Set.Ioc ((x - b) - y) ((x - b) - y + 1))).toReal /
        (ν (Set.Ioc (x - b) (x - b + 1))).toReal ≤ ε)
    (hs : |s - b| ≤ A * c) :
    1 - (ν (Set.Ioc (x - s) (x - s + 1))).toReal /
      (ν (Set.Ioc (x - b) (x - b + 1))).toReal ≤ ε := by
  have h := h32x (s - b) hs
  have hshift : (x - b) - (s - b) = x - s := by ring
  rw [hshift] at h
  exact h

example :
    let ν : Measure ℝ :=
      (9/10 : ℝ≥0∞) • Measure.dirac (2 : ℝ) +
        (1/30 : ℝ≥0∞) • Measure.dirac (3 : ℝ) +
        (1/30 : ℝ≥0∞) • Measure.dirac (4 : ℝ) +
        (1/30 : ℝ≥0∞) • Measure.dirac (5 : ℝ)
    tvDist (((Measure.pi fun _ : Fin (1 + 1) => ν)[|
        {z | ∑ i, z i ∈ Set.Ioc (5 : ℝ) (5 + 1)}]).map (alSwapDrop (1 + 1)))
      (Measure.pi fun _ : Fin 1 => ν) ≤ 8 * (1/5 : ℝ) := by
  intro ν
  let _ : IsProbabilityMeasure ν := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by simp [ν, ENNReal.div_ne_top]) (by simp)).mp
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top]⟩
  have hνuniv : ν Set.univ = 1 := measure_univ
  have hνtop (s : Set ℝ) : ν s ≠ ∞ := by
    have hu : ν Set.univ ≠ ∞ := by rw [hνuniv]; exact ENNReal.one_ne_top
    exact ne_top_of_le_ne_top hu (measure_mono (Set.subset_univ s))
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ => ν
  let E : Set (Fin 2 → ℝ) := {z | ∑ i, z i ∈ Set.Ioc (5 : ℝ) (5 + 1)}
  let S : Set (ℝ × ℝ) := {p | p.1 + p.2 ∈ Set.Ioc (5 : ℝ) (5 + 1)}
  have hS : MeasurableSet S := measurableSet_Ioc.preimage (measurable_fst.add measurable_snd)
  have hpre : MeasurableEquiv.finTwoArrow ⁻¹' S = E := by
    ext z
    change (z 0 + z 1 ∈ Set.Ioc (5 : ℝ) (5 + 1)) ↔
      ∑ i, z i ∈ Set.Ioc (5 : ℝ) (5 + 1)
    rw [Fin.sum_univ_two]
  have hprod : P E = (ν.prod ν) S := by
    rw [← hpre]
    exact (measurePreserving_finTwoArrow ν).measure_preimage hS.nullMeasurableSet
  have hval : ((ν.prod ν) S).toReal = 11/180 := by
    simp only [S, ν, Measure.prod_add, Measure.add_prod, Measure.prod_smul_left,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, Set.mem_Ioc, Measure.add_apply,
      Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have href : (ν (Set.Ioc (3 : ℝ) 4)).toReal = 1/30 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioc]
  have h26 : |(P E).toReal / (2 * (ν (Set.Ioc (3 : ℝ) 4)).toReal) - 1| ≤ 1/5 := by
    rw [hprod, hval, href]
    norm_num
  have hbound (a y : ℝ) (ha : a ∈ Set.Ioc (3 - y) (4 - y))
      (hma : 1/30 ≤ (ν {a}).toReal) :
      1 - (ν (Set.Ioc (3 - y) (4 - y))).toReal / (1/30 : ℝ) ≤ 1/5 := by
    have hle : 1/30 ≤ (ν (Set.Ioc (3 - y) (4 - y))).toReal :=
      hma.trans (measureReal_mono (Set.singleton_subset_iff.mpr ha) (hνtop _))
    have hfrac : (1/30 : ℝ) / (1/30) ≤
        (ν (Set.Ioc (3 - y) (4 - y))).toReal / (1/30) :=
      div_le_div_of_nonneg_right hle (by norm_num)
    norm_num at hfrac
    linarith
  have h32 : ∀ y : ℝ, |y| ≤ 1 →
      1 - (ν (Set.Ioc (3 - y) (4 - y))).toReal / (1/30 : ℝ) ≤ 1/5 := by
    intro y hy
    have hy' := abs_le.mp hy
    by_cases hyl : -1 < y
    · by_cases hyu : y ≤ 0
      · exact hbound 4 y ⟨by linarith, by linarith⟩
          (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
      · exact hbound 3 y ⟨by linarith, by linarith⟩
          (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
    · exact hbound 5 y ⟨by linarith, by linarith⟩
        (by norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top])
  let T : Set ℝ := {a | 1 * 1 < |a - 2|}
  let U : Set (Fin 1 → ℝ) := {r | 1 * 1 < |∑ i, r i - 2|}
  have hpreT : (fun r : Fin 1 → ℝ => r 0) ⁻¹' T = U := by
    ext r
    change (1 * 1 < |r 0 - 2|) ↔ 1 * 1 < |∑ i, r i - 2|
    rw [Fin.sum_univ_one]
  have hTabs : Measurable (fun a : ℝ => |a - 2|) := by fun_prop
  have hT : MeasurableSet T := measurableSet_lt measurable_const hTabs
  have hpiT : (Measure.pi fun _ : Fin 1 => ν) U = ν T := by
    rw [← hpreT]
    exact (measurePreserving_eval (μ := fun _ : Fin 1 => ν) 0).measure_preimage
      hT.nullMeasurableSet
  have htight_value : (ν T).toReal = 1/15 := by
    norm_num [T, ν, ENNReal.toReal_add, ENNReal.div_ne_top]
  have htight : ((Measure.pi fun _ : Fin 1 => ν)
      {r | 1 * 1 < |∑ i, r i - 2|}).toReal ≤ 1/5 := by
    rw [show {r : Fin 1 → ℝ | 1 * 1 < |∑ i, r i - 2|} = U from rfl, hpiT, htight_value]
    norm_num
  have htail : ((1 + 1 : ℕ) : ℝ) * (ν (Set.Ioi (2 : ℝ))).toReal ≤ 1/5 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top, Set.mem_Ioi]
  have huncentred : (ν {a : ℝ | 1 * 1 < |a|}).toReal = 1 := by
    norm_num [ν, ENNReal.toReal_add, ENNReal.div_ne_top]
  have hmain : tvDist (((Measure.pi fun _ : Fin (1 + 1) => ν)[|
      {z | ∑ i, z i ∈ Set.Ioc (5 : ℝ) (5 + 1)}]).map (alSwapDrop (1 + 1)))
      (Measure.pi fun _ : Fin 1 => ν) ≤ 8 * (1/5 : ℝ) := by
    dsimp [P] at h26
    apply al_fixed_estimate_centered (m := 1) ν 2 (1/5) 1 5 1
      (by norm_num) (by norm_num)
    · norm_num only [Nat.cast_add, Nat.cast_one]
      simpa only [E, show (5 : ℝ) + 1 = 6 by norm_num,
        show (5 : ℝ) - 2 = 3 by norm_num] using h26
    · intro y hy
      norm_num only [one_mul] at hy
      norm_num only [show (5 : ℝ) - 2 = 3 by norm_num]
      rw [show (3 : ℝ) - y + 1 = 4 - y by ring, href]
      exact h32 y hy
    · exact htight
    · norm_num only [show (5 : ℝ) - 2 - 1 * 1 = 2 by norm_num]
      exact htail
  have hnonvacuous : tvDist (((Measure.pi fun _ : Fin (1 + 1) => ν)[|
      {z | ∑ i, z i ∈ Set.Ioc (5 : ℝ) (5 + 1)}]).map (alSwapDrop (1 + 1)))
      (Measure.pi fun _ : Fin 1 => ν) < 2 := hmain.trans_lt (by norm_num)
  exact hmain

end

end BGW.Probability.OneLargeJump.ArmendarizLoulakis
