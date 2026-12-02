/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianBridgeUniqueMinimum
public import BGW.ContinuumTrees.Vervaat
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Brownian-path minima, rotation, and Lusin images

Fixed-window minimum separation, regularity under circular rotation, and the measure-theoretic
Lusin image argument used for Brownian paths. These results sit below the lamination layer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace BGW.ContinuumTrees.BrownianAux

open BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge

open BGW.ContinuumTrees
open BGW.ContinuumTrees.BrownianBridge

theorem continuous_intervalMin (a b : unitInterval) :
    Continuous (fun f : C(unitInterval, ℝ) => Coding.intervalMin f a b) :=
  (isCompact_uIcc : IsCompact (uIcc a b)).continuous_sInf
    (f := fun g : C(unitInterval, ℝ) => fun t => g t) continuous_eval

theorem strictAnti_regressionMinimumDifference (a b c d : unitInterval)
    (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (hd : d < 1) (r : C(unitInterval, ℝ)) :
    StrictAnti (fun z : ℝ =>
      Coding.intervalMin (r + z • regressionProfile b c) a b -
        Coding.intervalMin (r + z • regressionProfile b c) c d) := by
  have hb0 := unitInterval.nonneg b
  have hcR : (c : ℝ) ≤ (d : ℝ) := hcd
  have hdR : (d : ℝ) < 1 := hd
  have hshort : (c : ℝ) - (b : ℝ) < 1 := by linarith
  have hden : 0 < 1 - ((c : ℝ) - (b : ℝ)) := by linarith
  intro z₁ z₂ hz
  obtain ⟨u, hu, hleft⟩ :=
    Coding.exists_intervalMin (r + z₁ • regressionProfile b c) a b
  obtain ⟨v, hv, hright⟩ :=
    Coding.exists_intervalMin (r + z₂ • regressionProfile b c) c d
  have hu' : u ≤ b := by
    have huI : a ≤ u ∧ u ≤ b := by
      simpa only [uIcc_of_le hab, mem_Icc] using hu
    exact huI.2
  have hv' : c ≤ v ∧ v ≤ d := by simpa only [uIcc_of_le hcd, mem_Icc] using hv
  have hpu : regressionProfile b c u ≤ 0 := by
    rw [regressionProfile_of_le b c u hbc hshort hu']
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (unitInterval.nonneg u)) hden.le
  have hpv : 0 < regressionProfile b c v := by
    rw [regressionProfile_of_ge b c v hbc hshort hv'.1]
    exact div_pos (sub_pos.mpr (lt_of_le_of_lt (show (v : ℝ) ≤ (d : ℝ) from hv'.2)
      hdR)) hden
  have hleft' := Coding.intervalMin_le (r + z₂ • regressionProfile b c) a b hu
  have hright' := Coding.intervalMin_le (r + z₁ • regressionProfile b c) c d hv
  have hmulLeft := mul_le_mul_of_nonpos_right hz.le hpu
  have hmulRight := mul_lt_mul_of_pos_right hz hpv
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hleft hright hleft' hright'
  linarith

theorem measure_intervalMin_eq_intervalMin (a b c d : unitInterval)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) (hd : d < 1) :
    (law : Measure C(unitInterval, ℝ))
      {f | Coding.intervalMin f a b = Coding.intervalMin f c d} = 0 := by
  have hbcR : (b : ℝ) < (c : ℝ) := hbc
  have hcdR : (c : ℝ) ≤ (d : ℝ) := hcd
  have hdR : (d : ℝ) < 1 := hd
  have hb0 := unitInterval.nonneg b
  have hpos : 0 < (c : ℝ) - (b : ℝ) := sub_pos.mpr hbcR
  have hshort : (c : ℝ) - (b : ℝ) < 1 := by linarith
  let P := (law : Measure C(unitInterval, ℝ))
  let R := regressionResidual b c
  let Z := fun f : C(unitInterval, ℝ) => f c - f b
  have hmR : Measurable R := (continuous_regressionResidual b c).measurable
  have hmZ : Measurable Z := (ContinuousMap.measurable_eval c).sub
    (ContinuousMap.measurable_eval b)
  let : NullSingletonClass (P.map Z) := ⟨fun a => by
    rw [Measure.map_apply hmZ (measurableSet_singleton a)]
    exact measure_eval_sub_eq_zero c b
      (by rw [abs_of_pos hpos]; exact hpos)
      (by rw [abs_of_pos hpos]; exact hshort) a⟩
  let E : Set (C(unitInterval, ℝ) × ℝ) :=
    {p | Coding.intervalMin (p.1 + p.2 • regressionProfile b c) a b =
      Coding.intervalMin (p.1 + p.2 • regressionProfile b c) c d}
  have hmE : MeasurableSet E := by
    have hcont : Continuous (fun p : C(unitInterval, ℝ) × ℝ =>
        p.1 + p.2 • regressionProfile b c) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    exact (isClosed_eq ((continuous_intervalMin a b).comp hcont)
      ((continuous_intervalMin c d).comp hcont)).measurableSet
  have hprod : (P.map R).prod (P.map Z) E = 0 := by
    apply Measure.measure_prod_null_of_ae_null hmE
    apply ae_of_all
    intro r
    apply Set.Subsingleton.measure_zero
    intro z₁ hz₁ z₂ hz₂
    apply (strictAnti_regressionMinimumDifference a b c d hab hbc hcd hd r).injective
    change Coding.intervalMin (r + z₁ • regressionProfile b c) a b =
      Coding.intervalMin (r + z₁ • regressionProfile b c) c d at hz₁
    change Coding.intervalMin (r + z₂ • regressionProfile b c) a b =
      Coding.intervalMin (r + z₂ • regressionProfile b c) c d at hz₂
    exact (sub_eq_zero.mpr hz₁).trans (sub_eq_zero.mpr hz₂).symm
  have hmap : P.map (fun f => (R f, Z f)) = (P.map R).prod (P.map Z) :=
    (indepFun_regressionResidual_increment b c hbc hshort).map_prod_eq_prod_map_map
      hmR.aemeasurable hmZ.aemeasurable
  have hpreimage : (fun f => (R f, Z f)) ⁻¹' E =
      {f | Coding.intervalMin f a b = Coding.intervalMin f c d} := by
    ext f
    change (Coding.intervalMin (regressionResidual b c f + (f c - f b) •
      regressionProfile b c) a b = Coding.intervalMin
      (regressionResidual b c f + (f c - f b) • regressionProfile b c) c d) ↔
        Coding.intervalMin f a b = Coding.intervalMin f c d
    rw [regressionResidual, sub_add_cancel]
  have h := congrArg (fun μ : Measure (C(unitInterval, ℝ) × ℝ) => μ E) hmap
  rw [Measure.map_apply (hmR.prodMk hmZ) hmE, hpreimage, hprod] at h
  exact h

/-- The constructed Vervaat law is carried by loops whose common endpoint value is a global
minimum. -/
theorem ae_vervaatBridge_loop_min :
    ∀ᵐ f ∂(VervaatBridge.law : Measure C(unitInterval, ℝ)),
      f 0 = f 1 ∧ ∀ t : unitInterval, f 0 ≤ f t := by
  have hset : {f : C(unitInterval, ℝ) | f 0 = f 1 ∧ ∀ t, f 0 ≤ f t} =
      {f | f 0 = f 1} ∩ {f | f 0 = Coding.intervalMin f 0 1} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hloop, hmin⟩
      refine ⟨hloop, le_antisymm (Coding.le_intervalMin f 0 1 fun u _ => hmin u)
        (Coding.intervalMin_le f 0 1 ?_)⟩
      rw [uIcc_of_le (show (0 : unitInterval) ≤ 1 from zero_le_one)]
      exact ⟨bot_le, le_top⟩
    · rintro ⟨hloop, hmin⟩
      refine ⟨hloop, fun t => ?_⟩
      rw [hmin]
      exact Coding.intervalMin_le f 0 1 (by
        rw [uIcc_of_le (show (0 : unitInterval) ≤ 1 from zero_le_one)]
        exact ⟨bot_le, le_top⟩)
  have hm : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = f 1 ∧ ∀ t, f 0 ≤ f t} := by
    rw [hset]
    exact (isClosed_eq (continuous_eval_const 0)
      (continuous_eval_const 1)).measurableSet.inter
      (isClosed_eq (continuous_eval_const 0) (continuous_intervalMin 0 1)).measurableSet
  rw [VervaatBridge.coe_law, ae_map_iff VervaatBridge.measurable_path.aemeasurable hm]
  exact ae_of_all _ fun ω => ⟨by simp, fun t => by simpa using VervaatBridge.path_nonneg ω t⟩

/-- A rational time in the unit interval. -/
def ratTime (q : Set.Icc (0 : ℚ) 1) : unitInterval :=
  ⟨(q : ℝ), by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩

@[simp] theorem coe_ratTime (q : Set.Icc (0 : ℚ) 1) :
    (ratTime q : ℝ) = (q : ℝ) := rfl

/-- Almost surely, all separated rational windows have different minimum values. -/
theorem ae_rational_intervalMin_ne :
    ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)), ∀ a b c d : Set.Icc (0 : ℚ) 1,
      (a : ℝ) ≤ b → (b : ℝ) < c → (c : ℝ) ≤ d → (d : ℝ) < 1 →
      Coding.intervalMin f (ratTime a) (ratTime b) ≠
        Coding.intervalMin f (ratTime c) (ratTime d) := by
  have hne (a b c d : Set.Icc (0 : ℚ) 1) :
      ∀ᵐ f ∂(law : Measure C(unitInterval, ℝ)),
        (a : ℝ) ≤ b → (b : ℝ) < c → (c : ℝ) ≤ d → (d : ℝ) < 1 →
        Coding.intervalMin f (ratTime a) (ratTime b) ≠
          Coding.intervalMin f (ratTime c) (ratTime d) := by
    by_cases hab : (a : ℝ) ≤ b
    · by_cases hbc : (b : ℝ) < c
      · by_cases hcd : (c : ℝ) ≤ d
        · by_cases hd : (d : ℝ) < 1
          · have hzero := measure_intervalMin_eq_intervalMin
              (ratTime a) (ratTime b) (ratTime c) (ratTime d) hab hbc hcd hd
            filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with f hf
            intro _ _ _ _ heq
            exact hf heq
          · exact ae_of_all _ fun _ _ _ _ hd' => (hd hd').elim
        · exact ae_of_all _ fun _ _ _ hcd' => (hcd hcd').elim
      · exact ae_of_all _ fun _ _ hbc' => (hbc hbc').elim
    · exact ae_of_all _ fun _ hab' => (hab hab').elim
  filter_upwards [ae_all_iff.mpr fun a => ae_all_iff.mpr fun b =>
    ae_all_iff.mpr fun c => ae_all_iff.mpr fun d => hne a b c d] with f hf
  exact hf

/-- A local minimum has rational windows, contained in any prescribed open interval around it,
on which its value is the window minimum. -/
theorem exists_rat_window_eq_min (f : C(unitInterval, ℝ)) {s : unitInterval}
    (hs : IsLocalMin f s) {a b : unitInterval} (ha : a < s) (hb : s < b) :
    ∃ q r : Set.Icc (0 : ℚ) 1, (a : ℝ) < q ∧ (q : ℝ) < s ∧
      (s : ℝ) < r ∧ (r : ℝ) < b ∧
      Coding.intervalMin f (ratTime q) (ratTime r) = f s := by
  have hn : {y | f s ≤ f y} ∩ Ioo a b ∈ 𝓝 s := inter_mem hs (Ioo_mem_nhds ha hb)
  obtain ⟨l, u, hsl, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨a, ha⟩ ⟨b, hb⟩).mp hn
  obtain ⟨q, hlq, hqs⟩ := exists_rat_btwn (show (l : ℝ) < s from hsl.1)
  obtain ⟨r, hsr, hru⟩ := exists_rat_btwn (show (s : ℝ) < u from hsl.2)
  have hqr : (q : ℝ) < r := hqs.trans hsr
  have hq0 : (0 : ℚ) ≤ q := by
    exact_mod_cast (unitInterval.nonneg l).trans hlq.le
  have hr1 : r ≤ 1 := by
    exact_mod_cast hru.le.trans (unitInterval.le_one u)
  have hqrQ : q < r := by exact_mod_cast hqr
  have hq1 : q ≤ 1 := hqrQ.le.trans hr1
  let q' : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hq1⟩
  let r' : Set.Icc (0 : ℚ) 1 := ⟨r, hq0.trans hqrQ.le, hr1⟩
  have hqle : ratTime q' ≤ ratTime r' := hqr.le
  have hqI : ratTime q' ∈ Ioo l u := ⟨hlq, hqs.trans hsl.2⟩
  have hrI : ratTime r' ∈ Ioo l u := ⟨hsl.1.trans hsr, hru⟩
  refine ⟨q', r', (hsub hqI).2.1, hqs, hsr, (hsub hrI).2.2, ?_⟩
  apply le_antisymm
  · apply Coding.intervalMin_le
    rw [uIcc_of_le hqle]
    exact ⟨hqs.le, hsr.le⟩
  · apply Coding.le_intervalMin
    intro y hy
    rw [uIcc_of_le hqle] at hy
    exact (hsub ⟨hlq.trans_le hy.1, hy.2.trans_lt hru⟩).1

/-- Unequal minima on separated rational windows imply distinct values at all interior local
minima. -/
theorem distinctLocalMinima_of_rational (f : C(unitInterval, ℝ))
    (hf : ∀ a b c d : Set.Icc (0 : ℚ) 1,
      (a : ℝ) ≤ b → (b : ℝ) < c → (c : ℝ) ≤ d → (d : ℝ) < 1 →
      Coding.intervalMin f (ratTime a) (ratTime b) ≠
        Coding.intervalMin f (ratTime c) (ratTime d)) :
    ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin f s → IsLocalMin f t → f s = f t → s = t := by
  have hordered : ∀ {s t : unitInterval}, s < t → s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin f s → IsLocalMin f t → f s = f t → False := by
    intro s t hst hs ht hms hmt heq
    let m : unitInterval := ⟨((s : ℝ) + t) / 2, by
      constructor
      · exact div_nonneg (add_nonneg (unitInterval.nonneg s)
          (unitInterval.nonneg t)) (by norm_num)
      · have hs1 := unitInterval.le_one s
        have ht1 := unitInterval.le_one t
        change ((s : ℝ) + t) / 2 ≤ 1
        linarith⟩
    have hsmid : s < m := by
      change (s : ℝ) < ((s : ℝ) + t) / 2
      have hst' : (s : ℝ) < t := hst
      linarith
    have hmidt : m < t := by
      change ((s : ℝ) + t) / 2 < (t : ℝ)
      have hst' : (s : ℝ) < t := hst
      linarith
    obtain ⟨a, b, ha0, has, hsb, hbm, hminS⟩ :=
      exists_rat_window_eq_min f hms hs.1 hsmid
    obtain ⟨c, d, hmc, hct, htd, hd1, hminT⟩ :=
      exists_rat_window_eq_min f hmt hmidt ht.2
    apply hf a b c d (has.le.trans hsb.le) (hbm.trans hmc) (hct.le.trans htd.le) hd1
    exact hminS.trans (heq.trans hminT.symm)
  intro s t hs ht hms hmt heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact hordered hst hs ht hms hmt heq
  · exact hordered hts ht hs hmt hms heq.symm


open BGW.ContinuumTrees

/-- A window whose minimum is below both endpoint values contains an interior local minimizer. -/
theorem exists_isLocalMin_of_intervalMin_lt (f : C(unitInterval, ℝ)) {x y : unitInterval}
    (hxy : x ≤ y) (hx : Coding.intervalMin f x y < f x) (hy : Coding.intervalMin f x y < f y) :
    ∃ s ∈ Ioo x y, IsLocalMin f s := by
  obtain ⟨s, hs, hfs⟩ := Coding.exists_intervalMin f x y
  rw [uIcc_of_le hxy] at hs
  have hsx : x < s := lt_of_le_of_ne hs.1 fun h => by rw [← h] at hfs; linarith
  have hsy : s < y := lt_of_le_of_ne hs.2 fun h => by rw [h] at hfs; linarith
  refine ⟨s, ⟨hsx, hsy⟩, Filter.mem_of_superset (Ioo_mem_nhds hsx hsy) fun u hu => ?_⟩
  change f s ≤ f u
  rw [← hfs]
  exact Coding.intervalMin_le f x y (by rw [uIcc_of_le hxy]; exact ⟨hu.1.le, hu.2.le⟩)

/-- Downward and upward immediate oscillation at every rational time give dense interior local
minima. -/
theorem denseLocalMinima_of_oscillation (f : C(unitInterval, ℝ))
    (hdown : ∀ q : Set.Icc (0 : ℚ) 1, (q : ℝ) < 1 → ∀ b : unitInterval, ratTime q < b →
      Coding.intervalMin f (ratTime q) b ≠ f (ratTime q))
    (hup : ∀ q : Set.Icc (0 : ℚ) 1, (q : ℝ) < 1 → ∀ b : unitInterval, ratTime q < b →
      ∃ t ∈ Icc (ratTime q) b, f (ratTime q) < f t) :
    ∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin f s := by
  intro a b hab
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
  obtain ⟨q', hqq', hq'b⟩ := exists_rat_btwn hqb
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (unitInterval.nonneg a).trans haq.le
  have hq'1 : q' ≤ 1 := by exact_mod_cast hq'b.le.trans (unitInterval.le_one b)
  have hqq'Q : q < q' := by exact_mod_cast hqq'
  let Q : Set.Icc (0 : ℚ) 1 := ⟨q, hq0, hqq'Q.le.trans hq'1⟩
  let Q' : Set.Icc (0 : ℚ) 1 := ⟨q', hq0.trans hqq'Q.le, hq'1⟩
  have hQ1 : ((Q : ℚ) : ℝ) < 1 := hqq'.trans (hq'b.trans_le (unitInterval.le_one b))
  have hQ'1 : ((Q' : ℚ) : ℝ) < 1 := hq'b.trans_le (unitInterval.le_one b)
  have haQ : a < ratTime Q := haq
  have hQQ' : ratTime Q < ratTime Q' := hqq'
  have hQ'b : ratTime Q' < b := hq'b
  have hmq : Coding.intervalMin f (ratTime Q) (ratTime Q') < f (ratTime Q) :=
    lt_of_le_of_ne (Coding.intervalMin_le_left f _ _) (hdown Q hQ1 (ratTime Q') hQQ')
  by_cases hmq' : Coding.intervalMin f (ratTime Q) (ratTime Q') < f (ratTime Q')
  · obtain ⟨s, hs, hmin⟩ := exists_isLocalMin_of_intervalMin_lt f hQQ'.le hmq hmq'
    exact ⟨s, ⟨haQ.trans hs.1, hs.2.trans hQ'b⟩, hmin⟩
  · have hm : Coding.intervalMin f (ratTime Q) (ratTime Q') = f (ratTime Q') :=
      le_antisymm (Coding.intervalMin_le_right f _ _) (not_lt.mp hmq')
    obtain ⟨c, hQ'c, hcb⟩ := exists_between hQ'b
    obtain ⟨z, hz, hfz⟩ := hup Q' hQ'1 c hQ'c
    have hQz : ratTime Q ≤ z := hQQ'.le.trans hz.1
    have hle : Coding.intervalMin f (ratTime Q) z ≤ f (ratTime Q') :=
      Coding.intervalMin_le f _ _ (by rw [uIcc_of_le hQz]; exact ⟨hQQ'.le, hz.1⟩)
    obtain ⟨s, hs, hmin⟩ :=
      exists_isLocalMin_of_intervalMin_lt f hQz (by linarith) (by linarith)
    exact ⟨s, ⟨haQ.trans hs.1, hs.2.trans_le (hz.2.trans hcb.le)⟩, hmin⟩

/-- Downward immediate oscillation at time zero excludes a local minimum there. -/
theorem not_isLocalMin_zero (f : C(unitInterval, ℝ))
    (hdown : ∀ b : unitInterval, 0 < b → Coding.intervalMin f 0 b ≠ f 0) :
    ¬ IsLocalMin f 0 := by
  intro hmin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  let b : unitInterval := ⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hb : (0 : unitInterval) < b := by
    change (0 : ℝ) < min (ε / 2) 1
    exact lt_min (by positivity) one_pos
  apply hdown b hb
  apply le_antisymm (Coding.intervalMin_le_left f 0 b)
  apply Coding.le_intervalMin
  intro u hu
  rw [uIcc_of_le hb.le] at hu
  apply hball
  rw [Subtype.dist_eq, Real.dist_eq]
  have hu0 : (0 : ℝ) ≤ u := unitInterval.nonneg u
  have hub : (u : ℝ) ≤ min (ε / 2) 1 := hu.2
  change |(u : ℝ) - 0| < ε
  rw [sub_zero, abs_of_nonneg hu0]
  linarith [min_le_left (ε / 2) 1]

private theorem continuousAt_fract_of_ne {x : ℝ} (hx : Int.fract x ≠ 0) :
    ContinuousAt Int.fract x := by
  have hlt : (⌊x⌋ : ℝ) < x := by
    refine lt_of_le_of_ne (Int.floor_le x) fun h => hx ?_
    have := Int.self_sub_floor x
    linarith
  have hmem : Ico (⌊x⌋ : ℝ) (⌊x⌋ + 1) ∈ 𝓝 x :=
    mem_of_superset (Ioo_mem_nhds hlt (Int.lt_floor_add_one x)) Ioo_subset_Ico_self
  exact (continuousOn_fract ⌊x⌋).continuousAt hmem

private theorem continuousAt_circularShift {r t : unitInterval}
    (h : (Coding.circularShift r t : ℝ) ≠ 0) : ContinuousAt (Coding.circularShift r) t := by
  have hadd : ContinuousAt (fun u : unitInterval => (r : ℝ) + u) t :=
    (continuous_const.add continuous_subtype_val).continuousAt
  have hc : ContinuousAt (fun u : unitInterval => Int.fract ((r : ℝ) + u)) t :=
    ContinuousAt.comp (g := Int.fract) (f := fun u : unitInterval => (r : ℝ) + u)
      (continuousAt_fract_of_ne h) hadd
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact hc

private theorem circularShift_symm_circularShift (r : unitInterval) {t : unitInterval}
    (ht : (t : ℝ) < 1) :
    Coding.circularShift (unitInterval.symm r) (Coding.circularShift r t) = t := by
  apply Subtype.ext
  change Int.fract ((1 - (r : ℝ)) + Int.fract ((r : ℝ) + t)) = t
  rw [Int.fract_eq_iff]
  refine ⟨unitInterval.nonneg t, ht, 1 - ⌊(r : ℝ) + t⌋, ?_⟩
  rw [← Int.self_sub_floor]
  push_cast
  ring

private theorem apply_circularShift_circularShift_symm (g : C(unitInterval, ℝ))
    (hloop : g 0 = g 1) (r v : unitInterval) :
    g (Coding.circularShift r (Coding.circularShift (unitInterval.symm r) v)) = g v := by
  by_cases hv : (v : ℝ) = 1
  · have hz : Coding.circularShift r (Coding.circularShift (unitInterval.symm r) v) = 0 := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + Int.fract ((1 - (r : ℝ)) + v)) = 0
      rw [Int.fract_eq_iff]
      refine ⟨le_rfl, one_pos, 2 - ⌊(1 - (r : ℝ)) + v⌋, ?_⟩
      rw [← Int.self_sub_floor, hv]
      push_cast
      ring
    rw [hz, hloop, show v = 1 from Subtype.ext hv]
  · have hz : Coding.circularShift r (Coding.circularShift (unitInterval.symm r) v) = v := by
      apply Subtype.ext
      change Int.fract ((r : ℝ) + Int.fract ((1 - (r : ℝ)) + v)) = v
      rw [Int.fract_eq_iff]
      refine ⟨unitInterval.nonneg v, lt_of_le_of_ne (unitInterval.le_one v) hv,
        1 - ⌊(1 - (r : ℝ)) + v⌋, ?_⟩
      rw [← Int.self_sub_floor]
      push_cast
      ring
    rw [hz]

private theorem isLocalMin_rotate_of_isLocalMin {g : C(unitInterval, ℝ)} {r t : unitInterval}
    (h : (Coding.circularShift r t : ℝ) ≠ 0) (hmin : IsLocalMin g (Coding.circularShift r t)) :
    IsLocalMin (fun u => g (Coding.circularShift r u)) t :=
  (continuousAt_circularShift h).tendsto.eventually hmin

private theorem isLocalMin_of_isLocalMin_rotate {g : C(unitInterval, ℝ)} (hloop : g 0 = g 1)
    {r t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hmin : IsLocalMin (fun u => g (Coding.circularShift r u)) t) :
    IsLocalMin g (Coding.circularShift r t) := by
  have hback := circularShift_symm_circularShift r ht1
  have hc : ContinuousAt (Coding.circularShift (unitInterval.symm r))
      (Coding.circularShift r t) := by
    apply continuousAt_circularShift
    rw [hback]
    exact ht0.ne'
  have hmin' : IsLocalMin (fun u => g (Coding.circularShift r u))
      (Coding.circularShift (unitInterval.symm r) (Coding.circularShift r t)) := by
    rw [hback]
    exact hmin
  filter_upwards [hc.tendsto.eventually hmin'] with v hv
  simp only [hback, apply_circularShift_circularShift_symm g hloop] at hv
  exact hv

/-- A rotation of an interior time is either the loop point or an interior time. -/
private theorem circularShift_eq_zero_or_mem_Ioo (r t : unitInterval) :
    Coding.circularShift r t = 0 ∨ Coding.circularShift r t ∈ Ioo 0 1 := by
  by_cases h : (Coding.circularShift r t : ℝ) = 0
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨show (0 : ℝ) < (Coding.circularShift r t : ℝ) from
      lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm h), Int.fract_lt_one _⟩

/-- Distinct and dense interior local minima pass from a loop to every circular rotation shifted
by a constant, provided a local minimum at the loop point, if any, has a value different from
every interior local minimum. -/
theorem regularLocalMinima_rotate (g : C(unitInterval, ℝ)) (hloop : g 0 = g 1)
    (hdist : ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin g s → IsLocalMin g t → g s = g t → s = t)
    (hdense : ∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin g s)
    (hzero : ∀ t ∈ Ioo (0 : unitInterval) 1, IsLocalMin g 0 → IsLocalMin g t → g t ≠ g 0)
    (r : unitInterval) (e : C(unitInterval, ℝ)) (C : ℝ)
    (he : ∀ t, e t = g (Coding.circularShift r t) - C) :
    (∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin e s → IsLocalMin e t → e s = e t → s = t) ∧
    (∀ ⦃a b : unitInterval⦄, a < b → ∃ s ∈ Ioo a b, IsLocalMin e s) := by
  have hiff (t : unitInterval) :
      IsLocalMin e t ↔ IsLocalMin (fun u => g (Coding.circularShift r u)) t := by
    change (∀ᶠ u in 𝓝 t, e t ≤ e u) ↔ ∀ᶠ u in 𝓝 t, g (Coding.circularShift r t) ≤
      g (Coding.circularShift r u)
    simp only [he, sub_le_sub_iff_right]
  constructor
  · intro s t hs ht hms hmt hst
    have hgs := isLocalMin_of_isLocalMin_rotate hloop (r := r) hs.1 hs.2 ((hiff s).mp hms)
    have hgt := isLocalMin_of_isLocalMin_rotate hloop (r := r) ht.1 ht.2 ((hiff t).mp hmt)
    have hval : g (Coding.circularShift r s) = g (Coding.circularShift r t) := by
      rw [he, he] at hst
      linarith
    have hσ : Coding.circularShift r s = Coding.circularShift r t := by
      rcases circularShift_eq_zero_or_mem_Ioo r s with hs0 | hs'
      · rcases circularShift_eq_zero_or_mem_Ioo r t with ht0 | ht'
        · rw [hs0, ht0]
        · rw [hs0] at hgs hval
          exact (hzero _ ht' hgs hgt hval.symm).elim
      · rcases circularShift_eq_zero_or_mem_Ioo r t with ht0 | ht'
        · rw [ht0] at hgt hval
          exact (hzero _ hs' hgt hgs hval).elim
        · exact hdist hs' ht' hgs hgt hval
    rw [← circularShift_symm_circularShift r (t := s) hs.2,
      ← circularShift_symm_circularShift r (t := t) ht.2, hσ]
  · intro a b hab
    have ha0 : (0 : ℝ) ≤ a := unitInterval.nonneg a
    have hb1 : (b : ℝ) ≤ 1 := unitInterval.le_one b
    have hr0 : (0 : ℝ) ≤ r := unitInterval.nonneg r
    have hr1 : (r : ℝ) ≤ 1 := unitInterval.le_one r
    have hab' : (a : ℝ) < b := hab
    have hshift {s v : unitInterval} (hv0 : 0 < (v : ℝ))
        (hsv : Coding.circularShift r s = v) (hmin : IsLocalMin g v) : IsLocalMin e s := by
      rw [← hsv] at hmin
      exact (hiff s).mpr (isLocalMin_rotate_of_isLocalMin (by rw [hsv]; exact hv0.ne') hmin)
    by_cases hra : (r : ℝ) + a < 1
    · let b' : ℝ := min (b : ℝ) (1 - r)
      have hab'' : (a : ℝ) < b' := lt_min hab' (by linarith)
      let α : unitInterval := ⟨r + a, by linarith, hra.le⟩
      let β : unitInterval := ⟨r + b', by linarith, by linarith [min_le_right (b : ℝ) (1 - r)]⟩
      obtain ⟨v, hv, hmin⟩ := hdense (show α < β from show (r : ℝ) + a < r + b' by linarith)
      have hvα : (r : ℝ) + a < v := hv.1
      have hvβ : (v : ℝ) < r + b' := hv.2
      have hb'b : b' ≤ (b : ℝ) := min_le_left _ _
      have hb'r : b' ≤ 1 - (r : ℝ) := min_le_right _ _
      let s : unitInterval := ⟨v - r, by linarith, by linarith⟩
      have hsv : Coding.circularShift r s = v := by
        apply Subtype.ext
        change Int.fract ((r : ℝ) + (v - r)) = v
        rw [Int.fract_eq_iff]
        exact ⟨unitInterval.nonneg v, by linarith, 0, by push_cast; ring⟩
      refine ⟨s, ⟨show (a : ℝ) < v - r by linarith, show (v : ℝ) - r < b by linarith⟩, ?_⟩
      exact hshift (by linarith) hsv hmin
    · have hra' : 1 ≤ (r : ℝ) + a := le_of_not_gt hra
      let α : unitInterval := ⟨r + a - 1, by linarith, by linarith⟩
      let β : unitInterval := ⟨r + b - 1, by linarith, by linarith⟩
      obtain ⟨v, hv, hmin⟩ := hdense (show α < β from show (r : ℝ) + a - 1 < r + b - 1 by linarith)
      have hvα : (r : ℝ) + a - 1 < v := hv.1
      have hvβ : (v : ℝ) < r + b - 1 := hv.2
      let s : unitInterval := ⟨v + 1 - r, by linarith, by linarith⟩
      have hsv : Coding.circularShift r s = v := by
        apply Subtype.ext
        change Int.fract ((r : ℝ) + (v + 1 - r)) = v
        rw [Int.fract_eq_iff]
        exact ⟨unitInterval.nonneg v, by linarith, 1, by push_cast; ring⟩
      refine ⟨s, ⟨show (a : ℝ) < v + 1 - r by linarith,
        show (v : ℝ) + 1 - r < b by linarith⟩, ?_⟩
      exact hshift (by linarith) hsv hmin


variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y]

/-- **Lusin's theorem**: a Borel map is continuous on a compact subset of a measurable set,
up to arbitrarily small measure. -/
theorem exists_isCompact_continuousOn (μ : Measure X) [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {g : X → Y} (hg : Measurable g) {A : Set X}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ A, IsCompact K ∧ ContinuousOn g K ∧ μ (A \ K) ≤ ε := by
  let b := countableBasis Y
  have hb : IsTopologicalBasis b := isBasis_countableBasis Y
  have : Countable b := (countable_countableBasis Y).to_subtype
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε2 b
  have hδ2 (i : b) : δ i / 2 ≠ 0 := (ENNReal.half_pos (hδ i).ne').ne'
  have hpre (i : b) : MeasurableSet (g ⁻¹' (i : Set Y)) :=
    hg ((hb.isOpen i.2).measurableSet)
  choose C hCA hCc hCμ using fun i : b =>
    (hA.inter (hpre i)).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hδ2 i)
  choose D hDA hDc hDμ using fun i : b =>
    (hA.diff (hpre i)).exists_isCompact_sdiff_lt (measure_ne_top μ _) (hδ2 i)
  obtain ⟨E, hEA, hEc, hEμ⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) hε2
  let K := E ∩ ⋂ i, (C i ∪ D i)
  refine ⟨K, fun x hx => hEA hx.1, hEc.inter_right
    (isClosed_iInter fun i => ((hCc i).union (hDc i)).isClosed), ?_, ?_⟩
  · rw [continuousOn_iff']
    intro t ht
    refine ⟨⋃ (i : b) (_ : (i : Set Y) ⊆ t), (D i)ᶜ,
      isOpen_iUnion fun i => isOpen_iUnion fun _ => (hDc i).isClosed.isOpen_compl, ?_⟩
    ext x
    constructor
    · rintro ⟨hxt, hxK⟩
      obtain ⟨v, hv, hxv, hvt⟩ := hb.exists_subset_of_mem_open hxt ht
      refine ⟨mem_iUnion₂.mpr ⟨⟨v, hv⟩, hvt, fun hxD => ?_⟩, hxK⟩
      exact (hDA ⟨v, hv⟩ hxD).2 hxv
    · rintro ⟨hxu, hxK⟩
      obtain ⟨i, hit, hxD⟩ := mem_iUnion₂.mp hxu
      have hxCD := mem_iInter.mp hxK.2 i
      rcases hxCD with hxC | hxD'
      · exact ⟨hit (hCA i hxC).2, hxK⟩
      · exact (hxD hxD').elim
  · have hsub : A \ K ⊆ (A \ E) ∪ ⋃ i : b, ((A ∩ g ⁻¹' (i : Set Y)) \ C i ∪
        (A \ g ⁻¹' (i : Set Y)) \ D i) := by
      rintro x ⟨hxA, hxK⟩
      by_cases hxE : x ∈ E
      · right
        have : ¬ ∀ i, x ∈ C i ∪ D i := fun h => hxK ⟨hxE, mem_iInter.mpr h⟩
        push Not at this
        obtain ⟨i, hi⟩ := this
        refine mem_iUnion.mpr ⟨i, ?_⟩
        by_cases hgi : g x ∈ (i : Set Y)
        · exact Or.inl ⟨⟨hxA, hgi⟩, fun h => hi (Or.inl h)⟩
        · exact Or.inr ⟨⟨hxA, hgi⟩, fun h => hi (Or.inr h)⟩
      · exact Or.inl ⟨hxA, hxE⟩
    calc
      μ (A \ K) ≤ μ (A \ E) + ∑' i : b, μ ((A ∩ g ⁻¹' (i : Set Y)) \ C i ∪
          (A \ g ⁻¹' (i : Set Y)) \ D i) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_iUnion_le _)))
      _ ≤ ε / 2 + ∑' i, δ i := by
        refine add_le_add hEμ.le (ENNReal.tsum_le_tsum fun i => ?_)
        calc
          _ ≤ μ ((A ∩ g ⁻¹' (i : Set Y)) \ C i) + μ ((A \ g ⁻¹' (i : Set Y)) \ D i) :=
            measure_union_le _ _
          _ ≤ δ i / 2 + δ i / 2 := add_le_add (hCμ i).le (hDμ i).le
          _ = δ i := ENNReal.add_halves _
      _ ≤ ε / 2 + ε / 2 := by gcongr
      _ = ε := ENNReal.add_halves _

/-- A full-measure measurable set has an image of full measure for the image law, although the
image itself need not be known to be measurable. -/
theorem ae_map_mem_image [T2Space Y] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {g : X → Y} (hg : Measurable g) {A : Set X}
    (hA : MeasurableSet A) (hAc : μ Aᶜ = 0) :
    ∀ᵐ y ∂(μ.map g), y ∈ g '' A := by
  have hε (n : ℕ) : ((n : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
  choose K hKA hKc hKg hKμ using fun n : ℕ => exists_isCompact_continuousOn μ hg hA (hε n)
  let T := ⋃ n, g '' K n
  have hT : MeasurableSet T :=
    MeasurableSet.iUnion fun n => ((hKc n).image_of_continuousOn (hKg n)).isClosed.measurableSet
  have hTA : T ⊆ g '' A := iUnion_subset fun n => image_mono (hKA n)
  have hbound (n : ℕ) : μ (g ⁻¹' Tᶜ) ≤ (n : ℝ≥0∞)⁻¹ := by
    have hsub : g ⁻¹' Tᶜ ⊆ Aᶜ ∪ (A \ K n) := by
      intro x hx
      by_cases hxA : x ∈ A
      · refine Or.inr ⟨hxA, fun hxK => hx (mem_iUnion.mpr ⟨n, x, hxK, rfl⟩)⟩
      · exact Or.inl hxA
    calc
      μ (g ⁻¹' Tᶜ) ≤ μ Aᶜ + μ (A \ K n) := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ (n : ℝ≥0∞)⁻¹ := by rw [hAc, zero_add]; exact hKμ n
  have hzero : μ (g ⁻¹' Tᶜ) = 0 :=
    le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero hbound) zero_le
  rw [ae_iff]
  apply measure_mono_null (show {y | y ∉ g '' A} ⊆ Tᶜ from fun y hy hyT => hy (hTA hyT))
  rw [Measure.map_apply hg hT.compl]
  exact hzero

end BGW.ContinuumTrees.BrownianAux
