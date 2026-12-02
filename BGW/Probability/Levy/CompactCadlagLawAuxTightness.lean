/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Levy.CompactCadlagLawAuxSemigroup
import BGW.Skorokhod.PolishTightness
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Tightness for compact càdlàg realizations

Weak continuity at zero supplies the short-time random-walk estimates in Billingsley's
step-path tightness criterion.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.Levy.CompactCadlagLaw

open BGW.Probability.RealWalk BGW.Skorokhod BGW.StableTrees

private noncomputable def zeroLaw : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac 0, inferInstance⟩

/-- Probability laws close to the zero law put most mass in a short closed interval. -/
private theorem eventually_closedBall_ge {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0) (hcont : Continuous ν)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 0, (1 / 2 : ℝ) ≤ (ν s : Measure ℝ).real {x | |x| ≤ ε} := by
  have hν0 : ν 0 = zeroLaw := Subtype.ext hzero
  have hlim : Tendsto ν (𝓝 0) (𝓝 zeroLaw) := hν0 ▸ hcont.continuousAt
  have hopen : IsOpen {x : ℝ | |x| < ε} := isOpen_lt continuous_abs continuous_const
  have hzeroMass : (zeroLaw : Measure ℝ) {x : ℝ | |x| < ε} = 1 := by
    simp [zeroLaw, hε]
  have hb := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hopen
  rw [hzeroMass] at hb
  filter_upwards [eventually_lt_of_lt_liminf
    ((show (1 / 2 : ℝ≥0∞) < 1 by norm_num).trans_le hb)] with s hs
  have hs' : ENNReal.ofReal (1 / 2 : ℝ) < (ν s : Measure ℝ) {x | |x| < ε} := by
    simpa using hs
  have hreal : (1 / 2 : ℝ) < (ν s : Measure ℝ).real {x | |x| < ε} :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (measure_ne_top _ _)).mp hs'
  exact hreal.le.trans
    (measureReal_mono (fun (x : ℝ) hx => show |x| ≤ ε from le_of_lt hx)
      (measure_ne_top _ _))

/-- A weakly continuous semigroup has small terminal tails on a whole neighborhood of zero. -/
private theorem eventually_tail_le {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0) (hcont : Continuous ν)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ) (hq : 0 < q) :
    ∀ᶠ s in 𝓝 0, (ν s : Measure ℝ).real {x | ε < |x|} ≤ q := by
  have hν0 : ν 0 = zeroLaw := Subtype.ext hzero
  have hlim : Tendsto ν (𝓝 0) (𝓝 zeroLaw) := hν0 ▸ hcont.continuousAt
  have hclosed : IsClosed {x : ℝ | ε ≤ |x|} :=
    isClosed_le continuous_const continuous_abs
  have hb := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hclosed
  have hzeroMass : (zeroLaw : Measure ℝ) {x : ℝ | ε ≤ |x|} = 0 := by
    simp [zeroLaw, hε]
  rw [hzeroMass] at hb
  filter_upwards [eventually_lt_of_limsup_lt
    (hb.trans_lt (ENNReal.ofReal_pos.mpr hq))] with s hs
  have hmass : ((ν s : Measure ℝ) {x | ε < |x|}) ≤ ENNReal.ofReal q :=
    (measure_mono (fun (x : ℝ) hx => show ε ≤ |x| from le_of_lt hx)).trans hs.le
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
    (ENNReal.toReal_ofReal hq.le)

/-- Uniform short-time maximal-tail estimate for the semigroup approximation. -/
theorem small_maxTail {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) :
    ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k : ℕ,
      (k : ℝ) ≤ δ * m + 2 → maxTail (ν (1 / (m : ℝ≥0))) k ε ≤ η := by
  intro ε hε η hη
  have hevent := (eventually_closedBall_ge hzero hcont (ε / 2) (half_pos hε)).and
    (eventually_tail_le hzero hcont (ε / 2) (half_pos hε) (η / 2) (half_pos hη))
  obtain ⟨a, ha, haevent⟩ := Metric.mem_nhds_iff.mp hevent
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / a)
  refine ⟨a / 4, by positivity, N, fun m hm k hk => ?_⟩
  have hmgt : 4 / a < (m : ℝ) := hN.trans_le (by exact_mod_cast hm)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := (by positivity : (0 : ℝ) < 4 / a).trans hN
    exact_mod_cast this
  have hmposNat : 0 < m := lt_of_lt_of_le hNpos hm
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hmposNat
  have hktime : (k : ℝ) / m < a := by
    have htwo : 2 / (m : ℝ) < a / 2 := by
      have hmul : (4 : ℝ) < a * m := by simpa [mul_comm] using (div_lt_iff₀ ha).mp hmgt
      apply (div_lt_iff₀ hmpos).2
      nlinarith
    calc
      (k : ℝ) / m ≤ (a / 4 * m + 2) / m := div_le_div_of_nonneg_right hk hmpos.le
      _ = a / 4 + 2 / m := by field_simp
      _ < a := by linarith
  have hlocal {j : ℕ} (hj : (j : ℝ) / m < a) :
      (1 / 2 : ℝ) ≤ (ν ((j : ℝ≥0) / m) : Measure ℝ).real {x | |x| ≤ ε / 2} ∧
        (ν ((j : ℝ≥0) / m) : Measure ℝ).real {x | ε / 2 < |x|} ≤ η / 2 := by
    have hdist : dist ((j : ℝ≥0) / m) 0 < a := by
      rw [NNReal.dist_eq]
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) / m)] using hj
    exact haevent hdist
  have hklocal := hlocal hktime
  have hsafe : ∀ j ≤ k, (1 / 2 : ℝ) ≤
      (sumLaw (ν (1 / (m : ℝ≥0))) j : Measure ℝ).real {x | |x| ≤ ε / 2} := by
    intro j hj
    rw [sumLaw_semigroup hzero hadd]
    have hjtime : (j : ℝ) / m < a :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by exact_mod_cast hj) hmpos.le) hktime
    have heq : j • (1 / (m : ℝ≥0)) = (j : ℝ≥0) / m := by
      simp [nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (hlocal hjtime).1
  calc
    maxTail (ν (1 / (m : ℝ≥0))) k ε =
        maxTail (ν (1 / (m : ℝ≥0))) k (2 * (ε / 2)) := by ring_nf
    _ ≤ 2 * (sumLaw (ν (1 / (m : ℝ≥0))) k : Measure ℝ).real {x | ε / 2 < |x|} :=
      maximal_le_two_mul_tail _ _ _ hsafe
    _ = 2 * (ν (k • (1 / (m : ℝ≥0))) : Measure ℝ).real {x | ε / 2 < |x|} := by
      rw [sumLaw_semigroup hzero hadd]
    _ ≤ 2 * (η / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
      have heq : k • (1 / (m : ℝ≥0)) = (k : ℝ≥0) / m := by
        simp [nsmul_eq_mul, div_eq_mul_inv, mul_comm]
      rw [heq]
      exact hklocal.2
    _ = η := by ring

/-- Continuity gives one tail bound for all semigroup laws on a finite time horizon. -/
private theorem exists_uniform_horizon_tail {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hcont : Continuous ν) {T : ℝ≥0} {q : ℝ} (hq : 0 < q) :
    ∃ R > 0, ∀ s ∈ Set.Icc 0 T, (ν s : Measure ℝ).real {x | R < |x|} ≤ q := by
  have hcompact : IsCompact (ν '' Set.Icc 0 T) :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).image_of_continuousOn
      hcont.continuousOn
  have ht := MeasureTheory.isTightMeasureSet_of_isCompact_closure
    hcompact.closure
  have heq : {μ : Measure ℝ | ∃ p : ProbabilityMeasure ℝ,
      p ∈ ν '' Set.Icc 0 T ∧ (p : Measure ℝ) = μ} =
      (fun s => (ν s : Measure ℝ)) '' Set.Icc 0 T := by
    ext μ
    constructor
    · rintro ⟨p, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨ν s, ⟨s, hs, rfl⟩, rfl⟩
  rw [heq] at ht
  have htail := MeasureTheory.tendsto_measure_norm_gt_of_isTightMeasureSet ht
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1
    (htail.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hq)))
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun s hs => ?_⟩
  have hmem : (ν s : Measure ℝ) ∈ (fun u => (ν u : Measure ℝ)) '' Set.Icc 0 T :=
    ⟨s, hs, rfl⟩
  have hle : (ν s : Measure ℝ) {x | max R₀ 1 < ‖x‖} ≤
      ⨆ μ ∈ (fun u => (ν u : Measure ℝ)) '' Set.Icc 0 T, μ {x | max R₀ 1 < ‖x‖} :=
    le_iSup_of_le _ (le_iSup_of_le hmem le_rfl)
  have hmass := hle.trans (hR₀ (max R₀ 1) (le_max_left _ _)).le
  rw [measureReal_def]
  simpa only [Real.norm_eq_abs] using
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq
      (ENNReal.toReal_ofReal hq.le)

/-- Ottaviani's estimate over the whole horizon, using uniform tails on the compact time range. -/
theorem horizon_maxTail {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) :
    ∀ η > 0, ∃ K > 0, ∀ m : ℕ, 0 < m →
      maxTail (ν (1 / (m : ℝ≥0))) ⌊(m : ℝ) * T⌋₊ K ≤ η := by
  intro η hη
  let q := min (η / 2) (1 / 2 : ℝ)
  have hq : 0 < q := lt_min (by positivity) (by norm_num)
  obtain ⟨R, hR, htail⟩ := exists_uniform_horizon_tail hcont (T := T) (q := q) hq
  refine ⟨2 * R, by positivity, fun m hm => ?_⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have htime {j : ℕ} (hj : j ≤ ⌊(m : ℝ) * T⌋₊) : (j : ℝ≥0) / m ∈ Set.Icc 0 T := by
    constructor
    · exact bot_le
    · apply (div_le_iff₀ hmpos).2
      calc
        (j : ℝ) ≤ (⌊(m : ℝ) * T⌋₊ : ℝ) := by exact_mod_cast hj
        _ ≤ (m : ℝ) * T := Nat.floor_le (by positivity)
        _ = (T : ℝ) * m := by ring
  have htail' {j : ℕ} (hj : j ≤ ⌊(m : ℝ) * T⌋₊) :
      (sumLaw (ν (1 / (m : ℝ≥0))) j : Measure ℝ).real {x | R < |x|} ≤ q := by
    have heq : j • (1 / (m : ℝ≥0)) = (j : ℝ≥0) / m := by
      simp [nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [sumLaw_semigroup hzero hadd, heq]
    exact htail _ (htime hj)
  have hsafe : ∀ j ≤ ⌊(m : ℝ) * T⌋₊,
      (1 / 2 : ℝ) ≤ (sumLaw (ν (1 / (m : ℝ≥0))) j : Measure ℝ).real {x | |x| ≤ R} := by
    intro j hj
    have htailj := htail' hj
    have hcompl : {x : ℝ | |x| ≤ R} = {x | R < |x|}ᶜ := by ext; simp
    rw [hcompl, measureReal_compl (measurableSet_lt measurable_const (by fun_prop)),
      probReal_univ]
    linarith [min_le_right (η / 2) (1 / 2 : ℝ)]
  have hmax := maximal_le_two_mul_tail (ν (1 / (m : ℝ≥0)))
    ⌊(m : ℝ) * T⌋₊ R hsafe
  calc
    maxTail (ν (1 / (m : ℝ≥0))) ⌊(m : ℝ) * T⌋₊ (2 * R) ≤
        2 * (sumLaw (ν (1 / (m : ℝ≥0))) ⌊(m : ℝ) * T⌋₊ :
          Measure ℝ).real {x | R < |x|} := hmax
    _ ≤ 2 * q := mul_le_mul_of_nonneg_left (htail' le_rfl) (by norm_num)
    _ ≤ η := by nlinarith [min_le_left (η / 2) (1 / 2 : ℝ)]

/-- Eventual compact containment of the approximating path laws. -/
theorem stepPath_bounded_eventually {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∀ η > 0, ∃ K : Set ℝ, Bornology.IsBounded K ∧ ∃ N : ℕ, ∀ m ≥ N,
      (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m :
        Measure (D (T : ℝ) ℝ)) {f | ∃ t, f t ∉ K} ≤ ENNReal.ofReal η := by
  intro η hη
  obtain ⟨K, hK, htail⟩ := horizon_maxTail hzero hadd hcont T η hη
  refine ⟨Set.Icc (-K) K, Metric.isBounded_Icc _ _, 1, fun m hm => ?_⟩
  have hm : 0 < m := hm
  have hbound := stepPathLaw_not_mem_Icc_le (ν (1 / (m : ℝ≥0))) hT
    (fun _ => (1 : ℝ)) m (by simp) K
  calc
    _ ≤ ENNReal.ofReal
        (maxTail (ν (1 / (m : ℝ≥0))) ⌊(m : ℝ) * T⌋₊ (K * 1)) := hbound
    _ ≤ ENNReal.ofReal η := by
      apply ENNReal.ofReal_le_ofReal
      simpa using htail m hm

/-- Eventual control of the càdlàg modulus for the semigroup approximation. -/
theorem stepPath_modulus_eventually {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∀ ε > 0, ∀ η > 0, ∃ δ : ℝ, 0 < δ ∧ δ < (T : ℝ) ∧ ∃ N : ℕ, ∀ m ≥ N,
      (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m :
        Measure (D (T : ℝ) ℝ)) {f | ε < cadlagModulus f δ} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  let e := ε / 8
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨a, ha, Nsafe, hsafe⟩ := small_maxTail hzero hadd hcont e he (1 / 2) (by norm_num)
  let C := 2 * (2 * T / a + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  let q := η / (2 * (C + 2))
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨α, hα, Nshort, hshort⟩ := small_maxTail hzero hadd hcont e he q hq
  let δ := min (α / 4) (T / 8)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδα : δ ≤ α / 4 := min_le_left _ _
  have hδT4 : 4 * δ < T := by
    have hδT : δ ≤ T / 8 := min_le_right _ _
    dsimp [δ] at hδT ⊢
    nlinarith [hT]
  have hδT : δ < T := by linarith
  have hδT2 : 2 * δ ≤ T := by linarith
  let L := fun n : ℕ => ⌊a * (n : ℝ)⌋₊
  have hLtop : Tendsto L atTop atTop := by
    simpa [L] using tendsto_nat_floor_mul_atTop a ha
  obtain ⟨NL, hNL⟩ := Filter.eventually_atTop.1
    (hLtop.eventually (Filter.eventually_ge_atTop 2))
  have hαtop : Tendsto (fun n : ℕ => α * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_natCast_atTop_atTop
  obtain ⟨Nα, hNα⟩ := Filter.eventually_atTop.1
    (hαtop.eventually (Filter.eventually_ge_atTop 2))
  let N := max 1 (max Nsafe (max Nshort (max NL Nα)))
  refine ⟨δ, hδpos, hδT, N, ?_⟩
  intro n hn
  have hnOne : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnSafe : Nsafe ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnShort : Nshort ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnL : NL ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn)))
  have hnα : Nα ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hn)))
  let B : ℕ → ℝ := fun _ => 1
  have hnB : 0 < B n := by simp [B]
  let M := ⌊(n : ℝ) * T⌋₊
  let Lₙ := L n
  let mclose := ⌈2 * (n : ℝ) * δ + 2⌉₊
  let minitial := ⌊2 * (n : ℝ) * δ⌋₊
  let mterminal := ⌊(n : ℝ) * T⌋₊ - ⌊(n : ℝ) * (T - 2 * δ)⌋₊
  have hLnat : 2 ≤ Lₙ := hNL n hnL
  have hLcast : 2 ≤ (Lₙ : ℝ) := by exact_mod_cast hLnat
  have han : 2 ≤ a * (n : ℝ) := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hLlower : a * (n : ℝ) / 2 ≤ (Lₙ : ℝ) := by
    have hfloor : a * (n : ℝ) - 1 < (Lₙ : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.sub_one_lt_floor _
    nlinarith
  have hLsafe : (Lₙ : ℝ) ≤ a * (n : ℝ) + 2 := by
    have hfloor : (Lₙ : ℝ) ≤ a * (n : ℝ) := by
      dsimp [Lₙ, L]
      exact Nat.floor_le (by positivity)
    linarith
  have hsafeN : maxTail (ν (1 / (n : ℝ≥0))) Lₙ (e * B n) ≤ 1 / 2 := by
    simpa [B] using hsafe n hnSafe Lₙ hLsafe
  have hαn : 2 ≤ α * (n : ℝ) := hNα n hnα
  have hshort_bound (m : ℕ) (hm : (m : ℝ) ≤ α * (n : ℝ) + 2) :
      maxTail (ν (1 / (n : ℝ≥0))) m (e * B n) ≤ q := by
    simpa [B] using hshort n hnShort m hm
  have hMupper : (M : ℝ) ≤ (n : ℝ) * T := by
    dsimp [M]
    exact Nat.floor_le (by positivity)
  have hLpos : 0 < (Lₙ : ℝ) := by positivity
  have hratio : (M : ℝ) / (Lₙ : ℝ) ≤ 2 * T / a := by
    apply (div_le_iff₀ hLpos).2
    calc
      (M : ℝ) ≤ (n : ℝ) * T := hMupper
      _ = (2 * T / a) * (a * (n : ℝ) / 2) := by field_simp [ha.ne']
      _ ≤ (2 * T / a) * (Lₙ : ℝ) :=
        mul_le_mul_of_nonneg_left hLlower (le_of_lt (by positivity))
  have hfactor : 2 * ((M : ℝ) / (Lₙ : ℝ) + 1) ≤ C := by
    dsimp [C]
    linarith
  have hcloseLen : (mclose : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hceil := Nat.ceil_le_floor_add_one (2 * (n : ℝ) * δ + 2)
    have hfloor :
        (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) ≤ 2 * (n : ℝ) * δ + 2 :=
      Nat.floor_le (by positivity)
    have hceilCast : (mclose : ℝ) ≤ 2 * (n : ℝ) * δ + 3 := by
      calc
        (mclose : ℝ) ≤ (⌊2 * (n : ℝ) * δ + 2⌋₊ : ℝ) + 1 := by
          dsimp [mclose]
          exact_mod_cast hceil
        _ ≤ 2 * (n : ℝ) * δ + 3 := by linarith
    nlinarith [hδα, hαn, hceilCast]
  have hinitialLen : (minitial : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hfloor : (minitial : ℝ) ≤ 2 * (n : ℝ) * δ := by
      dsimp [minitial]
      exact Nat.floor_le (by positivity)
    nlinarith [hδα, hαn]
  have hterminalLen : (mterminal : ℝ) ≤ α * (n : ℝ) + 2 := by
    have hbound := floor_sub_floor_le n hδpos.le hδT2
    dsimp [mterminal] at hbound ⊢
    nlinarith [hbound, hδα, hαn]
  have hclose :
      (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
        {ω | closeExit M (e * B n) mclose ω} ≤ C * q := by
    calc
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * maxTail (ν (1 / (n : ℝ≥0))) mclose (e * B n) :=
        measure_closeExit_le_of_safe (ν (1 / (n : ℝ≥0))) (mul_pos he hnB) (by omega)
          hsafeN mclose
      _ ≤ 2 * ((M : ℝ) / Lₙ + 1) * q :=
        mul_le_mul_of_nonneg_left (hshort_bound mclose hcloseLen) (by positivity)
      _ ≤ C * q := mul_le_mul_of_nonneg_right hfactor hq.le
  have hinitial :
      (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
        {ω | initialBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (ν (1 / (n : ℝ≥0))) minitial (e * B n) :=
        measureReal_initialBad_le (ν (1 / (n : ℝ≥0))) T n hnB
      _ ≤ q := hshort_bound minitial hinitialLen
  have hterminal :
      (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
        {ω | terminalBad T n (B n) e δ ω} ≤ q := by
    calc
      _ ≤ maxTail (ν (1 / (n : ℝ≥0))) mterminal (e * B n) :=
        measureReal_terminalBad_le (ν (1 / (n : ℝ≥0))) (T := T) n hnB hδpos.le hδT2
      _ ≤ q := hshort_bound mterminal hterminalLen
  have hsum :
      (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
          {ω | closeExit M (e * B n) mclose ω} +
        (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
          {ω | initialBad T n (B n) e δ ω} +
        (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
          {ω | terminalBad T n (B n) e δ ω} ≤ η := by
    calc
      _ ≤ C * q + q + q := add_le_add (add_le_add hclose hinitial) hterminal
      _ = η / 2 := by dsimp [q]; field_simp; ring
      _ ≤ η := by linarith
  have hmod := stepPathLaw_modulus_le (ν (1 / (n : ℝ≥0))) hT B hnOne hnB he hδpos hδT4
  have hsubset : {f : D T ℝ | ε < cadlagModulus f δ} ⊆
      {f | 4 * e < cadlagModulus f δ} := by
    intro f hf
    have heps : 4 * e < ε := by dsimp [e]; linarith
    exact lt_trans heps hf
  calc
    _ ≤ (stepPathLaw (ν (1 / (n : ℝ≥0))) T B n : Measure (D T ℝ))
        {f | 4 * e < cadlagModulus f δ} :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal
        ((iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
            {ω | closeExit M (e * B n) mclose ω} +
          (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
            {ω | initialBad T n (B n) e δ ω} +
          (iidLaw (ν (1 / (n : ℝ≥0))) : Measure (ℕ → ℝ)).real
            {ω | terminalBad T n (B n) e δ ω}) := by
      simpa [M, mclose, e] using hmod
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hsum


/-- The approximating step-path laws are tight in the Skorokhod space. -/
theorem isTightMeasureSet_stepPathLaw {ν : ℝ≥0 → ProbabilityMeasure ℝ}
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    IsTightMeasureSet (Set.range fun (m : ℕ) =>
      (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m :
        Measure (D (T : ℝ) ℝ))) := by
  apply BGW.Skorokhod.isTightMeasureSet_of_cadlagModulus_eventually
    (fun (m : ℕ) => (stepPathLaw (ν (1 / (m : ℝ≥0))) (T : ℝ) (fun _ => 1) m :
      Measure (D (T : ℝ) ℝ)))
  · intro (m : ℕ)
    exact isTightMeasureSet_stepPathLaw_singleton _ _ _ _
  · exact stepPath_bounded_eventually hzero hadd hcont T hT
  · exact stepPath_modulus_eventually hzero hadd hcont T hT

end BGW.Probability.Levy.CompactCadlagLaw
