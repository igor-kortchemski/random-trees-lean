/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxWeightedExit
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitPower
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxExitMoments
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxBoxMoment
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLowerExit
import all BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxLiuLaw

/-!
# The top moment of the exit weight

Implementation helpers for the subcritical fixed-start AHZ asymptotic: [AidekonHuZindy2013],
Lemma 19(iii), for the subcritical d-ary law, whose exponential moments are finite on `[0, 1)`.
With `k = ⌊ρ₊ / ρ₋⌋ + 1`, the exit weight `G_L = Σ_{u ∈ H(L)} exp (ρ₋ (V(u) - L))` satisfies
`E_x G_L^k ≤ C exp (ρ₊ (x - L))` for `0 ≤ x ≤ L`. The first moment is at most
`exp (ρ₋ (x - L))` (harmonic `ρ₋`-exponential). The moments of order `2 ≤ j < k` are bounded by
`C_j (exp (b_j (x - L)) + exp (j ρ₋ (x - L)))`, `b_j = min (j ρ₋) θ̄` with
`θ̄ ∈ (max (ρ₋, ρ₊ - ρ₋), ρ₊)`, by exponential supersolutions with a deficit; the cross terms of
the moment recursion of `SubcriticalFixedStartAHZAuxExitPower` are bounded by exponential moments
below one. The top moment uses the kinked supersolutions of `SubcriticalFixedStartAHZAuxBoxMoment`
at the integer levels of the box, with the source exponent `min (b_{k-1} + ρ₋) (k ρ₋) > ρ₊`, plus
the exit term `exp (k ρ₋ (x - L))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite SubcriticalProgenyEstimatesAux

/-! ## Exponential integrals in the shifted variable -/

private theorem exp_mul_le_of_le {a b y : ℝ} (hab : b ≤ a) (hy : y ≤ 0) :
    Real.exp (a * y) ≤ Real.exp (b * y) :=
  Real.exp_le_exp.mpr (by nlinarith)

private theorem lintegral_exp_sub (R : Measure Reproduction) [IsProbabilityMeasure R] {a : ℝ}
    (ha : 0 ≤ a) (θ x L : ℝ) :
    (∫⁻ u, ENNReal.ofReal (a * Real.exp (θ * (x + u - L))) ∂intensity R) =
      ENNReal.ofReal (a * Real.exp (θ * (x - L))) * exponentialIntensity R θ := by
  have e : ∀ y : ℝ, θ * (x + y - L) = θ * (x - L + y) := fun y => by ring
  simp only [e]
  exact lintegral_ofReal_mul_exp R ha θ (x - L)

/-- The cross terms of a sum of two exponential bounds and one exponential bound, over ordered
pairs of distinct root children. -/
private theorem cross_sub_le {R : Measure Reproduction} [IsProbabilityMeasure R] {d : ℕ}
    (hR : R.map Prod.fst = Measure.dirac d) {a θa θb r : ℝ} (ha : 0 ≤ a) (hθa : 0 ≤ θa)
    (hθb : 0 ≤ θb) (hr : 0 ≤ r) (x L : ℝ) :
    (∫⁻ ρ, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      (ENNReal.ofReal (a * Real.exp (θa * (x + ρ.2 i.val - L))) +
        ENNReal.ofReal (a * Real.exp (θb * (x + ρ.2 i.val - L)))) *
      ENNReal.ofReal (Real.exp (r * (x + ρ.2 i'.val - L))) ∂R) ≤
    ENNReal.ofReal (a * Real.exp ((θa + r) * (x - L))) * (2 * d) *
        exponentialIntensity R (θa + r) +
      ENNReal.ofReal (a * Real.exp ((θb + r) * (x - L))) * (2 * d) *
        exponentialIntensity R (θb + r) := by
  have e : ∀ θ y : ℝ, θ * (x + y - L) = θ * (x - L + y) := fun θ y => by ring
  simp only [e]
  have hsplit : ∀ ρ : Reproduction, (∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
      (ENNReal.ofReal (a * Real.exp (θa * (x - L + ρ.2 i.val))) +
        ENNReal.ofReal (a * Real.exp (θb * (x - L + ρ.2 i.val)))) *
      ENNReal.ofReal (Real.exp (r * (x - L + ρ.2 i'.val)))) =
      (∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
        ENNReal.ofReal (a * Real.exp (θa * (x - L + ρ.2 i.val))) *
          ENNReal.ofReal (1 * Real.exp (r * (x - L + ρ.2 i'.val)))) +
      ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
        ENNReal.ofReal (a * Real.exp (θb * (x - L + ρ.2 i.val))) *
          ENNReal.ofReal (1 * Real.exp (r * (x - L + ρ.2 i'.val))) := by
    intro ρ
    simp only [one_mul, add_mul, Finset.sum_add_distrib]
  refine (lintegral_congr hsplit).trans_le ?_
  rw [lintegral_add_left (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _
    fun i' _ => (by fun_prop : Measurable fun ρ : Reproduction =>
      ENNReal.ofReal (a * Real.exp (θa * (x - L + ρ.2 i.val))) *
        ENNReal.ofReal (1 * Real.exp (r * (x - L + ρ.2 i'.val)))))]
  exact add_le_add
    ((lintegral_cross_le hR ha zero_le_one hθa hr (x - L)).trans_eq (by rw [mul_one]))
    ((lintegral_cross_le hR ha zero_le_one hθb hr (x - L)).trans_eq (by rw [mul_one]))

private theorem two_mul_natCast_eq (d : ℕ) : (2 * (d : ℝ≥0∞)) = ENNReal.ofReal (2 * d) := by
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

private theorem ofReal_mul3 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (E : ℝ) :
    ENNReal.ofReal A * ENNReal.ofReal B * ENNReal.ofReal E = ENNReal.ofReal (A * B * E) := by
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg hA hB)]

/-! ## The moment induction for an abstract law -/

set_option maxHeartbeats 1000000 in
-- The moment induction is one long proof with many explicit exponential estimates.
/-- An integer moment `k > ρ₊ / ρ₋` of the weighted exit sums from `[0, L]` into `(L, ∞)` with
weight `exp (ρ₋ (y - L))` is at most `C exp (ρ₊ (x - L))` for `0 ≤ x ≤ L`, for a law with
deterministic litters whose exponential intensity is at most one at `ρ₋` and `ρ₊`, below one
between them, finite on `[0, 1)`, and charges `[2, ∞)`. -/
private theorem exists_lintegral_iSup_wExitSum_pow_le {R : Measure Reproduction}
    [IsProbabilityMeasure R] {d : ℕ} (hR : R.map Prod.fst = Measure.dirac d) {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) (hsum : r + s < 1)
    (hEm : exponentialIntensity R r ≤ 1) (hEp : exponentialIntensity R s ≤ 1)
    (hinner : ∀ θ, r < θ → θ < s → exponentialIntensity R θ < 1)
    (hfin : ∀ θ, 0 ≤ θ → θ < 1 → exponentialIntensity R θ ≠ ⊤)
    (hdef : intensity R (Ici 2) ≠ 0) :
    ∃ k : ℕ, s / r < k ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ L x : ℝ, 0 ≤ x → x ≤ L →
      ∫⁻ ω, (⨆ n, wExitSum (Icc 0 L) (Ioi L)
          (fun y => ENNReal.ofReal (Real.exp (r * (y - L)))) n x ω) ^ k ∂fieldLaw R ≤
        ENNReal.ofReal (C * Real.exp (s * (x - L))) := by
  classical
  -- Exponential moments as reals.
  set e : ℝ → ℝ := fun θ => (exponentialIntensity R θ).toReal with he
  have he0 (θ : ℝ) : 0 ≤ e θ := ENNReal.toReal_nonneg
  have heq (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
      exponentialIntensity R θ = ENNReal.ofReal (e θ) :=
    (ENNReal.ofReal_toReal (hfin θ h0 h1)).symm
  have hle1 (θ : ℝ) (h1 : r ≤ θ) (h2 : θ ≤ s) : exponentialIntensity R θ ≤ 1 := by
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hinner θ h1 h2).le
      · rw [h2]
        exact hEp
    · rw [← h1]
      exact hEm
  have helt (θ : ℝ) (h1 : r < θ) (h2 : θ < s) : e θ < 1 := by
    have h := ENNReal.toReal_strict_mono ENNReal.one_ne_top (hinner θ h1 h2)
    rw [ENNReal.toReal_one] at h
    exact h
  -- The order `k = m + 1`.
  have hp1 : 1 < s / r := by
    rw [lt_div_iff₀ hr]
    linarith
  obtain ⟨m, hm1, hmlo, hmhi⟩ : ∃ m : ℕ, 1 ≤ m ∧ s < ((m : ℝ) + 1) * r ∧ (m : ℝ) * r ≤ s := by
    refine ⟨⌊s / r⌋₊, Nat.le_floor ?_, ?_, ?_⟩
    · rw [Nat.cast_one]
      exact hp1.le
    · have h := Nat.lt_floor_add_one (s / r)
      rwa [div_lt_iff₀ hr] at h
    · have h := Nat.floor_le (div_nonneg (hr.trans hrs).le hr.le)
      rwa [le_div_iff₀ hr] at h
  have hkr1 : ((m : ℝ) + 1) * r < 1 := by nlinarith
  refine ⟨m + 1, ?_, ?_⟩
  · push_cast
    rwa [div_lt_iff₀ hr]
  -- The cut `θ` and the exponents `b j = min (j r) θ`.
  have hμ0 : 0 < min r (s - r) := lt_min hr (by linarith)
  have hμ1 : min r (s - r) ≤ r := min_le_left _ _
  have hμ2 : min r (s - r) ≤ s - r := min_le_right _ _
  obtain ⟨θ, hθr, hθs, hθsr⟩ : ∃ θ : ℝ, r < θ ∧ θ < s ∧ s < θ + r :=
    ⟨s - min r (s - r) / 2, by linarith, by linarith, by linarith⟩
  set b : ℕ → ℝ := fun j => min ((j : ℝ) * r) θ with hb
  have hb_le (j : ℕ) : b j ≤ (j : ℝ) * r := min_le_left _ _
  have hb_leθ (j : ℕ) : b j ≤ θ := min_le_right _ _
  have hb1 : b 1 = r := by
    simp only [hb, Nat.cast_one, one_mul]
    exact min_eq_left hθr.le
  have hb_ge (j : ℕ) (hj : 1 ≤ j) : r ≤ b j := by
    refine le_min ?_ hθr.le
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hb_gt (j : ℕ) (hj : 2 ≤ j) : r < b j := by
    refine lt_min ?_ hθr
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  have hb_succ (j : ℕ) : b (j + 1) ≤ b j + r := by
    simp only [hb]
    push_cast
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by linarith)
  -- The weight and the moment profiles.
  set w : ℝ → ℝ → ℝ≥0∞ := fun L y => ENNReal.ofReal (Real.exp (r * (y - L))) with hw
  have hwm (L : ℝ) : Measurable (w L) := by
    simp only [hw]
    fun_prop
  set M : ℕ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun j C L z =>
    ENNReal.ofReal (C * Real.exp (b j * (z - L))) +
      ENNReal.ofReal (C * Real.exp ((j : ℝ) * r * (z - L))) with hM
  have hMm (j : ℕ) (C L : ℝ) : Measurable (M j C L) := by
    simp only [hM]
    fun_prop
  have hdisj (L : ℝ) : Disjoint (Icc (0 : ℝ) L) (Ioi L) :=
    Set.disjoint_left.mpr fun y hy hy' => absurd hy.2 (not_le.mpr hy')
  -- The first moment.
  have hfirst (L : ℝ) (n : ℕ) (z : ℝ) :
      (∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) (w L) n z ω ∂fieldLaw R) ≤ w L z := by
    refine lintegral_wExitSum_le hR measurableSet_Icc measurableSet_Ioi (hwm L)
      (fun y _ => le_rfl) (fun y _ => ?_) (fun y hy hy' => absurd hy.2 (not_le.mpr hy')) n z
    have h := lintegral_exp_sub R zero_le_one r y L
    simp only [one_mul] at h
    simp only [hw]
    rw [h]
    calc ENNReal.ofReal (Real.exp (r * (y - L))) * exponentialIntensity R r ≤
          ENNReal.ofReal (Real.exp (r * (y - L))) * 1 := mul_le_mul_right hEm _
      _ = _ := mul_one _
  -- The source of the moment recursion from the `j`-th moment.
  have hsrc (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ m) (C : ℝ) (hC : 0 ≤ C) (L x : ℝ) (hxL : x ≤ L)
      (β : ℝ) (hβ1 : β ≤ b j + r) (hβ2 : β ≤ (j : ℝ) * r + r) :
      momentConstant d j * ∫⁻ ρ, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
        M j C L (x + ρ.2 i.val) * w L (x + ρ.2 i'.val) ∂R ≤
      ENNReal.ofReal ((momentConstant d j).toReal *
        (C * (2 * d) * e (b j + r) + C * (2 * d) * e ((j : ℝ) * r + r)) *
          Real.exp (β * (x - L))) := by
    have hxL' : x - L ≤ 0 := by linarith
    have hjr : (j : ℝ) * r + r < 1 := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      nlinarith
    have hbj := hb_ge j hj
    have hbj' := hb_le j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hcross := cross_sub_le hR hC (by linarith : 0 ≤ b j)
      (mul_nonneg hj0 hr.le) hr.le x L
    rw [heq (b j + r) (by linarith) (by linarith), heq ((j : ℝ) * r + r) (by positivity) hjr,
      two_mul_natCast_eq, ofReal_mul3 (by positivity) (by positivity),
      ofReal_mul3 (by positivity) (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (he0 _))
        (mul_nonneg (by positivity) (he0 _))] at hcross
    obtain ⟨mc, hmc0, hmc⟩ : ∃ mc : ℝ, 0 ≤ mc ∧ momentConstant d j = ENNReal.ofReal mc :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (momentConstant_ne_top d j)).symm⟩
    rw [hmc, ENNReal.toReal_ofReal hmc0]
    refine (mul_le_mul_right hcross _).trans ?_
    rw [← ENNReal.ofReal_mul hmc0]
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp ((b j + r) * (x - L)) ≤ Real.exp (β * (x - L)) :=
      exp_mul_le_of_le hβ1 hxL'
    have h2 : Real.exp (((j : ℝ) * r + r) * (x - L)) ≤ Real.exp (β * (x - L)) :=
      exp_mul_le_of_le hβ2 hxL'
    have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
    have hA : C * Real.exp ((b j + r) * (x - L)) * (2 * d) * e (b j + r) ≤
        C * (2 * d) * e (b j + r) * Real.exp (β * (x - L)) := by
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hC hd0) (he0 (b j + r)))
      linarith
    have hB : C * Real.exp (((j : ℝ) * r + r) * (x - L)) * (2 * d) * e ((j : ℝ) * r + r) ≤
        C * (2 * d) * e ((j : ℝ) * r + r) * Real.exp (β * (x - L)) := by
      have := mul_le_mul_of_nonneg_left h2
        (mul_nonneg (mul_nonneg hC hd0) (he0 ((j : ℝ) * r + r)))
      linarith
    have := mul_le_mul_of_nonneg_left (add_le_add hA hB) hmc0
    linarith
  -- The intermediate moments.
  have hlower : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, ∀ (n : ℕ) (z : ℝ),
      (∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) (w L) n z ω ^ j ∂fieldLaw R) ≤ M j C L z := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      refine ⟨1, le_rfl, fun L n z => ?_⟩
      simp only [pow_one]
      refine (hfirst L n z).trans ?_
      simp only [hw, hM, hb1, Nat.cast_one, one_mul]
      exact le_add_right le_rfl
    | succ j hj ih =>
      intro hjm
      obtain ⟨C, hC1, hC⟩ := ih (by omega)
      have hb'r : r < b (j + 1) := hb_gt (j + 1) (by omega)
      have hb's : b (j + 1) < s := (hb_leθ _).trans_lt hθs
      have heb' := helt _ hb'r hb's
      set K := (momentConstant d j).toReal *
        (C * (2 * d) * e (b j + r) + C * (2 * d) * e ((j : ℝ) * r + r)) with hK
      have hK0 : 0 ≤ K := by
        have := he0 (b j + r)
        have := he0 ((j : ℝ) * r + r)
        have : (0 : ℝ) ≤ (momentConstant d j).toReal := ENNReal.toReal_nonneg
        have : (0 : ℝ) ≤ C := by linarith
        positivity
      set C' := max C (K / (1 - e (b (j + 1)))) with hC'
      have hC'1 : 1 ≤ C' := hC1.trans (le_max_left _ _)
      have hC'K : K ≤ C' * (1 - e (b (j + 1))) := by
        have h := le_max_right C (K / (1 - e (b (j + 1))))
        rwa [div_le_iff₀ (by linarith)] at h
      refine ⟨C', hC'1, fun L n z => ?_⟩
      refine lintegral_wExitSum_pow_le hR measurableSet_Icc measurableSet_Ioi (hdisj L) (hwm L)
        (by omega : j ≠ 0) (hwm L) (hMm j C L) (hMm (j + 1) C' L)
        (fun n z => hfirst L n z) (fun n z => hC L n z) (fun y _ => ?_) (fun x hx => ?_) n z
      · -- the exit set
        simp only [hw, hM]
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
        have e1 : ((j + 1 : ℕ) : ℝ) * (r * (y - L)) = ((j + 1 : ℕ) : ℝ) * r * (y - L) := by ring
        rw [e1]
        exact le_mul_of_one_le_left (Real.exp_pos _).le hC'1
      · -- the box
        have hxL : x - L ≤ 0 := by linarith [hx.2]
        have hjr : ((j + 1 : ℕ) : ℝ) * r ≤ s := by
          have h1 : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hjm
          nlinarith
        have hjr0 : r ≤ ((j + 1 : ℕ) : ℝ) * r := by
          have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
          nlinarith
        have hS := hsrc j hj (by omega) C (by linarith) L x (by linarith) (b (j + 1))
          (hb_succ j) (by
            have := hb_le (j + 1)
            push_cast at this
            linarith)
        rw [← hK] at hS
        have hC'0 : 0 ≤ C' := by linarith
        have hI : (∫⁻ u, M (j + 1) C' L (x + u) ∂intensity R) ≤
            ENNReal.ofReal (C' * Real.exp (b (j + 1) * (x - L)) * e (b (j + 1))) +
              ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) := by
          simp only [hM]
          rw [lintegral_add_left (by fun_prop), lintegral_exp_sub R hC'0, lintegral_exp_sub R hC'0,
            heq (b (j + 1)) (by linarith) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
          refine add_le_add le_rfl ?_
          calc ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) *
                exponentialIntensity R (((j + 1 : ℕ) : ℝ) * r) ≤
              ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) * 1 :=
                mul_le_mul_right (hle1 _ hjr0 hjr) _
            _ = _ := mul_one _
        have hE : 0 < Real.exp (b (j + 1) * (x - L)) := Real.exp_pos _
        have hP : 0 ≤ C' * Real.exp (b (j + 1) * (x - L)) * e (b (j + 1)) :=
          mul_nonneg (by positivity) (he0 _)
        calc _ ≤ ENNReal.ofReal (C' * Real.exp (b (j + 1) * (x - L)) * e (b (j + 1))) +
              ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) +
              ENNReal.ofReal (K * Real.exp (b (j + 1) * (x - L))) := add_le_add hI hS
          _ = ENNReal.ofReal (C' * Real.exp (b (j + 1) * (x - L)) * e (b (j + 1)) +
                K * Real.exp (b (j + 1) * (x - L))) +
              ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) := by
              rw [ENNReal.ofReal_add hP (by positivity)]
              ring
          _ ≤ ENNReal.ofReal (C' * Real.exp (b (j + 1) * (x - L))) +
              ENNReal.ofReal (C' * Real.exp (((j + 1 : ℕ) : ℝ) * r * (x - L))) := by
              refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
              nlinarith [mul_le_mul_of_nonneg_right hC'K hE.le]
  -- The top moment.
  obtain ⟨Cm, hCm1, hCm⟩ := hlower m hm1 le_rfl
  set β := min (b m + r) ((m : ℝ) * r + r) with hβ
  have hβs : s < β := by
    refine lt_min ?_ (by linarith)
    simp only [hb]
    rw [← min_add_add_right]
    exact lt_min (by linarith) (by linarith)
  have hβ0 : 0 ≤ β := by linarith
  have hkr : β ≤ ((m : ℝ) + 1) * r := by
    have : β ≤ (m : ℝ) * r + r := min_le_right _ _
    linarith
  set Ks := (momentConstant d m).toReal *
    (Cm * (2 * d) * e (b m + r) + Cm * (2 * d) * e ((m : ℝ) * r + r)) with hKs
  have hKs0 : 0 ≤ Ks := by
    have := he0 (b m + r)
    have := he0 ((m : ℝ) * r + r)
    have : (0 : ℝ) ≤ (momentConstant d m).toReal := ENNReal.toReal_nonneg
    have : (0 : ℝ) ≤ Cm := by linarith
    positivity
  set Kt := Ks + e (((m : ℝ) + 1) * r) with hKt
  have hKt0 : 0 ≤ Kt := by
    have := he0 (((m : ℝ) + 1) * r)
    linarith
  -- The deficit constant of the kinks.
  have hItop : intensity R (Ici 2) ≠ ⊤ := by
    have huniv : intensity R univ = d := by
      rw [intensity_univ, hR]
      simp [offspringMean]
    exact ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.natCast_ne_top d)
      (measure_mono (subset_univ _))
  set c := ENNReal.ofReal (Real.exp (s - θ) - 1) * intensity R (Ici 2) with hc
  have hc1 : 1 < Real.exp (s - θ) := Real.one_lt_exp_iff.mpr (by linarith)
  have hc0 : c ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne' hdef
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop
  have hEθ := hle1 θ hθr.le hθs.le
  have hEs := hle1 s hrs.le le_rfl
  have hθ0 : 0 ≤ θ := by linarith
  have hr1 : 0 < Real.exp (β - s) - 1 := by
    have := Real.one_lt_exp_iff.mpr (show 0 < β - s by linarith)
    linarith
  obtain ⟨cr, hcr0, hcr⟩ : ∃ cr : ℝ, 0 ≤ cr ∧ c⁻¹ = ENNReal.ofReal cr :=
    ⟨c⁻¹.toReal, ENNReal.toReal_nonneg,
      (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc0)).symm⟩
  refine ⟨cr * Kt * Real.exp (3 * (β - s)) / (Real.exp (β - s) - 1) + 1,
    add_nonneg (div_nonneg (by positivity) hr1.le) zero_le_one, fun L x hx hxL => ?_⟩
  have hL : 0 ≤ L := hx.trans hxL
  have hxL' : x - L ≤ 0 := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌈L⌉₊ + 1 := ⟨_, rfl⟩
  set Wt := Kt * Real.exp (-(β * L)) with hWt
  have hWt0 : 0 ≤ Wt := by positivity
  have hKm : Measurable (fun z : ℝ => c⁻¹ * ∑ i ∈ Finset.range (J + 1),
      ENNReal.ofReal (Wt * Real.exp (β * i)) * kink θ s i z) :=
    (Finset.measurable_fun_sum _ fun (i : ℕ) _ =>
      (measurable_kink θ s (i : ℝ)).const_mul _).const_mul _
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ≥0∞, G = fun z => c⁻¹ * ∑ i ∈ Finset.range (J + 1),
      ENNReal.ofReal (Wt * Real.exp (β * i)) * kink θ s i z +
        ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * r * (z - L))) := ⟨_, rfl⟩
  have hG : Measurable G := by
    rw [hGdef]
    exact hKm.add (by fun_prop)
  have hbound : ∀ n, (∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) (w L) n x ω ^ (m + 1) ∂fieldLaw R) ≤
      G x := by
    intro n
    refine lintegral_wExitSum_pow_le hR measurableSet_Icc measurableSet_Ioi (hdisj L) (hwm L)
      (by omega : m ≠ 0) (hwm L) (hMm m Cm L) hG
      (fun n z => hfirst L n z) (fun n z => hCm L n z) (fun y _ => ?_) (fun z hz => ?_) n x
    · -- the exit set
      rw [hGdef]
      simp only [hw]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      refine le_add_left (le_of_eq ?_)
      congr 2
      push_cast
      ring
    · -- the box
      have hzL : z - L ≤ 0 := by linarith [hz.2]
      have hS := hsrc m hm1 le_rfl Cm (by linarith) L z (by linarith [hz.2]) β
        (min_le_left _ _) (min_le_right _ _)
      rw [← hKs] at hS
      have hI2 : (∫⁻ u, ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * r * (z + u - L)))
          ∂intensity R) ≤ ENNReal.ofReal (e (((m : ℝ) + 1) * r) * Real.exp (β * (z - L))) := by
        have h := lintegral_exp_sub R zero_le_one (((m : ℝ) + 1) * r) z L
        simp only [one_mul] at h
        rw [h, heq (((m : ℝ) + 1) * r) (by positivity) hkr1,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm (Real.exp _)]
        exact mul_le_mul_of_nonneg_left (exp_mul_le_of_le hkr hzL) (he0 _)
      have hK := kinkSum_step R hθ0 hθs hEθ hEs hc0 hct le_rfl J
        (fun i : ℕ => ENNReal.ofReal (Wt * Real.exp (β * i))) z
      have h1 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le hz.1
      have h2 : z < ⌊z⌋₊ + 1 := Nat.lt_floor_add_one z
      have hmem : ⌊z⌋₊ + 1 ∈ Finset.range (J + 1) := by
        rw [Finset.mem_range, hJ]
        have : ⌊z⌋₊ ≤ ⌈L⌉₊ := (Nat.floor_mono hz.2).trans (Nat.floor_le_ceil L)
        omega
      have hzi : z ∈ Ico (((⌊z⌋₊ + 1 : ℕ) : ℝ) - 1) ((⌊z⌋₊ + 1 : ℕ) : ℝ) :=
        Set.mem_Ico.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hwsum : (∫⁻ u, ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * r * (z + u - L)))
            ∂intensity R) +
          momentConstant d m * (∫⁻ ρ, ∑ i : Fin d, ∑ i' ∈ Finset.univ.erase i,
            M m Cm L (z + ρ.2 i.val) * w L (z + ρ.2 i'.val) ∂R) ≤
          ∑ i ∈ Finset.range (J + 1), (Ico ((i : ℝ) - 1) i).indicator
            (fun _ => ENNReal.ofReal (Wt * Real.exp (β * i))) z := by
        calc _ ≤ ENNReal.ofReal (e (((m : ℝ) + 1) * r) * Real.exp (β * (z - L))) +
              ENNReal.ofReal (Ks * Real.exp (β * (z - L))) := add_le_add hI2 hS
          _ = ENNReal.ofReal (Kt * Real.exp (β * (z - L))) := by
              rw [← ENNReal.ofReal_add (mul_nonneg (he0 _) (Real.exp_pos _).le)
                (by positivity), hKt]
              congr 1
              ring
          _ ≤ ENNReal.ofReal (Wt * Real.exp (β * ((⌊z⌋₊ + 1 : ℕ) : ℝ))) := by
              apply ENNReal.ofReal_le_ofReal
              rw [hWt, mul_assoc, ← Real.exp_add]
              refine mul_le_mul_of_nonneg_left ?_ hKt0
              apply Real.exp_le_exp.mpr
              have : z < ((⌊z⌋₊ + 1 : ℕ) : ℝ) := hzi.2
              nlinarith [mul_le_mul_of_nonneg_left this.le hβ0]
          _ = (Ico (((⌊z⌋₊ + 1 : ℕ) : ℝ) - 1) ((⌊z⌋₊ + 1 : ℕ) : ℝ)).indicator
              (fun _ => ENNReal.ofReal (Wt * Real.exp (β * ((⌊z⌋₊ + 1 : ℕ) : ℝ)))) z :=
              (indicator_of_mem hzi (fun _ =>
                ENNReal.ofReal (Wt * Real.exp (β * ((⌊z⌋₊ + 1 : ℕ) : ℝ))))).symm
          _ ≤ _ := Finset.single_le_sum (f := fun i : ℕ => (Ico ((i : ℝ) - 1) i).indicator
              (fun _ => ENNReal.ofReal (Wt * Real.exp (β * i))) z) (fun _ _ => zero_le) hmem
      have hKm' : Measurable fun u => c⁻¹ * ∑ i ∈ Finset.range (J + 1),
          ENNReal.ofReal (Wt * Real.exp (β * i)) * kink θ s i (z + u) :=
        hKm.comp (measurable_const.add measurable_id)
      rw [hGdef]
      dsimp only
      rw [lintegral_add_left hKm', add_assoc]
      exact ((add_le_add le_rfl hwsum).trans hK).trans le_self_add
  -- The final bound.
  have hfin : G x ≤ ENNReal.ofReal ((cr * Kt * Real.exp (3 * (β - s)) /
      (Real.exp (β - s) - 1) + 1) * Real.exp (s * (x - L))) := by
    have hsumk := sum_weighted_kink_le_right (θ₁ := θ) hWt0 hβs J x
    have hJ' : (J : ℝ) + 1 ≤ L + 3 := by
      have := Nat.ceil_lt_add_one hL
      rw [hJ]
      push_cast
      linarith
    have hexp : Real.exp ((β - s) * (J + 1)) ≤
        Real.exp (3 * (β - s)) * Real.exp ((β - s) * L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hJ' (sub_pos.mpr hβs).le]
    have hsplit : Real.exp (-(β * L)) * Real.exp (s * x) *
        (Real.exp (3 * (β - s)) * Real.exp ((β - s) * L)) =
        Real.exp (3 * (β - s)) * Real.exp (s * (x - L)) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    have hD : 0 ≤ cr * Kt / (Real.exp (β - s) - 1) := div_nonneg (by positivity) hr1.le
    have hreal : cr * (Wt * Real.exp (s * x) *
        (Real.exp ((β - s) * (J + 1)) / (Real.exp (β - s) - 1))) ≤
        cr * Kt * Real.exp (3 * (β - s)) / (Real.exp (β - s) - 1) * Real.exp (s * (x - L)) := by
      calc cr * (Wt * Real.exp (s * x) *
            (Real.exp ((β - s) * (J + 1)) / (Real.exp (β - s) - 1))) =
          cr * Kt / (Real.exp (β - s) - 1) *
            (Real.exp (-(β * L)) * Real.exp (s * x) * Real.exp ((β - s) * (J + 1))) := by
            rw [hWt]
            ring
        _ ≤ cr * Kt / (Real.exp (β - s) - 1) *
            (Real.exp (-(β * L)) * Real.exp (s * x) *
              (Real.exp (3 * (β - s)) * Real.exp ((β - s) * L))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hD
        _ = _ := by
            rw [hsplit]
            ring
    rw [hGdef]
    dsimp only
    calc c⁻¹ * ∑ i ∈ Finset.range (J + 1), ENNReal.ofReal (Wt * Real.exp (β * i)) *
            kink θ s i x + ENNReal.ofReal (Real.exp (((m : ℝ) + 1) * r * (x - L))) ≤
        ENNReal.ofReal cr * ENNReal.ofReal (Wt * Real.exp (s * x) *
            (Real.exp ((β - s) * (J + 1)) / (Real.exp (β - s) - 1))) +
          ENNReal.ofReal (Real.exp (s * (x - L))) := by
          rw [← hcr]
          exact add_le_add (mul_le_mul_right hsumk _)
            (ENNReal.ofReal_le_ofReal (exp_mul_le_of_le hmlo.le hxL'))
      _ = ENNReal.ofReal (cr * (Wt * Real.exp (s * x) *
            (Real.exp ((β - s) * (J + 1)) / (Real.exp (β - s) - 1))) +
            Real.exp (s * (x - L))) := by
          rw [← ENNReal.ofReal_mul hcr0, ← ENNReal.ofReal_add
            (mul_nonneg hcr0 (mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le hr1.le)))
            (Real.exp_pos _).le]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          linarith [hreal]
  have hmeasn (n : ℕ) : Measurable (fun ω => wExitSum (Icc 0 L) (Ioi L) (w L) n x ω) := by
    have hmx : Measurable (fun ω : ReproductionField => (x, ω)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using
      (measurable_wExitSum measurableSet_Icc measurableSet_Ioi (hwm L) n).comp hmx
  calc ∫⁻ ω, (⨆ n, wExitSum (Icc 0 L) (Ioi L) (w L) n x ω) ^ (m + 1) ∂fieldLaw R
      = ∫⁻ ω, ⨆ n, wExitSum (Icc 0 L) (Ioi L) (w L) n x ω ^ (m + 1) ∂fieldLaw R := by
        simp_rw [ENNReal.iSup_pow]
    _ = ⨆ n, ∫⁻ ω, wExitSum (Icc 0 L) (Ioi L) (w L) n x ω ^ (m + 1) ∂fieldLaw R :=
        lintegral_iSup (fun n => (hmeasn n).pow_const _)
          (fun _ _ hnm ω => pow_le_pow_left' (wExitSum_mono _ _ _ x ω hnm) _)
    _ ≤ G x := iSup_le hbound
    _ ≤ _ := hfin

/-! ## The subcritical d-ary law -/

/-- The exit weight is the increasing limit of the weighted exit sums. -/
private theorem subExitWeight_eq_iSup (r L x : ℝ) (ω : ReproductionField) :
    subExitWeight r L x ω = ⨆ n, wExitSum (Icc 0 L) (Ioi L)
      (fun y => ENNReal.ofReal (Real.exp (r * (y - L)))) n x ω := by
  rw [iSup_wExitSum]
  refine Eq.trans ?_
    (tsum_upperExit_indicator_eq L x (fun y => ENNReal.ofReal (Real.exp (r * (y - L)))) ω)
  unfold subExitWeight
  congr 1
  funext u
  by_cases hu : ω ∈ upperExitEvent L x u
  · rw [subExitConfig_of_mem hu, Set.indicator_of_mem hu]
  · rw [subExitConfig_of_not_mem hu, Set.indicator_of_notMem hu, ENNReal.ofReal_zero]

/-- AHZ Lemma 19(iii): the exit weight has a moment of an integer order `k > ρ₊ / ρ₋` at most
`C exp (ρ₊ (x - L))`. -/
theorem exists_lintegral_subExitWeight_pow_le (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) :
    ∃ k : ℕ, sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam < k ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ L x : ℝ, 0 ≤ x → x ≤ L →
        ∫⁻ ω, subExitWeight (sharedShiftRhoMinus d lam) L x ω ^ k
            ∂fieldLaw (sharedShiftSubcriticalDaryLaw d hd lam hlam hsub) ≤
          ENNReal.ofReal (C * Real.exp (sharedShiftRhoPlus d lam * (x - L))) := by
  obtain ⟨hr0, hrs, hs1, hsum, -⟩ := subcriticalDary_roots d hd hlam hsub
  have hEm := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoMinus d lam) (Or.inl rfl)
  have hEp := exponentialIntensity_subcriticalDary_eq_one d hd lam hlam hsub
    (θ := sharedShiftRhoPlus d lam) (Or.inr rfl)
  obtain ⟨k, hk, C, hC, hbound⟩ := exists_lintegral_iSup_wExitSum_pow_le
    (sharedShiftSubcriticalDaryLaw_map_fst d hd lam hlam hsub) hr0 hrs (by linarith) hEm.le hEp.le
    (fun θ h1 h2 => expIntensity_lt_one d hd lam hlam hsub h1 h2)
    (fun θ h0 h1 => by
      rw [law_expIntensity d hd lam hlam hsub ⟨by linarith, h1⟩]
      exact ENNReal.ofReal_ne_top)
    (intensity_Ici_two_ne_zero d hd lam hlam hsub)
  refine ⟨k, hk, C, hC, fun L x hx hxL => ?_⟩
  simp_rw [subExitWeight_eq_iSup]
  exact hbound L x hx hxL

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
