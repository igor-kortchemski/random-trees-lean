/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxBadExit
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxMarkedSumCV
import all BGW.BranchingRandomWalk.CriticalDaryLeafTailAuxExitMean

/-!
# The exit-subtree tail at the AHZ barrier

At the barrier `L_{n,A}`, the probability that the exit-subtree count `M_L` exceeds `c n` is
`(W(x) / c + o_A(1)) / (n (log n)²)` ([AidekonHuZindy2013], (7.20)--(7.24), in the finite-`L`
argument at finite `L`). Off the bad event of `CriticalFixedStartAHZAuxBadExit`, every exit
subtree count lies within `θ κ(V)` of `c* D κ(V)`, with `κ(V) = e^{ρ V} / (ρ V)`; comparing
`κ(L + y)` with `κ(L) e^{ρ y}` sandwiches `M_L` between `κ(L) (L / (L + K) c* F_L - θ W_L)`
(when every overshoot is at most `K`) and `κ(L) (c* F_L + θ W_L)`, where `F_L` is the marked exit
sum and `W_L` the exit weight. The uniform convolution at finite `L` controls the tail of `F_L`
by `(1 / ρ) E W_L`, the mean and hitting asymptotics of `CriticalFixedStartAHZAuxExitMean`
normalize it, Markov's inequality bounds the `θ W_L` term and the far overshoots, and the
cutoff `K. = (A + O_ε(1)) / ρ` makes the far overshoots negligible. The constant is
`S(x) c* / (C_R c) = W(x) / c`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryLeafTailAux

/-! ## Pointwise comparison -/

/-- One exit from `V > L > 0`: an upper comparison of the real count with the exit weight
`Y = e^{ρ (V - L)}`, at scale `κ(L) = e^{ρ L} / (ρ L)`. -/
private theorem daryLeafTail_count_le (d : ℕ) (hd : 2 ≤ d) {L V N D θ : ℝ} (hL : 0 < L) (hV : L < V)
    (h : |N - criticalDaryHighStartConstant d hd * D * Real.exp (sharedShiftCriticalTilt d * V) /
      (sharedShiftCriticalTilt d * V)| ≤
      θ * Real.exp (sharedShiftCriticalTilt d * V) / (sharedShiftCriticalTilt d * V)) :
    N ≤ Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L) *
      (criticalDaryHighStartConstant d hd * (Real.exp (sharedShiftCriticalTilt d * (V - L)) *
        max D 0) +
        θ * Real.exp (sharedShiftCriticalTilt d * (V - L))) := by
  set ρ := sharedShiftCriticalTilt d
  set cs := criticalDaryHighStartConstant d hd
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hcs : 0 < cs := by
    rw [show cs = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) from
      criticalDaryHighStartConstant_eq_sqrt d hd]
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    positivity
  have hV0 : 0 < V := hL.trans hV
  set k := Real.exp (ρ * V) / (ρ * V) with hk_def
  set κ := Real.exp (ρ * L) / (ρ * L) with hκ_def
  set Y := Real.exp (ρ * (V - L))
  have hk : k = κ * Y * (L / V) := by
    have he : Real.exp (ρ * V) = Real.exp (ρ * L) * Y := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hk_def, he, hκ_def]
    field_simp
  have hk0 : 0 < k := by positivity
  have hκY : 0 ≤ κ * Y := by positivity
  rw [mul_div_assoc, mul_div_assoc] at h
  have hθ : 0 ≤ θ := by
    have := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this hk0
  have hup := (abs_le.mp h).2
  have hLV : L / V ≤ 1 := (div_le_one hV0).mpr hV.le
  have hD : cs * D * k ≤ cs * max D 0 * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) hcs.le) hk0.le
  have hpos : 0 ≤ (cs * max D 0 + θ) * (κ * Y) :=
    mul_nonneg (add_nonneg (mul_nonneg hcs.le (le_max_right _ _)) hθ) hκY
  calc N ≤ cs * max D 0 * k + θ * k := by linarith
    _ = (cs * max D 0 + θ) * (κ * Y) * (L / V) := by rw [hk]; ring
    _ ≤ (cs * max D 0 + θ) * (κ * Y) * 1 := mul_le_mul_of_nonneg_left hLV hpos
    _ = κ * (cs * (Y * max D 0) + θ * Y) := by ring

/-- One exit from `L < V ≤ L + K`: the lower comparison of the real count with the exit weight. -/
private theorem daryLeafTail_le_count (d : ℕ) (hd : 2 ≤ d) {L V N D θ K : ℝ} (hL : 0 < L) (hV : L <
  V) (hVK : V ≤ L + K)
    (hN : 0 ≤ N)
    (h : |N - criticalDaryHighStartConstant d hd * D * Real.exp (sharedShiftCriticalTilt d * V) /
      (sharedShiftCriticalTilt d * V)| ≤
      θ * Real.exp (sharedShiftCriticalTilt d * V) / (sharedShiftCriticalTilt d * V)) :
    Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L) *
      (L / (L + K) * criticalDaryHighStartConstant d hd *
          (Real.exp (sharedShiftCriticalTilt d * (V - L)) * max D 0) -
        θ * Real.exp (sharedShiftCriticalTilt d * (V - L))) ≤ N := by
  set ρ := sharedShiftCriticalTilt d
  set cs := criticalDaryHighStartConstant d hd
  have hρ : 0 < ρ := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hcs : 0 < cs := by
    rw [show cs = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) from
      criticalDaryHighStartConstant_eq_sqrt d hd]
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    positivity
  have hV0 : 0 < V := hL.trans hV
  set k := Real.exp (ρ * V) / (ρ * V) with hk_def
  set κ := Real.exp (ρ * L) / (ρ * L) with hκ_def
  set Y := Real.exp (ρ * (V - L))
  have hk : k = κ * Y * (L / V) := by
    have he : Real.exp (ρ * V) = Real.exp (ρ * L) * Y := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hk_def, he, hκ_def]
    field_simp
  have hk0 : 0 < k := by positivity
  have hκY : 0 ≤ κ * Y := by positivity
  rw [mul_div_assoc, mul_div_assoc] at h
  have hθ : 0 ≤ θ := by
    have := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left this hk0
  have hlow := (abs_le.mp h).1
  have hLV : L / V ≤ 1 := (div_le_one hV0).mpr hV.le
  have hθk : θ * k ≤ θ * (κ * Y) := by
    rw [hk]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hκY hLV) hθ
  rcases le_or_gt 0 D with hD | hD
  · rw [max_eq_left hD]
    have hLK : L / (L + K) ≤ L / V := div_le_div_of_nonneg_left hL.le hV0 hVK
    have hcD : cs * D * (κ * Y) * (L / (L + K)) ≤ cs * D * k := by
      have hk' : cs * D * k = cs * D * (κ * Y) * (L / V) := by rw [hk]; ring
      rw [hk']
      exact mul_le_mul_of_nonneg_left hLK (by positivity)
    calc κ * (L / (L + K) * cs * (Y * D) - θ * Y)
        = cs * D * (κ * Y) * (L / (L + K)) - θ * (κ * Y) := by ring
      _ ≤ cs * D * k - θ * k := by linarith
      _ ≤ N := by linarith
  · rw [max_eq_right hD.le]
    have : 0 ≤ θ * (κ * Y) := mul_nonneg hθ hκY
    calc κ * (L / (L + K) * cs * (Y * 0) - θ * Y) = -(θ * (κ * Y)) := by ring
      _ ≤ N := by linarith

private theorem daryLeafTail_exitConfig_ne_zero_iff (d : ℕ) (_hd : 2 ≤ d) {L x : ℝ} {ω :
  ReproductionField} {u : Address} :
    criticalDaryExitConfig d L x ω u ≠ 0 ↔ ω ∈ upperExitEvent L x u := by
  unfold criticalDaryExitConfig
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => (Real.exp_pos _).ne'⟩
  · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

private theorem daryLeafTail_exitConfig_of_mem (d : ℕ) (_hd : 2 ≤ d) {L x : ℝ} {ω : ReproductionField}
  {u : Address}
    (h : ω ∈ upperExitEvent L x u) :
    criticalDaryExitConfig d L x ω u = Real.exp (sharedShiftCriticalTilt d * (position x ω u -
      L)) := by
  rw [criticalDaryExitConfig, ite_eq_left h]

/-- On a finitely supported exit configuration with finite subtree counts, `M_L`, `F_L` and `W_L`
are finite sums over the exits. -/
private theorem daryLeafTail_toReal_sums (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} {ω : ReproductionField}
    (hfin : ∀ u, firstNegativeProgeny (position x ω u) (criticalDescendantField ω u) ≠ ⊤)
    (hsupp : (Function.support (criticalDaryExitConfig d L x ω)).Finite) :
    exitSubtreeProgeny L x ω ≠ ⊤ ∧ criticalDaryMarkedExitSum d hd L x ω ≠ ⊤ ∧
      criticalDaryExitWeight d L x ω ≠ ⊤ ∧
      (exitSubtreeProgeny L x ω).toReal = ∑ u ∈ hsupp.toFinset,
        (firstNegativeProgeny (position x ω u) (criticalDescendantField ω u)).toReal ∧
      (criticalDaryMarkedExitSum d hd L x ω).toReal = ∑ u ∈ hsupp.toFinset,
        criticalDaryExitConfig d L x ω u *
        max (criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u)) 0 ∧
      (criticalDaryExitWeight d L x ω).toReal = ∑ u ∈ hsupp.toFinset, criticalDaryExitConfig d
        L x ω u := by
  set T := hsupp.toFinset
  have hmem (u : Address) : u ∈ T ↔ ω ∈ upperExitEvent L x u := by
    rw [Set.Finite.mem_toFinset, Function.mem_support, daryLeafTail_exitConfig_ne_zero_iff d hd]
  have hzero (u : Address) (hu : u ∉ T) : criticalDaryExitConfig d L x ω u = 0 := by
    by_contra h
    exact hu ((hmem u).mpr ((daryLeafTail_exitConfig_ne_zero_iff d hd).mp h))
  have hM : exitSubtreeProgeny L x ω = ∑ u ∈ T,
      firstNegativeProgeny (position x ω u) (criticalDescendantField ω u) := by
    rw [exitSubtreeProgeny_eq_tsum_indicator,
      tsum_eq_sum (s := T) fun u hu => Set.indicator_of_notMem ((hmem u).not.mp hu) _]
    exact Finset.sum_congr rfl fun u hu => Set.indicator_of_mem ((hmem u).mp hu) _
  have hF : criticalDaryMarkedExitSum d hd L x ω = ∑ u ∈ T, ENNReal.ofReal
    (criticalDaryExitConfig d L x ω u) *
      ENNReal.ofReal (criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u))
        := by
    unfold criticalDaryMarkedExitSum
    exact tsum_eq_sum fun u hu => by rw [hzero u hu, ENNReal.ofReal_zero, zero_mul]
  have hW : criticalDaryExitWeight d L x ω = ∑ u ∈ T, ENNReal.ofReal (criticalDaryExitConfig d
    L x ω u) := by
    unfold criticalDaryExitWeight
    exact tsum_eq_sum fun u hu => by rw [hzero u hu, ENNReal.ofReal_zero]
  have hFtop : ∀ u ∈ T, ENNReal.ofReal (criticalDaryExitConfig d L x ω u) *
      ENNReal.ofReal (criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u))
        ≠ ⊤ :=
    fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    exact ENNReal.sum_ne_top.mpr fun u _ => hfin u
  · rw [hF]
    exact ENNReal.sum_ne_top.mpr hFtop
  · rw [hW]
    exact ENNReal.sum_ne_top.mpr fun u _ => ENNReal.ofReal_ne_top
  · rw [hM, ENNReal.toReal_sum fun u _ => hfin u]
  · rw [hF, ENNReal.toReal_sum hFtop]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (criticalDaryExitConfig_nonneg d L x ω u),
      ENNReal.toReal_ofReal']
  · rw [hW, ENNReal.toReal_sum fun u _ => ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_ofReal (criticalDaryExitConfig_nonneg
      d L x ω u)

private theorem daryLeafTail_not_bad (d : ℕ) (hd : 2 ≤ d) {θ L x : ℝ} {ω : ReproductionField}
    (hω : ω ∉ criticalDaryBadHighStartExitEvent d hd θ L x) {u : Address} (hu : ω ∈
      upperExitEvent L x u) :
    |criticalDaryHighStartLeaf d hd (position x ω u) (criticalDescendantField ω u) -
      criticalDaryHighStartConstant d hd *
        criticalDaryDerivativeMartingaleLimit d hd (criticalDescendantField ω u)| ≤ θ := by
  by_contra h
  exact hω ⟨u, hu, not_le.mp h⟩

/-- Upper sandwich: off the bad event, with finite subtree counts and finitely many exits,
`M_L ≤ κ(L) (c* F_L + θ W_L)` with `κ(L) = e^{ρ L} / (ρ L)`. -/
private theorem criticalDaryExitSubtreeProgeny_toReal_le (d : ℕ) (hd : 2 ≤ d) {θ L x : ℝ} (hL :
  0 < L) {ω : ReproductionField}
    (hω : ω ∉ criticalDaryBadHighStartExitEvent d hd θ L x)
    (hfin : ∀ u, firstNegativeProgeny (position x ω u) (criticalDescendantField ω u) ≠ ⊤)
    (hsupp : (Function.support (criticalDaryExitConfig d L x ω)).Finite) :
    (exitSubtreeProgeny L x ω).toReal ≤
      Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L) *
        (criticalDaryHighStartConstant d hd * (criticalDaryMarkedExitSum d hd L x ω).toReal +
          θ * (criticalDaryExitWeight d L x ω).toReal) := by
  obtain ⟨-, -, -, hM, hF, hW⟩ := daryLeafTail_toReal_sums d hd hfin hsupp
  rw [hM, hF, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hE : ω ∈ upperExitEvent L x u := by
    rwa [Set.Finite.mem_toFinset, Function.mem_support, daryLeafTail_exitConfig_ne_zero_iff d hd] at hu
  rw [daryLeafTail_exitConfig_of_mem d hd hE]
  exact daryLeafTail_count_le d hd hL hE.2.2
    (abs_criticalDaryFirstNegativeProgeny_toReal_sub_le d hd (hL.trans hE.2.2) (daryLeafTail_not_bad
      d hd hω hE))

/-- Lower sandwich: off the bad event, with finite subtree counts, finitely many exits and every
exit position at most `L + K`, `κ(L) (L / (L + K) c* F_L - θ W_L) ≤ M_L`. -/
private theorem le_criticalDaryExitSubtreeProgeny_toReal (d : ℕ) (hd : 2 ≤ d) {θ K L x : ℝ} (hL
  : 0 < L) {ω : ReproductionField}
    (hω : ω ∉ criticalDaryBadHighStartExitEvent d hd θ L x)
    (hnear : ∀ u, ω ∈ upperExitEvent L x u → position x ω u ≤ L + K)
    (hfin : ∀ u, firstNegativeProgeny (position x ω u) (criticalDescendantField ω u) ≠ ⊤)
    (hsupp : (Function.support (criticalDaryExitConfig d L x ω)).Finite) :
    Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L) *
      (L / (L + K) * criticalDaryHighStartConstant d hd * (criticalDaryMarkedExitSum d hd L x
        ω).toReal -
        θ * (criticalDaryExitWeight d L x ω).toReal) ≤ (exitSubtreeProgeny L x ω).toReal := by
  obtain ⟨-, -, -, hM, hF, hW⟩ := daryLeafTail_toReal_sums d hd hfin hsupp
  rw [hM, hF, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hE : ω ∈ upperExitEvent L x u := by
    rwa [Set.Finite.mem_toFinset, Function.mem_support, daryLeafTail_exitConfig_ne_zero_iff d hd] at hu
  rw [daryLeafTail_exitConfig_of_mem d hd hE]
  exact daryLeafTail_le_count d hd hL hE.2.2 (hnear u hE) ENNReal.toReal_nonneg
    (abs_criticalDaryFirstNegativeProgeny_toReal_sub_le d hd (hL.trans hE.2.2) (daryLeafTail_not_bad
      d hd hω hE))

/-! ## Markov bounds -/

/-- Far overshoots: the probability that some exit lies above `L + K` is at most
`e^{-ρ K} E W_L`. -/
private theorem measure_exists_criticalDaryUpperExit_far_le (d : ℕ) (hd : 2 ≤ d) (K L x : ℝ) :
    fieldLaw (sharedShiftCriticalDaryLaw d hd)
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} ≤
      ENNReal.ofReal (Real.exp (-(sharedShiftCriticalTilt d * K))) *
        ∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd) := by
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  have hc : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * K)) ≠ 0 :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _) |>.ne'
  have hsub : {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} ⊆
      {ω | ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * K)) ≤ criticalDaryExitWeight d
        L x ω} := by
    rintro ω ⟨u, hu, hfar⟩
    refine le_trans ?_ (ENNReal.le_tsum u)
    rw [daryLeafTail_exitConfig_of_mem d hd hu]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) hρ.le))
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div
    (measurable_criticalDaryExitWeight d L x).aemeasurable hc ENNReal.ofReal_ne_top).trans_eq ?_)
  rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]

/-- Markov's inequality for the exit weight, in real form: `t P(W_L > t) ≤ E W_L`. -/
private theorem daryLeafTail_mul_measureReal_criticalDaryExitWeight_le (d : ℕ) (hd : 2 ≤ d) {L x t :
  ℝ} (hx : 0 ≤ x) (hxL : x ≤ L)
    (ht : 0 < t) :
    t * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
        {ω | ENNReal.ofReal t < criticalDaryExitWeight d L x ω} ≤
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)).toReal
        := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  have hfin : ∫⁻ ω, criticalDaryExitWeight d L x ω ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_criticalDaryExitWeight_le d hd hx hxL)
  have hc : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have h : P {ω | ENNReal.ofReal t < criticalDaryExitWeight d L x ω} ≤
      (∫⁻ ω, criticalDaryExitWeight d L x ω ∂P) / ENNReal.ofReal t :=
    (measure_mono fun ω (hω : ENNReal.ofReal t < criticalDaryExitWeight d L x ω) => hω.le).trans
      (meas_ge_le_lintegral_div (measurable_criticalDaryExitWeight d L x).aemeasurable hc
        ENNReal.ofReal_ne_top)
  have h' := ENNReal.toReal_mono (ENNReal.div_ne_top hfin hc) h
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ht.le, ← measureReal_def] at h'
  rwa [le_div_iff₀ ht, mul_comm] at h'

/-! ## The sandwich in probability -/

/-- Upper sandwich in probability: if `c* κ t₁ + θ κ t₂ ≤ τ`, then
`P(M_L > τ) ≤ P(bad) + P(F_L > t₁) + P(W_L > t₂)`. -/
private theorem daryLeafTail_measureReal_upper (d : ℕ) (hd : 2 ≤ d) {L x θ τ t₁ t₂ : ℝ} (hx : 0 ≤ x)
  (hxL : x ≤ L)
    (hL : 0 < L) (hθ : 0 < θ) (hτ : 0 ≤ τ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : criticalDaryHighStartConstant d hd *
        (Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)) * t₁ +
      θ * (Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)) * t₂ ≤ τ) :
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
        {ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω} ≤
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real (criticalDaryBadHighStartExitEvent d hd
        θ L x) +
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal t₁ < criticalDaryMarkedExitSum d hd L x ω} +
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω} := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set κ := Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)
  set cs := criticalDaryHighStartConstant d hd
  have hκ : 0 < κ := div_pos (Real.exp_pos _) (mul_pos (criticalDaryLaw_isCriticalLaw d
    hd).params.rho_pos hL)
  have hcs : 0 < cs := by
    rw [show cs = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) from
      criticalDaryHighStartConstant_eq_sqrt d hd]
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    positivity
  have hgood := (ae_forall_criticalDaryFirstNegativeProgeny_descendant_ne_top d hd).and
    (ae_finite_support_criticalDaryExitConfig d hd hx hxL)
  have hsub : {ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω} ≤ᵐ[P]
      criticalDaryBadHighStartExitEvent d hd θ L x ∪ {ω | ENNReal.ofReal t₁ <
        criticalDaryMarkedExitSum d hd L x ω} ∪
        {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω} := by
    filter_upwards [hgood] with ω ⟨hfin, hsupp⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt] at hnot
    obtain ⟨⟨hb, h1⟩, h2⟩ := hnot
    obtain ⟨hMtop, -, -, -, -, -⟩ := daryLeafTail_toReal_sums d hd (fun u => hfin u _) hsupp
    have hF : (criticalDaryMarkedExitSum d hd L x ω).toReal ≤ t₁ :=
      ENNReal.toReal_le_of_le_ofReal ht₁ h1
    have hW : (criticalDaryExitWeight d L x ω).toReal ≤ t₂ := ENNReal.toReal_le_of_le_ofReal ht₂ h2
    have hM := criticalDaryExitSubtreeProgeny_toReal_le d hd hL hb (fun u => hfin u _) hsupp
    have hτM : τ < (exitSubtreeProgeny L x ω).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal hτ hMtop).mp hmem
    have h1' : cs * κ * (criticalDaryMarkedExitSum d hd L x ω).toReal ≤ cs * κ * t₁ :=
      mul_le_mul_of_nonneg_left hF (by positivity)
    have h2' : θ * κ * (criticalDaryExitWeight d L x ω).toReal ≤ θ * κ * t₂ :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have : κ * (cs * (criticalDaryMarkedExitSum d hd L x ω).toReal + θ *
      (criticalDaryExitWeight d L x ω).toReal) =
        cs * κ * (criticalDaryMarkedExitSum d hd L x ω).toReal + θ * κ *
          (criticalDaryExitWeight d L x ω).toReal := by ring
    linarith
  calc P.real {ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω}
      ≤ P.real (criticalDaryBadHighStartExitEvent d hd θ L x ∪ {ω | ENNReal.ofReal t₁ <
        criticalDaryMarkedExitSum d hd L x ω} ∪
          {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω}) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ P.real (criticalDaryBadHighStartExitEvent d hd θ L x ∪ {ω | ENNReal.ofReal t₁ <
      criticalDaryMarkedExitSum d hd L x ω}) +
          P.real {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω} :=
            measureReal_union_le _ _
    _ ≤ _ := by
        gcongr
        exact measureReal_union_le _ _

/-- Lower sandwich in probability: if `τ ≤ (L / (L + K)) c* κ t₁ - θ κ t₂`, then
`P(F_L > t₁) ≤ P(M_L > τ) + P(bad) + P(far) + P(W_L > t₂)`. -/
private theorem daryLeafTail_measureReal_lower (d : ℕ) (hd : 2 ≤ d) {L x θ K τ t₁ t₂ : ℝ} (hx : 0 ≤
  x) (hxL : x ≤ L)
    (hL : 0 < L) (hK : 0 ≤ K) (hθ : 0 < θ) (hτ : 0 ≤ τ) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hsum : τ ≤ L / (L + K) * criticalDaryHighStartConstant d hd *
        (Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)) * t₁ -
      θ * (Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)) * t₂) :
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
        {ω | ENNReal.ofReal t₁ < criticalDaryMarkedExitSum d hd L x ω} ≤
      (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω} +
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real (criticalDaryBadHighStartExitEvent d
          hd θ L x) +
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} +
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω} := by
  set P := fieldLaw (sharedShiftCriticalDaryLaw d hd)
  set κ := Real.exp (sharedShiftCriticalTilt d * L) / (sharedShiftCriticalTilt d * L)
  set cs := criticalDaryHighStartConstant d hd
  have hκ : 0 < κ := div_pos (Real.exp_pos _) (mul_pos (criticalDaryLaw_isCriticalLaw d
    hd).params.rho_pos hL)
  have hcs : 0 < cs := by
    rw [show cs = Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) from
      criticalDaryHighStartConstant_eq_sqrt d hd]
    have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    positivity
  have hr : 0 < L / (L + K) := div_pos hL (by linarith)
  have hgood := (ae_forall_criticalDaryFirstNegativeProgeny_descendant_ne_top d hd).and
    (ae_finite_support_criticalDaryExitConfig d hd hx hxL)
  have hsub : {ω | ENNReal.ofReal t₁ < criticalDaryMarkedExitSum d hd L x ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω} ∪ criticalDaryBadHighStartExitEvent d
        hd θ L x ∪
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} ∪
        {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω} := by
    filter_upwards [hgood] with ω ⟨hfin, hsupp⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_exists, not_and] at hnot
    obtain ⟨⟨⟨hM, hb⟩, hfar⟩, h2⟩ := hnot
    obtain ⟨hMtop, hFtop, -, -, -, -⟩ := daryLeafTail_toReal_sums d hd (fun u => hfin u _) hsupp
    have hF : t₁ < (criticalDaryMarkedExitSum d hd L x ω).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal ht₁ hFtop).mp hmem
    have hW : (criticalDaryExitWeight d L x ω).toReal ≤ t₂ := ENNReal.toReal_le_of_le_ofReal ht₂ h2
    have hlow := le_criticalDaryExitSubtreeProgeny_toReal d hd hL hb (fun u hu => hfar u hu)
      (fun u => hfin u _) hsupp
    have hMτ : (exitSubtreeProgeny L x ω).toReal ≤ τ := ENNReal.toReal_le_of_le_ofReal hτ hM
    have h1' : L / (L + K) * cs * κ * t₁ < L / (L + K) * cs * κ * (criticalDaryMarkedExitSum d
      hd L x ω).toReal :=
      mul_lt_mul_of_pos_left hF (by positivity)
    have h2' : θ * κ * (criticalDaryExitWeight d L x ω).toReal ≤ θ * κ * t₂ :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have : κ * (L / (L + K) * cs * (criticalDaryMarkedExitSum d hd L x ω).toReal -
        θ * (criticalDaryExitWeight d L x ω).toReal) = L / (L + K) * cs * κ *
          (criticalDaryMarkedExitSum d hd L x ω).toReal -
          θ * κ * (criticalDaryExitWeight d L x ω).toReal := by ring
    linarith
  calc P.real {ω | ENNReal.ofReal t₁ < criticalDaryMarkedExitSum d hd L x ω}
      ≤ P.real ({ω | ENNReal.ofReal τ < exitSubtreeProgeny L x ω} ∪
        criticalDaryBadHighStartExitEvent d hd θ L x ∪
          {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} ∪
          {ω | ENNReal.ofReal t₂ < criticalDaryExitWeight d L x ω}) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
    _ ≤ _ := by
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        exact measureReal_union_le _ _

/-- Far overshoots in real form: `P(∃ u, V(u) > L + K) ≤ e^{-ρ K} E W_L`. -/
private theorem daryLeafTail_measureReal_far_le (d : ℕ) (hd : 2 ≤ d) {L x : ℝ} (hx : 0 ≤ x) (hxL : x
  ≤ L) (K : ℝ) :
    (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
        {ω | ∃ u, ω ∈ upperExitEvent L x u ∧ L + K < position x ω u} ≤
      Real.exp (-(sharedShiftCriticalTilt d * K)) *
        (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
          hd)).toReal := by
  have hfin : ∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d hd)
    ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_criticalDaryExitWeight_le d hd hx hxL)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
    (measure_exists_criticalDaryUpperExit_far_le d hd K L x)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def] at h

/-! ## Constants and limits at the AHZ barrier -/

/-- The constants of the assembly: `c* > 0`, `C_R > 0`, `S(x) > 0`, `Λ(0) > 0`, and the weight
transfer `W(x) = c* S(x) / C_R`. -/
private theorem daryLeafTail_constants (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 < criticalDaryHighStartConstant d hd ∧ 0 < criticalDaryHighBarrierCR d ∧
      0 < criticalDaryHighBarrierStartWeight d hd x ∧ 0 < criticalDaryHighBarrierLaplace d hd
        (0 : ℝ → ℝ) ∧
      (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) * Real.exp (sharedShiftCriticalTilt d * x)) =
        criticalDaryHighStartConstant d hd * (criticalDaryHighBarrierStartWeight d hd x /
          criticalDaryHighBarrierCR d) := by
  have hCR : 0 < criticalDaryHighBarrierCR d := by
    rw [criticalDaryHighBarrierCR]
    linarith [sharedShiftCriticalRate_pos ((by
      rw [ENNReal.toReal_natCast]
      exact_mod_cast (show 1 < d by omega)))]
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  refine ⟨by rw [criticalDaryHighStartConstant_eq_sqrt d hd]; positivity, hCR,
    daryLeafTail_startWeight_pos d hd hx, criticalDaryHighBarrierLaplace_zero_pos d hd, ?_⟩
  rw [criticalDaryLeafTailCoefficient_eq_startWeight_mul d hd hx,
    criticalDaryHighStartConstant_eq_sqrt d hd,
    criticalDaryHighBarrierCR]
  ring

/-- At the AHZ barrier, `κ(L_{n,A}) / n → e^{-A}`, with `κ(L) = e^{ρ L} / (ρ L)`. -/
private theorem daryLeafTail_tendsto_kappa_div (d : ℕ) (hd : 2 ≤ d) (A : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
      (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) / n) atTop (𝓝 (Real.exp (-A)))
        := by
  have h := (tendsto_log_div_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd
    A).const_mul (Real.exp (-A))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd A).eventually_gt_atTop 0]
      with n hn hL
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [exp_sharedShiftCriticalTilt_mul_criticalDaryAhzBarrier d hd hn A]
  field_simp

/-- `L_{n,A} / (L_{n,A} + K) → 1`. -/
private theorem daryLeafTail_tendsto_ratio (d : ℕ) (hd : 2 ≤ d) (A K : ℝ) :
    Tendsto (fun n : ℕ => criticalDaryAhzBarrier d n A / (criticalDaryAhzBarrier d n A + K))
      atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ => K / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun L : ℝ => (1 + K / L)⁻¹) atTop (𝓝 1) := by
    have := (h0.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa using this
  have h2 : Tendsto (fun L : ℝ => L / (L + K)) atTop (𝓝 1) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max 0 (-K))] with L hL
    have hL0 : 0 < L := lt_of_le_of_lt (le_max_left _ _) hL
    have hLK : 0 < L + K := by linarith [le_max_right 0 (-K)]
    field_simp
  exact h2.comp (tendsto_criticalDaryAhzBarrier d hd A)

/-- The uniform convolution on all large barriers. -/
private theorem daryLeafTail_uniform_conv (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x : ℝ} (hx : 0 ≤ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₀ L₀ : ℝ, ∀ s ≥ s₀, ∀ L ≥ L₀, x ≤ L ∧
      |s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
          {ω | ENNReal.ofReal s < criticalDaryMarkedExitSum d hd L x ω} -
        (1 / sharedShiftCriticalTilt d) *
          (∫⁻ ω, criticalDaryExitWeight d L x ω ∂fieldLaw (sharedShiftCriticalDaryLaw d
            hd)).toReal| ≤
        ε * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real {ω | absorbedAtLevel L x ω ≠ 0} := by
  obtain ⟨B, hB⟩ := eventually_lintegral_criticalDaryExitWeight_sq_le d hd hx
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hB
  obtain ⟨s₀, hs₀⟩ := exists_abs_mul_measureReal_criticalDaryMarkedExitSum_sub_le d hd htail hx
    (Ici L₀)
    (fun L hL => (hL₀ L hL).1) (fun L hL => (hL₀ L hL).2.2) hε
  exact ⟨s₀, L₀, fun s hs L hL => ⟨(hL₀ L hL).1, hs₀ s hs L hL⟩⟩

/-! ## Real arithmetic of the assembly -/

/-- Choice of `η`, `θ`, `ε'` for the upper bound, independently of `A`: with `a = c* m`,
`X = c* ρ S Λ(0)` and `Y = ρ m`, the limit bound is below `a / c + ε`. -/
private theorem daryLeafTail_upper_params (d : ℕ) (_hd : 2 ≤ d) {a X Y ε c : ℝ} (ha : 0 ≤ a) (hX : 0 ≤
  X) (hY : 0 ≤ Y)
    (hε : 0 < ε) (hc : 0 < c) :
    ∃ η θ ε' : ℝ, 0 < η ∧ η < 1 ∧ 0 < θ ∧ 0 < ε' ∧
      a / ((1 - η) * c) + ε' * X / ((1 - η) * c) + θ * Y / (η * c) < a / c + ε := by
  set η : ℝ := min (1 / 2) (ε * c / (8 * (a + 1))) with hη_def
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη8 : η * (8 * (a + 1)) ≤ ε * c := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨η, ε * η * c / (4 * (Y + 1)), ε * c / (8 * (X + 1)), hη0, by linarith,
    by positivity, by positivity, ?_⟩
  have h1η : 0 < 1 - η := by linarith
  have f1 : a * η ≤ ε * c / 8 := by nlinarith
  have b1 : a / ((1 - η) * c) ≤ a / c + ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (a / c + ε / 4) * ((1 - η) * c) = a * (1 - η) + ε * c * (1 - η) / 4 := by
      field_simp
    rw [this]
    nlinarith [mul_pos hε hc]
  have b2 : ε * c / (8 * (X + 1)) * X / ((1 - η) * c) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have f : ε * c / (8 * (X + 1)) * X < ε * c / 8 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε hc]
    nlinarith [mul_pos hε hc]
  have b3 : ε * η * c / (4 * (Y + 1)) * Y / (η * c) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos hε hη0) hc]
  linarith

/-- Choice of `η`, `θ`, `ε'` and of the cutoff offset `K₁` for the lower bound, independently of
`A`: whenever the far-exit factor `z` is at most `e^{-K₁}`, the limit bound is above
`a / c - ε`. -/
private theorem daryLeafTail_lower_params (d : ℕ) (_hd : 2 ≤ d) {a X Y ε c : ℝ} (ha : 0 ≤ a) (hX : 0 ≤
  X) (hY : 0 ≤ Y)
    (hε : 0 < ε) (hc : 0 < c) :
    ∃ η θ ε' K₁ : ℝ, 0 < η ∧ 0 < θ ∧ 0 < ε' ∧ ∀ z : ℝ, z ≤ Real.exp (-K₁) →
      a / c - ε < a / ((1 + η) * c) - ε' * X / ((1 + η) * c) - z * Y - θ * Y / (η * c) := by
  set η : ℝ := min (1 / 2) (ε * c / (8 * (a + 1))) with hη_def
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη8 : η * (8 * (a + 1)) ≤ ε * c := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨η, ε * η * c / (5 * (Y + 1)), ε * c / (8 * (X + 1)), Real.log (5 * (Y + 1) / ε),
    hη0, by positivity, by positivity, fun z hz => ?_⟩
  have hz' : z * Y ≤ ε / (5 * (Y + 1)) * Y := by
    refine mul_le_mul_of_nonneg_right (hz.trans_eq ?_) hY
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have f1 : a * η ≤ ε * c / 8 := by nlinarith
  have b1 : a / c - ε / 8 ≤ a / ((1 + η) * c) := by
    rw [le_div_iff₀ (by positivity)]
    have : (a / c - ε / 8) * ((1 + η) * c) = a * (1 + η) - ε * c * (1 + η) / 8 := by
      field_simp
    rw [this]
    nlinarith [mul_pos (mul_pos hε hc) hη0]
  have b2 : ε * c / (8 * (X + 1)) * X / ((1 + η) * c) < ε / 8 := by
    rw [div_lt_iff₀ (by positivity)]
    have f : ε * c / (8 * (X + 1)) * X < ε * c / 8 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hε hc]
    nlinarith [mul_pos (mul_pos hε hc) hη0]
  have b3 : ε / (5 * (Y + 1)) * Y < ε / 5 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have b4 : ε * η * c / (5 * (Y + 1)) * Y / (η * c) < ε / 5 := by
    rw [div_lt_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (mul_pos hε hη0) hc]
  linarith

/-- The cutoff `K. = max 0 ((A + K₁) / ρ)` makes `e^{-ρ K} e^A ≤ e^{-K₁}`. -/
private theorem daryLeafTail_cutoff (d : ℕ) (_hd : 2 ≤ d) {ρ A K₁ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-(ρ * max 0 ((A + K₁) / ρ))) * Real.exp A ≤ Real.exp (-K₁) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h := le_max_right 0 ((A + K₁) / ρ)
  rw [div_le_iff₀ hρ] at h
  linarith

/-- For `A ≥ log ((|s₀| + 1) c* / b)`, the limit threshold `b / (c* e^{-A})` exceeds `s₀`. -/
private theorem daryLeafTail_lt_threshold (d : ℕ) (_hd : 2 ≤ d) {s₀ cs b A : ℝ} (hcs : 0 < cs)
    (hb : 0 < b) (hA : A ≥ Real.log ((|s₀| + 1) * cs / b)) : s₀ < b / (cs * Real.exp (-A)) := by
  have hexpA : (|s₀| + 1) * cs / b ≤ Real.exp A :=
    (Real.exp_log (by positivity)).symm.le.trans (Real.exp_le_exp.mpr hA)
  have key : |s₀| + 1 ≤ b / (cs * Real.exp (-A)) := by
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hb] at hexpA
    have hE := Real.exp_pos A
    calc (|s₀| + 1) * (cs * (Real.exp A)⁻¹) = (|s₀| + 1) * cs / Real.exp A := by ring
      _ ≤ b := by
          rw [div_le_iff₀ hE]
          linarith
  linarith [le_abs_self s₀]

/-- The upper thresholds `t₁ = (1 - η) c / (c* κ / n)` and `t₂ = η c / (θ κ / n)` split `c n`. -/
private theorem daryLeafTail_upper_sum (d : ℕ) (_hd : 2 ≤ d) {κ n cs η c θ : ℝ} (hκ : 0 < κ) (hn : 0 <
  n) (hcs : 0 < cs)
    (hθ : 0 < θ) :
    cs * κ * ((1 - η) * c / (cs * (κ / n))) + θ * κ * (η * c / (θ * (κ / n))) ≤ c * n :=
  le_of_eq (by field_simp; ring)

/-- The lower thresholds `t₁ = (1 + η) c / (c* r κ / n)` and `t₂ = η c / (θ κ / n)`. -/
private theorem daryLeafTail_lower_sum (d : ℕ) (_hd : 2 ≤ d) {κ n r cs η c θ : ℝ} (hκ : 0 < κ) (hn : 0
  < n) (hr : 0 < r)
    (hcs : 0 < cs) (hθ : 0 < θ) :
    c * n ≤ r * cs * κ * ((1 + η) * c / (cs * (r * (κ / n)))) -
      θ * κ * (η * c / (θ * (κ / n))) :=
  le_of_eq (by field_simp; ring)

/-- The limit of the upper bound, simplified with `e^{-A} e^{A} = 1`. -/
private theorem daryLeafTail_upper_limit_eq (d : ℕ) (_hd : 2 ≤ d) {cs A η c ρ S CR Λ θ ε' : ℝ}
    (hc : c ≠ 0) (h1η : 1 - η ≠ 0) (hη : η ≠ 0) (hρ : ρ ≠ 0) (hCR : CR ≠ 0) :
    cs * Real.exp (-A) / ((1 - η) * c) *
        (1 / ρ * (ρ * Real.exp A * S / CR) + ε' * (ρ * Real.exp A * S * Λ)) + 0 +
      θ * Real.exp (-A) / (η * c) * (ρ * Real.exp A * S / CR) =
    cs * (S / CR) / ((1 - η) * c) + ε' * (cs * ρ * (S * Λ)) / ((1 - η) * c) +
      θ * (ρ * (S / CR)) / (η * c) := by
  rw [Real.exp_neg]
  field_simp
  ring

/-- The limit of the lower bound, simplified with `e^{-A} e^{A} = 1`. -/
private theorem daryLeafTail_lower_limit_eq (d : ℕ) (_hd : 2 ≤ d) {cs A η c ρ S CR Λ θ ε' z : ℝ} (hc :
  c ≠ 0)
    (h1η : 1 + η ≠ 0) (hη : η ≠ 0) (hρ : ρ ≠ 0) (hCR : CR ≠ 0) :
    cs * (1 * Real.exp (-A)) / ((1 + η) * c) *
        (1 / ρ * (ρ * Real.exp A * S / CR) - ε' * (ρ * Real.exp A * S * Λ)) - 0 -
      z * (ρ * Real.exp A * S / CR) - θ * Real.exp (-A) / (η * c) * (ρ * Real.exp A * S / CR) =
    cs * (S / CR) / ((1 + η) * c) - ε' * (cs * ρ * (S * Λ)) / ((1 + η) * c) -
      z * Real.exp A * (ρ * (S / CR)) - θ * (ρ * (S / CR)) / (η * c) := by
  rw [Real.exp_neg]
  field_simp
  ring

/-- The arithmetic of the upper bound at one `n`. -/
private theorem daryLeafTail_upper_step (d : ℕ) (_hd : 2 ≤ d) {N Pm Pb P1 P2 EW PH q cs η c θ ε' ρ :
  ℝ} (hN : 0 ≤ N)
    (hq : 0 < q) (hcs : 0 < cs) (h1η : 0 < 1 - η) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ)
    (hup : Pm ≤ Pb + P1 + P2)
    (h1 : |(1 - η) * c / (cs * q) * P1 - 1 / ρ * EW| ≤ ε' * PH)
    (h2 : η * c / (θ * q) * P2 ≤ EW) :
    N * Pm ≤ cs * q / ((1 - η) * c) * (1 / ρ * (N * EW) + ε' * (N * PH)) + N * Pb +
      θ * q / (η * c) * (N * EW) := by
  have h1' : (1 - η) * c / (cs * q) * P1 ≤ 1 / ρ * EW + ε' * PH := by
    linarith [(abs_le.mp h1).2]
  have hP1 : P1 ≤ cs * q / ((1 - η) * c) * (1 / ρ * EW + ε' * PH) := by
    have hinv : cs * q / ((1 - η) * c) * ((1 - η) * c / (cs * q)) = 1 := by field_simp
    calc P1 = cs * q / ((1 - η) * c) * ((1 - η) * c / (cs * q) * P1) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1' (by positivity)
  have hP2 : P2 ≤ θ * q / (η * c) * EW := by
    have hinv : θ * q / (η * c) * (η * c / (θ * q)) = 1 := by field_simp
    calc P2 = θ * q / (η * c) * (η * c / (θ * q) * P2) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc N * Pm ≤ N * (Pb + cs * q / ((1 - η) * c) * (1 / ρ * EW + ε' * PH) +
        θ * q / (η * c) * EW) := mul_le_mul_of_nonneg_left (by linarith) hN
    _ = _ := by ring

/-- The arithmetic of the lower bound at one `n`. -/
private theorem daryLeafTail_lower_step (d : ℕ) (_hd : 2 ≤ d) {N Pm Pb Pf P1 P2 EW PH q r cs η c θ ε'
  ρ z : ℝ} (hN : 0 ≤ N)
    (hq : 0 < q) (hr : 0 < r) (hcs : 0 < cs) (hc : 0 < c) (hη : 0 < η) (hθ : 0 < θ)
    (hlow : P1 ≤ Pm + Pb + Pf + P2)
    (h1 : |(1 + η) * c / (cs * (r * q)) * P1 - 1 / ρ * EW| ≤ ε' * PH)
    (hf : Pf ≤ z * EW) (h2 : η * c / (θ * q) * P2 ≤ EW) :
    cs * (r * q) / ((1 + η) * c) * (1 / ρ * (N * EW) - ε' * (N * PH)) - N * Pb -
      z * (N * EW) - θ * q / (η * c) * (N * EW) ≤ N * Pm := by
  have h1' : 1 / ρ * EW - ε' * PH ≤ (1 + η) * c / (cs * (r * q)) * P1 := by
    linarith [(abs_le.mp h1).1]
  have hP1 : cs * (r * q) / ((1 + η) * c) * (1 / ρ * EW - ε' * PH) ≤ P1 := by
    have hinv : cs * (r * q) / ((1 + η) * c) * ((1 + η) * c / (cs * (r * q))) = 1 := by
      field_simp
    calc _ ≤ cs * (r * q) / ((1 + η) * c) * ((1 + η) * c / (cs * (r * q)) * P1) :=
          mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = P1 := by rw [← mul_assoc, hinv, one_mul]
  have hP2 : P2 ≤ θ * q / (η * c) * EW := by
    have hinv : θ * q / (η * c) * (η * c / (θ * q)) = 1 := by field_simp
    calc P2 = θ * q / (η * c) * (η * c / (θ * q) * P2) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ = N * (cs * (r * q) / ((1 + η) * c) * (1 / ρ * EW - ε' * PH) - Pb - z * EW -
        θ * q / (η * c) * EW) := by ring
    _ ≤ N * Pm := mul_le_mul_of_nonneg_left (by linarith) hN

/-! ## The exit-subtree limits -/

/-- Lower half of the exit-subtree limit ([AidekonHuZindy2013], (7.20)--(7.23) with all exits
and Lemma 17): at the barrier `L_{n,A}`, the normalized probability that `M_L` exceeds `c n` is
eventually at least `W(x) / c - ε`, for all large `A`. The derivative-martingale tail is an
explicit hypothesis. -/
private theorem criticalDaryExitSubtreeTail_lower (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x : ℝ} (hx : 0 ≤ x) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop,
      (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) * Real.exp (sharedShiftCriticalTilt d * x)) /
          c - ε ≤ (n * Real.log n ^ 2) *
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | ENNReal.ofReal (c * n) < exitSubtreeProgeny (criticalDaryAhzBarrier d n A) x
            ω}).toReal := by
  obtain ⟨hcs, hCR, hS, hΛ, hWx⟩ := daryLeafTail_constants d hd hx
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  -- `η`, `θ`, `ε'` and `K₁` do not depend on `A`
  obtain ⟨η, θ, ε', K₁, hη0, hθ, hε', hG⟩ := daryLeafTail_lower_params d hd
    (a := criticalDaryHighStartConstant d hd * (criticalDaryHighBarrierStartWeight d hd x /
      criticalDaryHighBarrierCR d))
    (X := criticalDaryHighStartConstant d hd * sharedShiftCriticalTilt d *
      (criticalDaryHighBarrierStartWeight d hd x * criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ)))
    (Y := sharedShiftCriticalTilt d * (criticalDaryHighBarrierStartWeight d hd x /
      criticalDaryHighBarrierCR d))
    (by positivity) (by positivity) (by positivity) hε hc
  obtain ⟨s₀, L₀, hconv⟩ := daryLeafTail_uniform_conv d hd htail hx hε'
  refine ⟨Real.log ((|s₀| + 1) * criticalDaryHighStartConstant d hd / ((1 + η) * c)), fun A hA
    => ?_⟩
  -- the cutoff `K. = (A + K₁) / ρ`, clipped at zero
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = max 0 ((A + K₁) / sharedShiftCriticalTilt d) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ le_max_left _ _
  have hz : Real.exp (-(sharedShiftCriticalTilt d * K)) * Real.exp A ≤ Real.exp (-K₁) :=
    hK ▸ daryLeafTail_cutoff d hd hρ
  have hq := daryLeafTail_tendsto_kappa_div d hd A
  have hr := daryLeafTail_tendsto_ratio d hd A K
  have he := tendsto_normalized_lintegral_criticalDaryExitWeight_criticalDaryAhzBarrier d hd hx A
  have hh := tendsto_normalized_hitting_criticalDaryAhzBarrier d hd hx A
  have hb := tendsto_normalized_measure_criticalDaryBadHighStartExitEvent d hd hx A hθ
  simp only [← measureReal_def] at hb
  have hg := ((((((hr.mul hq).const_mul (criticalDaryHighStartConstant d hd)).div_const ((1 + η)
    * c)).mul
    ((he.const_mul (1 / sharedShiftCriticalTilt d)).sub (hh.const_mul ε'))).sub hb).sub
    (he.const_mul (Real.exp (-(sharedShiftCriticalTilt d * K))))).sub
    (((hq.const_mul θ).div_const (η * c)).mul he)
  rw [daryLeafTail_lower_limit_eq d hd hc.ne' (by positivity) hη0.ne' hρ.ne' hCR.ne'] at hg
  have hs₁ : Tendsto (fun n : ℕ => (1 + η) * c / (criticalDaryHighStartConstant d hd *
      (criticalDaryAhzBarrier d n A / (criticalDaryAhzBarrier d n A + K) * (Real.exp
        (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
        (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) / n)))) atTop
      (𝓝 ((1 + η) * c / (criticalDaryHighStartConstant d hd * (1 * Real.exp (-A))))) :=
    tendsto_const_nhds.div ((hr.mul hq).const_mul _) (by positivity)
  have hs₁lim : s₀ < (1 + η) * c / (criticalDaryHighStartConstant d hd * (1 * Real.exp (-A))) := by
    rw [one_mul]
    exact daryLeafTail_lt_threshold d hd hcs (by positivity) hA
  rw [hWx]
  filter_upwards [hg.eventually (lt_mem_nhds (hG _ hz)), hs₁.eventually (lt_mem_nhds hs₁lim),
    eventually_ge_atTop 2, (tendsto_criticalDaryAhzBarrier d hd A).eventually_ge_atTop (max L₀ 1)]
    with n hgn hsn hn hLn
  have hL0 : 0 < criticalDaryAhzBarrier d n A := lt_of_lt_of_le one_pos ((le_max_right _
    _).trans hLn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < Real.exp (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
      (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) := div_pos (Real.exp_pos _)
        (mul_pos hρ hL0)
  have hrn : 0 < criticalDaryAhzBarrier d n A / (criticalDaryAhzBarrier d n A + K) := div_pos
    hL0 (by linarith)
  have hqn := div_pos hκ hn0
  obtain ⟨hxL, hc1⟩ := hconv _ hsn.le _ ((le_max_left _ _).trans hLn)
  have hlow := daryLeafTail_measureReal_lower d hd hx hxL hL0 hK0 hθ (by positivity : (0 : ℝ) ≤ c * n)
    (div_pos (by positivity) (mul_pos hcs (mul_pos hrn hqn))).le
    (div_pos (mul_pos hη0 hc) (mul_pos hθ hqn)).le
    (daryLeafTail_lower_sum d hd (η := η) (c := c) hκ hn0 hrn hcs hθ)
  have hf := daryLeafTail_measureReal_far_le d hd hx hxL K
  have h2 := daryLeafTail_mul_measureReal_criticalDaryExitWeight_le d hd hx hxL
    (div_pos (mul_pos hη0 hc) (mul_pos hθ hqn))
  rw [← measureReal_def]
  exact hgn.le.trans
    (daryLeafTail_lower_step d hd (by positivity) hqn hrn hcs hc hη0 hθ hlow hc1 hf h2)

/-- Upper half of the exit-subtree limit ([AidekonHuZindy2013], (7.24) with all exits and
Lemma 17): at the barrier `L_{n,A}`, the normalized probability that `M_L` exceeds `c n` is
eventually at most `W(x) / c + ε`, for all large `A`. -/
private theorem criticalDaryExitSubtreeTail_upper (d : ℕ) (hd : 2 ≤ d)
    (htail : Tendsto (fun s : ℝ => s * (fieldLaw (sharedShiftCriticalDaryLaw d hd)).real
      {ω | s < criticalDaryDerivativeMartingaleLimit d hd ω}) atTop
      (𝓝 (1 / sharedShiftCriticalTilt d)))
    {x : ℝ} (hx : 0 ≤ x) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∀ᶠ n : ℕ in atTop,
      (n * Real.log n ^ 2) *
        (fieldLaw (sharedShiftCriticalDaryLaw d hd)
          {ω | ENNReal.ofReal (c * n) < exitSubtreeProgeny (criticalDaryAhzBarrier d n A) x
            ω}).toReal ≤
        (((d : ℝ) - 1 + Real.sqrt ((d : ℝ) * ((d : ℝ) - 1))) *
        (1 + (1 - sharedShiftCriticalTilt d) * x) * Real.exp (sharedShiftCriticalTilt d * x)) /
          c + ε := by
  obtain ⟨hcs, hCR, hS, hΛ, hWx⟩ := daryLeafTail_constants d hd hx
  have hρ : 0 < sharedShiftCriticalTilt d := (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos
  -- `η`, `θ` and `ε'` do not depend on `A`
  obtain ⟨η, θ, ε', hη0, hη1, hθ, hε', hG⟩ := daryLeafTail_upper_params d hd
    (a := criticalDaryHighStartConstant d hd * (criticalDaryHighBarrierStartWeight d hd x /
      criticalDaryHighBarrierCR d))
    (X := criticalDaryHighStartConstant d hd * sharedShiftCriticalTilt d *
      (criticalDaryHighBarrierStartWeight d hd x * criticalDaryHighBarrierLaplace d hd (0 : ℝ → ℝ)))
    (Y := sharedShiftCriticalTilt d * (criticalDaryHighBarrierStartWeight d hd x /
      criticalDaryHighBarrierCR d))
    (by positivity) (by positivity) (by positivity) hε hc
  have h1η : 0 < 1 - η := by linarith
  obtain ⟨s₀, L₀, hconv⟩ := daryLeafTail_uniform_conv d hd htail hx hε'
  refine ⟨Real.log ((|s₀| + 1) * criticalDaryHighStartConstant d hd / ((1 - η) * c)), fun A hA
    => ?_⟩
  have hq := daryLeafTail_tendsto_kappa_div d hd A
  have he := tendsto_normalized_lintegral_criticalDaryExitWeight_criticalDaryAhzBarrier d hd hx A
  have hh := tendsto_normalized_hitting_criticalDaryAhzBarrier d hd hx A
  have hb := tendsto_normalized_measure_criticalDaryBadHighStartExitEvent d hd hx A hθ
  simp only [← measureReal_def] at hb
  have hg := ((((hq.const_mul (criticalDaryHighStartConstant d hd)).div_const ((1 - η) * c)).mul
    ((he.const_mul (1 / sharedShiftCriticalTilt d)).add (hh.const_mul ε'))).add hb).add
    (((hq.const_mul θ).div_const (η * c)).mul he)
  rw [daryLeafTail_upper_limit_eq d hd hc.ne' h1η.ne' hη0.ne' hρ.ne' hCR.ne'] at hg
  have hs₁ : Tendsto (fun n : ℕ => (1 - η) * c / (criticalDaryHighStartConstant d hd *
      (Real.exp (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
        (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
        n))) atTop (𝓝 ((1 - η) * c / (criticalDaryHighStartConstant d hd * Real.exp (-A)))) :=
    tendsto_const_nhds.div (hq.const_mul _) (by positivity)
  have hs₁lim := daryLeafTail_lt_threshold d hd hcs (by positivity : 0 < (1 - η) * c) hA
  rw [hWx]
  filter_upwards [hg.eventually (gt_mem_nhds hG), hs₁.eventually (lt_mem_nhds hs₁lim),
    eventually_ge_atTop 2, (tendsto_criticalDaryAhzBarrier d hd A).eventually_ge_atTop (max L₀ 1)]
    with n hgn hsn hn hLn
  have hL0 : 0 < criticalDaryAhzBarrier d n A := lt_of_lt_of_le one_pos ((le_max_right _
    _).trans hLn)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < Real.exp (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) /
      (sharedShiftCriticalTilt d * criticalDaryAhzBarrier d n A) := div_pos (Real.exp_pos _)
        (mul_pos hρ hL0)
  have hqn := div_pos hκ hn0
  obtain ⟨hxL, hc1⟩ := hconv _ hsn.le _ ((le_max_left _ _).trans hLn)
  have hup := daryLeafTail_measureReal_upper d hd hx hxL hL0 hθ (by positivity : (0 : ℝ) ≤ c * n)
    (div_pos (mul_pos h1η hc) (mul_pos hcs hqn)).le
    (div_pos (mul_pos hη0 hc) (mul_pos hθ hqn)).le
    (daryLeafTail_upper_sum d hd (η := η) (c := c) hκ hn0 hcs hθ)
  have h2 := daryLeafTail_mul_measureReal_criticalDaryExitWeight_le d hd hx hxL
    (div_pos (mul_pos hη0 hc) (mul_pos hθ hqn))
  rw [← measureReal_def]
  exact (daryLeafTail_upper_step d hd (by positivity) hqn hcs h1η hc hη0 hθ hup hc1 h2).trans hgn.le

end BGW.BranchingRandomWalk
