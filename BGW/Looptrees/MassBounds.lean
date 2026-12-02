/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.CodingMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Deterministic looptree mass bounds

Single-loop controls, jump-barrier mass estimates, dyadic scale conversion, and measurable
small-ball mass predicates for coded looptrees.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-! ## Controls (i): single-term lower bounds ([CurienKortchemski2014] l. 390–395) -/

/-- Every loop contribution to the loop-sum distance is nonnegative on a valid excursion; this is
the companion of `excursionLoopTerm_le_excursionLoopDist`. -/
theorem excursionLoopTerm_nonneg (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t r : unitInterval) : 0 ≤ excursionLoopTerm f s t r :=
  (loopCircleDist_laws (excursionJump f r) ((excursionJump_nonneg f hf).1 r)
    _ _ _ (excursionTotalCoord_spec f hf r s).1 (excursionTotalCoord_spec f hf r t).1
    (excursionTotalCoord_spec f hf r t).1).1

/-- Every loop contribution is at most the loop-sum distance on a valid excursion
([CurienKortchemski2014] l. 375–387, 395). -/
theorem excursionLoopTerm_le_excursionLoopDist (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t r : unitInterval) :
    excursionLoopTerm f s t r ≤ excursionLoopDist f s t := by
  have h := (summable_excursionLoopTerm f hf s t).sum_le_tsum {r}
    (fun i _ => excursionLoopTerm_nonneg f hf s t i)
  simpa [excursionLoopDist] using h

/-- If `r` is an ancestor of `t` but not of `s`, the distance from `s` to `t` is at least the
circle distance from the loop root to `t`'s coordinate on loop `r`,
`min (x_r^t) (Δ_r - x_r^t)`. This is the form of `lem:controls`(i) used at
[CurienKortchemski2014] l. 942. -/
theorem min_le_excursionLoopDist_of_not_ancestor (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s t : unitInterval} (hrt : excursionAncestor f r t) (hrs : ¬ excursionAncestor f r s) :
    min (excursionAncestorCoord f r t) (excursionJump f r - excursionAncestorCoord f r t) ≤
      excursionLoopDist f s t := by
  have hcoord := excursionAncestorCoord_mem f hf r t hrt
  calc
    min (excursionAncestorCoord f r t) (excursionJump f r - excursionAncestorCoord f r t) =
        excursionLoopTerm f s t r := by
      rw [excursionLoopTerm, (excursionTotalCoord_spec f hf r s).2.2.1 hrs,
        (excursionTotalCoord_spec f hf r t).2.1 hrt]
      simp [loopCircleDist, abs_of_nonneg hcoord.1]
    _ ≤ excursionLoopDist f s t := excursionLoopTerm_le_excursionLoopDist f hf s t r

/-- `lem:controls`(i): if `s ≺ r ≼ t`, then `d(s,t) ≥ min (x_r^t, Δ_r - x_r^t)`. The source
assumes `r ≺ t`; at `r = t` the left side is `min Δ_t 0 = 0` ([CurienKortchemski2014] l.
390–395). -/
theorem min_le_excursionLoopDist_of_strictAncestor (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s t : unitInterval} (hsr : excursionAncestor f s r) (hsr' : s ≠ r)
    (hrt : excursionAncestor f r t) :
    min (excursionAncestorCoord f r t) (excursionJump f r - excursionAncestorCoord f r t) ≤
      excursionLoopDist f s t := by
  apply min_le_excursionLoopDist_of_not_ancestor f hf hrt
  intro hrs
  exact hsr' (excursionAncestor_antisymm f s r hsr hrs)

/-! ## The jump barrier of `lem:borninf` ([CurienKortchemski2014] l. 927–942) -/

/-- On a valid excursion, the infimum over a nonempty closed time window is below `c` exactly when
some time of the window has value below `c`; this identifies the witness form of condition (iii)
of `lem:borninf` with its infimum form ([CurienKortchemski2014] l. 931). -/
theorem excursionInf_lt_iff (f : D 1 ℝ) (hf : IsLoopExcursion f) {s t : unitInterval}
    (hst : s ≤ t) (c : ℝ) :
    excursionInf f s t < c ↔ ∃ v : unitInterval, s ≤ v ∧ v ≤ t ∧ f v < c := by
  constructor
  · intro h
    obtain ⟨y, ⟨v, hv, rfl⟩, hvc⟩ := exists_lt_of_csInf_lt
      (excursionImage_nonempty_aux f hst) h
    exact ⟨v, hv.1, hv.2, hvc⟩
  · rintro ⟨v, hv, hvt, hvc⟩
    exact (excursionInf_le_aux f hf ⟨hv, hvt⟩).trans_lt hvc

/-- Conditions (i)–(iii) of `lem:borninf` for one jump time `T`, centre `u`, left window `left`,
right window `right` and radius `ρ` (source: `ε`, `ε^{1-η}`, `ε^{1/α+η}`). Condition (iii) is in
witness form on the window clipped to `[0,1]`; see `excursionInf_lt_iff`. -/
structure IsLooptreeJumpBarrier (f : D 1 ℝ) (u T : unitInterval) (left right ρ : ℝ) :
    Prop where
  /-- (i), left end: `T > u - left`. -/
  sub_left_lt : (u : ℝ) - left < T
  /-- (i), right end: `T < u`. -/
  lt_center : T < u
  /-- (ii), first half: `x_T^u > ρ`. -/
  radius_lt_coord : ρ < excursionAncestorCoord f T u
  /-- (ii), second half: `Δ_T - x_T^u > ρ`. -/
  radius_lt_jump_sub_coord : ρ < excursionJump f T - excursionAncestorCoord f T u
  /-- (iii): the path goes strictly below `X_{T-}` in the clipped window `[u, u + right]`. Here
  `X_{T-} = Function.leftLim f T`; for `T > 0` this is the genuine left limit (càdlàg), and at
  `T = 0` Mathlib's convention gives `f 0`. The case `T = 0` is not excluded by hypothesis. -/
  exists_lt_leftLim : ∃ v : unitInterval, u ≤ v ∧ (v : ℝ) ≤ (u : ℝ) + right ∧
    f v < Function.leftLim f T

/-- With a nonnegative radius, the barrier jump time is an ancestor of the centre: condition (ii)
makes `x_T^u` positive ([CurienKortchemski2014] l. 360, 930). -/
theorem IsLooptreeJumpBarrier.ancestor_center {f : D 1 ℝ} {u T : unitInterval}
    {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier f u T left right ρ) (hρ : 0 ≤ ρ) :
    excursionAncestor f T u := by
  refine ⟨hB.lt_center.le, ?_⟩
  exact sub_nonneg.mp (hρ.trans hB.radius_lt_coord.le)

/-- Jump-barrier implication (reading the source's garbled "s n" as `s ∉`): a time outside the
window `[u - left, u + right]` does not descend from the barrier jump; on the left by (i), on the
right by (iii) ([CurienKortchemski2014] l. 940–941). -/
theorem IsLooptreeJumpBarrier.not_excursionAncestor {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier f u T left right ρ)
    {s : unitInterval} (hs : (s : ℝ) ∉ Icc ((u : ℝ) - left) ((u : ℝ) + right)) :
    ¬ excursionAncestor f T s := by
  intro hTs
  simp only [mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · exact (not_lt_of_ge hTs.1) (hs.trans hB.sub_left_lt)
  · obtain ⟨v, huv, hvright, hfv⟩ := hB.exists_lt_leftLim
    have hTv : T ≤ v := hB.lt_center.le.trans huv
    have hvs : v ≤ s := by
      change (v : ℝ) ≤ (s : ℝ)
      linarith
    exact (not_lt_of_ge (hTs.2.trans (excursionInf_le_aux f hf ⟨hTv, hvs⟩))) hfv

/-- Every time outside the window is at loop distance strictly greater than `ρ` from the centre
([CurienKortchemski2014] l. 940–942). For `ρ < 0` this is nonnegativity. -/
theorem IsLooptreeJumpBarrier.lt_excursionLoopDist {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier f u T left right ρ)
    {s : unitInterval} (hs : (s : ℝ) ∉ Icc ((u : ℝ) - left) ((u : ℝ) + right)) :
    ρ < excursionLoopDist f s u := by
  by_cases hρ : 0 ≤ ρ
  · exact (lt_min hB.radius_lt_coord hB.radius_lt_jump_sub_coord).trans_le
      (min_le_excursionLoopDist_of_not_ancestor f hf (hB.ancestor_center hρ)
        (hB.not_excursionAncestor hf hs))
  · exact (lt_of_not_ge hρ).trans_le (excursionLoopDist_nonneg f hf s u)

/-! ## Ball-preimage containment and interval mass ([CurienKortchemski2014] l. 940–942) -/

/-- Raw closed-ball containment: the times within loop distance `ρ` of the centre lie in the
clipped window ([CurienKortchemski2014] l. 940–942). -/
theorem IsLooptreeJumpBarrier.closedBall_time_subset {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier f u T left right ρ) :
    {s : unitInterval | excursionLoopDist f s u ≤ ρ} ⊆
      {s : unitInterval | (s : ℝ) ∈ Icc ((u : ℝ) - left) ((u : ℝ) + right)} := by
  intro s hs
  by_contra hwindow
  exact (not_lt_of_ge hs) (hB.lt_excursionLoopDist hf hwindow)

/-- Quotient ball-preimage containment: the projection preimage of the closed ball of radius `ρ`
about `p u` lies in the clipped window ([CurienKortchemski2014] l. 940–942). -/
theorem IsLooptreeJumpBarrier.preimage_closedBall_subset {e : LoopExcursion}
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier e.1 u T left right ρ) :
    looptreeProjection e ⁻¹' Metric.closedBall (looptreeProjection e u) ρ ⊆
      {s : unitInterval | (s : ℝ) ∈ Icc ((u : ℝ) - left) ((u : ℝ) + right)} := by
  intro s hs
  apply hB.closedBall_time_subset e.2
  simpa [Metric.mem_closedBall, dist_looptreeProjection] using hs

/-- Interval-mass estimate: the clipped window `[u - left, u + right] ∩ [0,1]` has Lebesgue mass
at most `left + right`, for all real `left`, `right` ([CurienKortchemski2014] l. 941). -/
theorem volume_timeWindow_le (u : unitInterval) (left right : ℝ) :
    volume {s : unitInterval | (s : ℝ) ∈ Icc ((u : ℝ) - left) ((u : ℝ) + right)} ≤
      ENNReal.ofReal (left + right) := by
  rw [unitInterval.volume_apply]
  calc
    volume (Subtype.val ''
        {s : unitInterval | (s : ℝ) ∈ Icc ((u : ℝ) - left) ((u : ℝ) + right)}) ≤
        volume (Icc ((u : ℝ) - left) ((u : ℝ) + right)) := by
      apply measure_mono
      rintro x ⟨s, hs, rfl⟩
      exact hs
    _ = ENNReal.ofReal (((u : ℝ) + right) - ((u : ℝ) - left)) := Real.volume_Icc
    _ = ENNReal.ofReal (left + right) := by ring_nf

/-- Raw closed-ball mass bound under a barrier, on every valid path ([CurienKortchemski2014]
l. 940–942). -/
theorem IsLooptreeJumpBarrier.looptreeClosedBallMass_le {f : D 1 ℝ} (hf : IsLoopExcursion f)
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier f u T left right ρ) :
    looptreeClosedBallMass f u ρ ≤ ENNReal.ofReal (left + right) := by
  exact (measure_mono (hB.closedBall_time_subset hf)).trans (volume_timeWindow_le u left right)

/-- Quotient closed-ball mass bound under a barrier ([CurienKortchemski2014] l. 940–942). -/
theorem IsLooptreeJumpBarrier.looptreeMass_closedBall_le {e : LoopExcursion}
    {u T : unitInterval} {left right ρ : ℝ} (hB : IsLooptreeJumpBarrier e.1 u T left right ρ) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e u) ρ) ≤ ENNReal.ofReal (left + right) := by
  rw [looptreeMass_closedBall]
  exact hB.looptreeClosedBallMass_le e.2

/-- Source parameters: for `0 < ε ≤ 1` and `0 ≤ η`, a barrier with windows `ε`, `ε^{1-η}` and
radius `ε^{1/α+η}` gives `ν(closedBall (p u) ε^{1/α+η}) ≤ 2 ε^{1-η}`; the source's open ball is
smaller ([CurienKortchemski2014] l. 940). `α` is an arbitrary real: the proof uses only the
generic barrier bound
`ν(closedBall (p u) ρ) ≤ ofReal (ε + ε^{1-η})` for the radius `ρ = ε^{1/α+η}`, so no range on `α`
is needed (at `α = 0`, `1/α = 0` in Lean). The source has `α ∈ (1,2)`. -/
theorem IsLooptreeJumpBarrier.looptreeMass_closedBall_le_rpow {e : LoopExcursion}
    {u T : unitInterval} {α η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : IsLooptreeJumpBarrier e.1 u T ε (ε ^ (1 - η)) (ε ^ (1 / α + η))) :
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e u) (ε ^ (1 / α + η))) ≤
      ENNReal.ofReal (2 * ε ^ (1 - η)) := by
  have hpow : ε ≤ ε ^ (1 - η) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hε hε1
      (show 1 - η ≤ 1 by linarith)
  have hpos : 0 < ε ^ (1 - η) := Real.rpow_pos_of_pos hε _
  calc
    (looptreeMass e : Measure (CodedLooptree e))
        (Metric.closedBall (looptreeProjection e u) (ε ^ (1 / α + η))) ≤
        ENNReal.ofReal (ε + ε ^ (1 - η)) := hB.looptreeMass_closedBall_le
    _ = ENNReal.ofReal ε + ENNReal.ofReal (ε ^ (1 - η)) :=
      ENNReal.ofReal_add hε.le hpos.le
    _ ≤ ENNReal.ofReal (ε ^ (1 - η)) + ENNReal.ofReal (ε ^ (1 - η)) := by gcongr
    _ = ENNReal.ofReal (2 * ε ^ (1 - η)) := by
      rw [← ENNReal.ofReal_add hpos.le hpos.le]
      congr 1
      ring

/-! ## Exponent slack and the dyadic-to-all-radii conversion ([CurienKortchemski2014] l. 926) -/

/-- For `0 < α` and `0 < δ` there is `η ∈ (0,1)` with the strict slack
`(α - δ)(1/α + η) < 1 - η` needed to pass from dyadic scales to all small radii
([CurienKortchemski2014] l. 926, 946). -/
theorem exists_massBound_slack {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ (α - δ) * (1 / α + η) < 1 - η := by
  let η := min (1 / 2 : ℝ) (δ / (2 * α * (α + 1)))
  have hden : 0 < 2 * α * (α + 1) := by positivity
  have hquot : 0 < δ / (2 * α * (α + 1)) := div_pos hδ hden
  have hη : 0 < η := lt_min (by norm_num) hquot
  have hηhalf : η ≤ 1 / 2 := min_le_left _ _
  have hηquot : η ≤ δ / (2 * α * (α + 1)) := min_le_right _ _
  have hbound : (α + 1) * η ≤ δ / (2 * α) := by
    calc
      (α + 1) * η ≤ (α + 1) * (δ / (2 * α * (α + 1))) := by gcongr
      _ = δ / (2 * α) := by field_simp
  have hprod : (α - δ) * η + η < δ / α := by
    have hnonpos : 0 < δ * η := mul_pos hδ hη
    have hid : δ / (2 * α) + δ / (2 * α) = δ / α := by ring
    nlinarith
  refine ⟨η, hη, by linarith, ?_⟩
  have hid : (α - δ) * (1 / α + η) = 1 - δ / α + ((α - δ) * η + η) - η := by
    field_simp
    ring
  rw [hid]
  linarith

/-- Dyadic-to-all-radii conversion with strict slack: if eventually in `k` the open ball of radius
`(2⁻¹^k)^a` about `x` has mass at most `C (2⁻¹^k)^b`, with `0 < a` and `d * a < b`, then every
closed ball of small positive radius `r` has mass at most `ENNReal.ofReal r ^ (d : ℝ)`,
coefficient one. The strict slack absorbs both the constant `C` and the open-to-closed
enlargement ([CurienKortchemski2014] l. 926). -/
theorem exists_closedBall_le_of_eventually_dyadic_ball_le (e : LoopExcursion)
    (x : CodedLooptree e) {a b C : ℝ} {d : ℝ≥0} (ha : 0 < a) (hslack : (d : ℝ) * a < b)
    (h : ∀ᶠ k : ℕ in atTop,
      (looptreeMass e : Measure (CodedLooptree e)) (Metric.ball x (((2 : ℝ)⁻¹ ^ k) ^ a)) ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ k) ^ b)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
      (looptreeMass e : Measure (CodedLooptree e)) (Metric.closedBall x r) ≤
        ENNReal.ofReal r ^ (d : ℝ) := by
  let q : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  let δ := b - (d : ℝ) * a
  let P := (2 : ℝ) ^ ((d : ℝ) * a)
  have hqpos (k : ℕ) : 0 < q k := by dsimp [q]; positivity
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hP : 0 < P := by dsimp [P]; positivity
  have hqlim : Tendsto q atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hqlim_rpow (z : ℝ) (hz : 0 < z) : Tendsto (fun k => (q k) ^ z) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hz.ne'] using
      (Real.continuousAt_rpow_const 0 z (Or.inr hz.le)).tendsto.comp hqlim
  have hlim_delta : Tendsto (fun k => C * (2 : ℝ) ^ b * (q k) ^ δ) atTop (𝓝 0) := by
    simpa using (hqlim_rpow δ hδ).const_mul (C * (2 : ℝ) ^ b)
  have hAbsorb : ∀ᶠ k : ℕ in atTop, C * (2 : ℝ) ^ b * (q k) ^ δ ≤ P⁻¹ := by
    filter_upwards [hlim_delta.eventually (gt_mem_nhds (inv_pos.mpr hP))] with k hk
    exact hk.le
  change ∀ᶠ k : ℕ in atTop,
    (looptreeMass e : Measure (CodedLooptree e)) (Metric.ball x ((q k) ^ a)) ≤
      ENNReal.ofReal (C * (q k) ^ b) at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and hAbsorb)
  have hq_succ (k : ℕ) : q (k + 1) = q k * (2 : ℝ)⁻¹ := by
    simp [q, pow_succ, mul_comm]
  have hε : 0 < (q (N + 1)) ^ a := Real.rpow_pos_of_pos (hqpos _) _
  refine ⟨(q (N + 1)) ^ a, hε, ?_⟩
  intro r hr hrε
  have hexists : ∃ n : ℕ, (q n) ^ a < r := by
    have hev := (hqlim_rpow a ha).eventually (gt_mem_nhds hr)
    rcases eventually_atTop.1 hev with ⟨M, hM⟩
    exact ⟨M, hM M le_rfl⟩
  let n := Nat.find hexists
  have hnP : (q n) ^ a < r := Nat.find_spec hexists
  have hNn : N + 1 < n := by
    by_contra! hle
    have hqle : q (N + 1) ≤ q n := by
      dsimp [q]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    have hpow : (q (N + 1)) ^ a ≤ (q n) ^ a :=
      Real.rpow_le_rpow (hqpos _).le hqle ha.le
    exact (not_lt_of_ge (hrε.trans hpow)) hnP
  let k := n - 1
  have hkn : k + 1 = n := by dsimp [k]; omega
  have hNk : N ≤ k := by dsimp [k]; omega
  have hNpred : N ≤ k - 1 := by dsimp [k]; omega
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hrUpper : r ≤ (q k) ^ a := by
    exact le_of_not_gt (Nat.find_min hexists (show k < n by omega))
  have hnP' : (q (k + 1)) ^ a < r := by rwa [hkn]
  have hpred : q (k - 1) = 2 * q k := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hj]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [hq_succ]
    ring
  have hklt : q k < q (k - 1) := by rw [hpred]; nlinarith [hqpos k]
  have hrad : r < (q (k - 1)) ^ a :=
    hrUpper.trans_lt (Real.rpow_lt_rpow (hqpos k).le hklt ha)
  have hreal : C * (q (k - 1)) ^ b ≤ r ^ (d : ℝ) := by
    by_cases hC : 0 ≤ C
    · have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) _
      have hqar : (q k) ^ a < (2 : ℝ) ^ a * r := by
        rw [hq_succ, Real.mul_rpow (hqpos k).le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at hnP'
        simpa [mul_comm] using (div_lt_iff₀ h2a).mp hnP'
      have hqda : (q k) ^ ((d : ℝ) * a) ≤ P * r ^ (d : ℝ) := by
        calc
          (q k) ^ ((d : ℝ) * a) = ((q k) ^ a) ^ (d : ℝ) := by
            rw [mul_comm, Real.rpow_mul (hqpos k).le]
          _ ≤ ((2 : ℝ) ^ a * r) ^ (d : ℝ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hqpos k).le _) hqar.le d.2
          _ = ((2 : ℝ) ^ a) ^ (d : ℝ) * r ^ (d : ℝ) :=
            Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hr.le
          _ = (2 : ℝ) ^ (a * (d : ℝ)) * r ^ (d : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          _ = P * r ^ (d : ℝ) := by dsimp [P]; rw [mul_comm a]
      have hsplit : (q k) ^ b = (q k) ^ ((d : ℝ) * a) * (q k) ^ δ := by
        rw [← Real.rpow_add (hqpos k)]
        congr 1
        dsimp [δ]
        ring
      have hprev : (q (k - 1)) ^ b = (2 : ℝ) ^ b * (q k) ^ b := by
        rw [hpred]
        exact Real.mul_rpow (by norm_num) (hqpos k).le
      have hbound : C * (2 : ℝ) ^ b * (q k) ^ δ ≤ P⁻¹ := (hN k hNk).2
      calc
        C * (q (k - 1)) ^ b = (C * (2 : ℝ) ^ b * (q k) ^ δ) *
            (q k) ^ ((d : ℝ) * a) := by rw [hprev, hsplit]; ring
        _ ≤ P⁻¹ * (P * r ^ (d : ℝ)) :=
          mul_le_mul hbound hqda (Real.rpow_nonneg (hqpos k).le _) (inv_nonneg.mpr hP.le)
        _ = r ^ (d : ℝ) := by field_simp
    · have hpow_nonneg : 0 ≤ (q (k - 1)) ^ b := Real.rpow_nonneg (hqpos _).le _
      have hnonpos : C * (q (k - 1)) ^ b ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC) hpow_nonneg
      exact hnonpos.trans (Real.rpow_nonneg hr.le _)
  calc
    (looptreeMass e : Measure (CodedLooptree e)) (Metric.closedBall x r) ≤
        (looptreeMass e : Measure (CodedLooptree e)) (Metric.ball x ((q (k - 1)) ^ a)) :=
      measure_mono (Metric.closedBall_subset_ball hrad)
    _ ≤ ENNReal.ofReal (C * (q (k - 1)) ^ b) := (hN (k - 1) hNpred).1
    _ ≤ ENNReal.ofReal r ^ (d : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_pos hr]
      exact ENNReal.ofReal_le_ofReal hreal

/-! ## Measurable good sets and almost-everywhere conversion ([CurienKortchemski2014] l. 923–926) -/

/-- The points of the coded looptree satisfying the small-closed-ball bound: some positive
threshold below which every closed ball of positive radius `r` has mass at most `r^d`,
coefficient one ([CurienKortchemski2014] l. 923–924, eq. `goalinf`, in this form). The bound is
`ENNReal.ofReal r ^ (d : ℝ)` in `ℝ≥0∞`; for `r > 0` it equals `r^d` as a real power. For `d = 0`
it reads `ν(closedBall x r) ≤ 1`, automatic here since `looptreeMass e` is a probability measure
(so the good set at `d = 0` is `univ`; see `BGWTest/LooptreeMassBoundsNarrow.lean`). -/
def looptreeMassGoodSet (e : LoopExcursion) (d : ℝ≥0) : Set (CodedLooptree e) :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, 0 < r → r ≤ ε →
    (looptreeMass e : Measure (CodedLooptree e)) (Metric.closedBall x r) ≤
      ENNReal.ofReal r ^ (d : ℝ)}

/-- For a finite measure on a pseudo-metric space and a fixed radius `r`, the mass of the closed
ball `x ↦ μ (closedBall x r)` is upper semicontinuous in the centre `x`. -/
theorem upperSemicontinuous_measure_closedBall {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    UpperSemicontinuous (fun x => μ (Metric.closedBall x r)) := by
  rw [upperSemicontinuous_iff]
  intro x
  rw [upperSemicontinuousAt_iff]
  intro c hxc
  let s : ℕ → Set X := fun n => Metric.closedBall x (r + ((n + 1 : ℕ) : ℝ)⁻¹)
  have hanti : Antitone s := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hinv : (n + 1 : ℝ)⁻¹ ≤ (m + 1 : ℝ)⁻¹ := by
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 hmn'
    simp only [Nat.cast_add, Nat.cast_one] at hinv ⊢
    linarith
  have hInter : ⋂ n, s n = Metric.closedBall x r := by
    apply Subset.antisymm
    · intro y hy
      rw [Metric.mem_closedBall, ← forall_gt_iff_le]
      intro R hR
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hR)
      have hy' := mem_iInter.1 hy n
      have hn' : ((n + 1 : ℕ) : ℝ)⁻¹ < R - r := by
        simpa [one_div] using hn
      change dist y x < R
      have hyle : dist y x ≤ r + ((n + 1 : ℕ) : ℝ)⁻¹ := hy'
      linarith
    · intro y hy
      apply mem_iInter.2
      intro n
      apply Metric.closedBall_subset_closedBall _ hy
      have : 0 ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 (μ (Metric.closedBall x r))) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun _ => Metric.isClosed_closedBall.measurableSet.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hInter] at h
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ n : ℕ in atTop, μ (s n) < c :=
    hlim.eventually (gt_mem_nhds hxc)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  have hn' : μ (s n) < c := hn n le_rfl
  have hinv : 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds x hinv] with y hy
  have hdist : dist y x < (((n + 1 : ℕ) : ℝ))⁻¹ := hy
  have hsub : Metric.closedBall y r ⊆ s n := by
    apply Metric.closedBall_subset_closedBall'
    linarith
  exact (measure_mono hsub).trans_lt hn'

/-- The good set is measurable for the Borel σ-algebra of the metric space `CodedLooptree e` (the
slice-1 instances `CodedLooptree.instMeasurableSpace`, `CodedLooptree.instBorelSpace` used by
`looptreeMass`): closed-ball masses are upper semicontinuous in the centre (reverse Fatou, finite
measure), and monotone in the radius with `r ↦ ofReal r ^ d` continuous, so the rational radii
`q ∈ (0,1/n]` suffice. -/
theorem measurableSet_looptreeMassGoodSet (e : LoopExcursion) (d : ℝ≥0) :
    MeasurableSet (looptreeMassGoodSet e d) := by
  let μ := (looptreeMass e : Measure (CodedLooptree e))
  let τ : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
  have hτ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hgood : looptreeMassGoodSet e d = ⋃ n, ⋂ q : ℚ,
      {x | 0 < (q : ℝ) → (q : ℝ) ≤ τ n →
        μ (Metric.closedBall x (q : ℝ)) ≤ ENNReal.ofReal (q : ℝ) ^ (d : ℝ)} := by
    ext x
    constructor
    · rintro ⟨ε, hε, hbound⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hn' : τ n < ε := by simpa [τ, one_div] using hn
      apply mem_iUnion.2
      refine ⟨n, mem_iInter.2 fun q => ?_⟩
      intro hq hqτ
      exact hbound q hq (hqτ.trans hn'.le)
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      have hquant := mem_iInter.1 hn
      refine ⟨τ n / 2, by positivity, fun r hr hrτ => ?_⟩
      have hrτ' : r < τ n := by
        have hpos := hτ n
        linarith
      by_contra! hviol
      have hc : Continuous (fun z : ℝ => ENNReal.ofReal z ^ (d : ℝ)) :=
        ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal
      let R := min (τ n) (r + 1)
      have hrR : r < R := lt_min hrτ' (by linarith)
      let V := (fun z : ℝ => ENNReal.ofReal z ^ (d : ℝ)) ⁻¹'
          Iio (μ (Metric.closedBall x r)) ∩ Iio R
      have hVopen : IsOpen V := (hc.isOpen_preimage _ isOpen_Iio).inter isOpen_Iio
      have hrV : r ∈ V := ⟨hviol, hrR⟩
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hVopen r hrV
      let R' := min R (r + δ)
      have hrR' : r < R' := lt_min hrR (by linarith)
      obtain ⟨q : ℚ, hrq, hqR'⟩ := exists_rat_btwn hrR'
      have hqR : (q : ℝ) < R := hqR'.trans_le (min_le_left _ _)
      have hqτ : (q : ℝ) ≤ τ n := (hqR.trans_le (min_le_left _ _)).le
      have hqdist : dist (q : ℝ) r < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrq)]
        have hqδ : (q : ℝ) < r + δ := hqR'.trans_le (min_le_right _ _)
        linarith
      have hqV : (q : ℝ) ∈ V := hsub (Metric.mem_ball.mpr hqdist)
      have hmeasure : μ (Metric.closedBall x r) ≤ μ (Metric.closedBall x (q : ℝ)) :=
        measure_mono (Metric.closedBall_subset_closedBall hrq.le :
          Metric.closedBall x r ⊆ Metric.closedBall x (q : ℝ))
      have hqbound := hquant q (show 0 < (q : ℝ) from hr.trans hrq) hqτ
      exact (not_lt_of_ge (hmeasure.trans hqbound)) hqV.1
  rw [hgood]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro q
  have hmeas : Measurable (fun x => μ (Metric.closedBall x (q : ℝ))) :=
    (upperSemicontinuous_measure_closedBall μ (q : ℝ)).measurable
  by_cases hq : 0 < (q : ℝ)
  · by_cases hqτ : (q : ℝ) ≤ τ n
    · simpa only [hq, hqτ, true_implies] using measurableSet_le hmeas measurable_const
    · simp [hqτ]
  · simp [hq]

/-- Conversion at the measure level: if for Lebesgue-a.e. centre time `u` the raw open-ball mass
satisfies an eventual dyadic bound with strict slack, then `ν`-a.e. point lies in the good set.
For stable excursions, the stochastic fibre input is proved by
`ae_looptreeBallMass_le_stable_fibre`; this theorem performs the deterministic conversion
([CurienKortchemski2014] l. 926). -/
theorem ae_mem_looptreeMassGoodSet_of_ae_dyadic (e : LoopExcursion) {a b C : ℝ} {d : ℝ≥0}
    (ha : 0 < a) (hslack : (d : ℝ) * a < b)
    (h : ∀ᵐ u : unitInterval, ∀ᶠ k : ℕ in atTop,
      looptreeBallMass e.1 u (((2 : ℝ)⁻¹ ^ k) ^ a) ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ k) ^ b)) :
    ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)), x ∈ looptreeMassGoodSet e d := by
  apply ae_looptreeMass_of_ae_volume e _ (measurableSet_looptreeMassGoodSet e d)
  filter_upwards [h] with u hu
  apply exists_closedBall_le_of_eventually_dyadic_ball_le e (looptreeProjection e u) ha hslack
  filter_upwards [hu] with k hk
  simpa only [← looptreeMass_ball_eq_looptreeBallMass] using hk

/-- Source-parameter conversion: if for Lebesgue-a.e. centre `u`, eventually along `ε = 2⁻¹^k`,
some jump time is a barrier with windows `ε`, `ε^{1-η}` and radius `ε^{1/α+η}`, and
`d (1/α + η) < 1 - η`, then `ν`-a.e. point lies in the good set. The stable stochastic barrier
input is proved by `ae_eventually_dyadic_looptreeJumpBarrier`; this theorem performs the
deterministic conversion of `lem:borninf` ([CurienKortchemski2014] l. 926–942). -/
theorem ae_mem_looptreeMassGoodSet_of_ae_jumpBarrier (e : LoopExcursion) {α η : ℝ} {d : ℝ≥0}
    (hα : 0 < α) (hη : 0 ≤ η) (hslack : (d : ℝ) * (1 / α + η) < 1 - η)
    (h : ∀ᵐ u : unitInterval, ∀ᶠ k : ℕ in atTop, ∃ T : unitInterval,
      IsLooptreeJumpBarrier e.1 u T ((2 : ℝ)⁻¹ ^ k) (((2 : ℝ)⁻¹ ^ k) ^ (1 - η))
        (((2 : ℝ)⁻¹ ^ k) ^ (1 / α + η))) :
    ∀ᵐ x ∂(looptreeMass e : Measure (CodedLooptree e)), x ∈ looptreeMassGoodSet e d := by
  have hexp : 0 < 1 / α + η := by positivity
  apply ae_mem_looptreeMassGoodSet_of_ae_dyadic e hexp hslack
  filter_upwards [h] with u hu
  filter_upwards [hu] with k hk
  obtain ⟨T, hB⟩ := hk
  let ε := (2 : ℝ)⁻¹ ^ k
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; exact pow_le_one₀ (by positivity) (by norm_num)
  calc
    looptreeBallMass e.1 u (ε ^ (1 / α + η)) =
        (looptreeMass e : Measure (CodedLooptree e))
          (Metric.ball (looptreeProjection e u) (ε ^ (1 / α + η))) :=
      (looptreeMass_ball_eq_looptreeBallMass e _ _).symm
    _ ≤ (looptreeMass e : Measure (CodedLooptree e))
          (Metric.closedBall (looptreeProjection e u) (ε ^ (1 / α + η))) :=
      measure_mono Metric.ball_subset_closedBall
    _ ≤ ENNReal.ofReal (2 * ε ^ (1 - η)) :=
      hB.looptreeMass_closedBall_le_rpow hη hε hε1

end BGW.Looptrees
