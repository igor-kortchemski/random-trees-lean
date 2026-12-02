/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.Convergence

import Mathlib.Geometry.Euclidean.Sphere.SecondInter

/-!
# Checks for lamination convergence

This consumer checks a constant finite-partition realization, a counterexample showing that the
reverse accumulation condition cannot be omitted, and finite fans converging to the full disk.
-/

@[expose] public section

open Set Filter Topology
open TopologicalSpace

namespace BGW.Laminations

/-! ## A constant finite-partition realization -/

/-- Test through the maintained convergence interface: regard `finiteCompacts P` as the
coded compacts of `finiteChordRelation P`, use forward approximation of the constant relation and
finiteness to obtain the reverse accumulation inclusion, and apply
`tendsto_codedCompactsOfRelation`. -/
example {n : ℕ}
    (P : BGW.Combinatorics.NonCrossingPartition n) :
    Tendsto (fun _ : ℕ => finiteCompacts P) atTop (𝓝 (finiteCompacts P)) := by
  unfold finiteCompacts
  apply tendsto_codedCompactsOfRelation
  · intro p hp ε hε
    exact Eventually.of_forall fun _ => ⟨p, hp, by simpa using hε⟩
  · rintro p ⟨φ, hφ, q, hq, hq_lim⟩
    exact (Set.finite_range _).isClosed.mem_of_tendsto hq_lim (Eventually.of_forall hq)

/-! ## Failure without the reverse inclusion -/

/-- The interior boundary time `1/2` used in the reverse-inclusion counterexample. -/
private noncomputable def counterexampleMidpoint : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- The counterexample target is the empty chord relation, whose total coding is only the degenerate
zero chord. -/
private def counterexampleTargetRelation : Set (unitInterval × unitInterval) := ∅

/-- At every stage the counterexample relation consists only of the chord from time zero to time
`1/2`. -/
private noncomputable def counterexampleRelation (_n : ℕ) : Set (unitInterval × unitInterval) :=
  {(0, counterexampleMidpoint)}

/-- Forward approximation of the empty counterexample target holds vacuously. -/
private theorem approximatesRelation_counterexample :
    ApproximatesRelation counterexampleTargetRelation counterexampleRelation := by
  intro p hp
  simp [counterexampleTargetRelation] at hp

/-- Every counterexample approximant is a noncrossing one-chord family. -/
private theorem nonCrossingFamily_counterexampleRelation (n : ℕ) :
    NonCrossingFamily (counterexampleRelation n) := by
  intro p hp q hq
  simp only [counterexampleRelation, mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Or.inl rfl

/-- The empty counterexample target is a noncrossing family. -/
private theorem nonCrossingFamily_counterexampleTargetRelation :
    NonCrossingFamily counterexampleTargetRelation := by
  intro p hp
  simp [counterexampleTargetRelation] at hp

/-- The repeated nondegenerate chord belongs to the accumulation relation, so the reverse inclusion
into the empty target fails. -/
private theorem not_limitRelation_counterexample_subset :
    ¬ limitRelation counterexampleRelation ⊆ counterexampleTargetRelation := by
  intro h
  have hp : (0, counterexampleMidpoint) ∈ limitRelation counterexampleRelation := by
    refine ⟨id, strictMono_id, fun _ => (0, counterexampleMidpoint), ?_, tendsto_const_nhds⟩
    intro n
    simp [counterexampleRelation]
  have hp' := h hp
  simp [counterexampleTargetRelation] at hp'

private theorem boundaryPoint_counterexampleMidpoint :
    (boundaryPoint counterexampleMidpoint : ℂ) = -1 := by
  unfold boundaryPoint counterexampleMidpoint
  change Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ))) = -1
  have he : -2 * (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem zero_mem_counterexampleCompacts (n : ℕ) :
    (0 : ClosedDisk) ∈ (codedCompactsOfRelation (counterexampleRelation n) : Set ClosedDisk) := by
  apply subset_closure
  apply Or.inr
  refine Set.mem_iUnion.mpr ⟨(0, counterexampleMidpoint), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · simp [counterexampleRelation]
  · change (0 : ℂ) ∈ segment ℝ (boundaryPoint 0 : ℂ)
      (boundaryPoint counterexampleMidpoint : ℂ)
    rw [boundaryPoint_counterexampleMidpoint]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [boundaryPoint]

/-- Forward approximation and both noncrossing hypotheses hold for the counterexample, yet its
constant nondegenerate-chord coding does not converge to the empty relation's singleton coding.
This witnesses that the reverse-inclusion hypothesis cannot be omitted from the two-sided theorem.
-/
private theorem not_tendsto_codedCompactsOfRelation_counterexample :
    ¬ Tendsto (fun n => codedCompactsOfRelation (counterexampleRelation n)) atTop
      (𝓝 (codedCompactsOfRelation counterexampleTargetRelation)) := by
  intro hlim
  have hconst : Tendsto (fun n => codedCompactsOfRelation (counterexampleRelation n)) atTop
      (𝓝 (codedCompactsOfRelation (counterexampleRelation 0))) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hconst hlim
  have hz : (0 : ClosedDisk) ∈
      (codedCompactsOfRelation counterexampleTargetRelation : Set ClosedDisk) := by
    rw [← heq]
    exact zero_mem_counterexampleCompacts 0
  have htarget : (codedCompactsOfRelation counterexampleTargetRelation : Set ClosedDisk) =
      {boundaryPoint 0} := by
    change closure (codedSet counterexampleTargetRelation) = _
    rw [show codedSet counterexampleTargetRelation = chord 0 0 by
      simp [codedSet, counterexampleTargetRelation]]
    rw [(isCompact_chord 0 0).isClosed.closure_eq]
    ext z
    simp [chord, Set.mem_ofPred_eq]
    exact Subtype.coe_injective.eq_iff
  rw [htarget, mem_singleton_iff] at hz
  have hz' := congrArg Subtype.val hz
  norm_num [boundaryPoint] at hz'

/-! ## Finite fans approaching a maximal fan -/

/-- The full fan relation consists of every ordered chord pair whose first endpoint time is zero.
Its coded chords therefore all share the boundary point at time zero. -/
private def fanRelation : Set (unitInterval × unitInterval) :=
  {p | p.1 = 0}

/-- The total compact coding of the full fan. -/
private noncomputable def fanCompacts : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation fanRelation

/-- At stage `n`, the finite fan joins time zero to each of the `n+1` finite label times
`labelTime i`.
The zero chord supplied by total coding covers the omitted label time zero. -/
private noncomputable def finiteFanRelation (n : ℕ) : Set (unitInterval × unitInterval) :=
  Set.range (fun i : Fin (n + 1) => (0, labelTime i))

/-- The compact realization of the finite fan at stage `n`. -/
private noncomputable def finiteFanCompacts (n : ℕ) : NonemptyCompacts ClosedDisk :=
  codedCompactsOfRelation (finiteFanRelation n)

private noncomputable def unitSphere : EuclideanGeometry.Sphere ℂ := ⟨0, 1⟩

private theorem boundaryPoint_mem_unitSphere (t : unitInterval) :
    (boundaryPoint t : ℂ) ∈ unitSphere := by
  change dist (boundaryPoint t : ℂ) 0 = 1
  rw [dist_zero_right]
  simp [boundaryPoint, Complex.norm_exp]

private theorem mem_affineSpan_pair_of_mem_segment {a b z : ℂ}
    (hz : z ∈ segment ℝ a b) : z ∈ line[ℝ, a, b] := by
  rw [segment_eq_image] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  have hline : (1 - u) • a + u • b = AffineMap.lineMap a b u :=
    (AffineMap.lineMap_apply_module a b u).symm
  change (1 - u) • a + u • b ∈ line[ℝ, a, b]
  rw [hline]
  exact AffineMap.lineMap_mem_affineSpan_pair u a b

private theorem chord_zero_eq_of_open_inter {s t : unitInterval} {z : ℂ}
    (hzs : z ∈ openSegment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint s : ℂ))
    (hzt : z ∈ openSegment ℝ (boundaryPoint 0 : ℂ) (boundaryPoint t : ℂ)) :
    chord 0 s = chord 0 t := by
  let a : ℂ := boundaryPoint 0
  let b : ℂ := boundaryPoint s
  let c : ℂ := boundaryPoint t
  change z ∈ openSegment ℝ a b at hzs
  change z ∈ openSegment ℝ a c at hzt
  by_cases hza : z = a
  · rw [hza] at hzs hzt
    have hb : b = a := (left_mem_openSegment_iff.mp hzs).symm
    have hc : c = a := (left_mem_openSegment_iff.mp hzt).symm
    change chord 0 s = chord 0 t
    ext x
    change (x : ℂ) ∈ segment ℝ a b ↔ (x : ℂ) ∈ segment ℝ a c
    rw [hb, hc]
  · have hzb : z ∈ line[ℝ, a, b] := mem_affineSpan_pair_of_mem_segment
      (openSegment_subset_segment ℝ a b hzs)
    have hzc : z ∈ line[ℝ, a, c] := mem_affineSpan_pair_of_mem_segment
      (openSegment_subset_segment ℝ a c hzt)
    have hab : line[ℝ, a, z] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_right_mem_of_ne hzb hza
    have hac : line[ℝ, a, z] = line[ℝ, a, c] :=
      affineSpan_pair_eq_of_right_mem_of_ne hzc hza
    have hbc : line[ℝ, a, b] = line[ℝ, a, c] := hab.symm.trans hac
    have hc_line : c ∈ line[ℝ, a, b] := by
      rw [hbc]
      exact right_mem_affineSpan_pair ℝ a c
    have hc_sphere : c ∈ unitSphere := boundaryPoint_mem_unitSphere t
    have hb_sphere : b ∈ unitSphere := boundaryPoint_mem_unitSphere s
    have hb_line : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
    have ha_sphere : a ∈ unitSphere := boundaryPoint_mem_unitSphere 0
    have hcases := (unitSphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
      ha_sphere hc_line).mpr hc_sphere
    have hbases := (unitSphere.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair
      ha_sphere hb_line).mpr hb_sphere
    rcases hcases with hc | hc
    · rw [hc, openSegment_same] at hzt
      exact (hza (by simpa only [mem_singleton_iff] using hzt)).elim
    · rcases hbases with hb | hb
      · rw [hb, openSegment_same] at hzs
        exact (hza (by simpa only [mem_singleton_iff] using hzs)).elim
      · change chord 0 s = chord 0 t
        ext x
        change (x : ℂ) ∈ segment ℝ a b ↔ (x : ℂ) ∈ segment ℝ a c
        rw [hb, hc]

/-- All chords in the full fan share an endpoint, so distinct open chords are disjoint. -/
private theorem nonCrossingFamily_fanRelation : NonCrossingFamily fanRelation := by
  rintro ⟨a, s⟩ hp ⟨b, t⟩ hq
  change a = 0 at hp
  change b = 0 at hq
  subst a
  subst b
  by_cases heq : chord 0 s = chord 0 t
  · exact Or.inl heq
  · apply Or.inr
    rw [Set.disjoint_left]
    intro z hzs hzt
    apply heq
    exact chord_zero_eq_of_open_inter hzs hzt

/-- Every finite fan inherits the noncrossing property from the full fan. -/
private theorem nonCrossingFamily_finiteFanRelation (n : ℕ) :
    NonCrossingFamily (finiteFanRelation n) := by
  rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩
  exact nonCrossingFamily_fanRelation (0, labelTime i) rfl (0, labelTime j) rfl

/-- The full fan is a genuine geodesic lamination in the compact carrier. -/
private theorem isGeodesicLamination_fanCompacts : IsGeodesicLamination fanCompacts :=
  isGeodesicLamination_codedCompactsOfRelation nonCrossingFamily_fanRelation

private noncomputable def boundaryTimeOfCircle (z : Circle) : unitInterval :=
  ⟨Int.fract (-z.val.arg / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private theorem boundaryPoint_boundaryTimeOfCircle (z : Circle) :
    (boundaryPoint (boundaryTimeOfCircle z) : ℂ) = z := by
  have hθ : Complex.exp (z.val.arg * Complex.I) = z := by
    exact congrArg Subtype.val (Circle.exp_arg z)
  rw [← hθ]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨⌊-z.val.arg / (2 * Real.pi)⌋, ?_⟩
  change -2 * (Real.pi : ℂ) * Complex.I *
      ((Int.fract (-z.val.arg / (2 * Real.pi)) : ℝ) : ℂ) = _
  rw [← Int.self_sub_floor (-z.val.arg / (2 * Real.pi))]
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

/-- Every point of the closed disk lies on a chord from the boundary point at time zero to some
boundary point; hence the compact set coded by the full fan is the entire closed disk. -/
private theorem fanCompacts_eq_univ : (fanCompacts : Set ClosedDisk) = Set.univ := by
  ext z
  simp only [mem_univ, iff_true]
  apply subset_closure
  apply Or.inr
  let a : ℂ := boundaryPoint 0
  let w : ℂ := unitSphere.secondInter a ((z : ℂ) - a)
  have ha : a ∈ unitSphere := boundaryPoint_mem_unitSphere 0
  have hz : dist (z : ℂ) unitSphere.center ≤ unitSphere.radius := z.property
  have hzw : Wbtw ℝ a (z : ℂ) w := unitSphere.wbtw_secondInter ha hz
  have hw : ‖w‖ = 1 := by
    have hdist := unitSphere.secondInter_dist a ((z : ℂ) - a)
    change dist w 0 = dist a 0 at hdist
    rw [dist_zero_right, dist_zero_right] at hdist
    exact hdist.trans (mem_sphere_zero_iff_norm.mp ha)
  let wc : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  let t : unitInterval := boundaryTimeOfCircle wc
  refine Set.mem_iUnion.mpr ⟨(0, t), Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩
  change (z : ℂ) ∈ segment ℝ a (boundaryPoint t : ℂ)
  rw [boundaryPoint_boundaryTimeOfCircle]
  exact hzw.mem_segment

/-- The full fan is maximal under adjoining compatible chords: every chord compatible with all fan
chords already lies in its coding. -/
private theorem fanCompacts_maximal :
    ∀ p : unitInterval × unitInterval,
      (∀ q ∈ fanRelation, NonCrossingPair p q) →
      chord p.1 p.2 ⊆ (fanCompacts : Set ClosedDisk) := by
  intro p hp
  rw [fanCompacts_eq_univ]
  exact subset_univ _

private theorem dist_labelTime_self_zero (n : ℕ) :
    dist (0 : unitInterval) (labelTime (0 : Fin (n + 1))) = 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hval : ((labelTime (0 : Fin (n + 1)) : unitInterval) : ℝ) =
      1 / ((n : ℝ) + 1) := by
    norm_num [labelTime]
  rw [Subtype.dist_eq, Real.dist_eq, hval]
  change |(0 : ℝ) - 1 / ((n : ℝ) + 1)| = _
  rw [zero_sub, abs_neg, abs_of_pos hpos]

/-- The equally spaced finite label times become dense in the unit interval, so the finite fans
approach every chord pair of the full fan in the forward relation sense. -/
private theorem approximatesRelation_fanRelation_finiteFanRelation :
    ApproximatesRelation fanRelation finiteFanRelation := by
  rintro ⟨a, t⟩ hp ε hε
  change a = 0 at hp
  subst a
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    exact_mod_cast Nat.add_le_add_right hn 1
  by_cases ht : (t : ℝ) = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst t
    let i : Fin (n + 1) := 0
    refine ⟨(0, labelTime i), ⟨i, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    change dist (0 : unitInterval) (labelTime i) < ε
    rw [show i = (0 : Fin (n + 1)) from rfl, dist_labelTime_self_zero]
    exact hden.trans_lt hN
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    let k : ℕ := ⌈(t : ℝ) * ((n : ℝ) + 1)⌉₊
    have hkpos : 0 < k := Nat.ceil_pos.mpr (mul_pos htpos hnpos)
    have hk_le : k ≤ n + 1 := by
      apply Nat.ceil_le.mpr
      calc
        (t : ℝ) * ((n : ℝ) + 1) ≤ 1 * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right t.2.2 hnpos.le
        _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    let i : Fin (n + 1) := ⟨k - 1, by omega⟩
    have hki : ((labelTime i : ℝ)) = (k : ℝ) / ((n : ℝ) + 1) := by
      change ((k - 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = _
      rw [Nat.sub_add_cancel hkpos]
      push_cast
      ring
    have hlo : (t : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) := by
      apply (le_div_iff₀ hnpos).mpr
      exact Nat.le_ceil ((t : ℝ) * ((n : ℝ) + 1))
    have hhi : (k : ℝ) / ((n : ℝ) + 1) < (t : ℝ) + 1 / ((n : ℝ) + 1) := by
      apply (div_lt_iff₀ hnpos).mpr
      calc
        (k : ℝ) < (t : ℝ) * ((n : ℝ) + 1) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg t.2.1 hnpos.le)
        _ = ((t : ℝ) + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
          field_simp
    refine ⟨(0, labelTime i), ⟨i, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, hki]
    have hdist : dist (t : ℝ) ((k : ℝ) / ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact hdist.trans (hden.trans_lt hN)

/-- Finite fan laminations converge in Hausdorff metric to the full fan, with no separate
reverse-inclusion premise. Since the fan target is the whole disk, this is a geometry sanity check,
not a test of maximality on a proper target. -/
private theorem tendsto_finiteFanCompacts :
    Tendsto finiteFanCompacts atTop (𝓝 fanCompacts) := by
  exact tendsto_codedCompactsOfRelation_of_maximal finiteFanRelation fanRelation
    approximatesRelation_fanRelation_finiteFanRelation nonCrossingFamily_finiteFanRelation
    fanCompacts_maximal

end BGW.Laminations
