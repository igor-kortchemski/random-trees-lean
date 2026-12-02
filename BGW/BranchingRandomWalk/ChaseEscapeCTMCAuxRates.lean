/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxClockSpec
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRecovery
import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFoundation

/-!
# Local rate formulas for the finite competing-clock specification

Ordered finite configurations have neither an infected child of a susceptible parent nor a recovered
child of an infected parent. Consequently the public neighbour-count rates reduce to single clocks.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRates

open Filter MeasureTheory ProbabilityTheory
open BGW.BranchingRandomWalk BGW.LocallyFinite BGW.Probability
open ChaseEscapeCTMCAuxClockSpec
open scoped BigOperators Classical ENNReal NNReal Topology

variable {T : Tree}

private noncomputable local instance (U : Finset Address) :
    LinearOrder (ChaseEscapeClockLabel U) := chaseEscapeClockLabelLinearOrder U

private noncomputable local instance (U : Finset Address) :
    DecidableEq (ChaseEscapeClockLabel U) := chaseEscapeClockLabelDecEq U

private theorem extend_eq_of_mem {U : Finset Address} (c : ChaseEscapeFiniteConfig U)
    {u : Address} (hu : u ∈ U) : chaseEscapeExtendConfig U c u = c ⟨u, hu⟩ := by
  simp [chaseEscapeExtendConfig, hu]

private theorem no_infected_child_of_s {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} (hord : OrderedConfig U c) (u : ↥U)
    (hu : c u = .S) (j : ℕ) :
    chaseEscapeExtendConfig U c (u.1 ++ [j]) ≠ .I := by
  by_cases hv : u.1 ++ [j] ∈ U
  · rw [extend_eq_of_mem c hv]
    let v : ↥U := ⟨u.1 ++ [j], hv⟩
    have hvnil : v.1 ≠ [] := by simp [v]
    rcases (hord v hvnil).1 with hvS | ⟨p, hp, hpS⟩
    · change c v ≠ .I
      simp [hvS]
    · have hpu : p = u := by
        apply Subtype.ext
        simpa [IsFiniteParent, v] using hp
      have huS : c u ≠ .S := by simpa [hpu] using hpS
      exact (huS hu).elim
  · simp [chaseEscapeExtendConfig, hv]

private theorem no_recovered_child_of_i {U : Finset Address}
    {c : ChaseEscapeFiniteConfig U} (hord : OrderedConfig U c) (u : ↥U)
    (hu : c u = .I) (j : ℕ) :
    chaseEscapeExtendConfig U c (u.1 ++ [j]) ≠ .R := by
  by_cases hv : u.1 ++ [j] ∈ U
  · rw [extend_eq_of_mem c hv]
    let v : ↥U := ⟨u.1 ++ [j], hv⟩
    have hvnil : v.1 ≠ [] := by simp [v]
    rcases (hord v hvnil).2 with hvR | ⟨p, hp, hpR⟩
    · exact hvR
    · have hpu : p = u := by
        apply Subtype.ext
        simpa [IsFiniteParent, v] using hp
      have huR : c u = .R := by simpa [hpu] using hpR
      rw [hu] at huR
      exfalso
      exact (by decide : ChaseEscapeStatus.I ≠ ChaseEscapeStatus.R) huR
  · simp [chaseEscapeExtendConfig, hv]

private theorem infectionRate_eq_active (lam : ℝ) (hlam : 0 < lam)
    {U : Finset Address} (hU : IsChaseEscapeSubtree T U)
    {c : ChaseEscapeFiniteConfig U} (hord : OrderedConfig U c) (u : ↥U) :
    chaseEscapeInfectionRate T lam (chaseEscapeExtendConfig U c) u.1 =
      if Sum.inl u ∈ (chaseEscapeClockSpec lam hlam U).active c then lam else 0 := by
  classical
  by_cases ha : Sum.inl u ∈ (chaseEscapeClockSpec lam hlam U).active c
  · rw [ite_eq_left ha]
    obtain ⟨hu, p, hp, hpi⟩ := (active_inl_iff c u).mp ha
    change ChaseEscapeCTMCAuxRecovery.infectionRate .S .I T lam
      (chaseEscapeExtendConfig U c) u.1 = lam
    rw [ChaseEscapeCTMCAuxRecovery.infectionRate_of_no_infected_child]
    · have huE : chaseEscapeExtendConfig U c u.1 = .S := by
        rw [extend_eq_of_mem c u.2, hu]
      rw [huE]
      have hv : u.1.dropLast ∈ U := by rw [← hp]; exact p.2
      have heq : p = ⟨u.1.dropLast, hv⟩ := Subtype.ext hp
      rw [extend_eq_of_mem c hv, ← heq, hpi]
      have hnil : u.1 ≠ [] := by
        intro hnil
        have heq0 : p = u := Subtype.ext (by
          have hpval : p.1 = u.1.dropLast := hp
          rw [hpval, hnil]
          rfl)
        have hpi' : c u = .I := by simpa [← heq0] using hpi
        rw [hu] at hpi'
        exact (by decide : ChaseEscapeStatus.S ≠ ChaseEscapeStatus.I) hpi'
      simp [hnil, hlam, hU.2.1 u.1 u.2]
    · exact fun j _ => no_infected_child_of_s hord u hu j
  · rw [ite_eq_right ha]
    by_cases hu : c u = .S
    · change ChaseEscapeCTMCAuxRecovery.infectionRate .S .I T lam
        (chaseEscapeExtendConfig U c) u.1 = 0
      rw [ChaseEscapeCTMCAuxRecovery.infectionRate_of_no_infected_child]
      · have huE : chaseEscapeExtendConfig U c u.1 = .S := by
          rw [extend_eq_of_mem c u.2, hu]
        rw [huE]
        by_cases hnil : u.1 = []
        · simp [hnil]
        · have hp : chaseEscapeExtendConfig U c u.1.dropLast ≠ .I := by
            intro hpI
            apply ha
            apply (active_inl_iff c u).mpr
            have hv : u.1.dropLast ∈ U := hU.2.2 u.1 u.2
            rw [extend_eq_of_mem c hv] at hpI
            exact ⟨hu, ⟨u.1.dropLast, hv⟩, rfl, hpI⟩
          simp [hnil, hp]
      · exact fun j _ => no_infected_child_of_s hord u hu j
    · simp [chaseEscapeInfectionRate, extend_eq_of_mem c u.2, hu]

private theorem recoveryRate_eq_active (lam : ℝ) (hlam : 0 < lam)
    {U : Finset Address} (hU : IsChaseEscapeSubtree T U)
    {c : ChaseEscapeFiniteConfig U} (hord : OrderedConfig U c) (u : ↥U) :
    chaseEscapeRecoveryRate T (chaseEscapeExtendConfig U c) u.1 =
      if Sum.inr u ∈ (chaseEscapeClockSpec lam hlam U).active c then 1 else 0 := by
  classical
  by_cases ha : Sum.inr u ∈ (chaseEscapeClockSpec lam hlam U).active c
  · rw [ite_eq_left ha]
    obtain ⟨hu, hp⟩ := (active_inr_iff c u).mp ha
    have hnil : u.1 = [] ∨ chaseEscapeExtendConfig U c u.1.dropLast = .R := by
      rcases hp with hnil | ⟨p, hp, hpR⟩
      · exact Or.inl hnil
      · have hv : u.1.dropLast ∈ U := by
          rw [← hp]
          exact p.2
        exact Or.inr (by
          rw [extend_eq_of_mem c hv]
          have heq : p = ⟨u.1.dropLast, hv⟩ := Subtype.ext hp
          simpa [heq] using hpR)
    change ChaseEscapeCTMCAuxRecovery.recoveryRate .I .R T
      (chaseEscapeExtendConfig U c) u.1 = 1
    exact ChaseEscapeCTMCAuxRecovery.recoveryRate_eq_one .I .R T
      (chaseEscapeExtendConfig U c) u.1 (hU.2.1 u.1 u.2)
      (by rw [extend_eq_of_mem c u.2, hu]) (fun j _ => no_recovered_child_of_i hord u hu j) hnil
  · rw [ite_eq_right ha]
    by_cases hu : c u = .I
    · by_cases hnil : u.1 = []
      · exact (ha ((active_inr_iff c u).mpr ⟨hu, Or.inl hnil⟩)).elim
      · have hp : chaseEscapeExtendConfig U c u.1.dropLast ≠ .R := by
          intro hpR
          have hv : u.1.dropLast ∈ U := hU.2.2 u.1 u.2
          rw [extend_eq_of_mem c hv] at hpR
          apply ha
          apply (active_inr_iff c u).mpr
          exact ⟨hu, Or.inr ⟨⟨u.1.dropLast, hv⟩, rfl, hpR⟩⟩
        exact ChaseEscapeCTMCAuxRecovery.recoveryRate_eq_zero_of_not_active .I .R T
          (chaseEscapeExtendConfig U c) u.1 (hU.2.1 u.1 u.2) hnil hp
          (fun j _ => no_recovered_child_of_i hord u hu j)
    · simp [chaseEscapeRecoveryRate, extend_eq_of_mem c u.2, hu]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxRates
