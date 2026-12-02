/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreePrefix
public import BGW.StableTrees.LeafConditioning.LeafLimitsGeneral.Residue
import BGW.StableTrees.LeafConditioning.GeneralAFunctional.TreeEvents
import BGW.StableTrees.LeafConditioning.GeneralA.Arithmetic
import BGW.StableTrees.LeafConditioning.GeneralA.MarkedLaw

/-!
# Pending-tree residues

The residue of a pending-tree count after a supported surviving prefix and its bounded lattice
projection. The mathematical source is [Kortchemski2012], §8. Proof adapted from the formalization
accompanying [Kortchemski2012],
`BGWLeaves/GeneralAFunctional/TreeResidue.lean`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.GeneralAFunctional

open MeasureTheory ProbabilityTheory Filter Set BGW
open BGW.StableTrees BGW.StableTrees.DiscreteForest BGW.LocallyFinite
open BGW.StableTrees.LeafConditioning
open scoped ENNReal Topology

noncomputable section

/-- On a supported degree word, the walk endpoint plus the marked-entry count lies on the
arithmetic lattice. No surviving-prefix assumption is needed for this finite identity. -/
theorem prefix_arithmetic {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    (A : Set ℕ) (a : List ℕ) (ha : ∀ d ∈ a, μ d ≠ 0) :
    (arithFactor μ A : ℤ) ∣ prefixWalk a + (prefixMarks A a : ℤ) := by
  induction a with
  | nil => simp [prefixWalk, prefixMarks]
  | cons d a ih =>
    have hd : ∀ {s : ℤ}, s ∈ arithSet μ A → (arithFactor μ A : ℤ) ∣ s :=
      fun h => GeneralA.Arithmetic.arithFactor_dvd hc hne h
    have hi := ih (fun k hk => ha k (List.mem_cons_of_mem d hk))
    have hdμ := ha d List.mem_cons_self
    by_cases hdA : d ∈ A
    · have hstep : (arithFactor μ A : ℤ) ∣ (d : ℤ) :=
        hd ⟨d, hdμ, Or.inl ⟨hdA, rfl⟩⟩
      have h := hstep.add hi
      convert h using 1
      simp [prefixWalk, prefixMarks, hdA]
      ring
    · have hstep : (arithFactor μ A : ℤ) ∣ (d : ℤ) - 1 :=
        hd ⟨d, hdμ, Or.inr ⟨hdA, rfl⟩⟩
      have h := hstep.add hi
      convert h using 1
      simp [prefixWalk, prefixMarks, hdA]
      ring

/-- A supported surviving prefix of an admissible target has the pending-tree residue.
Natural subtraction is used for the unrevealed marks before casting to the integers. -/
theorem pending_residue {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} {n : ℕ} (hn : ZetaAAdmissible μ A n)
    {a : List ℕ} (hs : IsSurvivingPrefix a) (ha : ∀ d ∈ a, μ d ≠ 0)
    (hkn : prefixMarks A a ≤ n) :
    (arithFactor μ A : ℤ) ∣ ((n - prefixMarks A a : ℕ) : ℤ) - prefixStack a := by
  have hadm : (arithFactor μ A : ℤ) ∣ (n : ℤ) - 1 := by
    by_contra hd
    exact ((zetaAAdmissible_iff_measure_ne_zero μ hc hne A n).mp hn)
      (GeneralA.MarkedLaw.zetaA_eq_zero_of_not_dvd (A := A) hc hne n hd)
  have hd := hadm.sub (prefix_arithmetic hc hne A a ha)
  rw [prefixStack_cast hs, Nat.cast_sub hkn]
  convert hd using 1
  ring

/-- Project a candidate pending endpoint `j` onto the residue class of `n - k` modulo `e`.
By definition this is `Residue.natProject e ((n - k : ℕ) : ℤ) j`; `n - k` is truncated natural
subtraction, so for `k > n` the target residue is that of `0`. For `0 < e` the value lies in
`[j, j + e)` (`pendingProject_bounds`), has the residue of `n - k` (`pendingProject_residue`),
and equals `j` when `j` already has that residue (`SupportLattice.natProject_eq_self`); for
`e = 1` it fixes every input. For `e = 0` the value is the junk `n - k`. -/
def pendingProject (e n k j : ℕ) : ℕ :=
  LeafLimitsGeneral.Residue.natProject e ((n - k : ℕ) : ℤ) j

/-- For positive span, the projected pending endpoint has the required integer residue. -/
theorem pendingProject_residue {e : ℕ} (he : 0 < e) (n k j : ℕ) :
    (e : ℤ) ∣ ((n - k : ℕ) : ℤ) - pendingProject e n k j :=
  LeafLimitsGeneral.Residue.natProject_dvd he _ _

/-- For positive span, the projected pending endpoint moves forward from `j` by less than `e`.
-/
theorem pendingProject_bounds {e : ℕ} (he : 0 < e) (n k j : ℕ) :
    j ≤ pendingProject e n k j ∧ pendingProject e n k j < j + e :=
  LeafLimitsGeneral.Residue.natProject_bounds he _ _

/-- The residue projection fixes the actual pending stack of a supported surviving prefix.
Admissibility of `n` and the bound on the revealed marks select the same lattice as
`pending_residue`. -/
theorem pendingProject_prefix {μ : PMF ℕ} (hc : IsCritical μ) (hne : μ 1 ≠ 1)
    {A : Set ℕ} {n : ℕ} (hn : ZetaAAdmissible μ A n)
    {a : List ℕ} (hs : IsSurvivingPrefix a) (ha : ∀ d ∈ a, μ d ≠ 0)
    (hkn : prefixMarks A a ≤ n) :
    pendingProject (arithFactor μ A) n (prefixMarks A a) (prefixStack a) = prefixStack a := by
  unfold pendingProject LeafLimitsGeneral.Residue.natProject
  rw [LeafLimitsGeneral.Residue.project_eq_self (pending_residue hc hne hn hs ha hkn),
    Int.toNat_natCast]

/-- Arbitrarily moving target residues change a normalized pending endpoint by `o(1)` because the
forward lattice correction is bounded by the fixed positive span. -/
theorem pendingProject_normalized_tendsto {e : ℕ} (he : 0 < e)
    {n k j : ℕ → ℕ} {c : ℕ → ℝ} {x : ℝ} (hB : Tendsto c atTop atTop)
    (hj : Tendsto (fun i => (j i : ℝ) / c i) atTop (𝓝 x)) :
    Tendsto (fun i => (pendingProject e (n i) (k i) (j i) : ℝ) / c i) atTop (𝓝 x) := by
  have ht := LeafLimitsGeneral.Residue.project_normalized_tendsto he
    (r := fun i => ((n i - k i : ℕ) : ℤ)) (z := fun i => (j i : ℤ)) hB (by simpa using hj)
  convert ht using 1
  funext i
  rw [← LeafLimitsGeneral.Residue.natProject_cast he]
  simp only [Int.cast_natCast]
  rfl

end
end BGW.StableTrees.LeafConditioning.GeneralAFunctional
