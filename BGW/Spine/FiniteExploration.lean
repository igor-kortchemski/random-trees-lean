/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.EdgeMarks

/-!
# Finite determination of discrete exploration outputs

Strict comparisons on a finite observed address set stabilize under pointwise convergence when
the limiting marks are distinct. Finite determination then gives convergence of discrete outputs,
families of outputs, and marks selected by a stabilized address.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite
open scoped ENNReal Topology unitInterval

namespace BGW.Spine

/-- Two real mark fields induce the same strict order on a finite observed address set. -/
def SameOrderOn (s : Finset Address) (ℓ ℓ' : EdgeMarks ℝ) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, (ℓ u < ℓ v ↔ ℓ' u < ℓ' v)

/-- Pointwise convergence on the observed finite edge set eventually preserves all its strict
comparisons when the limit marks there are pairwise distinct. Ties are deliberately excluded. -/
theorem eventually_sameOrderOn {s : Finset Address} {ℓ : ℕ → EdgeMarks ℝ}
    {ℓ₀ : EdgeMarks ℝ}
    (hℓ : ∀ u ∈ s, Tendsto (fun n => ℓ n u) atTop (𝓝 (ℓ₀ u)))
    (hne : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ℓ₀ u ≠ ℓ₀ v) :
    ∀ᶠ n in atTop, SameOrderOn s ℓ₀ (ℓ n) := by
  have huv : ∀ u ∈ s, ∀ v ∈ s,
      ∀ᶠ n in atTop, (ℓ₀ u < ℓ₀ v ↔ ℓ n u < ℓ n v) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst v
      exact Filter.Eventually.of_forall fun n => by simp
    by_cases hlt : ℓ₀ u < ℓ₀ v
    · filter_upwards [(hℓ u hu).eventually_lt (hℓ v hv) hlt] with n hn
      exact iff_of_true hlt hn
    · have hgt : ℓ₀ v < ℓ₀ u :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hne u hu v hv huv))
      filter_upwards [(hℓ v hv).eventually_lt (hℓ u hu) hgt] with n hn
      exact iff_of_false hlt (not_lt_of_ge hn.le)
  filter_upwards [s.eventually_all.2 fun u hu => s.eventually_all.2 (huv u hu)] with n hn
  exact fun u hu v hv => hn u hu v hv

/-- A discrete observation is determined by the depth-`r` shape and strict order on `s` if those
data fix its value. Every observed address must be a genuine non-root edge of the limiting shape.
This is the finite determination of [FerayKortchemski2019, Remark 2.7 and the proof of
Lemma 2.11]: equal finite shapes and compatible edge orders make the finite-`k` `Find`
executions agree. Callers supply finite determination for their observation. -/
def DeterminedWithin {β : Type*} (obs : EdgeMarkedTree ℝ → β)
    (x : EdgeMarkedTree ℝ) (r : ℕ) (s : Finset Address) : Prop :=
  (∀ u ∈ s, u ≠ [] ∧ Present (truncate r x.1).toLocallyFinite u) ∧
    ∀ y, truncate r y.1 = truncate r x.1 → SameOrderOn s x.2 y.2 → obs y = obs x

/-- Finite determination turns eventual shape equality and observed-coordinate convergence into
eventual equality of a discrete output. -/
theorem eventually_obs_eq_of_determinedWithin {β : Type*} {obs : EdgeMarkedTree ℝ → β}
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ} {r : ℕ} {s : Finset Address}
    (hdet : DeterminedWithin obs x₀ r s)
    (hℓ : ∀ u ∈ s, Tendsto (fun n => (x n).2 u) atTop (𝓝 (x₀.2 u)))
    (hne : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → x₀.2 u ≠ x₀.2 v)
    (hshape : ∀ᶠ n in atTop, truncate r (x n).1 = truncate r x₀.1) :
    ∀ᶠ n in atTop, obs (x n) = obs x₀ := by
  filter_upwards [eventually_sameOrderOn hℓ hne, hshape] with n hn hsn
  exact hdet.2 (x n) hsn hn

/-- The local-convergence corollary for any discrete or continuously observed output that is
eventually fixed by the finite determination theorem. -/
theorem tendsto_obs_of_determinedWithin {β : Type*} [TopologicalSpace β]
    {obs : EdgeMarkedTree ℝ → β} {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ}
    {r : ℕ} {s : Finset Address} (hdet : DeterminedWithin obs x₀ r s)
    (hℓ : ∀ u ∈ s, Tendsto (fun n => (x n).2 u) atTop (𝓝 (x₀.2 u)))
    (hne : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → x₀.2 u ≠ x₀.2 v)
    (hshape : ∀ᶠ n in atTop, truncate r (x n).1 = truncate r x₀.1) :
    Tendsto (fun n => obs (x n)) atTop (𝓝 (obs x₀)) := by
  apply tendsto_const_nhds.congr'
  exact (eventually_obs_eq_of_determinedWithin hdet hℓ hne hshape).mono fun n hn => hn.symm

/-- A family of finitely determined outputs converges jointly. Each output has its own
truncation depth and genuine-edge witness set; the proof uses `tendsto_pi_nhds`. -/
theorem tendsto_pi_obs_of_determinedWithin {ι : Type*}
    {β : ι → Type*} [∀ i, TopologicalSpace (β i)]
    {obs : ∀ i, EdgeMarkedTree ℝ → β i} {x : ℕ → EdgeMarkedTree ℝ}
    {x₀ : EdgeMarkedTree ℝ} {r : ι → ℕ} {s : ι → Finset Address}
    (hdet : ∀ i, DeterminedWithin (obs i) x₀ (r i) (s i))
    (hℓ : ∀ i u, u ∈ s i → Tendsto (fun n => (x n).2 u) atTop (𝓝 (x₀.2 u)))
    (hne : ∀ i, ∀ u ∈ s i, ∀ v ∈ s i, u ≠ v → x₀.2 u ≠ x₀.2 v)
    (hshape : ∀ i, ∀ᶠ n in atTop,
      truncate (r i) (x n).1 = truncate (r i) x₀.1) :
    Tendsto (fun n i => obs i (x n)) atTop (𝓝 fun i => obs i x₀) := by
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_obs_of_determinedWithin (hdet i) (hℓ i) (hne i) (hshape i)

/-- If a discrete retained-edge choice is finitely determined and lies in the observed set, then
the real mark retained by that choice converges to the mark retained in the limit. This separates
choice stabilization from numerical convergence of the retained label. -/
theorem tendsto_retained_mark_of_determinedWithin {choice : EdgeMarkedTree ℝ → Address}
    {x : ℕ → EdgeMarkedTree ℝ} {x₀ : EdgeMarkedTree ℝ} {r : ℕ} {s : Finset Address}
    (hdet : DeterminedWithin choice x₀ r s) (hsel : choice x₀ ∈ s)
    (hℓ : ∀ u ∈ s, Tendsto (fun n => (x n).2 u) atTop (𝓝 (x₀.2 u)))
    (hne : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → x₀.2 u ≠ x₀.2 v)
    (hshape : ∀ᶠ n in atTop, truncate r (x n).1 = truncate r x₀.1) :
    Tendsto (fun n => (x n).2 (choice (x n))) atTop (𝓝 (x₀.2 (choice x₀))) := by
  apply (hℓ (choice x₀) hsel).congr'
  exact (eventually_obs_eq_of_determinedWithin hdet hℓ hne hshape).mono fun n hn => by
    change (x n).2 (choice x₀) = (x n).2 (choice (x n))
    rw [hn]

end BGW.Spine

end
