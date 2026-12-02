/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree

/-!
# The addressed coming generation

The children crossing time `t` from their already born parents are Nerman's coming generation.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The addresses born strictly after time `t` to a parent born by time `t`. -/
def comingGeneration (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω) : Set Address :=
  {u | ∃ v : Address, ∃ j : ℕ, u = v ++ [j] ∧
    Present (M.tree ω) u ∧ M.birthTime ω v ≤ t ∧ t < M.birthTime ω u}

/-- The discount-weighted mass of the coming generation. The real `tsum` is zero when the
summand is not summable; finite generations are supplied separately by finiteness hypotheses. -/
def comingGenerationWeight (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω) : ℝ :=
  ∑' u : Address, (comingGeneration M t ω).indicator (fun u => Real.exp (-M.birthTime ω u)) u

/-- A finite birth count gives a finite coming generation, since each parent has a finite litter. -/
theorem finite_comingGeneration (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (hfinite : M.totalBirths t ω ≠ ⊤) : (comingGeneration M t ω).Finite := by
  let B : Set Address := {v | Present (M.tree ω) v ∧ M.birthTime ω v ≤ t}
  have hB : B.Finite := by
    have hcount : M.totalBirths t ω = (B.encard : ℝ≥0∞) := by
      rw [M.totalBirths_eq, ← tsum_subtype]
      exact ENNReal.tsum_set_one _
    rw [hcount] at hfinite
    apply Set.encard_ne_top_iff.mp
    exact_mod_cast hfinite
  let C (v : Address) : Set Address :=
    (fun j : ℕ => v ++ [j]) '' Icc 1 ((M.tree ω).val v)
  have hC (v : Address) : (C v).Finite := (finite_Icc _ _).image _
  refine (hB.biUnion fun v _ => hC v).subset ?_
  rintro u ⟨v, j, rfl, hpres, ht, _⟩
  obtain ⟨hv, hj⟩ := (present_snoc _ _ _).mp hpres
  exact mem_iUnion₂.mpr ⟨v, ⟨hv, ht⟩, j, hj, rfl⟩

private theorem exists_birth_after (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (hsurv : ω ∈ M.survival) (hfinite : M.totalBirths t ω ≠ ⊤) :
    ∃ u : Address, Present (M.tree ω) u ∧ t < M.birthTime ω u := by
  by_contra! h
  have hle (s : ℝ) : M.totalBirths s ω ≤ M.totalBirths t ω := by
    rw [M.totalBirths_eq, M.totalBirths_eq]
    apply ENNReal.tsum_le_tsum
    intro u
    by_cases hu : Present (M.tree ω) u ∧ M.birthTime ω u ≤ s
    · simp [hu, h u hu.1]
    · simp [hu]
  obtain ⟨s, hs⟩ := ((mem_survival M ω).mp hsurv).eventually
    (Ioi_mem_nhds hfinite.lt_top) |>.exists
  exact (not_lt_of_ge (hle s)) hs

private theorem nonempty_of_late_birth (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (ht : 0 ≤ t) (u : Address) (hu : Present (M.tree ω) u) (h : t < M.birthTime ω u) :
    (comingGeneration M t ω).Nonempty := by
  induction u using List.reverseRecOn with
  | nil => simp [M.birthTime_eq, not_lt_of_ge ht] at h
  | append_singleton v j ih =>
    by_cases hv : M.birthTime ω v ≤ t
    · exact ⟨v ++ [j], v, j, rfl, hu, hv, h⟩
    · exact ih ((present_snoc _ _ _).mp hu).1 (lt_of_not_ge hv)

/-- On survival, the coming-generation weight at nonnegative time is strictly positive. -/
theorem comingGenerationWeight_pos (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (ht : 0 ≤ t) (hsurv : ω ∈ M.survival) (hfinite : M.totalBirths t ω ≠ ⊤) :
    0 < comingGenerationWeight M t ω := by
  obtain ⟨u, hu, hs⟩ := exists_birth_after M t ω hsurv hfinite
  obtain ⟨v, hv⟩ := nonempty_of_late_birth M t ω ht u hu hs
  let f (v : Address) := (comingGeneration M t ω).indicator
    (fun v => Real.exp (-M.birthTime ω v)) v
  have hfn (a : Address) : 0 ≤ f a := indicator_nonneg (fun _ _ => Real.exp_nonneg _) a
  have hf : Summable f := summable_of_hasFiniteSupport
    ((finite_comingGeneration M t ω hfinite).subset fun a ha => by
      by_contra h
      exact ha (indicator_of_notMem h _))
  have hvpos : 0 < f v := by
    change 0 < (comingGeneration M t ω).indicator _ v
    rw [indicator_of_mem hv]
    exact Real.exp_pos _
  have hle := hf.sum_le_tsum ({v} : Finset Address) (fun a _ => hfn a)
  rw [Finset.sum_singleton] at hle
  exact hvpos.trans_le hle

/-- Common positive normalization by the coming generation cancels in the characteristic ratio. -/
theorem ae_ratio_of_comingGeneration_limits (M : AddressedReproduction Ω)
    (φ ψ : AddressedReproduction.Characteristic Ω) {c : ℝ} (hc : 0 < c)
    (hI : 0 < M.discountedExpectation ψ)
    (hfinite : ∀ᵐ ω ∂M.law, ∀ t, M.totalBirths t ω ≠ ⊤)
    (hφ : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => Real.exp (-t) * M.characteristicSum φ t ω /
        comingGenerationWeight M t ω) atTop (𝓝 (c * M.discountedExpectation φ)))
    (hψ : ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => Real.exp (-t) * M.characteristicSum ψ t ω /
        comingGenerationWeight M t ω) atTop (𝓝 (c * M.discountedExpectation ψ))) :
    ∀ᵐ ω ∂M.law, ω ∈ M.survival →
      Tendsto (fun t : ℝ => M.characteristicSum φ t ω / M.characteristicSum ψ t ω)
        atTop (𝓝 (M.discountedExpectation φ / M.discountedExpectation ψ)) := by
  filter_upwards [hfinite, hφ, hψ] with ω hfin hφω hψω
  intro hsurv
  have h := (hφω hsurv).div (hψω hsurv) (mul_pos hc hI).ne'
  rw [mul_div_mul_left _ _ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  change (Real.exp (-t) * M.characteristicSum φ t ω / comingGenerationWeight M t ω) /
    (Real.exp (-t) * M.characteristicSum ψ t ω / comingGenerationWeight M t ω) = _
  rw [div_div_div_cancel_right₀ (comingGenerationWeight_pos M t ω ht hsurv (hfin t)).ne',
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
