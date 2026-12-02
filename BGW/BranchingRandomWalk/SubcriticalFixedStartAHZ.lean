/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
import BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAuxAssembly

/-!
# Subcritical deterministic d-ary fixed-start AHZ asymptotic

For deterministic d-ary shared-shift branching random walks below the critical rate, this module
defines the root tail constant by `limUnder` and states its positivity and the fixed-start AHZ
progeny-tail asymptotic with the explicit Feller renewal factor.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## The root constant and fixed-start AHZ tail -/

/-- The zero-start normalized progeny-tail coefficient, totalized by `limUnder`. If convergence
fails, `limUnder` returns an unspecified real junk value. On the guarded domain it is characterized
by the zero-start case of `ahzSubcriticalFixedStartTail` and `Filter.Tendsto.limUnder_eq`. The
certificates feed the same canonical tail definition at every start. -/
def subcriticalRootConstant (d : ℕ) (hd : 2 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hsub : lam < sharedShiftCriticalRate d) : ℝ :=
  Filter.limUnder atTop (fun n : ℕ =>
    (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
      subcriticalDaryProgenyTailStart d hd lam hlam hsub 0 n)

/-- The constant of the assembled limit is the root constant: evaluate the limit at `x = 0`,
where `R(0) = 1` and `exp (ρ₊ 0) = 1`. -/
private theorem exists_subcriticalRootConstant_eq (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    0 < subcriticalRootConstant d hd lam hlam hsub ∧ ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ =>
          (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
            subcriticalDaryProgenyTailStart d hd lam hlam hsub x n)
        atTop (𝓝 (subcriticalRootConstant d hd lam hlam hsub *
          subcriticalDaryRenewalFunction d lam x *
            Real.exp (sharedShiftRhoPlus d lam * x))) := by
  obtain ⟨K, hK, hlim⟩ :=
    SubcriticalFixedStartAHZAux.exists_tendsto_progenyTail d hd lam hlam hsub
  have h0 := hlim 0 le_rfl
  rw [subcriticalDaryRenewalFunction_zero d hd lam hlam hsub, mul_zero, Real.exp_zero, mul_one,
    mul_one] at h0
  have hC : subcriticalRootConstant d hd lam hlam hsub = K := h0.limUnder_eq
  rw [hC]
  exact ⟨hK, hlim⟩

/-- The zero-start AHZ total-progeny tail constant is strictly positive. -/
theorem subcriticalRootConstant_pos (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d) :
    0 < subcriticalRootConstant d hd lam hlam hsub :=
  (exists_subcriticalRootConstant_eq d hd lam hlam hsub).1

/-- AHZ Theorem 1(ii): at every nonnegative start the normalized progeny tail converges to
`subcriticalRootConstant * R(x) * exp(ρ₊x)`. No named convergence or estimate premise is exposed. -/
theorem ahzSubcriticalFixedStartTail (d : ℕ) (hd : 2 ≤ d)
    (lam : ℝ) (hlam : 0 < lam) (hsub : lam < sharedShiftCriticalRate d)
    {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ =>
        (n : ℝ) ^ (sharedShiftRhoPlus d lam / sharedShiftRhoMinus d lam) *
          subcriticalDaryProgenyTailStart d hd lam hlam hsub x n)
      atTop (𝓝 (subcriticalRootConstant d hd lam hlam hsub *
        subcriticalDaryRenewalFunction d lam x * Real.exp (sharedShiftRhoPlus d lam * x))) :=
  (exists_subcriticalRootConstant_eq d hd lam hlam hsub).2 x hx

end BGW.BranchingRandomWalk
