/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.StableLaw
public import BGW.StableTrees.StableLawWitness

/-!
# Offspring laws attracted to the stable law

Every stable index has a critical offspring law in its normalized domain of attraction.
-/

@[expose] public section

namespace BGW.StableTrees

/-- For every index `1 < θ ≤ 2`, some critical offspring law lies in the normalized θ-stable
domain of attraction (C15.1; witness by an explicit regularly varying tail). -/
theorem exists_stableDomain {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) :
    ∃ (μ : PMF ℕ) (a : ℕ → ℝ), StableDomain μ θ a :=
  existsStableDomain_pareto hθ

end BGW.StableTrees
