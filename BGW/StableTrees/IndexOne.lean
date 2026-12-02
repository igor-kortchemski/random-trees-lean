/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.LawDefs
public import BGW.StableTrees.IndexOne.Defs
public import BGW.StableTrees.IndexOne.Kernel
public import BGW.StableTrees.IndexOne.CharFun
public import BGW.StableTrees.IndexOne.Tail
public import BGW.StableTrees.IndexOne.FukNagaev
public import BGW.StableTrees.IndexOne.OneStep
public import BGW.StableTrees.IndexOne.LimitAux
public import BGW.StableTrees.IndexOne.Bridge
public import BGW.StableTrees.IndexOne.Witness
public import BGW.StableTrees.IndexOne.Analytic
public import BGW.StableTrees.IndexOne.Existence
public import BGW.StableTrees.IndexOne.Limit
public import BGW.StableTrees.IndexOne.ArmendarizLoulakis
public import BGW.StableTrees.IndexOne.Concentration

/-!
# The index-one stable layer

The spectrally positive stable law of index one, `𝒞₁`, normalized by `E[e^{-s𝒞₁}] = e^{s log s}`
for `s > 0`, kept separate from `stableLaw θ` (index `1 < θ ≤ 2`):

* `IsStableOneLaw`, `stableOneCF` and `stableLawOne` (`LawDefs`, Mathlib only);
* the Lévy–Khintchine integral `integral_levyKernel` (`Kernel`);
* the characteristic function `charFun_of_isStableOneLaw` and uniqueness `IsStableOneLaw.unique`
  (`CharFun`);
* the step-law hypotheses `IsIndexOneStepLaw`, the truncated centering `truncCentering` and the
  predicate `IsStableOneAttracted` (`Defs`);
* the tail and scale interface of the step-law hypotheses: tail positivity, rescaled tails, a Potter
  bound, and `tendsto_mul_tail_tailQuantile`, which says that `tailQuantile` is a valid norming
  (`Tail`);
* the one-step Laplace asymptotics `IsIndexOneStepLaw.tendsto_oneStep_laplace_exponent`: `n` times
  the compensated one-step Laplace integral at `s / a_n` tends to the Lévy exponent
  `stableKernelIntegral s` (`OneStep`, with `KernelSlope`);
* the `n`-fold limit for a given law, in `LimitAux`:
  - `IsIndexOneStepLaw.tendsto_laplace_normalizedWalk`: the Laplace transforms of
    `(S_n - b_n)/a_n` tend to `exp (s log s + (γ_E - 1) s)`;
  - `IsIndexOneStepLaw.tendsto_integral_normalizedWalk`: `(S_n - b_n)/a_n → ρ + (1 - γ_E)` for
    every `ρ` with `IsStableOneLaw ρ`;
  - `map_sum_pi_eq_intWalk`;
* `isIndexOneStepLaw_stepLaw`, the bridge from offspring laws with a finite mean and a step tail
  regularly varying of index `-1` (`Bridge`);
* an explicit witness `indexOneWitness`, with tail `μ[j, ∞) = 1 / (j log² (j + e))` (`Witness`), and
  existence: `isStableOneLaw_stableLawOne` and `isStableOneLaw_iff` (`Existence`);
* the index-one stable limit theorems (`Limit`):
  - `tendsto_truncCentering`: `(S_n - b_n)/a_n → 𝒞₁ + (1 - γ_E)`;
  - `isStableOneAttracted`: with centering `b_n + (1 - γ_E) a_n`, the limit is exactly `𝒞₁`;
  - `tendsto_pi_sum_truncCentering`: the same with i.i.d. steps under `Measure.pi`.

-/
