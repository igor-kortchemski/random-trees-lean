/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.CycleDist
public import BGW.Looptrees.Discrete
public import BGW.Looptrees.DiscreteDist
public import BGW.Looptrees.DiscreteCoding
public import BGW.Looptrees.CodedDist
public import BGW.Looptrees.DiscreteComparison
public import BGW.Looptrees.CircleMetric
public import BGW.Looptrees.LoopExcursion
public import BGW.Looptrees.ExcursionAncestry
public import BGW.Looptrees.ExcursionCodingAux
public import BGW.Looptrees.ExcursionCoding
public import BGW.Looptrees.ExcursionQuotient
public import BGW.Looptrees.AncestorMatchingAux
public import BGW.Looptrees.AncestorMatchingAux2
public import BGW.Looptrees.AncestorMatching
public import BGW.Looptrees.CodingConvergenceAux
public import BGW.Looptrees.CodingConvergenceAux2
public import BGW.Looptrees.CodingConvergence
public import BGW.Looptrees.ExcursionGH
public import BGW.Looptrees.StableCoding
public import BGW.Looptrees.StableConvergence
public import BGW.Looptrees.LengthSpace
public import BGW.Looptrees.LeafConvergence
public import BGW.Looptrees.LeafConvergencePeriodic
public import BGW.Looptrees.CodingMeasure
public import BGW.Looptrees.MassBounds
public import BGW.Looptrees.Contracted
public import BGW.Looptrees.LoopHeight
public import BGW.Looptrees.GaussianHeight

/-!
# Discrete looptrees

An optional topic layer, not imported by `BGW`: the finite construction of Curien–Kortchemski,
*Random stable looptrees* (EJP, arXiv:1304.1044v2). For a plane tree `τ`:

* `LoopPrimePoint τ` with `loopPrimeGraph τ` is `Loop′(τ)`, one point per vertex and one cycle
  `u, u0, …, u(k-1)` per vertex; `LoopPoint τ` with `loopGraph τ` is `Loop(τ)`, one point per edge
  and one cycle of the length of the graph degree per vertex. Both are finite, connected, compact
  metric spaces (`loopPrimeGraph_adj_iff`, `loopGraph_adj_iff`: unions of cycles).
* `dist_loopPrime_eq_sum`: the distance of `Loop′(τ)` is a sum of cycle distances `cycleDist`;
  `dist_loopPrime_eq_lca`, `dist_loopPrime_eq_of_prefix`: the formulas
  (def2discret) and (ddiscret) of [CurienKortchemski2014] in the coordinates `lukasiewiczCoord` of
  the Łukasiewicz path, identified with the
  ancestral coordinates (`lukasiewiczCoord_eq_ancestorCoord`); `sum_lukasiewiczCoord`:
  the identity (use) of
  [CurienKortchemski2014]; `dist_loopPrime_succ_le`, `dist_loopPrime_le_of_prefix`,
  `dist_loopPrime_le_lca`:
  the step and upper bounds.
* `toLoop_distortion_le_one`, `ghDist_loopPrime_loop_le`: after scaling by `c`, the two conventions
  are at Gromov–Hausdorff distance at most `c`; `dist_loopPrime_plant`: `Loop′(τ)` is isometric to
  `Loop` of the planted tree; `approxMidpoints_loopPrime`, `approxMidpoints_loop`.
* The continuum construction defines `CodedLooptree e` from a deterministic càdlàg loop excursion
`e`, by summing
  circular ancestral coordinates and separating the resulting pseudometric; `exists_loop_isometry`
  identifies every nonzero jump with its isometrically embedded circle.

* The convergence results: Gromov–Hausdorff convergence of rescaled discrete looptrees from J1
  convergence of their codings (`CodingConvergence`), the stable looptree law `looptreeLaw θ` and
  the
  invariance principle for random trees with random scales, specialized to Galton–Watson trees
  conditioned on their size (`StableConvergence`) or on their number of leaves (`LeafConvergence`
  for aperiodic offspring laws, `LeafConvergencePeriodic` for all of them; random amplitude
  `B_ζ` and deterministic amplitude `B ⌊q/μ₀⌋`), and the
  length-space property of the stable looptree (`LengthSpace`).

The generic graph-distance lemmas live in `BGW.Graph.Distance` and the depth-first enumeration
`PlaneTree.dfsEquiv` in `BGW.Tree.VertexFinite`.
-/
