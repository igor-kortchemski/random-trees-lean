# Random Trees in Lean

**[Browse the API documentation](https://igor-kortchemski.github.io/random-trees-lean/)**

A Lean 4 library on random trees and the classical probability behind their scaling limits:
finite and locally finite Bienaymé–Galton–Watson (BGW) trees, the Skorokhod space and
weak-convergence tools, the spectrally positive stable Lévy process with its excursion theory
and height process, the Duquesne–Le Gall scaling limits of BGW trees and forests,
Gromov–Hausdorff–Prokhorov (GHP) geometry, continuum trees and looptrees, and generic tools for
weighted bridges, total variation, survival and height laws, Hausdorff dimension, laminations of the disk
and alternating two-type trees.
The repository check audits the proofs for `propext`, `Classical.choice` and `Quot.sound`
and checks the sources for unfinished proofs.

This is version `1.0.0`, the first release with a stable interface: see
[Maintenance and releases](#maintenance-and-releases) for what is supported and how it changes.

The [classical-theory coverage index](CLASSICAL_THEORY_COVERAGE.md) maps C1–C39 to
Lean declarations and import paths and gives a source correspondence for *Invariance
principles for Galton–Watson trees conditioned on the number of leaves*. The
[formalization report](FORMALIZATION_REPORT.md) gives the scope of this release.

A first example:

```lean
module

import BGW

open BGW.PlaneTree

example : (node [leaf, leaf]).size = 3 := by
  simp
```

`import BGW` loads the core tree and BGW laws, probability and analysis tools, Skorokhod space, metric-measure
geometry, the additive martingale of branching random walks, and selected continuum-tree and stable-tree results.
For other topics, and for additional results within these areas, import the module listed for the result. The
[result index](docs/RESULT_INDEX.md) gives, for every result advertised in this README, the formalization report,
the changelog and the coverage index, the narrowest supported module that provides it, for example

```lean
import BGW.Spine.VertexMarks
```

`import BGW` loads the core areas, including the weighted bridges, total variation, word statistics, the
Armendáriz–Loulakis criterion, tail moments, forest maxima, sublinear-logarithm bounds, marked counts, width, graph
metric (with the generic `BGW.Graph.Distance`), breadth-first coding, degree statistics, finite-tree events, bridge
statistics, marked conditioning, forest heights, survival bridges and subcritical survival, maximum deletion, the
Hausdorff-dimension tools (`BGW.Geometry.Dimension`, `BGW.ContinuumTrees.Dimension`), `OffspringMean`, the
first-excursion law and the aperiodic exact-contour wrappers. The optional layers `BGW.Combinatorics.NonCrossing`,
`BGW.Looptrees` (with `BGW.Looptrees.Dimension` and the leaf-conditioning library under
`BGW.StableTrees.LeafConditioning`), `BGW.Laminations`, `BGW.Multitype.TwoType`, `BGW.RandomGrowth` and
`BGW.Spine` are imported by name. For
smaller dependencies, start with:

| Area | Useful starting imports |
| --- | --- |
| BGW trees | `BGW.Tree`, `BGW.LocallyFinite.Law`, `BGW.LocallyFinite.SizeConditioning` |
| Probability tools | `BGW.Probability` (weak convergence, Skorokhod representation, convergence in measure) |
| Regular variation, asymptotic inverse, integer random walk | `BGW.Analysis.RegularVariation`, `BGW.Analysis.AsymptoticInverse`, `BGW.Probability.RandomWalk` (or `BGW.Analysis`); none imports the tree theory |
| Weighted finite laws, simply generated trees | `BGW.Probability.WeightedFinite` (Mathlib only), `BGW.Tree.SimplyGenerated` |
| Weighted bridges, iid steps conditioned on their sum | `BGW.Probability.WeightedBridge.Basic`, `.Positions`, `.Conditioning` (tree-free) |
| Total variation, one large jump | `BGW.Probability.TotalVariation.Discrete`, `.Bounds`, `BGW.Probability.OneLargeJump.ArmendarizLoulakis` (tree-free) |
| Degree statistics, first-maximum deletion | `BGW.Probability.WordStatistics.*` (tree-free), `BGW.Tree.DegreeStatistics`, `BGW.LocallyFinite.BridgeStatistics`, `.MaximumDeletion`, `.DeletedMaximumDensity` |
| Marked counts, breadth-first coding, width, graph metric | `BGW.Tree.MarkedCount`, `BGW.LocallyFinite.MarkedConditioning.Law`, `BGW.Tree.BreadthFirst.Basic`, `BGW.Tree.Width`, `BGW.Tree.GraphMetric` |
| Survival, forest heights and maxima, tail moments | `BGW.LocallyFinite.Survival`, `.SurvivalBridges`, `.SubcriticalSurvival`, `.ForestHeight`; `BGW.Probability.ForestMaximum`, `.TailMoments`, `.Subexponential` |
| Non-crossing partitions (optional layer, not in `import BGW`) | `BGW.Combinatorics.NonCrossing`: the partition/tree correspondence, simply generated partitions, block-count laws |
| Looptrees (optional layer, not in `import BGW`) | `BGW.Looptrees`: `Loop′(τ)` and `Loop(τ)` as finite metric spaces, exact distance formulas coded by the Łukasiewicz path, comparison of the conventions; the coded looptree `CodedLooptree e` of an excursion; generic graph distances in `BGW.Graph.Distance` (Mathlib only); the leaf-conditioning library `BGW.StableTrees.LeafConditioning`, which only this layer imports |
| Hausdorff dimension | `BGW.Geometry.Dimension` (Mathlib only); `BGW.ContinuumTrees.Dimension`, `BGW.Looptrees.Dimension` (Hölder codings) |
| Laminations of the disk (optional layer) | `BGW.Laminations` |
| Two-type trees (optional layer) | `BGW.Multitype.TwoType` |
| Skorokhod space | `BGW.Skorokhod.Basic`, `BGW.Skorokhod.Measurable`, `BGW.Skorokhod.Tightness`, or `BGW.Skorokhod` |
| Additive martingale of a branching random walk (not in `import BGW`) | `BGW.BranchingRandomWalk.AdditiveMartingale` |
| Small-endpoint bridge square sums (not in `import BGW`) | `BGW.ContinuumTrees.BridgeConvergence.SmallEndpointSquares` |
| Standard Brownian excursion and the standard cut tree (not in `import BGW`) | `BGW.ContinuumTrees.StandardBrownianExcursion`, `BGW.Fragmentation.BrownianCutTree` |
| Independent vertex marks (not in `import BGW`) | `BGW.Spine.VertexMarks` |
| Stable process, excursions, height, tree limits | the module named in the coverage index for each result, or `BGW.StableTrees` |
| Stable law without offspring laws | `BGW.StableTrees.StableLaw`, `BGW.StableTrees.StableLawAnalytic` (analytic route, no offspring-law module in its closure); `BGW.StableTrees.StableLawAttraction` for the domain-of-attraction witness |
| Exact-contour limits at every large size (aperiodic offspring laws) | `BGW.StableTrees.ExactContourAperiodic` |
| Metric-measure geometry | `BGW.MetricMeasure` |
| Continuum trees | `BGW.ContinuumTrees.CodingMeasure`, `BGW.ContinuumTrees.ContourLawConvergence` |
| Index-one stable law and limit theorem | `BGW.StableTrees.IndexOne` (the law alone: `BGW.StableTrees.IndexOne.LawDefs`, Mathlib only) |

These are module entry points of one package. Compiled consumer examples are in
[BGWTest/](BGWTest/).

## Conventions

| Topic | Convention |
| --- | --- |
| Finite-tree addresses | Zero-based child indices; root address `[]` |
| Locally finite tree addresses | Positive child indices, converted explicitly from finite trees |
| Size and uniform vertex | Size counts vertices; uniform mass samples all vertices, including the root |
| Contour coding | Contours are rescaled to the unit interval |
| GHP carrier and cost | Whole carrier retained even without full measure support; GHP costs use sums |
| Extinction and size conditioning | Condition on positive-mass sizes; extinction is certain for mean at most one except the deterministic one-child law (`μ {1} = 1`) |
| Path spaces | `D T E`: càdlàg paths on `[0, T]` with the J1 metric; Billingsley's complete metric lives on the type synonym `DComplete T E` (same topology); `DLoc`: real càdlàg paths on `[0, ∞)` with the evaluation σ-algebra |
| Stable index and normalization | `1 < θ ≤ 2`, spectrally positive, Laplace exponent `λ ^ θ` (`E e^{-λ X_t} = e^{t λ^θ}`); outside this range the stable laws are documented junk values |
| Stable index two | `X = √2 B` (variance `2t`); the finite-variance specialization uses variance `2` |
| Stable index one | `stableLawOne` is the law `𝒞₁`: spectrally positive, with `E e^{-s𝒞₁} = e^{s log s}` for `s > 0`; it is separate from `stableLaw θ`, which is a junk value at θ = 1 |
| Index-one hypotheses and centering | `IsIndexOneStepLaw ν`: no step below `-1`, finite mean, and `x ↦ P(X > x)` regularly varying of index `-1`. With `b_n = n E[X 1_{\|X\| ≤ a_n}]` the limit of `(S_n - b_n)/a_n` is `𝒞₁ + (1 - γ_E)`; with `b_n + (1 - γ_E) a_n` it is `𝒞₁` |
| Brownian CRT normalization | Aldous's CRT is coded by `2e`; the θ = 2 tree limit is coded by `√2 e` |
| Tree scaling limits | C27–C29 hold for any admissible norming (the `…_of_attracted` theorems); the original exports take `StableDomain μ θ B`, a monotone positive norming |
| Total variation | Mathlib's full `L¹` convention: `tvDist P Q = ∑ |P{z} - Q{z}|` on countable spaces, no factor `1/2`; setwise error `η` gives `tvDist ≤ 2η` |
| Weighted bridges | A bridge is a length-`n` vector of naturals with sum `m`; step weights are arbitrary nonnegative reals. The bridge law is undefined at zero normalizer; the conditioned iid measure is then the zero measure |
| Marked counts, maxima | A mark is a set `A` of outdegrees. The maximum of a word of outdegrees is `0` for the empty word; deletion removes the first occurrence of the maximum, and ties keep their multiplicity in the second maximum |
| Tree width and breadth-first order | `treeWidth` is the largest generation size; the breadth-first walk is queue length minus one, and `treeWidth ≤ max walk + 1` (the bound without `+1` fails for the leaf) |
| Laminations | Boundary times are parametrized clockwise by `exp(-2πit)`; the coding of a relation adds a degenerate chord at time 0, so the empty relation codes a point |

## Getting the library

The public repository is [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean).
Version `1.0.0` (2026-12-02) contains the stable scaling-limit library and later developments
in bridge convergence, tree growth and cutting, branching random walks, and random planar
structures. It comes from development revision `c5b559608be372098f059a59628809c48517b3f3` (checkpoint 159). Its Lean
code is that revision's; comments and documentation were edited for readers.
The [changelog](CHANGELOG.md) lists the changes of each release.

Install [Elan](https://github.com/leanprover/elan), then clone and build release `v1.0.0`:

```sh
git clone --branch v1.0.0 https://github.com/igor-kortchemski/random-trees-lean.git
cd random-trees-lean
lake exe cache get
lake build
```

To run the build, consumer examples, axiom audit and documentation lint together, use
`python3 scripts/check.py`.

To use the library from another Lake project, use the same `lean-toolchain` and add one of
these to its `lakefile.toml`, then run `lake update` and `lake exe cache get`:

```toml
# a local checkout beside your project
[[require]]
name = "bgw"
path = "../random-trees-lean"

# or a published tag
[[require]]
name = "bgw"
git = "https://github.com/igor-kortchemski/random-trees-lean.git"
rev = "v1.0.0"
```

With either form, Lake resolves Mathlib at this library's pinned revision. The two vendored extractions are
libraries of this package, so they need no requirement of their own. The library
uses Lean's module system: consumer files may start with `module` (as in the examples);
a file without it still compiles, with one Lake warning per import.

## Main results

### Discrete trees and BGW laws

- Finite rooted ordered trees with a list-of-children interface, structural
  induction and executable recursion.
- Zero-based vertex addresses, DFS enumeration, fringe subtrees, cut and graft
  operations, and finiteness of fixed-size tree classes.
- DFS degree words and Łukasiewicz increments, with the tree/excursion
  correspondence and executable reconstruction proved in both directions.
- Ordered forests, concatenated encodings and first passage at component
  boundaries.
- Canonical locally finite plane trees and a proved equivalence between their
  finite part and the existing finite-tree type.
- A Polish and Borel structure on these trees, canonical pruning of offspring
  fields, and the law of a Bienaymé–Galton–Watson tree for an arbitrary offspring
  probability measure, with the law of the root degree.
- The branching property of that law (conditionally on the root degree, the children
  are independent copies), uniqueness among probability measures with this property,
  and the probability of a finite tree as the product of the offspring masses of its
  outdegrees. The total mass of the finite trees is bounded by one, not assumed to be one.
- Extinction by a finite depth, the iteration of the offspring generating function and the
  identification of the probability that the tree is finite with the smallest fixed point of
  that function in `[0, 1]`, for every offspring law; and normalization to one (almost sure
  finiteness, finite-tree weights summing to one) when the mean is at most one and `μ {1} ≠ 1`;
  conversely the extinction probability is `< 1` when the mean exceeds one (infinite mean
  included), so it equals one exactly when the mean is at most one and `μ {1} ≠ 1`.
- Finite generations on possibly infinite locally finite trees, preserving the generation sizes
  of finite trees. Their sizes are measurable; given a root degree of positive probability,
  the child generation sizes are iid. The generation generating function is the iterated
  offspring generating function and its extended mean is `m ^ n`, with infinite means allowed.
  Given an entire finite generation history, the next size is a sum of independent offspring
  counts; the conditional version requires positive history mass.
- Conditioning on the number of vertices: the size event, its mass as a sum of finite-tree
  weights, admissible sizes, and the atoms of the conditioned law, for every offspring law.
- Walk weights of Łukasiewicz words (the weight of a tree is the walk weight of its increments),
  the deterministic cycle lemma for bridge words, and the Kemperman–Dwass identity in weight
  form: `n` times the total weight of the trees with `n` vertices is the total walk weight of the
  bridge words of length `n`; and its probabilistic form `n * P(|T| = n) = P(S_n = -1)` for the
  Łukasiewicz walk of independent offspring counts, for every offspring law.
- Exact coding of ordered forests with `ℓ ≥ 1` components by forest codes (through an artificial
  root), the generalized cycle lemma (exactly `ℓ` good rotation indices, counted with
  multiplicity) and Kemperman's identity for forests `n P(|F| = n) = ℓ P(S_n = -ℓ)`.
- Exponential tilting preserves size-conditioned laws; geometric offspring gives uniform plane
  trees at each positive size. Exact fringe-block decoding and uniform-fringe expectations
  are stated through finite-tree atoms. Discrete contours have unit steps and duration twice
  the number of edges. LCA gives the graph metric on present vertices. Conditioning may
  prescribe finitely many outdegree counts as well as total size. Contours in addresses
  have exact first-visit times and a continuous interpolation with the correct nodal heights.
- Scalar stable local limits with their lattice factor, density identification, regular
  variation and Potter/Karamata estimates, walk maximum tightness, uniform local, tail and
  weighted forest estimates, two-sided size bounds at admissible sizes, and the Marchal
  growth chain with its finite law.

### Skorokhod space and weak convergence (C1–C14)

- `D T E` with the J1 metric, separability, Billingsley's complete metric and Polishness, Borel
  σ-field equal to the cylinder σ-field, the continuous paths as a subspace with uniform
  convergence to continuous limits, and continuity of evaluation, restriction, stopping,
  suprema, infima and time–space scaling.
- Relative compactness and tightness (the modulus `w'`, Billingsley's Theorem 13.2, Aldous's
  criterion), the continuous mapping theorem for almost everywhere continuous maps, converging
  together and Slutsky on varying spaces, Billingsley's approximation theorem, determining
  classes, Prokhorov's theorem and the Skorokhod representation.

### Stable processes and excursion theory (C15–C25)

- The θ-stable law, its density and transition kernels; the stable Lévy process as a law on
  `D T ℝ` and on `DLoc`, characterized by its increments; the functional limit theorem for
  walks in the stable domain of attraction, with Donsker's theorem for finite variance.
- Regularity of `0`, first passage and Kendall's identity, the unique minimum, and the
  θ = 2 instance `X = √2 B`.
- The reflected process `X − I` with local time `−I` and its strong Markov property (for the
  canonical filtration and its usual augmentation); Itô's excursion theorem with the excursion
  measure `N`; the normalized excursion and `N(· | ζ > 1)`; the Markov property under `N`;
  the `Γ_a` identity; Chaumont's path construction of the normalized excursion.
- The stable law is constructed analytically (available): the density is nonnegative by Gaussian smoothing of an
  existence theorem for the law with `E e^{-sX} = e^{s^θ}`, identified by its Laplace transform, and the shifted
  truncated compound Poisson laws converge to it for `1 < θ < 2`. No offspring law enters its import closure.

### The index-one stable law and its limit theorem (beyond the specification)

- The spectrally positive stable law of index one `𝒞₁` (`stableLawOne`), with its Laplace
  transform `e^{s log s}`, its characteristic function, uniqueness, existence and Lévy exponent
  `s log s + (γ_E - 1) s`. It is kept separate from `stableLaw θ` for `1 < θ ≤ 2`.
- The index-one stable limit theorem for skip-free integer walks with finite mean and a right tail
  regularly varying of index `-1`. Critical offspring laws are included. The norming is any `a_n`
  with `n P(X ≥ a_n) → 1`, for example `tailQuantile`. The limit is `𝒞₁ + (1 - γ_E)` with the
  truncated-mean centering, and `𝒞₁` exactly with the shifted centering.
- Laplace uniqueness and the Laplace continuity theorem for laws on the real line, for any limiting
  exponent (`BGW.Probability.LaplaceUniqueness`, `BGW.Probability.LaplaceContinuity`).
- Compound Poisson laws and their Laplace transforms (`BGW.Probability.CompoundPoisson`), and a second,
  analytic existence proof of `𝒞₁` as the weak limit of translated compound Poisson laws with truncated
  Lévy measures `1_{x > ε} x^{-2} dx` (`tendsto_compoundPoissonShift_levyOne_stableLawOne`).
- Ported and generalized from the formalization of arXiv:2503.07530, where the result was proved for
  subcritical laws with a local tail.

### Height process and scaling limits of BGW trees (C26–C30)

- The height process, its continuous modification and the excursion height `H^exc`.
- The Duquesne–Le Gall forest theorem (joint convergence of the rescaled Łukasiewicz path,
  height process and contour), the limit of trees with at least `n` vertices, and Duquesne's
  theorem for trees with exactly `n` vertices (along admissible sizes), as functional limits
  in law, for any admissible norming sequence (`BGW.StableTrees.NonmonotoneNorming`).
- At θ = 2: `H^exc = X^exc = √2 e`, with `e` the Vervaat transform of the Brownian bridge,
  and Aldous's normalization of the Brownian CRT.
- The full-range forest-tail limit with the size-tail kernel (uniform for `1 ≤ j ≤ αB_n`, no aperiodicity,
  Lipschitz kernel in the core), and the law of the first excursion of the walk as the Łukasiewicz path of one BGW
  tree.

### Bridges, Vervaat transform and jumps (C31–C36)

- The stable bridge on `D 1 ℝ`, its unique minimum attained continuously, the càdlàg Vervaat
  map with its continuity at bridge-like paths and its discrete counterpart, and Chaumont's
  identity `V(X^br) = X^exc` in law.
- The largest-jump functional, 2-Lipschitz for J1; the normalized excursion has a positive jump
  almost surely for θ < 2 and is continuous at θ = 2.

### Metric-measure geometry and continuum trees (C37–C39)

- Compact metric probability spaces modulo whole-carrier measured isometry, with the GHP
  metric, completeness, separability/Polishness and compactness/tightness transfer to GH.
  Measures need not have full support. Rooted GHP is also complete, separable and Polish;
  positive spatial scaling is jointly continuous. Finite iid sampled-distance laws are
  GHP-continuous, with repeated samples retained; errors vanishing in probability preserve
  weak convergence.
- The deterministic real-tree criterion from completeness, four points and midpoints, and
  the compact real tree coded by any continuous real function on the unit interval, rooted
  at time zero with Lebesgue pushforward mass, with Lipschitz bounds for GH and rooted GHP.
- Transfer of contour convergence to convergence in law of rooted measured trees. The
  uniform leaf measure has the same limit as the uniform vertex measure under the size ratio
  and leaf distribution hypotheses in the coverage index.

### Tools beyond the classical specification (available)

- **Total variation and one large jump.** Discrete total variation, contraction and setwise bounds; the
  Armendáriz–Loulakis criterion (full residual-vector total variation after deleting the first maximum of an iid
  vector conditioned on its sum), transferred to the ordered residual of conditioned bridges, with exact residual
  densities.
- **Degree statistics and weighted bridges.** Maxima and second maxima of conditioned trees equal those of
  conditioned bridges (rotation- and permutation-invariant events); weighted bridges are iid steps conditioned on
  their sum, with tilt invariance; marked degree counts with the weighted cycle lemma and conditioned marked-size
  laws.
- **Survival and heights.** Survival events, generating-function recursion, `P(gen n ≠ ∅) ≤ mⁿ`; for `0 < m < 1`,
  `q(n+1)/q(n) → m`, geometric bounds and `log q(n)/n → log m`; forest height laws `(1-q_h)^k`, iid maxima,
  sublinear-logarithm equivalences, convergence of absolute moments under a common tail.
- **Breadth-first coding, width and graph metric** of plane trees.
- **Hausdorff dimension.** Mass-distribution principles (including the almost-everywhere local form), covering and
  covering-exponent upper bounds, Hölder codings: `dimH ≤ 1/r` for continuum trees and coded looptrees
  (deterministic; no stochastic dimension is claimed).
- **Optional layers.** Laminations of the closed disk (chord relations, the lamination of a non-crossing partition,
  Hausdorff convergence from chord-relation convergence); alternating two-type trees with the Janson–Stefánsson
  collapse and the finite law of [Kortchemski–Marzouk 2015](https://arxiv.org/abs/1503.09174).
- **Aperiodic exact-contour limits.** For an aperiodic offspring law, the exact-size contour and joint
  height/contour limits hold at every sufficiently large size, not only along admissible subsequences
  (`BGW.StableTrees.ExactContourAperiodic`).

Status. Available: the aperiodic exact-contour wrappers (commit `4f7264e`). Planned: a logarithmic-moment
criterion for subcritical survival; heights of the forest attached at the maximum-degree vertex; finite exponential
races; triangular-array bridge convergence; stochastic Hausdorff dimensions and continuity of the lamination coding
on paths.

### Bridges, marks, martingales and Brownian cut trees

- The small-endpoint square-sum theorems prove Theorem 3.2(ii) of [Kortchemski–Marzouk 2021](https://arxiv.org/abs/2101.01682) for probability masses
  and nonnegative weights. The endpoint must diverge sublinearly, with positive masses or
  weights at zero and one. The weighted result assumes a generating series of positive
  radius. The path theorem has separate admissibility and tilt hypotheses.
- The bulk square-sum clause of Theorem 3.2(i) of [Kortchemski–Marzouk 2021](https://arxiv.org/abs/2101.01682) remains outside this formalization.
- Locally finite trees have iid vertex decoration, including the root, with forgetting,
  product marginals and truncation theorems. Branching random walks have a mean-one
  additive martingale with almost-sure convergence under finite positive exponential
  intensity, allowing dependence within each litter. Uniform integrability remains open.
- The radius of three independent standard Brownian bridges has the Vervaat excursion
  law. The Brownian cut-tree law is the rooted measured tree coded by twice this excursion.

### Outside this library

Six subclaims of the specification belong to the article that consumes the library (its
leaf-conditioned specializations and a random time change); the coverage index lists them.
Of the 35 labelled results of the rare-subtree paper arXiv:2607.22291, two are proved here
in atomic form; that paper is a consumer, not a target of this library.

## Tree interface

Trees reuse Mathlib's `WType` internally in [BGW/Tree.lean](BGW/Tree.lean).
The public interface exposes ordered lists of children: `induction` and `cases`
produce a single `node ts` case, and `PlaneTree.fold` defines bottom-up recursion.
The root address is `[]`, child indices start at zero, size counts vertices, and
a fringe subtree is re-rooted at its selected vertex.

The separate `BGW.LocallyFinite.Tree` carrier uses positive child indices, as in
the source BGW-law construction. `PlaneTree.toLocallyFinite` shifts addresses
explicitly, and `PlaneTree.equivFiniteVertices` identifies exactly its finite
part. `Present` distinguishes a leaf from an absent address even though both
have zero offspring. The carrier is Polish with its Borel σ-algebra; `prune` turns an
i.i.d. field of potential offspring counts into a tree, and `bienaymeLaw μ` is its law.
`IsBienayme` expresses the branching property, `exists_unique_bienaymeLaw` shows that the
constructed law is the unique probability measure having it, and
`bienaymeLaw_toLocallyFinite` gives the atom of a finite tree. The finite-tree bridge is
still an `Equiv` (`PlaneTree` carries no measurable structure), and the value of the extinction
probability is classified by the mean (one exactly when the mean is at most one and `μ {1} ≠ 1`,
below one otherwise); its value in the supercritical case is not computed.

Everything except the optional layers `BGW.Combinatorics.NonCrossing`, `BGW.Looptrees` (with
`BGW.Looptrees.Dimension` and `BGW.StableTrees.LeafConditioning`), `BGW.Laminations` and
`BGW.Multitype.TwoType` is available through `import BGW`:

```lean
module

import BGW

open BGW.PlaneTree

example : (node [leaf, leaf]).increments = [1, -1, -1] := by
  simp [leaf]

example : (ofIncrements? [1, -1, -1]).map size = some 3 := by
  decide
```

## Building and checking

`lake build` builds the library; `python3 scripts/check.py` runs the complete check. It builds
every library and vendored module, compiles the consumer examples in `BGWTest/` with warnings
as errors, audits every library and vendor constant (including private and generated ones) for
the three allowed axioms, and runs `docBlame`. The
[formalization report](FORMALIZATION_REPORT.md) records the verification of this release
and historical development checks.

`python3 scripts/lint_report.py` runs Mathlib's default environment linters (`#lint`).
A non-blocking CI job also builds with Mathlib's standard linter set. API documentation
can be generated with doc-gen4. [Documentation build instructions](docs/build/README.md)

For focused iteration, check one file with:

```sh
lake env lean BGW.lean
```

For interactive editing, open the repository in VS Code with the Lean 4 extension.

The pinned environment is Lean **4.35.0** and Mathlib **v4.35.0**, at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml) and
[lake-manifest.json](lake-manifest.json) together to reproduce these versions.
[GitHub Actions](.github/workflows/lean.yml) runs the complete check on pushes and pull
requests, using the Mathlib cache.

The Brownian construction and the projective limit behind `DLoc` use two small source
extractions under `vendor/`, with pinned upstream commits, licences and compatibility edits
documented in their [BrownianMotion](vendor/brownian-motion/README.md) and
[KolmogorovExtension4](vendor/kolmogorov-extension4/README.md) provenance notes. They use the
same Lean and Mathlib versions as the library.

## Library and documentation

| File | Contents |
| --- | --- |
| [BGW.lean](BGW.lean) | Public entry point |
| [Tree](BGW/Tree.lean) | Plane trees, list interface and basic operations |
| [Vertices](BGW/Tree/Vertices.lean) | Vertex addresses and DFS enumeration |
| [Fringe](BGW/Tree/Fringe.lean) | Fringe subtrees, replacement, cutting and grafting |
| [Finite](BGW/Tree/Finite.lean) | Finiteness of bounded-size and fixed-size classes |
| [DFS](BGW/Tree/DFS.lean) | Degree words and tree/forest increments |
| [Decode](BGW/Tree/Decode.lean) | Executable degree-word reconstruction |
| [Excursion](BGW/Tree/Excursion.lean) | Łukasiewicz excursion characterization and inverse identities |
| [Forest](BGW/Tree/Forest.lean) | First passage at forest component boundaries |
| [Locally finite trees](BGW/LocallyFinite/Basic.lean) | Canonical offspring fields and vertex membership |
| [Topology](BGW/LocallyFinite/Topology.lean) | Polish topology and Borel structure of the canonical fields |
| [Pruning](BGW/LocallyFinite/Prune.lean) | Canonical pruning of an offspring field and its measurability |
| [Law](BGW/LocallyFinite/Law.lean) | The BGW law for an arbitrary offspring law; probability and root degree |
| [Groups](BGW/LocallyFinite/Groups.lean) | Independent groups of offspring coordinates |
| [Branching](BGW/LocallyFinite/Branching.lean) | The branching property `IsBienayme` and its proof for the constructed law |
| [Cylinders](BGW/LocallyFinite/Cylinders.lean) | Finite offspring cylinders and their root decomposition |
| [Unique](BGW/LocallyFinite/Unique.lean) | Uniqueness of the branching law, `exists_unique_bienaymeLaw` |
| [Weight](BGW/Tree/Weight.lean) | Degree-product weights of finite trees |
| [Atoms](BGW/LocallyFinite/Atoms.lean) | Probability of a finite tree, measurability of the finite part, transport of the law |
| [Generating function](BGW/GeneratingFunction.lean) | The offspring generating function in `[0, ∞]` |
| [Extinction](BGW/LocallyFinite/Extinction.lean) | Extinction by finite depth, iteration, least fixed point |
| [Normalization](BGW/LocallyFinite/Normalization.lean) | Extinction probability one for mean at most one with `μ {1} ≠ 1` |
| [Supercritical](BGW/LocallyFinite/Supercritical.lean) | Extinction probability below one for mean greater than one; classification by the mean |
| [Size conditioning](BGW/LocallyFinite/SizeConditioning.lean) | Size event, admissible sizes, conditioned law on finite trees |
| [Walk weight](BGW/Tree/WalkWeight.lean) | Walk weights of Łukasiewicz words and the mass of a size class |
| [Cycle lemma](BGW/Tree/CycleLemma.lean) | Cycle lemma for bridges, shift bijection, weighted Kemperman–Dwass identity |
| [Walk law](BGW/LocallyFinite/WalkLaw.lean) | Kemperman identity `n P(|T| = n) = P(S_n = -1)` for trees |
| [Forest cycle](BGW/Tree/ForestCycle.lean) | Forest codes, generalized cycle lemma, weighted Kemperman identity for forests |
| [Forest walk law](BGW/LocallyFinite/ForestWalkLaw.lean) | Kemperman identity `n P(|F| = n) = ℓ P(S_n = -ℓ)` for forests |
| [First passage](BGW/Tree/FirstPassage.lean) | Splitting a forest bridge word at its first passage time; weight factorization |
| [First-passage law](BGW/LocallyFinite/FirstPassageLaw.lean) | Convolution `P(S_N = -ℓ) = ∑_{q ≤ N} P(|F| = q) P(S_{N-q} = 0)` |
| [Excursion law](BGW/LocallyFinite/ExcursionLaw.lean) | Excursion event `ζ = n` with mass `P(\|T\| = n)`; the code of the conditioned tree has the excursion law (atoms and expectations) |
| [Bridge law](BGW/LocallyFinite/BridgeLaw.lean) | Conditional bridge law; uniform cyclic shift of the conditioned tree (atoms and expectations) |
| [Finite-tree bridge](BGW/Tree/LocallyFinite.lean) | Address conversion, injectivity and exact finite-part equivalence |
| [Generation process](BGW/LocallyFinite/GenerationProcess.lean) | Full finite-history transitions and absorption at zero |
| [Tilting](BGW/LocallyFinite/Tilting.lean) | Equality of size-conditioned laws under exponential tilting |
| [Geometric laws](BGW/LocallyFinite/Geometric.lean) | Uniform plane trees from geometric offspring |
| [Fringe law](BGW/LocallyFinite/FringeLaw.lean) | Exact uniform-vertex fringe expectation |
| [Degree conditioning](BGW/LocallyFinite/DegreeConditioning.lean) | Size with finitely many outdegree counts |
| [Vertex geometry](BGW/Tree/Geometry.lean) | LCA and graph metric on present vertices |
| [Contour](BGW/Tree/Contour.lean) | Executable discrete contour, duration and unit-step properties |
| [Height](BGW/Tree/Height.lean) | Ancestors, fringe blocks and the Łukasiewicz-to-height identity |
| [Probability](BGW/Probability.lean) | Weak convergence, Skorokhod representation, convergence in measure, tail and integral limits |
| [Analysis](BGW/Analysis.lean) | Regular variation (Potter, Karamata, slow variation, monotone density, Karamata transforms) and the asymptotic inverse of a tail; importable without the tree theory |
| [RandomWalk](BGW/Probability/RandomWalk.lean) | Walk laws on `ℤ` (`intWalk`, `mean`, `variance`, lattice span); importable without the tree theory |
| [CompoundPoisson](BGW/Probability/CompoundPoisson.lean) | Convolution powers, compound Poisson laws of a finite jump measure, their translates and Laplace transforms; importable without the tree theory |
| [Weighted bridges](BGW/Probability/WeightedBridge/Basic.lean) | Weighted bridges, position laws, tilt invariance, conditioned iid steps (`Conditioning.lean`) |
| [Total variation](BGW/Probability/TotalVariation/Discrete.lean) | Total variation on countable spaces, contraction, setwise bounds (`Bounds.lean`) |
| [One large jump](BGW/Probability/OneLargeJump/ArmendarizLoulakis.lean) | The Armendáriz–Loulakis criterion |
| [Word statistics](BGW/Probability/WordStatistics/Basic.lean) | Maxima, first-maximum deletion, insertion and swap bijections |
| [Marked counts](BGW/Tree/MarkedCount.lean) | Marked degree counts, weighted forest bridges |
| [Breadth-first](BGW/Tree/BreadthFirst/Basic.lean) | Breadth-first coding, decoder, weights; with [Width](BGW/Tree/Width.lean) and [GraphMetric](BGW/Tree/GraphMetric.lean) |
| [Survival](BGW/LocallyFinite/Survival.lean) | Survival to generation `k`; with `SurvivalBridges`, `SubcriticalSurvival`, `ForestHeight` |
| [Marked conditioning](BGW/LocallyFinite/MarkedConditioning/Law.lean) | Marked size events and their conditioned laws |
| [Bridge statistics](BGW/LocallyFinite/BridgeStatistics.lean) | Degree statistics under size conditioning; `MaximumDeletion`, `DeletedMaximumDensity` |
| [Dimension](BGW/Geometry/Dimension.lean) | Generic Hausdorff-dimension bounds (Mathlib only) |
| [NonCrossing](BGW/Combinatorics/NonCrossing.lean) | Optional layer (not imported by `BGW`): non-crossing partitions of `Fin n` ↔ plane trees with `n + 1` vertices, simply generated partitions and their identification with conditioned Bienaymé trees, exact block-count laws (arXiv:1503.09174, §2 and a consequence of §3.2) |
| [Looptrees](BGW/Looptrees.lean) | Optional layer (not imported by `BGW`): discrete looptrees `Loop′(τ)`, `Loop(τ)` as finite connected metric spaces, the distance formulas (def2discret), (ddiscret) and identity (use) of [Curien–Kortchemski 2014](https://arxiv.org/abs/1304.1044) in Łukasiewicz coordinates, step and upper bounds, Gromov–Hausdorff comparison of the conventions, planting isometry, approximate midpoints (arXiv:1304.1044, finite part); the coded looptree `CodedLooptree e` of a càdlàg excursion without negative jumps (ancestry, loop-sum distance, quotient, embedded loops); the stable looptree law `looptreeLaw θ`, Gromov–Hausdorff convergence of rescaled discrete looptrees from J1 convergence of their codings, the invariance principle for Galton–Watson trees conditioned on their size or (aperiodic offspring laws) on their number of leaves, and the length-space property of the stable looptree; the conditional Hausdorff-dimension bound `BGW.Looptrees.Dimension` (imported on its own) |
| [Laminations](BGW/Laminations.lean) | Optional layer (not imported by `BGW`): laminations of the disk |
| [TwoType](BGW/Multitype/TwoType.lean) | Optional layer (not imported by `BGW`): alternating two-type trees |
| [Skorokhod](BGW/Skorokhod.lean) | `D T E`, J1 and Billingsley metrics, measurability, tightness, Vervaat map, jumps, `DLoc` |
| [MetricMeasure](BGW/MetricMeasure.lean) | GHP quotients, unrooted Polishness, rooted separability/scaling, weak perturbation and sampled laws |
| [ContinuumTrees](BGW/ContinuumTrees.lean) | Real trees, measured coding and rerooting, contour transfer, Brownian bridge and Vervaat-image laws, leaf measure |
| [StableTrees](BGW/StableTrees.lean) | Stable laws and processes, excursion theory, height process, forest and conditioned-tree limits, stable bridge, Marchal chain |
| [Classical-theory coverage](CLASSICAL_THEORY_COVERAGE.md) | C1–C39 mapped to exact declarations, with the article import map |
| [Classical-theory specification](CLASSICAL_THEORY_INPUTS.md) | The informal statements C1–C39 |
| [Formalization report](FORMALIZATION_REPORT.md) | Coverage and verification record |
| [Changelog](CHANGELOG.md) | Notable changes and renamed declarations |
| [API documentation](docs/build/README.md) | How to generate the HTML documentation with doc-gen4 |

## Maintenance and releases

- **Maintainer:** Igor Kortchemski. Questions and reports go through
  [GitHub issues](https://github.com/igor-kortchemski/random-trees-lean/issues).
- **Citation:** Cite the library using [CITATION.cff](CITATION.cff) and include the commit or
  release you used.
- **Versions:** releases are tagged commits; this is `1.0.0`. See [CHANGELOG.md](CHANGELOG.md) for
  the changes of each release.
- **Pins:** Lean and Mathlib are pinned exactly. An upgrade is its own commit that changes
  `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` together and reruns the check.
- **Compatibility:** the supported interface is the declarations exposed by the documented
  modules; modules whose name contains `Aux` are internal and may change in any release. From
  `1.0.0` on, a supported declaration that is renamed or removed keeps a deprecated alias for at
  least one minor release, and the changelog lists it with its new name. Lean and Mathlib
  upgrades come in minor releases.

## Contributing

Keep Lean and Mathlib pins in sync with `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`; add imports at the narrowest useful module boundary. Document
mathematical conventions and state clearly which results remain open. The common
repository check is `python3 scripts/check.py`. Do not use `sorry` or introduce new
axioms to close a proof. Most of the code was written with AI assistance under the author's
direction. Follow the receiving project's policies when contributing code upstream.

This independent project is intended to support a possible future integration
into [Tau Ceti](https://github.com/TauCetiProject/TauCeti), subject to its review process.

## License

Licensed under the Apache License, Version 2.0. See [LICENSE](LICENSE).
