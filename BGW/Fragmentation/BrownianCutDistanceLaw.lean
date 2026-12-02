/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealed
public import BGW.Fragmentation.BrownianCutDistanceLawAuxBridge
public import BGW.Fragmentation.BrownianCutDistanceLawAuxProbeLawCayley
public import BGW.Fragmentation.BrownianCutDistanceLawAuxProbeLawBrownian
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawHorizon
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxLipschitz
public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianProbe
public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianSource
public import BGW.Fragmentation.BrownianCutDistanceLawAuxBrownianTail
public import BGW.Fragmentation.BrownianCutDistanceLawAuxCayleyTail
public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLimit
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDistanceLaw
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedCayley
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedContour
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedIID
public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealedRooted
public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawArcs
public import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLawConditional
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLawInverse
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLawPair
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedJointPrefix
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawActual
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawMoments

/-!
# Brownian cut-distance laws

The finite Cayley comparison gives the shifted and rooted finite matrix and infinite
array laws, the Bertoin–Miermont sampled distance law, and the Rayleigh cut-height law.
The construction follows BM13/ADG19 as presented in [KortchemskiThevenin2023], §2 and uses
`VervaatBridge.law` for the coding path. Identification with the standard Brownian
excursion law is a separate probabilistic statement.

BM13, arXiv:1201.4081v2, `aap877.tex`, lines 1243--1256, Lemma 5 (TeX rendered):

> Set ξ(0) ≡ 0 and let (ξ(i) : i ∈ ℕ) denote a sequence of i.i.d. points in
> T distributed according to the uniform probability measure μ. Then there is the identity
> in law (d(ξ(i+1), ξ(j+1)) : i,j ≥ 0) = (δ(ξ(i), ξ(j)) : i,j ≥ 0).

BM13 §1.4 gives the length-time rain, masses, Rayleigh check and index-shift convention.
The reconstruction endpoint `brownianCutTree_hasLaw` in `BrownianCutTree` is the rooted
measured tree identity of Bertoin–Miermont (2013), Theorem 1 (lines 725--727).
[KortchemskiThevenin2023], arXiv:2301.01153v3, lines 371--387, retains the original root as an
additional cut label. Here `none` is the extra cut root, `some 0` is the original root of
[KortchemskiThevenin2023], and `some (i+1)` is the image of coding time `v i`.
Finite arrays use zero for the extra root and successor for the original labels. On the shifted
ordinary side index `i` has time `v i`, i.e.
BM13's ordinary mark `ξ(i+1)`. The ordinary rooted side starts at coding time zero.

Cayley edge lengths and edge-clock rates are both `1 / √n`. The discrete mass is the
vertex fraction, with a `1/n` correction in the live-edge compensator. The discrete count
at separation includes cuts at that time, so subtraction gives strictly later cuts.
Continuum mass uses the Brownian rain through the horizon and the extended separation time.
Bochner integrals over time use Lebesgue measure. In the continuum/model setting, horizon zero
has zero distances; raw Cayley matrices can count zero-time cuts after clock clipping.
Zero-length sticks give empty strict interiors. Repeated discrete samples stay in the matrices.

Hand checks:
* On one edge with clock `u > 0`, the distinct labels separate by `u`, while the left-limit
  graph still connects them at `u`. At that horizon their post-separation count is zero.
* A repeated label gives a zero pair entry even though its root-to-label count can be positive.
* For one exposed arc, the survival factor is `exp (-T * d)`. A collapsed stick contributes
  zero, and duplicating an arc uses the larger of its two time bounds.
* In the three-point law, ordinary indices `0,1,2` use `ξ(1),ξ(2),ξ(3)`.
  The entry from the extra root to the original-root label zero is a genuine cut height.
-/
@[expose] public section
