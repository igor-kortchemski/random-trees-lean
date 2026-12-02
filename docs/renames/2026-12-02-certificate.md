# Rename certificate of 2 December 2026

The commit `e252f3e` ("Give internal labels and article codes descriptive names") renames 2,209 name
components, moves 131 modules and merges two namespaces into their parents. The tables are
[`docs/renames/2026-12-02-api.tsv`](2026-12-02-api.tsv) (declarations) and
[`docs/renames/2026-12-02-api-modules.tsv`](2026-12-02-api-modules.tsv) (modules).
The renaming was applied mechanically to the sources. It was then certified on the two built trees,
without trusting the substitution itself.

## Method

A Lean meta-program, run separately in each tree, lists every constant declared in a `BGW` module,
private and compiler-generated constants included, under its full raw name. It serializes each
constant structurally:
- declaration kind, universe parameters and type;
- value or proof, hints, safety, inductive, constructor and recursor data;
- binder names and binder kinds, literals and projection indices.

Shared subterms are written once. Every name the rename map may change is written into a typed slot
instead of the bytes: constant references, binder and quoted names, identifier spellings. A string
literal is therefore never renamed. Per constant, the certificate keeps:
- the SHA-256 of these bytes;
- its metadata: reducibility, `noncomputable`, `protected`, instance and `simp` registrations;
- its docstring.

Per module, it keeps the import edges, aliases, parser, macro and elaborator registrations, scoped
entries and registered namespaces.

The comparison then requires the following:
- **Bijection.** The rename map, read forwards, pairs every old constant with exactly one new
  constant, and no new constant is left over.
- **Equal content.** Each pair has equal kind, visibility, owning modules, type bytes and value
  bytes, with every slot equal to the image of the old slot under the map.
- **Equal metadata.** Every module and constant has the same metadata after mapping.

Each difference must either disappear or be explained.

## Result

| | old tree | new tree |
|---|---|---|
| commit | `7677b27` (Lean sources identical to `e252f3e^`) | `e252f3e` |
| git tree | `0edbaec39c9895d1b89d14539f5490570b5b47b7` | `666ab2a8c679c3bdc7f6223e92efc1b7552a81da` |
| modules | 2,746 | 2,746 |
| constants | 70,614 | 70,614 |
| structural bytes | 772.0 MB | 772.0 MB |

All 2,746 modules and all 70,614 constants are paired, with **no unexplained difference**. The two
certificate files, which have one line per constant (`old name, modules, visibility, SHA-256`), are
identical except for the three constants below.

The map used is the published declaration table, the module table and one certificate-only row. That
row covers a private instance that is never written in the source: Lean generates its name from the
constants of its type, so the old
`instIsProbabilityMeasurePs11iMarkedStepPs11iMarkedStepLaw` became
`instIsProbabilityMeasureBinarySpinalMarkedStepBinarySpinalMarkedStepLaw`. Two pairs of components
share an image (`R17` and `R17Factorization` become `LongCycleFactorization`; `PS9K` and
`R17FactorizationFixtures` become `LongCycleFactorizationFixtures`). They occupy different positions,
a namespace and a module stem, and the full-name bijection above shows that no two names collide.

Explained differences, each reviewed on the serialized bytes of both sides:

- `BGW.Combinatorics.Dissection.r26Dissection_gh_tendsto` (now `clockwiseDissection_gh_tendsto`): the
  statement bytes are identical and only the proof term differs. The terms part at the step
  `simpa only [cgeo, mul_comm] using hGlim0`. `simp` orients the commutativity lemma `mul_comm` by a
  term order that compares constant names, which the renaming changes. The new proof is checked by
  the kernel in the build.
- `decode._unary.eq_def` in `BGW.Combinatorics.NonCrossing.LongCycleFactorizationAuxInverse`: only two
  source-position annotations (`_recAppPosn`) move by six characters, the length difference of the
  module name written earlier in the file.
- `BGW.Multitype.TwoType.count.eq_4`: type and value bytes are identical; the hygiene number of one
  internal binder name of this generated equation lemma changes (`_hyg.37` to `_hyg.54`).
- Three modules no longer register a namespace of their own, because the namespace they opened now
  exists already in an imported module:
  - `CriticalRenewalAux` and `StableConvolutionAux`: the merges of `PS11E` and
    `PS10RStableConvolution` into their parents;
  - `BrownianCutDistanceLawAuxInput`: `PS14L6` is now `BrownianCutDistanceLaw`, which the imported
    `BrownianCutDistanceLawAuxDefs` registers.

## Files

The full outputs are kept in the local campaign archive (`rename-certificate-2026-12-02/`), like the
freeze records. Their SHA-256:

| file | SHA-256 |
|---|---|
| `OLD.json.gz` (old-tree probe) | `5724dd38f5d0b6bdf617dbe8b93b4632d16a25afa8fd9fc307e84d72e9b4f971` |
| `NEW.json.gz` (new-tree probe) | `1740c8be4159b807725c1745a6f5a74e4b7ea60cb75af9bfc16cb9baa8176319` |
| `old.cert.tsv` | `56d306ff52b662a78b84eab05a73a1a5abb8b34ce8e324e5974fe74ac816bf09` |
| `new.cert.tsv` | `91106c779f28d255b40f7f7074eb81774d08e9b6d1ccb39491b63985f3ba3ea4` |
| `pairs.tsv` (70,614 certified pairs) | `ad4125b16128527246e909dab55894cf8875b75873ef052f8ad0028f8a050976` |
| `MAP.tsv` (component map) | `2a63673fb08cd66cc28e66d7672499618c41ee338b269a936128497389a7954b` |
| `MODS.tsv` (module map) | `fefdb0ffef967f5d9600adc6018ffc66bcb80a211ff67632a31baee573498b01` |
| `CERT_EXTRA.tsv` (certificate-only row) | `99cecfa0d259a7231cc720d1a65fe2da039d29c29fcfa6329fda255b8dfea810` |
| `ACCEPT.tsv` (explanations) | `64dcb1aa2b8085237b1238986f49f3186a17cb3257f89943acb1af177556b320` |
| `certify_rename.py` | `acc367fc4a9c55d61ddfeeb511fbc40129ab0c232ec0e83cb0680881897664ac` |
| `rename_map.py` | `6ea8203cb5a80c5110ca84e814a6c20a583742d10145304bbc5a0f2936e82617` |
| `CertProbe.lean.in` (probe `certprobe-2`) | `8d6d1de4dcd14dc2be8aa21a830640fe79bdd8484461b41d88896e911424f4c9` |

The freeze records of the development repository were carried over to the new names with the same
pairing: every entry of every active record has the same SHA-256 after typed inverse renaming.
