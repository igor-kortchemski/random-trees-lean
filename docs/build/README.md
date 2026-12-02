# API documentation

This separate Lake project generates the HTML documentation of the library with
[doc-gen4](https://github.com/leanprover/doc-gen4) (tag `v4.35.0`, matching `lean-toolchain`). It is a
separate project so that the library's own `lake-manifest.json` and pins are unchanged.

From this folder:

```sh
lake update
lake exe cache get
python3 make_umbrella.py
DOCGEN_SRC=github lake build BGWDocs:docs
```

doc-gen4 documents the import closure of a library's root module. `import BGW` loads only the core
areas (the opt-in areas and some specialized modules are imported by name), so `make_umbrella.py`
writes `BGWDocs.lean`, a documentation-only module that imports `BGW` and every module under `BGW/`;
it is generated, not committed. Rerun the script after adding or moving modules.

The pages are written to `.lake/build/doc/` (open `index.html`). Documentation is generated for the
whole import closure, including the Mathlib modules the library uses, so the first run takes a while;
`lake build BGW.Tree:docs` builds the pages of one module and its imports. The generated files are
not committed; `lake-manifest.json` pins doc-gen4's own dependencies.

`DOCGEN_SRC=github` links each declaration to its source on GitHub and needs a clone whose `origin` is
the GitHub repository. In a local clone with another remote, use `DOCGEN_SRC=file` (links to local
files) instead.

Tested on 2 December 2026 on a 16-thread Linux server from a fresh clone: `lake update` and
`lake exe cache get` take about a minute; the first full build compiles doc-gen4 and the library and
writes 9,519 pages (2,746 for the library modules, 922 MB in all) in about an hour and a half.
