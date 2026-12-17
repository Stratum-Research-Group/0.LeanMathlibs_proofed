# Resolution of singularities: source mirror and local verification

Source: <https://www.math.ias.edu/~bhatt/resolutions/index.html>, posted 6 December 2026 by Bhargav Bhatt and János Kollár.

The announcement attributes this Lean development to an anonymous sender. It reports that approximately 4.5 million lines compiled on the hosts' computer over several days and describes the results as resolution of singularities and semistable reduction in positive and mixed characteristic. Bhatt and Kollár do not claim mathematical contributions to the results. Their accompanying PDF explanations were generated entirely by an LLM, and the announcement explicitly does not guarantee their accuracy or correspondence with the code.

This repository preserves the supplied Lean sources. It is a mirror for inspection and independent compilation, not a claim that the mathematical statements or their foundations have been independently verified. No authorship or new licence is asserted for the imported material.

## Where to start

| Result | Statement | Proof |
| --- | --- | --- |
| Resolution over perfect fields of positive characteristic | [`Desingularization.ResolutionOverPerfectField`](Desingularization/ResolutionOverPerfectFields.lean#L14) | [`Desingularization.resolutionOverPerfectField`](Desingularization/SemistableReduction/LocalRefinement/ResolutionOverPerfectFields.lean#L134) |
| Characteristic-zero resolution | [`Hironaka.WeakResolutionOfSingularitiesCharZero`](ResolutionCharZero/StatementExtra.lean#L156) | [`Hironaka.weakResolutionOfSingularitiesCharZero_holds`](ResolutionCharZero/MainTheorem.lean#L80) |
| Strong characteristic-zero resolution, with the stated relative-dimension functoriality | [`Hironaka.StrongResolutionOfSingularitiesCharZeroRelDim`](ResolutionCharZero/StatementExtra.lean#L152) | [`Hironaka.strongResolutionOfSingularitiesCharZeroRelDim_holds`](ResolutionCharZero/MainTheorem.lean#L70) |

The positive-characteristic statement has no dimension bound and no infinite-field hypothesis. It supplies a proper map from an integral scheme with regular stalks, which is an isomorphism over the entire regular locus of the original scheme.

[`Verification/FormalConjecturesResolution.lean`](Verification/FormalConjecturesResolution.lean) proves the positive-characteristic conjecture `resolution_of_singularities` in [Formal Conjectures at revision e1528c8](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/ResolutionOfSingularities.lean) with no hypotheses. It restates `Scheme.HasResolution` verbatim, so it adds no dependency and imports no conjectural proofs. It uses only `Desingularization.resolutionOverPerfectField` and the source lemma `formallySmooth_localization_of_regular`. With the source build complete, `lake env lean Verification/FormalConjecturesResolution.lean` compiles it and reports only `propext`, `Classical.choice`, and `Quot.sound`. It replaces the earlier adapter `Verification/ResolutionComparison.lean`, which took both inputs as explicit hypotheses.

The [Comparator](Comparator/README.md) checks two challenges against the archive
with `lake comparator` from the repository root. They are the Formal Conjectures
statement in positive characteristic and its arithmetic analogue over
`Spec ℤ`, with a regular source for the proper birational resolution.

## Source provenance

The eight `Resolution_partNof8.tar.gz` archives were downloaded from the announcement and unpacked into this directory. `source-archives.json` records their byte counts, file counts, and SHA-256 checksums. Commit `f9d0f3ea` preserves the original Lean sources and Lake configuration. The build below uses the updated Lean and mathlib versions.

## Build

- Lean: `leanprover/lean4:v4.36.0`
- Mathlib: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0)
- Other dependencies: pinned in `lake-manifest.json`.

With Elan installed, run:

```sh
lake exe cache get
LEAN_NUM_THREADS=8 lake build
```

The default Lake targets include Desingularization, LargeCharacteristic, Together, WeakFactorizationAndEmbedded, WeakFactorisation, FunctorialOverPerfectFields, FunctorialOverIntegers, Foliation, and ResolutionCharZero.

For a logged build that stops before available disk space falls below 5 GiB:

```sh
python3 tools/build.py
```

The wrapper records output in `build-logs/build.log` and progress metadata in `build-logs/status.json`. These files and all dependency/build outputs are excluded from Git. It does not download a cache automatically.

The wrapper also removes reproducible `.setup.json` metadata after a module has finished successfully. In this development those files are about 8 MB each, so retaining all of them would consume hundreds of gigabytes. The cleanup preserves all Lean sources, compiled proof artifacts and traces, and leaves active builds alone. It can also be run separately with `python3 tools/cleanup_setups.py --once` or attached to a running Lake process with `python3 tools/cleanup_setups.py --watch --pid PID`. The separate cleaner reports progress in `build-logs/cleanup-status.json`; it does not stop the build when disk space is low.

Compilation and statement verification are separate checks. In particular, an independent verification should inspect the definitions, all hypotheses, and the axiom dependencies of the final theorems, and then prove any adapter to an independently specified statement.
