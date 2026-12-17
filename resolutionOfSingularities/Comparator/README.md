# Resolution of singularities comparator

Run the comparator from the repository root with the pinned Lean toolchain and
`bubblewrap` installed. Lake supplies the comparator command; this directory
supplies the project-specific statements and proofs. It uses the repository's
root `lean-toolchain` and `lakefile.toml`, with no separate Lake project.

```sh
lake exe cache get
lake comparator --config comparator.json
```

The configuration checks both of these theorems.

- `AlgebraicGeometry.resolution_of_singularities` is the positive-characteristic
  statement in [Formal Conjectures at revision e1528c8](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/Wikipedia/ResolutionOfSingularities.lean).
- `AlgebraicGeometry.resolution_of_singularities_over_integers` asks for a proper
  birational resolution of an integral scheme separated and of finite type
  over `Spec ℤ`. The source of the resolution has regular local rings. This
  formulation includes arithmetic schemes of mixed characteristic.

[`Challenge.lean`](Challenge.lean) contains the two target declarations with
proof placeholders. [`Solution.lean`](Solution.lean) proves them from the
archive. Both import the statement definitions from [`Statements.lean`](Statements.lean).
The comparator checks the solution in a separate environment and permits only
`propext`, `Quot.sound`, and `Classical.choice`.

## Historical comparison reference

[`ResolutionComparison.lean`](ResolutionComparison.lean) is an unchanged copy of
[Riccardo Brasca's comparison file](https://github.com/riccardobrasca/formal-conjectures/blob/c548c181d33843fe8ba67c0f439d1024b7b331ce/ResolutionComparison.lean),
pinned to commit `c548c181d33843fe8ba67c0f439d1024b7b331ce` on
`riccardobrasca/formal-conjectures:resolution-comparison`.
Its Apache 2.0 header is preserved; the upstream licence is included in
[`LICENSE`](LICENSE). This licence applies to the copied comparison material,
not to the anonymous resolution archive elsewhere in this repository.

The historical comparison proves
`resolution_of_singularities_of_resolutionOverPerfectField` and
`resolution_of_singularities_of_resolutionOverInfinitePerfectField`, the
implications from resolution over the regular locus to `Scheme.HasResolution`.
`ResolutionComparison.lean` and `ReferenceAudit.lean` are retained as historical
reference material; they are not targets of the root comparator configuration.
To reproduce the old standalone comparison with Lean 4.33.1, use the pinned
upstream repository linked above.
