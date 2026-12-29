# BPSS-Giraud: algebraic logarithmic cohomology bound

A standalone source snapshot of the intrinsic algebraic estimate in Theorem 4.2 of
M. Beke, H. Park, D. Shin and A. I. Stipsicz,
*Normal complex surface singularities with rational homology disk smoothings*,
arXiv:2610.20991v1.

## Main result

`QHD.StacksBridge.abc_logarithmic_bound` proves
`h^1(V, Theta_V(-log E)) + sum_i(d_i - 3) <= 0` for an ABC graph with
at least two nodes, in the characteristic-zero essentially finite-type local
algebraic setting, with the projective resolution morphism, exceptional divisor,
graph realization, punctured-spectrum isomorphism and rationality hypotheses
in the Lean statement. `abc_logarithmic_cohomology` also establishes finiteness
and the ordinary/logarithmic tangent cohomology correction (using numerical
rationality, which the resolution-side proof relates to cohomological rationality).

This snapshot is the transitive QHD import closure of that estimate, not the
full analytic smoothing obstruction (Theorem 1.1) or the full Rational
Conjecture (Theorem 1.5). In particular, general analytic algebraization,
comparison of analytic and algebraic resolutions, and the final smoothing
and classification inputs are outside this release. The Lean source is the
authoritative statement. Auxiliary arguments are implemented in the algebraic
setting; this is not a literal transcription of every analytic lemma in the paper.

## Build and audit

The Lean toolchain and Lake dependency pins are copied unchanged from the
working project. Do not regenerate the manifest to newer dependency revisions.
Materialize the pinned Lake dependencies (for example via `lake env lean --version`;
if that does not materialize them, fetch the exact manifest revisions first).
If `dependency-overlays/manifest.json` lists local dependency changes, run
`python3 scripts/restore_dependency_overlays.py` **in a new release checkout**
before compiling. This checks exact Git revisions and refuses to overwrite a
dirty checkout. Do not run it in the original development project.

```sh
lake build --log-level=error QHD.StacksBridge.ABCLogarithmicBound
lake env lean QHD/BPSSCoreAxiomAudit.lean
```

The audit uses Lean's transitive axiom collection and rejects dependencies other
than `propext`, `Classical.choice`, and `Quot.sound`. The audit does not import
the deformation/smoothing endpoint. The manifest and any local dependency
patches must be reviewed before publication; license/redistribution terms of
any dependency changes must be respected. `core-inventory.json` records the
exact copied QHD source hashes and direct external imports.

## Verification status

The entrypoint built and all 16 declarations passed the core axiom audit in the original local Lake environment. A fresh clone build of this extracted repository is still required to establish independent reproducibility.
