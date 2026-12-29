# BPSS–Giraud: a formalized logarithmic cohomology bound

[![BPSS Core Verification](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml)

A Lean 4 formalization of the logarithmic tangent cohomology inequality established in Theorem 4.2 of

M. Beke, H. Park, D. Shin and A. I. Stipsicz,  
*Normal complex surface singularities with rational homology disk smoothings*,  
[arXiv:2610.20991](https://arxiv.org/abs/2610.20991).

## Main theorem

Let \(V\) be a resolution of a rational surface singularity with exceptional divisor \(E=\bigcup_i E_i\), whose weighted dual graph is an ABC graph with at least two nodes. Writing \(d_i=-E_i^2\), the logarithmic tangent cohomology satisfies

$$
h^1(V,\Theta_V(-\log E))+\sum_i(d_i-3)\leq 0.
$$

The formalization establishes the algebraic version of this inequality over arbitrary fields of characteristic zero, in the essentially finite-type local setting.

The main declaration is [`QHD.StacksBridge.abc_logarithmic_bound`](QHD/StacksBridge/ABCLogarithmicBound.lean).

The companion theorem `abc_logarithmic_cohomology` establishes the finiteness of the relevant cohomology groups and the tangent cohomology identity

$$
h^1(V,\Theta_V)
=
h^1(V,\Theta_V(-\log E))
+\sum_i(d_i-1).
$$

The proof follows the Giraud approach, combining intersection lattice computations, logarithmic connections, exceptional divisor geometry and coherent sheaf cohomology.

This repository contains the algebraic cohomological core of the BPSS proof. Formalization of its smoothing-theoretic applications is ongoing.

## Implementation

The project builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and the [Stacks formalization](https://github.com/AxiomMath/Stacks).

The proof uses the scheme-theoretic resolution, exceptional Cartier divisors, logarithmic tangent sheaves and derived-functor sheaf cohomology. The geometric and numerical comparisons needed for the estimate are established within Lean.
All dependencies are pinned.

## Build and verification

With Elan installed, run:

```sh
git clone https://github.com/bmarcika99/bpss-giraud-lean.git
cd bpss-giraud-lean

lake build --log-level=error QHD.StacksBridge.ABCLogarithmicBound
lake env lean QHD/BPSSCoreAxiomAudit.lean
```

The project uses Lean `v4.37.0-rc1`.

The axiom audit checks the transitive dependencies of 16 key declarations, including both main theorems. All depend exclusively on the standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

The build and axiom audit are also run automatically through GitHub Actions.
