# BPSS–Giraud: a formalized logarithmic cohomology bound

[![BPSS Core Verification](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml)

A Lean 4 formalization of the logarithmic tangent cohomology inequality established in Theorem 4.2 of

M. Beke, H. Park, D. Shin and A. I. Stipsicz,  
*Normal complex surface singularities with rational homology disk smoothings*,  
[arXiv:2610.20991](https://arxiv.org/abs/2610.20991).

## Main theorem

Let $V$ be a resolution of a rational surface singularity with exceptional divisor $E=\bigcup_i E_i$, whose weighted dual graph is an ABC graph with at least two nodes. Writing $d_i=-E_i^2$, the logarithmic tangent cohomology satisfies

$$
h^1(V,\Theta_V(-\log E))+\sum_i(d_i-3)\leq 0.
$$

The formalization establishes the algebraic version of this inequality in the essentially finite-type local setting, over arbitrary fields of characteristic zero and, more generally, fields of graph-dependent good characteristic.

The main declaration is [`QHD.StacksBridge.abc_logarithmic_bound`](QHD/StacksBridge/ABCLogarithmicBound.lean).
The companion theorem `abc_logarithmic_cohomology` establishes the finiteness of the relevant cohomology groups and the tangent cohomology identity

$$
h^1(V,\Theta_V)=h^1(V,\Theta_V(-\log E))+\sum_i(d_i-1).
$$


The proof follows the Giraud approach, combining intersection lattice computations, logarithmic connections, exceptional divisor geometry and coherent sheaf cohomology.

This repository contains the algebraic cohomological core of the BPSS proof. 

## Application to rational homology disk smoothings

Together with established results in the literature, the formalized inequality implies Theorem 1.1 of BPSS:

**A normal complex surface singularity whose minimal good resolution graph has at least two nodes does not admit a rational homology disk (QHD) smoothing.**

Indeed, Artin's algebraization theorem and the comparison of algebraic and analytic coherent cohomology allow the bound to be applied to complex analytic surface singularities. Durfee's formula implies that a singularity admitting a QHD smoothing is rational, while the graph restrictions of [Stipsicz–Szabó–Wahl](https://arxiv.org/abs/math/0611157) force its resolution graph, if it has at least two nodes, to belong to one of the classes $\mathcal A$, $\mathcal B$ or $\mathcal C$.

By [Wahl's dimension formula](https://arxiv.org/abs/1005.2199) (Theorem 8.1), the left-hand side of the formalized inequality is precisely the dimension of a QHD smoothing component. Its nonpositivity contradicts the positive dimension of any smoothing component.

The formalization of these classical comparison and smoothing-theoretic results is ongoing.

## Good characteristic

The formalization also proves a good-characteristic extension of the same intrinsic bound:
[`QHD.StacksBridge.abc_logarithmic_bound_goodCharacteristic`](QHD/StacksBridge/ABCGoodCharacteristic.lean).
The geometric hypotheses and conclusion are unchanged; `[CharZero K]` is replaced by
`M.GoodCharacteristic K`, the nonvanishing in the coefficient field of the graph-dependent integer `M.badCharacteristicInteger`.
The integer is proved nonzero, and characteristic zero is automatically good. Thus, for each fixed graph, the bound holds in all but finitely many prime characteristics, including over finite fields of good characteristic.
The certificate controls the required denominators, matrix determinants, finitely many residues on a bounded exceptional thickening, and the number of available scalars for the geometric charts.

<<<<<<< HEAD
The original characteristic-zero theorem remains available. This extension is an algebraic cohomology result, not a positive-characteristic statement about Milnor fibres.
=======
The companion theorem `abc_logarithmic_cohomology_goodCharacteristic` also establishes finiteness of both tangent cohomology groups and the tangent dimension formula. The original characteristic-zero theorem remains available. This extension is an algebraic cohomology result, not a positive-characteristic statement about complex Milnor fibres.

## Application to rational homology disk smoothings

Together with established results in the literature, the formalized inequality implies Theorem 1.1 of BPSS:

**A normal complex surface singularity whose minimal good resolution graph has at least two nodes does not admit a rational homology disk (QHD) smoothing.**

Indeed, Artin's algebraization theorem and the comparison of algebraic and analytic coherent cohomology allow the bound to be applied to complex analytic surface singularities. Durfee's formula implies that a singularity admitting a QHD smoothing is rational, while the graph restrictions of [Stipsicz–Szabó–Wahl](https://arxiv.org/abs/math/0611157) force its resolution graph, if it has at least two nodes, to belong to one of the classes A, B or C.

By [Wahl's dimension formula](https://arxiv.org/abs/1005.2199) (Theorem 8.1), the left-hand side of the formalized inequality is precisely the dimension of a QHD smoothing component. Its nonpositivity contradicts the positive dimension of any smoothing component.

The formalization of these classical comparison and smoothing-theoretic results is ongoing.
>>>>>>> 896a09b (Add good-characteristic BPSS bound and unify proof)

## Implementation

The project builds on [Mathlib](https://github.com/leanprover-community/mathlib4) and the [Stacks formalization](https://github.com/AxiomMath/Stacks).

The proof uses the scheme-theoretic resolution, exceptional Cartier divisors, logarithmic tangent sheaves and derived-functor sheaf cohomology. The geometric and numerical comparisons needed for the estimate are established within Lean.
All dependencies are pinned.

## Build and verification

With Elan installed, run:

```sh
git clone https://github.com/bmarcika99/bpss-giraud-lean.git
cd bpss-giraud-lean

lake build --log-level=error \
  QHD.StacksBridge.ABCGoodCharacteristic \
  QHD.StacksBridge.ABCLogarithmicBound
lake env lean QHD/BPSSCoreAxiomAudit.lean
lake env lean QHD/GoodCharacteristicFinalAxiomAudit.lean
```

The project uses Lean `v4.37.0-rc1`.

The two axiom audits check 16 key declarations of the unified proof and the 25 good-characteristic declarations (including the intrinsic theorem and its characteristic-zero specialization). Both reject any dependency other than the standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

The build and axiom audit are also run automatically through GitHub Actions.
