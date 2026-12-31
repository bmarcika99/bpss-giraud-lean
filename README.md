# BPSS–Giraud in Lean 4

[![BPSS Core Verification](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/bmarcika99/bpss-giraud-lean/actions/workflows/lean.yml)

This repository proves the [algebraic logarithmic bound of Theorem 4.2](QHD/StacksBridge/ABCLogarithmicBound.lean) and a [projective obstruction to rational homology disk (QHD) smoothings](QHD/StacksBridge/GiraudProjectiveObstruction.lean). It follows the Giraud approach of M. Beke, H. Park, D. Shin and A. I. Stipsicz in [*Normal complex surface singularities with rational homology disk smoothings*](https://arxiv.org/abs/2610.20991).

## The logarithmic bound (Theorem 4.2)

Let $A$ be a local algebra essentially of finite type over a characteristic-zero field $K$. Suppose $f\colon V\to\text{Spec} A$ is projective and an isomorphism over the punctured spectrum. The [full exceptional divisor](QHD/StacksBridge/FullExceptionalDivisor.lean) consists of embedded projective lines $D_i$ with effective Cartier ideals. They cover the components of the closed fibre and realize the negative definite intersection matrix $M$.

[`Built`](QHD/Lattice/Construction.lean) and [`MatrixRealization`](QHD/Lattice/MatrixBridge.lean) exhibit the weighted graph of $M$ as an ABC graph. [`TwoNodes`](QHD/Geometry/CoreFields.lean) requires two distinct vertices of valency at least three. Write $D=\bigcup_i D_i$ and $d_i=-D_i^2$. The [logarithmic tangent sheaf](QHD/StacksBridge/LogTangentKernel.lean) $S=\Theta_V(-\log D)$ is the intersection of the kernels of the normal derivative maps along the $D_i$.

Under $H^1(V,\mathcal O_V)=0$, [`QHD.StacksBridge.abc_logarithmic_bound`](QHD/StacksBridge/ABCLogarithmicBound.lean) proves

$$
h^1(V,S)+\sum_i(d_i-3)\le 0.
$$

The companion `abc_logarithmic_cohomology` uses numerical rationality, $C\cdot(C+K_V)\le -2$ for every nonzero effective integral exceptional cycle $C$. Lean [proves the equivalence](QHD/StacksBridge/CartierVanishing.lean) with the vanishing above. It also proves finite dimensionality of both first cohomology groups and

$$
h^1(V,\Theta_V)=h^1(V,S)+\sum_i(d_i-1).
$$

### Deduction of Theorem 1.1

Suppose a normal complex surface singularity admits a QHD smoothing. It is rational by Durfee's formula. If its minimal good resolution graph has at least two nodes, [Stipsicz–Szabó–Wahl](https://arxiv.org/abs/math/0611157) show that the graph belongs to $\mathcal A$, $\mathcal B$ or $\mathcal C$. Artin's algebraization theorem and the comparison of algebraic and analytic coherent cohomology transfer the formalized bound to the analytic resolution. By [Wahl's dimension formula (Theorem 8.1)](https://arxiv.org/abs/1005.2199), the smoothing component then has dimension $h^1(V,S)+\sum_i(d_i-3)\le 0$, contradicting the positive dimension of every smoothing component.

### Good characteristic

For each fixed ABC graph with at least two nodes, the [same logarithmic inequality](QHD/StacksBridge/ABCGoodCharacteristic.lean) holds in **all but finitely many characteristics**, with the geometric and rationality hypotheses unchanged. Lean associates a [nonzero integer](QHD/GoodCharacteristic/GraphCertificate.lean) $N_M$ (`M.badCharacteristicInteger`) to the intersection matrix $M$ alone. The bound holds over every field of characteristic zero and every field of prime characteristic $p$ with $p\nmid N_M$, including finite fields.
## The projective obstruction

Here $V$ is the base change of the resolution to the local ring of the marked point. Write $\beta$ for the dimension over $K$ of [`liftingQuotient`](QHD/Deformation/SpecialFibre.lean). This is the quotient of the $K$-derivations of the special-fibre local ring by those lifting to derivations of the total local ring that kill the parameter. For a space $F$ write $e_4(F)=\sum_{n=0}^4(-1)^n\dim_{\mathbb Q}H_n(F;\mathbb Q)$.

Under the hypotheses below, including numerical rationality, [`QHD.StacksBridge.SurfaceFamily.StalkParameter.giraud_wahl_of_projective_surfaces`](QHD/StacksBridge/GiraudProjectiveObstruction.lean) proves

$$
\beta=h^1(V,S)+\sum_i(d_i-3)+2(e_4(F)-1),
\qquad 0<\beta\le 2(e_4(F)-1).
$$

Thus $e_4(F)>1$. A [rational homology disk](QHD/Deformation/RationalHomology.lean) is path connected with zero rational homology in every positive degree, so $e_4(F)=1$. The contradiction uses positivity of $\beta$ directly. Identifying $\beta$ with the [dimension of a smoothing component](https://arxiv.org/abs/1005.2199) is outside the formalization.

[`QHD.StacksBridge.no_qhd_giraud_of_projective_surfaces`](QHD/StacksBridge/GiraudProjectiveObstruction.lean) takes a successful [Laufer computation](QHD/Numerical/FundamentalCycle.lean) returning `some (-2)` in place of numerical rationality. With `IsDisk F` it concludes `False`. The disk hypothesis supplies the finiteness and fourth-homology vanishing needed in the first theorem.

### What the projective proof establishes

- For a smooth geometrically connected projective surface $X$ over a field embedded in $\mathbb C$, Lean proves [connectedness of the complex points](QHD/StacksBridge/AnalyticSurfaceConnected.lean) and compares coherent cohomology after scalar extension to $\mathbb C$ with holomorphic cohomology for $\mathcal O,\Omega^1,\Omega^2$. In particular, [all six comparison maps in degrees 1 and 2](QHD/StacksBridge/AnalyticPositiveComparisons.lean) are bijective.
- [`projective_surface_euler`](QHD/StacksBridge/GiraudProjectiveComparison.lean) identifies the Hodge Euler characteristic with $e_4(X(\mathbb C))$, proves finiteness of rational homology and vanishing above degree four, and proves $\chi(\Theta_X)=14\chi(\mathcal O_X)-2e_4(X(\mathbb C))$. Lean obtains this identity for both surfaces.
- From the relative homology isomorphisms below, Lean derives the [Euler difference](QHD/StacksBridge/SingularReplacement.lean) $e_4(Z(\mathbb C))-e_4(W(\mathbb C))=1+r-e_4(F)$, where $r$ is the number of components of $D$. The proof combines the [Leray comparisons](QHD/StacksBridge/GiraudCompactWahl.lean) for the resolution with flatness and the local lifting calculation to establish the [defect formula and strict positivity](QHD/StacksBridge/GiraudWahlComparison.lean).

### What the projective proof assumes

1. **Family and parameter.** A [proper flat family](QHD/StacksBridge/ProperFlatEuler.lean) locally of finite presentation over a connected affine Dedekind base with coordinate ring a localization of $K[t]$. The special fibre $Y$ at zero and the comparison fibre $W$ are specified by pullback squares. The [stalk and scalar data](QHD/StacksBridge/FamilyStalkParameter.lean) identify the local parameter with the germ of $t$. [`SmoothParameter`](QHD/Deformation/SmoothParameter.lean) requires formal smoothness and relative differential rank two away from $t=0$ in the total local ring.
2. **Fibres and resolution.** $Y$ is an integral normal proper surface over $K$, $x\in Y$ is closed, and $\rho\colon Z\to Y$ is projective, birational and an isomorphism off $x$. Both $Z$ and $W$ are smooth geometrically connected projective surfaces, possibly over different fields embedded in $\mathbb C$. The local resolution carries the divisor, graph, node and rationality data above. An open set with smooth fibres contains the image of $Y\setminus\{x\}$. The [comparison member](QHD/StacksBridge/SmoothClosedFibre.lean) lies over a flat point map or is a closed member contained in that open set.
3. **Topological pairs.** One supplies monomorphisms $j\colon E\to Z(\mathbb C)$ and $\ell\colon F\to W(\mathbb C)$. The space $E$ is path connected, its rational $H_2$ has a basis indexed by the components of $D$, and its $H_1,H_3,H_4$ vanish. The defect formula requires finite-dimensional rational homology of $F$ in each degree and $H_4(F;\mathbb Q)=0$. The key comparison supplied as input is a [relative homology](QHD/Deformation/SingularPairs.lean) isomorphism in every degree

$$
H_n(Z(\mathbb C),E;\mathbb Q)\cong H_n(W(\mathbb C),F;\mathbb Q).
$$

### What remains for the full analytic Theorem 1.1

Starting from a putative analytic QHD smoothing of a singularity with at least two nodes, the remaining steps are to

- deduce rationality (the application of Durfee's formula) and the [Stipsicz–Szabó–Wahl restriction](https://arxiv.org/abs/math/0611157) to the ABC graphs,
- construct a compatible algebraic family and resolution with the stated properties, and
- realize $E$ as the exceptional divisor and $F$ as the Milnor fibre, prove the asserted exceptional homology and obtain the relative isomorphisms, for example by identifying the exteriors and applying excision.

## Build and verification

The project pins Lean `v4.37.0-rc1`, [Mathlib](https://github.com/leanprover-community/mathlib4) and [Stacks](https://github.com/AxiomMath/Stacks). With Elan installed, the following commands reproduce the build and audits.

```sh
git clone https://github.com/bmarcika99/bpss-giraud-lean.git
cd bpss-giraud-lean

lake --log-level=error build \
  QHD.StacksBridge.ABCLogarithmicBound \
  QHD.StacksBridge.ABCGoodCharacteristic \
  QHD.StacksBridge.GiraudProjectiveObstruction
lake env lean QHD/BPSSCoreAxiomAudit.lean
lake env lean QHD/GoodCharacteristicFinalAxiomAudit.lean
lake env lean QHD/AnalyticPositiveComparisonsAxiomAudit.lean
lake env lean QHD/GiraudProjectiveObstructionAxiomAudit.lean
```

[GitHub Actions](.github/workflows/lean.yml) runs the same targets. The [inventory](core-inventory.json) records the entry points, source and audit hashes, and direct external imports.

| Audit | Declarations checked | Export log |
| --- | ---: | --- |
| [Logarithmic bound](QHD/BPSSCoreAxiomAudit.lean) | 16 | [Log](core-axiom-audit.txt) |
| [Good characteristic](QHD/GoodCharacteristicFinalAxiomAudit.lean) | 25 | [Log](good-characteristic-axiom-audit.txt) |
| [Positive-degree comparisons](QHD/AnalyticPositiveComparisonsAxiomAudit.lean) | 15 | [Log](analytic-positive-comparisons-axiom-audit.txt) |
| [Projective obstruction](QHD/GiraudProjectiveObstructionAxiomAudit.lean) | 17 | [Log](giraud-projective-obstruction-axiom-audit.txt) |

Each audit checks transitive axiom dependencies of the listed declarations with `Lean.collectAxioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A passing audit leaves every hypothesis in the theorem statement in force.
