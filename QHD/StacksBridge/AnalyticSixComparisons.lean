import QHD.StacksBridge.AnalyticSurfacePencils

/-! # Reduction of the six positive comparisons to three fixed cohomology groups

The polarization is chosen by the surface construction. In particular it
does not depend on q, on a form column, or on any analytic vanishing bound.

Here is the argument in dependency order. Write Pₙ for the analytic
powers. Choose three sections a, b, c whose affine nonvanishing loci
cover the surface. For s = a use b, c as second pencil. For s = b − za
use a, c. Each common zero set of s and a second direction is a proper
closed set contained in an affine chart and so has finitely many points.

Fix q = 1 or 2 and put Qₙ = coker(s : Pₙ → Pₙ₊₁). The exact sequence
places H^q(Q₀) between H^q(P₁) and H^(q+1)(P₀). This is where the three
finiteness results proved in AnalyticPositiveComparisons enter. The
fourth group H³(P₀) vanishes by the surface Dolbeault resolution.
Every second direction acts on the Qₙ by isomorphisms outside a finite
set, hence surjectively on H^q, including in the presence of nilpotents.

On finite dimensional spaces where each pencil direction is eventually
surjective, the dimensions stabilize along the first map A. If the
stable dimension is positive, an eigenvector of A⁻¹B propagates by
commutativity and gives a kernel for B − zA arbitrarily far along the
sequence. This contradicts eventual surjectivity for that one value z.
Apply this first on Qₙ, then on Pₙ. In the latter application finiteness
propagates from P₁ by the same exact sequence. This proves eventual
vanishing on Pₙ in both degrees.

Embed each form bundle into high powers, and then do the same for its
locally free quotient. Adapted frames preserve the two sequences under
analytic pullback. With positive cohomology of both middle terms zero
on both spaces, the first connecting map computes degree one from the
cokernel on sections. The next connecting map computes degree two from
degree one of the quotient. Naturality and comparison of sections give
the asserted bijectivity of the specified maps.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open Stacks.Ample

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 520000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)] (hp : IsProjectiveMorphism p)

def comparisonLine : (complexScheme p).Modules :=
  (surface_pencils p eqd hd hp).choose

theorem comparisonLine_invertible :
    IsInvertibleModule (complexScheme p) (comparisonLine p eqd hd hp) :=
  (surface_pencils p eqd hd hp).choose_spec.choose

theorem comparisonLine_cuts :
    letI := comparisonLine_invertible p eqd hd hp
    letI := smoothSurfaceAtlas p eqd hd
    Stacks.Ample.IsAmple (complexScheme p) (comparisonLine p eqd hd hp) ∧
      SectionCuts (analyticPowers (holomorphicMap p eqd hd) (comparisonLine p eqd hd hp)) :=
  (surface_pencils p eqd hd hp).choose_spec.choose_spec

abbrev analyticComparisonLine :
    letI := smoothSurfaceAtlas p eqd hd
    _root_.Modules (holoSpace (complexManifoldSpace p)) := by
  letI := smoothSurfaceAtlas p eqd hd
  exact pullModule (holomorphicMap p eqd hd) (comparisonLine p eqd hd hp)

variable
    (h₀ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ (holoModuleH (complexManifoldSpace p) functionLaw 2))
    (h₁ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ ((analyticH (V := complexManifoldSpace p) 1).obj
            (analyticComparisonLine p eqd hd hp)))
    (h₂ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ ((analyticH (V := complexManifoldSpace p) 2).obj
            (analyticComparisonLine p eqd hd hp)))

include h₀ h₁ h₂ in
theorem positive_comparisons_of_three_finite :
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := comparisonLine_invertible p eqd hd hp
  obtain ⟨hl,hs⟩ := comparisonLine_cuts p eqd hd hp
  exact positive_comparisons_of_pencils p eqd hd (comparisonLine p eqd hd hp) hp hl hs h₀ h₁ h₂

end QHD.StacksBridge.Analytification
