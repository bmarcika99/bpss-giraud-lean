import QHD.StacksBridge.AnalyticSixComparisons
import QHD.StacksBridge.AnalyticOverlapSolvers

/-! # The six positive-degree comparison maps

Both auxiliary finite dimensionality results are constructed here from
the line-valued Dolbeault quotients. The same choice of polarization
serves all six maps. No analytic comparison, vanishing, or finiteness
is an input to the final theorems.

For a line module on the compact analytic surface, compute H¹ and H²
as the two quotients of global smooth forms in AnalyticLineCocycles.
Use the norm of the coefficients on finitely many compact subcharts.
The disk transforms in AnalyticBallPrimitives solve the equations
linearly on smaller charts with a fixed uniform bound. In degree one
use T₂(χ b + (Yχ) T₁ a). On the support of χ the first bar derivative of
the integrand is Y(χ a) by closedness. All derivatives in the estimate
therefore fall on the fixed cutoff. In degree two use (0,T₁ f).

Write D for the Dolbeault differential and h for the partition of
unity contraction. Solve Dγ = x locally and, in degree two, Dβ = δγ
on pairwise intersections after the refinement in AnalyticOverlapSolvers.
The formulas of AnalyticLineCorrection replace x by D h δγ in degree
one and D h D h δβ in degree two. The changes are global boundaries.
The cochains δγ and δβ in these respective degrees are holomorphic
and uniformly bounded on the unit ball. Montel compactness applies
in each chart. Local generation by holomorphic scalars proves joint
continuity after each insertion and differential. In degree one take
the closed parameter locus where the assembled form is closed.
This gives compact operators on the smooth representative spaces
themselves. The cokernels of identity minus these operators are finite
dimensional by AnalyticCompactCocycles, and map onto the two quotients.

AnalyticSixComparisons describes the passage from these fixed groups to
vanishing on powers, then to the six maps by two embeddings.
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

section Finiteness

variable {V : TopCat.{0}} [ChartedSpace CPlane V] [IsManifold 𝓘(ℂ,CPlane) ∞ V]
    [CompactSpace V] [T2Space V]

theorem finite_function_two :
    FiniteDimensional ℂ (holoModuleH V functionLaw 2) := by
  obtain ⟨W⟩ := (LineCover.functions V).windows_nonempty
  exact W.finite_two

theorem finite_pull_line {Y : Scheme.{0}} (f : holoSpace V ⟶ Y.toRingedSpace)
    (L : Y.Modules) [hL : IsInvertibleModule Y L] :
    FiniteDimensional ℂ ((analyticH (V := V) 1).obj (pullModule f L)) ∧
    FiniteDimensional ℂ ((analyticH (V := V) 2).obj (pullModule f L)) := by
  obtain ⟨C⟩ := LineCover.of_pullback f L
    (Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible L hL)
  obtain ⟨W⟩ := C.windows_nonempty
  exact ⟨W.finite_one,W.finite_two⟩

end Finiteness

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)] (hp : IsProjectiveMorphism p)

include hp

theorem positive_comparisons :
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p hp).1
  letI : T2Space (complexManifoldSpace p) := (complexFibre_topology p hp).2.1
  letI := comparisonLine_invertible p eqd hd hp
  obtain ⟨h₁,h₂⟩ := finite_pull_line (holomorphicMap p eqd hd) (comparisonLine p eqd hd hp)
  exact positive_comparisons_of_three_finite p eqd hd hp
    (finite_function_two (V := complexManifoldSpace p)) h₁ h₂

theorem functionComparisonMap_bijective_1 :
    Function.Bijective (functionComparisonMap p eqd hd 1) :=
  (positive_comparisons p eqd hd hp).1 1 (by decide) (by decide)

theorem functionComparisonMap_bijective_2 :
    Function.Bijective (functionComparisonMap p eqd hd 2) :=
  (positive_comparisons p eqd hd hp).1 2 (by decide) (by decide)

theorem covectorComparisonMap_bijective_1 :
    Function.Bijective (covectorComparisonMap p eqd hd 1) :=
  (positive_comparisons p eqd hd hp).2.1 1 (by decide) (by decide)

theorem covectorComparisonMap_bijective_2 :
    Function.Bijective (covectorComparisonMap p eqd hd 2) :=
  (positive_comparisons p eqd hd hp).2.1 2 (by decide) (by decide)

theorem volumeComparisonMap_bijective_1 :
    Function.Bijective (volumeComparisonMap p eqd hd 1) :=
  (positive_comparisons p eqd hd hp).2.2 1 (by decide) (by decide)

theorem volumeComparisonMap_bijective_2 :
    Function.Bijective (volumeComparisonMap p eqd hd 2) :=
  (positive_comparisons p eqd hd hp).2.2 2 (by decide) (by decide)

theorem projective_formsComparison [GeometricallyConnected p] :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  obtain ⟨a,b,c⟩ := positive_comparisons p eqd hd hp
  exact formsComparison_of_positive_degrees p eqd hd hp a b c

end QHD.StacksBridge.Analytification
