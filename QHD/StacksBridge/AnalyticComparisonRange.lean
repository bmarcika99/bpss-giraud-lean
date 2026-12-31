import QHD.StacksBridge.AnalyticVanishing
import QHD.StacksBridge.AnalyticCohomologyMaps

/-! # Comparison on the projective analytification in the eight remaining degrees -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

theorem projective_analytic_vanishing (hp : IsProjectiveMorphism p) :
    letI := smoothSurfaceAtlas p eqd hd
    ∀ q : ℕ, 2 < q →
      Subsingleton (holoModuleH (complexManifoldSpace p) functionLaw q) ∧
      Subsingleton (holoModuleH (complexManifoldSpace p) covectorLaw q) ∧
      Subsingleton (holoModuleH (complexManifoldSpace p) volumeLaw q) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p hp).1
  letI : T2Space (complexManifoldSpace p) := (complexFibre_topology p hp).2.1
  exact analytic_vanishing (complexManifoldSpace p)

theorem formsComparison_of_bijective_in_range [GeometricallyConnected p]
    [ConnectedSpace (complexManifoldSpace p)] (hp : IsProjectiveMorphism p)
    (h₀ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q))
    (h₁ : ∀ q : ℕ, q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q))
    (h₂ : ∀ q : ℕ, q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p hp
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p hp).1
  exact formsComparison_of_bijective p eqd hd h₀ h₁ h₂ (projective_analytic_vanishing p eqd hd hp)

end QHD.StacksBridge.Analytification
