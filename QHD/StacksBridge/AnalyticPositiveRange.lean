import QHD.StacksBridge.AnalyticComparisonRange
import QHD.StacksBridge.AnalyticProjectionDescent

/-! # Comparison from finite projections and the six positive degrees -/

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

theorem formsComparison_of_generic_sheets [GeometricallyConnected p]
    [ConnectedSpace (complexManifoldSpace p)] (hp : IsProjectiveMorphism p)
    (hs : GenericProjectionSheets (complexProjection p))
    (h₀ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q))
    (h₁ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q))
    (h₂ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  obtain ⟨a, b⟩ := forms_zero_of_generic_sheets p eqd hd hp hs
  refine formsComparison_of_bijective_in_range p eqd hd hp h₀ ?_ ?_
  · intro q hq
    cases q with
    | zero => exact a
    | succ q => exact h₁ _ (Nat.succ_pos q) hq
  · intro q hq
    cases q with
    | zero => exact b
    | succ q => exact h₂ _ (Nat.succ_pos q) hq

end QHD.StacksBridge.Analytification
