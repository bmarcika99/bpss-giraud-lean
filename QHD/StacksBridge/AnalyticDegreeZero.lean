import QHD.StacksBridge.AnalyticPositiveRange
import QHD.StacksBridge.FiniteProjectionSheets

/-! # Degree zero for differential forms on a smooth projective surface

Each complex character over a point of the Noether normalization
comes from an actual point of the affine open. This supplies the generic
sheets for scalar descent. The comparison in degrees one and two is
kept separate from these degree-zero results.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

theorem generic_projection_sheets {Y : Scheme.{0}} (r : Y ⟶ complexSpec)
    [LocallyOfFiniteType r] [AlgebraicGeometry.IsIntegral Y] : GenericProjectionSheets r := by
  intro U hU hne s g hi hg hc
  letI : Nonempty U := hne
  apply finite_projection_sheets (chartValue r U) g hi hg hc
  · intro x y he
    exact Subtype.ext (affine_point_ext hU x.property y.property he)
  · intro u φ hφ
    have e (a : Γ(complexSpec,⊤)) :
        r.appLE ⊤ U le_top a = g (MvPolynomial.C (constants (𝟙 complexSpec) a)) := by
      apply regular_eq_of_complex_values r
      intro x hx
      exact (value_base (U := U) x hx a).trans (hc _ ⟨x, hx⟩).symm
    have hb (a : Γ(complexSpec,⊤)) : φ (r.appLE ⊤ U le_top a) = constants (𝟙 complexSpec) a := by
      rw [e, hφ, MvPolynomial.eval_C]
    obtain ⟨x, hx, ex⟩ := point_of_character r (𝟙 complexSpec) hU φ hb
    exact ⟨⟨x, hx⟩, ex⟩

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]

theorem projective_algebraizesPoles (hp : IsProjectiveMorphism p) :
    letI := smoothSurfaceAtlas p eqd hd
    AlgebraizesPoles (holomorphicMap p eqd hd) := by
  letI := complex_projection_smooth p
  letI := integral_of_connected_analytic_surface p eqd hd
  exact algebraizesPoles_of_generic_sheets p eqd hd hp (generic_projection_sheets (complexProjection p))

theorem projective_forms_zero (hp : IsProjectiveMorphism p) :
    Function.Bijective (covectorComparisonMap p eqd hd 0) ∧
    Function.Bijective (volumeComparisonMap p eqd hd 0) :=
  forms_zero_of_algebraizesPoles p eqd hd (projective_algebraizesPoles p eqd hd hp)

theorem formsComparison_of_positive_degrees [GeometricallyConnected p]
    (hp : IsProjectiveMorphism p)
    (h₀ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q))
    (h₁ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q))
    (h₂ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  letI := complex_projection_smooth p
  letI := integral_of_connected_analytic_surface p eqd hd
  exact formsComparison_of_generic_sheets p eqd hd hp (generic_projection_sheets (complexProjection p)) h₀ h₁ h₂

end QHD.StacksBridge.Analytification
