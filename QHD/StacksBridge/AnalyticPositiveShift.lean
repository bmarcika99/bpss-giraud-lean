import QHD.StacksBridge.AnalyticPowerVanishing

/-! # The three columns in positive degrees

Two successive embeddings suffice. The second exponent is chosen
after the first quotient is known. The statements below keep the
geometric embeddings and the analytic vanishing explicit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open Stacks.Ample

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  {F : Y.Modules} (φ : F ⟶ directForms f R)

def formPair : ComparisonPair f := ⟨F, holoModuleSheaf V R, φ⟩

theorem positive_of_two_embeddings (r : Y ⟶ complexSpec) [IsProper r]
    (hr : OverComplex r f) (hf : ∀ U, Function.Injective (holomorphicValue f U))
    (hp : AlgebraizesPoles f)
    {L : Y.Modules} [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L)
    {P : ℕ → _root_.Modules (holoSpace V)} (hv : AnalyticPowerVanishing P)
    (h : TwoEmbeddings f L P (formPair f φ)) :
    ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (analyticCohomologyMap r f hr φ q) := by
  obtain ⟨h₁,h₂⟩ := comparison_from_two_embeddings f r hf hp hL hv h
  intro q hq hq'
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · exact h₁
  · exact h₂

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

/-- The same ample bundle and the same analytic powers can serve all
three columns. No cohomology comparison is part of this condition. -/
def ColumnEmbeddings (L : (complexScheme p).Modules)
    [IsInvertibleModule (complexScheme p) L]
    (P : letI := smoothSurfaceAtlas p eqd hd
         ℕ → _root_.Modules (holoSpace (complexManifoldSpace p))) : Prop := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  let f := holomorphicMap p eqd hd
  let r := complexProjection p
  let h := holomorphicMap_over p eqd hd
  exact TwoEmbeddings f L P (formPair f (R := functionLaw) (functionMorphism f)) ∧
    TwoEmbeddings f L P (formPair f (R := covectorLaw) (cotangentMorphism r f h)) ∧
    TwoEmbeddings f L P (formPair f (R := volumeLaw) (volumeMorphism r f h))

variable [ConnectedSpace (complexManifoldSpace p)]
  {L : (complexScheme p).Modules} [IsInvertibleModule (complexScheme p) L]
  {P : letI := smoothSurfaceAtlas p eqd hd
       ℕ → _root_.Modules (holoSpace (complexManifoldSpace p))}

theorem positive_comparisons_of_high_embeddings (hp : IsProjectiveMorphism p)
    (hL : Stacks.Ample.IsAmple (complexScheme p) L)
    (hv : letI := smoothSurfaceAtlas p eqd hd
          AnalyticPowerVanishing (V := complexManifoldSpace p) P)
    (h : ColumnEmbeddings p eqd hd L P) :
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : IsProper (complexProjection p) :=
    isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  let f := holomorphicMap p eqd hd
  let r := complexProjection p
  let e := holomorphicMap_over p eqd hd
  have hf := holomorphicValue_injective p eqd hd
  have ha := projective_algebraizesPoles p eqd hd hp
  unfold ColumnEmbeddings at h
  obtain ⟨h₀,h₁,h₂⟩ := h
  exact ⟨positive_of_two_embeddings f (R := functionLaw) (functionMorphism f)
      r e hf ha hL hv h₀,
    positive_of_two_embeddings f (R := covectorLaw) (cotangentMorphism r f e)
      r e hf ha hL hv h₁,
    positive_of_two_embeddings f (R := volumeLaw) (volumeMorphism r f e)
      r e hf ha hL hv h₂⟩

theorem formsComparison_of_high_embeddings [GeometricallyConnected p]
    (hp : IsProjectiveMorphism p) (hL : Stacks.Ample.IsAmple (complexScheme p) L)
    (hv : letI := smoothSurfaceAtlas p eqd hd
          AnalyticPowerVanishing (V := complexManifoldSpace p) P)
    (h : ColumnEmbeddings p eqd hd L P) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  obtain ⟨h₀,h₁,h₂⟩ := positive_comparisons_of_high_embeddings p eqd hd hp hL hv h
  exact formsComparison_of_positive_degrees p eqd hd hp h₀ h₁ h₂

end QHD.StacksBridge.Analytification
