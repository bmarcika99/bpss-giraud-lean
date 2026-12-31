import QHD.StacksBridge.AnalyticDegreeZero
import QHD.StacksBridge.AnalyticQuotientSections
import QHD.StacksBridge.RingedFirstComparison

/-! # The three comparison maps in degree one are injective

The same argument works for functions, covectors and volume forms.
Projectivity enters through the scalar pole theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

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

theorem function_comparison_frames :
    HasComparisonFrames f (R := functionLaw) (functionMorphism f) 1 := by
  intro x
  let s : Fin 1 → Γ(structureModule Y,⊤) := fun _ => (1 : Γ(Y,⊤))
  refine ⟨⊤, s, holoOpen f ⊤, trivial, le_rfl, ?_⟩
  intro D k
  apply frameMap_one
  change Function.Bijective (fun z : holoRing D => z * analyticScalars f k 1)
  simp only [map_one, mul_one]
  exact Function.bijective_id

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  {F : Y.Modules} (φ : F ⟶ directForms f R) {n : ℕ}

theorem injective_on_cohomology_one (r : Y ⟶ complexSpec) (hr : OverComplex r f)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n)
    (hf : ∀ U : Y.Opens, Function.Injective (holomorphicValue f U))
    (hp : AlgebraizesPoles f) :
    Function.Injective (analyticCohomologyMap r f hr φ 1) := by
  obtain ⟨hm, hz⟩ := comparison_cokernel_sections f (M := holoModuleSheaf V R) φ hF
    (bundleFrames_of_forms f (R := R) φ h) hf hp
  letI : CategoryTheory.Mono φ := hm
  have hs := ShortComplex.shortExact_mk_cokernel_π (C := Y.Modules) φ
  have hi := (ModuleCat.mono_iff_injective
    (ringedCohomologyMap f (G := F) (F := holoModuleSheaf V R) φ 1)).mp
      (ringed_first_mono f (G := F) (F := holoModuleSheaf V R) φ
        (Q := cokernel (C := Y.Modules) φ) (cokernel.π φ) (cokernel.condition φ) hs hz)
  intro a b hab
  exact @hi a b hab

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]

theorem functionComparisonMap_one_injective (hp : IsProjectiveMorphism p) :
    Function.Injective (functionComparisonMap p eqd hd 1) := by
  letI := smoothSurfaceAtlas p eqd hd
  exact injective_on_cohomology_one (holomorphicMap p eqd hd) (R := functionLaw)
    (functionMorphism (holomorphicMap p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (SurfaceRR.line_rank (SurfaceRR.unit_line (complexScheme p)))
    (function_comparison_frames (holomorphicMap p eqd hd))
    (holomorphicValue_injective p eqd hd) (projective_algebraizesPoles p eqd hd hp)

theorem covectorComparisonMap_one_injective (hp : IsProjectiveMorphism p) :
    Function.Injective (covectorComparisonMap p eqd hd 1) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_cohomology_one (holomorphicMap p eqd hd) (R := covectorLaw)
    (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (complex_cotangent_rank p eqd hd)
    (cotangent_comparison_frames p eqd hd) (holomorphicValue_injective p eqd hd)
    (projective_algebraizesPoles p eqd hd hp)

theorem volumeComparisonMap_one_injective (hp : IsProjectiveMorphism p) :
    Function.Injective (volumeComparisonMap p eqd hd 1) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_cohomology_one (holomorphicMap p eqd hd) (R := volumeLaw)
    (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (complex_volume_rank p eqd hd)
    (volume_comparison_frames p eqd hd) (holomorphicValue_injective p eqd hd)
    (projective_algebraizesPoles p eqd hd hp)

theorem formsComparison_of_surjective_one_bijective_two [GeometricallyConnected p]
    (hp : IsProjectiveMorphism p)
    (s₀ : Function.Surjective (functionComparisonMap p eqd hd 1))
    (s₁ : Function.Surjective (covectorComparisonMap p eqd hd 1))
    (s₂ : Function.Surjective (volumeComparisonMap p eqd hd 1))
    (b₀ : Function.Bijective (functionComparisonMap p eqd hd 2))
    (b₁ : Function.Bijective (covectorComparisonMap p eqd hd 2))
    (b₂ : Function.Bijective (volumeComparisonMap p eqd hd 2)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  apply formsComparison_of_positive_degrees p eqd hd hp
  · intro q hq hq'
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · exact ⟨functionComparisonMap_one_injective p eqd hd hp, s₀⟩
    · exact b₀
  · intro q hq hq'
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · exact ⟨covectorComparisonMap_one_injective p eqd hd hp, s₁⟩
    · exact b₁
  · intro q hq hq'
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · exact ⟨volumeComparisonMap_one_injective p eqd hd hp, s₂⟩
    · exact b₂

end QHD.StacksBridge.Analytification
