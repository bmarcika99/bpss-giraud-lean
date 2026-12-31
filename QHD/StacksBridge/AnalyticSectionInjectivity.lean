import QHD.StacksBridge.AnalyticTensorComparison
import QHD.StacksBridge.ComplexPointDetection

/-! # Injectivity on sections and in degree zero

There is no properness or connectedness hypothesis. On a regular
trivialization equality of analytic images implies equality of the
holomorphic coefficients, hence of the regular coefficients. The
sheaf condition then gives equality on any Zariski open.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

theorem injective_on_regular_frame (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    (hf : Function.Injective (holomorphicValue f U)) : Function.Injective (φ.app U) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := (regularFrame_bijective F hs).2 a
  obtain ⟨d, rfl⟩ := (regularFrame_bijective F hs).2 b
  let k := le_refl (holoOpen f U)
  have he : restrictedImage f φ k (frameMap Γ(Y,U) s c) =
      restrictedImage f φ k (frameMap Γ(Y,U) s d) :=
    congrArg (fun z : Γ(directForms f R,U) => restrictForm R k z) hab
  have he' := (restrictedImage_frameMap f φ k s c).symm.trans
    (he.trans (restrictedImage_frameMap f φ k s d))
  have hc := (analyticFrame_bijective f φ h s hs k).1 he'
  apply congrArg (frameMap Γ(Y,U) s)
  funext i
  apply hf
  exact congrFun hc i

theorem injective_on_regular_sections
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n)
    (hf : ∀ W : Y.Opens, Function.Injective (holomorphicValue f W))
    (U : Y.Opens) : Function.Injective (φ.app U) := by
  intro a b hab
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro y hy
  obtain ⟨W, hyW, s, hs⟩ := exists_regularFrame F n hF y
  let Z := W ⊓ U
  have i : Z ≤ W := inf_le_left
  have j : Z ≤ U := inf_le_right
  refine ⟨Z, j, ⟨hyW, hy⟩, ?_⟩
  apply injective_on_regular_frame f φ h _ (regularFrame_restrict F hs i) (hf Z)
  change φ.app Z (OpenCech.res F j a) = φ.app Z (OpenCech.res F j b)
  rw [OpenCech.app_res, OpenCech.app_res, hab]

theorem injective_on_cohomology_zero (r : Y ⟶ complexSpec) (hr : OverComplex r f)
    (h : Function.Injective (φ.app ⊤)) :
    Function.Injective (analyticCohomologyMap r f hr φ 0) := by
  intro a b hab
  have he := congrArg (holoModuleAtZero V R) hab
  rw [analyticCohomologyMap_zero, analyticCohomologyMap_zero] at he
  have hi : Function.Injective (analyticSectionMap r f hr φ) := h
  exact (OpenCech.atZero (RingHom.id ℂ) r F).injective (hi he)

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

theorem holomorphicValue_injective (U : (complexScheme p).Opens) :
    letI := smoothSurfaceAtlas p eqd hd
    Function.Injective (holomorphicValue (holomorphicMap p eqd hd) U) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := complex_projection_smooth p
  letI : AlgebraicGeometry.IsReduced (complexScheme p) := SurfaceRR.reduced (complexProjection p)
  intro s t e
  apply regular_eq_of_complex_values (complexProjection p)
  intro x hx
  exact congrArg (fun z : holoRing (holoOpen (holomorphicMap p eqd hd) U) =>
    z.val ⟨x, hx⟩) e

theorem cotangent_sections_injective (U : (complexScheme p).Opens) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    Function.Injective ((cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)).app U) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_regular_sections (holomorphicMap p eqd hd) (R := covectorLaw)
    (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complex_cotangent_rank p eqd hd)
    (cotangent_comparison_frames p eqd hd) (holomorphicValue_injective p eqd hd) U

theorem volume_sections_injective (U : (complexScheme p).Opens) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    Function.Injective ((volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)).app U) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_regular_sections (holomorphicMap p eqd hd) (R := volumeLaw)
    (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complex_volume_rank p eqd hd)
    (volume_comparison_frames p eqd hd) (holomorphicValue_injective p eqd hd) U

theorem functionComparisonMap_zero_injective :
    Function.Injective (functionComparisonMap p eqd hd 0) := by
  letI := smoothSurfaceAtlas p eqd hd
  exact injective_on_cohomology_zero (holomorphicMap p eqd hd) (R := functionLaw)
    (functionMorphism (holomorphicMap p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (holomorphicValue_injective p eqd hd ⊤)

theorem covectorComparisonMap_zero_injective :
    Function.Injective (covectorComparisonMap p eqd hd 0) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_cohomology_zero (holomorphicMap p eqd hd) (R := covectorLaw)
    (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (cotangent_sections_injective p eqd hd ⊤)

theorem volumeComparisonMap_zero_injective :
    Function.Injective (volumeComparisonMap p eqd hd 0) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact injective_on_cohomology_zero (holomorphicMap p eqd hd) (R := volumeLaw)
    (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
      (holomorphicMap_over p eqd hd)) (complexProjection p)
    (holomorphicMap_over p eqd hd) (volume_sections_injective p eqd hd ⊤)

end QHD.StacksBridge.Analytification
