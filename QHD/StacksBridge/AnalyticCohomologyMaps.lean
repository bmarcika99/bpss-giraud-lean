import QHD.StacksBridge.HolomorphicVolumeMap
import QHD.StacksBridge.ComplexFormComparison
import QHD.StacksBridge.SmoothAnalyticSurface

/-! # The three comparison maps for a smooth algebraic surface

Work on the complex scheme from the scalar extension. Its chosen surface
atlas makes the evaluation morphism into a morphism of ringed spaces over
the complex numbers. All three maps use this same morphism.
-/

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

def holomorphicMap :
    letI := smoothSurfaceAtlas p eqd hd
    holoSpace (complexManifoldSpace p) ⟶ (complexScheme p).toRingedSpace := by
  letI := smoothSurfaceAtlas p eqd hd
  exact InducedCategory.homMk
    ({ base := TopCat.ofHom ⟨center, center_continuous (complexProjection p) (𝟙 complexSpec)⟩
       c :=
        { app := fun U => CommRingCat.ofHom (regularToHolomorphic p eqd hd U.unop)
          naturality := by
            intro U W i
            exact CommRingCat.hom_ext (RingHom.ext (regularToHolomorphic_res p eqd hd i.unop.le)) } } :
      (holoSpace (complexManifoldSpace p)).toPresheafedSpace ⟶
        (complexScheme p).toPresheafedSpace)

theorem holomorphicMap_over :
    letI := smoothSurfaceAtlas p eqd hd
    OverComplex (complexProjection p) (holomorphicMap p eqd hd) := by
  letI := smoothSurfaceAtlas p eqd hd
  intro z
  have e : (complexProjection p).appLE ⊤ ⊤ le_top = (complexProjection p).appTop :=
    (complexProjection p).appLE_eq_app
  apply Subtype.ext
  change (regularToHolomorphic p eqd hd ⊤
    ((complexProjection p).appTop ((Scheme.ΓSpecIso (.of ℂ)).inv z))).val = fun _ => z
  rw [← e]
  exact regularToHolomorphic_constant p eqd hd ⊤ z

def functionComparisonMap (q : ℕ) :
    letI := smoothSurfaceAtlas p eqd hd
    surfaceH (complexProjection p) q (structureModule (complexScheme p)) →ₗ[ℂ]
      holoModuleH (complexManifoldSpace p) functionLaw q := by
  letI := smoothSurfaceAtlas p eqd hd
  let f := holomorphicMap p eqd hd
  exact analyticCohomologyMap (complexProjection p) f (holomorphicMap_over p eqd hd)
    (R := functionLaw) (functionMorphism f) q

def covectorComparisonMap (q : ℕ) :
    letI := smoothSurfaceAtlas p eqd hd
    surfaceH (complexProjection p) q (complexProjection p).relativeDifferentials →ₗ[ℂ]
      holoModuleH (complexManifoldSpace p) covectorLaw q := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  let f := holomorphicMap p eqd hd
  let h := holomorphicMap_over p eqd hd
  exact analyticCohomologyMap (complexProjection p) f h (R := covectorLaw)
    (cotangentMorphism (complexProjection p) f h) q

def volumeComparisonMap (q : ℕ) :
    letI := smoothSurfaceAtlas p eqd hd
    surfaceH (complexProjection p) q (canonicalTwo (complexProjection p)) →ₗ[ℂ]
      holoModuleH (complexManifoldSpace p) volumeLaw q := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  let f := holomorphicMap p eqd hd
  let h := holomorphicMap_over p eqd hd
  exact analyticCohomologyMap (complexProjection p) f h (R := volumeLaw)
    (volumeMorphism (complexProjection p) f h) q

theorem functionComparisonMap_zero [IsProper p] [GeometricallyConnected p]
    [CompactSpace (complexManifoldSpace p)] [ConnectedSpace (complexManifoldSpace p)] :
    Function.Bijective (functionComparisonMap p eqd hd 0) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI : IsProper (complexProjection p) := by unfold complexProjection; infer_instance
  letI : GeometricallyConnected (complexProjection p) := by unfold complexProjection; infer_instance
  letI := complex_projection_smooth p
  letI := forms_geometricallyReduced (complexProjection p)
  exact functionMap_zero_bijective (complexProjection p) (holomorphicMap p eqd hd)
    (holomorphicMap_over p eqd hd)

/-- Sufficient conditions for the existing Hodge comparison, expressed
using the actual maps in the eight degrees still to be compared. -/
theorem formsComparison_of_bijective [IsProper p] [GeometricallyConnected p]
    [CompactSpace (complexManifoldSpace p)] [ConnectedSpace (complexManifoldSpace p)]
    (h₀ : ∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q))
    (h₁ : ∀ q : ℕ, q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q))
    (h₂ : ∀ q : ℕ, q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q))
    (hv : letI := smoothSurfaceAtlas p eqd hd
          ∀ q : ℕ, 2 < q →
            Subsingleton (holoModuleH (complexManifoldSpace p) functionLaw q) ∧
            Subsingleton (holoModuleH (complexManifoldSpace p) covectorLaw q) ∧
            Subsingleton (holoModuleH (complexManifoldSpace p) volumeLaw q)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  apply (formsComparison_over_complex_reduced p (pullback.fst p (Spec.algebraMap K ℂ))
    (complexProjection p) (complexManifoldSpace p) (IsPullback.of_hasPullback _ _) hd.le).mpr
  exact ⟨fun q l u => ⟨LinearEquiv.ofBijective (functionComparisonMap p eqd hd q) (h₀ q l u)⟩,
    fun q u => ⟨LinearEquiv.ofBijective (covectorComparisonMap p eqd hd q) (h₁ q u)⟩,
    fun q u => ⟨LinearEquiv.ofBijective (volumeComparisonMap p eqd hd q) (h₂ q u)⟩, hv⟩

end QHD.StacksBridge.Analytification
