import QHD.StacksBridge.AnalyticFrameGluing
import QHD.StacksBridge.AnalyticLocalFrames

/-! # Tensor comparison for the cotangent and canonical sheaves -/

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

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

/-- Above a Zariski neighbourhood of each scheme point the comparison
is bijective after extending scalars, on every smaller Zariski open and
every analytic subopen of its preimage. -/
def LocalTensorComparison : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∀ (W : Y.Opens), W ≤ U →
    ∀ (D : Opens V) (k : D ≤ holoOpen f W),
      SectionExtensionBijective (A := Γ(Y,W)) (B := ↥(holoRing D))
        (M := Γ(F,W)) (N := ↥(formsOver R D)) (ρ := analyticScalars f k)
        (restrictedImage f φ k)

theorem localTensorComparison_of_rank
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n) : LocalTensorComparison f φ := by
  intro y
  obtain ⟨U, hy, s, hs⟩ := exists_regularFrame F n hF y
  refine ⟨U, hy, ?_⟩
  intro W j D k
  exact analyticTensor_bijective f φ h _ (regularFrame_restrict F hs j) k

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

include eqd hd in
theorem complex_cotangent_rank :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0}
      (complexProjection p).relativeDifferentials 2 := by
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  letI := complex_projection_relative_dimension p
  exact SurfaceRR.smooth_cotangent_rank (complexProjection p) 2

include eqd hd in
theorem complex_volume_rank :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0}
      (canonicalTwo (complexProjection p)) 1 := by
  letI := complex_cotangent_rank p eqd hd
  exact SurfaceRR.det_rank (complexProjection p).relativeDifferentials

theorem cotangent_comparison_frames :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    HasComparisonFrames (holomorphicMap p eqd hd) (R := covectorLaw)
      (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) 2 := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  intro x
  obtain ⟨U, a, b, D, hx, k, hk⟩ := analytic_local_frames p eqd hd x
  let r := complexProjection p
  let t : Fin 2 → Γ(r.relativeDifferentials,U) :=
    ![r.universalRelativeDerivation.d (X := op U) a,
      r.universalRelativeDerivation.d (X := op U) b]
  refine ⟨U, t, D, hx, k, ?_⟩
  intro B j
  apply frameMap_two
  exact (hk B j).1

theorem volume_comparison_frames :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    HasComparisonFrames (holomorphicMap p eqd hd) (R := volumeLaw)
      (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) 1 := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  intro x
  obtain ⟨U, a, b, D, hx, k, hk⟩ := analytic_local_frames p eqd hd x
  let r := complexProjection p
  let t : Fin 1 → Γ(canonicalTwo r,U) := fun _ =>
    squareSection r.relativeDifferentials U
      ![r.universalRelativeDerivation.d (X := op U) a,
        r.universalRelativeDerivation.d (X := op U) b]
  refine ⟨U, t, D, hx, k, ?_⟩
  intro B j
  apply frameMap_one
  exact (hk B j).2

theorem cotangent_tensor_comparison :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    LocalTensorComparison (holomorphicMap p eqd hd) (R := covectorLaw)
      (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact localTensorComparison_of_rank (holomorphicMap p eqd hd) _
    (complex_cotangent_rank p eqd hd) (cotangent_comparison_frames p eqd hd)

theorem volume_tensor_comparison :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    LocalTensorComparison (holomorphicMap p eqd hd) (R := volumeLaw)
      (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  exact localTensorComparison_of_rank (holomorphicMap p eqd hd) _
    (complex_volume_rank p eqd hd) (volume_comparison_frames p eqd hd)

end QHD.StacksBridge.Analytification
