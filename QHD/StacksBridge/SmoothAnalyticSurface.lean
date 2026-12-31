import QHD.StacksBridge.StandardSmoothSurface
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField

/-! # The complex manifold of a smooth algebraic surface

Relative dimension two is preserved by scalar extension. On the resulting
scheme the standard smooth neighbourhoods give the charts, and regular
sections map to holomorphic functions by evaluation. Projectivity enters
only in the topological conclusions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

theorem constants_identity (z : ℂ) :
    constants (𝟙 complexSpec) ((Scheme.ΓSpecIso (.of ℂ)).inv z) = z := by
  have e : (𝟙 complexSpec : complexSpec ⟶ complexSpec).appLE ⊤ ⊤ le_top =
      (𝟙 complexSpec : complexSpec ⟶ complexSpec).appTop :=
    (𝟙 complexSpec : complexSpec ⟶ complexSpec).appLE_eq_app
  have h : (Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (𝟙 complexSpec : complexSpec ⟶ complexSpec).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = 𝟙 (CommRingCat.of ℂ) := by
    rw [e, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
  exact ConcreteCategory.congr_hom h z

variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))

theorem surface_equations_of_smooth [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {b : complexSpec ⟶ Spec (.of K)} (x : Point p b) : HasSurfaceEquations x := by
  letI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  exact surface_equations_of_relative_dimension x

variable [Algebra K ℂ]

theorem complex_projection_relative_dimension [SmoothOfRelativeDimension 2 p] :
    SmoothOfRelativeDimension 2 (complexProjection p) := by
  unfold complexProjection
  infer_instance

section Surface

variable [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

include eqd hd in
theorem complex_surface_equations (x : Point (complexProjection p) (𝟙 complexSpec)) :
    HasSurfaceEquations x := by
  letI : Subsingleton complexSpec := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  letI := complex_projection_relative_dimension p
  exact surface_equations_of_relative_dimension x

include eqd hd in
theorem smooth_surface_cover (x : Point (complexProjection p) (𝟙 complexSpec)) :
    ∃ e : OpenPartialHomeomorph (Point (complexProjection p) (𝟙 complexSpec)) CPlane,
      x ∈ e.source ∧ IsSurfaceChart e :=
  chart_of_surface_equations x (complex_surface_equations p eqd hd x)

def smoothSurfaceAtlas : ChartedSpace CPlane (complexManifoldSpace p) :=
  surfaceAtlas (smooth_surface_cover p eqd hd)

theorem smoothSurfaceAtlas_chart (x : Point (complexProjection p) (𝟙 complexSpec)) :
    letI := smoothSurfaceAtlas p eqd hd
    IsSurfaceChart (surfaceChart x) :=
  surfaceAtlas_chart (smooth_surface_cover p eqd hd) x

theorem smoothSurfaceAtlas_manifold :
    letI := smoothSurfaceAtlas p eqd hd
    IsManifold 𝓘(ℂ, CPlane) ∞ (complexManifoldSpace p) :=
  surfaceAtlas_manifold (smooth_surface_cover p eqd hd)

def smoothSurfaceStructureIso :
    letI := smoothSurfaceAtlas p eqd hd
    (analytification p).sheaf ≅ holoStructure (complexManifoldSpace p) :=
  surfaceStructureIso (smooth_surface_cover p eqd hd)

/-- The map on sections of each Zariski open of the complex scheme. -/
def regularToHolomorphic (U : (complexScheme p).Opens) :
    letI := smoothSurfaceAtlas p eqd hd
    Γ(complexScheme p,U) →+* holoRing (domain (complexProjection p) (𝟙 complexSpec) U) := by
  letI := smoothSurfaceAtlas p eqd hd
  exact (analyticRingEquiv (smoothSurfaceAtlas_chart p eqd hd) _).toRingHom.comp
    (regularToAnalytic (complexProjection p) (𝟙 complexSpec) U)

theorem regularToHolomorphic_apply (U : (complexScheme p).Opens) (s : Γ(complexScheme p,U)) :
    (regularToHolomorphic p eqd hd U s).val = evaluate (complexProjection p) (𝟙 complexSpec) U s :=
  rfl

theorem regularToHolomorphic_res {U V : (complexScheme p).Opens} (i : V ≤ U)
    (s : Γ(complexScheme p,U)) :
    letI := smoothSurfaceAtlas p eqd hd
    regularToHolomorphic p eqd hd V ((complexScheme p).presheaf.map (homOfLE i).op s) =
      restrictHolo (show domain (complexProjection p) (𝟙 complexSpec) V ≤
        domain (complexProjection p) (𝟙 complexSpec) U from fun _ h => i h)
        (regularToHolomorphic p eqd hd U s) := by
  letI := smoothSurfaceAtlas p eqd hd
  apply Subtype.ext
  funext y
  exact value_res y.val.hom y.property i s

theorem regularToHolomorphic_constant (U : (complexScheme p).Opens) (z : ℂ) :
    (regularToHolomorphic p eqd hd U ((complexProjection p).appLE ⊤ U le_top
      ((Scheme.ΓSpecIso (.of ℂ)).inv z))).val = fun _ => z := by
  funext y
  exact (value_base (U := U) y.val y.property
    ((Scheme.ΓSpecIso (.of ℂ)).inv z)).trans (constants_identity z)

include eqd hd in
theorem smooth_projective_analytic_surface (hp : IsProjectiveMorphism p) :
    CompactSpace (complexManifoldSpace p) ∧ T2Space (complexManifoldSpace p) ∧
    SecondCountableTopology (complexManifoldSpace p) ∧
    ∃ c : ChartedSpace CPlane (complexManifoldSpace p),
      letI := c
      IsManifold 𝓘(ℂ, CPlane) ∞ (complexManifoldSpace p) ∧
      Nonempty ((analytification p).sheaf ≅ holoStructure (complexManifoldSpace p)) :=
  projective_surface_of_equations p hp (complex_surface_equations p eqd hd)

end Surface

/-- For an integral surface, the dimension equality suffices. -/
theorem integral_projective_analytic_surface [IsIntegral X] [Smooth p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    CompactSpace (complexManifoldSpace p) ∧ T2Space (complexManifoldSpace p) ∧
    SecondCountableTopology (complexManifoldSpace p) ∧
    ∃ c : ChartedSpace CPlane (complexManifoldSpace p),
      letI := c
      IsManifold 𝓘(ℂ, CPlane) ∞ (complexManifoldSpace p) ∧
      Nonempty ((analytification p).sheaf ≅ holoStructure (complexManifoldSpace p)) :=
  smooth_projective_analytic_surface p
    (TopologicalSpace.Equidimensional.of_preirreducibleSpace X) hd hp

end QHD.StacksBridge.Analytification
