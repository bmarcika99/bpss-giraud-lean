import QHD.Deformation.RationalHomology
import QHD.StacksBridge.CompactComparison

/-! # Computing the jump in the compact comparison

The surface formulas use the Euler characteristics of the topological
surfaces. The identification with Chern numbers, the compactification,
the exact sequences of pairs and the identification of their relative
groups are still required. No numerical jump is assumed. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Deformation QHD.Deformation.RationalHomology QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

structure SurfaceReplacement (ι : Type v) (F : TopCat.{0}) where
  exceptional : TopCat.{0}
  resolved : TopCat.{0}
  generic : TopCat.{0}
  relative : ℕ → ModuleCat.{0} ℚ
  inResolved : exceptional ⟶ resolved
  inGeneric : F ⟶ generic
  divisor : Exceptional ι exceptional
  resolution : PairSequence inResolved relative
  smoothing : PairSequence inGeneric relative

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {F : TopCat.{0}}

theorem SurfaceReplacement.jump (D : SurfaceReplacement ι F) (b : Built k g m)
    (R : MatrixRealization g k.finalWeight M) :
    2 * (euler4 D.resolved - euler4 D.generic) =
      4 * (Fintype.card ι : ℤ) - M.directedEdges.card - 2 * euler4 F := by
  have he := replacement D.divisor D.resolution D.smoothing
  have hc := b.crossing_count R
  omega

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {X : Scheme.{u}} {J : Type w} [Field J]

structure CompactSurfaces (π : B →ₐ[K] A) (t : B) (ι : Type v)
    (f : X ⟶ Spec (.of A)) (O T : X.Modules)
    (Y Z : SurfaceData K) (W : SurfaceData J) (F : TopCat.{0}) where
  relativeSpecial : Y.scheme.Modules
  pointSheaf : Y.scheme.Modules
  finiteRelative : SurfaceFinite Y.base relativeSpecial
  modification : PointQuotient Y.base relativeSpecial Y.tangent pointSheaf
  atPoint : surfaceH Y.base 0 pointSheaf ≃ₗ[K] liftingQuotient π t
  lerayO : LerayEdge Y.base Z.base Y.functions Z.functions (fieldH (algebraMap K A) f 1 O)
  lerayT : LerayEdge Y.base Z.base Y.tangent Z.tangent (fieldH (algebraMap K A) f 1 T)
  flatO : W.chiO = Y.chiO
  flatT : surfaceEuler Y.base relativeSpecial = W.chiT
  spaces : SurfaceReplacement ι F
  rrGeneric : W.chiT = 14 * W.chiO - 2 * euler4 spaces.generic
  rrResolved : Z.chiT = 14 * Z.chiO - 2 * euler4 spaces.resolved

variable {π : B →ₐ[K] A} {t : B} {f : X ⟶ Spec (.of A)} {O T : X.Modules}
    {Y Z : SurfaceData K} {W : SurfaceData J}

def CompactSurfaces.comparison (C : CompactSurfaces π t ι f O T Y Z W F)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    CompactComparison π t M f O T Y Z W (euler4 F) where
  relativeSpecial := C.relativeSpecial
  pointSheaf := C.pointSheaf
  finiteRelative := C.finiteRelative
  modification := C.modification
  atPoint := C.atPoint
  lerayO := C.lerayO
  lerayT := C.lerayT
  flatO := C.flatO
  flatT := C.flatT
  cGeneric := euler4 C.spaces.generic
  cResolved := euler4 C.spaces.resolved
  rrGeneric := C.rrGeneric
  rrResolved := C.rrResolved
  jump := C.spaces.jump b R

end QHD.StacksBridge

#print axioms QHD.StacksBridge.SurfaceReplacement.jump
#print axioms QHD.StacksBridge.CompactSurfaces.comparison
