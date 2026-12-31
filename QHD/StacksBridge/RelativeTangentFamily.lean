import QHD.StacksBridge.RelativeTangentBaseChange
import QHD.StacksBridge.FamilyComparison

/-! # The tangent comparison in a proper family

Only the identification of the closed-fibre image with the liftable
sheaf is left as an input to the tangent Euler comparison. The relative
sheaf itself and the generic-fibre identification are constructed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions
open QHD.Deformation QHD.Deformation.RationalHomology
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K J : Type u} [Field K] [Field J]

/-- Use the actual absolute tangent sheaf in the surface record. -/
def SurfaceData.ofProperTangent {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [IsProper p] [LocallyOfFinitePresentation p] : SurfaceData K := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  exact SurfaceData.ofProper p (tangentSheaf p)

namespace SurfaceFamily

variable {Y : SurfaceData K} {W : SurfaceData J} (D : SurfaceFamily Y W)

abbrev relativeTangent : D.total.Modules := relativeTangentSheaf D.morphism

theorem relativeTangent_presented [IsLocallyNoetherian D.base] :
    D.relativeTangent.IsFinitePresentation := by
  letI := D.presented
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  exact QHD.StacksBridge.relativeTangent_presented D.morphism

theorem relativeTangent_flat [IsLocallyNoetherian D.base] [IsAffine D.base]
    [IsDedekindDomain Γ(D.base,⊤)] : IsFlatOver D.morphism.toLRSHom.toShHom D.relativeTangent := by
  letI := D.flat
  letI := D.presented
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  exact QHD.StacksBridge.relativeTangent_flat D.morphism

/-- Actual reduction on the special fibre, not a chosen isomorphism. -/
def relativeTangent_specialMap :
    (Scheme.Modules.pullback D.special).obj D.relativeTangent ⟶ tangentSheaf Y.base :=
  relativeTangentBaseChangeMap D.special Y.base D.morphism D.specialPoint D.specialSquare

/-- For the generic point of the parameter curve, flat base change
identifies the pullback with the actual tangent sheaf of the fibre. -/
def relativeTangent_generic [Flat D.genericPoint] :
    (Scheme.Modules.pullback D.general).obj D.relativeTangent ≅ tangentSheaf W.base := by
  letI := D.presented
  exact relativeTangentBaseChange D.general W.base D.morphism D.genericPoint D.genericSquare

/-- The tangent Euler equality needs no choice of the relative sheaf,
no supplied relative flatness and no supplied generic comparison. -/
theorem relativeTangent_equal_euler [IsLocallyNoetherian D.base] [IsAffine D.base]
    [IsDedekindDomain Γ(D.base,⊤)] [Flat D.genericPoint]
    {G : Y.scheme.Modules} (e₀ : (Scheme.Modules.pullback D.special).obj D.relativeTangent ≅ G)
    (eη : tangentSheaf W.base ≅ W.tangent) :
    surfaceEuler Y.base G = W.chiT :=
  D.equal_euler D.relativeTangent D.relativeTangent_presented D.relativeTangent_flat
    e₀ (D.relativeTangent_generic ≪≫ eη)

end SurfaceFamily

namespace FamilyComparison

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {π : B →ₐ[K] A} {X : Scheme.{u}} {onto : Function.Surjective π} {t : B}
    {ι : Type v} {f : X ⟶ Spec (.of A)} {O T : X.Modules}
    {Y Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}} [Y.tangent.IsCoherent]

/-- Constructor for the old comparison record using the actual relative
vector fields. The remaining special-fibre isomorphism is explicit,
as are the previously outstanding Leray, RR and topological inputs. -/
def ofRelativeTangent (D : SurfaceFamily Y W)
    [IsLocallyNoetherian D.base] [IsAffine D.base]
    [IsDedekindDomain Γ(D.base,⊤)] [Flat D.genericPoint]
    (specialFunctions : structureModule Y.scheme ≅ Y.functions)
    (generalFunctions : structureModule W.scheme ≅ W.functions)
    (support : DefectEmbedding Y.base onto t)
    (tangentOnSupport : reducedTangent onto t ≃ₗ[defectRing onto t]
      AffineSupport.restrictionModule support.j Y.tangent)
    (specialize : (Scheme.Modules.pullback D.special).obj D.relativeTangent ≅
      support.liftable (T := Y.tangent) (TangentReduction.ofQuotient onto t tangentOnSupport))
    (genericTangent : tangentSheaf W.base ≅ W.tangent)
    (lerayO : LerayEdge Y.base Z.base Y.functions Z.functions (fieldH (algebraMap K A) f 1 O))
    (lerayT : LerayEdge Y.base Z.base Y.tangent Z.tangent (fieldH (algebraMap K A) f 1 T))
    (spaces : SingularReplacement ι F)
    (rrGeneric : W.chiT = 14 * W.chiO - 2 * euler4 spaces.generic)
    (rrResolved : Z.chiT = 14 * Z.chiO - 2 * euler4 spaces.resolved) :
    FamilyComparison onto t ι f O T Y Z W F where
  family := D
  specialFunctions := specialFunctions
  generalFunctions := generalFunctions
  support := support
  tangentOnSupport := tangentOnSupport
  relative := D.relativeTangent
  presented := D.relativeTangent_presented
  flat := D.relativeTangent_flat
  specialize := specialize
  generalizeT := D.relativeTangent_generic ≪≫ genericTangent
  lerayO := lerayO
  lerayT := lerayT
  spaces := spaces
  rrGeneric := rrGeneric
  rrResolved := rrResolved

end FamilyComparison
end QHD.StacksBridge

#print axioms QHD.StacksBridge.SurfaceData.ofProperTangent
#print axioms QHD.StacksBridge.SurfaceFamily.relativeTangent_equal_euler
#print axioms QHD.StacksBridge.FamilyComparison.ofRelativeTangent
