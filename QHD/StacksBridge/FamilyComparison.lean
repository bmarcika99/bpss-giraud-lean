import QHD.StacksBridge.DefectSheaf
import QHD.StacksBridge.ProperFlatEuler
import QHD.StacksBridge.SingularReplacement

/-! # Constructing the compact comparison

The tangent comparison is made on the kernel of the actual projection
to the nonliftable derivations. The equations for Euler characteristics
of the two flat sheaves use the same family. Surface Riemann--Roch,
the resolution edge maps, the comparison of the specialized tangent
sheaf with that kernel and topological excision remain inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace QHD.StacksBridge
open QHD.Deformation QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K A B J : Type u} [Field K] [Field J] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {π : B →ₐ[K] A} {X : Scheme.{u}}

/-- All six finiteness conditions in the surface data follow from proper
coherent cohomology. The structure sheaf is fixed in this constructor. -/
def SurfaceData.ofProper (p : X ⟶ Spec (.of K)) [IsProper p] (T : X.Modules)
    [T.IsCoherent] : SurfaceData K := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : (_root_.SheafOfModules.unit X.ringCatSheaf).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent X
  exact {
    scheme := X
    base := p
    functions := _root_.SheafOfModules.unit X.ringCatSheaf
    tangent := T
    finiteO := surface_finite_of_proper p _
    finiteT := surface_finite_of_proper p T }

structure FamilyComparison (onto : Function.Surjective π) (t : B) (ι : Type v)
    (f : X ⟶ Spec (.of A)) (O T : X.Modules)
    (Y Z : SurfaceData K) (W : SurfaceData J) (F : TopCat.{0})
    [Y.tangent.IsCoherent] where
  family : SurfaceFamily Y W
  specialFunctions : _root_.SheafOfModules.unit Y.scheme.ringCatSheaf ≅ Y.functions
  generalFunctions : _root_.SheafOfModules.unit W.scheme.ringCatSheaf ≅ W.functions
  support : DefectEmbedding Y.base onto t
  tangentOnSupport : reducedTangent onto t ≃ₗ[defectRing onto t]
    AffineSupport.restrictionModule support.j Y.tangent
  relative : family.total.Modules
  presented : relative.IsFinitePresentation
  flat : IsFlatOver family.morphism.toLRSHom.toShHom relative
  specialize : (Scheme.Modules.pullback family.special).obj relative ≅
    support.liftable (T := Y.tangent) (TangentReduction.ofQuotient onto t tangentOnSupport)
  generalizeT : (Scheme.Modules.pullback family.general).obj relative ≅ W.tangent
  lerayO : LerayEdge Y.base Z.base Y.functions Z.functions (fieldH (algebraMap K A) f 1 O)
  lerayT : LerayEdge Y.base Z.base Y.tangent Z.tangent (fieldH (algebraMap K A) f 1 T)
  spaces : SingularReplacement ι F
  rrGeneric : W.chiT = 14 * W.chiO - 2 * euler4 spaces.generic
  rrResolved : Z.chiT = 14 * Z.chiO - 2 * euler4 spaces.resolved

namespace FamilyComparison

variable {onto : Function.Surjective π} {t : B} {ι : Type v}
    {f : X ⟶ Spec (.of A)} {O T : X.Modules}
    {Y Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}
    [Y.tangent.IsCoherent] (D : FamilyComparison onto t ι f O T Y Z W F)

abbrev restrict : D.support.Reduction Y.tangent :=
  TangentReduction.ofQuotient onto t D.tangentOnSupport

include D in
theorem flatO : W.chiO = Y.chiO :=
  D.family.functions D.specialFunctions D.generalFunctions

theorem flatT : surfaceEuler Y.base (D.support.liftable D.restrict) = W.chiT :=
  D.family.equal_euler D.relative D.presented D.flat D.specialize D.generalizeT

include D in
/-- This comparison is independent of the resolution and of the
topological argument. -/
theorem tangent_jump :
    FiniteDimensional K (liftingQuotient π t) ∧
      Y.chiT = W.chiT + Module.finrank K (liftingQuotient π t) := by
  letI := D.family.specialProper
  obtain ⟨h,e⟩ := D.support.euler D.restrict
  rw [D.flatT] at e
  exact ⟨h,e⟩

def compact (hf : FiniteHomology F) (ht : IsZero (H F 4)) :
    CompactSurfaces π t ι f O T Y Z W F := by
  letI := D.family.specialProper
  exact {
    relativeSpecial := D.support.liftable D.restrict
    pointSheaf := D.support.sheaf
    finiteRelative := D.support.finite_liftable D.restrict
    modification := D.support.modification D.restrict
    atPoint := D.support.sections
    lerayO := D.lerayO
    lerayT := D.lerayT
    flatO := D.flatO
    flatT := D.flatT
    spaces := D.spaces.replacement hf ht
    rrGeneric := D.rrGeneric
    rrResolved := D.rrResolved }

end FamilyComparison
end QHD.StacksBridge

#print axioms QHD.StacksBridge.SurfaceData.ofProper
#print axioms QHD.StacksBridge.FamilyComparison.flatO
#print axioms QHD.StacksBridge.FamilyComparison.flatT
#print axioms QHD.StacksBridge.FamilyComparison.tangent_jump
#print axioms QHD.StacksBridge.FamilyComparison.compact
