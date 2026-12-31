import QHD.StacksBridge.FamilyComparison

/-! # The surface comparison before imposing rationality

Flatness compares the generic surface to the singular special fibre.
The difference from the resolved surface is the local geometric genus.
Keeping the term gives the lifting formula for general resolutions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace QHD.StacksBridge.FamilyComparison
open QHD.Deformation QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K A B J : Type u} [Field K] [Field J] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {π : B →ₐ[K] A} {X : Scheme.{u}}
    {onto : Function.Surjective π} {t : B} {ι : Type v}
    {f : X ⟶ Spec (.of A)} {O T : X.Modules}
    {Y Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}
    [Y.tangent.IsCoherent] (D : FamilyComparison onto t ι f O T Y Z W F)

include D

theorem structure_jump :
    W.chiO = Z.chiO + (hDim (algebraMap K A) f 1 O : ℤ) :=
  D.flatO.trans (D.lerayO.euler Y.finiteO Z.finiteO).2

theorem no_jump_iff :
    W.chiO = Z.chiO ↔ Subsingleton (fieldH (algebraMap K A) f 1 O) := by
  letI := (D.lerayO.euler Y.finiteO Z.finiteO).1
  have h := D.structure_jump
  constructor
  · intro e
    have hz : hDim (algebraMap K A) f 1 O = 0 := by omega
    unfold hDim at hz
    exact Module.finrank_zero_iff.mp hz
  · intro rat
    have hz : hDim (algebraMap K A) f 1 O = 0 := Module.finrank_zero_iff.mpr rat
    omega

theorem lifting_with_genus [Fintype ι] (hf : FiniteHomology F) (ht : IsZero (H F 4)) :
    (Module.finrank K (liftingQuotient π t) : ℤ) =
      (hDim (algebraMap K A) f 1 T : ℤ) - 14 * (hDim (algebraMap K A) f 1 O : ℤ) -
      2 * (Fintype.card ι : ℤ) + 2 * (euler4 F - 1) := by
  have hO := D.structure_jump
  have hT : Y.chiT = Z.chiT + (hDim (algebraMap K A) f 1 T : ℤ) :=
    (D.lerayT.euler Y.finiteT Z.finiteT).2
  have hb := D.tangent_jump.2
  have hw := D.rrGeneric
  have hz := D.rrResolved
  have he := D.spaces.difference hf ht
  omega

end QHD.StacksBridge.FamilyComparison

#print axioms QHD.StacksBridge.FamilyComparison.structure_jump
#print axioms QHD.StacksBridge.FamilyComparison.no_jump_iff
#print axioms QHD.StacksBridge.FamilyComparison.lifting_with_genus
