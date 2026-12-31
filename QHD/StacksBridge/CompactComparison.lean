import QHD.StacksBridge.SurfaceEuler
import QHD.Deformation.SpecialFibre
import QHD.Deformation.ExceptionalEuler
import QHD.Deformation.WahlComparison

/-!
# Comparing a compactified smoothing and a resolution

The local ring A of the special fibre is also the base of the resolution.
The quotient of special derivations by liftable ones occurs through the
sections of the point-supported quotient in the compactification.

The geometric inputs still include the sheaves, the identification at
the singularity, the two Leray sequences, flat invariance of Euler
characteristic, surface Riemann–Roch and the topological Euler jump.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Geometry QHD.Deformation QHD.Numerical QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

/-- Global data on one fibre. Only the cohomology in degrees 0,1,2
enters. The generic fibre can have a different ground field. -/
structure SurfaceData (K : Type u) [Field K] where
  scheme : Scheme.{u}
  base : scheme ⟶ Spec (.of K)
  functions : scheme.Modules
  tangent : scheme.Modules
  finiteO : SurfaceFinite base functions
  finiteT : SurfaceFinite base tangent

variable {K : Type u} [Field K] {F : Type w} [Field F]

def SurfaceData.chiO (Y : SurfaceData K) : ℤ := surfaceEuler Y.base Y.functions
def SurfaceData.chiT (Y : SurfaceData K) : ℤ := surfaceEuler Y.base Y.tangent

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {X : Scheme.{u}}

/-- Central compactification Y, resolved compactification Z, and
generic fibre W. In the last identity each crossing occurs twice in the
directed edge set. The Milnor fibre Euler number e remains arbitrary. -/
structure CompactComparison (π : B →ₐ[K] A) (t : B) (M : Intersection ι)
    (f : X ⟶ Spec (.of A)) (O T : X.Modules)
    (Y Z : SurfaceData K) (W : SurfaceData F) (e : ℤ) where
  relativeSpecial : Y.scheme.Modules
  pointSheaf : Y.scheme.Modules
  finiteRelative : SurfaceFinite Y.base relativeSpecial
  modification : PointQuotient Y.base relativeSpecial Y.tangent pointSheaf
  atPoint : surfaceH Y.base 0 pointSheaf ≃ₗ[K] liftingQuotient π t
  lerayO : LerayEdge Y.base Z.base Y.functions Z.functions (fieldH (algebraMap K A) f 1 O)
  lerayT : LerayEdge Y.base Z.base Y.tangent Z.tangent (fieldH (algebraMap K A) f 1 T)
  flatO : W.chiO = Y.chiO
  flatT : surfaceEuler Y.base relativeSpecial = W.chiT
  cGeneric : ℤ
  cResolved : ℤ
  rrGeneric : W.chiT = 14 * W.chiO - 2 * cGeneric
  rrResolved : Z.chiT = 14 * Z.chiO - 2 * cResolved
  jump : 2 * (cResolved - cGeneric) =
    4 * (Fintype.card ι : ℤ) - M.directedEdges.card - 2 * e

variable {π : B →ₐ[K] A} {t : B} {M : Intersection ι}
    {f : X ⟶ Spec (.of A)} {O T : X.Modules}
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

namespace CompactComparison

variable (C : CompactComparison π t M f O T Y Z W e)

include C

theorem lifting :
    FiniteDimensional K (liftingQuotient π t) ∧
    Y.chiT = W.chiT + Module.finrank K (liftingQuotient π t) := by
  obtain ⟨h,hχ⟩ := C.modification.euler C.finiteRelative Y.finiteT
  letI : FiniteDimensional K (surfaceH Y.base 0 C.pointSheaf) := h
  rw [C.flatT, C.atPoint.finrank_eq] at hχ
  exact ⟨Module.Finite.equiv C.atPoint,hχ⟩

theorem rational_euler (rat : Subsingleton (fieldH (algebraMap K A) f 1 O)) :
    W.chiO = Z.chiO := by
  have h := (C.lerayO.euler Y.finiteO Z.finiteO).2
  letI := (C.lerayO.euler Y.finiteO Z.finiteO).1
  rw [Module.finrank_zero_iff.mpr rat, Int.ofNat_zero, add_zero] at h
  exact C.flatO.trans h

theorem tangent_euler : Z.chiT = Y.chiT - (hDim (algebraMap K A) f 1 T : ℤ) := by
  have h := (C.lerayT.euler Y.finiteT Z.finiteT).2
  exact eq_sub_iff_add_eq.mpr h.symm

end CompactComparison

/-- Build the numerical comparison. In particular its lifting and Leray
equalities and the count of crossings are now conclusions. -/
def CompactComparison.toGlobal (C : CompactComparison π t M f O T Y Z W e)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} (b : Built k g m)
    (R : MatrixRealization g k.finalWeight M)
    (rat : Subsingleton (fieldH (algebraMap K A) f 1 O)) :
    GlobalComparison (Fintype.card ι) (hDim (algebraMap K A) f 1 T)
      (Module.finrank K (liftingQuotient π t)) where
  tangentGeneric := W.chiT
  tangentRelativeSpecial := surfaceEuler Y.base C.relativeSpecial
  tangentSpecial := Y.chiT
  tangentResolved := Z.chiT
  structureGeneric := W.chiO
  structureResolved := Z.chiO
  c2Generic := C.cGeneric
  c2Resolved := C.cResolved
  exceptionalEuler := (Fintype.card ι : ℤ) + 1
  fibreEuler := e
  flatTangent := C.flatT
  lifting := by rw [C.flatT]; exact C.lifting.2
  leray := C.tangent_euler
  flatStructure := C.rational_euler rat
  rrGeneric := C.rrGeneric
  rrResolved := C.rrResolved
  tree := rfl
  specialization := by
    have hc := b.crossing_count R
    have hj := C.jump
    omega

end QHD.StacksBridge

#print axioms QHD.StacksBridge.CompactComparison.lifting
#print axioms QHD.StacksBridge.CompactComparison.rational_euler
#print axioms QHD.StacksBridge.CompactComparison.tangent_euler
#print axioms QHD.StacksBridge.CompactComparison.toGlobal
