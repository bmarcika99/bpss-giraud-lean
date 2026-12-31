import QHD.NormalFamily
import QHD.StacksBridge.TangentCharts

/-! # The obstruction with the relative tangent sheaf of the resolution

The comparison at the resolution and the logarithmic kernel use exactly
the same sheaf. The transversality tests now evaluate universal
differentials on local vector fields. The family comparison and the
remaining geometric inputs are hypotheses.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [(tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent]

def TangentInput (D : TangentCharts C E M V) (H : Type w) [Field H] [Algebra K H] : Prop :=
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  NormalInput D.ambient H

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem tangent_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : TangentInput D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  exact normals_betti_two b a r D.ambient (H := H) G P U hf ht

theorem no_qhd_tangent_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : TangentInput D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  exact no_qhd_normals_family b a r D.ambient (H := H) G P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.tangent_betti_two
#print axioms QHD.StacksBridge.no_qhd_tangent_family
