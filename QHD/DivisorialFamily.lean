import QHD.LineFrameFamily
import QHD.StacksBridge.DivisorialCover

/-! # The obstruction from a rational pluricanonical divisor

Use the function field of the integral resolution with the algebra
structure induced by its structure morphism. The rational power, its
divisor, normality and the comparison with the family remain hypotheses.
The parameter atlas and the entire scalar cover are constructed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} [IsIntegral X]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

structure DivisorialGeometry (D : TangentCharts C E M V) where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))
  snc :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    D.transverse
  normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)
  power :
    letI := CodimOne.fieldAlgebra (algebraMap K A) f
    QHD.Log.PowerData K X.functionField M
  divisor :
    letI := CodimOne.fieldAlgebra (algebraMap K A) f
    CodimOne.PowerDivisor D (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) power

namespace DivisorialGeometry

variable {D : TangentCharts C E M V} (G : DivisorialGeometry D)

def toLineFrame :
    letI := CodimOne.fieldAlgebra (algebraMap K A) f
    LineFrameGeometry D X.functionField := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  have h := CodimOne.fieldAlgebra_coefficients (algebraMap K A) f
  have e := CodimOne.atlas D h G.snc G.divisor
  exact {
    nodes := G.nodes
    rational := G.rational
    snc := G.snc
    power := G.power
    charts := Classical.choose e
    cover := Classical.choice (CodimOne.scalarCover G.snc G.normal
      (Classical.choose G.nodes) (Classical.choose_spec e)) }

abbrev logSheaf : X.Modules :=
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  (D.ambient.equations G.snc).presentation.logSheaf

theorem bound [IsLocalRing A] (r : ExceptionalFamily f E)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim (algebraMap K A) f 1 G.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 := by
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  exact G.toLineFrame.bound r b a

end DivisorialGeometry

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem divisorial_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : DivisorialGeometry D)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  exact line_frame_betti_two b a r D G.toLineFrame P U hf ht

theorem no_qhd_divisorial_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : DivisorialGeometry D)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  exact no_qhd_line_frame_family b a r D G.toLineFrame P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.DivisorialGeometry.bound
#print axioms QHD.StacksBridge.divisorial_betti_two
#print axioms QHD.StacksBridge.no_qhd_divisorial_family
