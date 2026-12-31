import QHD.DivisorialFamily
import QHD.StacksBridge.PowerDivisor
import QHD.StacksBridge.ResolutionNormality

/-! # The obstruction with a constructed pluricanonical power

The exceptional support, rationality, the transverse charts and the
diagonal bound suffice for the power construction. The line charts
also give the normality used in the codimension-one comparison.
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

structure PluricanonicalGeometry (D : TangentCharts C E M V) where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))
  snc :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    D.transverse

namespace PluricanonicalGeometry

variable {D : TangentCharts C E M V} (G : PluricanonicalGeometry D)

include G in
theorem power_exists [IsLocalRing A] (r : ExceptionalFamily f E)
    (hd : ∀ i, M.entry i i ≤ -2) (extra : ℕ) :
    letI := CodimOne.fieldAlgebra (algebraMap K A) f
    ∃ d : QHD.Log.PowerData K X.functionField M,
      CodimOne.PowerDivisor D (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) d ∧
        d.extra = extra := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  exact OpenCech.Pluri.exists_divisor G.snc r G.rational (Classical.choose G.nodes)
    hd (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) extra

def toDivisorial [IsLocalRing A] (r : ExceptionalFamily f E)
    (hd : ∀ i, M.entry i i ≤ -2) : DivisorialGeometry D := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI := CodimOne.fieldAlgebra (algebraMap K A) f
  have e := G.power_exists r hd 0
  exact {
    nodes := G.nodes
    rational := G.rational
    snc := G.snc
    normal := D.normal r
    power := Classical.choose e
    divisor := (Classical.choose_spec e).1 }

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
  exact (G.toDivisorial r (abc_diagonal_bounds b a).1).bound r b a

end PluricanonicalGeometry

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem pluricanonical_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : PluricanonicalGeometry D)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  exact divisorial_betti_two b a r D (G.toDivisorial r (abc_diagonal_bounds b a).1) P U hf ht

theorem no_qhd_pluricanonical_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : PluricanonicalGeometry D)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  exact no_qhd_divisorial_family b a r D (G.toDivisorial r (abc_diagonal_bounds b a).1) P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.PluricanonicalGeometry.power_exists
#print axioms QHD.StacksBridge.PluricanonicalGeometry.bound
#print axioms QHD.StacksBridge.pluricanonical_betti_two
#print axioms QHD.StacksBridge.no_qhd_pluricanonical_family
