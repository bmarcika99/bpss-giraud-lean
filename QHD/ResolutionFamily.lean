import QHD.PluricanonicalFamily
import QHD.StacksBridge.AutomaticSNC

/-! # The obstruction for an integral resolution with Cartier line charts

The two-node condition and vanishing of H¹ of the structure sheaf
are explicit. The Jacobian tests, local normality and pluricanonical
power are derived. The comparison with a smoothing remains an input.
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

def PluricanonicalGeometry.of_resolution (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (D : TangentCharts C E M V)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    PluricanonicalGeometry D := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  exact {
    nodes := nodes
    rational := rational
    snc := OpenCech.Crossings.transverse D (Classical.choose nodes)
      (abc_diagonal_bounds b a).1 (b.realized_tree a).isAcyclic a.simple }

theorem resolution_bound [IsLocalRing A] (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    (hDim (algebraMap K A) f 1
      (PluricanonicalGeometry.of_resolution b a D nodes rational).logSheaf : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  (PluricanonicalGeometry.of_resolution b a D nodes rational).bound r b a

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem resolution_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  exact pluricanonical_betti_two b a r D
    (PluricanonicalGeometry.of_resolution b a D nodes rational) P U hf ht

theorem no_qhd_resolution_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  exact no_qhd_pluricanonical_family b a r D
    (PluricanonicalGeometry.of_resolution b a D nodes rational) P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.PluricanonicalGeometry.of_resolution
#print axioms QHD.StacksBridge.resolution_bound
#print axioms QHD.StacksBridge.resolution_betti_two
#print axioms QHD.StacksBridge.no_qhd_resolution_family
