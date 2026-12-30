import QHD.DifferentialFamily
import QHD.StacksBridge.LineFrames

/-! # The obstruction from a scalar cover

The cover supplies rational functions and scalar localizations. The
line matrices, their relative normalization and the logarithmic field
matrices are constructed. The power and parameter atlas, resolution
hypotheses and the comparison with the family remain explicit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

structure LineFrameGeometry (D : TangentCharts C E M V) (H : Type w) [Field H]
    [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))
  snc :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    D.transverse
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  cover : ScalarCover D charts

namespace LineFrameGeometry

variable {D : TangentCharts C E M V} (G : LineFrameGeometry D H)

def toDifferential [NeZero (2 : K)] : DifferentialGeometry D H := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  exact {
    nodes := G.nodes
    rational := G.rational
    snc := G.snc
    power := G.power
    charts := G.charts
    frames := Classical.choice (G.cover.realize
      (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))) }

def ofDifferential (J : DifferentialGeometry D H) : LineFrameGeometry D H where
  nodes := J.nodes
  rational := J.rational
  snc := J.snc
  power := J.power
  charts := J.charts
  cover := ScalarCover.forget J.frames

theorem exists_iff [NeZero (2 : K)]
    (D : TangentCharts C E M V) (H : Type w) [Field H] [Algebra K H] :
    Nonempty (LineFrameGeometry D H) ↔ Nonempty (DifferentialGeometry D H) := by
  constructor
  · rintro ⟨G⟩
    exact ⟨G.toDifferential⟩
  · rintro ⟨J⟩
    exact ⟨ofDifferential J⟩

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

theorem bound [Algebra ℚ K] [CharZero K] [IsLocalRing A] (r : ExceptionalFamily f E)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim (algebraMap K A) f 1 G.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.toDifferential.bound r b a

end LineFrameGeometry

variable [Algebra ℚ K] [CharZero K]
    {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem line_frame_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : LineFrameGeometry D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 :=
  differential_betti_two b a r D G.toDifferential P U hf ht

theorem no_qhd_line_frame_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (G : LineFrameGeometry D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False :=
  no_qhd_differential_family b a r D G.toDifferential P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.LineFrameGeometry.bound
#print axioms QHD.StacksBridge.line_frame_betti_two
#print axioms QHD.StacksBridge.no_qhd_line_frame_family
