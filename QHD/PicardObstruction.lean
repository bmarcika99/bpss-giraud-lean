import QHD.TwistObstruction
import QHD.StacksBridge.CartierComponents
import QHD.StacksBridge.SNCFrames
import QHD.Deformation.DefectSupport

/-! # Resolution and obstruction from Cartier components and SNC frames

The power relation is an explicit global input. The core and marked
crossing data refer to the sequences constructed from the affine maps.
The construction of the compactification is a separate problem.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {L T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [T.IsQuasicoherent] [(structureModule X).IsCoherent] [L.IsCoherent]

structure PicardGeometry (D : OpenCech.NormalEquations Y M T V)
    [D.presentation.logSheaf.IsCoherent] (E : ι → X.IdealSheafData) (L : X.Modules)
    [L.IsCoherent] (H : Type w') [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 (structureModule X))
  divisors : CartierConfiguration Y E M
  inv : InvertibleLine L
  power : QHD.Log.PowerData K H M
  relation : divisors.PowerRelation power.extra (X.picardClass L inv)
  charts : QHD.Log.ParameterAtlas power
  frames : OpenCech.SNCFrames D E (structureModule X) L charts
  ordinary : frames.cover.Exhausts
  coreData : OpenCech.CoreCharts ρ f M
    (frames.tests.sequences_exist divisors.single (divisors.logZero inv relation)).sequences V
  marked : ForestMarks ρ f M M.canonicalCycle
    (frames.tests.sequences_exist divisors.single (divisors.logZero inv relation)).sequences V

namespace PicardGeometry

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : PicardGeometry D E L H)

def components :
    ComponentGeometry ρ f E M Y (structureModule X) D.presentation.logSheaf L H where
  nodes := G.nodes
  rational := G.rational
  single := G.divisors.single
  logZero := G.divisors.logZero G.inv G.relation
  power := G.power
  charts := G.charts
  cover := G.frames.cover
  tests := G.frames.tests
  ordinary := G.ordinary
  coreData := G.coreData
  marked := G.marked

include G in
theorem bound [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 D.presentation.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.components.bound r b a

end PicardGeometry

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K A] [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {J : Type w} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}

theorem no_qhd_picard (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    [D.presentation.logSheaf.IsCoherent] (G : PicardGeometry D E L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f (structureModule X) T Z₀ Z W F)
    (disk : IsDisk F) : False :=
  no_qhd_components b a r D G.components P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.PicardGeometry.components
#print axioms QHD.StacksBridge.PicardGeometry.bound
#print axioms QHD.StacksBridge.no_qhd_picard
