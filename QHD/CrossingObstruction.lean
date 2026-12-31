import QHD.PicardObstruction
import QHD.StacksBridge.CrossingJets

/-! # Two-node obstruction with first-jet comparisons

Only the Picard-stage imports are used. PolynomialField still requires
faithful restriction and the overlap law on each line. JetChecks still
requires comparisons with the actual action on the affine equations.
The endpoint and zero-block comparison objects are constructed below.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {L T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [T.IsQuasicoherent] [(structureModule X).IsCoherent] [L.IsCoherent]

structure CrossingGeometry (D : OpenCech.NormalEquations Y M T V)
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
  fields : FieldCharts ρ f M M.canonicalCycle
    (frames.tests.sequences_exist divisors.single (divisors.logZero inv relation)).sequences
  jets : fields.JetChecks frames

namespace CrossingGeometry

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : CrossingGeometry D E L H)

def picard (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    PicardGeometry D E L H where
  nodes := G.nodes
  rational := G.rational
  divisors := G.divisors
  inv := G.inv
  power := G.power
  relation := G.relation
  charts := G.charts
  frames := G.frames
  ordinary := G.ordinary
  coreData := G.fields.coreCharts
    (G.divisors.single.functions (G.frames.tests.lifts.charts G.divisors.single)).restrictions
    G.jets.compatible (abc_diagonal_bounds b a).1
  marked := G.fields.forestMarks G.frames.cover
    (G.divisors.single.functions (G.frames.tests.lifts.charts G.divisors.single)).restrictions
    (G.divisors.single.line (G.frames.tests.lifts.charts G.divisors.single)
      (G.divisors.logZero G.inv G.relation)).restrictions
    G.jets.compatible M.canonicalCycle_spec a.simple

include G in
theorem bound [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 D.presentation.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  (G.picard b a).bound r b a

end CrossingGeometry

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K A] [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {J : Type w} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}

theorem no_qhd_crossings (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    [D.presentation.logSheaf.IsCoherent] (G : CrossingGeometry D E L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f (structureModule X) T Z₀ Z W F)
    (disk : IsDisk F) : False :=
  no_qhd_picard b a r D (G.picard b a) P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.CrossingGeometry.picard
#print axioms QHD.StacksBridge.CrossingGeometry.bound
#print axioms QHD.StacksBridge.no_qhd_crossings
