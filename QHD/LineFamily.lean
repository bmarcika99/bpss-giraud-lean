import QHD.AxisFamily
import QHD.StacksBridge.StandardLines

/-! # The projective line calculation for a proper flat family

As in AxisFamily the line bundle is the adjoint logarithmic line.
All the coordinate maps now come from the closed immersions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [T.IsQuasicoherent] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

structure StandardAdjunction (D : OpenCech.NormalEquations Y M T V)
    [D.presentation.logSheaf.IsCoherent] (E : ι → X.IdealSheafData)
    (H : Type w) [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 (structureModule X))
  divisors : CartierConfiguration Y E M
  invK : InvertibleLine (canonicalTwo (resolutionOver ρ f))
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  frames : OpenCech.SNCFrames D E (structureModule X) (divisors.logLine invK) charts
  ordinary : frames.cover.Exhausts
  opens : OpenCech.LineCover Y E V

namespace StandardAdjunction

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : StandardAdjunction D E H)

def axis : AxisAdjunction D E H where
  nodes := G.nodes
  rational := G.rational
  divisors := G.divisors
  invK := G.invK
  power := G.power
  charts := G.charts
  frames := G.frames
  ordinary := G.ordinary
  lines := G.frames.standardLines G.divisors G.opens

include G in
theorem bound [Algebra ℚ K] [CharZero K]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 D.presentation.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.axis.bound r b a

end StandardAdjunction

end QHD.StacksBridge

#print axioms QHD.StacksBridge.StandardAdjunction.axis
#print axioms QHD.StacksBridge.StandardAdjunction.bound

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.Deformation.RationalHomology
open Stacks.AlgebraicGeometry.CoherenceCriteria

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {T : X.Modules}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [Algebra K A] [IsNoetherianRing A] [IsProper f] [T.IsCoherent]
    {C : ι → EmbeddedLine (algebraMap K A) f}

/-- Derive the coherence inputs before formulating the chart data. -/
abbrev LineInput (D : OpenCech.NormalEquations C M T V)
    (E : ι → X.IdealSheafData)
    (H : Type w) [Field H] [Algebra K H] :=
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : D.presentation.logSheaf.IsCoherent := D.log_coherent
  StandardAdjunction D E H

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem lines_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    (G : LineInput D E H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : D.presentation.logSheaf.IsCoherent := D.log_coherent
  let G' : StandardAdjunction D E H := G
  exact axes_betti_two b a r D G'.axis P U hf ht

theorem no_qhd_lines_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    (G : LineInput D E H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI := disk.1
  have e := lines_betti_two b a r D G P U disk.finite (disk.2 4 (by decide))
  rw [betti_vanish (disk.2 1 (by decide)),betti_vanish (disk.2 3 (by decide)),
    betti_vanish (disk.2 2 (by decide))] at e
  omega

end QHD.StacksBridge

#print axioms QHD.StacksBridge.lines_betti_two
#print axioms QHD.StacksBridge.no_qhd_lines_family
