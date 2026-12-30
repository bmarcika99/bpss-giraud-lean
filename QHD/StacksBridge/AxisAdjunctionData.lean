import QHD.StacksBridge.CrossingAdjunctionData
import QHD.StacksBridge.AxisCharts

/-! # Axis adjunction

Construction-only part of the resolution geometry. The earlier conditional
smoothing theorems import these declarations from their original modules. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Lattice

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

structure AxisAdjunction (D : OpenCech.NormalEquations Y M T V)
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
  lines : frames.LineAtlas

namespace AxisAdjunction

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : AxisAdjunction D E H)

def axes (b : Built k g m) (a : MatrixRealization g k.finalWeight M) : G.frames.Axes :=
  G.lines.axes
    (G.divisors.single.functions (G.frames.tests.lifts.charts G.divisors.single)).restrictions
    (abc_diagonal_bounds b a).1 a.simple

def crossing (b : Built k g m) (a : MatrixRealization g k.finalWeight M) : CrossingAdjunction D E H where
  nodes := G.nodes
  rational := G.rational
  divisors := G.divisors
  invK := G.invK
  power := G.power
  charts := G.charts
  frames := G.frames
  ordinary := G.ordinary
  fields := (G.axes b a).fields
    (G.frames.tests.sequences_exist G.divisors.single (G.divisors.logLine_zero G.invK))
    M.canonicalCycle
  jets := (G.axes b a).jets
    (G.frames.tests.sequences_exist G.divisors.single (G.divisors.logLine_zero G.invK))
    M.canonicalCycle

end AxisAdjunction

end QHD.StacksBridge
