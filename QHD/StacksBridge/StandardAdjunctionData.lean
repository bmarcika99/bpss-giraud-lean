import QHD.StacksBridge.AxisAdjunctionData
import QHD.StacksBridge.StandardLines

/-! # Standard line adjunction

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

end StandardAdjunction

end QHD.StacksBridge
