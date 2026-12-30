import QHD.StacksBridge.StandardAdjunctionData
import QHD.StacksBridge.AmbientFrames

/-! # Normal adjunction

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
    [Algebra K Γ(X,V.over)]
    [T.IsQuasicoherent] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

structure NormalAdjunction (D : OpenCech.AmbientData Y E M T V) (h : D.SNC)
    [(D.equations h).presentation.logSheaf.IsCoherent]
    (H : Type w) [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 (structureModule X))
  invK : InvertibleLine (canonicalTwo (resolutionOver ρ f))
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  frames : OpenCech.AmbientFrames D h (D.divisors.logLine invK) charts
  ordinary : frames.frames.cover.Exhausts

namespace NormalAdjunction

variable {D : OpenCech.AmbientData Y E M T V} {h : D.SNC}
    [(D.equations h).presentation.logSheaf.IsCoherent]
    (G : NormalAdjunction D h H)

def lines : StandardAdjunction (D.equations h) E H where
  nodes := G.nodes
  rational := G.rational
  divisors := D.divisors
  invK := G.invK
  power := G.power
  charts := G.charts
  frames := G.frames.frames
  ordinary := G.ordinary
  opens := D.opens

end NormalAdjunction

end QHD.StacksBridge
