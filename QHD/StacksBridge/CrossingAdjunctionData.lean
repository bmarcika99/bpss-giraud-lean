import QHD.StacksBridge.AdjunctionData
import QHD.StacksBridge.CrossingJets
import QHD.Lattice.FinalWeights

/-! # Crossing adjunction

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

structure CrossingAdjunction (D : OpenCech.NormalEquations Y M T V)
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
  fields : FieldCharts ρ f M M.canonicalCycle
    (frames.tests.sequences_exist divisors.single (divisors.logLine_zero invK)).sequences
  jets : fields.JetChecks frames

namespace CrossingAdjunction

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : CrossingAdjunction D E H)

def adjunction (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    AdjunctionGeometry D E H where
  nodes := G.nodes
  rational := G.rational
  divisors := G.divisors
  invK := G.invK
  power := G.power
  charts := G.charts
  frames := G.frames
  ordinary := G.ordinary
  coreData := G.fields.coreCharts
    (G.divisors.single.functions (G.frames.tests.lifts.charts G.divisors.single)).restrictions
    G.jets.compatible (abc_diagonal_bounds b a).1
  marked := G.fields.forestMarks G.frames.cover
    (G.divisors.single.functions (G.frames.tests.lifts.charts G.divisors.single)).restrictions
    (G.divisors.single.line (G.frames.tests.lifts.charts G.divisors.single)
      (G.divisors.logLine_zero G.invK)).restrictions
    G.jets.compatible M.canonicalCycle_spec a.simple

end CrossingAdjunction

end QHD.StacksBridge
