import QHD.StacksBridge.LineFrames
import QHD.StacksBridge.NormalQuasicoherence
import QHD.StacksBridge.LogAdjunction
import QHD.Geometry.CoreFields

/-! # Line-frame geometry

Construction-only part of the resolution geometry. The earlier conditional
smoothing theorems import these declarations from their original modules. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Lattice OpenCech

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

end QHD.StacksBridge
