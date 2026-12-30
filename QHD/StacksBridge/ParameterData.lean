import QHD.StacksBridge.BranchLifts
import QHD.StacksBridge.ForestMarks
import QHD.Log.ParameterAtlas
import QHD.Geometry.CoreFields
import QHD.Geometry.LogComparison

/-! # Parameter geometry

Construction-only part of the resolution geometry. The earlier conditional
smoothing theorems import these declarations from their original modules. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}

structure ParameterGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (Y : ι → EmbeddedLine ρ f)
    (O S L : X.Modules) [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (H : Type w') [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 O)
  structureTwists : ComponentTwists Y E M O 0
  logTwists : ComponentTwists Y E M L (logDegree M)
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  cover : OpenCech.RationalPair ρ f E O S L charts.atlas
  lifts : cover.LocalLifts Y
  ordinary : cover.Exhausts
  disjoint : OpenCech.Forest.DisjointOffEdges E M
  coreData : OpenCech.CoreCharts ρ f M (lifts.pairs logTwists).sequences cover.opens
  marked : ForestMarks ρ f M M.canonicalCycle (lifts.pairs logTwists).sequences cover.opens


end QHD.StacksBridge
