import QHD.CanonicalObstruction
import QHD.StacksBridge.BranchLifts
import QHD.StacksBridge.NormalEquations
import QHD.Log.ParameterAtlas
import QHD.Lattice.RealizedTree

/-! # The resolution estimate with constructed component sequences

The construction certificate gives the tree. Local parameters and the
power section give the divisorial atlas. Untwisted lifts give the maps
on every twisted component. The crossing hypotheses refer to those
specific maps. The final specialization uses the kernel of the map to
the direct sum of the pushed-forward normal lines. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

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

variable [O.IsCoherent] [L.IsCoherent]

namespace ParameterGeometry

variable [S.IsCoherent] (G : ParameterGeometry ρ f E M Y O S L H)

def canonical [Algebra ℚ K] [CharZero K] (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    CanonicalGeometry ρ f E M O S L H where
  connected := b.realized_connected R
  acyclic := (b.realized_tree R).isAcyclic
  nodes := G.nodes
  rational := G.rational
  component := Y
  structureTwists := G.structureTwists
  logTwists := G.logTwists
  normal := (G.lifts.pairs G.logTwists).sequences
  z := M.canonicalCycle
  adjunction := M.canonicalCycle_spec
  coordinates := G.power.coordinates
  n := M.logPower G.power.extra
  hn := G.power.hn
  value := G.power.value
  nonzero := G.power.nonzero
  atlas := G.charts.atlas
  cover := G.cover
  pairs := G.lifts.pairs G.logTwists
  ordinary := G.ordinary
  disjoint := G.disjoint
  coreData := G.coreData
  marked := G.marked

include G in
theorem bound [Algebra ℚ K] [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  (G.canonical b R).bound r b R

end ParameterGeometry

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    [T.IsQuasicoherent] [(normalSum Y M).IsQuasicoherent]

theorem kernel_resolution [Algebra ℚ K] [CharZero K] (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation Y M T)
    [D.logSheaf.IsCoherent] (G : ParameterGeometry ρ f E M Y O D.logSheaf L H) :
    (hDim ρ f 1 D.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 ∧
    (hDim ρ f 1 T : ℤ) = hDim ρ f 1 D.logSheaf + ∑ i, (-M.entry i i - 1) :=
  ⟨G.bound r b R,
    canonical_tangent_h1 r (G.canonical b R) D.restriction (abc_diagonal_bounds b R).1⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.ParameterGeometry.canonical
#print axioms QHD.StacksBridge.ParameterGeometry.bound
#print axioms QHD.StacksBridge.kernel_resolution
