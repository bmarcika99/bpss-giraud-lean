import QHD.SheafResolution
import QHD.StacksBridge.NonedgeSeparation
import QHD.StacksBridge.MissingLine
import QHD.StacksBridge.NormalCriterion

/-! # A componentwise input for the resolution estimate

The sheaf identifications now involve only O(-Eⱼ)|Eᵢ and L|Eᵢ.
We recover both families of identifications, including O|Eᵢ, and
the separation of the nonedges. A primitive normal section produces
all the tangent lifts. The converse verifies that none of the new
local tests strengthens the former geometric hypotheses. -/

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

set_option maxHeartbeats 800000

namespace OpenCech.RationalPair

theorem NormalTests.sequences_exist [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    {P : QHD.Log.Plane K H} {a : RCycle ι} {atlas : QHD.Log.Atlas P a}
    {C : RationalPair ρ f E O S L atlas} (h : C.NormalTests Y)
    (s : SingleRestrictions Y E M O)
    (l : ∀ i, Nonempty (onComponent E L 0 i ≅ (Y i).push (logDegree M i))) :
    C.Pairs :=
  h.lifts.pairs (s.line (h.lifts.charts s) l)

end OpenCech.RationalPair

structure ComponentGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (Y : ι → EmbeddedLine ρ f)
    (O S L : X.Modules) [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (H : Type w') [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 O)
  single : OpenCech.RationalPair.SingleRestrictions Y E M O
  logZero : ∀ i, Nonempty (onComponent E L 0 i ≅ (Y i).push (logDegree M i))
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  cover : OpenCech.RationalPair ρ f E O S L charts.atlas
  tests : cover.NormalTests Y
  ordinary : cover.Exhausts
  coreData : OpenCech.CoreCharts ρ f M
    (tests.sequences_exist single logZero).sequences cover.opens
  marked : ForestMarks ρ f M M.canonicalCycle
    (tests.sequences_exist single logZero).sequences cover.opens

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace ComponentGeometry
variable (G : ComponentGeometry ρ f E M Y O S L H)

include G in
theorem structureTwists : ComponentTwists Y E M O 0 :=
  G.single.functions (G.tests.lifts.charts G.single)

include G in
theorem logTwists : ComponentTwists Y E M L (logDegree M) :=
  G.single.line (G.tests.lifts.charts G.single) G.logZero

include G in
theorem disjoint : OpenCech.Forest.DisjointOffEdges E M :=
  G.cover.disjoint_of_restrictions G.structureTwists.restrictions

def parameters : ParameterGeometry ρ f E M Y O S L H where
  nodes := G.nodes
  rational := G.rational
  structureTwists := G.structureTwists
  logTwists := G.logTwists
  power := G.power
  charts := G.charts
  cover := G.cover
  lifts := G.tests.lifts
  ordinary := G.ordinary
  disjoint := G.disjoint
  coreData := G.coreData
  marked := G.marked

include G in
theorem bound [Algebra ℚ K] [CharZero K]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.parameters.bound r b R

end ComponentGeometry

def ParameterGeometry.components (G : ParameterGeometry ρ f E M Y O S L H) :
    ComponentGeometry ρ f E M Y O S L H where
  nodes := G.nodes
  rational := G.rational
  single := by
    intro i j
    have e := G.structureTwists (basisCycle j) i (basis_nonneg j)
    simpa [Intersection.irow,basisCycle,mul_ite] using e
  logZero := by
    intro i
    simpa only [CycleDimensions.irow_origin,sub_zero] using G.logTwists 0 i le_rfl
  power := G.power
  charts := G.charts
  cover := G.cover
  tests := G.lifts.normalTests G.logTwists
  ordinary := G.ordinary
  coreData := G.coreData
  marked := G.marked

theorem component_geometry_iff :
    Nonempty (ComponentGeometry ρ f E M Y O S L H) ↔
      Nonempty (ParameterGeometry ρ f E M Y O S L H) :=
  ⟨fun ⟨G⟩ => ⟨G.parameters⟩,fun ⟨G⟩ => ⟨G.components⟩⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.ComponentGeometry.parameters
#print axioms QHD.StacksBridge.ComponentGeometry.bound
#print axioms QHD.StacksBridge.ParameterGeometry.components
#print axioms QHD.StacksBridge.component_geometry_iff
