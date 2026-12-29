import QHD.StacksBridge.LinePatches
import QHD.StacksBridge.AxisCharts
import QHD.StacksBridge.CartierComponents
import QHD.StacksBridge.MissingLine

/-! # The line atlas is determined up to affine lifts by the embeddings

Use the same closed immersion on the two charts and on their overlap.
The equalities of ideals are consequences of the Cartier configuration.
The incidence proof uses only the component restrictions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

attribute [local instance] normalSum_qc

namespace SNCFrames

variable [CharZero K] {T : X.Modules} {Y : ι → EmbeddedLine ρ f}
    {d : PowerData K H M} {Z : ParameterAtlas d} {V : Cover X}
    [leftAlg : Algebra K Γ(X,V.U)] [rightAlg : Algebra K Γ(X,V.V)] [T.IsQuasicoherent]
    {D : NormalEquations Y M T V}

def lineAtlasOfOpens [O.IsCoherent] (G : SNCFrames D E O L Z)
    (ker : ∀ i, (Y i).j.ker = E i) (h : LineCover Y E V)
    (o : ProjectiveLineRestrictions ρ f E M O 0) : G.LineAtlas := by
  let c := h.toLineOpens.coordinates
  let l : AxisFunctions G.left D.left.x :=
    G.left.readAxes Y ker D.left.x G.left_eq.equation h.baseU
      (fun i => (c i).left) (fun i => (c i).left_C)
  let r : AxisFunctions G.right D.right.x :=
    G.right.readAxes Y ker D.right.x G.right_eq.equation h.baseV
      (fun i => (c i).right) (fun i => (c i).right_C)
  have cross (i j : ι) (e : M.Adjacent i j) :
      (E i).ideal ⟨V.U,V.affineU⟩ ⊔ (E j).ideal ⟨V.U,V.affineU⟩ ≠ ⊤ :=
    ContainsCrossings.proper (U := ⟨V.U,V.affineU⟩) h.finite e.1
      ((G.cover.adjacent_iff_meet o e.1).mp e)
  letI : Algebra K Γ(X,G.cover.opens.U) := leftAlg
  letI : Algebra K Γ(X,G.cover.opens.V) := rightAlg
  refine ⟨l,r,cross,?_⟩
  refine { proj := fun i => (Y i).readOn V.over (c i).both
           kernel := ?_
           left := ?_
           right := ?_ }
  · intro i t
    exact (Y i).readOn_kernel (ker i) ⟨V.over,D.affineOver⟩ (c i).both t
  · intro i t
    exact (Y i).read_left (U := V.U) (V := V.V) (c i) t
  · intro i t
    exact (Y i).read_right (U := V.U) (V := V.V) (c i) t

variable [(structureModule X).IsCoherent] [D.presentation.logSheaf.IsCoherent] [L.IsCoherent]
    (G : SNCFrames D E (structureModule X) L Z)

include G in
/-- In particular, the actual incidence graph is recovered even when
the two inverse images are not the standard opens. -/
theorem incidence (C : CartierConfiguration Y E M) (ne : i ≠ j) :
    M.Adjacent i j ↔ (E i).support ⊓ (E j).support ≠ ⊥ :=
  G.cover.adjacent_iff_meet
    (C.single.functions (G.tests.lifts.charts C.single)).restrictions ne

def standardLines (C : CartierConfiguration Y E M) (h : LineCover Y E V) :
    G.LineAtlas :=
  G.lineAtlasOfOpens C.ideal h
    (C.single.functions (G.tests.lifts.charts C.single)).restrictions

end SNCFrames
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.SNCFrames.incidence
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.standardLines
