import QHD.StacksBridge.NormalGluing

/-! # Rational frames on the kernel of the constructed derivative

The equation and chart clauses of both normal tests follow from the
ambient input. The columns are compared on ordinary functions.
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
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T L : X.Modules} {V : Cover X}
    [Algebra ℚ K] [CharZero K] {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}
    [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)] [Algebra K Γ(X,V.over)]
    [(structureModule X).IsCoherent] [T.IsQuasicoherent]

structure AmbientFrames (D : AmbientData Y E M T V) (h : D.SNC)
    (L : X.Modules) (B : ParameterAtlas d) where
  left : FramedOpen ρ f E (structureModule X) (D.equations h).presentation.logSheaf
    L B.atlas ⟨V.U,V.affineU⟩
  right : FramedOpen ρ f E (structureModule X) (D.equations h).presentation.logSheaf
    L B.atlas ⟨V.V,V.affineV⟩
  overlap : FramedOpen ρ f E (structureModule X) (D.equations h).presentation.logSheaf
    L B.atlas ⟨V.over,D.affineOver⟩
  left_res : CompatibleFrames V.l left overlap
  right_res : CompatibleFrames V.r right overlap
  left_columns : (D.equations h).left.MatchesColumns
    (ExactSections.onRing (kernel.ι (D.equations h).presentation.derivative) V.U) left.fields.matrix
  right_columns : (D.equations h).right.MatchesColumns
    (ExactSections.onRing (kernel.ι (D.equations h).presentation.derivative) V.V) right.fields.matrix
  left_local : ∀ i, (B.atlas.branch i).chart.LocalValues left.ringData.j
  right_local : ∀ i, (B.atlas.branch i).chart.LocalValues right.ringData.j
  other : overlap.ringData.places.other ⊆ left.ringData.places.other ∨
    overlap.ringData.places.other ⊆ right.ringData.places.other

def AmbientFrames.frames {D : AmbientData Y E M T V} {h : D.SNC}
    (G : AmbientFrames D h L B) : SNCFrames (D.equations h) E (structureModule X) L B where
  left := G.left
  right := G.right
  overlap := G.overlap
  left_res := G.left_res
  right_res := G.right_res
  left_eq := {
    columns := G.left_columns
    equation := fun i _ => (D.onU i).ideal
    localValues := fun i _ => G.left_local i
    chart := fun i _ => D.opens.toLineOpens.in_left i }
  right_eq := {
    columns := G.right_columns
    equation := fun i _ => (D.onV i).ideal
    localValues := fun i _ => G.right_local i
    chart := fun i _ => D.opens.toLineOpens.in_right i }
  other := G.other

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AmbientFrames.frames
