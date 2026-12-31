import QHD.StacksBridge.ComponentData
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

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace ComponentGeometry
variable (G : ComponentGeometry ρ f E M Y O S L H)

include G in
theorem bound [Algebra ℚ K] [CharZero K]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.parameters.bound r b R

end ComponentGeometry
end QHD.StacksBridge

#print axioms QHD.StacksBridge.ComponentGeometry.parameters
#print axioms QHD.StacksBridge.ComponentGeometry.bound
#print axioms QHD.StacksBridge.ParameterGeometry.components
#print axioms QHD.StacksBridge.component_geometry_iff
