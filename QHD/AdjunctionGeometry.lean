import QHD.StacksBridge.AdjunctionData
import QHD.PicardObstruction
import QHD.StacksBridge.LogAdjunction

/-! # The resolution estimate using adjunction

The line used by the affine frames is a representative of −K_X − E.
Its restrictions at cycle zero are computed by adjunction. The rational
differential data on the function field are still required.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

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

namespace AdjunctionGeometry

variable {D : OpenCech.NormalEquations Y M T V} [D.presentation.logSheaf.IsCoherent]
    (G : AdjunctionGeometry D E H)

include G in
theorem bound [Algebra ℚ K] [CharZero K]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 D.presentation.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.components.bound r b a

end AdjunctionGeometry
end QHD.StacksBridge

#print axioms QHD.StacksBridge.AdjunctionGeometry.components
#print axioms QHD.StacksBridge.AdjunctionGeometry.bound
