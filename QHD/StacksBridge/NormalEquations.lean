import QHD.Log.AffineNormal
import QHD.StacksBridge.LogKernel

/-! # The sheaf map given by differentiating affine branch equations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {T : X.Modules} {C : Cover X}

structure NormalEquations (Y : ι → EmbeddedLine ρ f) (M : Intersection ι)
    (T : X.Modules) (C : Cover X) [Algebra K Γ(X,C.U)] [Algebra K Γ(X,C.V)] where
  affineOver : IsAffineOpen (C.U ⊓ C.V)
  left : AffineNormal ι K Γ(X,C.U) Γ(T,C.U) Γ(normalSum Y M,C.U)
  right : AffineNormal ι K Γ(X,C.V) Γ(T,C.V) Γ(normalSum Y M,C.V)
  left_snc : left.Transverse
  right_snc : right.Transverse
  overlap : Γ(T,C.U ⊓ C.V) →ₗ[Γ(X,C.U ⊓ C.V)] Γ(normalSum Y M,C.U ⊓ C.V)
  left_res : ∀ x, res (normalSum Y M) (inf_le_left : C.U ⊓ C.V ≤ C.U) (left.normal x) =
    overlap (res T inf_le_left x)
  right_res : ∀ x, res (normalSum Y M) (inf_le_right : C.U ⊓ C.V ≤ C.V) (right.normal x) =
    overlap (res T inf_le_right x)

namespace NormalEquations

variable [Algebra K Γ(X,C.U)] [Algebra K Γ(X,C.V)]
    (D : NormalEquations Y M T C)

def presentation : NormalPresentation Y M T where
  opens := C
  affineOver := D.affineOver
  left := D.left.normal
  right := D.right.normal
  overlap := D.overlap
  left_res := D.left_res
  right_res := D.right_res
  left_onto := D.left_snc.surjective
  right_onto := D.right_snc.surjective

variable [T.IsQuasicoherent] [(normalSum Y M).IsQuasicoherent]

theorem left_log (v : Γ(T,C.U)) : D.presentation.derivative.app C.U v = 0 ↔
    ∀ i, D.left.x i ∣ D.left.fields v (D.left.x i) := by
  change D.presentation.derivative.app D.presentation.opens.U v = 0 ↔ _
  rw [D.presentation.on_left]
  exact D.left.kernel v

theorem right_log (v : Γ(T,C.V)) : D.presentation.derivative.app C.V v = 0 ↔
    ∀ i, D.right.x i ∣ D.right.fields v (D.right.x i) := by
  change D.presentation.derivative.app D.presentation.opens.V v = 0 ↔ _
  rw [D.presentation.on_right]
  exact D.right.kernel v

end NormalEquations
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.NormalEquations.presentation
#print axioms QHD.StacksBridge.OpenCech.NormalEquations.left_log
#print axioms QHD.StacksBridge.OpenCech.NormalEquations.right_log
